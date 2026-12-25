use std::collections::BTreeMap;
use std::fmt;
use std::path::{Path, PathBuf};

use lang_diagnostics::{Code, rule};

use crate::RULES;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Level {
    Allow,
    Warn,
    Deny,
    Forbid,
}

impl Level {
    pub fn name(self) -> &'static str {
        match self {
            Level::Allow => "allow",
            Level::Warn => "warn",
            Level::Deny => "deny",
            Level::Forbid => "forbid",
        }
    }

    fn parse(text: &str) -> Option<Level> {
        match text {
            "allow" => Some(Level::Allow),
            "warn" => Some(Level::Warn),
            "deny" => Some(Level::Deny),
            "forbid" => Some(Level::Forbid),
            _ => None,
        }
    }
}

#[derive(Debug)]
pub enum ConfigError {
    File {
        path: PathBuf,
        why: String,
    },
    Line {
        path: PathBuf,
        line: usize,
        why: String,
    },
    Flag {
        why: String,
    },
}

impl fmt::Display for ConfigError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConfigError::File { path, why } => {
                write!(out, "cannot read {}: {why}", shown(path))
            }
            ConfigError::Line { path, line, why } => {
                write!(out, "{}:{line}: {why}", shown(path))
            }
            ConfigError::Flag { why } => {
                write!(out, "command line: {why}")
            }
        }
    }
}

fn shown(path: &Path) -> String {
    path.display().to_string().replace('\\', "/")
}

#[derive(Debug, Clone)]
pub struct Settings {
    levels: BTreeMap<Code, Level>,
}

impl Default for Settings {
    fn default() -> Settings {
        let levels = RULES
            .iter()
            .map(|spec| (spec.code, spec.default))
            .collect();
        Settings { levels }
    }
}

impl Settings {
    pub fn level(&self, code: Code) -> Level {
        self.levels.get(&code).copied().unwrap_or(Level::Allow)
    }

    pub fn apply(
        &mut self,
        name: &str,
        level: Level,
    ) -> Result<(), String> {
        let Some(code) = code_for(name) else {
            return Err(format!("unknown lint rule `{name}`"));
        };
        if self.level(code) == Level::Forbid
            && matches!(level, Level::Allow | Level::Warn)
        {
            return Err(format!(
                "rule `{name}` is forbidden and cannot be lowered"
            ));
        }
        self.levels.insert(code, level);
        Ok(())
    }

    pub fn deny_warnings(&mut self) {
        for spec in RULES {
            if self.level(spec.code) == Level::Warn {
                self.levels.insert(spec.code, Level::Deny);
            }
        }
    }

    pub fn reset(&mut self) {
        for spec in RULES {
            if self.level(spec.code) != Level::Forbid {
                self.levels.insert(spec.code, spec.default);
            }
        }
    }
}

fn code_for(name: &str) -> Option<Code> {
    RULES.iter().map(|spec| spec.code).find(|&code| {
        rule(code).is_some_and(|entry| entry.name == name)
    })
}

pub fn settings(
    input: &Path,
    explicit: Option<&Path>,
) -> Result<Settings, ConfigError> {
    let mut settings = Settings::default();
    if let Some(path) = explicit {
        load_into(path, &mut settings)?;
        return Ok(settings);
    }
    if let Some(path) = find(input) {
        load_into(&path, &mut settings)?;
    }
    Ok(settings)
}

pub fn find(input: &Path) -> Option<PathBuf> {
    let mut dir = match input.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    loop {
        let candidate = dir.join("lang.lint");
        if candidate.is_file() {
            return Some(candidate);
        }
        dir = dir.parent()?;
    }
}

fn load_into(
    path: &Path,
    settings: &mut Settings,
) -> Result<(), ConfigError> {
    let text = std::fs::read_to_string(path).map_err(|why| {
        ConfigError::File {
            path: path.to_path_buf(),
            why: why.to_string(),
        }
    })?;
    for (index, raw) in text.lines().enumerate() {
        let line = index + 1;
        let body = raw.split('#').next().unwrap_or("").trim();
        if body.is_empty() {
            continue;
        }
        apply_line(body, settings).map_err(|why| {
            ConfigError::Line {
                path: path.to_path_buf(),
                line,
                why,
            }
        })?;
    }
    Ok(())
}

fn apply_line(
    line: &str,
    settings: &mut Settings,
) -> Result<(), String> {
    let Some((name, value)) = line.split_once('=') else {
        return Err("expected `name = level`".to_string());
    };
    let name = name.trim();
    let value = value.trim();
    if name.is_empty() || value.is_empty() {
        return Err("expected `name = level`".to_string());
    }
    if name == "deny-warnings" {
        return match value {
            "true" => {
                settings.deny_warnings();
                Ok(())
            }
            "false" => {
                settings.reset();
                Ok(())
            }
            _ => Err(format!(
                "`deny-warnings` takes `true` or `false`, not \
                 `{value}`"
            )),
        };
    }
    let Some(level) = Level::parse(value) else {
        return Err(format!(
            "unknown level `{value}`; use allow, warn, deny, or forbid"
        ));
    };
    settings.apply(name, level)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::*;

    fn scratch() -> PathBuf {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "lang-lint-config-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        root
    }

    fn applied(lines: &[&str]) -> Settings {
        let mut settings = Settings::default();
        for line in lines {
            apply_line(line, &mut settings)
                .expect("настройка понятна");
        }
        settings
    }

    #[test]
    fn a_rule_can_be_turned_off() {
        let settings = applied(&["unused_variable = allow"]);
        assert_eq!(
            settings.level(lang_diagnostics::codes::W1001),
            Level::Allow
        );
    }

    #[test]
    fn deny_warnings_raises_only_what_is_not_forbidden() {
        let settings = applied(&[
            "unused_variable = forbid",
            "deny-warnings = true",
        ]);
        assert_eq!(
            settings.level(lang_diagnostics::codes::W1001),
            Level::Forbid
        );
        assert_eq!(
            settings.level(lang_diagnostics::codes::W2001),
            Level::Deny
        );
    }

    #[test]
    fn deny_warnings_keeps_an_allowed_rule_quiet() {
        let settings = applied(&[
            "unused_variable = allow",
            "deny-warnings = true",
        ]);
        assert_eq!(
            settings.level(lang_diagnostics::codes::W1001),
            Level::Allow
        );
        assert_eq!(
            settings.level(lang_diagnostics::codes::W2001),
            Level::Deny
        );
    }

    #[test]
    fn forbid_cannot_be_lowered() {
        let mut settings = applied(&["unused_variable = forbid"]);
        let why = settings
            .apply("unused_variable", Level::Warn)
            .expect_err("понижение запрещено");
        assert!(why.contains("cannot be lowered"), "{why}");
    }

    #[test]
    fn an_unknown_name_is_an_error() {
        let mut settings = Settings::default();
        let why = apply_line("ghost_rule = warn", &mut settings)
            .expect_err("неизвестное имя");
        assert!(why.contains("unknown lint rule"), "{why}");
    }

    #[test]
    fn an_unknown_level_is_an_error() {
        let mut settings = Settings::default();
        let why = apply_line("unused_variable = error", &mut settings)
            .expect_err("неизвестный уровень");
        assert!(why.contains("unknown level"), "{why}");
    }

    #[test]
    fn the_nearest_lang_lint_is_read_from_a_parent() {
        let root = scratch();
        fs::write(root.join("lang.lint"), "unused_variable = allow\n")
            .unwrap();
        let inner = root.join("src");
        fs::create_dir_all(&inner).unwrap();
        fs::write(inner.join("lang.lint"), "unused_variable = deny\n")
            .unwrap();
        let input = inner.join("main.lang");

        let settings =
            settings(&input, None).expect("настройка прочитана");
        assert_eq!(
            settings.level(lang_diagnostics::codes::W1001),
            Level::Deny
        );
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn an_explicit_config_wins_over_the_nearest_one() {
        let root = scratch();
        fs::write(root.join("lang.lint"), "unused_variable = allow\n")
            .unwrap();
        let explicit = root.join("strict.lint");
        fs::write(&explicit, "unused_variable = forbid\n").unwrap();
        let input = root.join("main.lang");

        let settings = settings(&input, Some(&explicit))
            .expect("настройка прочитана");
        assert_eq!(
            settings.level(lang_diagnostics::codes::W1001),
            Level::Forbid
        );
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_missing_explicit_config_is_named() {
        let root = scratch();
        let missing = root.join("absent.lint");
        let why = settings(&root.join("main.lang"), Some(&missing))
            .expect_err("файла нет");
        assert!(matches!(why, ConfigError::File { .. }), "{why:?}");
        assert!(why.to_string().contains("absent.lint"), "{why}");
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_bad_line_names_its_number() {
        let root = scratch();
        let config = root.join("lang.lint");
        fs::write(&config, "unused_variable = warn\nnot a setting\n")
            .unwrap();
        let why = settings(&root.join("main.lang"), None)
            .expect_err("строка непонятна");
        assert!(
            matches!(why, ConfigError::Line { line: 2, .. }),
            "{why:?}"
        );
        assert!(why.to_string().contains(":2:"), "{why}");
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn comments_and_blank_lines_are_ignored() {
        let root = scratch();
        fs::write(
            root.join("lang.lint"),
            "# правило ниже\n\nunused_variable = deny # хвост\n",
        )
        .unwrap();
        let settings = settings(&root.join("main.lang"), None)
            .expect("настройка прочитана");
        assert_eq!(
            settings.level(lang_diagnostics::codes::W1001),
            Level::Deny
        );
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn deny_warnings_false_restores_defaults_but_keeps_forbid() {
        let settings = applied(&[
            "unused_variable = forbid",
            "deny-warnings = true",
            "deny-warnings = false",
        ]);
        assert_eq!(
            settings.level(lang_diagnostics::codes::W1001),
            Level::Forbid
        );
        assert_eq!(
            settings.level(lang_diagnostics::codes::W2001),
            Level::Warn
        );
    }
}
