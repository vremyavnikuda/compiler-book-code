#[derive(Debug, Clone, Copy, Eq)]
pub struct Decimal {
    units: i128,
    scale: u32,
}

pub const MAX_SCALE: u32 = 28;

const MIN_PRINT_SCALE: u32 = 2;

impl Decimal {
    pub fn parse(text: &str) -> Option<Decimal> {
        let (sign, text) = match text.strip_prefix('-') {
            Some(rest) => (-1i128, rest),
            None => (1i128, text),
        };
        let (int_part, frac_part) = match text.find('.') {
            Some(i) => (&text[..i], &text[i + 1..]),
            None => (text, ""),
        };
        let mut units: i128 = 0;
        for c in int_part.chars().chain(frac_part.chars()) {
            let d = c.to_digit(10)? as i128;
            units = units
                .checked_mul(10)?
                .checked_add(d.checked_mul(sign)?)?;
        }
        let scale = frac_part.chars().count() as u32;
        if scale > MAX_SCALE {
            return None;
        }
        Some(Decimal { units, scale })
    }

    pub fn from_int(v: i128) -> Decimal {
        Decimal { units: v, scale: 0 }
    }

    pub fn parts(self) -> (i128, u32) {
        (self.units, self.scale)
    }

    fn align(self, other: Decimal) -> Option<(i128, i128, u32)> {
        let scale = self.scale.max(other.scale);
        Some((
            self.rescale(scale)?.units,
            other.rescale(scale)?.units,
            scale,
        ))
    }

    fn rescale(self, target: u32) -> Option<Decimal> {
        if target < self.scale {
            return None;
        }
        let factor = pow10(target - self.scale)?;
        Some(Decimal {
            units: self.units.checked_mul(factor)?,
            scale: target,
        })
    }

    pub fn add(self, other: Decimal) -> Option<Decimal> {
        let (a, b, scale) = self.align(other)?;
        Some(Decimal {
            units: a.checked_add(b)?,
            scale,
        })
    }

    pub fn sub(self, other: Decimal) -> Option<Decimal> {
        let (a, b, scale) = self.align(other)?;
        Some(Decimal {
            units: a.checked_sub(b)?,
            scale,
        })
    }

    pub fn mul(self, other: Decimal) -> Option<Decimal> {
        let scale = self.scale + other.scale;
        if scale > MAX_SCALE {
            return None;
        }
        Some(Decimal {
            units: self.units.checked_mul(other.units)?,
            scale,
        })
    }

    pub fn rem(self, other: Decimal) -> Option<Decimal> {
        if other.units == 0 {
            return None;
        }
        let (a, b, scale) = self.align(other)?;
        Some(Decimal {
            units: a.checked_rem(b)?,
            scale,
        })
    }

    pub fn div(self, other: Decimal) -> Option<Decimal> {
        if other.units == 0 {
            return None;
        }
        let guard = 8;
        let scale =
            (self.scale.max(other.scale) + guard).min(MAX_SCALE);
        let (a, b, _) = self.align(other)?;
        let factor = pow10(scale)?;
        let numerator = a.checked_mul(factor)?;
        let quotient = numerator / b;
        let remainder = numerator % b;
        let negative = (numerator < 0) != (b < 0);
        let left = remainder.checked_abs()?;
        let whole = b.checked_abs()?;
        let bump = if left >= whole - left {
            if negative {
                -1
            } else {
                1
            }
        } else {
            0
        };
        Some(Decimal {
            units: quotient + bump,
            scale,
        })
    }

    pub fn checked_eq(self, other: Decimal) -> Option<bool> {
        let (a, b, _) = self.align(other)?;
        Some(a == b)
    }

    pub fn is_zero(self) -> bool {
        self.units == 0
    }
}

fn pow10(n: u32) -> Option<i128> {
    if n > 38 {
        return None;
    }
    let mut r: i128 = 1;
    for _ in 0..n {
        r = r.checked_mul(10)?;
    }
    Some(r)
}

impl PartialEq for Decimal {
    fn eq(&self, other: &Decimal) -> bool {
        self.checked_eq(*other).unwrap_or(false)
    }
}

impl PartialOrd for Decimal {
    fn partial_cmp(
        &self,
        other: &Decimal,
    ) -> Option<std::cmp::Ordering> {
        let (a, b, _) = self.align(*other)?;
        Some(a.cmp(&b))
    }
}

impl std::fmt::Display for Decimal {
    fn fmt(
        &self,
        f: &mut std::fmt::Formatter<'_>,
    ) -> std::fmt::Result {
        let sign = if self.units < 0 { "-" } else { "" };
        let digits = self.units.unsigned_abs().to_string();
        let scale = self.scale as usize;
        let want = MIN_PRINT_SCALE as usize;
        if scale == 0 {
            let zeros = "0".repeat(want);
            return write!(f, "{sign}{digits}.{zeros}");
        }
        let padded = format!("{:0>width$}", digits, width = scale + 1);
        let split = padded.len() - scale;
        let tail =
            format!("{:0<width$}", &padded[split..], width = want);
        write!(f, "{sign}{}.{}", &padded[..split], tail)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(text: &str) -> Decimal {
        Decimal::parse(text).expect("разбирается")
    }

    #[test]
    fn tenth_plus_fifth_is_exactly_three_tenths() {
        assert_eq!(d("0.10").add(d("0.20")).unwrap(), d("0.30"));
        assert!(0.1_f64 + 0.2_f64 != 0.3_f64);
    }

    #[test]
    fn equality_ignores_the_scale() {
        assert_eq!(Decimal::from_int(1), d("1.00"));
        assert_eq!(d("2.5"), d("2.500"));
        assert_ne!(d("1.00"), d("1.01"));
    }

    #[test]
    fn multiplication_adds_the_scales() {
        assert_eq!(
            d("19.99").mul(Decimal::from_int(3)).unwrap(),
            d("59.97")
        );
        assert_eq!(d("1.5").mul(d("1.5")).unwrap(), d("2.25"));
    }

    #[test]
    fn division_rounds_half_away_from_zero() {
        assert_eq!(d("10.00").div(d("4.00")).unwrap(), d("2.50"));
        let third = d("10.00").div(d("3.00")).unwrap();
        assert_eq!(third.to_string(), "3.3333333333");
    }

    #[test]
    fn division_by_zero_has_no_answer() {
        assert!(d("1.00").div(d("0.00")).is_none());
    }

    #[test]
    fn printing_shows_at_least_two_places() {
        assert_eq!(Decimal::from_int(19).to_string(), "19.00");
        assert_eq!(d("0.5").to_string(), "0.50");
        assert_eq!(d("-1.5").to_string(), "-1.50");
        assert_eq!(d("0.001").to_string(), "0.001");
    }

    #[test]
    fn a_thousand_prices_stay_exact() {
        let mut total = Decimal::from_int(0);
        for _ in 0..1000 {
            total = total.add(d("9.99")).unwrap();
        }
        assert_eq!(total, d("9990.00"));
    }
    #[test]
    fn the_largest_number_still_shows_its_cents() {
        let big =
            Decimal::parse("170141183460469231731687303715884105727")
                .expect("разбирается");
        assert_eq!(
            big.to_string(),
            "170141183460469231731687303715884105727.00"
        );
        let low =
            Decimal::parse("-170141183460469231731687303715884105728")
                .expect("разбирается");
        assert_eq!(
            low.to_string(),
            "-170141183460469231731687303715884105728.00"
        );
    }
}
