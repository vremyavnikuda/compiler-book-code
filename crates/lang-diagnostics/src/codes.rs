use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Code(&'static str);

impl Code {
    pub(crate) const fn new(text: &'static str) -> Code {
        Code(text)
    }

    pub const fn text(self) -> &'static str {
        self.0
    }

    pub fn is_warning(self) -> bool {
        self.0.starts_with('W')
    }

    pub fn is_internal(self) -> bool {
        self.0.starts_with('I')
    }

    pub fn is_error(self) -> bool {
        self.0.starts_with('E') || self.is_internal()
    }
}

impl fmt::Display for Code {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.0)
    }
}

macro_rules! codes {
    ($($name:ident = $text:literal,)*) => {
        $(pub const $name: Code = Code::new($text);)*

        pub const ALL: &[Code] = &[$($name),*];
    };
}

codes! {
    E0001 = "E0001",
    E0002 = "E0002",
    E0003 = "E0003",
    E0004 = "E0004",
    E0005 = "E0005",
    E0006 = "E0006",
    E1001 = "E1001",
    E1002 = "E1002",
    E1003 = "E1003",
    E1004 = "E1004",
    E1005 = "E1005",
    E1006 = "E1006",
    E1007 = "E1007",
    E1008 = "E1008",
    E2001 = "E2001",
    E2004 = "E2004",
    E2005 = "E2005",
    E2006 = "E2006",
    E2007 = "E2007",
    E2008 = "E2008",
    E2009 = "E2009",
    E2010 = "E2010",
    E2011 = "E2011",
    E2012 = "E2012",
    E2013 = "E2013",
    E2014 = "E2014",
    E2015 = "E2015",
    E2016 = "E2016",
    E2017 = "E2017",
    E2018 = "E2018",
    E2020 = "E2020",
    E2021 = "E2021",
    E3001 = "E3001",
    E3002 = "E3002",
    E3003 = "E3003",
    E3004 = "E3004",
    E3005 = "E3005",
    E3006 = "E3006",
    E3007 = "E3007",
    E3008 = "E3008",
    E3009 = "E3009",
    E3010 = "E3010",
    E4001 = "E4001",
    E4002 = "E4002",
    E4003 = "E4003",
    E4004 = "E4004",
    E4005 = "E4005",
    E4006 = "E4006",
    E4007 = "E4007",
    E4008 = "E4008",
    E4009 = "E4009",
    E4010 = "E4010",
    E4011 = "E4011",
    E4012 = "E4012",
    E4013 = "E4013",
    E4014 = "E4014",
    E4016 = "E4016",
    E4017 = "E4017",
    E4018 = "E4018",
    E4019 = "E4019",
    E4020 = "E4020",
    E4021 = "E4021",
    E4022 = "E4022",
    E4023 = "E4023",
    E4024 = "E4024",
    E4025 = "E4025",
    E4026 = "E4026",
    E4027 = "E4027",
    E4028 = "E4028",
    E4029 = "E4029",
    E4032 = "E4032",
    E4033 = "E4033",
    E4034 = "E4034",
    E4035 = "E4035",
    E4036 = "E4036",
    E4037 = "E4037",
    E4038 = "E4038",
    E4039 = "E4039",
    E4040 = "E4040",
    E4041 = "E4041",
    E4042 = "E4042",
    E4043 = "E4043",
    E5001 = "E5001",
    E5003 = "E5003",
    E5004 = "E5004",
    E5005 = "E5005",
    E5007 = "E5007",
    E5008 = "E5008",
    E5009 = "E5009",
    E5010 = "E5010",
    E5011 = "E5011",
    E5012 = "E5012",
    E5013 = "E5013",
    E5014 = "E5014",
    E5015 = "E5015",
    E5016 = "E5016",
    E5017 = "E5017",
    E5018 = "E5018",
    E5019 = "E5019",
    E5020 = "E5020",
    E5021 = "E5021",
    E5022 = "E5022",
    E5023 = "E5023",
    E5024 = "E5024",
    E5025 = "E5025",
    E5026 = "E5026",
    E5027 = "E5027",
    E5028 = "E5028",
    E5029 = "E5029",
    E6001 = "E6001",
    E6002 = "E6002",
    E6003 = "E6003",
    E6005 = "E6005",
    E6006 = "E6006",
    E6007 = "E6007",
    E6009 = "E6009",
    E6010 = "E6010",
    E6012 = "E6012",
    E6013 = "E6013",
    E6014 = "E6014",
    E6016 = "E6016",
    E6017 = "E6017",
    E6018 = "E6018",
    E6019 = "E6019",
    E6020 = "E6020",
    E7001 = "E7001",
    E7002 = "E7002",
    E7005 = "E7005",
    E7006 = "E7006",
    E7008 = "E7008",
    E7009 = "E7009",
    E7010 = "E7010",
    E7011 = "E7011",
    E8001 = "E8001",
    E8002 = "E8002",
    E8003 = "E8003",
    E8009 = "E8009",
    E8010 = "E8010",
    E8011 = "E8011",
    E8012 = "E8012",
    E8013 = "E8013",
    E8014 = "E8014",
    E8015 = "E8015",
    E8016 = "E8016",
    E8017 = "E8017",
    E9001 = "E9001",
    E9002 = "E9002",
    E9003 = "E9003",
    E9004 = "E9004",
    E9005 = "E9005",
    E9006 = "E9006",
    E9007 = "E9007",
    E9008 = "E9008",
    E9009 = "E9009",
    E9010 = "E9010",
    I1001 = "I1001",
    I1002 = "I1002",
    I1003 = "I1003",
    I1004 = "I1004",
    W1001 = "W1001",
    W1002 = "W1002",
    W1003 = "W1003",
    W1004 = "W1004",
    W2001 = "W2001",
    W2002 = "W2002",
    W3001 = "W3001",
    W3002 = "W3002",
    W3004 = "W3004",
}

#[cfg(test)]
mod tests {
    use super::*;

    fn well_formed(text: &str) -> bool {
        let bytes = text.as_bytes();
        bytes.len() == 5
            && matches!(bytes[0], b'E' | b'W' | b'I')
            && bytes[1..].iter().all(u8::is_ascii_digit)
    }

    #[test]
    fn every_code_has_the_agreed_shape() {
        for code in ALL {
            assert!(
                well_formed(code.text()),
                "код не по форме: {code}"
            );
        }
    }

    #[test]
    fn codes_are_unique() {
        for (i, code) in ALL.iter().enumerate() {
            for other in &ALL[i + 1..] {
                assert_ne!(code, other, "код повторён: {code}");
            }
        }
    }

    #[test]
    fn all_is_in_code_order() {
        for pair in ALL.windows(2) {
            assert!(
                pair[0] < pair[1],
                "{} после {}",
                pair[0],
                pair[1]
            );
        }
    }

    #[test]
    fn kind_follows_the_prefix() {
        assert!(E4001.is_error());
        assert!(!E4001.is_warning());
        assert!(I1001.is_internal());
        assert!(W1001.is_warning());
        assert!(!W1001.is_error());
    }
}
