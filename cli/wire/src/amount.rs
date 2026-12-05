use basalt_base::Error;

fn hex(text: &str) -> Option<[u8; 32]> {
    if text.len() != 64 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(out)
}

fn digits(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit())
}

/// `value` as a refusal shows it: characters other than printable ASCII as `?`, cut to 61 characters and
/// `...` when longer than 64.
pub fn shown(value: &str) -> String {
    let safe: Vec<char> = value
        .chars()
        .map(|c| {
            if c == ' ' || c.is_ascii_graphic() {
                c
            } else {
                '?'
            }
        })
        .collect();
    if safe.len() > 64 {
        safe[..61].iter().collect::<String>() + "..."
    } else {
        safe.into_iter().collect()
    }
}

/// Exactly 64 hex digits as 32 bytes.
pub fn hex32(value: &str) -> Result<[u8; 32], Error> {
    hex(value).ok_or_else(|| Error::Invalid(format!("{} is not 64 hex digits.", shown(value))))
}

/// A recipient given as 64 hex digits or a base58 address.
pub fn recipient_address(value: &str) -> Result<[u8; 32], Error> {
    if let Some(bytes) = hex(value) {
        return Ok(bytes);
    }
    let mut bytes = [0u8; 32];
    match bs58::decode(value).onto(&mut bytes) {
        Ok(32) if value.len() <= 44 => Ok(bytes),
        _ => Err(Error::Invalid(format!(
            "{} is not a Solana address.",
            shown(value)
        ))),
    }
}

/// An unsigned 64-bit decimal integer.
pub fn uint64(value: &str) -> Result<u64, Error> {
    if !digits(value) {
        return Err(Error::Invalid(format!(
            "{} is not a whole number. Enter digits only, such as 1000.",
            shown(value)
        )));
    }
    let trimmed = value.trim_start_matches('0');
    let trimmed = if trimmed.is_empty() { "0" } else { trimmed };
    if trimmed.len() > 20 {
        return Err(Error::Invalid(format!("{} is too large.", shown(value))));
    }
    trimmed
        .parse()
        .map_err(|_| Error::Invalid(format!("{} is too large.", shown(value))))
}

/// `RECIPIENT:LAMPORTS` with a positive amount.
pub fn payment(value: &str) -> Result<([u8; 32], u64), Error> {
    let Some((recipient, amount)) = value.split_once(':') else {
        return Err(Error::Invalid(format!(
            "{} is not a payment. Write it as RECIPIENT:LAMPORTS.",
            shown(value)
        )));
    };
    let amount = positive_amount(amount)?;
    Ok((recipient_address(recipient)?, amount))
}

/// A positive unsigned 64-bit integer.
pub fn positive_amount(value: &str) -> Result<u64, Error> {
    positive(value, "Enter a whole number of lamports, such as 250000.")
}

fn positive(value: &str, refusal: &str) -> Result<u64, Error> {
    match uint64(value)? {
        0 => Err(Error::Invalid(refusal.to_string())),
        amount => Ok(amount),
    }
}

/// Base units shown with `decimals` places, trailing zeros removed.
pub fn display_amount(amount: u64, decimals: u8) -> String {
    let decimals = decimals as usize;
    if decimals == 0 {
        return amount.to_string();
    }
    let digits = format!("{amount:0>width$}", width = decimals + 1);
    let (whole, fraction) = digits.split_at(digits.len() - decimals);
    format!("{whole}.{fraction}")
        .trim_end_matches('0')
        .trim_end_matches('.')
        .to_string()
}

/// An amount typed by the user, in base units.
pub fn send_amount(value: &str, decimals: u8, raw: bool) -> Result<u64, Error> {
    const REFUSAL: &str = "Enter a positive amount, such as 0.25.";
    let refused = |error: Error| match error {
        Error::Invalid(text) if text == REFUSAL => Error::Refused(text),
        other => other,
    };
    if raw {
        return positive(value, REFUSAL).map_err(refused);
    }
    let (whole, fraction) = value.split_once('.').unwrap_or((value, ""));
    let shape = match value.split_once('.') {
        None => digits(whole),
        Some(_) => (whole.is_empty() || digits(whole)) && digits(fraction),
    };
    if !shape {
        return Err(Error::Refused(REFUSAL.to_string()));
    }
    let fraction = fraction.trim_end_matches('0');
    if fraction.len() > decimals as usize {
        return Err(Error::Refused(format!(
            "This asset supports at most {decimals} decimal places."
        )));
    }
    let text = format!("{whole}{fraction:0<width$}", width = decimals as usize);
    positive(if text.is_empty() { "0" } else { &text }, REFUSAL).map_err(refused)
}

fn grouped(amount: u64) -> String {
    let digits = amount.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// Lamports shown in SOL and lamports.
pub fn describe_sol(amount: u64) -> String {
    format!(
        "{} SOL ({} lamports)",
        display_amount(amount, 9),
        grouped(amount)
    )
}

/// Token base units shown with their decimals.
pub fn describe_token(amount: u64, decimals: u8) -> String {
    format!(
        "{} ({} base units)",
        display_amount(amount, decimals),
        grouped(amount)
    )
}

#[cfg(test)]
mod shown_tests {
    use super::*;

    #[test]
    fn refusals_show_typed_values_bounded_and_printable() {
        let text = |value: &str| recipient_address(value).unwrap_err().to_string();
        assert!(text("a\x1b[2Jb").contains("a?[2Jb is not a Solana address."));
        let long = text(&"x".repeat(5000));
        assert!(long.contains(&format!("{}... is not a Solana address.", "x".repeat(61))));
        assert!(!long.contains(&"x".repeat(62)));
    }
}
