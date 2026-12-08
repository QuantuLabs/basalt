//! The command line, its help texts and its argument errors, as the Python client prints them.

use basalt_wire::{hex32, payment, positive_amount, recipient_address, uint64};
use std::collections::BTreeMap;

/// Names of the commands, in help order.
pub const COMMANDS: [&str; 12] = [
    "new",
    "address",
    "assets",
    "keygen",
    "send",
    "reclaim",
    "close-token",
    "sign",
    "plan",
    "claim",
    "encrypt",
    "decrypt",
];

/// One parsed value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Flag,
    Text(String),
    Bytes([u8; 32]),
    Number(u64),
    Payments(Vec<([u8; 32], u64)>),
}

/// The parsed command line.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Args {
    pub command: String,
    pub values: BTreeMap<&'static str, Value>,
    /// The wallet and fee addresses on the session screen; set only by the session.
    pub expect: Option<(String, Option<String>)>,
}

impl Args {
    /// Whether a flag was given.
    pub fn flag(&self, dest: &str) -> bool {
        self.values.contains_key(dest)
    }
    /// A text value.
    pub fn text(&self, dest: &str) -> Option<&str> {
        match self.values.get(dest) {
            Some(Value::Text(text)) => Some(text),
            _ => None,
        }
    }
    /// A 32-byte value.
    pub fn bytes(&self, dest: &str) -> Option<[u8; 32]> {
        match self.values.get(dest) {
            Some(Value::Bytes(bytes)) => Some(*bytes),
            _ => None,
        }
    }
    /// A number value.
    pub fn number(&self, dest: &str) -> Option<u64> {
        match self.values.get(dest) {
            Some(Value::Number(number)) => Some(*number),
            _ => None,
        }
    }
    /// The `--pay` payments, empty when none.
    pub fn payments(&self) -> Vec<([u8; 32], u64)> {
        match self.values.get("pay") {
            Some(Value::Payments(list)) => list.clone(),
            _ => Vec::new(),
        }
    }
}

/// What the parser decided.
#[derive(Debug, PartialEq, Eq)]
pub enum Parsed {
    Run(Args),
    /// Text for standard output, exit code 0.
    Help(&'static str),
    /// Text for standard error, exit code 2.
    Usage(String),
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Flag,
    Text,
    Address,
    Number,
    Hex,
    Pay,
    Positive,
    Slot,
}

struct Spec {
    names: &'static [&'static str],
    dest: &'static str,
    kind: Kind,
    required: bool,
    group: u8,
}

const fn opt(names: &'static [&'static str], dest: &'static str, kind: Kind) -> Spec {
    Spec {
        names,
        dest,
        kind,
        required: false,
        group: 0,
    }
}

const fn req(names: &'static [&'static str], dest: &'static str, kind: Kind) -> Spec {
    Spec {
        names,
        dest,
        kind,
        required: true,
        group: 0,
    }
}

const fn grouped(
    names: &'static [&'static str],
    dest: &'static str,
    kind: Kind,
    group: u8,
) -> Spec {
    Spec {
        names,
        dest,
        kind,
        required: false,
        group,
    }
}

const SHARED: [Spec; 7] = [
    opt(&["--local"], "local", Kind::Flag),
    opt(&["--devnet"], "devnet", Kind::Flag),
    opt(&["--verbose"], "verbose", Kind::Flag),
    opt(&["--key"], "key", Kind::Text),
    opt(&["--fees"], "fees", Kind::Text),
    opt(&["--network"], "network", Kind::Text),
    opt(&["--rpc"], "rpc", Kind::Text),
];

const PASSWORD: Spec = opt(&["--password-stdin"], "password_stdin", Kind::Flag);

const ENCRYPT: Spec = opt(&["--encrypt"], "encrypt", Kind::Flag);

const ALL: Spec = opt(&["--all"], "all", Kind::Flag);

const SENDS: [Spec; 2] = [
    opt(&["--yes"], "yes", Kind::Flag),
    opt(&["--priority-fee"], "priority_fee", Kind::Number),
];

const SEND: [Spec; 4] = [
    grouped(&["--token"], "token", Kind::Address, 1),
    grouped(&["--asset"], "asset", Kind::Address, 1),
    opt(&["--collection"], "collection", Kind::Address),
    opt(&["--raw"], "raw", Kind::Flag),
];

const OFFLINE: [Spec; 3] = [
    opt(&["--domain"], "domain", Kind::Hex),
    opt(&["--program"], "program", Kind::Hex),
    opt(&["--vault"], "vault", Kind::Hex),
];

const SIGN: [Spec; 5] = [
    req(&["--request", "--nonce"], "request", Kind::Number),
    req(&["--expires", "--expiry-slot"], "expires", Kind::Slot),
    req(&["--sponsor"], "sponsor", Kind::Address),
    req(&["--recipient"], "recipient", Kind::Address),
    req(&["--amount"], "amount", Kind::Positive),
];

const PLAN: [Spec; 5] = [
    opt(&["--request", "--nonce"], "request", Kind::Number),
    opt(&["--expires", "--expiry-slot"], "expires", Kind::Slot),
    opt(&["--sponsor"], "sponsor", Kind::Address),
    grouped(&["--pay"], "pay", Kind::Pay, 2),
    grouped(&["--cancel"], "cancel", Kind::Flag, 2),
];

const CLAIM: [Spec; 3] = [
    req(&["--request"], "request", Kind::Number),
    req(&["--next"], "next", Kind::Hex),
    opt(&["--wallet"], "wallet", Kind::Address),
];

struct Positional {
    name: &'static str,
    dest: &'static str,
    kind: Kind,
    required: bool,
}

const fn pos(name: &'static str, dest: &'static str, kind: Kind, required: bool) -> Positional {
    Positional {
        name,
        dest,
        kind,
        required,
    }
}

/// The help text of a command, or of the whole client for `None`.
pub fn help(command: Option<&str>) -> &'static str {
    match command {
        None => include_str!("help/basalt.txt"),
        Some("new") => include_str!("help/new.txt"),
        Some("address") => include_str!("help/address.txt"),
        Some("assets") => include_str!("help/assets.txt"),
        Some("keygen") => include_str!("help/keygen.txt"),
        Some("send") => include_str!("help/send.txt"),
        Some("reclaim") => include_str!("help/reclaim.txt"),
        Some("close-token") => include_str!("help/close-token.txt"),
        Some("sign") => include_str!("help/sign.txt"),
        Some("plan") => include_str!("help/plan.txt"),
        Some("import") => include_str!("help/import.txt"),
        Some("encrypt") => include_str!("help/encrypt.txt"),
        Some("decrypt") => include_str!("help/decrypt.txt"),
        Some(_) => include_str!("help/claim.txt"),
    }
}

fn usage(command: Option<&str>, message: &str) -> String {
    let text = help(command);
    let head = &text[..text.find("\n\n").map_or(text.len(), |end| end + 1)];
    let prog = command.map_or("basalt".to_string(), |name| format!("basalt {name}"));
    format!("{head}{prog}: error: {message}\n")
}

fn specs(command: &str) -> (Vec<&'static Spec>, Vec<Positional>) {
    let mut options: Vec<&Spec> = SHARED.iter().collect();
    let sends = matches!(
        command,
        "send" | "reclaim" | "close-token" | "plan" | "claim"
    );
    if sends {
        options.extend(SENDS.iter());
    }
    if matches!(
        command,
        "send" | "close-token" | "plan" | "sign" | "new" | "import" | "encrypt" | "decrypt"
    ) {
        options.push(&PASSWORD);
    }
    let positionals = match command {
        "send" => {
            options.extend(SEND.iter());
            vec![
                pos("RECIPIENT", "recipient", Kind::Text, true),
                pos("AMOUNT", "amount", Kind::Text, false),
            ]
        }
        "reclaim" => vec![
            pos("WALLET", "wallet", Kind::Address, false),
            pos("REQUEST", "request", Kind::Number, false),
        ],
        "close-token" => vec![pos("MINT", "token", Kind::Address, true)],
        "sign" => {
            options.extend(SIGN[..3].iter());
            options.extend(OFFLINE.iter());
            options.extend(SIGN[3..].iter());
            vec![]
        }
        "plan" => {
            options.extend(PLAN[..3].iter());
            options.extend(OFFLINE.iter());
            options.extend(PLAN[3..].iter());
            vec![]
        }
        "claim" => {
            options.extend(CLAIM.iter());
            vec![
                pos("recipient", "recipient", Kind::Address, true),
                pos("LAMPORTS", "amount", Kind::Positive, true),
            ]
        }
        "import" => vec![
            pos("PATH", "path", Kind::Text, true),
            pos("PATH", "path2", Kind::Text, false),
        ],
        "assets" => {
            options.push(&ALL);
            vec![]
        }
        "new" => {
            options.push(&ENCRYPT);
            vec![]
        }
        _ => vec![],
    };
    (options, positionals)
}

fn convert(kind: Kind, text: &str) -> Result<Value, String> {
    let error = |e: basalt_base::Error| e.to_string();
    Ok(match kind {
        Kind::Flag | Kind::Text => Value::Text(text.to_string()),
        Kind::Address => Value::Bytes(recipient_address(text).map_err(error)?),
        Kind::Hex => Value::Bytes(hex32(text).map_err(error)?),
        Kind::Number => Value::Number(uint64(text).map_err(error)?),
        Kind::Slot => match uint64(text).map_err(error)? {
            slot if slot > basalt_flow::pending::NUMBER_LIMIT => {
                return Err(format!("{text} is too large."))
            }
            slot => Value::Number(slot),
        },
        Kind::Positive => Value::Number(positive_amount(text).map_err(error)?),
        Kind::Pay => Value::Payments(vec![payment(text).map_err(error)?]),
    })
}

fn negative_number(token: &str) -> bool {
    let Some(rest) = token.strip_prefix('-') else {
        return false;
    };
    let all_digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    all_digits(rest)
        || rest.split_once('.').is_some_and(|(whole, part)| {
            (whole.is_empty() || all_digits(whole)) && all_digits(part)
        })
}

fn is_option(token: &str) -> bool {
    token.starts_with('-') && token != "-" && !negative_number(token)
}

struct Level<'a> {
    command: Option<&'a str>,
    options: Vec<&'static Spec>,
    positionals: Vec<Positional>,
}

impl Level<'_> {
    fn fail(&self, message: String) -> Parsed {
        Parsed::Usage(usage(self.command, &message))
    }
}

/// Parses the arguments after the program name.
pub fn parse(argv: &[String]) -> Parsed {
    let top = Level {
        command: None,
        options: SHARED.iter().collect(),
        positionals: vec![],
    };
    let mut args = Args::default();
    let mut extras = Vec::new();
    let mut index = 0;
    let command = loop {
        let Some(token) = argv.get(index) else {
            return top.fail("the following arguments are required: command".into());
        };
        if is_option(token) && token != "--" {
            match option(&top, argv, &mut index, &mut args, &mut extras) {
                Ok(Some(done)) => return done,
                Ok(None) => continue,
                Err(message) => return top.fail(message),
            }
        }
        index += 1;
        if token == "--" {
            continue;
        }
        match COMMANDS
            .iter()
            .chain(&["import"])
            .find(|name| *name == token)
        {
            Some(name) => break *name,
            None => {
                return top.fail(format!(
                    "argument command: invalid choice: '{}' (choose from {})",
                    basalt_wire::shown(token),
                    COMMANDS.join(", ")
                ))
            }
        }
    };
    args.command = command.to_string();
    let (options, positionals) = specs(command);
    let level = Level {
        command: Some(command),
        options,
        positionals,
    };
    let mut taken = 0;
    let mut literal = false;
    while let Some(token) = argv.get(index) {
        if !literal && token == "--" {
            literal = true;
            index += 1;
            continue;
        }
        if !literal && is_option(token) {
            match option(&level, argv, &mut index, &mut args, &mut extras) {
                Ok(Some(done)) => return done,
                Ok(None) => continue,
                Err(message) => return level.fail(message),
            }
        }
        index += 1;
        match level.positionals.get(taken) {
            Some(spec) => {
                taken += 1;
                match convert(spec.kind, token) {
                    Ok(value) => {
                        args.values.insert(spec.dest, value);
                    }
                    Err(message) => {
                        return level.fail(format!("argument {}: {message}", spec.name))
                    }
                }
            }
            None => extras.push(token.clone()),
        }
    }
    let mut missing: Vec<&str> = Vec::new();
    for spec in &level.options {
        if spec.required && !args.values.contains_key(spec.dest) {
            missing.push(spec_name(spec));
        }
    }
    let first_option = missing.len();
    for spec in level.positionals.iter().filter(|spec| spec.required) {
        if !args.values.contains_key(spec.dest) {
            missing.push(spec.name);
        }
    }
    missing.rotate_left(first_option);
    if !missing.is_empty() {
        return level.fail(format!(
            "the following arguments are required: {}",
            missing.join(", ")
        ));
    }
    if command == "plan" && !args.values.contains_key("pay") && !args.values.contains_key("cancel")
    {
        return level.fail("one of the arguments --pay --cancel is required".into());
    }
    if !extras.is_empty() {
        return top.fail(format!(
            "unrecognized arguments: {}",
            basalt_wire::shown(&extras.join(" "))
        ));
    }
    Parsed::Run(args)
}

fn spec_name(spec: &Spec) -> &'static str {
    match spec.names {
        ["--request", "--nonce"] => "--request/--nonce",
        ["--expires", "--expiry-slot"] => "--expires/--expiry-slot",
        names => names[0],
    }
}

fn option(
    level: &Level,
    argv: &[String],
    index: &mut usize,
    args: &mut Args,
    extras: &mut Vec<String>,
) -> Result<Option<Parsed>, String> {
    let token = &argv[*index];
    *index += 1;
    if token == "-h" || token == "--help" {
        return Ok(Some(Parsed::Help(help(level.command))));
    }
    let (name, inline) = match token.split_once('=') {
        Some((name, value)) if token.starts_with("--") => (name, Some(value)),
        _ => (token.as_str(), None),
    };
    let Some(spec) = level.options.iter().find(|spec| spec.names.contains(&name)) else {
        extras.push(token.clone());
        return Ok(None);
    };
    let label = spec_name(spec);
    let value = if spec.kind == Kind::Flag {
        if inline.is_some() && spec.dest == "password_stdin" {
            return Err(
                "--password-stdin takes no value: the password is read from standard input."
                    .into(),
            );
        }
        if let Some(value) = inline {
            return Err(format!(
                "argument {label}: ignored explicit argument '{value}'"
            ));
        }
        Value::Flag
    } else {
        let text = match inline {
            Some(value) => value.to_string(),
            None => match argv.get(*index) {
                Some(next) if !is_option(next) => {
                    *index += 1;
                    next.clone()
                }
                _ => return Err(format!("argument {label}: expected one argument")),
            },
        };
        convert(spec.kind, &text).map_err(|message| format!("argument {label}: {message}"))?
    };
    if spec.group != 0 {
        let other = level.options.iter().find(|o| {
            o.group == spec.group && o.dest != spec.dest && args.values.contains_key(o.dest)
        });
        if let Some(other) = other {
            return Err(format!(
                "argument {label}: not allowed with argument {}",
                spec_name(other)
            ));
        }
    }
    match (value, args.values.get_mut(spec.dest)) {
        (Value::Payments(new), Some(Value::Payments(list))) => list.extend(new),
        (value, _) => {
            args.values.insert(spec.dest, value);
        }
    }
    Ok(None)
}
