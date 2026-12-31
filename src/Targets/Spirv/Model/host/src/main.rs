//! spvhost: runs a program of our SPIR-V target on one Vulkan driver, on Windows and on Linux. ../../impl.bend is its contract.
//!
//!   spvhost [--icd DRIVER.so] [--device NAME] [--groups K] [--turns N] [--rounds N:K,...] [--ms 20] [--max-pages N] [--stats]
//!     PROGRAM [INPUT] > OUTPUT
//! INPUT: a file with the input, or nothing. A response to a request is a line of standard input.
//! --groups: so many lanes in each dispatch. Without it, as many as the program offers work for (OFFER), up to what the device
//! allows, and one when it offers none. --turns: so many turns for each lane in each dispatch, and no aim at a time.
//! --rounds: the turns and the lanes of one dispatch after another, from the start again at the end of the list.
//! --stats: the last line of standard error is JSON.
//! It exits with 0 at the end, 3 when no response is left, 4 out of memory, 5 with no result, 6 when the device allows less than
//! the program or an option needs, 7 when the driver or its limits refuse the program, 1 for an error.
use spvmachine::gpu::{die, Gpu};
use spvmachine::machine::{Fault, Kind, Machine, Options, Round, Stop, MOST_GROUPS, MOST_TURNS, R};
use std::io::{BufRead, Read, Write};

struct Args { run: Options, framed: bool, files: Vec<String> }

/// The next response of standard input, or nothing at its end: the bytes after their number, or a line.
fn response(framed: bool) -> R<Option<Vec<u8>>> {
    let mut stdin = std::io::stdin().lock();
    if !framed {
        let mut l = String::new();
        let n = stdin.read_line(&mut l).map_err(|x| x.to_string())?;
        return Ok((n > 0).then(|| l.trim_end_matches(['\r', '\n']).as_bytes().to_vec()));
    }
    let (mut len, mut got) = ([0u8; 4], 0);
    while got < 4 {
        let k = stdin.read(&mut len[got..]).map_err(|x| x.to_string())?;
        if k == 0 { break }
        got += k;
    }
    if got == 0 { return Ok(None) }
    if got < 4 { return Err("short framed input length".into()) }
    let mut buf = vec![0u8; u32::from_le_bytes(len) as usize];
    stdin.read_exact(&mut buf).map_err(|x| x.to_string())?;
    Ok(Some(buf))
}

unsafe fn run(a: &Args) -> R<i32> {
    let read = |f: &String| std::fs::read(f).map_err(|x| format!("{f}: {x}"));
    let p = read(a.files.first().ok_or("no program")?)?;
    let mut input = Some(match a.files.get(1) { Some(f) => read(f)?, None => vec![] });
    // the process ends without the end of the machine, which some drivers do not come back from
    let mut m = std::mem::ManuallyDrop::new(Machine::load(Gpu::open(&a.run.icd, &a.run.device)?, &a.run, &p)?);
    let mut out = std::io::stdout().lock();
    let mut write = |tag: u8, bytes: &[u8]| -> R<()> {
        if a.framed { out.write_all(&[tag]).and_then(|_| out.write_all(&(bytes.len() as u32).to_le_bytes())).map_err(|x| x.to_string())? }
        out.write_all(bytes).map_err(|x| x.to_string())?;
        if !a.framed && tag == 3 { out.write_all(b"\n").map_err(|x| x.to_string())? }
        Ok(out.flush().map_err(|x| x.to_string())?)
    };
    let (end, code) = loop {
        match m.run(input.take().as_ref().map(|i| vec![i.as_slice()]))? {
            Stop::Want => match response(a.framed)? { None => break ("yield", 3), some => input = some },
            Stop::Request(q) => write(3, &q)?,
            Stop::Halt(b) => { write(2, &b)?; break ("halt", 0) }
            Stop::OutOfMemory => break ("out of memory", 4),
            Stop::NoResult => break ("no result", 5),
        }
    };
    if a.run.stats || end != "halt" { eprintln!("{}", m.report(end, a.run.stats)?) }
    Ok(code)
}

fn args() -> R<Args> {
    let mut a = Args { run: Options::default(), framed: false, files: vec![] };
    let mut it = std::env::args().skip(1);
    // a number from 1 to most
    let count = |what: &str, x: &str, most: u32| x.parse().ok().filter(|n| (1..=most).contains(n)).ok_or(format!("{what} takes 1 to {most}, not {x}"));
    while let Some(x) = it.next() {
        let mut v = || it.next().ok_or(format!("{x} takes a value"));
        match x.as_str() {
            "--icd" => a.run.icd = Some(v()?),
            "--device" => a.run.device = v()?,
            "--groups" => a.run.groups = Some(count("--groups", &v()?, MOST_GROUPS)?),
            "--turns" => a.run.turns = Some(count("--turns", &v()?, MOST_TURNS)?),
            "--rounds" => for r in v()?.split(',') {
                let (n, k) = r.split_once(':').ok_or(format!("--rounds takes turns:groups, not {r}"))?;
                a.run.rounds.push(Round { turns: count("--rounds", n, MOST_TURNS)?, groups: count("--rounds", k, MOST_GROUPS)? })
            },
            "--ms" => a.run.ms = v()?.parse::<f64>().map_err(|e| format!("--ms: {e}"))?.clamp(1.0, 200.0),
            "--max-pages" => a.run.max_pages = Some(v()?.parse().map_err(|e| format!("--max-pages: {e}"))?),
            "--stats" => a.run.stats = true,
            "--framed" => a.framed = true,
            _ => a.files.push(x),
        }
    }
    if !a.run.rounds.is_empty() && (a.run.turns.is_some() || a.run.groups.is_some()) { return Err("--rounds says the turns and the groups, so it goes without --turns and --groups".into()) }
    Ok(a)
}

/// The exit code of each fault.
fn code(f: &Fault) -> i32 { match f.kind { Kind::Limit => 6, Kind::Refused => 7, Kind::Error | Kind::Unsupported | Kind::Lost => 1 } }

fn main() {
    // an overlay or a capture layer must not stand between us and the driver
    std::env::set_var("VK_LOADER_LAYERS_DISABLE", "~implicit~");
    let code = match args().and_then(|a| unsafe { run(&a) }) { Ok(c) => c, Err(f) => { eprintln!("spvhost: {}", f.text); code(&f) } };
    std::io::stdout().flush().ok();
    die(code)
}
