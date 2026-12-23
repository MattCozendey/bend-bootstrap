# The hand-written head of src/Solver/Terms/proofs/reads.bend: the predicate and the laws of the log.
HEAD_TEXT = """import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../impl.bend as T
import ../live.bend as L
import ../machine.bend as M
import ./table.bend as Tb

# Reads: a run reads only what it logs
# ====================================
#
# The log of a run names each def whose body the run read (M.Log.body: an odd number) or whose
# type it read (M.Log.type: an even number). Two tables agree on a log when they have one entry
# at each def that the log names (Log.Agrees). run_same: a run of the machine gives the same
# result, with the same log, under each table that agrees with its own on the log that the run
# GAVE. log_grows: that log is the start log with reads of bodies put in front. The comparisons
# are in reads_conv.bend. The type checker is open: its statement is at the end of this file.

# The predicate
# -------------

# the def of a read: r is 2 * d for the type of d, and 2 * d + 1 for its body
def Read.def(r: Nat) -> Nat:
  match r:
    case 0n:
      0n
    case 1n:
      0n
    case 2n+p:
      1n+Read.def(p)

# the read is of a body
def Read.is_body(r: Nat) -> Bool:
  match r:
    case 0n:
      False{}
    case 1n:
      True{}
    case 2n+p:
      Read.is_body(p)

# the read is of the kind: of a body, or of a type
def Read.is(body: Bool, r: Nat) -> Bool:
  match body:
    case True{}:
      Read.is_body(r)
    case False{}:
      Bool.not(Read.is_body(r))

def Read.Agrees.if(on: Bool, t: M.Table<T.Tm>, u: M.Table<T.Tm>, d: Nat) -> Data:
  match on:
    case True{}:
      {M.Table.get(T.Tm, t, d) == M.Table.get(T.Tm, u, d) : Maybe<&2, T.Tm>}
    case False{}:
      Unit

# the tables t and u have one entry at the def of the read r, when r is a read of the kind
def Read.Agrees(body: Bool, t: M.Table<T.Tm>, u: M.Table<T.Tm>, +r: Nat) -> Data:
  Read.Agrees.if(Read.is(body, r), t, u, Read.def(r))

# two tables agree on a log: they have one entry at the def of each read of the kind that the
# log has. With body as True, t and u are tables of bodies, and the log's odd numbers count;
# with False, they are tables of types, and the even numbers count
def Log.Agrees(body: Bool, t: M.Table<T.Tm>, u: M.Table<T.Tm>, log: List<&2, Nat>) -> Data:
  match log:
    case Nil{}:
      Unit
    case Con{r, rest}:
      Sigma<&2, &2, Read.Agrees(body, t, u, r), _ => Log.Agrees(body, t, u, rest)>

# the log with each read of rs put in front, the first one first
def Log.puts(rs: List<&2, Nat>, log: List<&2, Nat>) -> List<&2, Nat>:
  match rs:
    case Nil{}:
      log
    case Con{r, rest}:
      Log.puts(rest, M.Log.put(log, r))

# the log with a read of the body of each def of ds put in front, the first one first
def Log.bodies(ds: List<&2, Nat>, log: List<&2, Nat>) -> List<&2, Nat>:
  match ds:
    case Nil{}:
      log
    case Con{d, rest}:
      Log.bodies(rest, M.Log.put(log, M.Log.body(d)))

# a read of the body of each def of ds
def Reads.bodies(ds: List<&2, Nat>) -> List<&2, Nat>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{M.Log.body(d), Reads.bodies(rest)}

# the log to is the log from with reads put in front
def Log.Grows(from: List<&2, Nat>, to: List<&2, Nat>) -> Data:
  Sigma<&2, &2, List<&2, Nat>, rs => {to == Log.puts(rs, from) : List<&2, Nat>}>

# the log to is the log from with reads of bodies put in front
def Log.Runs(from: List<&2, Nat>, to: List<&2, Nat>) -> Data:
  Sigma<&2, &2, List<&2, Nat>, ds => {to == Log.bodies(ds, from) : List<&2, Nat>}>

# Reads as numbers
# ----------------

def add_succ(a: Nat, -b: Nat) -> {1n+Nat.add(a, b) == Nat.add(a, 1n+b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, b) : {2n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

# the def of a read of the type of d is d
def type_def(+d: Nat) -> {Read.def(M.Log.type(d)) == d : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, Nat.add(p, 0n)) : {Read.def(1n+_) == 1n+p : Nat}
      %type_def(p) : {1n+Read.def(M.Log.type(p)) == 1n+_ : Nat}
      {==}

# a read of a type is no read of a body
def type_kind(+d: Nat) -> {Read.is_body(M.Log.type(d)) == False{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, Nat.add(p, 0n)) : {Read.is_body(1n+_) == False{} : Bool}
      type_kind(p)

# the def of a read of the body of d is d
def body_def(+d: Nat) -> {Read.def(M.Log.body(d)) == d : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, Nat.add(p, 0n)) : {Read.def(2n+_) == 1n+p : Nat}
      %body_def(p) : {1n+Read.def(M.Log.body(p)) == 1n+_ : Nat}
      {==}

def body_kind(+d: Nat) -> {Read.is_body(M.Log.body(d)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, Nat.add(p, 0n)) : {Read.is_body(2n+_) == True{} : Bool}
      body_kind(p)

# Agreement
# ---------

def agrees_cast(-body: Bool, -t: M.Table<T.Tm>, -u: M.Table<T.Tm>, -a: List<&2, Nat>, -b: List<&2, Nat>, e: {a == b : List<&2, Nat>}, h: Log.Agrees(body, t, u, a)) -> Log.Agrees(body, t, u, b):
  %e : Log.Agrees(body, t, u, _)
  h

def read_cast(-body: Bool, -t: M.Table<T.Tm>, -u: M.Table<T.Tm>, -r: Nat, -s: Nat, e: {r == s : Nat}, h: Read.Agrees(body, t, u, r)) -> Read.Agrees(body, t, u, s):
  %e : Read.Agrees(body, t, u, _)
  h

def agrees_head(-body: Bool, -t: M.Table<T.Tm>, -u: M.Table<T.Tm>, -r: Nat, -rest: List<&2, Nat>, h: Log.Agrees(body, t, u, Con{r, rest})) -> Read.Agrees(body, t, u, r):
  match h:
    case (x, _):
      x

def agrees_tail(-body: Bool, -t: M.Table<T.Tm>, -u: M.Table<T.Tm>, -r: Nat, -rest: List<&2, Nat>, h: Log.Agrees(body, t, u, Con{r, rest})) -> Log.Agrees(body, t, u, rest):
  match h:
    case (_, y):
      y

def put_agrees.if(-body: Bool, -t: M.Table<T.Tm>, -u: M.Table<T.Tm>, same: Bool, +s: Nat, -rest: List<&2, Nat>, +r: Nat, e: {Nat.is_eq(s, r) == same : Bool}, h: Log.Agrees(body, t, u, M.Log.put.if(same, r, Con{s, rest}))) -> Log.Agrees(body, t, u, Con{r, Con{s, rest}}):
  match same:
    case True{}:
      match h:
        case (+x, y):
          (read_cast(body, t, u, s, r, Tb.eq_true(s, r, e), x), (x, y))
    case False{}:
      h

# tables that agree on a log with a read put in front agree on the read, and on the log
def put_agrees(-body: Bool, -t: M.Table<T.Tm>, -u: M.Table<T.Tm>, log: List<&2, Nat>, +r: Nat, h: Log.Agrees(body, t, u, M.Log.put(log, r))) -> Log.Agrees(body, t, u, Con{r, log}):
  match log:
    case Nil{}:
      h
    case Con{+s, rest}:
      put_agrees.if(body, t, u, Nat.is_eq(s, r), s, rest, r, {==}, h)

# tables that agree on a log with reads put in front agree on the log
def puts_agrees(-body: Bool, -t: M.Table<T.Tm>, -u: M.Table<T.Tm>, rs: List<&2, Nat>, +log: List<&2, Nat>, h: Log.Agrees(body, t, u, Log.puts(rs, log))) -> Log.Agrees(body, t, u, log):
  match rs:
    case Nil{}:
      h
    case Con{+r, rest}:
      agrees_tail(body, t, u, r, log, put_agrees(body, t, u, log, r, puts_agrees(body, t, u, rest, M.Log.put(log, r), h)))

# tables that agree on a log agree on each log that it grew from
def grows_agrees(-body: Bool, -t: M.Table<T.Tm>, -u: M.Table<T.Tm>, +from: List<&2, Nat>, -to: List<&2, Nat>, g: Log.Grows(from, to), h: Log.Agrees(body, t, u, to)) -> Log.Agrees(body, t, u, from):
  match g:
    case (rs, e):
      puts_agrees(body, t, u, rs, from, agrees_cast(body, t, u, to, Log.puts(rs, from), e, h))

# tables of bodies that agree on a log with a read of the body of d in front have one body at d
def body_agrees(-t: M.Table<T.Tm>, -u: M.Table<T.Tm>, log: List<&2, Nat>, +d: Nat, h: Log.Agrees(True{}, t, u, M.Log.put(log, M.Log.body(d)))) -> {M.Table.get(T.Tm, t, d) == M.Table.get(T.Tm, u, d) : Maybe<&2, T.Tm>}:
  %body_kind(d) : Read.Agrees.if(_, t, u, d)
  %body_def(d) : Read.Agrees.if(Read.is_body(M.Log.body(d)), t, u, _)
  agrees_head(True{}, t, u, M.Log.body(d), log, put_agrees(True{}, t, u, log, M.Log.body(d), h))

# tables of types that agree on a log with a read of the type of d in front have one type at d
def type_agrees(-t: M.Table<T.Tm>, -u: M.Table<T.Tm>, log: List<&2, Nat>, +d: Nat, h: Log.Agrees(False{}, t, u, M.Log.put(log, M.Log.type(d)))) -> {M.Table.get(T.Tm, t, d) == M.Table.get(T.Tm, u, d) : Maybe<&2, T.Tm>}:
  %type_kind(d) : Read.Agrees.if(Bool.not(_), t, u, d)
  %type_def(d) : Read.Agrees.if(Bool.not(Read.is_body(M.Log.type(d))), t, u, _)
  agrees_head(False{}, t, u, M.Log.type(d), log, put_agrees(False{}, t, u, log, M.Log.type(d), h))

# Growth
# ------

def grows_refl(-log: List<&2, Nat>) -> Log.Grows(log, log):
  (Nil{}, {==})

def puts_puts(rs: List<&2, Nat>, -log: List<&2, Nat>, -ss: List<&2, Nat>) -> {Log.puts(ss, Log.puts(rs, log)) == Log.puts(List.append(&2, Nat, rs, ss), log) : List<&2, Nat>}:
  match rs:
    case Nil{}:
      {==}
    case Con{r, rest}:
      puts_puts(rest, M.Log.put(log, r), ss)

def grows_trans.eq(-from: List<&2, Nat>, -mid: List<&2, Nat>, -to: List<&2, Nat>, rs: List<&2, Nat>, -ss: List<&2, Nat>, e1: {mid == Log.puts(rs, from) : List<&2, Nat>}, e2: {to == Log.puts(ss, mid) : List<&2, Nat>}) -> {to == Log.puts(List.append(&2, Nat, rs, ss), from) : List<&2, Nat>}:
  %puts_puts(rs, from, ss) : {to == _ : List<&2, Nat>}
  %e1 : {to == Log.puts(ss, _) : List<&2, Nat>}
  e2

def grows_trans(-from: List<&2, Nat>, -mid: List<&2, Nat>, -to: List<&2, Nat>, a: Log.Grows(from, mid), b: Log.Grows(mid, to)) -> Log.Grows(from, to):
  match a b:
    case Tuple{+rs, e1} Tuple{+ss, e2}:
      (List.append(&2, Nat, rs, ss), grows_trans.eq(from, mid, to, rs, ss, e1, e2))

def runs_refl(-log: List<&2, Nat>) -> Log.Runs(log, log):
  (Nil{}, {==})

def bodies_bodies(ds: List<&2, Nat>, -log: List<&2, Nat>, -es: List<&2, Nat>) -> {Log.bodies(es, Log.bodies(ds, log)) == Log.bodies(List.append(&2, Nat, ds, es), log) : List<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{d, rest}:
      bodies_bodies(rest, M.Log.put(log, M.Log.body(d)), es)

def runs_trans.eq(-from: List<&2, Nat>, -mid: List<&2, Nat>, -to: List<&2, Nat>, ds: List<&2, Nat>, -es: List<&2, Nat>, e1: {mid == Log.bodies(ds, from) : List<&2, Nat>}, e2: {to == Log.bodies(es, mid) : List<&2, Nat>}) -> {to == Log.bodies(List.append(&2, Nat, ds, es), from) : List<&2, Nat>}:
  %bodies_bodies(ds, from, es) : {to == _ : List<&2, Nat>}
  %e1 : {to == Log.bodies(es, _) : List<&2, Nat>}
  e2

def runs_trans(-from: List<&2, Nat>, -mid: List<&2, Nat>, -to: List<&2, Nat>, a: Log.Runs(from, mid), b: Log.Runs(mid, to)) -> Log.Runs(from, to):
  match a b:
    case Tuple{+ds, e1} Tuple{+es, e2}:
      (List.append(&2, Nat, ds, es), runs_trans.eq(from, mid, to, ds, es, e1, e2))

# a log with a read of a body in front runs on from the log
def runs_put(-log: List<&2, Nat>, d: Nat, -to: List<&2, Nat>, a: Log.Runs(M.Log.put(log, M.Log.body(d)), to)) -> Log.Runs(log, to):
  match a:
    case (ds, e):
      (Con{d, ds}, e)

def bodies_puts(ds: List<&2, Nat>, -log: List<&2, Nat>) -> {Log.bodies(ds, log) == Log.puts(Reads.bodies(ds), log) : List<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{d, rest}:
      bodies_puts(rest, M.Log.put(log, M.Log.body(d)))

def runs_grows.eq(-from: List<&2, Nat>, -to: List<&2, Nat>, ds: List<&2, Nat>, e: {to == Log.bodies(ds, from) : List<&2, Nat>}) -> {to == Log.puts(Reads.bodies(ds), from) : List<&2, Nat>}:
  %bodies_puts(ds, from) : {to == _ : List<&2, Nat>}
  e

# reads of bodies are reads
def runs_grows(-from: List<&2, Nat>, -to: List<&2, Nat>, a: Log.Runs(from, to)) -> Log.Grows(from, to):
  match a:
    case (+ds, e):
      (Reads.bodies(ds), runs_grows.eq(from, to, ds, e))

# a log with a read in front grows from the log
def grows_put(-log: List<&2, Nat>, r: Nat, -to: List<&2, Nat>, a: Log.Grows(M.Log.put(log, r), to)) -> Log.Grows(log, to):
  match a:
    case (rs, e):
      (Con{r, rs}, e)

# tables that agree on a log agree on each log that it ran on from
def runs_agrees(-body: Bool, -t: M.Table<T.Tm>, -u: M.Table<T.Tm>, +from: List<&2, Nat>, -to: List<&2, Nat>, g: Log.Runs(from, to), h: Log.Agrees(body, t, u, to)) -> Log.Agrees(body, t, u, from):
  grows_agrees(body, t, u, from, to, runs_grows(from, to, g), h)
"""
