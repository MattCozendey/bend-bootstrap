import Base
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

# The run
# -------

# the log of a run is its start log with reads of bodies put in front
def log_grows(n: Nat, +tb: M.Table<T.Tm>, mode: M.Mode, k: List<&2, M.Frame>, +log: List<&2, Nat>) -> Log.Runs(log, M.Ran.log(M.Machine.run(n, tb, mode, k, log))):
  match n mode k:
    case 0n _ _:
      runs_refl(log)
    case 1n+p M.Mode.push{frame, then} k:
      log_grows(p, tb, then, Con{frame, k}, log)
    case 1n+p M.Mode.eval{T.Tm.Var{+ti}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Env.at(env, ti)}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Ref{+td}, +env} +k:
      runs_put(log, td, M.Ran.log(M.Machine.run(p, tb, M.Mode.of_def(M.Table.get(T.Tm, tb, td), td, Nil{}), k, M.Log.put(log, M.Log.body(td)))), log_grows(p, tb, M.Mode.of_def(M.Table.get(T.Tm, tb, td), td, Nil{}), k, M.Log.put(log, M.Log.body(td))))
    case 1n+p M.Mode.eval{T.Tm.Out{+tj}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Out{tj}, Nil{}}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Ann{+tx, +tA}, +env} +k:
      log_grows(p, tb, M.Mode.eval{tx, env}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Let{+tq, +tv, +tf}, +env} +k:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(tq), tv, env, M.Frame.let{tf, env}, M.Mode.eval{tf, Con{M.Val.Lazy{tv, env}, env}}), k, log)
    case 1n+p M.Mode.eval{T.Tm.Typ{+tq}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Typ{M.Val.Lazy{tq, env}}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Min{+ta, +tb2}, +env} +k:
      log_grows(p, tb, M.Mode.eval{ta, env}, Con{M.Frame.min_a{tb2, env}, k}, log)
    case 1n+p M.Mode.eval{T.Tm.All{+tq, +tA, +tB}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.All{tq, M.Val.Lazy{tA, env}, tB, env}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Lam{+tq, +tf}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Lam{tq, tf, env}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.App{+tq, +tf, +tx}, +env} +k:
      log_grows(p, tb, M.Mode.eval{tf, env}, Con{M.Frame.arg{tq, tx, env}, k}, log)
    case 1n+p M.Mode.eval{T.Tm.Sig{+tq, +tA, +tB}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Sig{tq, M.Val.Lazy{tA, env}, tB, env}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Tup{+tq, +ta, +tb2}, +env} +k:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(tq), ta, env, M.Frame.tup_a{tq, tb2, env}, M.Mode.push{M.Frame.tup_b{tq, M.Val.Lazy{ta, env}}, M.Mode.eval{tb2, env}}), k, log)
    case 1n+p M.Mode.eval{T.Tm.Prj{+th}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Prj{th, env}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Enu{+tks}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Enu{tks}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Lab{+tj}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Lab{tj}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Mat{+tj, +th, +tm}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Mat{tj, th, tm, env}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Efq{}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Efq{}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Eql{+ta, +tb2, +tA}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Eql{M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}, M.Val.Lazy{tA, env}}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Rfl{}, +env} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rfl{}}, k, log)
    case 1n+p M.Mode.eval{T.Tm.Rwt{+te, +tP, +tf}, +env} +k:
      log_grows(p, tb, M.Mode.eval{te, env}, Con{M.Frame.rwt{tP, tf, env}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Nil{}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Nil{}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.arg{+fq, +fx, +fenv}, k}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, k}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.arg{fq, fx, fenv}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.app{+fq, +fx}, k}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.app{+fq, +fx}, k}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.app{fq, fx}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.fun{+fq, +ff}, k}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.fun{+fq, +ff}, k}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.fun{fq, ff}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.let{+ff, +fenv}, k}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.let{+ff, +fenv}, k}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.let{ff, fenv}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, k}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, k}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.rwt{fP, ff, fenv}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.min_a{+fb, +fenv}, k}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.min_a{+fb, +fenv}, k}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.min_a{fb, fenv}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.min_b{+fa}, k}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.min_b{+fa}, k}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.min_b{fa}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, k}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, k}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.tup_a{fq, fb, fenv}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.tup_b{+fq, +fa}, k}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.tup_b{+fq, +fa}, k}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.tup_b{fq, fa}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, k}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, k}:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.walk{fd, fsp, ftree, fenv, fq, fargs}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Rigid{ah, asp}}, M.Mode.call{M.Val.Rigid{ah, asp}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Rigid{ah, asp}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Rigid{ah, asp}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Rigid{ah, asp}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Rigid{ah, asp}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Rigid{ah, asp}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Rigid{ah, asp})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Rigid{ah, asp}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Rigid{ah, asp}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Rigid{ah, asp}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Lam{aq, af, aenv}}, M.Mode.call{M.Val.Lam{aq, af, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Lam{aq, af, aenv}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Lam{aq, af, aenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Lam{aq, af, aenv}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Lam{aq, af, aenv}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Lam{aq, af, aenv}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Lam{aq, af, aenv})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Lam{aq, af, aenv}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Lam{aq, af, aenv}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Lam{aq, af, aenv}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Prj{ah, aenv}}, M.Mode.call{M.Val.Prj{ah, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Prj{ah, aenv}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Prj{ah, aenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Prj{ah, aenv}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Prj{ah, aenv}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Prj{ah, aenv}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Prj{ah, aenv})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Prj{ah, aenv}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Prj{ah, aenv}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Prj{ah, aenv}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Mat{aj, ah, am, aenv}}, M.Mode.call{M.Val.Mat{aj, ah, am, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Mat{aj, ah, am, aenv}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Mat{aj, ah, am, aenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Mat{aj, ah, am, aenv}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Mat{aj, ah, am, aenv}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Mat{aj, ah, am, aenv}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Mat{aj, ah, am, aenv})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Mat{aj, ah, am, aenv}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Mat{aj, ah, am, aenv}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Mat{aj, ah, am, aenv}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Efq{}}, M.Mode.call{M.Val.Efq{}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Efq{}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Efq{}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Efq{}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Efq{}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Efq{}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Efq{})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Efq{}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Efq{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Efq{}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Typ{aq}}, M.Mode.call{M.Val.Typ{aq}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Typ{aq}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Typ{aq}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Typ{aq}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Typ{aq}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Typ{aq}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Typ{aq})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Typ{aq}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Typ{aq}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Typ{aq}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Min{aa, ab}}, M.Mode.call{M.Val.Min{aa, ab}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Min{aa, ab}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Min{aa, ab}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Min{aa, ab}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Min{aa, ab}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Min{aa, ab}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Min{aa, ab})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Min{aa, ab}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Min{aa, ab}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Min{aa, ab}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.All{aq, aA, aB, aenv}}, M.Mode.call{M.Val.All{aq, aA, aB, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.All{aq, aA, aB, aenv}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.All{aq, aA, aB, aenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.All{aq, aA, aB, aenv}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.All{aq, aA, aB, aenv}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.All{aq, aA, aB, aenv}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.All{aq, aA, aB, aenv})}, k, log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.All{aq, aA, aB, aenv}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.All{aq, aA, aB, aenv}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.All{aq, aA, aB, aenv}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Sig{aq, aA, aB, aenv}}, M.Mode.call{M.Val.Sig{aq, aA, aB, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Sig{aq, aA, aB, aenv}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Sig{aq, aA, aB, aenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Sig{aq, aA, aB, aenv}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Sig{aq, aA, aB, aenv}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Sig{aq, aA, aB, aenv}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Sig{aq, aA, aB, aenv})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Sig{aq, aA, aB, aenv}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Sig{aq, aA, aB, aenv}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Sig{aq, aA, aB, aenv}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Tup{aq, aa, ab}}, M.Mode.call{M.Val.Tup{aq, aa, ab}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Tup{aq, aa, ab}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Tup{aq, aa, ab}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Tup{aq, aa, ab}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Tup{aq, aa, ab}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Tup{aq, aa, ab}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Tup{aq, aa, ab})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Tup{aq, aa, ab}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Tup{aq, aa, ab}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Tup{aq, aa, ab}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Enu{aks}}, M.Mode.call{M.Val.Enu{aks}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Enu{aks}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Enu{aks}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Enu{aks}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Enu{aks}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Enu{aks}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Enu{aks})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Enu{aks}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Enu{aks}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Enu{aks}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Lab{aj}}, M.Mode.call{M.Val.Lab{aj}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Lab{aj}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Lab{aj}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Lab{aj}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Lab{aj}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Lab{aj}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Lab{aj})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Lab{aj}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Lab{aj}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Lab{aj}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Eql{aa, ab, aA}}, M.Mode.call{M.Val.Eql{aa, ab, aA}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Eql{aa, ab, aA}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Eql{aa, ab, aA}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Eql{aa, ab, aA}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Eql{aa, ab, aA}, fP, ff, fenv}, Nil{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Eql{aa, ab, aA}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Eql{aa, ab, aA})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Eql{aa, ab, aA}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Eql{aa, ab, aA}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Eql{aa, ab, aA}}, fargs}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Nil{}:
      runs_refl(log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      log_grows(p, tb, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Rfl{}}, M.Mode.call{M.Val.Rfl{}, fq, M.Val.Lazy{fx, fenv}}), k, log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.app{+fq, +fx}, +k}:
      log_grows(p, tb, M.Mode.call{M.Val.Rfl{}, fq, fx}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.fun{+fq, +ff}, +k}:
      log_grows(p, tb, M.Mode.call{ff, fq, M.Val.Rfl{}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.let{+ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, Con{M.Val.Rfl{}, fenv}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{ff, fenv}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Rfl{}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.min_b{+fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.qmin(fa, M.Val.Rfl{})}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      log_grows(p, tb, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Rfl{}}, k}, log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      log_grows(p, tb, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Rfl{}}}, k, log)
    case 1n+p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      log_grows(p, tb, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Rfl{}}, fargs}}, k, log)
    case 1n+p M.Mode.call{M.Val.Rigid{M.Head.Var{+hi}, +sp}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Var{hi}, Con{M.Arg{q, x}, sp}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Rigid{M.Head.Def{+hd}, +sp}, +q, +x} +k:
      runs_put(log, hd, M.Ran.log(M.Machine.run(p, tb, M.Mode.of_def(M.Table.get(T.Tm, tb, hd), hd, Con{M.Arg{q, x}, sp}), k, M.Log.put(log, M.Log.body(hd)))), log_grows(p, tb, M.Mode.of_def(M.Table.get(T.Tm, tb, hd), hd, Con{M.Arg{q, x}, sp}), k, M.Log.put(log, M.Log.body(hd))))
    case 1n+p M.Mode.call{M.Val.Rigid{M.Head.Out{+hj}, +sp}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Out{hj}, Con{M.Arg{q, x}, sp}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Rigid{M.Head.Cut{+hf}, +sp}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{hf}, Con{M.Arg{q, x}, sp}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Rigid{M.Head.Rwt{+he, +hP, +hf, +henv}, +sp}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{he, hP, hf, henv}, Con{M.Arg{q, x}, sp}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Lam{+aq, +af, +aenv}, +q, +x} +k:
      log_grows(p, tb, M.Mode.eval{af, Con{x, aenv}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Rigid{+bh, +bsp}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Rigid{bh, bsp}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lam{+bq, +bf, +benv}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Lam{bq, bf, benv}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Prj{+bh, +benv}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Prj{bh, benv}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Mat{+bj, +bh, +bm, +benv}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Mat{bj, bh, bm, benv}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Efq{}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Efq{}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Typ{+bq}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Typ{bq}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Min{+ba, +bb}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Min{ba, bb}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.All{+bq, +bA, +bB, +benv}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.All{bq, bA, bB, benv}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Sig{+bq, +bA, +bB, +benv}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Sig{bq, bA, bB, benv}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Tup{+bq, +ba, +bb}} +k:
      log_grows(p, tb, M.Mode.eval{ah, aenv}, Con{M.Frame.app{Ev.Quan.fld(bq, q), ba}, Con{M.Frame.app{q, bb}, k}}, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Enu{+bks}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Enu{bks}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lab{+bj}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Lab{bj}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Eql{+ba, +bb, +bA}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Eql{ba, bb, bA}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Rfl{}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Rfl{}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lazy{+bt, +benv}} +k:
      log_grows(p, tb, M.Mode.eval{bt, benv}, Con{M.Frame.fun{q, M.Val.Prj{ah, aenv}}, k}, log)
    case 1n+p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Stop{}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Stop{}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Rigid{+bh, +bsp}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Rigid{bh, bsp}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lam{+bq, +bf, +benv}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Lam{bq, bf, benv}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Prj{+bh, +benv}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Prj{bh, benv}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Mat{+bj, +bh, +bm, +benv}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Mat{bj, bh, bm, benv}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Efq{}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Efq{}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Typ{+bq}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Typ{bq}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Min{+ba, +bb}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Min{ba, bb}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.All{+bq, +bA, +bB, +benv}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.All{bq, bA, bB, benv}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Sig{+bq, +bA, +bB, +benv}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Sig{bq, bA, bB, benv}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Tup{+bq, +ba, +bb}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Tup{bq, ba, bb}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Enu{+bks}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Enu{bks}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lab{+bj}} +k:
      log_grows(p, tb, M.Mode.mat(T.Label.is_eq(bj, aj), q, bj, ah, am, aenv), k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Eql{+ba, +bb, +bA}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Eql{ba, bb, bA}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Rfl{}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Rfl{}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lazy{+bt, +benv}} +k:
      log_grows(p, tb, M.Mode.eval{bt, benv}, Con{M.Frame.fun{q, M.Val.Mat{aj, ah, am, aenv}}, k}, log)
    case 1n+p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Stop{}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Stop{}}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Efq{}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Efq{}}, Con{M.Arg{q, x}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Typ{+aq}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Typ{aq}}, Con{M.Arg{q, x}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Min{+aa, +ab}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Min{aa, ab}}, Con{M.Arg{q, x}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.All{+aq, +aA, +aB, +aenv}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.All{aq, aA, aB, aenv}}, Con{M.Arg{q, x}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Sig{+aq, +aA, +aB, +aenv}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Sig{aq, aA, aB, aenv}}, Con{M.Arg{q, x}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Tup{+aq, +aa, +ab}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Tup{aq, aa, ab}}, Con{M.Arg{q, x}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Enu{+aks}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Enu{aks}}, Con{M.Arg{q, x}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Lab{+aj}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Lab{aj}}, Con{M.Arg{q, x}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Eql{+aa, +ab, +aA}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Eql{aa, ab, aA}}, Con{M.Arg{q, x}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Rfl{}, +q, +x} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Rfl{}}, Con{M.Arg{q, x}, Nil{}}}}, k, log)
    case 1n+p M.Mode.call{M.Val.Lazy{+at, +aenv}, +q, +x} +k:
      log_grows(p, tb, M.Mode.eval{at, aenv}, Con{M.Frame.app{q, x}, k}, log)
    case 1n+p M.Mode.call{M.Val.Stop{}, q, x} k:
      runs_refl(log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Var{+ti}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Var{ti}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Ref{+td}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Ref{td}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Out{+tj}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Out{tj}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Ann{+tx, +tA}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Ann{tx, tA}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Let{+tq, +tv, +tf}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Let{tq, tv, tf}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Typ{+tq}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Typ{tq}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Min{+ta, +tb2}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Min{ta, tb2}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.All{+tq, +tA, +tB}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.All{tq, tA, tB}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Lam{+tq, +tf}, +env, Nil{}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Lam{+tq, +tf}, +env, Con{M.Arg{+q, +x}, +rest}} +k:
      log_grows(p, tb, M.Mode.walk{d, sp, tf, Con{x, env}, rest}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Var{+xi}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.walk_app(L.Term.takes(L.Term.head(tf)), d, sp, tq, tf, xi, env, args), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Ref{+xd}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Ref{xd}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Out{+xj}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Out{xj}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Ann{+xx, +xA}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Ann{xx, xA}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Let{+xq, +xv, +xf}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Let{xq, xv, xf}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Typ{+xq}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Typ{xq}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Min{+xa, +xb2}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Min{xa, xb2}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.All{+xq, +xA, +xB}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.All{xq, xA, xB}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Lam{+xq, +xf}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Lam{xq, xf}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.App{+xq, +xf, +xx}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.App{xq, xf, xx}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Sig{+xq, +xA, +xB}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Sig{xq, xA, xB}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Tup{+xq, +xa, +xb2}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Tup{xq, xa, xb2}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Prj{+xh}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Prj{xh}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Enu{+xks}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Enu{xks}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Lab{+xj}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Lab{xj}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Mat{+xj, +xh, +xm}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Mat{xj, xh, xm}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Efq{}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Efq{}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Eql{+xa, +xb2, +xA}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Eql{xa, xb2, xA}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Rfl{}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Rfl{}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Rwt{+xe, +xP, +xf}}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Rwt{xe, xP, xf}}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Sig{+tq, +tA, +tB}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Sig{tq, tA, tB}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Tup{+tq, +ta, +tb2}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Tup{tq, ta, tb2}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Nil{}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Rigid{+bh, +bsp}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lam{+bq, +bf, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Prj{+bh, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Mat{+bj, +bh, +bm, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Efq{}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Typ{+bq}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Min{+ba, +bb}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.All{+bq, +bA, +bB, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Sig{+bq, +bA, +bB, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Tup{+bq, +ba, +bb}}, +rest}} +k:
      log_grows(p, tb, M.Mode.walk{d, sp, th, env, Con{M.Arg{Ev.Quan.fld(bq, q), ba}, Con{M.Arg{q, bb}, rest}}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Enu{+bks}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lab{+bj}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Eql{+ba, +bb, +bA}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Rfl{}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lazy{+bt, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.eval{bt, benv}, Con{M.Frame.walk{d, sp, T.Tm.Prj{th}, env, q, rest}, k}, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Stop{}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Enu{+tks}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Enu{tks}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Lab{+tj}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Lab{tj}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Nil{}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Rigid{+bh, +bsp}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lam{+bq, +bf, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Prj{+bh, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Mat{+bj, +bh, +bm, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Efq{}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Typ{+bq}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Min{+ba, +bb}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.All{+bq, +bA, +bB, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Sig{+bq, +bA, +bB, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Tup{+bq, +ba, +bb}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Enu{+bks}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lab{+bj}}, +rest}} +k:
      log_grows(p, tb, M.Mode.walk_mat(T.Label.is_eq(bj, tj), d, sp, q, bj, th, tm, env, rest), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Eql{+ba, +bb, +bA}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Rfl{}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lazy{+bt, +benv}}, +rest}} +k:
      log_grows(p, tb, M.Mode.eval{bt, benv}, Con{M.Frame.walk{d, sp, T.Tm.Mat{tj, th, tm}, env, q, rest}, k}, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Stop{}}, +rest}} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Efq{}, +env, +args} +k:
      log_grows(p, tb, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Eql{+ta, +tb2, +tA}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Eql{ta, tb2, tA}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Rfl{}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Rfl{}, env}), k, log)
    case 1n+p M.Mode.walk{+d, +sp, T.Tm.Rwt{+te, +tP, +tf}, +env, +args} +k:
      log_grows(p, tb, M.Mode.on(args, M.Mode.eval{T.Tm.Rwt{te, tP, tf}, env}), k, log)

# tables of bodies that agree on the log of a run that began with a read of the body of d have
# one body at d
def read_agrees(n: Nat, +tb: M.Table<T.Tm>, -ub: M.Table<T.Tm>, mode: M.Mode, k: List<&2, M.Frame>, +log: List<&2, Nat>, +d: Nat, h: Log.Agrees(True{}, tb, ub, M.Ran.log(M.Machine.run(n, tb, mode, k, M.Log.put(log, M.Log.body(d)))))) -> {M.Table.get(T.Tm, tb, d) == M.Table.get(T.Tm, ub, d) : Maybe<&2, T.Tm>}:
  body_agrees(tb, ub, log, d, runs_agrees(True{}, tb, ub, M.Log.put(log, M.Log.body(d)), M.Ran.log(M.Machine.run(n, tb, mode, k, M.Log.put(log, M.Log.body(d)))), log_grows(n, tb, mode, k, M.Log.put(log, M.Log.body(d))), h))

# a run reads only what it logs: under a table ub that agrees with tb on the log that the run
# with tb gave, the run gives the same value and the same log
def run_same(n: Nat, +tb: M.Table<T.Tm>, +ub: M.Table<T.Tm>, mode: M.Mode, k: List<&2, M.Frame>, +log: List<&2, Nat>, +h: Log.Agrees(True{}, tb, ub, M.Ran.log(M.Machine.run(n, tb, mode, k, log)))) -> {M.Machine.run(n, tb, mode, k, log) == M.Machine.run(n, ub, mode, k, log) : M.Ran}:
  match n mode k:
    case 0n _ _:
      {==}
    case 1n++p M.Mode.push{frame, then} k:
      run_same(p, tb, ub, then, Con{frame, k}, log, h)
    case 1n++p M.Mode.eval{T.Tm.Var{+ti}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Env.at(env, ti)}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Ref{+td}, +env} +k:
      %read_agrees(p, tb, ub, M.Mode.of_def(M.Table.get(T.Tm, tb, td), td, Nil{}), k, log, td, h) : {M.Machine.run(p, tb, M.Mode.of_def(M.Table.get(T.Tm, tb, td), td, Nil{}), k, M.Log.put(log, M.Log.body(td))) == M.Machine.run(p, ub, M.Mode.of_def(_, td, Nil{}), k, M.Log.put(log, M.Log.body(td))) : M.Ran}
      run_same(p, tb, ub, M.Mode.of_def(M.Table.get(T.Tm, tb, td), td, Nil{}), k, M.Log.put(log, M.Log.body(td)), h)
    case 1n++p M.Mode.eval{T.Tm.Out{+tj}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Out{tj}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Ann{+tx, +tA}, +env} +k:
      run_same(p, tb, ub, M.Mode.eval{tx, env}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Let{+tq, +tv, +tf}, +env} +k:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(tq), tv, env, M.Frame.let{tf, env}, M.Mode.eval{tf, Con{M.Val.Lazy{tv, env}, env}}), k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Typ{+tq}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Typ{M.Val.Lazy{tq, env}}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Min{+ta, +tb2}, +env} +k:
      run_same(p, tb, ub, M.Mode.eval{ta, env}, Con{M.Frame.min_a{tb2, env}, k}, log, h)
    case 1n++p M.Mode.eval{T.Tm.All{+tq, +tA, +tB}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.All{tq, M.Val.Lazy{tA, env}, tB, env}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Lam{+tq, +tf}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Lam{tq, tf, env}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.App{+tq, +tf, +tx}, +env} +k:
      run_same(p, tb, ub, M.Mode.eval{tf, env}, Con{M.Frame.arg{tq, tx, env}, k}, log, h)
    case 1n++p M.Mode.eval{T.Tm.Sig{+tq, +tA, +tB}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Sig{tq, M.Val.Lazy{tA, env}, tB, env}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Tup{+tq, +ta, +tb2}, +env} +k:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(tq), ta, env, M.Frame.tup_a{tq, tb2, env}, M.Mode.push{M.Frame.tup_b{tq, M.Val.Lazy{ta, env}}, M.Mode.eval{tb2, env}}), k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Prj{+th}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Prj{th, env}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Enu{+tks}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Enu{tks}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Lab{+tj}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Lab{tj}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Mat{+tj, +th, +tm}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Mat{tj, th, tm, env}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Efq{}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Efq{}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Eql{+ta, +tb2, +tA}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Eql{M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}, M.Val.Lazy{tA, env}}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Rfl{}, +env} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rfl{}}, k, log, h)
    case 1n++p M.Mode.eval{T.Tm.Rwt{+te, +tP, +tf}, +env} +k:
      run_same(p, tb, ub, M.Mode.eval{te, env}, Con{M.Frame.rwt{tP, tf, env}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Nil{}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Nil{}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.arg{+fq, +fx, +fenv}, k}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, k}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.arg{fq, fx, fenv}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.app{+fq, +fx}, k}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.app{+fq, +fx}, k}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.app{fq, fx}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.fun{+fq, +ff}, k}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.fun{+fq, +ff}, k}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.fun{fq, ff}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.let{+ff, +fenv}, k}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.let{+ff, +fenv}, k}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.let{ff, fenv}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, k}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, k}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.rwt{fP, ff, fenv}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.min_a{+fb, +fenv}, k}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.min_a{+fb, +fenv}, k}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.min_a{fb, fenv}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.min_b{+fa}, k}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.min_b{+fa}, k}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.min_b{fa}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, k}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, k}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.tup_a{fq, fb, fenv}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.tup_b{+fq, +fa}, k}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.tup_b{+fq, +fa}, k}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.tup_b{fq, fa}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Stop{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, k}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, k}:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.walk{fd, fsp, ftree, fenv, fq, fargs}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Rigid{ah, asp}}, M.Mode.call{M.Val.Rigid{ah, asp}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Rigid{ah, asp}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Rigid{ah, asp}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Rigid{ah, asp}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Rigid{ah, asp}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Rigid{ah, asp}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Rigid{ah, asp})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Rigid{ah, asp}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Rigid{ah, asp}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Rigid{ah, asp}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Lam{aq, af, aenv}}, M.Mode.call{M.Val.Lam{aq, af, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Lam{aq, af, aenv}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Lam{aq, af, aenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Lam{aq, af, aenv}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Lam{aq, af, aenv}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Lam{aq, af, aenv}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Lam{aq, af, aenv})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Lam{aq, af, aenv}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Lam{aq, af, aenv}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Lam{aq, af, aenv}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Prj{ah, aenv}}, M.Mode.call{M.Val.Prj{ah, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Prj{ah, aenv}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Prj{ah, aenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Prj{ah, aenv}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Prj{ah, aenv}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Prj{ah, aenv}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Prj{ah, aenv})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Prj{ah, aenv}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Prj{ah, aenv}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Prj{ah, aenv}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Mat{aj, ah, am, aenv}}, M.Mode.call{M.Val.Mat{aj, ah, am, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Mat{aj, ah, am, aenv}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Mat{aj, ah, am, aenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Mat{aj, ah, am, aenv}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Mat{aj, ah, am, aenv}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Mat{aj, ah, am, aenv}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Mat{aj, ah, am, aenv})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Mat{aj, ah, am, aenv}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Mat{aj, ah, am, aenv}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Mat{aj, ah, am, aenv}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Efq{}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Efq{}}, M.Mode.call{M.Val.Efq{}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Efq{}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Efq{}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Efq{}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Efq{}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Efq{}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Efq{})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Efq{}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Efq{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Efq{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Efq{}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Typ{aq}}, M.Mode.call{M.Val.Typ{aq}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Typ{aq}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Typ{aq}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Typ{aq}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Typ{aq}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Typ{aq}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Typ{aq})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Typ{aq}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Typ{aq}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Typ{aq}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Min{aa, ab}}, M.Mode.call{M.Val.Min{aa, ab}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Min{aa, ab}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Min{aa, ab}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Min{aa, ab}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Min{aa, ab}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Min{aa, ab}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Min{aa, ab})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Min{aa, ab}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Min{aa, ab}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Min{aa, ab}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.All{aq, aA, aB, aenv}}, M.Mode.call{M.Val.All{aq, aA, aB, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.All{aq, aA, aB, aenv}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.All{aq, aA, aB, aenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.All{aq, aA, aB, aenv}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.All{aq, aA, aB, aenv}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.All{aq, aA, aB, aenv}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.All{aq, aA, aB, aenv})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.All{aq, aA, aB, aenv}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.All{aq, aA, aB, aenv}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.All{aq, aA, aB, aenv}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Sig{aq, aA, aB, aenv}}, M.Mode.call{M.Val.Sig{aq, aA, aB, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Sig{aq, aA, aB, aenv}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Sig{aq, aA, aB, aenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Sig{aq, aA, aB, aenv}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Sig{aq, aA, aB, aenv}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Sig{aq, aA, aB, aenv}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Sig{aq, aA, aB, aenv})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Sig{aq, aA, aB, aenv}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Sig{aq, aA, aB, aenv}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Sig{aq, aA, aB, aenv}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Tup{aq, aa, ab}}, M.Mode.call{M.Val.Tup{aq, aa, ab}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Tup{aq, aa, ab}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Tup{aq, aa, ab}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Tup{aq, aa, ab}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Tup{aq, aa, ab}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Tup{aq, aa, ab}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Tup{aq, aa, ab})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Tup{aq, aa, ab}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Tup{aq, aa, ab}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Tup{aq, aa, ab}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Enu{aks}}, M.Mode.call{M.Val.Enu{aks}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Enu{aks}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Enu{aks}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Enu{aks}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Enu{aks}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Enu{aks}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Enu{aks})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Enu{aks}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Enu{aks}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Enu{aks}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Lab{aj}}, M.Mode.call{M.Val.Lab{aj}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Lab{aj}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Lab{aj}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Lab{aj}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Lab{aj}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Lab{aj}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Lab{aj})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Lab{aj}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Lab{aj}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Lab{aj}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Eql{aa, ab, aA}}, M.Mode.call{M.Val.Eql{aa, ab, aA}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Eql{aa, ab, aA}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Eql{aa, ab, aA}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Eql{aa, ab, aA}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Eql{aa, ab, aA}, fP, ff, fenv}, Nil{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Eql{aa, ab, aA}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Eql{aa, ab, aA})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Eql{aa, ab, aA}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Eql{aa, ab, aA}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Eql{aa, ab, aA}}, fargs}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Nil{}:
      {==}
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Rfl{}}, M.Mode.call{M.Val.Rfl{}, fq, M.Val.Lazy{fx, fenv}}), k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_same(p, tb, ub, M.Mode.call{M.Val.Rfl{}, fq, fx}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_same(p, tb, ub, M.Mode.call{ff, fq, M.Val.Rfl{}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, Con{M.Val.Rfl{}, fenv}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{ff, fenv}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Rfl{}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.min_b{+fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.qmin(fa, M.Val.Rfl{})}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_same(p, tb, ub, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Rfl{}}, k}, log, h)
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Rfl{}}}, k, log, h)
    case 1n++p M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_same(p, tb, ub, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Rfl{}}, fargs}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Rigid{M.Head.Var{+hi}, +sp}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Var{hi}, Con{M.Arg{q, x}, sp}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Rigid{M.Head.Def{+hd}, +sp}, +q, +x} +k:
      %read_agrees(p, tb, ub, M.Mode.of_def(M.Table.get(T.Tm, tb, hd), hd, Con{M.Arg{q, x}, sp}), k, log, hd, h) : {M.Machine.run(p, tb, M.Mode.of_def(M.Table.get(T.Tm, tb, hd), hd, Con{M.Arg{q, x}, sp}), k, M.Log.put(log, M.Log.body(hd))) == M.Machine.run(p, ub, M.Mode.of_def(_, hd, Con{M.Arg{q, x}, sp}), k, M.Log.put(log, M.Log.body(hd))) : M.Ran}
      run_same(p, tb, ub, M.Mode.of_def(M.Table.get(T.Tm, tb, hd), hd, Con{M.Arg{q, x}, sp}), k, M.Log.put(log, M.Log.body(hd)), h)
    case 1n++p M.Mode.call{M.Val.Rigid{M.Head.Out{+hj}, +sp}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Out{hj}, Con{M.Arg{q, x}, sp}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Rigid{M.Head.Cut{+hf}, +sp}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{hf}, Con{M.Arg{q, x}, sp}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Rigid{M.Head.Rwt{+he, +hP, +hf, +henv}, +sp}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{he, hP, hf, henv}, Con{M.Arg{q, x}, sp}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Lam{+aq, +af, +aenv}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.eval{af, Con{x, aenv}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Rigid{+bh, +bsp}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Rigid{bh, bsp}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lam{+bq, +bf, +benv}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Lam{bq, bf, benv}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Prj{+bh, +benv}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Prj{bh, benv}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Mat{+bj, +bh, +bm, +benv}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Mat{bj, bh, bm, benv}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Efq{}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Efq{}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Typ{+bq}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Typ{bq}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Min{+ba, +bb}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Min{ba, bb}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.All{+bq, +bA, +bB, +benv}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.All{bq, bA, bB, benv}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Sig{+bq, +bA, +bB, +benv}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Sig{bq, bA, bB, benv}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Tup{+bq, +ba, +bb}} +k:
      run_same(p, tb, ub, M.Mode.eval{ah, aenv}, Con{M.Frame.app{Ev.Quan.fld(bq, q), ba}, Con{M.Frame.app{q, bb}, k}}, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Enu{+bks}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Enu{bks}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lab{+bj}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Lab{bj}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Eql{+ba, +bb, +bA}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Eql{ba, bb, bA}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Rfl{}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Rfl{}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lazy{+bt, +benv}} +k:
      run_same(p, tb, ub, M.Mode.eval{bt, benv}, Con{M.Frame.fun{q, M.Val.Prj{ah, aenv}}, k}, log, h)
    case 1n++p M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Stop{}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Stop{}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Rigid{+bh, +bsp}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Rigid{bh, bsp}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lam{+bq, +bf, +benv}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Lam{bq, bf, benv}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Prj{+bh, +benv}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Prj{bh, benv}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Mat{+bj, +bh, +bm, +benv}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Mat{bj, bh, bm, benv}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Efq{}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Efq{}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Typ{+bq}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Typ{bq}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Min{+ba, +bb}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Min{ba, bb}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.All{+bq, +bA, +bB, +benv}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.All{bq, bA, bB, benv}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Sig{+bq, +bA, +bB, +benv}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Sig{bq, bA, bB, benv}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Tup{+bq, +ba, +bb}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Tup{bq, ba, bb}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Enu{+bks}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Enu{bks}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lab{+bj}} +k:
      run_same(p, tb, ub, M.Mode.mat(T.Label.is_eq(bj, aj), q, bj, ah, am, aenv), k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Eql{+ba, +bb, +bA}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Eql{ba, bb, bA}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Rfl{}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Rfl{}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lazy{+bt, +benv}} +k:
      run_same(p, tb, ub, M.Mode.eval{bt, benv}, Con{M.Frame.fun{q, M.Val.Mat{aj, ah, am, aenv}}, k}, log, h)
    case 1n++p M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Stop{}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Stop{}}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Efq{}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Efq{}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Typ{+aq}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Typ{aq}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Min{+aa, +ab}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Min{aa, ab}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.All{+aq, +aA, +aB, +aenv}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.All{aq, aA, aB, aenv}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Sig{+aq, +aA, +aB, +aenv}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Sig{aq, aA, aB, aenv}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Tup{+aq, +aa, +ab}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Tup{aq, aa, ab}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Enu{+aks}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Enu{aks}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Lab{+aj}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Lab{aj}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Eql{+aa, +ab, +aA}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Eql{aa, ab, aA}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Rfl{}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Rfl{}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, h)
    case 1n++p M.Mode.call{M.Val.Lazy{+at, +aenv}, +q, +x} +k:
      run_same(p, tb, ub, M.Mode.eval{at, aenv}, Con{M.Frame.app{q, x}, k}, log, h)
    case 1n++p M.Mode.call{M.Val.Stop{}, q, x} k:
      {==}
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Var{+ti}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Var{ti}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Ref{+td}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Ref{td}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Out{+tj}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Out{tj}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Ann{+tx, +tA}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Ann{tx, tA}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Let{+tq, +tv, +tf}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Let{tq, tv, tf}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Typ{+tq}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Typ{tq}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Min{+ta, +tb2}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Min{ta, tb2}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.All{+tq, +tA, +tB}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.All{tq, tA, tB}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Lam{+tq, +tf}, +env, Nil{}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Lam{+tq, +tf}, +env, Con{M.Arg{+q, +x}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.walk{d, sp, tf, Con{x, env}, rest}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Var{+xi}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.walk_app(L.Term.takes(L.Term.head(tf)), d, sp, tq, tf, xi, env, args), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Ref{+xd}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Ref{xd}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Out{+xj}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Out{xj}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Ann{+xx, +xA}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Ann{xx, xA}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Let{+xq, +xv, +xf}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Let{xq, xv, xf}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Typ{+xq}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Typ{xq}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Min{+xa, +xb2}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Min{xa, xb2}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.All{+xq, +xA, +xB}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.All{xq, xA, xB}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Lam{+xq, +xf}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Lam{xq, xf}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.App{+xq, +xf, +xx}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.App{xq, xf, xx}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Sig{+xq, +xA, +xB}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Sig{xq, xA, xB}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Tup{+xq, +xa, +xb2}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Tup{xq, xa, xb2}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Prj{+xh}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Prj{xh}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Enu{+xks}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Enu{xks}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Lab{+xj}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Lab{xj}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Mat{+xj, +xh, +xm}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Mat{xj, xh, xm}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Efq{}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Efq{}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Eql{+xa, +xb2, +xA}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Eql{xa, xb2, xA}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Rfl{}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Rfl{}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Rwt{+xe, +xP, +xf}}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Rwt{xe, xP, xf}}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Sig{+tq, +tA, +tB}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Sig{tq, tA, tB}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Tup{+tq, +ta, +tb2}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Tup{tq, ta, tb2}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Nil{}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Rigid{+bh, +bsp}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lam{+bq, +bf, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Prj{+bh, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Mat{+bj, +bh, +bm, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Efq{}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Typ{+bq}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Min{+ba, +bb}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.All{+bq, +bA, +bB, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Sig{+bq, +bA, +bB, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Tup{+bq, +ba, +bb}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.walk{d, sp, th, env, Con{M.Arg{Ev.Quan.fld(bq, q), ba}, Con{M.Arg{q, bb}, rest}}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Enu{+bks}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lab{+bj}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Eql{+ba, +bb, +bA}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Rfl{}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lazy{+bt, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.eval{bt, benv}, Con{M.Frame.walk{d, sp, T.Tm.Prj{th}, env, q, rest}, k}, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Stop{}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Enu{+tks}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Enu{tks}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Lab{+tj}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Lab{tj}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Nil{}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Rigid{+bh, +bsp}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lam{+bq, +bf, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Prj{+bh, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Mat{+bj, +bh, +bm, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Efq{}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Typ{+bq}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Min{+ba, +bb}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.All{+bq, +bA, +bB, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Sig{+bq, +bA, +bB, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Tup{+bq, +ba, +bb}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Enu{+bks}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lab{+bj}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.walk_mat(T.Label.is_eq(bj, tj), d, sp, q, bj, th, tm, env, rest), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Eql{+ba, +bb, +bA}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Rfl{}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lazy{+bt, +benv}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.eval{bt, benv}, Con{M.Frame.walk{d, sp, T.Tm.Mat{tj, th, tm}, env, q, rest}, k}, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Stop{}}, +rest}} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Efq{}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Eql{+ta, +tb2, +tA}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Eql{ta, tb2, tA}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Rfl{}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Rfl{}, env}), k, log, h)
    case 1n++p M.Mode.walk{+d, +sp, T.Tm.Rwt{+te, +tP, +tf}, +env, +args} +k:
      run_same(p, tb, ub, M.Mode.on(args, M.Mode.eval{T.Tm.Rwt{te, tP, tf}, env}), k, log, h)

# the weak head of a value has the start log with reads of bodies put in front
def force_grows(n: Nat, +tb: M.Table<T.Tm>, v: M.Val, +log: List<&2, Nat>) -> Log.Runs(log, M.Ran.log(M.Val.force(n, tb, v, log))):
  log_grows(n, tb, M.Mode.ret{v}, Nil{}, log)

# the weak head of a value is the same, with the same log, under each table that agrees on that log
def force_same(n: Nat, +tb: M.Table<T.Tm>, +ub: M.Table<T.Tm>, v: M.Val, +log: List<&2, Nat>, +h: Log.Agrees(True{}, tb, ub, M.Ran.log(M.Val.force(n, tb, v, log)))) -> {M.Val.force(n, tb, v, log) == M.Val.force(n, ub, v, log) : M.Ran}:
  run_same(n, tb, ub, M.Mode.ret{v}, Nil{}, log, h)

# Open: the type checker
# ----------------------
#
# Not proven, and not found false. Stated for a file reads_check.bend, with K as ../check.bend:
#
#   Logs.Agree(tt, ut, tb, ub, log) = Log.Agrees(False{}, tt, ut, log) and Log.Agrees(True{}, tb, ub, log)
#   Res.Agrees(tt, ut, tb, ub, r) = Logs.Agree(tt, ut, tb, ub, log) for K.Res.ty{_, log} and for
#     K.Res.ok{log}, and Empty for K.Res.no{} and K.Res.stop{}
#   check_same(n, tt, ut, tb, ub, job, log, h: Res.Agrees(tt, ut, tb, ub, K.Check.go(n, tt, tb, job, log)))
#     -> {K.Check.go(n, tt, tb, job, log) == K.Check.go(n, ut, ub, job, log) : K.Res}
#   check_grows: the log of K.Res.ty and of K.Res.ok is Log.Grows from the start log
#
# A refusal (K.Res.no, K.Res.stop) has no log, so no law of this form can speak of it. What
# blocks: only the work. It is an induction on the fuel with about 250 cases, one for each
# constructor; each case is a tree of K.Res.then, K.Res.with, K.Res.if, K.Res.data and
# K.Check.pick, with a lemma of growth and a lemma of congruence for each, and lemmas for
# K.Val.head, K.Check.term, K.Check.fits and K.Check.same, which rest on run_same, force_same,
# and fits_same and same_same of reads_conv.bend. Each read of a table in ../check.bend was
# read against its log by hand, and each is logged: K.Head.far with K.Log.short, K.Head.of,
# and the type of a def at K.Job.infer of a reference.
