# compiler: from Eval to the low language, and back
# =================================================
#
# The laws of the stages, one after the other: what a run of the program says that
# Select and Runtime make of a book, Eval says (sound); what Eval says, that run says, or
# it ends for want of memory (complete). A module's run follows with Targets/Wasm/Link/spec.bend.
#
# A program p is a variable wherever its functions are named: Bend would evaluate the
# functions of the runtime to compare two of them, and count up to the largest input.

import Base
import ../../Book/impl.bend as Bk
import ../../Session/impl.bend as Sn
import ../Naive/turns.bend as Nu
import ../Naive/proofs/kit.bend as K
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs
import ../Select/proofs/spec.bend as Ss
import ../Build/program.bend as Pr
import ../Drive/proofs/run_prog.bend as Rp
import ../Select/proofs/join_laws.bend as RunsFill
import ../Runtime/program.bend as Rup

# Engines
# -------

def min.le(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.le(p, q)

# at most how many pages an engine gives
def pages.fit(+m: Word(64n)) -> Ss.Pages.fit(Nat.min(Word.to_nat(64n, m), 65536n)):
  min.le(Word.to_nat(64n, m), 65536n)

# Ends
# ----

# a trace is an answer, and says something
def answer(tr: Sn.Session.Trace) -> {Pr.End.is_answer(Nu.Trace.end(tr)) == True{} : Bool}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def said(tr: Sn.Session.Trace) -> {Ss.End.is_said(Nu.Trace.end(tr)) == True{} : Bool}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def said.same(tr: Sn.Session.Trace) -> {Ss.End.said(Nu.Trace.end(tr)) == Nu.Trace.end(tr) : Nt.End}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

# the program p, in at most f steps, on an engine of m pages with the answers gs to grows
def Low(f: Nat, p: Fs.Prog, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, m: Word(64n), gs: List<&2, Bool>) -> Nt.End:
  Rup.Source.run(f, Ss.Prog.source(p), i, rs, m, gs)

# Sound
# -----

# what a run in the low language says, the run in Flow says
def low.flow(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, safe: Fs.Safe(p, i, rs), +f: Nat, +m: Word(64n), +gs: List<&2, Bool>, +e: Nt.End,
  +h: {Low(f, p, i, rs, m, gs) == e : Nt.End}, +s: {Ss.End.is_said(e) == True{} : Bool}) -> &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Ss.End.said(e) : Nt.End}:
  %h : &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Ss.End.said(_) : Nt.End}
  Ss.a_run_says_what_flow_says(p, ok, i, rs, safe, f, Nat.min(Word.to_nat(64n, m), 65536n), pages.fit(m), gs, (%Equal.sym(Nt.End, Low(f, p, i, rs, m, gs), e, h) : {Ss.End.is_said(_) == True{} : Bool}; s : {Ss.End.is_said(Low(f, p, i, rs, m, gs)) == True{} : Bool}))

# what the run in Flow says of the book ds, Eval says
def flow.k(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Sn.Session.Trace, +E: Nt.End, +e: {E == Nu.Trace.end(tr) : Nt.End},
  h: &k: Nat -> {Nu.Book.session(k, ds, i, rs) == E : Nt.End}) -> &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  (+k, g) = h
  Nu.session.sound(ds, i, rs, k, tr, Equal.trans(Nt.End, Nu.Book.session(k, ds, i, rs), E, Nu.Trace.end(tr), g, e))

def flow.eval(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(n, ds, hs), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Sn.Session.Trace, +m: Nat,
  +e: {Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}) -> &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  flow.k(ds, i, rs, tr, Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs), e, Pr.prog.sound(n, ds, hs, ok, i, rs, m,
    (%Equal.sym(Nt.End, Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs), Nu.Trace.end(tr), e) : {Pr.End.is_answer(_) == True{} : Bool}; answer(tr) : {Pr.End.is_answer(Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs)) == True{} : Bool})))

def flow.eval.of(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(n, ds, hs), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Sn.Session.Trace,
  h: Sigma<Nat, m => {Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs) == Ss.End.said(Nu.Trace.end(tr)) : Nt.End}>) -> &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  (+m, e) = h
  flow.eval(n, ds, hs, ok, i, rs, tr, m, Equal.trans(Nt.End, Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs), Ss.End.said(Nu.Trace.end(tr)), Nu.Trace.end(tr), e, said.same(tr)))

# what the program of the book ds says, Eval says
def sound(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +m: Word(64n), +gs: List<&2, Bool>, +tr: Sn.Session.Trace, +e: {Low(f, Pr.Book.prog(n, ds, hs), i, rs, m, gs) == Nu.Trace.end(tr) : Nt.End}) -> &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  flow.eval.of(n, ds, hs, hs.ok, i, rs, tr, low.flow(Pr.Book.prog(n, ds, hs), ok, i, rs, Pr.prog.safe(n, ds, hs, hs.ok, i, rs), f, m, gs, Nu.Trace.end(tr), e, said(tr)))

# Complete
# --------

def is_none(e: Nt.End) -> Bool:
  match e:
    case Nt.End.none{}:
      True{}
    case _:
      False{}

def no.trap(-X: Type, tr: Sn.Session.Trace, h: {Nt.End.none{} == Nu.Trace.end(tr) : Nt.End}) -> X:
  match tr:
    case Sn.Session.Trace.halt{r, o}:
      K.ft(X, (Equal.cong(Nt.End, Bool, e => is_none(e), Nt.End.none{}, Nt.End.halt{r, o}, h)))
    case Sn.Session.Trace.yield{r}:
      K.ft(X, (Equal.cong(Nt.End, Bool, e => is_none(e), Nt.End.none{}, Nt.End.yield{r}, h)))

# an end that says a trace is this trace
def said.inv(e: Nt.End, +tr: Sn.Session.Trace, h: {Ss.End.said(e) == Nu.Trace.end(tr) : Nt.End}) -> {e == Nu.Trace.end(tr) : Nt.End}:
  match e:
    case Nt.End.trap{}:
      no.trap({Nt.End.trap{} == Nu.Trace.end(tr) : Nt.End}, tr, h)
    case Nt.End.halt{_, _}:
      h
    case Nt.End.yield{_}:
      h
    case Nt.End.memory{}:
      h
    case Nt.End.none{}:
      h
    case Nt.End.wrong{}:
      h
    case Nt.End.more{}:
      h

def use(-A: Type, -B: Type, f: A -> B, a: A) -> B:
  f(a)

# what Eval says of the book ds, the run in Flow says
def eval.flow.of(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(n, ds, hs), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Sn.Session.Trace,
  h: &k: Nat -> {Nu.Book.session(k, ds, i, rs) == Nu.Trace.end(tr) : Nt.End}) -> &m: Nat -> {Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}:
  (+k, e) = h
  use({Pr.End.is_answer(Nu.Trace.end(tr)) == True{} : Bool}, &m: Nat -> {Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End},
    (%e : @s: {Pr.End.is_answer(_) == True{} : Bool} -> &m: Nat -> {Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs) == _ : Nt.End}; s => Pr.prog.complete(n, ds, hs, ok, i, rs, k, s)
      : @s: {Pr.End.is_answer(Nu.Trace.end(tr)) == True{} : Bool} -> &m: Nat -> {Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}), answer(tr))

def eval.flow(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(n, ds, hs), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> &m: Nat -> {Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}:
  eval.flow.of(n, ds, hs, ok, i, rs, tr, Nu.session.complete(ds, i, rs, ns, tr, h))

# the run of p in the low language says tr, or it ends for want of memory
def Says(-e: Nt.End, -tr: Sn.Session.Trace) -> Type:
  {e == Nu.Trace.end(tr) : Nt.End} | {e == Nt.End.memory{} : Nt.End}

def says.of(+e: Nt.End, +tr: Sn.Session.Trace, h: {Ss.End.said(e) == Nu.Trace.end(tr) : Nt.End} | {e == Nt.End.memory{} : Nt.End}) -> Says(e, tr):
  match h:
    case Inl{a}:
      Inl{said.inv(e, tr, a)}
    case Inr{b}:
      Inr{b}

# what flow_says_what_a_run_says gives, for a run that ends with F
def Each(+p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, -F: Nt.End) -> Type:
  &n: Nat -> @+max: Nat -> @few: Ss.Pages.fit(max) -> @+oks: List<&2, Bool> ->
    {Ss.End.said(Nt.Program.run(n, Rup.Source.program(Ss.Prog.source(p)), i, rs, max, oks)) == F : Nt.End} | {Nt.Program.run(n, Rup.Source.program(Ss.Prog.source(p)), i, rs, max, oks) == Nt.End.memory{} : Nt.End}

def Lows(+p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Sn.Session.Trace) -> Type:
  &f: Nat -> @+m: Word(64n) -> @+gs: List<&2, Bool> -> Says(Low(f, p, i, rs, m, gs), tr)

def low.each(+p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Sn.Session.Trace, h: Each(p, i, rs, Nu.Trace.end(tr))) -> Lows(p, i, rs, tr):
  (+f, k) = h
  (f, m => gs => says.of(Low(f, p, i, rs, m, gs), tr, k(Nat.min(Word.to_nat(64n, m), 65536n), pages.fit(m), gs)))

def flow.low(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Sn.Session.Trace, h: &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Nu.Trace.end(tr) : Nt.End}) -> Lows(p, i, rs, tr):
  (+k, e) = h
  low.each(p, i, rs, tr, use({Ss.End.is_said(Nu.Trace.end(tr)) == True{} : Bool}, Each(p, i, rs, Nu.Trace.end(tr)),
    (%e : @s: {Ss.End.is_said(_) == True{} : Bool} -> Each(p, i, rs, _); s => Ss.flow_says_what_a_run_says(p, ok, i, rs, k, s) : @s: {Ss.End.is_said(Nu.Trace.end(tr)) == True{} : Bool} -> Each(p, i, rs, Nu.Trace.end(tr))), said(tr)))

# what Eval says of the book ds, its program says too, or it ends for want of memory; in
# one number of steps for all engines
def complete(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Lows(Pr.Book.prog(n, ds, hs), i, rs, tr):
  flow.low(Pr.Book.prog(n, ds, hs), ok, i, rs, tr, eval.flow(n, ds, hs, hs.ok, i, rs, ns, tr, h))
