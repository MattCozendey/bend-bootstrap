# compiler: from Eval to the low language, and back
# =================================================
#
# The laws of the stages, one after the other: what a run of the program says that
# Select and Runtime make of a book, Eval says (sound); what Eval says, that run says, or
# it ends for want of memory (complete). A module's run follows with Wasm/Link/spec.bend.
#
# A program p is a variable wherever its functions are named: Bend would evaluate the
# functions of the runtime to compare two of them, and count up to the largest input.

import Base
import ../../Book/impl.bend as Bk
import ../../Session/impl.bend as Sn
import ../Naive/turns.bend as Nu
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs
import ../Select/proofs/spec.bend as Ss
import ../Build/program.bend as Pr
import ../Drive/proofs/run_prog.bend as Rp
import ../Select/proofs/join_laws.bend as RunsFill
import ../Runtime/program.bend as Rup
import ../../Shared/proofs/arith.bend as A1
import ../../Shared/proofs/kit.bend as K1

# Engines
# -------

# at most how many pages an engine gives
def pages.fit(+m: Word(64n)) -> Ss.Pages.fit(Nat.min(Word.to_nat(64n, m), 65536n)):
  A1.min.r(Word.to_nat(64n, m), 65536n)

# Ends
# ----

# a trace is an answer, and says something
def answer(tr: Sn.Session.Trace) -> K1.Yes(Pr.End.is_answer(Nu.Trace.end(tr))):
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def said(tr: Sn.Session.Trace) -> K1.Yes(Ss.End.is_said(Nu.Trace.end(tr))):
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

# the program p, in at most f steps, on an engine of m pages with the answers gs to grows
def Low(f: Nat, p: Fs.Prog, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, m: Word(64n), gs: List<&2, Bool>) -> Nt.End:
  Rup.Source.run(f, Ss.Prog.source(p), i, rs, m, gs)

def flow.eval.of(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(n, ds, hs), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Sn.Session.Trace,
  h: Sigma<Nat, m => {Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs) == Ss.End.said(Nu.Trace.end(tr)) : Nt.End}>) -> &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  (+m, +e) = h
  -t2 = Nu.Trace.end(tr)
  -t1 = Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs)
  {\{Tuple: +k => g => Nu.session.sound(ds, i, rs, k, tr, (%Equal.trans(Nt.End, t1, Ss.End.said(t2), t2, e, {\{Sn.Session.Trace.halt: _ => _ => {==}; \{Sn.Session.Trace.yield: _ => {==}; \{}}} : @tr2: Sn.Session.Trace -> {Ss.End.said(Nu.Trace.end(tr2)) == Nu.Trace.end(tr2) : Nt.End}}(tr)) : {Nu.Book.session(k, ds, i, rs) == _ : Nt.End}; g)); \{}} : @h2: (&k2: Nat -> {Nu.Book.session(k2, ds, i, rs) == t1 : Nt.End}) -> &ns3: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns3, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}}(Pr.prog.sound(n, ds, hs, ok, i, rs, m, (%Equal.sym(Nt.End, t1, t2, Equal.trans(Nt.End, t1, Ss.End.said(t2), t2, e, {\{Sn.Session.Trace.halt: _ => _ => {==}; \{Sn.Session.Trace.yield: _ => {==}; \{}}} : @tr2: Sn.Session.Trace -> {Ss.End.said(Nu.Trace.end(tr2)) == Nu.Trace.end(tr2) : Nt.End}}(tr))) : K1.Yes(Pr.End.is_answer(_)); answer(tr) : K1.Yes(Pr.End.is_answer(t1)))))

# Sound
# -----

# what a run in the low language says, the run in Flow says
def low.flow(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, safe: Fs.Safe(p, i, rs), +f: Nat, +m: Word(64n), +gs: List<&2, Bool>, +e: Nt.End,
  +h: {Low(f, p, i, rs, m, gs) == e : Nt.End}, +s: {Ss.End.is_said(e) == True{} : Bool}) -> &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Ss.End.said(e) : Nt.End}:
  %h : &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Ss.End.said(_) : Nt.End}
  Ss.a_run_says_what_flow_says(p, ok, i, rs, safe, f, Nat.min(Word.to_nat(64n, m), 65536n), pages.fit(m), gs, (%Equal.sym(Nt.End, Low(f, p, i, rs, m, gs), e, h) : {Ss.End.is_said(_) == True{} : Bool}; s : {Ss.End.is_said(Low(f, p, i, rs, m, gs)) == True{} : Bool}))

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
      K1.ft(X, (Equal.cong(Nt.End, Bool, e => is_none(e), Nt.End.none{}, Nt.End.halt{r, o}, h)))
    case Sn.Session.Trace.yield{r}:
      K1.ft(X, (Equal.cong(Nt.End, Bool, e => is_none(e), Nt.End.none{}, Nt.End.yield{r}, h)))

def use(-A: Type, -B: Type, f: A -> B, a: A) -> B:
  f(a)

def eval.flow(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(n, ds, hs), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> &m: Nat -> {Fs.Flow.run(m, Pr.Book.prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}:
  {\{Tuple: k => e => use(K1.Yes(Pr.End.is_answer(Nu.Trace.end(tr))), &m2: Nat -> {Fs.Flow.run(m2, Pr.Book.prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}, (%e : @s: K1.Yes(Pr.End.is_answer(_)) -> &m2: Nat -> {Fs.Flow.run(m2, Pr.Book.prog(n, ds, hs), i, rs) == _ : Nt.End}; s => Pr.prog.complete(n, ds, hs, ok, i, rs, k, s) : @s: K1.Yes(Pr.End.is_answer(Nu.Trace.end(tr))) -> &m2: Nat -> {Fs.Flow.run(m2, Pr.Book.prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}), answer(tr)); \{}} : @h2: (&k2: Nat -> {Nu.Book.session(k2, ds, i, rs) == Nu.Trace.end(tr) : Nt.End}) -> &m3: Nat -> {Fs.Flow.run(m3, Pr.Book.prog(n, ds, hs), i, rs) == Nu.Trace.end(tr) : Nt.End}}(Nu.session.complete(ds, i, rs, ns, tr, h))

# the run of p in the low language says tr, or it ends for want of memory
def Says(-e: Nt.End, -tr: Sn.Session.Trace) -> Type:
  {e == Nu.Trace.end(tr) : Nt.End} | {e == Nt.End.memory{} : Nt.End}

def says.of(+e: Nt.End, +tr: Sn.Session.Trace, h: {Ss.End.said(e) == Nu.Trace.end(tr) : Nt.End} | {e == Nt.End.memory{} : Nt.End}) -> Says(e, tr):
  match h:
    case Inl{a}:
      Inl{{\{Nt.End.trap: h2 => no.trap({Nt.End.trap{} == Nu.Trace.end(tr) : Nt.End}, tr, h2); \{Nt.End.halt: _ => _ => h2 => h2; \{Nt.End.yield: _ => h2 => h2; \{Nt.End.memory: h2 => h2; \{Nt.End.none: h2 => h2; \{Nt.End.wrong: h2 => h2; \{Nt.End.more: h2 => h2; \{}}}}}}}} : @e2: Nt.End -> @h2: {Ss.End.said(e2) == Nu.Trace.end(tr) : Nt.End} -> {e2 == Nu.Trace.end(tr) : Nt.End}}(e, a)}
    case Inr{_}:
      h

# what flow_says_what_a_run_says gives, for a run that ends with F
def Each(+p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, -F: Nt.End) -> Type:
  &n: Nat -> @+max: Nat -> @few: Ss.Pages.fit(max) -> @+oks: List<&2, Bool> ->
    {Ss.End.said(Nt.Program.run(n, Rup.Source.program(Ss.Prog.source(p)), i, rs, max, oks)) == F : Nt.End} | {Nt.Program.run(n, Rup.Source.program(Ss.Prog.source(p)), i, rs, max, oks) == Nt.End.memory{} : Nt.End}

def Lows(+p: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Sn.Session.Trace) -> Type:
  &f: Nat -> @+m: Word(64n) -> @+gs: List<&2, Bool> -> Says(Low(f, p, i, rs, m, gs), tr)

def flow.low(+p: Fs.Prog, +ok: K1.Yes(Fs.Prog.is_ok(p)), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Sn.Session.Trace, h: &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Nu.Trace.end(tr) : Nt.End}) -> Lows(p, i, rs, tr):
  (+k, e) = h
  -t2 = K1.Yes(Ss.End.is_said(Nu.Trace.end(tr)))
  -t1 = Each(p, i, rs, Nu.Trace.end(tr))
  {\{Tuple: +f => k2 => (f, m => gs => says.of(Low(f, p, i, rs, m, gs), tr, k2(Nat.min(Word.to_nat(64n, m), 65536n), pages.fit(m), gs))); \{}} : @h2: t1 -> Lows(p, i, rs, tr)}(use(t2, t1, (%e : @s: K1.Yes(Ss.End.is_said(_)) -> Each(p, i, rs, _); s => Ss.flow_says_what_a_run_says(p, ok, i, rs, k, s) : @s: t2 -> t1), said(tr)))

# what Eval says of the book ds, its program says too, or it ends for want of memory; in
# one number of steps for all engines
def complete(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: K1.Yes(Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs))), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Lows(Pr.Book.prog(n, ds, hs), i, rs, tr):
  flow.low(Pr.Book.prog(n, ds, hs), ok, i, rs, tr, eval.flow(n, ds, hs, hs.ok, i, rs, ns, tr, h))
