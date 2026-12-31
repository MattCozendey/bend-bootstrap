# compiler: a program has enough memory
# =====================================
#
# With the memory of README 3.1 (Session.need), the program of a book says what Eval says.
# The run in the low language holds a few words for each node of Eval's largest term
# (Naive: session.memory; Build: prog.words), and a block asks for a few for each node of
# the book (Build: prog.room), or for room for an input (answers.bend). A block that Select
# joins with others asks for no more than the constant of that bound. arith.bend adds this up,
# and big.bend compares the constants.

import Base
import ../Select/proofs/layout.bend as Lm
import ../shared.bend as Cfg
import ../Runtime/impl.bend as Rt
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../Naive/turns.bend as Nu
import ../Naive/proofs/kit.bend as K
import ../../Shared/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../Naive/proofs/peak.bend as Pk
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs
import ../Select/proofs/spec.bend as Ss
import ../Build/program.bend as Pr
import ../Drive/proofs/prog_room.bend as Ro
import ./answers.bend as An
import ./arith.bend as Ar
import ./big.bend as Bg
import ./core.bend as Co
import ../Runtime/program.bend as Rup
import ../../Shared/proofs/nums.bend as Nms

# Numbers
# -------

# Bend compares the two forms of the claim here, for variables, and not for large numbers
def le.of(-a: Nat, -b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> Li.Le(a, b):
  h

def le.to(-a: Nat, -b: Nat, h: Li.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  h

# the bytes and the words of so many pages
def pages.words(+max: Nat, +a: Nat, +w: Nat, e: {Nat.mul(8n, w) == a : Nat}) -> Li.Le(Nat.mul(a, max), Nat.mul(8n, Nat.mul(max, w))):
  %e : Li.Le(Nat.mul(_, max), Nat.mul(8n, Nat.mul(max, w)))
  %Equal.sym(Nat, Nat.mul(max, w), Nat.mul(w, max), Li.mul.flip(max, w)) : Li.Le(Nat.mul(Nat.mul(8n, w), max), Nat.mul(8n, _))
  %Li.mul.mul(8n, w, max) : Li.Le(_, Nat.mul(8n, Nat.mul(w, max)))
  Si.le.refl(Nat.mul(8n, Nat.mul(w, max)))

def page() -> {Nat.mul(8n, Nt.Page.words()) == Nms.n65536() : Nat}:
  {==}

def max.mx(-a: Nat, -b: Nat, -c: Nat, m: Pk.Mx<a, b>, ha: Li.Le(a, c), hb: Li.Le(b, c)) -> Li.Le(Nat.max(a, b), c):
  match m:
    case Pk.Mx.l{e}:
      %e : Li.Le(_, c)
      ha
    case Pk.Mx.r{e}:
      %e : Li.Le(_, c)
      hb

# the larger one of two is at most their sum
def max.sum(+a: Nat, +b: Nat, +c: Nat, ha: Li.Le(a, c)) -> Li.Le(Nat.max(a, b), Nat.add(c, b)):
  max.mx(a, b, Nat.add(c, b), Pk.mx(a, b), Si.le.trans(a, c, Nat.add(c, b), ha, Li.le.add(c, b)), Li.lin([b, c], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, {==}, {==}))

# W: the words of a run in Flow; B: those of a run of the plain code
def words.few(+W: Nat, +B: Nat, +L: Nat, hw: Li.Le(W, 8n+B), hb: Li.Le(Nat.mul(2n, B), Nat.mul(5n, L))) -> Li.Le(Nat.mul(2n, W), Nat.add(Nms.n16(), Nat.mul(5n, L))):
  Li.lin([W, B, L], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}],
    Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{Nms.n16()}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, {==}, (hw, (hb, {==})))

# The memory of a run
# -------------------

def need.is(+w: Nat, +m: Nat, +k: Nat) -> {Nat.add(Nat.mul(3n, w), Nat.add(Nat.mul(2n, m), k)) == Ss.Need.words(w, m, k) : Nat}:
  {==}

# W, R: as in Need.words. S: the size of the book; L: that of the largest term; I: the room for an input
def need.le(+W: Nat, +R: Nat, +S: Nat, +L: Nat, +I: Nat, +max: Nat, hW: Li.Le(Nat.mul(2n, W), Nat.add(Nms.n16(), Nat.mul(5n, L))), hR: Li.Le(R, Nat.add(Nat.add(U32.to_nat(262144), Nat.mul(4n, S)), I)), hI: Li.Le(Nat.mul(8n, I), L),
  hY: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(S, L)), Nms.n16777216()), Nat.mul(Nms.n65536(), max))) -> Li.Le(Nat.add(Nat.mul(3n, W), Nat.add(Nat.mul(2n, R), U32.to_nat(1051000))), Nat.mul(max, Nt.Page.words())):
  Ar.enough(W, R, S, L, I, Nms.n16777216(), U32.to_nat(262144), U32.to_nat(1051000), Nat.mul(Nms.n65536(), max), Nat.mul(max, Nt.Page.words()), hW, hR, hI, Bg.enough(), hY, pages.words(max, Nms.n65536(), Nt.Page.words(), page()))

def room.is(+p: Fs.Prog, +i: An.Bytes(), +us: List<&2, An.Bytes()>) -> {Nat.max(Fs.Blocks.room(Fs.Prog.blocks(p)), Fs.Inputs.room(Con{i, us})) == Fs.Prog.room(p, i, us) : Nat}:
  {==}

# c: the most room of a block
def room.le(+p: Fs.Prog, +i: An.Bytes(), +us: List<&2, An.Bytes()>, +c: Nat, hr: Li.Le(Fs.Blocks.room(Fs.Prog.blocks(p)), c)) -> Li.Le(Fs.Prog.room(p, i, us), Nat.add(c, Fs.Inputs.room(Con{i, us}))):
  %room.is(p, i, us) : Li.Le(_, Nat.add(c, Fs.Inputs.room(Con{i, us})))
  max.sum(Fs.Blocks.room(Fs.Prog.blocks(p)), Fs.Inputs.room(Con{i, us}), c, hr)

# a block that Select joins with others may ask for k words
def joined.le(+p: Fs.Prog, +i: An.Bytes(), +us: List<&2, An.Bytes()>, +k: Nat, +c: Nat, hr: Li.Le(Fs.Blocks.room(Fs.Prog.blocks(p)), Nat.add(k, c))) -> Li.Le(Nat.max(Fs.Prog.room(p, i, us), k), Nat.add(Nat.add(k, c), Fs.Inputs.room(Con{i, us}))):
  +R = Fs.Prog.room(p, i, us)
  +I = Fs.Inputs.room(Con{i, us})
  max.mx(R, k, Nat.add(Nat.add(k, c), I), Pk.mx(R, k), room.le(p, i, us, Nat.add(k, c), hr), Si.le.trans(k, Nat.add(k, c), Nat.add(Nat.add(k, c), I), Li.le.add(k, c), Li.le.add(Nat.add(k, c), I)))

# B: the words of the plain code
def need(+p: Fs.Prog, +i: An.Bytes(), +us: List<&2, An.Bytes()>, +k: Nat, +B: Nat, +S: Nat, +L: Nat, +max: Nat, hw: Li.Le(Fs.Flow.words(k, p, i, us), 8n+B), hb: Li.Le(Nat.mul(2n, B), Nat.mul(5n, L)),
  hr: Li.Le(Fs.Blocks.room(Fs.Prog.blocks(p)), Nat.add(U32.to_nat(262144), Nat.mul(4n, S))), hi: An.Few(Con{i, us}, L), big: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(S, L)), Nms.n16777216()), Nat.mul(Nms.n65536(), max))) ->
  Li.Le(Ss.Need.words(Fs.Flow.words(k, p, i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())):
  +W = Fs.Flow.words(k, p, i, us)
  +I = Fs.Inputs.room(Con{i, us})
  %need.is(W, Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)) : Li.Le(_, Nat.mul(max, Nt.Page.words()))
  need.le(W, Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), S, L, I, max, words.few(W, B, L, hw, hb), joined.le(p, i, us, U32.to_nat(262144), Nat.mul(4n, S), hr), hi, big)

# The run says the trace
# ----------------------

# e: how the run ends with the answers that it uses
def decide(-e: Nt.End, +tr: Sn.Session.Trace, s: Co.Says(e, tr), no: {e != Nt.End.memory{} : Nt.End}) -> {e == Nu.Trace.end(tr) : Nt.End}:
  match s:
    case Inl{a}:
      a
    case Inr{b}:
      Empty.absurd({e == Nu.Trace.end(tr) : Nt.End}, no(b))

def Enough(~memory: Rt.Layout, ~limits: Cfg.Limits, +p: Fs.Prog, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +m: Word(Nms.n64()), +tr: Sn.Session.Trace) -> Type:
  &f: Nat -> {Co.Low(~memory, ~limits, f, p, i, rs, m, Nil{}) == Nu.Trace.end(tr) : Nt.End}

# us: the answers that the run uses
def low.all(~memory: Rt.Layout, ~limits: Cfg.Limits, +p: Fs.Prog, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +m: Word(Nms.n64()), +tr: Sn.Session.Trace, no: @+f: Nat -> {Co.Low(~memory, ~limits, f, p, i, An.used(rs, An.reqs(tr)), m, Nil{}) != Nt.End.memory{} : Nt.End},
  h: Co.Lows(~memory, ~limits, p, i, An.used(rs, An.reqs(tr)), tr)) -> Enough(~memory, ~limits, p, i, rs, m, tr):
  (+f, k) = h
  (f, An.same.run(f, Rup.Source.program(~memory, Ss.Prog.source(~memory, ~limits, p)), i, rs, Nat.min(Word.to_nat(Nms.n64(), m), Nms.n65536()), Nil{}, tr, decide(Co.Low(~memory, ~limits, f, p, i, An.used(rs, An.reqs(tr)), m, Nil{}), tr, k(m, Nil{}), no(f))))

# The program of a book
# ---------------------

# the premises of `need`, from the laws on the program p of the book ds. B: the words of
# its plain code within j steps
def book.need(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(~limits, n, ds, hs), +i: An.Bytes(), +us: List<&2, An.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  +g: {Sn.Session.gives.of(Some{ds}, ns, i, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, +L: Nat, +e: {Sn.Session.largest.of(Some{ds}, ns, i, us) == L : Nat}, hi: An.Few(Con{i, us}, L), +k: Nat, +max: Nat,
  big: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(Pg.Form.size.defs(ds), L)), Nms.n16777216()), Nat.mul(Nms.n65536(), max)),
  h: Sigma<Nat, j => {Nat.is_le(Fs.Flow.words(k, Pr.Book.prog(~limits, n, ds, hs), i, us), 8n+Nu.Book.words(j, ds, i, us)) == True{} : Bool}>) ->
  Li.Le(Ss.Need.words(Fs.Flow.words(k, Pr.Book.prog(~limits, n, ds, hs), i, us), Nat.max(Fs.Prog.room(Pr.Book.prog(~limits, n, ds, hs), i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())):
  (+j, hw) = h
  +p = Pr.Book.prog(~limits, n, ds, hs)
  +B = Nu.Book.words(j, ds, i, us)
  need(p, i, us, k, B, Pg.Form.size.defs(ds), L, max, le.of(Fs.Flow.words(k, p, i, us), 8n+B, hw),
    (%e : Li.Le(Nat.mul(2n, B), Nat.mul(5n, _)); le.of(Nat.mul(2n, B), Nat.mul(5n, Sn.Session.largest.of(Some{ds}, ns, i, us)), Nu.session.memory(ds, i, us, ns, tr, g, j)) : Li.Le(Nat.mul(2n, B), Nat.mul(5n, L))),
    le.of(Fs.Blocks.room(Fs.Prog.blocks(p)), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), Pr.prog.room(~limits, n, ds, hs, hs.ok)), hi, big)

def never(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: An.Bytes(), +us: List<&2, An.Bytes()>, +k: Nat, said: {Ss.End.is_said(Fs.Flow.run(k, p, i, us)) == True{} : Bool}, +m: Word(Nms.n64()),
  big: Li.Le(Ss.Need.words(Fs.Flow.words(k, p, i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(Nat.min(Word.to_nat(Nms.n64(), m), Nms.n65536()), Nt.Page.words()))) ->
  @+f: Nat -> {Co.Low(~Lm.Memory.layout(memory(Unit{})), ~limits, f, p, i, us, m, Nil{}) != Nt.End.memory{} : Nt.End}:
  f => Ss.a_run_has_enough_memory(~memory, ~limits, p, ok, i, us, k, said, Nat.min(Word.to_nat(Nms.n64(), m), Nms.n65536()), Co.pages.fit(m),
    le.to(Ss.Need.words(Fs.Flow.words(k, p, i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(Nat.min(Word.to_nat(Nms.n64(), m), Nms.n65536()), Nt.Page.words()), big), f)

# a run that ends with a trace says something: both facts from the one that it does
def ran(-E: Nt.End, +tr: Sn.Session.Trace, -G: Type, r: {E == Nu.Trace.end(tr) : Nt.End}, f: @a: {Ss.End.is_said(E) == True{} : Bool} -> @b: {E == Nu.Trace.end(tr) : Nt.End} -> G) -> G:
  Co.use(@a: {Ss.End.is_said(E) == True{} : Bool} -> @b: {E == Nu.Trace.end(tr) : Nt.End} -> G, G,
    (%Equal.sym(Nt.End, E, Nu.Trace.end(tr), r) : @f: (@a: {Ss.End.is_said(_) == True{} : Bool} -> @b: {_ == Nu.Trace.end(tr) : Nt.End} -> G) -> G; f => f(Co.said(tr), {==})
      : @f: (@a: {Ss.End.is_said(E) == True{} : Bool} -> @b: {E == Nu.Trace.end(tr) : Nt.End} -> G) -> G), f)

def to.low(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: An.Bytes(), +us: List<&2, An.Bytes()>, +tr: Sn.Session.Trace, +k: Nat, r: {Fs.Flow.run(k, p, i, us) == Nu.Trace.end(tr) : Nt.End}) -> Co.Lows(~Lm.Memory.layout(memory(Unit{})), ~limits, p, i, us, tr):
  Co.flow.low(~memory, ~limits, p, ok, i, us, tr, (k, r))

# us: the answers that the run uses
def enough.at(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(~limits, n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(~limits, n, ds, hs)) == True{} : Bool}, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  +m: Word(Nms.n64()), +g: {Sn.Session.gives.of(Some{ds}, ns, i, An.used(rs, An.reqs(tr))) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, +L: Nat, +e: {Sn.Session.largest.of(Some{ds}, ns, i, An.used(rs, An.reqs(tr))) == L : Nat},
  hi: An.Few(Con{i, An.used(rs, An.reqs(tr))}, L), big: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(Pg.Form.size.defs(ds), L)), Nms.n16777216()), Nat.mul(Nms.n65536(), Nat.min(Word.to_nat(Nms.n64(), m), Nms.n65536()))),
  h: &k: Nat -> {Fs.Flow.run(k, Pr.Book.prog(~limits, n, ds, hs), i, An.used(rs, An.reqs(tr))) == Nu.Trace.end(tr) : Nt.End}) -> Enough(~Lm.Memory.layout(memory(Unit{})), ~limits, Pr.Book.prog(~limits, n, ds, hs), i, rs, m, tr):
  (+k, r) = h
  +p = Pr.Book.prog(~limits, n, ds, hs)
  +us = An.used(rs, An.reqs(tr))
  ran(Fs.Flow.run(k, p, i, us), tr, Enough(~Lm.Memory.layout(memory(Unit{})), ~limits, p, i, rs, m, tr), r, s => q => low.all(~Lm.Memory.layout(memory(Unit{})), ~limits, p, i, rs, m, tr, never(~memory, ~limits, p, ok, i, us, k, s, m,
    book.need(~limits, n, ds, hs, hs.ok, i, us, ns, tr, g, L, e, hi, k, Nat.min(Word.to_nat(Nms.n64(), m), Nms.n65536()), big, Pr.prog.words(~limits, n, ds, hs, hs.ok, i, us, k))), to.low(~memory, ~limits, p, ok, i, us, tr, k, q)))

def enough.used(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(~limits, n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(~limits, n, ds, hs)) == True{} : Bool}, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +m: Word(Nms.n64()),
  big: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs))), Nms.n16777216()), Nat.mul(Nms.n65536(), Nat.min(Word.to_nat(Nms.n64(), m), Nms.n65536()))),
  u: An.Used(ds, ns, i, rs, An.used(rs, An.reqs(tr)), tr)) -> Enough(~Lm.Memory.layout(memory(Unit{})), ~limits, Pr.Book.prog(~limits, n, ds, hs), i, rs, m, tr):
  (+g, (+e, hi)) = u
  enough.at(~memory, ~limits, n, ds, hs, hs.ok, ok, i, rs, ns, tr, m, g, Sn.Session.largest.of(Some{ds}, ns, i, rs), e, hi, big, Co.eval.flow(~limits, n, ds, hs, hs.ok, i, An.used(rs, An.reqs(tr)), ns, tr, g))

# what Eval says of the book ds, its program says, with the memory of README 3.1 and an
# engine that grants each grow
def enough(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(~limits, n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(~limits, n, ds, hs)) == True{} : Bool}, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +m: Word(Nms.n64()),
  h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>},
  big: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs))), Nms.n16777216()), Nat.mul(Nms.n65536(), Nat.min(Word.to_nat(Nms.n64(), m), Nms.n65536())))) -> Enough(~Lm.Memory.layout(memory(Unit{})), ~limits, Pr.Book.prog(~limits, n, ds, hs), i, rs, m, tr):
  enough.used(~memory, ~limits, n, ds, hs, hs.ok, ok, i, rs, ns, tr, m, big, An.eval.used(ds, ns, i, rs, tr, h))
