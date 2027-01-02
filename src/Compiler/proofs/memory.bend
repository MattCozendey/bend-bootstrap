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
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../Naive/turns.bend as Nu
import ../Naive/proofs/kit.bend as K
import ../../Shared/proofs/kit.bend as Kt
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
import ../Select/proofs/join_laws.bend as RunsFill
import ../Runtime/program.bend as Rup
import ../../Shared/proofs/arith.bend as A
import ../Drive/proofs/terms.bend as Te

# Numbers
# -------

# the bytes and the words of so many pages
def pages.words(+max: Nat, +a: Nat, +w: Nat, e: {Nat.mul(8n, w) == a : Nat}) -> Li.Le(Nat.mul(a, max), Nat.mul(8n, Nat.mul(max, w))):
  %e : Li.Le(Nat.mul(_, max), Nat.mul(8n, Nat.mul(max, w)))
  %Equal.sym(Nat, Nat.mul(max, w), Nat.mul(w, max), Li.mul.flip(max, w)) : Li.Le(Nat.mul(Nat.mul(8n, w), max), Nat.mul(8n, _))
  %Li.mul.mul(8n, w, max) : Li.Le(_, Nat.mul(8n, Nat.mul(w, max)))
  Kt.le.refl(Nat.mul(8n, Nat.mul(w, max)))

def page() -> {Nat.mul(8n, Nt.Page.words()) == 65536n : Nat}:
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
  max.mx(a, b, Nat.add(c, b), Pk.mx(a, b), Si.le.trans(a, c, Nat.add(c, b), ha, Kt.le.add(c, b)), Li.le([b, c], Nil{}, Li.V{0n}, Li.P{Li.V{1n}, Li.V{0n}}, {==}))

# The run says the trace
# ----------------------

# e: how the run ends with the answers that it uses
def decide(-e: Nt.End, +tr: Sn.Session.Trace, s: Co.Says(e, tr), no: {e != Nt.End.memory{} : Nt.End}) -> {e == Nu.Trace.end(tr) : Nt.End}:
  match s:
    case Inl{a}:
      a
    case Inr{b}:
      Empty.absurd({e == Nu.Trace.end(tr) : Nt.End}, no(b))

def Enough(+p: Fs.Prog, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +m: Word(64n), +tr: Sn.Session.Trace) -> Type:
  &f: Nat -> {Co.Low(f, p, i, rs, m, Nil{}) == Nu.Trace.end(tr) : Nt.End}

# The program of a book
# ---------------------

# the premises of `need`, from the laws on the program p of the book ds. B: the words of
# its plain code within j steps
def book.need(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +i: An.Bytes(), +us: List<&2, An.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  +g: {Sn.Session.gives.of(Some{ds}, ns, i, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, +L: Nat, +e: {Sn.Session.largest.of(Some{ds}, ns, i, us) == L : Nat}, hi: An.Few(Con{i, us}, L), +k: Nat, +max: Nat,
  big: Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(65536n, max)),
  h: Sigma<Nat, j => Kt.Yes(Nat.is_le(Fs.Flow.words(k, Pr.Book.prog(n, ds, hs), i, us), 8n+Nu.Book.words(j, ds, i, us)))>) ->
  Li.Le(Ss.Need.words(Fs.Flow.words(k, Pr.Book.prog(n, ds, hs), i, us), Nat.max(Fs.Prog.room(Pr.Book.prog(n, ds, hs), i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())):
  (+j, hw) = h
  -t1 = Nat.mul(5n, Sn.Session.largest.of(Some{ds}, ns, i, us))
  +p = Pr.Book.prog(n, ds, hs)
  +B = Nu.Book.words(j, ds, i, us)
  +W = Fs.Flow.words(k, p, i, us)
  +I = Fs.Inputs.room(Con{i, us})
  %{{==} : {Nat.add(Nat.mul(3n, W), Nat.add(Nat.mul(2n, Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144))), U32.to_nat(1051000))) == Ss.Need.words(W, Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)) : Nat}} : Li.Le(_, Nat.mul(max, Nt.Page.words()))
  Ar.le.eighth(Nat.add(Nat.mul(3n, W), Nat.add(Nat.mul(2n, Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144))), U32.to_nat(1051000))), Nat.mul(max, Nt.Page.words()), Li.le([W, Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), Pg.Form.size.defs(ds), L, I, 16777216n, U32.to_nat(262144), U32.to_nat(1051000), Nat.mul(65536n, max), Nat.mul(max, Nt.Page.words())], [Li.W{12n, Ar.Mul(2n, Ar.V(0n)), Ar.Sum(Li.C{16n}, Ar.Mul(5n, Ar.V(3n)))}, Li.W{16n, Ar.V(1n), Ar.Sum(Ar.Sum(Ar.V(6n), Ar.Mul(4n, Ar.V(2n))), Ar.V(4n))}, Li.W{2n, Ar.Mul(8n, Ar.V(4n)), Ar.V(3n)}, Li.F{Ar.Mul(8n, Ar.Sum(Li.C{24n}, Ar.Sum(Ar.Mul(2n, Ar.V(6n)), Ar.V(7n)))), Ar.V(5n)}, Li.F{Ar.Sum(Ar.Mul(64n, Ar.Sum(Ar.V(2n), Ar.V(3n))), Ar.V(5n)), Ar.V(8n)}, Li.F{Ar.V(8n), Ar.Mul(8n, Ar.V(9n))}], Ar.Mul(8n, Ar.Sum(Ar.Mul(3n, Ar.V(0n)), Ar.Sum(Ar.Mul(2n, Ar.V(1n)), Ar.V(7n)))), Ar.Mul(8n, Ar.V(9n)), (Li.le([W, B, L], [Li.W{2n, Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}}, Li.F{Li.M{2n, Li.V{1n}}, Li.M{5n, Li.V{2n}}}], Li.M{2n, Li.V{0n}}, Li.P{Li.C{16n}, Li.M{5n, Li.V{2n}}}, (A.le.to(Fs.Flow.words(k, p, i, us), 8n+B, 8n+B, hw, {==}), ((%e : Li.Le(Nat.mul(2n, B), Nat.mul(5n, _)); A.le.to(Nat.mul(2n, B), t1, t1, Nu.session.memory(ds, i, us, ns, tr, g, j), {==}) : Li.Le(Nat.mul(2n, B), Nat.mul(5n, L))), {==}))), ((+R = Fs.Prog.room(p, i, us); +I = Fs.Inputs.room(Con{i, us}); max.mx(R, U32.to_nat(262144), Nat.add(Te.add.of2(ds), I), Pk.mx(R, U32.to_nat(262144)), (%{{==} : {Nat.max(Fs.Blocks.room(Fs.Prog.blocks(p)), Fs.Inputs.room(Con{i, us})) == Fs.Prog.room(p, i, us) : Nat}} : Li.Le(_, Nat.add(Te.add.of2(ds), Fs.Inputs.room(Con{i, us}))); max.sum(Fs.Blocks.room(Fs.Prog.blocks(p)), Fs.Inputs.room(Con{i, us}), Te.add.of2(ds), A.le.to(Fs.Blocks.room(Fs.Prog.blocks(p)), Te.add.of2(ds), Te.add.of2(ds), Pr.prog.room(n, ds, hs, hs.ok), {==}))), Si.le.trans(U32.to_nat(262144), Te.add.of2(ds), Nat.add(Te.add.of2(ds), I), Kt.le.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), Kt.le.add(Te.add.of2(ds), I)))), (hi, (Bg.enough(), (big, (pages.words(max, 65536n, Nt.Page.words(), page()), {==}))))))))

# a run that ends with a trace says something: both facts from the one that it does
def ran(-E: Nt.End, +tr: Sn.Session.Trace, -G: Type, r: {E == Nu.Trace.end(tr) : Nt.End}, f: @a: Kt.Yes(Ss.End.is_said(E)) -> @b: {E == Nu.Trace.end(tr) : Nt.End} -> G) -> G:
  -t1 = Nu.Trace.end(tr)
  Co.use(@a: Kt.Yes(Ss.End.is_said(E)) -> @b: {E == t1 : Nt.End} -> G, G,
    (%Equal.sym(Nt.End, E, t1, r) : @f: (@a: Kt.Yes(Ss.End.is_said(_)) -> @b: {_ == t1 : Nt.End} -> G) -> G; f => f(Co.said(tr), {==})
      : @f: (@a: Kt.Yes(Ss.End.is_said(E)) -> @b: {E == t1 : Nt.End} -> G) -> G), f)

def to.low(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: An.Bytes(), +us: List<&2, An.Bytes()>, +tr: Sn.Session.Trace, +k: Nat, r: {Fs.Flow.run(k, p, i, us) == Nu.Trace.end(tr) : Nt.End}) -> Co.Lows(p, i, us, tr):
  Co.flow.low(p, ok, i, us, tr, (k, r))

def le.to(-a: Nat, -b: Nat, h: Li.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  h

def never(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: An.Bytes(), +us: List<&2, An.Bytes()>, +k: Nat, said: {Ss.End.is_said(Fs.Flow.run(k, p, i, us)) == True{} : Bool}, +m: Word(64n),
  big: Li.Le(Ss.Need.words(Fs.Flow.words(k, p, i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(Nat.min(Word.to_nat(64n, m), 65536n), Nt.Page.words()))) ->
  @+f: Nat -> {Co.Low(f, p, i, us, m, Nil{}) != Nt.End.memory{} : Nt.End}:
  f => Ss.a_run_has_enough_memory(p, ok, i, us, k, said, Nat.min(Word.to_nat(64n, m), 65536n), Co.pages.fit(m),
    le.to(Ss.Need.words(Fs.Flow.words(k, p, i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(Nat.min(Word.to_nat(64n, m), 65536n), Nt.Page.words()), big), f)

# us: the answers that the run uses
def low.all(+p: Fs.Prog, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +m: Word(64n), +tr: Sn.Session.Trace, no: @+f: Nat -> {Co.Low(f, p, i, An.used(rs, An.reqs(tr)), m, Nil{}) != Nt.End.memory{} : Nt.End},
  h: Co.Lows(p, i, An.used(rs, An.reqs(tr)), tr)) -> Enough(p, i, rs, m, tr):
  (+f, k) = h
  (f, An.same.run(f, Rup.Source.program(Ss.Prog.source(p)), i, rs, Nat.min(Word.to_nat(64n, m), 65536n), Nil{}, tr, decide(Co.Low(f, p, i, An.used(rs, An.reqs(tr)), m, Nil{}), tr, k(m, Nil{}), no(f))))

# us: the answers that the run uses
def enough.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  +m: Word(64n), +g: {Sn.Session.gives.of(Some{ds}, ns, i, An.used(rs, An.reqs(tr))) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, +L: Nat, +e: {Sn.Session.largest.of(Some{ds}, ns, i, An.used(rs, An.reqs(tr))) == L : Nat},
  hi: An.Few(Con{i, An.used(rs, An.reqs(tr))}, L), big: Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n))),
  h: &k: Nat -> {Fs.Flow.run(k, Pr.Book.prog(n, ds, hs), i, An.used(rs, An.reqs(tr))) == Nu.Trace.end(tr) : Nt.End}) -> Enough(Pr.Book.prog(n, ds, hs), i, rs, m, tr):
  (+k, r) = h
  +p = Pr.Book.prog(n, ds, hs)
  +us = An.used(rs, An.reqs(tr))
  ran(Fs.Flow.run(k, p, i, us), tr, Enough(p, i, rs, m, tr), r, s => q => low.all(p, i, rs, m, tr, never(p, ok, i, us, k, s, m,
    book.need(n, ds, hs, hs.ok, i, us, ns, tr, g, L, e, hi, k, Nat.min(Word.to_nat(64n, m), 65536n), big, Pr.prog.words(n, ds, hs, hs.ok, i, us, k))), to.low(p, ok, i, us, tr, k, q)))

def enough.used(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +m: Word(64n),
  big: Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs))), 16777216n), Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n))),
  u: An.Used(ds, ns, i, rs, An.used(rs, An.reqs(tr)), tr)) -> Enough(Pr.Book.prog(n, ds, hs), i, rs, m, tr):
  (+g, (+e, hi)) = u
  enough.at(n, ds, hs, hs.ok, ok, i, rs, ns, tr, m, g, Sn.Session.largest.of(Some{ds}, ns, i, rs), e, hi, big, Co.eval.flow(n, ds, hs, hs.ok, i, An.used(rs, An.reqs(tr)), ns, tr, g))

# what Eval says of the book ds, its program says, with the memory of README 3.1 and an
# engine that grants each grow
def enough(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +i: An.Bytes(), +rs: List<&2, An.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +m: Word(64n),
  h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>},
  big: Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs))), 16777216n), Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n)))) -> Enough(Pr.Book.prog(n, ds, hs), i, rs, m, tr):
  enough.used(n, ds, hs, hs.ok, ok, i, rs, ns, tr, m, big, An.eval.used(ds, ns, i, rs, tr, h))
