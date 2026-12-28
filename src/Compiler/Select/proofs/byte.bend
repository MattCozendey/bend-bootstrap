# selection: Rt.byte
# ==================
#
# Law byte (done_spec.bend). Rt.bits reads a constructor for each bit (ctor_open.bend), and
# Rt.bit another one for the bit itself. byte_read.bend says that Flow reads the same.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_arm.bend as Sm
import ./sim_good.bend as Sg
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./turn_input.bend as Ti
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./ctor_open.bend as Co
import ./byte_read.bend as Rd

# Heaps with a new memory
# -----------------------

# the run r of n steps ends with the word w, and only the memory of h is new; or it takes more
# steps, and n is below b
def Ends(+h: Ss.Here, +a: Nat, +k: Nat, +b: Nat, +n: Nat, +w: Nt.Wd, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({r == Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res}, Ds.Here.keeps(h, m, a, k))))

def ends.eq(-h: Ss.Here, -a: Nat, -k: Nat, -b: Nat, -n: Nat, -w: Nt.Wd, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Ends(h, a, k, b, n, w, q)) -> Ends(h, a, k, b, n, w, r):
  %Equal.sym(Nt.Res, r, q, e) : Ends(h, a, k, b, n, w, _)
  g

def ends.word(-h: Ss.Here, -a: Nat, -k: Nat, -b: Nat, -n: Nat, -w: Nt.Wd, -v: Nt.Wd, -r: Nt.Res, e: {v == w : Nt.Wd}, g: Ends(h, a, k, b, n, v, r)) -> Ends(h, a, k, b, n, w, r):
  %e : Ends(h, a, k, b, n, _, r)
  g

def ends.less(-h: Ss.Here, -a: Nat, -k: Nat, +b: Nat, +c: Nat, +le: Gc.Le(b, c), +n: Nat, -w: Nt.Wd, -r: Nt.Res, g: Ends(h, a, k, b, n, w, r)) -> Ends(h, a, k, c, n, w, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, K.lt.le.lt(n, b, c, lt, le))}
    case Inr{o}:
      Inr{o}

# one step before
def ends.step(-h: Ss.Here, -a: Nat, -k: Nat, -b: Nat, -n: Nat, -w: Nt.Wd, -r: Nt.Res, g: Ends(h, a, k, b, n, w, r)) -> Ends(h, a, k, 1n+b, 1n+n, w, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, lt)}
    case Inr{o}:
      Inr{o}

def keeps.trans(h: Ss.Here, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, +k: Nat, one: Ds.Here.keeps(h, m, a, k), two: Ds.Here.keeps(Ds.Here.with(h, m), n, a, k)) -> Ds.Here.keeps(h, n, a, k):
  match h one two:
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{ka, Tuple{wa, _}} Tuple{kb, Tuple{wb, fb}}:
      (Ah.keeps.trans(m0, new, old, m, new, old, n, new, old, ka, kb), (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), Hp.Mem.words(k, m0, a), wb, wa), fb))

def with.twice(h: Ss.Here, -m: List<&2, Nt.Wd>, -n: List<&2, Nt.Wd>) -> {Ds.Here.with(Ds.Here.with(h, m), n) == Ds.Here.with(h, n) : Ss.Here}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

# a run from the heap with the memory m
def ends.after(+h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, -b: Nat, -n: Nat, +w: Nt.Wd, +r: Nt.Res, +one: Ds.Here.keeps(h, m, a, k), g: Ends(Ds.Here.with(h, m), a, k, b, n, w, r)) -> Ends(h, a, k, b, n, w, r):
  match g:
    case Inl{o}:
      Inl{o}
    case Inr{Tuple{+m2, Tuple{e, two}}}:
      Inr{(m2, ((%with.twice(h, m, m2) : {r == Nt.Res.ret{w, Ss.Here.state(_)} : Nt.Res}; e : {r == Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m2))} : Nt.Res}), keeps.trans(h, m, m2, a, k, one, two)))}

def with.live(x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, keeps: Ds.Here.keeps(h, m, a, k), live: Ss.Here.live(x, h)) -> Ss.Here.live(x, Ds.Here.with(h, m)):
  match h keeps:
    case Ss.Here{m0, r, g, new, old} Tuple{_, Tuple{_, flats}}:
      Sh.flats.in(x, m0, m, r, g, new, old, live, flats)

def with.spare(x: Ss.Fix, h: Ss.Here, -m: List<&2, Nt.Wd>, spare: Ds.Here.spare(x, h)) -> Ds.Here.spare(x, Ds.Here.with(h, m)):
  match x h:
    case Ss.Fix{_, _, _, _, _} Ss.Here{_, _, _, _, _}:
      spare

def with.past(h: Ss.Here, -m: List<&2, Nt.Wd>, -a: Nat, past: Ds.Here.past(h, a)) -> Ds.Here.past(Ds.Here.with(h, m), a):
  match h:
    case Ss.Here{_, _, _, _, _}:
      past

def with.holds(h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, keeps: Ds.Here.keeps(h, m, a, k), +z: Gc.Tree, +w: Nt.Wd, +hw: Ss.Here.holds(h, z, w)) -> Ss.Here.holds(Ds.Here.with(h, m), z, w):
  match h keeps:
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{+ks, _}:
      Ah.keep(z, m0, new, old, m, new, old, ks, w, hw)

# Instructions
# ------------

def No() -> Nt.Ins:
  Rt.Ret(Nt.Wd.none{})

def no.run(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {Rf.Runs(x, n, No(), ls, c) == Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.none{}}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.none{}, Rk.exp.imm(c, Nt.Wd.none{}, ls))

# the word w in the heap with the memory m
def ret.ends(+h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, -b: Nat, -n: Nat, +w: Nt.Wd, +r: Nt.Res, keeps: Ds.Here.keeps(h, m, a, k), e: {r == Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res}) -> Ends(h, a, k, b, n, w, r):
  Inr{(m, (e, keeps))}

# whether the constructor u in the local i has the name j and l fields
def exact.if(+x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +l: Nat, +i: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here, +u: Fl.Val, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(j) == Sl.Tree.none{} : Sl.Tree}, o: Co.Opened(c, u, w)) ->
  {Rf.Runs(x, n, Rt.If.ctor(j, l, Rt.L(i), e, f), ls, c) == Rf.Runs(x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), j, l), e, f), ls, c) : Nt.Res}:
  Sr.run.if(n, Co.Is.exact(Fl.Val.view(u), j, l), Nt.Test.exact{j, l}, Rt.L(i), Sl.Exp.any(), e, f, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.one(c, Nt.Test.exact{j, l}, Rt.L(i), ls, w, Co.Is.exact(Fl.Val.view(u), j, l), Rk.exp.loc(c, i, ls, w, g), Co.open.exact(u, c, w, j, l, nn, o)))

# Rt.bit
# ------

def Bit.name(b: Bool) -> List<&2, Word(8n)>:
  Nt.Name.bool(b)

def Bit.no() -> Nt.Ins:
  Rt.If.ctor(Bit.name(False{}), 0n, Rt.L(1n), Rt.Ret(Nt.Wd.ctor{Bit.name(False{})}), No())

def Bit.test() -> Nt.Ins:
  Rt.If.ctor(Bit.name(True{}), 0n, Rt.L(1n), Rt.Ret(Nt.Wd.ctor{Bit.name(True{})}), Bit.no())

def Bit.code() -> Nt.Ins:
  Rt.Ctor(Rt.L(0n), Bit.test())

def bit.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.bit()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.bit()}, 1n, Bit.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

def Bit.word(b: Maybe<&2, Bool>) -> Nt.Wd:
  match b:
    case Some{b0}:
      Nt.Wd.ctor{Bit.name(b0)}
    case None{}:
      Nt.Wd.none{}

def ctor.ret(+x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {Rf.Runs(x, n, Rt.Ret(Nt.Wd.ctor{j}), ls, c) == Nt.Res.ret{Nt.Wd.ctor{j}, Ss.Here.state(c)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.ctor{j}}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.ctor{j}, Rk.exp.imm(c, Nt.Wd.ctor{j}, ls))

# the two tests, b1 and b2
def bit.pick(b1: Bool, b2: Bool, +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +c: Ss.Here, one: {Rf.Runs(x, n, Bit.test(), ls, c) == Rf.Runs(x, n, Sr.Pick(b1, Rt.Ret(Nt.Wd.ctor{Bit.name(True{})}), Bit.no()), ls, c) : Nt.Res},
  two: {Rf.Runs(x, n, Bit.no(), ls, c) == Rf.Runs(x, n, Sr.Pick(b2, Rt.Ret(Nt.Wd.ctor{Bit.name(False{})}), No()), ls, c) : Nt.Res}) -> {Rf.Runs(x, n, Bit.test(), ls, c) == Nt.Res.ret{Bit.word(Pg.Program.unbit.if(b1, b2)), Ss.Here.state(c)} : Nt.Res}:
  match b1 b2:
    case True{} _:
      Equal.trans(Nt.Res, Rf.Runs(x, n, Bit.test(), ls, c), Rf.Runs(x, n, Rt.Ret(Nt.Wd.ctor{Bit.name(True{})}), ls, c), Nt.Res.ret{Nt.Wd.ctor{Bit.name(True{})}, Ss.Here.state(c)}, one, ctor.ret(x, n, Bit.name(True{}), ls, c))
    case False{} True{}:
      Equal.trans(Nt.Res, Rf.Runs(x, n, Bit.test(), ls, c), Rf.Runs(x, n, Bit.no(), ls, c), Nt.Res.ret{Nt.Wd.ctor{Bit.name(False{})}, Ss.Here.state(c)}, one,
        Equal.trans(Nt.Res, Rf.Runs(x, n, Bit.no(), ls, c), Rf.Runs(x, n, Rt.Ret(Nt.Wd.ctor{Bit.name(False{})}), ls, c), Nt.Res.ret{Nt.Wd.ctor{Bit.name(False{})}, Ss.Here.state(c)}, two, ctor.ret(x, n, Bit.name(False{}), ls, c)))
    case False{} False{}:
      Equal.trans(Nt.Res, Rf.Runs(x, n, Bit.test(), ls, c), Rf.Runs(x, n, Bit.no(), ls, c), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c)}, one,
        Equal.trans(Nt.Res, Rf.Runs(x, n, Bit.no(), ls, c), Rf.Runs(x, n, No(), ls, c), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c)}, two, no.run(x, n, ls, c)))

def bit.goes(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +w: Nt.Wd, +v: Fl.Val, +r: Nt.Res, g: Co.Goes(x, h, a, k, n, Bit.test(), [w], Dr.Val.read(v), r)) -> Ends(h, a, k, 1n+Ss.Helper.steps(x), n, Bit.word(Rd.Bit.of(Dr.Read(v))), r):
  match g:
    case Inl{o}:
      Inl{o}
    case Inr{Tuple{+m, Tuple{+w3, Tuple{e, Tuple{keeps, o1}}}}}:
      +c = Ds.Here.with(h, m)
      +ls = {[w, w3] : List<&2, Nt.Wd>}
      +u = Dr.Val.read(v)
      +o = {o1 : Co.Opened(c, u, w3)}
      ret.ends(h, m, a, k, 1n+Ss.Helper.steps(x), n, Bit.word(Rd.Bit.of(Dr.Read(v))), r, keeps, Equal.trans(Nt.Res, r, Rf.Runs(x, n, Bit.test(), ls, c), Nt.Res.ret{Bit.word(Rd.Bit.of(Dr.Read(v))), Ss.Here.state(c)}, e,
        bit.pick(Co.Is.exact(Fl.Val.view(u), Bit.name(True{}), 0n), Co.Is.exact(Fl.Val.view(u), Bit.name(False{}), 0n), x, n, ls, c, exact.if(x, n, Bit.name(True{}), 0n, 1n, Rt.Ret(Nt.Wd.ctor{Bit.name(True{})}), Bit.no(), ls, c, u, w3, {==}, {==}, o),
          exact.if(x, n, Bit.name(False{}), 0n, 1n, Rt.Ret(Nt.Wd.ctor{Bit.name(False{})}), No(), ls, c, u, w3, {==}, {==}, o))))

# LEMMA: Rt.bit gives the bit that v is, or none
def bit.ends(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +past: Ds.Here.past(h, a), +k: Nat, +n: Nat) ->
  Ends(h, a, k, 1n+Ss.Helper.steps(x), n, Bit.word(Rd.Bit.of(Dr.Read(v))), Ss.Helper.run(x, n, Rt.Rt.bit(), [w], h)):
  ends.eq(h, a, k, 1n+Ss.Helper.steps(x), n, Bit.word(Rd.Bit.of(Dr.Read(v))), Ss.Helper.run(x, n, Rt.Rt.bit(), [w], h), Rf.Runs(x, n, Bit.code(), [w], h), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.bit()}, 1n, Bit.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x), bit.found(x), {==}),
    bit.goes(x, h, a, k, n, w, v, Rf.Runs(x, n, Bit.code(), [w], h), Co.open.run(x, fine, h, live, spare, v, term, good, w, holds, a, past, k, n, Rt.L(0n), Bit.test(), [w], Rk.exp.loc(h, 0n, [w], w, {==}))))

# The bits
# --------

# the bits acc, then the bits u
def Glue(l: Nat, +j: Nat, acc: Word(j), u: Word(l)) -> Nt.Wd:
  match l u:
    case 0n WNil{}:
      Nt.Wd.word{j, acc}
    case 1n+p WCon{c, t}:
      Glue(p, 1n+j, Nt.Word.snoc(j, acc, c), t)

# the word that Rt.bits gives after the bits acc, when m are the bits left
def Out(+l: Nat, +j: Nat, acc: Word(j), m: Maybe<&2, Word(l)>) -> Nt.Wd:
  match m:
    case Some{u}:
      Glue(l, j, acc, u)
    case None{}:
      Nt.Wd.none{}

def glue.all(u: Word(8n)) -> {Glue(8n, 0n, WNil{}, u) == Nt.Wd.word{8n, u} : Nt.Wd}:
  match u:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}:
      {==}

def out.byte(m: Maybe<&2, Word(8n)>) -> {Out(8n, 0n, WNil{}, m) == Ds.Byte.word(m) : Nt.Wd}:
  match m:
    case Some{u}:
      glue.all(u)
    case None{}:
      {==}

def out.nobit(+p: Nat, +j: Nat, +acc: Word(j), ok: Bool, w: Maybe<&2, Word(p)>) -> {Nt.Wd.none{} == Out(1n+p, j, acc, Pg.Program.unword.con(p, ok, None{}, w)) : Nt.Wd}:
  %Rd.con.nobit(p, ok, w) : {Nt.Wd.none{} == Out(1n+p, j, acc, _) : Nt.Wd}
  {==}

def out.bit(+p: Nat, +j: Nat, +acc: Word(j), +c: Bool, w: Maybe<&2, Word(p)>) -> {Out(p, 1n+j, Nt.Word.snoc(j, acc, c), w) == Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Some{c}, w)) : Nt.Wd}:
  match w:
    case None{}:
      {==}
    case Some{_}:
      {==}

def snoc.run(b: Bool, +j: Nat, +acc: Word(j), +fit: {Nat.is_le(1n+j, 32n) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.snoc{}, Nt.Wd.ctor{Bit.name(b)}, Nt.Wd.word{j, acc}) == Some{Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, b)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_le(1n+j, 32n), True{}, fit) : {Nt.Op.fit(_, Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, True{})}) == Some{Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, True{})}} : Maybe<&2, Nt.Wd>}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_le(1n+j, 32n), True{}, fit) : {Nt.Op.fit(_, Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, False{})}) == Some{Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, False{})}} : Maybe<&2, Nt.Wd>}
      {==}

# numbers: j bits are read, and 1 + p are left of 8
def one.more(+p: Nat, +j: Nat, +le: Gc.Le(Nat.add(1n+p, j), 8n)) -> Gc.Le(Nat.add(p, 1n+j), 8n):
  L.lin([p, j], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.C{8n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{8n}}], (le, Unit{}), {==})

def bits.fit(+p: Nat, +j: Nat, +le: Gc.Le(Nat.add(1n+p, j), 8n)) -> {Nat.is_le(1n+j, 32n) == True{} : Bool}:
  L.lin([p, j], L.P{L.C{1n}, L.V{1n}}, L.C{32n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{8n}}], (le, Unit{}), {==})

def left.fits(+p: Nat, +j: Nat, +le: Gc.Le(Nat.add(1n+p, j), 8n)) -> {Nt.Nat.fits(p) == True{} : Bool}:
  Ft.fits.le(p, 8, L.lin([p, j], L.V{0n}, L.C{8n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{8n}}], (le, Unit{}), {==}))

# The code of Rt.bits
# -------------------

# after Rt.bit, whose word is in the local 6
def Bits.more() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(6n), No(), Rt.Go(Rt.Rt.bits(), [Rt.L(5n), Nt.Exp.op{Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n)}, Rt.Sub(Rt.L(2n), Rt.N(1n))]))

def Bits.call() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.bit(), [Rt.L(4n)], Bits.more()}

def Bits.rest() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 1n}, Bits.call()}

def Bits.con() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 0n}, Bits.rest()}

def Bits.step() -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.wcon(), 2n, Rt.L(3n), Bits.con(), No())

def Bits.last() -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.wnil(), 0n, Rt.L(3n), Nt.Ins.ret{Rt.L(1n)}, No())

def Bits.code() -> Nt.Ins:
  Rt.Eq(Rt.L(2n), Rt.N(0n), Rt.Ctor(Rt.L(0n), Bits.last()), Rt.Ctor(Rt.L(0n), Bits.step()))

def bits.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.bits()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.bits()}, 3n, Bits.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

# w: the bits that are left, l of them; acc: the j bits before
def Args(+w: Nt.Wd, +j: Nat, +acc: Word(j), +l: Nat) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.word{j, acc}, Nt.Wd.num{l}]

# the run r ends with the word w in the heap h
def ends.self(+h: Ss.Here, +a: Nat, +k: Nat, -b: Nat, -n: Nat, +w: Nt.Wd, +r: Nt.Res, e: {r == Nt.Res.ret{w, Ss.Here.state(h)} : Nt.Res}, s: Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, Ds.Here.keeps(h, m, a, k)))) -> Ends(h, a, k, b, n, w, r):
  (+m, (+eh, keeps)) = s
  Inr{(m, ((%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {r == Nt.Res.ret{w, Ss.Here.state(_)} : Nt.Res}; e : {r == Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res}), keeps))}

# No bits left
# ------------

def last.pick(b: Bool, +x: Ss.Fix, +n: Nat, +j: Nat, +acc: Word(j), +ls: List<&2, Nt.Wd>, +c: Ss.Here, loc: {Nt.Wds.get(ls, 1n) == Some{Nt.Wd.word{j, acc}} : Maybe<&2, Nt.Wd>}, one: {Rf.Runs(x, n, Bits.last(), ls, c) == Rf.Runs(x, n, Sr.Pick(b, Nt.Ins.ret{Rt.L(1n)}, No()), ls, c) : Nt.Res}) ->
  {Rf.Runs(x, n, Bits.last(), ls, c) == Nt.Res.ret{Out(0n, j, acc, Pg.Program.unword.nil(b)), Ss.Here.state(c)} : Nt.Res}:
  match b:
    case True{}:
      Equal.trans(Nt.Res, Rf.Runs(x, n, Bits.last(), ls, c), Rf.Runs(x, n, Nt.Ins.ret{Rt.L(1n)}, ls, c), Nt.Res.ret{Nt.Wd.word{j, acc}, Ss.Here.state(c)}, one,
        Sr.run.ret(n, Rt.L(1n), ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.word{j, acc}, Rk.exp.loc(c, 1n, ls, Nt.Wd.word{j, acc}, loc)))
    case False{}:
      Equal.trans(Nt.Res, Rf.Runs(x, n, Bits.last(), ls, c), Rf.Runs(x, n, No(), ls, c), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c)}, one, no.run(x, n, ls, c))

def last.goes(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +w: Nt.Wd, +j: Nat, +acc: Word(j), +v: Fl.Val, +r: Nt.Res, g: Co.Goes(x, h, a, k, n, Bits.last(), Args(w, j, acc, 0n), Dr.Val.read(v), r)) -> Ends(h, a, k, 1n+Ss.Helper.steps(x), n, Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), r):
  match g:
    case Inl{o}:
      Inl{o}
    case Inr{Tuple{+m, Tuple{+w3, Tuple{e, Tuple{keeps, o1}}}}}:
      +c = Ds.Here.with(h, m)
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{0n}, w3] : List<&2, Nt.Wd>}
      +u = Dr.Val.read(v)
      ret.ends(h, m, a, k, 1n+Ss.Helper.steps(x), n, Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), r, keeps, Equal.trans(Nt.Res, r, Rf.Runs(x, n, Bits.last(), ls, c), Nt.Res.ret{Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), Ss.Here.state(c)}, e,
        last.pick(Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wnil(), 0n), x, n, j, acc, ls, c, {==}, exact.if(x, n, Pg.Program.name.wnil(), 0n, 3n, Nt.Ins.ret{Rt.L(1n)}, No(), ls, c, u, w3, {==}, {==}, o1))))

# A constructor of two fields
# ---------------------------

# the constructor t is no wcon of two fields, or it is one with the fields b and r
def Two(+p: Nat, +t: Maybe<&2, Fl.View>) -> Data:
  Gc.Alt(Gc.And({Co.Is.exact(t, Pg.Program.name.wcon(), 2n) == False{} : Bool}, {Rd.Step.of(p, t) == None{} : Maybe<&2, Word(1n+p)>}),
    Hp.Ex(List<&2, Word(8n)>, k => Hp.Ex(Fl.Val, b => Hp.Ex(Fl.Val, r => Gc.And({t == Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == True{} : Bool})))))

def two.name(e: Bool, +p: Nat, +k: List<&2, Word(8n)>, +b: Fl.Val, +r: Fl.Val, +ek: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == e : Bool}) -> Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nil{}}}}}):
  match e:
    case True{}:
      Inr{(k, (b, (r, ({==}, ek))))}
    case False{}:
      Inl{((%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.wcon()), False{}, ek) : {Bool.and(_, True{}) == False{} : Bool}; {==}),
        (%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.wcon()), False{}, ek) : {Pg.Program.unword.con(p, _, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{}))) == None{} : Maybe<&2, Word(1n+p)>}; {==}))}

def two.end(vs: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +b: Fl.Val, +r: Fl.Val, good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}):
  match vs:
    case Fl.Val.lab{+k0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.lab{k0}}}}}), good)
    case Fl.Val.rfl{}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.rfl{}}}}}), good)
    case Fl.Val.opq{}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.opq{}}}}}), good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.tup{q0, a0, b0}}}}}), good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.ctor{k0, vs0}}}}}), good)
    case Fl.Val.nat{+n0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nat{n0}}}}}), good)
    case Fl.Val.u32{+u0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.u32{u0}}}}}), good)
    case Fl.Val.word{+n0, +w0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.word{n0, w0}}}}}), good)
    case Fl.Val.odd{+k0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.odd{k0}}}}}), good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.fun{f0, vs0}}}}}), good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.exp{f0, vs0}}}}}), good)
    case Fl.Val.nil{}:
      two.name(Sd.Name.is_eq(k, Pg.Program.name.wcon()), p, k, b, r, {==})
    case Fl.Val.con{+a0, +b0}:
      Inl{(K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon())), {==})}

def two.rest(vs: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}):
  match vs:
    case Fl.Val.lab{+k0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.lab{k0}}}}), good)
    case Fl.Val.rfl{}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.rfl{}}}}), good)
    case Fl.Val.opq{}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.opq{}}}}), good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.tup{q0, a0, b0}}}}), good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.ctor{k0, vs0}}}}), good)
    case Fl.Val.nat{+n0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.nat{n0}}}}), good)
    case Fl.Val.u32{+u0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.u32{u0}}}}), good)
    case Fl.Val.word{+n0, +w0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.word{n0, w0}}}}), good)
    case Fl.Val.odd{+k0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.odd{k0}}}}), good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.fun{f0, vs0}}}}), good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.exp{f0, vs0}}}}), good)
    case Fl.Val.nil{}:
      Inl{(K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon())), {==})}
    case Fl.Val.con{+a0, +b0}:
      two.end(b0, p, k, b, a0, Rk.field.rest(a0, b0, good))

def two.fields(vs: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Two(p, Some{Fl.View{k, vs}}):
  match vs:
    case Fl.Val.lab{+k0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.lab{k0}}}), good)
    case Fl.Val.rfl{}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.rfl{}}}), good)
    case Fl.Val.opq{}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.opq{}}}), good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.tup{q0, a0, b0}}}), good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.ctor{k0, vs0}}}), good)
    case Fl.Val.nat{+n0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.nat{n0}}}), good)
    case Fl.Val.u32{+u0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.u32{u0}}}), good)
    case Fl.Val.word{+n0, +w0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.word{n0, w0}}}), good)
    case Fl.Val.odd{+k0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.odd{k0}}}), good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.fun{f0, vs0}}}), good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.exp{f0, vs0}}}), good)
    case Fl.Val.nil{}:
      Inl{(K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon())), {==})}
    case Fl.Val.con{+a0, +b0}:
      two.rest(b0, p, k, a0, Rk.field.rest(a0, b0, good))

def two.of(t: Maybe<&2, Fl.View>, +p: Nat, good: Ss.T(Sg.Fields.good(t))) -> Two(p, t):
  match t:
    case Some{Fl.View{+k, +vs}}:
      two.fields(vs, p, k, good)
    case None{}:
      Inl{({==}, {==})}

def made.good(u: Fl.Val, c: Ss.Here, +j: Nat, m: Co.Made(u, c, j)) -> Ss.T(Sg.Fields.good(Fl.Val.view(u))):
  match u c m:
    case Fl.Val.ctor{+k0, +vs0} Ss.Here{+m0, +r, +g, +new, +old} Tuple{good, _}:
      good
    case Fl.Val.odd{+k0} Ss.Here{_, _, _, _, _} _:
      {==}
    case Fl.Val.lab{+k0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.lab{k0}))), no)
    case Fl.Val.rfl{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.rfl{}))), no)
    case Fl.Val.opq{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.opq{}))), no)
    case Fl.Val.tup{+q0, +a0, +b0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.tup{q0, a0, b0}))), no)
    case Fl.Val.nat{+n0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.nat{n0}))), no)
    case Fl.Val.u32{+u0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.u32{u0}))), no)
    case Fl.Val.word{+n0, +w0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.word{n0, w0}))), no)
    case Fl.Val.fun{+f0, +vs0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.fun{f0, vs0}))), no)
    case Fl.Val.exp{+f0, +vs0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.exp{f0, vs0}))), no)
    case Fl.Val.nil{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.nil{}))), no)
    case Fl.Val.con{+a0, +b0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.con{a0, b0}))), no)

# the fields of a constructor in a local are good
def opened.good(+u: Fl.Val, +c: Ss.Here, +w: Nt.Wd, o: Co.Opened(c, u, w)) -> Ss.T(Sg.Fields.good(Fl.Val.view(u))):
  match o:
    case Inl{Tuple{+j, Tuple{_, Tuple{_, Tuple{good, _}}}}}:
      Sg.view.good(u, good)
    case Inr{Tuple{+j, Tuple{_, m}}}:
      made.good(u, c, j, m)

# The step
# --------

# what Rt.bits does with p bits left, in any heap
def Again(+x: Ss.Fix, +a: Nat, +k: Nat, +p: Nat) -> Type:
  @+c: Ss.Here -> @+live: Ss.Here.live(x, c) -> @+spare: Ds.Here.spare(x, c) -> @+past: Ds.Here.past(c, a) -> @+v: Fl.Val -> @+term: Ss.T(Fl.Val.is_term(v)) -> @+good: Ss.T(Re.Val.is_good(v, Re.Place.value{})) -> @+w: Nt.Wd -> @+holds: Ss.Here.holds(c, Re.Tree.of(v), w) ->
    @+j: Nat -> @+acc: Word(j) -> @+fit: Gc.Le(Nat.add(p, j), 8n) -> @+n: Nat ->
      Ends(c, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(p, j, acc, Pg.Program.unword(p, Fs.Val.term(v, False{}))), Ss.Helper.run(x, n, Rt.Rt.bits(), Args(w, j, acc, p), c))

def bits.jump(+b: Bool, +x: Ss.Fix, +p: Nat, +q: Nat, +c: Ss.Here, +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd) ->
  {Rf.Runs(x, 1n+q, Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Nt.Wd.ctor{Bit.name(b)}], c) == Ss.Helper.run(x, q, Rt.Rt.bits(), Args(w5, 1n+j, Nt.Word.snoc(j, acc, b), p), c) : Nt.Res}:
  +v = {Nt.Wd.ctor{Bit.name(b)} : Nt.Wd}
  +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, v] : List<&2, Nt.Wd>}
  +e1 = {Nt.Exp.op{Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n)} : Nt.Exp}
  +e2 = Rt.Sub(Rt.L(2n), Rt.N(1n))
  +go = Rt.Go(Rt.Rt.bits(), [Rt.L(5n), e1, e2])
  +y = {Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, b)} : Nt.Wd}
  +z = {Nt.Wd.num{p} : Nt.Wd}
  Equal.trans(Nt.Res, Rf.Runs(x, 1n+q, Bits.more(), ls, c), Rf.Runs(x, 1n+q, go, ls, c), Ss.Helper.run(x, q, Rt.Rt.bits(), Args(w5, 1n+j, Nt.Word.snoc(j, acc, b), p), c),
    Sr.run.if(1n+q, False{}, Nt.Test.none{}, Rt.L(6n), Sl.Exp.any(), No(), go, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.one(c, Nt.Test.none{}, Rt.L(6n), ls, v, False{}, Rk.exp.loc(c, 6n, ls, v, {==}), {==})),
    Sr.run.jump(q, Nt.Fn.rt{Rt.Rt.bits()}, [Rt.L(5n), e1, e2], ls, Ss.Here.state(c), Ss.Fix.fs(x), [w5, y, z], Rk.exps.con(c, Rt.L(5n), [e1, e2], ls, w5, [y, z], Rk.exp.loc(c, 5n, ls, w5, {==}),
      Rk.exps.con(c, e1, [e2], ls, y, [z], Rk.exp.op(c, Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n), ls, v, Nt.Wd.word{j, acc}, Some{y}, Rk.exp.loc(c, 6n, ls, v, {==}), Rk.exp.loc(c, 1n, ls, Nt.Wd.word{j, acc}, {==}), snoc.run(b, j, acc, bits.fit(p, j, fit))),
        Rk.exps.con(c, e2, Nil{}, ls, z, Nil{}, Rk.exp.op(c, Nt.Op.sub{}, Rt.L(2n), Rt.N(1n), ls, Nt.Wd.num{1n+p}, Nt.Wd.num{1n}, Some{z}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{1n+p}, {==}), Rk.exp.imm(c, Nt.Wd.num{1n}, ls), Ti.one.less(p, left.fits(p, j, fit))), Rk.exps.nil(c, ls))))))

# Rt.bit gave the bit mb, or none
def step.bit(mb: Maybe<&2, Bool>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +p: Nat, +q: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +w4: Nt.Wd, +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +w5: Nt.Wd, +hr: Ss.Here.holds(c, Re.Tree.of(r), w5), again: Again(x, a, k, p)) ->
  Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Rf.Runs(x, 1n+q, Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Bit.word(mb)], c)):
  match mb:
    case Some{+b}:
      +y = {Nt.Word.snoc(j, acc, b) : Word(1n+j)}
      +u = Pg.Program.unword(p, Fs.Val.term(r, False{}))
      +out = Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Some{b}, u))
      +run = Ss.Helper.run(x, q, Rt.Rt.bits(), Args(w5, 1n+j, y, p), c)
      ends.eq(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, out, Rf.Runs(x, 1n+q, Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Nt.Wd.ctor{Bit.name(b)}], c), run, bits.jump(b, x, p, q, c, w, j, acc, fit, w3, w4, w5),
        ends.step(c, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), q, out, run, ends.word(c, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), q, out, Out(p, 1n+j, y, u), run, out.bit(p, j, acc, b, u), again(c, live, spare, past, r, tr, gr, w5, hr, 1n+j, y, one.more(p, j, fit), q))))
    case None{}:
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Nt.Wd.none{}] : List<&2, Nt.Wd>}
      +go = Rt.Go(Rt.Rt.bits(), [Rt.L(5n), Nt.Exp.op{Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n)}, Rt.Sub(Rt.L(2n), Rt.N(1n))])
      +run = Rf.Runs(x, 1n+q, Bits.more(), ls, c)
      ends.word(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, None{}, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Wd.none{}, run, out.nobit(p, j, acc, True{}, Pg.Program.unword(p, Fs.Val.term(r, False{}))),
        ends.self(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Nt.Wd.none{}, run, Equal.trans(Nt.Res, run, Rf.Runs(x, 1n+q, No(), ls, c), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c)},
          Sr.run.if(1n+q, True{}, Nt.Test.none{}, Rt.L(6n), Sl.Exp.any(), No(), go, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.one(c, Nt.Test.none{}, Rt.L(6n), ls, Nt.Wd.none{}, True{}, Rk.exp.loc(c, 6n, ls, Nt.Wd.none{}, {==}), {==})),
          no.run(x, 1n+q, ls, c)), Co.with.self(x, c, live, a, k)))

def step.then(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +p: Nat, +q: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +w4: Nt.Wd, +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +w5: Nt.Wd, +hr: Ss.Here.holds(c, Re.Tree.of(r), w5), +mb: Maybe<&2, Bool>, +r1: Nt.Res, s: Ends(c, a, k, 1n+Ss.Helper.steps(x), q, Bit.word(mb), r1), again: Again(x, a, k, p)) ->
  Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Res.then(r1, v0 => s2 => Nt.Ins.run(1n+q, Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x)))):
  match s:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Res.then(_, v0 => s2 => Nt.Ins.run(1n+q, Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x))))
      Inl{({==}, K.lt.le.lt(q, 1n+Ss.Helper.steps(x), Nat.add(p, 2n+Ss.Helper.steps(x)), lt, L.lin([p, Ss.Helper.steps(x)], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{e, keeps1}}}:
      +keeps = {keeps1 : Ds.Here.keeps(c, m, a, k)}
      +c2 = Ds.Here.with(c, m)
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Bit.word(mb), Ss.Here.state(c2)}, e) : Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Res.then(_, v0 => s2 => Nt.Ins.run(1n+q, Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x))))
      ends.after(c, m, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Rf.Runs(x, 1n+q, Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Bit.word(mb)], c2), keeps,
        step.bit(mb, x, fine, a, k, p, q, c2, with.live(x, c, m, a, k, keeps, live), with.spare(x, c, m, spare), with.past(c, m, a, past), w, j, acc, fit, w3, w4, r, tr, gr, w5, with.holds(c, m, a, k, keeps, Re.Tree.of(r), w5, hr), again))

def step.call(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +p: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +b: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +w4: Nt.Wd, +hb: Ss.Here.holds(c, Re.Tree.of(b), w4), +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +w5: Nt.Wd, +hr: Ss.Here.holds(c, Re.Tree.of(r), w5), again: Again(x, a, k, p)) ->
  Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), Rf.Runs(x, n, Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], c)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5] : List<&2, Nt.Wd>}
      +r1 = Ss.Helper.run(x, q, Rt.Rt.bit(), [w4], c)
      ends.eq(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), Rf.Runs(x, 1n+q, Bits.call(), ls, c), Nt.Res.then(r1, v0 => s2 => Nt.Ins.run(1n+q, Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x))),
        Sr.run.call(q, Rt.Rt.bit(), [Rt.L(4n)], Bits.more(), ls, Ss.Here.state(c), Ss.Fix.fs(x), [w4], r1, Rk.exps.con(c, Rt.L(4n), Nil{}, ls, w4, Nil{}, Rk.exp.loc(c, 4n, ls, w4, {==}), Rk.exps.nil(c, ls)), {==}),
        step.then(x, fine, a, k, p, q, c, live, spare, past, w, j, acc, fit, w3, w4, r, tr, gr, w5, hr, Rd.Bit.of(Dr.Read(b)), r1, bit.ends(x, fine, c, live, spare, b, tb, gb, w4, hb, a, past, k, q), again))

def step.second(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +b: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +w4: Nt.Wd, +hb: Ss.Here.holds(c, Re.Tree.of(b), w4), +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), f: Sm.Field(c, [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], Rt.L(3n), Pg.Program.name.wcon(), 1n, r), again: Again(x, a, k, p)) ->
  Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), Rf.Runs(x, n, Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], c)):
  match f:
    case Tuple{+w5, Tuple{e, h1}}:
      +hr = {h1 : Ss.Here.holds(c, Re.Tree.of(r), w5)}
      ends.eq(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), Rf.Runs(x, n, Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], c), Rf.Runs(x, n, Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], c), Sr.run.let(n, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 1n}, Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], Ss.Here.state(c), Ss.Fix.fs(x), w5, e),
        step.call(n, x, fine, a, k, p, c, live, spare, past, w, j, acc, fit, w3, b, tb, gb, w4, hb, r, tr, gr, w5, hr, again))

def step.first(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +u: Fl.Val, +w3: Nt.Wd, +o: Co.Opened(c, u, w3), +b: Fl.Val, +r: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), Pg.Program.name.wcon())), +ar: {Fl.Val.at(Sm.Val.fields(u), 1n) == Some{r} : Maybe<&2, Fl.Val>}, f: Sm.Field(c, [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], Rt.L(3n), Pg.Program.name.wcon(), 0n, b), again: Again(x, a, k, p)) ->
  Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), Rf.Runs(x, n, Bits.con(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c)):
  match f:
    case Tuple{+w4, Tuple{e, h1}}:
      +hb = {h1 : Ss.Here.holds(c, Re.Tree.of(b), w4)}
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4] : List<&2, Nt.Wd>}
      ends.eq(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), Rf.Runs(x, n, Bits.con(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c), Rf.Runs(x, n, Bits.rest(), ls, c), Sr.run.let(n, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 0n}, Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], Ss.Here.state(c), Ss.Fix.fs(x), w4, e),
        step.second(x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, w3, b, tb, gb, w4, hb, r, tr, gr, Co.open.field(u, 1n, x, fine, c, live, ls, Rt.L(3n), Pg.Program.name.wcon(), r, w3, Rk.exp.loc(c, 3n, ls, w3, {==}), label, ar, {==}, o), again))

# the constructor u in the local 3 is wcon with the fields b and r
def step.con(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +u: Fl.Val, +w3: Nt.Wd, +o: Co.Opened(c, u, w3), +b: Fl.Val, +r: Fl.Val, +k0: List<&2, Word(8n)>, +ev: {Fl.Val.view(u) == Some{Fl.View{k0, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k0, Pg.Program.name.wcon()) == True{} : Bool}, again: Again(x, a, k, p)) ->
  Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, Fl.Val.view(u))), Rf.Runs(x, n, Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c)):
  +t = {Some{Fl.View{k0, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}
  +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3] : List<&2, Nt.Wd>}
  +vs = {Fl.Val.con{r, Fl.Val.nil{}} : Fl.Val}
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : Ss.T(Nt.Label.is(Sv.View.label(_), Pg.Program.name.wcon())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), Pg.Program.name.wcon()))}
  +ab = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{b} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 0n) == Some{b} : Maybe<&2, Fl.Val>}}
  +ar = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{r} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 1n) == Some{r} : Maybe<&2, Fl.Val>}}
  +good = {(%ev : Ss.T(Sg.Fields.good(_)); opened.good(u, c, w3, o)) : Ss.T(Re.Val.is_good(Fl.Val.con{b, vs}, Re.Place.fields{}))}
  +gv = Rk.field.rest(b, vs, good)
  +is2 = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : {Co.Is.exact(_, Pg.Program.name.wcon(), 2n) == True{} : Bool}; (%Equal.sym(Bool, Sd.Name.is_eq(k0, Pg.Program.name.wcon()), True{}, ek) : {Bool.and(_, True{}) == True{} : Bool}; {==})) : {Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n) == True{} : Bool}}
  +run = {Equal.trans(Nt.Res, Rf.Runs(x, n, Bits.step(), ls, c), Rf.Runs(x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), Bits.con(), No()), ls, c), Rf.Runs(x, n, Bits.con(), ls, c), exact.if(x, n, Pg.Program.name.wcon(), 2n, 3n, Bits.con(), No(), ls, c, u, w3, {==}, {==}, o),
    (%Equal.sym(Bool, Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), True{}, is2) : {Rf.Runs(x, n, Sr.Pick(_, Bits.con(), No()), ls, c) == Rf.Runs(x, n, Bits.con(), ls, c) : Nt.Res}; {==})) : {Rf.Runs(x, n, Bits.step(), ls, c) == Rf.Runs(x, n, Bits.con(), ls, c) : Nt.Res}}
  %Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, _)), Rf.Runs(x, n, Bits.step(), ls, c))
  %Equal.sym(Bool, Sd.Name.is_eq(k0, Pg.Program.name.wcon()), True{}, ek) : Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, _, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), Rf.Runs(x, n, Bits.step(), ls, c))
  ends.eq(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), Rf.Runs(x, n, Bits.step(), ls, c), Rf.Runs(x, n, Bits.con(), ls, c), run,
    step.first(x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, u, w3, o, b, r, Rk.field.term(b, vs, good), Rk.field.good(b, vs, good), Rk.field.term(r, Fl.Val.nil{}, gv), Rk.field.good(r, Fl.Val.nil{}, gv), label, ar,
      Co.open.field(u, 0n, x, fine, c, live, ls, Rt.L(3n), Pg.Program.name.wcon(), b, w3, Rk.exp.loc(c, 3n, ls, w3, {==}), label, ab, {==}, o), again))

def step.two(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +u: Fl.Val, +w3: Nt.Wd, +o: Co.Opened(c, u, w3), t: Two(p, Fl.Val.view(u)), again: Again(x, a, k, p)) ->
  Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, Fl.Val.view(u))), Rf.Runs(x, n, Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c)):
  match t:
    case Inl{Tuple{e1, e2}}:
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3] : List<&2, Nt.Wd>}
      +run = Rf.Runs(x, n, Bits.step(), ls, c)
      %Equal.sym(Maybe<&2, Word(1n+p)>, Rd.Step.of(p, Fl.Val.view(u)), None{}, e2) : Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, _), run)
      ends.self(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Nt.Wd.none{}, run, Equal.trans(Nt.Res, run, Rf.Runs(x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), Bits.con(), No()), ls, c), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c)},
        exact.if(x, n, Pg.Program.name.wcon(), 2n, 3n, Bits.con(), No(), ls, c, u, w3, {==}, {==}, o),
        (%Equal.sym(Bool, Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), False{}, e1) : {Rf.Runs(x, n, Sr.Pick(_, Bits.con(), No()), ls, c) == Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c)} : Nt.Res}; no.run(x, n, ls, c))), Co.with.self(x, c, live, a, k))
    case Inr{Tuple{+k0, Tuple{+b, Tuple{+r, Tuple{ev, ek}}}}}:
      step.con(x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, u, w3, o, b, r, k0, ev, ek, again)

def step.goes(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +v: Fl.Val, +r: Nt.Res, g: Co.Goes(x, c, a, k, n, Bits.step(), Args(w, j, acc, 1n+p), Dr.Val.read(v), r), again: Again(x, a, k, p)) ->
  Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), r):
  match g:
    case Inl{o}:
      ends.less(c, a, k, 1n+Ss.Helper.steps(x), 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), L.lin([p, Ss.Helper.steps(x)], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, Nil{}, Unit{}, {==}), n, Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), r, Inl{o})
    case Inr{Tuple{+m, Tuple{+w3, Tuple{e, Tuple{+keeps, o1}}}}}:
      +c1 = Ds.Here.with(c, m)
      +u = Dr.Val.read(v)
      +o = {o1 : Co.Opened(c1, u, w3)}
      +run = Rf.Runs(x, n, Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c1)
      ends.eq(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), r, run, e, ends.after(c, m, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), run, keeps,
        step.two(x, fine, a, k, p, n, c1, with.live(x, c, m, a, k, keeps, live), with.spare(x, c, m, spare), with.past(c, m, a, past), w, j, acc, fit, u, w3, o, two.of(Fl.Val.view(u), p, opened.good(u, c1, w3, o)), again)))

# the test of the number of the bits left
def bits.pick(l: Nat, +x: Ss.Fix, +n: Nat, +c: Ss.Here, +w: Nt.Wd, +j: Nat, +acc: Word(j)) ->
  {Ss.Helper.run(x, n, Rt.Rt.bits(), Args(w, j, acc, l), c) == Rf.Runs(x, n, Rt.Ctor(Rt.L(0n), Bool.pick(Nt.Ins, Nat.is_eq(l, 0n), Bits.last(), Bits.step())), Args(w, j, acc, l), c) : Nt.Res}:
  match l:
    case 0n:
      +ls = Args(w, j, acc, 0n)
      +one = Rt.Ctor(Rt.L(0n), Bits.last())
      +two = Rt.Ctor(Rt.L(0n), Bits.step())
      Equal.trans(Nt.Res, Ss.Helper.run(x, n, Rt.Rt.bits(), ls, c), Rf.Runs(x, n, Bits.code(), ls, c), Rf.Runs(x, n, one, ls, c), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.bits()}, 3n, Bits.code(), ls, Ss.Here.state(c), Ss.Fix.fs(x), bits.found(x), {==}),
        Sr.run.if(n, True{}, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), one, two, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.two(c, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Some{True{}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{0n}, {==}), Rk.exp.imm(c, Nt.Wd.num{0n}, ls), {==})))
    case 1n+(+p):
      +ls = Args(w, j, acc, 1n+p)
      +one = Rt.Ctor(Rt.L(0n), Bits.last())
      +two = Rt.Ctor(Rt.L(0n), Bits.step())
      Equal.trans(Nt.Res, Ss.Helper.run(x, n, Rt.Rt.bits(), ls, c), Rf.Runs(x, n, Bits.code(), ls, c), Rf.Runs(x, n, two, ls, c), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.bits()}, 3n, Bits.code(), ls, Ss.Here.state(c), Ss.Fix.fs(x), bits.found(x), {==}),
        Sr.run.if(n, False{}, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), one, two, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.two(c, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.num{1n+p}, Nt.Wd.num{0n}, Some{False{}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{1n+p}, {==}), Rk.exp.imm(c, Nt.Wd.num{0n}, ls), {==})))

# LEMMA: Rt.bits gives the bits acc and then the l bits that v is, or none
def bits.ends(l: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(c, Re.Tree.of(v), w), +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(l, j), 8n), +n: Nat) ->
  Ends(c, a, k, Nat.add(l, 2n+Ss.Helper.steps(x)), n, Out(l, j, acc, Pg.Program.unword(l, Fs.Val.term(v, False{}))), Ss.Helper.run(x, n, Rt.Rt.bits(), Args(w, j, acc, l), c)):
  match l:
    case 0n:
      +ls = Args(w, j, acc, 0n)
      +run = Rf.Runs(x, n, Rt.Ctor(Rt.L(0n), Bits.last()), ls, c)
      +out = Out(0n, j, acc, Pg.Program.unword(0n, Fs.Val.term(v, False{})))
      +old = Out(0n, j, acc, Rd.Zero.of(Dr.Read(v)))
      ends.eq(c, a, k, 2n+Ss.Helper.steps(x), n, out, Ss.Helper.run(x, n, Rt.Rt.bits(), ls, c), run, bits.pick(0n, x, n, c, w, j, acc), ends.less(c, a, k, 1n+Ss.Helper.steps(x), 2n+Ss.Helper.steps(x), L.lin([Ss.Helper.steps(x)], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, Nil{}, Unit{}, {==}), n, out, run,
        ends.word(c, a, k, 1n+Ss.Helper.steps(x), n, out, old, run, (%Rd.zero.read(v, good) : {Out(0n, j, acc, _) == out : Nt.Wd}; {==} : {old == out : Nt.Wd}), last.goes(x, c, a, k, n, w, j, acc, v, run, Co.open.run(x, fine, c, live, spare, v, term, good, w, holds, a, past, k, n, Rt.L(0n), Bits.last(), Args(w, j, acc, 0n), Rk.exp.loc(c, 0n, Args(w, j, acc, 0n), w, {==}))))))
    case 1n+(+p):
      +ls = Args(w, j, acc, 1n+p)
      +run = Rf.Runs(x, n, Rt.Ctor(Rt.L(0n), Bits.step()), ls, c)
      +out = Out(1n+p, j, acc, Pg.Program.unword(1n+p, Fs.Val.term(v, False{})))
      +old = Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v)))
      ends.eq(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, out, Ss.Helper.run(x, n, Rt.Rt.bits(), ls, c), run, bits.pick(1n+p, x, n, c, w, j, acc),
        ends.word(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, out, old, run, (%Rd.step.read(v, p, good) : {Out(1n+p, j, acc, _) == out : Nt.Wd}; {==} : {old == out : Nt.Wd}),
          step.goes(x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, v, run, Co.open.run(x, fine, c, live, spare, v, term, good, w, holds, a, past, k, n, Rt.L(0n), Bits.step(), Args(w, j, acc, 1n+p), Rk.exp.loc(c, 0n, Args(w, j, acc, 1n+p), w, {==})),
            +c2 => +live2 => +spare2 => +past2 => +v2 => +term2 => +good2 => +w2 => +holds2 => +j2 => +acc2 => +fit2 => +n2 => bits.ends(p, x, fine, a, k, c2, live2, spare2, past2, v2, term2, good2, w2, holds2, j2, acc2, fit2, n2))))

# Rt.byte
# -------

def Byte.code() -> Nt.Ins:
  Rt.Go(Rt.Rt.bits(), [Rt.L(0n), Rt.W(Nt.Wd.word{0n, WNil{}}), Rt.N(8n)])

def byte.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.byte()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.byte()}, 1n, Byte.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

def byte.jump(+x: Ss.Fix, +q: Nat, +c: Ss.Here, +w: Nt.Wd) -> {Rf.Runs(x, 1n+q, Byte.code(), [w], c) == Ss.Helper.run(x, q, Rt.Rt.bits(), Args(w, 0n, WNil{}, 8n), c) : Nt.Res}:
  +y = {Nt.Wd.word{0n, WNil{}} : Nt.Wd}
  +z = {Nt.Wd.num{8n} : Nt.Wd}
  Sr.run.jump(q, Nt.Fn.rt{Rt.Rt.bits()}, [Rt.L(0n), Rt.W(y), Rt.N(8n)], [w], Ss.Here.state(c), Ss.Fix.fs(x), [w, y, z],
    Rk.exps.con(c, Rt.L(0n), [Rt.W(y), Rt.N(8n)], [w], w, [y, z], Rk.exp.loc(c, 0n, [w], w, {==}), Rk.exps.two(c, Rt.W(y), Rt.N(8n), [w], y, z, Rk.exp.imm(c, y, [w]), Rk.exp.imm(c, z, [w]))))

def byte.ends(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(c, Re.Tree.of(v), w)) -> Ends(c, a, k, Ds.Byte.steps(x), n, Ds.Byte.word(Ds.Val.byte(v)), Rf.Runs(x, n, Byte.code(), [w], c)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +out = Ds.Byte.word(Ds.Val.byte(v))
      +run = Ss.Helper.run(x, q, Rt.Rt.bits(), Args(w, 0n, WNil{}, 8n), c)
      ends.eq(c, a, k, Ds.Byte.steps(x), 1n+q, out, Rf.Runs(x, 1n+q, Byte.code(), [w], c), run, byte.jump(x, q, c, w), ends.less(c, a, k, 11n+Ss.Helper.steps(x), Ds.Byte.steps(x), L.lin([Ss.Helper.steps(x)], L.P{L.C{11n}, L.V{0n}}, L.P{L.C{64n}, L.V{0n}}, Nil{}, Unit{}, {==}), 1n+q, out, run, ends.step(c, a, k, 10n+Ss.Helper.steps(x), q, out, run,
        ends.word(c, a, k, 10n+Ss.Helper.steps(x), q, out, Out(8n, 0n, WNil{}, Ds.Val.byte(v)), run, out.byte(Ds.Val.byte(v)), bits.ends(8n, x, fine, a, k, c, live, spare, past, v, term, good, w, holds, 0n, WNil{}, {==}, q)))))

# LAW: Rt.byte gives the byte that v is, or none
def Ds.byte(x, fine, h, live, spare, v, term, good, w, holds, a, past, k, n):
  ends.eq(h, a, k, Ds.Byte.steps(x), n, Ds.Byte.word(Ds.Val.byte(v)), Ss.Helper.run(x, n, Rt.Rt.byte(), [w], h), Rf.Runs(x, n, Byte.code(), [w], h), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.byte()}, 1n, Byte.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x), byte.found(x), {==}),
    byte.ends(n, x, fine, a, k, h, live, spare, past, v, term, good, w, holds))
