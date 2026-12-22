# selection: Rt.byte
# ==================
#
# Law byte (done_spec.bend). Rt.bits reads a constructor for each bit (ctor_open.bend), and
# Rt.bit another one for the bit itself. byte_read.bend says that Flow reads the same.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_arm.bend as Sm
import ./sim_good.bend as Sg
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./rt_split.bend as Rs
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./strict_fields.bend as Sf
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
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{ka, wa} Tuple{kb, wb}:
      (Hp.keeps.trans(m0, new, old, m, new, old, n, new, old, ka, kb), Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), Hp.Mem.words(k, m0, a), wb, wa))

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

def with.live(x: Ss.Fix, h: Ss.Here, -m: List<&2, Nt.Wd>, live: Ss.Here.live(x, h)) -> Ss.Here.live(x, Ds.Here.with(h, m)):
  match x h:
    case Ss.Fix{_, _, _, _, _} Ss.Here{_, _, _, _, _}:
      live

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
      Hp.keep(z, m0, new, old, m, new, old, ks, w, hw)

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
def exact.if(+x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +l: Nat, +i: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here, +u: Fl.Val, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, o: Co.Opened(c, u, w)) ->
  {Rf.Runs(x, n, Rt.If.ctor(j, l, Rt.L(i), e, f), ls, c) == Rf.Runs(x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), j, l), e, f), ls, c) : Nt.Res}:
  Sr.run.if(n, Co.Is.exact(Fl.Val.view(u), j, l), Nt.Test.exact{j, l}, Rt.L(i), Sl.Exp.any(), e, f, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.one(c, Nt.Test.exact{j, l}, Rt.L(i), ls, w, Co.Is.exact(Fl.Val.view(u), j, l), Rk.exp.loc(c, i, ls, w, g), Co.open.exact(u, c, w, j, l, o)))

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

def bit.goes(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +w: Nt.Wd, +v: Fl.Val, +r: Nt.Res, g: Co.Goes(x, h, a, k, n, Bit.test(), [w], Dr.Val.read(v), r)) -> Ends(h, a, k, 65n, n, Bit.word(Rd.Bit.of(Dr.Read(v))), r):
  match g:
    case Inl{o}:
      Inl{o}
    case Inr{Tuple{+m, Tuple{+w3, Tuple{e, Tuple{keeps, +o}}}}}:
      +c = Ds.Here.with(h, m)
      +ls = {[w, w3] : List<&2, Nt.Wd>}
      +u = Dr.Val.read(v)
      ret.ends(h, m, a, k, 65n, n, Bit.word(Rd.Bit.of(Dr.Read(v))), r, keeps, Equal.trans(Nt.Res, r, Rf.Runs(x, n, Bit.test(), ls, c), Nt.Res.ret{Bit.word(Rd.Bit.of(Dr.Read(v))), Ss.Here.state(c)}, e,
        bit.pick(Co.Is.exact(Fl.Val.view(u), Bit.name(True{}), 0n), Co.Is.exact(Fl.Val.view(u), Bit.name(False{}), 0n), x, n, ls, c, exact.if(x, n, Bit.name(True{}), 0n, 1n, Rt.Ret(Nt.Wd.ctor{Bit.name(True{})}), Bit.no(), ls, c, u, w3, {==}, o),
          exact.if(x, n, Bit.name(False{}), 0n, 1n, Rt.Ret(Nt.Wd.ctor{Bit.name(False{})}), No(), ls, c, u, w3, {==}, o))))

# LEMMA: Rt.bit gives the bit that v is, or none
def bit.ends(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +past: Ds.Here.past(h, a), +k: Nat, +n: Nat) ->
  Ends(h, a, k, 65n, n, Bit.word(Rd.Bit.of(Dr.Read(v))), Ss.Helper.run(x, n, Rt.Rt.bit(), [w], h)):
  ends.eq(h, a, k, 65n, n, Bit.word(Rd.Bit.of(Dr.Read(v))), Ss.Helper.run(x, n, Rt.Rt.bit(), [w], h), Rf.Runs(x, n, Bit.code(), [w], h), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.bit()}, 1n, Bit.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x), bit.found(x), {==}),
    bit.goes(x, h, a, k, n, w, v, Rf.Runs(x, n, Bit.code(), [w], h), Co.open.run(x, fine, h, live, spare, v, term, good, w, holds, a, past, k, n, Rt.L(0n), Bit.test(), [w], Rk.exp.loc(h, 0n, [w], w, {==}))))
