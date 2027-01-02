# selection: runs of the functions of trees
# =========================================
#
# The number of elements in halves, what a function finds, and how many steps it takes.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_num.bend as Nu
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_steps.bend as Gt
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_els.bend as Ae
import ../../Runtime/proofs/arr_made.bend as Am
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_node.bend as Nd
import ./rt_kit.bend as Rk
import ./walk_val.bend as W
import ./walk_runs.bend as Rn
import ./tree_spec.bend as Ts
import ./tree_num.bend as Tn
import ./tree_look.bend as Lk
import ./tree_kit.bend as Tk
import ../../../Shared/proofs/split.bend as By

# Halves of a number
# ------------------

def None.code() -> Nt.Ins:
  Rt.Ret(Nt.Wd.none{})

# n fits in no bits
def fits.zero(n: Nat, f: {N.fits(0n, n) == True{} : Bool}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.ff({1n+p == 0n : Nat}, f)

def fits.next(+p: Nat, +n: Nat, f: {N.fits(1n+p, n) == True{} : Bool}) -> {N.fits(p, Nt.Nat.half(n)) == True{} : Bool}:
  %Tn.half.same(n) : {N.fits(p, _) == True{} : Bool}
  Q.fits.half(n, p, f)

# the code of Rt.Tree.half after the half is in the local l
def Half.rest(+l: Nat, c: Nt.Ins) -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(l), Rt.W(Tn.Wn(0n)), None.code(), Rt.If.rel(Nt.Rel.eq{}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, None.code()))

# c, with half of the number m in the local l, when m has a half; else none
def half(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +m: Nat, +fm: W.Fits(m), +l: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +c: Nt.Ins, +g0: Tk.Exp.is(h, Rt.L(1n), ls, Tn.Wn(m)), +g1: {Nt.Wds.get(Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), 1n) == Some{Tn.Wn(m)} : Maybe<&2, Nt.Wd>}, +gl: {Nt.Wds.get(Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), l) == Some{Tn.Wn(Nt.Nat.half(m))} : Maybe<&2, Nt.Wd>},
  k: p(Tk.Run(x, n, Sr.Pick(Fl.Half.is(m, Nt.Nat.half(m)), c, None.code()), Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), h))) -> p(Tk.Run(x, n, Rt.Tree.half(Rt.L(1n), l, c), ls, h)):
  +w = Tn.Wn(Nt.Nat.half(m))
  +l1 = Nt.Wds.snoc(ls, w)
  Tk.let(p, x, n, Rt.Op.u32(Nt.Prim.u32_shr{}, Rt.L(1n), Rt.L(1n)), Half.rest(l, c), ls, h, w, Tk.shr(h, Rt.L(1n), ls, m, fm, g0),
    {\{Inl: +e => Tk.two(p, x, n, True{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(l), Rt.W(Tn.Wn(0n)), None.code(), Rt.If.rel(Nt.Rel.eq{}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, None.code()), l1, h, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n), Tk.loc(h, l, l1, w, gl), Tk.imm(h, Tn.Wn(0n), l1), (%e : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n)) == Some{_} : Maybe<&2, Bool>}; Tn.test.eq(Nt.Nat.half(m), 0n, Tn.fits.half(m, fm), {==})), (%By.nat(Nt.Nat.half(m), h2 => @e2: {Nat.is_eq(h2, 0n) == True{} : Bool} -> {Fl.Half.is(m, h2) == False{} : Bool}, e2 => {==}, +p2 => e2 => K.ff({Fl.Half.is(m, 1n+p2) == False{} : Bool}, e2))(e) : p(Tk.Run(x, n, Sr.Pick(_, c, None.code()), l1, h)); k)); \{Inr: +e => Tk.two(p, x, n, False{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(l), Rt.W(Tn.Wn(0n)), None.code(), Rt.If.rel(Nt.Rel.eq{}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, None.code()), l1, h, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n), Tk.loc(h, l, l1, w, gl), Tk.imm(h, Tn.Wn(0n), l1), (%e : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n)) == Some{_} : Maybe<&2, Bool>}; Tn.test.eq(Nt.Nat.half(m), 0n, Tn.fits.half(m, fm), {==})), Tk.two(p, x, n, Fl.Half.is(m, Nt.Nat.half(m)), Nt.Test.rel{Nt.Rel.eq{}}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, None.code(), l1, h, Tn.Wn(Nat.double(Nt.Nat.half(m))), Tn.Wn(m), Tk.shl(h, Rt.L(l), l1, Nt.Nat.half(m), Tk.loc(h, l, l1, w, gl)), Tk.loc(h, 1n, l1, Tn.Wn(m), g1), (%Equal.sym(Bool, Fl.Half.is(m, Nt.Nat.half(m)), Nat.is_eq(Nat.double(Nt.Nat.half(m)), m), Equal.trans(Bool, Fl.Half.is(m, Nt.Nat.half(m)), Lk.Half.when(m, Nt.Nat.half(m)), Nat.is_eq(Nat.double(Nt.Nat.half(m)), m), Lk.half.is(m, Nt.Nat.half(m)), Equal.trans(Bool, Lk.Half.when(m, Nt.Nat.half(m)), Nat.is_eq(m, Nat.double(Nt.Nat.half(m))), Nat.is_eq(Nat.double(Nt.Nat.half(m)), m), By.nat(Nt.Nat.half(m), h22 => @e22: {Nat.is_eq(h22, 0n) == False{} : Bool} -> {Lk.Half.when(m, h22) == Nat.is_eq(m, Nat.double(h22)) : Bool}, e22 => K.ft({Lk.Half.when(m, 0n) == Nat.is_eq(m, 0n) : Bool}, e22), _ => e22 => {==})(e), M.eq.flip(m, Nat.double(Nt.Nat.half(m)))))) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nat.double(Nt.Nat.half(m))), Tn.Wn(m)) == Some{_} : Maybe<&2, Bool>}; Tn.test.eq(Nat.double(Nt.Nat.half(m)), m, Tn.fits.twice(m, fm), fm)), k)); \{}}} : @z2: Ae.Known(Nat.is_eq(Nt.Nat.half(m), 0n)) -> p(Tk.Run(x, n, Half.rest(l, c), l1, h))}(Ae.known(Nat.is_eq(Nt.Nat.half(m), 0n))))

# none, by the code
def none.run(+x: Ss.Fix, +n: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, live: Ss.Here.live(x, h), +o: Maybe<&2, Fl.Val>, e: {o == None{} : Maybe<&2, Fl.Val>}) -> Ts.Finds(x, a, h, o, Tk.Run(x, n, None.code(), ls, h)):
  %Equal.sym(Maybe<&2, Fl.Val>, o, None{}, e) : Ts.Finds(x, a, h, _, Tk.Run(x, n, None.code(), ls, h))
  Tk.ret(r => Ts.Finds(x, a, h, None{}, r), x, n, Rt.W(Nt.Wd.none{}), ls, h, Nt.Wd.none{}, Tk.imm(h, Nt.Wd.none{}, ls), (h, ({==}, (live, Rk.after.up(a, h, h, Sh.after.refl(h))))))

# what it finds in enough steps, it finds in any number of steps that it does not run out of
def later(+x: Ss.Fix, +a: Nat, +h: Ss.Here, o: Maybe<&2, Fl.Val>, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: Ts.Finds(x, a, h, o, Ss.Helper.run(x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, u, ws, h)), Ts.Finds(x, a, h, o, Ss.Helper.run(x, n, u, ws, h))):
  match o g:
    case Some{+v} Tuple{+tg, s}:
      {\{Inl: +w1947 => Inl{w1947}; \{Inr: s2 => Inr{(tg, s2)}; \{}}} : @g2: Nd.Ends(x, a, h, Re.Tree.of(v), n, Ss.Helper.run(x, n, u, ws, h)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, u, ws, h)), Ts.Finds(x, a, h, Some{v}, Ss.Helper.run(x, n, u, ws, h)))}(Nd.ends(x, a, h, Re.Tree.of(v), n, u, ws, s))
    case None{} s:
      (+k, (e, (live, after))) = s
      {\{Inl: e2 => Inr{(k, (e2, (live, after)))}; \{Inr: m => Inl{m}; \{}}} : @l2: Gt.Later(n, Nd.Enough(x), Ss.Helper.run(x, n, u, ws, h), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)}) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, u, ws, h)), Ts.Lost(x, a, h, Ss.Helper.run(x, n, u, ws, h)))}(Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, Ss.Here.state(k), e))

# Steps
# -----

# the words of the memory of arrays
def End(+h: Ss.Here) -> Nat:
  A.Flat.end(Nt.State.flat(Ss.Here.state(h)))

def Most(+x: Ss.Fix) -> Nat:
  Nat.mul(Ss.Fix.max(x), Nt.Page.words())

def end.max(+x: Ss.Fix, +h: Ss.Here, live: Ss.Here.live(x, h)) -> Gc.Le(End(h), Most(x)):
  {\{Tuple: +ds => f => Am.end.most(Nt.State.flat(Ss.Here.state(h)), ds, Ss.Fix.max(x), Rn.flat.now(x, h, ds, f)); \{}} : @i2: Hp.Ex(List<&2, A.Blk>, ds2 => Nd.Flats(x, h, ds2)) -> Gc.Le(End(h), Most(x))}(Nd.flats(x, h, live))

def enough(+x: Ss.Fix) -> Gc.Le(64n+Most(x), Nd.Enough(x)):
  %Equal.sym(Nat, Nat.double(Most(x)), Nat.add(Most(x), Most(x)), Nu.double.add(Most(x))) : Gc.Le(64n+Most(x), Nat.add(64n, Nat.double(_)))
  %Equal.sym(Nat, Nat.double(Nat.add(Most(x), Most(x))), Nat.add(Nat.add(Most(x), Most(x)), Nat.add(Most(x), Most(x))), Nu.double.add(Nat.add(Most(x), Most(x)))) : Gc.Le(64n+Most(x), Nat.add(64n, _))
  L.le([Most(x)], Nil{}, L.P{L.C{64n}, L.V{0n}}, L.P{L.C{64n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, {==})
