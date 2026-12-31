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
import ../../Runtime/proofs/gc_lin.bend as L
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
import ../../../Shared/proofs/nums.bend as Nms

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

def half.not(+m: Nat, h: Nat, e: {Nat.is_eq(h, 0n) == True{} : Bool}) -> {Fl.Half.is(m, h) == False{} : Bool}:
  match h:
    case 0n:
      {==}
    case 1n+(+p):
      K.ff({Fl.Half.is(m, 1n+p) == False{} : Bool}, e)

def twice.is(+m: Nat, +h: Nat) -> {Nat.is_eq(m, Nat.double(h)) == Nat.is_eq(Nat.double(h), m) : Bool}:
  M.eq.flip(m, Nat.double(h))

def when.some(+m: Nat, h: Nat, e: {Nat.is_eq(h, 0n) == False{} : Bool}) -> {Lk.Half.when(m, h) == Nat.is_eq(m, Nat.double(h)) : Bool}:
  match h:
    case 0n:
      K.ft({Lk.Half.when(m, 0n) == Nat.is_eq(m, 0n) : Bool}, e)
    case 1n+_:
      {==}

def half.eq(+m: Nat, +h: Nat, e: {Nat.is_eq(h, 0n) == False{} : Bool}) -> {Fl.Half.is(m, h) == Nat.is_eq(Nat.double(h), m) : Bool}:
  Equal.trans(Bool, Fl.Half.is(m, h), Lk.Half.when(m, h), Nat.is_eq(Nat.double(h), m), Lk.half.is(m, h), Equal.trans(Bool, Lk.Half.when(m, h), Nat.is_eq(m, Nat.double(h)), Nat.is_eq(Nat.double(h), m), when.some(m, h, e), twice.is(m, h)))

# the code of Rt.Tree.half after the half is in the local l
def Half.rest(+l: Nat, c: Nt.Ins) -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(l), Rt.W(Tn.Wn(0n)), None.code(), Rt.If.rel(Nt.Rel.eq{}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, None.code()))

def half.rest(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +m: Nat, +fm: W.Fits(m), +l: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +c: Nt.Ins, +g1: Tk.Exp.is(h, Rt.L(1n), ls, Tn.Wn(m)), +gl: Tk.Exp.is(h, Rt.L(l), ls, Tn.Wn(Nt.Nat.half(m))),
  k: p(Tk.Run(x, n, Sr.Pick(Fl.Half.is(m, Nt.Nat.half(m)), c, None.code()), ls, h)), z: Ae.Known(Nat.is_eq(Nt.Nat.half(m), 0n))) -> p(Tk.Run(x, n, Half.rest(l, c), ls, h)):
  match z:
    case Inl{+e}:
      Tk.two(p, x, n, True{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(l), Rt.W(Tn.Wn(0n)), None.code(), Rt.If.rel(Nt.Rel.eq{}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, None.code()), ls, h, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n), gl, Tk.imm(h, Tn.Wn(0n), ls),
        (%e : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n)) == Some{_} : Maybe<&2, Bool>}; Tn.test.eq(Nt.Nat.half(m), 0n, Tn.fits.half(m, fm), {==})),
        (%half.not(m, Nt.Nat.half(m), e) : p(Tk.Run(x, n, Sr.Pick(_, c, None.code()), ls, h)); k))
    case Inr{+e}:
      Tk.two(p, x, n, False{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(l), Rt.W(Tn.Wn(0n)), None.code(), Rt.If.rel(Nt.Rel.eq{}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, None.code()), ls, h, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n), gl, Tk.imm(h, Tn.Wn(0n), ls),
        (%e : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n)) == Some{_} : Maybe<&2, Bool>}; Tn.test.eq(Nt.Nat.half(m), 0n, Tn.fits.half(m, fm), {==})),
        Tk.two(p, x, n, Fl.Half.is(m, Nt.Nat.half(m)), Nt.Test.rel{Nt.Rel.eq{}}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, None.code(), ls, h, Tn.Wn(Nat.double(Nt.Nat.half(m))), Tn.Wn(m), Tk.shl(h, Rt.L(l), ls, Nt.Nat.half(m), gl), g1,
          (%Equal.sym(Bool, Fl.Half.is(m, Nt.Nat.half(m)), Nat.is_eq(Nat.double(Nt.Nat.half(m)), m), half.eq(m, Nt.Nat.half(m), e)) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nat.double(Nt.Nat.half(m))), Tn.Wn(m)) == Some{_} : Maybe<&2, Bool>};
            Tn.test.eq(Nat.double(Nt.Nat.half(m)), m, Tn.fits.twice(m, fm), fm)), k))

# c, with half of the number m in the local l, when m has a half; else none
def half(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +m: Nat, +fm: W.Fits(m), +l: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +c: Nt.Ins, +g0: Tk.Exp.is(h, Rt.L(1n), ls, Tn.Wn(m)), +g1: {Nt.Wds.get(Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), 1n) == Some{Tn.Wn(m)} : Maybe<&2, Nt.Wd>}, +gl: {Nt.Wds.get(Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), l) == Some{Tn.Wn(Nt.Nat.half(m))} : Maybe<&2, Nt.Wd>},
  k: p(Tk.Run(x, n, Sr.Pick(Fl.Half.is(m, Nt.Nat.half(m)), c, None.code()), Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), h))) -> p(Tk.Run(x, n, Rt.Tree.half(Rt.L(1n), l, c), ls, h)):
  +w = Tn.Wn(Nt.Nat.half(m))
  +l1 = Nt.Wds.snoc(ls, w)
  Tk.let(p, x, n, Rt.Op.u32(Nt.Prim.u32_shr{}, Rt.L(1n), Rt.L(1n)), Half.rest(l, c), ls, h, w, Tk.shr(h, Rt.L(1n), ls, m, fm, g0),
    half.rest(p, x, n, m, fm, l, l1, h, c, Tk.loc(h, 1n, l1, Tn.Wn(m), g1), Tk.loc(h, l, l1, w, gl), k, Ae.known(Nat.is_eq(Nt.Nat.half(m), 0n))))

# What a function finds
# ---------------------

def lost.here(+x: Ss.Fix, +a: Nat, +h: Ss.Here, live: Ss.Here.live(x, h)) -> Ts.Finds(x, a, h, None{}, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(h)}):
  (h, ({==}, (live, Rk.after.up(a, h, h, Sh.after.refl(h)))))

# none, by the code
def none.run(+x: Ss.Fix, +n: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, live: Ss.Here.live(x, h), +o: Maybe<&2, Fl.Val>, e: {o == None{} : Maybe<&2, Fl.Val>}) -> Ts.Finds(x, a, h, o, Tk.Run(x, n, None.code(), ls, h)):
  %Equal.sym(Maybe<&2, Fl.Val>, o, None{}, e) : Ts.Finds(x, a, h, _, Tk.Run(x, n, None.code(), ls, h))
  Tk.ret(r => Ts.Finds(x, a, h, None{}, r), x, n, Rt.W(Nt.Wd.none{}), ls, h, Nt.Wd.none{}, Tk.imm(h, Nt.Wd.none{}, ls), lost.here(x, a, h, live))

def lost.of(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +n: Nat, +r: Nt.Res, +k: Ss.Here, live: Ss.Here.live(x, k), after: Ss.Here.after(a, h, k), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)})) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), Ts.Lost(x, a, h, r)):
  match l:
    case Inl{e}:
      Inr{(k, (e, (live, after)))}
    case Inr{m}:
      Inl{m}

def lost.later(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: Ts.Lost(x, a, h, Ss.Helper.run(x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, u, ws, h)), Ts.Lost(x, a, h, Ss.Helper.run(x, n, u, ws, h))):
  (+k, (e, (live, after))) = g
  lost.of(x, a, h, n, Ss.Helper.run(x, n, u, ws, h), k, live, after, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, Ss.Here.state(k), e))

def some.of(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +v: Fl.Val, +n: Nat, -r: Nt.Res, +tg: Gc.And(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{}))), g: Nd.Ends(x, a, h, Re.Tree.of(v), n, r)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), Ts.Finds(x, a, h, Some{v}, r)):
  match g:
    case Inl{m}:
      Inl{m}
    case Inr{s}:
      Inr{(tg, s)}

# what it finds in enough steps, it finds in any number of steps that it does not run out of
def later(+x: Ss.Fix, +a: Nat, +h: Ss.Here, o: Maybe<&2, Fl.Val>, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: Ts.Finds(x, a, h, o, Ss.Helper.run(x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, u, ws, h)), Ts.Finds(x, a, h, o, Ss.Helper.run(x, n, u, ws, h))):
  match o g:
    case Some{+v} Tuple{+tg, s}:
      some.of(x, a, h, v, n, Ss.Helper.run(x, n, u, ws, h), tg, Nd.ends(x, a, h, Re.Tree.of(v), n, u, ws, s))
    case None{} s:
      lost.later(x, a, h, n, u, ws, s)

# Steps
# -----

# the words of the memory of arrays
def End(+h: Ss.Here) -> Nat:
  A.Flat.end(Nt.State.flat(Ss.Here.state(h)))

def Most(+x: Ss.Fix) -> Nat:
  Nat.mul(Ss.Fix.max(x), Nt.Page.words())

def end.most(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds)) -> Gc.Le(End(h), Most(x)):
  Am.end.most(Nt.State.flat(Ss.Here.state(h)), ds, Ss.Fix.max(x), Rn.flat.now(x, h, ds, f))

def end.now(+x: Ss.Fix, +h: Ss.Here, i: Hp.Ex(List<&2, A.Blk>, ds => Nd.Flats(x, h, ds))) -> Gc.Le(End(h), Most(x)):
  match i:
    case Tuple{+ds, f}:
      end.most(x, h, ds, f)

def end.max(+x: Ss.Fix, +h: Ss.Here, live: Ss.Here.live(x, h)) -> Gc.Le(End(h), Most(x)):
  end.now(x, h, Nd.flats(x, h, live))

def enough.of(+m: Nat) -> Gc.Le(64n+m, Nat.add(Nms.n64(), Nat.double(Nat.double(m)))):
  %Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Nu.double.add(m)) : Gc.Le(64n+m, Nat.add(Nms.n64(), Nat.double(_)))
  %Equal.sym(Nat, Nat.double(Nat.add(m, m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), Nu.double.add(Nat.add(m, m))) : Gc.Le(64n+m, Nat.add(Nms.n64(), _))
  L.lin([m], L.P{L.C{Nms.n64()}, L.V{0n}}, L.P{L.C{Nms.n64()}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, Nil{}, Unit{}, {==})

def enough(+x: Ss.Fix) -> Gc.Le(64n+Most(x), Nd.Enough(x)):
  enough.of(Most(x))
