# selection: Rt.near.at and Rt.near.put find what Flow finds at a wrapped index
# ============================================================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/access.bend as Ac
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_does.bend as D
import ../../Runtime/proofs/gc_num.bend as Nu
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_state.bend as As
import ../../Runtime/proofs/arr_els.bend as Ae
import ../../Runtime/proofs/arr_tree.bend as At
import ../../Runtime/proofs/arr_shape.bend as Ash
import ../../Runtime/proofs/arr_write.bend as Aw
import ../../Runtime/proofs/arr_fast.bend as Aq
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_make.bend as Sm
import ./sim_flat.bend as Sf
import ./sim_node.bend as Nd
import ./rt_kit.bend as Rk
import ./rt_list.bend as Rl
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_tree.bend as Wt
import ./walk_test.bend as Wx
import ./walk_fast.bend as Fa
import ./walk_runs.bend as Rn
import ./walk_row.bend as Rw
import ./tree_spec.bend as Ts
import ./tree_num.bend as Tn
import ./tree_view.bend as Tv
import ./tree_look.bend as Lk
import ./tree_kit.bend as Tk
import ./tree_run.bend as Tu
import ./tree_at.bend as Ta
import ./tree_hop.bend as Th
import ./tree_up.bend as Tup
import ./tree_job.bend as Jb
import ./tree_walk.bend as Td
import ./sim_ctor.bend as Sk2
import ./tree_size.bend as Tz
import ./tree_put.bend as Tp

# Words
# -----

def none.any(w: Nt.Wd, -y: Nt.Wd, -z: Nt.Wd) -> {Nt.Test.run(Nt.Test.none{}, w, y) == Nt.Test.run(Nt.Test.none{}, w, z) : Maybe<&2, Bool>}:
  match w:
    case Nt.Wd.ptr{_, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def not.none(+w: Nt.Wd, g: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}) -> {Nt.Test.run(Nt.Test.none{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.none{}, w, Nt.Wd.none{}), Nt.Test.run(Nt.Test.none{}, w, w), Some{False{}}, none.any(w, Nt.Wd.none{}, w), g)

def nil.not(u: U32) -> {Nt.Test.run(Nt.Test.nil{}, Ts.Wu(u), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match u:
    case U32{_}:
      {==}

# The index
# ---------

def double.le(+a: Nat, +b: Nat, +le: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Nu.double.add(a)) : {Nat.is_le(_, Nat.double(b)) == True{} : Bool}
  %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), Nu.double.add(b)) : {Nat.is_le(Nat.add(a, a), _) == True{} : Bool}
  L.lin([a, b], L.P{L.V{0n}, L.V{0n}}, L.P{L.V{1n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], (le, (le, Unit{})), {==})

def and.nat(n: Nat, a: Word(n), b: Word(n)) -> {Nat.is_le(Word.to_nat(n, Word.and(n, a, b)), Word.to_nat(n, b)) == True{} : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +t}:
      K.le.both(Nat.double(Word.to_nat(p, Word.and(p, s, t))), Nat.double(Word.to_nat(p, t)), double.le(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), and.nat(p, s, t)))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +t}:
      double.le(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), and.nat(p, s, t))
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +t}:
      double.le(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), and.nat(p, s, t))
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +t}:
      K.le.succ(Nat.double(Word.to_nat(p, Word.and(p, s, t))), Nat.double(Word.to_nat(p, t)), double.le(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), and.nat(p, s, t)))

def and.le(a: U32, b: U32) -> {Nat.is_le(U32.to_nat(U32.and(a, b)), U32.to_nat(b)) == True{} : Bool}:
  match a b:
    case U32{x} U32{y}:
      and.nat(32n, x, y)

# the index b in an array of u elements
def At(+b: U32, +u: U32) -> U32:
  U32.and(b, U32.sub(u, 1))

def sub.none(p: Nat) -> {Nat.sub(p, 0n) == p : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def less.one(n: Nat, some: {Nat.is_le(1n, n) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(n, 1n), n) == True{} : Bool}:
  match n some:
    case 0n no:
      K.ff({Nat.is_lt(Nat.sub(0n, 1n), 0n) == True{} : Bool}, no)
    case 1n+(+p) _:
      (%Equal.sym(Nat, Nat.sub(1n+p, 1n), p, sub.none(p)) : {Nat.is_lt(_, 1n+p) == True{} : Bool}; K.le.lt(p, 1n+p, K.le.refl(1n+p)))

# the index is in the array
def at.lt(+b: U32, +n: Nat, +f: W.Fits(n), +some: {Nat.is_le(1n, n) == True{} : Bool}) -> Tn.Lt(U32.to_nat(At(b, U.U(n))), n):
  +lt = {less.one(n, some) : {Nat.is_lt(Nat.sub(n, 1n), n) == True{} : Bool}}
  +e = {Equal.trans(Nat, U32.to_nat(U32.sub(U.U(n), 1)), U32.to_nat(U.U(Nat.sub(n, 1n))), Nat.sub(n, 1n), Equal.cong(U32, Nat, u => U32.to_nat(u), U32.sub(U.U(n), 1), U.U(Nat.sub(n, 1n)), U.sub(n, 1n, some)), Fa.to.fits(Nat.sub(n, 1n), Tn.fits.sub(n, 1n, f))) : {U32.to_nat(U32.sub(U.U(n), 1)) == Nat.sub(n, 1n) : Nat}}
  K.le.lt(U32.to_nat(At(b, U.U(n))), n, K.le.trans(1n+U32.to_nat(At(b, U.U(n))), 1n+Nat.sub(n, 1n), n,
    (%e : {Nat.is_le(U32.to_nat(At(b, U.U(n))), _) == True{} : Bool}; and.le(b, U32.sub(U.U(n), 1))), K.lt.le(Nat.sub(n, 1n), n, lt)))

def word.and(u: U32, y: U32) -> {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_and{}}, Ts.Wu(u), Ts.Wu(y)) == Some{Ts.Wu(U32.and(u, y))} : Maybe<&2, Nt.Wd>}:
  match u y:
    case U32{_} U32{_}:
      {==}

# the code of the index
def wrap(+h: Ss.Here, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +b: U32, +u: U32, g1: Tk.Exp.is(h, e, ls, Ts.Wu(b)), g2: Tk.Exp.is(h, f, ls, Ts.Wu(u))) -> Tk.Exp.is(h, Rt.Exp.wrap(e, f), ls, Ts.Wu(At(b, u))):
  Rk.exp.op(h, Nt.Op.prim{Nt.Prim.u32_and{}}, e, Rt.Op.u32(Nt.Prim.u32_sub{}, f, Rt.One()), ls, Ts.Wu(b), Ts.Wu(U32.sub(u, 1)), Some{Ts.Wu(At(b, u))}, g1,
    Rk.exp.op(h, Nt.Op.prim{Nt.Prim.u32_sub{}}, f, Rt.One(), ls, Ts.Wu(u), Ts.Wu(1), Some{Ts.Wu(U32.sub(u, 1))}, g2, Tk.imm(h, Ts.Wu(1), ls), Tn.word.sub(u, 1)), word.and(b, U32.sub(u, 1)))

# What Flow finds
# ---------------

def if.same(o: Maybe<&2, Fl.Val>) -> {Fl.Val.if(o, o) == o : Maybe<&2, Fl.Val>}:
  match o:
    case Some{_}:
      {==}
    case None{}:
      {==}

def Wrap(+v: Fl.Val, +b: U32, f: Nat -> Nat -> Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  Fl.Val.wrap(Fl.Val.size(v), v, b, f)

def In(+v: Fl.Val, +b: U32, +u: U32, f: Nat -> Nat -> Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  Fl.Val.if(Fl.Val.look(v, U32.to_nat(u), U32.to_nat(At(b, u))), f(U32.to_nat(u), U32.to_nat(At(b, u))))

# The size
# --------

# with enough steps, Rt.tree.size gives the size
def sized.of(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +n: Nat, +big: Gc.Le(32n, n), +r: Nt.Res, s: Tz.Said(31n, 0n, Fl.Val.depth(v), h, n, r)) -> {r == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res}:
  match s:
    case Inl{Tuple{_, l}}:
      K.ff({r == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res}, L.lin([n], L.C{1n}, L.C{0n}, [L.F{L.C{32n}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.C{32n}}], (big, (K.lt.le(n, 32n, l), Unit{})), {==}))
    case Inr{g}:
      (%Tz.up.zero(Fl.Val.depth(v)) : {r == Nt.Res.ret{Ts.Size.wd(Fl.Size.of(_)), Ss.Here.state(h)} : Nt.Res}; g)

def sized(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +n: Nat, +big: Gc.Le(32n, n)) ->
  {Ss.Helper.run(x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h) == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res}:
  sized.of(x, h, v, n, big, Ss.Helper.run(x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h), Tz.walk(31n, x, fine, h, live, 0n, {==}, v, w, n, fv, holds))

def Sized.rest(+l: Nat, c: Nt.Ins) -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.L(l), Tu.None.code(), c)

# the code after the size of the array in the local 0 is known
def size.then(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +n: Nat, +big: Gc.Le(32n, n), +l: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +g: {Nt.Wds.get(ls, 0n) == Some{w} : Maybe<&2, Nt.Wd>},
  k: p(Tk.Run(x, 1n+n, Sized.rest(l, c), Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h))) -> p(Tk.Run(x, 1n+n, Rt.Tree.sized(Rt.L(0n), l, c), ls, h)):
  +r = {Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res}
  Tk.res.same(p, Tk.Run(x, 1n+n, Rt.Tree.sized(Rt.L(0n), l, c), ls, h), Tk.Run(x, 1n+n, Sized.rest(l, c), Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h),
    Sr.run.call(n, Sl.Rt.tree.size(), [Rt.L(0n), Rt.One()], Sized.rest(l, c), ls, Ss.Here.state(h), Ss.Fix.fs(x), [w, Ts.Wu(1)], r, Rk.exps.two(h, Rt.L(0n), Rt.One(), ls, w, Ts.Wu(1), Tk.loc(h, 0n, ls, w, g), Tk.imm(h, Ts.Wu(1), ls)), sized(x, fine, h, live, v, fv, w, holds, n, big)), k)

# An element
# ----------

def Read(m: Maybe<&2, Fl.Val>, +v: Fl.Val, +b: U32) -> Maybe<&2, Fl.Val>:
  Fl.Val.wrap(m, v, b, n0 => i0 => Fl.Val.look(v, n0, i0))

def Fd(+x: Ss.Fix, +h: Ss.Here, +o: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  Ts.Finds(x, Sl.Row.most(), h, o, r)

def Read.go() -> Nt.Ins:
  Rt.Go(Sl.Rt.tree.at(), [Rt.L(0n), Rt.L(2n), Rt.Exp.wrap(Rt.L(1n), Rt.L(2n))])

def Read.flat() -> Nt.Ins:
  Nt.Ins.let{Rt.Exp.wrap(Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Aq.Read.code()}

def Read.code() -> Nt.Ins:
  Rt.If1(Nt.Test.arr{}, Rt.L(0n), Read.flat(), Rt.Tree.sized(Rt.L(0n), 2n, Read.go()))

# the element of an array of u elements that is not flat
def read.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +b: U32, +n: Nat, +steps: Gc.Le(Nat.add(32n, 12n+Tu.End(h)), n), +u: U32) ->
  Fd(x, h, Fl.Val.if(Fl.Val.look(v, U32.to_nat(u), U32.to_nat(At(b, u))), Fl.Val.look(v, U32.to_nat(u), U32.to_nat(At(b, u)))), Tk.Run(x, 1n+n, Read.go(), [w, Ts.Wu(b), Ts.Wu(u)], h)):
  +o = Fl.Val.look(v, U32.to_nat(u), U32.to_nat(At(b, u)))
  +ls = {[w, Ts.Wu(b), Ts.Wu(u)] : List<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.if(o, o), o, if.same(o)) : Fd(x, h, _, Tk.Run(x, 1n+n, Read.go(), ls, h))
  Tk.go(r => Fd(x, h, o, r), x, n, Sl.Rt.tree.at(), [Rt.L(0n), Rt.L(2n), Rt.Exp.wrap(Rt.L(1n), Rt.L(2n))], ls, h, [w, Ts.Wu(u), Ts.Wu(At(b, u))],
    Rk.exps.con(h, Rt.L(0n), [Rt.L(2n), Rt.Exp.wrap(Rt.L(1n), Rt.L(2n))], ls, w, [Ts.Wu(u), Ts.Wu(At(b, u))], Tk.loc(h, 0n, ls, w, {==}),
      Rk.exps.two(h, Rt.L(2n), Rt.Exp.wrap(Rt.L(1n), Rt.L(2n)), ls, Ts.Wu(u), Ts.Wu(At(b, u)), Tk.loc(h, 2n, ls, Ts.Wu(u), {==}), wrap(h, Rt.L(1n), Rt.L(2n), ls, b, u, Tk.loc(h, 1n, ls, Ts.Wu(b), {==}), Tk.loc(h, 2n, ls, Ts.Wu(u), {==})))),
    (%Ta.all.args(w, u, At(b, u)) : Fd(x, h, o, Ss.Helper.run(x, n, Sl.Rt.tree.at(), _, h));
      Ta.walk(32n, n, x, fine, h, live, room, v, fv, w, holds, U32.to_nat(u), U32.to_nat(At(b, u)), Ac.fits.u32(u), Ac.fits.u32(u), Ac.fits.u32(At(b, u)), steps)))

def read.sized(m: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +b: U32, +n: Nat, +steps: Gc.Le(Nat.add(32n, 12n+Tu.End(h)), n), s: Tv.Sized(m)) ->
  Fd(x, h, Read(m, v, b), Tk.Run(x, 1n+n, Sized.rest(2n, Read.go()), [w, Ts.Wu(b), Ts.Size.wd(m)], h)):
  match s:
    case Inl{e}:
      +ls = {[w, Ts.Wu(b), Nt.Wd.nil{}] : List<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Fl.Val>, m, None{}, e) : Fd(x, h, Read(_, v, b), Tk.Run(x, 1n+n, Sized.rest(2n, Read.go()), [w, Ts.Wu(b), Ts.Size.wd(_)], h))
      Tk.one(r => Fd(x, h, None{}, r), x, 1n+n, True{}, Nt.Test.nil{}, Rt.L(2n), Tu.None.code(), Read.go(), ls, h, Nt.Wd.nil{}, Tk.loc(h, 2n, ls, Nt.Wd.nil{}, {==}), {==}, Tu.none.run(x, 1n+n, Sl.Row.most(), ls, h, live, None{}, {==}))
    case Inr{Tuple{+u, e}}:
      +ls = {[w, Ts.Wu(b), Ts.Wu(u)] : List<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Fl.Val>, m, Some{Fl.Val.u32{u}}, e) : Fd(x, h, Read(_, v, b), Tk.Run(x, 1n+n, Sized.rest(2n, Read.go()), [w, Ts.Wu(b), Ts.Size.wd(_)], h))
      Tk.one(r => Fd(x, h, Read(Some{Fl.Val.u32{u}}, v, b), r), x, 1n+n, False{}, Nt.Test.nil{}, Rt.L(2n), Tu.None.code(), Read.go(), ls, h, Ts.Wu(u), Tk.loc(h, 2n, ls, Ts.Wu(u), {==}), nil.not(u),
        read.go(x, fine, h, live, room, v, fv, w, holds, b, n, steps, u))

# the element of a flat array
def read.flat(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +b: U32, +n: Nat, +steps: Gc.Le(11n+Tu.End(h), n), g: Tv.Flat(x, h, v, w)) ->
  Fd(x, h, Read(Fl.Val.size(v), v, b), Tk.Run(x, n, Read.code(), [w, Ts.Wu(b)], h)):
  match g:
    case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}:
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +op = {(sees, (len, (deep, (el, (ea, (ist, tree)))))) : Fa.Opened(v, ds, p, s, k, sh, es, t)}
      +w1 = {Nt.Wd.arr{p, s, k} : Nt.Wd}
      +ls = {[w1, Ts.Wu(b)] : List<&2, Nt.Wd>}
      +u = U.U(W.Size(k))
      +i = U32.to_nat(At(b, u))
      +fk = {Tn.fits.pow(k, Tv.deep.lt(k, deep)) : W.Fits(W.Size(k))}
      +o = Fl.Val.look(v, W.Size(k), i)
      %Equal.sym(Nt.Wd, w, w1, ew) : Fd(x, h, Read(Fl.Val.size(v), v, b), Tk.Run(x, n, Read.code(), [_, Ts.Wu(b)], h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{W.Num(W.Size(k))}, Tv.size.flat(v, ds, p, s, k, sh, es, t, op)) : Fd(x, h, Read(_, v, b), Tk.Run(x, n, Read.code(), ls, h))
      %Equal.sym(Nat, U32.to_nat(u), W.Size(k), Fa.to.fits(W.Size(k), fk)) : Fd(x, h, Fl.Val.if(Fl.Val.look(v, _, i), Fl.Val.look(v, _, i)), Tk.Run(x, n, Read.code(), ls, h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.if(o, o), o, if.same(o)) : Fd(x, h, _, Tk.Run(x, n, Read.code(), ls, h))
      Tk.one(r => Fd(x, h, o, r), x, n, True{}, Nt.Test.arr{}, Rt.L(0n), Read.flat(), Rt.Tree.sized(Rt.L(0n), 2n, Read.go()), ls, h, w1, Tk.loc(h, 0n, ls, w1, {==}), {==},
        Tk.let(r => Fd(x, h, o, r), x, n, Rt.Exp.wrap(Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Aq.Read.code(), ls, h, Ts.Wu(At(b, u)), wrap(h, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), ls, b, u, Tk.loc(h, 1n, ls, Ts.Wu(b), {==}), Tk.count(h, Rt.L(0n), ls, p, s, k, Tk.loc(h, 0n, ls, w1, {==}))),
          (%Ta.u.word(At(b, u)) : Fd(x, h, o, Tk.Run(x, n, Aq.Read.code(), [w1, Ts.Wu(b), _], h));
            Ta.flat.read(x, fine, h, live, room, ds, f, v, good, p, s, k, sh, es, t, op, i, Ac.fits.u32(At(b, u)), at.lt(b, W.Size(k), fk, Tn.size.some(k)), Ts.Wu(b), n, steps))))

def read.view(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +fv: Tk.Fine(v), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +b: U32, +n: Nat, +steps: Gc.Le(Nat.add(32n, 12n+Tu.End(h)), n), z: Tv.View(x, h, v, w)) ->
  Fd(x, h, Read(Fl.Val.size(v), v, b), Tk.Run(x, 1n+n, Read.code(), [w, Ts.Wu(b)], h)):
  match z:
    case Inl{+deep}:
      +ls = {[w, Ts.Wu(b)] : List<&2, Nt.Wd>}
      Tk.one(r => Fd(x, h, Read(Fl.Val.size(v), v, b), r), x, 1n+n, False{}, Nt.Test.arr{}, Rt.L(0n), Read.flat(), Rt.Tree.sized(Rt.L(0n), 2n, Read.go()), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), deep,
        size.then(r => Fd(x, h, Read(Fl.Val.size(v), v, b), r), x, fine, h, live, v, fv, w, holds, n, L.lin([Tu.End(h), n], L.C{32n}, L.V{1n}, [L.F{L.P{L.C{32n}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (steps, Unit{}), {==}), 2n, Read.go(), ls, {==},
          read.sized(Fl.Val.size(v), x, fine, h, live, room, v, fv, w, holds, b, n, steps, Tv.sized(v))))
    case Inr{g}:
      read.flat(x, fine, h, live, room, v, good, w, b, 1n+n, L.lin([Tu.End(h), n], L.P{L.C{11n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.P{L.C{32n}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (steps, Unit{}), {==}), g)

def few(+m: Nat, +e: Nat, +le: Gc.Le(e, m)) -> Gc.Le(Nat.add(32n, 12n+e), Tp.Less(m)):
  %Equal.sym(Nat, Nat.double(Nat.double(m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), Tp.four(m)) : Gc.Le(Nat.add(32n, 12n+e), Nat.add(63n, _))
  L.lin([m, e], L.P{L.C{32n}, L.P{L.C{12n}, L.V{1n}}}, L.P{L.C{63n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, [L.F{L.V{1n}, L.V{0n}}], (le, Unit{}), {==})

def Ts.near(x, fine, h, live, room, v, term, good, b, w, holds, n):
  +m = Tu.Most(x)
  Tu.later(x, Sl.Row.most(), h, Read(Fl.Val.size(v), v, b), n, Sl.Rt.near.at(), [w, Ts.Wu(b)],
    Tk.fun(r => Fd(x, h, Read(Fl.Val.size(v), v, b), r), x, 1n+Tp.Less(m), Sl.Rt.near.at(), 2n, Read.code(), [w, Ts.Wu(b)], h, Tk.near.at.found(x), {==},
      read.view(x, fine, h, live, room, v, (term, good), good, w, holds, b, Tp.Less(m), few(m, Tu.End(h), Tu.end.max(x, h, live)), Tv.view(x, h, live, v, term, good, w, holds))))

# An array with another element
# -----------------------------

def Write(m: Maybe<&2, Fl.Val>, +v: Fl.Val, +b: U32, +y: Fl.Val) -> Maybe<&2, Fl.Val>:
  Fl.Val.wrap(m, v, b, n0 => i0 => Fl.Val.write(v, n0, i0, y))

def Fw(+x: Ss.Fix, +h: Ss.Here, +o: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  Ts.Finds(x, Tp.Room(), h, o, r)

def Down.es() -> List<&2, Nt.Exp>:
  [Rt.L(0n), Rt.L(3n), Rt.Exp.wrap(Rt.L(1n), Rt.L(3n)), Rt.L(2n), Rt.W(Nt.Wd.nil{})]

def Write.last() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(4n), Tu.None.code(), Rt.Go(Rt.Rt.tree.down(), Down.es()))

def Look.es() -> List<&2, Nt.Exp>:
  [Rt.L(0n), Rt.L(3n), Rt.Exp.wrap(Rt.L(1n), Rt.L(3n))]

def Write.go() -> Nt.Ins:
  Nt.Ins.call{Sl.Rt.tree.at(), Look.es(), Write.last()}

def Write.flat() -> Nt.Ins:
  Nt.Ins.let{Rt.Exp.wrap(Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Rt.Tree.set()}

def Write.code() -> Nt.Ins:
  Rt.If1(Nt.Test.arr{}, Rt.L(0n), Write.flat(), Rt.Tree.sized(Rt.L(0n), 3n, Write.go()))

# y is a term, or no element is there
def Term(+y: Fl.Val, +o: Maybe<&2, Fl.Val>) -> Data:
  Ss.T(Fl.Val.is_term(y) || Maybe.is_none(&2, Fl.Val, o))

def term.of(b: Bool, h: Ss.T(b || False{})) -> Ss.T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def term.if(+y: Fl.Val, +o: Maybe<&2, Fl.Val>, t: Term(y, Fl.Val.if(o, o))) -> Term(y, o):
  %if.same(o) : Term(y, _)
  t

# what the function is given
def Given(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd) -> Data:
  Gc.And(Ss.Here.live(x, h), Gc.And(Ss.Here.room(h, 141n), Gc.And(Tk.Fine(v), Gc.And(Ss.Here.holds(h, Re.Tree.of(v), w), Gc.And(Ss.T(Re.Val.is_good(y, Re.Place.value{})), Ss.Here.holds(h, Re.Tree.of(y), uy))))))

def given.live(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.Here.live(x, h):
  (a, _) = g
  a

def given.room(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.Here.room(h, 141n):
  (_, (a, _)) = g
  a

def given.fv(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Tk.Fine(v):
  (_, (_, (a, _))) = g
  a

def given.holds(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.Here.holds(h, Re.Tree.of(v), w):
  (_, (_, (_, (a, _)))) = g
  a

def given.fy(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.T(Re.Val.is_good(y, Re.Place.value{})):
  (_, (_, (_, (_, (a, _))))) = g
  a

def given.holdsy(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.Here.holds(h, Re.Tree.of(y), uy):
  (_, (_, (_, (_, (_, a))))) = g
  a

def ok.job(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +n: Nat, +fn: W.Fits(n), +i: Nat, +fi: W.Fits(i), +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 133n), +fv: Tk.Fine(v), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +fy: Tk.Fine(y), +holdsy: Ss.Here.holds(h, Re.Tree.of(y), uy)) -> Jb.Ok(x, Tp.Job(h, v, w, n, i, y, uy, Tp.Less(Tu.Most(x)))):
  (live, (holds, (holdsy, (Rl.nil.holds(h), (fv, (fy, (Unit{}, (fn, (fn, (fi, (Tp.Lots(Tu.Most(x)), (Tp.big(Tu.Most(x)), room))))))))))))

# the last locals
def Ls(+w: Nt.Wd, +b: U32, +uy: Nt.Wd, +u: U32, +z: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Ts.Wu(b), uy, Ts.Wu(u), z]

def lost.up(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, live: Ss.Here.live(x, k), after: Ss.Here.after(Sl.Row.most(), h, k)) -> Fw(x, h, None{}, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)}):
  (k, ({==}, (live, Jb.after.le(8n, Tp.Room(), h, k, {==}, after))))

def down.exps(+k: Ss.Here, +w: Nt.Wd, +b: U32, +uy: Nt.Wd, +u: U32, +z: Nt.Wd) -> {Nt.State.exps(Ss.Here.state(k), Down.es(), Ls(w, b, uy, u, z)) == Some{[w, Ts.Wu(u), Ts.Wu(At(b, u)), uy, Nt.Wd.nil{}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +ls = Ls(w, b, uy, u, z)
  Rk.exps.con(k, Rt.L(0n), [Rt.L(3n), Rt.Exp.wrap(Rt.L(1n), Rt.L(3n)), Rt.L(2n), Rt.W(Nt.Wd.nil{})], ls, w, [Ts.Wu(u), Ts.Wu(At(b, u)), uy, Nt.Wd.nil{}], Tk.loc(k, 0n, ls, w, {==}),
    Rk.exps.con(k, Rt.L(3n), [Rt.Exp.wrap(Rt.L(1n), Rt.L(3n)), Rt.L(2n), Rt.W(Nt.Wd.nil{})], ls, Ts.Wu(u), [Ts.Wu(At(b, u)), uy, Nt.Wd.nil{}], Tk.loc(k, 3n, ls, Ts.Wu(u), {==}),
      Rk.exps.con(k, Rt.Exp.wrap(Rt.L(1n), Rt.L(3n)), [Rt.L(2n), Rt.W(Nt.Wd.nil{})], ls, Ts.Wu(At(b, u)), [uy, Nt.Wd.nil{}], wrap(k, Rt.L(1n), Rt.L(3n), ls, b, u, Tk.loc(k, 1n, ls, Ts.Wu(b), {==}), Tk.loc(k, 3n, ls, Ts.Wu(u), {==})),
        Rk.exps.two(k, Rt.L(2n), Rt.W(Nt.Wd.nil{}), ls, uy, Nt.Wd.nil{}, Tk.loc(k, 2n, ls, uy, {==}), Tk.imm(k, Nt.Wd.nil{}, ls)))))

def down.args(+w: Nt.Wd, +a: U32, +i: U32, +uy: Nt.Wd) -> {[w, Tn.Wn(U32.to_nat(a)), Tn.Wn(U32.to_nat(i)), uy, Nt.Wd.nil{}] == [w, Ts.Wu(a), Ts.Wu(i), uy, Nt.Wd.nil{}] : List<&2, Nt.Wd>}:
  %Ta.u.word(a) : {[w, Tn.Wn(U32.to_nat(a)), Tn.Wn(U32.to_nat(i)), uy, Nt.Wd.nil{}] == [w, _, Ts.Wu(i), uy, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  %Ta.u.word(i) : {[w, Tn.Wn(U32.to_nat(a)), Tn.Wn(U32.to_nat(i)), uy, Nt.Wd.nil{}] == [w, Tn.Wn(U32.to_nat(a)), _, uy, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  {==}

# the write, in the heap k that the read of the old element gives
def write.down(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +k: Ss.Here, +after: Ss.Here.after(Sl.Row.most(), h, k), +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +a: U32, +i: U32, +ok: Jb.Ok(x, Tp.Job(k, v, w, U32.to_nat(a), U32.to_nat(i), y, uy, Tp.Less(Tu.Most(x))))) ->
  Fw(x, h, Fl.Val.write(v, U32.to_nat(a), U32.to_nat(i), y), Ss.Helper.run(x, Tp.Less(Tu.Most(x)), Rt.Rt.tree.down(), [w, Ts.Wu(a), Ts.Wu(i), uy, Nt.Wd.nil{}], k)):
  +q = Tp.Less(Tu.Most(x))
  +o = Fl.Val.write(v, U32.to_nat(a), U32.to_nat(i), y)
  %down.args(w, a, i, uy) : Fw(x, h, o, Ss.Helper.run(x, q, Rt.Rt.tree.down(), _, k))
  +r = Ss.Helper.run(x, q, Rt.Rt.tree.down(), [w, Tn.Wn(U32.to_nat(a)), Tn.Wn(U32.to_nat(i)), uy, Nt.Wd.nil{}], k)
  %Jb.plug.nil(o) : Fw(x, h, _, r)
  Jb.finds.after(x, 8n, 133n, Tp.Room(), h, k, Tup.Plug.maybe(Nil{}, o), r, after, {==}, Jb.down(x, fine, Tp.Job(k, v, w, U32.to_nat(a), U32.to_nat(i), y, uy, q), ok))

# after the old element o is read
def write.then(o: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +u: U32, +r: Nt.Res, +t: Term(y, o), g: Ts.Finds(x, Sl.Row.most(), h, o, r)) ->
  Fw(x, h, Fl.Val.if(o, Fl.Val.write(v, U32.to_nat(u), U32.to_nat(At(b, u)), y)), Nt.Res.then(r, z => s => Nt.Ins.run(1n+Tp.Less(Tu.Most(x)), Write.last(), Ls(w, b, uy, u, z), s, Ss.Fix.fs(x)))):
  match o g:
    case Some{+v0} Tuple{Tuple{+term, _}, Tuple{+z, Tuple{+k, Tuple{e, Tuple{+live, Tuple{+after, holds0}}}}}}:
      +room = {given.room(x, h, v, w, y, uy, given) : Ss.Here.room(h, 141n)}
      +fv = {given.fv(x, h, v, w, y, uy, given) : Tk.Fine(v)}
      +holds = {given.holds(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(v), w)}
      +fy = {(term.of(Fl.Val.is_term(y), t), given.fy(x, h, v, w, y, uy, given)) : Tk.Fine(y)}
      +holdsy = {given.holdsy(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(y), uy)}
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = Ls(w, b, uy, u, z)
      +o1 = Fl.Val.write(v, U32.to_nat(u), U32.to_nat(At(b, u)), y)
      +has = {holds0 : Ss.Here.holds(k, Re.Tree.of(v0), z)}
      %Equal.sym(Nt.Res, r, Nt.Res.ret{z, Ss.Here.state(k)}, e) : Fw(x, h, o1, Nt.Res.then(_, z => s => Nt.Ins.run(n, Write.last(), Ls(w, b, uy, u, z), s, Ss.Fix.fs(x))))
      Tk.one(r => Fw(x, h, o1, r), x, n, False{}, Nt.Test.none{}, Rt.L(4n), Tu.None.code(), Rt.Go(Rt.Rt.tree.down(), Down.es()), ls, k, z, Tk.loc(k, 4n, ls, z, {==}), not.none(z, Sk2.some.word(v0, z, k, term, has)),
        Tk.go(r => Fw(x, h, o1, r), x, Tp.Less(Tu.Most(x)), Rt.Rt.tree.down(), Down.es(), ls, k, [w, Ts.Wu(u), Ts.Wu(At(b, u)), uy, Nt.Wd.nil{}], down.exps(k, w, b, uy, u, z),
          write.down(x, fine, h, k, after, v, w, y, uy, u, At(b, u),
            ok.job(x, k, v, w, y, uy, U32.to_nat(u), Ac.fits.u32(u), U32.to_nat(At(b, u)), Ac.fits.u32(At(b, u)), live, Sh.room.after(8n, h, k, after, 133n, room), fv, Sh.keep(8n, h, k, after, Re.Tree.of(v), w, holds), fy, Sh.keep(8n, h, k, after, Re.Tree.of(y), uy, holdsy)))))
    case None{} Tuple{+k, Tuple{e, Tuple{live, after}}}:
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = Ls(w, b, uy, u, Nt.Wd.none{})
      %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)}, e) : Fw(x, h, None{}, Nt.Res.then(_, z => s => Nt.Ins.run(n, Write.last(), Ls(w, b, uy, u, z), s, Ss.Fix.fs(x))))
      Tk.one(r => Fw(x, h, None{}, r), x, n, True{}, Nt.Test.none{}, Rt.L(4n), Tu.None.code(), Rt.Go(Rt.Rt.tree.down(), Down.es()), ls, k, Nt.Wd.none{}, Tk.loc(k, 4n, ls, Nt.Wd.none{}, {==}), {==},
        Tk.ret(r => Fw(x, h, None{}, r), x, n, Rt.W(Nt.Wd.none{}), ls, k, Nt.Wd.none{}, Tk.imm(k, Nt.Wd.none{}, ls), lost.up(x, h, k, live, after)))

# the write in an array of u elements that is not flat
def write.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +u: U32, +t: Term(y, Read(Some{Fl.Val.u32{u}}, v, b))) ->
  Fw(x, h, Write(Some{Fl.Val.u32{u}}, v, b, y), Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Write.go(), [w, Ts.Wu(b), uy, Ts.Wu(u)], h)):
  +live = {given.live(x, h, v, w, y, uy, given) : Ss.Here.live(x, h)}
  +room = {given.room(x, h, v, w, y, uy, given) : Ss.Here.room(h, 141n)}
  +fv = {given.fv(x, h, v, w, y, uy, given) : Tk.Fine(v)}
  +holds = {given.holds(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(v), w)}
  +q = Tp.Less(Tu.Most(x))
  +ls = {[w, Ts.Wu(b), uy, Ts.Wu(u)] : List<&2, Nt.Wd>}
  +ws = {[w, Ts.Wu(u), Ts.Wu(At(b, u))] : List<&2, Nt.Wd>}
  +o = Fl.Val.look(v, U32.to_nat(u), U32.to_nat(At(b, u)))
  +r = Ss.Helper.run(x, q, Sl.Rt.tree.at(), ws, h)
  +big = {few(Tu.Most(x), Tu.End(h), Tu.end.max(x, h, live)) : Gc.Le(Nat.add(32n, 12n+Tu.End(h)), q)}
  Tk.res.same(a => Fw(x, h, Write(Some{Fl.Val.u32{u}}, v, b, y), a), Tk.Run(x, 1n+q, Write.go(), ls, h), Nt.Res.then(r, z => s => Nt.Ins.run(1n+q, Write.last(), Ls(w, b, uy, u, z), s, Ss.Fix.fs(x))),
    Sr.run.call(q, Sl.Rt.tree.at(), Look.es(), Write.last(), ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, r,
      Rk.exps.con(h, Rt.L(0n), [Rt.L(3n), Rt.Exp.wrap(Rt.L(1n), Rt.L(3n))], ls, w, [Ts.Wu(u), Ts.Wu(At(b, u))], Tk.loc(h, 0n, ls, w, {==}),
        Rk.exps.two(h, Rt.L(3n), Rt.Exp.wrap(Rt.L(1n), Rt.L(3n)), ls, Ts.Wu(u), Ts.Wu(At(b, u)), Tk.loc(h, 3n, ls, Ts.Wu(u), {==}), wrap(h, Rt.L(1n), Rt.L(3n), ls, b, u, Tk.loc(h, 1n, ls, Ts.Wu(b), {==}), Tk.loc(h, 3n, ls, Ts.Wu(u), {==})))), {==}),
    write.then(o, x, fine, h, v, w, y, uy, given, b, u, r, term.if(y, o, t),
      (%Ta.all.args(w, u, At(b, u)) : Fd(x, h, o, Ss.Helper.run(x, q, Sl.Rt.tree.at(), _, h));
        Ta.walk(32n, q, x, fine, h, live, Jb.room.le(h, 8n, 141n, {==}, room), v, fv, w, holds, U32.to_nat(u), U32.to_nat(At(b, u)), Ac.fits.u32(u), Ac.fits.u32(u), Ac.fits.u32(At(b, u)), big))))

def write.sized(m: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +t: Term(y, Read(m, v, b)), s: Tv.Sized(m)) ->
  Fw(x, h, Write(m, v, b, y), Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Sized.rest(3n, Write.go()), [w, Ts.Wu(b), uy, Ts.Size.wd(m)], h)):
  match s:
    case Inl{e}:
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = {[w, Ts.Wu(b), uy, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
      +live = {given.live(x, h, v, w, y, uy, given) : Ss.Here.live(x, h)}
      %Equal.sym(Maybe<&2, Fl.Val>, m, None{}, e) : Fw(x, h, Write(_, v, b, y), Tk.Run(x, n, Sized.rest(3n, Write.go()), [w, Ts.Wu(b), uy, Ts.Size.wd(_)], h))
      Tk.one(r => Fw(x, h, None{}, r), x, n, True{}, Nt.Test.nil{}, Rt.L(3n), Tu.None.code(), Write.go(), ls, h, Nt.Wd.nil{}, Tk.loc(h, 3n, ls, Nt.Wd.nil{}, {==}), {==}, Tu.none.run(x, n, Tp.Room(), ls, h, live, None{}, {==}))
    case Inr{Tuple{+u, e0}}:
      +e = {e0 : {m == Some{Fl.Val.u32{u}} : Maybe<&2, Fl.Val>}}
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = {[w, Ts.Wu(b), uy, Ts.Wu(u)] : List<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Fl.Val>, m, Some{Fl.Val.u32{u}}, e) : Fw(x, h, Write(_, v, b, y), Tk.Run(x, n, Sized.rest(3n, Write.go()), [w, Ts.Wu(b), uy, Ts.Size.wd(_)], h))
      Tk.one(r => Fw(x, h, Write(Some{Fl.Val.u32{u}}, v, b, y), r), x, n, False{}, Nt.Test.nil{}, Rt.L(3n), Tu.None.code(), Write.go(), ls, h, Ts.Wu(u), Tk.loc(h, 3n, ls, Ts.Wu(u), {==}), nil.not(u),
        write.go(x, fine, h, v, w, y, uy, given, b, u, (%e : Term(y, Read(_, v, b)); t)))

# the write in a flat array
def flat.term(+y: Fl.Val, +v: Fl.Val, +k: Nat, +u: U32, +b: U32, +i: Nat, +o: Fl.Val, e: {Fl.Val.size(v) == Some{Fl.Val.u32{u}} : Maybe<&2, Fl.Val>}, f: {U32.to_nat(u) == W.Size(k) : Nat}, g: {Fl.Val.look(v, W.Size(k), U32.to_nat(At(b, u))) == Some{o} : Maybe<&2, Fl.Val>}, t: Term(y, Read(Fl.Val.size(v), v, b))) -> Ss.T(Fl.Val.is_term(y)):
  term.of(Fl.Val.is_term(y),
    (%g : Term(y, _); %f : Term(y, Fl.Val.look(v, _, U32.to_nat(At(b, u)))); term.if(y, Fl.Val.look(v, U32.to_nat(u), U32.to_nat(At(b, u))), (%e : Term(y, Read(_, v, b)); t))))

def write.flat(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +t0: Term(y, Read(Fl.Val.size(v), v, b)), g: Tv.Flat(x, h, v, w)) ->
  Fw(x, h, Write(Fl.Val.size(v), v, b, y), Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Write.code(), [w, Ts.Wu(b), uy], h)):
  match g:
    case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}:
      +live = {given.live(x, h, v, w, y, uy, given) : Ss.Here.live(x, h)}
      +room = {given.room(x, h, v, w, y, uy, given) : Ss.Here.room(h, 141n)}
      +fv = {given.fv(x, h, v, w, y, uy, given) : Tk.Fine(v)}
      +holds = {given.holds(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(v), w)}
      +holdsy = {given.holdsy(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(y), uy)}
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +op = {(sees, (len, (deep, (el, (ea, (ist, tree)))))) : Fa.Opened(v, ds, p, s, k, sh, es, t)}
      +w1 = {Nt.Wd.arr{p, s, k} : Nt.Wd}
      +ls = {[w1, Ts.Wu(b), uy] : List<&2, Nt.Wd>}
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +u = U.U(W.Size(k))
      +i = U32.to_nat(At(b, u))
      +fk = {Tn.fits.pow(k, Tv.deep.lt(k, deep)) : W.Fits(W.Size(k))}
      +lt = {at.lt(b, W.Size(k), fk, Tn.size.some(k)) : Tn.Lt(i, W.Size(k))}
      +v1 = W.Tr.val(t)
      +o = Fl.Val.write(v1, W.Size(k), i, y)
      +hit = {(%Equal.sym(Fl.Val, v, v1, ea) : {Fl.Val.look(_, W.Size(k), i) == Some{W.Tr.at(k, t, i)} : Maybe<&2, Fl.Val>}; Lk.look.hit(k, t, ist, i, lt)) : {Fl.Val.look(v, W.Size(k), i) == Some{W.Tr.at(k, t, i)} : Maybe<&2, Fl.Val>}}
      +fy = {(flat.term(y, v, k, u, b, i, W.Tr.at(k, t, i), Tv.size.flat(v, ds, p, s, k, sh, es, t, op), Fa.to.fits(W.Size(k), fk), hit, t0), given.fy(x, h, v, w, y, uy, given)) : Tk.Fine(y)}
      +ok = {ok.job(x, h, v, w, y, uy, W.Size(k), fk, i, Ac.fits.u32(At(b, u)), live, Jb.room.le(h, 133n, 141n, {==}, room), fv, holds, fy, holdsy) : Jb.Ok(x, Tp.Job(h, v, w, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x))))}
      +ok1 = {(%ea : Jb.Ok(x, Tp.Job(h, _, w, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x)))); ok) : Jb.Ok(x, Tp.Job(h, v1, w, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x))))}
      +ok2 = {(%ew : Jb.Ok(x, Tp.Job(h, v1, _, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x)))); ok1) : Jb.Ok(x, Tp.Job(h, v1, w1, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x))))}
      +good = {K.p2.snd(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{})), fv) : Ss.T(Re.Val.is_good(v, Re.Place.value{}))}
      %Equal.sym(Nt.Wd, w, w1, ew) : Fw(x, h, Write(Fl.Val.size(v), v, b, y), Tk.Run(x, n, Write.code(), [_, Ts.Wu(b), uy], h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{W.Num(W.Size(k))}, Tv.size.flat(v, ds, p, s, k, sh, es, t, op)) : Fw(x, h, Write(_, v, b, y), Tk.Run(x, n, Write.code(), ls, h))
      %Equal.sym(Nat, U32.to_nat(u), W.Size(k), Fa.to.fits(W.Size(k), fk)) : Fw(x, h, Fl.Val.if(Fl.Val.look(v, _, i), Fl.Val.write(v, _, i, y)), Tk.Run(x, n, Write.code(), ls, h))
      %Equal.sym(Fl.Val, v, v1, ea) : Fw(x, h, Fl.Val.if(Fl.Val.look(_, W.Size(k), i), Fl.Val.write(_, W.Size(k), i, y)), Tk.Run(x, n, Write.code(), ls, h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.look(v1, W.Size(k), i), Some{W.Tr.at(k, t, i)}, Lk.look.hit(k, t, ist, i, lt)) : Fw(x, h, Fl.Val.if(_, o), Tk.Run(x, n, Write.code(), ls, h))
      Tk.one(r => Fw(x, h, o, r), x, n, True{}, Nt.Test.arr{}, Rt.L(0n), Write.flat(), Rt.Tree.sized(Rt.L(0n), 3n, Write.go()), ls, h, w1, Tk.loc(h, 0n, ls, w1, {==}), {==},
        Tk.let(r => Fw(x, h, o, r), x, n, Rt.Exp.wrap(Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Rt.Tree.set(), ls, h, Ts.Wu(At(b, u)), wrap(h, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), ls, b, u, Tk.loc(h, 1n, ls, Ts.Wu(b), {==}), Tk.count(h, Rt.L(0n), ls, p, s, k, Tk.loc(h, 0n, ls, w1, {==}))),
          (%Ta.u.word(At(b, u)) : Fw(x, h, o, Tk.Run(x, n, Rt.Tree.set(), [w1, Ts.Wu(b), uy, _], h));
            Tp.set.run(x, fine, h, ds, f, p, s, k, sh, es, t, Ts.Wu(b), i, y, uy, Tp.Less(Tu.Most(x)), ok2, sees, len, deep, (ist, ((%ea : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good), tree)), ist, lt))))

def write.view(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +t: Term(y, Read(Fl.Val.size(v), v, b)), z: Tv.View(x, h, v, w)) ->
  Fw(x, h, Write(Fl.Val.size(v), v, b, y), Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Write.code(), [w, Ts.Wu(b), uy], h)):
  match z:
    case Inl{+deep}:
      +live = {given.live(x, h, v, w, y, uy, given) : Ss.Here.live(x, h)}
      +fv = {given.fv(x, h, v, w, y, uy, given) : Tk.Fine(v)}
      +holds = {given.holds(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(v), w)}
      +q = Tp.Less(Tu.Most(x))
      +ls = {[w, Ts.Wu(b), uy] : List<&2, Nt.Wd>}
      Tk.one(r => Fw(x, h, Write(Fl.Val.size(v), v, b, y), r), x, 1n+q, False{}, Nt.Test.arr{}, Rt.L(0n), Write.flat(), Rt.Tree.sized(Rt.L(0n), 3n, Write.go()), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), deep,
        size.then(r => Fw(x, h, Write(Fl.Val.size(v), v, b, y), r), x, fine, h, live, v, fv, w, holds, q, L.lin([Tu.End(h), q], L.C{32n}, L.V{1n}, [L.F{L.P{L.C{32n}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (few(Tu.Most(x), Tu.End(h), Tu.end.max(x, h, live)), Unit{}), {==}), 3n, Write.go(), ls, {==},
          write.sized(Fl.Val.size(v), x, fine, h, v, w, y, uy, given, b, t, Tv.sized(v))))
    case Inr{g}:
      write.flat(x, fine, h, v, w, y, uy, given, b, t, g)

def Ts.near_put(x, fine, h, live, room, v, term, good, b, y, termy, goody, w, holds, u, holdsy, n):
  +given = {(live, (Jb.room.le(h, 141n, Tp.Room(), {==}, room), ((term, good), (holds, (goody, holdsy))))) : Given(x, h, v, w, y, u)}
  Tu.later(x, Tp.Room(), h, Write(Fl.Val.size(v), v, b, y), n, Sl.Rt.near.put(), [w, Ts.Wu(b), u],
    Tk.fun(r => Fw(x, h, Write(Fl.Val.size(v), v, b, y), r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.put(), 3n, Write.code(), [w, Ts.Wu(b), u], h, Tk.near.put.found(x), {==},
      write.view(x, fine, h, v, w, y, u, given, b, termy, Tv.view(x, h, live, v, term, good, w, holds))))

# No array
# --------

# no size, so no element
def none.view(+c: Nt.Ins, +i: Nat, +es: List<&2, Nt.Wd>, +o: Nt.Ins, +a: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +v: Fl.Val, +fv: Tk.Fine(v), +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +l: {Nt.Wds.get(Nt.Wds.snoc(Con{w, es}, Nt.Wd.nil{}), i) == Some{Nt.Wd.nil{}} : Maybe<&2, Nt.Wd>}, z: Tv.View(x, h, v, w)) ->
  Ts.Finds(x, a, h, None{}, Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Rt.If1(Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c)), Con{w, es}, h)):
  match z:
    case Inl{+deep}:
      +q = Tp.Less(Tu.Most(x))
      +ls = {Con{w, es} : List<&2, Nt.Wd>}
      Tk.one(r => Ts.Finds(x, a, h, None{}, r), x, 1n+q, False{}, Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), deep,
        size.then(r => Ts.Finds(x, a, h, None{}, r), x, fine, h, live, v, fv, w, holds, q, L.lin([Tu.End(h), q], L.C{32n}, L.V{1n}, [L.F{L.P{L.C{32n}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (few(Tu.Most(x), Tu.End(h), Tu.end.max(x, h, live)), Unit{}), {==}), i, c, ls, {==},
          (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no) : Ts.Finds(x, a, h, None{}, Tk.Run(x, 1n+q, Sized.rest(i, c), Nt.Wds.snoc(ls, Ts.Size.wd(_)), h));
            Tk.one(r => Ts.Finds(x, a, h, None{}, r), x, 1n+q, True{}, Nt.Test.nil{}, Rt.L(i), Tu.None.code(), c, Nt.Wds.snoc(ls, Nt.Wd.nil{}), h, Nt.Wd.nil{}, Tk.loc(h, i, Nt.Wds.snoc(ls, Nt.Wd.nil{}), Nt.Wd.nil{}, l), {==}, Tu.none.run(x, 1n+q, a, Nt.Wds.snoc(ls, Nt.Wd.nil{}), h, live, None{}, {==})))))
    case Inr{Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+ew, Tuple{+sh, Tuple{+es1, Tuple{+t, op}}}}}}}}}}:
      K.none.some(Fl.Val, Ts.Finds(x, a, h, None{}, Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Rt.If1(Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c)), Con{w, es}, h)), W.Num(W.Size(k)), Equal.trans(Maybe<&2, Fl.Val>, None{}, Fl.Val.size(v), Some{W.Num(W.Size(k))}, Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no), Tv.size.flat(v, ds, p, s, k, sh, es1, t, op)))

def Ts.near_none(x, fine, h, live, v, term, good, no, w, holds, z, n):
  Tu.later(x, Sl.Row.most(), h, None{}, n, Sl.Rt.near.at(), [w, z],
    Tk.fun(r => Fd(x, h, None{}, r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.at(), 2n, Read.code(), [w, z], h, Tk.near.at.found(x), {==},
      none.view(Read.go(), 2n, [z], Read.flat(), Sl.Row.most(), x, fine, h, live, v, (term, good), no, w, holds, {==}, Tv.view(x, h, live, v, term, good, w, holds))))

def Ts.near_put_none(x, fine, h, live, v, term, good, no, w, holds, z, u, n):
  Tu.later(x, Tp.Room(), h, None{}, n, Sl.Rt.near.put(), [w, z, u],
    Tk.fun(r => Fw(x, h, None{}, r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.put(), 3n, Write.code(), [w, z, u], h, Tk.near.put.found(x), {==},
      none.view(Write.go(), 3n, [z, u], Write.flat(), Tp.Room(), x, fine, h, live, v, (term, good), no, w, holds, {==}, Tv.view(x, h, live, v, term, good, w, holds))))
