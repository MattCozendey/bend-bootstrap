# selection: Rt.near.at and Rt.near.put find what Flow finds at a wrapped index
# ============================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_does.bend as D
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
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/numop.bend as Q
import ./sim_row.bend as Ssim_ro

# Words
# -----

def not.none(+w: Nt.Wd, g: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}) -> {Nt.Test.run(Nt.Test.none{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  %g : {Nt.Test.run(Nt.Test.none{}, w, Nt.Wd.none{}) == _ : Maybe<&2, Bool>}
  {\{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> {Nt.Test.run(Nt.Test.none{}, w2, Nt.Wd.none{}) == Nt.Test.run(Nt.Test.none{}, w2, w) : Maybe<&2, Bool>}}(w)

def nil.not(u: U32) -> {Nt.Test.run(Nt.Test.nil{}, Ts.Wu(u), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match u:
    case U32{_}:
      {==}

# The index
# ---------

def and.nat(n: Nat, a: Word(n), b: Word(n)) -> K.Yes(Nat.is_le(Word.to_nat(n, Word.and(n, a, b)), Word.to_nat(n, b))):
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +t}:
      K.le.both(Nat.double(Word.to_nat(p, Word.and(p, s, t))), Nat.double(Word.to_nat(p, t)), K.double_le(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), and.nat(p, s, t)))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +t}:
      K.double_le(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), and.nat(p, s, t))
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +t}:
      K.double_le(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), and.nat(p, s, t))
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +t}:
      K.le.succ(Nat.double(Word.to_nat(p, Word.and(p, s, t))), Nat.double(Word.to_nat(p, t)), K.double_le(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), and.nat(p, s, t)))

# the index b in an array of u elements
def At(+b: U32, +u: U32) -> U32:
  U32.and(b, U32.sub(u, 1))

# the index is in the array
def at.lt(+b: U32, +n: Nat, +f: W.Fits(n), +some: K.Yes(Nat.is_le(1n, n))) -> Tn.Lt(U32.to_nat(At(b, U.U(n))), n):
  -t1 = U32.to_nat(U32.sub(U.U(n), 1))
  +lt = {{\{Zero: no => K.ff(K.Yes(Nat.is_lt(Nat.sub(0n, 1n), 0n)), no); \{Succ: +p => _ => (%Equal.sym(Nat, Nat.sub(1n+p, 1n), p, By.nat(p, p2 => {Nat.sub(p2, 0n) == p2 : Nat}, {==}, _ => {==})) : K.Yes(Nat.is_lt(_, 1n+p)); K.lt.refl(p)); \{}}} : @n2: Nat -> @some2: K.Yes(Nat.is_le(1n, n2)) -> K.Yes(Nat.is_lt(Nat.sub(n2, 1n), n2))}(n, some) : K.Yes(Nat.is_lt(Nat.sub(n, 1n), n))}
  +e = {Equal.trans(Nat, t1, U32.to_nat(U.U(Nat.sub(n, 1n))), Nat.sub(n, 1n), (%U.sub(n, 1n, some) : {t1 == U32.to_nat(_) : Nat}; {==}), Fa.to.fits(Nat.sub(n, 1n), Tn.fits.sub(n, 1n, f))) : {t1 == Nat.sub(n, 1n) : Nat}}
  K.le.lt(U32.to_nat(At(b, U.U(n))), n, K.le.trans(1n+U32.to_nat(At(b, U.U(n))), 1n+Nat.sub(n, 1n), n,
    (%e : K.Yes(Nat.is_le(U32.to_nat(At(b, U.U(n))), _)); {\{U32: x => \{U32: y => and.nat(32n, x, y); \{}}; \{}} : @a2: U32 -> @b2: U32 -> K.Yes(Nat.is_le(U32.to_nat(U32.and(a2, b2)), U32.to_nat(b2)))}(b, U32.sub(U.U(n), 1))), K.lt.le(Nat.sub(n, 1n), n, lt)))

# the code of the index
def wrap(+h: Ss.Here, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +b: U32, +u: U32, g1: Tk.Exp.is(h, e, ls, Ts.Wu(b)), g2: Tk.Exp.is(h, f, ls, Ts.Wu(u))) -> Tk.Exp.is(h, Rt.Exp.wrap(e, f), ls, Ts.Wu(At(b, u))):
  Rk.exp.op(h, Nt.Op.prim{Nt.Prim.u32_and{}}, e, Rt.Op.u32(Nt.Prim.u32_sub{}, f, Rt.One()), ls, Ts.Wu(b), Ts.Wu(U32.sub(u, 1)), Some{Ts.Wu(At(b, u))}, g1,
    Rk.exp.op(h, Nt.Op.prim{Nt.Prim.u32_sub{}}, f, Rt.One(), ls, Ts.Wu(u), Ts.Wu(1), Some{Ts.Wu(U32.sub(u, 1))}, g2, Tk.imm(h, Ts.Wu(1), ls), Tn.word.sub(u, 1)), {\{U32: _ => \{U32: _ => {==}; \{}}; \{}} : @u2: U32 -> @y2: U32 -> {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_and{}}, Ts.Wu(u2), Ts.Wu(y2)) == Some{Ts.Wu(U32.and(u2, y2))} : Maybe<&2, Nt.Wd>}}(b, U32.sub(u, 1)))

# What Flow finds
# ---------------

def if.same(o: Maybe<&2, Fl.Val>) -> {Fl.Val.if(o, o) == o : Maybe<&2, Fl.Val>}:
  match o:
    case Some{_}:
      {==}
    case None{}:
      {==}

def Sized.rest(+l: Nat, c: Nt.Ins) -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.L(l), Tu.None.code(), c)

# the code after the size of the array in the local 0 is known
def size.then(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.holds.of(h, v, w), +n: Nat, +big: Gc.Le(32n, n), +l: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +g: {Nt.Wds.get(ls, 0n) == Some{w} : Maybe<&2, Nt.Wd>},
  k: p(Tk.Run(x, 1n+n, Sized.rest(l, c), Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h))) -> p(Tk.Run(x, 1n+n, Rt.Tree.sized(Rt.L(0n), l, c), ls, h)):
  +t2: Nt.Res = Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)}
  -t1 = Ss.Helper.run(x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h)
  +r = {t2 : Nt.Res}
  Tk.res.same(p, Tk.Run(x, 1n+n, Rt.Tree.sized(Rt.L(0n), l, c), ls, h), Tk.Run(x, 1n+n, Sized.rest(l, c), Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h),
    Sr.run.call(n, Sl.Rt.tree.size(), [Rt.L(0n), Rt.One()], Sized.rest(l, c), ls, Ss.Here.state(h), Ss.Fix.fs(x), [w, Ts.Wu(1)], r, Rk.exps.two(h, Rt.L(0n), Rt.One(), ls, w, Ts.Wu(1), Tk.loc(h, 0n, ls, w, g), Tk.imm(h, Ts.Wu(1), ls)), {\{Inl: \{Tuple: _ => l2 => K.ff({t1 == t2 : Nt.Res}, L.le([n], [L.F{L.C{32n}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.C{32n}}], L.C{1n}, L.C{0n}, (big, (K.lt.le(n, 32n, l2), {==})))); \{}}; \{Inr: g2 => (%Tz.up.zero(Fl.Val.depth(v)) : {t1 == Nt.Res.ret{Ts.Size.wd(Fl.Size.of(_)), Ss.Here.state(h)} : Nt.Res}; g2); \{}}} : @s2: Tz.Said(31n, 0n, Fl.Val.depth(v), h, n, t1) -> {t1 == t2 : Nt.Res}}(Tz.walk(31n, x, fine, h, live, 0n, {==}, v, w, n, fv, holds))), k)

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

def read.view(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +fv: Tk.Fine(v), +good: K.Yes(Re.is_good.value(v)), +w: Nt.Wd, +holds: Ss.holds.of(h, v, w), +b: U32, +n: Nat, +steps: Gc.Le(Nat.add(32n, 12n+Tu.End(h)), n), z: Tv.View(x, h, v, w)) ->
  Fd(x, h, Read(Fl.Val.size(v), v, b), Tk.Run(x, 1n+n, Read.code(), [w, Ts.Wu(b)], h)):
  match z:
    case Inl{+deep}:
      -t3 = Sized.rest(2n, Read.go())
      +t2 = Rt.Exp.wrap(Rt.L(1n), Rt.L(2n))
      -t1 = Fl.Val.size(v)
      +ls = {[w, Ts.Wu(b)] : List<&2, Nt.Wd>}
      Tk.one(r => Fd(x, h, Read(t1, v, b), r), x, 1n+n, False{}, Nt.Test.arr{}, Rt.L(0n), Read.flat(), Rt.Tree.sized(Rt.L(0n), 2n, Read.go()), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), deep,
        size.then(r => Fd(x, h, Read(t1, v, b), r), x, fine, h, live, v, fv, w, holds, n, L.le([Tu.End(h), n], [L.F{L.P{L.C{32n}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], L.C{32n}, L.V{1n}, (steps, {==})), 2n, Read.go(), ls, {==},
          {\{Inl: e => (+ls3 = {[w, Ts.Wu(b), Nt.Wd.nil{}] : List<&2, Nt.Wd>}; %Equal.sym(Maybe<&2, Fl.Val>, t1, None{}, e) : Fd(x, h, Read(_, v, b), Tk.Run(x, 1n+n, t3, [w, Ts.Wu(b), Ts.Size.wd(_)], h)); Tk.one(r3 => Fd(x, h, None{}, r3), x, 1n+n, True{}, Nt.Test.nil{}, Rt.L(2n), Tu.None.code(), Read.go(), ls3, h, Nt.Wd.nil{}, Tk.loc(h, 2n, ls3, Nt.Wd.nil{}, {==}), {==}, Tu.none.run(x, 1n+n, Sl.Row.most(), ls3, h, live, None{}, {==}))); \{Inr: \{Tuple: +u => e => (+ls3 = {[w, Ts.Wu(b), Ts.Wu(u)] : List<&2, Nt.Wd>}; %Equal.sym(Maybe<&2, Fl.Val>, t1, Some{Fl.Val.u32{u}}, e) : Fd(x, h, Read(_, v, b), Tk.Run(x, 1n+n, t3, [w, Ts.Wu(b), Ts.Size.wd(_)], h)); Tk.one(r3 => Fd(x, h, Read(Some{Fl.Val.u32{u}}, v, b), r3), x, 1n+n, False{}, Nt.Test.nil{}, Rt.L(2n), Tu.None.code(), Read.go(), ls3, h, Ts.Wu(u), Tk.loc(h, 2n, ls3, Ts.Wu(u), {==}), nil.not(u), (+o = Fl.Val.look(v, U32.to_nat(u), U32.to_nat(At(b, u))); +ls2 = {[w, Ts.Wu(b), Ts.Wu(u)] : List<&2, Nt.Wd>}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.if(o, o), o, if.same(o)) : Fd(x, h, _, Tk.Run(x, 1n+n, Read.go(), ls2, h)); Tk.go(r2 => Fd(x, h, o, r2), x, n, Sl.Rt.tree.at(), [Rt.L(0n), Rt.L(2n), t2], ls2, h, [w, Ts.Wu(u), Ts.Wu(At(b, u))], Rk.exps.con(h, Rt.L(0n), [Rt.L(2n), t2], ls2, w, [Ts.Wu(u), Ts.Wu(At(b, u))], Tk.loc(h, 0n, ls2, w, {==}), Rk.exps.two(h, Rt.L(2n), t2, ls2, Ts.Wu(u), Ts.Wu(At(b, u)), Tk.loc(h, 2n, ls2, Ts.Wu(u), {==}), wrap(h, Rt.L(1n), Rt.L(2n), ls2, b, u, Tk.loc(h, 1n, ls2, Ts.Wu(b), {==}), Tk.loc(h, 2n, ls2, Ts.Wu(u), {==})))), (%Ta.all.args(w, u, At(b, u)) : Fd(x, h, o, Ss.Helper.run(x, n, Sl.Rt.tree.at(), _, h)); Ta.walk(32n, n, x, fine, h, live, room, v, fv, w, holds, U32.to_nat(u), U32.to_nat(At(b, u)), Dou.fits.u32(u), Dou.fits.u32(u), Dou.fits.u32(At(b, u)), steps)))))); \{}}; \{}}} : @s2: Tv.Sized(t1) -> Fd(x, h, Read(t1, v, b), Tk.Run(x, 1n+n, t3, [w, Ts.Wu(b), Ts.Size.wd(t1)], h))}(Tv.sized(v))))
    case Inr{g}:
      match g:
        case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep2, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
          +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
          +op = {(sees, (len, (deep2, (el, (ea, (ist, tree)))))) : Fa.Opened(v, ds, p, s, k, sh, es, t)}
          +w1 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
          +ls4 = {[w1, Ts.Wu(b)] : List<&2, Nt.Wd>}
          -t4 = Tk.Run(x, 1n+n, Read.code(), ls4, h)
          +u2 = U.U(W.Size(k))
          +i = U32.to_nat(At(b, u2))
          +fk = {Tn.fits.pow(k, Tv.deep.lt(k, deep2)) : W.Fits(W.Size(k))}
          +o2 = Fl.Val.look(v, W.Size(k), i)
          %Equal.sym(Nt.Wd, w, w1, ew) : Fd(x, h, Read(Fl.Val.size(v), v, b), Tk.Run(x, 1n+n, Read.code(), [_, Ts.Wu(b)], h))
          %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{W.Num(W.Size(k))}, Tv.size.flat(v, ds, p, s, k, sh, es, t, op)) : Fd(x, h, Read(_, v, b), t4)
          %Equal.sym(Nat, U32.to_nat(u2), W.Size(k), Fa.to.fits(W.Size(k), fk)) : Fd(x, h, Fl.Val.if(Fl.Val.look(v, _, i), Fl.Val.look(v, _, i)), t4)
          %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.if(o2, o2), o2, if.same(o2)) : Fd(x, h, _, t4)
          Tk.one(r4 => Fd(x, h, o2, r4), x, 1n+n, True{}, Nt.Test.arr{}, Rt.L(0n), Read.flat(), Rt.Tree.sized(Rt.L(0n), 2n, Read.go()), ls4, h, w1, Tk.loc(h, 0n, ls4, w1, {==}), {==},
            Tk.let(r4 => Fd(x, h, o2, r4), x, 1n+n, Rt.Exp.wrap(Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Aq.Read.code(), ls4, h, Ts.Wu(At(b, u2)), wrap(h, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), ls4, b, u2, Tk.loc(h, 1n, ls4, Ts.Wu(b), {==}), Tk.count(h, Rt.L(0n), ls4, p, s, k, uw, Tk.loc(h, 0n, ls4, w1, {==}))),
              (%Ta.u.word(At(b, u2)) : Fd(x, h, o2, Tk.Run(x, 1n+n, Aq.Read.code(), [w1, Ts.Wu(b), _], h));
                Ta.flat.read(x, fine, h, live, room, ds, f, v, good, p, s, k, uw, sh, es, t, op, i, Dou.fits.u32(At(b, u2)), at.lt(b, W.Size(k), fk, Tn.size.some(k)), Ts.Wu(b), 1n+n, L.le([Tu.End(h), n], [L.F{L.P{L.C{32n}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], L.P{L.C{11n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}, (steps, {==}))))))

def few(+m: Nat, +e: Nat, +le: Gc.Le(e, m)) -> Gc.Le(Nat.add(32n, 12n+e), Tp.Less(m)):
  %Equal.sym(Nat, Nat.double(Nat.double(m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), Tp.four(m)) : Gc.Le(Nat.add(32n, 12n+e), Nat.add(63n, _))
  L.le([m, e], [L.F{L.V{1n}, L.V{0n}}], L.P{L.C{32n}, L.P{L.C{12n}, L.V{1n}}}, L.P{L.C{63n}, L.p.P7()}, (le, {==}))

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
  K.Yes(Fl.Val.is_term(y) || Maybe.is_none(&2, Fl.Val, o))

def term.of(b: Bool, h: K.Yes(b || False{})) -> K.Yes(b):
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
  Gc.And(Ss.Here.live(x, h), Gc.And(Ss.Here.room(h, 141n), Gc.And(Tk.Fine(v), Gc.And(Ss.holds.of(h, v, w), Gc.And(K.Yes(Re.is_good.value(y)), Ss.holds.of(h, y, uy))))))

def given.live(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.Here.live(x, h):
  (a, _) = g
  a

def given.room(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.Here.room(h, 141n):
  (_, (a, _)) = g
  a

def given.fv(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Tk.Fine(v):
  (_, (_, (a, _))) = g
  a

def given.holds(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.holds.of(h, v, w):
  (_, (_, (_, (a, _)))) = g
  a

def given.fy(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> K.Yes(Re.is_good.value(y)):
  (_, (_, (_, (_, (a, _))))) = g
  a

def given.holdsy(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.holds.of(h, y, uy):
  (_, (_, (_, (_, (_, a))))) = g
  a

def ok.job(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +n: Nat, +fn: W.Fits(n), +i: Nat, +fi: W.Fits(i), +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 133n), +fv: Tk.Fine(v), +holds: Ss.holds.of(h, v, w), +fy: Tk.Fine(y), +holdsy: Ss.holds.of(h, y, uy)) -> Jb.Ok(x, Tp.Job(h, v, w, n, i, y, uy, Tp.Less(Tu.Most(x)))):
  (live, (holds, (holdsy, (Rl.nil.holds(h), (fv, (fy, (Unit{}, (fn, (fn, (fi, (K.le.of_zero(Nat.double(Nat.double(Tu.Most(x)))), (Tp.big(Tu.Most(x)), room))))))))))))

# the last locals
def Ls(+w: Nt.Wd, +b: U32, +uy: Nt.Wd, +u: U32, +z: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Ts.Wu(b), uy, Ts.Wu(u), z]

def write.view(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +t: Term(y, Read(Fl.Val.size(v), v, b)), z: Tv.View(x, h, v, w)) ->
  Fw(x, h, Write(Fl.Val.size(v), v, b, y), Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Write.code(), [w, Ts.Wu(b), uy], h)):
  match z:
    case Inl{+deep}:
      +t13 = Rt.W(Nt.Wd.nil{})
      -t12 = Sized.rest(3n, Write.go())
      +t11 = given.fv(x, h, v, w, y, uy, given)
      +t10 = given.live(x, h, v, w, y, uy, given)
      +t9 = given.holds(x, h, v, w, y, uy, given)
      -t6 = Fl.Val.size(v)
      +t1 = Rt.Exp.wrap(Rt.L(1n), Rt.L(3n))
      +live = {t10 : Ss.Here.live(x, h)}
      +fv = {t11 : Tk.Fine(v)}
      +holds = {t9 : Ss.holds.of(h, v, w)}
      +q = Tp.Less(Tu.Most(x))
      +ls = {[w, Ts.Wu(b), uy] : List<&2, Nt.Wd>}
      Tk.one(r => Fw(x, h, Write(t6, v, b, y), r), x, 1n+q, False{}, Nt.Test.arr{}, Rt.L(0n), Write.flat(), Rt.Tree.sized(Rt.L(0n), 3n, Write.go()), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), deep,
        size.then(r => Fw(x, h, Write(t6, v, b, y), r), x, fine, h, live, v, fv, w, holds, q, L.le([Tu.End(h), q], [L.F{L.P{L.C{32n}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], L.C{32n}, L.V{1n}, (few(Tu.Most(x), Tu.End(h), Tu.end.max(x, h, live)), {==})), 3n, Write.go(), ls, {==},
          {\{Inl: e => (+n = {1n+Tp.Less(Tu.Most(x)) : Nat}; +ls5 = {[w, Ts.Wu(b), uy, Nt.Wd.nil{}] : List<&2, Nt.Wd>}; +live4 = {t10 : Ss.Here.live(x, h)}; %Equal.sym(Maybe<&2, Fl.Val>, t6, None{}, e) : Fw(x, h, Write(_, v, b, y), Tk.Run(x, n, t12, [w, Ts.Wu(b), uy, Ts.Size.wd(_)], h)); Tk.one(r5 => Fw(x, h, None{}, r5), x, n, True{}, Nt.Test.nil{}, Rt.L(3n), Tu.None.code(), Write.go(), ls5, h, Nt.Wd.nil{}, Tk.loc(h, 3n, ls5, Nt.Wd.nil{}, {==}), {==}, Tu.none.run(x, n, Tp.Room(), ls5, h, live4, None{}, {==}))); \{Inr: \{Tuple: +u => e0 => (+t8 = Tn.Wn(U32.to_nat(u)); (+t7 = Tn.Wn(U32.to_nat(At(b, u))); (+t5 = Ts.Wu(At(b, u)); (+t4 = Fl.Val.write(v, U32.to_nat(u), U32.to_nat(At(b, u)), y); (+e = {e0 : {t6 == Some{Fl.Val.u32{u}} : Maybe<&2, Fl.Val>}}; +n = {1n+Tp.Less(Tu.Most(x)) : Nat}; +ls5 = {[w, Ts.Wu(b), uy, Ts.Wu(u)] : List<&2, Nt.Wd>}; %Equal.sym(Maybe<&2, Fl.Val>, t6, Some{Fl.Val.u32{u}}, e) : Fw(x, h, Write(_, v, b, y), Tk.Run(x, n, t12, [w, Ts.Wu(b), uy, Ts.Size.wd(_)], h)); Tk.one(r5 => Fw(x, h, Write(Some{Fl.Val.u32{u}}, v, b, y), r5), x, n, False{}, Nt.Test.nil{}, Rt.L(3n), Tu.None.code(), Write.go(), ls5, h, Ts.Wu(u), Tk.loc(h, 3n, ls5, Ts.Wu(u), {==}), nil.not(u), (+live3 = {t10 : Ss.Here.live(x, h)}; +room = {given.room(x, h, v, w, y, uy, given) : Ss.Here.room(h, 141n)}; +fv3 = {t11 : Tk.Fine(v)}; +holds3 = {t9 : Ss.holds.of(h, v, w)}; +q3 = Tp.Less(Tu.Most(x)); +ls4 = {[w, Ts.Wu(b), uy, Ts.Wu(u)] : List<&2, Nt.Wd>}; +ws = {[w, Ts.Wu(u), t5] : List<&2, Nt.Wd>}; +o = Fl.Val.look(v, U32.to_nat(u), U32.to_nat(At(b, u))); +r4 = Ss.Helper.run(x, q3, Sl.Rt.tree.at(), ws, h); +big = {few(Tu.Most(x), Tu.End(h), Tu.end.max(x, h, live3)) : Gc.Le(Nat.add(32n, 12n+Tu.End(h)), q3)}; Tk.res.same(a => Fw(x, h, Write(Some{Fl.Val.u32{u}}, v, b, y), a), Tk.Run(x, 1n+q3, Write.go(), ls4, h), Nt.Res.then(r4, z4 => s4 => Nt.Ins.run(1n+q3, Write.last(), Ls(w, b, uy, u, z4), s4, Ss.Fix.fs(x))), Sr.run.call(q3, Sl.Rt.tree.at(), Look.es(), Write.last(), ls4, Ss.Here.state(h), Ss.Fix.fs(x), ws, r4, Rk.exps.con(h, Rt.L(0n), [Rt.L(3n), t1], ls4, w, [Ts.Wu(u), t5], Tk.loc(h, 0n, ls4, w, {==}), Rk.exps.two(h, Rt.L(3n), t1, ls4, Ts.Wu(u), t5, Tk.loc(h, 3n, ls4, Ts.Wu(u), {==}), wrap(h, Rt.L(1n), Rt.L(3n), ls4, b, u, Tk.loc(h, 1n, ls4, Ts.Wu(b), {==}), Tk.loc(h, 3n, ls4, Ts.Wu(u), {==})))), {==}), {\{Some: +v0 => t2 => \{Tuple: \{Tuple: +term => _ => \{Tuple: +z2 => \{Tuple: +k => \{Tuple: e2 => \{Tuple: live2 => \{Tuple: +after => holds0 => (+room2 = {given.room(x, h, v, w, y, uy, given) : Ss.Here.room(h, 141n)}; +fv2 = {t11 : Tk.Fine(v)}; +holds2 = {t9 : Ss.holds.of(h, v, w)}; +fy = {(term.of(Fl.Val.is_term(y), t2), given.fy(x, h, v, w, y, uy, given)) : Tk.Fine(y)}; +holdsy = {given.holdsy(x, h, v, w, y, uy, given) : Ss.holds.of(h, y, uy)}; +n2 = {1n+Tp.Less(Tu.Most(x)) : Nat}; +ls3 = Ls(w, b, uy, u, z2); +o1 = t4; +has = {holds0 : Ss.holds.of(k, v0, z2)}; %Equal.sym(Nt.Res, r4, Ss.ret.state(z2, k), e2) : Fw(x, h, o1, Nt.Res.then(_, z2 => s2 => Nt.Ins.run(n2, Write.last(), Ls(w, b, uy, u, z2), s2, Ss.Fix.fs(x)))); Tk.one(r3 => Fw(x, h, o1, r3), x, n2, False{}, Nt.Test.none{}, Rt.L(4n), Tu.None.code(), Rt.Go(Rt.Rt.tree.down(), Down.es()), ls3, k, z2, Tk.loc(k, 4n, ls3, z2, {==}), not.none(z2, Sk2.some.word(v0, z2, k, term, has)), Tk.go(r3 => Fw(x, h, o1, r3), x, Tp.Less(Tu.Most(x)), Rt.Rt.tree.down(), Down.es(), ls3, k, [w, Ts.Wu(u), t5, uy, Nt.Wd.nil{}], (+ls2 = Ls(w, b, uy, u, z2); Rk.exps.con(k, Rt.L(0n), [Rt.L(3n), t1, Rt.L(2n), t13], ls2, w, [Ts.Wu(u), t5, uy, Nt.Wd.nil{}], Tk.loc(k, 0n, ls2, w, {==}), Rk.exps.con(k, Rt.L(3n), [t1, Rt.L(2n), t13], ls2, Ts.Wu(u), [t5, uy, Nt.Wd.nil{}], Tk.loc(k, 3n, ls2, Ts.Wu(u), {==}), Rk.exps.con(k, t1, [Rt.L(2n), t13], ls2, t5, [uy, Nt.Wd.nil{}], wrap(k, Rt.L(1n), Rt.L(3n), ls2, b, u, Tk.loc(k, 1n, ls2, Ts.Wu(b), {==}), Tk.loc(k, 3n, ls2, Ts.Wu(u), {==})), Rk.exps.two(k, Rt.L(2n), t13, ls2, uy, Nt.Wd.nil{}, Tk.loc(k, 2n, ls2, uy, {==}), Tk.imm(k, Nt.Wd.nil{}, ls2)))))), (+q2 = Tp.Less(Tu.Most(x)); +o2 = t4; %{(%Ta.u.word(u) : {[w, t8, t7, uy, Nt.Wd.nil{}] == [w, _, t5, uy, Nt.Wd.nil{}] : List<&2, Nt.Wd>}; %Ta.u.word(At(b, u)) : {[w, t8, t7, uy, Nt.Wd.nil{}] == [w, t8, _, uy, Nt.Wd.nil{}] : List<&2, Nt.Wd>}; {==}) : {[w, t8, t7, uy, Nt.Wd.nil{}] == [w, Ts.Wu(u), t5, uy, Nt.Wd.nil{}] : List<&2, Nt.Wd>}} : Fw(x, h, o2, Ss.Helper.run(x, q2, Rt.Rt.tree.down(), _, k)); +r2 = Ss.Helper.run(x, q2, Rt.Rt.tree.down(), [w, t8, t7, uy, Nt.Wd.nil{}], k); %Jb.plug.nil(o2) : Fw(x, h, _, r2); Jb.finds.after(x, 8n, 133n, Tp.Room(), h, k, Tup.Plug.maybe(Nil{}, o2), r2, after, {==}, Jb.down(x, fine, Tp.Job(k, v, w, U32.to_nat(u), U32.to_nat(At(b, u)), y, uy, q2), ok.job(x, k, v, w, y, uy, U32.to_nat(u), Dou.fits.u32(u), U32.to_nat(At(b, u)), Dou.fits.u32(At(b, u)), live2, Sh.room.after(8n, h, k, after, 133n, room2), fv2, Sh.keep(8n, h, k, after, Re.Tree.of(v), w, holds2), fy, Sh.keep(8n, h, k, after, Re.Tree.of(y), uy, holdsy)))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{None: t2 => \{Tuple: +k => \{Tuple: e2 => \{Tuple: live2 => after => (+n2 = {1n+Tp.Less(Tu.Most(x)) : Nat}; +ls3 = Ls(w, b, uy, u, Nt.Wd.none{}); %Equal.sym(Nt.Res, r4, Ss.ret.none(k), e2) : Fw(x, h, None{}, Nt.Res.then(_, z2 => s2 => Nt.Ins.run(n2, Write.last(), Ls(w, b, uy, u, z2), s2, Ss.Fix.fs(x)))); Tk.one(r3 => Fw(x, h, None{}, r3), x, n2, True{}, Nt.Test.none{}, Rt.L(4n), Tu.None.code(), Rt.Go(Rt.Rt.tree.down(), Down.es()), ls3, k, Nt.Wd.none{}, Tk.loc(k, 4n, ls3, Nt.Wd.none{}, {==}), {==}, Tk.ret(r3 => Fw(x, h, None{}, r3), x, n2, Rt.W(Nt.Wd.none{}), ls3, k, Nt.Wd.none{}, Tk.imm(k, Nt.Wd.none{}, ls3), (k, ({==}, (live2, Ssim_ro.after.up(Tp.Room(), h, k, 8n, {==}, after))))))); \{}}; \{}}; \{}}; \{}}} : @o3: Maybe<&2, Fl.Val> -> @+t2: Term(y, o3) -> @g2: Ts.Finds(x, Sl.Row.most(), h, o3, r4) -> Fw(x, h, Fl.Val.if(o3, t4), Nt.Res.then(r4, z3 => s3 => Nt.Ins.run(1n+Tp.Less(Tu.Most(x)), Write.last(), Ls(w, b, uy, u, z3), s3, Ss.Fix.fs(x))))}(o, term.if(y, o, (%e : Term(y, Read(_, v, b)); t)), (%Ta.all.args(w, u, At(b, u)) : Fd(x, h, o, Ss.Helper.run(x, q3, Sl.Rt.tree.at(), _, h)); Ta.walk(32n, q3, x, fine, h, live3, Jb.room.le(h, 8n, 141n, {==}, room), v, fv3, w, holds3, U32.to_nat(u), U32.to_nat(At(b, u)), Dou.fits.u32(u), Dou.fits.u32(u), Dou.fits.u32(At(b, u)), big))))))))))); \{}}; \{}}} : @s5: Tv.Sized(t6) -> Fw(x, h, Write(t6, v, b, y), Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), t12, [w, Ts.Wu(b), uy, Ts.Size.wd(t6)], h))}(Tv.sized(v))))
    case Inr{g}:
      match g:
        case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k2, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t3, Tuple{+sees, Tuple{+len, Tuple{+deep2, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
          +live5 = {given.live(x, h, v, w, y, uy, given) : Ss.Here.live(x, h)}
          +room3 = {given.room(x, h, v, w, y, uy, given) : Ss.Here.room(h, 141n)}
          +fv4 = {given.fv(x, h, v, w, y, uy, given) : Tk.Fine(v)}
          +holds4 = {given.holds(x, h, v, w, y, uy, given) : Ss.holds.of(h, v, w)}
          +holdsy2 = {given.holdsy(x, h, v, w, y, uy, given) : Ss.holds.of(h, y, uy)}
          +tree = {tree0 : {Re.Tree.of(W.Tr.val(t3)) == A.Els.tree(sh, k2, s, es) : Gc.Tree}}
          +op = {(sees, (len, (deep2, (el, (ea, (ist, tree)))))) : Fa.Opened(v, ds, p, s, k2, sh, es, t3)}
          +t15 = Tv.size.flat(v, ds, p, s, k2, sh, es, t3, op)
          +w1 = {Nt.Wd.arr{p, s, k2, uw} : Nt.Wd}
          +ls6 = {[w1, Ts.Wu(b), uy] : List<&2, Nt.Wd>}
          +n3 = {1n+Tp.Less(Tu.Most(x)) : Nat}
          -t14 = Tk.Run(x, n3, Write.code(), ls6, h)
          +u2 = U.U(W.Size(k2))
          +i = U32.to_nat(At(b, u2))
          +fk = {Tn.fits.pow(k2, Tv.deep.lt(k2, deep2)) : W.Fits(W.Size(k2))}
          +lt = {at.lt(b, W.Size(k2), fk, Tn.size.some(k2)) : Tn.Lt(i, W.Size(k2))}
          +v1 = W.Tr.val(t3)
          +o4 = Fl.Val.write(v1, W.Size(k2), i, y)
          +hit = {(%Equal.sym(Fl.Val, v, v1, ea) : {Fl.Val.look(_, W.Size(k2), i) == Some{W.Tr.at(k2, t3, i)} : Maybe<&2, Fl.Val>}; Lk.look.hit(k2, t3, ist, i, lt)) : {Fl.Val.look(v, W.Size(k2), i) == Some{W.Tr.at(k2, t3, i)} : Maybe<&2, Fl.Val>}}
          +fy2 = {(term.of(Fl.Val.is_term(y), (%hit : Term(y, _); %Fa.to.fits(W.Size(k2), fk) : Term(y, Fl.Val.look(v, _, U32.to_nat(At(b, u2)))); term.if(y, Fl.Val.look(v, U32.to_nat(u2), U32.to_nat(At(b, u2))), (%t15 : Term(y, Read(_, v, b)); t)))), given.fy(x, h, v, w, y, uy, given)) : Tk.Fine(y)}
          +ok = {ok.job(x, h, v, w, y, uy, W.Size(k2), fk, i, Dou.fits.u32(At(b, u2)), live5, Jb.room.le(h, 133n, 141n, {==}, room3), fv4, holds4, fy2, holdsy2) : Jb.Ok(x, Tp.Job(h, v, w, W.Size(k2), i, y, uy, Tp.Less(Tu.Most(x))))}
          +ok1 = {(%ea : Jb.Ok(x, Tp.Job(h, _, w, W.Size(k2), i, y, uy, Tp.Less(Tu.Most(x)))); ok) : Jb.Ok(x, Tp.Job(h, v1, w, W.Size(k2), i, y, uy, Tp.Less(Tu.Most(x))))}
          +ok2 = {(%ew : Jb.Ok(x, Tp.Job(h, v1, _, W.Size(k2), i, y, uy, Tp.Less(Tu.Most(x)))); ok1) : Jb.Ok(x, Tp.Job(h, v1, w1, W.Size(k2), i, y, uy, Tp.Less(Tu.Most(x))))}
          +good = {K.p2.snd(K.Yes(Fl.Val.is_term(v)), K.Yes(Re.is_good.value(v)), fv4) : K.Yes(Re.is_good.value(v))}
          %Equal.sym(Nt.Wd, w, w1, ew) : Fw(x, h, Write(Fl.Val.size(v), v, b, y), Tk.Run(x, n3, Write.code(), [_, Ts.Wu(b), uy], h))
          %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{W.Num(W.Size(k2))}, t15) : Fw(x, h, Write(_, v, b, y), t14)
          %Equal.sym(Nat, U32.to_nat(u2), W.Size(k2), Fa.to.fits(W.Size(k2), fk)) : Fw(x, h, Fl.Val.if(Fl.Val.look(v, _, i), Fl.Val.write(v, _, i, y)), t14)
          %Equal.sym(Fl.Val, v, v1, ea) : Fw(x, h, Fl.Val.if(Fl.Val.look(_, W.Size(k2), i), Fl.Val.write(_, W.Size(k2), i, y)), t14)
          %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.look(v1, W.Size(k2), i), Some{W.Tr.at(k2, t3, i)}, Lk.look.hit(k2, t3, ist, i, lt)) : Fw(x, h, Fl.Val.if(_, o4), t14)
          Tk.one(r6 => Fw(x, h, o4, r6), x, n3, True{}, Nt.Test.arr{}, Rt.L(0n), Write.flat(), Rt.Tree.sized(Rt.L(0n), 3n, Write.go()), ls6, h, w1, Tk.loc(h, 0n, ls6, w1, {==}), {==},
            Tk.let(r6 => Fw(x, h, o4, r6), x, n3, Rt.Exp.wrap(Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Rt.Tree.set(), ls6, h, Ts.Wu(At(b, u2)), wrap(h, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), ls6, b, u2, Tk.loc(h, 1n, ls6, Ts.Wu(b), {==}), Tk.count(h, Rt.L(0n), ls6, p, s, k2, uw, Tk.loc(h, 0n, ls6, w1, {==}))),
              (%Ta.u.word(At(b, u2)) : Fw(x, h, o4, Tk.Run(x, n3, Rt.Tree.set(), [w1, Ts.Wu(b), uy, _], h));
                Tp.set.run(x, fine, h, ds, f, p, s, k2, uw, sh, es, t3, Ts.Wu(b), i, y, uy, Tp.Less(Tu.Most(x)), ok2, sees, len, deep2, (ist, ((%ea : K.Yes(Re.Val.is_good(_, Re.Place.value{})); good), tree)), ist, lt))))

def Ts.near_put(x, fine, h, live, room, v, term, good, b, y, termy, goody, w, holds, u, holdsy, n):
  +given = {(live, (Jb.room.le(h, 141n, Tp.Room(), {==}, room), ((term, good), (holds, (goody, holdsy))))) : Given(x, h, v, w, y, u)}
  Tu.later(x, Tp.Room(), h, Write(Fl.Val.size(v), v, b, y), n, Sl.Rt.near.put(), [w, Ts.Wu(b), u],
    Tk.fun(r => Fw(x, h, Write(Fl.Val.size(v), v, b, y), r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.put(), 3n, Write.code(), [w, Ts.Wu(b), u], h, Tk.near.put.found(x), {==},
      write.view(x, fine, h, v, w, y, u, given, b, termy, Tv.view(x, h, live, v, term, good, w, holds))))

# No array
# --------

# no size, so no element
def none.view(+c: Nt.Ins, +i: Nat, +es: List<&2, Nt.Wd>, +o: Nt.Ins, +a: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +v: Fl.Val, +fv: Tk.Fine(v), +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +w: Nt.Wd, +holds: Ss.holds.of(h, v, w), +l: {Nt.Wds.get(Nt.Wds.snoc(Con{w, es}, Nt.Wd.nil{}), i) == Some{Nt.Wd.nil{}} : Maybe<&2, Nt.Wd>}, z: Tv.View(x, h, v, w)) ->
  Ts.Finds(x, a, h, None{}, Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Rt.If1(Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c)), Con{w, es}, h)):
  match z:
    case Inl{+deep}:
      +q = Tp.Less(Tu.Most(x))
      +ls = {Con{w, es} : List<&2, Nt.Wd>}
      +t1 = Nt.Wds.snoc(ls, Nt.Wd.nil{})
      Tk.one(r => Ts.Finds(x, a, h, None{}, r), x, 1n+q, False{}, Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), deep,
        size.then(r => Ts.Finds(x, a, h, None{}, r), x, fine, h, live, v, fv, w, holds, q, L.le([Tu.End(h), q], [L.F{L.P{L.C{32n}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], L.C{32n}, L.V{1n}, (few(Tu.Most(x), Tu.End(h), Tu.end.max(x, h, live)), {==})), i, c, ls, {==},
          (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no) : Ts.Finds(x, a, h, None{}, Tk.Run(x, 1n+q, Sized.rest(i, c), Nt.Wds.snoc(ls, Ts.Size.wd(_)), h));
            Tk.one(r => Ts.Finds(x, a, h, None{}, r), x, 1n+q, True{}, Nt.Test.nil{}, Rt.L(i), Tu.None.code(), c, t1, h, Nt.Wd.nil{}, Tk.loc(h, i, t1, Nt.Wd.nil{}, l), {==}, Tu.none.run(x, 1n+q, a, t1, h, live, None{}, {==})))))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{_, Tuple{_, Tuple{+sh, Tuple{+es1, Tuple{+t, op}}}}}}}}}}}:
      K.none.some(Fl.Val, Ts.Finds(x, a, h, None{}, Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Rt.If1(Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c)), Con{w, es}, h)), W.Num(W.Size(k)), (%no : {_ == Some{W.Num(W.Size(k))} : Maybe<&2, Fl.Val>}; Tv.size.flat(v, ds, p, s, k, sh, es1, t, op)))

def Ts.near_none(x, fine, h, live, v, term, good, no, w, holds, z, n):
  Tu.later(x, Sl.Row.most(), h, None{}, n, Sl.Rt.near.at(), [w, z],
    Tk.fun(r => Fd(x, h, None{}, r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.at(), 2n, Read.code(), [w, z], h, Tk.near.at.found(x), {==},
      none.view(Read.go(), 2n, [z], Read.flat(), Sl.Row.most(), x, fine, h, live, v, (term, good), no, w, holds, {==}, Tv.view(x, h, live, v, term, good, w, holds))))

def Ts.near_put_none(x, fine, h, live, v, term, good, no, w, holds, z, u, n):
  Tu.later(x, Tp.Room(), h, None{}, n, Sl.Rt.near.put(), [w, z, u],
    Tk.fun(r => Fw(x, h, None{}, r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.put(), 3n, Write.code(), [w, z, u], h, Tk.near.put.found(x), {==},
      none.view(Write.go(), 3n, [z, u], Write.flat(), Tp.Room(), x, fine, h, live, v, (term, good), no, w, holds, {==}, Tv.view(x, h, live, v, term, good, w, holds))))
