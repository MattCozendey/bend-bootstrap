import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/sums.bend as U
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as T
import ../../Model/shared/decode.bend as De
import ../../Model/shared/valid.bend as Va
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma
import ./ks.bend as Ks
import ./raws.bend as Rw
import ./tree.bend as Tf
import ../group.bend as G
import ../../Shader/proofs/shader.bend as S
import ./module.bend as Mo
import ./group_ids.bend as Gi
import ./group_ok.bend as Go
import ./dispatch_tree.bend as Dt
import ./dispatch_valid.bend as Dv
import ./group_tree.bend as Gt
import ./group_walk.bend as Gw

# The module of the lane machine is valid
# =======================================
#
# The first instructions, up to the code of the shader, are a closed term, and our solver computes what the host checks there: whatever comes behind them. For the code
# there are the lemmas of ./module.bend and ./group_walk.bend, which go along it. 282: the first id of the code. 21351: the id behind the last one.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the id behind the last one, for any code
def End(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> Nat:
  Nat.add(282n, Nat.add(Mo.Code.size(a), 5n+Nat.add(Mo.Exp.size(t), Nat.add(Mo.Code.size(b), Mo.Code.size(c)))))

# The instructions before the code
# --------------------------------

def Before(rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  Dt.Front.raws(277, Rw.Consts.raws(Gi.Constants(), 18, Dt.Inputs.raws(277, Dt.Start.raws(88n, 86n, 86, Go.Ids(), 277, 278, rest))))

# what made the ids of a module
def Made0() -> Tr.Tree<Sx.Opc>:
  +tg = Tr.Tree.set(Sx.Opc, Mo.OpcTree.globals(Mo.OpcTree.consts(Gi.Constants(), 18n, Mo.OpcTree.head())), 277, Sx.Opc.Variable{})
  +tl = Tr.Tree.set(Sx.Opc, Tr.Tree.set(Sx.Opc, tg, 13, Sx.Opc.Function{}), 278, Sx.Opc.Label{})
  +tv = Mo.OpcTree.vars(88n, 189n, tl)
  Tr.Tree.set(Sx.Opc, Tr.Tree.set(Sx.Opc, Tr.Tree.set(Sx.Opc, tv, 279, Sx.Opc.ArrayLength{}), 280, Sx.Opc.Load{}), 281, Sx.Opc.CompositeExtract{})

def before.order(+rest: List<&2, De.Raw>) -> {Va.Order.go(Before(rest), Some{Va.Order{0, Tr.Tree.none{}}}, 21351) == Va.Order.go(rest, Some{Va.Order{9, Made0()}}, 21351) : Maybe<&2, Va.Order>}:
  {==}

def before.models(+rest: List<&2, De.Raw>) -> {Va.Raws.models(Before(rest), 0n) == Va.Raws.models(rest, 1n) : Nat}:
  {==}

def ks.len() -> {K.len(U32, Gi.Constants()) == 171n : Nat}:
  {==}

# no id from 282 on is made there
def before.free(+len: Nat, +fh: {N.fits(32n, Nat.add(282n, len)) == True{} : Bool}) -> Mo.FreeOpc(Made0(), 282n, len):
  +th = Mo.OpcTree.head()
  +tc = Mo.OpcTree.consts(Gi.Constants(), 18n, th)
  +tg = Mo.OpcTree.globals(tc)
  +tw = Tr.Tree.set(Sx.Opc, tg, 277, Sx.Opc.Variable{})
  +tf = Tr.Tree.set(Sx.Opc, tw, 13, Sx.Opc.Function{})
  +tl = Tr.Tree.set(Sx.Opc, tf, 278, Sx.Opc.Label{})
  +tv = Mo.OpcTree.vars(88n, 189n, tl)
  +t1 = Tr.Tree.set(Sx.Opc, tv, 279, Sx.Opc.ArrayLength{})
  +t2 = Tr.Tree.set(Sx.Opc, t1, 280, Sx.Opc.Load{})
  Mo.free.opc.after.set.gt(len, t2, 281n, Sx.Opc.CompositeExtract{}, 282n, {==}, fh, {==},
    Mo.free.opc.after.set.gt(len, t1, 280n, Sx.Opc.Load{}, 282n, {==}, fh, {==},
      Mo.free.opc.after.set.gt(len, tv, 279n, Sx.Opc.ArrayLength{}, 282n, {==}, fh, {==},
        Mo.free.opc.after.vars(len, 88n, 189n, tl, 282n, {==}, fh, {==},
          Mo.free.opc.after.set.gt(len, tf, 278n, Sx.Opc.Label{}, 282n, {==}, fh, {==},
            Mo.free.opc.after.set.gt(len, tw, 13n, Sx.Opc.Function{}, 282n, {==}, fh, {==},
              Mo.free.opc.after.set.gt(len, tg, 277n, Sx.Opc.Variable{}, 282n, {==}, fh, {==},
                Mo.free.opc.after.globals(len, tc, 282n, fh, {==},
                  Mo.free.opc.after.consts(len, Gi.Constants(), 18n, th, 282n, {==}, fh, {==}, Mo.free.opc.head(len, 282n, {==}, fh))))))))))

# The order of the ids
# --------------------

def Loop0(+a: Sh.Code) -> Nat:
  Nat.add(282n, Mo.Code.size(a))

def Body(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> List<&2, De.Raw>:
  Rw.Code.raws(a, Go.Ids(), 282, 0, 0, Rw.Loop.raws(Tt.Code.next(a, 282), t, b, c, Go.Ids(), Nil{}))

def Ids(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> Tr.Tree<Sx.Opc>:
  Mo.OpcTree.loop(Loop0(a), t, b, c, Mo.OpcTree.code(a, 282n, 0n, Made0()))

def loop.at(+a: Sh.Code) -> {Tt.Code.next(a, 282) == U.U(Loop0(a)) : U32}:
  Mo.code.next.size(a, 282n)

def ordered(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +sa: Yes(Tf.StructOk(a, False{})), +sb: Yes(Tf.StructOk(b, False{})), +sc: Yes(Tf.StructOk(c, False{})),
  +fe: Yes(N.fits(32n, End(a, t, b, c))), +eb: {U.U(End(a, t, b, c)) == 21351 : U32}) ->
  {Va.Order.go(Before(Body(a, t, b, c)), Some{Va.Order{0, Tr.Tree.none{}}}, 21351) == Some{Va.Order{9, Ids(a, t, b, c)}} : Maybe<&2, Va.Order>}:
  +s_tbc = Nat.add(Mo.Exp.size(t), Nat.add(Mo.Code.size(b), Mo.Code.size(c)))
  +e = End(a, t, b, c)
  +h = Loop0(a)
  +t0 = Made0()
  +ta = Mo.OpcTree.code(a, 282n, 0n, t0)
  +as = {K.add.assoc(282n, Mo.Code.size(a), 5n+s_tbc) : {Nat.add(h, 5n+s_tbc) == e : Nat}}
  +le_loop = {(%Equal.sym(Nat, Nat.add(h, 5n+s_tbc), e, as) : Yes(Nat.is_le(_, e)); K.le.refl(e)) : Yes(Nat.is_le(Nat.add(h, 5n+s_tbc), e))}
  +le_a = K.le.trans(h, Nat.add(h, 5n+s_tbc), e, K.le.add(h, 5n+s_tbc), le_loop)
  +fl = N.fits.le(32n, Nat.add(h, 5n+s_tbc), e, le_loop, fe)
  +fh = N.fits.le(32n, h, e, le_a, fe)
  +fr = before.free(Nat.add(Mo.Code.size(a), 5n+s_tbc), fe)
  +r_loop = Rw.Loop.raws(U.U(h), t, b, c, Go.Ids(), Nil{})
  Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(Before(Body(a, t, b, c)), Some{Va.Order{0, Tr.Tree.none{}}}, 21351), Va.Order.go(Body(a, t, b, c), Some{Va.Order{9, t0}}, 21351), Some{Va.Order{9, Ids(a, t, b, c)}},
    before.order(Body(a, t, b, c)),
    (%Equal.sym(U32, Tt.Code.next(a, 282), U.U(h), loop.at(a)) : {Va.Order.go(Rw.Code.raws(a, Go.Ids(), 282, 0, 0, Rw.Loop.raws(_, t, b, c, Go.Ids(), Nil{})), Some{Va.Order{9, t0}}, 21351) == Some{Va.Order{9, Ids(a, t, b, c)}} : Maybe<&2, Va.Order>};
      %eb : {Va.Order.go(Rw.Code.raws(a, Go.Ids(), 282, 0, 0, r_loop), Some{Va.Order{9, t0}}, _) == Some{Va.Order{9, Ids(a, t, b, c)}} : Maybe<&2, Va.Order>};
      Equal.trans(Maybe<&2, Va.Order>, Va.Order.go(Rw.Code.raws(a, Go.Ids(), 282, 0, 0, r_loop), Some{Va.Order{9, t0}}, U.U(e)), Va.Order.go(r_loop, Some{Va.Order{9, ta}}, U.U(e)), Some{Va.Order{9, Ids(a, t, b, c)}},
        Mo.order.code(a, False{}, Go.Ids(), 282n, 0, 0n, r_loop, t0, e, sa, {==}, {==}, le_a, fe, Mo.free.opc.take(Mo.Code.size(a), 5n+s_tbc, t0, 282n, fr), Unit{}),
        Mo.order.loop(h, t, b, c, Go.Ids(), Nil{}, ta, e, sb, sc, K.lt.le.lt(0n, 282n, h, {==}, K.le.add(282n, Mo.Code.size(a))), le_loop, fe,
          Mo.free.opc.after.code.above(5n+s_tbc, a, False{}, 282n, 0n, t0, h, sa, {==}, fh, fl, K.le.refl(h), Mo.free.opc.drop(Mo.Code.size(a), 5n+s_tbc, t0, 282n, fr))))))

# What the instructions need
# --------------------------

def Got(+ids: Tr.Tree<Sx.Opc>, +k: U32, +o: Sx.Opc) -> Data:
  {Tr.Tree.get(Sx.Opc, ids, k) == Some{o} : Maybe<&2, Sx.Opc>}

def loop.end(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> {Nat.add(Nat.add(1n+Nat.add(4n+Loop0(a), Mo.Exp.size(t)), Mo.Code.size(b)), Mo.Code.size(c)) == End(a, t, b, c) : Nat}:
  +h = Loop0(a)
  +s_bc = Nat.add(Mo.Code.size(b), Mo.Code.size(c))
  +s_tbc = Nat.add(Mo.Exp.size(t), s_bc)
  Equal.trans(Nat, Nat.add(Nat.add(1n+Nat.add(4n+h, Mo.Exp.size(t)), Mo.Code.size(b)), Mo.Code.size(c)), Nat.add(h, 5n+s_tbc), End(a, t, b, c),
    Equal.trans(Nat, Nat.add(Nat.add(1n+Nat.add(4n+h, Mo.Exp.size(t)), Mo.Code.size(b)), Mo.Code.size(c)), Nat.add(1n+Nat.add(4n+h, Mo.Exp.size(t)), s_bc), Nat.add(h, 5n+s_tbc),
      K.add.assoc(1n+Nat.add(4n+h, Mo.Exp.size(t)), Mo.Code.size(b), Mo.Code.size(c)),
      Equal.trans(Nat, 1n+Nat.add(Nat.add(4n+h, Mo.Exp.size(t)), s_bc), 5n+Nat.add(h, s_tbc), Nat.add(h, 5n+s_tbc),
        Equal.cong(Nat, Nat, k => 1n+k, Nat.add(Nat.add(4n+h, Mo.Exp.size(t)), s_bc), 4n+Nat.add(h, s_tbc), K.add.assoc(4n+h, Mo.Exp.size(t), s_bc)),
        Equal.sym(Nat, Nat.add(h, 5n+s_tbc), 5n+Nat.add(h, s_tbc),
          Equal.trans(Nat, Nat.add(h, 5n+s_tbc), 1n+Nat.add(h, 4n+s_tbc), 5n+Nat.add(h, s_tbc), K.add.succ(h, 4n+s_tbc),
            Equal.cong(Nat, Nat, k => 1n+k, Nat.add(h, 4n+s_tbc), 4n+Nat.add(h, s_tbc), Mo.nat.add4.l(h, s_tbc)))))),
    K.add.assoc(282n, Mo.Code.size(a), 5n+s_tbc))

def got(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +o: Sx.Opc, +sa: Yes(Tf.StructOk(a, False{})), +sb: Yes(Tf.StructOk(b, False{})), +sc: Yes(Tf.StructOk(c, False{})),
  +fe: Yes(N.fits(32n, End(a, t, b, c))), +fk: Yes(N.fits(32n, k)), +hk: Yes(Nat.is_lt(k, 282n)), +g: Got(Made0(), U.U(k), o)) -> Got(Ids(a, t, b, c), U.U(k), o):
  +h = Loop0(a)
  +ta = Mo.OpcTree.code(a, 282n, 0n, Made0())
  +fl = {(%Equal.sym(Nat, Nat.add(Nat.add(1n+Nat.add(4n+h, Mo.Exp.size(t)), Mo.Code.size(b)), Mo.Code.size(c)), End(a, t, b, c), loop.end(a, t, b, c)) : Yes(N.fits(32n, _)); fe) :
    Yes(N.fits(32n, Nat.add(Nat.add(1n+Nat.add(4n+h, Mo.Exp.size(t)), Mo.Code.size(b)), Mo.Code.size(c))))}
  +fh = N.fits.le(32n, h, End(a, t, b, c), K.le.mono(282n, Mo.Code.size(a), Nat.add(Mo.Code.size(a), 5n+Nat.add(Mo.Exp.size(t), Nat.add(Mo.Code.size(b), Mo.Code.size(c)))), K.le.add(Mo.Code.size(a), 5n+Nat.add(Mo.Exp.size(t), Nat.add(Mo.Code.size(b), Mo.Code.size(c))))), fe)
  Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, Ids(a, t, b, c), U.U(k)), Tr.Tree.get(Sx.Opc, ta, U.U(k)), Some{o},
    Mo.opc.loop.below(h, t, b, c, ta, k, sb, sc, fl, fk, K.lt.le.lt(k, 282n, h, hk, K.le.add(282n, Mo.Code.size(a)))),
    Equal.trans(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, ta, U.U(k)), Tr.Tree.get(Sx.Opc, Made0(), U.U(k)), Some{o}, Mo.opc.code.below(a, False{}, 282n, 0n, Made0(), k, sa, {==}, fh, fk, hk), g))

def Makers(+ids: Tr.Tree<Sx.Opc>) -> Data:
  K.P2(Got(ids, 277, Sx.Opc.Variable{}), Mo.MakersOk(ids))

def makers(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +sa: Yes(Tf.StructOk(a, False{})), +sb: Yes(Tf.StructOk(b, False{})), +sc: Yes(Tf.StructOk(c, False{})), +fe: Yes(N.fits(32n, End(a, t, b, c)))) -> Makers(Ids(a, t, b, c)):
  (got(a, t, b, c, 277n, Sx.Opc.Variable{}, sa, sb, sc, fe, {==}, {==}, {==}),
    (got(a, t, b, c, 5n, Sx.Opc.TypeRuntimeArray{}, sa, sb, sc, fe, {==}, {==}, {==}), (got(a, t, b, c, 6n, Sx.Opc.TypeStruct{}, sa, sb, sc, fe, {==}, {==}, {==}),
      (got(a, t, b, c, 12n, Sx.Opc.Variable{}, sa, sb, sc, fe, {==}, {==}, {==}), (got(a, t, b, c, 14n, Sx.Opc.Variable{}, sa, sb, sc, fe, {==}, {==}, {==}),
        (got(a, t, b, c, 15n, Sx.Opc.Variable{}, sa, sb, sc, fe, {==}, {==}, {==}), (got(a, t, b, c, 16n, Sx.Opc.Variable{}, sa, sb, sc, fe, {==}, {==}, {==}), got(a, t, b, c, 17n, Sx.Opc.Variable{}, sa, sb, sc, fe, {==}, {==}, {==}))))))))

# the marks of the front, but for the first one
def Decos(rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  List.drop(&2, De.Raw, Dt.Front.raws(277, rest), 6n)

def inner(+x: U32, +oids: Tr.Tree<Sx.Opc>, +e: Yes(Bool.and(Bool.not(De.Env.has(Gw.Env0(), x, 2)), Bool.not(De.Env.has(Gw.Env0(), x, 3))))) -> Yes(Va.Whole.are_inner([x], Va.Whole{66816, Gw.Env0(), oids, 13})):
  K.and.i(Bool.and(Bool.not(De.Env.has(Gw.Env0(), x, 2)), Bool.not(De.Env.has(Gw.Env0(), x, 3))), True{}, e, {==})

def decos.valid(+rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, mk: Mo.MakersOk(oids)) ->
  {Va.Raws.are_valid(Decos(rest), Va.Whole{66816, Gw.Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Gw.Env0(), oids, 13}) : Bool}:
  match mk:
    case Tuple{g5, Tuple{g6, Tuple{g12, Tuple{g14, Tuple{g15, Tuple{g16, g17}}}}}}:
      +w : Va.Whole = Va.Whole{66816, Gw.Env0(), oids, 13}
      +e6 : {De.Env.type(Gw.Env0(), 6) == Some{Tt.Ty.buffer()} : Maybe<&2, Sx.Ty>} = {==}
      +hi1 = inner(1, oids, {==})
      +hi3 = inner(3, oids, {==})
      +hi4 = inner(4, oids, {==})
      +hi5 = inner(5, oids, {==})
      +r_types : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.TypeRuntimeArray{}, [5, 3]}, Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]},
        Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
        Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}}}
      +h_types : {Va.Raws.are_valid(r_types, w) == Va.Raws.are_valid(rest, w) : Bool} =
        Equal.trans(Bool, Va.Raws.are_valid(r_types, w),
          Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]}, Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
            Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}}, w),
          Va.Raws.are_valid(rest, w),
          Mo.raw.valid.step(Sx.Opc.TypeRuntimeArray{}, [5, 3], Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]}, Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
            Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}}, w, hi3),
          Equal.trans(Bool, Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypeStruct{}, [6, 5]}, Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
            Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}}, w),
            Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
              Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}, w),
            Va.Raws.are_valid(rest, w),
            Mo.raw.valid.step(Sx.Opc.TypeStruct{}, [6, 5], Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
              Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}, w, hi5),
            Equal.trans(Bool, Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypePointer{}, [7, 1, 4]}, Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
              Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}}, w),
              Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}, w),
              Va.Raws.are_valid(rest, w),
              Mo.raw.valid.step(Sx.Opc.TypePointer{}, [7, 1, 4], Con{De.Raw{Sx.Opc.TypePointer{}, [8, 12, 6]},
                Con{De.Raw{Sx.Opc.TypePointer{}, [9, 12, 3]}, Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}}}, w, hi4),
              Equal.trans(Bool, Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypePointer{}, [10, 7, 3]}, Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}}, w),
                Va.Raws.are_valid(Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}, w), Va.Raws.are_valid(rest, w),
                Mo.raw.valid.step(Sx.Opc.TypePointer{}, [10, 7, 3], Con{De.Raw{Sx.Opc.TypeFunction{}, [11, 1]}, rest}, w, hi3),
                Mo.raw.valid.step(Sx.Opc.TypeFunction{}, [11, 1], rest, w, hi1)))))
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 12), Some{Sx.Opc.Variable{}}, g12) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([28], p, 11), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([4], p, 6), Tr.Tree.get(Sx.Opc, oids, 5))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits(Nil{}, p, 2), Tr.Tree.get(Sx.Opc, oids, 6))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Nat.is_lt(0n, Va.Ty.members(t)), De.Env.type(Gw.Env0(), 6))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 33), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w))))))))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 5), Some{Sx.Opc.TypeRuntimeArray{}}, g5) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([4], p, 6), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits(Nil{}, p, 2), Tr.Tree.get(Sx.Opc, oids, 6))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Nat.is_lt(0n, Va.Ty.members(t)), De.Env.type(Gw.Env0(), 6))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 33), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w)))))))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 6), Some{Sx.Opc.TypeStruct{}}, g6) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits(Nil{}, p, 2), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Nat.is_lt(0n, Va.Ty.members(t)), De.Env.type(Gw.Env0(), 6))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 33), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w))))))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Gw.Env0(), 6), Some{Tt.Ty.buffer()}, e6) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Nat.is_lt(0n, Va.Ty.members(t)), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 33), Tr.Tree.get(Sx.Opc, oids, 14))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w)))))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 14), Some{Sx.Opc.Variable{}}, g14) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 33), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), Tr.Tree.get(Sx.Opc, oids, 15))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w))))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 15), Some{Sx.Opc.Variable{}}, g15) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([1], p, 33), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), Tr.Tree.get(Sx.Opc, oids, 16))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w))))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 16), Some{Sx.Opc.Variable{}}, g16) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([2], p, 33), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), Tr.Tree.get(Sx.Opc, oids, 17))),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), Tr.Tree.get(Sx.Opc, oids, 17))), Va.Raws.are_valid(r_types, w))))) == Va.Raws.are_valid(rest, w) : Bool}
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 17), Some{Sx.Opc.Variable{}}, g17) :
        {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([0], p, 34), _)),
         Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([3], p, 33), _)), Va.Raws.are_valid(r_types, w))) == Va.Raws.are_valid(rest, w) : Bool}
      h_types

def before.valid(+rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>, mk: Makers(oids)) -> {Va.Raws.are_valid(Before(rest), Va.Whole{66816, Gw.Env0(), oids, 13}) == Va.Raws.are_valid(rest, Va.Whole{66816, Gw.Env0(), oids, 13}) : Bool}:
  match mk:
    case Tuple{g, +m}:
      +w = {Va.Whole{66816, Gw.Env0(), oids, 13} : Va.Whole}
      +r1 = Rw.Consts.raws(Gi.Constants(), 18, Dt.Inputs.raws(277, Dt.Start.raws(88n, 86n, 86, Go.Ids(), 277, 278, rest)))
      %Equal.sym(Maybe<&2, Sx.Opc>, Tr.Tree.get(Sx.Opc, oids, 277), Some{Sx.Opc.Variable{}}, g) : {Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Opc, Bool, p => Va.Deco.fits([24], p, 11), _)), Va.Raws.are_valid(Decos(r1), w)) == Va.Raws.are_valid(rest, w) : Bool}
      Equal.trans(Bool, Va.Raws.are_valid(Decos(r1), w), Va.Raws.are_valid(r1, w), Va.Raws.are_valid(rest, w), decos.valid(r1, oids, m), {==})

def right(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +oids: Tr.Tree<Sx.Opc>, mk: Makers(oids)) -> Yes(Va.Raws.are_valid(Before(Body(a, t, b, c)), Va.Whole{66816, Gw.Env0(), oids, 13})):
  +w = {Va.Whole{66816, Gw.Env0(), oids, 13} : Va.Whole}
  +h = Tt.Code.next(a, 282)
  +rl = Rw.Loop.raws(h, t, b, c, Go.Ids(), Nil{})
  Equal.trans(Bool, Va.Raws.are_valid(Before(Body(a, t, b, c)), w), Va.Raws.are_valid(Body(a, t, b, c), w), True{}, before.valid(Body(a, t, b, c), oids, mk),
    Equal.trans(Bool, Va.Raws.are_valid(Body(a, t, b, c), w), Va.Raws.are_valid(rl, w), True{}, Gw.raws.valid.code(a, Go.Ids(), 282, 0, 0, rl, oids), Gw.raws.valid.loop(h, t, b, c, Go.Ids(), Nil{}, oids)))

def models(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> {Va.Raws.models(Before(Body(a, t, b, c)), 0n) == 1n : Nat}:
  +h = Tt.Code.next(a, 282)
  +rl = Rw.Loop.raws(h, t, b, c, Go.Ids(), Nil{})
  Equal.trans(Nat, Va.Raws.models(Before(Body(a, t, b, c)), 0n), Va.Raws.models(Body(a, t, b, c), 1n), 1n, before.models(Body(a, t, b, c)),
    Equal.trans(Nat, Va.Raws.models(Body(a, t, b, c), 1n), Va.Raws.models(rl, 1n), 1n, Mo.models.code(a, Go.Ids(), 282, 0, 0, rl, 1n), Mo.models.loop(h, t, b, c, Go.Ids(), Nil{}, 1n)))

# The first block
# ---------------

def Vs0() -> Tr.Tree<Sx.Ty>:
  Va.Globals.types(Dt.Inputs(277), Va.Consts.types(Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{})))

# the types behind its own instructions
def Vs1() -> Tr.Tree<Sx.Ty>:
  Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, Mo.VsTree.vars(88n, 189n, Vs0()), 279, Tt.Ty.word()), 280, Tt.Ty.three()), 281, Tt.Ty.word())

def base.words() -> Mo.AllTy(Vs1(), Tt.Ty.word(), 18n, 171n):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def base.vars() -> Mo.AllTy(Vs1(), Tt.Ty.to_var(), 189n, 88n):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def base() -> Gw.BaseVs(Vs1()):
  ({==}, ({==}, ({==}, ({==}, ({==}, (base.words(), base.vars()))))))

def First(body: Tt.Tail) -> Sx.Block:
  Dt.First(88n, 86n, 86, Go.Ids(), 277, 278, body)

def first.types(+code: List<&2, Sx.Ins>, +f0: Sx.Fun) ->
  {Va.Block.types(Tt.Vars.make(88n, 189, Tt.Vars.clear(86n, 189, 18, Dt.Head(86, Go.Ids(), 277, 278, code))), True{}, True{}, Vs0(), Gw.Known0(f0), 0) == Va.Block.types(code, True{}, False{}, Vs1(), Gw.Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  {==}

def first.walk(body: Tt.Tail, +blks: List<&2, Sx.Block>, +f0: Sx.Fun) ->
  {Va.Walk.go(Con{First(body), blks}, Some{Va.Walk{Nil{}, Some{278}, Vs0(), Tr.Tree.none{}, Nil{}}}, True{}, Gw.Known0(f0), 0, Tt.Ty.void()) == Gw.Walk.from_body(278, body, blks, Nil{}, Vs1(), Tr.Tree.none{}, Nil{}, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      +k = Gw.Known0(f0)
      +full = Tt.Vars.make(88n, 189, Tt.Vars.clear(86n, 189, 18, Dt.Head(86, Go.Ids(), 277, 278, code)))
      +w0 = {Va.Walk{Nil{}, Some{278}, Vs0(), Tr.Tree.none{}, Nil{}} : Va.Walk}
      Equal.trans(Maybe<&2, Va.Walk>,
        Va.Walk.go(blks, Va.Walk.end(w0, Nil{}, Va.Block.types(full, True{}, True{}, Vs0(), k, 0), 278, mg, tm, Tt.Ty.void()), False{}, k, 0, Tt.Ty.void()),
        Va.Walk.go(blks, Va.Walk.end(w0, Nil{}, Va.Block.types(code, True{}, False{}, Vs1(), k, 0), 278, mg, tm, Tt.Ty.void()), False{}, k, 0, Tt.Ty.void()),
        Va.Walk.go(blks, Va.Walk.end(Va.Walk{Nil{}, None{}, Vs1(), Tr.Tree.none{}, Nil{}}, Nil{}, Va.Block.types(code, True{}, False{}, Vs1(), k, 0), 278, mg, tm, Tt.Ty.void()), False{}, k, 0, Tt.Ty.void()),
        Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>, m => Va.Walk.go(blks, Va.Walk.end(w0, Nil{}, m, 278, mg, tm, Tt.Ty.void()), False{}, k, 0, Tt.Ty.void()),
          Va.Block.types(full, True{}, True{}, Vs0(), k, 0), Va.Block.types(code, True{}, False{}, Vs1(), k, 0), first.types(code, f0)),
        Gw.walk.end.walk_irrel(blks, Nil{}, Some{278}, Vs0(), Nil{}, Vs1(), Tr.Tree.none{}, Nil{}, Va.Block.types(code, True{}, False{}, Vs1(), k, 0), 278, mg, tm, f0))

def first.label(body: Tt.Tail) -> {Va.Block.label(First(body)) == 278 : U32}:
  match body:
    case Tt.Tail{_, _, _}:
      {==}

def first.phis(body: Tt.Tail, +rest: List<&2, Sx.Block>, +es: List<&2, Va.Edge>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>) -> {Va.Blocks.have_phis(Con{First(body), rest}, es, ends) == Va.Blocks.have_phis(rest, es, ends) : Bool}:
  match body:
    case Tt.Tail{_, _, _}:
      {==}

# The walk
# --------

def All(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> List<&2, Sx.Block>:
  Dt.Blocks(86, a, t, b, c, Go.Ids(), 277, 278)

def c282() -> {U.U(282n) == 282 : U32}:
  {==}

def c278() -> {U.U(278n) == 278 : U32}:
  {==}

def phis(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +es: List<&2, Va.Edge>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>) ->
  {Va.Blocks.have_phis(All(a, t, b, c), es, ends) == True{} : Bool}:
  +h = Tt.Code.next(a, 282)
  +nb = U32.inc(Tt.Exp.next(t, U32.add(h, 4)))
  +nc = Tt.Code.next(b, nb)
  +bc = Tt.Code.body(c, Go.Ids(), nc, Tt.Tail.leave())
  +kc = Tt.Code.blocks(c, Go.Ids(), nc, 0, 0, Tt.Tail.leave(), Nil{})
  +rc : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h)), Con{Tt.Tail.block(U32.add(h, 3), bc), kc}}
  +bb = Tt.Code.body(b, Go.Ids(), nb, Tt.Tail.goto(U32.add(h, 2)))
  +kb = Tt.Code.blocks(b, Go.Ids(), nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), rc)
  +rb : List<&2, Sx.Block> = Con{Tt.Loop.head(t, Go.Ids(), h), Con{Tt.Tail.block(U32.add(h, 1), bb), kb}}
  +ba = Tt.Code.body(a, Go.Ids(), 282, Tt.Tail.goto(h))
  +ka = Tt.Code.blocks(a, Go.Ids(), 282, 0, 0, Tt.Tail.goto(h), rb)
  Equal.trans(Bool, Va.Blocks.have_phis(Con{First(ba), ka}, es, ends), Va.Blocks.have_phis(ka, es, ends), True{},
    first.phis(ba, ka, es, ends),
    Equal.trans(Bool, Va.Blocks.have_phis(ka, es, ends), Va.Blocks.have_phis(rb, es, ends), True{},
      Mo.blocks.have_phis.code(a, Go.Ids(), 282, 0, 0, Tt.Tail.goto(h), rb, es, ends),
      Equal.trans(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(U32.add(h, 1), bb), kb}, es, ends), Va.Blocks.have_phis(kb, es, ends), True{},
        Mo.blocks.have_phis.tail(U32.add(h, 1), bb, kb, es, ends),
        Equal.trans(Bool, Va.Blocks.have_phis(kb, es, ends), Va.Blocks.have_phis(rc, es, ends), True{},
          Mo.blocks.have_phis.code(b, Go.Ids(), nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), rc, es, ends),
          Equal.trans(Bool, Va.Blocks.have_phis(Con{Tt.Tail.block(U32.add(h, 3), bc), kc}, es, ends), Va.Blocks.have_phis(kc, es, ends), True{},
            Mo.blocks.have_phis.tail(U32.add(h, 3), bc, kc, es, ends),
            Mo.blocks.have_phis.code(c, Go.Ids(), nc, 0, 0, Tt.Tail.leave(), Nil{}, es, ends))))))

def walked(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +ha: {Gw.CodeOk(a, False{}) == True{} : Bool}, +ht: {Gw.ExpOk(t) == True{} : Bool},
  +hb: {Gw.CodeOk(b, False{}) == True{} : Bool}, +hc: {Gw.CodeOk(c, False{}) == True{} : Bool},
  +fe: Yes(N.fits(32n, End(a, t, b, c)))) ->
  {Va.Fun.is_valid(Sx.Fun{13, Tt.Ty.main(), Nil{}, All(a, t, b, c)},
     Vs0(),
     Gw.Known0(Sx.Fun{13, Tt.Ty.main(), Nil{}, All(a, t, b, c)}), 0) == True{} : Bool}:
  +fb = fe
  +s_bc = Nat.add(Mo.Code.size(b), Mo.Code.size(c))
  +s_tbc = Nat.add(Mo.Exp.size(t), s_bc)
  +h = Nat.add(282n, Mo.Code.size(a))
  +nt : Nat = 4n+h
  +y = Nat.add(nt, Mo.Exp.size(t))
  +nb : Nat = 1n+y
  +nc = Nat.add(nb, Mo.Code.size(b))
  +hle_all : {Nat.is_le(Nat.add(282n, Nat.add(Mo.Code.size(a), 5n+s_tbc)), End(a, t, b, c)) == True{} : Bool} =
    K.le.refl(End(a, t, b, c))
  +eq_end : {Nat.add(nc, Mo.Code.size(c)) == Nat.add(282n, Nat.add(Mo.Code.size(a), 5n+s_tbc)) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(nb, Mo.Code.size(b)), Mo.Code.size(c)), Nat.add(h, 5n+s_tbc), Nat.add(282n, Nat.add(Mo.Code.size(a), 5n+s_tbc)),
      Equal.trans(Nat, Nat.add(Nat.add(nb, Mo.Code.size(b)), Mo.Code.size(c)), Nat.add(nb, s_bc), Nat.add(h, 5n+s_tbc),
        K.add.assoc(nb, Mo.Code.size(b), Mo.Code.size(c)),
        Equal.trans(Nat, 1n+Nat.add(Nat.add(4n+h, Mo.Exp.size(t)), s_bc), 5n+Nat.add(h, s_tbc), Nat.add(h, 5n+s_tbc),
          Equal.cong(Nat, Nat, k => 1n+k, Nat.add(Nat.add(4n+h, Mo.Exp.size(t)), s_bc), 4n+Nat.add(h, s_tbc), K.add.assoc(4n+h, Mo.Exp.size(t), s_bc)),
          Equal.sym(Nat, Nat.add(h, 5n+s_tbc), 5n+Nat.add(h, s_tbc),
            Equal.trans(Nat, Nat.add(h, 5n+s_tbc), 1n+Nat.add(h, 4n+s_tbc), 5n+Nat.add(h, s_tbc), K.add.succ(h, 4n+s_tbc),
              Equal.cong(Nat, Nat, k => 1n+k, Nat.add(h, 4n+s_tbc), 4n+Nat.add(h, s_tbc), Mo.nat.add4.l(h, s_tbc)))))),
      K.add.assoc(282n, Mo.Code.size(a), 5n+s_tbc))
  +hle_c : {Nat.is_le(Nat.add(nc, Mo.Code.size(c)), End(a, t, b, c)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(nc, Mo.Code.size(c)), Nat.add(282n, Nat.add(Mo.Code.size(a), 5n+s_tbc)), eq_end) : {Nat.is_le(_, End(a, t, b, c)) == True{} : Bool}; hle_all)
  +fc = N.fits.le(32n, Nat.add(nc, Mo.Code.size(c)), End(a, t, b, c), hle_c, fb)
  +fnc = N.fits.le(32n, nc, Nat.add(nc, Mo.Code.size(c)), K.le.add(nc, Mo.Code.size(c)), fc)
  +fnb = N.fits.le(32n, nb, nc, K.le.add(nb, Mo.Code.size(b)), fnc)
  +fy = N.fits.le(32n, y, nb, K.le.succ(y, y, K.le.refl(y)), fnb)
  +fnt = N.fits.le(32n, nt, y, K.le.add(nt, Mo.Exp.size(t)), fy)
  +fh3 = N.fits.le(32n, 3n+h, nt, K.le.succ(3n+h, 3n+h, K.le.refl(3n+h)), fnt)
  +fh2 = N.fits.le(32n, 2n+h, 3n+h, K.le.succ(2n+h, 2n+h, K.le.refl(2n+h)), fh3)
  +fh1 = N.fits.le(32n, 1n+h, 2n+h, K.le.succ(1n+h, 1n+h, K.le.refl(1n+h)), fh2)
  +fh0 = N.fits.le(32n, h, 1n+h, K.le.succ(h, h, K.le.refl(h)), fh1)
  +h121_h = K.le.trans(279n, 282n, h, {==}, K.le.add(282n, Mo.Code.size(a)))
  +h121_nt = K.le.trans(279n, h, nt, h121_h, K.le.succ(h, 3n+h, K.le.succ(h, 2n+h, K.le.succ(h, 1n+h, K.le.succ(h, h, K.le.refl(h))))))
  +h121_y = K.le.trans(279n, nt, y, h121_nt, K.le.add(nt, Mo.Exp.size(t)))
  +h121_nb = K.le.succ(279n, y, h121_y)
  +h121_nc = K.le.trans(279n, nb, nc, h121_nb, K.le.add(nb, Mo.Code.size(b)))
  +all_bs = All(a, t, b, c)
  +f0 : Sx.Fun = Sx.Fun{13, Tt.Ty.main(), Nil{}, all_bs}
  +vs0 = Vs0()
  +vs1 = Vs1()
  +bv1 = base()
  +body_c = Tt.Code.body(c, Go.Ids(), U.U(nc), Tt.Tail.leave())
  +blks_c = Tt.Code.blocks(c, Go.Ids(), U.U(nc), 0, 0, Tt.Tail.leave(), Nil{})
  +r_c : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(3n+h), body_c), blks_c}
  +r_cont : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), r_c}
  +body_b = Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U.U(2n+h)))
  +blks_b = Tt.Code.blocks(b, Go.Ids(), U.U(nb), 0, 0, Tt.Tail.goto(U.U(2n+h)), r_cont)
  +r_b : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(1n+h), body_b), blks_b}
  +r_lh : List<&2, Sx.Block> = Con{Tt.Loop.head(t, Go.Ids(), U.U(h)), r_b}
  +body_a = Tt.Code.body(a, Go.Ids(), 282, Tt.Tail.goto(U.U(h)))
  +blks_a = Tt.Code.blocks(a, Go.Ids(), 282, 0, 0, Tt.Tail.goto(U.U(h)), r_lh)
  +bs_norm : List<&2, Sx.Block> = Con{First(body_a), blks_a}
  +eh : {Tt.Code.next(a, 282) == U.U(h) : U32} = (%c282() : {Tt.Code.next(a, _) == U.U(h) : U32}; Mo.code.next.size(a, 282n))
  +enb : {U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))) == U.U(nb) : U32} =
    Equal.cong(U32, U32, z => U32.inc(z), Tt.Exp.next(t, U32.add(U.U(h), 4)), U.U(y),
      Equal.trans(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), Tt.Exp.next(t, U.U(nt)), U.U(y),
        Equal.cong(U32, U32, z => Tt.Exp.next(t, z), U32.add(U.U(h), 4), U.U(nt), Mo.u32.add4(h)), Mo.exp.next.size(t, nt)))
  +enc : {Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))) == U.U(nc) : U32} =
    Equal.trans(U32, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))), Tt.Code.next(b, U.U(nb)), U.U(nc),
      Equal.cong(U32, U32, z => Tt.Code.next(b, z), U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), U.U(nb), enb), Mo.code.next.size(b, nb))
  +eq_bs : {all_bs == bs_norm : List<&2, Sx.Block>} =
    (%Equal.sym(U32, Tt.Code.next(a, 282), U.U(h), eh) :
      {Con{First(Tt.Code.body(a, Go.Ids(), 282, Tt.Tail.goto(_))),
         Tt.Code.blocks(a, Go.Ids(), 282, 0, 0, Tt.Tail.goto(_),
           Con{Tt.Loop.head(t, Go.Ids(), _), Con{Tt.Tail.block(U32.add(_, 1), Tt.Code.body(b, Go.Ids(), U32.inc(Tt.Exp.next(t, U32.add(_, 4))), Tt.Tail.goto(U32.add(_, 2)))),
             Tt.Code.blocks(b, Go.Ids(), U32.inc(Tt.Exp.next(t, U32.add(_, 4))), 0, 0, Tt.Tail.goto(U32.add(_, 2)),
               Con{Tt.Tail.block(U32.add(_, 2), Tt.Tail.goto(_)), Con{Tt.Tail.block(U32.add(_, 3), Tt.Code.body(c, Go.Ids(), Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(_, 4)))), Tt.Tail.leave())),
                 Tt.Code.blocks(c, Go.Ids(), Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(_, 4)))), 0, 0, Tt.Tail.leave(), Nil{})}})}})} == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4)))), U.U(nc), enc) :
      {Con{First(body_a),
         Tt.Code.blocks(a, Go.Ids(), 282, 0, 0, Tt.Tail.goto(U.U(h)),
           Con{Tt.Loop.head(t, Go.Ids(), U.U(h)), Con{Tt.Tail.block(U32.add(U.U(h), 1), Tt.Code.body(b, Go.Ids(), U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), Tt.Tail.goto(U32.add(U.U(h), 2)))),
             Tt.Code.blocks(b, Go.Ids(), U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), 0, 0, Tt.Tail.goto(U32.add(U.U(h), 2)),
               Con{Tt.Tail.block(U32.add(U.U(h), 2), Tt.Tail.goto(U.U(h))), Con{Tt.Tail.block(U32.add(U.U(h), 3), Tt.Code.body(c, Go.Ids(), _, Tt.Tail.leave())),
                 Tt.Code.blocks(c, Go.Ids(), _, 0, 0, Tt.Tail.leave(), Nil{})}})}})} == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.inc(Tt.Exp.next(t, U32.add(U.U(h), 4))), U.U(nb), enb) :
      {Con{First(body_a),
         Tt.Code.blocks(a, Go.Ids(), 282, 0, 0, Tt.Tail.goto(U.U(h)),
           Con{Tt.Loop.head(t, Go.Ids(), U.U(h)), Con{Tt.Tail.block(U32.add(U.U(h), 1), Tt.Code.body(b, Go.Ids(), _, Tt.Tail.goto(U32.add(U.U(h), 2)))),
             Tt.Code.blocks(b, Go.Ids(), _, 0, 0, Tt.Tail.goto(U32.add(U.U(h), 2)),
               Con{Tt.Tail.block(U32.add(U.U(h), 2), Tt.Tail.goto(U.U(h))), Con{Tt.Tail.block(U32.add(U.U(h), 3), body_c), blks_c}})}})} == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.add(U.U(h), 3), U.U(3n+h), Mo.u32.add3(h)) :
      {Con{First(body_a),
         Tt.Code.blocks(a, Go.Ids(), 282, 0, 0, Tt.Tail.goto(U.U(h)),
           Con{Tt.Loop.head(t, Go.Ids(), U.U(h)), Con{Tt.Tail.block(U32.add(U.U(h), 1), Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U32.add(U.U(h), 2)))),
             Tt.Code.blocks(b, Go.Ids(), U.U(nb), 0, 0, Tt.Tail.goto(U32.add(U.U(h), 2)),
               Con{Tt.Tail.block(U32.add(U.U(h), 2), Tt.Tail.goto(U.U(h))), Con{Tt.Tail.block(_, body_c), blks_c}})}})} == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.add(U.U(h), 2), U.U(2n+h), Mo.u32.add2(h)) :
      {Con{First(body_a),
         Tt.Code.blocks(a, Go.Ids(), 282, 0, 0, Tt.Tail.goto(U.U(h)),
           Con{Tt.Loop.head(t, Go.Ids(), U.U(h)), Con{Tt.Tail.block(U32.add(U.U(h), 1), Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(_))),
             Tt.Code.blocks(b, Go.Ids(), U.U(nb), 0, 0, Tt.Tail.goto(_), Con{Tt.Tail.block(_, Tt.Tail.goto(U.U(h))), r_c})}})} == bs_norm : List<&2, Sx.Block>};
     %Equal.sym(U32, U32.add(U.U(h), 1), U.U(1n+h), Mo.u32.add1(h)) :
      {Con{First(body_a),
         Tt.Code.blocks(a, Go.Ids(), 282, 0, 0, Tt.Tail.goto(U.U(h)), Con{Tt.Loop.head(t, Go.Ids(), U.U(h)), Con{Tt.Tail.block(_, body_b), blks_b}})} == bs_norm : List<&2, Sx.Block>}; {==})
  +eq_w0 : {Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{278}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Gw.Known0(f0), 0, Tt.Ty.void()) ==
            Gw.Walk.from_body(278, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0) : Maybe<&2, Va.Walk>} =
    Equal.trans(Maybe<&2, Va.Walk>,
      Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{278}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Gw.Known0(f0), 0, Tt.Ty.void()),
      Va.Walk.go(bs_norm, Some{Va.Walk{Nil{}, Some{278}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Gw.Known0(f0), 0, Tt.Ty.void()),
      Gw.Walk.from_body(278, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0),
      Equal.cong(List<&2, Sx.Block>, Maybe<&2, Va.Walk>, bs => Va.Walk.go(bs, Some{Va.Walk{Nil{}, Some{278}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Gw.Known0(f0), 0, Tt.Ty.void()), all_bs, bs_norm, eq_bs),
      first.walk(body_a, blks_a, f0))
  +ra_res : Gw.WalkRes(r_lh, Nil{}, Some{U.U(h)}, f0, Gw.Walk.from_body(278, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0)) =
    (%c278() : Gw.WalkRes(r_lh, Nil{}, Some{U.U(h)}, f0, Gw.Walk.from_body(_, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0));
     %c282() : Gw.WalkRes(r_lh, Nil{}, Some{U.U(h)}, f0, Gw.Walk.from_body(U.U(278n), Tt.Code.body(a, Go.Ids(), _, Tt.Tail.goto(U.U(h))), Tt.Code.blocks(a, Go.Ids(), _, 0, 0, Tt.Tail.goto(U.U(h)), r_lh), Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0));
     Gw.walk.code(a, False{}, 282n, 0, 0n, Tt.Tail.goto(U.U(h)), r_lh, 278n, Nil{}, Some{U.U(h)}, vs1, vs1, Tr.Tree.none{}, Nil{}, f0,
       ha, {==}, fh0, ({==}, Unit{}), bv1, {==}, ({==}, (Mo.u32.ne.of.gt(h, 278n, fh0, {==}, K.le.lt(278n, h, h121_h)), {==}))))
  Gw.walk.res.bind(r_lh, Nil{}, Some{U.U(h)}, f0, Gw.Walk.from_body(278, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0),
    {Va.Fun.is_valid(f0, vs0, Gw.Known0(f0), 0) == True{} : Bool}, ra_res,
    +vs_a => +ends_a => +es_a => +bv_a => +he_a => +eq_a =>
      +vt = Mo.VsTree.exp(t, nt, vs_a)
      +h120_nt = K.le.trans(278n, 279n, nt, {==}, h121_nt)
      +h120_y = K.le.trans(278n, 279n, y, {==}, h121_y)
      +bvt = Gw.base.vs.exp(t, nt, vs_a, fy, h120_nt, bv_a)
      +vy = Tr.Tree.set(Sx.Ty, vt, U.U(y), Tt.Ty.bool())
      +bvy = Gw.base.vs.set(vt, y, Tt.Ty.bool(), fy, h120_y, bvt)
      +ends_h = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_a, U.U(h), vy)
      +es_h : List<&2, Va.Edge> = Con{Va.Edge{U.U(h), U.U(1n+h)}, Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a}}
      +he_h = Gw.edges.to.add(U.U(h), U.U(1n+h), Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a},
        Mo.u32.ne.of.gt(1n+h, 278n, fh1, {==}, K.lt.succ(278n, h, K.le.lt(278n, h, h121_h))),
        Gw.edges.to.add(U.U(h), U.U(3n+h), es_a, Mo.u32.ne.of.gt(3n+h, 278n, fh3, {==}, K.lt.succ(278n, 2n+h, K.lt.succ(278n, 1n+h, K.lt.succ(278n, h, K.le.lt(278n, h, h121_h))))), he_a))
      +op_b : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, False{}}]
      +eq_lh = Gw.walk.loop.head.step(h, t, vs_a, ends_a, es_a, body_b, blks_b, f0, ht, h121_h, fh0, fh1, fh2, fh3, fy, bv_a)
      +al_b : Mo.AllLt([U.U(3n+h), U.U(2n+h)], nb) =
        ((%Equal.sym(Nat, U32.to_nat(U.U(3n+h)), 3n+h, U321.to.from(3n+h, fh3)) : {Nat.is_lt(_, nb) == True{} : Bool};
          K.lt.le.lt(3n+h, nt, nb, Rw.nat.lt.succ(3n+h), K.le.succ(nt, y, K.le.add(nt, Mo.Exp.size(t))))),
         ((%Equal.sym(Nat, U32.to_nat(U.U(2n+h)), 2n+h, U321.to.from(2n+h, fh2)) : {Nat.is_lt(_, nb) == True{} : Bool};
           K.lt.le.lt(2n+h, nt, nb, K.lt.succ(2n+h, 3n+h, Rw.nat.lt.succ(2n+h)), K.le.succ(nt, y, K.le.add(nt, Mo.Exp.size(t))))), Unit{}))
      +tv_b : Gw.TailValid(Tt.Tail.goto(U.U(2n+h)), op_b, None{}) =
        (Mo.u32.ne.of.gt(2n+h, 278n, fh2, {==}, K.lt.succ(278n, 1n+h, K.lt.succ(278n, h, K.le.lt(278n, h, h121_h)))),
         (%Equal.sym(List<&2, U32>, Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(2n+h)]), Nil{}, Mo.numbers.without.snd(U.U(3n+h), U.U(2n+h))) :
           {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Va.Numbers.is_one_at_most(_), True{}), Some{Va.Ended{op_b, List.head(&2, U32, _)}}, None{}) == Some{Va.Ended{op_b, None{}}} : Maybe<&2, Va.Ended>}; {==}))
      +rb_res = Gw.walk.code(b, False{}, nb, 0, 0n, Tt.Tail.goto(U.U(2n+h)), r_cont, 1n+h, op_b, None{}, vy, vy, ends_h, es_h, f0,
        hb, h121_nb, fnc, ({==}, al_b), bvy, he_h, (K.lt.le.lt(1n+h, nt, nb, K.lt.succ(1n+h, 3n+h, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h))), K.le.succ(nt, y, K.le.add(nt, Mo.Exp.size(t)))), tv_b))
      Gw.walk.res.bind(r_cont, op_b, None{}, f0, Gw.Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends_h, es_h, f0),
        {Va.Fun.is_valid(f0, vs0, Gw.Known0(f0), 0) == True{} : Bool}, rb_res,
        +vs_b => +ends_b => +es_b => +bv_b => +he_b => +eq_b =>
          +ends_t = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_b, U.U(2n+h), vy)
          +es_t : List<&2, Va.Edge> = Con{Va.Edge{U.U(2n+h), U.U(h)}, es_b}
          +he_t = Gw.edges.to.add(U.U(2n+h), U.U(h), es_b, Mo.u32.ne.of.gt(h, 278n, fh0, {==}, K.le.lt(278n, h, h121_h)), he_b)
          +eq_cont = Gw.walk.loop.cont.step(h, vy, vs_b, ends_b, es_b, body_c, blks_c, f0)
          +rc_res = Gw.walk.code(c, False{}, nc, 0, 0n, Tt.Tail.leave(), Nil{}, 3n+h, Nil{}, None{}, vy, vy, ends_t, es_t, f0,
            hc, h121_nc, fc, ({==}, Unit{}), bvy, he_t, (K.lt.le.lt(3n+h, nb, nc, K.lt.le.lt(3n+h, nt, nb, Rw.nat.lt.succ(3n+h), K.le.succ(nt, y, K.le.add(nt, Mo.Exp.size(t)))), K.le.add(nb, Mo.Code.size(b))), {==}))
          Gw.walk.res.bind(Nil{}, Nil{}, None{}, f0, Gw.Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends_t, es_t, f0),
            {Va.Fun.is_valid(f0, vs0, Gw.Known0(f0), 0) == True{} : Bool}, rc_res,
            +vs_c => +ends_c => +es_c => +bv_c => +he_c => +eq_c =>
              +w_fin : Va.Walk = Va.Walk{Nil{}, None{}, vs_c, ends_c, es_c}
              +eq_walk : {Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{278}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Gw.Known0(f0), 0, Tt.Ty.void()) == Some{w_fin} : Maybe<&2, Va.Walk>} =
                Equal.trans(Maybe<&2, Va.Walk>,
                  Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{278}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Gw.Known0(f0), 0, Tt.Ty.void()),
                  Va.Walk.go(r_lh, Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Gw.Known0(f0), 0, Tt.Ty.void()), Some{w_fin},
                  Equal.trans(Maybe<&2, Va.Walk>,
                    Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{278}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Gw.Known0(f0), 0, Tt.Ty.void()),
                    Gw.Walk.from_body(278, body_a, blks_a, Nil{}, vs1, Tr.Tree.none{}, Nil{}, f0),
                    Va.Walk.go(r_lh, Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Gw.Known0(f0), 0, Tt.Ty.void()), eq_w0, eq_a),
                  Equal.trans(Maybe<&2, Va.Walk>,
                    Va.Walk.go(r_lh, Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Gw.Known0(f0), 0, Tt.Ty.void()),
                    Va.Walk.go(r_cont, Some{Va.Walk{op_b, None{}, vs_b, ends_b, es_b}}, False{}, Gw.Known0(f0), 0, Tt.Ty.void()), Some{w_fin},
                    Equal.trans(Maybe<&2, Va.Walk>,
                      Va.Walk.go(r_lh, Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Gw.Known0(f0), 0, Tt.Ty.void()),
                      Gw.Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends_h, es_h, f0),
                      Va.Walk.go(r_cont, Some{Va.Walk{op_b, None{}, vs_b, ends_b, es_b}}, False{}, Gw.Known0(f0), 0, Tt.Ty.void()), eq_lh, eq_b),
                    Equal.trans(Maybe<&2, Va.Walk>,
                      Va.Walk.go(r_cont, Some{Va.Walk{op_b, None{}, vs_b, ends_b, es_b}}, False{}, Gw.Known0(f0), 0, Tt.Ty.void()),
                      Gw.Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends_t, es_t, f0), Some{w_fin}, eq_cont, eq_c)))
              %Equal.sym(U32, Va.Block.label(First(Tt.Code.body(a, Go.Ids(), 282, Tt.Tail.goto(Tt.Code.next(a, 282))))), 278,
                first.label(Tt.Code.body(a, Go.Ids(), 282, Tt.Tail.goto(Tt.Code.next(a, 282))))) :
                {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, _, all_bs),
                   Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{_}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Gw.Known0(f0), 0, Tt.Ty.void()))) == True{} : Bool}
              %Equal.sym(Maybe<&2, Va.Walk>, Va.Walk.go(all_bs, Some{Va.Walk{Nil{}, Some{278}, vs0, Tr.Tree.none{}, Nil{}}}, True{}, Gw.Known0(f0), 0, Tt.Ty.void()), Some{w_fin}, eq_walk) :
                {Va.Maybe.holds(Maybe.map(&2, Va.Walk, Bool, w => Va.Walk.is_whole(w, 278, all_bs), _)) == True{} : Bool}
              %Equal.sym(List<&2, U32>, Va.Edges.to(es_c, 278), Nil{}, he_c) :
                {Bool.and(List.is_empty(&2, U32, _), Va.Blocks.have_phis(all_bs, es_c, ends_c)) == True{} : Bool}
              phis(a, t, b, c, es_c, ends_c))))

# The module
# ----------

def Fun(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> Sx.Fun:
  Sx.Fun{13, Tt.Ty.main(), Nil{}, All(a, t, b, c)}

def funs(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +oids: Tr.Tree<Sx.Opc>, +ha: Yes(Gw.CodeOk(a, False{})), +ht: Yes(Gw.ExpOk(t)), +hb: Yes(Gw.CodeOk(b, False{})), +hc: Yes(Gw.CodeOk(c, False{})), +fe: Yes(N.fits(32n, End(a, t, b, c)))) ->
  Yes(Va.Whole.has_funs(Va.Whole{66816, Gw.Env0(), oids, 13}, 13, [Fun(a, t, b, c)])):
  +f0 = Fun(a, t, b, c)
  %Equal.sym(Bool, Va.Fun.is_valid(f0, Vs0(), Gw.Known0(f0), 0), True{}, walked(a, t, b, c, ha, ht, hb, hc, fe)) :
    Yes(Bool.or(Bool.and(_, True{}), Va.Funs.are_valid([f0], Vs0(), Va.Known{Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{}), Va.Funs.callees([f0], 0, Tr.Tree.none{}), 13, False{}}, 0)))
  {==}

def types(+oids: Tr.Tree<Sx.Opc>) -> Yes(Va.Whole.has_types(Va.Whole{66816, Gw.Env0(), oids, 13}, [1, 5345], Va.Env.types_list(Gw.Env0()))):
  {==}

def globals(+oids: Tr.Tree<Sx.Opc>) -> Yes(Va.Whole.has_globals(Va.Whole{66816, Gw.Env0(), oids, 13}, Dt.Inputs(277))):
  {==}

def modes(+oids: Tr.Tree<Sx.Opc>) -> Yes(Va.Whole.has_modes(Va.Whole{66816, Gw.Env0(), oids, 13}, 13, [1, 5345], Sx.Three{1, 1, 1})):
  {==}

def six(+rs: List<&2, De.Raw>, +w: Va.Whole, +f0: Sx.Fun, h1: Yes(Va.Raws.are_valid(rs, w)), h2: {Va.Raws.models(rs, 0n) == 1n : Nat}, h3: Yes(Va.Whole.has_types(w, Va.Raws.capabilities(rs), Va.Env.types_list(Va.Whole.env(w)))),
  h4: Yes(Va.Whole.has_globals(w, Dt.Inputs(277))), h5: Yes(Va.Whole.has_modes(w, 13, Va.Raws.capabilities(rs), Sx.Three{1, 1, 1})), h6: Yes(Va.Whole.has_funs(w, 13, [f0]))) ->
  Yes(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Va.Raws.are_valid(rs, w), Nat.is_eq(Va.Raws.models(rs, 0n), 1n)), Va.Whole.has_types(w, Va.Raws.capabilities(rs), Va.Env.types_list(Va.Whole.env(w)))), Va.Whole.has_globals(w, Dt.Inputs(277))),
    Va.Whole.has_modes(w, 13, Va.Raws.capabilities(rs), Sx.Three{1, 1, 1})), Va.Whole.has_funs(w, 13, [f0]))):
  +a = Va.Raws.are_valid(rs, w)
  +b = Nat.is_eq(Va.Raws.models(rs, 0n), 1n)
  +c = Va.Whole.has_types(w, Va.Raws.capabilities(rs), Va.Env.types_list(Va.Whole.env(w)))
  +d = Va.Whole.has_globals(w, Dt.Inputs(277))
  +e = Va.Whole.has_modes(w, 13, Va.Raws.capabilities(rs), Sx.Three{1, 1, 1})
  K.and.i(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), Va.Whole.has_funs(w, 13, [f0]), K.and.i(Bool.and(Bool.and(Bool.and(a, b), c), d), e, K.and.i(Bool.and(Bool.and(a, b), c), d, K.and.i(Bool.and(a, b), c,
    K.and.i(a, b, h1, (%Equal.sym(Nat, Va.Raws.models(rs, 0n), 1n, h2) : Yes(Nat.is_eq(_, 1n)); {==})), h3), h4), h5), h6)

def Env.head(rest: List<&2, De.Raw>) -> De.Head:
  De.Head{Gw.Env0(), Nil{}, rest}

def before.head(+rest: List<&2, De.Raw>) -> {De.Head.go(Before(rest), Some{De.Env.new()}, Nil{}) == Some{Env.head(Dt.Start.raws(88n, 86n, 86, Go.Ids(), 277, 278, rest))} : Maybe<&2, De.Head>}:
  {==}

# LEMMA: the checks of the host hold for the code a, t, b, c, when each part of it is right
def checked(+words: Nat, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +sa: Yes(Tf.StructOk(a, False{})), +sb: Yes(Tf.StructOk(b, False{})), +sc: Yes(Tf.StructOk(c, False{})),
  +ha: Yes(Gw.CodeOk(a, False{})), +ht: Yes(Gw.ExpOk(t)), +hb: Yes(Gw.CodeOk(b, False{})), +hc: Yes(Gw.CodeOk(c, False{})), +fe: Yes(N.fits(32n, End(a, t, b, c))), +eb: {U.U(End(a, t, b, c)) == 21351 : U32}) ->
  Yes(Va.Module.check(Before(Body(a, t, b, c)), 66816, 21351, Dt.Module(words, 86, a, t, b, c, Gi.Constants(), 277))):
  +oids = Ids(a, t, b, c)
  +rs = Before(Body(a, t, b, c))
  +w = {Va.Whole{66816, Gw.Env0(), oids, 13} : Va.Whole}
  Mo.module.check.step(rs, 66816, 21351, Dt.Module(words, 86, a, t, b, c, Gi.Constants(), 277), Env.head(Dt.Start.raws(88n, 86n, 86, Go.Ids(), 277, 278, Body(a, t, b, c))), Va.Order{9, oids},
    before.head(Body(a, t, b, c)), ordered(a, t, b, c, sa, sb, sc, fe, eb),
    six(rs, w, Fun(a, t, b, c), right(a, t, b, c, oids, makers(a, t, b, c, sa, sb, sc, fe)), models(a, t, b, c), types(oids), globals(oids), modes(oids), funs(a, t, b, c, oids, ha, ht, hb, hc, fe)))
