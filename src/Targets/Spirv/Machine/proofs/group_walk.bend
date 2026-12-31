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
import ./module.bend as Mo
import ./group_ids.bend as Gi
import ./group_ok.bend as Go
import ./dispatch_tree.bend as Dt
import ./group_tree.bend as Gt

# The walk of the host over the code of the lane machine
# ======================================================
#
# These defs are those of ./module.bend that name the numbers of the machine for one lane, with the numbers of the lane machine (./group_ids.bend) in their place: 171
# constants from 18 on, 88 variables from 189 on, and the code after the label 278. All that does not name them comes from there.

def Env0() -> De.Env:
  Rw.Env.with_globals(Rw.Env.with_consts(Dt.Front(277), Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{})), Dt.Inputs(277))

def ks.len74() -> {K.len(U32, Gi.Constants()) == 171n : Nat}:
  {==}

def env0.vulkan() -> {De.Env.vulkan(Env0()) == True{} : Bool}:
  Equal.trans(Bool, De.Env.vulkan(Env0()), De.Env.vulkan(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{}))), True{},
    Mo.env.with_globals.vulkan(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{})), Tt.Globals()),
    Equal.trans(Bool, De.Env.vulkan(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{}))), De.Env.vulkan(Rw.head.env0()), True{},
      Mo.env.with_consts.vulkan(Rw.head.env0(), Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{})), Mo.env0.vulkan.head()))

def raws.valid.load32(+r: U32, +p: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Load{}, [3, r, p, 32]}, rest}, Va.Whole{66816, Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Env0(), oids, 13}) : Bool}:
  %Equal.sym(Bool, De.Env.vulkan(Env0()), True{}, env0.vulkan()) :
    {Bool.and(_, Va.Raws.are_valid(rest, Va.Whole{66816, Env0(), oids, 13})) == Va.Raws.are_valid(rest, Va.Whole{66816, Env0(), oids, 13}) : Bool}
  {==}

def raws.valid.store32(+p: U32, +x: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Con{De.Raw{Sx.Opc.Store{}, [p, x, 32]}, rest}, Va.Whole{66816, Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Env0(), oids, 13}) : Bool}:
  %Equal.sym(Bool, De.Env.vulkan(Env0()), True{}, env0.vulkan()) :
    {Bool.and(_, Va.Raws.are_valid(rest, Va.Whole{66816, Env0(), oids, 13})) == Va.Raws.are_valid(rest, Va.Whole{66816, Env0(), oids, 13}) : Bool}
  {==}

def raws.valid.exp(e: Sh.Exp, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Rw.Exp.raws(e, ids, n, rest), Va.Whole{66816, Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Env0(), oids, 13}) : Bool}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b, +i}:
      +w : Va.Whole = Va.Whole{66816, Env0(), oids, 13}
      +j = Tt.Exp.next(i, n)
      +rl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}
      +rp : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, n), ids, j), rl}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(i, ids, n, rp), w), Va.Raws.are_valid(rp, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(i, ids, n, rp, oids), raws.valid.load32(U32.inc(j), j, rest, oids))
    case Sh.Exp.op{+o, +x, +y}:
      +w : Va.Whole = Va.Whole{66816, Env0(), oids, 13}
      +j = Tt.Exp.next(x, n)
      +rb = Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest)
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(x, ids, n, Rw.Exp.raws(y, ids, j, rb)), w), Va.Raws.are_valid(Rw.Exp.raws(y, ids, j, rb), w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(x, ids, n, Rw.Exp.raws(y, ids, j, rb), oids),
        Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(y, ids, j, rb), w), Va.Raws.are_valid(rb, w), Va.Raws.are_valid(rest, w),
          raws.valid.exp(y, ids, j, rb, oids), Mo.raws.valid.bin(o, Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, Tt.Exp.next(y, j), rest, w)))
    case Sh.Exp.ones{+x}:
      raws.valid.exp(x, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, Tt.Exp.next(x, n), Tt.Exp.id(x, ids, n)]}, rest}, oids)
    case Sh.Exp.pick{+c, +x, +y}:
      +w : Va.Whole = Va.Whole{66816, Env0(), oids, 13}
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +rsel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, Tt.Exp.next(y, j), t, Tt.Exp.id(x, ids, U32.inc(t)), Tt.Exp.id(y, ids, j)]}, rest}
      +ry = Rw.Exp.raws(y, ids, j, rsel)
      +rx = Rw.Exp.raws(x, ids, U32.inc(t), ry)
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(c, ids, n), ids, t), rx}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(c, ids, n, rt), w), Va.Raws.are_valid(rt, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(c, ids, n, rt, oids),
        Equal.trans(Bool, Va.Raws.are_valid(rx, w), Va.Raws.are_valid(ry, w), Va.Raws.are_valid(rest, w),
          raws.valid.exp(x, ids, U32.inc(t), ry, oids), raws.valid.exp(y, ids, j, rsel, oids)))
    case Sh.Exp.lane{}:
      {==}

def raws.valid.code(c: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Rw.Code.raws(c, ids, n, m, j, rest), Va.Whole{66816, Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Env0(), oids, 13}) : Bool}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      +w : Va.Whole = Va.Whole{66816, Env0(), oids, 13}
      +rd = Rw.Code.raws(d, ids, Tt.Exp.next(e, n), m, j, rest)
      +rs : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n)]}, rd}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(e, ids, n, rs), w), Va.Raws.are_valid(rs, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(e, ids, n, rs, oids), raws.valid.code(d, ids, Tt.Exp.next(e, n), m, j, rest, oids))
    case Sh.Code.put{+b, +i, +e, +d}:
      +w : Va.Whole = Va.Whole{66816, Env0(), oids, 13}
      +ni = Tt.Exp.next(i, n)
      +p = Tt.Exp.next(e, ni)
      +rd = Rw.Code.raws(d, ids, U32.inc(p), m, j, rest)
      +rst : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [p, Tt.Exp.id(e, ids, ni), 32]}, rd}
      +rp : List<&2, De.Raw> = Con{Rw.Place.raw(b, Tt.Exp.id(i, ids, n), ids, p), rst}
      +re = Rw.Exp.raws(e, ids, ni, rp)
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(i, ids, n, re), w), Va.Raws.are_valid(re, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(i, ids, n, re, oids),
        Equal.trans(Bool, Va.Raws.are_valid(re, w), Va.Raws.are_valid(rp, w), Va.Raws.are_valid(rest, w),
          raws.valid.exp(e, ids, ni, rp, oids),
          Equal.trans(Bool, Va.Raws.are_valid(rst, w), Va.Raws.are_valid(rd, w), Va.Raws.are_valid(rest, w),
            raws.valid.store32(p, Tt.Exp.id(e, ids, ni), rd, oids), raws.valid.code(d, ids, U32.inc(p), m, j, rest, oids))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +w : Va.Whole = Va.Whole{66816, Env0(), oids, 13}
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +rd = Rw.Code.raws(d, ids, nd, m, j, rest)
      +rbl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [l]}, rd}}
      +rb = Rw.Code.raws(b, ids, nb, m, j, rbl)
      +rab : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [l]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 2)]}, rb}}
      +ra = Rw.Code.raws(a, ids, na, m, j, rab)
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(e, ids, n), ids, U32.add(l, 3)), Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]},
        Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, ra}}}}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(e, ids, n, rt), w), Va.Raws.are_valid(rt, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(e, ids, n, rt, oids),
        Equal.trans(Bool, Va.Raws.are_valid(ra, w), Va.Raws.are_valid(rab, w), Va.Raws.are_valid(rest, w),
          raws.valid.code(a, ids, na, m, j, rab, oids),
          Equal.trans(Bool, Va.Raws.are_valid(rb, w), Va.Raws.are_valid(rbl, w), Va.Raws.are_valid(rest, w),
            raws.valid.code(b, ids, nb, m, j, rbl, oids), raws.valid.code(d, ids, nd, m, j, rest, oids))))
    case Sh.Code.switch{+e, +cs, +d}:
      +w : Va.Whole = Va.Whole{66816, Env0(), oids, 13}
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +rd = Rw.Code.raws(d, ids, nd, m, j, rest)
      +rl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [l]}, rd}
      +rcs = Rw.Code.raws(cs, ids, na, l, l, rl)
      +rsm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, Con{De.Raw{Sx.Opc.Switch{}, Con{Tt.Exp.id(e, ids, n), Con{l, Sh.Cases.words(cs, 0, l)}}}, rcs}}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(e, ids, n, rsm), w), Va.Raws.are_valid(rsm, w), Va.Raws.are_valid(rest, w),
        raws.valid.exp(e, ids, n, rsm, oids),
        Equal.trans(Bool, Va.Raws.are_valid(rcs, w), Va.Raws.are_valid(rl, w), Va.Raws.are_valid(rest, w),
          raws.valid.code(cs, ids, na, l, l, rl, oids), raws.valid.code(d, ids, nd, m, j, rest, oids)))
    case Sh.Code.case{+a, +cs}:
      +w : Va.Whole = Va.Whole{66816, Env0(), oids, 13}
      +rcs = Rw.Code.raws(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), rest)
      +rbr : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [m]}, rcs}
      Equal.trans(Bool, Va.Raws.are_valid(Rw.Code.raws(a, ids, n, m, j, rbr), w), Va.Raws.are_valid(rbr, w), Va.Raws.are_valid(rest, w),
        raws.valid.code(a, ids, n, m, j, rbr, oids), raws.valid.code(cs, ids, Tt.Code.next(a, n), m, U32.inc(j), rest, oids))

def raws.valid.loop(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +rest: List<&2, De.Raw>, +oids: Tr.Tree<Sx.Opc>) ->
  {Va.Raws.are_valid(Rw.Loop.raws(h, t, b, c, ids, rest), Va.Whole{66816, Env0(), oids, 13}) ==
   Va.Raws.are_valid(rest, Va.Whole{66816, Env0(), oids, 13}) : Bool}:
  +w : Va.Whole = Va.Whole{66816, Env0(), oids, 13}
  +nt = U32.add(h, 4)
  +y = Tt.Exp.next(t, nt)
  +nb = U32.inc(y)
  +nc = Tt.Code.next(b, nb)
  +r_end : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Return{}, Nil{}}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}}
  +rc = Rw.Code.raws(c, ids, nc, 0, 0, r_end)
  +rb2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Branch{}, [h]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 3)]}, rc}}}}
  +rb = Rw.Code.raws(b, ids, nb, 0, 0, rb2)
  +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(t, ids, nt), ids, y), Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]},
    Con{De.Raw{Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)]}, Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, rb}}}}
  Equal.trans(Bool, Va.Raws.are_valid(Rw.Exp.raws(t, ids, nt, rt), w), Va.Raws.are_valid(rt, w), Va.Raws.are_valid(rest, w),
    raws.valid.exp(t, ids, nt, rt, oids),
    Equal.trans(Bool, Va.Raws.are_valid(rb, w), Va.Raws.are_valid(rb2, w), Va.Raws.are_valid(rest, w),
      raws.valid.code(b, ids, nb, 0, 0, rb2, oids), raws.valid.code(c, ids, nc, 0, 0, r_end, oids)))

def ExpOk(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{x}:
      Va.Numbers.has(Gi.Constants(), x)
    case Sh.Exp.var{i}:
      U32.is_lt(i, 88)
    case Sh.Exp.at{b, i}:
      U32.is_lt(b, 4) && ExpOk(i)
    case Sh.Exp.op{_, x, y}:
      ExpOk(x) && ExpOk(y)
    case Sh.Exp.ones{x}:
      ExpOk(x)
    case Sh.Exp.pick{c, x, y}:
      Bool.and(ExpOk(c), Bool.and(ExpOk(x), ExpOk(y)))
    case Sh.Exp.lane{}:
      True{}

def CodeOk(c: Sh.Code, is_case: Bool) -> Bool:
  match c is_case:
    case Sh.Code.end{} _:
      True{}
    case Sh.Code.set{i, e, d} False{}:
      Bool.and(U32.is_lt(i, 88), Bool.and(ExpOk(e), CodeOk(d, False{})))
    case Sh.Code.put{b, i, e, d} False{}:
      Bool.and(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{}))))
    case Sh.Code.if{t, a, b, d} False{}:
      Bool.and(ExpOk(t), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{}))))
    case Sh.Code.switch{e, +cs, d} False{}:
      Bool.and(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Mo.Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{}))))
    case Sh.Code.case{a, cs} True{}:
      Bool.and(CodeOk(a, False{}), CodeOk(cs, True{}))
    case _ _:
      False{}

def Known0(+f0: Sx.Fun) -> Va.Known:
  Va.Known{Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{}), Va.Funs.callees([f0], 0, Tr.Tree.none{}), 13, True{}}

def KS.tail() -> List<&2, U32>:
  Mo.list.tail(Gi.Constants())

def ks.tail.len() -> {K.len(U32, KS.tail()) == 170n : Nat}:
  {==}

def known0.num18(+f0: Sx.Fun) -> {Va.Known.number(Known0(f0), 18) == Some{0} : Maybe<&2, U32>}:
  +acc1 = Tr.Tree.set(Sx.Const, Tr.Tree.none{}, 18, Sx.Const{Tt.Ty.word(), Sx.Val.w32{Sd.Word.from_nat(32n, 0n)}})
  +fc : {N.fits(32n, Nat.add(19n, K.len(U32, KS.tail()))) == True{} : Bool} =
    (%Equal.sym(Nat, K.len(U32, KS.tail()), 170n, ks.tail.len()) : {N.fits(32n, Nat.add(19n, _)) == True{} : Bool}; {==})
  +hg : {Tr.Tree.get(Sx.Const, Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{}), 18) == Some{Sx.Const{Tt.Ty.word(), Sx.Val.w32{Sd.Word.from_nat(32n, 0n)}}} : Maybe<&2, Sx.Const>} =
    Equal.trans(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, Tt.Consts.of(KS.tail(), 19, acc1), 18), Tr.Tree.get(Sx.Const, acc1, 18),
      Some{Sx.Const{Tt.Ty.word(), Sx.Val.w32{Sd.Word.from_nat(32n, 0n)}}},
      Mo.consts.of.below(KS.tail(), 19n, acc1, 18n, fc, {==}, {==}), {==})
  %Equal.sym(Maybe<&2, Sx.Const>, Tr.Tree.get(Sx.Const, Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{}), 18),
     Some{Sx.Const{Tt.Ty.word(), Sx.Val.w32{Sd.Word.from_nat(32n, 0n)}}}, hg) :
    {Maybe.bind(&2, Sx.Const, U32, _, c => De.Const.number(c)) == Some{0} : Maybe<&2, U32>}
  {==}

def BaseVs(vs: Tr.Tree<Sx.Ty>) -> Data:
  K.P2({Tr.Tree.get(Sx.Ty, vs, 12) == Some{Mo.Ty.to_three()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 14) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 15) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 16) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2({Tr.Tree.get(Sx.Ty, vs, 17) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  K.P2(Mo.AllTy(vs, Tt.Ty.word(), 18n, 171n),
       Mo.AllTy(vs, Tt.Ty.to_var(), 189n, 88n)))))))

def base.vs.init() ->
  BaseVs(Mo.VsTree.vars(88n, 189n, Va.Globals.types(Tt.Globals(), Va.Consts.types(Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{}))))):
  +vc = Va.Consts.types(Tt.Consts.of(Gi.Constants(), 18, Tr.Tree.none{}))
  +vg1 = Tr.Tree.set(Sx.Ty, vc, 17, Mo.Ty.to_buf())
  +vg2 = Tr.Tree.set(Sx.Ty, vg1, 16, Mo.Ty.to_buf())
  +vg3 = Tr.Tree.set(Sx.Ty, vg2, 15, Mo.Ty.to_buf())
  +vg4 = Tr.Tree.set(Sx.Ty, vg3, 14, Mo.Ty.to_buf())
  +vg = Tr.Tree.set(Sx.Ty, vg4, 12, Mo.Ty.to_three())
  +vv = Mo.VsTree.vars(88n, 189n, vg)
  +fc74 : {N.fits(32n, Nat.add(18n, K.len(U32, Gi.Constants()))) == True{} : Bool} = (%Equal.sym(Nat, K.len(U32, Gi.Constants()), 171n, ks.len74()) : {N.fits(32n, Nat.add(18n, _)) == True{} : Bool}; {==})
  +ak0 : Mo.AllTy(vc, Tt.Ty.word(), 18n, 171n) = (%ks.len74() : Mo.AllTy(vc, Tt.Ty.word(), 18n, _); Mo.all.ty.consts.of(Gi.Constants(), 18n, Tr.Tree.none{}, fc74))
  +ak_g = Mo.all.ty.set.lt(171n, vg4, Tt.Ty.word(), 18n, 12n, Mo.Ty.to_three(), {==}, {==}, {==},
    Mo.all.ty.set.lt(171n, vg3, Tt.Ty.word(), 18n, 14n, Mo.Ty.to_buf(), {==}, {==}, {==},
      Mo.all.ty.set.lt(171n, vg2, Tt.Ty.word(), 18n, 15n, Mo.Ty.to_buf(), {==}, {==}, {==},
        Mo.all.ty.set.lt(171n, vg1, Tt.Ty.word(), 18n, 16n, Mo.Ty.to_buf(), {==}, {==}, {==},
          Mo.all.ty.set.lt(171n, vc, Tt.Ty.word(), 18n, 17n, Mo.Ty.to_buf(), {==}, {==}, {==}, ak0)))))
  +g12 : {Tr.Tree.get(Sx.Ty, vg, 12) == Some{Mo.Ty.to_three()} : Maybe<&2, Sx.Ty>} = T.set(Sx.Ty, 12, Mo.Ty.to_three(), vg4)
  +g14 : {Tr.Tree.get(Sx.Ty, vg, 14) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>} =
    Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg, 14), Tr.Tree.get(Sx.Ty, vg4, 14), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 14, 12, Mo.Ty.to_three(), vg4, {==}), T.set(Sx.Ty, 14, Mo.Ty.to_buf(), vg3))
  +g15 : {Tr.Tree.get(Sx.Ty, vg, 15) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>} =
    Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg, 15), Tr.Tree.get(Sx.Ty, vg4, 15), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 15, 12, Mo.Ty.to_three(), vg4, {==}),
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg4, 15), Tr.Tree.get(Sx.Ty, vg3, 15), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 15, 14, Mo.Ty.to_buf(), vg3, {==}), T.set(Sx.Ty, 15, Mo.Ty.to_buf(), vg2)))
  +g16 : {Tr.Tree.get(Sx.Ty, vg, 16) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>} =
    Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg, 16), Tr.Tree.get(Sx.Ty, vg4, 16), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 16, 12, Mo.Ty.to_three(), vg4, {==}),
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg4, 16), Tr.Tree.get(Sx.Ty, vg3, 16), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 16, 14, Mo.Ty.to_buf(), vg3, {==}),
        Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg3, 16), Tr.Tree.get(Sx.Ty, vg2, 16), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 16, 15, Mo.Ty.to_buf(), vg2, {==}), T.set(Sx.Ty, 16, Mo.Ty.to_buf(), vg1))))
  +g17 : {Tr.Tree.get(Sx.Ty, vg, 17) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>} =
    Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg, 17), Tr.Tree.get(Sx.Ty, vg4, 17), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 17, 12, Mo.Ty.to_three(), vg4, {==}),
      Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg4, 17), Tr.Tree.get(Sx.Ty, vg3, 17), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 17, 14, Mo.Ty.to_buf(), vg3, {==}),
        Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg3, 17), Tr.Tree.get(Sx.Ty, vg2, 17), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 17, 15, Mo.Ty.to_buf(), vg2, {==}),
          Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vg2, 17), Tr.Tree.get(Sx.Ty, vg1, 17), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 17, 16, Mo.Ty.to_buf(), vg1, {==}), T.set(Sx.Ty, 17, Mo.Ty.to_buf(), vc)))))
  (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vv, 12), Tr.Tree.get(Sx.Ty, vg, 12), Some{Mo.Ty.to_three()}, Mo.vs.vars.below(88n, 189n, vg, 12n, {==}, {==}, {==}), g12),
  (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vv, 14), Tr.Tree.get(Sx.Ty, vg, 14), Some{Mo.Ty.to_buf()}, Mo.vs.vars.below(88n, 189n, vg, 14n, {==}, {==}, {==}), g14),
  (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vv, 15), Tr.Tree.get(Sx.Ty, vg, 15), Some{Mo.Ty.to_buf()}, Mo.vs.vars.below(88n, 189n, vg, 15n, {==}, {==}, {==}), g15),
  (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vv, 16), Tr.Tree.get(Sx.Ty, vg, 16), Some{Mo.Ty.to_buf()}, Mo.vs.vars.below(88n, 189n, vg, 16n, {==}, {==}, {==}), g16),
  (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vv, 17), Tr.Tree.get(Sx.Ty, vg, 17), Some{Mo.Ty.to_buf()}, Mo.vs.vars.below(88n, 189n, vg, 17n, {==}, {==}, {==}), g17),
  (Mo.all.ty.after.vars(171n, 88n, 189n, vg, Tt.Ty.word(), 18n, {==}, {==}, {==}, ak_g),
   Mo.all.ty.vars.init(88n, 189n, vg, {==})))))))

def base.vs.set(+vs: Tr.Tree<Sx.Ty>, +key: Nat, +val: Sx.Ty, +fkey: {N.fits(32n, key) == True{} : Bool},
  +h120: {Nat.is_le(278n, key) == True{} : Bool}, bv: BaseVs(vs)) -> BaseVs(Tr.Tree.set(Sx.Ty, vs, U.U(key), val)):
  match bv:
    case Tuple{g12, Tuple{g14, Tuple{g15, Tuple{g16, Tuple{g17, Tuple{ak, av}}}}}}:
      +vs1 = Tr.Tree.set(Sx.Ty, vs, U.U(key), val)
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs1, 12), Tr.Tree.get(Sx.Ty, vs, 12), Some{Mo.Ty.to_three()}, T.other(Sx.Ty, 12, U.U(key), val, vs, Mo.u32.ne.of.lt(12n, key, {==}, fkey, K.lt.le.lt(12n, 278n, key, {==}, h120))), g12),
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs1, 14), Tr.Tree.get(Sx.Ty, vs, 14), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 14, U.U(key), val, vs, Mo.u32.ne.of.lt(14n, key, {==}, fkey, K.lt.le.lt(14n, 278n, key, {==}, h120))), g14),
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs1, 15), Tr.Tree.get(Sx.Ty, vs, 15), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 15, U.U(key), val, vs, Mo.u32.ne.of.lt(15n, key, {==}, fkey, K.lt.le.lt(15n, 278n, key, {==}, h120))), g15),
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs1, 16), Tr.Tree.get(Sx.Ty, vs, 16), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 16, U.U(key), val, vs, Mo.u32.ne.of.lt(16n, key, {==}, fkey, K.lt.le.lt(16n, 278n, key, {==}, h120))), g16),
      (Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs1, 17), Tr.Tree.get(Sx.Ty, vs, 17), Some{Mo.Ty.to_buf()}, T.other(Sx.Ty, 17, U.U(key), val, vs, Mo.u32.ne.of.lt(17n, key, {==}, fkey, K.lt.le.lt(17n, 278n, key, {==}, h120))), g17),
      (Mo.all.ty.set.gt(171n, vs, Tt.Ty.word(), 18n, key, val, {==}, fkey, K.le.trans(189n, 278n, key, {==}, h120), ak),
       Mo.all.ty.set.gt(88n, vs, Tt.Ty.to_var(), 189n, key, val, {==}, fkey, K.le.trans(277n, 278n, key, {==}, h120), av)))))))

def base.vs.lane(+vs: Tr.Tree<Sx.Ty>, bv: BaseVs(vs)) -> {Tr.Tree.get(Sx.Ty, vs, 12) == Some{Mo.Ty.to_three()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{g12, _}:
      g12

def base.vs.buf.nat(k: Nat, +vs: Tr.Tree<Sx.Ty>, h: {Nat.is_lt(k, 4n) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, U.U(Nat.add(14n, k))) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>}:
  match k h bv:
    case 0n _ Tuple{_, Tuple{g14, _}}:
      g14
    case 1n _ Tuple{_, Tuple{_, Tuple{g15, _}}}:
      g15
    case 2n _ Tuple{_, Tuple{_, Tuple{_, Tuple{g16, _}}}}:
      g16
    case 3n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{g17, _}}}}}:
      g17
    case 4n++p hf _:
      K.ff({Tr.Tree.get(Sx.Ty, vs, U.U(Nat.add(14n, 4n+p))) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>},
        Equal.trans(Bool, False{}, Nat.is_lt(4n+p, 4n), True{},
          Equal.sym(Bool, Nat.is_lt(4n+p, 4n), False{}, U321.lt.no(4n+p, 4n, Mo.nat.le.zero(p))), hf))

def base.vs.buf(+vs: Tr.Tree<Sx.Ty>, +b: U32, +hb: {U32.is_lt(b, 4) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, U32.add(14, b)) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>}:
  +e : {U32.add(14, b) == U.U(Nat.add(14n, U32.to_nat(b))) : U32} =
    Equal.trans(U32, U32.add(14, b), U32.add(U.U(14n), U.U(U32.to_nat(b))), U.U(Nat.add(14n, U32.to_nat(b))),
      Equal.cong(U32, U32, z => U32.add(14, z), b, U.U(U32.to_nat(b)), Equal.sym(U32, U.U(U32.to_nat(b)), b, U321.back(b))),
      U.add(14n, U32.to_nat(b)))
  %Equal.sym(U32, U32.add(14, b), U.U(Nat.add(14n, U32.to_nat(b))), e) : {Tr.Tree.get(Sx.Ty, vs, _) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>}
  base.vs.buf.nat(U32.to_nat(b), vs, Mo.u32.lt.to_nat(b, 4n, {==}, hb), bv)

def base.vs.var(+vs: Tr.Tree<Sx.Ty>, +i: U32, +hi: {U32.is_lt(i, 88) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, Sh.Ids.var(Go.Ids(), i)) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, av}}}}}}:
      +k = Nat.add(189n, U32.to_nat(i))
      +e : {U32.add(189, i) == U.U(k) : U32} =
        Equal.trans(U32, U32.add(189, i), U32.add(U.U(189n), U.U(U32.to_nat(i))), U.U(k),
          Equal.cong(U32, U32, z => U32.add(189, z), i, U.U(U32.to_nat(i)), Equal.sym(U32, U.U(U32.to_nat(i)), i, U321.back(i))),
          U.add(189n, U32.to_nat(i)))
      %Equal.sym(U32, U32.add(189, i), U.U(k), e) : {Tr.Tree.get(Sx.Ty, vs, _) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}
      Mo.all.ty.get(88n, vs, Tt.Ty.to_var(), 189n, k, K.le.add(189n, U32.to_nat(i)), Mo.nat.lt.mono.r(189n, U32.to_nat(i), 88n, Mo.u32.lt.to_nat(i, 88n, {==}, hi)), av)

def base.vs.const(+vs: Tr.Tree<Sx.Ty>, +x: U32, +hhas: {Va.Numbers.has(Gi.Constants(), x) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, vs, Sh.Ids.const(Go.Ids(), x)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ak, _}}}}}}:
      +k = Mo.ConstPos(Gi.Constants(), x, 18n)
      +hge = Mo.ks.pos.ge(Gi.Constants(), x, 18n)
      +hlt : {Nat.is_lt(k, 189n) == True{} : Bool} =
        (%ks.len74() : {Nat.is_lt(k, Nat.add(18n, _)) == True{} : Bool}; Mo.ks.pos.lt(Gi.Constants(), x, 18n, hhas))
      %Equal.sym(U32, Sh.Ks.id(Gi.Constants(), x, 18), U.U(k), Mo.ks.id.pos(Gi.Constants(), x, 18n)) : {Tr.Tree.get(Sx.Ty, vs, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      Mo.all.ty.get(171n, vs, Tt.Ty.word(), 18n, k, hge, hlt, ak)

def base.vs.zero(+vs: Tr.Tree<Sx.Ty>, bv: BaseVs(vs)) -> {Tr.Tree.get(Sx.Ty, vs, 18) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{h18, _}, _}}}}}}:
      h18

def base.vs.one(+vs: Tr.Tree<Sx.Ty>, bv: BaseVs(vs)) -> {Tr.Tree.get(Sx.Ty, vs, 19) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match bv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{h19, _}}, _}}}}}}:
      h19

def Exp.id_nat(e: Sh.Exp, +n: Nat) -> Nat:
  match e:
    case Sh.Exp.k{x}:
      Mo.ConstPos(Gi.Constants(), x, 18n)
    case Sh.Exp.var{_}:
      n
    case Sh.Exp.at{_, i}:
      1n+Nat.add(n, Mo.Exp.size(i))
    case Sh.Exp.op{o, +x, +y}:
      Bool.pick(Nat, Sh.Bin.is_test(o), 1n+Nat.add(Nat.add(n, Mo.Exp.size(x)), Mo.Exp.size(y)), Nat.add(Nat.add(n, Mo.Exp.size(x)), Mo.Exp.size(y)))
    case Sh.Exp.ones{x}:
      Nat.add(n, Mo.Exp.size(x))
    case Sh.Exp.pick{+c, +x, y}:
      Nat.add(Nat.add(1n+Nat.add(n, Mo.Exp.size(c)), Mo.Exp.size(x)), Mo.Exp.size(y))
    case Sh.Exp.lane{}:
      1n+n

def exp.id.nat(e: Sh.Exp, +n: Nat) -> {Tt.Exp.id(e, Go.Ids(), U.U(n)) == U.U(Exp.id_nat(e, n)) : U32}:
  match e:
    case Sh.Exp.k{x}:
      Mo.ks.id.pos(Gi.Constants(), x, 18n)
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{_, i}:
      Equal.cong(U32, U32, z => U32.inc(z), Tt.Exp.next(i, U.U(n)), U.U(Nat.add(n, Mo.Exp.size(i))), Mo.exp.next.size(i, n))
    case Sh.Exp.op{+o, +x, +y}:
      +j = Nat.add(n, Mo.Exp.size(x))
      +u = Nat.add(j, Mo.Exp.size(y))
      +eu : {Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))) == U.U(u) : U32} =
        Equal.trans(U32, Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))), Tt.Exp.next(y, U.U(j)), U.U(u),
          Equal.cong(U32, U32, z => Tt.Exp.next(y, z), Tt.Exp.next(x, U.U(n)), U.U(j), Mo.exp.next.size(x, n)), Mo.exp.next.size(y, j))
      Equal.trans(U32, Tt.Bin.id(Sh.Bin.is_test(o), Tt.Exp.next(y, Tt.Exp.next(x, U.U(n)))), Tt.Bin.id(Sh.Bin.is_test(o), U.U(u)),
        U.U(Bool.pick(Nat, Sh.Bin.is_test(o), 1n+u, u)),
        Equal.cong(U32, U32, z => Tt.Bin.id(Sh.Bin.is_test(o), z), Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))), U.U(u), eu), Mo.bin.id.nat(Sh.Bin.is_test(o), u))
    case Sh.Exp.ones{x}:
      Mo.exp.next.size(x, n)
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Nat.add(n, Mo.Exp.size(c))
      +j = Nat.add(1n+t, Mo.Exp.size(x))
      +ej : {Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))) == U.U(j) : U32} =
        Equal.trans(U32, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))), Tt.Exp.next(x, U.U(1n+t)), U.U(j),
          Equal.cong(U32, U32, z => Tt.Exp.next(x, U32.inc(z)), Tt.Exp.next(c, U.U(n)), U.U(t), Mo.exp.next.size(c, n)), Mo.exp.next.size(x, 1n+t))
      Equal.trans(U32, Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))), Tt.Exp.next(y, U.U(j)), U.U(Nat.add(j, Mo.Exp.size(y))),
        Equal.cong(U32, U32, z => Tt.Exp.next(y, z), Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))), U.U(j), ej), Mo.exp.next.size(y, j))
    case Sh.Exp.lane{}:
      {==}

def exp.id.lt(e: Sh.Exp, +n: Nat, +he: {ExpOk(e) == True{} : Bool}, +h120: {Nat.is_le(278n, n) == True{} : Bool}) ->
  {Nat.is_lt(Exp.id_nat(e, n), Nat.add(n, Mo.Exp.size(e))) == True{} : Bool}:
  match e he:
    case Sh.Exp.k{+x} +hhas:
      +hlt92 : {Nat.is_lt(Mo.ConstPos(Gi.Constants(), x, 18n), 189n) == True{} : Bool} =
        (%ks.len74() : {Nat.is_lt(Mo.ConstPos(Gi.Constants(), x, 18n), Nat.add(18n, _)) == True{} : Bool}; Mo.ks.pos.lt(Gi.Constants(), x, 18n, hhas))
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Nat.is_lt(Mo.ConstPos(Gi.Constants(), x, 18n), _) == True{} : Bool}
      K.lt.le.lt(Mo.ConstPos(Gi.Constants(), x, 18n), 189n, n, hlt92, K.le.trans(189n, 278n, n, {==}, h120))
    case Sh.Exp.var{_} _:
      %Equal.sym(Nat, Nat.add(n, 1n), 1n+n, Mo.nat.add1(n)) : {Nat.is_lt(n, _) == True{} : Bool}
      Rw.nat.lt.succ(n)
    case Sh.Exp.at{_, +i} _:
      %Equal.sym(Nat, Nat.add(n, 2n+Mo.Exp.size(i)), 2n+Nat.add(n, Mo.Exp.size(i)),
         Equal.trans(Nat, Nat.add(n, 2n+Mo.Exp.size(i)), 1n+Nat.add(n, 1n+Mo.Exp.size(i)), 2n+Nat.add(n, Mo.Exp.size(i)), K.add.succ(n, 1n+Mo.Exp.size(i)),
           Equal.cong(Nat, Nat, k => 1n+k, Nat.add(n, 1n+Mo.Exp.size(i)), 1n+Nat.add(n, Mo.Exp.size(i)), K.add.succ(n, Mo.Exp.size(i))))) :
        {Nat.is_lt(1n+Nat.add(n, Mo.Exp.size(i)), _) == True{} : Bool}
      Rw.nat.lt.succ(1n+Nat.add(n, Mo.Exp.size(i)))
    case Sh.Exp.op{+o, +x, +y} _:
      +j = Nat.add(n, Mo.Exp.size(x))
      +u = Nat.add(j, Mo.Exp.size(y))
      +eq : {Nat.add(u, Mo.Bin.size(Sh.Bin.is_test(o))) == Nat.add(n, Nat.add(Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))))) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(j, Mo.Exp.size(y)), Mo.Bin.size(Sh.Bin.is_test(o))), Nat.add(j, Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o)))),
          Nat.add(n, Nat.add(Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))))),
          K.add.assoc(j, Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))), K.add.assoc(n, Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o)))))
      %eq : {Nat.is_lt(Bool.pick(Nat, Sh.Bin.is_test(o), 1n+u, u), _) == True{} : Bool}
      Mo.bin.id.lt(Sh.Bin.is_test(o), u)
    case Sh.Exp.ones{+x} _:
      %Equal.sym(Nat, Nat.add(n, 1n+Mo.Exp.size(x)), 1n+Nat.add(n, Mo.Exp.size(x)), K.add.succ(n, Mo.Exp.size(x))) : {Nat.is_lt(Nat.add(n, Mo.Exp.size(x)), _) == True{} : Bool}
      Rw.nat.lt.succ(Nat.add(n, Mo.Exp.size(x)))
    case Sh.Exp.pick{+c, +x, +y} _:
      +t = Nat.add(n, Mo.Exp.size(c))
      +j = Nat.add(1n+t, Mo.Exp.size(x))
      +u = Nat.add(j, Mo.Exp.size(y))
      +eq : {1n+u == Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(j, Mo.Exp.size(y)), Nat.add(j, 1n+Mo.Exp.size(y)), Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
          Equal.sym(Nat, Nat.add(j, 1n+Mo.Exp.size(y)), 1n+Nat.add(j, Mo.Exp.size(y)), K.add.succ(j, Mo.Exp.size(y))),
          Equal.trans(Nat, Nat.add(Nat.add(1n+t, Mo.Exp.size(x)), 1n+Mo.Exp.size(y)), 1n+Nat.add(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))),
            Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
            K.add.assoc(1n+t, Mo.Exp.size(x), 1n+Mo.Exp.size(y)),
            Equal.trans(Nat, 1n+Nat.add(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))), Nat.add(t, 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))),
              Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
              Equal.sym(Nat, Nat.add(t, 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))), 1n+Nat.add(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))),
                K.add.succ(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
              K.add.assoc(n, Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))))))
      %eq : {Nat.is_lt(u, _) == True{} : Bool}
      Rw.nat.lt.succ(u)
    case Sh.Exp.lane{} _:
      %Equal.sym(Nat, Nat.add(n, 2n), 2n+n, Mo.nat.add2(n)) : {Nat.is_lt(1n+n, _) == True{} : Bool}
      Rw.nat.lt.succ(1n+n)

def base.vs.bin(is_test: Bool, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +fh: {N.fits(32n, Nat.add(n, Mo.Bin.size(is_test))) == True{} : Bool},
  +h120: {Nat.is_le(278n, n) == True{} : Bool}, bv: BaseVs(vs)) -> BaseVs(Mo.VsTree.bin(is_test, n, vs)):
  match is_test fh:
    case True{} +fh2:
      +fn1 = N.fits.le(32n, 1n+n, Nat.add(n, 2n), (%Equal.sym(Nat, Nat.add(n, 2n), 2n+n, Mo.nat.add2(n)) : {Nat.is_le(1n+n, _) == True{} : Bool}; K.le.succ(1n+n, 1n+n, K.le.refl(1n+n))), fh2)
      +fn = N.fits.le(32n, n, 1n+n, K.le.succ(n, n, K.le.refl(n)), fn1)
      base.vs.set(Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.bool()), 1n+n, Tt.Ty.word(), fn1, K.le.succ(278n, n, h120),
        base.vs.set(vs, n, Tt.Ty.bool(), fn, h120, bv))
    case False{} +fh1:
      +fn = N.fits.le(32n, n, Nat.add(n, 1n), K.le.add(n, 1n), fh1)
      base.vs.set(vs, n, Tt.Ty.word(), fn, h120, bv)

def base.vs.exp(e: Sh.Exp, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +fh: {N.fits(32n, Nat.add(n, Mo.Exp.size(e))) == True{} : Bool},
  +h120: {Nat.is_le(278n, n) == True{} : Bool}, bv: BaseVs(vs)) -> BaseVs(Mo.VsTree.exp(e, n, vs)):
  match e fh:
    case Sh.Exp.k{_} _:
      bv
    case Sh.Exp.var{_} +fh1:
      base.vs.set(vs, n, Tt.Ty.word(), N.fits.le(32n, n, Nat.add(n, 1n), K.le.add(n, 1n), fh1), h120, bv)
    case Sh.Exp.at{_, +i} +fh0:
      +j = Nat.add(n, Mo.Exp.size(i))
      +eq2 : {Nat.add(n, 2n+Mo.Exp.size(i)) == 2n+j : Nat} =
        Equal.trans(Nat, Nat.add(n, 2n+Mo.Exp.size(i)), 1n+Nat.add(n, 1n+Mo.Exp.size(i)), 2n+j, K.add.succ(n, 1n+Mo.Exp.size(i)),
          Equal.cong(Nat, Nat, m => 1n+m, Nat.add(n, 1n+Mo.Exp.size(i)), 1n+j, K.add.succ(n, Mo.Exp.size(i))))
      +fj2 : {N.fits(32n, 2n+j) == True{} : Bool} = (%eq2 : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj1 = N.fits.le(32n, 1n+j, 2n+j, K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), fj2)
      +fj = N.fits.le(32n, j, 1n+j, K.le.succ(j, j, K.le.refl(j)), fj1)
      +hj = K.le.trans(278n, n, j, h120, K.le.add(n, Mo.Exp.size(i)))
      +vi = Mo.VsTree.exp(i, n, vs)
      base.vs.set(Tr.Tree.set(Sx.Ty, vi, U.U(j), Tt.Ty.to_word()), 1n+j, Tt.Ty.word(), fj1, K.le.succ(278n, j, hj),
        base.vs.set(vi, j, Tt.Ty.to_word(), fj, hj, base.vs.exp(i, n, vs, fj, h120, bv)))
    case Sh.Exp.op{+o, +x, +y} +fh0:
      +j = Nat.add(n, Mo.Exp.size(x))
      +u = Nat.add(j, Mo.Exp.size(y))
      +eq : {Nat.add(u, Mo.Bin.size(Sh.Bin.is_test(o))) == Nat.add(n, Nat.add(Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))))) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(j, Mo.Exp.size(y)), Mo.Bin.size(Sh.Bin.is_test(o))), Nat.add(j, Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o)))),
          Nat.add(n, Nat.add(Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))))),
          K.add.assoc(j, Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))), K.add.assoc(n, Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o)))))
      +fb : {N.fits(32n, Nat.add(u, Mo.Bin.size(Sh.Bin.is_test(o)))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(u, Mo.Bin.size(Sh.Bin.is_test(o))), Nat.add(n, Nat.add(Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))))), eq) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, Nat.add(u, Mo.Bin.size(Sh.Bin.is_test(o))), K.le.add(u, Mo.Bin.size(Sh.Bin.is_test(o))), fb)
      +fj = N.fits.le(32n, j, u, K.le.add(j, Mo.Exp.size(y)), fu)
      +hj = K.le.trans(278n, n, j, h120, K.le.add(n, Mo.Exp.size(x)))
      +hu = K.le.trans(278n, j, u, hj, K.le.add(j, Mo.Exp.size(y)))
      base.vs.bin(Sh.Bin.is_test(o), u, Mo.VsTree.exp(y, j, Mo.VsTree.exp(x, n, vs)), fb, hu,
        base.vs.exp(y, j, Mo.VsTree.exp(x, n, vs), fu, hj, base.vs.exp(x, n, vs, fj, h120, bv)))
    case Sh.Exp.ones{+x} +fh0:
      +j = Nat.add(n, Mo.Exp.size(x))
      +fj1 : {N.fits(32n, 1n+j) == True{} : Bool} = (%K.add.succ(n, Mo.Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj = N.fits.le(32n, j, 1n+j, K.le.succ(j, j, K.le.refl(j)), fj1)
      base.vs.set(Mo.VsTree.exp(x, n, vs), j, Tt.Ty.word(), fj, K.le.trans(278n, n, j, h120, K.le.add(n, Mo.Exp.size(x))), base.vs.exp(x, n, vs, fj, h120, bv))
    case Sh.Exp.pick{+c, +x, +y} +fh0:
      +t = Nat.add(n, Mo.Exp.size(c))
      +j = Nat.add(1n+t, Mo.Exp.size(x))
      +u = Nat.add(j, Mo.Exp.size(y))
      +eq : {1n+u == Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(j, Mo.Exp.size(y)), Nat.add(j, 1n+Mo.Exp.size(y)), Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
          Equal.sym(Nat, Nat.add(j, 1n+Mo.Exp.size(y)), 1n+Nat.add(j, Mo.Exp.size(y)), K.add.succ(j, Mo.Exp.size(y))),
          Equal.trans(Nat, Nat.add(Nat.add(1n+t, Mo.Exp.size(x)), 1n+Mo.Exp.size(y)), 1n+Nat.add(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))),
            Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
            K.add.assoc(1n+t, Mo.Exp.size(x), 1n+Mo.Exp.size(y)),
            Equal.trans(Nat, 1n+Nat.add(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))), Nat.add(t, 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))),
              Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
              Equal.sym(Nat, Nat.add(t, 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))), 1n+Nat.add(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))),
                K.add.succ(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
              K.add.assoc(n, Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))))))
      +fu1 : {N.fits(32n, 1n+u) == True{} : Bool} = (%Equal.sym(Nat, 1n+u, Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))), eq) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, 1n+u, K.le.succ(u, u, K.le.refl(u)), fu1)
      +fj = N.fits.le(32n, j, u, K.le.add(j, Mo.Exp.size(y)), fu)
      +ft1 = N.fits.le(32n, 1n+t, j, K.le.add(1n+t, Mo.Exp.size(x)), fj)
      +ft = N.fits.le(32n, t, 1n+t, K.le.succ(t, t, K.le.refl(t)), ft1)
      +ht = K.le.trans(278n, n, t, h120, K.le.add(n, Mo.Exp.size(c)))
      +ht1 = K.le.succ(278n, t, ht)
      +hj = K.le.trans(278n, 1n+t, j, ht1, K.le.add(1n+t, Mo.Exp.size(x)))
      +hu = K.le.trans(278n, j, u, hj, K.le.add(j, Mo.Exp.size(y)))
      +vc = Tr.Tree.set(Sx.Ty, Mo.VsTree.exp(c, n, vs), U.U(t), Tt.Ty.bool())
      base.vs.set(Mo.VsTree.exp(y, j, Mo.VsTree.exp(x, 1n+t, vc)), u, Tt.Ty.word(), fu, hu,
        base.vs.exp(y, j, Mo.VsTree.exp(x, 1n+t, vc), fu, hj,
          base.vs.exp(x, 1n+t, vc, fj, ht1, base.vs.set(Mo.VsTree.exp(c, n, vs), t, Tt.Ty.bool(), ft, ht, base.vs.exp(c, n, vs, ft, h120, bv)))))
    case Sh.Exp.lane{} +fh2:
      +fn1 = N.fits.le(32n, 1n+n, Nat.add(n, 2n), (%Equal.sym(Nat, Nat.add(n, 2n), 2n+n, Mo.nat.add2(n)) : {Nat.is_le(1n+n, _) == True{} : Bool}; K.le.succ(1n+n, 1n+n, K.le.refl(1n+n))), fh2)
      +fn = N.fits.le(32n, n, 1n+n, K.le.succ(n, n, K.le.refl(n)), fn1)
      base.vs.set(Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.three()), 1n+n, Tt.Ty.word(), fn1, K.le.succ(278n, n, h120),
        base.vs.set(vs, n, Tt.Ty.three(), fn, h120, bv))

def vs.exp.id(e: Sh.Exp, +n: Nat, +vs: Tr.Tree<Sx.Ty>, +he: {ExpOk(e) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Tr.Tree.get(Sx.Ty, Mo.VsTree.exp(e, n, vs), Tt.Exp.id(e, Go.Ids(), U.U(n))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match e he:
    case Sh.Exp.k{+x} +hhas:
      base.vs.const(vs, x, hhas, bv)
    case Sh.Exp.var{_} _:
      T.set(Sx.Ty, U.U(n), Tt.Ty.word(), vs)
    case Sh.Exp.at{_, +i} _:
      +j = Nat.add(n, Mo.Exp.size(i))
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(j), Mo.exp.next.size(i, n)) :
        {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, Mo.VsTree.exp(i, n, vs), U.U(j), Tt.Ty.to_word()), U.U(1n+j), Tt.Ty.word()), U32.inc(_)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      T.set(Sx.Ty, U.U(1n+j), Tt.Ty.word(), Tr.Tree.set(Sx.Ty, Mo.VsTree.exp(i, n, vs), U.U(j), Tt.Ty.to_word()))
    case Sh.Exp.op{+o, +x, +y} _:
      +j = Nat.add(n, Mo.Exp.size(x))
      +u = Nat.add(j, Mo.Exp.size(y))
      +eu : {Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))) == U.U(u) : U32} =
        Equal.trans(U32, Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))), Tt.Exp.next(y, U.U(j)), U.U(u),
          Equal.cong(U32, U32, z => Tt.Exp.next(y, z), Tt.Exp.next(x, U.U(n)), U.U(j), Mo.exp.next.size(x, n)), Mo.exp.next.size(y, j))
      %Equal.sym(U32, Tt.Exp.next(y, Tt.Exp.next(x, U.U(n))), U.U(u), eu) :
        {Tr.Tree.get(Sx.Ty, Mo.VsTree.bin(Sh.Bin.is_test(o), u, Mo.VsTree.exp(y, j, Mo.VsTree.exp(x, n, vs))), Tt.Bin.id(Sh.Bin.is_test(o), _)) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      Mo.vs.bin.id(Sh.Bin.is_test(o), u, Mo.VsTree.exp(y, j, Mo.VsTree.exp(x, n, vs)))
    case Sh.Exp.ones{+x} _:
      +j = Nat.add(n, Mo.Exp.size(x))
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(j), Mo.exp.next.size(x, n)) :
        {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, Mo.VsTree.exp(x, n, vs), U.U(j), Tt.Ty.word()), _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      T.set(Sx.Ty, U.U(j), Tt.Ty.word(), Mo.VsTree.exp(x, n, vs))
    case Sh.Exp.pick{+c, +x, +y} _:
      +t = Nat.add(n, Mo.Exp.size(c))
      +j = Nat.add(1n+t, Mo.Exp.size(x))
      +u = Nat.add(j, Mo.Exp.size(y))
      +ej : {Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))) == U.U(j) : U32} =
        Equal.trans(U32, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))), Tt.Exp.next(x, U.U(1n+t)), U.U(j),
          Equal.cong(U32, U32, z => Tt.Exp.next(x, U32.inc(z)), Tt.Exp.next(c, U.U(n)), U.U(t), Mo.exp.next.size(c, n)), Mo.exp.next.size(x, 1n+t))
      +eu : {Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))) == U.U(u) : U32} =
        Equal.trans(U32, Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))), Tt.Exp.next(y, U.U(j)), U.U(u),
          Equal.cong(U32, U32, z => Tt.Exp.next(y, z), Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n)))), U.U(j), ej), Mo.exp.next.size(y, j))
      +vc = Tr.Tree.set(Sx.Ty, Mo.VsTree.exp(c, n, vs), U.U(t), Tt.Ty.bool())
      %Equal.sym(U32, Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(Tt.Exp.next(c, U.U(n))))), U.U(u), eu) :
        {Tr.Tree.get(Sx.Ty, Tr.Tree.set(Sx.Ty, Mo.VsTree.exp(y, j, Mo.VsTree.exp(x, 1n+t, vc)), U.U(u), Tt.Ty.word()), _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}
      T.set(Sx.Ty, U.U(u), Tt.Ty.word(), Mo.VsTree.exp(y, j, Mo.VsTree.exp(x, 1n+t, vc)))
    case Sh.Exp.lane{} _:
      T.set(Sx.Ty, U.U(1n+n), Tt.Ty.word(), Tr.Tree.set(Sx.Ty, vs, U.U(n), Tt.Ty.three()))

def block.types.place(+b: U32, +ix: U32, +p: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hbuf: {Tr.Tree.get(Sx.Ty, vs, U32.add(14, b)) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  +h0: {Tr.Tree.get(Sx.Ty, vs, 18) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hi: {Tr.Tree.get(Sx.Ty, vs, ix) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Tt.Place.ins(b, ix, Go.Ids(), p), rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, U32.add(14, b)), Some{Mo.Ty.to_buf()}, hbuf) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)),
       q => Maybe.map(&2, Va.Points, Bool, r => Va.Points.chains(q, r, [18, ix], vs, Known0(f0)), Some{Va.Points{2, Tt.Ty.word()}}))), True{}), False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, 18), Some{Tt.Ty.word()}, h0) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, q => Sx.Ty.is_eq(q, Tt.Ty.word()),
       Bool.pick(Maybe<&2, Sx.Ty>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, i => Va.Ty.is_int(i), _)),
         Maybe.bind(&2, Sx.Ty, Sx.Ty, Va.Ty.chosen(Tt.Ty.buffer(), Va.Known.number(Known0(f0), 18)), q => Va.Ty.chain([ix], q, vs, Known0(f0))), None{}))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, U32>, Va.Known.number(Known0(f0), 18), Some{0}, known0.num18(f0)) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, q => Sx.Ty.is_eq(q, Tt.Ty.word()),
       Maybe.bind(&2, Sx.Ty, Sx.Ty, Va.Ty.chosen(Tt.Ty.buffer(), _), q => Va.Ty.chain([ix], q, vs, Known0(f0))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, ix), Some{Tt.Ty.word()}, hi) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, q => Sx.Ty.is_eq(q, Tt.Ty.word()),
       Bool.pick(Maybe<&2, Sx.Ty>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, i => Va.Ty.is_int(i), _)), Some{Tt.Ty.word()}, None{}))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.test(+x: U32, +t: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +h0: {Tr.Tree.get(Sx.Ty, vs, 18) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Tt.Test.ins(x, Go.Ids(), t), rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, t, Tt.Ty.bool()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.INotEqual{}, ts, Nil{}, Tt.Ty.bool()),
       Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, a => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{a, ts}, Va.Env.types([18], vs))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, t, Tt.Ty.bool()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, t, Tt.Ty.bool()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, 18), Some{Tt.Ty.word()}, h0) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.INotEqual{}, ts, Nil{}, Tt.Ty.bool()),
       Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{Tt.Ty.word(), ts}, Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, b => Some{[b]})))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, t, Tt.Ty.bool()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, t, Tt.Ty.bool()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.select(+c: U32, +x: U32, +y: U32, +r: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hc: {Tr.Tree.get(Sx.Ty, vs, c) == Some{Tt.Ty.bool()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hy: {Tr.Tree.get(Sx.Ty, vs, y) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Tt.Pure(r, Tt.Ty.word(), Sx.Opc.Select{}, [c, x, y]), rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, c), Some{Tt.Ty.bool()}, hc) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.Select{}, ts, Nil{}, Tt.Ty.word()),
       Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, a => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{a, ts}, Va.Env.types([x, y], vs))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.Select{}, ts, Nil{}, Tt.Ty.word()),
       Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{Tt.Ty.bool(), ts},
         Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, b => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{b, ts}, Va.Env.types([y], vs)))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, y), Some{Tt.Ty.word()}, hy) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.Select{}, ts, Nil{}, Tt.Ty.word()),
       Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{Tt.Ty.bool(), ts},
         Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{Tt.Ty.word(), ts}, Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, z => Some{[z]}))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.pure2(+o: Sx.Opc, +ty: Sx.Ty, +r: U32, +x: U32, +y: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hv: {Va.Pure.is_valid(o, [Tt.Ty.word(), Tt.Ty.word()], Nil{}, ty) == True{} : Bool},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hy: {Tr.Tree.get(Sx.Ty, vs, y) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Tt.Pure(r, ty, o, [x, y]), rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(o, ts, Nil{}, ty),
       Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, a => Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{a, ts}, Va.Env.types([y], vs))))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, y), Some{Tt.Ty.word()}, hy) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(o, ts, Nil{}, ty),
       Maybe.map(&2, List<&2, Sx.Ty>, List<&2, Sx.Ty>, ts => Con{Tt.Ty.word(), ts}, Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, b => Some{[b]})))), True{}),
       False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Bool, Va.Pure.is_valid(o, [Tt.Ty.word(), Tt.Ty.word()], Nil{}, ty), True{}, hv) :
    {Va.Block.types(rest, Bool.and(_, True{}), False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, ty), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.bin.go(is_test: Bool, +o: Sx.Opc, +x: U32, +y: U32, +u: Nat, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hv: {Va.Pure.is_valid(o, [Tt.Ty.word(), Tt.Ty.word()], Nil{}, Bool.pick(Sx.Ty, is_test, Tt.Ty.bool(), Tt.Ty.word())) == True{} : Bool},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hy: {Tr.Tree.get(Sx.Ty, vs, y) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +fu: {N.fits(32n, u) == True{} : Bool}, +h120: {Nat.is_le(278n, u) == True{} : Bool}, bv: BaseVs(vs)) ->
  {Va.Block.types(Tt.Bin.ins(is_test, o, x, y, Go.Ids(), U.U(u), rest), True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Mo.VsTree.bin(is_test, u, vs), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match is_test hv:
    case True{} +hv1:
      +vs1 = Tr.Tree.set(Sx.Ty, vs, U.U(u), Tt.Ty.bool())
      +bv1 = base.vs.set(vs, u, Tt.Ty.bool(), fu, h120, bv)
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>,
        Va.Block.types(Con{Tt.Pure(U.U(u), Tt.Ty.bool(), o, [x, y]), Con{Tt.Pure(U.U(1n+u), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(u), 19, 18]), rest}}, True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(Con{Tt.Pure(U.U(1n+u), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(u), 19, 18]), rest}, True{}, False{}, vs1, Known0(f0), 0),
        Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs1, U.U(1n+u), Tt.Ty.word()), Known0(f0), 0),
        block.types.pure2(o, Tt.Ty.bool(), U.U(u), x, y, Con{Tt.Pure(U.U(1n+u), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(u), 19, 18]), rest}, vs, f0, hv1, hx, hy),
        block.types.select(U.U(u), 19, 18, U.U(1n+u), rest, vs1, f0, T.set(Sx.Ty, U.U(u), Tt.Ty.bool(), vs), base.vs.one(vs1, bv1), base.vs.zero(vs1, bv1)))
    case False{} +hv0:
      block.types.pure2(o, Tt.Ty.word(), U.U(u), x, y, rest, vs, f0, hv0, hx, hy)

def block.types.load.var(+r: U32, +p: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.load{r, Tt.Ty.word(), p, False{}}, rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_var()}, hp) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Va.Points, Bool, q => Va.Points.loads(q, Tt.Ty.word(), False{}),
       Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)))), True{}), False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.load.buf(+r: U32, +p: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.load{r, Tt.Ty.word(), p, True{}}, rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_word()}, hp) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Va.Points, Bool, q => Va.Points.loads(q, Tt.Ty.word(), True{}),
       Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)))), True{}), False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.bitcount(+r: U32, +x: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Tt.Pure(r, Tt.Ty.word(), Sx.Opc.BitCount{}, [x]), rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.BitCount{}, ts, Nil{}, Tt.Ty.word()),
       Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, a => Some{[a]}))), True{}), False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vs, r, Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.lane(+n: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +h12: {Tr.Tree.get(Sx.Ty, vs, 12) == Some{Mo.Ty.to_three()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.load{n, Tt.Ty.three(), 12, False{}}, Con{Sx.Ins.pure{U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0]}, rest}}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, Tr.Tree.set(Sx.Ty, vs, n, Tt.Ty.three()), U32.inc(n), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  +v1 = Tr.Tree.set(Sx.Ty, vs, n, Tt.Ty.three())
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, 12), Some{Mo.Ty.to_three()}, h12) :
    {Va.Block.types(Con{Sx.Ins.pure{U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0]}, rest},
       Bool.and(Va.Maybe.holds(Maybe.map(&2, Va.Points, Bool, q => Va.Points.loads(q, Tt.Ty.three(), False{}), Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)))), True{}),
       False{}, v1, Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U32.inc(n), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, v1, n), Some{Tt.Ty.three()}, T.set(Sx.Ty, n, Tt.Ty.three(), vs)) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, List<&2, Sx.Ty>, Bool, ts => Va.Pure.is_valid(Sx.Opc.CompositeExtract{}, ts, [0], Tt.Ty.word()),
       Maybe.bind(&2, Sx.Ty, List<&2, Sx.Ty>, _, a => Some{[a]}))), True{}), False{}, Tr.Tree.set(Sx.Ty, v1, U32.inc(n), Tt.Ty.word()), Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U32.inc(n), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def block.types.exp(e: Sh.Exp, +n: Nat, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +he: {ExpOk(e) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(n, Mo.Exp.size(e))) == True{} : Bool},
  +h120: {Nat.is_le(278n, n) == True{} : Bool}, +bv: BaseVs(vs)) ->
  {Va.Block.types(Tt.Exp.ins(e, Go.Ids(), U.U(n), rest), True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, Mo.VsTree.exp(e, n, vs), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match e he fh:
    case Sh.Exp.k{_} _ _:
      {==}
    case Sh.Exp.var{+i} +hi _:
      block.types.load.var(U.U(n), Sh.Ids.var(Go.Ids(), i), rest, vs, f0, base.vs.var(vs, i, hi, bv))
    case Sh.Exp.at{+b, +i} +hat +fh0:
      +hb = K.and.l(U32.is_lt(b, 4), ExpOk(i), hat)
      +hi = K.and.r(U32.is_lt(b, 4), ExpOk(i), hat)
      +j = Nat.add(n, Mo.Exp.size(i))
      +eq2 : {Nat.add(n, 2n+Mo.Exp.size(i)) == 2n+j : Nat} =
        Equal.trans(Nat, Nat.add(n, 2n+Mo.Exp.size(i)), 1n+Nat.add(n, 1n+Mo.Exp.size(i)), 2n+j, K.add.succ(n, 1n+Mo.Exp.size(i)),
          Equal.cong(Nat, Nat, m => 1n+m, Nat.add(n, 1n+Mo.Exp.size(i)), 1n+j, K.add.succ(n, Mo.Exp.size(i))))
      +fj2 : {N.fits(32n, 2n+j) == True{} : Bool} = (%eq2 : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj = N.fits.le(32n, j, 2n+j, K.le.succ(j, 1n+j, K.le.succ(j, j, K.le.refl(j))), fj2)
      +vi = Mo.VsTree.exp(i, n, vs)
      +bvi = base.vs.exp(i, n, vs, fj, h120, bv)
      +v1 = Tr.Tree.set(Sx.Ty, vi, U.U(j), Tt.Ty.to_word())
      +r2 : List<&2, Sx.Ins> = Con{Sx.Ins.load{U.U(1n+j), Tt.Ty.word(), U.U(j), True{}}, rest}
      +r1 : List<&2, Sx.Ins> = Con{Tt.Place.ins(b, Tt.Exp.id(i, Go.Ids(), U.U(n)), Go.Ids(), U.U(j)), r2}
      %Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(j), Mo.exp.next.size(i, n)) :
        {Va.Block.types(Tt.Exp.ins(i, Go.Ids(), U.U(n), Con{Tt.Place.ins(b, Tt.Exp.id(i, Go.Ids(), U.U(n)), Go.Ids(), _), Con{Sx.Ins.load{U32.inc(_), Tt.Ty.word(), _, True{}}, rest}}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U.U(1n+j), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(i, Go.Ids(), U.U(n), r1), True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(r1, True{}, False{}, vi, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U.U(1n+j), Tt.Ty.word()), Known0(f0), 0),
        block.types.exp(i, n, r1, vs, f0, hi, fj, h120, bv),
        Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(r1, True{}, False{}, vi, Known0(f0), 0),
          Va.Block.types(r2, True{}, False{}, v1, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, v1, U.U(1n+j), Tt.Ty.word()), Known0(f0), 0),
          block.types.place(b, Tt.Exp.id(i, Go.Ids(), U.U(n)), U.U(j), r2, vi, f0, base.vs.buf(vi, b, hb, bvi), base.vs.zero(vi, bvi), vs.exp.id(i, n, vs, hi, bv)),
          block.types.load.buf(U.U(1n+j), U.U(j), rest, v1, f0, T.set(Sx.Ty, U.U(j), Tt.Ty.to_word(), vi))))
    case Sh.Exp.op{+o, +x, +y} +hop +fh0:
      +hx = K.and.l(ExpOk(x), ExpOk(y), hop)
      +hy = K.and.r(ExpOk(x), ExpOk(y), hop)
      +j = Nat.add(n, Mo.Exp.size(x))
      +u = Nat.add(j, Mo.Exp.size(y))
      +eq : {Nat.add(u, Mo.Bin.size(Sh.Bin.is_test(o))) == Nat.add(n, Nat.add(Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))))) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(j, Mo.Exp.size(y)), Mo.Bin.size(Sh.Bin.is_test(o))), Nat.add(j, Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o)))),
          Nat.add(n, Nat.add(Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))))),
          K.add.assoc(j, Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))), K.add.assoc(n, Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o)))))
      +fb : {N.fits(32n, Nat.add(u, Mo.Bin.size(Sh.Bin.is_test(o)))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(u, Mo.Bin.size(Sh.Bin.is_test(o))), Nat.add(n, Nat.add(Mo.Exp.size(x), Nat.add(Mo.Exp.size(y), Mo.Bin.size(Sh.Bin.is_test(o))))), eq) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, Nat.add(u, Mo.Bin.size(Sh.Bin.is_test(o))), K.le.add(u, Mo.Bin.size(Sh.Bin.is_test(o))), fb)
      +fj = N.fits.le(32n, j, u, K.le.add(j, Mo.Exp.size(y)), fu)
      +hj = K.le.trans(278n, n, j, h120, K.le.add(n, Mo.Exp.size(x)))
      +hu = K.le.trans(278n, j, u, hj, K.le.add(j, Mo.Exp.size(y)))
      +vx = Mo.VsTree.exp(x, n, vs)
      +bvx = base.vs.exp(x, n, vs, fj, h120, bv)
      +vy = Mo.VsTree.exp(y, j, vx)
      +bvy = base.vs.exp(y, j, vx, fu, hj, bvx)
      +rb = Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Go.Ids(), U.U(n)), Tt.Exp.id(y, Go.Ids(), U.U(j)), Go.Ids(), U.U(u), rest)
      +ry = Tt.Exp.ins(y, Go.Ids(), U.U(j), rb)
      +kx = Exp.id_nat(x, n)
      +hkx = exp.id.lt(x, n, hx, h120)
      +fkx = N.fits.le(32n, kx, j, K.lt.weak(kx, j, hkx), fj)
      +hx_vy : {Tr.Tree.get(Sx.Ty, vy, Tt.Exp.id(x, Go.Ids(), U.U(n))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        (%Equal.sym(U32, Tt.Exp.id(x, Go.Ids(), U.U(n)), U.U(kx), exp.id.nat(x, n)) : {Tr.Tree.get(Sx.Ty, vy, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(kx)), Tr.Tree.get(Sx.Ty, vx, U.U(kx)), Some{Tt.Ty.word()},
           Mo.vs.exp.below(y, j, vx, kx, fu, fkx, hkx),
           (%exp.id.nat(x, n) : {Tr.Tree.get(Sx.Ty, vx, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; vs.exp.id(x, n, vs, hx, bv))))
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(j), Mo.exp.next.size(x, n)) :
        {Va.Block.types(Tt.Exp.ins(x, Go.Ids(), U.U(n), Tt.Exp.ins(y, Go.Ids(), _, Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Go.Ids(), U.U(n)), Tt.Exp.id(y, Go.Ids(), _), Go.Ids(), Tt.Exp.next(y, _), rest))), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Mo.VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(j)), U.U(u), Mo.exp.next.size(y, j)) :
        {Va.Block.types(Tt.Exp.ins(x, Go.Ids(), U.U(n), Tt.Exp.ins(y, Go.Ids(), U.U(j), Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Go.Ids(), U.U(n)), Tt.Exp.id(y, Go.Ids(), U.U(j)), Go.Ids(), _, rest))), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Mo.VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(x, Go.Ids(), U.U(n), ry), True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Mo.VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0),
        block.types.exp(x, n, ry, vs, f0, hx, fj, h120, bv),
        Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0),
          Va.Block.types(rb, True{}, False{}, vy, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Mo.VsTree.bin(Sh.Bin.is_test(o), u, vy), Known0(f0), 0),
          block.types.exp(y, j, rb, vx, f0, hy, fu, hj, bvx),
          block.types.bin.go(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, Go.Ids(), U.U(n)), Tt.Exp.id(y, Go.Ids(), U.U(j)), u, rest, vy, f0,
            Mo.pure.bin.valid(o), hx_vy, vs.exp.id(y, j, vx, hy, bvx), fu, hu, bvy)))
    case Sh.Exp.ones{+x} +hx +fh0:
      +j = Nat.add(n, Mo.Exp.size(x))
      +fj1 : {N.fits(32n, 1n+j) == True{} : Bool} = (%K.add.succ(n, Mo.Exp.size(x)) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fj = N.fits.le(32n, j, 1n+j, K.le.succ(j, j, K.le.refl(j)), fj1)
      +vx = Mo.VsTree.exp(x, n, vs)
      +r1 : List<&2, Sx.Ins> = Con{Tt.Pure(U.U(j), Tt.Ty.word(), Sx.Opc.BitCount{}, [Tt.Exp.id(x, Go.Ids(), U.U(n))]), rest}
      %Equal.sym(U32, Tt.Exp.next(x, U.U(n)), U.U(j), Mo.exp.next.size(x, n)) :
        {Va.Block.types(Tt.Exp.ins(x, Go.Ids(), U.U(n), Con{Tt.Pure(_, Tt.Ty.word(), Sx.Opc.BitCount{}, [Tt.Exp.id(x, Go.Ids(), U.U(n))]), rest}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vx, U.U(j), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(x, Go.Ids(), U.U(n), r1), True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(r1, True{}, False{}, vx, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vx, U.U(j), Tt.Ty.word()), Known0(f0), 0),
        block.types.exp(x, n, r1, vs, f0, hx, fj, h120, bv),
        block.types.bitcount(U.U(j), Tt.Exp.id(x, Go.Ids(), U.U(n)), rest, vx, f0, vs.exp.id(x, n, vs, hx, bv)))
    case Sh.Exp.pick{+c, +x, +y} +hp +fh0:
      +hc = K.and.l(ExpOk(c), Bool.and(ExpOk(x), ExpOk(y)), hp)
      +hxy = K.and.r(ExpOk(c), Bool.and(ExpOk(x), ExpOk(y)), hp)
      +hx = K.and.l(ExpOk(x), ExpOk(y), hxy)
      +hy = K.and.r(ExpOk(x), ExpOk(y), hxy)
      +t = Nat.add(n, Mo.Exp.size(c))
      +j = Nat.add(1n+t, Mo.Exp.size(x))
      +u = Nat.add(j, Mo.Exp.size(y))
      +eq : {1n+u == Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(j, Mo.Exp.size(y)), Nat.add(j, 1n+Mo.Exp.size(y)), Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
          Equal.sym(Nat, Nat.add(j, 1n+Mo.Exp.size(y)), 1n+Nat.add(j, Mo.Exp.size(y)), K.add.succ(j, Mo.Exp.size(y))),
          Equal.trans(Nat, Nat.add(Nat.add(1n+t, Mo.Exp.size(x)), 1n+Mo.Exp.size(y)), 1n+Nat.add(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))),
            Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
            K.add.assoc(1n+t, Mo.Exp.size(x), 1n+Mo.Exp.size(y)),
            Equal.trans(Nat, 1n+Nat.add(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))), Nat.add(t, 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))),
              Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
              Equal.sym(Nat, Nat.add(t, 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))), 1n+Nat.add(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))),
                K.add.succ(t, Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))),
              K.add.assoc(n, Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y))))))
      +fu1 : {N.fits(32n, 1n+u) == True{} : Bool} = (%Equal.sym(Nat, 1n+u, Nat.add(n, Nat.add(Mo.Exp.size(c), 1n+Nat.add(Mo.Exp.size(x), 1n+Mo.Exp.size(y)))), eq) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fu = N.fits.le(32n, u, 1n+u, K.le.succ(u, u, K.le.refl(u)), fu1)
      +fj = N.fits.le(32n, j, u, K.le.add(j, Mo.Exp.size(y)), fu)
      +ft1 = N.fits.le(32n, 1n+t, j, K.le.add(1n+t, Mo.Exp.size(x)), fj)
      +ft = N.fits.le(32n, t, 1n+t, K.le.succ(t, t, K.le.refl(t)), ft1)
      +ht = K.le.trans(278n, n, t, h120, K.le.add(n, Mo.Exp.size(c)))
      +ht1 = K.le.succ(278n, t, ht)
      +hj = K.le.trans(278n, 1n+t, j, ht1, K.le.add(1n+t, Mo.Exp.size(x)))
      +vc0 = Mo.VsTree.exp(c, n, vs)
      +bvc0 = base.vs.exp(c, n, vs, ft, h120, bv)
      +vc = Tr.Tree.set(Sx.Ty, vc0, U.U(t), Tt.Ty.bool())
      +bvc = base.vs.set(vc0, t, Tt.Ty.bool(), ft, ht, bvc0)
      +vx = Mo.VsTree.exp(x, 1n+t, vc)
      +bvx = base.vs.exp(x, 1n+t, vc, fj, ht1, bvc)
      +vy = Mo.VsTree.exp(y, j, vx)
      +rsel : List<&2, Sx.Ins> = Con{Tt.Pure(U.U(u), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(t), Tt.Exp.id(x, Go.Ids(), U.U(1n+t)), Tt.Exp.id(y, Go.Ids(), U.U(j))]), rest}
      +ry = Tt.Exp.ins(y, Go.Ids(), U.U(j), rsel)
      +rx = Tt.Exp.ins(x, Go.Ids(), U.U(1n+t), ry)
      +rt : List<&2, Sx.Ins> = Con{Tt.Test.ins(Tt.Exp.id(c, Go.Ids(), U.U(n)), Go.Ids(), U.U(t)), rx}
      +ht_vy : {Tr.Tree.get(Sx.Ty, vy, U.U(t)) == Some{Tt.Ty.bool()} : Maybe<&2, Sx.Ty>} =
        Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(t)), Tr.Tree.get(Sx.Ty, vx, U.U(t)), Some{Tt.Ty.bool()},
          Mo.vs.exp.below(y, j, vx, t, fu, ft, K.lt.le.lt(t, 1n+t, j, Rw.nat.lt.succ(t), K.le.add(1n+t, Mo.Exp.size(x)))),
          Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vx, U.U(t)), Tr.Tree.get(Sx.Ty, vc, U.U(t)), Some{Tt.Ty.bool()},
            Mo.vs.exp.below(x, 1n+t, vc, t, fj, ft, Rw.nat.lt.succ(t)), T.set(Sx.Ty, U.U(t), Tt.Ty.bool(), vc0)))
      +kx = Exp.id_nat(x, 1n+t)
      +hkx = exp.id.lt(x, 1n+t, hx, ht1)
      +fkx = N.fits.le(32n, kx, j, K.lt.weak(kx, j, hkx), fj)
      +hx_vy : {Tr.Tree.get(Sx.Ty, vy, Tt.Exp.id(x, Go.Ids(), U.U(1n+t))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        (%Equal.sym(U32, Tt.Exp.id(x, Go.Ids(), U.U(1n+t)), U.U(kx), exp.id.nat(x, 1n+t)) : {Tr.Tree.get(Sx.Ty, vy, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(kx)), Tr.Tree.get(Sx.Ty, vx, U.U(kx)), Some{Tt.Ty.word()},
           Mo.vs.exp.below(y, j, vx, kx, fu, fkx, hkx),
           (%exp.id.nat(x, 1n+t) : {Tr.Tree.get(Sx.Ty, vx, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; vs.exp.id(x, 1n+t, vc, hx, bvc))))
      %Equal.sym(U32, Tt.Exp.next(c, U.U(n)), U.U(t), Mo.exp.next.size(c, n)) :
        {Va.Block.types(Tt.Exp.ins(c, Go.Ids(), U.U(n), Con{Tt.Test.ins(Tt.Exp.id(c, Go.Ids(), U.U(n)), Go.Ids(), _),
           Tt.Exp.ins(x, Go.Ids(), U32.inc(_), Tt.Exp.ins(y, Go.Ids(), Tt.Exp.next(x, U32.inc(_)),
             Con{Tt.Pure(Tt.Exp.next(y, Tt.Exp.next(x, U32.inc(_))), Tt.Ty.word(), Sx.Opc.Select{}, [_, Tt.Exp.id(x, Go.Ids(), U32.inc(_)), Tt.Exp.id(y, Go.Ids(), Tt.Exp.next(x, U32.inc(_)))]), rest}))}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(U32, Tt.Exp.next(x, U.U(1n+t)), U.U(j), Mo.exp.next.size(x, 1n+t)) :
        {Va.Block.types(Tt.Exp.ins(c, Go.Ids(), U.U(n), Con{Tt.Test.ins(Tt.Exp.id(c, Go.Ids(), U.U(n)), Go.Ids(), U.U(t)),
           Tt.Exp.ins(x, Go.Ids(), U.U(1n+t), Tt.Exp.ins(y, Go.Ids(), _,
             Con{Tt.Pure(Tt.Exp.next(y, _), Tt.Ty.word(), Sx.Opc.Select{}, [U.U(t), Tt.Exp.id(x, Go.Ids(), U.U(1n+t)), Tt.Exp.id(y, Go.Ids(), _)]), rest}))}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(U32, Tt.Exp.next(y, U.U(j)), U.U(u), Mo.exp.next.size(y, j)) :
        {Va.Block.types(Tt.Exp.ins(c, Go.Ids(), U.U(n), Con{Tt.Test.ins(Tt.Exp.id(c, Go.Ids(), U.U(n)), Go.Ids(), U.U(t)),
           Tt.Exp.ins(x, Go.Ids(), U.U(1n+t), Tt.Exp.ins(y, Go.Ids(), U.U(j),
             Con{Tt.Pure(_, Tt.Ty.word(), Sx.Opc.Select{}, [U.U(t), Tt.Exp.id(x, Go.Ids(), U.U(1n+t)), Tt.Exp.id(y, Go.Ids(), U.U(j))]), rest}))}), True{}, False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(c, Go.Ids(), U.U(n), rt), True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(rt, True{}, False{}, vc0, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0),
        block.types.exp(c, n, rt, vs, f0, hc, ft, h120, bv),
        Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(rt, True{}, False{}, vc0, Known0(f0), 0),
          Va.Block.types(rx, True{}, False{}, vc, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0),
          block.types.test(Tt.Exp.id(c, Go.Ids(), U.U(n)), U.U(t), rx, vc0, f0, vs.exp.id(c, n, vs, hc, bv), base.vs.zero(vc0, bvc0)),
          Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(rx, True{}, False{}, vc, Known0(f0), 0),
            Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0),
            block.types.exp(x, 1n+t, ry, vc, f0, hx, fj, ht1, bvc),
            Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(ry, True{}, False{}, vx, Known0(f0), 0),
              Va.Block.types(rsel, True{}, False{}, vy, Known0(f0), 0), Va.Block.types(rest, True{}, False{}, Tr.Tree.set(Sx.Ty, vy, U.U(u), Tt.Ty.word()), Known0(f0), 0),
              block.types.exp(y, j, rsel, vx, f0, hy, fu, hj, bvx),
              block.types.select(U.U(t), Tt.Exp.id(x, Go.Ids(), U.U(1n+t)), Tt.Exp.id(y, Go.Ids(), U.U(j)), U.U(u), rest, vy, f0, ht_vy, hx_vy, vs.exp.id(y, j, vx, hy, bvx))))))
    case Sh.Exp.lane{} _ _:
      block.types.lane(U.U(n), rest, vs, f0, base.vs.lane(vs, bv))

def block.types.store.var(+p: U32, +x: U32, free: Bool, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.store{p, x, False{}}, rest}, True{}, free, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  match free:
    case True{}:
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_var()}, hp) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)),
           q => Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(q, t, False{}), Tr.Tree.get(Sx.Ty, vs, x)))), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(Va.Points{7, Tt.Ty.word()}, t, False{}), _)), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_var()}, hp) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)),
           q => Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(q, t, False{}), Tr.Tree.get(Sx.Ty, vs, x)))), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
        {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(Va.Points{7, Tt.Ty.word()}, t, False{}), _)), True{}), False{}, vs, Known0(f0), 0) ==
         Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
      {==}

def block.types.store.buf(+p: U32, +x: U32, +rest: List<&2, Sx.Ins>, +vs: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Block.types(Con{Sx.Ins.store{p, x, True{}}, rest}, True{}, False{}, vs, Known0(f0), 0) ==
   Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, p), Some{Tt.Ty.to_word()}, hp) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.bind(&2, Va.Points, Bool, Maybe.bind(&2, Sx.Ty, Va.Points, _, t => Va.Ty.points(t)),
       q => Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(q, t, True{}), Tr.Tree.get(Sx.Ty, vs, x)))), True{}), False{}, vs, Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vs, x), Some{Tt.Ty.word()}, hx) :
    {Va.Block.types(rest, Bool.and(Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, t => Va.Points.stores(Va.Points{2, Tt.Ty.word()}, t, True{}), _)), True{}), False{}, vs, Known0(f0), 0) ==
     Va.Block.types(rest, True{}, False{}, vs, Known0(f0), 0) : Maybe<&2, Tr.Tree<Sx.Ty>>}
  {==}

def cases.numbers.range(cs: Sh.Code, +i: Nat, +j: U32, hcs: {CodeOk(cs, True{}) == True{} : Bool}) ->
  {Va.Case.numbers(Tt.Cases.list(cs, U.U(i), j)) == Mo.Range(Mo.Cases.len(cs), i) : List<&2, U32>}:
  match cs hcs:
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.case{+a, +rest} +h0:
      Equal.trans(List<&2, U32>, Va.Case.numbers(Tt.Cases.list(Sh.Code.case{a, rest}, U.U(i), j)),
        Con{U.U(i), Va.Case.numbers(Tt.Cases.list(rest, U.U(1n+i), U32.inc(j)))}, Con{U.U(i), Mo.Range(Mo.Cases.len(rest), 1n+i)},
        Mo.cases.list.head(a, rest, U.U(i), j),
        Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{U.U(i), xs},
          Va.Case.numbers(Tt.Cases.list(rest, U.U(1n+i), U32.inc(j))), Mo.Range(Mo.Cases.len(rest), 1n+i),
          cases.numbers.range(rest, 1n+i, U32.inc(j), K.and.r(CodeOk(a, False{}), CodeOk(rest, True{}), h0))))
    case Sh.Code.set{v, e, d} h:
      K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.set{v, e, d}, U.U(i), j)) == Mo.Range(Mo.Cases.len(Sh.Code.set{v, e, d}), i) : List<&2, U32>}, h)
    case Sh.Code.put{b, ix, e, d} h:
      K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.put{b, ix, e, d}, U.U(i), j)) == Mo.Range(Mo.Cases.len(Sh.Code.put{b, ix, e, d}), i) : List<&2, U32>}, h)
    case Sh.Code.if{t, a, b, d} h:
      K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.if{t, a, b, d}, U.U(i), j)) == Mo.Range(Mo.Cases.len(Sh.Code.if{t, a, b, d}), i) : List<&2, U32>}, h)
    case Sh.Code.switch{e, c2, d} h:
      K.ff({Va.Case.numbers(Tt.Cases.list(Sh.Code.switch{e, c2, d}, U.U(i), j)) == Mo.Range(Mo.Cases.len(Sh.Code.switch{e, c2, d}), i) : List<&2, U32>}, h)

def cases.targets.range(cs: Sh.Code, +i: U32, +j: Nat, hcs: {CodeOk(cs, True{}) == True{} : Bool}) ->
  {Va.Case.targets(Tt.Cases.list(cs, i, U.U(j))) == Mo.Range(Mo.Cases.len(cs), 1n+j) : List<&2, U32>}:
  match cs hcs:
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.case{+a, +rest} +h0:
      Equal.trans(List<&2, U32>, Va.Case.targets(Tt.Cases.list(Sh.Code.case{a, rest}, i, U.U(j))),
        Con{U.U(1n+j), Va.Case.targets(Tt.Cases.list(rest, U32.inc(i), U.U(1n+j)))}, Con{U.U(1n+j), Mo.Range(Mo.Cases.len(rest), 2n+j)},
        Mo.cases.list.targets.head(a, rest, i, U.U(j)),
        Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{U.U(1n+j), xs},
          Va.Case.targets(Tt.Cases.list(rest, U32.inc(i), U.U(1n+j))), Mo.Range(Mo.Cases.len(rest), 2n+j),
          cases.targets.range(rest, U32.inc(i), 1n+j, K.and.r(CodeOk(a, False{}), CodeOk(rest, True{}), h0))))
    case Sh.Code.set{v, e, d} h:
      K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.set{v, e, d}, i, U.U(j))) == Mo.Range(Mo.Cases.len(Sh.Code.set{v, e, d}), 1n+j) : List<&2, U32>}, h)
    case Sh.Code.put{b, ix, e, d} h:
      K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.put{b, ix, e, d}, i, U.U(j))) == Mo.Range(Mo.Cases.len(Sh.Code.put{b, ix, e, d}), 1n+j) : List<&2, U32>}, h)
    case Sh.Code.if{t, a, b, d} h:
      K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.if{t, a, b, d}, i, U.U(j))) == Mo.Range(Mo.Cases.len(Sh.Code.if{t, a, b, d}), 1n+j) : List<&2, U32>}, h)
    case Sh.Code.switch{e, c2, d} h:
      K.ff({Va.Case.targets(Tt.Cases.list(Sh.Code.switch{e, c2, d}, i, U.U(j))) == Mo.Range(Mo.Cases.len(Sh.Code.switch{e, c2, d}), 1n+j) : List<&2, U32>}, h)

def edges.to.add(+b: U32, +to: U32, +es: List<&2, Va.Edge>, hne: {U32.is_eq(to, 278) == False{} : Bool}, he: {Va.Edges.to(es, 278) == Nil{} : List<&2, U32>}) ->
  {Va.Edges.to(Con{Va.Edge{b, to}, es}, 278) == Nil{} : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(to, 278), False{}, hne) : {Va.Numbers.con(Bool.not(_), b, Va.Edges.to(es, 278)) == Nil{} : List<&2, U32>}
  he

def edges.to.range(len: Nat, +b: U32, +lo: Nat, +es: List<&2, Va.Edge>,
  +hf: {N.fits(32n, Nat.add(lo, len)) == True{} : Bool}, +hgt: {Nat.is_lt(278n, lo) == True{} : Bool},
  +he: {Va.Edges.to(es, 278) == Nil{} : List<&2, U32>}) ->
  {Va.Edges.to(Va.Edges.from(b, Mo.Range(len, lo), es), 278) == Nil{} : List<&2, U32>}:
  match len:
    case 0n:
      he
    case 1n++p:
      +flo = N.fits.le(32n, lo, Nat.add(lo, 1n+p), K.le.add(lo, 1n+p), hf)
      +hf2 : {N.fits(32n, Nat.add(1n+lo, p)) == True{} : Bool} = (%K.add.succ(lo, p) : {N.fits(32n, _) == True{} : Bool}; hf)
      edges.to.add(b, U.U(lo), Va.Edges.from(b, Mo.Range(p, 1n+lo), es), Mo.u32.ne.of.gt(lo, 278n, flo, {==}, hgt),
        edges.to.range(p, b, 1n+lo, es, hf2, K.lt.succ(278n, lo, hgt), he))

def TailValid(t: Tt.Tail, open: List<&2, Va.Open>, next: Maybe<&2, U32>) -> Data:
  match t:
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.branch{tgt}}:
      K.P2({U32.is_eq(tgt, 278) == False{} : Bool},
           {Va.Term.end_plain(Sx.Term.branch{tgt}, open) == Some{Va.Ended{open, next}} : Maybe<&2, Va.Ended>})
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.leave{}}:
      {Va.Term.end_plain(Sx.Term.leave{}, open) == Some{Va.Ended{open, next}} : Maybe<&2, Va.Ended>}
    case _:
      Empty

def tail.valid.choice(+l: Nat, +arms: List<&2, U32>, +vs: Tr.Tree<Sx.Ty>, +open: List<&2, Va.Open>,
  +fl: {N.fits(32n, l) == True{} : Bool}, +hgt: {Nat.is_lt(278n, l) == True{} : Bool}) ->
  TailValid(Tt.Tail.goto(U.U(l)), Con{Va.Open.choice{U.U(l), arms, vs}, open}, None{}):
  +op1 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), arms, vs}, open}
  (Mo.u32.ne.of.gt(l, 278n, fl, {==}, hgt),
   (%Equal.sym(List<&2, U32>, Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(l)]), Nil{}, Mo.numbers.without.hd(U.U(l), Va.Open.loop_exits(open))) :
     {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Va.Numbers.is_one_at_most(_), True{}), Some{Va.Ended{op1, List.head(&2, U32, _)}}, None{}) == Some{Va.Ended{op1, None{}}} : Maybe<&2, Va.Ended>}; {==}))

def Walk.from_body(+blk: U32, body: Tt.Tail, blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  ends: Tr.Tree<Tr.Tree<Sx.Ty>>, es: List<&2, Va.Edge>, +f0: Sx.Fun) -> Maybe<&2, Va.Walk>:
  match body:
    case Tt.Tail{code, mg, tm}:
      Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(code, True{}, False{}, vs, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void())

def walk.done.walk_irrel(me: Maybe<&2, Va.Ended>, ok: Bool, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>,
  +open1: List<&2, Va.Open>, +vs1: Tr.Tree<Sx.Ty>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>,
  +b: U32, +ts: Tr.Tree<Sx.Ty>, +tos: List<&2, U32>, +f0: Sx.Fun) ->
  {Va.Walk.go(blocks, Bool.pick(Maybe<&2, Va.Walk>, ok, Va.Walk.done(me, Va.Walk{open, next, vs, ends, es}, b, ts, tos), None{}), False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Va.Walk.go(blocks, Bool.pick(Maybe<&2, Va.Walk>, ok, Va.Walk.done(me, Va.Walk{open1, None{}, vs1, ends, es}, b, ts, tos), None{}), False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}:
  match me ok:
    case _ False{}:
      {==}
    case None{} True{}:
      {==}
    case Some{Va.Ended{_, _}} True{}:
      {==}

def walk.end.walk_irrel(+blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>,
  +open1: List<&2, Va.Open>, +vs1: Tr.Tree<Sx.Ty>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>,
  mvs: Maybe<&2, Tr.Tree<Sx.Ty>>, +b: U32, +mg: Sx.Merge, +tm: Sx.Term, +f0: Sx.Fun) ->
  {Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, next, vs, ends, es}, open1, mvs, b, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open1, None{}, vs1, ends, es}, open1, mvs, b, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}:
  match mvs:
    case None{}:
      {==}
    case Some{+ts}:
      walk.done.walk_irrel(Va.Term.end(open1, tm, mg, b, ts), Va.Term.is_typed(tm, ts, Tt.Ty.void()), blocks, open, next, vs, open1, vs1, ends, es, b, ts, Va.Term.targets(tm), f0)

def walk.step.begin(+b: U32, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +open1: List<&2, Va.Open>, +vs1: Tr.Tree<Sx.Ty>, +f0: Sx.Fun,
  hb: {Va.Walk.begin(Va.Walk{open, next, vs, ends, es}, b) == Some{Va.Begun{open1, vs1}} : Maybe<&2, Va.Begun>}) ->
  {Va.Walk.go(Con{Tt.Tail.block(b, body), blocks}, Some{Va.Walk{open, next, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(b, body, blocks, open1, vs1, ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      +w : Va.Walk = Va.Walk{open, next, vs, ends, es}
      %Equal.sym(Maybe<&2, Va.Begun>, Va.Walk.begin(w, b), Some{Va.Begun{open1, vs1}}, hb) :
        {Va.Walk.go(blocks, Maybe.bind(&2, Va.Begun, Va.Walk, _, g => Va.Begun.block(g, w, b, Nil{}, code, mg, tm, False{}, Known0(f0), 0, Tt.Ty.void())), False{}, Known0(f0), 0, Tt.Ty.void()) ==
         Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open1, None{}, vs1, ends, es}, open1, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), b, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}
      walk.end.walk_irrel(blocks, open, next, vs, open1, vs1, ends, es, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), b, mg, tm, f0)

def WalkRes(rest: List<&2, Sx.Block>, open: List<&2, Va.Open>, out_next: Maybe<&2, U32>, f0: Sx.Fun, res: Maybe<&2, Va.Walk>) -> Data:
  Sigma<&2, &2, Tr.Tree<Sx.Ty>, vs2 =>
  Sigma<&2, &2, Tr.Tree<Tr.Tree<Sx.Ty>>, ends2 =>
  Sigma<&2, &2, List<&2, Va.Edge>, es2 =>
    K.P2(BaseVs(vs2),
    K.P2({Va.Edges.to(es2, 278) == Nil{} : List<&2, U32>},
         {res == Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs2, ends2, es2}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}))>>>

def walk.res.bind(-rest: List<&2, Sx.Block>, -open: List<&2, Va.Open>, -out_next: Maybe<&2, U32>, -f0: Sx.Fun, -res: Maybe<&2, Va.Walk>, -G: Type,
  h: WalkRes(rest, open, out_next, f0, res),
  k: @+vs2: Tr.Tree<Sx.Ty> -> @+ends2: Tr.Tree<Tr.Tree<Sx.Ty>> -> @+es2: List<&2, Va.Edge> ->
     @+bv2: BaseVs(vs2) -> @+he2: {Va.Edges.to(es2, 278) == Nil{} : List<&2, U32>} ->
     @+eq: {res == Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs2, ends2, es2}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>} -> G) -> G:
  (vs2, r1) = h
  (ends2, r2) = r1
  (es2, r3) = r2
  (bv2, r4) = r3
  (he2, eq) = r4
  k(vs2)(ends2)(es2)(bv2)(he2)(eq)

def walk.from_body.exp(+blk: U32, +e: Sh.Exp, +n: Nat, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +he: {ExpOk(e) == True{} : Bool}, +fh: {N.fits(32n, Nat.add(n, Mo.Exp.size(e))) == True{} : Bool}, +h120: {Nat.is_le(278n, n) == True{} : Bool}, +bv: BaseVs(vs)) ->
  {Walk.from_body(blk, Tt.Tail.exp(e, Go.Ids(), U.U(n), body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, Mo.VsTree.exp(e, n, vs), ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      +eq1 : {Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(Tt.Exp.ins(e, Go.Ids(), U.U(n), code), True{}, False{}, vs, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) ==
              Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(code, True{}, False{}, Mo.VsTree.exp(e, n, vs), Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>} =
        Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
          mvs => Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Block.types(Tt.Exp.ins(e, Go.Ids(), U.U(n), code), True{}, False{}, vs, Known0(f0), 0),
          Va.Block.types(code, True{}, False{}, Mo.VsTree.exp(e, n, vs), Known0(f0), 0),
          block.types.exp(e, n, code, vs, f0, he, fh, h120, bv))
      Equal.trans(Maybe<&2, Va.Walk>,
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(Tt.Exp.ins(e, Go.Ids(), U.U(n), code), True{}, False{}, vs, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(code, True{}, False{}, Mo.VsTree.exp(e, n, vs), Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, Mo.VsTree.exp(e, n, vs), ends, es}, open, Va.Block.types(code, True{}, False{}, Mo.VsTree.exp(e, n, vs), Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        eq1, walk.end.walk_irrel(blocks, open, None{}, vs, open, Mo.VsTree.exp(e, n, vs), ends, es, Va.Block.types(code, True{}, False{}, Mo.VsTree.exp(e, n, vs), Known0(f0), 0), blk, mg, tm, f0))

def walk.from_body.store.var(+blk: U32, +p: U32, +x: U32, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Walk.from_body(blk, Tt.Tail.con(Sx.Ins.store{p, x, False{}}, body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, vs, ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
        mvs => Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Block.types(Con{Sx.Ins.store{p, x, False{}}, code}, True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(code, True{}, False{}, vs, Known0(f0), 0),
        block.types.store.var(p, x, False{}, code, vs, f0, hp, hx))

def walk.from_body.place(+blk: U32, +b: U32, +ix: U32, +p: U32, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hbuf: {Tr.Tree.get(Sx.Ty, vs, U32.add(14, b)) == Some{Mo.Ty.to_buf()} : Maybe<&2, Sx.Ty>},
  +h0: {Tr.Tree.get(Sx.Ty, vs, 18) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
  +hi: {Tr.Tree.get(Sx.Ty, vs, ix) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Walk.from_body(blk, Tt.Tail.con(Tt.Place.ins(b, ix, Go.Ids(), p), body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word()), ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      +vs1 = Tr.Tree.set(Sx.Ty, vs, p, Tt.Ty.to_word())
      Equal.trans(Maybe<&2, Va.Walk>,
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(Con{Tt.Place.ins(b, ix, Go.Ids(), p), code}, True{}, False{}, vs, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs1, ends, es}, open, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
          mvs => Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Block.types(Con{Tt.Place.ins(b, ix, Go.Ids(), p), code}, True{}, False{}, vs, Known0(f0), 0),
          Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0),
          block.types.place(b, ix, p, code, vs, f0, hbuf, h0, hi)),
        walk.end.walk_irrel(blocks, open, None{}, vs, open, vs1, ends, es, Va.Block.types(code, True{}, False{}, vs1, Known0(f0), 0), blk, mg, tm, f0))

def walk.from_body.store.buf(+blk: U32, +p: U32, +x: U32, body: Tt.Tail, +blocks: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hp: {Tr.Tree.get(Sx.Ty, vs, p) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>},
  +hx: {Tr.Tree.get(Sx.Ty, vs, x) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Walk.from_body(blk, Tt.Tail.con(Sx.Ins.store{p, x, True{}}, body), blocks, open, vs, ends, es, f0) ==
   Walk.from_body(blk, body, blocks, open, vs, ends, es, f0) : Maybe<&2, Va.Walk>}:
  match body:
    case Tt.Tail{+code, +mg, +tm}:
      Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
        mvs => Va.Walk.go(blocks, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, blk, mg, tm, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Block.types(Con{Sx.Ins.store{p, x, True{}}, code}, True{}, False{}, vs, Known0(f0), 0),
        Va.Block.types(code, True{}, False{}, vs, Known0(f0), 0),
        block.types.store.buf(p, x, code, vs, f0, hp, hx))

def walk.from_body.tail(+blk: U32, tail: Tt.Tail, +rest: List<&2, Sx.Block>, +open: List<&2, Va.Open>, +out_next: Maybe<&2, U32>,
  +vs: Tr.Tree<Sx.Ty>, +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hturned: {Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, +tv: TailValid(tail, open, out_next),
  +bv: BaseVs(vs), +he: {Va.Edges.to(es, 278) == Nil{} : List<&2, U32>}) ->
  WalkRes(rest, open, out_next, f0, Walk.from_body(blk, tail, rest, open, vs, ends, es, f0)):
  match tail tv:
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.branch{+tgt}} Tuple{+hne, +hep}:
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, blk, vs)
      +es1 : List<&2, Va.Edge> = Con{Va.Edge{blk, tgt}, es}
      +eq : {Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.branch{tgt}}, rest, open, vs, ends, es, f0) ==
             Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>} =
        (%Equal.sym(Maybe<&2, Va.Edge>, Va.Open.turned(open), None{}, hturned) :
          {Va.Walk.go(rest, Va.Walk.done(Va.Term.end.if(_, open, Sx.Term.branch{tgt}, Sx.Merge.none{}, blk, vs), Va.Walk{open, None{}, vs, ends, es}, blk, vs, [tgt]), False{}, Known0(f0), 0, Tt.Ty.void()) ==
           Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>};
         %Equal.sym(Maybe<&2, Va.Ended>, Va.Term.end_plain(Sx.Term.branch{tgt}, open), Some{Va.Ended{open, out_next}}, hep) :
          {Va.Walk.go(rest, Va.Walk.done(_, Va.Walk{open, None{}, vs, ends, es}, blk, vs, [tgt]), False{}, Known0(f0), 0, Tt.Ty.void()) ==
           Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}; {==})
      (vs, (ends1, (es1, (bv, (edges.to.add(blk, tgt, es, hne, he), eq)))))
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.leave{}} +hep:
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, blk, vs)
      +eq : {Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.leave{}}, rest, open, vs, ends, es, f0) ==
             Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>} =
        (%Equal.sym(Maybe<&2, Va.Edge>, Va.Open.turned(open), None{}, hturned) :
          {Va.Walk.go(rest, Va.Walk.done(Va.Term.end.if(_, open, Sx.Term.leave{}, Sx.Merge.none{}, blk, vs), Va.Walk{open, None{}, vs, ends, es}, blk, vs, Nil{}), False{}, Known0(f0), 0, Tt.Ty.void()) ==
           Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>};
         %Equal.sym(Maybe<&2, Va.Ended>, Va.Term.end_plain(Sx.Term.leave{}, open), Some{Va.Ended{open, out_next}}, hep) :
          {Va.Walk.go(rest, Va.Walk.done(_, Va.Walk{open, None{}, vs, ends, es}, blk, vs, Nil{}), False{}, Known0(f0), 0, Tt.Ty.void()) ==
           Va.Walk.go(rest, Some{Va.Walk{open, out_next, vs, ends1, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}; {==})
      (vs, (ends1, (es, (bv, (he, eq)))))
    case Tt.Tail{Con{i1, is1}, m1, t1} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Con{i1, is1}, m1, t1}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.selection{m1}, t1} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.selection{m1}, t1}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.loop{m1, c1}, t1} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.loop{m1, c1}, t1}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.cond{c1, a1, b1}} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.cond{c1, a1, b1}}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.switch{v1, d1, cs1}} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.switch{v1, d1, cs1}}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.return_value{v1}} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.return_value{v1}}, rest, open, vs, ends, es, f0)), emp)
    case Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.unreachable{}} emp:
      Empty.absurd(WalkRes(rest, open, out_next, f0, Walk.from_body(blk, Tt.Tail{Nil{}, Sx.Merge.none{}, Sx.Term.unreachable{}}, rest, open, vs, ends, es, f0)), emp)

def WalkGoal(is_case: Bool, +c: Sh.Code, +n: Nat, +m: U32, +j: Nat, +tail: Tt.Tail, +rest: List<&2, Sx.Block>,
  +blk: Nat, +open: List<&2, Va.Open>, +out_next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>, +vs_sw: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun) -> Data:
  match is_case:
    case False{}:
      WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Code.body(c, Go.Ids(), U.U(n), tail),
        Tt.Code.blocks(c, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0))
    case True{}:
      WalkRes(rest, Con{Va.Open.choice{m, Nil{}, vs_sw}, open}, None{}, f0,
        Va.Walk.go(Tt.Code.blocks(c, Go.Ids(), U.U(n), m, U.U(j), tail, rest),
          Some{Va.Walk{Con{Va.Open.choice{m, Mo.Range(Mo.Cases.len(c), 1n+j), vs_sw}, open}, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()))

def walk.if.head(+blk: Nat, +l: Nat, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>, +v3: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +blks_a: List<&2, Sx.Block>, +f0: Sx.Fun,
  +fl: {N.fits(32n, l) == True{} : Bool}, +fl1: {N.fits(32n, 1n+l) == True{} : Bool}, +fl2: {N.fits(32n, 2n+l) == True{} : Bool}, +fblk: {N.fits(32n, blk) == True{} : Bool},
  +hblk: {Nat.is_lt(blk, l) == True{} : Bool}, +ook: Mo.OpenOk(open, l),
  +hv3: {Tr.Tree.get(Sx.Ty, v3, U.U(3n+l)) == Some{Tt.Ty.bool()} : Maybe<&2, Sx.Ty>}, +body_a: Tt.Tail) ->
  {Va.Walk.go(Con{Tt.Tail.block(U.U(1n+l), body_a), blks_a}, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(U.U(1n+l), body_a, blks_a, Con{Va.Open.choice{U.U(l), [U.U(2n+l)], v3}, open}, v3, Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), v3), Con{Va.Edge{U.U(blk), U.U(1n+l)}, Con{Va.Edge{U.U(blk), U.U(2n+l)}, es}}, f0) : Maybe<&2, Va.Walk>}:
  match ook:
    case Tuple{hturned, al}:
      +op_2 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), [U.U(1n+l), U.U(2n+l)], v3}, open}
      +op_1 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), [U.U(2n+l)], v3}, open}
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), v3)
      +es1 : List<&2, Va.Edge> = Con{Va.Edge{U.U(blk), U.U(1n+l)}, Con{Va.Edge{U.U(blk), U.U(2n+l)}, es}}
      +hne12 = Mo.u32.ne.of.gt(2n+l, 1n+l, fl2, fl1, Rw.nat.lt.succ(1n+l))
      +hnelb = Mo.u32.ne.of.gt(l, blk, fl, fblk, hblk)
      +hwout : {Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(1n+l), U.U(2n+l)]) == [U.U(1n+l), U.U(2n+l)] : List<&2, U32>} =
        Equal.trans(List<&2, U32>, Va.Numbers.without(Va.Open.loop_exits(open), Va.Numbers.less([U.U(1n+l), U.U(2n+l)], U.U(l))),
          Va.Numbers.without(Va.Open.loop_exits(open), [U.U(1n+l), U.U(2n+l)]), [U.U(1n+l), U.U(2n+l)],
          Equal.cong(List<&2, U32>, List<&2, U32>, ys => Va.Numbers.without(Va.Open.loop_exits(open), ys),
            Va.Numbers.less([U.U(1n+l), U.U(2n+l)], U.U(l)), [U.U(1n+l), U.U(2n+l)],
            Mo.numbers.less.pair.gt(1n+l, 2n+l, l, fl1, fl2, fl, Rw.nat.lt.succ(l), K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l)))),
          Mo.numbers.without.pair.gt(Va.Open.loop_exits(open), l, 1n+l, 2n+l, fl1, fl2, al, K.le.succ(l, l, K.le.refl(l)), K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l)))))
      +hend : {Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()) ==
               Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>} =
        (%Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, v3, U.U(3n+l)), Some{Tt.Ty.bool()}, hv3) :
          {Bool.pick(Maybe<&2, Va.Walk>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Va.Form.is_eq(Va.Ty.form(c), Va.Form{0, 1}), _)),
             Va.Walk.done(Va.Term.end(open, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Sx.Merge.selection{U.U(l)}, U.U(blk), v3), Va.Walk{open, None{}, vs, ends, es}, U.U(blk), v3, [U.U(1n+l), U.U(2n+l)]), None{}) ==
           Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>};
         %Equal.sym(Maybe<&2, Va.Edge>, Va.Open.turned(open), None{}, hturned) :
          {Va.Walk.done(Va.Term.end.if(_, open, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Sx.Merge.selection{U.U(l)}, U.U(blk), v3), Va.Walk{open, None{}, vs, ends, es}, U.U(blk), v3, [U.U(1n+l), U.U(2n+l)]) ==
           Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>};
         %Equal.sym(Bool, U32.is_eq(U.U(2n+l), U.U(1n+l)), False{}, hne12) :
          {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+l), Va.Numbers.con(_, U.U(2n+l), Nil{})})), True{}), Bool.not(U32.is_eq(U.U(l), U.U(blk)))),
             Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(1n+l), U.U(2n+l)]), v3}, open}, None{}}}, None{}),
             Va.Walk{open, None{}, vs, ends, es}, U.U(blk), v3, [U.U(1n+l), U.U(2n+l)]) == Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>};
         %Equal.sym(Bool, U32.is_eq(U.U(l), U.U(blk)), False{}, hnelb) :
          {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.not(_),
             Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(1n+l), U.U(2n+l)]), v3}, open}, None{}}}, None{}),
             Va.Walk{open, None{}, vs, ends, es}, U.U(blk), v3, [U.U(1n+l), U.U(2n+l)]) == Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>};
         %Equal.sym(List<&2, U32>, Va.Numbers.without(Con{U.U(l), Va.Open.loop_exits(open)}, [U.U(1n+l), U.U(2n+l)]), [U.U(1n+l), U.U(2n+l)], hwout) :
          {Some{Va.Walk{Con{Va.Open.choice{U.U(l), _, v3}, open}, None{}, v3, ends1, es1}} == Some{Va.Walk{op_2, None{}, v3, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
      +hbeg : {Va.Walk.begin(Va.Walk{op_2, None{}, v3, ends1, es1}, U.U(1n+l)) == Some{Va.Begun{op_1, v3}} : Maybe<&2, Va.Begun>} =
        (%Equal.sym(Bool, U32.is_eq(U.U(1n+l), U.U(1n+l)), True{}, Mo.u32.eq.refl(U.U(1n+l))) :
          {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, Bool.or(U32.is_eq(U.U(2n+l), U.U(1n+l)), False{})),
             Some{Va.Begun{Con{Va.Open.choice{U.U(l), Va.Numbers.con(_, U.U(1n+l), Va.Numbers.con(U32.is_eq(U.U(2n+l), U.U(1n+l)), U.U(2n+l), Nil{})), v3}, open}, v3}},
             Bool.pick(Maybe<&2, Va.Begun>, False{}, Some{Va.Begun{open, v3}}, None{})) == Some{Va.Begun{op_1, v3}} : Maybe<&2, Va.Begun>};
         %Equal.sym(Bool, U32.is_eq(U.U(2n+l), U.U(1n+l)), False{}, hne12) :
          {Some{Va.Begun{Con{Va.Open.choice{U.U(l), Va.Numbers.con(_, U.U(2n+l), Nil{}), v3}, open}, v3}} == Some{Va.Begun{op_1, v3}} : Maybe<&2, Va.Begun>}; {==})
      Equal.trans(Maybe<&2, Va.Walk>,
        Va.Walk.go(Con{Tt.Tail.block(U.U(1n+l), body_a), blks_a}, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.go(Con{Tt.Tail.block(U.U(1n+l), body_a), blks_a}, Some{Va.Walk{op_2, None{}, v3, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
        Walk.from_body(U.U(1n+l), body_a, blks_a, op_1, v3, ends1, es1, f0),
        Equal.cong(Maybe<&2, Va.Walk>, Maybe<&2, Va.Walk>, mw => Va.Walk.go(Con{Tt.Tail.block(U.U(1n+l), body_a), blks_a}, mw, False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()),
          Some{Va.Walk{op_2, None{}, v3, ends1, es1}}, hend),
        walk.step.begin(U.U(1n+l), body_a, blks_a, op_2, None{}, v3, ends1, es1, op_1, v3, f0, hbeg))

def walk.switch.head(+blk: Nat, +l: Nat, +xid: U32, +cs: Sh.Code, +open: List<&2, Va.Open>, +vs: Tr.Tree<Sx.Ty>, +ve: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +r_cs: List<&2, Sx.Block>, +f0: Sx.Fun,
  +hcs: {CodeOk(cs, True{}) == True{} : Bool}, +hne: {Bool.not(Nat.is_eq(Mo.Cases.len(cs), 0n)) == True{} : Bool},
  +fl: {N.fits(32n, l) == True{} : Bool}, +fna: {N.fits(32n, Nat.add(1n+l, Mo.Cases.len(cs))) == True{} : Bool},
  +fr_l: {N.fits(32n, Nat.add(l, 1n+Mo.Cases.len(cs))) == True{} : Bool}, +fblk: {N.fits(32n, blk) == True{} : Bool},
  +hblk: {Nat.is_lt(blk, l) == True{} : Bool}, +hturned: {Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>},
  +hve: {Tr.Tree.get(Sx.Ty, ve, xid) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {Va.Walk.go(r_cs, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{xid, U.U(l), Tt.Cases.list(cs, 0, U.U(l))}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Va.Walk.go(r_cs, Some{Va.Walk{Con{Va.Open.choice{U.U(l), Mo.Range(Mo.Cases.len(cs), 1n+l), ve}, open}, None{}, ve, Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), ve), Va.Edges.from(U.U(blk), Mo.Range(1n+Mo.Cases.len(cs), l), es)}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>}:
  +tm : Sx.Term = Sx.Term.switch{xid, U.U(l), Tt.Cases.list(cs, 0, U.U(l))}
  +f0c : {N.fits(32n, Nat.add(0n, Mo.Cases.len(cs))) == True{} : Bool} = N.fits.le(32n, Mo.Cases.len(cs), Nat.add(1n+l, Mo.Cases.len(cs)), Mo.nat.add.le.r(1n+l, Mo.Cases.len(cs)), fna)
  +hdist_n : {Va.Numbers.are_distinct(Va.Case.numbers(Tt.Cases.list(cs, 0, U.U(l)))) == True{} : Bool} =
    Equal.trans(Bool, Va.Numbers.are_distinct(Va.Case.numbers(Tt.Cases.list(cs, 0, U.U(l)))), Va.Numbers.are_distinct(Mo.Range(Mo.Cases.len(cs), 0n)), True{},
      Equal.cong(List<&2, U32>, Bool, xs => Va.Numbers.are_distinct(xs), Va.Case.numbers(Tt.Cases.list(cs, 0, U.U(l))), Mo.Range(Mo.Cases.len(cs), 0n), cases.numbers.range(cs, 0n, U.U(l), hcs)),
      Mo.numbers.distinct.range(Mo.Cases.len(cs), 0n, f0c))
  +htgts : {Va.Term.targets(tm) == Mo.Range(1n+Mo.Cases.len(cs), l) : List<&2, U32>} =
    Equal.trans(List<&2, U32>, Va.Numbers.once(Con{U.U(l), Va.Case.targets(Tt.Cases.list(cs, 0, U.U(l)))}),
      Va.Numbers.once(Mo.Range(1n+Mo.Cases.len(cs), l)), Mo.Range(1n+Mo.Cases.len(cs), l),
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => Va.Numbers.once(Con{U.U(l), xs}), Va.Case.targets(Tt.Cases.list(cs, 0, U.U(l))), Mo.Range(Mo.Cases.len(cs), 1n+l), cases.targets.range(cs, 0, l, hcs)),
      Mo.numbers.once.range(1n+Mo.Cases.len(cs), l, fr_l))
  +hdist_t = Mo.numbers.distinct.range(1n+Mo.Cases.len(cs), l, fr_l)
  +hn1 = Mo.range.not.one(Mo.Cases.len(cs), l, hne)
  +hnelb = Mo.u32.ne.of.gt(l, blk, fl, fblk, hblk)
  +hwout : {Va.Numbers.without([U.U(l)], Mo.Range(1n+Mo.Cases.len(cs), l)) == Mo.Range(Mo.Cases.len(cs), 1n+l) : List<&2, U32>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(l), U.U(l)), True{}, Mo.u32.eq.refl(U.U(l))) :
      {Va.Numbers.con(_, U.U(l), Va.Numbers.less(Mo.Range(Mo.Cases.len(cs), 1n+l), U.U(l))) == Mo.Range(Mo.Cases.len(cs), 1n+l) : List<&2, U32>};
     Mo.numbers.less.range(Mo.Cases.len(cs), 1n+l, l, Rw.nat.lt.succ(l), fna))
  +op_cs : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Mo.Range(Mo.Cases.len(cs), 1n+l), ve}, open}
  +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), ve)
  +es1 = Va.Edges.from(U.U(blk), Mo.Range(1n+Mo.Cases.len(cs), l), es)
  +hend : {Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, tm, Tt.Ty.void()) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>} =
    (%Equal.sym(Bool, Va.Numbers.are_distinct(Va.Case.numbers(Tt.Cases.list(cs, 0, U.U(l)))), True{}, hdist_n) :
      {Bool.pick(Maybe<&2, Va.Walk>, Bool.and(_, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Va.Ty.is_word(c), Tr.Tree.get(Sx.Ty, ve, xid)))),
         Va.Walk.done(Va.Term.end(open, tm, Sx.Merge.selection{U.U(l)}, U.U(blk), ve), Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Va.Term.targets(tm)), None{}) ==
       Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, ve, xid), Some{Tt.Ty.word()}, hve) :
      {Bool.pick(Maybe<&2, Va.Walk>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Va.Ty.is_word(c), _)),
         Va.Walk.done(Va.Term.end(open, tm, Sx.Merge.selection{U.U(l)}, U.U(blk), ve), Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Va.Term.targets(tm)), None{}) ==
       Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Va.Edge>, Va.Open.turned(open), None{}, hturned) :
      {Va.Walk.done(Va.Term.end.if(_, open, tm, Sx.Merge.selection{U.U(l)}, U.U(blk), ve), Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Va.Term.targets(tm)) ==
       Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(List<&2, U32>, Va.Term.targets(tm), Mo.Range(1n+Mo.Cases.len(cs), l), htgts) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(Va.Numbers.are_distinct(_), Bool.not(Va.Numbers.is_one_at_most(_))), Bool.not(U32.is_eq(U.U(l), U.U(blk)))),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], _), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, _) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, Va.Numbers.are_distinct(Mo.Range(1n+Mo.Cases.len(cs), l)), True{}, hdist_t) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Bool.and(_, Bool.not(Va.Numbers.is_one_at_most(Mo.Range(1n+Mo.Cases.len(cs), l)))), Bool.not(U32.is_eq(U.U(l), U.U(blk)))),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], Mo.Range(1n+Mo.Cases.len(cs), l)), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Mo.Range(1n+Mo.Cases.len(cs), l)) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, Bool.not(Va.Numbers.is_one_at_most(Mo.Range(1n+Mo.Cases.len(cs), l))), True{}, hn1) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.and(_, Bool.not(U32.is_eq(U.U(l), U.U(blk)))),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], Mo.Range(1n+Mo.Cases.len(cs), l)), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Mo.Range(1n+Mo.Cases.len(cs), l)) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(l), U.U(blk)), False{}, hnelb) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>, Bool.not(_),
         Some{Va.Ended{Con{Va.Open.choice{U.U(l), Va.Numbers.without([U.U(l)], Mo.Range(1n+Mo.Cases.len(cs), l)), ve}, open}, None{}}}, None{}),
         Va.Walk{open, None{}, vs, ends, es}, U.U(blk), ve, Mo.Range(1n+Mo.Cases.len(cs), l)) == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(List<&2, U32>, Va.Numbers.without([U.U(l)], Mo.Range(1n+Mo.Cases.len(cs), l)), Mo.Range(Mo.Cases.len(cs), 1n+l), hwout) :
      {Some{Va.Walk{Con{Va.Open.choice{U.U(l), _, ve}, open}, None{}, ve, ends1, es1}} == Some{Va.Walk{op_cs, None{}, ve, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
  Equal.cong(Maybe<&2, Va.Walk>, Maybe<&2, Va.Walk>, mw => Va.Walk.go(r_cs, mw, False{}, Known0(f0), 0, Tt.Ty.void()),
    Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, tm, Tt.Ty.void()),
    Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, hend)

def WalkPre(is_case: Bool, c: Sh.Code, n: Nat, m: U32, j: Nat, tail: Tt.Tail, blk: Nat, open: List<&2, Va.Open>, out_next: Maybe<&2, U32>, vs_sw: Tr.Tree<Sx.Ty>) -> Data:
  match is_case:
    case False{}:
      K.P2({Nat.is_lt(blk, n) == True{} : Bool}, TailValid(tail, open, out_next))
    case True{}:
      K.P2({Nat.is_le(Nat.add(1n+j, Mo.Cases.len(c)), n) == True{} : Bool},
      K.P2({U32.is_eq(m, 278) == False{} : Bool}, BaseVs(vs_sw)))

def walk.code(c: Sh.Code, is_case: Bool, +n: Nat, +m: U32, +j: Nat, +tail: Tt.Tail, +rest: List<&2, Sx.Block>,
  +blk: Nat, +open: List<&2, Va.Open>, +out_next: Maybe<&2, U32>, +vs: Tr.Tree<Sx.Ty>, +vs_sw: Tr.Tree<Sx.Ty>,
  +ends: Tr.Tree<Tr.Tree<Sx.Ty>>, +es: List<&2, Va.Edge>, +f0: Sx.Fun,
  +hc: {CodeOk(c, is_case) == True{} : Bool}, +h121: {Nat.is_le(279n, n) == True{} : Bool},
  +fh: {N.fits(32n, Nat.add(n, Mo.Code.size(c))) == True{} : Bool}, +ook: Mo.OpenOk(open, n),
  +bv: BaseVs(vs), +he: {Va.Edges.to(es, 278) == Nil{} : List<&2, U32>},
  pre: WalkPre(is_case, c, n, m, j, tail, blk, open, out_next, vs_sw)) ->
  WalkGoal(is_case, c, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0):
  match c is_case hc fh pre:
    case Sh.Code.end{} False{} _ _ Tuple{_, tv}:
      walk.from_body.tail(U.U(blk), tail, rest, open, out_next, vs, ends, es, f0,
        K.p2.fst({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, Mo.AllLt(Va.Open.loop_exits(open), n), ook), tv, bv, he)
    case Sh.Code.end{} True{} _ _ _:
      (vs, (ends, (es, (bv, (he, {==})))))
    case Sh.Code.set{+v, +e, +d} False{} +hs +fh0 Tuple{+hblk, +tv}:
      +hv = K.and.l(U32.is_lt(v, 88), Bool.and(ExpOk(e), CodeOk(d, False{})), hs)
      +hed = K.and.r(U32.is_lt(v, 88), Bool.and(ExpOk(e), CodeOk(d, False{})), hs)
      +he_ok = K.and.l(ExpOk(e), CodeOk(d, False{}), hed)
      +hd = K.and.r(ExpOk(e), CodeOk(d, False{}), hed)
      +ne = Nat.add(n, Mo.Exp.size(e))
      +fhd : {N.fits(32n, Nat.add(ne, Mo.Code.size(d))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(ne, Mo.Code.size(d)), Nat.add(n, Nat.add(Mo.Exp.size(e), Mo.Code.size(d))), K.add.assoc(n, Mo.Exp.size(e), Mo.Code.size(d))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fne = N.fits.le(32n, ne, Nat.add(ne, Mo.Code.size(d)), K.le.add(ne, Mo.Code.size(d)), fhd)
      +h120_n = K.le.trans(278n, 279n, n, {==}, h121)
      +ve = Mo.VsTree.exp(e, n, vs)
      +bve = base.vs.exp(e, n, vs, fne, h120_n, bv)
      +body_d = Tt.Code.body(d, Go.Ids(), U.U(ne), tail)
      +blks_d = Tt.Code.blocks(d, Go.Ids(), U.U(ne), m, U.U(j), tail, rest)
      +eq1 : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.set{v, e, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.set{v, e, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
              Walk.from_body(U.U(blk), body_d, blks_d, open, ve, ends, es, f0) : Maybe<&2, Va.Walk>} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(ne), Mo.exp.next.size(e, n)) :
          {Walk.from_body(U.U(blk), Tt.Tail.exp(e, Go.Ids(), U.U(n), Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(Go.Ids(), v), Tt.Exp.id(e, Go.Ids(), U.U(n)), False{}}, Tt.Code.body(d, Go.Ids(), _, tail))),
             Tt.Code.blocks(d, Go.Ids(), _, m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
           Walk.from_body(U.U(blk), body_d, blks_d, open, ve, ends, es, f0) : Maybe<&2, Va.Walk>};
         Equal.trans(Maybe<&2, Va.Walk>,
           Walk.from_body(U.U(blk), Tt.Tail.exp(e, Go.Ids(), U.U(n), Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(Go.Ids(), v), Tt.Exp.id(e, Go.Ids(), U.U(n)), False{}}, body_d)), blks_d, open, vs, ends, es, f0),
           Walk.from_body(U.U(blk), Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(Go.Ids(), v), Tt.Exp.id(e, Go.Ids(), U.U(n)), False{}}, body_d), blks_d, open, ve, ends, es, f0),
           Walk.from_body(U.U(blk), body_d, blks_d, open, ve, ends, es, f0),
           walk.from_body.exp(U.U(blk), e, n, Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(Go.Ids(), v), Tt.Exp.id(e, Go.Ids(), U.U(n)), False{}}, body_d), blks_d, open, vs, ends, es, f0, he_ok, fne, h120_n, bv),
           walk.from_body.store.var(U.U(blk), Sh.Ids.var(Go.Ids(), v), Tt.Exp.id(e, Go.Ids(), U.U(n)), body_d, blks_d, open, ve, ends, es, f0, base.vs.var(ve, v, hv, bve), vs.exp.id(e, n, vs, he_ok, bv))))
      %Equal.sym(Maybe<&2, Va.Walk>,
        Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.set{v, e, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.set{v, e, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
        Walk.from_body(U.U(blk), body_d, blks_d, open, ve, ends, es, f0), eq1) : WalkRes(rest, open, out_next, f0, _)
      walk.code(d, False{}, ne, m, j, tail, rest, blk, open, out_next, ve, vs_sw, ends, es, f0,
        hd, K.le.trans(279n, n, ne, h121, K.le.add(n, Mo.Exp.size(e))), fhd, Mo.open.ok.mono(open, n, ne, K.le.add(n, Mo.Exp.size(e)), ook),
        bve, he, (K.lt.le.lt(blk, n, ne, hblk, K.le.add(n, Mo.Exp.size(e))), tv))
    case Sh.Code.put{+b, +i, +e, +d} False{} +hp +fh0 Tuple{+hblk, +tv}:
      +hb = K.and.l(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{}))), hp)
      +hied = K.and.r(U32.is_lt(b, 4), Bool.and(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{}))), hp)
      +hi = K.and.l(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{})), hied)
      +hed = K.and.r(ExpOk(i), Bool.and(ExpOk(e), CodeOk(d, False{})), hied)
      +he_ok = K.and.l(ExpOk(e), CodeOk(d, False{}), hed)
      +hd = K.and.r(ExpOk(e), CodeOk(d, False{}), hed)
      +ni = Nat.add(n, Mo.Exp.size(i))
      +p = Nat.add(ni, Mo.Exp.size(e))
      +eq_d : {Nat.add(1n+p, Mo.Code.size(d)) == Nat.add(n, Nat.add(Mo.Exp.size(i), Nat.add(Mo.Exp.size(e), 1n+Mo.Code.size(d)))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(p, Mo.Code.size(d)), Nat.add(p, 1n+Mo.Code.size(d)), Nat.add(n, Nat.add(Mo.Exp.size(i), Nat.add(Mo.Exp.size(e), 1n+Mo.Code.size(d)))),
          Equal.sym(Nat, Nat.add(p, 1n+Mo.Code.size(d)), 1n+Nat.add(p, Mo.Code.size(d)), K.add.succ(p, Mo.Code.size(d))),
          Equal.trans(Nat, Nat.add(Nat.add(ni, Mo.Exp.size(e)), 1n+Mo.Code.size(d)), Nat.add(ni, Nat.add(Mo.Exp.size(e), 1n+Mo.Code.size(d))),
            Nat.add(n, Nat.add(Mo.Exp.size(i), Nat.add(Mo.Exp.size(e), 1n+Mo.Code.size(d)))),
            K.add.assoc(ni, Mo.Exp.size(e), 1n+Mo.Code.size(d)), K.add.assoc(n, Mo.Exp.size(i), Nat.add(Mo.Exp.size(e), 1n+Mo.Code.size(d)))))
      +fhd : {N.fits(32n, Nat.add(1n+p, Mo.Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(1n+p, Mo.Code.size(d)), Nat.add(n, Nat.add(Mo.Exp.size(i), Nat.add(Mo.Exp.size(e), 1n+Mo.Code.size(d)))), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fp1 = N.fits.le(32n, 1n+p, Nat.add(1n+p, Mo.Code.size(d)), K.le.add(1n+p, Mo.Code.size(d)), fhd)
      +fp = N.fits.le(32n, p, 1n+p, K.le.succ(p, p, K.le.refl(p)), fp1)
      +fni = N.fits.le(32n, ni, p, K.le.add(ni, Mo.Exp.size(e)), fp)
      +h120_n = K.le.trans(278n, 279n, n, {==}, h121)
      +h120_ni = K.le.trans(278n, n, ni, h120_n, K.le.add(n, Mo.Exp.size(i)))
      +h120_p = K.le.trans(278n, ni, p, h120_ni, K.le.add(ni, Mo.Exp.size(e)))
      +vi = Mo.VsTree.exp(i, n, vs)
      +bvi = base.vs.exp(i, n, vs, fni, h120_n, bv)
      +ve = Mo.VsTree.exp(e, ni, vi)
      +bve = base.vs.exp(e, ni, vi, fp, h120_ni, bvi)
      +vp = Tr.Tree.set(Sx.Ty, ve, U.U(p), Tt.Ty.to_word())
      +bvp = base.vs.set(ve, p, Tt.Ty.to_word(), fp, h120_p, bve)
      +ki = Exp.id_nat(i, n)
      +hki = exp.id.lt(i, n, hi, h120_n)
      +fki = N.fits.le(32n, ki, ni, K.lt.weak(ki, ni, hki), fni)
      +hi_ve : {Tr.Tree.get(Sx.Ty, ve, Tt.Exp.id(i, Go.Ids(), U.U(n))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        (%Equal.sym(U32, Tt.Exp.id(i, Go.Ids(), U.U(n)), U.U(ki), exp.id.nat(i, n)) : {Tr.Tree.get(Sx.Ty, ve, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, ve, U.U(ki)), Tr.Tree.get(Sx.Ty, vi, U.U(ki)), Some{Tt.Ty.word()},
           Mo.vs.exp.below(e, ni, vi, ki, fp, fki, hki),
           (%exp.id.nat(i, n) : {Tr.Tree.get(Sx.Ty, vi, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; vs.exp.id(i, n, vs, hi, bv))))
      +ke = Exp.id_nat(e, ni)
      +hke = exp.id.lt(e, ni, he_ok, h120_ni)
      +fke = N.fits.le(32n, ke, p, K.lt.weak(ke, p, hke), fp)
      +he_vp : {Tr.Tree.get(Sx.Ty, vp, Tt.Exp.id(e, Go.Ids(), U.U(ni))) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>} =
        (%Equal.sym(U32, Tt.Exp.id(e, Go.Ids(), U.U(ni)), U.U(ke), exp.id.nat(e, ni)) : {Tr.Tree.get(Sx.Ty, vp, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>};
         Equal.trans(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vp, U.U(ke)), Tr.Tree.get(Sx.Ty, ve, U.U(ke)), Some{Tt.Ty.word()},
           T.other(Sx.Ty, U.U(ke), U.U(p), Tt.Ty.to_word(), ve, Mo.u32.ne.of.lt(ke, p, fke, fp, hke)),
           (%exp.id.nat(e, ni) : {Tr.Tree.get(Sx.Ty, ve, _) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}; vs.exp.id(e, ni, vi, he_ok, bvi))))
      +body_d = Tt.Code.body(d, Go.Ids(), U.U(1n+p), tail)
      +blks_d = Tt.Code.blocks(d, Go.Ids(), U.U(1n+p), m, U.U(j), tail, rest)
      +b_st = Tt.Tail.con(Sx.Ins.store{U.U(p), Tt.Exp.id(e, Go.Ids(), U.U(ni)), True{}}, body_d)
      +b_pl = Tt.Tail.con(Tt.Place.ins(b, Tt.Exp.id(i, Go.Ids(), U.U(n)), Go.Ids(), U.U(p)), b_st)
      +b_e = Tt.Tail.exp(e, Go.Ids(), U.U(ni), b_pl)
      +eq1 : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.put{b, i, e, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.put{b, i, e, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
              Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0) : Maybe<&2, Va.Walk>} =
        (%Equal.sym(U32, Tt.Exp.next(i, U.U(n)), U.U(ni), Mo.exp.next.size(i, n)) :
          {Walk.from_body(U.U(blk), Tt.Tail.exp(i, Go.Ids(), U.U(n), Tt.Tail.exp(e, Go.Ids(), _,
             Tt.Tail.con(Tt.Place.ins(b, Tt.Exp.id(i, Go.Ids(), U.U(n)), Go.Ids(), Tt.Exp.next(e, _)),
               Tt.Tail.con(Sx.Ins.store{Tt.Exp.next(e, _), Tt.Exp.id(e, Go.Ids(), _), True{}}, Tt.Code.body(d, Go.Ids(), U32.inc(Tt.Exp.next(e, _)), tail))))),
             Tt.Code.blocks(d, Go.Ids(), U32.inc(Tt.Exp.next(e, _)), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
           Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0) : Maybe<&2, Va.Walk>};
         %Equal.sym(U32, Tt.Exp.next(e, U.U(ni)), U.U(p), Mo.exp.next.size(e, ni)) :
          {Walk.from_body(U.U(blk), Tt.Tail.exp(i, Go.Ids(), U.U(n), Tt.Tail.exp(e, Go.Ids(), U.U(ni),
             Tt.Tail.con(Tt.Place.ins(b, Tt.Exp.id(i, Go.Ids(), U.U(n)), Go.Ids(), _),
               Tt.Tail.con(Sx.Ins.store{_, Tt.Exp.id(e, Go.Ids(), U.U(ni)), True{}}, Tt.Code.body(d, Go.Ids(), U32.inc(_), tail))))),
             Tt.Code.blocks(d, Go.Ids(), U32.inc(_), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
           Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0) : Maybe<&2, Va.Walk>};
         Equal.trans(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), Tt.Tail.exp(i, Go.Ids(), U.U(n), b_e), blks_d, open, vs, ends, es, f0),
           Walk.from_body(U.U(blk), b_e, blks_d, open, vi, ends, es, f0), Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0),
           walk.from_body.exp(U.U(blk), i, n, b_e, blks_d, open, vs, ends, es, f0, hi, fni, h120_n, bv),
           Equal.trans(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), b_e, blks_d, open, vi, ends, es, f0),
             Walk.from_body(U.U(blk), b_pl, blks_d, open, ve, ends, es, f0), Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0),
             walk.from_body.exp(U.U(blk), e, ni, b_pl, blks_d, open, vi, ends, es, f0, he_ok, fp, h120_ni, bvi),
             Equal.trans(Maybe<&2, Va.Walk>, Walk.from_body(U.U(blk), b_pl, blks_d, open, ve, ends, es, f0),
               Walk.from_body(U.U(blk), b_st, blks_d, open, vp, ends, es, f0), Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0),
               walk.from_body.place(U.U(blk), b, Tt.Exp.id(i, Go.Ids(), U.U(n)), U.U(p), b_st, blks_d, open, ve, ends, es, f0, base.vs.buf(ve, b, hb, bve), base.vs.zero(ve, bve), hi_ve),
               walk.from_body.store.buf(U.U(blk), U.U(p), Tt.Exp.id(e, Go.Ids(), U.U(ni)), body_d, blks_d, open, vp, ends, es, f0, T.set(Sx.Ty, U.U(p), Tt.Ty.to_word(), ve), he_vp)))))
      +hn_p1 = K.le.trans(n, ni, 1n+p, K.le.add(n, Mo.Exp.size(i)), K.le.succ(ni, p, K.le.add(ni, Mo.Exp.size(e))))
      %Equal.sym(Maybe<&2, Va.Walk>,
        Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.put{b, i, e, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.put{b, i, e, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
        Walk.from_body(U.U(blk), body_d, blks_d, open, vp, ends, es, f0), eq1) : WalkRes(rest, open, out_next, f0, _)
      walk.code(d, False{}, 1n+p, m, j, tail, rest, blk, open, out_next, vp, vs_sw, ends, es, f0,
        hd, K.le.trans(279n, n, 1n+p, h121, hn_p1), fhd, Mo.open.ok.mono(open, n, 1n+p, hn_p1, ook), bvp, he, (K.lt.le.lt(blk, n, 1n+p, hblk, hn_p1), tv))
    case Sh.Code.if{+e, +a, +b, +d} False{} +hi +fh0 Tuple{+hblk, +tv}:
      +he_ok = K.and.l(ExpOk(e), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{}))), hi)
      +habd = K.and.r(ExpOk(e), Bool.and(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{}))), hi)
      +ha = K.and.l(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{})), habd)
      +hbd = K.and.r(CodeOk(a, False{}), Bool.and(CodeOk(b, False{}), CodeOk(d, False{})), habd)
      +hb = K.and.l(CodeOk(b, False{}), CodeOk(d, False{}), hbd)
      +hd = K.and.r(CodeOk(b, False{}), CodeOk(d, False{}), hbd)
      +l = Nat.add(n, Mo.Exp.size(e))
      +na : Nat = 4n+l
      +nb = Nat.add(na, Mo.Code.size(a))
      +nd = Nat.add(nb, Mo.Code.size(b))
      +s_abd = Nat.add(Mo.Code.size(a), Nat.add(Mo.Code.size(b), Mo.Code.size(d)))
      +eq_d : {Nat.add(nd, Mo.Code.size(d)) == Nat.add(n, Nat.add(Mo.Exp.size(e), 4n+s_abd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(nb, Mo.Code.size(b)), Mo.Code.size(d)), Nat.add(nb, Nat.add(Mo.Code.size(b), Mo.Code.size(d))), Nat.add(n, Nat.add(Mo.Exp.size(e), 4n+s_abd)),
          K.add.assoc(nb, Mo.Code.size(b), Mo.Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(4n+l, Mo.Code.size(a)), Nat.add(Mo.Code.size(b), Mo.Code.size(d))), 4n+Nat.add(l, s_abd), Nat.add(n, Nat.add(Mo.Exp.size(e), 4n+s_abd)),
            K.add.assoc(4n+l, Mo.Code.size(a), Nat.add(Mo.Code.size(b), Mo.Code.size(d))),
            Equal.trans(Nat, 4n+Nat.add(l, s_abd), Nat.add(l, 4n+s_abd), Nat.add(n, Nat.add(Mo.Exp.size(e), 4n+s_abd)),
              Equal.sym(Nat, Nat.add(l, 4n+s_abd), 4n+Nat.add(l, s_abd), Mo.nat.add4.l(l, s_abd)), K.add.assoc(n, Mo.Exp.size(e), 4n+s_abd))))
      +fhd : {N.fits(32n, Nat.add(nd, Mo.Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Mo.Code.size(d)), Nat.add(n, Nat.add(Mo.Exp.size(e), 4n+s_abd)), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fnd = N.fits.le(32n, nd, Nat.add(nd, Mo.Code.size(d)), K.le.add(nd, Mo.Code.size(d)), fhd)
      +fnb = N.fits.le(32n, nb, nd, K.le.add(nb, Mo.Code.size(b)), fnd)
      +fna = N.fits.le(32n, na, nb, K.le.add(na, Mo.Code.size(a)), fnb)
      +fl3 = N.fits.le(32n, 3n+l, na, K.le.succ(3n+l, 3n+l, K.le.refl(3n+l)), fna)
      +fl2 = N.fits.le(32n, 2n+l, 3n+l, K.le.succ(2n+l, 2n+l, K.le.refl(2n+l)), fl3)
      +fl1 = N.fits.le(32n, 1n+l, 2n+l, K.le.succ(1n+l, 1n+l, K.le.refl(1n+l)), fl2)
      +fl = N.fits.le(32n, l, 1n+l, K.le.succ(l, l, K.le.refl(l)), fl1)
      +fblk = N.fits.le(32n, blk, l, K.lt.weak(blk, l, K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Mo.Exp.size(e)))), fl)
      +h120_n = K.le.trans(278n, 279n, n, {==}, h121)
      +h121_l = K.le.trans(279n, n, l, h121, K.le.add(n, Mo.Exp.size(e)))
      +h120_l = K.le.trans(278n, 279n, l, {==}, h121_l)
      +h120_l3 = K.le.succ(278n, 2n+l, K.le.succ(278n, 1n+l, K.le.succ(278n, l, h120_l)))
      +h121_na = K.le.succ(279n, 3n+l, K.le.succ(279n, 2n+l, K.le.succ(279n, 1n+l, K.le.succ(279n, l, h121_l))))
      +h121_nb = K.le.trans(279n, na, nb, h121_na, K.le.add(na, Mo.Code.size(a)))
      +h121_nd = K.le.trans(279n, nb, nd, h121_nb, K.le.add(nb, Mo.Code.size(b)))
      +ve = Mo.VsTree.exp(e, n, vs)
      +bve = base.vs.exp(e, n, vs, fl, h120_n, bv)
      +v3 = Tr.Tree.set(Sx.Ty, ve, U.U(3n+l), Tt.Ty.bool())
      +bv3 = base.vs.set(ve, 3n+l, Tt.Ty.bool(), fl3, h120_l3, bve)
      +bd_blk = Tt.Tail.block(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail))
      +blks_d = Tt.Code.blocks(d, Go.Ids(), U.U(nd), m, U.U(j), tail, rest)
      +r_d : List<&2, Sx.Block> = Con{bd_blk, blks_d}
      +bb_blk = Tt.Tail.block(U.U(2n+l), Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U.U(l))))
      +blks_b = Tt.Code.blocks(b, Go.Ids(), U.U(nb), m, U.U(j), Tt.Tail.goto(U.U(l)), r_d)
      +r_b : List<&2, Sx.Block> = Con{bb_blk, blks_b}
      +ba_blk = Tt.Tail.block(U.U(1n+l), Tt.Code.body(a, Go.Ids(), U.U(na), Tt.Tail.goto(U.U(l))))
      +blks_a = Tt.Code.blocks(a, Go.Ids(), U.U(na), m, U.U(j), Tt.Tail.goto(U.U(l)), r_b)
      +r_a : List<&2, Sx.Block> = Con{ba_blk, blks_a}
      +op_2 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), [U.U(1n+l), U.U(2n+l)], v3}, open}
      +op_1 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), [U.U(2n+l)], v3}, open}
      +op_0 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Nil{}, v3}, open}
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), v3)
      +es1 : List<&2, Va.Edge> = Con{Va.Edge{U.U(blk), U.U(1n+l)}, Con{Va.Edge{U.U(blk), U.U(2n+l)}, es}}
      +he1 = edges.to.add(U.U(blk), U.U(1n+l), Con{Va.Edge{U.U(blk), U.U(2n+l)}, es}, Mo.u32.ne.of.gt(1n+l, 278n, fl1, {==}, K.lt.le.lt(278n, l, 1n+l, K.le.lt(278n, l, h121_l), K.le.succ(l, l, K.le.refl(l)))),
        edges.to.add(U.U(blk), U.U(2n+l), es, Mo.u32.ne.of.gt(2n+l, 278n, fl2, {==}, K.lt.le.lt(278n, l, 2n+l, K.le.lt(278n, l, h121_l), K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))))), he))
      +el = Mo.exp.next.size(e, n)
      +enb : {Tt.Code.next(a, U32.add(U.U(l), 4)) == U.U(nb) : U32} =
        Equal.trans(U32, Tt.Code.next(a, U32.add(U.U(l), 4)), Tt.Code.next(a, U.U(na)), U.U(nb),
          Equal.cong(U32, U32, z => Tt.Code.next(a, z), U32.add(U.U(l), 4), U.U(na), Mo.u32.add4(l)), Mo.code.next.size(a, na))
      +end_e : {Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))) == U.U(nd) : U32} =
        Equal.trans(U32, Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))), Tt.Code.next(b, U.U(nb)), U.U(nd),
          Equal.cong(U32, U32, z => Tt.Code.next(b, z), Tt.Code.next(a, U32.add(U.U(l), 4)), U.U(nb), enb), Mo.code.next.size(b, nb))
      +eq_blks : {Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest) == r_a : List<&2, Sx.Block>} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) :
          {Con{Tt.Tail.block(U32.add(_, 1), Tt.Code.body(a, Go.Ids(), U32.add(_, 4), Tt.Tail.goto(_))),
             Tt.Code.blocks(a, Go.Ids(), U32.add(_, 4), m, U.U(j), Tt.Tail.goto(_),
               Con{Tt.Tail.block(U32.add(_, 2), Tt.Code.body(b, Go.Ids(), Tt.Code.next(a, U32.add(_, 4)), Tt.Tail.goto(_))),
                 Tt.Code.blocks(b, Go.Ids(), Tt.Code.next(a, U32.add(_, 4)), m, U.U(j), Tt.Tail.goto(_),
                   Con{Tt.Tail.block(_, Tt.Code.body(d, Go.Ids(), Tt.Code.next(b, Tt.Code.next(a, U32.add(_, 4))), tail)),
                     Tt.Code.blocks(d, Go.Ids(), Tt.Code.next(b, Tt.Code.next(a, U32.add(_, 4))), m, U.U(j), tail, rest)})})} == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Code.next(b, Tt.Code.next(a, U32.add(U.U(l), 4))), U.U(nd), end_e) :
          {Con{Tt.Tail.block(U32.add(U.U(l), 1), Tt.Code.body(a, Go.Ids(), U32.add(U.U(l), 4), Tt.Tail.goto(U.U(l)))),
             Tt.Code.blocks(a, Go.Ids(), U32.add(U.U(l), 4), m, U.U(j), Tt.Tail.goto(U.U(l)),
               Con{Tt.Tail.block(U32.add(U.U(l), 2), Tt.Code.body(b, Go.Ids(), Tt.Code.next(a, U32.add(U.U(l), 4)), Tt.Tail.goto(U.U(l)))),
                 Tt.Code.blocks(b, Go.Ids(), Tt.Code.next(a, U32.add(U.U(l), 4)), m, U.U(j), Tt.Tail.goto(U.U(l)),
                   Con{Tt.Tail.block(U.U(l), Tt.Code.body(d, Go.Ids(), _, tail)), Tt.Code.blocks(d, Go.Ids(), _, m, U.U(j), tail, rest)})})} == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Code.next(a, U32.add(U.U(l), 4)), U.U(nb), enb) :
          {Con{Tt.Tail.block(U32.add(U.U(l), 1), Tt.Code.body(a, Go.Ids(), U32.add(U.U(l), 4), Tt.Tail.goto(U.U(l)))),
             Tt.Code.blocks(a, Go.Ids(), U32.add(U.U(l), 4), m, U.U(j), Tt.Tail.goto(U.U(l)),
               Con{Tt.Tail.block(U32.add(U.U(l), 2), Tt.Code.body(b, Go.Ids(), _, Tt.Tail.goto(U.U(l)))),
                 Tt.Code.blocks(b, Go.Ids(), _, m, U.U(j), Tt.Tail.goto(U.U(l)), r_d)})} == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, U32.add(U.U(l), 4), U.U(na), Mo.u32.add4(l)) :
          {Con{Tt.Tail.block(U32.add(U.U(l), 1), Tt.Code.body(a, Go.Ids(), _, Tt.Tail.goto(U.U(l)))),
             Tt.Code.blocks(a, Go.Ids(), _, m, U.U(j), Tt.Tail.goto(U.U(l)),
               Con{Tt.Tail.block(U32.add(U.U(l), 2), Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U.U(l)))), blks_b})} == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, U32.add(U.U(l), 2), U.U(2n+l), Mo.u32.add2(l)) :
          {Con{Tt.Tail.block(U32.add(U.U(l), 1), Tt.Code.body(a, Go.Ids(), U.U(na), Tt.Tail.goto(U.U(l)))),
             Tt.Code.blocks(a, Go.Ids(), U.U(na), m, U.U(j), Tt.Tail.goto(U.U(l)), Con{Tt.Tail.block(_, Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U.U(l)))), blks_b})} == r_a : List<&2, Sx.Block>};
         %Equal.sym(U32, U32.add(U.U(l), 1), U.U(1n+l), Mo.u32.add1(l)) :
          {Con{Tt.Tail.block(_, Tt.Code.body(a, Go.Ids(), U.U(na), Tt.Tail.goto(U.U(l)))), blks_a} == r_a : List<&2, Sx.Block>}; {==})
      +eq_body : {Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail) ==
                  Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]),
                          Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}} : Tt.Tail} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) :
          {Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U32.add(_, 3))]), Sx.Merge.selection{_}, Sx.Term.cond{U32.add(_, 3), U32.add(_, 1), U32.add(_, 2)}} ==
           Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}} : Tt.Tail};
         %Equal.sym(U32, U32.add(U.U(l), 3), U.U(3n+l), Mo.u32.add3(l)) :
          {Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), _)]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{_, U32.add(U.U(l), 1), U32.add(U.U(l), 2)}} ==
           Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}} : Tt.Tail};
         %Equal.sym(U32, U32.add(U.U(l), 2), U.U(2n+l), Mo.u32.add2(l)) :
          {Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U32.add(U.U(l), 1), _}} ==
           Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}} : Tt.Tail};
         %Equal.sym(U32, U32.add(U.U(l), 1), U.U(1n+l), Mo.u32.add1(l)) :
          {Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), _, U.U(2n+l)}} ==
           Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}} : Tt.Tail}; {==})
      +hbt : {Va.Block.types(Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), True{}, False{}, vs, Known0(f0), 0) == Some{v3} : Maybe<&2, Tr.Tree<Sx.Ty>>} =
        Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>,
          Va.Block.types(Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), True{}, False{}, vs, Known0(f0), 0),
          Va.Block.types([Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))], True{}, False{}, ve, Known0(f0), 0), Some{v3},
          block.types.exp(e, n, [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))], vs, f0, he_ok, fl, h120_n, bv),
          block.types.test(Tt.Exp.id(e, Go.Ids(), U.U(n)), U.U(3n+l), Nil{}, ve, f0, vs.exp.id(e, n, vs, he_ok, bv), base.vs.zero(ve, bve)))
      +eq_step0 : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
                   Walk.from_body(U.U(1n+l), Tt.Code.body(a, Go.Ids(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0) : Maybe<&2, Va.Walk>} =
        Equal.trans(Maybe<&2, Va.Walk>,
          Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
          Va.Walk.go(r_a, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
          Walk.from_body(U.U(1n+l), Tt.Code.body(a, Go.Ids(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
          Equal.trans(Maybe<&2, Va.Walk>,
            Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
            Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}}, r_a, open, vs, ends, es, f0),
            Va.Walk.go(r_a, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{v3}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
            Equal.trans(Maybe<&2, Va.Walk>,
              Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
              Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}},
                Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
              Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}}, r_a, open, vs, ends, es, f0),
              Equal.cong(Tt.Tail, Maybe<&2, Va.Walk>, bd => Walk.from_body(U.U(blk), bd, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
                Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail), Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}}, eq_body),
              Equal.cong(List<&2, Sx.Block>, Maybe<&2, Va.Walk>, bs => Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}}, bs, open, vs, ends, es, f0),
                Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), r_a, eq_blks)),
            Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
              mvs => Va.Walk.go(r_a, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.cond{U.U(3n+l), U.U(1n+l), U.U(2n+l)}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
              Va.Block.types(Tt.Exp.ins(e, Go.Ids(), U.U(n), [Tt.Test.ins(Tt.Exp.id(e, Go.Ids(), U.U(n)), Go.Ids(), U.U(3n+l))]), True{}, False{}, vs, Known0(f0), 0), Some{v3}, hbt)),
          walk.if.head(blk, l, open, vs, v3, ends, es, blks_a, f0, fl, fl1, fl2, fblk, K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Mo.Exp.size(e))),
            Mo.open.ok.mono(open, n, l, K.le.add(n, Mo.Exp.size(e)), ook), T.set(Sx.Ty, U.U(3n+l), Tt.Ty.bool(), ve), Tt.Code.body(a, Go.Ids(), U.U(na), Tt.Tail.goto(U.U(l)))))
      +ra_res = walk.code(a, False{}, na, m, j, Tt.Tail.goto(U.U(l)), r_b, 1n+l, op_1, None{}, v3, vs_sw, ends1, es1, f0,
        ha, h121_na, fnb, ({==}, Mo.all.lt.mono(Va.Open.loop_exits(open), n, na, K.le.trans(n, l, na, K.le.add(n, Mo.Exp.size(e)), K.le.succ(l, 3n+l, K.le.succ(l, 2n+l, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l)))))), K.p2.snd({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, Mo.AllLt(Va.Open.loop_exits(open), n), ook))),
        bv3, he1, (K.lt.succ(1n+l, 3n+l, K.lt.succ(1n+l, 2n+l, Rw.nat.lt.succ(1n+l))), tail.valid.choice(l, [U.U(2n+l)], v3, open, fl, K.le.lt(278n, l, h121_l))))
      walk.res.bind(r_b, op_1, None{}, f0, Walk.from_body(U.U(1n+l), Tt.Code.body(a, Go.Ids(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0)),
        ra_res,
        +vs_a => +ends_a => +es_a => +bv_a => +he_a => +eq_a =>
          +eq_b_in : {Va.Walk.go(r_b, Some{Va.Walk{op_1, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
                      Walk.from_body(U.U(2n+l), Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0) : Maybe<&2, Va.Walk>} =
            walk.step.begin(U.U(2n+l), Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_1, None{}, vs_a, ends_a, es_a, op_0, v3, f0,
              (%Equal.sym(Bool, U32.is_eq(U.U(2n+l), U.U(2n+l)), True{}, Mo.u32.eq.refl(U.U(2n+l))) :
                {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, False{}), Some{Va.Begun{Con{Va.Open.choice{U.U(l), Va.Numbers.con(_, U.U(2n+l), Nil{}), v3}, open}, v3}},
                   Bool.pick(Maybe<&2, Va.Begun>, False{}, Some{Va.Begun{open, v3}}, None{})) == Some{Va.Begun{op_0, v3}} : Maybe<&2, Va.Begun>}; {==}))
          +rb_res = walk.code(b, False{}, nb, m, j, Tt.Tail.goto(U.U(l)), r_d, 2n+l, op_0, None{}, v3, vs_sw, ends_a, es_a, f0,
            hb, h121_nb, fnd, ({==}, Mo.all.lt.mono(Va.Open.loop_exits(open), n, nb, K.le.trans(n, na, nb, K.le.trans(n, l, na, K.le.add(n, Mo.Exp.size(e)), K.le.succ(l, 3n+l, K.le.succ(l, 2n+l, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l)))))), K.le.add(na, Mo.Code.size(a))), K.p2.snd({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, Mo.AllLt(Va.Open.loop_exits(open), n), ook))),
            bv3, he_a, (K.lt.le.lt(2n+l, na, nb, K.lt.succ(2n+l, 3n+l, Rw.nat.lt.succ(2n+l)), K.le.add(na, Mo.Code.size(a))), tail.valid.choice(l, Nil{}, v3, open, fl, K.le.lt(278n, l, h121_l))))
          walk.res.bind(r_d, op_0, None{}, f0, Walk.from_body(U.U(2n+l), Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
            WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0)),
            rb_res,
            +vs_b => +ends_b => +es_b => +bv_b => +he_b => +eq_b =>
              +eq_d_in : {Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
                          Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0) : Maybe<&2, Va.Walk>} =
                walk.step.begin(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, op_0, None{}, vs_b, ends_b, es_b, open, v3, f0,
                  (%Equal.sym(Bool, U32.is_eq(U.U(l), U.U(l)), True{}, Mo.u32.eq.refl(U.U(l))) :
                    {Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{open, v3}}, None{}) == Some{Va.Begun{open, v3}} : Maybe<&2, Va.Begun>}; {==}))
              +eq_all : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
                         Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0) : Maybe<&2, Va.Walk>} =
                Equal.trans(Maybe<&2, Va.Walk>,
                  Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
                  Walk.from_body(U.U(1n+l), Tt.Code.body(a, Go.Ids(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
                  Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0),
                  eq_step0,
                  Equal.trans(Maybe<&2, Va.Walk>,
                    Walk.from_body(U.U(1n+l), Tt.Code.body(a, Go.Ids(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
                    Walk.from_body(U.U(2n+l), Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
                    Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0),
                    Equal.trans(Maybe<&2, Va.Walk>,
                      Walk.from_body(U.U(1n+l), Tt.Code.body(a, Go.Ids(), U.U(na), Tt.Tail.goto(U.U(l))), blks_a, op_1, v3, ends1, es1, f0),
                      Va.Walk.go(r_b, Some{Va.Walk{op_1, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                      Walk.from_body(U.U(2n+l), Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
                      eq_a, eq_b_in),
                    Equal.trans(Maybe<&2, Va.Walk>,
                      Walk.from_body(U.U(2n+l), Tt.Code.body(b, Go.Ids(), U.U(nb), Tt.Tail.goto(U.U(l))), blks_b, op_0, v3, ends_a, es_a, f0),
                      Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                      Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0),
                      eq_b, eq_d_in)))
              +hl_nd = K.lt.le.lt(l, na, nd, K.lt.succ(l, 3n+l, K.lt.succ(l, 2n+l, K.lt.succ(l, 1n+l, Rw.nat.lt.succ(l)))), K.le.trans(na, nb, nd, K.le.add(na, Mo.Code.size(a)), K.le.add(nb, Mo.Code.size(b))))
              %Equal.sym(Maybe<&2, Va.Walk>,
                Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.if{e, a, b, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
                Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, v3, ends_b, es_b, f0), eq_all) : WalkRes(rest, open, out_next, f0, _)
              walk.code(d, False{}, nd, m, j, tail, rest, l, open, out_next, v3, vs_sw, ends_b, es_b, f0,
                hd, h121_nd, fhd, Mo.open.ok.mono(open, n, nd, K.le.trans(n, l, nd, K.le.add(n, Mo.Exp.size(e)), K.lt.weak(l, nd, hl_nd)), ook), bv3, he_b, (hl_nd, tv))))
    case Sh.Code.switch{+e, +cs, +d} False{} +hsw +fh0 Tuple{+hblk, +tv}:
      +he_ok = K.and.l(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Mo.Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{}))), hsw)
      +h1 = K.and.r(ExpOk(e), Bool.and(Bool.not(Nat.is_eq(Mo.Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{}))), hsw)
      +hne = K.and.l(Bool.not(Nat.is_eq(Mo.Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{})), h1)
      +hcd = K.and.r(Bool.not(Nat.is_eq(Mo.Cases.len(cs), 0n)), Bool.and(CodeOk(cs, True{}), CodeOk(d, False{})), h1)
      +hcs = K.and.l(CodeOk(cs, True{}), CodeOk(d, False{}), hcd)
      +hd = K.and.r(CodeOk(cs, True{}), CodeOk(d, False{}), hcd)
      +l = Nat.add(n, Mo.Exp.size(e))
      +na = Nat.add(1n+l, Mo.Cases.len(cs))
      +nd = Nat.add(na, Mo.Code.size(cs))
      +s_cd = Nat.add(Mo.Cases.len(cs), Nat.add(Mo.Code.size(cs), Mo.Code.size(d)))
      +eq_d : {Nat.add(nd, Mo.Code.size(d)) == Nat.add(n, Nat.add(Mo.Exp.size(e), 1n+s_cd)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(na, Mo.Code.size(cs)), Mo.Code.size(d)), Nat.add(na, Nat.add(Mo.Code.size(cs), Mo.Code.size(d))), Nat.add(n, Nat.add(Mo.Exp.size(e), 1n+s_cd)),
          K.add.assoc(na, Mo.Code.size(cs), Mo.Code.size(d)),
          Equal.trans(Nat, Nat.add(Nat.add(1n+l, Mo.Cases.len(cs)), Nat.add(Mo.Code.size(cs), Mo.Code.size(d))), 1n+Nat.add(l, s_cd), Nat.add(n, Nat.add(Mo.Exp.size(e), 1n+s_cd)),
            K.add.assoc(1n+l, Mo.Cases.len(cs), Nat.add(Mo.Code.size(cs), Mo.Code.size(d))),
            Equal.trans(Nat, 1n+Nat.add(l, s_cd), Nat.add(l, 1n+s_cd), Nat.add(n, Nat.add(Mo.Exp.size(e), 1n+s_cd)),
              Equal.sym(Nat, Nat.add(l, 1n+s_cd), 1n+Nat.add(l, s_cd), K.add.succ(l, s_cd)), K.add.assoc(n, Mo.Exp.size(e), 1n+s_cd))))
      +fhd : {N.fits(32n, Nat.add(nd, Mo.Code.size(d))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(nd, Mo.Code.size(d)), Nat.add(n, Nat.add(Mo.Exp.size(e), 1n+s_cd)), eq_d) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fnd = N.fits.le(32n, nd, Nat.add(nd, Mo.Code.size(d)), K.le.add(nd, Mo.Code.size(d)), fhd)
      +fna = N.fits.le(32n, na, nd, K.le.add(na, Mo.Code.size(cs)), fnd)
      +fl1 = N.fits.le(32n, 1n+l, na, K.le.add(1n+l, Mo.Cases.len(cs)), fna)
      +fl = N.fits.le(32n, l, 1n+l, K.le.succ(l, l, K.le.refl(l)), fl1)
      +fblk = N.fits.le(32n, blk, l, K.lt.weak(blk, l, K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Mo.Exp.size(e)))), fl)
      +h120_n = K.le.trans(278n, 279n, n, {==}, h121)
      +h121_l = K.le.trans(279n, n, l, h121, K.le.add(n, Mo.Exp.size(e)))
      +h121_na = K.le.trans(279n, l, na, h121_l, K.le.succ(l, Nat.add(l, Mo.Cases.len(cs)), K.le.add(l, Mo.Cases.len(cs))))
      +h121_nd = K.le.trans(279n, na, nd, h121_na, K.le.add(na, Mo.Code.size(cs)))
      +ve = Mo.VsTree.exp(e, n, vs)
      +bve = base.vs.exp(e, n, vs, fl, h120_n, bv)
      +bd_blk = Tt.Tail.block(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail))
      +blks_d = Tt.Code.blocks(d, Go.Ids(), U.U(nd), m, U.U(j), tail, rest)
      +r_d : List<&2, Sx.Block> = Con{bd_blk, blks_d}
      +r_cs = Tt.Code.blocks(cs, Go.Ids(), U.U(na), U.U(l), U.U(l), tail, r_d)
      +op_cs : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Mo.Range(Mo.Cases.len(cs), 1n+l), ve}, open}
      +op_0 : List<&2, Va.Open> = Con{Va.Open.choice{U.U(l), Nil{}, ve}, open}
      +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends, U.U(blk), ve)
      +es1 = Va.Edges.from(U.U(blk), Mo.Range(1n+Mo.Cases.len(cs), l), es)
      +fr_l : {N.fits(32n, Nat.add(l, 1n+Mo.Cases.len(cs))) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(l, 1n+Mo.Cases.len(cs)), na, K.add.succ(l, Mo.Cases.len(cs))) : {N.fits(32n, _) == True{} : Bool}; fna)
      +he1 = edges.to.range(1n+Mo.Cases.len(cs), U.U(blk), l, es, fr_l, K.le.lt(278n, l, h121_l), he)
      +el = Mo.exp.next.size(e, n)
      +ena : {Tt.Cases.count(cs, U32.inc(U.U(l))) == U.U(na) : U32} = Mo.cases.count.len(cs, 1n+l)
      +end_e : {Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))) == U.U(nd) : U32} =
        Equal.trans(U32, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))), Tt.Code.next(cs, U.U(na)), U.U(nd),
          Equal.cong(U32, U32, z => Tt.Code.next(cs, z), Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(na), ena), Mo.code.next.size(cs, na))
      +eq_blks : {Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest) == r_cs : List<&2, Sx.Block>} =
        (%Equal.sym(U32, Tt.Exp.next(e, U.U(n)), U.U(l), el) :
          {Tt.Code.blocks(cs, Go.Ids(), Tt.Cases.count(cs, U32.inc(_)), _, _, tail,
             Con{Tt.Tail.block(_, Tt.Code.body(d, Go.Ids(), Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(_))), tail)),
                 Tt.Code.blocks(d, Go.Ids(), Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(_))), m, U.U(j), tail, rest)}) == r_cs : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Code.next(cs, Tt.Cases.count(cs, U32.inc(U.U(l)))), U.U(nd), end_e) :
          {Tt.Code.blocks(cs, Go.Ids(), Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(l), U.U(l), tail,
             Con{Tt.Tail.block(U.U(l), Tt.Code.body(d, Go.Ids(), _, tail)), Tt.Code.blocks(d, Go.Ids(), _, m, U.U(j), tail, rest)}) == r_cs : List<&2, Sx.Block>};
         %Equal.sym(U32, Tt.Cases.count(cs, U32.inc(U.U(l))), U.U(na), ena) :
          {Tt.Code.blocks(cs, Go.Ids(), _, U.U(l), U.U(l), tail, r_d) == r_cs : List<&2, Sx.Block>}; {==})
      +eq_step0 : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
                   Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()) : Maybe<&2, Va.Walk>} =
        Equal.trans(Maybe<&2, Va.Walk>,
          Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
          Va.Walk.go(r_cs, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Go.Ids(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
          Equal.trans(Maybe<&2, Va.Walk>,
            Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
            Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), Nil{}), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Go.Ids(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}}, r_cs, open, vs, ends, es, f0),
            Va.Walk.go(r_cs, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, Some{ve}, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Go.Ids(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
            Equal.trans(Maybe<&2, Va.Walk>,
              Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
              Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), Nil{}), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Go.Ids(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}},
                Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
              Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), Nil{}), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Go.Ids(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}}, r_cs, open, vs, ends, es, f0),
              Equal.cong(U32, Maybe<&2, Va.Walk>, z => Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), Nil{}), Sx.Merge.selection{z}, Sx.Term.switch{Tt.Exp.id(e, Go.Ids(), U.U(n)), z, Tt.Cases.list(cs, 0, z)}},
                Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0), Tt.Exp.next(e, U.U(n)), U.U(l), el),
              Equal.cong(List<&2, Sx.Block>, Maybe<&2, Va.Walk>, bs => Walk.from_body(U.U(blk), Tt.Tail{Tt.Exp.ins(e, Go.Ids(), U.U(n), Nil{}), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Go.Ids(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}}, bs, open, vs, ends, es, f0),
                Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), r_cs, eq_blks)),
            Equal.cong(Maybe<&2, Tr.Tree<Sx.Ty>>, Maybe<&2, Va.Walk>,
              mvs => Va.Walk.go(r_cs, Va.Walk.end(Va.Walk{open, None{}, vs, ends, es}, open, mvs, U.U(blk), Sx.Merge.selection{U.U(l)}, Sx.Term.switch{Tt.Exp.id(e, Go.Ids(), U.U(n)), U.U(l), Tt.Cases.list(cs, 0, U.U(l))}, Tt.Ty.void()), False{}, Known0(f0), 0, Tt.Ty.void()),
              Va.Block.types(Tt.Exp.ins(e, Go.Ids(), U.U(n), Nil{}), True{}, False{}, vs, Known0(f0), 0), Some{ve},
              block.types.exp(e, n, Nil{}, vs, f0, he_ok, fl, h120_n, bv))),
          walk.switch.head(blk, l, Tt.Exp.id(e, Go.Ids(), U.U(n)), cs, open, vs, ve, ends, es, r_cs, f0, hcs, hne, fl, fna, fr_l, fblk,
            K.lt.le.lt(blk, n, l, hblk, K.le.add(n, Mo.Exp.size(e))), K.p2.fst({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, Mo.AllLt(Va.Open.loop_exits(open), n), ook),
            vs.exp.id(e, n, vs, he_ok, bv)))
      +rcs_res = walk.code(cs, True{}, na, U.U(l), l, tail, r_d, blk, open, None{}, ve, ve, ends1, es1, f0,
        hcs, h121_na, fnd, Mo.open.ok.mono(open, n, na, K.le.trans(n, l, na, K.le.add(n, Mo.Exp.size(e)), K.le.succ(l, Nat.add(l, Mo.Cases.len(cs)), K.le.add(l, Mo.Cases.len(cs)))), ook),
        bve, he1, (K.le.refl(na), (Mo.u32.ne.of.gt(l, 278n, fl, {==}, K.le.lt(278n, l, h121_l)), bve)))
      walk.res.bind(r_d, op_0, None{}, f0, Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
        WalkRes(rest, open, out_next, f0, Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0)),
        rcs_res,
        +vs_cs => +ends_cs => +es_cs => +bv_cs => +he_cs => +eq_cs =>
          +eq_d_in : {Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_cs, ends_cs, es_cs}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
                      Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0) : Maybe<&2, Va.Walk>} =
            walk.step.begin(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, op_0, None{}, vs_cs, ends_cs, es_cs, open, ve, f0,
              (%Equal.sym(Bool, U32.is_eq(U.U(l), U.U(l)), True{}, Mo.u32.eq.refl(U.U(l))) :
                {Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{open, ve}}, None{}) == Some{Va.Begun{open, ve}} : Maybe<&2, Va.Begun>}; {==}))
          +eq_all : {Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0) ==
                     Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0) : Maybe<&2, Va.Walk>} =
            Equal.trans(Maybe<&2, Va.Walk>,
              Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
              Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
              Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0),
              eq_step0,
              Equal.trans(Maybe<&2, Va.Walk>,
                Va.Walk.go(r_cs, Some{Va.Walk{op_cs, None{}, ve, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                Va.Walk.go(r_d, Some{Va.Walk{op_0, None{}, vs_cs, ends_cs, es_cs}}, False{}, Known0(f0), 0, Tt.Ty.void()),
                Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0),
                eq_cs, eq_d_in))
          +hl_nd = K.lt.le.lt(l, na, nd, K.le.lt(l, na, K.le.add(1n+l, Mo.Cases.len(cs))), K.le.add(na, Mo.Code.size(cs)))
          %Equal.sym(Maybe<&2, Va.Walk>,
            Walk.from_body(U.U(blk), Tt.Code.body(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), tail), Tt.Code.blocks(Sh.Code.switch{e, cs, d}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), open, vs, ends, es, f0),
            Walk.from_body(U.U(l), Tt.Code.body(d, Go.Ids(), U.U(nd), tail), blks_d, open, ve, ends_cs, es_cs, f0), eq_all) : WalkRes(rest, open, out_next, f0, _)
          walk.code(d, False{}, nd, m, j, tail, rest, l, open, out_next, ve, vs_sw, ends_cs, es_cs, f0,
            hd, h121_nd, fhd, Mo.open.ok.mono(open, n, nd, K.le.trans(n, l, nd, K.le.add(n, Mo.Exp.size(e)), K.lt.weak(l, nd, hl_nd)), ook), bve, he_cs, (hl_nd, tv)))
    case Sh.Code.case{+a, +cs} True{} +hca +fh0 Tuple{+hj0, +p_rest}:
      +hm_ne = K.p2.fst({U32.is_eq(m, 278) == False{} : Bool}, BaseVs(vs_sw), p_rest)
      +bv_sw = K.p2.snd({U32.is_eq(m, 278) == False{} : Bool}, BaseVs(vs_sw), p_rest)
      +ha = K.and.l(CodeOk(a, False{}), CodeOk(cs, True{}), hca)
      +hcs = K.and.r(CodeOk(a, False{}), CodeOk(cs, True{}), hca)
      +na = Nat.add(n, Mo.Code.size(a))
      +fh_cs : {N.fits(32n, Nat.add(na, Mo.Code.size(cs))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(na, Mo.Code.size(cs)), Nat.add(n, Nat.add(Mo.Code.size(a), Mo.Code.size(cs))), K.add.assoc(n, Mo.Code.size(a), Mo.Code.size(cs))) : {N.fits(32n, _) == True{} : Bool}; fh0)
      +fna = N.fits.le(32n, na, Nat.add(na, Mo.Code.size(cs)), K.le.add(na, Mo.Code.size(cs)), fh_cs)
      +fn = N.fits.le(32n, n, na, K.le.add(n, Mo.Code.size(a)), fna)
      +hj1 : {Nat.is_le(Nat.add(2n+j, Mo.Cases.len(cs)), n) == True{} : Bool} = (%K.add.succ(1n+j, Mo.Cases.len(cs)) : {Nat.is_le(_, n) == True{} : Bool}; hj0)
      +hj1_lt : {Nat.is_lt(1n+j, n) == True{} : Bool} = K.le.lt(1n+j, n, K.le.trans(2n+j, Nat.add(2n+j, Mo.Cases.len(cs)), n, K.le.add(2n+j, Mo.Cases.len(cs)), hj1))
      +fj_end = N.fits.le(32n, Nat.add(2n+j, Mo.Cases.len(cs)), n, hj1, fn)
      +op_in : List<&2, Va.Open> = Con{Va.Open.choice{m, Con{U.U(1n+j), Mo.Range(Mo.Cases.len(cs), 2n+j)}, vs_sw}, open}
      +op_a : List<&2, Va.Open> = Con{Va.Open.choice{m, Mo.Range(Mo.Cases.len(cs), 2n+j), vs_sw}, open}
      +op_0 : List<&2, Va.Open> = Con{Va.Open.choice{m, Nil{}, vs_sw}, open}
      +r_cs = Tt.Code.blocks(cs, Go.Ids(), U.U(na), m, U.U(1n+j), tail, rest)
      +blks_a = Tt.Code.blocks(a, Go.Ids(), U.U(n), m, U.U(j), Tt.Tail.goto(m), r_cs)
      +eq_blks : {Tt.Code.blocks(Sh.Code.case{a, cs}, Go.Ids(), U.U(n), m, U.U(j), tail, rest) ==
                  Con{Tt.Tail.block(U.U(1n+j), Tt.Code.body(a, Go.Ids(), U.U(n), Tt.Tail.goto(m))), blks_a} : List<&2, Sx.Block>} =
        Equal.cong(U32, List<&2, Sx.Block>, z => Con{Tt.Tail.block(U.U(1n+j), Tt.Code.body(a, Go.Ids(), U.U(n), Tt.Tail.goto(m))),
          Tt.Code.blocks(a, Go.Ids(), U.U(n), m, U.U(j), Tt.Tail.goto(m), Tt.Code.blocks(cs, Go.Ids(), z, m, U.U(1n+j), tail, rest))},
          Tt.Code.next(a, U.U(n)), U.U(na), Mo.code.next.size(a, n))
      +eq_beg : {Va.Walk.begin(Va.Walk{op_in, None{}, vs, ends, es}, U.U(1n+j)) == Some{Va.Begun{op_a, vs_sw}} : Maybe<&2, Va.Begun>} =
        (%Equal.sym(Bool, U32.is_eq(U.U(1n+j), U.U(1n+j)), True{}, Mo.u32.eq.refl(U.U(1n+j))) :
          {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, Va.Numbers.has(Mo.Range(Mo.Cases.len(cs), 2n+j), U.U(1n+j))),
             Some{Va.Begun{Con{Va.Open.choice{m, Va.Numbers.con(_, U.U(1n+j), Va.Numbers.less(Mo.Range(Mo.Cases.len(cs), 2n+j), U.U(1n+j))), vs_sw}, open}, vs_sw}},
             Bool.pick(Maybe<&2, Va.Begun>, False{}, Some{Va.Begun{open, vs_sw}}, None{})) == Some{Va.Begun{op_a, vs_sw}} : Maybe<&2, Va.Begun>};
         %Equal.sym(List<&2, U32>, Va.Numbers.less(Mo.Range(Mo.Cases.len(cs), 2n+j), U.U(1n+j)), Mo.Range(Mo.Cases.len(cs), 2n+j),
            Mo.numbers.less.range(Mo.Cases.len(cs), 2n+j, 1n+j, Rw.nat.lt.succ(1n+j), fj_end)) :
          {Some{Va.Begun{Con{Va.Open.choice{m, _, vs_sw}, open}, vs_sw}} == Some{Va.Begun{op_a, vs_sw}} : Maybe<&2, Va.Begun>}; {==})
      +eq_a_in : {Va.Walk.go(Tt.Code.blocks(Sh.Code.case{a, cs}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
                  Walk.from_body(U.U(1n+j), Tt.Code.body(a, Go.Ids(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0) : Maybe<&2, Va.Walk>} =
        Equal.trans(Maybe<&2, Va.Walk>,
          Va.Walk.go(Tt.Code.blocks(Sh.Code.case{a, cs}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
          Va.Walk.go(Con{Tt.Tail.block(U.U(1n+j), Tt.Code.body(a, Go.Ids(), U.U(n), Tt.Tail.goto(m))), blks_a}, Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
          Walk.from_body(U.U(1n+j), Tt.Code.body(a, Go.Ids(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0),
          Equal.cong(List<&2, Sx.Block>, Maybe<&2, Va.Walk>, bs => Va.Walk.go(bs, Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
            Tt.Code.blocks(Sh.Code.case{a, cs}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), Con{Tt.Tail.block(U.U(1n+j), Tt.Code.body(a, Go.Ids(), U.U(n), Tt.Tail.goto(m))), blks_a}, eq_blks),
          walk.step.begin(U.U(1n+j), Tt.Code.body(a, Go.Ids(), U.U(n), Tt.Tail.goto(m)), blks_a, op_in, None{}, vs, ends, es, op_a, vs_sw, f0, eq_beg))
      +tv_a : TailValid(Tt.Tail.goto(m), op_a, None{}) =
        (hm_ne,
         (%Equal.sym(List<&2, U32>, Va.Numbers.without(Con{m, Va.Open.loop_exits(open)}, [m]), Nil{}, Mo.numbers.without.hd(m, Va.Open.loop_exits(open))) :
           {Bool.pick(Maybe<&2, Va.Ended>, Bool.and(Va.Numbers.is_one_at_most(_), True{}), Some{Va.Ended{op_a, List.head(&2, U32, _)}}, None{}) == Some{Va.Ended{op_a, None{}}} : Maybe<&2, Va.Ended>}; {==}))
      +ra_res = walk.code(a, False{}, n, m, j, Tt.Tail.goto(m), r_cs, 1n+j, op_a, None{}, vs_sw, vs_sw, ends, es, f0,
        ha, h121, fna, ({==}, K.p2.snd({Va.Open.turned(open) == None{} : Maybe<&2, Va.Edge>}, Mo.AllLt(Va.Open.loop_exits(open), n), ook)),
        bv_sw, he, (hj1_lt, tv_a))
      walk.res.bind(r_cs, op_a, None{}, f0, Walk.from_body(U.U(1n+j), Tt.Code.body(a, Go.Ids(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0),
        WalkRes(rest, op_0, None{}, f0, Va.Walk.go(Tt.Code.blocks(Sh.Code.case{a, cs}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void())),
        ra_res,
        +vs_a => +ends_a => +es_a => +bv_a => +he_a => +eq_a =>
          %Equal.sym(Maybe<&2, Va.Walk>,
            Va.Walk.go(Tt.Code.blocks(Sh.Code.case{a, cs}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
            Va.Walk.go(r_cs, Some{Va.Walk{op_a, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()),
            Equal.trans(Maybe<&2, Va.Walk>,
              Va.Walk.go(Tt.Code.blocks(Sh.Code.case{a, cs}, Go.Ids(), U.U(n), m, U.U(j), tail, rest), Some{Va.Walk{op_in, None{}, vs, ends, es}}, False{}, Known0(f0), 0, Tt.Ty.void()),
              Walk.from_body(U.U(1n+j), Tt.Code.body(a, Go.Ids(), U.U(n), Tt.Tail.goto(m)), blks_a, op_a, vs_sw, ends, es, f0),
              Va.Walk.go(r_cs, Some{Va.Walk{op_a, None{}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()), eq_a_in, eq_a)) :
            WalkRes(rest, op_0, None{}, f0, _)
          walk.code(cs, True{}, na, m, 1n+j, tail, rest, blk, open, None{}, vs_a, vs_sw, ends_a, es_a, f0,
            hcs, K.le.trans(279n, n, na, h121, K.le.add(n, Mo.Code.size(a))), fh_cs, Mo.open.ok.mono(open, n, na, K.le.add(n, Mo.Code.size(a)), ook),
            bv_a, he_a, (K.le.trans(Nat.add(2n+j, Mo.Cases.len(cs)), n, na, hj1, K.le.add(n, Mo.Code.size(a))), (hm_ne, bv_sw))))
    case Sh.Code.set{v, e, d} True{} h _ _:
      K.ff(WalkGoal(True{}, Sh.Code.set{v, e, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.put{b, i, e, d} True{} h _ _:
      K.ff(WalkGoal(True{}, Sh.Code.put{b, i, e, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.if{t, a, b, d} True{} h _ _:
      K.ff(WalkGoal(True{}, Sh.Code.if{t, a, b, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.switch{e, cs, d} True{} h _ _:
      K.ff(WalkGoal(True{}, Sh.Code.switch{e, cs, d}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)
    case Sh.Code.case{a, cs} False{} h _ _:
      K.ff(WalkGoal(False{}, Sh.Code.case{a, cs}, n, m, j, tail, rest, blk, open, out_next, vs, vs_sw, ends, es, f0), h)

def walk.loop.head.step(+h: Nat, +t: Sh.Exp, +vs_a: Tr.Tree<Sx.Ty>, +ends_a: Tr.Tree<Tr.Tree<Sx.Ty>>, +es_a: List<&2, Va.Edge>,
  +body_b: Tt.Tail, +blks_b: List<&2, Sx.Block>, +f0: Sx.Fun,
  +ht: {ExpOk(t) == True{} : Bool}, +h121: {Nat.is_le(279n, h) == True{} : Bool},
  +fh0: {N.fits(32n, h) == True{} : Bool}, +fh1: {N.fits(32n, 1n+h) == True{} : Bool}, +fh2: {N.fits(32n, 2n+h) == True{} : Bool}, +fh3: {N.fits(32n, 3n+h) == True{} : Bool},
  +fy: {N.fits(32n, Nat.add(4n+h, Mo.Exp.size(t))) == True{} : Bool}, +bv_a: BaseVs(vs_a)) ->
  {Va.Walk.go(Con{Tt.Loop.head(t, Go.Ids(), U.U(h)), Con{Tt.Tail.block(U.U(1n+h), body_b), blks_b}},
     Some{Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(U.U(1n+h), body_b, blks_b,
     [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, Tr.Tree.set(Sx.Ty, Mo.VsTree.exp(t, 4n+h, vs_a), U.U(Nat.add(4n+h, Mo.Exp.size(t))), Tt.Ty.bool()), False{}}],
     Tr.Tree.set(Sx.Ty, Mo.VsTree.exp(t, 4n+h, vs_a), U.U(Nat.add(4n+h, Mo.Exp.size(t))), Tt.Ty.bool()),
     Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_a, U.U(h), Tr.Tree.set(Sx.Ty, Mo.VsTree.exp(t, 4n+h, vs_a), U.U(Nat.add(4n+h, Mo.Exp.size(t))), Tt.Ty.bool())),
     Con{Va.Edge{U.U(h), U.U(1n+h)}, Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a}}, f0) : Maybe<&2, Va.Walk>}:
  +nt : Nat = 4n+h
  +y = Nat.add(nt, Mo.Exp.size(t))
  +vt = Mo.VsTree.exp(t, nt, vs_a)
  +h120_nt = K.le.trans(278n, h, nt, K.le.trans(278n, 279n, h, {==}, h121), K.le.succ(h, 3n+h, K.le.succ(h, 2n+h, K.le.succ(h, 1n+h, K.le.succ(h, h, K.le.refl(h))))))
  +bvt = base.vs.exp(t, nt, vs_a, fy, h120_nt, bv_a)
  +vy = Tr.Tree.set(Sx.Ty, vt, U.U(y), Tt.Ty.bool())
  +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_a, U.U(h), vy)
  +es1 : List<&2, Va.Edge> = Con{Va.Edge{U.U(h), U.U(1n+h)}, Con{Va.Edge{U.U(h), U.U(3n+h)}, es_a}}
  +op_in : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), [U.U(1n+h)], vy, False{}}]
  +op_b : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, False{}}]
  +r_b : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(1n+h), body_b), blks_b}
  +ey : {Tt.Exp.next(t, U32.add(U.U(h), 4)) == U.U(y) : U32} =
    Equal.trans(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), Tt.Exp.next(t, U.U(nt)), U.U(y),
      Equal.cong(U32, U32, z => Tt.Exp.next(t, z), U32.add(U.U(h), 4), U.U(nt), Mo.u32.add4(h)), Mo.exp.next.size(t, nt))
  +eq_lh : {Tt.Loop.head(t, Go.Ids(), U.U(h)) ==
            Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
              Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block} =
    (%Equal.sym(U32, Tt.Exp.next(t, U32.add(U.U(h), 4)), U.U(y), ey) :
      {Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U32.add(U.U(h), 4), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U32.add(U.U(h), 4)), Go.Ids(), _)]),
        Sx.Merge.loop{U32.add(U.U(h), 3), U32.add(U.U(h), 2)}, Sx.Term.cond{_, U32.add(U.U(h), 1), U32.add(U.U(h), 3)}} ==
       Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block};
     %Equal.sym(U32, U32.add(U.U(h), 4), U.U(nt), Mo.u32.add4(h)) :
      {Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), _, [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), _), Go.Ids(), U.U(y))]),
        Sx.Merge.loop{U32.add(U.U(h), 3), U32.add(U.U(h), 2)}, Sx.Term.cond{U.U(y), U32.add(U.U(h), 1), U32.add(U.U(h), 3)}} ==
       Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block};
     %Equal.sym(U32, U32.add(U.U(h), 3), U.U(3n+h), Mo.u32.add3(h)) :
      {Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
        Sx.Merge.loop{_, U32.add(U.U(h), 2)}, Sx.Term.cond{U.U(y), U32.add(U.U(h), 1), _}} ==
       Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block};
     %Equal.sym(U32, U32.add(U.U(h), 2), U.U(2n+h), Mo.u32.add2(h)) :
      {Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), _}, Sx.Term.cond{U.U(y), U32.add(U.U(h), 1), U.U(3n+h)}} ==
       Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block};
     %Equal.sym(U32, U32.add(U.U(h), 1), U.U(1n+h), Mo.u32.add1(h)) :
      {Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), _, U.U(3n+h)}} ==
       Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}} : Sx.Block}; {==})
  +hbt : {Va.Block.types(Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]), True{}, False{}, vs_a, Known0(f0), 0) == Some{vy} : Maybe<&2, Tr.Tree<Sx.Ty>>} =
    Equal.trans(Maybe<&2, Tr.Tree<Sx.Ty>>,
      Va.Block.types(Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]), True{}, False{}, vs_a, Known0(f0), 0),
      Va.Block.types([Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))], True{}, False{}, vt, Known0(f0), 0), Some{vy},
      block.types.exp(t, nt, [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))], vs_a, f0, ht, fy, h120_nt, bv_a),
      block.types.test(Tt.Exp.id(t, Go.Ids(), U.U(nt)), U.U(y), Nil{}, vt, f0, vs.exp.id(t, nt, vs_a, ht, bv_a), base.vs.zero(vt, bvt)))
  +hne02 = Mo.u32.ne.of.lt(h, 2n+h, fh0, fh2, K.lt.succ(h, 1n+h, Rw.nat.lt.succ(h)))
  +hne03 = Mo.u32.ne.of.lt(h, 3n+h, fh0, fh3, K.lt.succ(h, 2n+h, K.lt.succ(h, 1n+h, Rw.nat.lt.succ(h))))
  +hne23 = Mo.u32.ne.of.lt(2n+h, 3n+h, fh2, fh3, Rw.nat.lt.succ(2n+h))
  +hne13 = Mo.u32.ne.of.lt(1n+h, 3n+h, fh1, fh3, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h)))
  +hne12 = Mo.u32.ne.of.lt(1n+h, 2n+h, fh1, fh2, Rw.nat.lt.succ(1n+h))
  +hne31 = Mo.u32.ne.of.gt(3n+h, 1n+h, fh3, fh1, K.lt.succ(1n+h, 2n+h, Rw.nat.lt.succ(1n+h)))
  +hw0 : Va.Walk = Va.Walk{Nil{}, Some{U.U(h)}, vs_a, ends_a, es_a}
  +hstep : {Va.Walk.block(hw0, Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
              Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
            Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(h), U.U(h)), True{}, Mo.u32.eq.refl(U.U(h))) :
      {Maybe.bind(&2, Va.Begun, Va.Walk, Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{Nil{}, vs_a}}, None{}),
         g => Va.Begun.block(g, hw0, U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
           Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, False{}, Known0(f0), 0, Tt.Ty.void())) ==
       Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Tr.Tree<Sx.Ty>>, Va.Block.types(Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]), True{}, False{}, vs_a, Known0(f0), 0), Some{vy}, hbt) :
      {Va.Walk.end(hw0, Nil{}, _, U.U(h), Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, Tt.Ty.void()) ==
       Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Maybe<&2, Sx.Ty>, Tr.Tree.get(Sx.Ty, vy, U.U(y)), Some{Tt.Ty.bool()}, T.set(Sx.Ty, U.U(y), Tt.Ty.bool(), vt)) :
      {Bool.pick(Maybe<&2, Va.Walk>, Va.Maybe.holds(Maybe.map(&2, Sx.Ty, Bool, c => Va.Form.is_eq(Va.Ty.form(c), Va.Form{0, 1}), _)),
         Va.Walk.done(Va.Term.end(Nil{}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}, Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, U.U(h), vy), hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]), None{}) ==
       Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(h), U.U(2n+h)), False{}, hne02) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(3n, List.length(&2, U32, Con{U.U(3n+h), Va.Numbers.less(Con{U.U(2n+h), Va.Numbers.con(_, U.U(h), Nil{})}, U.U(3n+h))})), True{}), True{}),
                  Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(1n+h)), U.U(3n+h), Nil{})}))),
                  Va.Numbers.is_one_at_most(Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(2n+h), U.U(3n+h)), False{}, hne23) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(3n, List.length(&2, U32, Con{U.U(3n+h), Va.Numbers.con(_, U.U(2n+h), Va.Numbers.con(U32.is_eq(U.U(h), U.U(3n+h)), U.U(h), Nil{}))})), True{}), True{}),
                  Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(1n+h)), U.U(3n+h), Nil{})}))),
                  Va.Numbers.is_one_at_most(Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(h), U.U(3n+h)), False{}, hne03) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(3n, List.length(&2, U32, Con{U.U(3n+h), Con{U.U(2n+h), Va.Numbers.con(_, U.U(h), Nil{})}})), True{}), True{}),
                  Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(1n+h)), U.U(3n+h), Nil{})}))),
                  Va.Numbers.is_one_at_most(Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(3n+h), U.U(1n+h)), False{}, hne31) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Bool.and(Nat.is_eq(2n, List.length(&2, U32, Con{U.U(1n+h), Va.Numbers.con(_, U.U(3n+h), Nil{})})),
                  Va.Numbers.is_one_at_most(Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.without([U.U(3n+h), U.U(2n+h)], [U.U(1n+h), U.U(3n+h)]), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(1n+h), U.U(3n+h)), False{}, hne13) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Va.Numbers.is_one_at_most(Va.Numbers.less(Va.Numbers.con(_, U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(3n+h)), U.U(3n+h), Nil{})), U.U(2n+h))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.less(Va.Numbers.con(_, U.U(1n+h), Va.Numbers.con(U32.is_eq(U.U(3n+h), U.U(3n+h)), U.U(3n+h), Nil{})), U.U(2n+h)), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(3n+h), U.U(3n+h)), True{}, Mo.u32.eq.refl(U.U(3n+h))) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Va.Numbers.is_one_at_most(Va.Numbers.less(Con{U.U(1n+h), Va.Numbers.con(_, U.U(3n+h), Nil{})}, U.U(2n+h))),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.less(Con{U.U(1n+h), Va.Numbers.con(_, U.U(3n+h), Nil{})}, U.U(2n+h)), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(1n+h), U.U(2n+h)), False{}, hne12) :
      {Va.Walk.done(Bool.pick(Maybe<&2, Va.Ended>,
         Va.Numbers.is_one_at_most(Va.Numbers.con(_, U.U(1n+h), Nil{})),
         Some{Va.Ended{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.con(_, U.U(1n+h), Nil{}), vy, False{}}], None{}}}, None{}),
         hw0, U.U(h), vy, [U.U(1n+h), U.U(3n+h)]) == Some{Va.Walk{op_in, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
  +hbeg : {Va.Walk.begin(Va.Walk{op_in, None{}, vy, ends1, es1}, U.U(1n+h)) == Some{Va.Begun{op_b, vy}} : Maybe<&2, Va.Begun>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(1n+h), U.U(1n+h)), True{}, Mo.u32.eq.refl(U.U(1n+h))) :
      {Bool.pick(Maybe<&2, Va.Begun>, Bool.or(_, False{}), Some{Va.Begun{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Va.Numbers.con(_, U.U(1n+h), Nil{}), vy, False{}}], vy}}, None{}) == Some{Va.Begun{op_b, vy}} : Maybe<&2, Va.Begun>}; {==})
  Equal.trans(Maybe<&2, Va.Walk>,
    Va.Walk.go(Con{Tt.Loop.head(t, Go.Ids(), U.U(h)), r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()),
    Va.Walk.go(r_b, Some{Va.Walk{op_in, None{}, vy, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
    Walk.from_body(U.U(1n+h), body_b, blks_b, op_b, vy, ends1, es1, f0),
    Equal.trans(Maybe<&2, Va.Walk>,
      Va.Walk.go(Con{Tt.Loop.head(t, Go.Ids(), U.U(h)), r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()),
      Va.Walk.go(Con{Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
        Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}}, r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()),
      Va.Walk.go(r_b, Some{Va.Walk{op_in, None{}, vy, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
      Equal.cong(Sx.Block, Maybe<&2, Va.Walk>, blk => Va.Walk.go(Con{blk, r_b}, Some{hw0}, False{}, Known0(f0), 0, Tt.Ty.void()),
        Tt.Loop.head(t, Go.Ids(), U.U(h)),
        Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
          Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}}, eq_lh),
      Equal.cong(Maybe<&2, Va.Walk>, Maybe<&2, Va.Walk>, mw => Va.Walk.go(r_b, mw, False{}, Known0(f0), 0, Tt.Ty.void()),
        Va.Walk.block(hw0, Sx.Block{U.U(h), Nil{}, Tt.Exp.ins(t, Go.Ids(), U.U(nt), [Tt.Test.ins(Tt.Exp.id(t, Go.Ids(), U.U(nt)), Go.Ids(), U.U(y))]),
          Sx.Merge.loop{U.U(3n+h), U.U(2n+h)}, Sx.Term.cond{U.U(y), U.U(1n+h), U.U(3n+h)}}, False{}, Known0(f0), 0, Tt.Ty.void()),
        Some{Va.Walk{op_in, None{}, vy, ends1, es1}}, hstep)),
    walk.step.begin(U.U(1n+h), body_b, blks_b, op_in, None{}, vy, ends1, es1, op_b, vy, f0, hbeg))

def walk.loop.cont.step(+h: Nat, +vy: Tr.Tree<Sx.Ty>, +vs_b: Tr.Tree<Sx.Ty>, +ends_b: Tr.Tree<Tr.Tree<Sx.Ty>>, +es_b: List<&2, Va.Edge>,
  +body_c: Tt.Tail, +blks_c: List<&2, Sx.Block>, +f0: Sx.Fun) ->
  {Va.Walk.go(Con{Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), Con{Tt.Tail.block(U.U(3n+h), body_c), blks_c}},
     Some{Va.Walk{[Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, False{}}], None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()) ==
   Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_b, U.U(2n+h), vy), Con{Va.Edge{U.U(2n+h), U.U(h)}, es_b}, f0) : Maybe<&2, Va.Walk>}:
  +op_b : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, False{}}]
  +op_t : List<&2, Va.Open> = [Va.Open.loop{U.U(h), U.U(3n+h), U.U(2n+h), Nil{}, vy, True{}}]
  +ends1 = Tr.Tree.set(Tr.Tree<Sx.Ty>, ends_b, U.U(2n+h), vy)
  +es1 : List<&2, Va.Edge> = Con{Va.Edge{U.U(2n+h), U.U(h)}, es_b}
  +rc : List<&2, Sx.Block> = Con{Tt.Tail.block(U.U(3n+h), body_c), blks_c}
  +hstep : {Va.Walk.block(Va.Walk{op_b, None{}, vs_b, ends_b, es_b}, Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), False{}, Known0(f0), 0, Tt.Ty.void()) ==
            Some{Va.Walk{op_t, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(2n+h), U.U(2n+h)), True{}, Mo.u32.eq.refl(U.U(2n+h))) :
      {Maybe.bind(&2, Va.Begun, Va.Walk, Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{op_t, vy}}, None{}),
         g => Va.Begun.block(g, Va.Walk{op_b, None{}, vs_b, ends_b, es_b}, U.U(2n+h), Nil{}, Nil{}, Sx.Merge.none{}, Sx.Term.branch{U.U(h)}, False{}, Known0(f0), 0, Tt.Ty.void())) ==
       Some{Va.Walk{op_t, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>};
     %Equal.sym(Bool, U32.is_eq(U.U(h), U.U(h)), True{}, Mo.u32.eq.refl(U.U(h))) :
      {Some{Va.Walk{op_t, Bool.pick(Maybe<&2, U32>, _, None{}, Some{U.U(h)}), vy, ends1, es1}} == Some{Va.Walk{op_t, None{}, vy, ends1, es1}} : Maybe<&2, Va.Walk>}; {==})
  +hbeg : {Va.Walk.begin(Va.Walk{op_t, None{}, vy, ends1, es1}, U.U(3n+h)) == Some{Va.Begun{Nil{}, vy}} : Maybe<&2, Va.Begun>} =
    (%Equal.sym(Bool, U32.is_eq(U.U(3n+h), U.U(3n+h)), True{}, Mo.u32.eq.refl(U.U(3n+h))) :
      {Bool.pick(Maybe<&2, Va.Begun>, _, Some{Va.Begun{Nil{}, vy}}, None{}) == Some{Va.Begun{Nil{}, vy}} : Maybe<&2, Va.Begun>}; {==})
  Equal.trans(Maybe<&2, Va.Walk>,
    Va.Walk.go(Con{Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), rc}, Some{Va.Walk{op_b, None{}, vs_b, ends_b, es_b}}, False{}, Known0(f0), 0, Tt.Ty.void()),
    Va.Walk.go(rc, Some{Va.Walk{op_t, None{}, vy, ends1, es1}}, False{}, Known0(f0), 0, Tt.Ty.void()),
    Walk.from_body(U.U(3n+h), body_c, blks_c, Nil{}, vy, ends1, es1, f0),
    Equal.cong(Maybe<&2, Va.Walk>, Maybe<&2, Va.Walk>, mw => Va.Walk.go(rc, mw, False{}, Known0(f0), 0, Tt.Ty.void()),
      Va.Walk.block(Va.Walk{op_b, None{}, vs_b, ends_b, es_b}, Tt.Tail.block(U.U(2n+h), Tt.Tail.goto(U.U(h))), False{}, Known0(f0), 0, Tt.Ty.void()),
      Some{Va.Walk{op_t, None{}, vy, ends1, es1}}, hstep),
    walk.step.begin(U.U(3n+h), body_c, blks_c, op_t, None{}, vy, ends1, es1, Nil{}, vy, f0, hbeg))
