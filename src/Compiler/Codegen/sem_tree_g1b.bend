# compiler: tree cases (helper treeG1b) for sem_tree_main.bend
# =============================================================
#
# Case defs of stm.case.* (same statements), prefixed tg1b., for tree to paste in.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as Prf
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_tree_main.bend as STM
import ./sem_bit_root.bend as SBR
import ./sem_tree_exit.bend as STX
import ./sem_tree_eval.bend as STE
import ./sem_tree_g5s.bend as SG
import ./sem_tree_g2.bend as G2
import ../Machine/routines/unpack.bend as UP

# =============================================================================
# 1. Small lemmas
# =============================================================================

def tg1b.idx(n: Nat, i: Nat) -> Nat:
  match n:
    case 0n:
      i
    case 1n+p:
      tg1b.idx(p, 1n+i)

def tg1b.idx_succ(n: Nat, +i: Nat) -> {tg1b.idx(n, 1n+i) == 1n+tg1b.idx(n, i) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      tg1b.idx_succ(p, 1n+i)

def tg1b.idx_zero(+n: Nat) -> {tg1b.idx(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, tg1b.idx(p, 1n), 1n+tg1b.idx(p, 0n), 1n+p, tg1b.idx_succ(p, 0n),
        Equal.cong(Nat, Nat, z => 1n+z, tg1b.idx(p, 0n), p, tg1b.idx_zero(p)))

def tg1b.is_nil(xs: List<&2, Cg.Cg.Scrut>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def tg1b.scs_nil(ss: List<&2, STM.STM.Sc>, +e: {STM.stm.scs(ss) == Nil{} : List<&2, Cg.Cg.Scrut>}) -> {ss == Nil{} : List<&2, STM.STM.Sc>}:
  match ss:
    case Nil{}:
      {==}
    case Con{STM.STM.Sc{+s, +q, +v}, +rest}:
      K.bool.ff({Con{STM.STM.Sc{s, q, v}, rest} == Nil{} : List<&2, STM.STM.Sc>},
        Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg1b.is_nil(z), STM.stm.scs(Con{STM.STM.Sc{s, q, v}, rest}), Nil{}, e))

# the param n of xs: its root in ParamRts, its place in ArgsDrop, and its value fact
def tg1b.Split(+ds: List<&2, Bk.Def>, +st: Cr.Cir.State, +qm: U32, +xs: List<&2, El.Arg>, +i: Nat, +n: Nat) -> Type:
  &pre:List<&2, Hp.Rt> -> &q:Bk.Quan -> &v:Bk.Term -> &suf:List<&2, Hp.Rt> ->
    {SS.ParamRts.go(st, xs, i) == List.append(&2, Hp.Rt, pre, Con{Hp.Rt{Lg.St.reg(st, tg1b.idx(n, i)), 0n, v}, suf}) : List<&2, Hp.Rt>} &
    {SS.ArgsDrop(n, xs) == Con{El.Arg{q, v}, SS.ArgsDrop(1n+n, xs)} : List<&2, El.Arg>} &
    {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool} &
    {Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, tg1b.idx(n, i)), 1), 0)) == True{} : Bool}

def tg1b.split.cons(+ds: List<&2, Bk.Def>, +st: Cr.Cir.State, +qm: U32, +q: Bk.Quan, +v: Bk.Term, +rest: List<&2, El.Arg>, +i: Nat, +p: Nat,
  r: tg1b.Split(ds, st, qm, rest, 1n+i, p)) -> tg1b.Split(ds, st, qm, Con{El.Arg{q, v}, rest}, i, 1n+p):
  (+pre, r1) = r
  (+q2, r2) = r1
  (+v2, r3) = r2
  (+suf, r4) = r3
  (+e1, r5) = r4
  (+e2, r6) = r5
  (+e3, e4) = r6
  +hd : Hp.Rt = Hp.Rt{Lg.St.reg(st, i), 0n, v}
  (Con{hd, pre}, (q2, (v2, (suf,
    (Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{hd, z}, SS.ParamRts.go(st, rest, 1n+i),
      List.append(&2, Hp.Rt, pre, Con{Hp.Rt{Lg.St.reg(st, tg1b.idx(p, 1n+i)), 0n, v2}, suf}), e1),
     (e2, (e3, e4)))))))

def tg1b.split(+ds: List<&2, Bk.Def>, +st: Cr.Cir.State, xs: List<&2, El.Arg>, +qm: U32, +i: Nat, +n: Nat,
  +hl: {Nat.is_lt(n, List.length(&2, El.Arg, xs)) == True{} : Bool},
  +hm: {SS.ArgsMatchMask(ds, xs, qm, i) == True{} : Bool}) -> tg1b.Split(ds, st, qm, xs, i, n):
  match xs n:
    case Nil{} 0n:
      K.bool.ff(tg1b.Split(ds, st, qm, Nil{}, i, 0n), hl)
    case Nil{} 1n+p:
      K.bool.ff(tg1b.Split(ds, st, qm, Nil{}, i, 1n+p), hl)
    case Con{El.Arg{+q, +v}, +rest} 0n:
      +a = Bool.and(Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)),
        Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, v, False{})))
      +h1 = K.bool.and_l(a, SS.ArgsMatchMask(ds, rest, qm, 1n+i), hm)
      +hv = K.bool.and_r(Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)),
        Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, v, False{})), h1)
      +hbq = K.bool.and_l(Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)),
        Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, v, False{})), h1)
      (Nil{}, (q, (v, (SS.ParamRts.go(st, rest, 1n+i), ({==}, ({==}, (hv, hbq)))))))
    case Con{El.Arg{+q, +v}, +rest} 1n+p:
      +a = Bool.and(Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)),
        Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, v, False{})))
      +h2 = K.bool.and_r(a, SS.ArgsMatchMask(ds, rest, qm, 1n+i), hm)
      tg1b.split.cons(ds, st, qm, q, v, rest, i, p, tg1b.split(ds, st, rest, qm, 1n+i, p, hl, h2))

# projections of the expression precondition (ctx as a constructor)
def tg1b.sx_ep(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}) ->
  {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}:
  +p1 = SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs)
  +p2 = Nat.is_le(mr, nregs)
  +p3 = I.ImgOK.agree(x, m0, Lg.St.cells(st))
  +p4 = U32.is_le(307, Hp.Cx.im(x))
  +p5 = SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr)
  +p6 = SS.MemOk(x, st, st, L, bd)
  +p7 = SX.sx.VmF(x, meta, st)
  +h6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h5)
  +h3 = K.bool.and_l(p1 && p2 && p3, p4, h4)
  +h2 = K.bool.and_l(p1 && p2, p3, h3)
  K.bool.and_l(p1, p2, h2)

def tg1b.ep_po_cgh(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +sat: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +ep: STM.STM.EP<x, meta, nregs, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, cbody}, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs>) ->
  {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) &&
   SS.CgH(x, meta, nregs, st, L,
     List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []) == True{} : Bool}:
  match ep:
    case STM.STM.EP{_, _, _, _, _, +hpo, _, _, +hh}:
      K.bool.and_i(SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.CgH(x, meta, nregs, st, L,
        List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []), hpo, hh)

# =============================================================================
# 2. A node with no scrutinee takes the next param as a cell scrutinee
# =============================================================================

# the head fact that a child with the param next_p pushed as its cell scrutinee needs
def tg1b.or_elim(a: Bool, +b: Bool, -G: Type, +h: {a || b == True{} : Bool},
  f: {a == True{} : Bool} -> G, g: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(h)

def tg1b.sg_of(S: Bool, +ar: Nat, +np: Nat, +h: {S || Nat.is_le(ar, np) == True{} : Bool},
  +hlt: {Nat.is_lt(np, ar) == True{} : Bool}) -> {S == True{} : Bool}:
  match S:
    case True{}:
      {==}
    case False{}:
      SE.se.nat_lt_irrefl_of(np, ar, hlt, h)

def tg1b.rtinb_head(+c: U32, +d: Nat, +t: Bk.Term, +rest: List<&2, Hp.Rt>, +st: Cr.Cir.State) ->
  {STM.stm.RtInB(Con{Hp.Rt{c, d, t}, rest}, st, c) == True{} : Bool}:
  +cs = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c)
  K.bool.or_l(SE.se.Sub(cs, cs), STM.stm.RtInB(rest, st, c), SE.se.sub.refl(cs))

def tg1b.rtinb_app_r(xs: List<&2, Hp.Rt>, +ys: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32,
  +h: {STM.stm.RtInB(ys, st, c) == True{} : Bool}) -> {STM.stm.RtInB(List.append(&2, Hp.Rt, xs, ys), st, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{Hp.Rt{+c0, _, _}, +rest}:
      K.bool.or_r(SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)),
        STM.stm.RtInB(List.append(&2, Hp.Rt, rest, ys), st, c), tg1b.rtinb_app_r(rest, ys, st, c, h))

def tg1b.rtinb_app_l(xs: List<&2, Hp.Rt>, +ys: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32,
  +h: {STM.stm.RtInB(xs, st, c) == True{} : Bool}) -> {STM.stm.RtInB(List.append(&2, Hp.Rt, xs, ys), st, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({STM.stm.RtInB(ys, st, c) == True{} : Bool}, h)
    case Con{Hp.Rt{+c0, _, _}, +rest}:
      +S = SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0))
      +R2 = STM.stm.RtInB(List.append(&2, Hp.Rt, rest, ys), st, c)
      tg1b.or_elim(S, STM.stm.RtInB(rest, st, c), {S || R2 == True{} : Bool}, h,
        e => K.bool.or_l(S, R2, e),
        r => K.bool.or_r(S, R2, tg1b.rtinb_app_l(rest, ys, st, c, r)))

def tg1b.or_absorb(a: Bool, +c: Bool, +h: {a || (a || c) == True{} : Bool}) -> {a || c == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def tg1b.or_map(a: Bool, +b: Bool, +a2: Bool, +b2: Bool, +h: {a || b == True{} : Bool},
  f: {a == True{} : Bool} -> {a2 == True{} : Bool}, g: {b == True{} : Bool} -> {b2 == True{} : Bool}) ->
  {a2 || b2 == True{} : Bool}:
  match a:
    case True{}:
      K.bool.or_l(a2, b2, f({==}))
    case False{}:
      K.bool.or_r(a2, b2, g(h))

# the hooks of a push of param next_p under a node t: from the parent's Sg (0 scrutinees, the
# param's arg first), the child's head fact and its Sg (1 scrutinee); Ef mode carries over
def tg1b.HKa(+t: Bk.Term, +hb2: Bool, +next_p: Nat) -> Type:
  @+q:Bk.Quan -> @+v:Bk.Term -> @+A1:List<&2, El.Arg> ->
  {SG.tg5.Sg(t, 0n, Con{El.Arg{q, v}, A1}) == True{} : Bool} ->
  {Bool.pick(Bool, hb2, STM.stm.BindOk(t, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{next_p}, q, v}, Nil{}}),
     STM.stm.HeadOk(t, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{next_p}, q, v}, Nil{}})) || SG.tg5.Ef(t, 1n) == True{} : Bool}

def tg1b.HKb(+t: Bk.Term) -> Type:
  @+q:Bk.Quan -> @+v:Bk.Term -> @+A1:List<&2, El.Arg> ->
  {SG.tg5.Sg(t, 0n, Con{El.Arg{q, v}, A1}) == True{} : Bool} -> {SG.tg5.Sg(t, 1n, A1) == True{} : Bool}

def tg1b.HKc(+t: Bk.Term) -> Type:
  {SG.tg5.Ef(t, 0n) == True{} : Bool} -> {SG.tg5.Ef(t, 1n) == True{} : Bool}

def tg1b.w2_push_l(+ds: List<&2, Bk.Def>, +t: Bk.Term, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +v: Bk.Term, +next_p: Nat,
  +p_args: List<&2, El.Arg>, +sbody: Bk.Term, +sk: List<&2, Word(8n)>,
  +e2: {SS.ArgsDrop(next_p, p_args) == Con{El.Arg{q, v}, SS.ArgsDrop(1n+next_p, p_args)} : List<&2, El.Arg>},
  w0: Or(STM.stm.W(ds, t, es, Nil{}, next_p, p_args, sbody), STM.stm.Fwd(ds, t, es, Nil{}, next_p, p_args, sk))) ->
  Or(STM.stm.W(ds, t, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{next_p}, q, v}, Nil{}}, 1n+next_p, p_args, sbody),
    STM.stm.Fwd(ds, t, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{next_p}, q, v}, Nil{}}, 1n+next_p, p_args, sk)):
  match w0:
    case Inl{w}:
      Inl{(%e2 : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(t, SS.EnvItems.terms(es), _)); w)}
    case Inr{f}:
      Inr{(%e2 : Pr.Steps(ds, SS.CallTerm(sk, p_args), El.Term.spine(_, El.Term.subst(t, SS.EnvItems.terms(es), 0n))); f)}

def tg1b.w2_push(+ds: List<&2, Bk.Def>, +t: Bk.Term, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +v: Bk.Term, +next_p: Nat,
  +p_args: List<&2, El.Arg>, +sbody: Bk.Term, +sk: List<&2, Word(8n)>,
  +e2: {SS.ArgsDrop(next_p, p_args) == Con{El.Arg{q, v}, SS.ArgsDrop(1n+next_p, p_args)} : List<&2, El.Arg>},
  +hvv: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hc: tg1b.HKc(t),
  hw: STM.stm.W2(ds, t, es, Nil{}, next_p, p_args, sbody, sk)) ->
  STM.stm.W2(ds, t, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{next_p}, q, v}, Nil{}}, 1n+next_p, p_args, sbody, sk):
  match hw:
    case Inl{p}:
      (w0, hl) = p
      +LV = SS.LiveVarsOk(es, t, 0n)
      +VV = Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{})
      Inl{(tg1b.w2_push_l(ds, t, es, q, v, next_p, p_args, sbody, sk, e2, w0),
        K.bool.and_i(LV, VV && True{}, K.bool.and_l(LV, True{}, hl), K.bool.and_i(VV, True{}, hvv, {==})))}
    case Inr{p}:
      (a, b) = p
      Inr{(a, hc(b))}

def tg1b.push.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +sat: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +sbody: Bk.Term, +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +hb2: Bool,
  hka: tg1b.HKa(t, hb2, next_p), hkb: tg1b.HKb(t), hkc: tg1b.HKc(t), hkd: tg1b.HKc(t),
  hs: STM.stm.SOk(x, meta, extra, nregs, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, cbody}, sbody, env,
    Con{Cg.Cg.Scrut.cell{next_p}, Nil{}}, owned, 1n+next_p, nr, t, s, mr, ul, hb2),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hlt: {Nat.is_lt(next_p, ar) == True{} : Bool},
  +hpre0: {STM.stm.Pre(x, meta, nregs, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, cbody}, nr, mr, next_p, loop_in,
    st, L, es, Nil{}, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool},
  +hsx: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, cbody},
    nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, t, 0n) && True{}) || SG.tg5.Ef(t, 0n) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), t) == True{} : Bool},
  +hsg: {SG.tg5.Sg(t, 0n, SS.ArgsDrop(next_p, p_args)) == True{} : Bool},
  +hcg: {SS.CgH(x, meta, nregs, st, L,
     List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), t, es, Nil{}, next_p, p_args, sbody, sk),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, t, bd),
  spl: tg1b.Split(Hp.Cx.ds(x), st, qm, p_args, 0n, next_p)) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  (+pre, r1) = spl
  (+q, r2) = r1
  (+v, r3) = r2
  (+suf, r4) = r3
  (+e1, r5) = r4
  (+e2, r6) = r5
  (+e3, e4) = r6
  +OR = SS.OwnItems.rts(st, os)
  +a : Hp.Rt = Hp.Rt{Lg.St.reg(st, tg1b.idx(next_p, 0n)), 0n, v}
  +h1 : {SS.CgH(x, meta, nregs, st, L,
     List.append(&2, Hp.Rt, OR, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, Con{a, suf}), rs_caller)), sp, fs, []) == True{} : Bool} =
    (%e1 : {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, OR, List.append(&2, Hp.Rt, _, rs_caller)), sp, fs, []) == True{} : Bool}; hcg)
  +h2 : {SS.CgH(x, meta, nregs, st, L,
     List.append(&2, Hp.Rt, OR, List.append(&2, Hp.Rt, pre, Con{a, List.append(&2, Hp.Rt, suf, rs_caller)})), sp, fs, []) == True{} : Bool} =
    (%SE.se.list_app_assoc(Hp.Rt, pre, Con{a, suf}, rs_caller) :
      {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, OR, _), sp, fs, []) == True{} : Bool}; h1)
  +h3 : {SS.CgH(x, meta, nregs, st, L,
     List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, OR, pre), Con{a, List.append(&2, Hp.Rt, suf, rs_caller)}), sp, fs, []) == True{} : Bool} =
    (%Equal.sym(List<&2, Hp.Rt>,
        List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, OR, pre), Con{a, List.append(&2, Hp.Rt, suf, rs_caller)}),
        List.append(&2, Hp.Rt, OR, List.append(&2, Hp.Rt, pre, Con{a, List.append(&2, Hp.Rt, suf, rs_caller)})),
        SE.se.list_app_assoc(Hp.Rt, OR, pre, Con{a, List.append(&2, Hp.Rt, suf, rs_caller)})) :
      {SS.CgH(x, meta, nregs, st, L, _, sp, fs, []) == True{} : Bool}; h2)
  +RS = List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, OR, pre), List.append(&2, Hp.Rt, suf, rs_caller))
  +h4 = SE.se.cgh_pull_mid(x, meta, nregs, st, L, List.append(&2, Hp.Rt, OR, pre), Nil{}, a,
    List.append(&2, Hp.Rt, suf, rs_caller), sp, fs, [], h3)
  +h5 : {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, next_p), 0n, v}, RS}, sp, fs, []) == True{} : Bool} =
    (%tg1b.idx_zero(next_p) : {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, _), 0n, v}, RS}, sp, fs, []) == True{} : Bool}; h4)
  +hrv : {SS.EnvRegValid(ar, nr, next_p) == True{} : Bool} =
    K.bool.or_l(Nat.is_lt(next_p, ar), Nat.is_le(Cg.Cg.r.first(ar), next_p) && Nat.is_lt(next_p, nr), hlt)
  +henv = SE.se.op.env_ok_cons(x, meta, nregs, ar, nr, next_p, El.Quan.live(q), v, st, L, Nil{}, RS, sp, fs, hrv, e3, {==}, h5)
  +E4 = STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{next_p}, q, v)
  +VV = Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), v, False{})
  +h5 = K.bool.and_l(E4 && VV, SS.EnvOk(x, meta, ar, nr, st, L, Nil{}), henv)
  +hsc : {E4 == True{} : Bool} = K.bool.and_l(E4, VV, h5)
  +hvv : {VV == True{} : Bool} = K.bool.and_r(E4, VV, h5)
  +ss2 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{next_p}, q, v}, Nil{}}
  +C : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, cbody}
  +b1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), C, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +b2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2)
  +b3 = Nat.is_le(1n+next_p, ar)
  +LV = SS.LiveVarsOk(es, t, 0n)
  +b4 = (LV && (VV && True{})) || SG.tg5.Ef(t, 1n)
  +k4 : {b4 == True{} : Bool} = tg1b.or_map(LV && True{}, SG.tg5.Ef(t, 0n), LV && (VV && True{}), SG.tg5.Ef(t, 1n), hlv,
    l => K.bool.and_i(LV, VV && True{}, K.bool.and_l(LV, True{}, l), K.bool.and_i(VV, True{}, hvv, {==})), hkd)
  +b5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
  +A1 = SS.ArgsDrop(1n+next_p, p_args)
  +b6 = SG.tg5.Sg(t, 1n, A1) || Nat.is_le(ar, 1n+next_p)
  +RR = SX.sx.Roots(st, os, p_args, rs_caller)
  +LUe = STM.stm.StB(st, Lg.St.reg(st, next_p))
  +b7 = (STM.stm.RtInB(RR, st, Lg.St.reg(st, next_p)) || LUe) && True{}
  +c0 = Lg.St.reg(st, tg1b.idx(next_p, 0n))
  +hr0 : {STM.stm.RtInB(List.append(&2, Hp.Rt, OR, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, Con{a, suf}), rs_caller)), st, c0)
      == True{} : Bool} =
    tg1b.rtinb_app_r(OR, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, Con{a, suf}), rs_caller), st, c0,
      tg1b.rtinb_app_l(List.append(&2, Hp.Rt, pre, Con{a, suf}), rs_caller, st, c0,
        tg1b.rtinb_app_r(pre, Con{a, suf}, st, c0, tg1b.rtinb_head(c0, 0n, v, suf, st))))
  +hr1 : {STM.stm.RtInB(RR, st, c0) == True{} : Bool} =
    (%Equal.sym(List<&2, Hp.Rt>, SS.ParamRts(st, p_args), List.append(&2, Hp.Rt, pre, Con{a, suf}), e1) :
      {STM.stm.RtInB(List.append(&2, Hp.Rt, OR, List.append(&2, Hp.Rt, _, rs_caller)), st, c0) == True{} : Bool}; hr0)
  +hr2 : {STM.stm.RtInB(RR, st, Lg.St.reg(st, next_p)) == True{} : Bool} =
    (%tg1b.idx_zero(next_p) : {STM.stm.RtInB(RR, st, Lg.St.reg(st, _)) == True{} : Bool}; hr1)
  +k7 : {b7 == True{} : Bool} = K.bool.and_i(STM.stm.RtInB(RR, st, Lg.St.reg(st, next_p)) || LUe, True{}, K.bool.or_l(STM.stm.RtInB(RR, st, Lg.St.reg(st, next_p)), LUe, hr2), {==})
  +k2 : {b2 == True{} : Bool} = K.bool.and_i(STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{next_p}, q, v), True{}, hsc, {==})
  +k3 : {b3 == True{} : Bool} = SE.se.nat_succ_le_of_lt(next_p, ar, hlt)
  +hsg1 : {SG.tg5.Sg(t, 0n, Con{El.Arg{q, v}, A1}) == True{} : Bool} =
    (%e2 : {SG.tg5.Sg(t, 0n, _) == True{} : Bool}; hsg)
  +k6 : {b6 == True{} : Bool} = K.bool.or_l(SG.tg5.Sg(t, 1n, A1), Nat.is_le(ar, 1n+next_p), hkb(q, v, A1, hsg1))
  +hpre2 = K.bool.and_i(b1 && b2 && b3 && b4 && b5 && b6, b7, K.bool.and_i(b1 && b2 && b3 && b4 && b5, b6,
    K.bool.and_i(b1 && b2 && b3 && b4, b5, K.bool.and_i(b1 && b2 && b3, b4, K.bool.and_i(b1 && b2, b3, K.bool.and_i(b1, b2, hsx, k2), k3), k4), hnm), k6), k7)
  hw2 = tg1b.w2_push(Hp.Cx.ds(x), t, es, q, v, next_p, p_args, sbody, sk, e2, hvv, hkc, hw)
  +hhd2 = hka(q, v, A1, hsg1)
  hs(st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, {==}, eown, hpre2, hhd2, hw2, er, tb, hfr, her)

def tg1b.push(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +hb2: Bool,
  +hlt: {Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  hka: tg1b.HKa(t, hb2, next_p), hkb: tg1b.HKb(t), hkc: tg1b.HKc(t), hkd: tg1b.HKc(t),
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{next_p}, Nil{}}, owned, 1n+next_p, nr, t, s, mr, ul, hb2)) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Nil{}, owned, next_p, nr, t, s, mr, ul, False{}):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg, +cbody}:
      +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
      +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
        +C : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, cbody}
        +ess = tg1b.scs_nil(ss, escr)
        +hpre0 : {STM.stm.Pre(x, meta, nregs, C, nr, mr, next_p, loop_in, st, L, es, Nil{}, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} =
          (%ess : {STM.stm.Pre(x, meta, nregs, C, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}; hpre)
        hw0 : STM.stm.W2(Hp.Cx.ds(x), t, es, Nil{}, next_p, p_args, sbody, sk) =
          (%ess : STM.stm.W2(Hp.Cx.ds(x), t, es, _, next_p, p_args, sbody, sk); hw)
        +b1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), C, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
        +b3 = Nat.is_le(next_p, ar)
        +b4 = (SS.LiveVarsOk(es, t, 0n) && True{}) || SG.tg5.Ef(t, 0n)
        +b5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
        +b6 = SG.tg5.Sg(t, 0n, SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
        +g6 = K.bool.and_l(b1 && True{} && b3 && b4 && b5 && b6, True{}, hpre0)
        +g5 = K.bool.and_l(b1 && True{} && b3 && b4 && b5, b6, g6)
        +hsg = tg1b.sg_of(SG.tg5.Sg(t, 0n, SS.ArgsDrop(next_p, p_args)), ar, next_p,
          K.bool.and_r(b1 && True{} && b3 && b4 && b5, b6, g6), hlt)
        +g4 = K.bool.and_l(b1 && True{} && b3 && b4, b5, g5)
        +hnm = K.bool.and_r(b1 && True{} && b3 && b4, b5, g5)
        +g3 = K.bool.and_l(b1 && True{} && b3, b4, g4)
        +hlv = K.bool.and_r(b1 && True{} && b3, b4, g4)
        +g2 = K.bool.and_l(b1 && True{}, b3, g3)
        +hsx = K.bool.and_l(b1, True{}, g2)
        +hep = tg1b.sx_ep(x, meta, nregs, Lg.St.cells(st), C, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)
        +hpc = tg1b.ep_po_cgh(x, meta, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, nr, loop_in, st, L, es, os,
          p_args, rs_caller, sp, fs, STM.stm.ep(x, meta, nregs, C, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
        +hpo = K.bool.and_l(SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.CgH(x, meta, nregs, st, L,
          List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []), hpc)
        +hcg = K.bool.and_r(SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.CgH(x, meta, nregs, st, L,
          List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []), hpc)
        +hlen = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar,
          K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n), hpo))
        +hamm = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n), hpo)
        +hl : {Nat.is_lt(next_p, List.length(&2, El.Arg, p_args)) == True{} : Bool} =
          (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hlen) : {Nat.is_lt(next_p, _) == True{} : Bool}; hlt)
        tg1b.push.fin(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, sbody, env, owned, next_p, nr,
          t, s, mr, ul, hb2, hka, hkb, hkc, hkd, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, hlt, hpre0, hsx, hlv, hnm, hsg, hcg, hw0, er, tb, hfr, her,
          tg1b.split(Hp.Cx.ds(x), st, p_args, qm, 0n, next_p, hl, hamm))

def tg1b.push_m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term, +hb2: Bool,
  +hlt: {Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  hka: tg1b.HKa(t, hb2, next_p), hkb: tg1b.HKb(t), hkc: tg1b.HKc(t), hkd: tg1b.HKc(t),
  m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{next_p}, Nil{}}, owned, 1n+next_p, nr, t, hb2, m)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Nil{}, owned, next_p, nr, t, False{}, m):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tg1b.push(x, meta, extra, nregs, ctx, sbody, env, owned, next_p, nr, t, s, mr, ul, hb2, hlt, hka, hkb, hkc, hkd, hm)

def tg1b.nil_bool(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term, +hb2: Bool,
  b: Bool, +hb: {Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)) == b : Bool},
  hka: tg1b.HKa(t, hb2, next_p), hkb: tg1b.HKb(t), hkc: tg1b.HKc(t), hkd: tg1b.HKc(t),
  m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{next_p}, Nil{}}, owned, 1n+next_p, nr, t, hb2, m)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Nil{}, owned, next_p, nr, t, False{}, Cg.Cg.tbr.bool(b, _ => m, _ => None{})):
  match b:
    case True{}:
      tg1b.push_m(x, meta, extra, nregs, ctx, sbody, env, owned, next_p, nr, t, hb2, hb, hka, hkb, hkc, hkd, m, hm)
    case False{}:
      Unit{}

# the push hooks of a Prj node: the param is live by Sg (or the node is in Ef mode)
def tg1b.prj_ka(+body: Bk.Term, +next_p: Nat) -> tg1b.HKa(Bk.Term.Prj{body}, False{}, next_p):
  +q => +v => +A1 => +h =>
    +E = SG.tg5.Ef(body, 2n)
    +X = E || SG.tg5.Sg1(body, 2n, A1)
    +L1 = El.Quan.live(q) && True{}
    tg1b.or_elim(E, El.Quan.live(q) && X, {L1 || E == True{} : Bool}, h,
      e => K.bool.or_r(L1, E, e),
      r => K.bool.or_l(L1, E, K.bool.and_i(El.Quan.live(q), True{}, K.bool.and_l(El.Quan.live(q), X, r), {==})))

def tg1b.prj_kb(+body: Bk.Term) -> tg1b.HKb(Bk.Term.Prj{body}):
  +q => +v => +A1 => +h =>
    +E = SG.tg5.Ef(body, 2n)
    +X = E || SG.tg5.Sg1(body, 2n, A1)
    tg1b.or_elim(E, El.Quan.live(q) && X, {E || X == True{} : Bool}, h,
      e => K.bool.or_l(E, X, e),
      r => K.bool.or_r(E, X, K.bool.and_r(El.Quan.live(q), X, r)))

def tg1b.prj_kc(+body: Bk.Term) -> tg1b.HKc(Bk.Term.Prj{body}):
  e => e

# =============================================================================
# 3. The cases
# =============================================================================

def tg1b.case.prj(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Prj{body}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Prj{body}})):
  match scruts:
    case Nil{}:
      match ih:
        case STM.STM.IH{fn}:
          +m = Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{next_p}, body}))
          tg1b.nil_bool(x, meta, extra, nregs, ctx, sbody, env, owned, next_p, nr, Bk.Term.Prj{body}, False{},
            Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)), {==}, tg1b.prj_ka(body, next_p), tg1b.prj_kb(body), tg1b.prj_kc(body), tg1b.prj_kc(body), m,
            fn(env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{next_p}, body}))
    case Con{+s, +rest}:
      match ih:
        case STM.STM.IH{fn}:
          fn(env, rest, owned, next_p, nr, Cg.Cg.TTask.prj{s, body})

# a bail node (Cg.bail, mr = nr, ul = False) satisfies any node statement
def tg1b.bail_sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term, +hb: Bool,
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, Cg.Cg.bail(ctx, owned), nr, False{}, hb):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, nr, next_p, owned, loop_in, False{}, st, L, es, ss, os, p_args,
      rs_caller, sp, fs, bd, t, eown, hpre, her, kb)

def tg1b.case.prj_nat_rem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +sub: U32,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{r, sub}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{r, sub}, body})):
  tg1b.bail_sok(x, meta, extra, nregs, ctx, sbody, fx, env, Con{Cg.Cg.Scrut.nat_rem{r, sub}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{}, kb)

def tg1b.case.prj_unit(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, body})):
  tg1b.bail_sok(x, meta, extra, nregs, ctx, sbody, fx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{}, kb)

def tg1b.case.prj_word_val(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{r, sh}, body})):
  tg1b.bail_sok(x, meta, extra, nregs, ctx, sbody, fx, env, Con{Cg.Cg.Scrut.word_val{r, sh}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{}, kb)

# =============================================================================
# 4. Efq: the node is stuck
# =============================================================================

def tg1b.stuck_step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  +e: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}, h: SS.Eval.stuck(ds, u)) -> SS.Eval.stuck(ds, t):
  (+k, r1) = h
  (+v, r2) = r1
  (+es, r3) = r2
  (1n+k, (v, ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.run(k, ds, _) == Some{v} : Maybe<Bk.Term>}; es), r3)))

def tg1b.stuck_of(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  r1: Maybe<Maybe<Bk.Term>>, +e: {El.Eval.walk(sbody, Nil{}, p_args) == r1 : Maybe<Maybe<Bk.Term>>},
  h: STM.stm.Rch1(ds, r1, None{})) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match r1:
    case None{}:
      Empty.absurd(SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)), h)
    case Some{None{}}:
      Empty.absurd(SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)), h)
    case Some{Some{+u1}}:
      tg1b.stuck_step(ds, SS.CallTerm(sk, p_args), u1, STE.ste.call_step(ds, sk, n, T, sbody, o, p_args, u1, hg, hv, e), h)

def tg1b.efq_fin(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +p_args: List<&2, El.Arg>, +E: List<&2, Bk.Term>, +y: El.Arg, +ys: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  hw: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Efq{}, E, Con{y, ys}))) ->
  SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match hw:
    case Inl{+e}:
      STE.ste.call_stuck(ds, sk, n, T, sbody, o, p_args, hg, hv,
        Equal.sym(Maybe<Maybe<Bk.Term>>, None{}, El.Eval.walk(sbody, Nil{}, p_args), e))
    case Inr{r}:
      tg1b.stuck_of(ds, sk, n, T, sbody, o, p_args, hg, hv, El.Eval.walk(sbody, Nil{}, p_args), {==}, r)

def tg1b.efq_nil(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +qm: U32, +next_p: Nat, +E: List<&2, Bk.Term>, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  hw: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Efq{}, E, SS.ArgsDrop(next_p, p_args))),
  spl: tg1b.Split(ds, st, qm, p_args, 0n, next_p)) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  (+pre, r1) = spl
  (+q, r2) = r1
  (+v, r3) = r2
  (+suf, r4) = r3
  (+e1, r5) = r4
  (+e2, _) = r5
  tg1b.efq_fin(ds, sk, n, T, sbody, o, p_args, E, El.Arg{q, v}, SS.ArgsDrop(1n+next_p, p_args), hg, hv,
    (%e2 : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Efq{}, E, _)); hw))

def tg1b.efq_stk(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +ar: Nat, +qm: U32, +next_p: Nat, +E: List<&2, Bk.Term>, ss: List<&2, STM.STM.Sc>, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hpo: {SS.ParamsOk(ds, ar, qm, p_args) == True{} : Bool},
  +hc: {Bool.not(List.is_empty(&2, Cg.Cg.Scrut, STM.stm.scs(ss))) || Nat.is_lt(next_p, ar) == True{} : Bool},
  hw: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args),
    El.Eval.walk(Bk.Term.Efq{}, E, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))))) ->
  SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match ss:
    case Con{STM.STM.Sc{+s, +q, +v}, +rest}:
      +hamm = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
      +hv = STE.ste.ct_vals(ds, sk, p_args, qm, hamm)
      tg1b.efq_fin(ds, sk, n, T, sbody, o, p_args, E, El.Arg{q, v},
        List.append(&2, El.Arg, STM.stm.args(rest), SS.ArgsDrop(next_p, p_args)), hg, hv, hw)
    case Nil{}:
      +hamm = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
      +hv = STE.ste.ct_vals(ds, sk, p_args, qm, hamm)
      +hlen = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar,
        K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo))
      +hl : {Nat.is_lt(next_p, List.length(&2, El.Arg, p_args)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hlen) : {Nat.is_lt(next_p, _) == True{} : Bool}; hc)
      tg1b.efq_nil(ds, sk, n, T, sbody, o, qm, next_p, E, st, p_args, hg, hv, hw, tg1b.split(ds, st, p_args, qm, 0n, next_p, hl, hamm))

# the first arg of a spine: dead, or a value
def tg1b.FirstOk(+ds: List<&2, Bk.Def>, A: List<&2, El.Arg>) -> Bool:
  match A:
    case Nil{}:
      False{}
    case Con{El.Arg{+q, +x}, _}:
      Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})

# a non-cell scrutinee's term is a value when live (cell ones: stm.ScVal1)
def tg1b.SV1(+ds: List<&2, Bk.Def>, s: Cg.Cg.Scrut, +q: Bk.Quan, +v: Bk.Term) -> Bool:
  match s:
    case Cg.Cg.Scrut.cell{_}:
      True{}
    case _:
      Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{})

def tg1b.SV(+ds: List<&2, Bk.Def>, ss: List<&2, STM.STM.Sc>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{STM.STM.Sc{s, +q, +v}, _}:
      tg1b.SV1(ds, s, q, v)

def tg1b.stuck_comp(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +t: Bk.Term, f: Pr.Steps(ds, ct, t), hs: SS.Eval.stuck(ds, t)) -> SS.Eval.stuck(ds, ct):
  (+n, en) = f
  (+k, p1) = hs
  (+u, p2) = p1
  (+hk, p3) = p2
  (Nat.add(1n+n, k), (u, (ST.st.eval_steps_add(1n+n, k, ds, ct, t, u, en, hk), p3)))

# Efq applied to a value (or to a dead arg) is stuck
def tg1b.efq_app1(+ds: List<&2, Bk.Def>, q: Bk.Quan, +x: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool}, +hv: {El.Eval.vals(ds, x, False{}) == True{} : Bool}) ->
  SS.Eval.stuck(ds, Bk.Term.App{q, Bk.Term.Efq{}, x}):
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff(SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Efq{}, x}), hl)
    case Bk.Quan.Q1{}:
      +U : Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Efq{}, x}
      +ens = ST.st.vals_no_step(ds, x, hv)
      +P1 : {El.Eval.vals(ds, U, False{}) == False{} : Bool} =
        (%Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, hv) :
          {El.Eval.vals.app(False{}, El.Eval.vals(ds, Bk.Term.Efq{}, True{}) && (Bool.not(El.Quan.live(Bk.Quan.Q1{})) || _), El.Eval.callWalk(ds, U)) == False{} : Bool}; {==})
      +P2 : {El.Eval.step(ds, U) == None{} : Maybe<Bk.Term>} =
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, ens) :
          {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Efq{}, x, El.Eval.step(ds, Bk.Term.Efq{}), El.Eval.vals(ds, Bk.Term.Efq{}, False{}), El.Quan.live(Bk.Quan.Q1{}), _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, Bk.Quan.Q1{}, Bk.Term.Efq{}, x)) == None{} : Maybe<Bk.Term>};
          (%Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, hv) :
            {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Efq{}, x, El.Eval.step(ds, Bk.Term.Efq{}), El.Eval.vals(ds, Bk.Term.Efq{}, False{}), El.Quan.live(Bk.Quan.Q1{}), None{}, _,
              El.Eval.call.if(El.Eval.vals.app(True{}, El.Eval.vals(ds, Bk.Term.Efq{}, True{}) && (Bool.not(El.Quan.live(Bk.Quan.Q1{})) || _), El.Eval.callWalk(ds, U)), El.Eval.callWalk(ds, U))) == None{} : Maybe<Bk.Term>};
            {==}))
      (0n, (U, ({==}, (P1, P2))))
    case Bk.Quan.Q2{}:
      +U : Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Efq{}, x}
      +ens = ST.st.vals_no_step(ds, x, hv)
      +P1 : {El.Eval.vals(ds, U, False{}) == False{} : Bool} =
        (%Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, hv) :
          {El.Eval.vals.app(False{}, El.Eval.vals(ds, Bk.Term.Efq{}, True{}) && (Bool.not(El.Quan.live(Bk.Quan.Q2{})) || _), El.Eval.callWalk(ds, U)) == False{} : Bool}; {==})
      +P2 : {El.Eval.step(ds, U) == None{} : Maybe<Bk.Term>} =
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, ens) :
          {El.Eval.step.app(Bk.Quan.Q2{}, Bk.Term.Efq{}, x, El.Eval.step(ds, Bk.Term.Efq{}), El.Eval.vals(ds, Bk.Term.Efq{}, False{}), El.Quan.live(Bk.Quan.Q2{}), _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, Bk.Quan.Q2{}, Bk.Term.Efq{}, x)) == None{} : Maybe<Bk.Term>};
          (%Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, hv) :
            {El.Eval.step.app(Bk.Quan.Q2{}, Bk.Term.Efq{}, x, El.Eval.step(ds, Bk.Term.Efq{}), El.Eval.vals(ds, Bk.Term.Efq{}, False{}), El.Quan.live(Bk.Quan.Q2{}), None{}, _,
              El.Eval.call.if(El.Eval.vals.app(True{}, El.Eval.vals(ds, Bk.Term.Efq{}, True{}) && (Bool.not(El.Quan.live(Bk.Quan.Q2{})) || _), El.Eval.callWalk(ds, U)), El.Eval.callWalk(ds, U))) == None{} : Maybe<Bk.Term>};
            {==}))
      (0n, (U, ({==}, (P1, P2))))

def tg1b.efq_app(+ds: List<&2, Bk.Def>, q: Bk.Quan, +x: Bk.Term,
  +h: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}) == True{} : Bool}) ->
  SS.Eval.stuck(ds, Bk.Term.App{q, Bk.Term.Efq{}, x}):
  match q:
    case Bk.Quan.Q0{}:
      (0n, (Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Efq{}, x}, ({==}, ({==}, {==}))))
    case Bk.Quan.Q1{}:
      tg1b.efq_app1(ds, Bk.Quan.Q1{}, x, {==}, h)
    case Bk.Quan.Q2{}:
      tg1b.efq_app1(ds, Bk.Quan.Q2{}, x, {==}, h)

# a call that reaches an Efq spine whose first arg is dead or a value is stuck
def tg1b.efq_spine(+ds: List<&2, Bk.Def>, +C: Bk.Term, A: List<&2, El.Arg>,
  +hf: {tg1b.FirstOk(ds, A) == True{} : Bool},
  f: Pr.Steps(ds, C, El.Term.spine(A, Bk.Term.Efq{}))) -> SS.Eval.stuck(ds, C):
  match A:
    case Nil{}:
      K.bool.ff(SS.Eval.stuck(ds, C), hf)
    case Con{El.Arg{+q, +x}, +rest}:
      tg1b.stuck_comp(ds, C, El.Term.spine(rest, Bk.Term.App{q, Bk.Term.Efq{}, x}), f,
        SE.se.stuck.spine_head(rest, ds, Bk.Term.App{q, Bk.Term.Efq{}, x}, tg1b.efq_app(ds, q, x, hf)))

# ArgsMatchMask: an arg below the length is dead or a value
def tg1b.amm_first(+ds: List<&2, Bk.Def>, n: Nat, xs: List<&2, El.Arg>, +qm: U32, +i: Nat,
  +hl: {Nat.is_lt(n, List.length(&2, El.Arg, xs)) == True{} : Bool},
  +h: {SS.ArgsMatchMask(ds, xs, qm, i) == True{} : Bool}) ->
  {tg1b.FirstOk(ds, SS.ArgsDrop(n, xs)) == True{} : Bool}:
  match n xs:
    case 0n Nil{}:
      K.bool.ff({tg1b.FirstOk(ds, SS.ArgsDrop(0n, Nil{})) == True{} : Bool}, hl)
    case 0n Con{El.Arg{+q, +t}, +rest}:
      +B = Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0))
      +V = Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, t, False{})
      K.bool.and_r(B, V, K.bool.and_l(B && V, SS.ArgsMatchMask(ds, rest, qm, 1n+i), h))
    case 1n+p Nil{}:
      K.bool.ff({tg1b.FirstOk(ds, SS.ArgsDrop(1n+p, Nil{})) == True{} : Bool}, hl)
    case 1n+p Con{El.Arg{+q, +t}, +rest}:
      +B = Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0))
      +V = Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, t, False{})
      tg1b.amm_first(ds, p, rest, qm, 1n+i, hl, K.bool.and_r(B && V, SS.ArgsMatchMask(ds, rest, qm, 1n+i), h))

# the head scrutinee's arg is dead or a value
def tg1b.fo_sc(s: Cg.Cg.Scrut, +q: Bk.Quan, +v: Bk.Term, +ds: List<&2, Bk.Def>,
  +hsv: {STM.stm.ScVal1(ds, s, q, v) == True{} : Bool},
  +hsn: {tg1b.SV1(ds, s, q, v) == True{} : Bool}) ->
  {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  match s:
    case Cg.Cg.Scrut.cell{_}:
      hsv
    case Cg.Cg.Scrut.nat_rem{_, _}:
      hsn
    case Cg.Cg.Scrut.unit{}:
      hsn
    case Cg.Cg.Scrut.con_tail{_}:
      hsn
    case Cg.Cg.Scrut.con_pair{_, _}:
      hsn
    case Cg.Cg.Scrut.word_tail{_, _}:
      hsn
    case Cg.Cg.Scrut.word_val{_, _}:
      hsn

# v is a value from a term check
def tg1b.v_eq(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +N: Bk.Term,
  +he: {C.Term.is_eq(v, N) == True{} : Bool}, +hN: {El.Eval.vals(ds, N, False{}) == True{} : Bool}) ->
  {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  (%Equal.sym(Bk.Term, v, N, C.term.is_eq_ok(v, N, he)) : {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, _, False{}) == True{} : Bool};
    K.bool.or_r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, N, False{}), hN))

def tg1b.ct_v(m: Maybe<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +st: Cr.Cir.State, +ct: U32, +q: Bk.Quan, +v: Bk.Term,
  +h: {SS.ScrutValOk.con_tail(m, ds, st, ct, v) == True{} : Bool}) ->
  {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  match m:
    case None{}:
      K.bool.ff({Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}, h)
    case Some{+vt}:
      +a = Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ct, 0n)
      +b = El.Eval.vals(ds, vt, False{})
      +N : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}
      tg1b.v_eq(ds, q, v, N, K.bool.and_r(a && b, C.Term.is_eq(v, N), h),
        SE.se.vals.tup(ds, Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}, K.bool.and_r(a, b, K.bool.and_l(a && b, C.Term.is_eq(v, N), h)), {==}))

def tg1b.cp_v(mh: Maybe<&2, Bk.Term>, mt: Maybe<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +st: Cr.Cir.State, +ch: U32, +ct: U32,
  +q: Bk.Quan, +v: Bk.Term,
  +h: {SS.ScrutValOk.con_pair(mh, mt, ds, st, ch, ct, v) == True{} : Bool}) ->
  {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  match mh mt:
    case Some{+vh} Some{+vt}:
      +a1 = Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ch, 0n)
      +a2 = Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ct, 0n)
      +b1 = El.Eval.vals(ds, vh, False{})
      +b2 = El.Eval.vals(ds, vt, False{})
      +LU : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
      +T2 : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, vt, LU}
      +N : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, vh, T2}
      +h4 = K.bool.and_l(a1 && a2 && b1 && b2, C.Term.is_eq(v, N), h)
      +hb2 = K.bool.and_r(a1 && a2 && b1, b2, h4)
      +hb1 = K.bool.and_r(a1 && a2, b1, K.bool.and_l(a1 && a2 && b1, b2, h4))
      tg1b.v_eq(ds, q, v, N, K.bool.and_r(a1 && a2 && b1 && b2, C.Term.is_eq(v, N), h),
        SE.se.vals.tup(ds, Bk.Quan.Q1{}, vh, T2, hb1, SE.se.vals.tup(ds, Bk.Quan.Q1{}, vt, LU, hb2, {==})))
    case Some{_} None{}:
      K.bool.ff({Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}, h)
    case None{} Some{_}:
      K.bool.ff({Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}, h)
    case None{} None{}:
      K.bool.ff({Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}, h)

# ScOk gives SV1
def tg1b.sok_v(s: Cg.Cg.Scrut, +q: Bk.Quan, +v: Bk.Term, +x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {STM.stm.ScOk(x, meta, k, nr, st, L, s, q, v) == True{} : Bool}) ->
  {tg1b.SV1(Hp.Cx.ds(x), s, q, v) == True{} : Bool}:
  match s:
    case Cg.Cg.Scrut.cell{_}:
      {==}
    case Cg.Cg.Scrut.nat_rem{+r, +sub}:
      +ds = Hp.Cx.ds(x)
      +m = Lg.St.cells(st)
      +c = Lg.St.reg(st, r)
      +S = SS.ScrutValOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.nat_rem{r, sub}, v)
      +H = SS.V.held.at(x, meta, st, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))))
      +A = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L)
      +hS = K.bool.and_l(S, El.Quan.live(q), K.bool.and_l(S && El.Quan.live(q), H, K.bool.and_l(S && El.Quan.live(q) && H, A, h)))
      +N = Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, m, c), sub)))
      +P = SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) && U32.is_eq(Hp.Tg(m, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, m, c))
      tg1b.v_eq(ds, q, v, N, K.bool.and_r(P, C.Term.is_eq(v, N), hS), UP.up.nat_vals(ds, U32.to_nat(U32.sub(Hp.Fd(2n, m, c), sub))))
    case Cg.Cg.Scrut.unit{}:
      +ds = Hp.Cx.ds(x)
      +m = Lg.St.cells(st)
      +N : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
      tg1b.v_eq(ds, q, v, N, K.bool.and_l(C.Term.is_eq(v, N), El.Quan.live(q), h), {==})
    case Cg.Cg.Scrut.con_tail{+rt}:
      +ds = Hp.Cx.ds(x)
      +m = Lg.St.cells(st)
      +ct = Lg.St.reg(st, rt)
      +P = SS.EnvRegValid(k, nr, rt) && Hp.V.in(x, st, L, ct) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, ct), x, st, L)
      +T = SS.ScrutValOk.con_tail(SS.V.at(x, meta, st, ct, 0n), ds, st, ct, v)
      tg1b.ct_v(SS.V.at(x, meta, st, ct, 0n), ds, st, ct, q, v, K.bool.and_r(P, T, K.bool.and_l(P && T, El.Quan.live(q), h)))
    case Cg.Cg.Scrut.con_pair{+rh, +rt}:
      +ds = Hp.Cx.ds(x)
      +m = Lg.St.cells(st)
      +ch = Lg.St.reg(st, rh)
      +ct = Lg.St.reg(st, rt)
      +P = SS.EnvRegValid(k, nr, rh) && SS.EnvRegValid(k, nr, rt) && Hp.V.in(x, st, L, ch) && Hp.V.in(x, st, L, ct) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, ch), x, st, L) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, ct), x, st, L)
      +T = SS.ScrutValOk.con_pair(SS.V.at(x, meta, st, ch, 0n), SS.V.at(x, meta, st, ct, 0n), ds, st, ch, ct, v)
      tg1b.cp_v(SS.V.at(x, meta, st, ch, 0n), SS.V.at(x, meta, st, ct, 0n), ds, st, ch, ct, q, v,
        K.bool.and_r(P, T, K.bool.and_l(P && T, El.Quan.live(q), h)))
    case Cg.Cg.Scrut.word_tail{+r, +sh}:
      +ds = Hp.Cx.ds(x)
      +m = Lg.St.cells(st)
      +c = Lg.St.reg(st, r)
      +w = Hp.Fd(2n, m, c)
      +bits = Hp.Fd(3n, m, c)
      +W = Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh)))
      +LU : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
      +N : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, W, LU}
      +P = SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) &&
        U32.is_eq(Hp.Tg(m, c), Mc.T.word()) && Hp.V.word.ok(w, bits) && U32.is_le(sh, w)
      tg1b.v_eq(ds, q, v, N, K.bool.and_r(P, C.Term.is_eq(v, N), K.bool.and_l(P && C.Term.is_eq(v, N), El.Quan.live(q), h)),
        SE.se.vals.tup(ds, Bk.Quan.Q1{}, W, LU, UP.up.word_vals(ds, U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))), {==}))
    case Cg.Cg.Scrut.word_val{+r, +sh}:
      +ds = Hp.Cx.ds(x)
      +m = Lg.St.cells(st)
      +c = Lg.St.reg(st, r)
      +w = Hp.Fd(2n, m, c)
      +bits = Hp.Fd(3n, m, c)
      +N = Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh)))
      +P = SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) &&
        U32.is_eq(Hp.Tg(m, c), Mc.T.word()) && Hp.V.word.ok(w, bits) && U32.is_le(sh, w)
      tg1b.v_eq(ds, q, v, N, K.bool.and_r(P, C.Term.is_eq(v, N), K.bool.and_l(P && C.Term.is_eq(v, N), El.Quan.live(q), h)),
        UP.up.word_vals(ds, U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))))

def tg1b.sv_of(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, ss: List<&2, STM.STM.Sc>,
  +h: {STM.stm.ScsOk(x, meta, k, nr, st, L, ss) == True{} : Bool}) -> {tg1b.SV(Hp.Cx.ds(x), ss) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{STM.STM.Sc{+s, +q, +v}, +rest}:
      tg1b.sok_v(s, q, v, x, meta, k, nr, st, L,
        K.bool.and_l(STM.stm.ScOk(x, meta, k, nr, st, L, s, q, v), STM.stm.ScsOk(x, meta, k, nr, st, L, rest), h))

# Fwd at an Efq node: the call reaches the Efq spine, whose first arg is dead or a value, so it is stuck
def tg1b.efq_fwd(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +next_p: Nat,
  +es: List<&2, SS.EnvItem>, ss: List<&2, STM.STM.Sc>, +p_args: List<&2, El.Arg>,
  +hpo: {SS.ParamsOk(ds, ar, qm, p_args) == True{} : Bool},
  +hc: {Bool.not(List.is_empty(&2, Cg.Cg.Scrut, STM.stm.scs(ss))) || Nat.is_lt(next_p, ar) == True{} : Bool},
  +hsv: {STM.stm.ScVals(ds, ss) == True{} : Bool},
  +hsn: {tg1b.SV(ds, ss) == True{} : Bool},
  f: STM.stm.Fwd(ds, Bk.Term.Efq{}, es, ss, next_p, p_args, sk)) ->
  SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match ss:
    case Nil{}:
      +hamm = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
      +hlen = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar,
        K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo))
      +hl : {Nat.is_lt(next_p, List.length(&2, El.Arg, p_args)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hlen) : {Nat.is_lt(next_p, _) == True{} : Bool}; hc)
      tg1b.efq_spine(ds, SS.CallTerm(sk, p_args), SS.ArgsDrop(next_p, p_args), tg1b.amm_first(ds, next_p, p_args, qm, 0n, hl, hamm), f)
    case Con{STM.STM.Sc{+s, +q, +v}, +rest}:
      tg1b.efq_spine(ds, SS.CallTerm(sk, p_args),
        Con{El.Arg{q, v}, List.append(&2, El.Arg, STM.stm.args(rest), SS.ArgsDrop(next_p, p_args))},
        tg1b.fo_sc(s, q, v, ds, K.bool.and_l(STM.stm.ScVal1(ds, s, q, v), STM.stm.ScVals(ds, rest), hsv), hsn), f)

def tg1b.efq_w2_l(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +ar: Nat, +qm: U32, +next_p: Nat, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hpo: {SS.ParamsOk(ds, ar, qm, p_args) == True{} : Bool},
  +hc: {Bool.not(List.is_empty(&2, Cg.Cg.Scrut, STM.stm.scs(ss))) || Nat.is_lt(next_p, ar) == True{} : Bool},
  +hsv: {STM.stm.ScVals(ds, ss) == True{} : Bool},
  +hsn: {tg1b.SV(ds, ss) == True{} : Bool},
  w0: Or(STM.stm.W(ds, Bk.Term.Efq{}, es, ss, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.Efq{}, es, ss, next_p, p_args, sk))) ->
  SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match w0:
    case Inl{w}:
      tg1b.efq_stk(ds, sk, n, T, sbody, o, ar, qm, next_p, SS.EnvItems.terms(es), ss, st, p_args, hg, hpo, hc, w)
    case Inr{f}:
      tg1b.efq_fwd(ds, sk, ar, qm, next_p, es, ss, p_args, hpo, hc, hsv, hsn, f)

def tg1b.efq_w2(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +ar: Nat, +qm: U32, +next_p: Nat, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hpo: {SS.ParamsOk(ds, ar, qm, p_args) == True{} : Bool},
  +hc: {Bool.not(List.is_empty(&2, Cg.Cg.Scrut, STM.stm.scs(ss))) || Nat.is_lt(next_p, ar) == True{} : Bool},
  +hsn: {tg1b.SV(ds, ss) == True{} : Bool},
  hw: STM.stm.W2(ds, Bk.Term.Efq{}, es, ss, next_p, p_args, sbody, sk)) ->
  SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match hw:
    case Inl{p}:
      (w0, hlv) = p
      tg1b.efq_w2_l(ds, sk, n, T, sbody, o, ar, qm, next_p, es, ss, st, p_args, hg, hpo, hc,
        K.bool.and_r(SS.LiveVarsOk(es, Bk.Term.Efq{}, 0n), STM.stm.ScVals(ds, ss), hlv), hsn, w0)
    case Inr{r}:
      (a, _) = r
      a

def tg1b.stuck_post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +loop_in: Bool, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st2: Cr.Cir.State,
  stk: SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(sk, p_args)),
  h: STX.stx.Post(x, meta, nregs, ar, st, rs_caller, sp, fs, bd, st2)) ->
  ST.TreePost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  (+hf, r1) = h
  (+e3, hl) = r1
  (+L2, hb) = hl
  (hf, (%Equal.sym(U32, Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3, e3) :
    ST.TreePost.of(U32.to_nat(_), x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, bd, st2);
    (L2, (hb, stk))))

def tg1b.efq_go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +nr: Nat, +next_p: Nat, +owned: List<&2, Nat>, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +eo: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, nr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Efq{}>,
  +hc: {Bool.not(List.is_empty(&2, Cg.Cg.Scrut, STM.stm.scs(ss))) || Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Efq{}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), False{}, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg, +cbody}:
      match fx:
        case STM.STM.Fx{+fn, +fT, +fo, +hdef, _, _}:
              match np:
                case STM.STM.NP{+pp, +hss0, _, _, _, _, _}:
                  match pp:
                    case STM.STM.PP{+ep, _, _, _, _, +hmem, +hvm}:
                      match ep:
                        case STM.STM.EP{+har, +hnr, _, _, _, +hpo, +hos, _, +hh}:
                          +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, cbody}
                          +hsn = tg1b.sv_of(x, meta, ar, nr, st, L, ss, hss0)
                          +rs0 : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os),
                            List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
                          +m = Lg.St.cells(st)
                          stk = tg1b.efq_w2(Hp.Cx.ds(x), sk, fn, fT, sbody, fo, ar, qm, next_p, es, ss, st, p_args,
                            hdef, hpo, hc, hsn, hw)
                          ST.st.pair_elim(SE.IncSS(extra), SE.DecSS(extra) & SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m, c0),
                            SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.stuck(ar, owned), st,
                              st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
                            STM.stm.kit.op(x, meta, extra, c0, kb, st, nregs, L, rs0, sp, fs, hh, hvm), _ => r1 =>
                            ST.st.pair_elim(SE.DecSS(extra), SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m, c0),
                              SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.stuck(ar, owned), st,
                                st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
                              r1, dec => _ =>
                              ST.st.exec.wk(x, bd, R.Funcs(extra), Cg.Cg.stuck(ar, owned), st,
                                st2 => STX.stx.Post(x, meta, nregs, ar, st, rs_caller, sp, fs, bd, st2),
                                st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
                                st2 => h => tg1b.stuck_post(x, meta, nregs, sk, ar, qm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2, stk, h),
                                STX.stx.stuck(x, meta, extra, nregs, ar, qm, nr, owned, st, L, os, p_args, rs_caller, sp, fs, bd,
                                  eo, har, hnr, hpo, hos, hh, hmem, hvm, STX.stx.DBox{dec}))))

def tg1b.efq_sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +hc0: {Bool.not(List.is_empty(&2, Cg.Cg.Scrut, scruts)) || Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Efq{},
    Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned), nr, False{}, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    +hc : {Bool.not(List.is_empty(&2, Cg.Cg.Scrut, STM.stm.scs(ss))) || Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool} =
      (%Equal.sym(List<&2, Cg.Cg.Scrut>, STM.stm.scs(ss), scruts, escr) :
        {Bool.not(List.is_empty(&2, Cg.Cg.Scrut, _)) || Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool}; hc0)
    tg1b.efq_go(x, meta, extra, nregs, ctx, sbody, fx, nr, next_p, owned, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd,
      eown, STM.stm.np(x, meta, nregs, ctx, nr, nr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Efq{}, hpre),
      hc, hw, kb)

def tg1b.efq_b(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  b: Bool, +hb: {Bool.not(List.is_empty(&2, Cg.Cg.Scrut, scruts)) || Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)) == b : Bool},
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Efq{}, False{},
    Cg.Cg.tbr.bool(b,
      _ => Some{Cg.Cg.Out{Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned), nr, 0, True{}, False{}, False{}, False{}}},
      _ => None{})):
  match b:
    case True{}:
      tg1b.efq_sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, hb, kb)
    case False{}:
      Unit{}

def tg1b.case.efq(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Efq{}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Efq{}})):
  match scruts:
    case Nil{}:
      tg1b.efq_b(x, meta, extra, nregs, ctx, sbody, fx, env, Nil{}, owned, next_p, nr,
        Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)), {==}, kb)
    case Con{+s, +rest}:
      tg1b.efq_b(x, meta, extra, nregs, ctx, sbody, fx, env, Con{s, rest}, owned, next_p, nr, True{}, {==}, kb)

# =============================================================================
# 5. Lam: the bind child
# =============================================================================

def tg1b.lives_as_ll(q: Bk.Quan, q2: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool}) ->
  {El.Quan.lives_as(q, q2) == True{} : Bool}:
  match q q2:
    case Bk.Quan.Q0{} _:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q0{}, q2) == True{} : Bool}, hq)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q1{}, Bk.Quan.Q0{}) == True{} : Bool}, hq2)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.lives_as(Bk.Quan.Q2{}, Bk.Quan.Q0{}) == True{} : Bool}, hq2)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def tg1b.bind_of_live(+q: Bk.Quan, +b: Bk.Term, ss: List<&2, STM.STM.Sc>, +hq: {El.Quan.live(q) == True{} : Bool},
  +h: {STM.stm.AllLive(ss) == True{} : Bool}) -> {STM.stm.BindOk(Bk.Term.Lam{q, b}, ss) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{STM.STM.Sc{+s, +q2, +v}, +rest}:
      +hq2 = K.bool.and_l(El.Quan.live(q2), STM.stm.AllLive(rest), h)
      +hr = K.bool.and_r(El.Quan.live(q2), STM.stm.AllLive(rest), h)
      +la = El.Quan.lives_as(q, q2)
      +lv = El.Quan.live(q) || Bool.not(Cg.Cg.free_in(b, 0n))
      K.bool.and_i(la && lv, STM.stm.AllLive(rest),
        K.bool.and_i(la, lv, tg1b.lives_as_ll(q, q2, hq, hq2), K.bool.or_l(El.Quan.live(q), Bool.not(Cg.Cg.free_in(b, 0n)), hq)), hr)

def tg1b.relax(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hq: {El.Quan.live(q) == True{} : Bool},
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Lam{q, body}, s, mr, ul, True{})) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Lam{q, body}, s, mr, ul, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    +E = SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, ss))
    hs(st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, escr, eown, hpre,
      tg1b.or_map(STM.stm.AllLive(ss), E, STM.stm.BindOk(Bk.Term.Lam{q, body}, ss), E, hhd,
        h => tg1b.bind_of_live(q, body, ss, hq, h), e => e), hw, er, tb, hfr, her)

def tg1b.lam_con_m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +body: Bk.Term, +hq: {El.Quan.live(q) == True{} : Bool},
  m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Lam{q, body}, True{}, m)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Lam{q, body}, False{}, m):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tg1b.relax(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, q, body, s, mr, ul, hq, hm)

def tg1b.lam_con(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +body: Bk.Term, b: Bool, +hb: {El.Quan.live(q) == b : Bool},
  m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Lam{q, body}, True{}, m)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Lam{q, body}, False{},
    Cg.Cg.tbr.bool(b, _ => m, _ => None{})):
  match b:
    case True{}:
      tg1b.lam_con_m(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, q, body, hb, m, hm)
    case False{}:
      Unit{}

# the push hooks of a Lam node: Sg gives the bind facts against the param (or Ef mode)
def tg1b.lam_ka(+q0: Bk.Quan, +b: Bk.Term, +next_p: Nat) -> tg1b.HKa(Bk.Term.Lam{q0, b}, True{}, next_p):
  +q => +v => +A1 => +h =>
    +L0 = El.Quan.live(q0) || Bool.not(Cg.Cg.free_in(b, 0n))
    +E0 = SG.tg5.Ef(b, 0n)
    +X = E0 || SG.tg5.Sg1(b, 0n, A1)
    +LL = El.Quan.lives_as(q0, q) && L0
    tg1b.or_elim(L0 && E0, LL && X, {(LL && True{}) || (L0 && E0) == True{} : Bool}, h,
      e => K.bool.or_r(LL && True{}, L0 && E0, e),
      r => K.bool.or_l(LL && True{}, L0 && E0, K.bool.and_i(LL, True{}, K.bool.and_l(LL, X, r), {==})))

def tg1b.lam_kb(+q0: Bk.Quan, +b: Bk.Term) -> tg1b.HKb(Bk.Term.Lam{q0, b}):
  +q => +v => +A1 => +h =>
    +L0 = El.Quan.live(q0) || Bool.not(Cg.Cg.free_in(b, 0n))
    +E0 = SG.tg5.Ef(b, 0n)
    +X = E0 || SG.tg5.Sg1(b, 0n, A1)
    +LA = El.Quan.lives_as(q0, q)
    tg1b.or_elim(L0 && E0, (LA && L0) && X, {(L0 && E0) || (L0 && X) == True{} : Bool}, h,
      e => K.bool.or_l(L0 && E0, L0 && X, e),
      +r => K.bool.or_r(L0 && E0, L0 && X,
        K.bool.and_i(L0, X, K.bool.and_r(LA, L0, K.bool.and_l(LA && L0, X, r)), K.bool.and_r(LA && L0, X, r))))

def tg1b.lam_kc(+q0: Bk.Quan, +b: Bk.Term) -> tg1b.HKc(Bk.Term.Lam{q0, b}):
  e => e

def tg1b.case.lam(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lam{q, body}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lam{q, body}})):
  match scruts:
    case Nil{}:
      match ih:
        case STM.STM.IH{fn}:
          +m = Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{next_p}, body}))
          tg1b.nil_bool(x, meta, extra, nregs, ctx, sbody, env, owned, next_p, nr, Bk.Term.Lam{q, body}, True{},
            Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)), {==}, tg1b.lam_ka(q, body, next_p), tg1b.lam_kb(q, body), tg1b.lam_kc(q, body), tg1b.lam_kc(q, body), m,
            fn(env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{next_p}, body}))
    case Con{+s, +rest}:
      match ih:
        case STM.STM.IH{fn}:
          +m = Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.bind{q, s, body}))
          tg1b.lam_con(x, meta, extra, nregs, ctx, sbody, env, Con{s, rest}, owned, next_p, nr, q, body,
            El.Quan.live(q), {==}, m, fn(env, rest, owned, next_p, nr, Cg.Cg.TTask.bind{q, s, body}))

# =============================================================================
# 6. Prj on a tuple scrutinee: the two fields become the child's scrutinees
# =============================================================================

def tg1b.lvo_prj(es: List<&2, SS.EnvItem>, +b: Bk.Term, +d: Nat) ->
  {SS.LiveVarsOk(es, Bk.Term.Prj{b}, d) == SS.LiveVarsOk(es, b, d) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, live, _}, +rest}:
      Equal.cong(Bool, Bool, z => (live || Bool.not(Cg.Cg.free_in(b, d))) && z,
        SS.LiveVarsOk(rest, Bk.Term.Prj{b}, 1n+d), SS.LiveVarsOk(rest, b, 1n+d), tg1b.lvo_prj(rest, b, 1n+d))

def tg1b.mul_le(+n: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(n, a), Nat.mul(n, b)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      SE.se.nat_le_add_both(a, b, Nat.mul(p, a), Nat.mul(p, b), h, tg1b.mul_le(p, a, b, h))

def tg1b.eroom_prj(+L: List<&2, U32>, +b: Bk.Term, bd: SS.Bound, h: SS.ERoom(L, Bk.Term.Prj{b}, bd)) -> SS.ERoom(L, b, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +n = List.length(&2, U32, L)
      +sb = Pg.Term.size(b)
      SE.se.nat_le_trans(Nat.add(n, Nat.mul(4n, sb)), Nat.add(n, Nat.mul(4n, 1n+sb)), cap,
        SE.se.nat_le_add_both(n, n, Nat.mul(4n, sb), Nat.mul(4n, 1n+sb), SE.se.nat_le_refl(n),
          tg1b.mul_le(4n, sb, 1n+sb, SE.se.nat_le_succ_r(sb, sb, SE.se.nat_le_refl(sb)))), h)

def tg1b.sc_hd(xs: List<&2, Cg.Cg.Scrut>) -> Cg.Cg.Scrut:
  match xs:
    case Nil{}:
      Cg.Cg.Scrut.unit{}
    case Con{h, _}:
      h

def tg1b.sc_tl(xs: List<&2, Cg.Cg.Scrut>) -> List<&2, Cg.Cg.Scrut>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

# the Prj redex on a tuple of values, at a live quantity
def tg1b.st_prj(+ds: List<&2, Bk.Def>, q: Bk.Quan, +h: Bk.Term, +v1: Bk.Term, +v2: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hv: {El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}}) == Some{Bk.Term.App{q, Bk.Term.App{q, h, v1}, v2}} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{h}, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}}) ==
        Some{Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, h, v1}, v2}} : Maybe<Bk.Term>}, hq)
    case Bk.Quan.Q1{}:
      +T : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}
      +R : Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, h, v1}, v2}
      (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, T), None{}, ST.st.vals_no_step(ds, T, hv)) :
        {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Prj{h}, T, None{}, True{}, True{}, _, El.Eval.vals(ds, T, False{}), Some{R}) == Some{R} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Eval.vals(ds, T, False{}), True{}, hv) :
          {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Prj{h}, T, None{}, True{}, True{}, None{}, _, Some{R}) == Some{R} : Maybe<Bk.Term>}; {==}))
    case Bk.Quan.Q2{}:
      +T : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}
      +R : Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, h, v1}, v2}
      (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, T), None{}, ST.st.vals_no_step(ds, T, hv)) :
        {El.Eval.step.app(Bk.Quan.Q2{}, Bk.Term.Prj{h}, T, None{}, True{}, True{}, _, El.Eval.vals(ds, T, False{}), Some{R}) == Some{R} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Eval.vals(ds, T, False{}), True{}, hv) :
          {El.Eval.step.app(Bk.Quan.Q2{}, Bk.Term.Prj{h}, T, None{}, True{}, True{}, None{}, _, Some{R}) == Some{R} : Maybe<Bk.Term>}; {==}))

# Fwd at a Prj node on a tuple: the Prj redex is the child's spine (one Eval step)
def tg1b.fwd_prj(+ds: List<&2, Bk.Def>, +body: Bk.Term, +es: List<&2, SS.EnvItem>, +S0: Cg.Cg.Scrut, +S1: Cg.Cg.Scrut, +S2: Cg.Cg.Scrut,
  +q: Bk.Quan, +v1: Bk.Term, +v2: Bk.Term, +rest: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>,
  +sk: List<&2, Word(8n)>, +hq: {El.Quan.live(q) == True{} : Bool},
  +hvt: {El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}, False{}) == True{} : Bool},
  f: STM.stm.Fwd(ds, Bk.Term.Prj{body}, es, Con{STM.STM.Sc{S0, q, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}}, rest}, next_p, p_args, sk)) ->
  STM.stm.Fwd(ds, body, es, Con{STM.STM.Sc{S1, q, v1}, Con{STM.STM.Sc{S2, q, v2}, rest}}, next_p, p_args, sk):
  +ys = List.append(&2, El.Arg, STM.stm.args(rest), SS.ArgsDrop(next_p, p_args))
  +sb = El.Term.subst(body, SS.EnvItems.terms(es), 0n)
  +T : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}
  +u1 : Bk.Term = Bk.Term.App{q, Bk.Term.Prj{sb}, T}
  +u2 : Bk.Term = Bk.Term.App{q, Bk.Term.App{q, sb, v1}, v2}
  G2.tg2.steps_snoc(ds, SS.CallTerm(sk, p_args), El.Term.spine(ys, u1), El.Term.spine(ys, u2), f,
    G2.tg2.step_spine(ds, ys, u1, u2, tg1b.st_prj(ds, q, sb, v1, v2, hq, hvt)))

def tg1b.w2_prj_l(+ds: List<&2, Bk.Def>, +body: Bk.Term, +es: List<&2, SS.EnvItem>, +S0: Cg.Cg.Scrut, +S1: Cg.Cg.Scrut, +S2: Cg.Cg.Scrut,
  +q: Bk.Quan, +v1: Bk.Term, +v2: Bk.Term, +rest: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>, +sbody: Bk.Term,
  +sk: List<&2, Word(8n)>, +hq: {El.Quan.live(q) == True{} : Bool},
  +hvt: {El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}, False{}) == True{} : Bool},
  w0: Or(STM.stm.W(ds, Bk.Term.Prj{body}, es, Con{STM.STM.Sc{S0, q, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}}, rest}, next_p, p_args, sbody),
    STM.stm.Fwd(ds, Bk.Term.Prj{body}, es, Con{STM.STM.Sc{S0, q, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}}, rest}, next_p, p_args, sk))) ->
  Or(STM.stm.W(ds, body, es, Con{STM.STM.Sc{S1, q, v1}, Con{STM.STM.Sc{S2, q, v2}, rest}}, next_p, p_args, sbody), STM.stm.Fwd(ds, body, es, Con{STM.STM.Sc{S1, q, v1}, Con{STM.STM.Sc{S2, q, v2}, rest}}, next_p, p_args, sk)):
  match w0:
    case Inl{w}:
      +ys = List.append(&2, El.Arg, STM.stm.args(rest), SS.ArgsDrop(next_p, p_args))
      Inl{(%hq : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args),
        El.Eval.walk.if(_, El.Eval.walk(body, SS.EnvItems.terms(es), Con{El.Arg{q, v1}, Con{El.Arg{q, v2}, ys}}))); w)}
    case Inr{f}:
      Inr{tg1b.fwd_prj(ds, body, es, S0, S1, S2, q, v1, v2, rest, next_p, p_args, sk, hq, hvt, f)}

def tg1b.w2_prj(+ds: List<&2, Bk.Def>, +body: Bk.Term, +es: List<&2, SS.EnvItem>, +S0: Cg.Cg.Scrut, +S1: Cg.Cg.Scrut, +S2: Cg.Cg.Scrut,
  +q: Bk.Quan, +v1: Bk.Term, +v2: Bk.Term, +rest: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>, +sbody: Bk.Term,
  +sk: List<&2, Word(8n)>, +hq: {El.Quan.live(q) == True{} : Bool},
  +hvt: {El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}, False{}) == True{} : Bool},
  +hv1: {STM.stm.ScVal1(ds, S1, q, v1) == True{} : Bool},
  +hv2: {STM.stm.ScVal1(ds, S2, q, v2) == True{} : Bool},
  hw: STM.stm.W2(ds, Bk.Term.Prj{body}, es, Con{STM.STM.Sc{S0, q, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}}, rest}, next_p, p_args, sbody, sk)) ->
  STM.stm.W2(ds, body, es, Con{STM.STM.Sc{S1, q, v1}, Con{STM.STM.Sc{S2, q, v2}, rest}}, next_p, p_args, sbody, sk):
  match hw:
    case Inl{p}:
      (w0, hl0) = p
      +LP = SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n)
      +LB = SS.LiveVarsOk(es, body, 0n)
      +SVr = STM.stm.ScVals(ds, rest)
      +SV0 = STM.stm.ScVal1(ds, S0, q, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2})
      +SV1 = STM.stm.ScVal1(ds, S1, q, v1)
      +SV2 = STM.stm.ScVal1(ds, S2, q, v2)
      +hl : {LP && (SV0 && SVr) == True{} : Bool} = hl0
      +hr = K.bool.and_r(LP, SV0 && SVr, hl)
      Inl{(tg1b.w2_prj_l(ds, body, es, S0, S1, S2, q, v1, v2, rest, next_p, p_args, sbody, sk, hq, hvt, w0),
        K.bool.and_i(LB, SV1 && (SV2 && SVr),
          (%tg1b.lvo_prj(es, body, 0n) : {_ == True{} : Bool}; K.bool.and_l(LP, SV0 && SVr, hl)),
          K.bool.and_i(SV1, SV2 && SVr, hv1, K.bool.and_i(SV2, SVr, hv2, K.bool.and_r(SV0, SVr, hr)))))}
    case Inr{p}:
      Inr{p}

def tg1b.prj_core(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +S0: Cg.Cg.Scrut, +S1: Cg.Cg.Scrut, +S2: Cg.Cg.Scrut,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{S1, Con{S2, scruts}}, owned, next_p, nr, body, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +v1: Bk.Term, +v2: Bk.Term, +q: Bk.Quan, +rest: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +erest: {STM.stm.scs(rest) == scruts : List<&2, Cg.Cg.Scrut>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hsx: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hscs: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, rest) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), body) == True{} : Bool},
  +hsg: {(SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || (SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || SG.tg5.Sg1(body, 2n+List.length(&2, STM.STM.Sc, rest), SS.ArgsDrop(next_p, p_args)))) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hrtr: {STM.stm.ScRt(rest, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hrt0: {STM.stm.ScRt1(S0, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +h1: {STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, S1, q, v1) == True{} : Bool},
  +h2: {STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, S2, q, v2) == True{} : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}, False{}) == True{} : Bool},
  +hv1: {STM.stm.ScVal1(Hp.Cx.ds(x), S1, q, v1) == True{} : Bool},
  +hv2: {STM.stm.ScVal1(Hp.Cx.ds(x), S2, q, v2) == True{} : Bool},
  +hr1: {STM.stm.ScRt1(S1, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hr2: {STM.stm.ScRt1(S2, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hhd: {(El.Quan.live(q) && STM.stm.AllLive(rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es,
    Con{STM.STM.Sc{S0, q, Bk.Term.Tup{Bk.Quan.Q1{}, v1, v2}}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  +ss2 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{S1, q, v1}, Con{STM.STM.Sc{S2, q, v2}, rest}}
  +k = Cg.Cg.ctx.arity(ctx)
  +A = SS.ArgsDrop(next_p, p_args)
  +b1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +c1 = STM.stm.ScOk(x, meta, k, nr, st, L, S1, q, v1)
  +c2 = STM.stm.ScOk(x, meta, k, nr, st, L, S2, q, v2)
  +c3 = STM.stm.ScsOk(x, meta, k, nr, st, L, rest)
  +b2 = STM.stm.ScsOk(x, meta, k, nr, st, L, ss2)
  +b3 = Nat.is_le(next_p, k)
  +ds = Hp.Cx.ds(x)
  +LP = SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n)
  +LB = SS.LiveVarsOk(es, body, 0n)
  +SVr = STM.stm.ScVals(ds, rest)
  +SV1 = STM.stm.ScVal1(ds, S1, q, v1)
  +SV2 = STM.stm.ScVal1(ds, S2, q, v2)
  +EB = SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2))
  +b4 = (LB && STM.stm.ScVals(ds, ss2)) || EB
  +b5 = STM.stm.NamesOk(Hp.Cx.ks(x), body)
  +SGB = SG.tg5.Sg(body, List.length(&2, STM.STM.Sc, ss2), A)
  +LE = Nat.is_le(k, next_p)
  +b6 = SGB || LE
  +R0 = SX.sx.Roots(st, os, p_args, rs_caller)
  +b7 = STM.stm.ScRt(ss2, st, R0)
  +k7 : {b7 == True{} : Bool} = K.bool.and_i(STM.stm.ScRt1(S1, st, R0), STM.stm.ScRt1(S2, st, R0) && STM.stm.ScRt(rest, st, R0), hr1,
    K.bool.and_i(STM.stm.ScRt1(S2, st, R0), STM.stm.ScRt(rest, st, R0), hr2, hrtr))
  +k2 : {b2 == True{} : Bool} = K.bool.and_i(c1, c2 && c3, h1, K.bool.and_i(c2, c3, h2, hscs))
  +k4 : {b4 == True{} : Bool} = tg1b.or_map(LP && SVr, SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)), LB && STM.stm.ScVals(ds, ss2), EB, hlv,
    +l => K.bool.and_i(LB, STM.stm.ScVals(ds, ss2),
      (%tg1b.lvo_prj(es, body, 0n) : {_ == True{} : Bool}; K.bool.and_l(LP, SVr, l)),
      K.bool.and_i(SV1, SV2 && SVr, hv1, K.bool.and_i(SV2, SVr, hv2, K.bool.and_r(LP, SVr, l)))), e => e)
  +k6 : {b6 == True{} : Bool} = tg1b.or_map(SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || (SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || SG.tg5.Sg1(body, 2n+List.length(&2, STM.STM.Sc, rest), SS.ArgsDrop(next_p, p_args))), LE, SGB, LE, hsg,
    h => tg1b.or_absorb(SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)), SG.tg5.Sg1(body, 2n+List.length(&2, STM.STM.Sc, rest), A), h), e => e)
  +hpre2 = K.bool.and_i(b1 && b2 && b3 && b4 && b5 && b6, b7, K.bool.and_i(b1 && b2 && b3 && b4 && b5, b6,
    K.bool.and_i(b1 && b2 && b3 && b4, b5, K.bool.and_i(b1 && b2 && b3, b4, K.bool.and_i(b1 && b2, b3, K.bool.and_i(b1, b2, hsx, k2), hnp), k4), hnm), k6), k7)
  +hhd2 : {STM.stm.AllLive(ss2) || SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} =
    tg1b.or_map(El.Quan.live(q) && STM.stm.AllLive(rest), SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)),
      STM.stm.AllLive(ss2), SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), hhd,
      h => K.bool.and_i(El.Quan.live(q), El.Quan.live(q) && STM.stm.AllLive(rest), hq, h), e => e)
  hw2 = tg1b.w2_prj(Hp.Cx.ds(x), body, es, S0, S1, S2, q, v1, v2, rest, next_p, p_args, sbody, SE.se.ctx.self_k(ctx), hq, hvt, hv1, hv2, hw)
  +escr2 = Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{S1, Con{S2, z}}, STM.stm.scs(rest), scruts, erest)
  hs(st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, escr2, eown, hpre2, hhd2, hw2, er, tb, hfr,
    tg1b.eroom_prj(L, body, bd, her))

# ---- prj of a con_pair: the head cell and the con_tail
def tg1b.pcp.mh(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +rh: Nat, +rt: Nat,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rh}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +v: Bk.Term, +rest: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +erest: {STM.stm.scs(rest) == scruts : List<&2, Cg.Cg.Scrut>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hsx: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hscs: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, rest) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), body) == True{} : Bool},
  +hsg: {(SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || (SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || SG.tg5.Sg1(body, 2n+List.length(&2, STM.STM.Sc, rest), SS.ArgsDrop(next_p, p_args)))) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hrtr: {STM.stm.ScRt(rest, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hrt0: {STM.stm.ScRt1(Cg.Cg.Scrut.con_pair{rh, rt}, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  mh: Maybe<&2, Bk.Term>, mt: Maybe<&2, Bk.Term>,
  +eh: {SS.V.at(x, meta, st, Lg.St.reg(st, rh), 0n) == mh : Maybe<&2, Bk.Term>},
  +et: {SS.V.at(x, meta, st, Lg.St.reg(st, rt), 0n) == mt : Maybe<&2, Bk.Term>},
  +h6: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, rh) && SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, rt) &&
    Hp.V.in(x, st, L, Lg.St.reg(st, rh)) && Hp.V.in(x, st, L, Lg.St.reg(st, rt)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, rh)), x, st, L) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, rt)), x, st, L) == True{} : Bool},
  +h7: {SS.ScrutValOk.con_pair(mh, mt, Hp.Cx.ds(x), st, Lg.St.reg(st, rh), Lg.St.reg(st, rt), v) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hhd: {(El.Quan.live(q) && STM.stm.AllLive(rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{rh, rt}, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match mh:
    case None{}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), h7)
    case Some{+vh}:
      match mt:
        case None{}:
          K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), h7)
        case Some{+vt}:
          +k = Cg.Cg.ctx.arity(ctx)
          +ch = Lg.St.reg(st, rh)
          +ct = Lg.St.reg(st, rt)
          +g = U32.to_nat(Lg.St.next(st))
          +a1 = SS.EnvRegValid(k, nr, rh)
          +a2 = SS.EnvRegValid(k, nr, rt)
          +a3 = Hp.V.in(x, st, L, ch)
          +a4 = Hp.V.in(x, st, L, ct)
          +a5 = Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), ch), x, st, L)
          +a6 = Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), ct), x, st, L)
          +i5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, h6)
          +ha6 = K.bool.and_r(a1 && a2 && a3 && a4 && a5, a6, h6)
          +i4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, i5)
          +ha5 = K.bool.and_r(a1 && a2 && a3 && a4, a5, i5)
          +i3 = K.bool.and_l(a1 && a2 && a3, a4, i4)
          +ha4 = K.bool.and_r(a1 && a2 && a3, a4, i4)
          +i2 = K.bool.and_l(a1 && a2, a3, i3)
          +ha3 = K.bool.and_r(a1 && a2, a3, i3)
          +ha1 = K.bool.and_l(a1, a2, i2)
          +ha2 = K.bool.and_r(a1, a2, i2)
          +r1 = Hp.V.rc(g, Lg.St.cells(st), ch, 0n)
          +r2 = Hp.V.rc(g, Lg.St.cells(st), ct, 0n)
          +r3 = El.Eval.vals(Hp.Cx.ds(x), vh, False{})
          +r4 = El.Eval.vals(Hp.Cx.ds(x), vt, False{})
          +r5 = C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, vh, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}})
          +j4 = K.bool.and_l(r1 && r2 && r3 && r4, r5, h7)
          +hr5 = K.bool.and_r(r1 && r2 && r3 && r4, r5, h7)
          +j3 = K.bool.and_l(r1 && r2 && r3, r4, j4)
          +hr4 = K.bool.and_r(r1 && r2 && r3, r4, j4)
          +j2 = K.bool.and_l(r1 && r2, r3, j3)
          +hr3 = K.bool.and_r(r1 && r2, r3, j3)
          +hr1 = K.bool.and_l(r1, r2, j2)
          +hr2 = K.bool.and_r(r1, r2, j2)
          +his : {Hp.V.is(SS.V.at(x, meta, st, ch, 0n), vh) == True{} : Bool} =
            (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.at(x, meta, st, ch, 0n), Some{vh}, eh) : {Hp.V.is(_, vh) == True{} : Bool};
              C.term.is_eq_refl(vh))
          +hheld = K.bool.and_i(Hp.V.is(SS.V.at(x, meta, st, ch, 0n), vh), r1, his, hr1)
          +hc1 : {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.cell{rh}, q, vh) == True{} : Bool} =
            K.bool.and_i(a1 && a3 && SS.V.held.at(x, meta, st, ch, 0n, vh), a5,
              K.bool.and_i(a1 && a3, SS.V.held.at(x, meta, st, ch, 0n, vh), K.bool.and_i(a1, a3, ha1, ha3), hheld), ha5)
          +hv1 = K.bool.or_r(Bool.not(El.Quan.live(q)), r3, hr3)
          +RT = STM.stm.RtInB(SX.sx.Roots(st, os, p_args, rs_caller), st, ch)
          +hq1 = K.bool.and_l(RT, STM.stm.RtInB(SX.sx.Roots(st, os, p_args, rs_caller), st, ct), hrt0)
          +hq2 = K.bool.and_r(RT, STM.stm.RtInB(SX.sx.Roots(st, os, p_args, rs_caller), st, ct), hrt0)
          +htl : {SS.ScrutValOk.con_tail(SS.V.at(x, meta, st, ct, 0n), Hp.Cx.ds(x), st, ct, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}) == True{} : Bool} =
            (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.at(x, meta, st, ct, 0n), Some{vt}, et) :
              {SS.ScrutValOk.con_tail(_, Hp.Cx.ds(x), st, ct, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}) == True{} : Bool};
              K.bool.and_i(r2 && r4, C.Term.is_eq(Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}), K.bool.and_i(r2, r4, hr2, hr4), C.term.is_eq_refl(Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}})))
          +hc2 : {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.con_tail{rt}, q, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}) == True{} : Bool} =
            K.bool.and_i(SS.ScrutValOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.con_tail{rt}, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}), El.Quan.live(q),
              K.bool.and_i(a2 && a4 && a6, SS.ScrutValOk.con_tail(SS.V.at(x, meta, st, ct, 0n), Hp.Cx.ds(x), st, ct, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}),
                K.bool.and_i(a2 && a4, a6, K.bool.and_i(a2, a4, ha2, ha4), ha6), htl), hq)
          +ev = C.term.is_eq_ok(v, Bk.Term.Tup{Bk.Quan.Q1{}, vh, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}}, hr5)
          hw2 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{rh, rt}, q, Bk.Term.Tup{Bk.Quan.Q1{}, vh, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
            (%ev : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{rh, rt}, q, _}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
          tg1b.prj_core(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, Cg.Cg.Scrut.con_pair{rh, rt}, Cg.Cg.Scrut.cell{rh}, Cg.Cg.Scrut.con_tail{rt}, hs, st, L, es, vh, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}, q, rest, os, p_args, rs_caller, sp, fs, bd, loop_in,
        eenv, erest, eown, hsx, hscs, hnp, hlv, hnm, hsg, hrtr, hrt0, hc1, hc2,
        K.bool.and_i(Bool.not(El.Quan.live(Bk.Quan.Q1{})) || El.Eval.vals(Hp.Cx.ds(x), vh, False{}), El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}, False{}), K.bool.or_r(Bool.not(El.Quan.live(Bk.Quan.Q1{})), El.Eval.vals(Hp.Cx.ds(x), vh, False{}), hr3), K.bool.and_i(Bool.not(El.Quan.live(Bk.Quan.Q1{})) || El.Eval.vals(Hp.Cx.ds(x), vt, False{}), El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Lab{Pg.Program.name.unit()}, False{}), K.bool.or_r(Bool.not(El.Quan.live(Bk.Quan.Q1{})), El.Eval.vals(Hp.Cx.ds(x), vt, False{}), hr4), {==})),
        hv1, {==}, K.bool.or_l(STM.stm.RtInB(SX.sx.Roots(st, os, p_args, rs_caller), st, Lg.St.reg(st, rh)), STM.stm.StB(st, Lg.St.reg(st, rh)), hq1), hq2, hq, hhd, hw2, er, tb, hfr, her)

def tg1b.pcp.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +rh: Nat, +rt: Nat,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rh}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +v: Bk.Term, +rest: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +erest: {STM.stm.scs(rest) == scruts : List<&2, Cg.Cg.Scrut>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hsx: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hscs: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, rest) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), body) == True{} : Bool},
  +hsg: {(SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || (SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || SG.tg5.Sg1(body, 2n+List.length(&2, STM.STM.Sc, rest), SS.ArgsDrop(next_p, p_args)))) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hrtr: {STM.stm.ScRt(rest, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hrt0: {STM.stm.ScRt1(Cg.Cg.Scrut.con_pair{rh, rt}, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hsv: {SS.ScrutValOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Cg.Cg.Scrut.con_pair{rh, rt}, v) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hhd: {(El.Quan.live(q) && STM.stm.AllLive(rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{rh, rt}, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  +c7 = SS.ScrutValOk.con_pair(SS.V.at(x, meta, st, Lg.St.reg(st, rh), 0n), SS.V.at(x, meta, st, Lg.St.reg(st, rt), 0n),
    Hp.Cx.ds(x), st, Lg.St.reg(st, rh), Lg.St.reg(st, rt), v)
  tg1b.pcp.mh(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, rh, rt, hs, st, L, es, q, v, rest, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, erest, eown, hsx, hscs, hnp, hlv, hnm, hsg, hrtr, hrt0,
    SS.V.at(x, meta, st, Lg.St.reg(st, rh), 0n), SS.V.at(x, meta, st, Lg.St.reg(st, rt), 0n), {==}, {==},
    K.bool.and_l(SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, rh) && SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, rt) &&
    Hp.V.in(x, st, L, Lg.St.reg(st, rh)) && Hp.V.in(x, st, L, Lg.St.reg(st, rt)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, rh)), x, st, L) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, rt)), x, st, L), c7, hsv), K.bool.and_r(SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, rh) && SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, rt) &&
    Hp.V.in(x, st, L, Lg.St.reg(st, rh)) && Hp.V.in(x, st, L, Lg.St.reg(st, rt)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, rh)), x, st, L) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, rt)), x, st, L), c7, hsv), hq, hhd, hw, er, tb, hfr, her)

def tg1b.pcp.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +rh: Nat, +rt: Nat,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rh}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +escr: {STM.stm.scs(ss) == Con{Cg.Cg.Scrut.con_pair{rh, rt}, scruts} : List<&2, Cg.Cg.Scrut>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {STM.stm.AllLive(ss) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match ss:
    case Nil{}:
      K.bool.tf(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg1b.is_nil(z), Nil{}, Con{Cg.Cg.Scrut.con_pair{rh, rt}, scruts}, escr))
    case Con{STM.STM.Sc{+sc, +q, +v}, +rest}:
      +esc = Equal.cong(List<&2, Cg.Cg.Scrut>, Cg.Cg.Scrut, z => tg1b.sc_hd(z), Con{sc, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.con_pair{rh, rt}, scruts}, escr)
      +erest = Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => tg1b.sc_tl(z), Con{sc, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.con_pair{rh, rt}, scruts}, escr)
      +hpreC : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{rh, rt}, q, v}, rest}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool} =
        (%esc : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{_, q, v}, rest}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool}; hpre)
      hwC : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{rh, rt}, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
        (%esc : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{_, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
      +k = Cg.Cg.ctx.arity(ctx)
      +b1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
      +sv = SS.ScrutValOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.con_pair{rh, rt}, v)
      +b2 = (sv && El.Quan.live(q)) && STM.stm.ScsOk(x, meta, k, nr, st, L, rest)
      +b3 = Nat.is_le(next_p, k)
      +ssC : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{rh, rt}, q, v}, rest}
      +b4 = (SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ssC)) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ssC))
      +b5 = STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Prj{body})
      +b6 = SG.tg5.Sg(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ssC), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(k, next_p)
      +r0 = STM.stm.ScRt1(Cg.Cg.Scrut.con_pair{rh, rt}, st, SX.sx.Roots(st, os, p_args, rs_caller))
      +r1 = STM.stm.ScRt(rest, st, SX.sx.Roots(st, os, p_args, rs_caller))
      +g6 = K.bool.and_l(b1 && b2 && b3 && b4 && b5 && b6, r0 && r1, hpreC)
      +h7 = K.bool.and_r(b1 && b2 && b3 && b4 && b5 && b6, r0 && r1, hpreC)
      +hrt0 = K.bool.and_l(r0, r1, h7)
      +hrtr = K.bool.and_r(r0, r1, h7)
      +g5 = K.bool.and_l(b1 && b2 && b3 && b4 && b5, b6, g6)
      +hsg = K.bool.and_r(b1 && b2 && b3 && b4 && b5, b6, g6)
      +g4 = K.bool.and_l(b1 && b2 && b3 && b4, b5, g5)
      +hnm = K.bool.and_r(b1 && b2 && b3 && b4, b5, g5)
      +g3 = K.bool.and_l(b1 && b2 && b3, b4, g4)
      +hlv = K.bool.and_r(b1 && b2 && b3, b4, g4)
      +g2 = K.bool.and_l(b1 && b2, b3, g3)
      +hnp = K.bool.and_r(b1 && b2, b3, g3)
      +hsx = K.bool.and_l(b1, b2, g2)
      +hb2 = K.bool.and_r(b1, b2, g2)
      +hsq = K.bool.and_l(sv && El.Quan.live(q), STM.stm.ScsOk(x, meta, k, nr, st, L, rest), hb2)
      +hscs = K.bool.and_r(sv && El.Quan.live(q), STM.stm.ScsOk(x, meta, k, nr, st, L, rest), hb2)
      +hsv = K.bool.and_l(sv, El.Quan.live(q), hsq)
      +hq = K.bool.and_r(sv, El.Quan.live(q), hsq)
      +hhdC : {(El.Quan.live(q) && STM.stm.AllLive(rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool} = hhd
      tg1b.pcp.fin(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, rh, rt, hs, st, L, es, q, v, rest, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, erest, eown, hsx, hscs, hnp, hlv, hnm, hsg, hrtr, hrt0, hsv, hq, hhdC, hwC, er, tb, hfr, her)

def tg1b.pcp.conv(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +rh: Nat, +rt: Nat,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rh}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{})) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_pair{rh, rt}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, s, mr, ul, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1b.pcp.go(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, rh, rt, hs, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in,
      eenv, escr, eown, hpre, hhd, hw, er, tb, hfr, her)

def tg1b.pcp.m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +rh: Nat, +rt: Nat,
  m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rh}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, body, False{}, m)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_pair{rh, rt}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{}, m):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tg1b.pcp.conv(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, rh, rt, hm)

def tg1b.case.prj_con_pair(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rh: Nat,
  +rt: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{rh, rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{rh, rt}, body})):
  match ih:
    case STM.STM.IH{fn}:
      tg1b.pcp.m(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, rh, rt,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rh}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
        fn(env, Con{Cg.Cg.Scrut.cell{rh}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body}))

# ---- prj of a con_tail: the tail cell and unit
def tg1b.pct.mt(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +rt: Nat,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rt}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +v: Bk.Term, +rest: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +erest: {STM.stm.scs(rest) == scruts : List<&2, Cg.Cg.Scrut>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hsx: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hscs: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, rest) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), body) == True{} : Bool},
  +hsg: {(SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || (SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || SG.tg5.Sg1(body, 2n+List.length(&2, STM.STM.Sc, rest), SS.ArgsDrop(next_p, p_args)))) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hrtr: {STM.stm.ScRt(rest, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hrt0: {STM.stm.ScRt1(Cg.Cg.Scrut.con_tail{rt}, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  mt: Maybe<&2, Bk.Term>,
  +et: {SS.V.at(x, meta, st, Lg.St.reg(st, rt), 0n) == mt : Maybe<&2, Bk.Term>},
  +h3: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, rt) && Hp.V.in(x, st, L, Lg.St.reg(st, rt)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, rt)), x, st, L) == True{} : Bool},
  +h4: {SS.ScrutValOk.con_tail(mt, Hp.Cx.ds(x), st, Lg.St.reg(st, rt), v) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hhd: {(El.Quan.live(q) && STM.stm.AllLive(rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match mt:
    case None{}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), h4)
    case Some{+vt}:
      +k = Cg.Cg.ctx.arity(ctx)
      +ct = Lg.St.reg(st, rt)
      +g = U32.to_nat(Lg.St.next(st))
      +a1 = SS.EnvRegValid(k, nr, rt)
      +a2 = Hp.V.in(x, st, L, ct)
      +a3 = Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), ct), x, st, L)
      +i2 = K.bool.and_l(a1 && a2, a3, h3)
      +ha3 = K.bool.and_r(a1 && a2, a3, h3)
      +ha1 = K.bool.and_l(a1, a2, i2)
      +ha2 = K.bool.and_r(a1, a2, i2)
      +r1 = Hp.V.rc(g, Lg.St.cells(st), ct, 0n)
      +r2 = El.Eval.vals(Hp.Cx.ds(x), vt, False{})
      +r3 = C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}})
      +j2 = K.bool.and_l(r1 && r2, r3, h4)
      +hr3 = K.bool.and_r(r1 && r2, r3, h4)
      +hr1 = K.bool.and_l(r1, r2, j2)
      +hr2 = K.bool.and_r(r1, r2, j2)
      +his : {Hp.V.is(SS.V.at(x, meta, st, ct, 0n), vt) == True{} : Bool} =
        (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.at(x, meta, st, ct, 0n), Some{vt}, et) : {Hp.V.is(_, vt) == True{} : Bool};
          C.term.is_eq_refl(vt))
      +hheld = K.bool.and_i(Hp.V.is(SS.V.at(x, meta, st, ct, 0n), vt), r1, his, hr1)
      +hc1 : {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.cell{rt}, q, vt) == True{} : Bool} =
        K.bool.and_i(a1 && a2 && SS.V.held.at(x, meta, st, ct, 0n, vt), a3,
          K.bool.and_i(a1 && a2, SS.V.held.at(x, meta, st, ct, 0n, vt), i2, hheld), ha3)
      +hv1 = K.bool.or_r(Bool.not(El.Quan.live(q)), r2, hr2)
      +hc2 : {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}) == True{} : Bool} =
        K.bool.and_i(C.Term.is_eq(Bk.Term.Lab{Pg.Program.name.unit()}, Bk.Term.Lab{Pg.Program.name.unit()}), El.Quan.live(q), C.term.is_eq_refl(Bk.Term.Lab{Pg.Program.name.unit()}), hq)
      +ev = C.term.is_eq_ok(v, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}, hr3)
      hw2 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
        (%ev : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q, _}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
      tg1b.prj_core(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, Cg.Cg.Scrut.con_tail{rt}, Cg.Cg.Scrut.cell{rt}, Cg.Cg.Scrut.unit{}, hs, st, L, es, vt, Bk.Term.Lab{Pg.Program.name.unit()}, q, rest, os, p_args, rs_caller, sp, fs, bd, loop_in,
        eenv, erest, eown, hsx, hscs, hnp, hlv, hnm, hsg, hrtr, hrt0, hc1, hc2,
        K.bool.and_i(Bool.not(El.Quan.live(Bk.Quan.Q1{})) || El.Eval.vals(Hp.Cx.ds(x), vt, False{}), El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Lab{Pg.Program.name.unit()}, False{}), K.bool.or_r(Bool.not(El.Quan.live(Bk.Quan.Q1{})), El.Eval.vals(Hp.Cx.ds(x), vt, False{}), hr2), {==}),
        hv1, {==}, K.bool.or_l(STM.stm.RtInB(SX.sx.Roots(st, os, p_args, rs_caller), st, Lg.St.reg(st, rt)), STM.stm.StB(st, Lg.St.reg(st, rt)), hrt0), {==}, hq, hhd, hw2, er, tb, hfr, her)

def tg1b.pct.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +rt: Nat,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rt}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +v: Bk.Term, +rest: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +erest: {STM.stm.scs(rest) == scruts : List<&2, Cg.Cg.Scrut>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hsx: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hscs: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, rest) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), body) == True{} : Bool},
  +hsg: {(SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || (SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || SG.tg5.Sg1(body, 2n+List.length(&2, STM.STM.Sc, rest), SS.ArgsDrop(next_p, p_args)))) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hrtr: {STM.stm.ScRt(rest, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hrt0: {STM.stm.ScRt1(Cg.Cg.Scrut.con_tail{rt}, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hsv: {SS.ScrutValOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Cg.Cg.Scrut.con_tail{rt}, v) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hhd: {(El.Quan.live(q) && STM.stm.AllLive(rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  +c4 = SS.ScrutValOk.con_tail(SS.V.at(x, meta, st, Lg.St.reg(st, rt), 0n), Hp.Cx.ds(x), st, Lg.St.reg(st, rt), v)
  tg1b.pct.mt(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, rt, hs, st, L, es, q, v, rest, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, erest, eown, hsx, hscs, hnp, hlv, hnm, hsg, hrtr, hrt0,
    SS.V.at(x, meta, st, Lg.St.reg(st, rt), 0n), {==},
    K.bool.and_l(SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, rt) && Hp.V.in(x, st, L, Lg.St.reg(st, rt)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, rt)), x, st, L), c4, hsv), K.bool.and_r(SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, rt) && Hp.V.in(x, st, L, Lg.St.reg(st, rt)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, rt)), x, st, L), c4, hsv), hq, hhd, hw, er, tb, hfr, her)

def tg1b.pct.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +rt: Nat,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rt}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +escr: {STM.stm.scs(ss) == Con{Cg.Cg.Scrut.con_tail{rt}, scruts} : List<&2, Cg.Cg.Scrut>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {STM.stm.AllLive(ss) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match ss:
    case Nil{}:
      K.bool.tf(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg1b.is_nil(z), Nil{}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}, escr))
    case Con{STM.STM.Sc{+sc, +q, +v}, +rest}:
      +esc = Equal.cong(List<&2, Cg.Cg.Scrut>, Cg.Cg.Scrut, z => tg1b.sc_hd(z), Con{sc, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}, escr)
      +erest = Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => tg1b.sc_tl(z), Con{sc, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}, escr)
      +hpreC : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q, v}, rest}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool} =
        (%esc : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{_, q, v}, rest}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool}; hpre)
      hwC : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
        (%esc : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{_, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
      +k = Cg.Cg.ctx.arity(ctx)
      +b1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
      +sv = SS.ScrutValOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.con_tail{rt}, v)
      +b2 = (sv && El.Quan.live(q)) && STM.stm.ScsOk(x, meta, k, nr, st, L, rest)
      +b3 = Nat.is_le(next_p, k)
      +ssC : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q, v}, rest}
      +b4 = (SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ssC)) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ssC))
      +b5 = STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Prj{body})
      +b6 = SG.tg5.Sg(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ssC), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(k, next_p)
      +r0 = STM.stm.ScRt1(Cg.Cg.Scrut.con_tail{rt}, st, SX.sx.Roots(st, os, p_args, rs_caller))
      +r1 = STM.stm.ScRt(rest, st, SX.sx.Roots(st, os, p_args, rs_caller))
      +g6 = K.bool.and_l(b1 && b2 && b3 && b4 && b5 && b6, r0 && r1, hpreC)
      +h7 = K.bool.and_r(b1 && b2 && b3 && b4 && b5 && b6, r0 && r1, hpreC)
      +hrt0 = K.bool.and_l(r0, r1, h7)
      +hrtr = K.bool.and_r(r0, r1, h7)
      +g5 = K.bool.and_l(b1 && b2 && b3 && b4 && b5, b6, g6)
      +hsg = K.bool.and_r(b1 && b2 && b3 && b4 && b5, b6, g6)
      +g4 = K.bool.and_l(b1 && b2 && b3 && b4, b5, g5)
      +hnm = K.bool.and_r(b1 && b2 && b3 && b4, b5, g5)
      +g3 = K.bool.and_l(b1 && b2 && b3, b4, g4)
      +hlv = K.bool.and_r(b1 && b2 && b3, b4, g4)
      +g2 = K.bool.and_l(b1 && b2, b3, g3)
      +hnp = K.bool.and_r(b1 && b2, b3, g3)
      +hsx = K.bool.and_l(b1, b2, g2)
      +hb2 = K.bool.and_r(b1, b2, g2)
      +hsq = K.bool.and_l(sv && El.Quan.live(q), STM.stm.ScsOk(x, meta, k, nr, st, L, rest), hb2)
      +hscs = K.bool.and_r(sv && El.Quan.live(q), STM.stm.ScsOk(x, meta, k, nr, st, L, rest), hb2)
      +hsv = K.bool.and_l(sv, El.Quan.live(q), hsq)
      +hq = K.bool.and_r(sv, El.Quan.live(q), hsq)
      +hhdC : {(El.Quan.live(q) && STM.stm.AllLive(rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool} = hhd
      tg1b.pct.fin(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, rt, hs, st, L, es, q, v, rest, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, erest, eown, hsx, hscs, hnp, hlv, hnm, hsg, hrtr, hrt0, hsv, hq, hhdC, hwC, er, tb, hfr, her)

def tg1b.pct.conv(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +rt: Nat,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rt}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{})) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, s, mr, ul, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1b.pct.go(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, rt, hs, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in,
      eenv, escr, eown, hpre, hhd, hw, er, tb, hfr, her)

def tg1b.pct.m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +rt: Nat,
  m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rt}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, body, False{}, m)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{}, m):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tg1b.pct.conv(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, rt, hm)

def tg1b.case.prj_con_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rt: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{rt}, body})):
  match ih:
    case STM.STM.IH{fn}:
      tg1b.pct.m(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, rt,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rt}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
        fn(env, Con{Cg.Cg.Scrut.cell{rt}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body}))

# ---- prj of a word_tail: the word value and unit
def tg1b.pwt.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +r: Nat, +sh: U32,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_val{r, sh}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +v: Bk.Term, +rest: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +erest: {STM.stm.scs(rest) == scruts : List<&2, Cg.Cg.Scrut>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hsx: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hscs: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, rest) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), body) == True{} : Bool},
  +hsg: {(SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || (SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) || SG.tg5.Sg1(body, 2n+List.length(&2, STM.STM.Sc, rest), SS.ArgsDrop(next_p, p_args)))) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hrtr: {STM.stm.ScRt(rest, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hrt0: {STM.stm.ScRt1(Cg.Cg.Scrut.word_tail{r, sh}, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hsv: {SS.ScrutValOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Cg.Cg.Scrut.word_tail{r, sh}, v) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hhd: {(El.Quan.live(q) && STM.stm.AllLive(rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{r, sh}, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  +k = Cg.Cg.ctx.arity(ctx)
  +c = Lg.St.reg(st, r)
  +w = Hp.Fd(2n, Lg.St.cells(st), c)
  +bits = Hp.Fd(3n, Lg.St.cells(st), c)
  +a5 = SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) &&
    U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.word()) && Hp.V.word.ok(w, bits) && U32.is_le(sh, w)
  +a6 = C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}})
  +h5 = K.bool.and_l(a5, a6, hsv)
  +h6 = K.bool.and_r(a5, a6, hsv)
  +hc1 : {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.word_val{r, sh}, q, Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh)))) == True{} : Bool} =
    K.bool.and_i(a5 && C.Term.is_eq(Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))), Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh)))), El.Quan.live(q),
      K.bool.and_i(a5, C.Term.is_eq(Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))), Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh)))), h5, C.term.is_eq_refl(Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))))), hq)
  +hc2 : {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}) == True{} : Bool} =
    K.bool.and_i(C.Term.is_eq(Bk.Term.Lab{Pg.Program.name.unit()}, Bk.Term.Lab{Pg.Program.name.unit()}), El.Quan.live(q), C.term.is_eq_refl(Bk.Term.Lab{Pg.Program.name.unit()}), hq)
  +ev = C.term.is_eq_ok(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}, h6)
  hw2 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{r, sh}, q, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ev : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{r, sh}, q, _}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg1b.prj_core(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, Cg.Cg.Scrut.word_tail{r, sh}, Cg.Cg.Scrut.word_val{r, sh}, Cg.Cg.Scrut.unit{}, hs, st, L, es, Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}, q, rest, os, p_args, rs_caller, sp, fs, bd, loop_in,
        eenv, erest, eown, hsx, hscs, hnp, hlv, hnm, hsg, hrtr, hrt0, hc1, hc2,
        K.bool.and_i(Bool.not(El.Quan.live(Bk.Quan.Q1{})) || El.Eval.vals(Hp.Cx.ds(x), Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))), False{}), El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Lab{Pg.Program.name.unit()}, False{}), K.bool.or_r(Bool.not(El.Quan.live(Bk.Quan.Q1{})), El.Eval.vals(Hp.Cx.ds(x), Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))), False{}), IP.st.vword.vals(Hp.Cx.ds(x), U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh)))), {==}),
        {==}, {==}, hrt0, {==}, hq, hhd, hw2, er, tb, hfr, her)

def tg1b.pwt.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +r: Nat, +sh: U32,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_val{r, sh}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +escr: {STM.stm.scs(ss) == Con{Cg.Cg.Scrut.word_tail{r, sh}, scruts} : List<&2, Cg.Cg.Scrut>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {STM.stm.AllLive(ss) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match ss:
    case Nil{}:
      K.bool.tf(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg1b.is_nil(z), Nil{}, Con{Cg.Cg.Scrut.word_tail{r, sh}, scruts}, escr))
    case Con{STM.STM.Sc{+sc, +q, +v}, +rest}:
      +esc = Equal.cong(List<&2, Cg.Cg.Scrut>, Cg.Cg.Scrut, z => tg1b.sc_hd(z), Con{sc, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.word_tail{r, sh}, scruts}, escr)
      +erest = Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => tg1b.sc_tl(z), Con{sc, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.word_tail{r, sh}, scruts}, escr)
      +hpreC : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{r, sh}, q, v}, rest}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool} =
        (%esc : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{_, q, v}, rest}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool}; hpre)
      hwC : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{r, sh}, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
        (%esc : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{_, q, v}, rest}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
      +k = Cg.Cg.ctx.arity(ctx)
      +b1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
      +sv = SS.ScrutValOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.word_tail{r, sh}, v)
      +b2 = (sv && El.Quan.live(q)) && STM.stm.ScsOk(x, meta, k, nr, st, L, rest)
      +b3 = Nat.is_le(next_p, k)
      +ssC : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{r, sh}, q, v}, rest}
      +b4 = (SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ssC)) || SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ssC))
      +b5 = STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Prj{body})
      +b6 = SG.tg5.Sg(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ssC), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(k, next_p)
      +r0 = STM.stm.ScRt1(Cg.Cg.Scrut.word_tail{r, sh}, st, SX.sx.Roots(st, os, p_args, rs_caller))
      +r1 = STM.stm.ScRt(rest, st, SX.sx.Roots(st, os, p_args, rs_caller))
      +g6 = K.bool.and_l(b1 && b2 && b3 && b4 && b5 && b6, r0 && r1, hpreC)
      +h7 = K.bool.and_r(b1 && b2 && b3 && b4 && b5 && b6, r0 && r1, hpreC)
      +hrt0 = K.bool.and_l(r0, r1, h7)
      +hrtr = K.bool.and_r(r0, r1, h7)
      +g5 = K.bool.and_l(b1 && b2 && b3 && b4 && b5, b6, g6)
      +hsg = K.bool.and_r(b1 && b2 && b3 && b4 && b5, b6, g6)
      +g4 = K.bool.and_l(b1 && b2 && b3 && b4, b5, g5)
      +hnm = K.bool.and_r(b1 && b2 && b3 && b4, b5, g5)
      +g3 = K.bool.and_l(b1 && b2 && b3, b4, g4)
      +hlv = K.bool.and_r(b1 && b2 && b3, b4, g4)
      +g2 = K.bool.and_l(b1 && b2, b3, g3)
      +hnp = K.bool.and_r(b1 && b2, b3, g3)
      +hsx = K.bool.and_l(b1, b2, g2)
      +hb2 = K.bool.and_r(b1, b2, g2)
      +hsq = K.bool.and_l(sv && El.Quan.live(q), STM.stm.ScsOk(x, meta, k, nr, st, L, rest), hb2)
      +hscs = K.bool.and_r(sv && El.Quan.live(q), STM.stm.ScsOk(x, meta, k, nr, st, L, rest), hb2)
      +hsv = K.bool.and_l(sv, El.Quan.live(q), hsq)
      +hq = K.bool.and_r(sv, El.Quan.live(q), hsq)
      +hhdC : {(El.Quan.live(q) && STM.stm.AllLive(rest)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, rest)) == True{} : Bool} = hhd
      tg1b.pwt.fin(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, r, sh, hs, st, L, es, q, v, rest, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, erest, eown, hsx, hscs, hnp, hlv, hnm, hsg, hrtr, hrt0, hsv, hq, hhdC, hwC, er, tb, hfr, her)

def tg1b.pwt.conv(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +r: Nat, +sh: U32,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_val{r, sh}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, body, s, mr, ul, False{})) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_tail{r, sh}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, s, mr, ul, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1b.pwt.go(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, r, sh, hs, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in,
      eenv, escr, eown, hpre, hhd, hw, er, tb, hfr, her)

def tg1b.pwt.m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term, +r: Nat, +sh: U32,
  m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_val{r, sh}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, body, False{}, m)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_tail{r, sh}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{}, m):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tg1b.pwt.conv(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, s, mr, ul, r, sh, hm)

def tg1b.case.prj_word_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{r, sh}, body})):
  match ih:
    case STM.STM.IH{fn}:
      tg1b.pwt.m(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, body, r, sh,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.word_val{r, sh}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
        fn(env, Con{Cg.Cg.Scrut.word_val{r, sh}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body}))

