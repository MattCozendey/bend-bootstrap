# compiler: the exit statement Cg.bail (owned items dropped; status 4 or 2)
# ==========================================================================
#
# stb.bail: from a frame whose roots are the owned items, then the params, then
# rs_caller, Cg.bail(ctx, owned) frees the owned items. If the loop register is
# 0 it sets st = 4 and cont = 0 and keeps the params as roots. Else it rebuilds
# the call term (Ref self_k) applied to the params in the scratch register ta,
# moves it into res, and sets st = 2 and cont = 0. The post's last part has the
# heap shape of sem_tree's TreePost.of codes 2 and 4.
#
# The rebuilt App nodes take Q2 from the loop register's bits and the other
# quantities from the qmask bits, so the term in res is CallTerm(self_k, p_args).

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
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_image.bend as Img
import ./sem_vm.bend as VM
import ./sem_expr.bend as SE

# Types
# -----

# The routine contracts that bail uses, in a copyable Data box
type stb.Kit<+extra: List<&2, Cr.Cir.Func>> is Data:
  stb.Kit{dec: SE.DecSS(extra), mk: stb.MakeAppSS(extra)}

# Functions
# ---------

def stb.kdec(+extra: List<&2, Cr.Cir.Func>, +b: stb.Kit<extra>) -> SE.DecSS(extra):
  match b:
    case stb.Kit{d, _}:
      d

def stb.kmk(+extra: List<&2, Cr.Cir.Func>, +b: stb.Kit<extra>) -> stb.MakeAppSS(extra):
  match b:
    case stb.Kit{_, m}:
      m

# the App node that build_self_apps makes: ta := App{q, ta, rb}
def stb.app_make(+dst: Nat, +rb: Nat, +q: Bk.Quan) -> Cr.Cir.Stmt:
  Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
    Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(rb))

# the App node of the else arm, with the quantity value a
def stb.app_make_a(+dst: Nat, +rb: Nat, +a: U32) -> Cr.Cir.Stmt:
  Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(a, 6n))),
    Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(rb))

# the step of build_self_apps for param p: loop := loop >> 1, then App{Q2} if bit 0, else App{qmask bit p}
def stb.stp(+ar: Nat, +qm: U32, +p: Nat) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.shr(Mc.M.g(Cg.Cg.r.loop(ar)), Mc.M.c(1))),
    Mc.M.if(Mc.M.and(Mc.M.g(Cg.Cg.r.loop(ar)), Mc.M.c(1)), stb.app_make(Cg.Cg.r.ta(ar), p, Bk.Quan.Q2{}),
      stb.app_make_a(Cg.Cg.r.ta(ar), p, U32.and(U32.shrn(qm, p), 1)))}

# The CgH-level form of R.make.spec for an App node over two owned roots (the
# roots of dst and rb at the head of the roots become the node's children)
def stb.MakeAppSS(+extra: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+nregs:Nat -> @+st:Cr.Cir.State -> @+L:List<&2, U32> ->
  @+rs:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+dst:Nat -> @+rb:Nat -> @+q:Bk.Quan ->
  @+ta:Bk.Term -> @+tb:Bk.Term ->
  @+mp:VM.MetaPrimOk(x, meta) ->
  @+rm:VM.RefMetaOk(x, meta, Lg.St.cells(st)) ->
  @+hic:{Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool} ->
  @+hd:{Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool} ->
  @+hb:{Nat.is_lt(rb, Lg.St.nregs(st)) == True{} : Bool} ->
  @+hne:{Nat.is_eq(dst, rb) == False{} : Bool} ->
  @+hh:{SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, dst), 0n, ta}, Con{Hp.Rt{Lg.St.reg(st, rb), 0n, tb}, rs}}, sp, fs, []) == True{} : Bool} ->
  Lg.Tot.go(R.Funcs(extra), True{}, stb.app_make(dst, rb, q), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => SE.MakePost(x, meta, nregs, st, L, rs, sp, fs, dst, 0, 0, 0,
      Bk.Term.App{q, ta, tb}, R.Alloc.cell(st), s1), Lg.No)

# A static image cell that reads as Ref{k} can be added as a root (sem_expr_main2's
# sx2.img.root, for v = Ref{k})
def stb.RootSS() -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+nregs:Nat -> @+st:Cr.Cir.State -> @+L:List<&2, U32> ->
  @+rs:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+c:U32 -> @+k:List<&2, Word(8n)> ->
  @+hh:{SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool} ->
  @+hat:{SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), c, Bk.Term.Ref{k}) == True{} : Bool} ->
  {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, Bk.Term.Ref{k}) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}

# bit 0 of a word is 0 or 1
def stb.wand_zero(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), stb.wand_zero(p, t))
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), stb.wand_zero(p, t))

def stb.bit.go(b: Bool, +t: Word(31n)) ->
  Or({U32.and(U32{WCon{b, t}}, 1) == 0 : U32}, {U32.and(U32{WCon{b, t}}, 1) == 1 : U32}):
  match b:
    case False{}:
      Inl{Equal.cong(Word(31n), U32, z => U32{WCon{False{}, z}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), stb.wand_zero(31n, t))}
    case True{}:
      Inr{Equal.cong(Word(31n), U32, z => U32{WCon{True{}, z}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), stb.wand_zero(31n, t))}

def stb.bit(w: U32) -> Or({U32.and(w, 1) == 0 : U32}, {U32.and(w, 1) == 1 : U32}):
  match w:
    case U32{wv}:
      match wv:
        case WCon{b, t}:
          stb.bit.go(b, t)

# registers: a set keeps the others; equal register lists give equal registers
def stb.kept_set_st(st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(Lg.St.set(st, r, v)), [r], 0n) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, _, _, _, _, _, _, _, _, _, _}:
      LgP.lg.regs.kept_set(regs, r, v, 0n)

def stb.reg_of_regs(+s: Cr.Cir.State, +s2: Cr.Cir.State, +r: Nat,
  +h: {Lg.St.regs(s) == Lg.St.regs(s2) : List<&2, U32>}) -> {Lg.St.reg(s, r) == Lg.St.reg(s2, r) : U32}:
  Equal.trans(U32, Lg.St.reg(s, r), Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s), r), 0), Lg.St.reg(s2, r),
    Equal.sym(U32, Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s), r), 0), Lg.St.reg(s, r), SE.se.st_reg.regs(s, r)),
    (%Equal.sym(List<&2, U32>, Lg.St.regs(s), Lg.St.regs(s2), h) :
      {Maybe.default(&2, U32, List.get(&2, U32, _, r), 0) == Lg.St.reg(s2, r) : U32}; SE.se.st_reg.regs(s2, r)))


def stb.Post.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +loop_in: Bool, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +st2: Cr.Cir.State
) -> Type:
  match code_n:
    case 2n:
      &L2:List<&2, U32> -> &u:Bk.Term ->
        {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []) &&
          SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        {loop_in && C.Term.is_eq(u, SS.CallTerm(sk, p_args)) == True{} : Bool}
    case 4n:
      &L2:List<&2, U32> ->
        {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) &&
          SS.MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case _:
      Empty

# The post of Cg.bail: frame kept, and the shape of TreePost.of code 2 or 4
def stb.Post(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +loop_in: Bool, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +st2: Cr.Cir.State
) -> Type:
  {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
  stb.Post.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm,
    loop_in, st, p_args, rs_caller, sp, fs, bd, st2)

# the parts of Cg.bail after the frees
def stb.cond(+ar: Nat) -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.g(Cg.Cg.r.loop(ar)), Mc.M.c(0))

def stb.s_then(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(4)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])

def stb.s_rest(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
    Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])

def stb.s_else(+ar: Nat, +qm: U32, +c: U32) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.c(c)), Cg.Cg.build_self_apps(ar, qm, ar, Cg.Cg.r.ta(ar)),
    Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
    Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])

# small facts
def stb.kept_len(rs1: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +h: {Lg.Regs.kept(rs1, rs2, ws, i) == True{} : Bool}) ->
  {List.length(&2, U32, rs2) == List.length(&2, U32, rs1) : Nat}:
  match rs1 rs2:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +xr} Con{+b, +yr}:
      +h2 = K.bool.and_r(K.Has(ws, i) || U32.is_eq(a, b), Lg.Regs.kept(xr, yr, ws, 1n+i), h)
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, yr), List.length(&2, U32, xr), stb.kept_len(xr, yr, ws, 1n+i, h2))
    case Nil{} Con{_, _}:
      K.bool.ff({List.length(&2, U32, rs2) == List.length(&2, U32, Nil{}) : Nat}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({List.length(&2, U32, Nil{}) == List.length(&2, U32, rs1) : Nat}, h)

def stb.reg_kept(+s0: Cr.Cir.State, +s: Cr.Cir.State, +ws: List<&2, Nat>, +r: Nat,
  +hk: {Lg.Regs.kept(Lg.St.regs(s0), Lg.St.regs(s), ws, 0n) == True{} : Bool},
  +hw: {K.Has(ws, r) == False{} : Bool}) -> {Lg.St.reg(s, r) == Lg.St.reg(s0, r) : U32}:
  +eg = LgP.lg.regs.kept_get(Lg.St.regs(s0), Lg.St.regs(s), ws, 0n, r, hk, hw)
  Equal.trans(U32, Lg.St.reg(s, r), Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s), r), 0), Lg.St.reg(s0, r),
    Equal.sym(U32, Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s), r), 0), Lg.St.reg(s, r), SE.se.st_reg.regs(s, r)),
    Equal.trans(U32, Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s), r), 0),
      Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s0), r), 0), Lg.St.reg(s0, r),
      Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0),
        List.get(&2, U32, Lg.St.regs(s), r), List.get(&2, U32, Lg.St.regs(s0), r), eg),
      SE.se.st_reg.regs(s0, r)))

def stb.room_shrink(+x: Hp.Cx, +n: Nat, +L2: List<&2, U32>, +L: List<&2, U32>, bd: SS.Bound,
  +hle: {Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) == True{} : Bool},
  hr: SE.BdRoom(x, n, L, bd)) -> SE.BdRoom(x, n, L2, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      SE.se.nat_le_trans(Nat.add(n, List.length(&2, U32, L2)), Nat.add(n, List.length(&2, U32, L)), cap,
        SE.se.nat_le_add_both(n, n, List.length(&2, U32, L2), List.length(&2, U32, L), SE.se.nat_le_refl(n), hle), hr)

def stb.room_split.fin(+n: Nat, +lj: Nat, +cap: Nat,
  +hr: {Nat.is_le(1n+Nat.add(n, lj), cap) == True{} : Bool}, -G: Type,
  k: {Nat.is_le(1n+lj, cap) == True{} : Bool} -> {Nat.is_le(1n+lj, cap) == True{} : Bool} ->
    {Nat.is_le(Nat.add(n, 1n+lj), cap) == True{} : Bool} -> G) -> G:
  +h1 : {Nat.is_le(1n+lj, cap) == True{} : Bool} =
    SE.se.nat_le_trans(1n+lj, 1n+Nat.add(n, lj), cap, SE.se.nat_le_add_l(n, lj), hr)
  +h2 : {Nat.is_le(Nat.add(n, 1n+lj), cap) == True{} : Bool} =
    %Equal.sym(Nat, Nat.add(n, 1n+lj), 1n+Nat.add(n, lj), N.add_succ_r(n, lj)) : {Nat.is_le(_, cap) == True{} : Bool}
    hr
  k(h1, h1, h2)

def stb.room_split(+x: Hp.Cx, +n: Nat, +Lj: List<&2, U32>, +A: U32, bd: SS.Bound,
  hr: SE.BdRoom(x, 1n+n, Lj, bd), -G: Type,
  k: SE.BdRoom(x, 1n, Lj, bd) -> SE.BdRoom(x, 1n, Lj, bd) -> SE.BdRoom(x, n, Con{A, Lj}, bd) -> G) -> G:
  match bd:
    case SS.Bound.any{}:
      k(Unit{}, Unit{}, Unit{})
    case SS.Bound.fin{_, _, +cap}:
      stb.room_split.fin(n, List.length(&2, U32, Lj), cap, hr, G, k)

def stb.h307(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  +h = SE.se.mk.room(x, meta, nregs, st, L, rs, sp, fs, hh)
  +f1 = SS.ImgOK(x, meta, Lg.St.cells(st))
  +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +g9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, h)
  +g8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g9)
  +g7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g8)
  +g6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g7)
  +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g6)
  +g4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
  +g3 = K.bool.and_l(f1 && f2 && f3, f4, g4)
  +g2 = K.bool.and_l(f1 && f2, f3, g3)
  +hi = K.bool.and_l(f1, f2, g2)
  +a1 = U32.is_le(307, Hp.Cx.im(x))
  +a2 = SS.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st))
  +a3 = Hp.ImgOK.bytes(256n, 0, Lg.St.cells(st))
  +a4 = Hp.ImgOK.table(Mc.Img.table([]), Lg.St.cells(st), Mc.I.table())
  +a5 = SS.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.book())
  K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5, hi))))

# se.da.step, also keeping |L2| <= |L0|
def stb.da.step(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st0: Cr.Cir.State, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L0: List<&2, U32>, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  hacc: SE.se.DecAcc(x, meta, st0, st, L, bd),
  +hle: {Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L0)) == True{} : Bool},
  +hreg: {Lg.St.regs(st) == Lg.St.regs(st0) : List<&2, U32>},
  q1: SE.se.DecPost(x, meta, nregs, st, L, rs, sp, fs, s1),
  -G: Type,
  k: @+L2:List<&2, U32> -> @+hcg:{SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) == True{} : Bool} ->
    @hacc2:SE.se.DecAcc(x, meta, st0, s1, L2, bd) ->
    @+hle2:{Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L0)) == True{} : Bool} ->
    @+hreg2:{Lg.St.regs(s1) == Lg.St.regs(st0) : List<&2, U32>} -> G) -> G:
  (+L2, (+hdb, +hregs1)) = q1
  +hcg = SE.se.decb.cgh(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  hacc2 = SE.se.dec_acc.step(x, meta, nregs, st0, st, s1, L, L2, rs, sp, fs, bd, hacc, hdb)
  +hreg2 = Equal.trans(List<&2, U32>, Lg.St.regs(s1), Lg.St.regs(st), Lg.St.regs(st0), hregs1, hreg)
  +hshr = SE.se.decb.shrunk(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  +hle2 = SE.se.nat_le_trans(List.length(&2, U32, L2), List.length(&2, U32, L), List.length(&2, U32, L0),
    K.bool.and_r(R.Live.sub(L2, L), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), hshr), hle)
  k(L2, hcg, hacc2, hle2, hreg2)

# se.da.own, with a Kit box and the live list's length kept below |L0|
def stb.da.own(+os: List<&2, SS.OwnItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>, +L: List<&2, U32>, +tail: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hh: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.OwnItems.rts(st0, os), tail), sp, fs, []) == True{} : Bool},
  hacc: SE.se.DecAcc(x, meta, st0, st, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(st0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool},
  +hle: {Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L0)) == True{} : Bool},
  +hreg: {Lg.St.regs(st) == Lg.St.regs(st0) : List<&2, U32>},
  +hin: {SE.se.RegsLt(SS.OwnItems.regs(os), Lg.St.nregs(st0)) == True{} : Bool},
  +hk: stb.Kit<extra>,
  +nxt: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type,
  k: @+s:Cr.Cir.State -> @+L2:List<&2, U32> ->
    @+hcg:{SS.CgH(x, meta, nregs, s, L2, tail, sp, fs, []) == True{} : Bool} ->
    @hacc2:SE.se.DecAcc(x, meta, st0, s, L2, bd) ->
    @+hle2:{Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L0)) == True{} : Bool} ->
    @+hreg2:{Lg.St.regs(s) == Lg.St.regs(st0) : List<&2, U32>} ->
    SS.Exec(x, bd, R.Funcs(extra), nxt, s, Q)) ->
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_list(SS.OwnItems.regs(os)), st,
    s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)):
  match os:
    case Nil{}:
      SE.se.exec.nop(x, bd, R.Funcs(extra), st, s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q),
        k(st, L, hh, hacc, hle, hreg))
    case Con{SS.OwnItem{+rr, +tt}, +more}:
      (+hsa0, +hmem0) = hacc
      +hlt = K.bool.and_l(Nat.is_lt(rr, Lg.St.nregs(st0)), SE.se.RegsLt(SS.OwnItems.regs(more), Lg.St.nregs(st0)), hin)
      +hin2 = K.bool.and_r(Nat.is_lt(rr, Lg.St.nregs(st0)), SE.se.RegsLt(SS.OwnItems.regs(more), Lg.St.nregs(st0)), hin)
      +hr = SE.se.da.reg(st, st0, rr, hreg, hlt)
      +rs_pass : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st0, more), tail)
      Q2 : Cr.Cir.State -> Type =
        s1 => SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_list(SS.OwnItems.regs(more)), s1,
          s2 => SS.Exec(x, bd, R.Funcs(extra), nxt, s2, Q))
      decEx = SE.se.dec.exec(x, meta, extra, nregs, st, L, rs_pass, sp, fs, rr, Lg.St.reg(st0, rr), 0n, tt, bd, hh, hr,
        mp, SE.se.g.rm(x, meta, st0, st, rm0, hsa0), SE.se.g.ic(x, meta, st0, st, rm0, hic0, hsa0),
        stb.kdec(extra, hk), Q2,
        +s1 => q1 =>
          stb.da.step(x, meta, nregs, st0, st, s1, L0, L, rs_pass, sp, fs, bd, (hsa0, hmem0), hle, hreg, q1, Q2(s1),
            +L2 => +hcg => hacc2 => +hle2 => +hreg2 =>
              stb.da.own(more, x, meta, extra, nregs, st0, s1, L0, L2, tail, sp, fs, bd, hcg, hacc2, mp, rm0, hic0, hle2, hreg2, hin2, hk, nxt, Q, k)))
      SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.dec(rr), Cg.Cg.dec_list(SS.OwnItems.regs(more)), st,
        s2 => SS.Exec(x, bd, R.Funcs(extra), nxt, s2, Q), decEx)

# set st = code, then cont = 0
def stb.sets(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ar: Nat, +code: U32,
  +st: Cr.Cir.State, +RS: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s3: Cr.Cir.State, +L3: List<&2, U32>,
  +hcg3: {SS.CgH(x, meta, nregs, s3, L3, RS, sp, fs, []) == True{} : Bool},
  +hsa3: {SS.SameFixed(st, s3) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)) == True{} : Bool},
  +hm3: {SS.MemOk(x, st, s3, L3, bd) == True{} : Bool},
  +hst_lt: {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(s3)) == True{} : Bool},
  +hct_lt: {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s3)) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  k: @+e_st:{Lg.St.reg(Lg.St.set(Lg.St.set(s3, Cg.Cg.r.st(ar), code), Cg.Cg.r.cont(ar), 0), Cg.Cg.r.st(ar)) == code : U32} ->
    @+e_ct:{Lg.St.reg(Lg.St.set(Lg.St.set(s3, Cg.Cg.r.st(ar), code), Cg.Cg.r.cont(ar), 0), Cg.Cg.r.cont(ar)) == 0 : U32} ->
    @+hcg5:{SS.CgH(x, meta, nregs, Lg.St.set(Lg.St.set(s3, Cg.Cg.r.st(ar), code), Cg.Cg.r.cont(ar), 0), L3, RS, sp, fs, []) == True{} : Bool} ->
    @+hm5:{SS.MemOk(x, st, Lg.St.set(Lg.St.set(s3, Cg.Cg.r.st(ar), code), Cg.Cg.r.cont(ar), 0), L3, bd) == True{} : Bool} ->
    @+hsa5:{SS.SameFixed(st, Lg.St.set(Lg.St.set(s3, Cg.Cg.r.st(ar), code), Cg.Cg.r.cont(ar), 0)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(Lg.St.set(Lg.St.set(s3, Cg.Cg.r.st(ar), code), Cg.Cg.r.cont(ar), 0))) == True{} : Bool} ->
    Q(Lg.St.set(Lg.St.set(s3, Cg.Cg.r.st(ar), code), Cg.Cg.r.cont(ar), 0))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s3, Q):
  +hsf = K.bool.and_l(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)), hsa3)
  +hag = K.bool.and_r(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)), hsa3)
  +s4 : Cr.Cir.State = Lg.St.set(s3, Cg.Cg.r.st(ar), code)
  +en4 : {Lg.St.nregs(s4) == Lg.St.nregs(s3) : Nat} = SE.se.rv.st_set_nregs(s3, Cg.Cg.r.st(ar), code)
  +hct_lt4 : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s4)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), en4) : {Nat.is_lt(Cg.Cg.r.cont(ar), _) == True{} : Bool}
    hct_lt
  +s5 : Cr.Cir.State = Lg.St.set(s4, Cg.Cg.r.cont(ar), 0)
  +hlt_a2 : {Nat.is_lt(ar, 2n+ar) == True{} : Bool} = SE.se.nat_lt_of_succ_le(ar, 2n+ar, SE.se.nat_le_add_l(1n, 1n+ar))
  +hne : {Nat.is_eq(Cg.Cg.r.cont(ar), Cg.Cg.r.st(ar)) == False{} : Bool} = SE.se.nat_ne_gt(2n+ar, ar, hlt_a2)
  +e_st5 : {Lg.St.reg(s5, Cg.Cg.r.st(ar)) == code : U32} =
    Equal.trans(U32, Lg.St.reg(s5, Cg.Cg.r.st(ar)), Lg.St.reg(s4, Cg.Cg.r.st(ar)), code,
      SE.se.tr.st_set_reg_miss(s4, Cg.Cg.r.cont(ar), Cg.Cg.r.st(ar), 0, hne),
      SE.se.tr.st_set_reg_hit(s3, Cg.Cg.r.st(ar), code, hst_lt))
  +e_ct5 : {Lg.St.reg(s5, Cg.Cg.r.cont(ar)) == 0 : U32} = SE.se.tr.st_set_reg_hit(s4, Cg.Cg.r.cont(ar), 0, hct_lt4)
  +g4 : {SS.CgH(x, meta, nregs, s5, L3, RS, sp, fs, []) == True{} : Bool} =
    SE.se.tr.cgh_set(x, meta, nregs, s4, Cg.Cg.r.cont(ar), 0, L3, RS, sp, fs, [],
      SE.se.tr.cgh_set(x, meta, nregs, s3, Cg.Cg.r.st(ar), code, L3, RS, sp, fs, [], hcg3))
  +g5 : {SS.MemOk(x, st, s5, L3, bd) == True{} : Bool} =
    SE.se.tr.memok_set_r(x, st, s4, Cg.Cg.r.cont(ar), 0, L3, bd, SE.se.tr.memok_set_r(x, st, s3, Cg.Cg.r.st(ar), code, L3, bd, hm3))
  +sfa = K.bool.and_i(SS.SameFixed(st, s5), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s5)),
    SE.se.tr.same_fixed_set_r(st, s4, Cg.Cg.r.cont(ar), 0, SE.se.tr.same_fixed_set_r(st, s3, Cg.Cg.r.st(ar), code, hsf)),
    SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), s4, Cg.Cg.r.cont(ar), 0,
      SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), s3, Cg.Cg.r.st(ar), code, hag)))
  q5 : Q(s5) = k(e_st5, e_ct5, g4, g5, sfa)
  exNop = SE.se.exec.nop(x, bd, R.Funcs(extra), s5, Q, q5)
  exCt = SE.se.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.cont(ar), Mc.M.c(0), s4, 0,
    s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s, Q), {==}, hct_lt4, exNop)
  exCtS = SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)), Mc.M.do([]), s4, Q, exCt)
  exSt = SE.se.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.st(ar), Mc.M.c(code), s3, code,
    s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s, Q), {==}, hst_lt, exCtS)
  SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)),
    Mc.M.do([Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s3, Q, exSt)

# loop == 0: st = 4, cont = 0, the params stay as roots
def stb.then(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s: Cr.Cir.State, +L2: List<&2, U32>,
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool},
  +hcg: {SS.CgH(x, meta, nregs, s, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  hacc2: SE.se.DecAcc(x, meta, st, s, L2, bd),
  +hreg2: {Lg.St.regs(s) == Lg.St.regs(st) : List<&2, U32>}) ->
  SS.Exec(x, bd, R.Funcs(extra), stb.s_then(ar), s,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1,
      s2 => stb.Post(x, meta, nregs, sk, ar, qm, False{}, st, p_args, rs_caller, sp, fs, bd, s2))):
  (+hsa, +hm) = hacc2
  +tail = List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)
  +en : {Lg.St.nregs(s) == Lg.St.nregs(st) : Nat} =
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(s), Lg.St.regs(st), hreg2)
  +h7s : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s), Lg.St.nregs(st), en) : {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
    h7
  +hst_lt = SE.se.nat_lt_via(ar, Cg.Cg.r.first(ar), Lg.St.nregs(s), SE.se.nat_lt_add7(ar), h7s)
  +hct_lt = SE.se.nat_lt_via(Cg.Cg.r.cont(ar), Cg.Cg.r.first(ar), Lg.St.nregs(s), SE.se.nat_lt_cont(ar), h7s)
  Qp : Cr.Cir.State -> Type = s2 => stb.Post(x, meta, nregs, sk, ar, qm, False{}, st, p_args, rs_caller, sp, fs, bd, s2)
  stb.sets(x, meta, extra, nregs, ar, 4, st, tail, sp, fs, bd, s, L2, hcg, hsa, hm, hst_lt, hct_lt,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1, Qp),
    +e_st => +e_ct => +hcg5 => +hm5 => +hsa5 =>
      +s5 = Lg.St.set(Lg.St.set(s, Cg.Cg.r.st(ar), 4), Cg.Cg.r.cont(ar), 0)
      +gz : {U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar))) == True{} : Bool} =
        %Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.cont(ar)), 0, e_ct) : {U32.is_zero(_) == True{} : Bool}
        {==}
      +bA = U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar)))
      +bB = SS.CgH(x, meta, nregs, s5, L2, tail, sp, fs, [])
      +bC = SS.MemOk(x, st, s5, L2, bd)
      +bo = K.bool.and_i(Bool.not(False{}) && bA && bB, bC,
        K.bool.and_i(Bool.not(False{}) && bA, bB, K.bool.and_i(Bool.not(False{}), bA, {==}, gz), hcg5), hm5)
      post4 : stb.Post.of(4n, x, meta, nregs, sk, ar, qm, False{}, st, p_args, rs_caller, sp, fs, bd, s5) = (L2, bo)
      post : Qp(s5) = (hsa5,
        (%Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.st(ar)), 4, e_st) :
          stb.Post.of(U32.to_nat(_), x, meta, nregs, sk, ar, qm, False{}, st, p_args, rs_caller, sp, fs, bd, s5);
          post4))
      SE.se.exec.nop(x, bd, R.Funcs(extra), s5, Qp, post))

# the loop invariant of build_self_apps after j params: ta holds the spine of the
# first j params over Ref self_k; the rest are still roots in their registers,
# and the loop register holds the Q2 bits of the rest
def stb.Inv(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +st: Cr.Cir.State, +s0: Cr.Cir.State, +j: Nat, +s: Cr.Cir.State) -> Type:
  &rest:List<&2, El.Arg> -> &acc:Bk.Term -> &Lj:List<&2, U32> ->
    {El.Term.spine(rest, acc) == SS.CallTerm(sk, p_args) : Bk.Term} &
    {Nat.add(j, List.length(&2, El.Arg, rest)) == ar : Nat} &
    {SS.CgH(x, meta, nregs, s, Lj, Con{Hp.Rt{Lg.St.reg(s, Cg.Cg.r.ta(ar)), 0n, acc},
      List.append(&2, Hp.Rt, SS.ParamRts.go(s0, rest, j), rs_caller)}, sp, fs, []) == True{} : Bool} &
    {Lg.Regs.kept(Lg.St.regs(s0), Lg.St.regs(s), [Cg.Cg.r.ta(ar), Cg.Cg.r.loop(ar)], 0n) == True{} : Bool} &
    {SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) == True{} : Bool} &
    {SS.MemOk(x, st, s, Lj, bd) == True{} : Bool} &
    SE.BdRoom(x, List.length(&2, El.Arg, rest), Lj, bd) &
    {SS.ArgsMatchMask(Hp.Cx.ds(x), rest, qm, j) && SS.LoopBits(rest, Lg.St.reg(s, Cg.Cg.r.loop(ar))) == True{} : Bool}

def stb.step.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +st: Cr.Cir.State, +s0: Cr.Cir.State, +p: Nat, +q1: Bk.Quan, +rest2: List<&2, El.Arg>, +acc: Bk.Term, +t: Bk.Term,
  +Lj: List<&2, U32>, +s: Cr.Cir.State, +s1: Cr.Cir.State,
  +e1: {El.Term.spine(rest2, Bk.Term.App{q1, acc, t}) == SS.CallTerm(sk, p_args) : Bk.Term},
  +e2: {Nat.add(1n+p, List.length(&2, El.Arg, rest2)) == ar : Nat},
  +hk0: {Lg.Regs.kept(Lg.St.regs(s0), Lg.St.regs(s), [Cg.Cg.r.ta(ar), Cg.Cg.r.loop(ar)], 0n) == True{} : Bool},
  +hsa: {SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) == True{} : Bool},
  +hm: {SS.MemOk(x, st, s, Lj, bd) == True{} : Bool},
  r1: SE.BdRoom(x, 1n, Lj, bd),
  r2: SE.BdRoom(x, List.length(&2, El.Arg, rest2), Con{R.Alloc.cell(s), Lj}, bd),
  +hbr: {SS.ArgsMatchMask(Hp.Cx.ds(x), rest2, qm, 1n+p) && SS.LoopBits(rest2, Lg.St.reg(s, Cg.Cg.r.loop(ar))) == True{} : Bool},
  +mp: {SE.MakeB(x, meta, nregs, s, Lj, List.append(&2, Hp.Rt, SS.ParamRts.go(s0, rest2, 1n+p), rs_caller), sp, fs,
    Cg.Cg.r.ta(ar), 0, 0, 0, Bk.Term.App{q1, acc, t}, R.Alloc.cell(s), s1) == True{} : Bool}) ->
  stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 1n+p, s1):
  +A = R.Alloc.cell(s)
  +ta = Cg.Cg.r.ta(ar)
  +lp = Cg.Cg.r.loop(ar)
  +tq : Bk.Term = Bk.Term.App{q1, acc, t}
  +RS = List.append(&2, Hp.Rt, SS.ParamRts.go(s0, rest2, 1n+p), rs_caller)
  +c1 = SS.CgH(x, meta, nregs, s1, Con{A, Lj}, Con{Hp.Rt{A, 0n, tq}, RS}, sp, fs, [])
  +c2 = SS.SameFixed(s, s1)
  +c3 = I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s1))
  +c4 = Lg.St.kept(s, s1, [ta])
  +c5 = U32.is_eq(Lg.St.reg(s1, ta), A)
  +c6 = Nat.is_le(R.Stat(s1), R.Stat(s))
  +c7 = R.Hw(s, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lj))
  +ck8 = SS.Kept(s, s1, RS)
  +mp_k = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, ck8, mp)
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, mp_k)
  +hw = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, mp_k)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +hst = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +hrd = K.bool.and_r(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +hk = K.bool.and_r(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +hag = K.bool.and_r(c1 && c2, c3, g3)
  +hcg = K.bool.and_l(c1, c2, g2)
  +hsf = K.bool.and_r(c1, c2, g2)
  +erd = SE.se.u32_eq_ok(Lg.St.reg(s1, ta), A, hrd)
  +hc2 : {SS.CgH(x, meta, nregs, s1, Con{A, Lj}, Con{Hp.Rt{Lg.St.reg(s1, ta), 0n, tq}, RS}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, ta), A, erd) :
      {SS.CgH(x, meta, nregs, s1, Con{A, Lj}, Con{Hp.Rt{_, 0n, tq}, RS}, sp, fs, []) == True{} : Bool}; hcg)
  +hkr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s), Lg.St.regs(s1), [ta], 0n), U32.is_le(Lg.St.next(s), Lg.St.next(s1)), hk)
  +hk1 = LgP.lg.regs.kept_trans(Lg.St.regs(s0), Lg.St.regs(s), Lg.St.regs(s1), [ta, lp], 0n, hk0,
    LgP.lg.regs.kept_app_l(Lg.St.regs(s), Lg.St.regs(s1), [ta], [lp], 0n, hkr))
  +hlt34 : {Nat.is_lt(3n+ar, 4n+ar) == True{} : Bool} = SE.se.nat_lt_of_succ_le(3n+ar, 4n+ar, SE.se.nat_le_refl(4n+ar))
  +hwl : {K.Has([ta], lp) == False{} : Bool} = K.bool.or_f(Nat.is_eq(ta, lp), K.Has([], lp), SE.se.nat_ne_gt(4n+ar, 3n+ar, hlt34), {==})
  +erl : {Lg.St.reg(s1, lp) == Lg.St.reg(s, lp) : U32} = stb.reg_kept(s, s1, [ta], lp, hkr, hwl)
  +hb1 : {SS.ArgsMatchMask(Hp.Cx.ds(x), rest2, qm, 1n+p) && SS.LoopBits(rest2, Lg.St.reg(s1, lp)) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, lp), Lg.St.reg(s, lp), erl) :
      {SS.ArgsMatchMask(Hp.Cx.ds(x), rest2, qm, 1n+p) && SS.LoopBits(rest2, _) == True{} : Bool}; hbr)
  +hsf0 = K.bool.and_l(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
  +hag0 = K.bool.and_r(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
  +hsa1 = K.bool.and_i(SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)),
    SE.se.same_fixed.trans(st, s, s1, hsf0, hsf),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s), Lg.St.cells(s1), hag0, hag))
  +hm1 = SE.se.op.mem_ok_trans(x, st, s, s1, Lj, Con{A, Lj}, bd, hm, SE.se.mk.memok(x, s, s1, Lj, A, bd, r1, hst, hw))
  (rest2, (tq, (Con{A, Lj}, (e1, (e2, (hc2, (hk1, (hsa1, (hm1, (r2, hb1))))))))))

# the if of a step: bit b of the loop register picks App{Q2}, else App{a}; both are App{q1}
def stb.step.br(q1: Bk.Quan, +b: U32, +a: U32, +x: Hp.Cx, +bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>,
  +lp: Nat, +dst: Nat, +rb: Nat, +s1: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  ob: Or({b == 0 : U32}, {b == 1 : U32}),
  oa: Or({a == 0 : U32}, {a == 1 : U32}),
  +hcond: {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), s1) == Some{b} : Maybe<&2, U32>},
  +hA1: {Hp.V.beq(El.Quan.live(q1), U32.is_ne(a, 0)) == True{} : Bool},
  +hB1: {Hp.V.beq(SS.IsQ2(q1), U32.is_ne(b, 0)) == True{} : Bool},
  ex: SS.Exec(x, bd, funcs, stb.app_make(dst, rb, q1), s1, Q)) ->
  SS.Exec(x, bd, funcs, Mc.M.if(Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), stb.app_make(dst, rb, Bk.Quan.Q2{}), stb.app_make_a(dst, rb, a)), s1, Q):
  match q1 ob oa:
    case Bk.Quan.Q2{} Inl{+eb} _:
      K.bool.ff(SS.Exec(x, bd, funcs, Mc.M.if(Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), stb.app_make(dst, rb, Bk.Quan.Q2{}), stb.app_make_a(dst, rb, a)), s1, Q),
        (%eb : {Hp.V.beq(SS.IsQ2(Bk.Quan.Q2{}), U32.is_ne(_, 0)) == True{} : Bool}; hB1))
    case Bk.Quan.Q2{} Inr{+eb} _:
      +hc1 : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), s1) == Some{1} : Maybe<&2, U32>} =
        (%eb : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), s1) == Some{_} : Maybe<&2, U32>}; hcond)
      SE.se.exec.if(x, bd, funcs, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), stb.app_make(dst, rb, Bk.Quan.Q2{}), stb.app_make_a(dst, rb, a),
        s1, 1, Q, hc1, ex)
    case Bk.Quan.Q0{} Inr{+eb} _:
      K.bool.ff(SS.Exec(x, bd, funcs, Mc.M.if(Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), stb.app_make(dst, rb, Bk.Quan.Q2{}), stb.app_make_a(dst, rb, a)), s1, Q),
        (%eb : {Hp.V.beq(SS.IsQ2(Bk.Quan.Q0{}), U32.is_ne(_, 0)) == True{} : Bool}; hB1))
    case Bk.Quan.Q1{} Inr{+eb} _:
      K.bool.ff(SS.Exec(x, bd, funcs, Mc.M.if(Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), stb.app_make(dst, rb, Bk.Quan.Q2{}), stb.app_make_a(dst, rb, a)), s1, Q),
        (%eb : {Hp.V.beq(SS.IsQ2(Bk.Quan.Q1{}), U32.is_ne(_, 0)) == True{} : Bool}; hB1))
    case Bk.Quan.Q0{} Inl{_} Inr{+ea}:
      K.bool.ff(SS.Exec(x, bd, funcs, Mc.M.if(Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), stb.app_make(dst, rb, Bk.Quan.Q2{}), stb.app_make_a(dst, rb, a)), s1, Q),
        (%ea : {Hp.V.beq(El.Quan.live(Bk.Quan.Q0{}), U32.is_ne(_, 0)) == True{} : Bool}; hA1))
    case Bk.Quan.Q1{} Inl{_} Inl{+ea}:
      K.bool.ff(SS.Exec(x, bd, funcs, Mc.M.if(Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), stb.app_make(dst, rb, Bk.Quan.Q2{}), stb.app_make_a(dst, rb, a)), s1, Q),
        (%ea : {Hp.V.beq(El.Quan.live(Bk.Quan.Q1{}), U32.is_ne(_, 0)) == True{} : Bool}; hA1))
    case Bk.Quan.Q0{} Inl{+eb} Inl{+ea}:
      +hc0 : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), s1) == Some{0} : Maybe<&2, U32>} =
        (%eb : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), s1) == Some{_} : Maybe<&2, U32>}; hcond)
      ex2 : SS.Exec(x, bd, funcs, stb.app_make_a(dst, rb, a), s1, Q) =
        (%Equal.sym(U32, a, 0, ea) : SS.Exec(x, bd, funcs, stb.app_make_a(dst, rb, _), s1, Q); ex)
      SE.se.exec.if(x, bd, funcs, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), stb.app_make(dst, rb, Bk.Quan.Q2{}), stb.app_make_a(dst, rb, a),
        s1, 0, Q, hc0, ex2)
    case Bk.Quan.Q1{} Inl{+eb} Inr{+ea}:
      +hc0 : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), s1) == Some{0} : Maybe<&2, U32>} =
        (%eb : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), s1) == Some{_} : Maybe<&2, U32>}; hcond)
      ex2 : SS.Exec(x, bd, funcs, stb.app_make_a(dst, rb, a), s1, Q) =
        (%Equal.sym(U32, a, 1, ea) : SS.Exec(x, bd, funcs, stb.app_make_a(dst, rb, _), s1, Q); ex)
      SE.se.exec.if(x, bd, funcs, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), stb.app_make(dst, rb, Bk.Quan.Q2{}), stb.app_make_a(dst, rb, a),
        s1, 0, Q, hc0, ex2)

# the make of a step, from the state after the loop register shift
def stb.step.mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +st: Cr.Cir.State, +s0: Cr.Cir.State, +p: Nat, +q1: Bk.Quan, +t: Bk.Term, +rest2: List<&2, El.Arg>,
  +acc: Bk.Term, +Lj: List<&2, U32>, +s: Cr.Cir.State,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hk: stb.Kit<extra>,
  +hp: {Nat.is_lt(p, ar) == True{} : Bool},
  +h7s: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s)) == True{} : Bool},
  +e1: {El.Term.spine(rest2, Bk.Term.App{q1, acc, t}) == SS.CallTerm(sk, p_args) : Bk.Term},
  +e2b: {Nat.add(1n+p, List.length(&2, El.Arg, rest2)) == ar : Nat},
  +hc2: {SS.CgH(x, meta, nregs, s, Lj, Con{Hp.Rt{Lg.St.reg(s, Cg.Cg.r.ta(ar)), 0n, acc}, Con{Hp.Rt{Lg.St.reg(s, p), 0n, t},
      List.append(&2, Hp.Rt, SS.ParamRts.go(s0, rest2, 1n+p), rs_caller)}}, sp, fs, []) == True{} : Bool},
  +hk0: {Lg.Regs.kept(Lg.St.regs(s0), Lg.St.regs(s), [Cg.Cg.r.ta(ar), Cg.Cg.r.loop(ar)], 0n) == True{} : Bool},
  +hsa: {SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) == True{} : Bool},
  +hm: {SS.MemOk(x, st, s, Lj, bd) == True{} : Bool},
  hr: SE.BdRoom(x, 1n+List.length(&2, El.Arg, rest2), Lj, bd),
  +hbr: {SS.ArgsMatchMask(Hp.Cx.ds(x), rest2, qm, 1n+p) && SS.LoopBits(rest2, Lg.St.reg(s, Cg.Cg.r.loop(ar))) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), stb.app_make(Cg.Cg.r.ta(ar), p, q1), s,
    s1 => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 1n+p, s1)):
  +ta = Cg.Cg.r.ta(ar)
  +RS = List.append(&2, Hp.Rt, SS.ParamRts.go(s0, rest2, 1n+p), rs_caller)
  +hta_lt : {Nat.is_lt(ta, Lg.St.nregs(s)) == True{} : Bool} =
    SE.se.nat_lt_via(4n+ar, 7n+ar, Lg.St.nregs(s), SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar)), h7s)
  +hpa : {Nat.is_lt(p, 4n+ar) == True{} : Bool} = SE.se.nat_lt_via(p, ar, 4n+ar, hp, SE.se.nat_le_add_l(4n, ar))
  +hp_lt : {Nat.is_lt(p, Lg.St.nregs(s)) == True{} : Bool} =
    SE.se.nat_lt_via(p, 4n+ar, Lg.St.nregs(s), hpa, SE.se.nat_le_of_lt(4n+ar, Lg.St.nregs(s), hta_lt))
  +hne : {Nat.is_eq(ta, p) == False{} : Bool} = SE.se.nat_ne_gt(4n+ar, p, hpa)
  mk = stb.kmk(extra, hk)
  t0 = mk(x, meta, nregs, s, Lj, RS, sp, fs, ta, p, q1, acc, t,
    mp, SE.se.g.rm(x, meta, st, s, rm, hsa), SE.se.g.ic(x, meta, st, s, rm, hic, hsa), hta_lt, hp_lt, hne, hc2)
  +tq : Bk.Term = Bk.Term.App{q1, acc, t}
  Pm : Cr.Cir.State -> Type = s1 => SE.MakePost(x, meta, nregs, s, Lj, RS, sp, fs, ta, 0, 0, 0, tq, R.Alloc.cell(s), s1)
  Pi : Cr.Cir.State -> Type = s1 => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 1n+p, s1)
  stb.room_split(x, List.length(&2, El.Arg, rest2), Lj, R.Alloc.cell(s), bd, hr,
    SS.Exec(x, bd, R.Funcs(extra), stb.app_make(ta, p, q1), s, Pi),
    r1a => r1b => r2 =>
      ex1 = SE.se.exec.of_tot(x, bd, R.Funcs(extra), stb.app_make(ta, p, q1), s,
        I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, Lj)), Pm, SE.se.mk.bdle(x, Lj, bd, r1a), t0)
      SE.se.exec.wk(x, bd, R.Funcs(extra), stb.app_make(ta, p, q1), s, Pm, Pi,
        +s1 => mp => stb.step.post(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, p, q1, rest2, acc, t,
          Lj, s, s1, e1, e2b, hk0, hsa, hm, r1b, r2, hbr, mp),
        ex1))

def stb.step.go(rest: List<&2, El.Arg>, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +st: Cr.Cir.State, +s0: Cr.Cir.State, +p: Nat, +acc: Bk.Term, +Lj: List<&2, U32>, +s: Cr.Cir.State,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hk: stb.Kit<extra>,
  +hp: {Nat.is_lt(p, ar) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s0)) == True{} : Bool},
  +e1: {El.Term.spine(rest, acc) == SS.CallTerm(sk, p_args) : Bk.Term},
  +e2: {Nat.add(p, List.length(&2, El.Arg, rest)) == ar : Nat},
  +hc: {SS.CgH(x, meta, nregs, s, Lj, Con{Hp.Rt{Lg.St.reg(s, Cg.Cg.r.ta(ar)), 0n, acc},
      List.append(&2, Hp.Rt, SS.ParamRts.go(s0, rest, p), rs_caller)}, sp, fs, []) == True{} : Bool},
  +hk0: {Lg.Regs.kept(Lg.St.regs(s0), Lg.St.regs(s), [Cg.Cg.r.ta(ar), Cg.Cg.r.loop(ar)], 0n) == True{} : Bool},
  +hsa: {SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) == True{} : Bool},
  +hm: {SS.MemOk(x, st, s, Lj, bd) == True{} : Bool},
  hr: SE.BdRoom(x, List.length(&2, El.Arg, rest), Lj, bd),
  +hb: {SS.ArgsMatchMask(Hp.Cx.ds(x), rest, qm, p) && SS.LoopBits(rest, Lg.St.reg(s, Cg.Cg.r.loop(ar))) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), stb.stp(ar, qm, p), s,
    s1 => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 1n+p, s1)):
  match rest:
    case Nil{}:
      +ep : {p == ar : Nat} = Equal.trans(Nat, p, Nat.add(p, 0n), ar, Equal.sym(Nat, Nat.add(p, 0n), p, SE.se.nat_add_zero(p)), e2)
      +hlt : {Nat.is_lt(ar, ar) == True{} : Bool} = (%ep : {Nat.is_lt(_, ar) == True{} : Bool}; hp)
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), stb.stp(ar, qm, p), s,
          s1 => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 1n+p, s1)),
        SE.se.nat_lt_irrefl_of(ar, ar, hlt, SE.se.nat_le_refl(ar)))
    case Con{El.Arg{+q1, +t}, +rest2}:
      +ta = Cg.Cg.r.ta(ar)
      +lp = Cg.Cg.r.loop(ar)
      +RS = List.append(&2, Hp.Rt, SS.ParamRts.go(s0, rest2, 1n+p), rs_caller)
      Pi : Cr.Cir.State -> Type = s1 => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 1n+p, s1)
      +en : {Lg.St.nregs(s) == Lg.St.nregs(s0) : Nat} = stb.kept_len(Lg.St.regs(s0), Lg.St.regs(s), [ta, lp], 0n, hk0)
      +h7s : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s)) == True{} : Bool} =
        (%Equal.sym(Nat, Lg.St.nregs(s), Lg.St.nregs(s0), en) : {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}; h7)
      +hlp_lt : {Nat.is_lt(lp, Lg.St.nregs(s)) == True{} : Bool} =
        SE.se.nat_lt_via(3n+ar, 7n+ar, Lg.St.nregs(s), SE.se.nat_lt_of_succ_le(3n+ar, 7n+ar, SE.se.nat_le_add_l(3n, 4n+ar)), h7s)
      +hpa3 : {Nat.is_lt(p, 3n+ar) == True{} : Bool} = SE.se.nat_lt_via(p, ar, 3n+ar, hp, SE.se.nat_le_add_l(3n, ar))
      +hpa4 : {Nat.is_lt(p, 4n+ar) == True{} : Bool} = SE.se.nat_lt_via(p, ar, 4n+ar, hp, SE.se.nat_le_add_l(4n, ar))
      +hlt34 : {Nat.is_lt(3n+ar, 4n+ar) == True{} : Bool} = SE.se.nat_lt_of_succ_le(3n+ar, 4n+ar, SE.se.nat_le_refl(4n+ar))
      +v = Lg.St.reg(s, lp)
      +v1 = U32.shr(v)
      +s1 = Lg.St.set(s, lp, v1)
      +hrl : {Lg.Reg(s, lp) == Some{v} : Maybe<&2, U32>} = Lg.reg.some(s, lp, hlp_lt)
      +hev1 : {Cr.Cir.eval.in(True{}, Mc.M.shr(Mc.M.g(lp), Mc.M.c(1)), s) == Some{v1} : Maybe<&2, U32>} =
        (%Equal.sym(Maybe<&2, U32>, Lg.Reg(s, lp), Some{v}, hrl) :
          {Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{1}) == Some{v1} : Maybe<&2, U32>}; {==})
      +en1 : {Lg.St.nregs(s1) == Lg.St.nregs(s) : Nat} = SE.se.rv.st_set_nregs(s, lp, v1)
      +hlp_lt1 : {Nat.is_lt(lp, Lg.St.nregs(s1)) == True{} : Bool} =
        (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(s), en1) : {Nat.is_lt(lp, _) == True{} : Bool}; hlp_lt)
      +h7s1 : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s1)) == True{} : Bool} =
        (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(s), en1) : {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}; h7s)
      +el1 : {Lg.St.reg(s1, lp) == v1 : U32} = SE.se.tr.st_set_reg_hit(s, lp, v1, hlp_lt)
      +hrl1a : {Lg.Reg(s1, lp) == Some{Lg.St.reg(s1, lp)} : Maybe<&2, U32>} = Lg.reg.some(s1, lp, hlp_lt1)
      +hrl1 : {Lg.Reg(s1, lp) == Some{v1} : Maybe<&2, U32>} =
        (%el1 : {Lg.Reg(s1, lp) == Some{_} : Maybe<&2, U32>}; hrl1a)
      +hcond : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), s1) == Some{U32.and(v1, 1)} : Maybe<&2, U32>} =
        (%Equal.sym(Maybe<&2, U32>, Lg.Reg(s1, lp), Some{v1}, hrl1) :
          {Cr.Cir.eval.op(Cr.Cir.Op.and{}, _, Some{1}) == Some{U32.and(v1, 1)} : Maybe<&2, U32>}; {==})
      +hne_lt : {Nat.is_eq(lp, ta) == False{} : Bool} = SE.se.nat_ne_of_lt(3n+ar, 4n+ar, hlt34)
      +hne_lp : {Nat.is_eq(lp, p) == False{} : Bool} = SE.se.nat_ne_gt(3n+ar, p, hpa3)
      +eta1 : {Lg.St.reg(s1, ta) == Lg.St.reg(s, ta) : U32} = SE.se.tr.st_set_reg_miss(s, lp, ta, v1, hne_lt)
      +ep1 : {Lg.St.reg(s1, p) == Lg.St.reg(s, p) : U32} = SE.se.tr.st_set_reg_miss(s, lp, p, v1, hne_lp)
      +hwp : {K.Has([ta, lp], p) == False{} : Bool} =
        K.bool.or_f(Nat.is_eq(ta, p), K.Has([lp], p), SE.se.nat_ne_gt(4n+ar, p, hpa4),
          K.bool.or_f(Nat.is_eq(lp, p), K.Has([], p), hne_lp, {==}))
      +erp : {Lg.St.reg(s, p) == Lg.St.reg(s0, p) : U32} = stb.reg_kept(s0, s, [ta, lp], p, hk0, hwp)
      +ep1b : {Lg.St.reg(s1, p) == Lg.St.reg(s0, p) : U32} =
        Equal.trans(U32, Lg.St.reg(s1, p), Lg.St.reg(s, p), Lg.St.reg(s0, p), ep1, erp)
      +hc1 : {SS.CgH(x, meta, nregs, s1, Lj, Con{Hp.Rt{Lg.St.reg(s, ta), 0n, acc}, Con{Hp.Rt{Lg.St.reg(s0, p), 0n, t}, RS}},
          sp, fs, []) == True{} : Bool} =
        SE.se.tr.cgh_set(x, meta, nregs, s, lp, v1, Lj, Con{Hp.Rt{Lg.St.reg(s, ta), 0n, acc}, Con{Hp.Rt{Lg.St.reg(s0, p), 0n, t}, RS}},
          sp, fs, [], hc)
      +hc1b : {SS.CgH(x, meta, nregs, s1, Lj, Con{Hp.Rt{Lg.St.reg(s, ta), 0n, acc}, Con{Hp.Rt{Lg.St.reg(s1, p), 0n, t}, RS}},
          sp, fs, []) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.reg(s1, p), Lg.St.reg(s0, p), ep1b) :
          {SS.CgH(x, meta, nregs, s1, Lj, Con{Hp.Rt{Lg.St.reg(s, ta), 0n, acc}, Con{Hp.Rt{_, 0n, t}, RS}},
            sp, fs, []) == True{} : Bool}; hc1)
      +hc2 : {SS.CgH(x, meta, nregs, s1, Lj, Con{Hp.Rt{Lg.St.reg(s1, ta), 0n, acc}, Con{Hp.Rt{Lg.St.reg(s1, p), 0n, t}, RS}},
          sp, fs, []) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.reg(s1, ta), Lg.St.reg(s, ta), eta1) :
          {SS.CgH(x, meta, nregs, s1, Lj, Con{Hp.Rt{_, 0n, acc}, Con{Hp.Rt{Lg.St.reg(s1, p), 0n, t}, RS}},
            sp, fs, []) == True{} : Bool}; hc1b)
      +hsf0 = K.bool.and_l(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
      +hag0 = K.bool.and_r(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
      +hsa1 = K.bool.and_i(SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)),
        SE.se.tr.same_fixed_set_r(st, s, lp, v1, hsf0), SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), s, lp, v1, hag0))
      +hm1 = SE.se.tr.memok_set_r(x, st, s, lp, v1, Lj, bd, hm)
      +hk1 = LgP.lg.regs.kept_trans(Lg.St.regs(s0), Lg.St.regs(s), Lg.St.regs(s1), [ta, lp], 0n, hk0,
        LgP.lg.regs.kept_app_r(Lg.St.regs(s), Lg.St.regs(s1), [ta], [lp], 0n, stb.kept_set_st(s, lp, v1)))
      +A1 = Hp.V.beq(El.Quan.live(q1), U32.is_ne(U32.and(U32.shrn(qm, p), 1), 0))
      +A2 = Bool.not(El.Quan.live(q1)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
      +A3 = SS.ArgsMatchMask(Hp.Cx.ds(x), rest2, qm, 1n+p)
      +B1 = Hp.V.beq(SS.IsQ2(q1), U32.is_ne(U32.and(v1, 1), 0))
      +B2 = SS.LoopBits(rest2, v1)
      +hA = K.bool.and_l(A1 && A2 && A3, B1 && B2, hb)
      +hB = K.bool.and_r(A1 && A2 && A3, B1 && B2, hb)
      +hA12 = K.bool.and_l(A1 && A2, A3, hA)
      +hA3 = K.bool.and_r(A1 && A2, A3, hA)
      +hA1 = K.bool.and_l(A1, A2, hA12)
      +hB1 = K.bool.and_l(B1, B2, hB)
      +hB2 = K.bool.and_r(B1, B2, hB)
      +hbr : {A3 && SS.LoopBits(rest2, Lg.St.reg(s1, lp)) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.reg(s1, lp), v1, el1) : {A3 && SS.LoopBits(rest2, _) == True{} : Bool};
          K.bool.and_i(A3, B2, hA3, hB2))
      +e2b : {Nat.add(1n+p, List.length(&2, El.Arg, rest2)) == ar : Nat} =
        Equal.trans(Nat, 1n+Nat.add(p, List.length(&2, El.Arg, rest2)), Nat.add(p, 1n+List.length(&2, El.Arg, rest2)), ar,
          Equal.sym(Nat, Nat.add(p, 1n+List.length(&2, El.Arg, rest2)), 1n+Nat.add(p, List.length(&2, El.Arg, rest2)),
            N.add_succ_r(p, List.length(&2, El.Arg, rest2))), e2)
      exMk = stb.step.mk(x, meta, extra, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, p, q1, t, rest2, acc, Lj, s1,
        mp, rm, hic, hk, hp, h7s1, e1, e2b, hc2, hk1, hsa1, hm1, hr, hbr)
      exIf = stb.step.br(q1, U32.and(v1, 1), U32.and(U32.shrn(qm, p), 1), x, bd, R.Funcs(extra), lp, ta, p, s1, Pi,
        stb.bit(v1), stb.bit(U32.shrn(qm, p)), hcond, hA1, hB1, exMk)
      +ifs : Cr.Cir.Stmt = Mc.M.if(Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), stb.app_make(ta, p, Bk.Quan.Q2{}),
        stb.app_make_a(ta, p, U32.and(U32.shrn(qm, p), 1)))
      exSet = SE.se.exec.set(x, bd, R.Funcs(extra), lp, Mc.M.shr(Mc.M.g(lp), Mc.M.c(1)), s, v1,
        z => SS.Exec(x, bd, R.Funcs(extra), ifs, z, Pi), hev1, hlp_lt, exIf)
      SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(lp, Mc.M.shr(Mc.M.g(lp), Mc.M.c(1))), ifs, s, Pi, exSet)

def stb.step(+p: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +st: Cr.Cir.State, +s0: Cr.Cir.State, +s: Cr.Cir.State,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hk: stb.Kit<extra>,
  +hp: {Nat.is_lt(p, ar) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s0)) == True{} : Bool},
  q: stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, p, s)) ->
  SS.Exec(x, bd, R.Funcs(extra), stb.stp(ar, qm, p), s,
    s1 => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 1n+p, s1)):
  (+rest, (+acc, (+Lj, (+e1, (+e2, (+hc, (+hk0, (+hsa, (+hm, hrb))))))))) = q
  (hr, hb) = hrb
  stb.step.go(rest, x, meta, extra, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, p, acc, Lj, s,
    mp, rm, hic, hk, hp, h7, e1, e2, hc, hk0, hsa, hm, hr, hb)

# build_self_apps(ar, qm, i, ta), from Inv 0 to Inv i
def stb.bsa(i: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +st: Cr.Cir.State, +s0: Cr.Cir.State,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hk: stb.Kit<extra>,
  +hi: {Nat.is_le(i, ar) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s0)) == True{} : Bool},
  q0: stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 0n, s0)) ->
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.build_self_apps(ar, qm, i, Cg.Cg.r.ta(ar)), s0,
    s => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, i, s)):
  match i:
    case 0n:
      SE.se.exec.nop(x, bd, R.Funcs(extra), s0,
        s => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 0n, s), q0)
    case 1n+ip:
      +p = ip
      +hp : {Nat.is_lt(p, ar) == True{} : Bool} = SE.se.nat_lt_of_succ_le(p, ar, hi)
      ih = stb.bsa(p, x, meta, extra, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, mp, rm, hic, hk,
        SE.se.nat_le_of_lt(p, ar, hp), h7, q0)
      Pi : Cr.Cir.State -> Type = s1 => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 1n+p, s1)
      ex = SE.se.exec.wk(x, bd, R.Funcs(extra), Cg.Cg.build_self_apps(ar, qm, p, Cg.Cg.r.ta(ar)), s0,
        s => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, p, s),
        s => SS.Exec(x, bd, R.Funcs(extra), stb.stp(ar, qm, p), s, Pi),
        +s => q => stb.step(p, x, meta, extra, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, s, mp, rm, hic, hk, hp, h7, q),
        ih)
      SE.se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.build_self_apps(ar, qm, p, Cg.Cg.r.ta(ar)),
        stb.stp(ar, qm, p), s0, Pi, ex)

# after all params: res = ta, st = 2, cont = 0
def stb.fin.go(rest: List<&2, El.Arg>, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +st: Cr.Cir.State, +s0: Cr.Cir.State, +acc: Bk.Term, +Lb: List<&2, U32>, +sb: Cr.Cir.State,
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s0)) == True{} : Bool},
  +e1: {El.Term.spine(rest, acc) == SS.CallTerm(sk, p_args) : Bk.Term},
  +e2: {Nat.add(ar, List.length(&2, El.Arg, rest)) == ar : Nat},
  +hc: {SS.CgH(x, meta, nregs, sb, Lb, Con{Hp.Rt{Lg.St.reg(sb, Cg.Cg.r.ta(ar)), 0n, acc},
      List.append(&2, Hp.Rt, SS.ParamRts.go(s0, rest, ar), rs_caller)}, sp, fs, []) == True{} : Bool},
  +hk0: {Lg.Regs.kept(Lg.St.regs(s0), Lg.St.regs(sb), [Cg.Cg.r.ta(ar), Cg.Cg.r.loop(ar)], 0n) == True{} : Bool},
  +hsa: {SS.SameFixed(st, sb) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(sb)) == True{} : Bool},
  +hm: {SS.MemOk(x, st, sb, Lb, bd) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), stb.s_rest(ar), sb,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1,
      s2 => stb.Post(x, meta, nregs, sk, ar, qm, True{}, st, p_args, rs_caller, sp, fs, bd, s2))):
  match rest:
    case Con{_, +rest2}:
      Qp : Cr.Cir.State -> Type = s2 => stb.Post(x, meta, nregs, sk, ar, qm, True{}, st, p_args, rs_caller, sp, fs, bd, s2)
      Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1, Qp)
      +n = List.length(&2, El.Arg, rest2)
      +h1 : {Nat.is_lt(ar, Nat.add(ar, 1n+n)) == True{} : Bool} =
        %Equal.sym(Nat, Nat.add(ar, 1n+n), 1n+Nat.add(ar, n), N.add_succ_r(ar, n)) : {Nat.is_lt(ar, _) == True{} : Bool}
        SE.se.nat_lt_of_succ_le(ar, 1n+Nat.add(ar, n), SE.se.nat_le_add_r(ar, n))
      +h2 : {Nat.is_le(Nat.add(ar, 1n+n), ar) == True{} : Bool} =
        %Equal.sym(Nat, Nat.add(ar, 1n+n), ar, e2) : {Nat.is_le(_, ar) == True{} : Bool}
        SE.se.nat_le_refl(ar)
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), stb.s_rest(ar), sb, Q1),
        SE.se.nat_lt_irrefl_of(ar, Nat.add(ar, 1n+n), h1, h2))
    case Nil{}:
      Qp : Cr.Cir.State -> Type = s2 => stb.Post(x, meta, nregs, sk, ar, qm, True{}, st, p_args, rs_caller, sp, fs, bd, s2)
      Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1, Qp)
      +ta = Cg.Cg.r.ta(ar)
      +res = Cg.Cg.r.res(ar)
      +en : {Lg.St.nregs(sb) == Lg.St.nregs(s0) : Nat} = stb.kept_len(Lg.St.regs(s0), Lg.St.regs(sb), [ta, Cg.Cg.r.loop(ar)], 0n, hk0)
      +h7s : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(sb)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(sb), Lg.St.nregs(s0), en) : {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
        h7
      +hta_lt : {Nat.is_lt(ta, Lg.St.nregs(sb)) == True{} : Bool} =
        SE.se.nat_lt_via(4n+ar, 7n+ar, Lg.St.nregs(sb), SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar)), h7s)
      +hres_lt = SE.se.nat_lt_via(res, Cg.Cg.r.first(ar), Lg.St.nregs(sb), SE.se.nat_lt_res(ar), h7s)
      +v = Lg.St.reg(sb, ta)
      +s3 = Lg.St.set(sb, res, v)
      +hev : {Lg.Reg(sb, ta) == Some{v} : Maybe<&2, U32>} = Lg.reg.some(sb, ta, hta_lt)
      +en3 : {Lg.St.nregs(s3) == Lg.St.nregs(sb) : Nat} = SE.se.rv.st_set_nregs(sb, res, v)
      +h7_3 : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s3)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(s3), Lg.St.nregs(sb), en3) : {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
        h7s
      +hst_lt3 = SE.se.nat_lt_via(ar, Cg.Cg.r.first(ar), Lg.St.nregs(s3), SE.se.nat_lt_add7(ar), h7_3)
      +hct_lt3 = SE.se.nat_lt_via(Cg.Cg.r.cont(ar), Cg.Cg.r.first(ar), Lg.St.nregs(s3), SE.se.nat_lt_cont(ar), h7_3)
      +hc3a = SE.se.tr.cgh_set(x, meta, nregs, sb, res, v, Lb, Con{Hp.Rt{v, 0n, acc}, rs_caller}, sp, fs, [], hc)
      +eres : {Lg.St.reg(s3, res) == v : U32} = SE.se.tr.st_set_reg_hit(sb, res, v, hres_lt)
      +hc3 : {SS.CgH(x, meta, nregs, s3, Lb, Con{Hp.Rt{Lg.St.reg(s3, res), 0n, acc}, rs_caller}, sp, fs, []) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.reg(s3, res), v, eres) :
          {SS.CgH(x, meta, nregs, s3, Lb, Con{Hp.Rt{_, 0n, acc}, rs_caller}, sp, fs, []) == True{} : Bool}; hc3a)
      +hsf0 = K.bool.and_l(SS.SameFixed(st, sb), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(sb)), hsa)
      +hag0 = K.bool.and_r(SS.SameFixed(st, sb), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(sb)), hsa)
      +hsa3 = K.bool.and_i(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)),
        SE.se.tr.same_fixed_set_r(st, sb, res, v, hsf0), SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), sb, res, v, hag0))
      +hm3 = SE.se.tr.memok_set_r(x, st, sb, res, v, Lb, bd, hm)
      +RS : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(s3, res), 0n, acc}, rs_caller}
      +eacc : {acc == SS.CallTerm(sk, p_args) : Bk.Term} = e1
      +hlt12 : {Nat.is_lt(1n+ar, 2n+ar) == True{} : Bool} = SE.se.nat_lt_of_succ_le(1n+ar, 2n+ar, SE.se.nat_le_refl(2n+ar))
      +hlt01 : {Nat.is_lt(ar, 1n+ar) == True{} : Bool} = SE.se.nat_lt_of_succ_le(ar, 1n+ar, SE.se.nat_le_refl(1n+ar))
      setsEx = stb.sets(x, meta, extra, nregs, ar, 2, st, RS, sp, fs, bd, s3, Lb, hc3, hsa3, hm3, hst_lt3, hct_lt3, Q1,
        +e_st => +e_ct => +hcg5 => +hm5 => +hsa5 =>
          +s4 = Lg.St.set(s3, Cg.Cg.r.st(ar), 2)
          +s5 = Lg.St.set(s4, Cg.Cg.r.cont(ar), 0)
          +eR : {Lg.St.reg(s5, res) == Lg.St.reg(s3, res) : U32} =
            Equal.trans(U32, Lg.St.reg(s5, res), Lg.St.reg(s4, res), Lg.St.reg(s3, res),
              SE.se.tr.st_set_reg_miss(s4, Cg.Cg.r.cont(ar), res, 0, SE.se.nat_ne_gt(2n+ar, 1n+ar, hlt12)),
              SE.se.tr.st_set_reg_miss(s3, Cg.Cg.r.st(ar), res, 2, SE.se.nat_ne_of_lt(ar, 1n+ar, hlt01)))
          +hcg5b : {SS.CgH(x, meta, nregs, s5, Lb, Con{Hp.Rt{Lg.St.reg(s5, res), 0n, acc}, rs_caller}, sp, fs, []) == True{} : Bool} =
            (%Equal.sym(U32, Lg.St.reg(s5, res), Lg.St.reg(s3, res), eR) :
              {SS.CgH(x, meta, nregs, s5, Lb, Con{Hp.Rt{_, 0n, acc}, rs_caller}, sp, fs, []) == True{} : Bool}; hcg5)
          +gz : {U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar))) == True{} : Bool} =
            %Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.cont(ar)), 0, e_ct) : {U32.is_zero(_) == True{} : Bool}
            {==}
          +bA = U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar)))
          +bB = SS.CgH(x, meta, nregs, s5, Lb, Con{Hp.Rt{Lg.St.reg(s5, res), 0n, acc}, rs_caller}, sp, fs, [])
          +bC = SS.MemOk(x, st, s5, Lb, bd)
          +bo = K.bool.and_i(bA && bB, bC, K.bool.and_i(bA, bB, gz, hcg5b), hm5)
          +heq : {True{} && C.Term.is_eq(acc, SS.CallTerm(sk, p_args)) == True{} : Bool} =
            %eacc : {C.Term.is_eq(acc, _) == True{} : Bool}
            C.term.is_eq_refl(acc)
          post2 : stb.Post.of(2n, x, meta, nregs, sk, ar, qm, True{}, st, p_args, rs_caller, sp, fs, bd, s5) = (Lb, (acc, (bo, heq)))
          post : Qp(s5) = (hsa5,
            (%Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.st(ar)), 2, e_st) :
              stb.Post.of(U32.to_nat(_), x, meta, nregs, sk, ar, qm, True{}, st, p_args, rs_caller, sp, fs, bd, s5);
              post2))
          SE.se.exec.nop(x, bd, R.Funcs(extra), s5, Qp, post))
      exRes = SE.se.exec.set(x, bd, R.Funcs(extra), res, Mc.M.g(ta), sb, v,
        s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s, Q1),
        hev, hres_lt, setsEx)
      SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(res, Mc.M.g(ta)),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), sb, Q1, exRes)

def stb.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +st: Cr.Cir.State, +s0: Cr.Cir.State, +sb: Cr.Cir.State,
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s0)) == True{} : Bool},
  q: stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, ar, sb)) ->
  SS.Exec(x, bd, R.Funcs(extra), stb.s_rest(ar), sb,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1,
      s2 => stb.Post(x, meta, nregs, sk, ar, qm, True{}, st, p_args, rs_caller, sp, fs, bd, s2))):
  (+rest, (+acc, (+Lb, (+e1, (+e2, (+hc, (+hk0, (+hsa, (+hm, (_, _)))))))))) = q
  stb.fin.go(rest, x, meta, extra, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, acc, Lb, sb,
    h7, e1, e2, hc, hk0, hsa, hm)

# loop != 0: rebuild the call term in ta, then res = ta, st = 2, cont = 0
def stb.els(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +rc: Mc.Img.Trie,
  +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s: Cr.Cir.State, +L2: List<&2, U32>,
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool},
  +hpl: {List.length(&2, El.Arg, p_args) == ar : Nat},
  +hcg: {SS.CgH(x, meta, nregs, s, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  hacc2: SE.se.DecAcc(x, meta, st, s, L2, bd),
  +hle2: {Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) == True{} : Bool},
  +hreg2: {Lg.St.regs(s) == Lg.St.regs(st) : List<&2, U32>},
  +hnz: {U32.is_ne(Mc.Img.trie.find(rc, sk), 0) == True{} : Bool},
  +hamm: {SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n) == True{} : Bool},
  +hlb: {SS.LoopBits(p_args, Lg.St.reg(st, Cg.Cg.r.loop(ar))) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hrc: SS.RefCellsOk(x, meta, Lg.St.cells(st), rc),
  hroom: SE.BdRoom(x, ar, L, bd),
  +hk: stb.Kit<extra>,
  hroot: stb.RootSS()) ->
  SS.Exec(x, bd, R.Funcs(extra), stb.s_else(ar, qm, Mc.Img.trie.find(rc, sk)), s,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1,
      s2 => stb.Post(x, meta, nregs, sk, ar, qm, True{}, st, p_args, rs_caller, sp, fs, bd, s2))):
  (+hsa, +hm) = hacc2
  Qp : Cr.Cir.State -> Type = s2 => stb.Post(x, meta, nregs, sk, ar, qm, True{}, st, p_args, rs_caller, sp, fs, bd, s2)
  Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1, Qp)
  +ta = Cg.Cg.r.ta(ar)
  +c = Mc.Img.trie.find(rc, sk)
  +tail = List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)
  +en : {Lg.St.nregs(s) == Lg.St.nregs(st) : Nat} =
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(s), Lg.St.regs(st), hreg2)
  +h7s : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s), Lg.St.nregs(st), en) : {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
    h7
  +hta_lt : {Nat.is_lt(ta, Lg.St.nregs(s)) == True{} : Bool} =
    SE.se.nat_lt_via(4n+ar, 7n+ar, Lg.St.nregs(s), SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar)), h7s)
  +hsf0 = K.bool.and_l(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
  +hag0 = K.bool.and_r(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
  +h307 = stb.h307(x, meta, nregs, s, L2, tail, sp, fs, hcg)
  hrc2 = Img.SI.ref_cells.frame(x, meta, Lg.St.cells(st), Lg.St.cells(s), rc, h307, hag0, hrc)
  +hat = hrc2(sk, hnz)
  +himg = hroot(x, meta, nregs, s, L2, tail, sp, fs, c, sk, hcg, hat)
  +hcr = SE.se.cgh_static_root(x, meta, nregs, s, L2, tail, sp, fs, [], c, 0n, Bk.Term.Ref{sk}, hcg, himg)
  +s0 = Lg.St.set(s, ta, c)
  +hc0a = SE.se.tr.cgh_set(x, meta, nregs, s, ta, c, L2, Con{Hp.Rt{c, 0n, Bk.Term.Ref{sk}}, tail}, sp, fs, [], hcr)
  +eta : {Lg.St.reg(s0, ta) == c : U32} = SE.se.tr.st_set_reg_hit(s, ta, c, hta_lt)
  +hle_pa : {Nat.is_le(Nat.add(0n, List.length(&2, El.Arg, p_args)), ta) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hpl) : {Nat.is_le(_, 4n+ar) == True{} : Bool}
    SE.se.nat_le_add_l(4n, ar)
  +ep1 = SE.se.prts.set_miss(p_args, 0n, ta, c, s, hle_pa)
  +ep2 = SE.se.prts.regs_eq(p_args, 0n, st, s, hreg2)
  +ep : {SS.ParamRts.go(s0, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>} =
    Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(s0, p_args, 0n), SS.ParamRts.go(s, p_args, 0n), SS.ParamRts.go(st, p_args, 0n), ep1, ep2)
  +hc0b : {SS.CgH(x, meta, nregs, s0, L2, Con{Hp.Rt{Lg.St.reg(s0, ta), 0n, Bk.Term.Ref{sk}}, tail}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s0, ta), c, eta) :
      {SS.CgH(x, meta, nregs, s0, L2, Con{Hp.Rt{_, 0n, Bk.Term.Ref{sk}}, tail}, sp, fs, []) == True{} : Bool}; hc0a)
  +hc0 : {SS.CgH(x, meta, nregs, s0, L2, Con{Hp.Rt{Lg.St.reg(s0, ta), 0n, Bk.Term.Ref{sk}},
      List.append(&2, Hp.Rt, SS.ParamRts.go(s0, p_args, 0n), rs_caller)}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(List<&2, Hp.Rt>, SS.ParamRts.go(s0, p_args, 0n), SS.ParamRts.go(st, p_args, 0n), ep) :
      {SS.CgH(x, meta, nregs, s0, L2, Con{Hp.Rt{Lg.St.reg(s0, ta), 0n, Bk.Term.Ref{sk}},
        List.append(&2, Hp.Rt, _, rs_caller)}, sp, fs, []) == True{} : Bool}; hc0b)
  +lp = Cg.Cg.r.loop(ar)
  +hk00 = LgP.lg.regs.kept_refl(Lg.St.regs(s0), [ta, lp], 0n)
  +hlt34 : {Nat.is_lt(3n+ar, 4n+ar) == True{} : Bool} = SE.se.nat_lt_of_succ_le(3n+ar, 4n+ar, SE.se.nat_le_refl(4n+ar))
  +elp0 : {Lg.St.reg(s0, lp) == Lg.St.reg(st, lp) : U32} =
    Equal.trans(U32, Lg.St.reg(s0, lp), Lg.St.reg(s, lp), Lg.St.reg(st, lp),
      SE.se.tr.st_set_reg_miss(s, ta, lp, c, SE.se.nat_ne_gt(4n+ar, 3n+ar, hlt34)), stb.reg_of_regs(s, st, lp, hreg2))
  +hb0 : {SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n) && SS.LoopBits(p_args, Lg.St.reg(s0, lp)) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s0, lp), Lg.St.reg(st, lp), elp0) :
      {SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n) && SS.LoopBits(p_args, _) == True{} : Bool};
      K.bool.and_i(SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n), SS.LoopBits(p_args, Lg.St.reg(st, lp)), hamm, hlb))
  +hsa0 = K.bool.and_i(SS.SameFixed(st, s0), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)),
    SE.se.tr.same_fixed_set_r(st, s, ta, c, hsf0), SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), s, ta, c, hag0))
  +hm0 = SE.se.tr.memok_set_r(x, st, s, ta, c, L2, bd, hm)
  hroomp : SE.BdRoom(x, List.length(&2, El.Arg, p_args), L, bd) =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hpl) : SE.BdRoom(x, _, L, bd)
    hroom
  hr0 = stb.room_shrink(x, List.length(&2, El.Arg, p_args), L2, L, bd, hle2, hroomp)
  q0 : stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, 0n, s0) =
    (p_args, (Bk.Term.Ref{sk}, (L2, ({==}, (hpl, (hc0, (hk00, (hsa0, (hm0, (hr0, hb0))))))))))
  +en0 : {Lg.St.nregs(s0) == Lg.St.nregs(s) : Nat} = SE.se.rv.st_set_nregs(s, ta, c)
  +h70 : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s0)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s0), Lg.St.nregs(s), en0) : {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
    h7s
  bsaEx = stb.bsa(ar, x, meta, extra, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, mp, rm, hic, hk, SE.se.nat_le_refl(ar), h70, q0)
  ex2 = SE.se.exec.wk(x, bd, R.Funcs(extra), Cg.Cg.build_self_apps(ar, qm, ar, ta), s0,
    sb => stb.Inv(x, meta, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, ar, sb),
    sb => SS.Exec(x, bd, R.Funcs(extra), stb.s_rest(ar), sb, Q1),
    +sb => q => stb.fin(x, meta, extra, nregs, sk, ar, qm, p_args, rs_caller, sp, fs, bd, st, s0, sb, h70, q),
    bsaEx)
  ex3 = SE.se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.build_self_apps(ar, qm, ar, ta), stb.s_rest(ar), s0, Q1, ex2)
  ex4 = SE.se.exec.set(x, bd, R.Funcs(extra), ta, Mc.M.c(c), s, c,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Cg.Cg.build_self_apps(ar, qm, ar, ta), stb.s_rest(ar)}, s1, Q1),
    {==}, hta_lt, ex3)
  SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(ta, Mc.M.c(c)),
    Cr.Cir.Stmt.seq{Cg.Cg.build_self_apps(ar, qm, ar, ta), stb.s_rest(ar)}, s, Q1, ex4)

def stb.branch(loop_in: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +sat: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s: Cr.Cir.State, +L2: List<&2, U32>,
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool},
  +hpl: {List.length(&2, El.Arg, p_args) == ar : Nat},
  +hcg: {SS.CgH(x, meta, nregs, s, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  hacc2: SE.se.DecAcc(x, meta, st, s, L2, bd),
  +hle2: {Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) == True{} : Bool},
  +hreg2: {Lg.St.regs(s) == Lg.St.regs(st) : List<&2, U32>},
  +he: {Cr.Cir.eval.in(True{}, stb.cond(ar), s) == Some{Bool.to_u32(U32.is_eq(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0))} : Maybe<&2, U32>},
  +hloop: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool},
  +hamm: {SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n) == True{} : Bool},
  +hlr: {SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hrc: SS.RefCellsOk(x, meta, Lg.St.cells(st), rc),
  hroom: SE.BdRoom(x, ar, L, bd),
  +hk: stb.Kit<extra>,
  hroot: stb.RootSS()) ->
  SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.if{stb.cond(ar), stb.s_then(ar), stb.s_else(ar, qm, Mc.Img.trie.find(rc, sk))}, s,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1,
      s2 => stb.Post(x, meta, nregs, sk, ar, qm, loop_in, st, p_args, rs_caller, sp, fs, bd, s2))):
  match loop_in:
    case False{}:
      SE.se.exec.if(x, bd, R.Funcs(extra), stb.cond(ar), stb.s_then(ar), stb.s_else(ar, qm, Mc.Img.trie.find(rc, sk)), s, 1,
        s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1,
          s2 => stb.Post(x, meta, nregs, sk, ar, qm, False{}, st, p_args, rs_caller, sp, fs, bd, s2)),
        (%hloop : {Cr.Cir.eval.in(True{}, stb.cond(ar), s) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; he),
        stb.then(x, meta, extra, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, bd, s, L2, h7, hcg, hacc2, hreg2))
    case True{}:
      SE.se.exec.if(x, bd, R.Funcs(extra), stb.cond(ar), stb.s_then(ar), stb.s_else(ar, qm, Mc.Img.trie.find(rc, sk)), s, 0,
        s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s1,
          s2 => stb.Post(x, meta, nregs, sk, ar, qm, True{}, st, p_args, rs_caller, sp, fs, bd, s2)),
        (%K.bool.not_t(U32.is_eq(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0),
            K.bool.and_l(U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0), SS.LoopBits(p_args, Lg.St.reg(st, Cg.Cg.r.loop(ar))), hloop)) :
          {Cr.Cir.eval.in(True{}, stb.cond(ar), s) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; he),
        stb.els(x, meta, extra, nregs, sk, ar, qm, rc, st, L, p_args, rs_caller, sp, fs, bd, s, L2,
          h7, hpl, hcg, hacc2, hle2, hreg2, hlr, hamm,
          K.bool.and_r(U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0), SS.LoopBits(p_args, Lg.St.reg(st, Cg.Cg.r.loop(ar))), hloop),
          mp, rm, hic, hrc, hroom, hk, hroot))

# Cg.bail(ctx, owned), owned = the owned items' registers
def stb.bail(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +sat: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +nr: Nat, +owned: List<&2, Nat>, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +eo: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hnr: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hloop: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool},
  +hlr: {SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hrc: SS.RefCellsOk(x, meta, Lg.St.cells(st), rc),
  hroom: SE.BdRoom(x, ar, L, bd),
  +hk: stb.Kit<extra>,
  hroot: stb.RootSS()) ->
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.bail(Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, owned), st,
    st2 => stb.Post(x, meta, nregs, sk, ar, qm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  Qp : Cr.Cir.State -> Type = st2 => stb.Post(x, meta, nregs, sk, ar, qm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
  +rs0 : List<&2, Hp.Rt> =
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, hh)
  +har_n = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, nregs, har, hnr)
  +har_st = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st), har_n, hn)
  +hos2 = SE.se.owned_ok.weaken(ar, nr, nregs, os, hnr, hos)
  +hin_os = SE.se.da.lt_of_range(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st),
    K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs), hos2), hn)
  +hpl = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar,
    K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n), hpo))
  +tail : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)
  hacc0 : SE.se.DecAcc(x, meta, st, st, L, bd) = SE.se.dec_acc.refl(x, meta, st, L, bd, hmem)
  +hlt_loop : {Nat.is_lt(Cg.Cg.r.loop(ar), Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(3n+ar, 7n+ar, Lg.St.nregs(st), SE.se.nat_lt_of_succ_le(3n+ar, 7n+ar, SE.se.nat_le_add_l(3n, 4n+ar)), har_st)
  +sif : Cr.Cir.Stmt = Cr.Cir.Stmt.if{stb.cond(ar), stb.s_then(ar), stb.s_else(ar, qm, Mc.Img.trie.find(rc, sk))}
  +nxt : Cr.Cir.Stmt = Mc.M.do([sif])
  ownEx = stb.da.own(os, x, meta, extra, nregs, st, st, L, L, tail, sp, fs, bd, hh, hacc0, mp, rm, hic,
    SE.se.nat_le_refl(List.length(&2, U32, L)), {==}, hin_os, hk, nxt, Qp,
    +s => +L2 => +hcg => hacc2 => +hle2 => +hreg2 =>
      +hrl = SE.se.da.reg(s, st, Cg.Cg.r.loop(ar), hreg2, hlt_loop)
      +he = SE.se.eval_eq0(s, Cg.Cg.r.loop(ar), Lg.St.reg(st, Cg.Cg.r.loop(ar)), hrl)
      ifEx = stb.branch(loop_in, x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg,
        st, L, p_args, rs_caller, sp, fs, bd, s, L2, har_st, hpl, hcg, hacc2, hle2, hreg2, he, hloop,
          K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n), hpo), hlr, mp, rm, hic, hrc, hroom, hk, hroot)
      SE.se.exec.seq(x, bd, R.Funcs(extra), sif, Mc.M.do([]), s, Qp, ifEx))
  bodyEx = SE.se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.dec_list(SS.OwnItems.regs(os)), nxt, st, Qp, ownEx)
  %eo : SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.bail(Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, _), st, Qp)
  bodyEx
