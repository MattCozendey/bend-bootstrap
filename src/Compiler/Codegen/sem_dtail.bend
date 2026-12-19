# compiler: the direct tail call (se.op.ref_call_direct_tail)
# ===========================================================
#
# Runtime (Codegen/impl.bend, Cg.ref_call.direct, tail = True): dec the owned
# locals and the params, call the callee's compiled function on the arg
# registers rs, then map its status (1 value, 2 term, 3 stuck, 4 bail) to the
# caller's TailPost; on 4 the caller rebuilds CallTerm(hk, vargs) from the
# static Ref cell rat and the arg registers.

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
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/memory/spec.bend as Me
import ../Machine/memory/impl.bend as MeI
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_image.bend as Img
import ./sem_vm.bend as VM
import ./sem_expr.bend as SE
import ./sem_tree.bend as ST
import ./sem_tree_bail.bend as STB
import ./sem_tree_makeapp.bend as SMA
import ./sem_mem_room.bend as MR
import ./sem_img_root.bend as SIR

# Functions
# ---------

# the values of the registers rs
def dt.vals(rs: List<&2, Nat>, +st: Cr.Cir.State) -> List<&2, U32>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{r, rest}:
      Con{Lg.St.reg(st, r), dt.vals(rest, st)}

def dt.vals_len(rs: List<&2, Nat>, +st: Cr.Cir.State) ->
  {List.length(&2, U32, dt.vals(rs, st)) == List.length(&2, Nat, rs) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, dt.vals(rest, st)), List.length(&2, Nat, rest), dt.vals_len(rest, st))

def dt.eval_list(rs: List<&2, Nat>, +st: Cr.Cir.State,
  +h: {SE.se.RegsLt(rs, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Cr.Cir.eval.many(True{}, Cg.Cg.expr_list(rs), st) == Some{dt.vals(rs, st)} : Maybe<&2, List<&2, U32>>}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +hr = K.bool.and_l(Nat.is_lt(r, Lg.St.nregs(st)), SE.se.RegsLt(rest, Lg.St.nregs(st)), h)
      +ht = K.bool.and_r(Nat.is_lt(r, Lg.St.nregs(st)), SE.se.RegsLt(rest, Lg.St.nregs(st)), h)
      +e1 = ST.st.reg_some(st, r, hr)
      +e2 = dt.eval_list(rest, st, ht)
      %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), Some{Lg.St.reg(st, r)}, e1) :
        {Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many(True{}, Cg.Cg.expr_list(rest), st)) ==
          Some{Con{Lg.St.reg(st, r), dt.vals(rest, st)}} : Maybe<&2, List<&2, U32>>}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(True{}, Cg.Cg.expr_list(rest), st), Some{dt.vals(rest, st)}, e2) :
        {Cr.Cir.eval.many.cons(Some{Lg.St.reg(st, r)}, _) ==
          Some{Con{Lg.St.reg(st, r), dt.vals(rest, st)}} : Maybe<&2, List<&2, U32>>}
      {==}

# ParamRts of a state whose regs start with v: shift by one
def dt.prts_shift(args: List<&2, El.Arg>, +S: Cr.Cir.State, +v: U32, +R: List<&2, U32>, +i: Nat) ->
  {SS.ParamRts.go(ST.st.with_regs(S, Con{v, R}), args, 1n+i) == SS.ParamRts.go(ST.st.with_regs(S, R), args, i) : List<&2, Hp.Rt>}:
  match args:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +t}, +rest}:
      +eh : {Lg.St.reg(ST.st.with_regs(S, Con{v, R}), 1n+i) == Lg.St.reg(ST.st.with_regs(S, R), i) : U32} =
        Equal.trans(U32, Lg.St.reg(ST.st.with_regs(S, Con{v, R}), 1n+i), Maybe.default(&2, U32, List.get(&2, U32, R, i), 0),
          Lg.St.reg(ST.st.with_regs(S, R), i),
          ST.st.reg_with_regs(S, Con{v, R}, 1n+i),
          Equal.sym(U32, Lg.St.reg(ST.st.with_regs(S, R), i), Maybe.default(&2, U32, List.get(&2, U32, R, i), 0),
            ST.st.reg_with_regs(S, R, i)))
      +ih = dt.prts_shift(rest, S, v, R, 1n+i)
      %eh : {Con{Hp.Rt{Lg.St.reg(ST.st.with_regs(S, Con{v, R}), 1n+i), 0n, t}, SS.ParamRts.go(ST.st.with_regs(S, Con{v, R}), rest, 2n+i)} ==
        Con{Hp.Rt{_, 0n, t}, SS.ParamRts.go(ST.st.with_regs(S, R), rest, 1n+i)} : List<&2, Hp.Rt>}
      %ih : {Con{Hp.Rt{Lg.St.reg(ST.st.with_regs(S, Con{v, R}), 1n+i), 0n, t}, SS.ParamRts.go(ST.st.with_regs(S, Con{v, R}), rest, 2n+i)} ==
        Con{Hp.Rt{Lg.St.reg(ST.st.with_regs(S, Con{v, R}), 1n+i), 0n, t}, _} : List<&2, Hp.Rt>}
      {==}

# the callee's params, as the caller's arg roots
def dt.prts_cal(rs: List<&2, Nat>, vargs: List<&2, El.Arg>, +S: Cr.Cir.State, +z: List<&2, U32>,
  +hlen: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) == True{} : Bool}) ->
  {SS.ParamRts.go(ST.st.with_regs(S, List.append(&2, U32, dt.vals(rs, S), z)), vargs, 0n) == SS.ArgsRts(S, rs, vargs) : List<&2, Hp.Rt>}:
  match rs vargs:
    case Nil{} Nil{}:
      {==}
    case Con{+r, +rr} Con{El.Arg{+q, +t}, +vr}:
      +R = List.append(&2, U32, dt.vals(rr, S), z)
      +a = Lg.St.reg(S, r)
      +eh : {Lg.St.reg(ST.st.with_regs(S, Con{a, R}), 0n) == a : U32} = ST.st.reg_with_regs(S, Con{a, R}, 0n)
      +es : {SS.ParamRts.go(ST.st.with_regs(S, Con{a, R}), vr, 1n) == SS.ParamRts.go(ST.st.with_regs(S, R), vr, 0n) : List<&2, Hp.Rt>} =
        dt.prts_shift(vr, S, a, R, 0n)
      +ih = dt.prts_cal(rr, vr, S, z, hlen)
      %eh :
        {Con{Hp.Rt{Lg.St.reg(ST.st.with_regs(S, Con{a, R}), 0n), 0n, t}, SS.ParamRts.go(ST.st.with_regs(S, Con{a, R}), vr, 1n)} ==
          Con{Hp.Rt{_, 0n, t}, SS.ArgsRts(S, rr, vr)} : List<&2, Hp.Rt>}
      %Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(ST.st.with_regs(S, Con{a, R}), vr, 1n), SS.ParamRts.go(ST.st.with_regs(S, R), vr, 0n),
          SS.ArgsRts(S, rr, vr), es, ih) :
        {Con{Hp.Rt{Lg.St.reg(ST.st.with_regs(S, Con{a, R}), 0n), 0n, t}, SS.ParamRts.go(ST.st.with_regs(S, Con{a, R}), vr, 1n)} ==
          Con{Hp.Rt{Lg.St.reg(ST.st.with_regs(S, Con{a, R}), 0n), 0n, t}, _} : List<&2, Hp.Rt>}
      {==}
    case Nil{} Con{+a1, +vr1}:
      K.bool.ff({SS.ParamRts.go(ST.st.with_regs(S, z), Con{a1, vr1}, 0n) == Nil{} : List<&2, Hp.Rt>}, hlen)
    case Con{+r1, +rr1} Nil{}:
      {==}

def dt.quan_eq_ok(p: Bk.Quan, q: Bk.Quan, +h: {C.Quan.is_eq(p, q) == True{} : Bool}) -> {p == q : Bk.Quan}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)

# Semantics
# ---------

def dt.Hst(+ds: List<&2, Bk.Def>, +t: Bk.Term, +c: Bk.Term, bd: SS.Bound) -> Type:
  Or(SS.Steps0B(ds, t, c, bd), SS.Eval.stuck(ds, t) & SS.Eval.stuck(ds, c))

def dt.stuck_dup(+ds: List<&2, Bk.Def>, +t: Bk.Term, h: SS.Eval.stuck(ds, t), -R: Type,
  k: SS.Eval.stuck(ds, t) -> SS.Eval.stuck(ds, t) -> R) -> R:
  (+k1, p1) = h
  (+u1, p2) = p1
  (+hk1, p3) = p2
  (hnv0, hns0) = p3
  +hnv : {El.Eval.vals(ds, u1, False{}) == False{} : Bool} = hnv0
  +hns : {El.Eval.step(ds, u1) == None{} : Maybe<Bk.Term>} = hns0
  s1 : SS.Eval.stuck(ds, t) = (k1, (u1, (hk1, (hnv, hns))))
  s2 : SS.Eval.stuck(ds, t) = (k1, (u1, (hk1, (hnv, hns))))
  k(s1, s2)

def dt.hst_dup(+ds: List<&2, Bk.Def>, +t: Bk.Term, +c: Bk.Term, bd: SS.Bound, h: dt.Hst(ds, t, c, bd), -R: Type,
  k: dt.Hst(ds, t, c, bd) -> dt.Hst(ds, t, c, bd) -> R) -> R:
  match h:
    case Inl{s0}:
      SE.se.steps0.with_dup(ds, t, c, bd, s0, R, a => b => k(Inl{a}, Inl{b}))
    case Inr{Tuple{sa, sb}}:
      dt.stuck_dup(ds, t, sa, R, a1 => a2 =>
        dt.stuck_dup(ds, c, sb, R, b1 => b2 => k(Inr{(a1, b1)}, Inr{(a2, b2)})))

def dt.froom_dup(+x: Hp.Cx, +rc: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: SS.Bound, h: SS.FRoom(x, rc, fs, bd), -R: Type,
  k: SS.FRoom(x, rc, fs, bd) -> SS.FRoom(x, rc, fs, bd) -> R) -> R:
  match bd h:
    case SS.Bound.any{} e0:
      +e : {List.is_empty(&2, Hp.Rt, rc) == True{} : Bool} = e0
      k(e, e)
    case SS.Bound.fin{+n, +s, +cap} e0:
      +e : {List.is_empty(&2, Hp.Rt, rc) && Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, SS.CgNeed(Hp.Cx.ds(x)))),
        Nat.mul(3n, Nat.add(Nat.add(SS.RtsSize(rc), SS.FrsSize(fs)), s))), Nat.mul(2n, cap)) == True{} : Bool} = e0
      k(e, e)

# the callee's run is bounded
def dt.tb_call(+ds: List<&2, Bk.Def>, +t: Bk.Term, +c: Bk.Term, bd: SS.Bound,
  hst: dt.Hst(ds, t, c, bd), tb: SS.TermBound(ds, t, bd)) -> SS.TermBound(ds, c, bd):
  match bd hst tb:
    case SS.Bound.any{} _ _:
      Unit{}
    case SS.Bound.fin{+n, +s, +cap} Inl{s0} tb1:
      SE.se.termbound.step0(ds, t, c, SS.Bound.fin{n, s, cap}, tb1, s0)
    case SS.Bound.fin{+n, +s, +cap} Inr{Tuple{sa, _}} tb1:
      Empty.absurd(SS.TermBound(ds, c, SS.Bound.fin{n, s, cap}), ST.st.termbound_not_stuck(ds, t, n, s, cap, tb1, sa))

# status 1: a value
def dt.post1(+ds: List<&2, Bk.Def>, +t: Bk.Term, +c: Bk.Term, +v: Bk.Term, +bd: SS.Bound,
  hst: dt.Hst(ds, t, c, bd), tb: SS.TermBound(ds, t, bd),
  h1: SS.Steps1B(ds, c, v, bd), +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) -> SS.Steps0B(ds, t, v, bd):
  match hst:
    case Inl{s0}:
      SE.se.steps0.of_1(ds, t, v, bd, SE.se.steps1.of_0_1(ds, t, c, v, bd, s0, h1, tb))
    case Inr{Tuple{_, sc}}:
      Empty.absurd(SS.Steps0B(ds, t, v, bd),
        ST.st.stuck_not_val(ds, c, v, SE.se.steps1.to_steps(ds, c, v, bd, h1), hv, sc))

# status 2: a term
def dt.post2(+ds: List<&2, Bk.Def>, +t: Bk.Term, +c: Bk.Term, +u: Bk.Term, +bd: SS.Bound,
  hst: dt.Hst(ds, t, c, bd), tb: SS.TermBound(ds, t, bd),
  h2: Or(SS.Steps1B(ds, c, u, bd), SS.Eval.stuck(ds, c) & SS.Eval.stuck(ds, u))) ->
  Or(SS.Steps0B(ds, t, u, bd), SS.Eval.stuck(ds, t) & SS.Eval.stuck(ds, u)):
  match hst h2:
    case Inl{s0} Inl{s1}:
      Inl{SE.se.steps0.of_1(ds, t, u, bd, SE.se.steps1.of_0_1(ds, t, c, u, bd, s0, s1, tb))}
    case Inl{s0} Inr{Tuple{sc, su}}:
      Inr{(SE.se.eval_stuck.of_steps0(ds, t, c, SE.se.steps0.to_steps(ds, t, c, bd, s0), sc), su)}
    case Inr{Tuple{stt, sc}} Inl{s1}:
      Inr{(stt, ST.st.stuck_of_steps1_r(ds, c, u, SE.se.steps1.to_steps(ds, c, u, bd, s1), sc))}
    case Inr{Tuple{stt, _}} Inr{Tuple{_, su}}:
      Inr{(stt, su)}

# status 3: stuck
def dt.post3(+ds: List<&2, Bk.Def>, +t: Bk.Term, +c: Bk.Term, +bd: SS.Bound,
  hst: dt.Hst(ds, t, c, bd), hc: SS.Eval.stuck(ds, c)) -> SS.Eval.stuck(ds, t):
  match hst:
    case Inl{s0}:
      SE.se.eval_stuck.of_steps0(ds, t, c, SE.se.steps0.to_steps(ds, t, c, bd, s0), hc)
    case Inr{Tuple{stt, _}}:
      stt

# Room
# ----

# the args, their App nodes and the head fit in the spine
def dt.spine.size2(args: List<&2, El.Arg>, +t: Bk.Term) ->
  N.Le(Nat.add(List.length(&2, El.Arg, args), Nat.add(MR.mr.args.size(args), Pg.Term.size(t))), Pg.Term.size(El.Term.spine(args, t))):
  match args:
    case Nil{}:
      N.le_refl(Pg.Term.size(t))
    case Con{El.Arg{+q, +a}, +rest}:
      +sa = Pg.Term.size(a)
      +st = Pg.Term.size(t)
      +ra = MR.mr.args.size(rest)
      +la = List.length(&2, El.Arg, rest)
      +ih = dt.spine.size2(rest, Bk.Term.App{q, t, a})
      # (sa + ra) + st == ra + (st + sa)
      +e1 : {Nat.add(Nat.add(sa, ra), st) == Nat.add(ra, Nat.add(st, sa)) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(sa, ra), st), Nat.add(sa, Nat.add(ra, st)), Nat.add(ra, Nat.add(st, sa)),
          N.add_assoc(sa, ra, st),
          Equal.trans(Nat, Nat.add(sa, Nat.add(ra, st)), Nat.add(ra, Nat.add(sa, st)), Nat.add(ra, Nat.add(st, sa)),
            N.add_swap(sa, ra, st),
            Equal.cong(Nat, Nat, z => Nat.add(ra, z), Nat.add(sa, st), Nat.add(st, sa), LgP.lg.add_comm(sa, st))))
      +Y = Nat.add(ra, Nat.add(st, sa))
      # la + (ra + (1 + (st + sa))) == 1 + (la + Y)
      +e2 : {Nat.add(la, Nat.add(ra, 1n+Nat.add(st, sa))) == 1n+Nat.add(la, Y) : Nat} =
        Equal.trans(Nat, Nat.add(la, Nat.add(ra, 1n+Nat.add(st, sa))), Nat.add(la, 1n+Y), 1n+Nat.add(la, Y),
          Equal.cong(Nat, Nat, z => Nat.add(la, z), Nat.add(ra, 1n+Nat.add(st, sa)), 1n+Y, N.add_succ_r(ra, Nat.add(st, sa))),
          N.add_succ_r(la, Y))
      +e3 : {1n+Nat.add(la, Nat.add(Nat.add(sa, ra), st)) == Nat.add(la, Nat.add(ra, 1n+Nat.add(st, sa))) : Nat} =
        Equal.trans(Nat, 1n+Nat.add(la, Nat.add(Nat.add(sa, ra), st)), 1n+Nat.add(la, Y), Nat.add(la, Nat.add(ra, 1n+Nat.add(st, sa))),
          Equal.cong(Nat, Nat, z => 1n+Nat.add(la, z), Nat.add(Nat.add(sa, ra), st), Y, e1),
          Equal.sym(Nat, Nat.add(la, Nat.add(ra, 1n+Nat.add(st, sa))), 1n+Nat.add(la, Y), e2))
      N.le_rw_l(Nat.add(la, Nat.add(ra, 1n+Nat.add(st, sa))), 1n+Nat.add(la, Nat.add(Nat.add(sa, ra), st)),
        Pg.Term.size(El.Term.spine(rest, Bk.Term.App{q, t, a})),
        Equal.sym(Nat, 1n+Nat.add(la, Nat.add(Nat.add(sa, ra), st)), Nat.add(la, Nat.add(ra, 1n+Nat.add(st, sa))), e3), ih)

# room for the App nodes of the rebuilt call term, next to the live cells
def dt.room(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hk: List<&2, Word(8n)>, +vargs: List<&2, El.Arg>, +PR: List<&2, Hp.Rt>, +rc: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, bd: SS.Bound,
  +mp: VM.MetaPrimOk(x, meta), +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +ePR: {SS.RtsSize(PR) == MR.mr.args.size(vargs) : Nat},
  +hh: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, PR, rc), sp, fs, []) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(hk, vargs), bd),
  hfr: SS.FRoom(x, rc, fs, bd)) -> SE.BdRoom(x, List.length(&2, El.Arg, vargs), L, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{+n, +s, +cap}:
      +ds = Hp.Cx.ds(x)
      +Nd = SS.CgNeed(ds)
      +l = List.length(&2, U32, L)
      +v = List.length(&2, El.Arg, vargs)
      +A0 = MR.mr.args.size(vargs)
      +R0 = SS.RtsSize(rc)
      +F0 = SS.FrsSize(fs)
      +d6 = Nat.double(6144n)
      +dN = Nat.double(Nd)
      +X = Nat.add(Nat.add(A0, R0), F0)
      +RF = Nat.add(R0, F0)
      +hl0 = MR.mr.live.cg(x, meta, nregs, st, L, List.append(&2, Hp.Rt, PR, rc), sp, fs, mp, hic, hh)
      +eR = Equal.trans(Nat, SS.RtsSize(List.append(&2, Hp.Rt, PR, rc)), Nat.add(SS.RtsSize(PR), R0), Nat.add(A0, R0),
        MR.mr.rts.app(PR, rc),
        Equal.cong(Nat, Nat, z => Nat.add(z, R0), SS.RtsSize(PR), A0, ePR))
      +hl : N.Le(Nat.double(l), Nat.add(d6, Nat.mul(3n, X))) =
        N.le_rw_r(Nat.double(l), Nat.add(d6, Nat.mul(3n, Nat.add(SS.RtsSize(List.append(&2, Hp.Rt, PR, rc)), F0))),
          Nat.add(d6, Nat.mul(3n, X)),
          Equal.cong(Nat, Nat, z => Nat.add(d6, Nat.mul(3n, Nat.add(z, F0))), SS.RtsSize(List.append(&2, Hp.Rt, PR, rc)), Nat.add(A0, R0), eR),
          hl0)
      # v + (A0 + 1) <= s
      +hsp : N.Le(Nat.add(v, Nat.add(A0, 1n)), s) =
        N.le_trans(Nat.add(v, Nat.add(A0, 1n)), Pg.Term.size(SS.CallTerm(hk, vargs)), s,
          dt.spine.size2(vargs, Bk.Term.Ref{hk}), MR.mr.tb.size(ds, SS.CallTerm(hk, vargs), n, s, cap, tb))
      +hvA : N.Le(Nat.add(v, A0), s) =
        N.le_trans(Nat.add(v, A0), Nat.add(v, Nat.add(A0, 1n)), s,
          N.add_mono(v, v, A0, Nat.add(A0, 1n), N.le_refl(v), N.le_add_r(A0, 1n)), hsp)
      # v + X == RF + (v + A0)
      +eX : {Nat.add(v, X) == Nat.add(RF, Nat.add(v, A0)) : Nat} =
        Equal.trans(Nat, Nat.add(v, X), Nat.add(v, Nat.add(A0, RF)), Nat.add(RF, Nat.add(v, A0)),
          Equal.cong(Nat, Nat, z => Nat.add(v, z), X, Nat.add(A0, RF), N.add_assoc(A0, R0, F0)),
          Equal.trans(Nat, Nat.add(v, Nat.add(A0, RF)), Nat.add(Nat.add(v, A0), RF), Nat.add(RF, Nat.add(v, A0)),
            Equal.sym(Nat, Nat.add(Nat.add(v, A0), RF), Nat.add(v, Nat.add(A0, RF)), N.add_assoc(v, A0, RF)),
            LgP.lg.add_comm(Nat.add(v, A0), RF)))
      +hvX : N.Le(Nat.add(v, X), Nat.add(RF, s)) =
        N.le_rw_l(Nat.add(RF, Nat.add(v, A0)), Nat.add(v, X), Nat.add(RF, s), Equal.sym(Nat, Nat.add(v, X), Nat.add(RF, Nat.add(v, A0)), eX),
          N.add_mono(RF, RF, Nat.add(v, A0), s, N.le_refl(RF), hvA))
      +M3b = Nat.mul(3n, Nat.add(RF, s))
      +hM : N.Le(Nat.mul(3n, Nat.add(v, X)), M3b) = N.mul_mono_r(3n, Nat.add(v, X), Nat.add(RF, s), hvX)
      # 2v <= 3v
      +h2v : N.Le(Nat.double(v), Nat.mul(3n, v)) =
        N.le_rw_l(Nat.mul(2n, v), Nat.double(v), Nat.mul(3n, v), MR.mr.mul2(v), N.le_add_l(v, Nat.mul(2n, v)))
      # 2(v + l) <= 3v + (d6 + 3X) = d6 + 3(v + X)
      +h1 : N.Le(Nat.double(Nat.add(v, l)), Nat.add(Nat.mul(3n, v), Nat.add(d6, Nat.mul(3n, X)))) =
        N.le_rw_l(Nat.add(Nat.double(v), Nat.double(l)), Nat.double(Nat.add(v, l)), Nat.add(Nat.mul(3n, v), Nat.add(d6, Nat.mul(3n, X))),
          Equal.sym(Nat, Nat.double(Nat.add(v, l)), Nat.add(Nat.double(v), Nat.double(l)), N.double_add(v, l)),
          N.add_mono(Nat.double(v), Nat.mul(3n, v), Nat.double(l), Nat.add(d6, Nat.mul(3n, X)), h2v, hl))
      +e4 : {Nat.add(Nat.mul(3n, v), Nat.add(d6, Nat.mul(3n, X))) == Nat.add(d6, Nat.mul(3n, Nat.add(v, X))) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.mul(3n, v), Nat.add(d6, Nat.mul(3n, X))), Nat.add(d6, Nat.add(Nat.mul(3n, v), Nat.mul(3n, X))),
          Nat.add(d6, Nat.mul(3n, Nat.add(v, X))),
          N.add_swap(Nat.mul(3n, v), d6, Nat.mul(3n, X)),
          Equal.cong(Nat, Nat, z => Nat.add(d6, z), Nat.add(Nat.mul(3n, v), Nat.mul(3n, X)), Nat.mul(3n, Nat.add(v, X)),
            Equal.sym(Nat, Nat.mul(3n, Nat.add(v, X)), Nat.add(Nat.mul(3n, v), Nat.mul(3n, X)), MR.mr.mul3_add(v, X))))
      +h2 : N.Le(Nat.double(Nat.add(v, l)), Nat.add(d6, M3b)) =
        N.le_trans(Nat.double(Nat.add(v, l)), Nat.add(d6, Nat.mul(3n, Nat.add(v, X))), Nat.add(d6, M3b),
          N.le_rw_r(Nat.double(Nat.add(v, l)), Nat.add(Nat.mul(3n, v), Nat.add(d6, Nat.mul(3n, X))), Nat.add(d6, Nat.mul(3n, Nat.add(v, X))), e4, h1),
          N.add_mono(d6, d6, Nat.mul(3n, Nat.add(v, X)), M3b, N.le_refl(d6), hM))
      +Y2 = Nat.mul(2n, Nat.add(6144n, Nd))
      +e6 = Equal.trans(Nat, Nat.add(d6, dN), Nat.double(Nat.add(6144n, Nd)), Y2,
        Equal.sym(Nat, Nat.double(Nat.add(6144n, Nd)), Nat.add(d6, dN), N.double_add(6144n, Nd)),
        Equal.sym(Nat, Y2, Nat.double(Nat.add(6144n, Nd)), MR.mr.mul2(Nat.add(6144n, Nd))))
      +hd6 : N.Le(d6, Y2) = N.le_rw_r(d6, Nat.add(d6, dN), Y2, e6, N.le_add_r(d6, dN))
      +h3 : N.Le(Nat.double(Nat.add(v, l)), Nat.add(Y2, M3b)) =
        N.le_trans(Nat.double(Nat.add(v, l)), Nat.add(d6, M3b), Nat.add(Y2, M3b), h2,
          N.add_mono(d6, Y2, M3b, M3b, hd6, N.le_refl(M3b)))
      +h4 : N.Le(Nat.double(Nat.add(v, l)), Nat.mul(2n, cap)) =
        N.le_trans(Nat.double(Nat.add(v, l)), Nat.add(Y2, M3b), Nat.mul(2n, cap), h3,
          N.toLe(Nat.add(Y2, M3b), Nat.mul(2n, cap), SS.FRoom.fin(x, rc, fs, n, s, cap, hfr)))
      +h5 = N.le_rw_r(Nat.double(Nat.add(v, l)), Nat.mul(2n, cap), Nat.double(cap), MR.mr.mul2(cap), h4)
      MeI.me.fromT(Nat.is_le(Nat.add(v, l), cap), MR.mr.half(Nat.add(v, l), cap, h5))

# Build the call term (status 4)
# -------------------------------

def dt.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def dt.or_fr(a: Bool, b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)
    case False{}:
      h

# an arg register is neither dst nor ta
def dt.hw(+r: Nat, +dst: Nat, +ar: Nat,
  +hne: {Nat.is_eq(r, dst) == False{} : Bool},
  +hge: {Nat.is_le(Cg.Cg.r.first(ar), r) == True{} : Bool}) ->
  {K.Has([dst, Cg.Cg.r.ta(ar)], r) == False{} : Bool}:
  +h1 : {Nat.is_eq(dst, r) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(dst, r), Nat.is_eq(r, dst), False{}, K.nat.is_eq_sym(dst, r), hne)
  +hlt : {Nat.is_lt(4n+ar, r) == True{} : Bool} =
    SE.se.nat_lt_via(4n+ar, 7n+ar, r, SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar)), hge)
  +h2 : {Nat.is_eq(Cg.Cg.r.ta(ar), r) == False{} : Bool} = SE.se.nat_ne_of_lt(4n+ar, r, hlt)
  K.bool.or_f(Nat.is_eq(dst, r), K.Has([Cg.Cg.r.ta(ar)], r), h1,
    K.bool.or_f(Nat.is_eq(Cg.Cg.r.ta(ar), r), K.Has([], r), h2, {==}))

# the facts after one App node of build_apps_regs
def dt.mk_post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +dst: Nat, +st: Cr.Cir.State,
  +RS: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +tq: Bk.Term,
  +Lj: List<&2, U32>, +s: Cr.Cir.State, +s1: Cr.Cir.State,
  +hk: {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s), [dst, Cg.Cg.r.ta(ar)], 0n) == True{} : Bool},
  +hsa: {SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) == True{} : Bool},
  +hm: {SS.MemOk(x, st, s, Lj, bd) == True{} : Bool},
  r1: SE.BdRoom(x, 1n, Lj, bd),
  +mp: {SE.MakeB(x, meta, nregs, s, Lj, RS, sp, fs, dst, 0, 0, 0, tq, R.Alloc.cell(s), s1) == True{} : Bool},
  -G: Type,
  k: @+hc1:{SS.CgH(x, meta, nregs, s1, Con{R.Alloc.cell(s), Lj}, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, tq}, RS}, sp, fs, []) == True{} : Bool} ->
    @+hk1:{Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), [dst, Cg.Cg.r.ta(ar)], 0n) == True{} : Bool} ->
    @+hsa1:{SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool} ->
    @+hm1:{SS.MemOk(x, st, s1, Con{R.Alloc.cell(s), Lj}, bd) == True{} : Bool} -> G) -> G:
  +A = R.Alloc.cell(s)
  +c1 = SS.CgH(x, meta, nregs, s1, Con{A, Lj}, Con{Hp.Rt{A, 0n, tq}, RS}, sp, fs, [])
  +c2 = SS.SameFixed(s, s1)
  +c3 = I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s1))
  +c4 = Lg.St.kept(s, s1, [dst])
  +c5 = U32.is_eq(Lg.St.reg(s1, dst), A)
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
  +hkk = K.bool.and_r(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +hag = K.bool.and_r(c1 && c2, c3, g3)
  +hcg = K.bool.and_l(c1, c2, g2)
  +hsf = K.bool.and_r(c1, c2, g2)
  +erd = SE.se.u32_eq_ok(Lg.St.reg(s1, dst), A, hrd)
  +hc2 : {SS.CgH(x, meta, nregs, s1, Con{A, Lj}, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, tq}, RS}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, dst), A, erd) :
      {SS.CgH(x, meta, nregs, s1, Con{A, Lj}, Con{Hp.Rt{_, 0n, tq}, RS}, sp, fs, []) == True{} : Bool}; hcg)
  +hkr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s), Lg.St.regs(s1), [dst], 0n), U32.is_le(Lg.St.next(s), Lg.St.next(s1)), hkk)
  +hkw : {Lg.Regs.kept(Lg.St.regs(s), Lg.St.regs(s1), [dst, Cg.Cg.r.ta(ar)], 0n) == True{} : Bool} =
    LgP.lg.regs.kept_app_l(Lg.St.regs(s), Lg.St.regs(s1), [dst], [Cg.Cg.r.ta(ar)], 0n, hkr)
  +hk1 = LgP.lg.regs.kept_trans(Lg.St.regs(st), Lg.St.regs(s), Lg.St.regs(s1), [dst, Cg.Cg.r.ta(ar)], 0n, hk, hkw)
  +hsf0 = K.bool.and_l(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
  +hag0 = K.bool.and_r(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
  +hsa1 = K.bool.and_i(SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)),
    SE.se.same_fixed.trans(st, s, s1, hsf0, hsf),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s), Lg.St.cells(s1), hag0, hag))
  +hm1 = SE.se.op.mem_ok_trans(x, st, s, s1, Lj, Con{A, Lj}, bd, hm, SE.se.mk.memok(x, s, s1, Lj, A, bd, r1, hst, hw))
  k(hc2, hk1, hsa1, hm1)

# build_apps_regs(args, rs, dst): dst goes from acc to spine(vargs, acc); the arg
# roots (frozen at st) are used up
def dt.bapps(args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>, rs: List<&2, Nat>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ar: Nat, +dst: Nat,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +st: Cr.Cir.State, +acc: Bk.Term, +Lj: List<&2, U32>, +s: Cr.Cir.State,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hdl: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hrg: {SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hnd: {K.Has(rs, dst) == False{} : Bool},
  +hva: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hlen: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) == True{} : Bool},
  +hc: {SS.CgH(x, meta, nregs, s, Lj, Con{Hp.Rt{Lg.St.reg(s, dst), 0n, acc},
    List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller)}, sp, fs, []) == True{} : Bool},
  +hk: {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s), [dst, Cg.Cg.r.ta(ar)], 0n) == True{} : Bool},
  +hsa: {SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) == True{} : Bool},
  +hm: {SS.MemOk(x, st, s, Lj, bd) == True{} : Bool},
  hr: SE.BdRoom(x, List.length(&2, El.Arg, vargs), Lj, bd),
  +nxt: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type,
  k: @+s1:Cr.Cir.State -> @+Lb:List<&2, U32> ->
    @+hc1:{SS.CgH(x, meta, nregs, s1, Lb, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, El.Term.spine(vargs, acc)}, rs_caller}, sp, fs, []) == True{} : Bool} ->
    @+hk1:{Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), [dst, Cg.Cg.r.ta(ar)], 0n) == True{} : Bool} ->
    @+hsa1:{SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool} ->
    @+hm1:{SS.MemOk(x, st, s1, Lb, bd) == True{} : Bool} ->
    SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)) ->
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.build_apps_regs(args, rs, dst), s,
    s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)):
  match args vargs rs:
    case Nil{} Nil{} Nil{}:
      SE.se.exec.nop(x, bd, R.Funcs(extra), s, s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q),
        k(s, Lj, hc, hk, hsa, hm))
    case Con{Cg.Cg.Arg{+q, +at}, +ra} Con{El.Arg{+vq, +a}, +rv} Con{+r, +rr}:
      +ds = Hp.Cx.ds(x)
      +W : List<&2, Nat> = [dst, Cg.Cg.r.ta(ar)]
      Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)
      +bq = C.Quan.is_eq(q, vq)
      +bl = Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{})
      +hq0 = K.bool.and_l(bq && bl, SS.ValArgsOk(ds, ra, rv), hva)
      +hva2 = K.bool.and_r(bq && bl, SS.ValArgsOk(ds, ra, rv), hva)
      +eq : {q == vq : Bk.Quan} = dt.quan_eq_ok(q, vq, K.bool.and_l(bq, bl, hq0))
      +hrg1 = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nregs), SS.RegsInRange(rr, Cg.Cg.r.first(ar), nregs), hrg)
      +hrg2 = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nregs), SS.RegsInRange(rr, Cg.Cg.r.first(ar), nregs), hrg)
      +hge = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nregs), hrg1)
      +hrl = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nregs), hrg1)
      +hne = dt.or_fl(Nat.is_eq(r, dst), K.Has(rr, dst), hnd)
      +hnd2 = dt.or_fr(Nat.is_eq(r, dst), K.Has(rr, dst), hnd)
      +hw = dt.hw(r, dst, ar, hne, hge)
      +erp : {Lg.St.reg(s, r) == Lg.St.reg(st, r) : U32} = STB.stb.reg_kept(st, s, W, r, hk, hw)
      +en : {Lg.St.nregs(s) == Lg.St.nregs(st) : Nat} = STB.stb.kept_len(Lg.St.regs(st), Lg.St.regs(s), W, 0n, hk)
      +hns : {Nat.is_le(nregs, Lg.St.nregs(s)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(s), Lg.St.nregs(st), en) : {Nat.is_le(nregs, _) == True{} : Bool}
        hn
      +hd : {Nat.is_lt(dst, Lg.St.nregs(s)) == True{} : Bool} = SE.se.nat_lt_via(dst, nregs, Lg.St.nregs(s), hdl, hns)
      +hb : {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool} = SE.se.nat_lt_via(r, nregs, Lg.St.nregs(s), hrl, hns)
      +RS : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.ArgsRts(st, rr, rv), rs_caller)
      +hc2 : {SS.CgH(x, meta, nregs, s, Lj, Con{Hp.Rt{Lg.St.reg(s, dst), 0n, acc}, Con{Hp.Rt{Lg.St.reg(s, r), 0n, a}, RS}}, sp, fs, []) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.reg(s, r), Lg.St.reg(st, r), erp) :
          {SS.CgH(x, meta, nregs, s, Lj, Con{Hp.Rt{Lg.St.reg(s, dst), 0n, acc}, Con{Hp.Rt{_, 0n, a}, RS}}, sp, fs, []) == True{} : Bool}; hc)
      t0 = SMA.sma.make_q(extra, x, meta, nregs, s, Lj, RS, sp, fs, dst, r, q, acc, a, mp,
        SE.se.g.rm(x, meta, st, s, rm, hsa), SE.se.g.ic(x, meta, st, s, rm, hic, hsa), hd, hb, hc2)
      +mk : Cr.Cir.Stmt = Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(r))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(r))
      +rest : Cr.Cir.Stmt = Cg.Cg.build_apps_regs(ra, rr, dst)
      +tq : Bk.Term = Bk.Term.App{q, acc, a}
      Pm : Cr.Cir.State -> Type = s1 => SE.MakePost(x, meta, nregs, s, Lj, RS, sp, fs, dst, 0, 0, 0, tq, R.Alloc.cell(s), s1)
      Pi : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), rest, s1, Q1)
      STB.stb.room_split(x, List.length(&2, El.Arg, rv), Lj, R.Alloc.cell(s), bd, hr,
        SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{mk, rest}, s, Q1),
        r1a => r1b => r2 =>
          ex1 = SE.se.exec.of_tot(x, bd, R.Funcs(extra), mk, s,
            I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, Lj)), Pm, SE.se.mk.bdle(x, Lj, bd, r1a), t0)
          ex2 = SE.se.exec.wk(x, bd, R.Funcs(extra), mk, s, Pm, Pi,
            +s1 => mpo =>
              dt.mk_post(x, meta, nregs, ar, dst, st, RS, sp, fs, bd, tq, Lj, s, s1, hk, hsa, hm, r1b, mpo, Pi(s1),
                +hc1 => +hk1 => +hsa1 => +hm1 =>
                  dt.bapps(ra, rv, rr, x, meta, extra, nregs, ar, dst, rs_caller, sp, fs, bd, st, tq, Con{R.Alloc.cell(s), Lj}, s1,
                    mp, rm, hic, hn, hdl, hrg2, hnd2, hva2, hlen, hc1, hk1, hsa1, hm1, r2, nxt, Q,
                    +s2 => +Lb => +hc3 => +hk3 => +hsa3 => +hm3 =>
                      k(s2, Lb,
                        (%eq : {SS.CgH(x, meta, nregs, s2, Lb, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n,
                            El.Term.spine(rv, Bk.Term.App{_, acc, a})}, rs_caller}, sp, fs, []) == True{} : Bool}; hc3),
                        hk3, hsa3, hm3))),
            ex1)
          SE.se.exec.seq(x, bd, R.Funcs(extra), mk, rest, s, Q1, ex2))
    case Nil{} Nil{} Con{+r0, +rr0}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.build_apps_regs(Nil{}, Con{r0, rr0}, dst), s,
        s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)), hlen)
    case Con{Cg.Cg.Arg{+q0, +at0}, +ra0} Con{El.Arg{+vq0, +a0}, +rv0} Nil{}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.build_apps_regs(Con{Cg.Cg.Arg{q0, at0}, ra0}, Nil{}, dst), s,
        s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)), hlen)
    case Nil{} Con{El.Arg{+vq0, +a0}, +rv0} Nil{}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.build_apps_regs(Nil{}, Nil{}, dst), s,
        s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)), hva)
    case Nil{} Con{El.Arg{+vq0, +a0}, +rv0} Con{+r0, +rr0}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.build_apps_regs(Nil{}, Con{r0, rr0}, dst), s,
        s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)), hva)
    case Con{Cg.Cg.Arg{+q0, +at0}, +ra0} Nil{} Nil{}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.build_apps_regs(Con{Cg.Cg.Arg{q0, at0}, ra0}, Nil{}, dst), s,
        s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)), hva)
    case Con{Cg.Cg.Arg{+q0, +at0}, +ra0} Nil{} Con{+r0, +rr0}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.build_apps_regs(Con{Cg.Cg.Arg{q0, at0}, ra0}, Con{r0, rr0}, dst), s,
        s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)), hva)

# The call
# --------

def dt.reg_regs(+s: Cr.Cir.State, +s2: Cr.Cir.State, +r: Nat,
  +h: {Lg.St.regs(s2) == Lg.St.regs(s) : List<&2, U32>}) -> {Lg.St.reg(s2, r) == Lg.St.reg(s, r) : U32}:
  +e2 : {Lg.St.reg(s2, r) == Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s2), r), 0) : U32} =
    Equal.sym(U32, Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s2), r), 0), Lg.St.reg(s2, r), SE.se.st_reg.regs(s2, r))
  +e3 : {Lg.St.reg(s2, r) == Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s), r), 0) : U32} =
    %h : {Lg.St.reg(s2, r) == Maybe.default(&2, U32, List.get(&2, U32, _, r), 0) : U32}
    e2
  Equal.trans(U32, Lg.St.reg(s2, r), Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s), r), 0), Lg.St.reg(s, r),
    e3, SE.se.st_reg.regs(s, r))

def dt.args_rts_regs(rs: List<&2, Nat>, vargs: List<&2, El.Arg>, +s: Cr.Cir.State, +s2: Cr.Cir.State,
  +h: {Lg.St.regs(s2) == Lg.St.regs(s) : List<&2, U32>}) ->
  {SS.ArgsRts(s2, rs, vargs) == SS.ArgsRts(s, rs, vargs) : List<&2, Hp.Rt>}:
  match rs vargs:
    case Nil{} Nil{}:
      {==}
    case Con{+r, +rr} Con{El.Arg{+q, +t}, +vr}:
      +e1 = dt.reg_regs(s, s2, r, h)
      +ih = dt.args_rts_regs(rr, vr, s, s2, h)
      %e1 : {Con{Hp.Rt{Lg.St.reg(s2, r), 0n, t}, SS.ArgsRts(s2, rr, vr)} == Con{Hp.Rt{_, 0n, t}, SS.ArgsRts(s, rr, vr)} : List<&2, Hp.Rt>}
      %ih : {Con{Hp.Rt{Lg.St.reg(s2, r), 0n, t}, SS.ArgsRts(s2, rr, vr)} == Con{Hp.Rt{Lg.St.reg(s2, r), 0n, t}, _} : List<&2, Hp.Rt>}
      {==}
    case Nil{} Con{El.Arg{+q, +t}, +vr}:
      {==}
    case Con{+r, +rr} Nil{}:
      {==}

def dt.regs_with(st2: Cr.Cir.State, +r: List<&2, U32>) -> {Lg.St.regs(ST.st.with_regs(st2, r)) == r : List<&2, U32>}:
  match st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dt.args_rts_size(rs: List<&2, Nat>, vargs: List<&2, El.Arg>, +st: Cr.Cir.State,
  +hlen: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) == True{} : Bool}) ->
  {SS.RtsSize(SS.ArgsRts(st, rs, vargs)) == MR.mr.args.size(vargs) : Nat}:
  match rs vargs:
    case Nil{} Nil{}:
      {==}
    case Con{+r, +rr} Con{El.Arg{+q, +t}, +vr}:
      Equal.cong(Nat, Nat, z => Nat.add(Pg.Term.size(t), z), SS.RtsSize(SS.ArgsRts(st, rr, vr)), MR.mr.args.size(vr),
        dt.args_rts_size(rr, vr, st, hlen))
    case Nil{} Con{El.Arg{+q, +t}, +vr}:
      K.bool.ff({SS.RtsSize(SS.ArgsRts(st, Nil{}, Con{El.Arg{q, t}, vr})) == MR.mr.args.size(Con{El.Arg{q, t}, vr}) : Nat}, hlen)
    case Con{+r, +rr} Nil{}:
      K.bool.ff({SS.RtsSize(SS.ArgsRts(st, Con{r, rr}, Nil{})) == MR.mr.args.size(Nil{}) : Nat}, hlen)

# the caller's state S after the call: the callee's status in ta, its result in dst
def dt.CP.of(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +hk: List<&2, Word(8n)>, +dst: Nat,
  +st: Cr.Cir.State, +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +S: Cr.Cir.State) -> Type:
  match code_n:
    case 0n:
      Empty
    case 1n:
      &L2:List<&2, U32> -> &v:Bk.Term ->
        {SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{Lg.St.reg(S, dst), 0n, v}, rs_caller}, sp, fs, []) &&
          El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st, S, L2, bd) && SS.Kept(st, S, rs_caller) == True{} : Bool} &
        SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(hk, vargs), v, bd)
    case 2n:
      &L2:List<&2, U32> -> &u:Bk.Term ->
        {SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{Lg.St.reg(S, dst), 0n, u}, rs_caller}, sp, fs, []) &&
          SS.MemOk(x, st, S, L2, bd) == True{} : Bool} &
        Or(SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(hk, vargs), u, bd),
          SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs)) & SS.Eval.stuck(Hp.Cx.ds(x), u))
    case 3n:
      &L2:List<&2, U32> ->
        {SS.CgH(x, meta, nregs, S, L2, rs_caller, sp, fs, []) && SS.MemOk(x, st, S, L2, bd) == True{} : Bool} &
        SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))
    case 4n:
      &L2:List<&2, U32> ->
        {SS.CgH(x, meta, nregs, S, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller), sp, fs, []) &&
          SS.MemOk(x, st, S, L2, bd) == True{} : Bool}
    case _:
      Empty

def dt.CP(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +hk: List<&2, Word(8n)>, +ar: Nat, +dst: Nat,
  +st: Cr.Cir.State, +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +S: Cr.Cir.State) -> Type:
  {SS.SameFixed(st, S) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(S)) == True{} : Bool} &
  {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(S), [dst, Cg.Cg.r.ta(ar)], 0n) == True{} : Bool} &
  dt.CP.of(U32.to_nat(Lg.St.reg(S, Cg.Cg.r.ta(ar))), x, meta, nregs, hk, dst, st, rs, vargs, rs_caller, sp, fs, bd, S)

def dt.kept_with_regs_r(+st: Cr.Cir.State, s: Cr.Cir.State, +rg: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +h: {SS.Kept(st, s, rs) == True{} : Bool}) -> {SS.Kept(st, ST.st.with_regs(s, rg), rs) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def dt.vcells_wr(st: Cr.Cir.State, +rg: List<&2, U32>, +c: U32) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(ST.st.with_regs(st, rg))), Lg.St.cells(ST.st.with_regs(st, rg)), c) ==
   Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dt.rts_cells_wr(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +rg: List<&2, U32>) ->
  {Hp.Rts.cells(rs, ST.st.with_regs(st, rg)) == Hp.Rts.cells(rs, st) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(ST.st.with_regs(st, rg))), Lg.St.cells(ST.st.with_regs(st, rg)), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), dt.vcells_wr(st, rg, c)) :
        {List.append(&2, U32, _, Hp.Rts.cells(rest, ST.st.with_regs(st, rg))) ==
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), z),
        Hp.Rts.cells(rest, ST.st.with_regs(st, rg)), Hp.Rts.cells(rest, st), dt.rts_cells_wr(rest, st, rg))

def dt.kept_with_regs_l(st: Cr.Cir.State, +rg: List<&2, U32>, +s2: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +h: {SS.Kept(ST.st.with_regs(st, rg), s2, rs) == True{} : Bool}) -> {SS.Kept(st, s2, rs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+g0, +g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9, +g10}:
      %dt.rts_cells_wr(rs, Cr.Cir.State{g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10}, rg) :
        {Hp.Agree(_, SS.KCells(g1), SS.KCells(Lg.St.cells(s2))) && U32.is_le(g3, Lg.St.next(s2)) == True{} : Bool}
      h

# FuncPost of the callee -> CP.of of the caller
def dt.fpost(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +fnregs: Nat, +nregs: Nat, +hk: List<&2, Word(8n)>,
  +car: Nat, +dst: Nat, +st: Cr.Cir.State, +s3: Cr.Cir.State, +cal_regs: List<&2, U32>,
  +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st2: Cr.Cir.State, +regs_out: List<&2, U32>, +L3: List<&2, U32>,
  +hn_out: {Nat.is_le(nregs, List.length(&2, U32, regs_out)) == True{} : Bool},
  +epr: {SS.ParamRts(ST.st.with_regs(s3, cal_regs), vargs) == SS.ArgsRts(st, rs, vargs) : List<&2, Hp.Rt>},
  +hm3: {SS.MemOk(x, st, s3, L3, bd) == True{} : Bool},
  +hkc3: {SS.Kept(st, s3, rs_caller) == True{} : Bool},
  +hrtc: {SS.Rts(rs_caller, x, meta, st) == True{} : Bool},
  +hnz: {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(car))) == False{} : Bool},
  +ecd: {U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(car))) == code_n : Nat},
  +edst: {Lg.St.reg(ST.st.with_regs(st2, regs_out), dst) == Lg.St.reg(st2, Cg.Cg.r.res(car)) : U32},
  hf: SS.FuncPost.of(code_n, x, meta, fnregs, hk, Lg.St.reg(st2, Cg.Cg.r.res(car)), ST.st.with_regs(s3, cal_regs),
    vargs, rs_caller, sp, fs, bd, st2)) ->
  dt.CP.of(code_n, x, meta, nregs, hk, dst, st, rs, vargs, rs_caller, sp, fs, bd, ST.st.with_regs(st2, regs_out)):
  match code_n:
    case 0n:
      +hz = ST.st.u32_to_nat_zero_ok(Lg.St.reg(st2, Cg.Cg.r.st(car)), ecd)
      K.bool.tf2(Empty, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(car))), hz, hnz)
    case 1n:
      (+L2, (+v, (+hbk, h1))) = hf
      +hb = K.bool.and_l(SS.CgH(x, meta, fnregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(car)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, ST.st.with_regs(s3, cal_regs), st2, L2, bd), SS.Kept(ST.st.with_regs(s3, cal_regs), st2, rs_caller), hbk)
      +hkc = K.bool.and_r(SS.CgH(x, meta, fnregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(car)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, ST.st.with_regs(s3, cal_regs), st2, L2, bd), SS.Kept(ST.st.with_regs(s3, cal_regs), st2, rs_caller), hbk)
      +hk_out = SE.se.kept.trans_r(x, meta, st, s3, ST.st.with_regs(st2, regs_out), rs_caller, hrtc, hkc3,
        dt.kept_with_regs_r(s3, st2, regs_out, rs_caller, dt.kept_with_regs_l(s3, cal_regs, st2, rs_caller, hkc)))
      +s_cal = ST.st.with_regs(s3, cal_regs)
      +S = ST.st.with_regs(st2, regs_out)
      +v1 = Lg.St.reg(st2, Cg.Cg.r.res(car))
      +edst2 : {v1 == Lg.St.reg(S, dst) : U32} = Equal.sym(U32, Lg.St.reg(S, dst), v1, edst)
      +p1 = K.bool.and_l(SS.CgH(x, meta, fnregs, st2, L2, Con{Hp.Rt{v1, 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hm = K.bool.and_r(SS.CgH(x, meta, fnregs, st2, L2, Con{Hp.Rt{v1, 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hh = K.bool.and_l(SS.CgH(x, meta, fnregs, st2, L2, Con{Hp.Rt{v1, 0n, v}, rs_caller}, sp, fs, []),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), p1)
      +hv = K.bool.and_r(SS.CgH(x, meta, fnregs, st2, L2, Con{Hp.Rt{v1, 0n, v}, rs_caller}, sp, fs, []),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), p1)
      +hh_out0 = ST.st.cgh_with_regs(x, meta, fnregs, nregs, st2, regs_out, L2, Con{Hp.Rt{v1, 0n, v}, rs_caller}, sp, fs, [], hn_out, hh)
      +hh_out : {SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{Lg.St.reg(S, dst), 0n, v}, rs_caller}, sp, fs, []) == True{} : Bool} =
        %edst2 : {SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{_, 0n, v}, rs_caller}, sp, fs, []) == True{} : Bool}
        hh_out0
      +hm_out = SE.se.op.mem_ok_trans(x, st, s3, S, L3, L2, bd, hm3, ST.st.memok_with_regs(x, s3, st2, cal_regs, regs_out, L2, bd, hm))
      (L2, (v, (K.bool.and_i(SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{Lg.St.reg(S, dst), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st, S, L2, bd), SS.Kept(st, S, rs_caller), K.bool.and_i(SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{Lg.St.reg(S, dst), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st, S, L2, bd),
        K.bool.and_i(SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{Lg.St.reg(S, dst), 0n, v}, rs_caller}, sp, fs, []),
          El.Eval.vals(Hp.Cx.ds(x), v, False{}), hh_out, hv), hm_out), hk_out), h1)))
    case 2n:
      (+L2, (+u, (+hb, hor))) = hf
      +s_cal = ST.st.with_regs(s3, cal_regs)
      +S = ST.st.with_regs(st2, regs_out)
      +v1 = Lg.St.reg(st2, Cg.Cg.r.res(car))
      +edst2 : {v1 == Lg.St.reg(S, dst) : U32} = Equal.sym(U32, Lg.St.reg(S, dst), v1, edst)
      +hh = K.bool.and_l(SS.CgH(x, meta, fnregs, st2, L2, Con{Hp.Rt{v1, 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hm = K.bool.and_r(SS.CgH(x, meta, fnregs, st2, L2, Con{Hp.Rt{v1, 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hh_out0 = ST.st.cgh_with_regs(x, meta, fnregs, nregs, st2, regs_out, L2, Con{Hp.Rt{v1, 0n, u}, rs_caller}, sp, fs, [], hn_out, hh)
      +hh_out : {SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{Lg.St.reg(S, dst), 0n, u}, rs_caller}, sp, fs, []) == True{} : Bool} =
        %edst2 : {SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{_, 0n, u}, rs_caller}, sp, fs, []) == True{} : Bool}
        hh_out0
      +hm_out = SE.se.op.mem_ok_trans(x, st, s3, S, L3, L2, bd, hm3, ST.st.memok_with_regs(x, s3, st2, cal_regs, regs_out, L2, bd, hm))
      (L2, (u, (K.bool.and_i(SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{Lg.St.reg(S, dst), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st, S, L2, bd), hh_out, hm_out), hor)))
    case 3n:
      (+L2, (+hb, hstk)) = hf
      +s_cal = ST.st.with_regs(s3, cal_regs)
      +S = ST.st.with_regs(st2, regs_out)
      +v1 = Lg.St.reg(st2, Cg.Cg.r.res(car))
      +edst2 : {v1 == Lg.St.reg(S, dst) : U32} = Equal.sym(U32, Lg.St.reg(S, dst), v1, edst)
      +hh = K.bool.and_l(SS.CgH(x, meta, fnregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hm = K.bool.and_r(SS.CgH(x, meta, fnregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hh_out = ST.st.cgh_with_regs(x, meta, fnregs, nregs, st2, regs_out, L2, rs_caller, sp, fs, [], hn_out, hh)
      +hm_out = SE.se.op.mem_ok_trans(x, st, s3, S, L3, L2, bd, hm3, ST.st.memok_with_regs(x, s3, st2, cal_regs, regs_out, L2, bd, hm))
      (L2, (K.bool.and_i(SS.CgH(x, meta, nregs, S, L2, rs_caller, sp, fs, []), SS.MemOk(x, st, S, L2, bd), hh_out, hm_out), hstk))
    case 4n:
      (+L2, hb0) = hf
      +s_cal = ST.st.with_regs(s3, cal_regs)
      +S = ST.st.with_regs(st2, regs_out)
      +v1 = Lg.St.reg(st2, Cg.Cg.r.res(car))
      +edst2 : {v1 == Lg.St.reg(S, dst) : U32} = Equal.sym(U32, Lg.St.reg(S, dst), v1, edst)
      +hb : {SS.CgH(x, meta, fnregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_cal, vargs), rs_caller), sp, fs, []) &&
        SS.MemOk(x, s_cal, st2, L2, bd) == True{} : Bool} = hb0
      +hh = K.bool.and_l(SS.CgH(x, meta, fnregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_cal, vargs), rs_caller), sp, fs, []),
        SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hm = K.bool.and_r(SS.CgH(x, meta, fnregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_cal, vargs), rs_caller), sp, fs, []),
        SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hh_out = ST.st.cgh_with_regs(x, meta, fnregs, nregs, st2, regs_out, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller), sp, fs, [], hn_out,
        %epr : {SS.CgH(x, meta, fnregs, st2, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}; hh)
      +hm_out = SE.se.op.mem_ok_trans(x, st, s3, S, L3, L2, bd, hm3, ST.st.memok_with_regs(x, s3, st2, cal_regs, regs_out, L2, bd, hm))
      (L2, K.bool.and_i(SS.CgH(x, meta, nregs, S, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller), sp, fs, []),
        SS.MemOk(x, st, S, L2, bd), hh_out, hm_out))
    case 5n+_:
      hf

# fn_call(7+cid, rs, [ta, dst]): the callee runs on the arg values
def dt.call(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +hk: List<&2, Word(8n)>, +car: Nat, +cqm: U32, +cid: U32, +fnregs: Nat, +fbody: Cr.Cir.Stmt,
  +ar: Nat, +dst: Nat, +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st: Cr.Cir.State, +s3: Cr.Cir.State, +L3: List<&2, U32>,
  +hget: {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) ==
    Some{Cr.Cir.Func{car, fnregs, fbody, [Mc.M.g(Cg.Cg.r.st(car)), Mc.M.g(Cg.Cg.r.res(car))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>},
  +hfnr: {Nat.is_le(Cg.Cg.r.first(car), fnregs) == True{} : Bool},
  fexec: @+st0:Cr.Cir.State -> @+L0:List<&2, U32> -> @+pa0:List<&2, El.Arg> ->
    @+rc0:List<&2, Hp.Rt> -> @+sp0:U32 -> @+fs0:List<&2, A.AF> -> @+bd0:SS.Bound ->
    {SS.ParamsOk(Hp.Cx.ds(x), car, cqm, pa0) == True{} : Bool} ->
    {SS.CgH(x, meta, fnregs, st0, L0, List.append(&2, Hp.Rt, SS.ParamRts(st0, pa0), rc0), sp0, fs0, []) == True{} : Bool} ->
    SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(hk, pa0), bd0) ->
    SS.FRoom(x, rc0, fs0, bd0) ->
    {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st0)) && Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool} ->
    SS.Exec(x, bd0, R.Funcs(extra), fbody, st0, st2 => SS.FuncPost(x, meta, fnregs, hk, car, st0, pa0, rc0, sp0, fs0, bd0, st2)),
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), car, cqm, vargs) == True{} : Bool},
  +hlen: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hdge: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdl: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hrg: {SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hcg3: {SS.CgH(x, meta, nregs, s3, L3, List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller), sp, fs, []) == True{} : Bool},
  +hsa3: {SS.SameFixed(st, s3) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)) == True{} : Bool},
  +hm3: {SS.MemOk(x, st, s3, L3, bd) == True{} : Bool},
  +hkc3: {SS.Kept(st, s3, rs_caller) == True{} : Bool},
  +hrtc: {SS.Rts(rs_caller, x, meta, st) == True{} : Bool},
  +hreg3: {Lg.St.regs(s3) == Lg.St.regs(st) : List<&2, U32>},
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(hk, vargs), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hvm3: {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(s3)) && Hp.ImgOK.cg(x, Lg.St.cells(s3)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.fn_call(U32.add(7, cid), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(ar), dst], True{}), s3,
    S => dt.CP(x, meta, nregs, hk, ar, dst, st, rs, vargs, rs_caller, sp, fs, bd, S)):
  +ta = Cg.Cg.r.ta(ar)
  +W : List<&2, Nat> = [dst, Cg.Cg.r.ta(ar)]
  +en3 : {Lg.St.nregs(s3) == Lg.St.nregs(st) : Nat} =
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(s3), Lg.St.regs(st), hreg3)
  +hn3 : {Nat.is_le(nregs, Lg.St.nregs(s3)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s3), Lg.St.nregs(st), en3) : {Nat.is_le(nregs, _) == True{} : Bool}
    hn
  +hlt_rs = SE.se.da.lt_of_range(rs, Cg.Cg.r.first(ar), nregs, Lg.St.nregs(s3), hrg, hn3)
  +vals = dt.vals(rs, s3)
  +heval = dt.eval_list(rs, s3, hlt_rs)
  +hpl = K.nat.is_eq_ok(List.length(&2, El.Arg, vargs), car,
    K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, vargs), car), SS.ArgsMatchMask(Hp.Cx.ds(x), vargs, cqm, 0n), hpar))
  +hrv = K.nat.is_eq_ok(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs), hlen)
  +evl : {List.length(&2, U32, vals) == car : Nat} =
    Equal.trans(Nat, List.length(&2, U32, vals), List.length(&2, Nat, rs), car, dt.vals_len(rs, s3),
      Equal.trans(Nat, List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs), car, hrv, hpl))
  +hlen_v : {Nat.is_eq(List.length(&2, U32, vals), car) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, U32, vals), car, evl) : {Nat.is_eq(_, car) == True{} : Bool}
    K.nat.is_eq_refl(car)
  +hfnr_ar : {Nat.is_le(car, fnregs) == True{} : Bool} =
    ST.st.nat_le_trans(car, Cg.Cg.r.first(car), fnregs, ST.st.nat_le_add_l(7n, car), hfnr)
  +z = List.replicate(U32, Nat.sub(fnregs, car), 0)
  +cal_regs = List.append(&2, U32, vals, z)
  +s_cal = ST.st.with_regs(s3, cal_regs)
  +hcal_len : {Nat.is_le(fnregs, List.length(&2, U32, cal_regs)) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, U32, cal_regs), fnregs, ST.st.cal_regs_len(vals, car, fnregs, hlen_v, hfnr_ar)) :
      {Nat.is_le(fnregs, _) == True{} : Bool}
    ST.st.nat_le_refl(fnregs)
  +ears : {SS.ArgsRts(s3, rs, vargs) == SS.ArgsRts(st, rs, vargs) : List<&2, Hp.Rt>} = dt.args_rts_regs(rs, vargs, st, s3, hreg3)
  +epr : {SS.ParamRts(s_cal, vargs) == SS.ArgsRts(st, rs, vargs) : List<&2, Hp.Rt>} =
    Equal.trans(List<&2, Hp.Rt>, SS.ParamRts(s_cal, vargs), SS.ArgsRts(s3, rs, vargs), SS.ArgsRts(st, rs, vargs),
      dt.prts_cal(rs, vargs, s3, z, hlen), ears)
  +hh_cal : {SS.CgH(x, meta, fnregs, s_cal, L3, List.append(&2, Hp.Rt, SS.ParamRts(s_cal, vargs), rs_caller), sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SS.ParamRts(s_cal, vargs), SS.ArgsRts(st, rs, vargs), epr) :
      {SS.CgH(x, meta, fnregs, s_cal, L3, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
    ST.st.cgh_with_regs(x, meta, nregs, fnregs, s3, cal_regs, L3,
      List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller), sp, fs, [], hcal_len, hcg3)
  +h7s3 : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s3)) == True{} : Bool} =
    SE.se.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(s3), h7, hn3)
  +hta_lt3 : {Nat.is_lt(ta, Lg.St.nregs(s3)) == True{} : Bool} =
    SE.se.nat_lt_via(4n+ar, 7n+ar, Lg.St.nregs(s3), SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar)), h7s3)
  +hdl3 : {Nat.is_lt(dst, Lg.St.nregs(s3)) == True{} : Bool} = SE.se.nat_lt_via(dst, nregs, Lg.St.nregs(s3), hdl, hn3)
  +hta_dst : {Nat.is_lt(ta, dst) == True{} : Bool} =
    SE.se.nat_lt_via(4n+ar, 7n+ar, dst, SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar)), hdge)
  +hne_td : {Nat.is_eq(ta, dst) == False{} : Bool} = SE.se.nat_ne_of_lt(ta, dst, hta_dst)
  +hsf3 = K.bool.and_l(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)), hsa3)
  +hag3 = K.bool.and_r(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)), hsa3)
  Q_cp : Cr.Cir.State -> Type = S => dt.CP(x, meta, nregs, hk, ar, dst, st, rs, vargs, rs_caller, sp, fs, bd, S)
  ST.st.exec.call(x, bd, s3, R.Funcs(extra), U32.add(7, cid), Cg.Cg.expr_list(rs), ta, dst, car, fnregs, fbody, vals,
    st2 => SS.FuncPost(x, meta, fnregs, hk, car, s_cal, vargs, rs_caller, sp, fs, bd, st2), Q_cp,
    hget, heval, hlen_v, hfnr, hta_lt3, hdl3,
    fexec(s_cal, L3, vargs, rs_caller, sp, fs, bd, hpar, hh_cal, tb0, hfr, ST.st.vmf_with_regs(x, meta, s3, cal_regs, hvm3)),
    +st2 => fp2 =>
      ST.st.pair_elim({SS.SameFixed(s_cal, st2) && I.ImgOK.agree(x, Lg.St.cells(s_cal), Lg.St.cells(st2)) == True{} : Bool},
        SS.FuncPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(car))), x, meta, fnregs, hk, Lg.St.reg(st2, Cg.Cg.r.res(car)), s_cal, vargs, rs_caller, sp, fs, bd, st2),
        ST.st.With(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(car))), SS.OomOk(x, s_cal, bd),
          Q_cp(ST.st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(s3), dst, Lg.St.reg(st2, Cg.Cg.r.res(car))), ta, Lg.St.reg(st2, Cg.Cg.r.st(car)))))), fp2,
      hfa2 => hfpo0 =>
      ST.st.with_of(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(car))), SS.OomOk(x, s_cal, bd),
        Q_cp(ST.st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(s3), dst, Lg.St.reg(st2, Cg.Cg.r.res(car))), ta, Lg.St.reg(st2, Cg.Cg.r.st(car))))),
        SS.FuncPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(car))), x, meta, fnregs, hk, Lg.St.reg(st2, Cg.Cg.r.res(car)), s_cal, vargs, rs_caller, sp, fs, bd, st2), hfpo0,
      hfpo => hz =>
        +ez0 : {U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(car))) == 0n : Nat} =
          %Equal.sym(U32, Lg.St.reg(st2, Cg.Cg.r.st(car)), 0, K.u32.is_zero_t(Lg.St.reg(st2, Cg.Cg.r.st(car)), hz)) :
            {U32.to_nat(_) == 0n : Nat}
          {==}
        %ez0 : SS.FuncPost.of(_, x, meta, fnregs, hk, Lg.St.reg(st2, Cg.Cg.r.res(car)), s_cal, vargs, rs_caller, sp, fs, bd, st2)
        hfpo,
      hfpo => hnz =>
        +v0 = Lg.St.reg(st2, Cg.Cg.r.st(car))
        +v1 = Lg.St.reg(st2, Cg.Cg.r.res(car))
        +r1 = List.set(&2, U32, Lg.St.regs(s3), dst, v1)
        +r2 = List.set(&2, U32, r1, ta, v0)
        +er1_len : {List.length(&2, U32, r1) == Lg.St.nregs(s3) : Nat} = ST.st.regs_set_len(Lg.St.regs(s3), dst, v1)
        +er2_len : {List.length(&2, U32, r2) == Lg.St.nregs(s3) : Nat} =
          Equal.trans(Nat, List.length(&2, U32, r2), List.length(&2, U32, r1), Lg.St.nregs(s3),
            ST.st.regs_set_len(r1, ta, v0), er1_len)
        +hn_out : {Nat.is_le(nregs, List.length(&2, U32, r2)) == True{} : Bool} =
          %Equal.sym(Nat, List.length(&2, U32, r2), Lg.St.nregs(s3), er2_len) : {Nat.is_le(nregs, _) == True{} : Bool}
          hn3
        +hta_r1 : {Nat.is_lt(ta, List.length(&2, U32, r1)) == True{} : Bool} =
          %Equal.sym(Nat, List.length(&2, U32, r1), Lg.St.nregs(s3), er1_len) : {Nat.is_lt(ta, _) == True{} : Bool}
          hta_lt3
        +st_out = ST.st.with_regs(st2, r2)
        +ereg_ta : {Lg.St.reg(st_out, ta) == v0 : U32} =
          Equal.trans(U32, Lg.St.reg(st_out, ta), Maybe.default(&2, U32, List.get(&2, U32, r2, ta), 0), v0,
            ST.st.reg_with_regs(st2, r2, ta),
            Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0),
              List.get(&2, U32, r2, ta), Some{v0}, ST.st.regs_set_hit(r1, ta, v0, hta_r1)))
        +em_dst : {List.get(&2, U32, r2, dst) == Some{v1} : Maybe<&2, U32>} =
          Equal.trans(Maybe<&2, U32>, List.get(&2, U32, r2, dst), List.get(&2, U32, r1, dst), Some{v1},
            ST.st.regs_set_miss(r1, ta, dst, v0, hne_td), ST.st.regs_set_hit(Lg.St.regs(s3), dst, v1, hdl3))
        +edst : {Lg.St.reg(st_out, dst) == v1 : U32} =
          Equal.trans(U32, Lg.St.reg(st_out, dst), Maybe.default(&2, U32, List.get(&2, U32, r2, dst), 0), v1,
            ST.st.reg_with_regs(st2, r2, dst),
            Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), List.get(&2, U32, r2, dst), Some{v1}, em_dst))
        +hfa_out = ST.st.same_fixed_with_regs(x, s3, st2, cal_regs, r2, hfa2)
        +hsf_o = K.bool.and_l(SS.SameFixed(s3, st_out), I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(st_out)), hfa_out)
        +hag_o = K.bool.and_r(SS.SameFixed(s3, st_out), I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(st_out)), hfa_out)
        +hsa_out = K.bool.and_i(SS.SameFixed(st, st_out), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st_out)),
          SE.se.same_fixed.trans(st, s3, st_out, hsf3, hsf_o),
          SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s3), Lg.St.cells(st_out), hag3, hag_o))
        +k1 : {Lg.Regs.kept(Lg.St.regs(s3), r1, [dst], 0n) == True{} : Bool} = LgP.lg.regs.kept_set(Lg.St.regs(s3), dst, v1, 0n)
        +k2 : {Lg.Regs.kept(r1, r2, [ta], 0n) == True{} : Bool} = LgP.lg.regs.kept_set(r1, ta, v0, 0n)
        +k1w = LgP.lg.regs.kept_app_l(Lg.St.regs(s3), r1, [dst], [ta], 0n, k1)
        +k2w = LgP.lg.regs.kept_app_r(r1, r2, [dst], [ta], 0n, k2)
        +k12 : {Lg.Regs.kept(Lg.St.regs(s3), r2, W, 0n) == True{} : Bool} =
          LgP.lg.regs.kept_trans(Lg.St.regs(s3), r1, r2, W, 0n, k1w, k2w)
        +kst : {Lg.Regs.kept(Lg.St.regs(st), r2, W, 0n) == True{} : Bool} =
          %hreg3 : {Lg.Regs.kept(_, r2, W, 0n) == True{} : Bool}
          k12
        +kout : {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st_out), W, 0n) == True{} : Bool} =
          %Equal.sym(List<&2, U32>, Lg.St.regs(st_out), r2, dt.regs_with(st2, r2)) :
            {Lg.Regs.kept(Lg.St.regs(st), _, W, 0n) == True{} : Bool}
          kst
        (hsa_out, (kout,
          %Equal.sym(U32, Lg.St.reg(st_out, ta), v0, ereg_ta) :
            dt.CP.of(U32.to_nat(_), x, meta, nregs, hk, dst, st, rs, vargs, rs_caller, sp, fs, bd, st_out)
          dt.fpost(U32.to_nat(v0), x, meta, fnregs, nregs, hk, car, dst, st, s3, cal_regs, rs, vargs, rs_caller,
            sp, fs, bd, st2, r2, L3, hn_out, epr, hm3, hkc3, hrtc, hnz, {==}, edst, hfpo))))))

# The status arms
# ---------------

# res := dst, st := code, cont := 0
def dt.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ar: Nat, +dst: Nat,
  +code: U32, +st: Cr.Cir.State, +u: Bk.Term, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +sb: Cr.Cir.State, +Lb: List<&2, U32>,
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(sb)) == True{} : Bool},
  +hdl: {Nat.is_lt(dst, Lg.St.nregs(sb)) == True{} : Bool},
  +hc: {SS.CgH(x, meta, nregs, sb, Lb, Con{Hp.Rt{Lg.St.reg(sb, dst), 0n, u}, rs_caller}, sp, fs, []) == True{} : Bool},
  +hsa: {SS.SameFixed(st, sb) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(sb)) == True{} : Bool},
  +hm: {SS.MemOk(x, st, sb, Lb, bd) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  k: @+s5:Cr.Cir.State ->
    @+e_st:{Lg.St.reg(s5, Cg.Cg.r.st(ar)) == code : U32} ->
    @+gz:{U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar))) == True{} : Bool} ->
    @+hc5:{SS.CgH(x, meta, nregs, s5, Lb, Con{Hp.Rt{Lg.St.reg(s5, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []) == True{} : Bool} ->
    @+hm5:{SS.MemOk(x, st, s5, Lb, bd) == True{} : Bool} ->
    @+hsa5:{SS.SameFixed(st, s5) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s5)) == True{} : Bool} ->
    (@+rk:List<&2, Hp.Rt> -> {SS.Kept(st, sb, rk) == True{} : Bool} -> {SS.Kept(st, s5, rk) == True{} : Bool}) ->
    Q(s5)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)),
    Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), sb, Q):
  +res = Cg.Cg.r.res(ar)
  +v = Lg.St.reg(sb, dst)
  +s3 = Lg.St.set(sb, res, v)
  +hres_lt = SE.se.nat_lt_via(res, Cg.Cg.r.first(ar), Lg.St.nregs(sb), SE.se.nat_lt_res(ar), h7)
  +hev : {Lg.Reg(sb, dst) == Some{v} : Maybe<&2, U32>} = ST.st.reg_some(sb, dst, hdl)
  +en3 : {Lg.St.nregs(s3) == Lg.St.nregs(sb) : Nat} = SE.se.rv.st_set_nregs(sb, res, v)
  +h7_3 : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s3)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s3), Lg.St.nregs(sb), en3) : {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
    h7
  +hst_lt3 = SE.se.nat_lt_via(ar, Cg.Cg.r.first(ar), Lg.St.nregs(s3), SE.se.nat_lt_add7(ar), h7_3)
  +hct_lt3 = SE.se.nat_lt_via(Cg.Cg.r.cont(ar), Cg.Cg.r.first(ar), Lg.St.nregs(s3), SE.se.nat_lt_cont(ar), h7_3)
  +hc3a = SE.se.tr.cgh_set(x, meta, nregs, sb, res, v, Lb, Con{Hp.Rt{v, 0n, u}, rs_caller}, sp, fs, [], hc)
  +eres : {Lg.St.reg(s3, res) == v : U32} = SE.se.tr.st_set_reg_hit(sb, res, v, hres_lt)
  +hc3 : {SS.CgH(x, meta, nregs, s3, Lb, Con{Hp.Rt{Lg.St.reg(s3, res), 0n, u}, rs_caller}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s3, res), v, eres) :
      {SS.CgH(x, meta, nregs, s3, Lb, Con{Hp.Rt{_, 0n, u}, rs_caller}, sp, fs, []) == True{} : Bool}; hc3a)
  +hsf0 = K.bool.and_l(SS.SameFixed(st, sb), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(sb)), hsa)
  +hag0 = K.bool.and_r(SS.SameFixed(st, sb), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(sb)), hsa)
  +hsa3 = K.bool.and_i(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)),
    SE.se.tr.same_fixed_set_r(st, sb, res, v, hsf0), SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), sb, res, v, hag0))
  +hm3 = SE.se.tr.memok_set_r(x, st, sb, res, v, Lb, bd, hm)
  +RS : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(s3, res), 0n, u}, rs_caller}
  +hlt12 : {Nat.is_lt(1n+ar, 2n+ar) == True{} : Bool} = SE.se.nat_lt_of_succ_le(1n+ar, 2n+ar, SE.se.nat_le_refl(2n+ar))
  +hlt01 : {Nat.is_lt(ar, 1n+ar) == True{} : Bool} = SE.se.nat_lt_of_succ_le(ar, 1n+ar, SE.se.nat_le_refl(1n+ar))
  setsEx = STB.stb.sets(x, meta, extra, nregs, ar, code, st, RS, sp, fs, bd, s3, Lb, hc3, hsa3, hm3, hst_lt3, hct_lt3, Q,
    +e_st => +e_ct => +hcg5 => +hm5 => +hsa5 =>
      +s4 = Lg.St.set(s3, Cg.Cg.r.st(ar), code)
      +s5 = Lg.St.set(s4, Cg.Cg.r.cont(ar), 0)
      +eR : {Lg.St.reg(s5, res) == Lg.St.reg(s3, res) : U32} =
        Equal.trans(U32, Lg.St.reg(s5, res), Lg.St.reg(s4, res), Lg.St.reg(s3, res),
          SE.se.tr.st_set_reg_miss(s4, Cg.Cg.r.cont(ar), res, 0, SE.se.nat_ne_gt(2n+ar, 1n+ar, hlt12)),
          SE.se.tr.st_set_reg_miss(s3, Cg.Cg.r.st(ar), res, code, SE.se.nat_ne_of_lt(ar, 1n+ar, hlt01)))
      +hcg5b : {SS.CgH(x, meta, nregs, s5, Lb, Con{Hp.Rt{Lg.St.reg(s5, res), 0n, u}, rs_caller}, sp, fs, []) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.reg(s5, res), Lg.St.reg(s3, res), eR) :
          {SS.CgH(x, meta, nregs, s5, Lb, Con{Hp.Rt{_, 0n, u}, rs_caller}, sp, fs, []) == True{} : Bool}; hcg5)
      +gz : {U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar))) == True{} : Bool} =
        %Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.cont(ar)), 0, e_ct) : {U32.is_zero(_) == True{} : Bool}
        {==}
      k(s5, e_st, gz, hcg5b, hm5, hsa5,
        rk => h => ST.st.kept_set_r(st, s4, Cg.Cg.r.cont(ar), 0, rk, ST.st.kept_set_r(st, s3, Cg.Cg.r.st(ar), code, rk,
          ST.st.kept_set_r(st, sb, res, v, rk, h)))))
  exRes = SE.se.exec.set(x, bd, R.Funcs(extra), res, Mc.M.g(dst), sb, v,
    s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s, Q),
    hev, hres_lt, setsEx)
  SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(res, Mc.M.g(dst)),
    Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), sb, Q, exRes)

# status 1: the callee's value
def dt.arm1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +loop_in: Bool, +dst: Nat, +hk: List<&2, Word(8n)>,
  +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +st: Cr.Cir.State, +S: Cr.Cir.State,
  +h7S: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(S)) == True{} : Bool},
  +hdlS: {Nat.is_lt(dst, Lg.St.nregs(S)) == True{} : Bool},
  +hsa: {SS.SameFixed(st, S) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(S)) == True{} : Bool},
  hst: dt.Hst(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  hcp: dt.CP.of(1n, x, meta, nregs, hk, dst, st, rs, vargs, rs_caller, sp, fs, bd, S)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), S,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
      s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))):
  (+L2, (+v, (+hbk, h1))) = hcp
  Qp : Cr.Cir.State -> Type = s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2)
  Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1, Qp)
  +A1 = SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{Lg.St.reg(S, dst), 0n, v}, rs_caller}, sp, fs, [])
  +A2 = El.Eval.vals(Hp.Cx.ds(x), v, False{})
  +A3 = SS.MemOk(x, st, S, L2, bd)
  +hb = K.bool.and_l(A1 && A2 && A3, SS.Kept(st, S, rs_caller), hbk)
  +hkS = K.bool.and_r(A1 && A2 && A3, SS.Kept(st, S, rs_caller), hbk)
  +p1 = K.bool.and_l(A1 && A2, A3, hb)
  +hm = K.bool.and_r(A1 && A2, A3, hb)
  +hh = K.bool.and_l(A1, A2, p1)
  +hv = K.bool.and_r(A1, A2, p1)
  steps = dt.post1(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), v, bd, hst, tb, h1, hv)
  dt.fin(x, meta, extra, nregs, ar, dst, 1, st, v, rs_caller, sp, fs, bd, S, L2, h7S, hdlS, hh, hsa, hm, Q1,
    +s5 => +e_st => +gz => +hc5 => +hm5 => +hsa5 => hkf =>
      +bA = U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar)))
      +bB = SS.CgH(x, meta, nregs, s5, L2, Con{Hp.Rt{Lg.St.reg(s5, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, [])
      +bo = K.bool.and_i(bA && bB && A2 && SS.MemOk(x, st, s5, L2, bd), SS.Kept(st, s5, rs_caller),
        K.bool.and_i(bA && bB && A2, SS.MemOk(x, st, s5, L2, bd),
          K.bool.and_i(bA && bB, A2, K.bool.and_i(bA, bB, gz, hc5), hv), hm5), hkf(rs_caller, hkS))
      post1 : SS.TailPost.of(1n, x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s5) = (L2, (v, (bo, steps)))
      post : Qp(s5) = (hsa5,
        (%Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.st(ar)), 1, e_st) : SS.TailPost.of(U32.to_nat(_), x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s5);
          post1))
      SE.se.exec.nop(x, bd, R.Funcs(extra), s5, Qp, post))

# status 2: the callee's term
def dt.arm2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +loop_in: Bool, +dst: Nat, +hk: List<&2, Word(8n)>,
  +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +st: Cr.Cir.State, +S: Cr.Cir.State,
  +h7S: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(S)) == True{} : Bool},
  +hdlS: {Nat.is_lt(dst, Lg.St.nregs(S)) == True{} : Bool},
  +hsa: {SS.SameFixed(st, S) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(S)) == True{} : Bool},
  hst: dt.Hst(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  hcp: dt.CP.of(2n, x, meta, nregs, hk, dst, st, rs, vargs, rs_caller, sp, fs, bd, S)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), S,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
      s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))):
  (+L2, (+u, (+hb, h2))) = hcp
  Qp : Cr.Cir.State -> Type = s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2)
  Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1, Qp)
  +A1 = SS.CgH(x, meta, nregs, S, L2, Con{Hp.Rt{Lg.St.reg(S, dst), 0n, u}, rs_caller}, sp, fs, [])
  +A3 = SS.MemOk(x, st, S, L2, bd)
  +hh = K.bool.and_l(A1, A3, hb)
  +hm = K.bool.and_r(A1, A3, hb)
  steps = dt.post2(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), u, bd, hst, tb, h2)
  dt.fin(x, meta, extra, nregs, ar, dst, 2, st, u, rs_caller, sp, fs, bd, S, L2, h7S, hdlS, hh, hsa, hm, Q1,
    +s5 => +e_st => +gz => +hc5 => +hm5 => +hsa5 => _ =>
      +bA = U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar)))
      +bB = SS.CgH(x, meta, nregs, s5, L2, Con{Hp.Rt{Lg.St.reg(s5, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, [])
      +bo = K.bool.and_i(bA && bB, SS.MemOk(x, st, s5, L2, bd), K.bool.and_i(bA, bB, gz, hc5), hm5)
      post2 : SS.TailPost.of(2n, x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s5) = (L2, (u, (bo, Inl{steps})))
      post : Qp(s5) = (hsa5,
        (%Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.st(ar)), 2, e_st) : SS.TailPost.of(U32.to_nat(_), x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s5);
          post2))
      SE.se.exec.nop(x, bd, R.Funcs(extra), s5, Qp, post))

# status 3: stuck
def dt.arm3(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +loop_in: Bool, +dst: Nat, +hk: List<&2, Word(8n)>,
  +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +st: Cr.Cir.State, +S: Cr.Cir.State,
  +h7S: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(S)) == True{} : Bool},
  +hdlS: {Nat.is_lt(dst, Lg.St.nregs(S)) == True{} : Bool},
  +hsa: {SS.SameFixed(st, S) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(S)) == True{} : Bool},
  hst: dt.Hst(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  hcp: dt.CP.of(3n, x, meta, nregs, hk, dst, st, rs, vargs, rs_caller, sp, fs, bd, S)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), S,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
      s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))):
  (+L2, (+hb, hstk)) = hcp
  Qp : Cr.Cir.State -> Type = s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2)
  Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1, Qp)
  +A1 = SS.CgH(x, meta, nregs, S, L2, rs_caller, sp, fs, [])
  +A3 = SS.MemOk(x, st, S, L2, bd)
  +hh = K.bool.and_l(A1, A3, hb)
  +hm = K.bool.and_r(A1, A3, hb)
  +hst_lt = SE.se.nat_lt_via(ar, Cg.Cg.r.first(ar), Lg.St.nregs(S), SE.se.nat_lt_add7(ar), h7S)
  +hct_lt = SE.se.nat_lt_via(Cg.Cg.r.cont(ar), Cg.Cg.r.first(ar), Lg.St.nregs(S), SE.se.nat_lt_cont(ar), h7S)
  stk = dt.post3(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd, hst, hstk)
  STB.stb.sets(x, meta, extra, nregs, ar, 3, st, rs_caller, sp, fs, bd, S, L2, hh, hsa, hm, hst_lt, hct_lt, Q1,
    +e_st => +e_ct => +hcg5 => +hm5 => +hsa5 =>
      +s5 = Lg.St.set(Lg.St.set(S, Cg.Cg.r.st(ar), 3), Cg.Cg.r.cont(ar), 0)
      +gz : {U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar))) == True{} : Bool} =
        %Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.cont(ar)), 0, e_ct) : {U32.is_zero(_) == True{} : Bool}
        {==}
      +bA = U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar)))
      +bB = SS.CgH(x, meta, nregs, s5, L2, rs_caller, sp, fs, [])
      +bo = K.bool.and_i(bA && bB, SS.MemOk(x, st, s5, L2, bd), K.bool.and_i(bA, bB, gz, hcg5), hm5)
      post3 : SS.TailPost.of(3n, x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s5) = (L2, (bo, stk))
      post : Qp(s5) = (hsa5,
        (%Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.st(ar)), 3, e_st) : SS.TailPost.of(U32.to_nat(_), x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s5);
          post3))
      SE.se.exec.nop(x, bd, R.Funcs(extra), s5, Qp, post))

def dt.regs_set(S: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Lg.St.regs(Lg.St.set(S, r, v)) == List.set(&2, U32, Lg.St.regs(S), r, v) : List<&2, U32>}:
  match S:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# status 4: the callee bailed; rebuild CallTerm(hk, vargs) from the Ref cell rat
def dt.arm4(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +loop_in: Bool, +dst: Nat, +hk: List<&2, Word(8n)>,
  +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +st: Cr.Cir.State, +S: Cr.Cir.State,
  +h7S: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(S)) == True{} : Bool},
  +hdlS: {Nat.is_lt(dst, Lg.St.nregs(S)) == True{} : Bool},
  +hsa: {SS.SameFixed(st, S) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(S)) == True{} : Bool},
  hst: dt.Hst(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +rat: U32, +rc: Mc.Img.Trie, +args: List<&2, Cg.Cg.Arg>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hdl: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hrg: {SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hnd: {K.Has(rs, dst) == False{} : Bool},
  +hva: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hlen: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) == True{} : Bool},
  +hkS: {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(S), [dst, Cg.Cg.r.ta(ar)], 0n) == True{} : Bool},
  hrc: SS.RefCellsOk(x, meta, Lg.St.cells(st), rc),
  +hrat: {U32.is_ne(rat, 0) && U32.is_eq(rat, Mc.Img.trie.find(rc, hk)) == True{} : Bool},
  tbc: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(hk, vargs), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  hcp: dt.CP.of(4n, x, meta, nregs, hk, dst, st, rs, vargs, rs_caller, sp, fs, bd, S)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([
      Mc.M.set(dst, Mc.M.c(rat)),
      Cg.Cg.build_apps_regs(args, rs, dst),
      Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
      Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
      Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), S,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
      s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))):
  (+L2, hb0) = hcp
  Qp : Cr.Cir.State -> Type = s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2)
  Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1, Qp)
  +ta = Cg.Cg.r.ta(ar)
  +W : List<&2, Nat> = [dst, Cg.Cg.r.ta(ar)]
  +tail = List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller)
  +hb : {SS.CgH(x, meta, nregs, S, L2, tail, sp, fs, []) && SS.MemOk(x, st, S, L2, bd) == True{} : Bool} = hb0
  +hcgS = K.bool.and_l(SS.CgH(x, meta, nregs, S, L2, tail, sp, fs, []), SS.MemOk(x, st, S, L2, bd), hb)
  +hmS = K.bool.and_r(SS.CgH(x, meta, nregs, S, L2, tail, sp, fs, []), SS.MemOk(x, st, S, L2, bd), hb)
  +hsf0 = K.bool.and_l(SS.SameFixed(st, S), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(S)), hsa)
  +hag0 = K.bool.and_r(SS.SameFixed(st, S), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(S)), hsa)
  +h307 = STB.stb.h307(x, meta, nregs, S, L2, tail, sp, fs, hcgS)
  hrc2 = Img.SI.ref_cells.frame(x, meta, Lg.St.cells(st), Lg.St.cells(S), rc, h307, hag0, hrc)
  +fk = Mc.Img.trie.find(rc, hk)
  +hnz0 = K.bool.and_l(U32.is_ne(rat, 0), U32.is_eq(rat, fk), hrat)
  +erat : {rat == fk : U32} = SE.se.u32_eq_ok(rat, fk, K.bool.and_r(U32.is_ne(rat, 0), U32.is_eq(rat, fk), hrat))
  +hnz : {U32.is_ne(fk, 0) == True{} : Bool} =
    %erat : {U32.is_ne(_, 0) == True{} : Bool}
    hnz0
  +hat0 = hrc2(hk, hnz)
  +hat : {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(S), rat, Bk.Term.Ref{hk}) == True{} : Bool} =
    %Equal.sym(U32, rat, fk, erat) :
      {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(S), _, Bk.Term.Ref{hk}) == True{} : Bool}
    hat0
  +himg = SIR.sir.img.root(x, meta, nregs, S, L2, tail, sp, fs, rat, Bk.Term.Ref{hk}, hcgS, hat, {==})
  +hcr = SE.se.cgh_static_root(x, meta, nregs, S, L2, tail, sp, fs, [], rat, 0n, Bk.Term.Ref{hk}, hcgS, himg)
  +s0 = Lg.St.set(S, dst, rat)
  +hc0a = SE.se.tr.cgh_set(x, meta, nregs, S, dst, rat, L2, Con{Hp.Rt{rat, 0n, Bk.Term.Ref{hk}}, tail}, sp, fs, [], hcr)
  +eta : {Lg.St.reg(s0, dst) == rat : U32} = SE.se.tr.st_set_reg_hit(S, dst, rat, hdlS)
  +hc0 : {SS.CgH(x, meta, nregs, s0, L2, Con{Hp.Rt{Lg.St.reg(s0, dst), 0n, Bk.Term.Ref{hk}}, tail}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s0, dst), rat, eta) :
      {SS.CgH(x, meta, nregs, s0, L2, Con{Hp.Rt{_, 0n, Bk.Term.Ref{hk}}, tail}, sp, fs, []) == True{} : Bool}; hc0a)
  +kS0a = LgP.lg.regs.kept_set(Lg.St.regs(S), dst, rat, 0n)
  +kS0 : {Lg.Regs.kept(Lg.St.regs(S), Lg.St.regs(s0), [dst], 0n) == True{} : Bool} =
    %Equal.sym(List<&2, U32>, Lg.St.regs(s0), List.set(&2, U32, Lg.St.regs(S), dst, rat), dt.regs_set(S, dst, rat)) :
      {Lg.Regs.kept(Lg.St.regs(S), _, [dst], 0n) == True{} : Bool}
    kS0a
  +k0w = LgP.lg.regs.kept_app_l(Lg.St.regs(S), Lg.St.regs(s0), [dst], [ta], 0n, kS0)
  +hk0 = LgP.lg.regs.kept_trans(Lg.St.regs(st), Lg.St.regs(S), Lg.St.regs(s0), W, 0n, hkS, k0w)
  +hsa0 = K.bool.and_i(SS.SameFixed(st, s0), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)),
    SE.se.tr.same_fixed_set_r(st, S, dst, rat, hsf0), SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), S, dst, rat, hag0))
  +hm0 = SE.se.tr.memok_set_r(x, st, S, dst, rat, L2, bd, hmS)
  hr0 = dt.room(x, meta, nregs, S, L2, hk, vargs, SS.ArgsRts(st, rs, vargs), rs_caller, sp, fs, bd, mp,
    SE.se.g.ic(x, meta, st, S, rm, hic, hsa), dt.args_rts_size(rs, vargs, st, hlen), hcgS, tbc, hfr)
  +build = Cg.Cg.build_apps_regs(args, rs, dst)
  +nxt = Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])
  exB = dt.bapps(args, vargs, rs, x, meta, extra, nregs, ar, dst, rs_caller, sp, fs, bd, st, Bk.Term.Ref{hk}, L2, s0,
    mp, rm, hic, hn, hdl, hrg, hnd, hva, hlen, hc0, hk0, hsa0, hm0, hr0, nxt, Q1,
    +s1 => +Lb => +hc1 => +hk1 => +hsa1 => +hm1 =>
      +en1 : {Lg.St.nregs(s1) == Lg.St.nregs(st) : Nat} = STB.stb.kept_len(Lg.St.regs(st), Lg.St.regs(s1), W, 0n, hk1)
      +hn1 : {Nat.is_le(nregs, Lg.St.nregs(s1)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), en1) : {Nat.is_le(nregs, _) == True{} : Bool}
        hn
      +h71 = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(s1), h7, hn1)
      +hdl1 = SE.se.nat_lt_via(dst, nregs, Lg.St.nregs(s1), hdl, hn1)
      +u = El.Term.spine(vargs, Bk.Term.Ref{hk})
      dt.fin(x, meta, extra, nregs, ar, dst, 2, st, u, rs_caller, sp, fs, bd, s1, Lb, h71, hdl1, hc1, hsa1, hm1, Q1,
        +s5 => +e_st => +gz => +hc5 => +hm5 => +hsa5 => _ =>
          +bA = U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar)))
          +bB = SS.CgH(x, meta, nregs, s5, Lb, Con{Hp.Rt{Lg.St.reg(s5, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, [])
          +bo = K.bool.and_i(bA && bB, SS.MemOk(x, st, s5, Lb, bd), K.bool.and_i(bA, bB, gz, hc5), hm5)
          post2 : SS.TailPost.of(2n, x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s5) = (Lb, (u, (bo, Inl{hst})))
          post : Qp(s5) = (hsa5,
            (%Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.st(ar)), 2, e_st) : SS.TailPost.of(U32.to_nat(_), x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s5);
              post2))
          SE.se.exec.nop(x, bd, R.Funcs(extra), s5, Qp, post)))
  exB2 = SE.se.exec.seq(x, bd, R.Funcs(extra), build, nxt, s0, Q1, exB)
  exS = SE.se.exec.set(x, bd, R.Funcs(extra), dst, Mc.M.c(rat), S, rat,
    s => SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{build, nxt}, s, Q1), {==}, hdlS, exB2)
  SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(rat)), Cr.Cir.Stmt.seq{build, nxt}, S, Q1, exS)

def dt.eval_ta(+S: Cr.Cir.State, +r: Nat, +v: U32,
  +hlt: {Nat.is_lt(r, Lg.St.nregs(S)) == True{} : Bool},
  +e: {Lg.St.reg(S, r) == v : U32}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.sub(Mc.M.g(r), Mc.M.c(1)), S) == Some{U32.sub(v, 1)} : Maybe<&2, U32>}:
  +er : {Lg.Reg(S, r) == Some{v} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Lg.Reg(S, r), Some{Lg.St.reg(S, r)}, Some{v},
      ST.st.reg_some(S, r, hlt), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(S, r), v, e))
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(S, r), Some{v}, er) :
    {Cr.Cir.eval.op(Cr.Cir.Op.sub{}, _, Some{1}) == Some{U32.sub(v, 1)} : Maybe<&2, U32>}
  {==}

# the switch on the callee's status
def dt.sw.go(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +loop_in: Bool, +dst: Nat, +hk: List<&2, Word(8n)>,
  +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +st: Cr.Cir.State, +S: Cr.Cir.State,
  +rat: U32, +rc: Mc.Img.Trie, +args: List<&2, Cg.Cg.Arg>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hdl: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hrg: {SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hnd: {K.Has(rs, dst) == False{} : Bool},
  +hva: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hlen: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) == True{} : Bool},
  hrc: SS.RefCellsOk(x, meta, Lg.St.cells(st), rc),
  +hrat: {U32.is_ne(rat, 0) && U32.is_eq(rat, Mc.Img.trie.find(rc, hk)) == True{} : Bool},
  hst: dt.Hst(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  tbc: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(hk, vargs), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +h7S: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(S)) == True{} : Bool},
  +hdlS: {Nat.is_lt(dst, Lg.St.nregs(S)) == True{} : Bool},
  +htaS: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(S)) == True{} : Bool},
  +hsa: {SS.SameFixed(st, S) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(S)) == True{} : Bool},
  +hkS: {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(S), [dst, Cg.Cg.r.ta(ar)], 0n) == True{} : Bool},
  +ecd: {U32.to_nat(Lg.St.reg(S, Cg.Cg.r.ta(ar))) == code_n : Nat},
  hcp: dt.CP.of(code_n, x, meta, nregs, hk, dst, st, rs, vargs, rs_caller, sp, fs, bd, S)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([
        Mc.M.set(dst, Mc.M.c(rat)),
        Cg.Cg.build_apps_regs(args, rs, dst),
        Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
        Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])],
      Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))), S,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
      s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))):
  match code_n:
    case 0n:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([
        Mc.M.set(dst, Mc.M.c(rat)),
        Cg.Cg.build_apps_regs(args, rs, dst),
        Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
        Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])],
      Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))), S,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
      s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))), hcp)
    case 1n:
      Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
        s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))
      +e1 : {Lg.St.reg(S, Cg.Cg.r.ta(ar)) == 1 : U32} = IP.img.u32.to_nat_inj(Lg.St.reg(S, Cg.Cg.r.ta(ar)), 1, ecd)
      SE.se.exec.switch(x, bd, R.Funcs(extra), Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([
        Mc.M.set(dst, Mc.M.c(rat)),
        Cg.Cg.build_apps_regs(args, rs, dst),
        Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
        Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])], Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)),
        S, U32.sub(1, 1), Q1, dt.eval_ta(S, Cg.Cg.r.ta(ar), 1, htaS, e1),
        dt.arm1(x, meta, extra, nregs, sk, ar, qm, loop_in, dst, hk, rs, vargs, p_args, rs_caller, sp, fs, target, bd, st, S, h7S, hdlS, hsa, hst, tb, hcp))
    case 2n:
      Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
        s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))
      +e1 : {Lg.St.reg(S, Cg.Cg.r.ta(ar)) == 2 : U32} = IP.img.u32.to_nat_inj(Lg.St.reg(S, Cg.Cg.r.ta(ar)), 2, ecd)
      SE.se.exec.switch(x, bd, R.Funcs(extra), Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([
        Mc.M.set(dst, Mc.M.c(rat)),
        Cg.Cg.build_apps_regs(args, rs, dst),
        Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
        Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])], Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)),
        S, U32.sub(2, 1), Q1, dt.eval_ta(S, Cg.Cg.r.ta(ar), 2, htaS, e1),
        dt.arm2(x, meta, extra, nregs, sk, ar, qm, loop_in, dst, hk, rs, vargs, p_args, rs_caller, sp, fs, target, bd, st, S, h7S, hdlS, hsa, hst, tb, hcp))
    case 3n:
      Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
        s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))
      +e1 : {Lg.St.reg(S, Cg.Cg.r.ta(ar)) == 3 : U32} = IP.img.u32.to_nat_inj(Lg.St.reg(S, Cg.Cg.r.ta(ar)), 3, ecd)
      SE.se.exec.switch(x, bd, R.Funcs(extra), Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([
        Mc.M.set(dst, Mc.M.c(rat)),
        Cg.Cg.build_apps_regs(args, rs, dst),
        Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
        Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])], Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)),
        S, U32.sub(3, 1), Q1, dt.eval_ta(S, Cg.Cg.r.ta(ar), 3, htaS, e1),
        dt.arm3(x, meta, extra, nregs, sk, ar, qm, loop_in, dst, hk, rs, vargs, p_args, rs_caller, sp, fs, target, bd, st, S, h7S, hdlS, hsa, hst, tb, hcp))
    case 4n:
      Q1 : Cr.Cir.State -> Type = s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
        s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))
      +e1 : {Lg.St.reg(S, Cg.Cg.r.ta(ar)) == 4 : U32} = IP.img.u32.to_nat_inj(Lg.St.reg(S, Cg.Cg.r.ta(ar)), 4, ecd)
      SE.se.exec.switch(x, bd, R.Funcs(extra), Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([
        Mc.M.set(dst, Mc.M.c(rat)),
        Cg.Cg.build_apps_regs(args, rs, dst),
        Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
        Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])], Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)),
        S, U32.sub(4, 1), Q1, dt.eval_ta(S, Cg.Cg.r.ta(ar), 4, htaS, e1),
        dt.arm4(x, meta, extra, nregs, sk, ar, qm, loop_in, dst, hk, rs, vargs, p_args, rs_caller, sp, fs, target, bd, st, S, h7S, hdlS, hsa, hst, tb, rat, rc, args, mp, rm, hic, hn, h7, hdl, hrg, hnd, hva, hlen, hkS, hrc, hrat, tbc, hfr, hcp))
    case 5n+_:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([
        Mc.M.set(dst, Mc.M.c(rat)),
        Cg.Cg.build_apps_regs(args, rs, dst),
        Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
        Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])],
      Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))), S,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
      s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))), hcp)

def dt.sw(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +loop_in: Bool, +dst: Nat, +hk: List<&2, Word(8n)>,
  +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +st: Cr.Cir.State, +S: Cr.Cir.State,
  +rat: U32, +rc: Mc.Img.Trie, +args: List<&2, Cg.Cg.Arg>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hdl: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hrg: {SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hnd: {K.Has(rs, dst) == False{} : Bool},
  +hva: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hlen: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) == True{} : Bool},
  hrc: SS.RefCellsOk(x, meta, Lg.St.cells(st), rc),
  +hrat: {U32.is_ne(rat, 0) && U32.is_eq(rat, Mc.Img.trie.find(rc, hk)) == True{} : Bool},
  hst: dt.Hst(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  tbc: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(hk, vargs), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  cp: dt.CP(x, meta, nregs, hk, ar, dst, st, rs, vargs, rs_caller, sp, fs, bd, S)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
      Mc.M.do([
        Mc.M.set(dst, Mc.M.c(rat)),
        Cg.Cg.build_apps_regs(args, rs, dst),
        Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
        Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])],
      Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))), S,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s1,
      s2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s2))):
  (+hsa, (+hkS, hcp)) = cp
  +en : {Lg.St.nregs(S) == Lg.St.nregs(st) : Nat} =
    STB.stb.kept_len(Lg.St.regs(st), Lg.St.regs(S), [dst, Cg.Cg.r.ta(ar)], 0n, hkS)
  +hnS : {Nat.is_le(nregs, Lg.St.nregs(S)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(S), Lg.St.nregs(st), en) : {Nat.is_le(nregs, _) == True{} : Bool}
    hn
  +h7S = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(S), h7, hnS)
  +hdlS = SE.se.nat_lt_via(dst, nregs, Lg.St.nregs(S), hdl, hnS)
  +htaS : {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(S)) == True{} : Bool} =
    SE.se.nat_lt_via(4n+ar, 7n+ar, Lg.St.nregs(S), SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar)), h7S)
  dt.sw.go(U32.to_nat(Lg.St.reg(S, Cg.Cg.r.ta(ar))), x, meta, extra, nregs, sk, ar, qm, loop_in, dst, hk, rs, vargs, p_args,
    rs_caller, sp, fs, target, bd, st, S, rat, rc, args, mp, rm, hic, hn, h7, hdl, hrg, hnd, hva, hlen, hrc, hrat, hst, tb, tbc, hfr,
    h7S, hdlS, htaS, hsa, hkS, {==}, hcp)

# The whole call
# --------------

def dt.callee.go(fn: Cr.Cir.Func, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +hk: List<&2, Word(8n)>, +cid: U32, +car: Nat, +cqm: U32,
  +hget2: {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{fn} : Maybe<&2, Cr.Cir.Func>},
  hfok: SS.FuncOk(x, meta, extra, fn, hk, car, cqm),
  -G: Type,
  k: @+fnregs:Nat -> @+fbody:Cr.Cir.Stmt ->
    @+hget:{List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) ==
    Some{Cr.Cir.Func{car, fnregs, fbody, [Mc.M.g(Cg.Cg.r.st(car)), Mc.M.g(Cg.Cg.r.res(car))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>} ->
    @+hfnr:{Nat.is_le(Cg.Cg.r.first(car), fnregs) == True{} : Bool} ->
    (@+st0:Cr.Cir.State -> @+L0:List<&2, U32> -> @+pa0:List<&2, El.Arg> ->
    @+rc0:List<&2, Hp.Rt> -> @+sp0:U32 -> @+fs0:List<&2, A.AF> -> @+bd0:SS.Bound ->
    {SS.ParamsOk(Hp.Cx.ds(x), car, cqm, pa0) == True{} : Bool} ->
    {SS.CgH(x, meta, fnregs, st0, L0, List.append(&2, Hp.Rt, SS.ParamRts(st0, pa0), rc0), sp0, fs0, []) == True{} : Bool} ->
    SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(hk, pa0), bd0) ->
    SS.FRoom(x, rc0, fs0, bd0) ->
    {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st0)) && Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool} ->
    SS.Exec(x, bd0, R.Funcs(extra), fbody, st0, st2 => SS.FuncPost(x, meta, fnregs, hk, car, st0, pa0, rc0, sp0, fs0, bd0, st2))) -> G) -> G:
  match fn:
    case Cr.Cir.Func{+fp, +fnregs, +fbody, +fret, +foom}:
      (+fh1, (+efret, (+efoom, fexec))) = hfok
      +fh2 = K.bool.and_l(Nat.is_eq(fp, car) && Nat.is_le(Cg.Cg.r.first(car), fnregs) && Nat.is_eq(List.length(&2, Cr.Cir.Expr, fret), 2n),
        Bool.not(List.is_empty(&2, U32, foom)), fh1)
      +fh3 = K.bool.and_l(Nat.is_eq(fp, car) && Nat.is_le(Cg.Cg.r.first(car), fnregs), Nat.is_eq(List.length(&2, Cr.Cir.Expr, fret), 2n), fh2)
      +efp = K.nat.is_eq_ok(fp, car, K.bool.and_l(Nat.is_eq(fp, car), Nat.is_le(Cg.Cg.r.first(car), fnregs), fh3))
      +hfnr = K.bool.and_r(Nat.is_eq(fp, car), Nat.is_le(Cg.Cg.r.first(car), fnregs), fh3)
      +hget3 : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) ==
    Some{Cr.Cir.Func{car, fnregs, fbody, [Mc.M.g(Cg.Cg.r.st(car)), Mc.M.g(Cg.Cg.r.res(car))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>} =
        %efp : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) ==
          Some{Cr.Cir.Func{_, fnregs, fbody, [Mc.M.g(Cg.Cg.r.st(car)), Mc.M.g(Cg.Cg.r.res(car))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>}
        %efret : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) ==
          Some{Cr.Cir.Func{fp, fnregs, fbody, _, [0, 0]}} : Maybe<&2, Cr.Cir.Func>}
        %efoom : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) ==
          Some{Cr.Cir.Func{fp, fnregs, fbody, fret, _}} : Maybe<&2, Cr.Cir.Func>}
        hget2
      k(fnregs, fbody, hget3, hfnr, fexec)

def dt.callee.pk(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +hk: List<&2, Word(8n)>,
  +cid: U32, +info: U32, +ecid: {cid == Cg.Cg.info.id(info) : U32},
  p: &fn:Cr.Cir.Func ->
    {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, Cg.Cg.info.id(info)))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} &
    SS.FuncOk(x, meta, extra, fn, hk, Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)) &
    (&v:Bk.Term -> Pr.HasDef(Hp.Cx.ds(x), hk, v) &
      ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(Cg.Cg.info.arity(info), 4n) == True{} : Bool})),
  -G: Type,
  k: @+fnregs:Nat -> @+fbody:Cr.Cir.Stmt ->
    @+hget:{List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) ==
    Some{Cr.Cir.Func{Cg.Cg.info.arity(info), fnregs, fbody, [Mc.M.g(Cg.Cg.r.st(Cg.Cg.info.arity(info))), Mc.M.g(Cg.Cg.r.res(Cg.Cg.info.arity(info)))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>} ->
    @+hfnr:{Nat.is_le(Cg.Cg.r.first(Cg.Cg.info.arity(info)), fnregs) == True{} : Bool} ->
    (@+st0:Cr.Cir.State -> @+L0:List<&2, U32> -> @+pa0:List<&2, El.Arg> ->
    @+rc0:List<&2, Hp.Rt> -> @+sp0:U32 -> @+fs0:List<&2, A.AF> -> @+bd0:SS.Bound ->
    {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info), pa0) == True{} : Bool} ->
    {SS.CgH(x, meta, fnregs, st0, L0, List.append(&2, Hp.Rt, SS.ParamRts(st0, pa0), rc0), sp0, fs0, []) == True{} : Bool} ->
    SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(hk, pa0), bd0) ->
    SS.FRoom(x, rc0, fs0, bd0) ->
    {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st0)) && Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool} ->
    SS.Exec(x, bd0, R.Funcs(extra), fbody, st0, st2 => SS.FuncPost(x, meta, fnregs, hk, Cg.Cg.info.arity(info), st0, pa0, rc0, sp0, fs0, bd0, st2))) -> G) -> G:
  (+fn, q) = p
  (+hget0, q2) = q
  (hfok, _) = q2
  +hget2 : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} =
    %Equal.sym(U32, cid, Cg.Cg.info.id(info), ecid) :
      {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, _))) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
    hget0
  dt.callee.go(fn, x, meta, extra, hk, cid, Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info), hget2, hfok, G, k)

# the compiled callee of hk, from the cg trie
def dt.callee(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +hk: List<&2, Word(8n)>,
  +cid: U32, +cg: Mc.Img.Trie,
  hcgok: SS.CgTrieOk(x, meta, extra, cg),
  +hid: {U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, hk))) == True{} : Bool},
  -G: Type,
  k: @+fnregs:Nat -> @+fbody:Cr.Cir.Stmt ->
    @+hget:{List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) ==
    Some{Cr.Cir.Func{Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk)), fnregs, fbody, [Mc.M.g(Cg.Cg.r.st(Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk)))), Mc.M.g(Cg.Cg.r.res(Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>} ->
    @+hfnr:{Nat.is_le(Cg.Cg.r.first(Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))), fnregs) == True{} : Bool} ->
    (@+st0:Cr.Cir.State -> @+L0:List<&2, U32> -> @+pa0:List<&2, El.Arg> ->
    @+rc0:List<&2, Hp.Rt> -> @+sp0:U32 -> @+fs0:List<&2, A.AF> -> @+bd0:SS.Bound ->
    {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk)), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk)), pa0) == True{} : Bool} ->
    {SS.CgH(x, meta, fnregs, st0, L0, List.append(&2, Hp.Rt, SS.ParamRts(st0, pa0), rc0), sp0, fs0, []) == True{} : Bool} ->
    SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(hk, pa0), bd0) ->
    SS.FRoom(x, rc0, fs0, bd0) ->
    {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st0)) && Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool} ->
    SS.Exec(x, bd0, R.Funcs(extra), fbody, st0, st2 => SS.FuncPost(x, meta, fnregs, hk, Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk)), st0, pa0, rc0, sp0, fs0, bd0, st2))) -> G) -> G:
  +info = Mc.Img.trie.find(cg, hk)
  +hnz = K.bool.and_l(U32.is_ne(cid, 0), U32.is_eq(cid, Cg.Cg.info.id(info)), hid)
  +ecid : {cid == Cg.Cg.info.id(info) : U32} =
    SE.se.u32_eq_ok(cid, Cg.Cg.info.id(info), K.bool.and_r(U32.is_ne(cid, 0), U32.is_eq(cid, Cg.Cg.info.id(info)), hid))
  +hid2 : {U32.is_ne(Cg.Cg.info.id(info), 0) == True{} : Bool} =
    %ecid : {U32.is_ne(_, 0) == True{} : Bool}
    hnz
  dt.callee.pk(x, meta, extra, hk, cid, info, ecid, hcgok(hk, hid2), G, k)

# after the decs: the call, then the switch
def dt.after(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +loop_in: Bool, +dst: Nat, +hk: List<&2, Word(8n)>,
  +cid: U32, +car: Nat, +cqm: U32, +fnregs: Nat, +fbody: Cr.Cir.Stmt,
  +rat: U32, +rc: Mc.Img.Trie, +args: List<&2, Cg.Cg.Arg>,
  +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +st: Cr.Cir.State, +s3: Cr.Cir.State, +L3: List<&2, U32>,
  +hget: {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) ==
    Some{Cr.Cir.Func{car, fnregs, fbody, [Mc.M.g(Cg.Cg.r.st(car)), Mc.M.g(Cg.Cg.r.res(car))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>},
  +hfnr: {Nat.is_le(Cg.Cg.r.first(car), fnregs) == True{} : Bool},
  fexec: @+st0:Cr.Cir.State -> @+L0:List<&2, U32> -> @+pa0:List<&2, El.Arg> ->
    @+rc0:List<&2, Hp.Rt> -> @+sp0:U32 -> @+fs0:List<&2, A.AF> -> @+bd0:SS.Bound ->
    {SS.ParamsOk(Hp.Cx.ds(x), car, cqm, pa0) == True{} : Bool} ->
    {SS.CgH(x, meta, fnregs, st0, L0, List.append(&2, Hp.Rt, SS.ParamRts(st0, pa0), rc0), sp0, fs0, []) == True{} : Bool} ->
    SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(hk, pa0), bd0) ->
    SS.FRoom(x, rc0, fs0, bd0) ->
    {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st0)) && Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool} ->
    SS.Exec(x, bd0, R.Funcs(extra), fbody, st0, st2 => SS.FuncPost(x, meta, fnregs, hk, car, st0, pa0, rc0, sp0, fs0, bd0, st2)),
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), car, cqm, vargs) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hdge: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdl: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hrg: {SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hnd: {K.Has(rs, dst) == False{} : Bool},
  +hva: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hlen: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) == True{} : Bool},
  hrc: SS.RefCellsOk(x, meta, Lg.St.cells(st), rc),
  +hrat: {U32.is_ne(rat, 0) && U32.is_eq(rat, Mc.Img.trie.find(rc, hk)) == True{} : Bool},
  +hcg3: {SS.CgH(x, meta, nregs, s3, L3, List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller), sp, fs, []) == True{} : Bool},
  +hsa3: {SS.SameFixed(st, s3) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)) == True{} : Bool},
  +hm3: {SS.MemOk(x, st, s3, L3, bd) == True{} : Bool},
  +hkc3: {SS.Kept(st, s3, rs_caller) == True{} : Bool},
  +hrtc: {SS.Rts(rs_caller, x, meta, st) == True{} : Bool},
  +hreg3: {Lg.St.regs(s3) == Lg.St.regs(st) : List<&2, U32>},
  hst: dt.Hst(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.fn_call(U32.add(7, cid), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(ar), dst], True{}),
      Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.c(rat)),
          Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
          Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
          Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])],
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)))]), s3,
    st2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +ct = SS.CallTerm(hk, vargs)
  +CALL = Mc.M.fn_call(U32.add(7, cid), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(ar), dst], True{})
  +SW = Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.c(rat)),
          Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
          Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
          Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])],
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)))
  Qt : Cr.Cir.State -> Type = st2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)
  dt.hst_dup(ds, target, ct, bd, hst, SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([CALL, SW]), s3, Qt), hstA => hstB =>
    SE.se.termbound.with_dup(ds, target, bd, tb, SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([CALL, SW]), s3, Qt), tbA => tbB =>
      SE.se.termbound.with_dup(ds, ct, bd, dt.tb_call(ds, target, ct, bd, hstA, tbA),
        SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([CALL, SW]), s3, Qt), tbc1 => tbc2 =>
        dt.froom_dup(x, rs_caller, fs, bd, hfr, SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([CALL, SW]), s3, Qt), hfr1 => hfr2 =>
          exCall = dt.call(x, meta, extra, nregs, hk, car, cqm, cid, fnregs, fbody, ar, dst, rs, vargs, rs_caller, sp, fs, bd,
            st, s3, L3, hget, hfnr, fexec, hpar, hlen, hn, h7, hdge, hdl, hrg, hcg3, hsa3, hm3, hkc3, hrtc, hreg3, tbc1, hfr1,
            K.bool.and_i(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(s3)), Hp.ImgOK.cg(x, Lg.St.cells(s3)),
              K.bool.and_i(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, Lg.St.cells(s3)), mp, SE.se.g.rm(x, meta, st, s3, rm, hsa3)),
              SE.se.g.ic(x, meta, st, s3, rm, hic, hsa3)))
          exW = SE.se.exec.wk(x, bd, R.Funcs(extra), CALL, s3,
            S => dt.CP(x, meta, nregs, hk, ar, dst, st, rs, vargs, rs_caller, sp, fs, bd, S),
            S => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([SW]), S, Qt),
            +S => cp =>
              SE.se.exec.seq(x, bd, R.Funcs(extra), SW, Mc.M.do([]), S, Qt,
                dt.sw(x, meta, extra, nregs, sk, ar, qm, loop_in, dst, hk, rs, vargs, p_args, rs_caller, sp, fs, target, bd, st, S,
                  rat, rc, args, mp, rm, hic, hn, h7, hdl, hrg, hnd, hva, hlen, hrc, hrat, hstB, tbB, tbc2, hfr2, cp)),
            exCall)
          SE.se.exec.seq(x, bd, R.Funcs(extra), CALL, Mc.M.do([SW]), s3, Qt, exW)))))

# after the decs (s3): the callee, then dt.after
def dt.main.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +rc: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +dst: Nat, +hk: List<&2, Word(8n)>, +rat: U32, +cid: U32, +args: List<&2, Cg.Cg.Arg>,
  +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +target: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s3: Cr.Cir.State, +L3: List<&2, U32>,
  +hid: {U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, hk))) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk)), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk)), vargs) == True{} : Bool},
  +hrat: {U32.is_ne(rat, 0) && U32.is_eq(rat, Mc.Img.trie.find(rc, hk)) == True{} : Bool},
  hcgok: SS.CgTrieOk(x, meta, extra, cg),
  hrc: SS.RefCellsOk(x, meta, Lg.St.cells(st), rc),
  hst: dt.Hst(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hdge: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdl: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hrg: {SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hnd: {K.Has(rs, dst) == False{} : Bool},
  +hva: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hlen: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) == True{} : Bool},
  +hcg3: {SS.CgH(x, meta, nregs, s3, L3, List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller), sp, fs, []) == True{} : Bool},
  hacc3: SE.se.DecAcc(x, meta, st, s3, L3, bd),
  +hkc3: {SS.Kept(st, s3, rs_caller) == True{} : Bool},
  +hrtc: {SS.Rts(rs_caller, x, meta, st) == True{} : Bool},
  +hreg3: {Lg.St.regs(s3) == Lg.St.regs(st) : List<&2, U32>}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.fn_call(U32.add(7, cid), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(ar), dst], True{}),
      Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.c(rat)),
          Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
          Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
          Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])],
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)))]), s3,
    st2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  (+hsa3, +hm3) = hacc3
  dt.callee(x, meta, extra, hk, cid, cg, hcgok, hid,
    SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.fn_call(U32.add(7, cid), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(ar), dst], True{}),
      Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.c(rat)),
          Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
          Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
          Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])],
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)))]), s3,
      st2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)),
    +fnregs => +fbody => +hget => +hfnr => fexec =>
      dt.after(x, meta, extra, nregs, sk, ar, qm, loop_in, dst, hk, cid, Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk)), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk)), fnregs, fbody,
        rat, rc, args, rs, vargs, p_args, rs_caller, sp, fs, target, bd, st, s3, L3, hget, hfnr, fexec, hpar,
        mp, rm, hic, hn, h7, hdge, hdl, hrg, hnd, hva, hlen, hrc, hrat, hcg3, hsa3, hm3, hkc3, hrtc, hreg3, hst, tb, hfr))

# decs, then the call and the switch (the law, for the fields of ctx)
def dt.main(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +rc: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +dst: Nat, +hk: List<&2, Word(8n)>, +rat: U32, +cid: U32, +args: List<&2, Cg.Cg.Arg>,
  +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +target: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State,
  +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hinfo: {U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, hk))) &&
    SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk)), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk)), vargs) &&
    U32.is_ne(rat, 0) && U32.is_eq(rat, Mc.Img.trie.find(rc, hk)) == True{} : Bool},
  hcgok: SS.CgTrieOk(x, meta, extra, cg),
  hrc: SS.RefCellsOk(x, meta, Lg.St.cells(st), rc),
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs),
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))),
    sp, fs, []) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nregs) && SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hdst_rs: {K.Has(rs, dst) == False{} : Bool},
  +hval: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool},
  hdo: SE.DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: SE.DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([
      Cg.Cg.dec_list(SS.OwnItems.regs(os)),
      Cg.Cg.dec_params(ar),
      Mc.M.fn_call(U32.add(7, cid), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(ar), dst], True{}),
      Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.c(rat)),
          Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
          Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
          Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])],
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)))]),
    st, st2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  Qt : Cr.Cir.State -> Type = st2 => SS.TailPost(x, meta, nregs, sk, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)
  +ds = Hp.Cx.ds(x)
  +I0 = Mc.Img.trie.find(cg, hk)
  +ba = U32.is_ne(cid, 0)
  +bb = U32.is_eq(cid, Cg.Cg.info.id(I0))
  +bc = SS.ParamsOk(ds, Cg.Cg.info.arity(I0), Cg.Cg.info.qmask(I0), vargs)
  +bd2 = U32.is_ne(rat, 0)
  +be = U32.is_eq(rat, Mc.Img.trie.find(rc, hk))
  +habcd = K.bool.and_l(ba && bb && bc && bd2, be, hinfo)
  +he = K.bool.and_r(ba && bb && bc && bd2, be, hinfo)
  +habc = K.bool.and_l(ba && bb && bc, bd2, habcd)
  +hd = K.bool.and_r(ba && bb && bc, bd2, habcd)
  +hid = K.bool.and_l(ba && bb, bc, habc)
  +hpar = K.bool.and_r(ba && bb, bc, habc)
  +hrat = K.bool.and_i(bd2, be, hd, he)
  +r1 = Nat.is_le(Cg.Cg.r.first(ar), dst)
  +r2 = Nat.is_lt(dst, nregs)
  +r3 = SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs)
  +h12 = K.bool.and_l(r1 && r2, r3, hregs)
  +hrg = K.bool.and_r(r1 && r2, r3, hregs)
  +hdge = K.bool.and_l(r1, r2, h12)
  +hdl = K.bool.and_r(r1, r2, h12)
  +hlen = K.bool.and_l(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)), SS.ValArgsOk(ds, args, vargs), hval)
  +hva = K.bool.and_r(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)), SS.ValArgsOk(ds, args, vargs), hval)
  +h7 : {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool} =
    SE.se.nat_le_trans(Cg.Cg.r.first(ar), dst, nregs, hdge, SE.se.nat_le_of_lt(dst, nregs, hdl))
  +ARS : List<&2, Hp.Rt> = SS.ArgsRts(st, rs, vargs)
  +OWN : List<&2, Hp.Rt> = SS.OwnItems.rts(st, os)
  +PR : List<&2, Hp.Rt> = SS.ParamRts(st, p_args)
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, ARS, List.append(&2, Hp.Rt, OWN, List.append(&2, Hp.Rt, PR, rs_caller))), sp, fs, hh)
  +har_st = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st), h7, hn)
  +hin_os = SE.se.da.lt_of_range(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st),
    K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs), hos), hn)
  +hpl = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpar_len)
  +hst_lt0 : {Nat.is_lt(ar, Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(ar, Cg.Cg.r.first(ar), Lg.St.nregs(st), SE.se.nat_lt_add7(ar), har_st)
  +hlen_le : {Nat.is_le(List.length(&2, El.Arg, p_args), Lg.St.nregs(st)) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hpl) : {Nat.is_le(_, Lg.St.nregs(st)) == True{} : Bool}
    SE.se.nat_le_of_lt(ar, Lg.St.nregs(st), hst_lt0)
  hdp2 : SE.DecSSs(List.length(&2, El.Arg, p_args), extra) =
    SE.se.decss.cast(extra, ar, List.length(&2, El.Arg, p_args), Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hpl), hdp)
  +hsa = K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)),
    SE.se.same_fixed.refl(st), SE.se.op.img_agree_refl(x, Lg.St.cells(st)))
  hacc0 : SE.se.DecAcc(x, meta, st, st, L, bd) = (hsa, hmem)
  +hh0 = SE.se.da.rot(OWN, [], ARS, List.append(&2, Hp.Rt, PR, rs_caller), x, meta, nregs, st, L, sp, fs, hh)
  +hrtc : {SS.Rts(rs_caller, x, meta, st) == True{} : Bool} =
    SE.se.rts.app_r(PR, rs_caller, x, meta, st,
      SE.se.rts.app_r(OWN, List.append(&2, Hp.Rt, PR, rs_caller), x, meta, st,
        SE.se.rts.app_r(ARS, List.append(&2, Hp.Rt, OWN, List.append(&2, Hp.Rt, PR, rs_caller)), x, meta, st,
          SE.se.cgh.rts(x, meta, nregs, st, L,
            List.append(&2, Hp.Rt, ARS, List.append(&2, Hp.Rt, OWN, List.append(&2, Hp.Rt, PR, rs_caller))), sp, fs, [], hh))))
  +CALL = Mc.M.fn_call(U32.add(7, cid), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(ar), dst], True{})
  +SW = Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.c(rat)),
          Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
          Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(2)),
          Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])],
        Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)))
  +rest2 : Cr.Cir.Stmt = Mc.M.do([CALL, SW])
  +rest1 : Cr.Cir.Stmt = Mc.M.do([Cg.Cg.dec_params(ar), CALL, SW])
  ownEx = SE.se.dak.own(os, x, meta, extra, nregs, st, st, L,
    List.append(&2, Hp.Rt, ARS, List.append(&2, Hp.Rt, PR, rs_caller)), sp, fs, bd, hh0, hacc0,
    List.append(&2, Hp.Rt, ARS, PR), rs_caller,
    Equal.sym(List<&2, Hp.Rt>, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, ARS, PR), rs_caller),
      List.append(&2, Hp.Rt, ARS, List.append(&2, Hp.Rt, PR, rs_caller)), SE.se.list_app_assoc(Hp.Rt, ARS, PR, rs_caller)),
    SE.se.kept.refl(st, rs_caller), hrtc,
    mp, rm, hic, {==}, hin_os, hdo, rest1, Qt,
    +s => +L2 => +hcg => hacc2 => +hreg2 => +hk2 =>
      +hcgR = SE.se.da.rot(SS.ParamRts.go(st, p_args, 0n), [], ARS, rs_caller, x, meta, nregs, s, L2, sp, fs, hcg)
      paramsEx = SE.se.dak.params(List.length(&2, El.Arg, p_args), x, meta, extra, nregs, st, s, L2, p_args, {==},
        List.append(&2, Hp.Rt, ARS, rs_caller), sp, fs, bd, hcgR, hacc2, ARS, rs_caller, {==}, hk2, hrtc, mp, rm, hic, hreg2, hlen_le, hdp2, rest2, Qt,
        +s3 => +L3 => +hcg3 => hacc3 => +hreg3 => +hkc3 =>
          dt.main.k(x, meta, extra, nregs, sk, ar, qm, rc, cg, dst, hk, rat, cid, args, rs, vargs, target, loop_in, st,
            p_args, rs_caller, sp, fs, bd, s3, L3, hid, hpar, hrat, hcgok, hrc, hst, tb, hfr, mp, rm, hic, hn, h7, hdge, hdl,
            hrg, hdst_rs, hva, hlen, hcg3, hacc3, hkc3, hrtc, hreg3))
      castEx = SE.se.exec.decparams_cast(x, bd, extra, s, List.length(&2, El.Arg, p_args), ar, hpl,
        s1 => SS.Exec(x, bd, R.Funcs(extra), rest2, s1, Qt), paramsEx)
      SE.se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.dec_params(ar), rest2, s, Qt, castEx))
  SE.se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.dec_list(SS.OwnItems.regs(os)), rest1, st, Qt, ownEx)

# Law fill
# --------

def SE.se.op.ref_call_direct_tail(x, meta, extra, nregs, ctx, nr, dst, hk, rat, cid, cdp, cpure, chnt, args, rs, vargs,
  target, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd, hinfo, hctx, hh, hst, tb, hfr, hmem,
  hregs, hdst_rs, hval, hpar_len, hos, hdo, hdp, mp, rm, hic):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +f3, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (+sbody, (hdef, (hb1, (hsig, (hids, (hrefs, (hrc, (hconsts, (hprims, hcgok))))))))) = hctx
      dt.main(x, meta, extra, nregs, sk, ar, qm, rc, cg, dst, hk, rat, cid, args, rs, vargs, target, loop_in, st, L, os,
        p_args, rs_caller, sp, fs, bd, hinfo, hcgok, hrc, hh, hst, tb, hfr, hmem, hregs, hdst_rs, hval, hpar_len, hos,
        hdo, hdp, mp, rm, hic)
