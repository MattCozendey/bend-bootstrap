import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst_terms.bend as Tm
import ./subst_parts.bend as Pa
import ./subst_bits.bend as Bi
import ./subst_look.bend as Lk
import ./subst_peek.bend as Pe
import ./subst_join.bend as Jo
import ./kind_way.bend as KW
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/table.bend as Tb
import ./store_suc.bend as Sto
import ../../../Shared/proofs/u32.bend as U322
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/arith.bend as Ari
import ./top_nums.bend as Top
import ../../../Eval/impl.bend as Imp
import ../../../Theory/proofs/subst.bend as Sub
import ../../../Shared/proofs/bools.bend as Boo
import ./read_seek.bend as Rea
import ../../../Theory/proofs/free.bend as Fre
import ./store_is.bend as Sto2
import ./terms.bend as Ter

# The map
# =======

def Peek.old(+k: Nat, m: St.M, mm: U32, a: U32, b: U32, cc: U32) -> E.Peek:
  E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}

def go.Kept(p: Nat, +sub: E.Sub, m: St.M, a: U32, +d: Nat) -> E.Out:
  E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub)

def peek_sub(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +d: Nat, +fd: Pe.Fits(d), +pt: St.Is(c, w, t, X), -sub: E.Sub, -sb: Pa.Sb, su: Pe.Subs<c, w, sub, sb>, nd: Pa.Needs(X, d, Pa.Sb.in(sb))) -> Pe.Looked<c, w, m, sub, sb, d, X, E.Peek.sub(sub, St.st(m), t, U.U(d))>:
  match su:
    case Pe.Subs.env{+e, +es, eu, +eb, pe}:
      -t6 = E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n), Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n))), St.st(m), t, U.U(d))
      +t5 = S.Ref.loose(t)
      -t3 = S.Ref.is(t, S.K.VAR())
      -t2 = Bool.pick(Nat, U32.is_lt(S.Ref.at(t), U.U(d)), 0n, 1n)
      -t1 = Bool.pick(Nat, U32.is_zero(U.U(d)), 2n, 3n)
      %Equal.sym(E.Sub, sub, E.Sub.env{e}, eu) : Pe.Looked<c, w, m, _, sb, d, X, E.Peek.sub(_, St.st(m), t, U.U(d))>
      %Equal.sym(Pa.Sb, sb, Pa.Sb.env{es}, eb) : Pe.Looked<c, w, m, E.Sub.env{e}, _, d, X, E.Peek.env(E.Peek.env.way(t, U.U(d)), St.st(m), t, U.U(d))>
      By.bool.of(S.Ref.is_closed(t), z => Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, z, 0n, Bool.pick(Nat, t3, t2, t1)), St.st(m), t, U.U(d))>, +ez => Pe.stay(c, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, d, t, X, pt, (%Equal.sym(Nat, Mg.Term.loose(X), 0n, Sl.is_tight(c, w, t, X, pt, ez)) : K.Yes(Nat.is_le(_, d)); K.le.of_zero(d)), {==}), +ez => {\{Lk.Look.old: cl => _ => K.ff(Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, t6>, (%ez : K.Yes(_); cl)); \{Lk.Look.free: _ => cl => _ => _ => K.ff(Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, t6>, (%ez : K.Yes(_); cl)); \{Lk.Look.enu: _ => _ => cl => _ => K.ff(Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, t6>, (%ez : K.Yes(_); cl)); \{Lk.Look.flt: _ => _ => _ => _ => _ => _ => tX => _ => K.ff(Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, t6>, (%ez : K.Yes(_); Sto2.closed(St.Ctx.N(c), w, t, X, pt, tX))); \{Lk.Look.var: ek => _ => _ => _ => +eX => (%Equal.sym(Bool, t3, True{}, Bi.is_kind(t, 23n, 23, ek)) : Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, _, t2, t1)), St.st(m), t, U.U(d))>; %Equal.sym(Bool, U32.is_lt(S.Ref.at(t), U.U(d)), Nat.is_lt(U32.to_nat(S.Ref.at(t)), d), (%U322.back(S.Ref.at(t)) : {U32.is_lt(_, U.U(d)) == Nat.is_lt(U32.to_nat(S.Ref.at(t)), d) : Bool}; U322.lt.nat(U32.to_nat(S.Ref.at(t)), d, Dou.fits.u32(S.Ref.at(t)), fd))) : Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, True{}, Bool.pick(Nat, _, 0n, 1n), t1)), St.st(m), t, U.U(d))>; By.bool.of(Nat.is_lt(U32.to_nat(S.Ref.at(t)), d), b2 => Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, True{}, Bool.pick(Nat, b2, 0n, 1n), t1)), St.st(m), t, U.U(d))>, +el => Pe.stay(c, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, d, t, X, pt, (%Equal.sym(Nat, Mg.Term.loose(X), 1n+U32.to_nat(S.Ref.at(t)), Pe.var_loose(t, X, eX)) : K.Yes(Nat.is_le(_, d)); K.lt.le(U32.to_nat(S.Ref.at(t)), d, el)), {==}), +el => (+i = U32.to_nat(S.Ref.at(t)); +le = K.lt.not(i, d, el); %Equal.sym(Bk.Term, X, Bk.Term.Var{i}, eX) : Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, _, E.Peek{1n, 0, S.View{St.st(m), 0, U32.sub(S.Ref.at(t), U.U(d)), 0, 0}}>; Pe.env_val(c, w, m, t, e, es, d, Nat.sub(i, d), i, el, {==}, (%U322.back(S.Ref.at(t)) : {U32.sub(_, U.U(d)) == U.U(Nat.sub(U32.to_nat(S.Ref.at(t)), d)) : U32}; U.sub(U32.to_nat(S.Ref.at(t)), d, le)), Pe.env_get(c, w, e, es, Nat.sub(i, d), N.fits.part(d, 32n, Nat.sub(U32.to_nat(S.Ref.at(t)), d), (%Equal.sym(Nat, Nat.add(d, Nat.sub(U32.to_nat(S.Ref.at(t)), d)), U32.to_nat(S.Ref.at(t)), K.le.sub(d, U32.to_nat(S.Ref.at(t)), le)) : K.Yes(N.fits(32n, _)); Dou.fits.u32(S.Ref.at(t)))), Ari.lt.cut(d, Nat.sub(i, d), List.length(&2, Bk.Term, es), (%Equal.sym(Nat, Nat.add(d, Nat.sub(i, d)), i, K.le.sub(d, i, le)) : K.Yes(Nat.is_lt(_, Nat.add(d, List.length(&2, Bk.Term, es)))); K.le.lt(i, Nat.add(d, List.length(&2, Bk.Term, es)), (%Pe.var_loose(t, X, eX) : K.Yes(Nat.is_le(_, Nat.add(d, List.length(&2, Bk.Term, es)))); (%eb : Pa.Needs(X, d, Pa.Sb.in(_)); nd))))), pe))))); \{Lk.Look.row: +k => +mm => +a => +b => +cc => +ek => rk => +r => +nd2 => (+t4 = S.Mask.loose(mm); (+e2 = Equal.trans(Bool, t3, U32.is_eq(U.U(k), 23), False{}, Bi.is_kind(t, k, 23, ek), Pe.rowy_var(k, rk)); %Equal.sym(Bool, t3, False{}, e2) : Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, _, t2, t1)), St.st(m), t, U.U(d))>; By.bool(U32.is_zero(U.U(d)), z3 => Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, False{}, t2, Bool.pick(Nat, z3, 2n, 3n))), St.st(m), t, U.U(d))>, Pe.rowed(c, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, d, t, X, k, mm, a, b, cc, ek, r, nd2), {\{Pe.Loosed: +l2 => e12 => el2 => (%Equal.sym(S.St & U32, S.Loose.of(St.st(m), t), (St.st(m), l2), e12) : Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env.at(_, t, U.U(d))>; By.bool.of(U32.is_le(l2, U.U(d)), z2 => Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env.if(z2, St.st(m), t, U.U(d))>, +ez2 => Pe.stay(c, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, d, t, X, pt, (%el2 : K.Yes(Nat.is_le(_, d)); %Top.nat_u(d, fd) : K.Yes(Nat.is_le(U32.to_nat(l2), _)); Q.le.nat(l2, U.U(d), ez2)), {==}), ez2 => Pe.rowed(c, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, d, t, X, k, mm, a, b, cc, ek, r, nd2))); \{}} : @+l3: Pe.Loosed<m, t, X> -> Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, E.Peek.env.at(S.Loose.of(St.st(m), t), t, U.U(d))>}({\{Mg.Rowed: in => km => +lm => +cl2 => nf => By.bool.of(U32.is_lt(t5, 3), b1 => Pe.Loosed<m, t, X>, +e1 => Pe.Loosed{t5, (%Equal.sym(Bool, U32.is_lt(t5, 3), True{}, e1) : {S.Loose.go(Bool.pick(Nat, _, 0n, Bool.pick(Nat, t3, 1n, 2n)), St.st(m), t) == (St.st(m), t5) : S.St & U32}; {==}), (%Equal.sym(U32, t5, t4, Equal.trans(U32, t5, U32.min(t4, 3), t4, lm, {\{U32: +x2 => h3 => By.bool(U32.is_lt(U32{x2}, 3), b22 => @h2: K.Yes(U32.is_lt(Bool.pick(U32, b22, U32{x2}, 3), 3)) -> {Bool.pick(U32, b22, U32{x2}, 3) == U32{x2} : U32}, h2 => {==}, h2 => K.ff({3 == U32{x2} : U32}, h2))(h3); \{}} : @+x3: U32 -> @h3: K.Yes(U32.is_lt(U32.min(x3, 3), 3)) -> {U32.min(x3, 3) == x3 : U32}}(t4, (%lm : K.Yes(U32.is_lt(_, 3)); e1)))) : {U32.to_nat(_) == Mg.Term.loose(X) : Nat}; cl2)}, e1 => Pe.Loosed{t4, (%Equal.sym(Bool, U32.is_lt(t5, 3), False{}, e1) : {S.Loose.go(Bool.pick(Nat, _, 0n, Bool.pick(Nat, t3, 1n, 2n)), St.st(m), t) == (St.st(m), t4) : S.St & U32}; %Equal.sym(Bool, t3, False{}, e2) : {S.Loose.go(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, _, 1n, 2n)), St.st(m), t) == (St.st(m), t4) : S.St & U32}; %Equal.sym(S.View, S.Row.view(St.st(m), t), St.View.st(m, mm, a, b, cc), St.view_is(c, w, m, ok, t, mm, a, b, cc, X, Mg.Rowed{in, km, lm, cl2, nf})) : {S.Loose.row(_) == (St.st(m), t4) : S.St & U32}; {==}), cl2}); \{}} : @+r2: Mg.Rowed<w, t, mm, a, b, cc, X> -> Pe.Loosed<m, t, X>}(r))))); \{}}}}}}} : @l4: Lk.Look<c, w, t, X> -> Pe.Looked<c, w, m, E.Sub.env{e}, Pa.Sb.env{es}, d, X, t6>}(Lk.look(c, w, t, X, pt)))
    case Pe.Subs.pick{+v, +top, +V, eu, +eb, pv, tv}:
      %Equal.sym(E.Sub, sub, E.Sub.pick{v, top}, eu) : Pe.Looked<c, w, m, _, sb, d, X, E.Peek.sub(_, St.st(m), t, U.U(d))>
      %Equal.sym(Pa.Sb, sb, Pa.Sb.pick{v, top, V}, eb) : Pe.Looked<c, w, m, E.Sub.pick{v, top}, _, d, X, E.Peek.pick(E.Peek.pick.way(t, v), St.st(m), t, U.U(d), top)>
      Pe.peek_pick(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv,
        (%K.add.zero(d) : K.Yes(Nat.is_le(Mg.Term.loose(X), _)); (%eb : Pa.Needs(X, d, Pa.Sb.in(_)); nd)))

def peek_of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +d: Nat, +fd: Pe.Fits(d), +pt: St.Is(c, w, t, X), -sub: E.Sub, +sb: Pa.Sb, su: Pe.Subs<c, w, sub, sb>, nd: Pa.Needs(X, d, Pa.Sb.in(sb))) -> Pe.Looked<c, w, m, sub, sb, d, X, E.Peek.of(sub, St.st(m), t, U.U(d))>:
  %Equal.sym(E.Peek, E.Peek.of(sub, St.st(m), t, U.U(d)), E.Peek.if(U32.is_zero(St.M.left(m)), sub, St.st(m), t, U.U(d)), {\{St.M: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @m2: St.M -> {E.Peek.of(sub, St.st(m2), t, U.U(d)) == E.Peek.if(U32.is_zero(St.M.left(m2)), sub, St.st(m2), t, U.U(d)) : E.Peek}}(m)) : Pe.Looked<c, w, m, sub, sb, d, X, _>
  By.bool.of(U32.is_zero(St.M.left(m)), b => Pe.Looked<c, w, m, sub, sb, d, X, E.Peek.if(b, sub, St.st(m), t, U.U(d))>, eb => Pe.Looked.stay{m, S.RFL(), Bk.Term.Rfl{}, {==}, ok, Sl.later_refl(w, m), Sl.is_rfl(c, w), Pa.shape_low(sb, d, X, Bk.Term.Rfl{}, {==}), St.May.dead{eb}}, eb => peek_sub(c, w, m, ok, t, X, d, fd, pt, sub, sb, su, nd))

# Room for the binders
# --------------------

# the steps that are left are for two binders each
def Room(+d: Nat, n: Nat) -> Data:
  K.Yes(N.fits(32n, Nat.add(d, Nat.double(n))))

def room_next(+q: Nat, +d: Nat, +n: Nat, h: K.Yes(Nat.is_le(q, 2n)), r: Room(d, 1n+n)) -> Room(Nat.add(q, d), n):
  N.fits.le(32n, Nat.add(Nat.add(q, d), Nat.double(n)), Nat.add(d, 2n+Nat.double(n)), (%Equal.sym(Nat, Nat.add(d, 2n+Nat.double(n)), Nat.add(2n, Nat.add(d, Nat.double(n))), K.add.swap(2n, d, Nat.double(n))) : K.Yes(Nat.is_le(Nat.add(Nat.add(q, d), Nat.double(n)), _)); %Equal.sym(Nat, Nat.add(Nat.add(q, d), Nat.double(n)), Nat.add(q, Nat.add(d, Nat.double(n))), K.add.assoc(q, d, Nat.double(n))) : K.Yes(Nat.is_le(_, 2n+Nat.add(d, Nat.double(n)))); %K.add.comm(Nat.add(d, Nat.double(n)), q) : K.Yes(Nat.is_le(_, 2n+Nat.add(d, Nat.double(n)))); %K.add.comm(Nat.add(d, Nat.double(n)), 2n) : K.Yes(Nat.is_le(Nat.add(Nat.add(d, Nat.double(n)), q), _)); K.le.mono(Nat.add(d, Nat.double(n)), q, 2n, h)), r)

# The walk
# --------

# the map of a part, in at most p steps down
def Walk(-c: St.Ctx, -sub: E.Sub, -sb: Pa.Sb, -p: Nat) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @+ok: St.Ok<c, w, m> -> @+t: U32 -> @+X: Bk.Term -> @+d: Nat -> @+r: Room(d, p) -> @+pt: St.Is(c, w, t, X) -> @+su: Pe.Subs<c, w, sub, sb> -> @+nd: Pa.Needs(X, d, Pa.Sb.in(sb)) -> @-y: U32 -> @-z: U32 ->
  Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), t, U.U(d)), y, z}, U.U(d), sub)>

# two parts, and the state after them
type Two<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -sb: Pa.Sb, -d: Nat, -A: Bk.Term, -db: Nat, -B: Bk.Term, -o: E.Out> is Data:
  Two{-w2: Mg.Rows, m2: St.M, xa: U32, xb: U32, e: {o == E.Out{St.st(m2), xb, xa, S.RFL()} : E.Out}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, pa: Jo.Part<c, w2, m2, xa, sb, d, A>, pb: Jo.Part<c, w2, m2, xb, sb, db, B>}

type Three<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -sb: Pa.Sb, -d: Nat, -A: Bk.Term, -db: Nat, -B: Bk.Term, -C: Bk.Term, -o: E.Out> is Data:
  Three{-w2: Mg.Rows, m2: St.M, xa: U32, xb: U32, xc: U32, e: {o == E.Out{St.st(m2), xc, xb, xa} : E.Out}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, pa: Jo.Part<c, w2, m2, xa, sb, d, A>, pb: Jo.Part<c, w2, m2, xb, sb, db, B>, pc: Jo.Part<c, w2, m2, xc, sb, d, C>}

# the second part
def walk_two(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -sub: E.Sub, +sb: Pa.Sb, -p: Nat, -d: Nat, -A: Bk.Term, -o: E.Out, r: Jo.Mapped<c, w, m, sb, d, A, S.RFL(), S.RFL(), o>,
  rec: Walk(c, sub, sb, p), +t: U32, +B: Bk.Term, +db: Nat, +rm: Room(db, p), pt: St.Is(c, w, t, B), su: Pe.Subs<c, w, sub, sb>, nd: Pa.Needs(B, db, Pa.Sb.in(sb))
) -> Two<c, w, m, sb, d, A, db, B, E.Map.go(p, E.Peek.next(o, sub, t, U.U(db)), U.U(db), sub)>:
  match r:
    case Jo.Mapped{w1, +m1, +xa, e, +ok, +la, pa}:
      -t1 = E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m1), t, U.U(db)), xa, S.RFL()}, U.U(db), sub)
      %Equal.sym(E.Out, o, E.Out{St.st(m1), xa, S.RFL(), S.RFL()}, e) : Two<c, w, m, sb, d, A, db, B, E.Map.go(p, E.Peek.next(_, sub, t, U.U(db)), U.U(db), sub)>
      {\{Jo.Mapped: w2 => +m2 => x => e2 => ok2 => +l2 => pb => Two{w2, m2, xa, x, e2, ok2, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), Jo.part_later(c, w1, m1, w2, m2, l2, xa, sb, d, A, pa), pb}; \{}} : @r2: Jo.Mapped<c, w1, m1, sb, db, B, xa, S.RFL(), t1> -> Two<c, w, m, sb, d, A, db, B, t1>}(rec(w1, m1, ok, t, B, db, rm, Sl.is_later(c, w, m, w1, m1, la, t, B, pt), Pe.subs_later(c, w, m, w1, m1, la, sub, sb, su), nd, xa, S.RFL()))

# the third part
def walk_three(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -sub: E.Sub, +sb: Pa.Sb, -p: Nat, +d: Nat, -A: Bk.Term, -db: Nat, -B: Bk.Term, -o: E.Out, r: Two<c, w, m, sb, d, A, db, B, o>,
  rec: Walk(c, sub, sb, p), +t: U32, +C: Bk.Term, +rm: Room(d, p), pt: St.Is(c, w, t, C), su: Pe.Subs<c, w, sub, sb>, nd: Pa.Needs(C, d, Pa.Sb.in(sb))
) -> Three<c, w, m, sb, d, A, db, B, C, E.Map.go(p, E.Peek.next(o, sub, t, U.U(d)), U.U(d), sub)>:
  match r:
    case Two{w1, +m1, +xa, +xb, e, +ok, +la, pa, pb}:
      -t1 = E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m1), t, U.U(d)), xb, xa}, U.U(d), sub)
      %Equal.sym(E.Out, o, E.Out{St.st(m1), xb, xa, S.RFL()}, e) : Three<c, w, m, sb, d, A, db, B, C, E.Map.go(p, E.Peek.next(_, sub, t, U.U(d)), U.U(d), sub)>
      {\{Jo.Mapped: w2 => +m2 => x => e2 => ok2 => +l2 => pc => Three{w2, m2, xa, xb, x, e2, ok2, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), Jo.part_later(c, w1, m1, w2, m2, l2, xa, sb, d, A, pa), Jo.part_later(c, w1, m1, w2, m2, l2, xb, sb, db, B, pb), pc}; \{}} : @r2: Jo.Mapped<c, w1, m1, sb, d, C, xb, xa, t1> -> Three<c, w, m, sb, d, A, db, B, C, t1>}(rec(w1, m1, ok, t, C, d, rm, Sl.is_later(c, w, m, w1, m1, la, t, C, pt), Pe.subs_later(c, w, m, w1, m1, la, sub, sb, su), nd, xb, xa))

def mat_join(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, -m: St.M, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, -y: U32, -z: U32, -o: E.Out, h: St.Yes.has(c, a), r: Two<c, w, m, sb, d, A, d, B, o>) -> Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), y, z, E.Join.mat(o, a, y, z)>:
  match r:
    case Two{w2, +m2, +xa, +xb, e, +ok, +la, pa, pb}:
      %Equal.sym(E.Out, o, E.Out{St.st(m2), xb, xa, S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), y, z, E.Join.mat(_, a, y, z)>
      Jo.join_mat(c, hc, w, m, w2, m2, la, ok, mm, a, h, sb, d, A, B, xa, xb, y, z, S.RFL(), pa, pb)

def three_join(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, -m: St.M, +k: Nat, +f: K.Yes(Tm.Three(k)), +g: {Mg.Form(k) == 5n : Nat}, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, -y: U32, -z: U32, -o: E.Out, r: Three<c, w, m, sb, d, A, Nat.add(Sl.Dep(k), d), B, C, o>) -> Jo.Mapped<c, w, m, sb, d, Mg.Made3(k, A, B, C), y, z, E.Join.three(o, U32.from_nat(k), U32.from_nat(Sl.Dep(k)), y, z)>:
  match r:
    case Three{w2, +m2, +xa, +xb, +xc, e, +ok, +la, pa, pb, pc}:
      %Equal.sym(E.Out, o, E.Out{St.st(m2), xc, xb, xa}, e) : Jo.Mapped<c, w, m, sb, d, Mg.Made3(k, A, B, C), y, z, E.Join.three(_, U32.from_nat(k), U32.from_nat(Sl.Dep(k)), y, z)>
      Jo.three(c, hc, w, m, w2, m2, la, ok, k, f, g, sb, d, A, B, C, xa, xb, xc, y, z, pa, pb, pc)

# The parts of a row
# ------------------

def need_two(k: Nat, f: {KW.Shape.old(k) == 2n : Nat}, -N: Mg.Names, -mm: U32, -a: U32, +A: Bk.Term, +B: Bk.Term, +d: Nat, +i: Nat, nd: Pa.Needs(Mg.Made2(N, k, mm, a, A, B), d, i)) -> K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)):
  Tb.of(~KW.Shape.old, 2n, k => @nd: Pa.Needs(Mg.Made2(N, k, mm, a, A, B), d, i) -> K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), k, f, m => {==}, ((nd => Pa.needs2(1n, {==}, N, mm, a, A, B, d, i, nd)), (nd => Pa.needs2(2n, {==}, N, mm, a, A, B, d, i, nd)), (nd => Pa.needs2(5n, {==}, N, mm, a, A, B, d, i, nd)), (nd => Pa.needs2(8n, {==}, N, mm, a, A, B, d, i, nd)), (nd => Pa.needs2(13n, {==}, N, mm, a, A, B, d, i, nd)), Unit{}))(nd)

def need_bind(k: Nat, f: {KW.Shape.old(k) == 3n : Nat}, -N: Mg.Names, -mm: U32, -a: U32, +A: Bk.Term, +B: Bk.Term, +d: Nat, +i: Nat, nd: Pa.Needs(Mg.Made2(N, k, mm, a, A, B), d, i)) -> K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)):
  Tb.of(~KW.Shape.old, 3n, k => @nd: Pa.Needs(Mg.Made2(N, k, mm, a, A, B), d, i) -> K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), k, f, m => {==}, ((nd => Pa.needs2(6n, {==}, N, mm, a, A, B, d, i, nd)), (nd => Pa.needs2(17n, {==}, N, mm, a, A, B, d, i, nd)), (nd => Pa.needs2(18n, {==}, N, mm, a, A, B, d, i, nd)), Unit{}))(nd)

def need_one(k: Nat, f: {KW.Shape.old(k) == 5n : Nat}, -N: Mg.Names, -mm: U32, -a: U32, +A: Bk.Term, +d: Nat, +i: Nat, nd: Pa.Needs(Mg.Made1(N, k, mm, a, A), d, i)) -> Pa.Needs(A, d, i):
  Tb.of(~KW.Shape.old, 5n, k => @nd: Pa.Needs(Mg.Made1(N, k, mm, a, A), d, i) -> Pa.Needs(A, d, i), k, f, m => {==}, ((nd => Pa.needs1(10n, {==}, N, mm, a, A, d, i, nd)), (nd => Pa.needs1(19n, {==}, N, mm, a, A, d, i, nd)), Unit{}))(nd)

# The walk of a term
# ------------------

def halted(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -m2: St.M, +la: St.Later<w, m, w, m2>, +sb: Pa.Sb, +d: Nat, +X: Bk.Term, -y: U32, -z: U32, h: Sl.Halted<c, w, m2, S.St.halt(St.st(m2))>) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Out{S.St.halt(St.st(m2)), S.RFL(), y, z}>:
  match h:
    case Sl.Halted{+m3, e, ok, +l2, o}:
      Jo.Mapped{w, m3, S.RFL(), Equal.cong(S.St, E.Out, s => E.Out{s, S.RFL(), y, z}, S.St.halt(St.st(m2)), St.st(m3), e), ok, Sl.later_trans(w, m, w, m2, w, m3, la, l2),
        Jo.Part{Bk.Term.Rfl{}, Sl.is_rfl(c, w), Pa.shape_low(sb, d, X, Bk.Term.Rfl{}, {==}), St.May.dead{o}}}

def row_two(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {KW.Shape.old(k) == 2n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +B: Bk.Term, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +eX: {X == Mg.Made2(St.Ctx.N(c), k, mm, a, A, B) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{Peek.old(k, m, mm, a, b, cc), y, z}, U.U(d), sub)>:
  -t2 = Mg.Made2(St.Ctx.N(c), k, mm, a, A, B)
  -t1 = E.Map.go(p, E.Peek.next(go.Kept(p, sub, m, a, d), sub, b, U.U(d)), U.U(d), sub)
  %Equal.sym(Nat, KW.Shape.old(k), 2n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{_, U.U(k), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, t2, eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{2n, U.U(k), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  +n2 = need_two(k, f, St.Ctx.N(c), mm, a, A, B, d, Pa.Sb.in(sb), (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd))
  {\{Two: w2 => +m2 => +xa => +xb => e => ok2 => la => pa => pb => (%Equal.sym(E.Out, t1, E.Out{St.st(m2), xb, xa, S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, t2, y, z, E.Join.two(_, U.U(k), mm, y, z)>; Jo.join_two(c, hc, w, m, w2, m2, la, ok2, k, f, mm, a, sb, d, A, B, xa, xb, y, z, S.RFL(), pa, pb)); \{}} : @r2: Two<c, w, m, sb, d, A, d, B, t1> -> Jo.Mapped<c, w, m, sb, d, t2, y, z, E.Join.two(t1, U.U(k), mm, y, z)>}(walk_two(c, w, m, sub, sb, p, d, A, go.Kept(p, sub, m, a, d), rec1(w, m, ok, a, A, d, room_next(0n, d, p, {==}, rm), px, su, K.p2.fst(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, d, Pa.Sb.in(sb)), n2), S.RFL(), S.RFL()), rec2, b, B, d, room_next(0n, d, p, {==}, rm), py, su, K.p2.snd(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, d, Pa.Sb.in(sb)), n2)))

def row_bind(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {KW.Shape.old(k) == 3n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +B: Bk.Term, ok2: K.Yes(Mg.Row.ab.ok(k, mm, a, B)), +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +eX: {X == Mg.Made2(St.Ctx.N(c), k, mm, a, A, B) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{Peek.old(k, m, mm, a, b, cc), y, z}, U.U(d), sub)>:
  -t2 = Mg.Made2(St.Ctx.N(c), k, mm, a, A, B)
  -t1 = E.Map.go(p, E.Peek.next(go.Kept(p, sub, m, a, d), sub, b, U.U(1n+d)), U.U(1n+d), sub)
  %Equal.sym(Nat, KW.Shape.old(k), 3n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{_, U.U(k), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, t2, eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{3n, U.U(k), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  +n2 = need_bind(k, f, St.Ctx.N(c), mm, a, A, B, d, Pa.Sb.in(sb), (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd))
  {\{Two: w2 => +m2 => +xa => +xb => e => ok22 => la => pa => pb => (%Equal.sym(E.Out, t1, E.Out{St.st(m2), xb, xa, S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, t2, y, z, E.Join.bind(_, U.U(k), mm, y, z)>; Jo.join_bind(c, hc, w, m, w2, m2, la, ok22, k, f, mm, a, sb, d, A, B, xa, xb, y, z, S.RFL(), ok2, pa, pb)); \{}} : @r2: Two<c, w, m, sb, d, A, 1n+d, B, t1> -> Jo.Mapped<c, w, m, sb, d, t2, y, z, E.Join.bind(t1, U.U(k), mm, y, z)>}(walk_two(c, w, m, sub, sb, p, d, A, go.Kept(p, sub, m, a, d), rec1(w, m, ok, a, A, d, room_next(0n, d, p, {==}, rm), px, su, K.p2.fst(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, 1n+d, Pa.Sb.in(sb)), n2), S.RFL(), S.RFL()), rec2, b, B, 1n+d, room_next(1n, d, p, {==}, rm), py, su, K.p2.snd(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, 1n+d, Pa.Sb.in(sb)), n2)))

def row_lam(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {k == 9n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +px: St.Is(c, w, a, A), +eX: {X == Mg.Made1(St.Ctx.N(c), 9n, mm, a, A) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{Peek.old(k, m, mm, a, b, cc), y, z}, U.U(d), sub)>:
  -t2 = Mg.Made1(St.Ctx.N(c), 9n, mm, a, A)
  -t1 = E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(1n+d)), S.RFL(), S.RFL()}, U.U(1n+d), sub)
  %Equal.sym(Nat, k, 9n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(_), U.U(_), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, t2, eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{4n, U.U(9n), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  {\{Jo.Mapped: w2 => +m2 => +xa => e => ok2 => la => pa => (%Equal.sym(E.Out, t1, E.Out{St.st(m2), xa, S.RFL(), S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, t2, y, z, E.Join.one(_, U.U(9n), S.Mask.keep(mm), 1, y, z)>; Jo.join_lam(c, hc, w, m, w2, m2, la, ok2, mm, a, sb, d, A, xa, y, z, S.RFL(), S.RFL(), pa)); \{}} : @r2: Jo.Mapped<c, w, m, sb, 1n+d, A, S.RFL(), S.RFL(), t1> -> Jo.Mapped<c, w, m, sb, d, t2, y, z, E.Join.one(t1, U.U(9n), S.Mask.keep(mm), 1, y, z)>}(rec1(w, m, ok, a, A, 1n+d, room_next(1n, d, p, {==}, rm), px, su, Pa.needs1(9n, {==}, St.Ctx.N(c), mm, a, A, d, Pa.Sb.in(sb), (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd)), S.RFL(), S.RFL()))

def row_one(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {KW.Shape.old(k) == 5n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +px: St.Is(c, w, a, A), +eX: {X == Mg.Made1(St.Ctx.N(c), k, mm, a, A) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{Peek.old(k, m, mm, a, b, cc), y, z}, U.U(d), sub)>:
  -t2 = go.Kept(p, sub, m, a, d)
  -t1 = Mg.Made1(St.Ctx.N(c), k, mm, a, A)
  %Equal.sym(Nat, KW.Shape.old(k), 5n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{_, U.U(k), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, t1, eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{5n, U.U(k), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  {\{Jo.Mapped: w2 => +m2 => +xa => e => ok2 => la => pa => (%Equal.sym(E.Out, t2, E.Out{St.st(m2), xa, S.RFL(), S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, t1, y, z, E.Join.one(_, U.U(k), 0, 0, y, z)>; Jo.join_one(c, hc, w, m, w2, m2, la, ok2, k, f, mm, a, sb, d, A, xa, y, z, S.RFL(), S.RFL(), pa)); \{}} : @r2: Jo.Mapped<c, w, m, sb, d, A, S.RFL(), S.RFL(), t2> -> Jo.Mapped<c, w, m, sb, d, t1, y, z, E.Join.one(t2, U.U(k), 0, 0, y, z)>}(rec1(w, m, ok, a, A, d, room_next(0n, d, p, {==}, rm), px, su, need_one(k, f, St.Ctx.N(c), mm, a, A, d, Pa.Sb.in(sb), (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd)), S.RFL(), S.RFL()))

def row_suc(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {k == 14n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, ok2: K.Yes(Mg.Row.b.ok(14n, a, A)), +px: St.Is(c, w, b, A), +eX: {X == Mg.Made1(St.Ctx.N(c), 14n, mm, a, A) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{Peek.old(k, m, mm, a, b, cc), y, z}, U.U(d), sub)>:
  -t2 = go.Kept(p, sub, m, b, d)
  -t1 = Mg.Made1(St.Ctx.N(c), 14n, mm, a, A)
  %Equal.sym(Nat, k, 14n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(_), U.U(_), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, t1, eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{6n, U.U(14n), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  {\{Jo.Mapped: w2 => +m2 => +xa => e => ok22 => la => pa => (%Equal.sym(E.Out, t2, E.Out{St.st(m2), xa, S.RFL(), S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, t1, y, z, E.Join.suc(_, a, y, z)>; Jo.join_suc(c, hc, w, m, w2, m2, la, ok22, mm, a, sb, d, A, ok2, xa, y, z, S.RFL(), S.RFL(), pa)); \{}} : @r2: Jo.Mapped<c, w, m, sb, d, A, S.RFL(), S.RFL(), t2> -> Jo.Mapped<c, w, m, sb, d, t1, y, z, E.Join.suc(t2, a, y, z)>}(rec1(w, m, ok, b, A, d, room_next(0n, d, p, {==}, rm), px, su, (%Sto.loose_sucs(U32.to_nat(a), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), A) : K.Yes(Nat.is_le(_, Nat.add(d, Pa.Sb.in(sb)))); (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd)), S.RFL(), S.RFL()))

def row_mat(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {k == 11n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +B: Bk.Term, ok2: St.Yes.has(c, a), +px: St.Is(c, w, b, A), +py: St.Is(c, w, cc, B), +eX: {X == Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{Peek.old(k, m, mm, a, b, cc), y, z}, U.U(d), sub)>:
  %Equal.sym(Nat, k, 11n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(_), U.U(_), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{7n, U.U(11n), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  +n2 = Pa.needs2(11n, {==}, St.Ctx.N(c), mm, a, A, B, d, Pa.Sb.in(sb), (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd))
  mat_join(c, hc, w, m, mm, a, sb, d, A, B, y, z, E.Map.go(p, E.Peek.next(go.Kept(p, sub, m, b, d), sub, cc, U.U(d)), U.U(d), sub), ok2, walk_two(c, w, m, sub, sb, p, d, A, go.Kept(p, sub, m, b, d), rec1(w, m, ok, b, A, d, room_next(0n, d, p, {==}, rm), px, su, K.p2.fst(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, d, Pa.Sb.in(sb)), n2), S.RFL(), S.RFL()), rec2, cc, B, d, room_next(0n, d, p, {==}, rm), py, su, K.p2.snd(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, d, Pa.Sb.in(sb)), n2)))

def row_eql(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {k == 21n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +pz: St.Is(c, w, cc, C), +eX: {X == Mg.Made3(21n, A, B, C) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p), rec3: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{Peek.old(k, m, mm, a, b, cc), y, z}, U.U(d), sub)>:
  -t6 = Pa.Needs(A, d, Pa.Sb.in(sb))
  -t5 = Pa.Needs(C, d, Pa.Sb.in(sb))
  -t4 = Pa.Needs(B, d, Pa.Sb.in(sb))
  +t3 = room_next(0n, d, p, {==}, rm)
  -t2 = E.Map.go(p, E.Peek.next(go.Kept(p, sub, m, a, d), sub, b, U.U(d)), U.U(d), sub)
  -t1 = K.P2(t4, t5)
  %Equal.sym(Nat, k, 21n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(_), U.U(_), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made3(21n, A, B, C), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{8n, U.U(21n), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  +n3 = Pa.needs3(21n, {==}, A, B, C, d, Pa.Sb.in(sb), (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd))
  three_join(c, hc, w, m, 21n, {==}, {==}, sb, d, A, B, C, y, z, E.Map.go(p, E.Peek.next(t2, sub, cc, U.U(d)), U.U(d), sub), walk_three(c, w, m, sub, sb, p, d, A, d, B, t2, walk_two(c, w, m, sub, sb, p, d, A, go.Kept(p, sub, m, a, d), rec1(w, m, ok, a, A, d, t3, px, su, K.p2.fst(t6, t1, n3), S.RFL(), S.RFL()), rec2, b, B, d, t3, py, su, K.p2.fst(t4, t5, K.p2.snd(t6, t1, n3))), rec3, cc, C, t3, pz, su, K.p2.snd(t4, t5, K.p2.snd(t6, t1, n3))))

def row_rwt(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {k == 7n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +pz: St.Is(c, w, cc, C), +eX: {X == Mg.Made3(7n, A, B, C) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p), rec3: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{Peek.old(k, m, mm, a, b, cc), y, z}, U.U(d), sub)>:
  -t6 = go.Kept(p, sub, m, a, d)
  -t5 = Pa.Needs(A, d, Pa.Sb.in(sb))
  -t4 = Pa.Needs(C, d, Pa.Sb.in(sb))
  -t3 = Pa.Needs(B, 2n+d, Pa.Sb.in(sb))
  -t2 = E.Map.go(p, E.Peek.next(t6, sub, b, U.U(2n+d)), U.U(2n+d), sub)
  -t1 = K.P2(t3, t4)
  %Equal.sym(Nat, k, 7n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(_), U.U(_), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made3(7n, A, B, C), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{9n, U.U(7n), St.View.st(m, mm, a, b, cc)}, y, z}, U.U(d), sub)>
  %Equal.sym(U32, U32.add(U.U(d), 2), U.U(2n+d), (%K.add.comm(d, 2n) : {U32.add(U.U(d), 2) == U.U(_) : U32}; U.add(d, 2n))) : Jo.Mapped<c, w, m, sb, d, Mg.Made3(7n, A, B, C), y, z, E.Join.three(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Peek.next(t6, sub, b, _), _, sub), sub, cc, U.U(d)), U.U(d), sub), 7, 2, y, z)>
  +n3 = Pa.needs3(7n, {==}, A, B, C, d, Pa.Sb.in(sb), (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd))
  three_join(c, hc, w, m, 7n, {==}, {==}, sb, d, A, B, C, y, z, E.Map.go(p, E.Peek.next(t2, sub, cc, U.U(d)), U.U(d), sub), walk_three(c, w, m, sub, sb, p, d, A, 2n+d, B, t2, walk_two(c, w, m, sub, sb, p, d, A, t6, rec1(w, m, ok, a, A, d, room_next(0n, d, p, {==}, rm), px, su, K.p2.fst(t5, t1, n3), S.RFL(), S.RFL()), rec2, b, B, 2n+d, room_next(2n, d, p, {==}, rm), py, su, K.p2.fst(t3, t4, K.p2.snd(t5, t1, n3))), rec3, cc, C, room_next(0n, d, p, {==}, rm), pz, su, K.p2.snd(t3, t4, K.p2.snd(t5, t1, n3))))

# r is the look at X: the walk gives what the map gives for X
def map_go(n: Nat, -c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +rm: Room(d, n), +X: Bk.Term, -r: E.Peek, -y: U32, -z: U32, l: Pe.Looked<c, w, m, sub, sb, d, X, r>, +su: Pe.Subs<c, w, sub, sb>, +nd: Pa.Needs(X, d, Pa.Sb.in(sb))) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(n, E.Kept{r, y, z}, U.U(d), sub)>:
  match n l:
    case 0n l:
      match l:
        case Pe.Looked.stay{+m22, +a2, +R, e2, +ok22, +la2, _, _, _}:
          %Equal.sym(E.Peek, r, E.Peek.stay(St.st(m22), a2), e2) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(0n, E.Kept{_, y, z}, U.U(d), sub)>
          halted(c, w, m, m22, la2, sb, d, X, y, z, Sl.halt(c, w, m22, ok22))
        case Pe.Looked.val{+i2, _, +R, e2, _, _, _, _}:
          %Equal.sym(E.Peek, r, E.Peek{1n, 0, S.View{St.st(m), 0, i2, 0, 0}}, e2) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(0n, E.Kept{_, y, z}, U.U(d), sub)>
          halted(c, w, m, m, Sl.later_refl(w, m), sb, d, X, y, z, Sl.halt(c, w, m, ok))
        case Pe.Looked.row{+k2, +mm2, +a2, +b2, +cc2, e2, _}:
          %Equal.sym(E.Peek, r, Peek.old(k2, m, mm2, a2, b2, cc2), e2) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(0n, E.Kept{_, y, z}, U.U(d), sub)>
          halted(c, w, m, m, Sl.later_refl(w, m), sb, d, X, y, z, Sl.halt(c, w, m, ok))
    case 1n+p Pe.Looked.stay{+m2, +a, +R, e, ok2, la, pr, sh, go}:
      %Equal.sym(E.Peek, r, E.Peek.stay(St.st(m2), a), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      Jo.Mapped{w, m2, a, {==}, ok2, la, Jo.Part{R, pr, sh, go}}
    case 1n+p Pe.Looked.val{+i, +a, +R, e, ev, pr, sh, go}:
      %Equal.sym(E.Peek, r, E.Peek{1n, 0, S.View{St.st(m), 0, i, 0, 0}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      Jo.Mapped{w, m, a, Equal.cong(U32, E.Out, x => E.Out{St.st(m), x, y, z}, E.Sub.get(sub, i), a, ev), ok, Sl.later_refl(w, m), Jo.Part{R, pr, sh, St.May.yes{go}}}
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.two{+A, +B, f, px, py, eX}}:
      %Equal.sym(E.Peek, r, Peek.old(k, m, mm, a, b, cc), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_two(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, B, px, py, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.bind{+A, +B, f, px, py, ok2, eX}}:
      %Equal.sym(E.Peek, r, Peek.old(k, m, mm, a, b, cc), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_bind(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, B, ok2, px, py, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.lam{+A, f, px, eX}}:
      %Equal.sym(E.Peek, r, Peek.old(k, m, mm, a, b, cc), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_lam(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, px, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.one{+A, f, px, eX}}:
      %Equal.sym(E.Peek, r, Peek.old(k, m, mm, a, b, cc), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_one(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, px, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.suc{+A, f, px, ok2, eX}}:
      %Equal.sym(E.Peek, r, Peek.old(k, m, mm, a, b, cc), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_suc(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, ok2, px, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.mat{+A, +B, f, px, py, ok2, eX}}:
      %Equal.sym(E.Peek, r, Peek.old(k, m, mm, a, b, cc), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_mat(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, B, ok2, px, py, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.eql{+A, +B, +C, f, px, py, pz, eX}}:
      %Equal.sym(E.Peek, r, Peek.old(k, m, mm, a, b, cc), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_eql(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, B, C, px, py, pz, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.rwt{+A, +B, +C, f, px, py, pz, eX}}:
      %Equal.sym(E.Peek, r, Peek.old(k, m, mm, a, b, cc), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_rwt(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, B, C, px, py, pz, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, N.fits.add(32n, d2, Nat.double(p), r2), pt2, sub, sb, su2, nd2), su2, nd2)))

# The most steps
# --------------

# a number with no last bit is one of a bit less
def less_bits(n: Nat, a: Word(1n+n), h: K.No(Bi.Last(n, a))) -> K.Yes(N.fits(n, Word.to_nat(1n+n, a))):
  match n:
    case 0n:
      match a:
        case WCon{b, t}:
          match b t:
            case True{} _:
              K.ff({N.fits(0n, Word.to_nat(1n, a)) == b : Bool}, Equal.sym(Bool, b, False{}, h))
            case False{} WNil{}:
              {==}
    case 1n++p:
      match a:
        case WCon{+b, +t}:
          %Equal.sym(Nat, Word.to_nat(2n+p, a), Q.bit(b, Word.to_nat(1n+p, t)), Q.to.bit(1n+p, b, t)) : K.Yes(N.fits(1n+p, _))
          Q.fits.bit(b, Word.to_nat(1n+p, t), p, less_bits(p, t, h))

def last_pad(n: Nat, w: Word(n)) -> K.No(Bi.Last(n, Word.shr.pad(n, w))):
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{_, t}:
          last_pad(p, t)

def last_shr(x: U32) -> K.No(Bi.ULast(U32.shr(x))):
  match x:
    case U32{WCon{_, t}}:
      last_pad(31n, t)

def room_if(x: U32, h: K.No(Bi.ULast(x))) -> Room(0n, U32.to_nat(x)):
  match x:
    case U32{+w}:
      Q.fits.double(Word.to_nat(32n, w), 31n, less_bits(31n, w, h))

# The map of a term
# -----------------

def map_term(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, -m: St.M, -sb: Pa.Sb, -X: Bk.Term, -o: E.Out, -P: Bk.Term -> Data, -G: Bk.Term -> Data,
  f: @+R: Bk.Term -> @s: Pa.Shape<sb, 0n, X, R> -> P(R), g: @+R: Bk.Term -> @s: Pa.Good<sb, 0n, X, R> -> G(R), r: Jo.Mapped<c, w, m, sb, 0n, X, S.RFL(), S.RFL(), o>
) -> St.Ran<c, w, m, E.Out.term(o), P, G>:
  match r:
    case Jo.Mapped{w2, +m2, +x, e, ok, la, pa}:
      Jo.Part{+R, pr, sh, go} = pa
      St.Ran{w2, m2, x, R, (%e : {E.Out.term(o) == E.Out.term(_) : S.St & U32}; {==}), ok, la, pr, Jo.old(c, hc, x), f(R, sh), Jo.may_one(m2, Pa.Good<sb, 0n, X, R>, G(R), p => g(R, p), go)}

def map_of(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +t: U32, +X: Bk.Term, +pt: St.Is(c, w, t, X), +su: Pe.Subs<c, w, sub, sb>, +nd: Pa.Needs(X, 0n, Pa.Sb.in(sb)),
  -P: Bk.Term -> Data, -G: Bk.Term -> Data, f: @+R: Bk.Term -> @s: Pa.Shape<sb, 0n, X, R> -> P(R), g: @+R: Bk.Term -> @s: Pa.Good<sb, 0n, X, R> -> G(R)
) -> St.Ran<c, w, m, E.Map.of(sub, St.st(m), t), P, G>:
  map_term(c, hc, w, m, sb, X, E.Map.go(U32.to_nat(U32.shr(U32.or(t, 4294967295))), E.Kept{E.Peek.of(sub, St.st(m), t, 0), S.RFL(), S.RFL()}, 0, sub), P, G, f, g, map_go(U32.to_nat(U32.shr(U32.or(t, 4294967295))), c, hc, w, m, ok, sub, sb, 0n, room_if(U32.shr(U32.or(t, 4294967295)), last_shr(U32.or(t, 4294967295))), X, E.Peek.of(sub, St.st(m), t, 0), S.RFL(), S.RFL(), peek_of(c, w, m, ok, t, X, 0n, {==}, pt, sub, sb, su, nd), su, nd))
