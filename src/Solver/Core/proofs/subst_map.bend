import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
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

# The map
# =======

def peek_sub(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +d: Nat, +fd: Pe.Fits(d), +pt: St.Is(c, w, t, X), -sub: E.Sub, -sb: Pa.Sb, su: Pe.Subs<c, w, sub, sb>, nd: Pa.Needs(X, d, Pa.Sb.in(sb))) -> Pe.Looked<c, w, m, sub, sb, d, X, E.Peek.sub(sub, St.st(m), t, U.U(d))>:
  match su:
    case Pe.Subs.env{+e, +es, eu, +eb, pe}:
      %Equal.sym(E.Sub, sub, E.Sub.env{e}, eu) : Pe.Looked<c, w, m, _, sb, d, X, E.Peek.sub(_, St.st(m), t, U.U(d))>
      %Equal.sym(Pa.Sb, sb, Pa.Sb.env{es}, eb) : Pe.Looked<c, w, m, E.Sub.env{e}, _, d, X, E.Peek.env(E.Peek.env.way(t, U.U(d)), St.st(m), t, U.U(d))>
      Pe.peek_env(c, w, m, ok, t, e, X, es, d, fd, pt, pe, (%eb : Pa.Needs(X, d, Pa.Sb.in(_)); nd))
    case Pe.Subs.pick{+v, +top, +V, eu, +eb, pv, tv}:
      %Equal.sym(E.Sub, sub, E.Sub.pick{v, top}, eu) : Pe.Looked<c, w, m, _, sb, d, X, E.Peek.sub(_, St.st(m), t, U.U(d))>
      %Equal.sym(Pa.Sb, sb, Pa.Sb.pick{v, top, V}, eb) : Pe.Looked<c, w, m, E.Sub.pick{v, top}, _, d, X, E.Peek.pick(E.Peek.pick.way(t, v), St.st(m), t, U.U(d), top)>
      Pe.peek_pick(c, w, m, ok, t, v, top, X, V, d, fd, pt, pv, tv,
        (%K.add.zero(d) : {Nat.is_le(Mg.Term.loose(X), _) == True{} : Bool}; (%eb : Pa.Needs(X, d, Pa.Sb.in(_)); nd)))

def peek_if(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +d: Nat, +fd: Pe.Fits(d), +pt: St.Is(c, w, t, X), -sub: E.Sub, +sb: Pa.Sb, su: Pe.Subs<c, w, sub, sb>, nd: Pa.Needs(X, d, Pa.Sb.in(sb)),
  b: Bool, eb: {U32.is_zero(St.M.left(m)) == b : Bool}
) -> Pe.Looked<c, w, m, sub, sb, d, X, E.Peek.if(b, sub, St.st(m), t, U.U(d))>:
  match b:
    case True{}:
      Pe.over(c, w, m, ok, sub, sb, d, X, eb)
    case False{}:
      peek_sub(c, w, m, ok, t, X, d, fd, pt, sub, sb, su, nd)

def of_is(m: St.M, -sub: E.Sub, t: U32, d: U32) -> {E.Peek.of(sub, St.st(m), t, d) == E.Peek.if(U32.is_zero(St.M.left(m)), sub, St.st(m), t, d) : E.Peek}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, v}:
      {==}

def peek_of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +d: Nat, +fd: Pe.Fits(d), +pt: St.Is(c, w, t, X), -sub: E.Sub, +sb: Pa.Sb, su: Pe.Subs<c, w, sub, sb>, nd: Pa.Needs(X, d, Pa.Sb.in(sb))) -> Pe.Looked<c, w, m, sub, sb, d, X, E.Peek.of(sub, St.st(m), t, U.U(d))>:
  %Equal.sym(E.Peek, E.Peek.of(sub, St.st(m), t, U.U(d)), E.Peek.if(U32.is_zero(St.M.left(m)), sub, St.st(m), t, U.U(d)), of_is(m, sub, t, U.U(d))) : Pe.Looked<c, w, m, sub, sb, d, X, _>
  peek_if(c, w, m, ok, t, X, d, fd, pt, sub, sb, su, nd, U32.is_zero(St.M.left(m)), {==})

# Room for the binders
# --------------------

# the steps that are left are for two binders each
def Room(+d: Nat, n: Nat) -> Data:
  {N.fits(32n, Nat.add(d, Nat.double(n))) == True{} : Bool}

def room_here(+d: Nat, +n: Nat, h: Room(d, n)) -> Pe.Fits(d):
  N.fits.add(32n, d, Nat.double(n), h)

def two_more(+q: Nat, +d: Nat, +e: Nat, h: {Nat.is_le(q, 2n) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nat.add(q, d), e), Nat.add(d, 2n+e)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(d, 2n+e), Nat.add(2n, Nat.add(d, e)), K.add.swap(2n, d, e)) : {Nat.is_le(Nat.add(Nat.add(q, d), e), _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(q, d), e), Nat.add(q, Nat.add(d, e)), K.add.assoc(q, d, e)) : {Nat.is_le(_, 2n+Nat.add(d, e)) == True{} : Bool}
  %K.add.comm(Nat.add(d, e), q) : {Nat.is_le(_, 2n+Nat.add(d, e)) == True{} : Bool}
  %K.add.comm(Nat.add(d, e), 2n) : {Nat.is_le(Nat.add(Nat.add(d, e), q), _) == True{} : Bool}
  K.le.mono(Nat.add(d, e), q, 2n, h)

def room_next(+q: Nat, +d: Nat, +n: Nat, h: {Nat.is_le(q, 2n) == True{} : Bool}, r: Room(d, 1n+n)) -> Room(Nat.add(q, d), n):
  N.fits.le(32n, Nat.add(Nat.add(q, d), Nat.double(n)), Nat.add(d, 2n+Nat.double(n)), two_more(q, d, Nat.double(n), h), r)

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

def two_end(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -sb: Pa.Sb, -d: Nat, -A: Bk.Term, -db: Nat, -B: Bk.Term, +xa: U32, pa: Jo.Part<c, w1, m1, xa, sb, d, A>, -o: E.Out, r: Jo.Mapped<c, w1, m1, sb, db, B, xa, S.RFL(), o>) -> Two<c, w, m, sb, d, A, db, B, o>:
  match r:
    case Jo.Mapped{w2, +m2, +x, e, ok, +l2, pb}:
      Two{w2, m2, xa, x, e, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), Jo.part_later(c, w1, m1, w2, m2, l2, xa, sb, d, A, pa), pb}

# the second part
def walk_two(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -sub: E.Sub, +sb: Pa.Sb, -p: Nat, -d: Nat, -A: Bk.Term, -o: E.Out, r: Jo.Mapped<c, w, m, sb, d, A, S.RFL(), S.RFL(), o>,
  rec: Walk(c, sub, sb, p), +t: U32, +B: Bk.Term, +db: Nat, +rm: Room(db, p), pt: St.Is(c, w, t, B), su: Pe.Subs<c, w, sub, sb>, nd: Pa.Needs(B, db, Pa.Sb.in(sb))
) -> Two<c, w, m, sb, d, A, db, B, E.Map.go(p, E.Peek.next(o, sub, t, U.U(db)), U.U(db), sub)>:
  match r:
    case Jo.Mapped{w1, +m1, +xa, e, +ok, +la, pa}:
      %Equal.sym(E.Out, o, E.Out{St.st(m1), xa, S.RFL(), S.RFL()}, e) : Two<c, w, m, sb, d, A, db, B, E.Map.go(p, E.Peek.next(_, sub, t, U.U(db)), U.U(db), sub)>
      two_end(c, w, m, w1, m1, la, sb, d, A, db, B, xa, pa, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m1), t, U.U(db)), xa, S.RFL()}, U.U(db), sub),
        rec(w1, m1, ok, t, B, db, rm, Sl.is_later(c, w, m, w1, m1, la, t, B, pt), Pe.subs_later(c, w, m, w1, m1, la, sub, sb, su), nd, xa, S.RFL()))

def three_end(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -sb: Pa.Sb, -d: Nat, -A: Bk.Term, -db: Nat, -B: Bk.Term, -C: Bk.Term, +xa: U32, +xb: U32, pa: Jo.Part<c, w1, m1, xa, sb, d, A>, pb: Jo.Part<c, w1, m1, xb, sb, db, B>, -o: E.Out, r: Jo.Mapped<c, w1, m1, sb, d, C, xb, xa, o>) -> Three<c, w, m, sb, d, A, db, B, C, o>:
  match r:
    case Jo.Mapped{w2, +m2, +x, e, ok, +l2, pc}:
      Three{w2, m2, xa, xb, x, e, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), Jo.part_later(c, w1, m1, w2, m2, l2, xa, sb, d, A, pa), Jo.part_later(c, w1, m1, w2, m2, l2, xb, sb, db, B, pb), pc}

# the third part
def walk_three(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -sub: E.Sub, +sb: Pa.Sb, -p: Nat, +d: Nat, -A: Bk.Term, -db: Nat, -B: Bk.Term, -o: E.Out, r: Two<c, w, m, sb, d, A, db, B, o>,
  rec: Walk(c, sub, sb, p), +t: U32, +C: Bk.Term, +rm: Room(d, p), pt: St.Is(c, w, t, C), su: Pe.Subs<c, w, sub, sb>, nd: Pa.Needs(C, d, Pa.Sb.in(sb))
) -> Three<c, w, m, sb, d, A, db, B, C, E.Map.go(p, E.Peek.next(o, sub, t, U.U(d)), U.U(d), sub)>:
  match r:
    case Two{w1, +m1, +xa, +xb, e, +ok, +la, pa, pb}:
      %Equal.sym(E.Out, o, E.Out{St.st(m1), xb, xa, S.RFL()}, e) : Three<c, w, m, sb, d, A, db, B, C, E.Map.go(p, E.Peek.next(_, sub, t, U.U(d)), U.U(d), sub)>
      three_end(c, w, m, w1, m1, la, sb, d, A, db, B, C, xa, xb, pa, pb, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m1), t, U.U(d)), xb, xa}, U.U(d), sub),
        rec(w1, m1, ok, t, C, d, rm, Sl.is_later(c, w, m, w1, m1, la, t, C, pt), Pe.subs_later(c, w, m, w1, m1, la, sub, sb, su), nd, xb, xa))

# The joins, after the walks
# --------------------------

def two_join(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, -m: St.M, +k: Nat, f: {KW.Shape.old(k) == 2n : Nat}, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, -y: U32, -z: U32, -o: E.Out, r: Two<c, w, m, sb, d, A, d, B, o>) -> Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Join.two(o, U.U(k), mm, y, z)>:
  match r:
    case Two{w2, +m2, +xa, +xb, e, +ok, +la, pa, pb}:
      %Equal.sym(E.Out, o, E.Out{St.st(m2), xb, xa, S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Join.two(_, U.U(k), mm, y, z)>
      Jo.join_two(c, hc, w, m, w2, m2, la, ok, k, f, mm, a, sb, d, A, B, xa, xb, y, z, S.RFL(), pa, pb)

def bind_join(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, -m: St.M, +k: Nat, f: {KW.Shape.old(k) == 3n : Nat}, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, -y: U32, -z: U32, -o: E.Out, h: {Mg.Row.ab.ok(k, mm, a, B) == True{} : Bool}, r: Two<c, w, m, sb, d, A, 1n+d, B, o>) -> Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Join.bind(o, U.U(k), mm, y, z)>:
  match r:
    case Two{w2, +m2, +xa, +xb, e, +ok, +la, pa, pb}:
      %Equal.sym(E.Out, o, E.Out{St.st(m2), xb, xa, S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Join.bind(_, U.U(k), mm, y, z)>
      Jo.join_bind(c, hc, w, m, w2, m2, la, ok, k, f, mm, a, sb, d, A, B, xa, xb, y, z, S.RFL(), h, pa, pb)

def mat_join(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, -m: St.M, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, -y: U32, -z: U32, -o: E.Out, h: {Mg.Names.has(St.Ctx.N(c), a) == True{} : Bool}, r: Two<c, w, m, sb, d, A, d, B, o>) -> Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), y, z, E.Join.mat(o, a, y, z)>:
  match r:
    case Two{w2, +m2, +xa, +xb, e, +ok, +la, pa, pb}:
      %Equal.sym(E.Out, o, E.Out{St.st(m2), xb, xa, S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), y, z, E.Join.mat(_, a, y, z)>
      Jo.join_mat(c, hc, w, m, w2, m2, la, ok, mm, a, h, sb, d, A, B, xa, xb, y, z, S.RFL(), pa, pb)

def lam_join(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, -m: St.M, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, -y: U32, -z: U32, -o: E.Out, r: Jo.Mapped<c, w, m, sb, 1n+d, A, S.RFL(), S.RFL(), o>) -> Jo.Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 9n, mm, a, A), y, z, E.Join.one(o, U.U(9n), S.Mask.keep(mm), 1, y, z)>:
  match r:
    case Jo.Mapped{w2, +m2, +xa, e, +ok, +la, pa}:
      %Equal.sym(E.Out, o, E.Out{St.st(m2), xa, S.RFL(), S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 9n, mm, a, A), y, z, E.Join.one(_, U.U(9n), S.Mask.keep(mm), 1, y, z)>
      Jo.join_lam(c, hc, w, m, w2, m2, la, ok, mm, a, sb, d, A, xa, y, z, S.RFL(), S.RFL(), pa)

def one_join(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, -m: St.M, +k: Nat, f: {KW.Shape.old(k) == 5n : Nat}, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, -y: U32, -z: U32, -o: E.Out, r: Jo.Mapped<c, w, m, sb, d, A, S.RFL(), S.RFL(), o>) -> Jo.Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), k, mm, a, A), y, z, E.Join.one(o, U.U(k), 0, 0, y, z)>:
  match r:
    case Jo.Mapped{w2, +m2, +xa, e, +ok, +la, pa}:
      %Equal.sym(E.Out, o, E.Out{St.st(m2), xa, S.RFL(), S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), k, mm, a, A), y, z, E.Join.one(_, U.U(k), 0, 0, y, z)>
      Jo.join_one(c, hc, w, m, w2, m2, la, ok, k, f, mm, a, sb, d, A, xa, y, z, S.RFL(), S.RFL(), pa)

def suc_join(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, -m: St.M, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, -y: U32, -z: U32, -o: E.Out, h: {Mg.Row.b.ok(14n, a, A) == True{} : Bool}, r: Jo.Mapped<c, w, m, sb, d, A, S.RFL(), S.RFL(), o>) -> Jo.Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 14n, mm, a, A), y, z, E.Join.suc(o, a, y, z)>:
  match r:
    case Jo.Mapped{w2, +m2, +xa, e, +ok, +la, pa}:
      %Equal.sym(E.Out, o, E.Out{St.st(m2), xa, S.RFL(), S.RFL()}, e) : Jo.Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 14n, mm, a, A), y, z, E.Join.suc(_, a, y, z)>
      Jo.join_suc(c, hc, w, m, w2, m2, la, ok, mm, a, sb, d, A, h, xa, y, z, S.RFL(), S.RFL(), pa)

def three_join(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, -m: St.M, +k: Nat, +f: {Tm.Three(k) == True{} : Bool}, +g: {Mg.Form(k) == 5n : Nat}, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, -y: U32, -z: U32, -o: E.Out, r: Three<c, w, m, sb, d, A, Nat.add(Sl.Dep(k), d), B, C, o>) -> Jo.Mapped<c, w, m, sb, d, Mg.Made3(k, A, B, C), y, z, E.Join.three(o, U32.from_nat(k), U32.from_nat(Sl.Dep(k)), y, z)>:
  match r:
    case Three{w2, +m2, +xa, +xb, +xc, e, +ok, +la, pa, pb, pc}:
      %Equal.sym(E.Out, o, E.Out{St.st(m2), xc, xb, xa}, e) : Jo.Mapped<c, w, m, sb, d, Mg.Made3(k, A, B, C), y, z, E.Join.three(_, U32.from_nat(k), U32.from_nat(Sl.Dep(k)), y, z)>
      Jo.three(c, hc, w, m, w2, m2, la, ok, k, f, g, sb, d, A, B, C, xa, xb, xc, y, z, pa, pb, pc)

# The parts of a row
# ------------------

def need_two(k: Nat, f: {KW.Shape.old(k) == 2n : Nat}, -N: Mg.Names, -mm: U32, -a: U32, +A: Bk.Term, +B: Bk.Term, +d: Nat, +i: Nat, nd: Pa.Needs(Mg.Made2(N, k, mm, a, A, B), d, i)) -> K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)):
  match k:
    case 0n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 1n:
      Pa.needs2(1n, {==}, N, mm, a, A, B, d, i, nd)
    case 2n:
      Pa.needs2(2n, {==}, N, mm, a, A, B, d, i, nd)
    case 3n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 4n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 5n:
      Pa.needs2(5n, {==}, N, mm, a, A, B, d, i, nd)
    case 6n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 3n, 2n, f))
    case 7n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 9n, 2n, f))
    case 8n:
      Pa.needs2(8n, {==}, N, mm, a, A, B, d, i, nd)
    case 9n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 4n, 2n, f))
    case 10n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 5n, 2n, f))
    case 11n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 7n, 2n, f))
    case 12n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 13n:
      Pa.needs2(13n, {==}, N, mm, a, A, B, d, i, nd)
    case 14n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 6n, 2n, f))
    case 15n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 16n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 17n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 3n, 2n, f))
    case 18n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 3n, 2n, f))
    case 19n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 5n, 2n, f))
    case 20n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 21n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 8n, 2n, f))
    case 22n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 23n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 24n+j:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))

def need_bind(k: Nat, f: {KW.Shape.old(k) == 3n : Nat}, -N: Mg.Names, -mm: U32, -a: U32, +A: Bk.Term, +B: Bk.Term, +d: Nat, +i: Nat, nd: Pa.Needs(Mg.Made2(N, k, mm, a, A, B), d, i)) -> K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)):
  match k:
    case 0n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 1n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 2n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 3n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 4n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 5n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 6n:
      Pa.needs2(6n, {==}, N, mm, a, A, B, d, i, nd)
    case 7n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 9n, 3n, f))
    case 8n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 9n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 4n, 3n, f))
    case 10n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 5n, 3n, f))
    case 11n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 7n, 3n, f))
    case 12n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 13n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 14n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 6n, 3n, f))
    case 15n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 16n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 17n:
      Pa.needs2(17n, {==}, N, mm, a, A, B, d, i, nd)
    case 18n:
      Pa.needs2(18n, {==}, N, mm, a, A, B, d, i, nd)
    case 19n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 5n, 3n, f))
    case 20n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 21n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 8n, 3n, f))
    case 22n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 23n:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 24n+j:
      Tm.no(K.P2(Pa.Needs(A, d, i), Pa.Needs(B, 1n+d, i)), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))

def need_one(k: Nat, f: {KW.Shape.old(k) == 5n : Nat}, -N: Mg.Names, -mm: U32, -a: U32, +A: Bk.Term, +d: Nat, +i: Nat, nd: Pa.Needs(Mg.Made1(N, k, mm, a, A), d, i)) -> Pa.Needs(A, d, i):
  match k:
    case 0n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 1n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 2n, 5n, f))
    case 2n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 2n, 5n, f))
    case 3n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 4n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 5n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 2n, 5n, f))
    case 6n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 3n, 5n, f))
    case 7n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 9n, 5n, f))
    case 8n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 2n, 5n, f))
    case 9n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 4n, 5n, f))
    case 10n:
      Pa.needs1(10n, {==}, N, mm, a, A, d, i, nd)
    case 11n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 7n, 5n, f))
    case 12n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 13n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 2n, 5n, f))
    case 14n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 6n, 5n, f))
    case 15n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 16n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 17n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 3n, 5n, f))
    case 18n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 3n, 5n, f))
    case 19n:
      Pa.needs1(19n, {==}, N, mm, a, A, d, i, nd)
    case 20n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 21n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 8n, 5n, f))
    case 22n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 23n:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 24n+j:
      Tm.no(Pa.Needs(A, d, i), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))

def case_two(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {KW.Shape.old(k) == 2n : Nat}, +mm: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +nd: Pa.Needs(Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Join.two(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, U.U(d)), U.U(d), sub), U.U(k), mm, y, z)>:
  +n2 = need_two(k, f, St.Ctx.N(c), mm, a, A, B, d, Pa.Sb.in(sb), nd)
  two_join(c, hc, w, m, k, f, mm, a, sb, d, A, B, y, z, E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, U.U(d)), U.U(d), sub),
    walk_two(c, w, m, sub, sb, p, d, A, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub),
      rec1(w, m, ok, a, A, d, room_next(0n, d, p, {==}, rm), px, su, K.p2.fst(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, d, Pa.Sb.in(sb)), n2), S.RFL(), S.RFL()),
      rec2, b, B, d, room_next(0n, d, p, {==}, rm), py, su, K.p2.snd(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, d, Pa.Sb.in(sb)), n2)))

def case_bind(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {KW.Shape.old(k) == 3n : Nat}, +mm: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, h: {Mg.Row.ab.ok(k, mm, a, B) == True{} : Bool}, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +nd: Pa.Needs(Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Join.bind(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, U.U(1n+d)), U.U(1n+d), sub), U.U(k), mm, y, z)>:
  +n2 = need_bind(k, f, St.Ctx.N(c), mm, a, A, B, d, Pa.Sb.in(sb), nd)
  bind_join(c, hc, w, m, k, f, mm, a, sb, d, A, B, y, z, E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, U.U(1n+d)), U.U(1n+d), sub), h,
    walk_two(c, w, m, sub, sb, p, d, A, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub),
      rec1(w, m, ok, a, A, d, room_next(0n, d, p, {==}, rm), px, su, K.p2.fst(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, 1n+d, Pa.Sb.in(sb)), n2), S.RFL(), S.RFL()),
      rec2, b, B, 1n+d, room_next(1n, d, p, {==}, rm), py, su, K.p2.snd(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, 1n+d, Pa.Sb.in(sb)), n2)))

def case_mat(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +mm: U32, +a: U32, +b: U32, +cc: U32, +A: Bk.Term, +B: Bk.Term, h: {Mg.Names.has(St.Ctx.N(c), a) == True{} : Bool}, +px: St.Is(c, w, b, A), +py: St.Is(c, w, cc, B), +nd: Pa.Needs(Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), y, z, E.Join.mat(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), b, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, cc, U.U(d)), U.U(d), sub), a, y, z)>:
  +n2 = Pa.needs2(11n, {==}, St.Ctx.N(c), mm, a, A, B, d, Pa.Sb.in(sb), nd)
  mat_join(c, hc, w, m, mm, a, sb, d, A, B, y, z, E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), b, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, cc, U.U(d)), U.U(d), sub), h,
    walk_two(c, w, m, sub, sb, p, d, A, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), b, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub),
      rec1(w, m, ok, b, A, d, room_next(0n, d, p, {==}, rm), px, su, K.p2.fst(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, d, Pa.Sb.in(sb)), n2), S.RFL(), S.RFL()),
      rec2, cc, B, d, room_next(0n, d, p, {==}, rm), py, su, K.p2.snd(Pa.Needs(A, d, Pa.Sb.in(sb)), Pa.Needs(B, d, Pa.Sb.in(sb)), n2)))

def case_lam(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +mm: U32, +a: U32, +A: Bk.Term, +px: St.Is(c, w, a, A), +nd: Pa.Needs(Mg.Made1(St.Ctx.N(c), 9n, mm, a, A), d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 9n, mm, a, A), y, z, E.Join.one(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(1n+d)), S.RFL(), S.RFL()}, U.U(1n+d), sub), U.U(9n), S.Mask.keep(mm), 1, y, z)>:
  lam_join(c, hc, w, m, mm, a, sb, d, A, y, z, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(1n+d)), S.RFL(), S.RFL()}, U.U(1n+d), sub),
    rec1(w, m, ok, a, A, 1n+d, room_next(1n, d, p, {==}, rm), px, su, Pa.needs1(9n, {==}, St.Ctx.N(c), mm, a, A, d, Pa.Sb.in(sb), nd), S.RFL(), S.RFL()))

def case_one(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {KW.Shape.old(k) == 5n : Nat}, +mm: U32, +a: U32, +A: Bk.Term, +px: St.Is(c, w, a, A), +nd: Pa.Needs(Mg.Made1(St.Ctx.N(c), k, mm, a, A), d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), k, mm, a, A), y, z, E.Join.one(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), U.U(k), 0, 0, y, z)>:
  one_join(c, hc, w, m, k, f, mm, a, sb, d, A, y, z, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub),
    rec1(w, m, ok, a, A, d, room_next(0n, d, p, {==}, rm), px, su, need_one(k, f, St.Ctx.N(c), mm, a, A, d, Pa.Sb.in(sb), nd), S.RFL(), S.RFL()))

def case_suc(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +mm: U32, +a: U32, +b: U32, +A: Bk.Term, h: {Mg.Row.b.ok(14n, a, A) == True{} : Bool}, +px: St.Is(c, w, b, A), +nd: Pa.Needs(Mg.Made1(St.Ctx.N(c), 14n, mm, a, A), d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 14n, mm, a, A), y, z, E.Join.suc(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), b, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), a, y, z)>:
  suc_join(c, hc, w, m, mm, a, sb, d, A, y, z, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), b, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), h,
    rec1(w, m, ok, b, A, d, room_next(0n, d, p, {==}, rm), px, su, (%Pa.loose_sucs(U32.to_nat(a), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), A) : {Nat.is_le(_, Nat.add(d, Pa.Sb.in(sb))) == True{} : Bool}; nd), S.RFL(), S.RFL()))

def case_eql(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +a: U32, +b: U32, +cc: U32, +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +pz: St.Is(c, w, cc, C), +nd: Pa.Needs(Mg.Made3(21n, A, B, C), d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p), rec3: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, Mg.Made3(21n, A, B, C), y, z, E.Join.three(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, U.U(d)), U.U(d), sub), sub, cc, U.U(d)), U.U(d), sub), U.U(21n), 0, y, z)>:
  +n3 = Pa.needs3(21n, {==}, A, B, C, d, Pa.Sb.in(sb), nd)
  three_join(c, hc, w, m, 21n, {==}, {==}, sb, d, A, B, C, y, z, E.Map.go(p, E.Peek.next(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, U.U(d)), U.U(d), sub), sub, cc, U.U(d)), U.U(d), sub),
    walk_three(c, w, m, sub, sb, p, d, A, d, B, E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, U.U(d)), U.U(d), sub),
    walk_two(c, w, m, sub, sb, p, d, A, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub),
      rec1(w, m, ok, a, A, d, room_next(0n, d, p, {==}, rm), px, su, K.p2.fst(Pa.Needs(A, d, Pa.Sb.in(sb)), K.P2(Pa.Needs(B, d, Pa.Sb.in(sb)), Pa.Needs(C, d, Pa.Sb.in(sb))), n3), S.RFL(), S.RFL()),
      rec2, b, B, d, room_next(0n, d, p, {==}, rm), py, su, K.p2.fst(Pa.Needs(B, d, Pa.Sb.in(sb)), Pa.Needs(C, d, Pa.Sb.in(sb)), K.p2.snd(Pa.Needs(A, d, Pa.Sb.in(sb)), K.P2(Pa.Needs(B, d, Pa.Sb.in(sb)), Pa.Needs(C, d, Pa.Sb.in(sb))), n3))),
      rec3, cc, C, room_next(0n, d, p, {==}, rm), pz, su, K.p2.snd(Pa.Needs(B, d, Pa.Sb.in(sb)), Pa.Needs(C, d, Pa.Sb.in(sb)), K.p2.snd(Pa.Needs(A, d, Pa.Sb.in(sb)), K.P2(Pa.Needs(B, d, Pa.Sb.in(sb)), Pa.Needs(C, d, Pa.Sb.in(sb))), n3))))

def case_rwt(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +a: U32, +b: U32, +cc: U32, +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +pz: St.Is(c, w, cc, C), +nd: Pa.Needs(Mg.Made3(7n, A, B, C), d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p), rec3: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, Mg.Made3(7n, A, B, C), y, z, E.Join.three(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, U.U(2n+d)), U.U(2n+d), sub), sub, cc, U.U(d)), U.U(d), sub), U.U(7n), 2, y, z)>:
  +n3 = Pa.needs3(7n, {==}, A, B, C, d, Pa.Sb.in(sb), nd)
  three_join(c, hc, w, m, 7n, {==}, {==}, sb, d, A, B, C, y, z, E.Map.go(p, E.Peek.next(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, U.U(2n+d)), U.U(2n+d), sub), sub, cc, U.U(d)), U.U(d), sub),
    walk_three(c, w, m, sub, sb, p, d, A, 2n+d, B, E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, U.U(2n+d)), U.U(2n+d), sub),
    walk_two(c, w, m, sub, sb, p, d, A, E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub),
      rec1(w, m, ok, a, A, d, room_next(0n, d, p, {==}, rm), px, su, K.p2.fst(Pa.Needs(A, d, Pa.Sb.in(sb)), K.P2(Pa.Needs(B, 2n+d, Pa.Sb.in(sb)), Pa.Needs(C, d, Pa.Sb.in(sb))), n3), S.RFL(), S.RFL()),
      rec2, b, B, 2n+d, room_next(2n, d, p, {==}, rm), py, su, K.p2.fst(Pa.Needs(B, 2n+d, Pa.Sb.in(sb)), Pa.Needs(C, d, Pa.Sb.in(sb)), K.p2.snd(Pa.Needs(A, d, Pa.Sb.in(sb)), K.P2(Pa.Needs(B, 2n+d, Pa.Sb.in(sb)), Pa.Needs(C, d, Pa.Sb.in(sb))), n3))),
      rec3, cc, C, room_next(0n, d, p, {==}, rm), pz, su, K.p2.snd(Pa.Needs(B, 2n+d, Pa.Sb.in(sb)), Pa.Needs(C, d, Pa.Sb.in(sb)), K.p2.snd(Pa.Needs(A, d, Pa.Sb.in(sb)), K.P2(Pa.Needs(B, 2n+d, Pa.Sb.in(sb)), Pa.Needs(C, d, Pa.Sb.in(sb))), n3))))

# The walk of a term
# ------------------

def halted(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -m2: St.M, +la: St.Later<w, m, w, m2>, +sb: Pa.Sb, +d: Nat, +X: Bk.Term, -y: U32, -z: U32, h: Sl.Halted<c, w, m2, S.St.halt(St.st(m2))>) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Out{S.St.halt(St.st(m2)), S.RFL(), y, z}>:
  match h:
    case Sl.Halted{+m3, e, ok, +l2, o}:
      Jo.Mapped{w, m3, S.RFL(), Equal.cong(S.St, E.Out, s => E.Out{s, S.RFL(), y, z}, S.St.halt(St.st(m2)), St.st(m3), e), ok, Sl.later_trans(w, m, w, m2, w, m3, la, l2),
        Jo.Part{Bk.Term.Rfl{}, Sl.is_rfl(c, w), Pa.shape_low(sb, d, X, Bk.Term.Rfl{}, {==}), St.May.dead{o}}}

# no step down is left
def stop(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +X: Bk.Term, -r: E.Peek, -y: U32, -z: U32, l: Pe.Looked<c, w, m, sub, sb, d, X, r>) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(0n, E.Kept{r, y, z}, U.U(d), sub)>:
  match l:
    case Pe.Looked.stay{+m2, +a, +R, e, +ok2, +la, pr, sh, go}:
      %Equal.sym(E.Peek, r, E.Peek.stay(St.st(m2), a), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(0n, E.Kept{_, y, z}, U.U(d), sub)>
      halted(c, w, m, m2, la, sb, d, X, y, z, Sl.halt(c, w, m2, ok2))
    case Pe.Looked.val{+i, +a, +R, e, ev, pr, sh, go}:
      %Equal.sym(E.Peek, r, E.Peek{1n, 0, S.View{St.st(m), 0, i, 0, 0}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(0n, E.Kept{_, y, z}, U.U(d), sub)>
      halted(c, w, m, m, Sl.later_refl(w, m), sb, d, X, y, z, Sl.halt(c, w, m, ok))
    case Pe.Looked.row{+k, +mm, +a, +b, +cc, e, nd}:
      %Equal.sym(E.Peek, r, E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(0n, E.Kept{_, y, z}, U.U(d), sub)>
      halted(c, w, m, m, Sl.later_refl(w, m), sb, d, X, y, z, Sl.halt(c, w, m, ok))

def valued(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +X: Bk.Term, -p: Nat, -y: U32, -z: U32, +i: U32, +a: U32, +R: Bk.Term, ev: {E.Sub.get(sub, i) == a : U32},
  pr: St.Is(c, w, a, R), sh: Pa.Shape<sb, d, X, R>, go: Pa.Good<sb, d, X, R>
) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{1n, 0, S.View{St.st(m), 0, i, 0, 0}}, y, z}, U.U(d), sub)>:
  Jo.Mapped{w, m, a, Equal.cong(U32, E.Out, x => E.Out{St.st(m), x, y, z}, E.Sub.get(sub, i), a, ev), ok, Sl.later_refl(w, m), Jo.Part{R, pr, sh, St.May.yes{go}}}

def two_up(+d: Nat) -> {U32.add(U.U(d), 2) == U.U(2n+d) : U32}:
  Equal.trans(U32, U32.add(U.U(d), 2), U.U(Nat.add(d, 2n)), U.U(2n+d), U.add(d, 2n), Equal.cong(Nat, U32, x => U.U(x), Nat.add(d, 2n), 2n+d, K.add.comm(d, 2n)))

def row_two(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {KW.Shape.old(k) == 2n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +B: Bk.Term, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +eX: {X == Mg.Made2(St.Ctx.N(c), k, mm, a, A, B) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>:
  %Equal.sym(Nat, KW.Shape.old(k), 2n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{_, U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{2n, U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  case_two(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, A, B, px, py, (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd), y, z, rec1, rec2)

def row_bind(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {KW.Shape.old(k) == 3n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +B: Bk.Term, ok2: {Mg.Row.ab.ok(k, mm, a, B) == True{} : Bool}, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +eX: {X == Mg.Made2(St.Ctx.N(c), k, mm, a, A, B) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>:
  %Equal.sym(Nat, KW.Shape.old(k), 3n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{_, U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{3n, U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  case_bind(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, A, B, ok2, px, py, (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd), y, z, rec1, rec2)

def row_lam(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {k == 9n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +px: St.Is(c, w, a, A), +eX: {X == Mg.Made1(St.Ctx.N(c), 9n, mm, a, A) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>:
  %Equal.sym(Nat, k, 9n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(_), U.U(_), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made1(St.Ctx.N(c), 9n, mm, a, A), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{4n, U.U(9n), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  case_lam(c, hc, w, m, ok, sub, sb, d, p, rm, su, mm, a, A, px, (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd), y, z, rec1)

def row_one(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {KW.Shape.old(k) == 5n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +px: St.Is(c, w, a, A), +eX: {X == Mg.Made1(St.Ctx.N(c), k, mm, a, A) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>:
  %Equal.sym(Nat, KW.Shape.old(k), 5n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{_, U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made1(St.Ctx.N(c), k, mm, a, A), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{5n, U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  case_one(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, A, px, (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd), y, z, rec1)

def row_suc(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {k == 14n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, ok2: {Mg.Row.b.ok(14n, a, A) == True{} : Bool}, +px: St.Is(c, w, b, A), +eX: {X == Mg.Made1(St.Ctx.N(c), 14n, mm, a, A) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>:
  %Equal.sym(Nat, k, 14n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(_), U.U(_), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made1(St.Ctx.N(c), 14n, mm, a, A), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{6n, U.U(14n), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  case_suc(c, hc, w, m, ok, sub, sb, d, p, rm, su, mm, a, b, A, ok2, px, (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd), y, z, rec1)

def row_mat(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {k == 11n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +B: Bk.Term, ok2: {Mg.Names.has(St.Ctx.N(c), a) == True{} : Bool}, +px: St.Is(c, w, b, A), +py: St.Is(c, w, cc, B), +eX: {X == Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>:
  %Equal.sym(Nat, k, 11n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(_), U.U(_), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{7n, U.U(11n), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  case_mat(c, hc, w, m, ok, sub, sb, d, p, rm, su, mm, a, b, cc, A, B, ok2, px, py, (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd), y, z, rec1, rec2)

def row_eql(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {k == 21n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +pz: St.Is(c, w, cc, C), +eX: {X == Mg.Made3(21n, A, B, C) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p), rec3: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>:
  %Equal.sym(Nat, k, 21n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(_), U.U(_), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made3(21n, A, B, C), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{8n, U.U(21n), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  case_eql(c, hc, w, m, ok, sub, sb, d, p, rm, su, a, b, cc, A, B, C, px, py, pz, (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd), y, z, rec1, rec2, rec3)

def row_rwt(-c: St.Ctx, hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +p: Nat, +rm: Room(d, 1n+p), +su: Pe.Subs<c, w, sub, sb>, +k: Nat, +f: {k == 7n : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, +X: Bk.Term, +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +px: St.Is(c, w, a, A), +py: St.Is(c, w, b, B), +pz: St.Is(c, w, cc, C), +eX: {X == Mg.Made3(7n, A, B, C) : Bk.Term}, +nd: Pa.Needs(X, d, Pa.Sb.in(sb)), -y: U32, -z: U32, rec1: Walk(c, sub, sb, p), rec2: Walk(c, sub, sb, p), rec3: Walk(c, sub, sb, p)) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>:
  %Equal.sym(Nat, k, 7n, f) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{E.Peek{KW.Shape.old(_), U.U(_), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  %Equal.sym(Bk.Term, X, Mg.Made3(7n, A, B, C), eX) : Jo.Mapped<c, w, m, sb, d, _, y, z, E.Map.go(1n+p, E.Kept{E.Peek{9n, U.U(7n), S.View{St.st(m), mm, a, b, cc}}, y, z}, U.U(d), sub)>
  %Equal.sym(U32, U32.add(U.U(d), 2), U.U(2n+d), two_up(d)) : Jo.Mapped<c, w, m, sb, d, Mg.Made3(7n, A, B, C), y, z, E.Join.three(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Peek.next(E.Map.go(p, E.Kept{E.Peek.of(sub, St.st(m), a, U.U(d)), S.RFL(), S.RFL()}, U.U(d), sub), sub, b, _), _, sub), sub, cc, U.U(d)), U.U(d), sub), 7, 2, y, z)>
  case_rwt(c, hc, w, m, ok, sub, sb, d, p, rm, su, a, b, cc, A, B, C, px, py, pz, (%eX : Pa.Needs(_, d, Pa.Sb.in(sb)); nd), y, z, rec1, rec2, rec3)

# r is the look at X: the walk gives what the map gives for X
def map_go(n: Nat, -c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +d: Nat, +rm: Room(d, n), +X: Bk.Term, -r: E.Peek, -y: U32, -z: U32, l: Pe.Looked<c, w, m, sub, sb, d, X, r>, +su: Pe.Subs<c, w, sub, sb>, +nd: Pa.Needs(X, d, Pa.Sb.in(sb))) -> Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(n, E.Kept{r, y, z}, U.U(d), sub)>:
  match n l:
    case 0n l:
      stop(c, w, m, ok, sub, sb, d, X, r, y, z, l)
    case 1n+p Pe.Looked.stay{+m2, +a, +R, e, ok2, la, pr, sh, go}:
      %Equal.sym(E.Peek, r, E.Peek.stay(St.st(m2), a), e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      Jo.Mapped{w, m2, a, {==}, ok2, la, Jo.Part{R, pr, sh, go}}
    case 1n+p Pe.Looked.val{+i, +a, +R, e, ev, pr, sh, go}:
      %Equal.sym(E.Peek, r, E.Peek{1n, 0, S.View{St.st(m), 0, i, 0, 0}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      valued(c, w, m, ok, sub, sb, d, X, p, y, z, i, a, R, ev, pr, sh, go)
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.two{+A, +B, f, px, py, eX}}:
      %Equal.sym(E.Peek, r, E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_two(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, B, px, py, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.bind{+A, +B, f, px, py, ok2, eX}}:
      %Equal.sym(E.Peek, r, E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_bind(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, B, ok2, px, py, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.lam{+A, f, px, eX}}:
      %Equal.sym(E.Peek, r, E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_lam(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, px, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.one{+A, f, px, eX}}:
      %Equal.sym(E.Peek, r, E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_one(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, px, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.suc{+A, f, px, ok2, eX}}:
      %Equal.sym(E.Peek, r, E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_suc(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, ok2, px, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.mat{+A, +B, f, px, py, ok2, eX}}:
      %Equal.sym(E.Peek, r, E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_mat(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, B, ok2, px, py, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.eql{+A, +B, +C, f, px, py, pz, eX}}:
      %Equal.sym(E.Peek, r, E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_eql(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, B, C, px, py, pz, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)))
    case 1n++p Pe.Looked.row{+k, +mm, +a, +b, +cc, e, Lk.Node.rwt{+A, +B, +C, f, px, py, pz, eX}}:
      %Equal.sym(E.Peek, r, E.Peek{KW.Shape.old(k), U.U(k), S.View{St.st(m), mm, a, b, cc}}, e) : Jo.Mapped<c, w, m, sb, d, X, y, z, E.Map.go(1n+p, E.Kept{_, y, z}, U.U(d), sub)>
      row_rwt(c, hc, w, m, ok, sub, sb, d, p, rm, su, k, f, mm, a, b, cc, X, A, B, C, px, py, pz, eX, nd, y, z,
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)),
        (w2 => m2 => ok2 => t2 => X2 => d2 => r2 => pt2 => su2 => nd2 => y2 => z2 =>
          map_go(p, c, hc, w2, m2, ok2, sub, sb, d2, r2, X2, E.Peek.of(sub, St.st(m2), t2, U.U(d2)), y2, z2, peek_of(c, w2, m2, ok2, t2, X2, d2, room_here(d2, p, r2), pt2, sub, sb, su2, nd2), su2, nd2)))

# The most steps
# --------------

# a number with no last bit is one of a bit less
def less_bits(n: Nat, a: Word(1n+n), h: {Bi.Last(n, a) == False{} : Bool}) -> {N.fits(n, Word.to_nat(1n+n, a)) == True{} : Bool}:
  match n:
    case 0n:
      match a:
        case WCon{b, t}:
          match b t:
            case True{} _:
              Tm.no({N.fits(0n, Word.to_nat(1n, WCon{True{}, t})) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
            case False{} WNil{}:
              {==}
    case 1n++p:
      match a:
        case WCon{+b, +t}:
          %Equal.sym(Nat, Word.to_nat(2n+p, WCon{b, t}), Q.bit(b, Word.to_nat(1n+p, t)), Q.to.bit(1n+p, b, t)) : {N.fits(1n+p, _) == True{} : Bool}
          Q.fits.bit(b, Word.to_nat(1n+p, t), p, less_bits(p, t, h))

def last_pad(n: Nat, w: Word(n)) -> {Bi.Last(n, Word.shr.pad(n, w)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          last_pad(p, t)

def last_shr(x: U32) -> {Bi.ULast(U32.shr(x)) == False{} : Bool}:
  match x:
    case U32{WCon{b, t}}:
      last_pad(31n, t)

def room_if(x: U32, h: {Bi.ULast(x) == False{} : Bool}) -> Room(0n, U32.to_nat(x)):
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
      St.Ran{w2, m2, x, R, Equal.cong(E.Out, S.St & U32, v => E.Out.term(v), o, E.Out{St.st(m2), x, S.RFL(), S.RFL()}, e), ok, la, pr, Jo.old(c, hc, x), f(R, sh), Jo.may_one(m2, Pa.Good<sb, 0n, X, R>, G(R), p => g(R, p), go)}

def map_at(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +n: Nat, +rm: Room(0n, n), +t: U32, +X: Bk.Term, +pt: St.Is(c, w, t, X), +su: Pe.Subs<c, w, sub, sb>, +nd: Pa.Needs(X, 0n, Pa.Sb.in(sb)),
  -P: Bk.Term -> Data, -G: Bk.Term -> Data, f: @+R: Bk.Term -> @s: Pa.Shape<sb, 0n, X, R> -> P(R), g: @+R: Bk.Term -> @s: Pa.Good<sb, 0n, X, R> -> G(R)
) -> St.Ran<c, w, m, E.Out.term(E.Map.go(n, E.Kept{E.Peek.of(sub, St.st(m), t, 0), S.RFL(), S.RFL()}, 0, sub)), P, G>:
  map_term(c, hc, w, m, sb, X, E.Map.go(n, E.Kept{E.Peek.of(sub, St.st(m), t, 0), S.RFL(), S.RFL()}, 0, sub), P, G, f, g,
    map_go(n, c, hc, w, m, ok, sub, sb, 0n, rm, X, E.Peek.of(sub, St.st(m), t, 0), S.RFL(), S.RFL(), peek_of(c, w, m, ok, t, X, 0n, {==}, pt, sub, sb, su, nd), su, nd))

def map_of(-c: St.Ctx, +hc: Jo.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -sub: E.Sub, +sb: Pa.Sb, +t: U32, +X: Bk.Term, +pt: St.Is(c, w, t, X), +su: Pe.Subs<c, w, sub, sb>, +nd: Pa.Needs(X, 0n, Pa.Sb.in(sb)),
  -P: Bk.Term -> Data, -G: Bk.Term -> Data, f: @+R: Bk.Term -> @s: Pa.Shape<sb, 0n, X, R> -> P(R), g: @+R: Bk.Term -> @s: Pa.Good<sb, 0n, X, R> -> G(R)
) -> St.Ran<c, w, m, E.Map.of(sub, St.st(m), t), P, G>:
  map_at(c, hc, w, m, ok, sub, sb, U32.to_nat(U32.shr(U32.or(t, 4294967295))), room_if(U32.shr(U32.or(t, 4294967295)), last_shr(U32.or(t, 4294967295))), t, X, pt, su, nd, P, G, f, g)
