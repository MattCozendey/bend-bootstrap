import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/free.bend as Fr
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Nq
import ../../../Shared/proofs/sums.bend as Us
import ../../../Shared/proofs/nat.bend as Nn
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./check_step.bend as Ch
import ../../../Shared/proofs/u32.bend as U3
import ../../../Shared/proofs/lin.bend as L
import ../../../Theory/proofs/act.bend as Act

# Two parts under a binder
# ========================
#
# Bind.two puts the free variable of the level l in both, or those of l and l + 1. When the results convert,
# so do the parts (Fr.conv_body): no free variable of the level l is in them.
type Twoed<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Cv.Two, -X0: Bk.Term, -Y0: Bk.Term> is Data:
  Twoed{
    -w2: Mg.Rows, m2: St.M, x: U32, y: U32, X: Bk.Term, Y: Bk.Term, e: {r == Cv.Two{St.st(m2), x, y} : Cv.Two}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    px: St.Is(c, w2, x, X), py: St.Is(c, w2, y, Y), tx: Sl.Tight(X), ty: Sl.Tight(Y), qx: St.May<m2, {X == X0 : Bk.Term}>, qy: St.May<m2, {Y == Y0 : Bk.Term}>}

def bind_two(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +b: U32, +d: U32, +e: List<&2, U32>, +B: Bk.Term, +D: Bk.Term, +es: List<&2, Bk.Term>,
  pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D), +pe: Su.Env(c, w, e, es), cb: Su.Covers(B, es), cd: Su.Covers(D, es)
) -> Twoed<c, w, m, Cv.Bind.two(St.st(m), b, d, e), Ev.Term.subst(B, es, 0n), Ev.Term.subst(D, es, 0n)>:
  -t2 = Ev.Term.subst(D, es, 0n)
  -t1 = Ev.Term.subst(B, es, 0n)
  Ch.ran_use(c, w, m, E.Inst.of(St.st(m), b, e), R => Sl.Tight(R), R => {R == t1 : Bk.Term},
    Twoed<c, w, m, Cv.Bind.two(St.st(m), b, d, e), t1, t2>,
    Su.inst(c, w, m, ok, hc, b, e, B, es, pb, pe, cb),
    w1 => m1 => x => X => e1 => ok1 => la1 => px => _ => tx => qx =>
      Ch.ran_use(c, w1, m1, E.Inst.of(St.st(m1), d, e), R => Sl.Tight(R), R => {R == t2 : Bk.Term},
        Twoed<c, w, m, Cv.Bind.two(St.st(m), b, d, e), t1, t2>,
        Su.inst(c, w1, m1, ok1, hc, d, e, D, es, Sl.is_later(c, w, m, w1, m1, la1, d, D, pd), Su.env_later(c, w, m, w1, m1, la1, e, es, pe), cd),
        w2 => m2 => y => Y => e2 => ok2 => la2 => py => _ => ty => qy =>
          (%Equal.sym(S.St & U32, E.Inst.of(St.st(m), b, e), (St.st(m1), x), e1) : Twoed<c, w, m, Cv.Bind.two.a(_, d, e), t1, t2>;
           %Equal.sym(S.St & U32, E.Inst.of(St.st(m1), d, e), (St.st(m2), y), e2) : Twoed<c, w, m, Cv.Bind.two.b(_, x), t1, t2>;
           Twoed{
             w2, m2, x, y, X, Y, {==}, ok2, Sl.later_trans(w, m, w1, m1, w2, m2, la1, la2), Sl.is_later(c, w1, m1, w2, m2, la2, x, X, px), py, tx, ty,
             Sl.may_later(w1, m1, w2, m2, {X == t1 : Bk.Term}, la2, qx), qy})))

# Levels
# ------

def add_nat(+l: U32, +k: Nat) -> {U32.add(l, U32.from_nat(k)) == U32.from_nat(Nat.add(k, U32.to_nat(l))) : U32}:
  %U3.back(l) : {U32.add(_, U32.from_nat(k)) == U32.from_nat(Nat.add(k, U32.to_nat(l))) : U32}
  %K.add.comm(U32.to_nat(l), k) : {U32.add(U32.from_nat(U32.to_nat(l)), U32.from_nat(k)) == U32.from_nat(_) : U32}
  Us.add(U32.to_nat(l), k)

# the level after one more binder
def level_one(+l: U32, h: K.Yes(U32.is_lt(l, S.LEVELS()))) -> {U32.to_nat(U32.add(l, 1)) == 1n+U32.to_nat(l) : Nat}:
  %Equal.sym(U32, U32.add(l, 1), U32.inc(l), U3.add.one(l)) : {U32.to_nat(_) == 1n+U32.to_nat(l) : Nat}
  Nn.inc.to(l, 16777200, h)

def inc_room(+l: U32, h: K.Yes(U32.is_lt(l, S.LEVELS()))) -> K.Yes(U32.is_lt(U32.inc(l), 16777214)):
  Nq.le.lt.trans(U32.inc(l), S.LEVELS(), 16777214, Nn.inc.le(l, S.LEVELS(), h), {==})

def level_two(+l: U32, +h: K.Yes(U32.is_lt(l, S.LEVELS()))) -> {U32.to_nat(U32.add(l, 2)) == 2n+U32.to_nat(l) : Nat}:
  %Equal.sym(U32, U32.add(l, 2), U32.inc(U32.inc(l)), (%U3.back(l) : {U32.add(l, 2) == U32.inc(U32.inc(_)) : U32}; add_nat(l, 2n))) : {U32.to_nat(_) == 2n+U32.to_nat(l) : Nat}
  %Nn.inc.to(l, 16777200, h) : {U32.to_nat(U32.inc(U32.inc(l))) == 1n+_ : Nat}
  Nn.inc.to(U32.inc(l), 16777214, inc_room(l, h))

# a free variable, as the terms of free.bend have it
def is_free_at(-c: St.Ctx, -w: Mg.Rows, +l: U32, +n: Nat, h: K.Yes(U32.is_lt(l, 16777216)), e: {U32.to_nat(l) == n : Nat}) -> St.Is(c, w, S.Ref.free(l), Fr.Term.free(n)):
  %e : St.Is(c, w, S.Ref.free(l), Fr.Term.free(_))
  Sl.is_free(c, w, l, h)

# U and V are B and D with their variables put in, at the level l2
type Opened<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Cv.Two, -l2: U32, -B: Bk.Term, -D: Bk.Term> is Type:
  Opened{
    -w2: Mg.Rows, m2: St.M, x: U32, y: U32, X: Bk.Term, Y: Bk.Term, e: {r == Cv.Two{St.st(m2), x, y} : Cv.Two}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    ox: Ca.One<c, w2, m2, l2, x, X>, oy: Ca.One<c, w2, m2, l2, y, Y>, j: Ca.Mays<m2, TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), B, D>>}

def opened_use(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Cv.Two, -l2: U32, -B: Bk.Term, -D: Bk.Term, -G: Type, t: Opened<c, w, m, r, l2, B, D>,
  k: @-w2: Mg.Rows -> @+m2: St.M -> @+x: U32 -> @+y: U32 -> @+X: Bk.Term -> @+Y: Bk.Term -> @+e: {r == Cv.Two{St.st(m2), x, y} : Cv.Two} -> @+ok: St.Ok<c, w2, m2> -> @+la: St.Later<w, m, w2, m2> ->
    @+ox: Ca.One<c, w2, m2, l2, x, X> -> @+oy: Ca.One<c, w2, m2, l2, y, Y> -> @j: Ca.Mays<m2, TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), B, D>> -> G
) -> G:
  match t:
    case Opened{w2, +m2, +x, +y, +X, +Y, +e, +ok, +la, +ox, +oy, j}:
      k(w2, m2, x, y, X, Y, e, ok, la, ox, oy, j)

def below_eq(-l: Nat, -X: Bk.Term, -X0: Bk.Term, e: {X == X0 : Bk.Term}, h: K.Yes(Mg.Term.below(X0, l))) -> K.Yes(Mg.Term.below(X, l)):
  %Equal.sym(Bk.Term, X, X0, e) : K.Yes(Mg.Term.below(_, l))
  h
def below_part(+X: Bk.Term, +l: Nat, +d: Nat, h: K.Yes(Mg.Term.below(X, l))) -> K.Yes(Mg.Term.below(X, Nat.add(d, l))):
  Fr.below_up(X, l, Nat.add(d, l), L.le.up(d, l), h)

def twoed_use(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Cv.Two, -X0: Bk.Term, -Y0: Bk.Term, -G: Type, t: Twoed<c, w, m, r, X0, Y0>,
  k: @-w2: Mg.Rows -> @+m2: St.M -> @+x: U32 -> @+y: U32 -> @+X: Bk.Term -> @+Y: Bk.Term -> @+e: {r == Cv.Two{St.st(m2), x, y} : Cv.Two} -> @+ok: St.Ok<c, w2, m2> -> @+la: St.Later<w, m, w2, m2> ->
    @+px: St.Is(c, w2, x, X) -> @+py: St.Is(c, w2, y, Y) -> @+tx: Sl.Tight(X) -> @+ty: Sl.Tight(Y) -> @+qx: St.May<m2, {X == X0 : Bk.Term}> -> @+qy: St.May<m2, {Y == Y0 : Bk.Term}> -> G
) -> G:
  match t:
    case Twoed{w2, +m2, +x, +y, +X, +Y, +e, +ok, +la, +px, +py, +tx, +ty, +qx, +qy}:
      k(w2, m2, x, y, X, Y, e, ok, la, px, py, tx, ty, qx, qy)

def conv_eq(-ds: List<&2, Bk.Def>, -X: Bk.Term, -Y: Bk.Term, -X0: Bk.Term, -Y0: Bk.Term, ex: {X == X0 : Bk.Term}, ey: {Y == Y0 : Bk.Term}, x: TD.ConvD<ds, X, Y>) -> TD.ConvD<ds, X0, Y0>:
  %ex : TD.ConvD<ds, _, Y0>
  %ey : TD.ConvD<ds, X, _>
  x

def Low(X: Bk.Term, l: U32) -> Data:
  K.Yes(Mg.Term.below(X, U32.to_nat(l)))

# what Bind.two gives, seen at the level l2
def opened(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Cv.Two, +l: U32, +l2: U32, +B: Bk.Term, +D: Bk.Term, +es: List<&2, Bk.Term>,
  +bb: St.May<m, Low(B, l)>, +bd: St.May<m, Low(D, l)>, lob: Low(B, l) -> Low(Ev.Term.subst(B, es, 0n), l2), lod: Low(D, l) -> Low(Ev.Term.subst(D, es, 0n), l2),
  body: Low(B, l) -> Low(D, l) -> TD.ConvD<St.Ctx.ds(c), Ev.Term.subst(B, es, 0n), Ev.Term.subst(D, es, 0n)> -> TD.ConvD<St.Ctx.ds(c), B, D>,
  t: Twoed<c, w, m, r, Ev.Term.subst(B, es, 0n), Ev.Term.subst(D, es, 0n)>
) -> Opened<c, w, m, r, l2, B, D>:
  -t2 = Ev.Term.subst(B, es, 0n)
  -t1 = Ev.Term.subst(D, es, 0n)
  twoed_use(c, w, m, r, t2, t1, Opened<c, w, m, r, l2, B, D>, t,
    w2 => m2 => x => y => X => Y => e => ok => la => px => py => tx => ty => qx => qy =>
      Opened{w2, m2, x, y, X, Y, e, ok, la,
        Ca.One{px, tx, Ca.may_zip(m2, Low(B, l), {X == t2 : Bk.Term}, Low(X, l2), Sl.may_later(w, m, w2, m2, Low(B, l), la, bb), qx,
          h => q => below_eq(U32.to_nat(l2), X, t2, q, lob(h)))},
        Ca.One{py, ty, Ca.may_zip(m2, Low(D, l), {Y == t1 : Bk.Term}, Low(Y, l2), Sl.may_later(w, m, w2, m2, Low(D, l), la, bd), qy,
          h => q => below_eq(U32.to_nat(l2), Y, t1, q, lod(h)))},
        Ca.mays_app(m2, {Y == t1 : Bk.Term}, TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), B, D>,
          Ca.mays_app(m2, {X == t2 : Bk.Term}, {Y == t1 : Bk.Term} -> TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), B, D>,
            Ca.mays_app(m2, Low(D, l), {X == t2 : Bk.Term} -> {Y == t1 : Bk.Term} -> TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), B, D>,
              Ca.mays_app(m2, Low(B, l), Low(D, l) -> {X == t2 : Bk.Term} -> {Y == t1 : Bk.Term} -> TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), B, D>,
                Ca.Mays.yes{hb => hd => ex => ey => z => body(hb, hd, conv_eq(St.Ctx.ds(c), X, Y, t2, t1, ex, ey, z))},
                Sl.may_later(w, m, w2, m2, Low(B, l), la, bb)),
              Sl.may_later(w, m, w2, m2, Low(D, l), la, bd)),
            qx), qy)})

# one variable
def low_one(+X: Bk.Term, +l: U32, +h: K.Yes(U32.is_lt(l, S.LEVELS())), b: Low(X, l)) -> Low(Ev.Term.subst(X, Con{Fr.Term.free(U32.to_nat(l)), Nil{}}, 0n), U32.add(l, 1)):
  +n = U32.to_nat(l)
  %Equal.sym(Nat, U32.to_nat(U32.add(l, 1)), 1n+n, level_one(l, h)) : K.Yes(Mg.Term.below(Ev.Term.subst(X, Con{Fr.Term.free(n), Nil{}}, 0n), _))
  Fr.below_inst(X, Fr.Term.free(n), 1n+n, below_part(X, n, 1n, b), Fr.below_free(n))

def open_one(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +h: K.Yes(U32.is_lt(l, S.LEVELS())), +b: U32, +d: U32, +B: Bk.Term, +D: Bk.Term,
  pb: St.Is(c, w, b, B), pd: St.Is(c, w, d, D), cb: K.Yes(Nat.is_le(Mg.Term.loose(B), 1n)), cd: K.Yes(Nat.is_le(Mg.Term.loose(D), 1n)),
  +bb: St.May<m, Low(B, l)>, +bd: St.May<m, Low(D, l)>
) -> Opened<c, w, m, Cv.Bind.two(St.st(m), b, d, [S.Ref.free(l)]), U32.add(l, 1), B, D>:
  +n = U32.to_nat(l)
  +t1 = Fr.Term.free(n)
  -t2 = Act.Term.bound(Ev.Term.inst(B, t1), n, 1n, 0n)
  +es: List<&2, Bk.Term> = Con{t1, Nil{}}
  opened(c, w, m, Cv.Bind.two(St.st(m), b, d, [S.Ref.free(l)]), l, U32.add(l, 1), B, D, es, bb, bd, low_one(B, l, h), low_one(D, l, h),
    hb => hd => z => (%Equal.sym(Bk.Term, B, t2, Fr.undo(B, n, hb)) : TD.ConvD<St.Ctx.ds(c), _, D>; %Equal.sym(Bk.Term, D, Act.Term.bound(Ev.Term.inst(D, t1), n, 1n, 0n), Fr.undo(D, n, hd)) : TD.ConvD<St.Ctx.ds(c), t2, _>; Fr.conv_bound(St.Ctx.ds(c), Ev.Term.inst(B, t1), Ev.Term.inst(D, t1), z, Ch.solid(c, ba), n, 1n, 0n)),
    bind_two(c, w, m, ok, hc, b, d, [S.Ref.free(l)], B, D, es, pb, pd,
      Su.Both{Su.Both{is_free_at(c, w, l, n, Nq.lt.trans(l, S.LEVELS(), 16777216, h, {==}), {==}), {==}}, Unit{}}, cb, cd))

# two variables, the inner one with the higher level
def low_two(+X: Bk.Term, +l: U32, +h: K.Yes(U32.is_lt(l, S.LEVELS())), b: Low(X, l)) -> Low(Ev.Term.subst(X, Con{Fr.Term.free(1n+U32.to_nat(l)), Con{Fr.Term.free(U32.to_nat(l)), Nil{}}}, 0n), U32.add(l, 2)):
  +n = U32.to_nat(l)
  +t1 = Fr.Term.free(n)
  %Equal.sym(Nat, U32.to_nat(U32.add(l, 2)), 2n+n, level_two(l, h)) : K.Yes(Mg.Term.below(Ev.Term.subst(X, Con{Fr.Term.free(1n+n), Con{t1, Nil{}}}, 0n), _))
  Fr.below_subst(X, Con{Fr.Term.free(1n+n), Con{t1, Nil{}}}, 2n+n, 0n, below_part(X, n, 2n, b),
    K.and.i(Mg.Term.below(Fr.Term.free(1n+n), 2n+n), Bool.and(Mg.Term.below(t1, 2n+n), True{}), Fr.below_free(1n+n),
      K.and.i(Mg.Term.below(t1, 2n+n), True{}, Fr.below_up(t1, 1n+n, 2n+n, L.le.up(1n, n), Fr.below_free(n)), {==})))
