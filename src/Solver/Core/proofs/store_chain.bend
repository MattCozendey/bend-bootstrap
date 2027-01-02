import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_rows.bend as R
import ../../../Shared/proofs/split.bend as By

# The chains of the finder
# ========================

# Equal rows
# ----------

def or_low(w: Nat, x: Word(w), y: Word(w), h: K.Yes(B.Low(0n, w, Word.or(w, x, y)))) -> K.P2(K.Yes(B.Low(0n, w, x)), K.Yes(B.Low(0n, w, y))):
  match w x y:
    case 0n WNil{} WNil{}:
      ({==}, {==})
    case 1n+p WCon{False{}, t} WCon{False{}, u}:
      or_low(p, t, u, h)
    case 1n++p WCon{True{}, +t} WCon{+c, +u}:
      K.ff(K.P2(K.Yes(B.Low(0n, 1n+p, x)), K.Yes(B.Low(0n, 1n+p, y))), h)
    case 1n++p WCon{False{}, +t} WCon{True{}, +u}:
      K.ff(K.P2(K.Yes(B.Low(0n, 1n+p, x)), K.Yes(B.Low(0n, 1n+p, y))), h)

def xor_low(w: Nat, x: Word(w), y: Word(w), h: K.Yes(B.Low(0n, w, Word.xor(w, x, y)))) -> {x == y : Word(w)}:
  match w x y:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{False{}, +t} WCon{False{}, +u}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, t, u, xor_low(p, t, u, h))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, t, u, xor_low(p, t, u, h))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u}:
      K.ff({x == y : Word(1n+p)}, h)
    case 1n++p WCon{False{}, +t} WCon{True{}, +u}:
      K.ff({x == y : Word(1n+p)}, h)

def or_zero(x: U32, y: U32, h: K.Yes(B.Fits(0n, U32.or(x, y)))) -> K.P2(K.Yes(B.Fits(0n, x)), K.Yes(B.Fits(0n, y))):
  match x y:
    case U32{x} U32{y}:
      or_low(32n, x, y, h)

def xor_zero(x: U32, y: U32, h: K.Yes(B.Fits(0n, U32.xor(x, y)))) -> {x == y : U32}:
  match x y:
    case U32{+x} U32{+y}:
      %xor_low(32n, x, y, h) : {U32{x} == U32{_} : U32}
      {==}

def zero_fits(x: U32, h: K.Yes(U32.is_zero(x))) -> K.Yes(B.Fits(0n, x)):
  %Equal.sym(U32, x, 0, Q.eq.of(x, 0, h)) : K.Yes(B.Fits(0n, _))
  {==}

def row_is(
  +m: U32, +a: U32, +b: U32, +c: U32, +m2: U32, +a2: U32, +b2: U32, +c2: U32, h: K.Yes(S.Row.is(m, a, b, c, m2, a2, b2, c2)), -i: U32
) -> {Mg.Ent{i, m2, a2, b2, c2} == Mg.Ent{i, m, a, b, c} : Mg.Ent}:
  -t3: Mg.Ent = Mg.Ent{i, m, a, b, c}
  -t2 = K.Yes(B.Fits(0n, U32.or(U32.xor(b, b2), U32.xor(c, c2))))
  -t1 = K.Yes(B.Fits(0n, U32.or(U32.xor(m, m2), U32.xor(a, a2))))
  +p = or_zero(U32.or(U32.xor(m, m2), U32.xor(a, a2)), U32.or(U32.xor(b, b2), U32.xor(c, c2)), zero_fits(U32.or(U32.or(U32.xor(m, m2), U32.xor(a, a2)), U32.or(U32.xor(b, b2), U32.xor(c, c2))), h))
  +q = or_zero(U32.xor(m, m2), U32.xor(a, a2), K.p2.fst(t1, t2, p))
  +r = or_zero(U32.xor(b, b2), U32.xor(c, c2), K.p2.snd(t1, t2, p))
  %xor_zero(m, m2, K.p2.fst(K.Yes(B.Fits(0n, U32.xor(m, m2))), K.Yes(B.Fits(0n, U32.xor(a, a2))), q)) : {Mg.Ent{i, _, a2, b2, c2} == t3 : Mg.Ent}
  %xor_zero(a, a2, K.p2.snd(K.Yes(B.Fits(0n, U32.xor(m, m2))), K.Yes(B.Fits(0n, U32.xor(a, a2))), q)) : {Mg.Ent{i, m, _, b2, c2} == t3 : Mg.Ent}
  %xor_zero(b, b2, K.p2.fst(K.Yes(B.Fits(0n, U32.xor(b, b2))), K.Yes(B.Fits(0n, U32.xor(c, c2))), r)) : {Mg.Ent{i, m, a, _, c2} == t3 : Mg.Ent}
  %xor_zero(c, c2, K.p2.snd(K.Yes(B.Fits(0n, U32.xor(b, b2))), K.Yes(B.Fits(0n, U32.xor(c, c2))), r)) : {Mg.Ent{i, m, a, b, _} == t3 : Mg.Ent}
  {==}

# A walk
# ------

# i is 0, or the number of a term that has the row m, a, b, c
type Got<-k: Bool, -w: Mg.Rows, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Got.none{e: K.Yes(U32.is_zero(i))}
  Got.some{
    nz: K.No(U32.is_zero(i)), in: Mg.In<w, Mg.Ent{Mg.Idx(i), m, a, b, c}>, km: {U32.shrn(m, 27n) == S.Ref.kind(i) : U32},
    lm: {S.Ref.loose(i) == U32.min(S.Mask.loose(m), 3) : U32}, nw: K.Yes(St.New.ok(i, a, b, c)), ol: K.Yes(Bool.or(k, Bool.not(Mg.Ref.is_new(i))))}

def GotE(-k: Bool, -w: Mg.Rows, -i: U32, e: Mg.Ent) -> Data:
  match e:
    case Mg.Ent{_, m, a, b, c}:
      Got<k, w, i, m, a, b, c>

type WalkOk<-k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -x: S.Walk, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  WalkOk.go{i: U32, e: {x == S.Walk{Ar.arr(S.Row, rows), i, False{}} : S.Walk}, nz: K.No(U32.is_zero(i)), p: St.Num<k, w, i>}
  WalkOk.end{i: U32, e: {x == S.Walk{Ar.arr(S.Row, rows), i, True{}} : S.Walk}, q: Got<k, w, i, m, a, b, c>}

type HitOk<-k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -x: S.Hit, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  HitOk{i: U32, e: {x == S.Hit{Ar.arr(S.Row, rows), i} : S.Hit}, q: Got<k, w, i, m, a, b, c>}

def find_ok(
  -k: Bool, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), n: Nat, -x: S.Walk, +m: U32, +a: U32, +b: U32, +c: U32, h: WalkOk<k, w, rows, x, m, a, b, c>
) -> HitOk<k, w, rows, S.Chain.find(n, x, m, a, b, c), m, a, b, c>:
  match n h:
    case 0n WalkOk.go{i, e, _, _}:
      %Equal.sym(S.Walk, x, S.Walk{Ar.arr(S.Row, rows), i, False{}}, e) : HitOk<k, w, rows, S.Chain.find(0n, _, m, a, b, c), m, a, b, c>
      HitOk{0, {==}, Got.none{{==}}}
    case 0n WalkOk.end{i, e, _}:
      %Equal.sym(S.Walk, x, S.Walk{Ar.arr(S.Row, rows), i, True{}}, e) : HitOk<k, w, rows, S.Chain.find(0n, _, m, a, b, c), m, a, b, c>
      HitOk{0, {==}, Got.none{{==}}}
    case 1n+p WalkOk.end{+i, e, q}:
      %Equal.sym(S.Walk, x, S.Walk{Ar.arr(S.Row, rows), i, True{}}, e) : HitOk<k, w, rows, S.Chain.find(1n+p, _, m, a, b, c), m, a, b, c>
      HitOk{i, {==}, q}
    case 1n++p WalkOk.go{+i, e, +nz, h2}:
      -t3 = P.At(S.Row, rows, S.Ref.at(i))
      -t1 = Ar.arr(S.Row, rows)
      -t2 = S.Walk.next(Array.get(S.Row, t1, S.Ref.at(i)), i, m, a, b, c)
      %Equal.sym(S.Walk, x, S.Walk{t1, i, False{}}, e) : HitOk<k, w, rows, S.Chain.find(1n+p, _, m, a, b, c), m, a, b, c>
      find_ok(k, w, rows, M, ok, p, t2, m, a, b, c, {\{St.Num.none: e3 => K.ff(WalkOk<k, w, rows, t2, m, a, b, c>, (%nz : {_ == True{} : Bool}; e3)); \{St.Num.some: +m2 => +a2 => +b2 => +c2 => _ => +in => +km => +lm => +nw => +ol => (%Equal.sym(Array<S.Row> & S.Row, Array.get(S.Row, t1, S.Ref.at(i)), (t1, t3), P.get_is(S.Row, rows, S.Ref.at(i))) : WalkOk<k, w, rows, S.Walk.next(_, i, m, a, b, c), m, a, b, c>; {\{R.Whole: +next => e2 => _ => nx => _ => _ => (%Equal.sym(S.Row, t3, S.Row{m2, a2, b2, c2, next}, (%Mg.at_idx(i) : {P.At(S.Row, rows, _) == S.Row{m2, a2, b2, c2, next} : S.Row}; e2)) : WalkOk<k, w, rows, S.Walk.next((t1, _), i, m, a, b, c), m, a, b, c>; By.bool.of(S.Row.is(m, a, b, c, m2, a2, b2, c2), hit => WalkOk<k, w, rows, S.Walk{t1, Bool.pick(U32, hit, i, next), Bool.or(hit, U32.is_zero(next))}, m, a, b, c>, +eh => (+t4 = row_is(m, a, b, c, m2, a2, b2, c2, eh, 0); By.bool.of(U32.is_zero(next), z => WalkOk<k, w, rows, S.Walk{t1, Bool.pick(U32, True{}, i, next), Bool.or(True{}, z)}, m, a, b, c>, ez => WalkOk.end{i, {==}, (%t4 : GotE(k, w, i, _); Got.some{nz, in, km, lm, nw, ol})}, ez => WalkOk.end{i, {==}, (%t4 : GotE(k, w, i, _); Got.some{nz, in, km, lm, nw, ol})})), eh => By.bool.of(U32.is_zero(next), z => WalkOk<k, w, rows, S.Walk{t1, Bool.pick(U32, False{}, i, next), Bool.or(False{}, z)}, m, a, b, c>, ez => WalkOk.end{next, {==}, Got.none{ez}}, ez => WalkOk.go{next, {==}, ez, nx}))); \{}} : @v2: R.Whole<k, w, rows, Mg.Idx(i), m2, a2, b2, c2> -> WalkOk<k, w, rows, S.Walk.next((t1, t3), i, m, a, b, c), m, a, b, c>}(R.whole(k, M, w, w, rows, Mg.Idx(i), m2, a2, b2, c2, in, ok))); \{}}} : @p2: St.Num<k, w, i> -> WalkOk<k, w, rows, t2, m, a, b, c>}(h2))

def from_ok(
  -k: Bool, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(k, M, w, w, rows), +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, p: St.Num<k, w, i>
) -> HitOk<k, w, rows, S.Chain.from(Ar.arr(S.Row, rows), i, m, a, b, c), m, a, b, c>:
  find_ok(k, w, rows, M, ok, S.Steps.of(i), S.Walk{Ar.arr(S.Row, rows), i, U32.is_zero(i)}, m, a, b, c, By.bool.of(U32.is_zero(i), z => WalkOk<k, w, rows, S.Walk{Ar.arr(S.Row, rows), i, z}, m, a, b, c>, ez => WalkOk.end{i, {==}, Got.none{ez}}, ez => WalkOk.go{i, {==}, ez, p}))

def head_num(-k: Bool, -w: Mg.Rows, +g: U32, -x: S.Head, h: St.HeadOk<k, w, g, x>) -> St.Num<k, w, S.Head.ref(x, g)>:
  match h:
    case St.HeadOk.old{+g2, +r, e, lt}:
      %Equal.sym(S.Head, x, S.Head{g2, r}, e) : St.Num<k, w, S.Head.ref(_, g)>
      %Equal.sym(U32, S.Head.ref(S.Head{g2, r}, g), 0, (%Equal.sym(Bool, U32.is_eq(g, g2), False{}, By.bool.of(U32.is_eq(g, g2), b => K.No(b), e2 => K.ff(K.No(True{}), (%K.lt.ne(U32.to_nat(g2), U32.to_nat(g), lt) : {_ == True{} : Bool}; (%Q.eq.of(g, g2, e2) : K.Yes(Nat.is_eq(U32.to_nat(_), U32.to_nat(g))); K.eq.refl(U32.to_nat(g))))), e2 => {==})) : {Bool.pick(U32, _, r, 0) == 0 : U32}; {==})) : St.Num<k, w, _>
      St.Num.none{{==}}
    case St.HeadOk.now{+r, e, p}:
      %Equal.sym(S.Head, x, S.Head{g, r}, e) : St.Num<k, w, S.Head.ref(_, g)>
      %Equal.sym(U32, S.Head.ref(S.Head{g, r}, g), r, {\{U32: +x2 => (%Equal.sym(Bool, U32.is_eq(U32{x2}, U32{x2}), True{}, Q.eq.same(U32{x2})) : {Bool.pick(U32, _, r, 0) == r : U32}; {==}); \{}} : @g3: U32 -> {S.Head.ref(S.Head{g3, r}, g3) == r : U32}}(g)) : St.Num<k, w, _>
      p
