import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_rows.bend as R

# The chains of the finder
# ========================

# Equal rows
# ----------

def or_low(w: Nat, x: Word(w), y: Word(w), h: {B.Low(0n, w, Word.or(w, x, y)) == True{} : Bool}) -> K.P2({B.Low(0n, w, x) == True{} : Bool}, {B.Low(0n, w, y) == True{} : Bool}):
  match w x y:
    case 0n WNil{} WNil{}:
      ({==}, {==})
    case 1n+p WCon{False{}, t} WCon{False{}, u}:
      or_low(p, t, u, h)
    case 1n++p WCon{True{}, +t} WCon{+c, +u}:
      Ar.no(K.P2({B.Low(0n, 1n+p, WCon{True{}, t}) == True{} : Bool}, {B.Low(0n, 1n+p, WCon{c, u}) == True{} : Bool}), h)
    case 1n++p WCon{False{}, +t} WCon{True{}, +u}:
      Ar.no(K.P2({B.Low(0n, 1n+p, WCon{False{}, t}) == True{} : Bool}, {B.Low(0n, 1n+p, WCon{True{}, u}) == True{} : Bool}), h)

def xor_low(w: Nat, x: Word(w), y: Word(w), h: {B.Low(0n, w, Word.xor(w, x, y)) == True{} : Bool}) -> {x == y : Word(w)}:
  match w x y:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{False{}, +t} WCon{False{}, +u}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, t, u, xor_low(p, t, u, h))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, t, u, xor_low(p, t, u, h))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u}:
      Ar.no({WCon{True{}, t} == WCon{False{}, u} : Word(1n+p)}, h)
    case 1n++p WCon{False{}, +t} WCon{True{}, +u}:
      Ar.no({WCon{False{}, t} == WCon{True{}, u} : Word(1n+p)}, h)

def or_zero(x: U32, y: U32, h: {B.Fits(0n, U32.or(x, y)) == True{} : Bool}) -> K.P2({B.Fits(0n, x) == True{} : Bool}, {B.Fits(0n, y) == True{} : Bool}):
  match x y:
    case U32{x} U32{y}:
      or_low(32n, x, y, h)

def xor_zero(x: U32, y: U32, h: {B.Fits(0n, U32.xor(x, y)) == True{} : Bool}) -> {x == y : U32}:
  match x y:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, z => U32{z}, x, y, xor_low(32n, x, y, h))

def zero_fits(x: U32, h: {U32.is_zero(x) == True{} : Bool}) -> {B.Fits(0n, x) == True{} : Bool}:
  %Equal.sym(U32, x, 0, U.zero.eq(x, h)) : {B.Fits(0n, _) == True{} : Bool}
  {==}

def row_is(
  +m: U32, +a: U32, +b: U32, +c: U32, +m2: U32, +a2: U32, +b2: U32, +c2: U32, h: {S.Row.is(m, a, b, c, m2, a2, b2, c2) == True{} : Bool}, -i: U32
) -> {Mg.Ent{i, m2, a2, b2, c2} == Mg.Ent{i, m, a, b, c} : Mg.Ent}:
  +p = or_zero(U32.or(U32.xor(m, m2), U32.xor(a, a2)), U32.or(U32.xor(b, b2), U32.xor(c, c2)), zero_fits(U32.or(U32.or(U32.xor(m, m2), U32.xor(a, a2)), U32.or(U32.xor(b, b2), U32.xor(c, c2))), h))
  +q = or_zero(U32.xor(m, m2), U32.xor(a, a2), K.p2.fst({B.Fits(0n, U32.or(U32.xor(m, m2), U32.xor(a, a2))) == True{} : Bool}, {B.Fits(0n, U32.or(U32.xor(b, b2), U32.xor(c, c2))) == True{} : Bool}, p))
  +r = or_zero(U32.xor(b, b2), U32.xor(c, c2), K.p2.snd({B.Fits(0n, U32.or(U32.xor(m, m2), U32.xor(a, a2))) == True{} : Bool}, {B.Fits(0n, U32.or(U32.xor(b, b2), U32.xor(c, c2))) == True{} : Bool}, p))
  %xor_zero(m, m2, K.p2.fst({B.Fits(0n, U32.xor(m, m2)) == True{} : Bool}, {B.Fits(0n, U32.xor(a, a2)) == True{} : Bool}, q)) : {Mg.Ent{i, _, a2, b2, c2} == Mg.Ent{i, m, a, b, c} : Mg.Ent}
  %xor_zero(a, a2, K.p2.snd({B.Fits(0n, U32.xor(m, m2)) == True{} : Bool}, {B.Fits(0n, U32.xor(a, a2)) == True{} : Bool}, q)) : {Mg.Ent{i, m, _, b2, c2} == Mg.Ent{i, m, a, b, c} : Mg.Ent}
  %xor_zero(b, b2, K.p2.fst({B.Fits(0n, U32.xor(b, b2)) == True{} : Bool}, {B.Fits(0n, U32.xor(c, c2)) == True{} : Bool}, r)) : {Mg.Ent{i, m, a, _, c2} == Mg.Ent{i, m, a, b, c} : Mg.Ent}
  %xor_zero(c, c2, K.p2.snd({B.Fits(0n, U32.xor(b, b2)) == True{} : Bool}, {B.Fits(0n, U32.xor(c, c2)) == True{} : Bool}, r)) : {Mg.Ent{i, m, a, b, _} == Mg.Ent{i, m, a, b, c} : Mg.Ent}
  {==}

# A walk
# ------

# i is 0, or the number of a term that has the row m, a, b, c
type Got<-k: Bool, -w: Mg.Rows, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Got.none{e: {U32.is_zero(i) == True{} : Bool}}
  Got.some{
    nz: {U32.is_zero(i) == False{} : Bool}, in: Mg.In<w, Mg.Ent{Mg.Idx(i), m, a, b, c}>, km: {U32.shrn(m, 27n) == S.Ref.kind(i) : U32},
    lm: {S.Ref.loose(i) == U32.min(S.Mask.loose(m), 3) : U32}, nw: {St.New.ok(i, a, b, c) == True{} : Bool}, ol: {Bool.or(k, Bool.not(Mg.Ref.is_new(i))) == True{} : Bool}}

def GotE(-k: Bool, -w: Mg.Rows, -i: U32, e: Mg.Ent) -> Data:
  match e:
    case Mg.Ent{_, m, a, b, c}:
      Got<k, w, i, m, a, b, c>

type WalkOk<-k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -x: S.Walk, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  WalkOk.go{i: U32, e: {x == S.Walk{Ar.arr(S.Row, rows), i, False{}} : S.Walk}, nz: {U32.is_zero(i) == False{} : Bool}, p: St.Num<k, w, i>}
  WalkOk.end{i: U32, e: {x == S.Walk{Ar.arr(S.Row, rows), i, True{}} : S.Walk}, q: Got<k, w, i, m, a, b, c>}

# hit: the row of i has these parts. z: its chain ends there
def next_if(
  -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +m2: U32, +a2: U32, +b2: U32, +c2: U32, +next: U32,
  hit: Bool, eh: {S.Row.is(m, a, b, c, m2, a2, b2, c2) == hit : Bool}, z: Bool, ez: {U32.is_zero(next) == z : Bool},
  g: Got<k, w, i, m2, a2, b2, c2>, nx: St.Num<k, w, next>
) -> WalkOk<k, w, rows, S.Walk{Ar.arr(S.Row, rows), Bool.pick(U32, hit, i, next), Bool.or(hit, z)}, m, a, b, c>:
  match hit z:
    case True{} _:
      WalkOk.end{i, {==}, (%row_is(m, a, b, c, m2, a2, b2, c2, eh, 0) : GotE(k, w, i, _); g)}
    case False{} True{}:
      WalkOk.end{next, {==}, Got.none{ez}}
    case False{} False{}:
      WalkOk.go{next, {==}, ez, nx}

def next_whole(
  -k: Bool, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +m2: U32, +a2: U32, +b2: U32, +c2: U32,
  g: Got<k, w, i, m2, a2, b2, c2>, v: R.Whole<k, w, rows, Mg.Idx(i), m2, a2, b2, c2>
) -> WalkOk<k, w, rows, S.Walk.next((Ar.arr(S.Row, rows), P.At(S.Row, rows, S.Ref.at(i))), i, m, a, b, c), m, a, b, c>:
  match v:
    case R.Whole{+next, e, op, nx, _, _}:
      %Equal.sym(S.Row, P.At(S.Row, rows, S.Ref.at(i)), S.Row{m2, a2, b2, c2, next}, (%Mg.at_idx(i) : {P.At(S.Row, rows, _) == S.Row{m2, a2, b2, c2, next} : S.Row}; e)) : WalkOk<k, w, rows, S.Walk.next((Ar.arr(S.Row, rows), _), i, m, a, b, c), m, a, b, c>
      next_if(k, w, rows, i, m, a, b, c, m2, a2, b2, c2, next, S.Row.is(m, a, b, c, m2, a2, b2, c2), {==}, U32.is_zero(next), {==}, g, nx)

def next_ok(
  -k: Bool, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(k, M, w, w, rows), +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, nz: {U32.is_zero(i) == False{} : Bool}, p: St.Num<k, w, i>
) -> WalkOk<k, w, rows, S.Walk.next(Array.get(S.Row, Ar.arr(S.Row, rows), S.Ref.at(i)), i, m, a, b, c), m, a, b, c>:
  match p:
    case St.Num.none{e}:
      Ar.no(WalkOk<k, w, rows, S.Walk.next(Array.get(S.Row, Ar.arr(S.Row, rows), S.Ref.at(i)), i, m, a, b, c), m, a, b, c>,
        Equal.trans(Bool, False{}, U32.is_zero(i), True{}, Equal.sym(Bool, U32.is_zero(i), False{}, nz), e))
    case St.Num.some{+m2, +a2, +b2, +c2, nz2, +in, km, lm, nw, ol}:
      %Equal.sym(Array<S.Row> & S.Row, Array.get(S.Row, Ar.arr(S.Row, rows), S.Ref.at(i)), (Ar.arr(S.Row, rows), P.At(S.Row, rows, S.Ref.at(i))), P.get_is(S.Row, rows, S.Ref.at(i))) : WalkOk<k, w, rows, S.Walk.next(_, i, m, a, b, c), m, a, b, c>
      next_whole(k, w, rows, i, m, a, b, c, m2, a2, b2, c2, Got.some{nz, in, km, lm, nw, ol}, R.whole(k, M, w, w, rows, Mg.Idx(i), m2, a2, b2, c2, in, ok))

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
    case 1n++p WalkOk.go{+i, e, nz, h2}:
      %Equal.sym(S.Walk, x, S.Walk{Ar.arr(S.Row, rows), i, False{}}, e) : HitOk<k, w, rows, S.Chain.find(1n+p, _, m, a, b, c), m, a, b, c>
      find_ok(k, w, rows, M, ok, p, S.Walk.next(Array.get(S.Row, Ar.arr(S.Row, rows), S.Ref.at(i)), i, m, a, b, c), m, a, b, c, next_ok(k, w, rows, M, ok, i, m, a, b, c, nz, h2))

def start_if(
  -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, +i: U32, -m: U32, -a: U32, -b: U32, -c: U32, z: Bool, ez: {U32.is_zero(i) == z : Bool}, p: St.Num<k, w, i>
) -> WalkOk<k, w, rows, S.Walk{Ar.arr(S.Row, rows), i, z}, m, a, b, c>:
  match z:
    case True{}:
      WalkOk.end{i, {==}, Got.none{ez}}
    case False{}:
      WalkOk.go{i, {==}, ez, p}

def from_ok(
  -k: Bool, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(k, M, w, w, rows), +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, p: St.Num<k, w, i>
) -> HitOk<k, w, rows, S.Chain.from(Ar.arr(S.Row, rows), i, m, a, b, c), m, a, b, c>:
  find_ok(k, w, rows, M, ok, S.Steps.of(i), S.Walk{Ar.arr(S.Row, rows), i, U32.is_zero(i)}, m, a, b, c, start_if(k, w, rows, i, m, a, b, c, U32.is_zero(i), {==}, p))

# The first term of a chain
# -------------------------

def ref_now(g: U32, r: U32) -> {S.Head.ref(S.Head{g, r}, g) == r : U32}:
  match g:
    case U32{+x}:
      %Equal.sym(Bool, U32.is_eq(U32{x}, U32{x}), True{}, Q.eq.same(U32{x})) : {Bool.pick(U32, _, r, 0) == r : U32}
      {==}

def eq_of(b: Bool, +g: U32, +g2: U32, +h: {St.Lt(g2, g) == True{} : Bool}, e: {U32.is_eq(g, g2) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Ar.no({True{} == False{} : Bool},
        Equal.trans(Bool, False{}, Nat.is_eq(U32.to_nat(g2), U32.to_nat(g)), True{},
          Equal.sym(Bool, Nat.is_eq(U32.to_nat(g2), U32.to_nat(g)), False{}, K.lt.ne(U32.to_nat(g2), U32.to_nat(g), h)),
          (%Q.eq.of(g, g2, e) : {Nat.is_eq(U32.to_nat(_), U32.to_nat(g)) == True{} : Bool}; K.eq.refl(U32.to_nat(g)))))

def stamp_ne(+g: U32, +g2: U32, h: {St.Lt(g2, g) == True{} : Bool}) -> {U32.is_eq(g, g2) == False{} : Bool}:
  eq_of(U32.is_eq(g, g2), g, g2, h, {==})

def ref_old(+g: U32, +g2: U32, r: U32, h: {St.Lt(g2, g) == True{} : Bool}) -> {S.Head.ref(S.Head{g2, r}, g) == 0 : U32}:
  %Equal.sym(Bool, U32.is_eq(g, g2), False{}, stamp_ne(g, g2, h)) : {Bool.pick(U32, _, r, 0) == 0 : U32}
  {==}

def head_num(-k: Bool, -w: Mg.Rows, +g: U32, -x: S.Head, h: St.HeadOk<k, w, g, x>) -> St.Num<k, w, S.Head.ref(x, g)>:
  match h:
    case St.HeadOk.old{+g2, +r, e, lt}:
      %Equal.sym(S.Head, x, S.Head{g2, r}, e) : St.Num<k, w, S.Head.ref(_, g)>
      %Equal.sym(U32, S.Head.ref(S.Head{g2, r}, g), 0, ref_old(g, g2, r, lt)) : St.Num<k, w, _>
      St.Num.none{{==}}
    case St.HeadOk.now{+r, e, p}:
      %Equal.sym(S.Head, x, S.Head{g, r}, e) : St.Num<k, w, S.Head.ref(_, g)>
      %Equal.sym(U32, S.Head.ref(S.Head{g, r}, g), r, ref_now(g, r)) : St.Num<k, w, _>
      p
