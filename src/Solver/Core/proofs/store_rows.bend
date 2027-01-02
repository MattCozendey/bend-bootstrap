import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ../../../Shared/proofs/split.bend as By

# The rows of the store
# =====================

# Counts
# ------

def lt_self(+n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  K.le.lt(n, 1n+n, K.le.refl(1n+n))

def ne_sym(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+x 1n+y:
      ne_sym(x, y, h)

def le_lt(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  K.le.lt(a, c, K.le.trans(1n+a, 1n+b, c, K.le.both(a, b, h), K.lt.le(b, c, g)))

def lt_le_lt(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}, g: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  K.lt.le.lt(a, b, c, h, g)

# M is at most a check row
def le_add(+x: Nat, +M: Nat) -> {Nat.is_le(M, Nat.add(x, M)) == True{} : Bool}:
  match x:
    case 0n:
      K.le.refl(M)
    case 1n+y:
      K.le.succ(M, Nat.add(y, M), le_add(y, M))

def add_le(+x: Nat, +y: Nat, +M: Nat, h: {Nat.is_le(x, y) == True{} : Bool}) -> {Nat.is_le(Nat.add(x, M), Nat.add(y, M)) == True{} : Bool}:
  match x y:
    case 0n _:
      le_add(y, M)
    case 1n+_ 0n:
      K.ff({Nat.is_le(Nat.add(x, M), Nat.add(y, M)) == True{} : Bool}, h)
    case 1n+a 1n+b:
      K.le.both(Nat.add(a, M), Nat.add(b, M), add_le(a, b, M, h))

def nb_le(+h: Mg.Ent, +t: Mg.Rows) -> {Nat.is_le(St.Nb(t), St.Nb(Con{h, t})) == True{} : Bool}:
  match h:
    case Mg.Ent{+i, _, _, _, _}:
      By.bool(Mg.Ref.is_new(i), nw => {Nat.is_le(St.Nb(t), Bool.pick(Nat, nw, St.Nb(t), 1n+St.Nb(t))) == True{} : Bool}, K.le.refl(St.Nb(t)), K.le.succ(St.Nb(t), St.Nb(t), K.le.refl(St.Nb(t))))

def nc_le(+h: Mg.Ent, +t: Mg.Rows) -> {Nat.is_le(St.Nc(t), St.Nc(Con{h, t})) == True{} : Bool}:
  match h:
    case Mg.Ent{+i, _, _, _, _}:
      By.bool(Mg.Ref.is_new(i), nw => {Nat.is_le(St.Nc(t), Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t))) == True{} : Bool}, K.le.succ(St.Nc(t), St.Nc(t), K.le.refl(St.Nc(t))), K.le.refl(St.Nc(t)))

# The row of an entry
# -------------------

# the whole row of an entry: also what its chain goes on to
type Whole<-k: Bool, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Whole{
    next: U32, e: {P.At(S.Row, rows, S.Ref.at(i)) == S.Row{m, a, b, c, next} : S.Row}, op: {St.Parts.ok(k, m, a, b, c) == True{} : Bool}, nx: St.Num<k, all, next>,
    bo: {St.Stays(i, a, b, c, next) == True{} : Bool}, pz: {U32.is_zero(S.Ref.at(i)) == False{} : Bool}}

def whole(-k: Bool, -M: Nat, -w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, in: Mg.In<w, Mg.Ent{i, m, a, b, c}>, ok: St.Rows.Ok(k, M, w, all, rows)) -> Whole<k, all, rows, i, m, a, b, c>:
  match in:
    case Mg.In.here{t, eq}:
      {\{St.Row.Ok: +i2 => m2 => a2 => b2 => c2 => +next => +ee => _ => +ea => nz => at => op => bo => nx => _ => Whole{next, (%Equal.sym(U32, i, i2, Equal.cong(Mg.Ent, U32, St.ent_i, Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee)) : {P.At(S.Row, rows, S.Ref.at(_)) == S.Row{m, a, b, c, next} : S.Row}; %Equal.sym(S.Row, S.Row{m, a, b, c, next}, S.Row{m2, a2, b2, c2, next}, Equal.cong(Mg.Ent, S.Row, h2 => St.ent_row(h2, next), Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee)) : {P.At(S.Row, rows, S.Ref.at(i2)) == _ : S.Row}; %Equal.sym(U32, S.Ref.at(i2), U.U(St.PlaceN(M, Mg.Ref.is_new(i2), t)), ea) : {P.At(S.Row, rows, _) == S.Row{m2, a2, b2, c2, next} : S.Row}; at), Equal.trans(Bool, St.Parts.ok(k, m, a, b, c), St.Parts.ok(k, m2, a2, b2, c2), True{}, Equal.cong(Mg.Ent, Bool, h2 => {\{Mg.Ent: _ => m3 => a4 => b4 => c4 => St.Parts.ok(k, m3, a4, b4, c4); \{}} : @e3: Mg.Ent -> Bool}(h2), Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee), op), nx, Equal.trans(Bool, St.Stays(i, a, b, c, next), St.Stays(i2, a2, b2, c2, next), True{}, Equal.cong(Mg.Ent, Bool, h2 => {\{Mg.Ent: i3 => _ => a3 => b3 => c3 => St.Stays(i3, a3, b3, c3, next); \{}} : @e2: Mg.Ent -> Bool}(h2), Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee), bo), (%Equal.sym(U32, i, i2, Equal.cong(Mg.Ent, U32, St.ent_i, Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee)) : {U32.is_zero(S.Ref.at(_)) == False{} : Bool}; nz)}; \{}} : @ok2: St.Rows.Ok(k, M, Con{Mg.Ent{i, m, a, b, c}, t}, all, rows) -> Whole<k, all, rows, i, m, a, b, c>}((%eq : St.Rows.Ok(k, M, _, all, rows); ok))
    case Mg.In.there{h, t, p, eq}:
      whole(k, M, t, all, rows, i, m, a, b, c, p, St.row_rest(k, M, h, t, all, rows, (%eq : St.Rows.Ok(k, M, _, all, rows); ok)))

# The row of a check at a place
# -----------------------------

# the entry of a check at the place p
type Entry<-k: Bool, -w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -p: Nat> is Data:
  Entry{
    m: U32, a: U32, b: U32, c: U32, next: U32, in: Mg.In<w, Mg.Ent{U32.or(U.U(p), 2147483648), m, a, b, c}>, e: {P.At(S.Row, rows, U.U(p)) == S.Row{m, a, b, c, next} : S.Row},
    op: {St.Parts.ok(k, m, a, b, c) == True{} : Bool}, nx: St.Num<k, all, next>}

def entry_more(-k: Bool, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -p: Nat, e: Entry<k, t, all, rows, p>) -> Entry<k, Con{h, t}, all, rows, p>:
  match e:
    case Entry{m, a, b, c, next, in, e, op, nx}:
      Entry{m, a, b, c, next, Mg.In.there{h, t, in, {==}}, e, op, nx}

def entry(-k: Bool, -M: Nat, w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, +j: Nat, +h: {Nat.is_lt(j, St.Nc(w)) == True{} : Bool}, +ok: St.Rows.Ok(k, M, w, all, rows)) -> Entry<k, w, all, rows, Nat.add(j, M)>:
  match w:
    case Nil{}:
      K.lt.zero(Entry<k, w, all, rows, Nat.add(j, M)>, j, h)
    case Con{+x, +t}:
      {\{St.Row.Ok: +i => +m => +a => +b => +c => +next => +ee => ei => _ => _ => at => op => _ => nx => _ => {\{True: hj2 => ei2 => at2 => By.bool.of(Nat.is_eq(j, St.Nc(t)), z => Entry<k, Con{x, t}, all, rows, Nat.add(j, M)>, ez => (%Equal.sym(Nat, j, St.Nc(t), K.eq.nat(j, St.Nc(t), ez)) : Entry<k, Con{x, t}, all, rows, Nat.add(_, M)>; Entry{m, a, b, c, next, Mg.In.here{t, (%ei2 : {Con{x, t} == Con{Mg.Ent{_, m, a, b, c}, t} : Mg.Rows}; Equal.cong(Mg.Ent, Mg.Rows, x2 => Con{x2, t}, x, Mg.Ent{i, m, a, b, c}, ee))}, at2, op, nx}), ez => entry_more(k, x, t, all, rows, Nat.add(j, M), entry(k, M, t, all, rows, j, Kp.le_ne_lt(j, St.Nc(t), K.lt.le(j, 1n+St.Nc(t), hj2), ez), St.row_rest(k, M, x, t, all, rows, ok)))); \{False: hj2 => ei2 => at2 => entry_more(k, x, t, all, rows, Nat.add(j, M), entry(k, M, t, all, rows, j, hj2, St.row_rest(k, M, x, t, all, rows, ok))); \{}}} : @nw2: Bool -> @hj2: {Nat.is_lt(j, Bool.pick(Nat, nw2, 1n+St.Nc(t), St.Nc(t))) == True{} : Bool} -> @ei2: {i == St.Place(M, nw2, t) : U32} -> @at2: {P.At(S.Row, rows, U.U(St.PlaceN(M, nw2, t))) == S.Row{m, a, b, c, next} : S.Row} -> Entry<k, Con{x, t}, all, rows, Nat.add(j, M)>}(Mg.Ref.is_new(i), (%ee : {Nat.is_lt(j, St.Nc(Con{_, t})) == True{} : Bool}; h), ei, at); \{}} : @ok2: St.Rows.Ok(k, M, Con{x, t}, all, rows) -> Entry<k, Con{x, t}, all, rows, Nat.add(j, M)>}(ok)

# A row that is written
# ---------------------

# v is a new row at a place that no entry has: after those that stay, and before or after those of a check. Or the
# row at p with another end of its chain
type Write<-k: Bool, -M: Nat, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -p: Nat, -v: S.Row, -nb: Nat, -nc: Nat> is Data:
  Write.new{hb: {Nat.is_lt(nb, p) == True{} : Bool}, hc: {Bool.or(Nat.is_lt(p, M), Nat.is_le(Nat.add(nc, M), p)) == True{} : Bool}}
  Write.link{
    hb: {Nat.is_lt(nb, p) == True{} : Bool}, m: U32, a: U32, b: U32, c: U32, n0: U32, n1: U32, eo: {P.At(S.Row, rows, U.U(p)) == S.Row{m, a, b, c, n0} : S.Row}, ev: {v == S.Row{m, a, b, c, n1} : S.Row},
    nx: St.Num<k, all, n1>}

def write_con(
  -k: Bool, +M: Nat, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, +rows: Ar.Tree<S.Row>, +d: Nat, f: P.Full(S.Row, d, rows), hf: {N.fits(32n, P.Pow(d)) == True{} : Bool},
  hb: {Nat.is_lt(St.Nb(Con{h, t}), P.Pow(d)) == True{} : Bool}, hc: {Nat.is_le(Nat.add(St.Nc(Con{h, t}), M), P.Pow(d)) == True{} : Bool},
  +p: Nat, hp: {Nat.is_lt(p, P.Pow(d)) == True{} : Bool}, -v: S.Row, -R2: Data,
  ok: St.Row.Ok<k, M, h, t, all, rows, St.Rows.Ok(k, M, t, all, rows)>, q: Write<k, M, all, rows, p, v, St.Nb(Con{h, t}), St.Nc(Con{h, t})>, +r2: R2
) -> St.Row.Ok<k, M, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>:
  match ok:
    case St.Row.Ok{+i, +m, +a, +b, +c, +next, +ee, +ei, +ea, +nz, +at, +op, +bo, nx, _}:
      By.bool.of(Nat.is_eq(p, St.PlaceN(M, Mg.Ref.is_new(i), t)), z => St.Row.Ok<k, M, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>, +ez => {\{Write.new: hb3 => hc4 => Ar.no(St.Row.Ok<k, M, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>, Equal.trans(Bool, False{}, Nat.is_eq(p, St.PlaceN(M, Mg.Ref.is_new(i), t)), True{}, Equal.sym(Bool, Nat.is_eq(p, St.PlaceN(M, Mg.Ref.is_new(i), t)), False{}, By.bool(Mg.Ref.is_new(i), nw22 => @hb22: {Nat.is_lt(Bool.pick(Nat, nw22, St.Nb(t), 1n+St.Nb(t)), p) == True{} : Bool} -> @hc3: {Bool.or(Nat.is_lt(p, M), Nat.is_le(Nat.add(Bool.pick(Nat, nw22, 1n+St.Nc(t), St.Nc(t)), M), p)) == True{} : Bool} -> {Nat.is_eq(p, St.PlaceN(M, nw22, t)) == False{} : Bool}, hb22 => hc3 => By.bool.of(Nat.is_lt(p, M), x => @hc22: {Bool.or(x, Nat.is_le(1n+Nat.add(St.Nc(t), M), p)) == True{} : Bool} -> {Nat.is_eq(p, Nat.add(St.Nc(t), M)) == False{} : Bool}, ex => hc22 => K.lt.ne(p, Nat.add(St.Nc(t), M), lt_le_lt(p, M, Nat.add(St.Nc(t), M), ex, le_add(St.Nc(t), M))), ex => hc22 => ne_sym(Nat.add(St.Nc(t), M), p, K.lt.ne(Nat.add(St.Nc(t), M), p, K.le.lt(Nat.add(St.Nc(t), M), p, hc22))))(hc3), hb22 => hc3 => ne_sym(1n+St.Nb(t), p, K.lt.ne(1n+St.Nb(t), p, hb22)))(hb3)(hc4)), (%K.eq.nat(p, St.PlaceN(M, Mg.Ref.is_new(i), t), ez) : {Nat.is_eq(p, _) == True{} : Bool}; K.eq.refl(p)))); \{Write.link: hb3 => +m1 => +a1 => +b1 => +c1 => +n0 => +n1 => eo => ev => nx1 => St.Row.Ok{i, m, a, b, c, n1, ee, ei, ea, nz, (%K.eq.nat(p, St.PlaceN(M, Mg.Ref.is_new(i), t), ez) : {P.At(S.Row, P.With(S.Row, rows, U.U(p), v), U.U(_)) == S.Row{m, a, b, c, n1} : S.Row}; Equal.trans(S.Row, P.At(S.Row, P.With(S.Row, rows, U.U(p), v), U.U(p)), v, S.Row{m, a, b, c, n1}, P.with_same(S.Row, rows, U.U(p), v), Equal.trans(S.Row, v, S.Row{m1, a1, b1, c1, n1}, S.Row{m, a, b, c, n1}, ev, Equal.cong(S.Row, S.Row, z2 => {\{S.Row: m2 => a2 => b2 => c2 => _ => S.Row{m2, a2, b2, c2, n1}; \{}} : @r3: S.Row -> S.Row}(z2), S.Row{m1, a1, b1, c1, n0}, S.Row{m, a, b, c, next}, Equal.trans(S.Row, S.Row{m1, a1, b1, c1, n0}, P.At(S.Row, rows, U.U(p)), S.Row{m, a, b, c, next}, Equal.sym(S.Row, P.At(S.Row, rows, U.U(p)), S.Row{m1, a1, b1, c1, n0}, eo), (%Equal.sym(Nat, p, St.PlaceN(M, Mg.Ref.is_new(i), t), K.eq.nat(p, St.PlaceN(M, Mg.Ref.is_new(i), t), ez)) : {P.At(S.Row, rows, U.U(_)) == S.Row{m, a, b, c, next} : S.Row}; at)))))), op, By.bool.of(Mg.Ref.is_new(i), nw2 => @hz: {p == St.PlaceN(M, nw2, t) : Nat} -> @hb23: {Nat.is_lt(Bool.pick(Nat, nw2, St.Nb(t), 1n+St.Nb(t)), p) == True{} : Bool} -> {St.Stays(i, a, b, c, n1) == True{} : Bool}, en => hz => hb23 => (%Equal.sym(Bool, Mg.Ref.is_new(i), True{}, en) : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, n1)))))) == True{} : Bool}; {==}), en => hz => hb23 => Ar.no({St.Stays(i, a, b, c, n1) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_eq(1n+St.Nb(t), p), True{}, Equal.sym(Bool, Nat.is_eq(1n+St.Nb(t), p), False{}, K.lt.ne(1n+St.Nb(t), p, hb23)), (%Equal.sym(Nat, p, 1n+St.Nb(t), hz) : {Nat.is_eq(1n+St.Nb(t), _) == True{} : Bool}; K.eq.refl(1n+St.Nb(t))))))(K.eq.nat(p, St.PlaceN(M, Mg.Ref.is_new(i), t), ez))(hb3), nx1, r2}; \{}}} : @q2: Write<k, M, all, rows, p, v, St.Nb(Con{Mg.Ent{i, m, a, b, c}, t}), St.Nc(Con{Mg.Ent{i, m, a, b, c}, t})> -> St.Row.Ok<k, M, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>}((%ee : Write<k, M, all, rows, p, v, St.Nb(Con{_, t}), St.Nc(Con{_, t})>; q)), ez => St.Row.Ok{i, m, a, b, c, next, ee, ei, ea, nz, Equal.trans(S.Row, P.At(S.Row, P.With(S.Row, rows, U.U(p), v), U.U(St.PlaceN(M, Mg.Ref.is_new(i), t))), P.At(S.Row, rows, U.U(St.PlaceN(M, Mg.Ref.is_new(i), t))), S.Row{m, a, b, c, next}, P.with_other(S.Row, d, rows, p, St.PlaceN(M, Mg.Ref.is_new(i), t), v, f, hf, hp, By.bool(Mg.Ref.is_new(i), nw => @hb2: {Nat.is_lt(Bool.pick(Nat, nw, St.Nb(t), 1n+St.Nb(t)), P.Pow(d)) == True{} : Bool} -> @hc2: {Nat.is_le(Nat.add(Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)), M), P.Pow(d)) == True{} : Bool} -> {Nat.is_lt(St.PlaceN(M, nw, t), P.Pow(d)) == True{} : Bool}, hb2 => hc2 => K.le.lt(Nat.add(St.Nc(t), M), P.Pow(d), hc2), hb2 => hc2 => hb2)((%ee : {Nat.is_lt(St.Nb(Con{_, t}), P.Pow(d)) == True{} : Bool}; hb))((%ee : {Nat.is_le(Nat.add(St.Nc(Con{_, t}), M), P.Pow(d)) == True{} : Bool}; hc)), ez), at), op, bo, nx, r2})

def write_ok(
  -k: Bool, +M: Nat, w: Mg.Rows, -all: Mg.Rows, +rows: Ar.Tree<S.Row>, +d: Nat, +f: P.Full(S.Row, d, rows), +hf: {N.fits(32n, P.Pow(d)) == True{} : Bool},
  +hb: {Nat.is_lt(St.Nb(w), P.Pow(d)) == True{} : Bool}, +hc: {Nat.is_le(Nat.add(St.Nc(w), M), P.Pow(d)) == True{} : Bool},
  +p: Nat, +hp: {Nat.is_lt(p, P.Pow(d)) == True{} : Bool}, -v: S.Row,
  +ok: St.Rows.Ok(k, M, w, all, rows), +q: Write<k, M, all, rows, p, v, St.Nb(w), St.Nc(w)>
) -> St.Rows.Ok(k, M, w, all, P.With(S.Row, rows, U.U(p), v)):
  match w:
    case Nil{}:
      Unit{}
    case Con{+h, +t}:
      write_con(k, M, h, t, all, rows, d, f, hf, hb, hc, p, hp, v, St.Rows.Ok(k, M, t, all, P.With(S.Row, rows, U.U(p), v)), ok, q,
        write_ok(k, M, t, all, rows, d, f, hf, le_lt(St.Nb(t), St.Nb(Con{h, t}), P.Pow(d), nb_le(h, t), hb), K.le.trans(Nat.add(St.Nc(t), M), Nat.add(St.Nc(Con{h, t}), M), P.Pow(d), add_le(St.Nc(t), St.Nc(Con{h, t}), M, nc_le(h, t)), hc), p, hp, v, St.row_rest(k, M, h, t, all, rows, ok), {\{Write.new: hb2 => hc2 => Write.new{le_lt(St.Nb(t), St.Nb(Con{h, t}), p, nb_le(h, t), hb2), By.bool(Nat.is_lt(p, M), x => @g: {Bool.or(x, Nat.is_le(Nat.add(St.Nc(Con{h, t}), M), p)) == True{} : Bool} -> {Bool.or(x, Nat.is_le(Nat.add(St.Nc(t), M), p)) == True{} : Bool}, g => {==}, g => K.le.trans(Nat.add(St.Nc(t), M), Nat.add(St.Nc(Con{h, t}), M), p, add_le(St.Nc(t), St.Nc(Con{h, t}), M, nc_le(h, t)), g))(hc2)}; \{Write.link: hb2 => m => a => b => c => n0 => n1 => eo => ev => nx => Write.link{le_lt(St.Nb(t), St.Nb(Con{h, t}), p, nb_le(h, t), hb2), m, a, b, c, n0, n1, eo, ev, nx}; \{}}} : @q2: Write<k, M, all, rows, p, v, St.Nb(Con{h, t}), St.Nc(Con{h, t})> -> Write<k, M, all, rows, p, v, St.Nb(t), St.Nc(t)>}(q)))
