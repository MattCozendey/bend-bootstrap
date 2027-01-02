import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_keep.bend as Kp
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/lin.bend as L

# The rows of the store
# =====================

# Counts
# ------

def nb_le(+h: Mg.Ent, +t: Mg.Rows) -> K.Yes(Nat.is_le(St.Nb(t), St.Nb(Con{h, t}))):
  match h:
    case Mg.Ent{+i, _, _, _, _}:
      By.bool(Mg.Ref.is_new(i), nw => K.Yes(Nat.is_le(St.Nb(t), Bool.pick(Nat, nw, St.Nb(t), 1n+St.Nb(t)))), K.le.refl(St.Nb(t)), K.le.succ(St.Nb(t), St.Nb(t), K.le.refl(St.Nb(t))))

def nc_le(+h: Mg.Ent, +t: Mg.Rows) -> K.Yes(Nat.is_le(St.Nc(t), St.Nc(Con{h, t}))):
  match h:
    case Mg.Ent{+i, _, _, _, _}:
      By.bool(Mg.Ref.is_new(i), nw => K.Yes(Nat.is_le(St.Nc(t), Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)))), K.le.succ(St.Nc(t), St.Nc(t), K.le.refl(St.Nc(t))), K.le.refl(St.Nc(t)))

# The row of an entry
# -------------------

# the whole row of an entry: also what its chain goes on to
type Whole<-k: Bool, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Whole{
    next: U32, e: {P.At(S.Row, rows, S.Ref.at(i)) == S.Row{m, a, b, c, next} : S.Row}, op: K.Yes(St.Parts.ok(k, m, a, b, c)), nx: St.Num<k, all, next>,
    bo: K.Yes(St.Stays(i, a, b, c, next)), pz: K.No(U32.is_zero(S.Ref.at(i)))}

def whole(-k: Bool, -M: Nat, -w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, in: Mg.In<w, Mg.Ent{i, m, a, b, c}>, ok: St.Rows.Ok(k, M, w, all, rows)) -> Whole<k, all, rows, i, m, a, b, c>:
  match in:
    case Mg.In.here{t, eq}:
      -t1: Mg.Ent = Mg.Ent{i, m, a, b, c}
      {\{St.Row.Ok: +i2 => m2 => a2 => b2 => c2 => +next => +ee => _ => ea => nz => at => op => bo => nx => _ => Whole{next, (%Equal.sym(U32, i, i2, (%ee : {St.ent_i(t1) == St.ent_i(_) : U32}; {==})) : {P.At(S.Row, rows, S.Ref.at(_)) == S.Row{m, a, b, c, next} : S.Row}; %Equal.sym(S.Row, S.Row{m, a, b, c, next}, S.Row{m2, a2, b2, c2, next}, (%ee : {St.ent_row(t1, next) == St.ent_row(_, next) : S.Row}; {==})) : {P.At(S.Row, rows, S.Ref.at(i2)) == _ : S.Row}; %Equal.sym(U32, S.Ref.at(i2), U.U(St.PlaceN(M, Mg.Ref.is_new(i2), t)), ea) : {P.At(S.Row, rows, _) == S.Row{m2, a2, b2, c2, next} : S.Row}; at), (%op : {St.Parts.ok(k, m, a, b, c) == _ : Bool}; Equal.cong(Mg.Ent, Bool, h2 => {\{Mg.Ent: _ => m3 => a4 => b4 => c4 => St.Parts.ok(k, m3, a4, b4, c4); \{}} : @e3: Mg.Ent -> Bool}(h2), t1, Mg.Ent{i2, m2, a2, b2, c2}, ee)), nx, (%bo : {St.Stays(i, a, b, c, next) == _ : Bool}; Equal.cong(Mg.Ent, Bool, h2 => {\{Mg.Ent: i3 => _ => a3 => b3 => c3 => St.Stays(i3, a3, b3, c3, next); \{}} : @e2: Mg.Ent -> Bool}(h2), t1, Mg.Ent{i2, m2, a2, b2, c2}, ee)), (%Equal.sym(U32, i, i2, (%ee : {St.ent_i(t1) == St.ent_i(_) : U32}; {==})) : K.No(U32.is_zero(S.Ref.at(_))); nz)}; \{}} : @ok2: St.Rows.Ok(k, M, Con{t1, t}, all, rows) -> Whole<k, all, rows, i, m, a, b, c>}((%eq : St.Rows.Ok(k, M, _, all, rows); ok))
    case Mg.In.there{h, t, p, eq}:
      whole(k, M, t, all, rows, i, m, a, b, c, p, St.row_rest(k, M, h, t, all, rows, (%eq : St.Rows.Ok(k, M, _, all, rows); ok)))

# The row of a check at a place
# -----------------------------

# the entry of a check at the place p
type Entry<-k: Bool, -w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -p: Nat> is Data:
  Entry{
    m: U32, a: U32, b: U32, c: U32, next: U32, in: Mg.In<w, Mg.Ent{U32.or(U.U(p), 2147483648), m, a, b, c}>, e: {P.At(S.Row, rows, U.U(p)) == S.Row{m, a, b, c, next} : S.Row},
    op: K.Yes(St.Parts.ok(k, m, a, b, c)), nx: St.Num<k, all, next>}

def entry_more(-k: Bool, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -p: Nat, e: Entry<k, t, all, rows, p>) -> Entry<k, Con{h, t}, all, rows, p>:
  match e:
    case Entry{m, a, b, c, next, in, e, op, nx}:
      Entry{m, a, b, c, next, Mg.In.there{h, t, in, {==}}, e, op, nx}

def entry(-k: Bool, -M: Nat, w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, +j: Nat, +h: K.Yes(Nat.is_lt(j, St.Nc(w))), +ok: St.Rows.Ok(k, M, w, all, rows)) -> Entry<k, w, all, rows, Nat.add(j, M)>:
  match w:
    case Nil{}:
      K.lt.zero(Entry<k, w, all, rows, Nat.add(j, M)>, j, h)
    case Con{+x, +t}:
      {\{St.Row.Ok: +i => +m => +a => +b => +c => +next => +ee => ei => _ => _ => at => op => _ => nx => _ => {\{True: hj2 => ei2 => at2 => By.bool.of(Nat.is_eq(j, St.Nc(t)), z => Entry<k, Con{x, t}, all, rows, Nat.add(j, M)>, ez => (%Equal.sym(Nat, j, St.Nc(t), K.eq.nat(j, St.Nc(t), ez)) : Entry<k, Con{x, t}, all, rows, Nat.add(_, M)>; Entry{m, a, b, c, next, Mg.In.here{t, (%ei2 : {Con{x, t} == Con{Mg.Ent{_, m, a, b, c}, t} : Mg.Rows}; (%ee : {Con{x, t} == Con{_, t} : Mg.Rows}; {==}))}, at2, op, nx}), ez => entry_more(k, x, t, all, rows, Nat.add(j, M), entry(k, M, t, all, rows, j, Kp.le_ne_lt(j, St.Nc(t), K.lt.le(j, 1n+St.Nc(t), hj2), ez), St.row_rest(k, M, x, t, all, rows, ok)))); \{False: hj2 => ei2 => at2 => entry_more(k, x, t, all, rows, Nat.add(j, M), entry(k, M, t, all, rows, j, hj2, St.row_rest(k, M, x, t, all, rows, ok))); \{}}} : @nw2: Bool -> @hj2: K.Yes(Nat.is_lt(j, Bool.pick(Nat, nw2, 1n+St.Nc(t), St.Nc(t)))) -> @ei2: {i == St.Place(M, nw2, t) : U32} -> @at2: {P.At(S.Row, rows, U.U(St.PlaceN(M, nw2, t))) == S.Row{m, a, b, c, next} : S.Row} -> Entry<k, Con{x, t}, all, rows, Nat.add(j, M)>}(Mg.Ref.is_new(i), (%ee : K.Yes(Nat.is_lt(j, St.Nc(Con{_, t}))); h), ei, at); \{}} : @ok2: St.Rows.Ok(k, M, Con{x, t}, all, rows) -> Entry<k, Con{x, t}, all, rows, Nat.add(j, M)>}(ok)

# A row that is written
# ---------------------

# v is a new row at a place that no entry has: after those that stay, and before or after those of a check. Or the
# row at p with another end of its chain
type Write<-k: Bool, -M: Nat, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -p: Nat, -v: S.Row, -nb: Nat, -nc: Nat> is Data:
  Write.new{hb: K.Yes(Nat.is_lt(nb, p)), hc: K.Yes(Bool.or(Nat.is_lt(p, M), Nat.is_le(Nat.add(nc, M), p)))}
  Write.link{
    hb: K.Yes(Nat.is_lt(nb, p)), m: U32, a: U32, b: U32, c: U32, n0: U32, n1: U32, eo: {P.At(S.Row, rows, U.U(p)) == S.Row{m, a, b, c, n0} : S.Row}, ev: {v == S.Row{m, a, b, c, n1} : S.Row},
    nx: St.Num<k, all, n1>}

def write_con(
  -k: Bool, +M: Nat, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, +rows: Ar.Tree<S.Row>, +d: Nat, f: P.Full(S.Row, d, rows), hf: K.Yes(N.fits(32n, P.Pow(d))),
  hb: K.Yes(Nat.is_lt(St.Nb(Con{h, t}), P.Pow(d))), hc: K.Yes(Nat.is_le(Nat.add(St.Nc(Con{h, t}), M), P.Pow(d))),
  +p: Nat, hp: K.Yes(Nat.is_lt(p, P.Pow(d))), -v: S.Row, -R2: Data,
  ok: St.Row.Ok<k, M, h, t, all, rows, St.Rows.Ok(k, M, t, all, rows)>, q: Write<k, M, all, rows, p, v, St.Nb(Con{h, t}), St.Nc(Con{h, t})>, +r2: R2
) -> St.Row.Ok<k, M, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>:
  match ok:
    case St.Row.Ok{+i, +m, +a, +b, +c, +next, +ee, +ei, +ea, +nz, +at, +op, +bo, nx, _}:
      +t2 = Mg.Ref.is_new(i)
      -t1 = P.With(S.Row, rows, U.U(p), v)
      By.bool.of(Nat.is_eq(p, St.PlaceN(M, t2, t)), z => St.Row.Ok<k, M, h, t, all, t1, R2>, +ez => (+t3 = K.eq.nat(p, St.PlaceN(M, t2, t), ez); {\{Write.new: hb3 => hc4 => K.ff(St.Row.Ok<k, M, h, t, all, t1, R2>, (%By.bool(t2, nw22 => @hb22: K.Yes(Nat.is_lt(Bool.pick(Nat, nw22, St.Nb(t), 1n+St.Nb(t)), p)) -> @hc3: K.Yes(Bool.or(Nat.is_lt(p, M), Nat.is_le(Nat.add(Bool.pick(Nat, nw22, 1n+St.Nc(t), St.Nc(t)), M), p))) -> K.No(Nat.is_eq(p, St.PlaceN(M, nw22, t))), hb22 => hc3 => By.bool.of(Nat.is_lt(p, M), x => @hc22: K.Yes(Bool.or(x, Nat.is_le(1n+Nat.add(St.Nc(t), M), p))) -> K.No(Nat.is_eq(p, Nat.add(St.Nc(t), M))), ex => hc22 => K.lt.ne(p, Nat.add(St.Nc(t), M), K.lt.le.lt(p, M, Nat.add(St.Nc(t), M), ex, L.le.up(St.Nc(t), M))), ex => hc22 => K.not.eq(Nat.add(St.Nc(t), M), p, K.lt.ne(Nat.add(St.Nc(t), M), p, K.le.lt(Nat.add(St.Nc(t), M), p, hc22))))(hc3), hb22 => hc3 => K.not.eq(1n+St.Nb(t), p, K.lt.ne(1n+St.Nb(t), p, hb22)))(hb3)(hc4) : {_ == True{} : Bool}; (%t3 : K.Yes(Nat.is_eq(p, _)); K.eq.refl(p)))); \{Write.link: hb3 => m1 => a1 => b1 => c1 => n0 => +n1 => eo => ev => nx1 => St.Row.Ok{i, m, a, b, c, n1, ee, ei, ea, nz, (%t3 : {P.At(S.Row, t1, U.U(_)) == S.Row{m, a, b, c, n1} : S.Row}; (%Equal.cong(S.Row, S.Row, z2 => {\{S.Row: m2 => a2 => b2 => c2 => _ => S.Row{m2, a2, b2, c2, n1}; \{}} : @r3: S.Row -> S.Row}(z2), S.Row{m1, a1, b1, c1, n0}, S.Row{m, a, b, c, next}, (%eo : {_ == S.Row{m, a, b, c, next} : S.Row}; (%Equal.sym(Nat, p, St.PlaceN(M, t2, t), t3) : {P.At(S.Row, rows, U.U(_)) == S.Row{m, a, b, c, next} : S.Row}; at))) : {P.At(S.Row, t1, U.U(p)) == _ : S.Row}; %ev : {P.At(S.Row, t1, U.U(p)) == _ : S.Row}; P.with_same(S.Row, rows, U.U(p), v))), op, By.bool.of(t2, nw2 => @hz: {p == St.PlaceN(M, nw2, t) : Nat} -> @hb23: K.Yes(Nat.is_lt(Bool.pick(Nat, nw2, St.Nb(t), 1n+St.Nb(t)), p)) -> K.Yes(St.Stays(i, a, b, c, n1)), en => hz => hb23 => (%Equal.sym(Bool, t2, True{}, en) : K.Yes(Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, n1))))))); {==}), en => hz => hb23 => K.ff(K.Yes(St.Stays(i, a, b, c, n1)), (%K.lt.ne(1n+St.Nb(t), p, hb23) : {_ == True{} : Bool}; (%Equal.sym(Nat, p, 1n+St.Nb(t), hz) : K.Yes(Nat.is_eq(1n+St.Nb(t), _)); K.eq.refl(1n+St.Nb(t))))))(t3)(hb3), nx1, r2}; \{}}} : @q2: Write<k, M, all, rows, p, v, St.Nb(Con{Mg.Ent{i, m, a, b, c}, t}), St.Nc(Con{Mg.Ent{i, m, a, b, c}, t})> -> St.Row.Ok<k, M, h, t, all, t1, R2>}((%ee : Write<k, M, all, rows, p, v, St.Nb(Con{_, t}), St.Nc(Con{_, t})>; q))), ez => St.Row.Ok{i, m, a, b, c, next, ee, ei, ea, nz, (%at : {P.At(S.Row, t1, U.U(St.PlaceN(M, t2, t))) == _ : S.Row}; P.with_other(S.Row, d, rows, p, St.PlaceN(M, t2, t), v, f, hf, hp, By.bool(t2, nw => @hb2: K.Yes(Nat.is_lt(Bool.pick(Nat, nw, St.Nb(t), 1n+St.Nb(t)), P.Pow(d))) -> @hc2: K.Yes(Nat.is_le(Nat.add(Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)), M), P.Pow(d))) -> K.Yes(Nat.is_lt(St.PlaceN(M, nw, t), P.Pow(d))), hb2 => hc2 => K.le.lt(Nat.add(St.Nc(t), M), P.Pow(d), hc2), hb2 => hc2 => hb2)((%ee : K.Yes(Nat.is_lt(St.Nb(Con{_, t}), P.Pow(d))); hb))((%ee : K.Yes(Nat.is_le(Nat.add(St.Nc(Con{_, t}), M), P.Pow(d))); hc)), ez)), op, bo, nx, r2})

def write_ok(
  -k: Bool, +M: Nat, w: Mg.Rows, -all: Mg.Rows, +rows: Ar.Tree<S.Row>, +d: Nat, +f: P.Full(S.Row, d, rows), +hf: K.Yes(N.fits(32n, P.Pow(d))),
  +hb: K.Yes(Nat.is_lt(St.Nb(w), P.Pow(d))), +hc: K.Yes(Nat.is_le(Nat.add(St.Nc(w), M), P.Pow(d))),
  +p: Nat, +hp: K.Yes(Nat.is_lt(p, P.Pow(d))), -v: S.Row,
  +ok: St.Rows.Ok(k, M, w, all, rows), +q: Write<k, M, all, rows, p, v, St.Nb(w), St.Nc(w)>
) -> St.Rows.Ok(k, M, w, all, P.With(S.Row, rows, U.U(p), v)):
  match w:
    case Nil{}:
      Unit{}
    case Con{+h, +t}:
      +t1 = K.le.add.r(St.Nc(t), St.Nc(Con{h, t}), M, nc_le(h, t))
      write_con(k, M, h, t, all, rows, d, f, hf, hb, hc, p, hp, v, St.Rows.Ok(k, M, t, all, P.With(S.Row, rows, U.U(p), v)), ok, q,
        write_ok(k, M, t, all, rows, d, f, hf, K.le_lt(St.Nb(t), St.Nb(Con{h, t}), P.Pow(d), nb_le(h, t), hb), K.le.trans(Nat.add(St.Nc(t), M), Nat.add(St.Nc(Con{h, t}), M), P.Pow(d), t1, hc), p, hp, v, St.row_rest(k, M, h, t, all, rows, ok), {\{Write.new: hb2 => hc2 => Write.new{K.le_lt(St.Nb(t), St.Nb(Con{h, t}), p, nb_le(h, t), hb2), By.bool(Nat.is_lt(p, M), x => @g: K.Yes(Bool.or(x, Nat.is_le(Nat.add(St.Nc(Con{h, t}), M), p))) -> K.Yes(Bool.or(x, Nat.is_le(Nat.add(St.Nc(t), M), p))), g => {==}, g => K.le.trans(Nat.add(St.Nc(t), M), Nat.add(St.Nc(Con{h, t}), M), p, t1, g))(hc2)}; \{Write.link: hb2 => m => a => b => c => n0 => n1 => eo => ev => nx => Write.link{K.le_lt(St.Nb(t), St.Nb(Con{h, t}), p, nb_le(h, t), hb2), m, a, b, c, n0, n1, eo, ev, nx}; \{}}} : @q2: Write<k, M, all, rows, p, v, St.Nb(Con{h, t}), St.Nc(Con{h, t})> -> Write<k, M, all, rows, p, v, St.Nb(t), St.Nc(t)>}(q)))
