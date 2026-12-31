import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_keep.bend as Kp
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nums.bend as Nu

# The rows of the store
# =====================

def set_next(r: S.Row, x: U32) -> S.Row:
  match r:
    case S.Row{m, a, b, c, _}:
      S.Row{m, a, b, c, x}

# Counts
# ------

def lt_self(+n: Nat) -> Bo.True(Nat.is_lt(n, 1n+n)):
  K.le.lt(n, 1n+n, K.le.refl(1n+n))

def ne_sym(+a: Nat, +b: Nat, h: Bo.False(Nat.is_eq(a, b))) -> Bo.False(Nat.is_eq(b, a)):
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+x 1n+y:
      ne_sym(x, y, h)

def le_lt(+a: Nat, +b: Nat, +c: Nat, h: Bo.True(Nat.is_le(a, b)), g: Bo.True(Nat.is_lt(b, c))) -> Bo.True(Nat.is_lt(a, c)):
  K.le.lt(a, c, K.le.trans(1n+a, 1n+b, c, K.le.both(a, b, h), K.lt.le(b, c, g)))

def lt_le_lt(+a: Nat, +b: Nat, +c: Nat, h: Bo.True(Nat.is_lt(a, b)), g: Bo.True(Nat.is_le(b, c))) -> Bo.True(Nat.is_lt(a, c)):
  K.lt.le.lt(a, b, c, h, g)

# M is at most a check row

def add_le(+x: Nat, +y: Nat, +M: Nat, h: Bo.True(Nat.is_le(x, y))) -> Bo.True(Nat.is_le(Nat.add(x, M), Nat.add(y, M))):
  match x y:
    case 0n _:
      K.le.right(y, M)
    case 1n+_ 0n:
      K.ff(Bo.True(Nat.is_le(Nat.add(x, M), Nat.add(y, M))), h)
    case 1n+a 1n+b:
      K.le.both(Nat.add(a, M), Nat.add(b, M), add_le(a, b, M, h))

def pick_le(nw: Bool, +x: Nat) -> Bo.True(Nat.is_le(x, Bool.pick(Nat, nw, x, 1n+x))):
  match nw:
    case True{}:
      K.le.refl(x)
    case False{}:
      K.le.succ(x, x, K.le.refl(x))

def pick_le2(nw: Bool, +x: Nat) -> Bo.True(Nat.is_le(x, Bool.pick(Nat, nw, 1n+x, x))):
  match nw:
    case True{}:
      K.le.succ(x, x, K.le.refl(x))
    case False{}:
      K.le.refl(x)

def nb_le(+h: Mg.Ent, +t: Mg.Rows) -> Bo.True(Nat.is_le(St.Nb(t), St.Nb(Con{h, t}))):
  match h:
    case Mg.Ent{+i, _, _, _, _}:
      pick_le(Mg.Ref.is_new(i), St.Nb(t))

def nc_le(+h: Mg.Ent, +t: Mg.Rows) -> Bo.True(Nat.is_le(St.Nc(t), St.Nc(Con{h, t}))):
  match h:
    case Mg.Ent{+i, _, _, _, _}:
      pick_le2(Mg.Ref.is_new(i), St.Nc(t))

def nb_lt(+h: Mg.Ent, +t: Mg.Rows, +B: Nat, e: Bo.True(Nat.is_lt(St.Nb(Con{h, t}), B))) -> Bo.True(Nat.is_lt(St.Nb(t), B)):
  le_lt(St.Nb(t), St.Nb(Con{h, t}), B, nb_le(h, t), e)

def nc_lt(+h: Mg.Ent, +t: Mg.Rows, +M: Nat, +B: Nat, e: Bo.True(Nat.is_le(Nat.add(St.Nc(Con{h, t}), M), B))) -> Bo.True(Nat.is_le(Nat.add(St.Nc(t), M), B)):
  K.le.trans(Nat.add(St.Nc(t), M), Nat.add(St.Nc(Con{h, t}), M), B, add_le(St.Nc(t), St.Nc(Con{h, t}), M, nc_le(h, t)), e)

# the place of a row is below B
def place_lt(nw: Bool, +M: Nat, +t: Mg.Rows, +B: Nat,
  hb: Bo.True(Nat.is_lt(Bool.pick(Nat, nw, St.Nb(t), 1n+St.Nb(t)), B)),
  hc: Bo.True(Nat.is_le(Nat.add(Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)), M), B))
) -> Bo.True(Nat.is_lt(St.PlaceN(M, nw, t), B)):
  match nw:
    case True{}:
      K.le.lt(Nat.add(St.Nc(t), M), B, hc)
    case False{}:
      hb

def ne_check(x: Bool, +p: Nat, +M: Nat, +q: Nat, ex: {Nat.is_lt(p, M) == x : Bool}, hc: Bo.True(Bool.or(x, Nat.is_le(1n+Nat.add(q, M), p)))) -> Bo.False(Nat.is_eq(p, Nat.add(q, M))):
  match x:
    case True{}:
      K.lt.ne(p, Nat.add(q, M), lt_le_lt(p, M, Nat.add(q, M), ex, K.le.right(q, M)))
    case False{}:
      ne_sym(Nat.add(q, M), p, K.lt.ne(Nat.add(q, M), p, K.le.lt(Nat.add(q, M), p, hc)))

# a new row is at no place of a row
def new_ne(nw: Bool, +M: Nat, +t: Mg.Rows, +p: Nat,
  hb: Bo.True(Nat.is_lt(Bool.pick(Nat, nw, St.Nb(t), 1n+St.Nb(t)), p)),
  hc: Bo.True(Bool.or(Nat.is_lt(p, M), Nat.is_le(Nat.add(Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)), M), p)))
) -> Bo.False(Nat.is_eq(p, St.PlaceN(M, nw, t))):
  match nw:
    case True{}:
      ne_check(Nat.is_lt(p, M), p, M, St.Nc(t), {==}, hc)
    case False{}:
      ne_sym(1n+St.Nb(t), p, K.lt.ne(1n+St.Nb(t), p, hb))

# The row of an entry
# -------------------

# the whole row of an entry: also what its chain goes on to
type Whole<-k: Bool, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Whole{
    next: U32, e: {P.At(S.Row, rows, S.Ref.at(i)) == S.Row{m, a, b, c, next} : S.Row}, op: Bo.True(St.Parts.ok(k, m, a, b, c)), nx: St.Num<k, all, next>,
    bo: Bo.True(St.Stays(i, a, b, c, next)), pz: Bo.False(U32.is_zero(S.Ref.at(i)))}

def ent_stays(e: Mg.Ent, next: U32) -> Bool:
  match e:
    case Mg.Ent{i, _, a, b, c}:
      St.Stays(i, a, b, c, next)

def ent_ok(k: Bool, e: Mg.Ent) -> Bool:
  match e:
    case Mg.Ent{_, m, a, b, c}:
      St.Parts.ok(k, m, a, b, c)

def whole_here(-k: Bool, -M: Nat, -t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, ok: St.Rows.Ok(k, M, Con{Mg.Ent{i, m, a, b, c}, t}, all, rows)) -> Whole<k, all, rows, i, m, a, b, c>:
  match ok:
    case St.Row.Ok{+i2, m2, a2, b2, c2, +next, +ee, ei, +ea, nz, at, op, bo, nx, r}:
      Whole{next,
        (%Equal.sym(U32, i, i2, Equal.cong(Mg.Ent, U32, St.ent_i, Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee)) : {P.At(S.Row, rows, S.Ref.at(_)) == S.Row{m, a, b, c, next} : S.Row};
         %Equal.sym(S.Row, S.Row{m, a, b, c, next}, S.Row{m2, a2, b2, c2, next}, Equal.cong(Mg.Ent, S.Row, h => St.ent_row(h, next), Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee)) : {P.At(S.Row, rows, S.Ref.at(i2)) == _ : S.Row};
         %Equal.sym(U32, S.Ref.at(i2), U.U(St.PlaceN(M, Mg.Ref.is_new(i2), t)), ea) : {P.At(S.Row, rows, _) == S.Row{m2, a2, b2, c2, next} : S.Row};
         at),
        Equal.trans(Bool, St.Parts.ok(k, m, a, b, c), St.Parts.ok(k, m2, a2, b2, c2), True{}, Equal.cong(Mg.Ent, Bool, h => ent_ok(k, h), Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee), op),
        nx,
        Equal.trans(Bool, St.Stays(i, a, b, c, next), St.Stays(i2, a2, b2, c2, next), True{}, Equal.cong(Mg.Ent, Bool, h => ent_stays(h, next), Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee), bo),
        (%Equal.sym(U32, i, i2, Equal.cong(Mg.Ent, U32, St.ent_i, Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee)) : Bo.False(U32.is_zero(S.Ref.at(_))); nz)}

def whole(-k: Bool, -M: Nat, -w: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, in: Mg.In<w, Mg.Ent{i, m, a, b, c}>, ok: St.Rows.Ok(k, M, w, all, rows)) -> Whole<k, all, rows, i, m, a, b, c>:
  match in:
    case Mg.In.here{t, eq}:
      whole_here(k, M, t, all, rows, i, m, a, b, c, (%eq : St.Rows.Ok(k, M, _, all, rows); ok))
    case Mg.In.there{h, t, p, eq}:
      whole(k, M, t, all, rows, i, m, a, b, c, p, St.row_rest(k, M, h, t, all, rows, (%eq : St.Rows.Ok(k, M, _, all, rows); ok)))

# The row of a check at a place
# -----------------------------

# the entry of a check at the place p
type Entry<-k: Bool, -w: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, -p: Nat> is Data:
  Entry{
    m: U32, a: U32, b: U32, c: U32, next: U32, in: Mg.In<w, Mg.Ent{U32.or(U.U(p), 2147483648), m, a, b, c}>, e: {P.At(S.Row, rows, U.U(p)) == S.Row{m, a, b, c, next} : S.Row},
    op: Bo.True(St.Parts.ok(k, m, a, b, c)), nx: St.Num<k, all, next>}

def entry_more(-k: Bool, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, -p: Nat, e: Entry<k, t, all, rows, p>) -> Entry<k, Con{h, t}, all, rows, p>:
  match e:
    case Entry{m, a, b, c, next, in, e, op, nx}:
      Entry{m, a, b, c, next, Mg.In.there{h, t, in, {==}}, e, op, nx}

def entry_eq(
  -k: Bool, -M: Nat, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, +j: Nat, z: Bool, ez: {Nat.is_eq(j, St.Nc(t)) == z : Bool},
  -i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +next: U32, ee: {h == Mg.Ent{i, m, a, b, c} : Mg.Ent}, +ei: {i == U32.or(U.U(Nat.add(St.Nc(t), M)), 2147483648) : U32},
  at: {P.At(S.Row, rows, U.U(Nat.add(St.Nc(t), M))) == S.Row{m, a, b, c, next} : S.Row}, op: Bo.True(St.Parts.ok(k, m, a, b, c)), nx: St.Num<k, all, next>,
  r: Bo.False(Nat.is_eq(j, St.Nc(t))) -> Entry<k, t, all, rows, Nat.add(j, M)>
) -> Entry<k, Con{h, t}, all, rows, Nat.add(j, M)>:
  match z:
    case True{}:
      %Equal.sym(Nat, j, St.Nc(t), K.eq.nat(j, St.Nc(t), ez)) : Entry<k, Con{h, t}, all, rows, Nat.add(_, M)>
      Entry{m, a, b, c, next,
        Mg.In.here{t, (%ei : {Con{h, t} == Con{Mg.Ent{_, m, a, b, c}, t} : Mg.Rows}; Equal.cong(Mg.Ent, Mg.Rows, x => Con{x, t}, h, Mg.Ent{i, m, a, b, c}, ee))},
        at, op, nx}
    case False{}:
      entry_more(k, h, t, all, rows, Nat.add(j, M), r(ez))

def entry_at(
  -k: Bool, -M: Nat, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, +j: Nat, nw: Bool,
  hj: Bo.True(Nat.is_lt(j, Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)))),
  -i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +next: U32, ee: {h == Mg.Ent{i, m, a, b, c} : Mg.Ent}, ei: {i == St.Place(M, nw, t) : U32},
  at: {P.At(S.Row, rows, U.U(St.PlaceN(M, nw, t))) == S.Row{m, a, b, c, next} : S.Row}, op: Bo.True(St.Parts.ok(k, m, a, b, c)), nx: St.Num<k, all, next>,
  r: Bo.True(Nat.is_lt(j, St.Nc(t))) -> Entry<k, t, all, rows, Nat.add(j, M)>
) -> Entry<k, Con{h, t}, all, rows, Nat.add(j, M)>:
  match nw:
    case True{}:
      entry_eq(k, M, h, t, all, rows, j, Nat.is_eq(j, St.Nc(t)), {==}, i, m, a, b, c, next, ee, ei, at, op, nx,
        g => r(Kp.le_ne_lt(j, St.Nc(t), K.lt.le(j, 1n+St.Nc(t), hj), g)))
    case False{}:
      entry_more(k, h, t, all, rows, Nat.add(j, M), r(hj))

def entry_con(
  -k: Bool, -M: Nat, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, +j: Nat, hj: Bo.True(Nat.is_lt(j, St.Nc(Con{h, t}))),
  ok: St.Rows.Ok(k, M, Con{h, t}, all, rows), r: Bo.True(Nat.is_lt(j, St.Nc(t))) -> Entry<k, t, all, rows, Nat.add(j, M)>
) -> Entry<k, Con{h, t}, all, rows, Nat.add(j, M)>:
  match ok:
    case St.Row.Ok{+i, +m, +a, +b, +c, +next, +ee, ei, ea, nz, at, op, bo, nx, _}:
      entry_at(k, M, h, t, all, rows, j, Mg.Ref.is_new(i), (%ee : Bo.True(Nat.is_lt(j, St.Nc(Con{_, t}))); hj), i, m, a, b, c, next, ee, ei, at, op, nx, r)

def entry(-k: Bool, -M: Nat, w: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, +j: Nat, +h: Bo.True(Nat.is_lt(j, St.Nc(w))), +ok: St.Rows.Ok(k, M, w, all, rows)) -> Entry<k, w, all, rows, Nat.add(j, M)>:
  match w:
    case Nil{}:
      K.lt.zero(Entry<k, Nil{}, all, rows, Nat.add(j, M)>, j, h)
    case Con{+x, +t}:
      entry_con(k, M, x, t, all, rows, j, h, ok, g => entry(k, M, t, all, rows, j, g, St.row_rest(k, M, x, t, all, rows, ok)))

# A row that is written
# ---------------------

# v is a new row at a place that no entry has: after those that stay, and before or after those of a check. Or the
# row at p with another end of its chain
type Write<-k: Bool, -M: Nat, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, -p: Nat, -v: S.Row, -nb: Nat, -nc: Nat> is Data:
  Write.new{hb: Bo.True(Nat.is_lt(nb, p)), hc: Bo.True(Bool.or(Nat.is_lt(p, M), Nat.is_le(Nat.add(nc, M), p)))}
  Write.link{
    hb: Bo.True(Nat.is_lt(nb, p)), m: U32, a: U32, b: U32, c: U32, n0: U32, n1: U32, eo: {P.At(S.Row, rows, U.U(p)) == S.Row{m, a, b, c, n0} : S.Row}, ev: {v == S.Row{m, a, b, c, n1} : S.Row},
    nx: St.Num<k, all, n1>}

def or_le(x: Bool, +a: Nat, +b: Nat, +p: Nat, h: Bo.True(Nat.is_le(a, b)), g: Bo.True(Bool.or(x, Nat.is_le(b, p)))) -> Bo.True(Bool.or(x, Nat.is_le(a, p))):
  match x:
    case True{}:
      {==}
    case False{}:
      K.le.trans(a, b, p, h, g)

def write_less(-k: Bool, +M: Nat, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, +p: Nat, -v: S.Row, +h: Mg.Ent, +t: Mg.Rows, q: Write<k, M, all, rows, p, v, St.Nb(Con{h, t}), St.Nc(Con{h, t})>) -> Write<k, M, all, rows, p, v, St.Nb(t), St.Nc(t)>:
  match q:
    case Write.new{hb, hc}:
      Write.new{le_lt(St.Nb(t), St.Nb(Con{h, t}), p, nb_le(h, t), hb),
        or_le(Nat.is_lt(p, M), Nat.add(St.Nc(t), M), Nat.add(St.Nc(Con{h, t}), M), p, add_le(St.Nc(t), St.Nc(Con{h, t}), M, nc_le(h, t)), hc)}
    case Write.link{hb, m, a, b, c, n0, n1, eo, ev, nx}:
      Write.link{le_lt(St.Nb(t), St.Nb(Con{h, t}), p, nb_le(h, t), hb), m, a, b, c, n0, n1, eo, ev, nx}

def write_new(nw: Bool, -k: Bool, +M: Nat, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, +p: Nat, -v: S.Row, +t: Mg.Rows, -G: Data,
  hz: Bo.True(Nat.is_eq(p, St.PlaceN(M, nw, t))),
  hb: Bo.True(Nat.is_lt(Bool.pick(Nat, nw, St.Nb(t), 1n+St.Nb(t)), p)),
  hc: Bo.True(Bool.or(Nat.is_lt(p, M), Nat.is_le(Nat.add(Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)), M), p)))
) -> G:
  Ar.no(G, Equal.trans(Bool, False{}, Nat.is_eq(p, St.PlaceN(M, nw, t)), True{}, Equal.sym(Bool, Nat.is_eq(p, St.PlaceN(M, nw, t)), False{}, new_ne(nw, M, t, p, hb, hc)), hz))

# a row whose chain is written again is one of a check
def link_ok(nw: Bool, +M: Nat, +t: Mg.Rows, +p: Nat, -i: U32, -a: U32, -b: U32, -c: U32, -n1: U32, en: {Mg.Ref.is_new(i) == nw : Bool},
  hz: {p == St.PlaceN(M, nw, t) : Nat}, hb: Bo.True(Nat.is_lt(Bool.pick(Nat, nw, St.Nb(t), 1n+St.Nb(t)), p))
) -> Bo.True(St.Stays(i, a, b, c, n1)):
  match nw:
    case True{}:
      %Equal.sym(Bool, Mg.Ref.is_new(i), True{}, en) : Bo.True(Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, n1)))))))
      {==}
    case False{}:
      Ar.no(Bo.True(St.Stays(i, a, b, c, n1)),
        Equal.trans(Bool, False{}, Nat.is_eq(1n+St.Nb(t), p), True{}, Equal.sym(Bool, Nat.is_eq(1n+St.Nb(t), p), False{}, K.lt.ne(1n+St.Nb(t), p, hb)),
          (%Equal.sym(Nat, p, 1n+St.Nb(t), hz) : Bo.True(Nat.is_eq(1n+St.Nb(t), _)); K.eq.refl(1n+St.Nb(t)))))

def write_here(
  -k: Bool, +M: Nat, -h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, +rows: Lf.Leaf<S.Row>, +p: Nat, -v: S.Row, -R2: Data, nw: Bool,
  +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +next: U32, ee: {h == Mg.Ent{i, m, a, b, c} : Mg.Ent}, ei: {i == St.Place(M, Mg.Ref.is_new(i), t) : U32},
  ea: {S.Ref.at(i) == U.U(St.PlaceN(M, Mg.Ref.is_new(i), t)) : U32}, nz: Bo.False(U32.is_zero(S.Ref.at(i))), at: {P.At(S.Row, rows, U.U(St.PlaceN(M, Mg.Ref.is_new(i), t))) == S.Row{m, a, b, c, next} : S.Row},
  op: Bo.True(St.Parts.ok(k, m, a, b, c)), bo: Bo.True(St.Stays(i, a, b, c, next)),
  +e: {p == St.PlaceN(M, Mg.Ref.is_new(i), t) : Nat},
  q: Write<k, M, all, rows, p, v, St.Nb(Con{Mg.Ent{i, m, a, b, c}, t}), St.Nc(Con{Mg.Ent{i, m, a, b, c}, t})>, r2: R2
) -> St.Row.Ok<k, M, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>:
  match q:
    case Write.new{hb, hc}:
      write_new(Mg.Ref.is_new(i), k, M, all, rows, p, v, t, St.Row.Ok<k, M, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>,
        (%e : Bo.True(Nat.is_eq(p, _)); K.eq.refl(p)), hb, hc)
    case Write.link{hb, +m1, +a1, +b1, +c1, +n0, +n1, eo, ev, nx1}:
      St.Row.Ok{i, m, a, b, c, n1, ee, ei, ea, nz,
        (%e : {P.At(S.Row, P.With(S.Row, rows, U.U(p), v), U.U(_)) == S.Row{m, a, b, c, n1} : S.Row};
         Equal.trans(S.Row, P.At(S.Row, P.With(S.Row, rows, U.U(p), v), U.U(p)), v, S.Row{m, a, b, c, n1}, P.with_same(S.Row, rows, U.U(p), v),
           Equal.trans(S.Row, v, S.Row{m1, a1, b1, c1, n1}, S.Row{m, a, b, c, n1}, ev,
             Equal.cong(S.Row, S.Row, z => set_next(z, n1), S.Row{m1, a1, b1, c1, n0}, S.Row{m, a, b, c, next},
               Equal.trans(S.Row, S.Row{m1, a1, b1, c1, n0}, P.At(S.Row, rows, U.U(p)), S.Row{m, a, b, c, next},
                 Equal.sym(S.Row, P.At(S.Row, rows, U.U(p)), S.Row{m1, a1, b1, c1, n0}, eo),
                 (%Equal.sym(Nat, p, St.PlaceN(M, Mg.Ref.is_new(i), t), e) : {P.At(S.Row, rows, U.U(_)) == S.Row{m, a, b, c, next} : S.Row}; at)))))),
        op, link_ok(Mg.Ref.is_new(i), M, t, p, i, a, b, c, n1, {==}, e, hb), nx1, r2}

def write_other(
  -k: Bool, +M: Nat, -h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, +rows: Lf.Leaf<S.Row>, +d: Nat, f: P.Full(S.Row, d, rows), hf: Bo.True(N.fits(Nu.n32(), P.Pow(d))),
  +p: Nat, hp: Bo.True(Nat.is_lt(p, P.Pow(d))), -v: S.Row, -R2: Data,
  +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +next: U32, ee: {h == Mg.Ent{i, m, a, b, c} : Mg.Ent}, ei: {i == St.Place(M, Mg.Ref.is_new(i), t) : U32},
  ea: {S.Ref.at(i) == U.U(St.PlaceN(M, Mg.Ref.is_new(i), t)) : U32}, nz: Bo.False(U32.is_zero(S.Ref.at(i))), at: {P.At(S.Row, rows, U.U(St.PlaceN(M, Mg.Ref.is_new(i), t))) == S.Row{m, a, b, c, next} : S.Row},
  op: Bo.True(St.Parts.ok(k, m, a, b, c)), bo: Bo.True(St.Stays(i, a, b, c, next)), nx: St.Num<k, all, next>,
  pl: Bo.True(Nat.is_lt(St.PlaceN(M, Mg.Ref.is_new(i), t), P.Pow(d))), e: Bo.False(Nat.is_eq(p, St.PlaceN(M, Mg.Ref.is_new(i), t))), r2: R2
) -> St.Row.Ok<k, M, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>:
  St.Row.Ok{i, m, a, b, c, next, ee, ei, ea, nz,
    Equal.trans(S.Row, P.At(S.Row, P.With(S.Row, rows, U.U(p), v), U.U(St.PlaceN(M, Mg.Ref.is_new(i), t))), P.At(S.Row, rows, U.U(St.PlaceN(M, Mg.Ref.is_new(i), t))), S.Row{m, a, b, c, next},
      P.with_other(S.Row, d, rows, p, St.PlaceN(M, Mg.Ref.is_new(i), t), v, f, hf, hp, pl, e), at),
    op, bo, nx, r2}

def write_if(
  -k: Bool, +M: Nat, -h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, +rows: Lf.Leaf<S.Row>, +d: Nat, f: P.Full(S.Row, d, rows), hf: Bo.True(N.fits(Nu.n32(), P.Pow(d))),
  +p: Nat, hp: Bo.True(Nat.is_lt(p, P.Pow(d))), -v: S.Row, -R2: Data,
  +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +next: U32, ee: {h == Mg.Ent{i, m, a, b, c} : Mg.Ent}, ei: {i == St.Place(M, Mg.Ref.is_new(i), t) : U32},
  ea: {S.Ref.at(i) == U.U(St.PlaceN(M, Mg.Ref.is_new(i), t)) : U32}, nz: Bo.False(U32.is_zero(S.Ref.at(i))), at: {P.At(S.Row, rows, U.U(St.PlaceN(M, Mg.Ref.is_new(i), t))) == S.Row{m, a, b, c, next} : S.Row},
  op: Bo.True(St.Parts.ok(k, m, a, b, c)), bo: Bo.True(St.Stays(i, a, b, c, next)), nx: St.Num<k, all, next>,
  pl: Bo.True(Nat.is_lt(St.PlaceN(M, Mg.Ref.is_new(i), t), P.Pow(d))),
  z: Bool, ez: {Nat.is_eq(p, St.PlaceN(M, Mg.Ref.is_new(i), t)) == z : Bool},
  q: Write<k, M, all, rows, p, v, St.Nb(Con{Mg.Ent{i, m, a, b, c}, t}), St.Nc(Con{Mg.Ent{i, m, a, b, c}, t})>, r2: R2
) -> St.Row.Ok<k, M, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>:
  match z:
    case True{}:
      write_here(k, M, h, t, all, rows, p, v, R2, Mg.Ref.is_new(i), i, m, a, b, c, next, ee, ei, ea, nz, at, op, bo, K.eq.nat(p, St.PlaceN(M, Mg.Ref.is_new(i), t), ez), q, r2)
    case False{}:
      write_other(k, M, h, t, all, rows, d, f, hf, p, hp, v, R2, i, m, a, b, c, next, ee, ei, ea, nz, at, op, bo, nx, pl, ez, r2)

def write_con(
  -k: Bool, +M: Nat, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, +rows: Lf.Leaf<S.Row>, +d: Nat, f: P.Full(S.Row, d, rows), hf: Bo.True(N.fits(Nu.n32(), P.Pow(d))),
  hb: Bo.True(Nat.is_lt(St.Nb(Con{h, t}), P.Pow(d))), hc: Bo.True(Nat.is_le(Nat.add(St.Nc(Con{h, t}), M), P.Pow(d))),
  +p: Nat, hp: Bo.True(Nat.is_lt(p, P.Pow(d))), -v: S.Row, -R2: Data,
  ok: St.Row.Ok<k, M, h, t, all, rows, St.Rows.Ok(k, M, t, all, rows)>, q: Write<k, M, all, rows, p, v, St.Nb(Con{h, t}), St.Nc(Con{h, t})>, r2: R2
) -> St.Row.Ok<k, M, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>:
  match ok:
    case St.Row.Ok{+i, +m, +a, +b, +c, +next, +ee, ei, ea, nz, at, op, bo, nx, _}:
      write_if(k, M, h, t, all, rows, d, f, hf, p, hp, v, R2, i, m, a, b, c, next, ee, ei, ea, nz, at, op, bo, nx,
        place_lt(Mg.Ref.is_new(i), M, t, P.Pow(d), (%ee : Bo.True(Nat.is_lt(St.Nb(Con{_, t}), P.Pow(d))); hb), (%ee : Bo.True(Nat.is_le(Nat.add(St.Nc(Con{_, t}), M), P.Pow(d))); hc)),
        Nat.is_eq(p, St.PlaceN(M, Mg.Ref.is_new(i), t)), {==}, (%ee : Write<k, M, all, rows, p, v, St.Nb(Con{_, t}), St.Nc(Con{_, t})>; q), r2)

def write_ok(
  -k: Bool, +M: Nat, w: Mg.Rows, -all: Mg.Rows, +rows: Lf.Leaf<S.Row>, +d: Nat, +f: P.Full(S.Row, d, rows), +hf: Bo.True(N.fits(Nu.n32(), P.Pow(d))),
  +hb: Bo.True(Nat.is_lt(St.Nb(w), P.Pow(d))), +hc: Bo.True(Nat.is_le(Nat.add(St.Nc(w), M), P.Pow(d))),
  +p: Nat, +hp: Bo.True(Nat.is_lt(p, P.Pow(d))), -v: S.Row,
  +ok: St.Rows.Ok(k, M, w, all, rows), +q: Write<k, M, all, rows, p, v, St.Nb(w), St.Nc(w)>
) -> St.Rows.Ok(k, M, w, all, P.With(S.Row, rows, U.U(p), v)):
  match w:
    case Nil{}:
      Unit{}
    case Con{+h, +t}:
      write_con(k, M, h, t, all, rows, d, f, hf, hb, hc, p, hp, v, St.Rows.Ok(k, M, t, all, P.With(S.Row, rows, U.U(p), v)), ok, q,
        write_ok(k, M, t, all, rows, d, f, hf, nb_lt(h, t, P.Pow(d), hb), nc_lt(h, t, M, P.Pow(d), hc), p, hp, v, St.row_rest(k, M, h, t, all, rows, ok), write_less(k, M, all, rows, p, v, h, t, q)))
