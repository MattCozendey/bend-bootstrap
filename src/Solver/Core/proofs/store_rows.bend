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

# The rows of the store
# =====================

def set_next(r: S.Row, x: U32) -> S.Row:
  match r:
    case S.Row{m, a, b, c, _}:
      S.Row{m, a, b, c, x}

# the whole row of an entry: also what its chain goes on to
type Whole<-k: Bool, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Whole{
    next: U32, e: {P.At(S.Row, rows, i) == S.Row{m, a, b, c, next} : S.Row}, op: {St.Parts.ok(k, m, a, b, c) == True{} : Bool}, nx: St.Num<k, all, next>}

def ent_ok(k: Bool, e: Mg.Ent) -> Bool:
  match e:
    case Mg.Ent{_, m, a, b, c}:
      St.Parts.ok(k, m, a, b, c)

def whole_here(-k: Bool, -t: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, ok: St.Rows.Ok(k, Con{Mg.Ent{i, m, a, b, c}, t}, all, rows)) -> Whole<k, all, rows, i, m, a, b, c>:
  match ok:
    case St.Row.Ok{i2, m2, a2, b2, c2, +next, +ee, ei, at, op, nx, r}:
      Whole{next,
        (%Equal.sym(U32, i, i2, Equal.cong(Mg.Ent, U32, St.ent_i, Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee)) : {P.At(S.Row, rows, _) == S.Row{m, a, b, c, next} : S.Row};
         %Equal.sym(S.Row, S.Row{m, a, b, c, next}, S.Row{m2, a2, b2, c2, next}, Equal.cong(Mg.Ent, S.Row, h => St.ent_row(h, next), Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee)) : {P.At(S.Row, rows, i2) == _ : S.Row};
         at),
        Equal.trans(Bool, St.Parts.ok(k, m, a, b, c), St.Parts.ok(k, m2, a2, b2, c2), True{}, Equal.cong(Mg.Ent, Bool, h => ent_ok(k, h), Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee), op),
        nx}

def whole(-k: Bool, -w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, in: Mg.In<w, Mg.Ent{i, m, a, b, c}>, ok: St.Rows.Ok(k, w, all, rows)) -> Whole<k, all, rows, i, m, a, b, c>:
  match in:
    case Mg.In.here{t, eq}:
      whole_here(k, t, all, rows, i, m, a, b, c, (%eq : St.Rows.Ok(k, _, all, rows); ok))
    case Mg.In.there{h, t, p, eq}:
      whole(k, t, all, rows, i, m, a, b, c, p, St.row_rest(k, h, t, all, rows, (%eq : St.Rows.Ok(k, _, all, rows); ok)))

# the place of an entry
type Place<-w: Mg.Rows, -i: U32> is Data:
  Place{p: Nat, e: {i == U.U(1n+p) : U32}, h: {Nat.is_lt(p, Kp.Len(w)) == True{} : Bool}}

def place_more(-h: Mg.Ent, +t: Mg.Rows, -i: U32, p: Place<t, i>) -> Place<Con{h, t}, i>:
  match p:
    case Place{+p, e, l}:
      Place{p, e, K.lt.succ(p, Kp.Len(t), l)}

def place_here(-k: Bool, +t: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, ok: St.Rows.Ok(k, Con{Mg.Ent{i, m, a, b, c}, t}, all, rows)) -> Place<Con{Mg.Ent{i, m, a, b, c}, t}, i>:
  match ok:
    case St.Row.Ok{i2, m2, a2, b2, c2, next, ee, ei, at, op, nx, r}:
      +q = Kp.Len(t)
      Place{q, Equal.trans(U32, i, i2, U.U(1n+q), Equal.cong(Mg.Ent, U32, St.ent_i, Mg.Ent{i, m, a, b, c}, Mg.Ent{i2, m2, a2, b2, c2}, ee), ei), K.le.lt(q, 1n+q, K.le.refl(1n+q))}

def place(-k: Bool, -w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, in: Mg.In<w, Mg.Ent{i, m, a, b, c}>, ok: St.Rows.Ok(k, w, all, rows)) -> Place<w, i>:
  match in:
    case Mg.In.here{+t, +eq}:
      %Equal.sym(Mg.Rows, w, Con{Mg.Ent{i, m, a, b, c}, t}, eq) : Place<_, i>
      place_here(k, t, all, rows, i, m, a, b, c, (%eq : St.Rows.Ok(k, _, all, rows); ok))
    case Mg.In.there{h, +t, p, +eq}:
      %Equal.sym(Mg.Rows, w, Con{h, t}, eq) : Place<_, i>
      place_more(h, t, i, place(k, t, all, rows, i, m, a, b, c, p, St.row_rest(k, h, t, all, rows, (%eq : St.Rows.Ok(k, _, all, rows); ok))))

# the entry at a place
type Entry<-k: Bool, -w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -p: Nat> is Data:
  Entry{
    m: U32, a: U32, b: U32, c: U32, next: U32, in: Mg.In<w, Mg.Ent{U.U(1n+p), m, a, b, c}>, e: {P.At(S.Row, rows, U.U(1n+p)) == S.Row{m, a, b, c, next} : S.Row},
    op: {St.Parts.ok(k, m, a, b, c) == True{} : Bool}, nx: St.Num<k, all, next>}

def entry_more(-k: Bool, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -p: Nat, e: Entry<k, t, all, rows, p>) -> Entry<k, Con{h, t}, all, rows, p>:
  match e:
    case Entry{m, a, b, c, next, in, e, op, nx}:
      Entry{m, a, b, c, next, Mg.In.there{h, t, in, {==}}, e, op, nx}

def entry_here(-k: Bool, -h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, ok: St.Rows.Ok(k, Con{h, t}, all, rows)) -> Entry<k, Con{h, t}, all, rows, Kp.Len(t)>:
  match ok:
    case St.Row.Ok{i, +m, +a, +b, +c, +next, ee, +ei, at, op, nx, r}:
      Entry{m, a, b, c, next,
        Mg.In.here{t, (%ei : {Con{h, t} == Con{Mg.Ent{_, m, a, b, c}, t} : Mg.Rows}; Equal.cong(Mg.Ent, Mg.Rows, x => Con{x, t}, h, Mg.Ent{i, m, a, b, c}, ee))},
        (%ei : {P.At(S.Row, rows, _) == S.Row{m, a, b, c, next} : S.Row}; at), op, nx}

def entry_if(
  -k: Bool, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, +p: Nat, z: Bool, ez: {Nat.is_eq(p, Kp.Len(t)) == z : Bool}, ok: St.Rows.Ok(k, Con{h, t}, all, rows),
  r: {Nat.is_eq(p, Kp.Len(t)) == False{} : Bool} -> Entry<k, t, all, rows, p>
) -> Entry<k, Con{h, t}, all, rows, p>:
  match z:
    case True{}:
      %Equal.sym(Nat, p, Kp.Len(t), K.eq.nat(p, Kp.Len(t), ez)) : Entry<k, Con{h, t}, all, rows, _>
      entry_here(k, h, t, all, rows, ok)
    case False{}:
      entry_more(k, h, t, all, rows, p, r(ez))

def entry(-k: Bool, w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, +p: Nat, +h: {Nat.is_lt(p, Kp.Len(w)) == True{} : Bool}, +ok: St.Rows.Ok(k, w, all, rows)) -> Entry<k, w, all, rows, p>:
  match w:
    case Nil{}:
      K.lt.zero(Entry<k, Nil{}, all, rows, p>, p, h)
    case Con{+x, +t}:
      entry_if(k, x, t, all, rows, p, Nat.is_eq(p, Kp.Len(t)), {==}, ok,
        g => entry(k, t, all, rows, p, Kp.le_ne_lt(p, Kp.Len(t), K.lt.le(p, 1n+Kp.Len(t), h), g), St.row_rest(k, x, t, all, rows, ok)))

# A row that is written
# ---------------------

# v is a new row after those of w; or the row at p with another end of its chain
type Write<-k: Bool, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -p: Nat, -v: S.Row, -l: Nat> is Data:
  Write.new{h: {Nat.is_lt(l, p) == True{} : Bool}}
  Write.link{
    m: U32, a: U32, b: U32, c: U32, n0: U32, n1: U32, eo: {P.At(S.Row, rows, U.U(p)) == S.Row{m, a, b, c, n0} : S.Row}, ev: {v == S.Row{m, a, b, c, n1} : S.Row},
    nx: St.Num<k, all, n1>}

def write_less(-k: Bool, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, +p: Nat, -v: S.Row, +l: Nat, q: Write<k, all, rows, p, v, 1n+l>) -> Write<k, all, rows, p, v, l>:
  match q:
    case Write.new{h}:
      Write.new{K.lt.pred(l, p, h)}
    case Write.link{m, a, b, c, n0, n1, eo, ev, nx}:
      Write.link{m, a, b, c, n0, n1, eo, ev, nx}

def write_here(
  -k: Bool, -h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, +rows: Ar.Tree<S.Row>, +p: Nat, -v: S.Row, -R: Data, -R2: Data,
  +e: {p == 1n+Kp.Len(t) : Nat}, ok: St.Row.Ok<k, h, t, all, rows, R>, q: Write<k, all, rows, p, v, 1n+Kp.Len(t)>, r2: R2
) -> St.Row.Ok<k, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>:
  match ok q:
    case ok Write.new{l}:
      Ar.no(St.Row.Ok<k, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>,
        Equal.trans(Bool, False{}, Nat.is_eq(1n+Kp.Len(t), p), True{},
          Equal.sym(Bool, Nat.is_eq(1n+Kp.Len(t), p), False{}, K.lt.ne(1n+Kp.Len(t), p, l)),
          (%Equal.sym(Nat, p, 1n+Kp.Len(t), e) : {Nat.is_eq(1n+Kp.Len(t), _) == True{} : Bool}; K.eq.refl(1n+Kp.Len(t)))))
    case St.Row.Ok{+i, +m, +a, +b, +c, +next, ee, +ei, at, op, nx, r} Write.link{+m1, +a1, +b1, +c1, +n0, +n1, eo, ev, nx1}:
      +ip = Equal.trans(U32, i, U.U(1n+Kp.Len(t)), U.U(p), ei, Equal.cong(Nat, U32, z => U.U(z), 1n+Kp.Len(t), p, Equal.sym(Nat, p, 1n+Kp.Len(t), e)))
      St.Row.Ok{i, m, a, b, c, n1, ee, ei,
        (%Equal.sym(U32, i, U.U(p), ip) : {P.At(S.Row, P.With(S.Row, rows, U.U(p), v), _) == S.Row{m, a, b, c, n1} : S.Row};
         Equal.trans(S.Row, P.At(S.Row, P.With(S.Row, rows, U.U(p), v), U.U(p)), v, S.Row{m, a, b, c, n1}, P.with_same(S.Row, rows, U.U(p), v),
           Equal.trans(S.Row, v, S.Row{m1, a1, b1, c1, n1}, S.Row{m, a, b, c, n1}, ev,
             Equal.cong(S.Row, S.Row, z => set_next(z, n1), S.Row{m1, a1, b1, c1, n0}, S.Row{m, a, b, c, next},
               Equal.trans(S.Row, S.Row{m1, a1, b1, c1, n0}, P.At(S.Row, rows, U.U(p)), S.Row{m, a, b, c, next},
                 Equal.sym(S.Row, P.At(S.Row, rows, U.U(p)), S.Row{m1, a1, b1, c1, n0}, eo),
                 (%ip : {P.At(S.Row, rows, _) == S.Row{m, a, b, c, next} : S.Row}; at)))))),
        op, nx1, r2}

def write_other(
  -k: Bool, -h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, +rows: Ar.Tree<S.Row>, +d: Nat, f: P.Full(S.Row, d, rows), hf: {N.fits(32n, P.Pow(d)) == True{} : Bool},
  hw: {Nat.is_lt(1n+Kp.Len(t), P.Pow(d)) == True{} : Bool}, +p: Nat, hp: {Nat.is_lt(p, P.Pow(d)) == True{} : Bool}, -v: S.Row, -R: Data, -R2: Data,
  e: {Nat.is_eq(p, 1n+Kp.Len(t)) == False{} : Bool}, ok: St.Row.Ok<k, h, t, all, rows, R>, r2: R2
) -> St.Row.Ok<k, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>:
  match ok:
    case St.Row.Ok{+i, +m, +a, +b, +c, +next, ee, +ei, at, op, nx, r}:
      St.Row.Ok{i, m, a, b, c, next, ee, ei,
        Equal.trans(S.Row, P.At(S.Row, P.With(S.Row, rows, U.U(p), v), i), P.At(S.Row, rows, i), S.Row{m, a, b, c, next},
          (%Equal.sym(U32, i, U.U(1n+Kp.Len(t)), ei) : {P.At(S.Row, P.With(S.Row, rows, U.U(p), v), _) == P.At(S.Row, rows, _) : S.Row};
           P.with_other(S.Row, d, rows, p, 1n+Kp.Len(t), v, f, hf, hp, hw, e)),
          at),
        op, nx, r2}

def write_if(
  -k: Bool, -h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, +rows: Ar.Tree<S.Row>, +d: Nat, f: P.Full(S.Row, d, rows), hf: {N.fits(32n, P.Pow(d)) == True{} : Bool},
  hw: {Nat.is_lt(1n+Kp.Len(t), P.Pow(d)) == True{} : Bool}, +p: Nat, hp: {Nat.is_lt(p, P.Pow(d)) == True{} : Bool}, -v: S.Row, -R: Data, -R2: Data,
  z: Bool, e: {Nat.is_eq(p, 1n+Kp.Len(t)) == z : Bool}, ok: St.Row.Ok<k, h, t, all, rows, R>, q: Write<k, all, rows, p, v, 1n+Kp.Len(t)>, r2: R2
) -> St.Row.Ok<k, h, t, all, P.With(S.Row, rows, U.U(p), v), R2>:
  match z:
    case True{}:
      write_here(k, h, t, all, rows, p, v, R, R2, K.eq.nat(p, 1n+Kp.Len(t), e), ok, q, r2)
    case False{}:
      write_other(k, h, t, all, rows, d, f, hf, hw, p, hp, v, R, R2, e, ok, r2)

def write_ok(
  -k: Bool, w: Mg.Rows, -all: Mg.Rows, +rows: Ar.Tree<S.Row>, +d: Nat, +f: P.Full(S.Row, d, rows), +hf: {N.fits(32n, P.Pow(d)) == True{} : Bool},
  +hw: {Nat.is_lt(Kp.Len(w), P.Pow(d)) == True{} : Bool}, +p: Nat, +hp: {Nat.is_lt(p, P.Pow(d)) == True{} : Bool}, -v: S.Row,
  +ok: St.Rows.Ok(k, w, all, rows), +q: Write<k, all, rows, p, v, Kp.Len(w)>
) -> St.Rows.Ok(k, w, all, P.With(S.Row, rows, U.U(p), v)):
  match w:
    case Nil{}:
      Unit{}
    case Con{h, +t}:
      write_if(k, h, t, all, rows, d, f, hf, hw, p, hp, v, St.Rows.Ok(k, t, all, rows), St.Rows.Ok(k, t, all, P.With(S.Row, rows, U.U(p), v)),
        Nat.is_eq(p, 1n+Kp.Len(t)), {==}, ok, q,
        write_ok(k, t, all, rows, d, f, hf, K.lt.pred(Kp.Len(t), P.Pow(d), hw), p, hp, v, St.row_rest(k, h, t, all, rows, ok), write_less(k, all, rows, p, v, Kp.Len(t), q)))
