import Base
import ../../../Shared/shared.bend as Sd
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../read.bend as R
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./store_keep.bend as Kp
import ./store_loose.bend as Lo
import ./store_name.bend as Nm
import ./store_mat.bend as Ma
import ./store_bits.bend as B
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ./top_data.bend as Da
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./top_over.bend as Ov
import ../../../Shared/proofs/split.bend as By

# A letter of the reader's names
# ==============================

# The bytes
# ---------

def low_pad(w: Nat, -d: Nat, b: Word(w)) -> {Sd.Word.low(w, d, Sd.Word.pad(w, d, b)) == b : Word(w)}:
  match w b:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{x, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{x, z}, Sd.Word.low(p, d, Sd.Word.pad(p, d, t)), t, low_pad(p, d, t))

def byte_back(+b: Word(8n)) -> {Sd.Byte.from_u32(Sd.Byte.to_u32(b)) == b : Word(8n)}:
  low_pad(8n, 24n, b)

# One letter at each place
# ------------------------

def lt_not(-G: Type, a: Nat, h: {Nat.is_lt(a, a) == True{} : Bool}) -> G:
  match a:
    case 0n:
      K.ff(G, h)
    case 1n+p:
      lt_not(G, p, h)

def above(-G: Type, -h: Se.Lt, +t: Se.Lts, -rows: Ar.Tree<R.Letter>, k: Se.LtOk<h, t, rows, Se.LtsOk(t, rows)>, +ft: {N.fits(32n, Se.Len(t)) == True{} : Bool}, -e: Se.Lt, ep: {Se.Place(h) == Se.Place(e) : U32}, r: Se.Row.Is<t, rows, e>) -> G:
  match r:
    case Se.Row.Is{_, _, _, sm}:
      lt_not(G, Se.Len(t),
        (%Se.place_nat(t, Se.Place(h), Se.ei_of(h, t, rows, Se.one_of(h, t, rows, Se.LtsOk(t, rows), k)), ft) : {Nat.is_lt(_, Se.Len(t)) == True{} : Bool};
         %Equal.sym(U32, Se.Place(h), Se.Place(e), ep) : {Nat.is_lt(U32.to_nat(_), Se.Len(t)) == True{} : Bool};
         sm))

def place_one(l: Se.Lts, -rows: Ar.Tree<R.Letter>, +ok: Se.LtsOk(l, rows), fl: {N.fits(32n, Se.Len(l)) == True{} : Bool}, -e: Se.Lt, -e2: Se.Lt, ep: {Se.Place(e) == Se.Place(e2) : U32}, x: Se.In<l, e>, y: Se.In<l, e2>) -> {e == e2 : Se.Lt}:
  match l:
    case Nil{}:
      Se.in_nil(e, {e == e2 : Se.Lt}, x)
    case Con{+h, +t}:
      +ft = N.fits.le(32n, Se.Len(t), 1n+Se.Len(t), K.lt.weak(Se.Len(t), 1n+Se.Len(t), Se.lt_next(Se.Len(t))), fl)
      {\{Se.Was.now: a => \{Se.Was.now: b => Equal.trans(Se.Lt, e, h, e2, a, Equal.sym(Se.Lt, e2, h, b)); \{Se.Was.old: q3 => above({e == e2 : Se.Lt}, h, t, rows, ok, ft, e2, (%a : {Se.Place(_) == Se.Place(e2) : U32}; ep), Se.row_is(t, rows, e2, Se.rest_of(h, t, rows, Se.LtsOk(t, rows), ok), q3, ft)); \{}}}; \{Se.Was.old: q3 => \{Se.Was.now: b => above({e == e2 : Se.Lt}, h, t, rows, ok, ft, e, (%b : {Se.Place(_) == Se.Place(e) : U32}; Equal.sym(U32, Se.Place(e), Se.Place(e2), ep)), Se.row_is(t, rows, e, Se.rest_of(h, t, rows, Se.LtsOk(t, rows), ok), q3, ft)); \{Se.Was.old: q22 => place_one(t, rows, Se.rest_of(h, t, rows, Se.LtsOk(t, rows), ok), ft, e, e2, ep, q3, q22); \{}}}; \{}}} : @x2: Se.Was<h, t, e> -> @y2: Se.Was<h, t, e2> -> {e == e2 : Se.Lt}}(Se.was(h, t, e, x), Se.was(h, t, e2, y))

# the names of one place are one
def name_at(+l: Se.Lts, -rows: Ar.Tree<R.Letter>, ok: Se.LtsOk(l, rows), fl: {N.fits(32n, Se.Len(l)) == True{} : Bool}, -i: U32, -k: Mg.Name, -k2: Mg.Name, x: Rn.At<l, i, k>, y: Rn.At<l, i, k2>) -> {k == k2 : Mg.Name}:
  match x y:
    case Rn.At{b, p, n, in} Rn.At{b2, p2, n2, in2}:
      Equal.cong(Se.Lt, Mg.Name, z => Rn.Lt.k(z), Se.Lt{i, b, p, n, k}, Se.Lt{i, b2, p2, n2, k2}, place_one(l, rows, ok, fl, Se.Lt{i, b, p, n, k}, Se.Lt{i, b2, p2, n2, k2}, {==}, in, in2))

# the letter that a walk found is the name
def found_parts(+l: Se.Lts, -rows: Ar.Tree<R.Letter>, ok: Se.LtsOk(l, rows), fl: {N.fits(32n, Se.Len(l)) == True{} : Bool}, -i: U32, +bt: Word(8n), -p: U32, -k: Mg.Name, +kp: Mg.Name, nz: {U32.is_zero(i) == False{} : Bool}, a: Rn.At<l, p, kp>, x: Rn.Parts<l, i, Sd.Byte.to_u32(bt), p, k>) -> {k == Con{bt, kp} : Mg.Name}:
  match x:
    case Rn.Parts.nil{ei, _}:
      Rn.ff2({k == Con{bt, kp} : Mg.Name}, U32.is_zero(i), (%Equal.sym(U32, i, 0, ei) : {U32.is_zero(_) == True{} : Bool}; {==}), nz)
    case Rn.Parts.con{+c, +r, ek, eb, pr}:
      Equal.trans(Mg.Name, k, Con{c, r}, Con{bt, kp}, ek,
        (%Equal.sym(Word(8n), c, bt, (%byte_back(bt) : {c == _ : Word(8n)}; %Equal.sym(U32, Sd.Byte.to_u32(bt), Sd.Byte.to_u32(c), eb) : {c == Sd.Byte.from_u32(_) : Word(8n)}; Equal.sym(Word(8n), Sd.Byte.from_u32(Sd.Byte.to_u32(c)), c, byte_back(c)))) : {Con{_, r} == Con{bt, kp} : Mg.Name};
         %Equal.sym(Mg.Name, r, kp, name_at(l, rows, ok, fl, p, r, kp, pr, a)) : {Con{bt, _} == Con{bt, kp} : Mg.Name};
         {==}))

# No letter with the parts
# ------------------------

def Go(-b: U32, -p: U32, -all: Se.Lts, -heads: Ar.Tree<U32>, -d: Nat) -> Data:
  Se.Reach<all, P.At(U32, heads, U.U(Rn.Bucket(d, b, p))), b, p>

def has_go(+t: Se.Lts, +b: U32, +p: U32, -all: Se.Lts, -heads: Ar.Tree<U32>, -d: Nat, +nb: {U32.is_zero(b) == False{} : Bool}, h: {Se.Has(t, b, p) == True{} : Bool}, k: Rn.Linked(t, all, heads, d)) -> Go(b, p, all, heads, d):
  match t:
    case Nil{}:
      K.ff(Go(b, p, all, heads, d), h)
    case Con{Se.Lt{_, +b2, +p2, _, _}, +t}:
      Ar.Both{x, +y} = k
      By.bool.of(Se.Miss(b, p, b2, p2), z => @h2: {Bool.or(z, Se.Has(t, b, p)) == True{} : Bool} -> Go(b, p, all, heads, d), +ms => h2 => {\{Rn.Link.zero: e => Rn.ff2(Go(b, p, all, heads, d), U32.is_zero(b), e, nb); \{Rn.Link.some: r => r; \{}}} : @k2: Rn.Link<b, p, all, heads, d> -> Go(b, p, all, heads, d)}((%Equal.sym(U32, b, b2, Se.miss_b(b, p, b2, p2, ms)) : Rn.Link<_, p, all, heads, d>; %Equal.sym(U32, p, p2, Se.miss_p(b, p, b2, p2, ms)) : Rn.Link<b2, _, all, heads, d>; x)), +ms => h2 => has_go(t, b, p, all, heads, d, nb, h2, y))(h)

# The tables with a letter more
# -----------------------------

def len(M: Mg.Names) -> Nat:
  List.length(&2, Mg.Name, M)

# what the reader has after it looked for a byte before a name
type Byte<-l: Se.Lts, -M: Mg.Names, -e: Nat, -k: Mg.Name, -r: R.Named> is Data:
  Byte.no{n: Da.NM, eq: {r == R.Named{Da.na(n), 0} : R.Named}, z: {Ov.NM.room(n) == 0 : U32}}
  Byte.on{n: Da.NM, l2: Se.Lts, x: U32, eq: {r == R.Named{Da.na(n), x} : R.Named}, up: Se.Sub<l, l2>, tb: Rn.Tb<n, l2, M, e>, at: Rn.At<l2, x, k>}

def tb_letter(
  +rows: Ar.Tree<R.Letter>, +heads: Ar.Tree<U32>, +dense: Ar.Tree<U32>, +d: Nat, +v: Se.Lts, +M: Mg.Names, +ln: Nat, el: {ln == len(M) : Nat}, +e: Nat,
  +hd: {Nat.is_le(d, 24n) == True{} : Bool}, he: {Nat.is_le(e, 24n) == True{} : Bool},
  +fr: P.Full(R.Letter, d, rows), +fh: P.Full(U32, d, heads), fd: P.Full(U32, d, dense),
  ok: Se.LtsOk(v, rows), +lk: Rn.Linked(v, v, heads, d), +hv: Ar.All<U32, x => Se.Nx<v, x>, heads>,
  de: Rn.Dense(v, dense, M), cv: Rn.Covered(Rn.Rest(M), v, dense), +bl: Rn.Blank(P.Pow(d), dense, Se.Len(v)), l1: {Nat.is_eq(Se.Len(v), 0n) == False{} : Bool},
  m1: {Nat.is_eq(len(M), 0n) == False{} : Bool}, ms: {Nat.is_le(len(M), P.Pow(e)) == True{} : Bool},
  +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: {U32.is_zero(Sd.Byte.to_u32(bt)) == False{} : Bool}, a: Rn.At<v, p, kp>, +hc: {Nat.is_lt(Se.Len(v), P.Pow(d)) == True{} : Bool},
  f: Go(Sd.Byte.to_u32(bt), p, v, heads, d) -> Empty, +g: Nat, +eg: {g == Rn.Bucket(d, Sd.Byte.to_u32(bt), p) : Nat}
) -> Rn.Tb<Da.NM{P.With(R.Letter, rows, U.U(Se.Len(v)), R.Letter{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g))}), P.With(U32, heads, U.U(g), U.U(Se.Len(v))), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(Se.Len(v))), U.U(P.Pow(d)), dense, U.U(ln), U.U(P.Pow(e))},
    Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, M, e>:
  match a:
    case Rn.At{pb, pp, pn, ip}:
      %Equal.sym(Nat, ln, len(M), el) : Rn.Tb<Da.NM{P.With(R.Letter, rows, U.U(Se.Len(v)), R.Letter{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g))}), P.With(U32, heads, U.U(g), U.U(Se.Len(v))), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(Se.Len(v))), U.U(P.Pow(d)), dense, U.U(_), U.U(P.Pow(e))},
        Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, M, e>
      Rn.Tb{P.With(R.Letter, rows, U.U(Se.Len(v)), R.Letter{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g))}), P.With(U32, heads, U.U(g), U.U(Se.Len(v))), dense, d,
        Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, {==}, {==}, hd, he,
        P.with_full(R.Letter, d, rows, U.U(Se.Len(v)), R.Letter{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g))}, fr),
        P.with_full(U32, d, heads, U.U(g), U.U(Se.Len(v)), fh), fd,
        Se.LtOk.next{U.U(Se.Len(v)), p, P.At(U32, heads, U.U(g)), bt, kp, {==}, {==}, l1,
          P.with_same(R.Letter, rows, U.U(Se.Len(v)), R.Letter{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g))}), nb, pb, pp, pn, ip,
          P.at_all(U32, x => Se.Nx<v, x>, heads, U.U(g), hv), By.bool(Se.Has(v, Sd.Byte.to_u32(bt), p), z => @g2: (@h: {z == True{} : Bool} -> Go(Sd.Byte.to_u32(bt), p, v, heads, d)) -> {z == False{} : Bool}, g2 => Empty.absurd({True{} == False{} : Bool}, f(g2({==}))), g2 => {==})(h => has_go(v, Sd.Byte.to_u32(bt), p, v, heads, d, nb, h, lk)),
          Rn.rows_keep(v, rows, R.Letter{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g))}, d, fr, Rn.pow_fit(d, hd), Se.Len(v), hc, K.le.refl(Se.Len(v)), ok)},
        Ar.Both{
          Rn.Link.some{ (%eg : Se.Reach<Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, P.At(U32, P.With(U32, heads, U.U(g), U.U(Se.Len(v))), U.U(_)), Sd.Byte.to_u32(bt), p>; %Equal.sym(U32, P.At(U32, P.With(U32, heads, U.U(g), U.U(Se.Len(v))), U.U(g)), U.U(Se.Len(v)), P.with_same(U32, heads, U.U(g), U.U(Se.Len(v)))) : Se.Reach<Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, _, Sd.Byte.to_u32(bt), p>; Se.Reach.here{P.At(U32, heads, U.U(g)), Con{bt, kp}, Se.In.here{v, {==}}})},
          Rn.linked_up(v, v, heads, d, fh, Rn.pow_fit(d, hd), g, (%Equal.sym(Nat, g, Rn.Bucket(d, Sd.Byte.to_u32(bt), p), eg) : {Nat.is_lt(_, P.Pow(d)) == True{} : Bool}; Rn.bucket_low(d, Sd.Byte.to_u32(bt), p)), U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, Con{bt, kp}, lk)},
        P.with_all(U32, x2 => Se.Nx<Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, x2>, heads, U.U(g), U.U(Se.Len(v)), Rn.firsts_up(Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v, heads, hv), Se.Nx.some{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}, Se.In.here{v, Equal.cong(Se.Lt, Se.Lts, z2 => Con{z2, v}, Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, {==})}}),
        Ar.Both{Rn.Num.none{Rn.blank_new(dense, Se.Len(v), P.Pow(d), hc, bl)}, de},
        Rn.cov_up(Rn.Rest(M), Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v, dense, cv),
        Rn.blank_more(P.Pow(d), dense, Se.Len(v), bl), K.lt.le(Se.Len(v), P.Pow(d), hc), {==}, m1, ms}

# The walk from the first letter of a chain
# -----------------------------------------

def or_ones(n: Nat, x: Word(n)) -> {Word.or(n, x, Word.not(n, Word.zero(n))) == Word.not(n, Word.zero(n)) : Word(n)}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.or(p, t, Word.not(p, Word.zero(p))), Word.not(p, Word.zero(p)), or_ones(p, t))
    case 1n++p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.or(p, t, Word.not(p, Word.zero(p))), Word.not(p, Word.zero(p)), or_ones(p, t))

# the tables of the reader, with n as numbers
def NMs(rows: Ar.Tree<R.Letter>, heads: Ar.Tree<U32>, dense: Ar.Tree<U32>, +d: Nat, c: Nat, M: Mg.Names, e: Nat) -> Da.NM:
  Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}

def lt_back(+c: Nat, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, ls: {Nat.is_le(c, P.Pow(d)) == True{} : Bool}, ez: {U32.is_lt(U.U(c), U.U(P.Pow(d))) == True{} : Bool}) -> {Nat.is_lt(c, P.Pow(d)) == True{} : Bool}:
  %P.lt_u(c, P.Pow(d), N.fits.le(32n, c, P.Pow(d), ls, Rn.pow_fit(d, hd)), Rn.pow_fit(d, hd)) : {_ == True{} : Bool}
  ez

def byte_on(-l: Se.Lts, -k: Mg.Name, +rows: Ar.Tree<R.Letter>, +heads: Ar.Tree<U32>, +dense: Ar.Tree<U32>, +d: Nat, +c: Nat, +M: Mg.Names, +e: Nat, -i: U32, +g: U32, +first: U32, +b: U32, +p: U32, +nk: Se.Lt, +v: Se.Lts, el: {v == l : Se.Lts},
  r: Ar.Both<Rn.Tb<Da.NM{P.With(R.Letter, rows, U.U(c), R.Letter{b, p, first}), P.With(U32, heads, g, U.U(c)), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(c)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, Con{nk, v}, M, e>, Rn.At<Con{nk, v}, U.U(c), k>>) ->
  Byte<l, M, e, k, R.Name.put(1n, i, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), g, first, b, p)>:
  match r:
    case Ar.Both{tb, at}:
      %el : Byte<_, M, e, k, R.Name.put(1n, i, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), g, first, b, p)>
      %Equal.sym(Array<R.Letter>, Array.set(R.Letter, Ar.arr(R.Letter, rows), U.U(c), R.Letter{b, p, first}), Ar.arr(R.Letter, P.With(R.Letter, rows, U.U(c), R.Letter{b, p, first})), P.set_is(R.Letter, rows, U.U(c), R.Letter{b, p, first})) :
        Byte<v, M, e, k, R.Named{R.Names{_, Array.set(U32, Ar.arr(U32, heads), g, U.U(c)), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(c)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e))}, U.U(c)}>
      %Equal.sym(Array<U32>, Array.set(U32, Ar.arr(U32, heads), g, U.U(c)), Ar.arr(U32, P.With(U32, heads, g, U.U(c))), P.set_is(U32, heads, g, U.U(c))) :
        Byte<v, M, e, k, R.Named{R.Names{Ar.arr(R.Letter, P.With(R.Letter, rows, U.U(c), R.Letter{b, p, first})), _, U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(c)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e))}, U.U(c)}>
      Byte.on{Da.NM{P.With(R.Letter, rows, U.U(c), R.Letter{b, p, first}), P.With(U32, heads, g, U.U(c)), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(c)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))},
        Con{nk, v}, U.U(c), {==}, Se.Sub.more{nk, v, Se.Sub.same{{==}}, {==}}, tb, at}

# the name by the finder
def Look(n: Da.NM, +b: U32, +p: U32) -> R.Named:
  match n:
    case Da.NM{rows, heads, mask, count, room, dense, used, most}:
      R.Name.look(Ar.arr(R.Letter, rows), Ar.arr(U32, heads), mask, count, room, Ar.arr(U32, dense), used, most, b, p)

# the letter at i has the parts, so it is the name
def guess_hit(+l: Se.Lts, +rows: Ar.Tree<R.Letter>, +heads: Ar.Tree<U32>, +dense: Ar.Tree<U32>, +d: Nat, +v: Se.Lts, +el: {v == l : Se.Lts}, +M: Mg.Names, +e: Nat,
  +ok: Se.LtsOk(v, rows), +l1: {Nat.is_eq(Se.Len(v), 0n) == False{} : Bool}, +fl: {N.fits(32n, Se.Len(v)) == True{} : Bool}, tb: Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, l, M, e>,
  +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: {U32.is_zero(Sd.Byte.to_u32(bt)) == False{} : Bool}, a: Rn.At<v, p, kp>, +i: U32, -b2: U32, -p2: U32, +n2: U32, -k2: Mg.Name, +in: Se.In<v, Se.Lt{i, b2, p2, n2, k2}>, eb: {b2 == Sd.Byte.to_u32(bt) : U32}, ep: {p2 == p : U32}) ->
  Byte<l, M, e, Con{bt, kp}, R.Name.guessed(True{}, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p, i)>:
  +on : Se.In<v, Se.Lt{i, Sd.Byte.to_u32(bt), p, n2, k2}> = (%eb : Se.In<v, Se.Lt{i, _, p, n2, k2}>; %ep : Se.In<v, Se.Lt{i, b2, _, n2, k2}>; in)
  +nz = By.bool.of(U32.is_zero(i), z => {U32.is_zero(i) == False{} : Bool}, +e2 => Empty.absurd({U32.is_zero(i) == False{} : Bool}, Se.reach_zero(v, rows, ok, fl, Se.zero_at(v, rows, ok, l1), i, Sd.Byte.to_u32(bt), p, nb, Se.Reach.here{n2, k2, on}, U.zero.eq(i, e2))), +e2 => e2)
  Byte.on{Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, l, i, {==}, Se.Sub.same{{==}}, tb,
    (%el : Rn.At<_, i, Con{bt, kp}>;
     %found_parts(v, rows, ok, fl, i, bt, p, k2, kp, nz, a, Rn.parts(v, rows, ok, i, Sd.Byte.to_u32(bt), p, n2, k2, on)) : Rn.At<v, i, _>;
     Rn.At{Sd.Byte.to_u32(bt), p, n2, on})}

def byte_tables(+n: Da.NM, +l: Se.Lts, +M: Mg.Names, +e: Nat, +tb: Rn.Tb<n, l, M, e>, +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: {U32.is_zero(Sd.Byte.to_u32(bt)) == False{} : Bool}, +a: Rn.At<l, p, kp>, t: Rn.Tb<n, l, M, e>) ->
  Byte<l, M, e, Con{bt, kp}, R.Name.byte(Da.na(n), Sd.Byte.to_u32(bt), p)>:
  match t:
    case Rn.Tb{+rows, +heads, +dense, +d, +v, +el, +en, +hd, _, _, _, _, +ok, _, _, _, _, _, +ls, +l1, _, _}:
      +old = {\{Rn.Tb: +rows2 => +heads2 => +dense2 => +d2 => +v2 => +el2 => +en2 => +hd2 => +he => +fr => +fh => +fd => +ok2 => +lk => +hv => +de => +cv => +bl => +ls2 => +l12 => +m1 => +ms => (%Equal.sym(Da.NM, n, NMs(rows2, heads2, dense2, d2, Se.Len(v2), M, e), en2) : Byte<l, M, e, Con{bt, kp}, Look(_, Sd.Byte.to_u32(bt), p)>; +g = Rn.Bucket(d2, Sd.Byte.to_u32(bt), p); +fl = N.fits.le(32n, Se.Len(v2), P.Pow(d2), ls2, Rn.pow_fit(d2, hd2)); +hx = R.Letter.hash(Sd.Byte.to_u32(bt), p); %Equal.sym(U32, U32.and(hx, U32.sub(U.U(P.Pow(d2)), 1)), U.U(g), Equal.sym(U32, U.U(Tp.Place(d2, hx)), P.Wrap(U.U(P.Pow(d2)), hx), T.u_nat(P.Wrap(U.U(P.Pow(d2)), hx)))) : Byte<l, M, e, Con{bt, kp}, R.Name.first(Array.get(U32, Ar.arr(U32, heads2), _), Ar.arr(R.Letter, rows2), U32.sub(U.U(P.Pow(d2)), 1), U.U(Se.Len(v2)), U.U(P.Pow(d2)), Ar.arr(U32, dense2), U.U(len(M)), U.U(P.Pow(e)), _, Sd.Byte.to_u32(bt), p)>; %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, heads2), U.U(g)), (Ar.arr(U32, heads2), P.At(U32, heads2, U.U(g))), P.get_is(U32, heads2, U.U(g))) : Byte<l, M, e, Con{bt, kp}, R.Name.first(_, Ar.arr(R.Letter, rows2), U32.sub(U.U(P.Pow(d2)), 1), U.U(Se.Len(v2)), U.U(P.Pow(d2)), Ar.arr(U32, dense2), U.U(len(M)), U.U(P.Pow(e)), U.U(g), Sd.Byte.to_u32(bt), p)>; +i0 = P.At(U32, heads2, U.U(g)); +nx = P.at_all(U32, x => Se.Nx<v2, x>, heads2, U.U(g), hv); {\{Se.Sought.no: +i => q => ex => z => no2 => (%Equal.sym(R.Seek, R.Seek.go(S.Steps.of(i0), R.Seek{Ar.arr(R.Letter, rows2), i0, U32.is_zero(i0)}, Sd.Byte.to_u32(bt), p), R.Seek{Ar.arr(R.Letter, rows2), i, q}, ex) : Byte<l, M, e, Con{bt, kp}, R.Name.found(_, Ar.arr(U32, heads2), U32.sub(U.U(P.Pow(d2)), 1), U.U(Se.Len(v2)), U.U(P.Pow(d2)), Ar.arr(U32, dense2), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>; %Equal.sym(Bool, U32.is_zero(i), True{}, z) : Byte<l, M, e, Con{bt, kp}, R.Name.put(Bool.pick(Nat, _, Bool.pick(Nat, U32.is_lt(U.U(Se.Len(v2)), U.U(P.Pow(d2))), 1n, 2n), 0n), i, Ar.arr(R.Letter, rows2), Ar.arr(U32, heads2), U32.sub(U.U(P.Pow(d2)), 1), U.U(Se.Len(v2)), U.U(P.Pow(d2)), Ar.arr(U32, dense2), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>; By.bool.of(U32.is_lt(U.U(Se.Len(v2)), U.U(P.Pow(d2))), z2 => Byte<l, M, e, Con{bt, kp}, R.Name.put(Bool.pick(Nat, z2, 1n, 2n), i, Ar.arr(R.Letter, rows2), Ar.arr(U32, heads2), U32.sub(U.U(P.Pow(d2)), 1), U.U(Se.Len(v2)), U.U(P.Pow(d2)), Ar.arr(U32, dense2), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>, ez => byte_on(l, Con{bt, kp}, rows2, heads2, dense2, d2, Se.Len(v2), M, e, i, U.U(g), i0, Sd.Byte.to_u32(bt), p, Se.Lt{U.U(Se.Len(v2)), Sd.Byte.to_u32(bt), p, i0, Con{bt, kp}}, v2, el2, Ar.Both{ (%Equal.sym(U32, i0, P.At(U32, heads2, U.U(g)), {==}) : Rn.Tb<Da.NM{P.With(R.Letter, rows2, U.U(Se.Len(v2)), R.Letter{Sd.Byte.to_u32(bt), p, _}), P.With(U32, heads2, U.U(g), U.U(Se.Len(v2))), U32.sub(U.U(P.Pow(d2)), 1), U32.inc(U.U(Se.Len(v2))), U.U(P.Pow(d2)), dense2, U.U(len(M)), U.U(P.Pow(e))}, Con{Se.Lt{U.U(Se.Len(v2)), Sd.Byte.to_u32(bt), p, _, Con{bt, kp}}, v2}, M, e>; tb_letter(rows2, heads2, dense2, d2, v2, M, len(M), {==}, e, hd2, he, fr, fh, fd, ok2, lk, hv, de, cv, bl, l12, m1, ms, bt, p, kp, nb, (%Equal.sym(Se.Lts, v2, l, el2) : Rn.At<_, p, kp>; a), lt_back(Se.Len(v2), d2, hd2, ls2, ez), r => no2((%Equal.sym(U32, i0, P.At(U32, heads2, U.U(g)), {==}) : Se.Reach<v2, _, Sd.Byte.to_u32(bt), p>; r)), g, {==})), Rn.At{Sd.Byte.to_u32(bt), p, i0, Se.In.here{v2, {==}}}}), ez => Byte.no{Da.NM{rows2, heads2, U32.sub(U.U(P.Pow(d2)), 1), U.U(Se.Len(v2)), 0, dense2, U.U(len(M)), U.U(P.Pow(e))}, {==}, {==}})); \{Se.Sought.yes: +i => q => ex => +nz => n2 => k => +in => (%Equal.sym(R.Seek, R.Seek.go(S.Steps.of(i0), R.Seek{Ar.arr(R.Letter, rows2), i0, U32.is_zero(i0)}, Sd.Byte.to_u32(bt), p), R.Seek{Ar.arr(R.Letter, rows2), i, q}, ex) : Byte<l, M, e, Con{bt, kp}, R.Name.found(_, Ar.arr(U32, heads2), U32.sub(U.U(P.Pow(d2)), 1), U.U(Se.Len(v2)), U.U(P.Pow(d2)), Ar.arr(U32, dense2), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>; %Equal.sym(Bool, U32.is_zero(i), False{}, nz) : Byte<l, M, e, Con{bt, kp}, R.Name.put(Bool.pick(Nat, _, Bool.pick(Nat, U32.is_lt(U.U(Se.Len(v2)), U.U(P.Pow(d2))), 1n, 2n), 0n), i, Ar.arr(R.Letter, rows2), Ar.arr(U32, heads2), U32.sub(U.U(P.Pow(d2)), 1), U.U(Se.Len(v2)), U.U(P.Pow(d2)), Ar.arr(U32, dense2), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>; Byte.on{Da.NM{rows2, heads2, U32.sub(U.U(P.Pow(d2)), 1), U.U(Se.Len(v2)), U.U(P.Pow(d2)), dense2, U.U(len(M)), U.U(P.Pow(e))}, l, i, {==}, Se.Sub.same{{==}}, (%en2 : Rn.Tb<_, l, M, e>; tb), (%el2 : Rn.At<_, i, Con{bt, kp}>; %found_parts(v2, rows2, ok2, N.fits.le(32n, Se.Len(v2), P.Pow(d2), ls2, Rn.pow_fit(d2, hd2)), i, bt, p, k, kp, nz, (%Equal.sym(Se.Lts, v2, l, el2) : Rn.At<_, p, kp>; a), Rn.parts(v2, rows2, ok2, i, Sd.Byte.to_u32(bt), p, n2, k, in)) : Rn.At<v2, i, _>; Rn.At{Sd.Byte.to_u32(bt), p, n2, in})}); \{}}} : @s2: Se.Sought<v2, rows2, R.Seek.go(S.Steps.of(i0), R.Seek{Ar.arr(R.Letter, rows2), i0, U32.is_zero(i0)}, Sd.Byte.to_u32(bt), p), i0, Sd.Byte.to_u32(bt), p> -> Byte<l, M, e, Con{bt, kp}, R.Name.found(R.Seek.go(S.Steps.of(i0), R.Seek{Ar.arr(R.Letter, rows2), i0, U32.is_zero(i0)}, Sd.Byte.to_u32(bt), p), Ar.arr(U32, heads2), U32.sub(U.U(P.Pow(d2)), 1), U.U(Se.Len(v2)), U.U(P.Pow(d2)), Ar.arr(U32, dense2), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>}(Se.seek(S.Steps.of(i0), v2, rows2, ok2, fl, Se.zero_at(v2, rows2, ok2, l12), Sd.Byte.to_u32(bt), p, nb)(i0, nx, (%Equal.sym(U32, U32.or(i0, 4294967295), 4294967295, {\{U32: +w => (%Equal.sym(U32, 4294967295, U32{Word.not(32n, Word.zero(32n))}, {==}) : {U32.or(U32{w}, _) == _ : U32}; Equal.cong(Word(32n), U32, z3 => U32{z3}, Word.or(32n, w, Word.not(32n, Word.zero(32n))), Word.not(32n, Word.zero(32n)), or_ones(32n, w))); \{}} : @x2: U32 -> {U32.or(x2, 4294967295) == 4294967295 : U32}}(i0)) : {Nat.is_lt(U32.to_nat(i0), U32.to_nat(_)) == True{} : Bool}; %Lo.lt_nat(i0, 4294967295) : {_ == True{} : Bool}; Q.lt.trans(i0, 16777216, 4294967295, Nm.small_24(i0, B.shape24(i0, (%T.u_nat(i0) : {B.Fits(24n, _) == True{} : Bool}; Kp.place_fits(d2, hd2, U32.to_nat(i0), K.lt.le.lt(U32.to_nat(i0), Se.Len(v2), P.Pow(d2), {\{Se.Nx.none: e2 => (%Equal.sym(U32, i0, 0, U.zero.eq(i0, e2)) : {Nat.is_lt(U32.to_nat(_), Se.Len(v2)) == True{} : Bool}; Se.pos_not(Se.Len(v2), l12)); \{Se.Nx.some: b => p2 => m => k2 => in2 => Se.place_lt(v2, rows2, Se.Lt{i0, b, p2, m, k2}, Se.cut(v2, rows2, Se.Lt{i0, b, p2, m, k2}, ok2, in2), fl); \{}}} : @nx2: Se.Nx<v2, i0> -> {Nat.is_lt(U32.to_nat(i0), Se.Len(v2)) == True{} : Bool}}(nx), ls2))), B.bits(i0))), {==}))))); \{}} : @t2: Rn.Tb<n, l, M, e> -> Byte<l, M, e, Con{bt, kp}, Look(n, Sd.Byte.to_u32(bt), p)>}(tb)
      %Equal.sym(Da.NM, n, NMs(rows, heads, dense, d, Se.Len(v), M, e), en) : Byte<l, M, e, Con{bt, kp}, R.Name.byte(Da.na(_), Sd.Byte.to_u32(bt), p)>
      %Equal.sym(Array<R.Letter> & R.Letter, Array.get(R.Letter, Ar.arr(R.Letter, rows), U32.inc(p)), (Ar.arr(R.Letter, rows), P.At(R.Letter, rows, U32.inc(p))), P.get_is(R.Letter, rows, U32.inc(p))) :
        Byte<l, M, e, Con{bt, kp}, R.Name.guess(_, Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p, U32.inc(p))>
      {\{R.Letter: +b2 => +p22 => n22 => er2 => By.bool.of(Bool.and(U32.is_lt(U32.inc(p), U.U(Se.Len(v))), Se.Miss(Sd.Byte.to_u32(bt), p, b2, p22)), hit => Byte<l, M, e, Con{bt, kp}, R.Name.guessed(hit, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p, U32.inc(p))>, +h => {\{Se.Letter.At: +b3 => +p3 => +n3 => k3 => in3 => at => (+ee = Equal.trans(R.Letter, R.Letter{b3, p3, n3}, P.At(R.Letter, rows, U32.inc(p)), R.Letter{b2, p22, n22}, Equal.sym(R.Letter, P.At(R.Letter, rows, U32.inc(p)), R.Letter{b3, p3, n3}, at), er2); guess_hit(l, rows, heads, dense, d, v, el, M, e, ok, l1, N.fits.le(32n, Se.Len(v), P.Pow(d), ls, Rn.pow_fit(d, hd)), (%en : Rn.Tb<_, l, M, e>; tb), bt, p, kp, nb, (%Equal.sym(Se.Lts, v, l, el) : Rn.At<_, p, kp>; a), U32.inc(p), b3, p3, n3, k3, in3, Equal.trans(U32, b3, b2, Sd.Byte.to_u32(bt), Equal.cong(R.Letter, U32, x22 => Se.Row.b(x22), R.Letter{b3, p3, n3}, R.Letter{b2, p22, n22}, ee), Equal.sym(U32, Sd.Byte.to_u32(bt), b2, Se.miss_b(Sd.Byte.to_u32(bt), p, b2, p22, K.and.r(U32.is_lt(U32.inc(p), U.U(Se.Len(v))), Se.Miss(Sd.Byte.to_u32(bt), p, b2, p22), h)))), Equal.trans(U32, p3, p22, p, Equal.cong(R.Letter, U32, x22 => Se.Row.p(x22), R.Letter{b3, p3, n3}, R.Letter{b2, p22, n22}, ee), Equal.sym(U32, p, p22, Se.miss_p(Sd.Byte.to_u32(bt), p, b2, p22, K.and.r(U32.is_lt(U32.inc(p), U.U(Se.Len(v))), Se.Miss(Sd.Byte.to_u32(bt), p, b2, p22), h)))))); \{}} : @s22: Se.Letter.At<v, rows, U32.inc(p)> -> Byte<l, M, e, Con{bt, kp}, R.Name.guessed(True{}, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p, U32.inc(p))>}(Se.letter_at(v, rows, ok, U32.inc(p), (%T.nat_u(Se.Len(v), N.fits.le(32n, Se.Len(v), P.Pow(d), ls, Rn.pow_fit(d, hd))) : {Nat.is_lt(U32.to_nat(U32.inc(p)), _) == True{} : Bool}; %Lo.lt_nat(U32.inc(p), U.U(Se.Len(v))) : {_ == True{} : Bool}; K.and.l(U32.is_lt(U32.inc(p), U.U(Se.Len(v))), Se.Miss(Sd.Byte.to_u32(bt), p, b2, p22), h)))), +h => (%en : Byte<l, M, e, Con{bt, kp}, Look(_, Sd.Byte.to_u32(bt), p)>; old)); \{}} : @x3: R.Letter -> @er2: {P.At(R.Letter, rows, U32.inc(p)) == x3 : R.Letter} -> Byte<l, M, e, Con{bt, kp}, R.Name.guess((Ar.arr(R.Letter, rows), x3), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p, U32.inc(p))>}(P.At(R.Letter, rows, U32.inc(p)), {==})
