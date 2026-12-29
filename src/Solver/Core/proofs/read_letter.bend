import Base
import ../../../Shared/leaf.bend as Lf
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

def byte_one(+a: Word(8n), +b: Word(8n), h: {Sd.Byte.to_u32(a) == Sd.Byte.to_u32(b) : U32}) -> {a == b : Word(8n)}:
  %byte_back(b) : {a == _ : Word(8n)}
  %h : {a == Sd.Byte.from_u32(_) : Word(8n)}
  Equal.sym(Word(8n), Sd.Byte.from_u32(Sd.Byte.to_u32(a)), a, byte_back(a))

# One letter at each place
# ------------------------

def lt_not(-G: Type, a: Nat, h: {Nat.is_lt(a, a) == True{} : Bool}) -> G:
  match a:
    case 0n:
      K.ff(G, h)
    case 1n+p:
      lt_not(G, p, h)

def above(-G: Type, -h: Se.Lt, +t: Se.Lts, -rows: Lf.Leaf<R.Letter>, k: Se.LtOk<h, t, rows, Se.LtsOk(t, rows)>, +ft: {N.fits(32n, Se.Len(t)) == True{} : Bool}, -e: Se.Lt, ep: {Se.Place(h) == Se.Place(e) : U32}, r: Se.Row.Is<t, rows, e>) -> G:
  match r:
    case Se.Row.Is{at, nx, lo, sm}:
      lt_not(G, Se.Len(t),
        (%Se.place_nat(t, Se.Place(h), Se.ei_of(h, t, rows, Se.one_of(h, t, rows, Se.LtsOk(t, rows), k)), ft) : {Nat.is_lt(_, Se.Len(t)) == True{} : Bool};
         %Equal.sym(U32, Se.Place(h), Se.Place(e), ep) : {Nat.is_lt(U32.to_nat(_), Se.Len(t)) == True{} : Bool};
         sm))

def place_was(-h: Se.Lt, +t: Se.Lts, -rows: Lf.Leaf<R.Letter>, +k: Se.LtOk<h, t, rows, Se.LtsOk(t, rows)>, +ft: {N.fits(32n, Se.Len(t)) == True{} : Bool}, -e: Se.Lt, -e2: Se.Lt, ep: {Se.Place(e) == Se.Place(e2) : U32},
  x: Se.Was<h, t, e>, y: Se.Was<h, t, e2>, f: Se.LtsOk(t, rows) -> @p: {Se.Place(e) == Se.Place(e2) : U32} -> Se.In<t, e> -> Se.In<t, e2> -> {e == e2 : Se.Lt}) -> {e == e2 : Se.Lt}:
  match x y:
    case Se.Was.now{a} Se.Was.now{b}:
      Equal.trans(Se.Lt, e, h, e2, a, Equal.sym(Se.Lt, e2, h, b))
    case Se.Was.now{a} Se.Was.old{q}:
      above({e == e2 : Se.Lt}, h, t, rows, k, ft, e2, (%a : {Se.Place(_) == Se.Place(e2) : U32}; ep), Se.row_is(t, rows, e2, Se.rest_of(h, t, rows, Se.LtsOk(t, rows), k), q, ft))
    case Se.Was.old{q} Se.Was.now{b}:
      above({e == e2 : Se.Lt}, h, t, rows, k, ft, e, (%b : {Se.Place(_) == Se.Place(e) : U32}; Equal.sym(U32, Se.Place(e), Se.Place(e2), ep)), Se.row_is(t, rows, e, Se.rest_of(h, t, rows, Se.LtsOk(t, rows), k), q, ft))
    case Se.Was.old{q} Se.Was.old{q2}:
      f(Se.rest_of(h, t, rows, Se.LtsOk(t, rows), k), ep, q, q2)

def fits_tail(+n: Nat, h: {N.fits(32n, 1n+n) == True{} : Bool}) -> {N.fits(32n, n) == True{} : Bool}:
  N.fits.le(32n, n, 1n+n, K.lt.weak(n, 1n+n, Se.lt_next(n)), h)

def place_one(l: Se.Lts, -rows: Lf.Leaf<R.Letter>, ok: Se.LtsOk(l, rows), fl: {N.fits(32n, Se.Len(l)) == True{} : Bool}, -e: Se.Lt, -e2: Se.Lt, ep: {Se.Place(e) == Se.Place(e2) : U32}, x: Se.In<l, e>, y: Se.In<l, e2>) -> {e == e2 : Se.Lt}:
  match l:
    case Nil{}:
      Se.in_nil(e, {e == e2 : Se.Lt}, x)
    case Con{+h, +t}:
      +ft = fits_tail(Se.Len(t), fl)
      place_was(h, t, rows, ok, ft, e, e2, ep, Se.was(h, t, e, x), Se.was(h, t, e2, y), k => p => q => q2 => place_one(t, rows, k, ft, e, e2, p, q, q2))

# the names of one place are one
def name_at(+l: Se.Lts, -rows: Lf.Leaf<R.Letter>, ok: Se.LtsOk(l, rows), fl: {N.fits(32n, Se.Len(l)) == True{} : Bool}, -i: U32, -k: Mg.Name, -k2: Mg.Name, x: Rn.At<l, i, k>, y: Rn.At<l, i, k2>) -> {k == k2 : Mg.Name}:
  match x y:
    case Rn.At{b, p, n, in} Rn.At{b2, p2, n2, in2}:
      Equal.cong(Se.Lt, Mg.Name, z => Rn.Lt.k(z), Se.Lt{i, b, p, n, k}, Se.Lt{i, b2, p2, n2, k2}, place_one(l, rows, ok, fl, Se.Lt{i, b, p, n, k}, Se.Lt{i, b2, p2, n2, k2}, {==}, in, in2))

# the letter that a walk found is the name
def found_parts(+l: Se.Lts, -rows: Lf.Leaf<R.Letter>, ok: Se.LtsOk(l, rows), fl: {N.fits(32n, Se.Len(l)) == True{} : Bool}, -i: U32, +bt: Word(8n), -p: U32, -k: Mg.Name, +kp: Mg.Name, nz: {U32.is_zero(i) == False{} : Bool}, a: Rn.At<l, p, kp>, x: Rn.Parts<l, i, Sd.Byte.to_u32(bt), p, k>) -> {k == Con{bt, kp} : Mg.Name}:
  match x:
    case Rn.Parts.nil{ei, ek}:
      Rn.ff2({k == Con{bt, kp} : Mg.Name}, U32.is_zero(i), (%Equal.sym(U32, i, 0, ei) : {U32.is_zero(_) == True{} : Bool}; {==}), nz)
    case Rn.Parts.con{+c, +r, ek, eb, pr}:
      Equal.trans(Mg.Name, k, Con{c, r}, Con{bt, kp}, ek,
        (%Equal.sym(Word(8n), c, bt, byte_one(c, bt, Equal.sym(U32, Sd.Byte.to_u32(bt), Sd.Byte.to_u32(c), eb))) : {Con{_, r} == Con{bt, kp} : Mg.Name};
         %Equal.sym(Mg.Name, r, kp, name_at(l, rows, ok, fl, p, r, kp, pr, a)) : {Con{bt, _} == Con{bt, kp} : Mg.Name};
         {==}))

# No letter with the parts
# ------------------------

def Go(-b: U32, -p: U32, -all: Se.Lts, -heads: Lf.Leaf<U32>, -d: Nat) -> Data:
  Se.Reach<all, P.At(U32, heads, U.U(Rn.Bucket(d, b, p))), b, p>

def has_link(-b2: U32, -p2: U32, -all: Se.Lts, -heads: Lf.Leaf<U32>, -d: Nat, nb: {U32.is_zero(b2) == False{} : Bool}, k: Rn.Link<b2, p2, all, heads, d>) -> Go(b2, p2, all, heads, d):
  match k:
    case Rn.Link.zero{e}:
      Rn.ff2(Go(b2, p2, all, heads, d), U32.is_zero(b2), e, nb)
    case Rn.Link.some{r}:
      r

def has_if(z: Bool, -t: Se.Lts, +b: U32, +p: U32, +b2: U32, +p2: U32, -all: Se.Lts, -heads: Lf.Leaf<U32>, -d: Nat, nb: {U32.is_zero(b) == False{} : Bool},
  +ms: {Se.Miss(b, p, b2, p2) == z : Bool}, k: Rn.Link<b2, p2, all, heads, d>, h: {Bool.or(z, Se.Has(t, b, p)) == True{} : Bool}, f: @g: {Se.Has(t, b, p) == True{} : Bool} -> Go(b, p, all, heads, d)) -> Go(b, p, all, heads, d):
  match z:
    case False{}:
      f(h)
    case True{}:
      has_link(b, p, all, heads, d, nb,
        (%Equal.sym(U32, b, b2, Se.miss_b(b, p, b2, p2, ms)) : Rn.Link<_, p, all, heads, d>;
         %Equal.sym(U32, p, p2, Se.miss_p(b, p, b2, p2, ms)) : Rn.Link<b2, _, all, heads, d>; k))

def has_go(t: Se.Lts, +b: U32, +p: U32, -all: Se.Lts, -heads: Lf.Leaf<U32>, -d: Nat, +nb: {U32.is_zero(b) == False{} : Bool}, h: {Se.Has(t, b, p) == True{} : Bool}, k: Rn.Linked(t, all, heads, d)) -> Go(b, p, all, heads, d):
  match t:
    case Nil{}:
      K.ff(Go(b, p, all, heads, d), h)
    case Con{Se.Lt{_, +b2, +p2, _, _}, +t}:
      Ar.Both{x, +y} = k
      has_if(Se.Miss(b, p, b2, p2), t, b, p, b2, p2, all, heads, d, nb, {==}, x, h, g => has_go(t, b, p, all, heads, d, nb, g, y))

def unhas_if(z: Bool, -G: Type, f: G -> Empty, g: @h: {z == True{} : Bool} -> G) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, f(g({==})))

def unhas(+t: Se.Lts, +b: U32, +p: U32, -all: Se.Lts, -heads: Lf.Leaf<U32>, -d: Nat, +nb: {U32.is_zero(b) == False{} : Bool}, f: Go(b, p, all, heads, d) -> Empty, +k: Rn.Linked(t, all, heads, d)) -> {Se.Has(t, b, p) == False{} : Bool}:
  unhas_if(Se.Has(t, b, p), Go(b, p, all, heads, d), f, h => has_go(t, b, p, all, heads, d, nb, h, k))

def link_new(-v: Se.Lts, +heads: Lf.Leaf<U32>, -d: Nat, +c: U32, -b: U32, -p: U32, -k: Mg.Name, +g: Nat, +eg: {g == Rn.Bucket(d, b, p) : Nat}) -> Rn.Link<b, p, Con{Se.Lt{c, b, p, P.At(U32, heads, U.U(g)), k}, v}, P.With(U32, heads, U.U(g), c), d>:
  Rn.Link.some{
    (%eg : Se.Reach<Con{Se.Lt{c, b, p, P.At(U32, heads, U.U(g)), k}, v}, P.At(U32, P.With(U32, heads, U.U(g), c), U.U(_)), b, p>;
     %Equal.sym(U32, P.At(U32, P.With(U32, heads, U.U(g), c), U.U(g)), c, P.with_same(U32, heads, U.U(g), c)) : Se.Reach<Con{Se.Lt{c, b, p, P.At(U32, heads, U.U(g)), k}, v}, _, b, p>;
     Se.Reach.here{P.At(U32, heads, U.U(g)), k, Se.In.here{v, {==}}})}

def bucket_is(+d: Nat, +b: U32, +p: U32, -g: Nat, eg: {g == Rn.Bucket(d, b, p) : Nat}) -> {Nat.is_lt(g, P.Pow(d)) == True{} : Bool}:
  %Equal.sym(Nat, g, Rn.Bucket(d, b, p), eg) : {Nat.is_lt(_, P.Pow(d)) == True{} : Bool}
  Rn.bucket_low(d, b, p)

# The tables with a letter more
# -----------------------------

def len(M: Mg.Names) -> Nat:
  List.length(&2, Mg.Name, M)

# what the reader has after it looked for a byte before a name
type Byte<-l: Se.Lts, -M: Mg.Names, -e: Nat, -k: Mg.Name, -r: R.Named> is Data:
  Byte.no{n: Da.NM, eq: {r == R.Named{Da.na(n), 0} : R.Named}, z: {Ov.NM.room(n) == 0 : U32}}
  Byte.on{n: Da.NM, l2: Se.Lts, x: U32, eq: {r == R.Named{Da.na(n), x} : R.Named}, up: Se.Sub<l, l2>, tb: Rn.Tb<n, l2, M, e>, at: Rn.At<l2, x, k>}

def heads_new(-v: Se.Lts, -h: Se.Lt, +c: U32, +b: U32, +p: U32, +n: U32, +k: Mg.Name, eh: {h == Se.Lt{c, b, p, n, k} : Se.Lt}, +heads: Lf.Leaf<U32>, +g: U32, hv: Ar.All<U32, x => Se.Nx<v, x>, heads>) -> Ar.All<U32, x => Se.Nx<Con{h, v}, x>, P.With(U32, heads, g, c)>:
  P.with_all(U32, x => Se.Nx<Con{h, v}, x>, heads, g, c, Rn.firsts_up(h, v, heads, hv),
    Se.Nx.some{b, p, n, k, Se.In.here{v, Equal.cong(Se.Lt, Se.Lts, z => Con{z, v}, h, Se.Lt{c, b, p, n, k}, eh)}})

def tb_letter(
  +rows: Lf.Leaf<R.Letter>, +heads: Lf.Leaf<U32>, +dense: Lf.Leaf<U32>, +d: Nat, +v: Se.Lts, +M: Mg.Names, +ln: Nat, el: {ln == len(M) : Nat}, +e: Nat,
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
          P.at_all(U32, x => Se.Nx<v, x>, heads, U.U(g), hv), unhas(v, Sd.Byte.to_u32(bt), p, v, heads, d, nb, f, lk),
          Rn.rows_keep(v, rows, R.Letter{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g))}, d, fr, Rn.pow_fit(d, hd), Se.Len(v), hc, K.le.refl(Se.Len(v)), ok)},
        Ar.Both{
          link_new(v, heads, d, U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, Con{bt, kp}, g, eg),
          Rn.linked_up(v, v, heads, d, fh, Rn.pow_fit(d, hd), g, bucket_is(d, Sd.Byte.to_u32(bt), p, g, eg), U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, Con{bt, kp}, lk)},
        heads_new(v, Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}, {==}, heads, U.U(g), hv),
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

def ones_is(x: U32, -top: U32, et: {top == U32{Word.not(32n, Word.zero(32n))} : U32}) -> {U32.or(x, top) == top : U32}:
  match x:
    case U32{+w}:
      %Equal.sym(U32, top, U32{Word.not(32n, Word.zero(32n))}, et) : {U32.or(U32{w}, _) == _ : U32}
      Equal.cong(Word(32n), U32, z => U32{z}, Word.or(32n, w, Word.not(32n, Word.zero(32n))), Word.not(32n, Word.zero(32n)), or_ones(32n, w))

def steps_lt(+x: U32, +top: U32, et: {top == U32{Word.not(32n, Word.zero(32n))} : U32}, h: {U32.is_lt(x, top) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.or(x, top))) == True{} : Bool}:
  %Equal.sym(U32, U32.or(x, top), top, ones_is(x, top, et)) : {Nat.is_lt(U32.to_nat(x), U32.to_nat(_)) == True{} : Bool}
  %Lo.lt_nat(x, top) : {_ == True{} : Bool}
  h

# A byte before a name
# --------------------

def place_u(+d: Nat, +x: U32) -> {U32.and(x, U32.sub(U.U(P.Pow(d)), 1)) == U.U(Tp.Place(d, x)) : U32}:
  Equal.sym(U32, U.U(Tp.Place(d, x)), P.Wrap(U.U(P.Pow(d)), x), T.u_nat(P.Wrap(U.U(P.Pow(d)), x)))

# the tables of the reader, with n as numbers
def NMs(rows: Lf.Leaf<R.Letter>, heads: Lf.Leaf<U32>, dense: Lf.Leaf<U32>, +d: Nat, c: Nat, M: Mg.Names, e: Nat) -> Da.NM:
  Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}

def lt_back(+c: Nat, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, ls: {Nat.is_le(c, P.Pow(d)) == True{} : Bool}, ez: {U32.is_lt(U.U(c), U.U(P.Pow(d))) == True{} : Bool}) -> {Nat.is_lt(c, P.Pow(d)) == True{} : Bool}:
  %P.lt_u(c, P.Pow(d), N.fits.le(32n, c, P.Pow(d), ls, Rn.pow_fit(d, hd)), Rn.pow_fit(d, hd)) : {_ == True{} : Bool}
  ez

def byte_on(-l: Se.Lts, -k: Mg.Name, +rows: Lf.Leaf<R.Letter>, +heads: Lf.Leaf<U32>, +dense: Lf.Leaf<U32>, +d: Nat, +c: Nat, +M: Mg.Names, +e: Nat, -i: U32, +g: U32, +first: U32, +b: U32, +p: U32, +nk: Se.Lt, +v: Se.Lts, el: {v == l : Se.Lts},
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

def byte_new(z: Bool, -l: Se.Lts, -k: Mg.Name, +rows: Lf.Leaf<R.Letter>, +heads: Lf.Leaf<U32>, +dense: Lf.Leaf<U32>, +d: Nat, +c: Nat, +M: Mg.Names, +e: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +ls: {Nat.is_le(c, P.Pow(d)) == True{} : Bool},
  +i: U32, +g: U32, +first: U32, +b: U32, +p: U32, +nk: Se.Lt, +v: Se.Lts, el: {v == l : Se.Lts}, ez: {U32.is_lt(U.U(c), U.U(P.Pow(d))) == z : Bool},
  f: @h: {Nat.is_lt(c, P.Pow(d)) == True{} : Bool} -> Ar.Both<Rn.Tb<Da.NM{P.With(R.Letter, rows, U.U(c), R.Letter{b, p, first}), P.With(U32, heads, g, U.U(c)), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(c)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, Con{nk, v}, M, e>, Rn.At<Con{nk, v}, U.U(c), k>>) ->
  Byte<l, M, e, k, R.Name.put(Bool.pick(Nat, z, 1n, 2n), i, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), g, first, b, p)>:
  match z:
    case False{}:
      Byte.no{Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(c), 0, dense, U.U(len(M)), U.U(P.Pow(e))}, {==}, {==}}
    case True{}:
      byte_on(l, k, rows, heads, dense, d, c, M, e, i, g, first, b, p, nk, v, el, f(lt_back(c, d, hd, ls, ez)))

def byte_tb(+v: Se.Lts, +rows: Lf.Leaf<R.Letter>, +heads: Lf.Leaf<U32>, +dense: Lf.Leaf<U32>, +d: Nat, +M: Mg.Names, +e: Nat, +bt: Word(8n), +p: U32, +kp: Mg.Name, +g: Nat, +i0: U32, +ei: {i0 == P.At(U32, heads, U.U(g)) : U32},
  t: Rn.Tb<Da.NM{P.With(R.Letter, rows, U.U(Se.Len(v)), R.Letter{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g))}), P.With(U32, heads, U.U(g), U.U(Se.Len(v))), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(Se.Len(v))), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))},
      Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, M, e>) ->
  Ar.Both<Rn.Tb<Da.NM{P.With(R.Letter, rows, U.U(Se.Len(v)), R.Letter{Sd.Byte.to_u32(bt), p, i0}), P.With(U32, heads, U.U(g), U.U(Se.Len(v))), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(Se.Len(v))), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))},
      Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, i0, Con{bt, kp}}, v}, M, e>, Rn.At<Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, i0, Con{bt, kp}}, v}, U.U(Se.Len(v)), Con{bt, kp}>>:
  Ar.Both{
    (%Equal.sym(U32, i0, P.At(U32, heads, U.U(g)), ei) : Rn.Tb<Da.NM{P.With(R.Letter, rows, U.U(Se.Len(v)), R.Letter{Sd.Byte.to_u32(bt), p, _}), P.With(U32, heads, U.U(g), U.U(Se.Len(v))), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(Se.Len(v))), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))},
      Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, _, Con{bt, kp}}, v}, M, e>; t),
    Rn.At{Sd.Byte.to_u32(bt), p, i0, Se.In.here{v, {==}}}}

# the tables that a walk leaves
def byte_sought(+l: Se.Lts, +rows: Lf.Leaf<R.Letter>, +heads: Lf.Leaf<U32>, +dense: Lf.Leaf<U32>, +d: Nat, +v: Se.Lts, +el: {v == l : Se.Lts}, +M: Mg.Names, +e: Nat,
  +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +ls: {Nat.is_le(Se.Len(v), P.Pow(d)) == True{} : Bool}, +ok: Se.LtsOk(v, rows),
  tb: Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, l, M, e>,
  +bt: Word(8n), +p: U32, +kp: Mg.Name, a: Rn.At<v, p, kp>, +g: Nat, -x: R.Seek, +i0: U32, +ei: {i0 == P.At(U32, heads, U.U(g)) : U32},
  f: @+hc: {Nat.is_lt(Se.Len(v), P.Pow(d)) == True{} : Bool} -> Rn.At<v, p, kp> -> @h: (Se.Reach<v, P.At(U32, heads, U.U(g)), Sd.Byte.to_u32(bt), p> -> Empty) ->
    Rn.Tb<Da.NM{P.With(R.Letter, rows, U.U(Se.Len(v)), R.Letter{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g))}), P.With(U32, heads, U.U(g), U.U(Se.Len(v))), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(Se.Len(v))), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))},
      Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, M, e>,
  s: Se.Sought<v, rows, x, i0, Sd.Byte.to_u32(bt), p>
) -> Byte<l, M, e, Con{bt, kp}, R.Name.found(x, Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>:
  match s:
    case Se.Sought.no{+i, q, ex, z, no}:
      %Equal.sym(R.Seek, x, R.Seek{Ar.arr(R.Letter, rows), i, q}, ex) : Byte<l, M, e, Con{bt, kp}, R.Name.found(_, Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>
      %Equal.sym(Bool, U32.is_zero(i), True{}, z) : Byte<l, M, e, Con{bt, kp}, R.Name.put(Bool.pick(Nat, _, Bool.pick(Nat, U32.is_lt(U.U(Se.Len(v)), U.U(P.Pow(d))), 1n, 2n), 0n), i, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>
      byte_new(U32.is_lt(U.U(Se.Len(v)), U.U(P.Pow(d))), l, Con{bt, kp}, rows, heads, dense, d, Se.Len(v), M, e, hd, ls, i, U.U(g), i0, Sd.Byte.to_u32(bt), p,
        Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, i0, Con{bt, kp}}, v, el, {==},
        h => byte_tb(v, rows, heads, dense, d, M, e, bt, p, kp, g, i0, ei, f(h, a, r => no((%Equal.sym(U32, i0, P.At(U32, heads, U.U(g)), ei) : Se.Reach<v, _, Sd.Byte.to_u32(bt), p>; r)))))
    case Se.Sought.yes{+i, q, ex, +nz, n, k, +in}:
      %Equal.sym(R.Seek, x, R.Seek{Ar.arr(R.Letter, rows), i, q}, ex) : Byte<l, M, e, Con{bt, kp}, R.Name.found(_, Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>
      %Equal.sym(Bool, U32.is_zero(i), False{}, nz) : Byte<l, M, e, Con{bt, kp}, R.Name.put(Bool.pick(Nat, _, Bool.pick(Nat, U32.is_lt(U.U(Se.Len(v)), U.U(P.Pow(d))), 1n, 2n), 0n), i, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), U.U(g), i0, Sd.Byte.to_u32(bt), p)>
      Byte.on{Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, l, i, {==}, Se.Sub.same{{==}}, tb,
        (%el : Rn.At<_, i, Con{bt, kp}>;
         %found_parts(v, rows, ok, N.fits.le(32n, Se.Len(v), P.Pow(d), ls, Rn.pow_fit(d, hd)), i, bt, p, k, kp, nz, a, Rn.parts(v, rows, ok, i, Sd.Byte.to_u32(bt), p, n, k, in)) : Rn.At<v, i, _>;
         Rn.At{Sd.Byte.to_u32(bt), p, n, in})}

# a place of a letter is far below the steps of a walk
def nx_low(+v: Se.Lts, -rows: Lf.Leaf<R.Letter>, ok: Se.LtsOk(v, rows), fl: {N.fits(32n, Se.Len(v)) == True{} : Bool}, +i: U32, nx: Se.Nx<v, i>, l1: {Nat.is_lt(0n, Se.Len(v)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(i), Se.Len(v)) == True{} : Bool}:
  match nx:
    case Se.Nx.none{e}:
      %Equal.sym(U32, i, 0, U.zero.eq(i, e)) : {Nat.is_lt(U32.to_nat(_), Se.Len(v)) == True{} : Bool}
      l1
    case Se.Nx.some{b, p, m, k, in}:
      Se.place_lt(v, rows, Se.Lt{i, b, p, m, k}, Se.cut(v, rows, Se.Lt{i, b, p, m, k}, ok, in), fl)

def walk_steps(+i: U32, h: {U32.is_lt(i, 16777216) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(i), S.Steps.of(i)) == True{} : Bool}:
  steps_lt(i, 4294967295, {==}, Q.lt.trans(i, 16777216, 4294967295, h, {==}))

def place_24(+i: U32, +c: Nat, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, ls: {Nat.is_le(c, P.Pow(d)) == True{} : Bool}, h: {Nat.is_lt(U32.to_nat(i), c) == True{} : Bool}) -> {U32.is_lt(i, 16777216) == True{} : Bool}:
  Nm.small_24(i, B.shape24(i, (%T.u_nat(i) : {B.Fits(24n, _) == True{} : Bool}; Kp.place_fits(d, hd, U32.to_nat(i), K.lt.le.lt(U32.to_nat(i), c, P.Pow(d), h, ls))), B.bits(i)))

# the name by the finder
def Look(n: Da.NM, +b: U32, +p: U32) -> R.Named:
  match n:
    case Da.NM{rows, heads, mask, count, room, dense, used, most}:
      R.Name.look(Ar.arr(R.Letter, rows), Ar.arr(U32, heads), mask, count, room, Ar.arr(U32, dense), used, most, b, p)

def look_tables(+n: Da.NM, +l: Se.Lts, +M: Mg.Names, +e: Nat, +tb: Rn.Tb<n, l, M, e>, +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: {U32.is_zero(Sd.Byte.to_u32(bt)) == False{} : Bool}, a: Rn.At<l, p, kp>, t: Rn.Tb<n, l, M, e>) ->
  Byte<l, M, e, Con{bt, kp}, Look(n, Sd.Byte.to_u32(bt), p)>:
  match t:
    case Rn.Tb{+rows, +heads, +dense, +d, +v, +el, +en, +hd, +he, +fr, +fh, +fd, +ok, +lk, +hv, +de, +cv, +bl, +ls, +l1, +m1, +ms}:
      %Equal.sym(Da.NM, n, NMs(rows, heads, dense, d, Se.Len(v), M, e), en) : Byte<l, M, e, Con{bt, kp}, Look(_, Sd.Byte.to_u32(bt), p)>
      +g = Rn.Bucket(d, Sd.Byte.to_u32(bt), p)
      +fl = N.fits.le(32n, Se.Len(v), P.Pow(d), ls, Rn.pow_fit(d, hd))
      +hx = R.Letter.hash(Sd.Byte.to_u32(bt), p)
      %Equal.sym(U32, U32.and(hx, U32.sub(U.U(P.Pow(d)), 1)), U.U(g), place_u(d, hx)) :
        Byte<l, M, e, Con{bt, kp}, R.Name.first(Array.get(U32, Ar.arr(U32, heads), _), Ar.arr(R.Letter, rows), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), _, Sd.Byte.to_u32(bt), p)>
      %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, heads), U.U(g)), (Ar.arr(U32, heads), P.At(U32, heads, U.U(g))), P.get_is(U32, heads, U.U(g))) :
        Byte<l, M, e, Con{bt, kp}, R.Name.first(_, Ar.arr(R.Letter, rows), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), U.U(g), Sd.Byte.to_u32(bt), p)>
      +i0 = P.At(U32, heads, U.U(g))
      +nx = P.at_all(U32, x => Se.Nx<v, x>, heads, U.U(g), hv)
      byte_sought(l, rows, heads, dense, d, v, el, M, e, hd, ls, ok, (%en : Rn.Tb<_, l, M, e>; tb), bt, p, kp, (%Equal.sym(Se.Lts, v, l, el) : Rn.At<_, p, kp>; a), g,
        R.Seek.go(S.Steps.of(i0), R.Seek{Ar.arr(R.Letter, rows), i0, U32.is_zero(i0)}, Sd.Byte.to_u32(bt), p), i0, {==},
        hc => a2 => no => tb_letter(rows, heads, dense, d, v, M, len(M), {==}, e, hd, he, fr, fh, fd, ok, lk, hv, de, cv, bl, l1, m1, ms, bt, p, kp, nb, a2, hc, no, g, {==}),
        Se.seek(S.Steps.of(i0), v, rows, ok, fl, Se.zero_at(v, rows, ok, l1), Sd.Byte.to_u32(bt), p, nb)(i0, nx, walk_steps(i0, place_24(i0, Se.Len(v), d, hd, ls, nx_low(v, rows, ok, fl, i0, nx, Se.pos_not(Se.Len(v), l1))))))

# the row after a name
# --------------------

def not_zero(z: Bool, +v: Se.Lts, -rows: Lf.Leaf<R.Letter>, +ok: Se.LtsOk(v, rows), +fl: {N.fits(32n, Se.Len(v)) == True{} : Bool}, +l1: {Nat.is_eq(Se.Len(v), 0n) == False{} : Bool}, +i: U32, +b: U32, +p: U32, +nb: {U32.is_zero(b) == False{} : Bool},
  r: Se.Reach<v, i, b, p>, +e: {U32.is_zero(i) == z : Bool}) -> {U32.is_zero(i) == False{} : Bool}:
  match z:
    case True{}:
      Empty.absurd({U32.is_zero(i) == False{} : Bool}, Se.reach_zero(v, rows, ok, fl, Se.zero_at(v, rows, ok, l1), i, b, p, nb, r, U.zero.eq(i, e)))
    case False{}:
      e

# the letter at i has the parts, so it is the name
def guess_hit(+l: Se.Lts, +rows: Lf.Leaf<R.Letter>, +heads: Lf.Leaf<U32>, +dense: Lf.Leaf<U32>, +d: Nat, +v: Se.Lts, +el: {v == l : Se.Lts}, +M: Mg.Names, +e: Nat,
  +ok: Se.LtsOk(v, rows), +l1: {Nat.is_eq(Se.Len(v), 0n) == False{} : Bool}, +fl: {N.fits(32n, Se.Len(v)) == True{} : Bool}, tb: Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, l, M, e>,
  +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: {U32.is_zero(Sd.Byte.to_u32(bt)) == False{} : Bool}, a: Rn.At<v, p, kp>, +i: U32, -b2: U32, -p2: U32, +n2: U32, -k2: Mg.Name, +in: Se.In<v, Se.Lt{i, b2, p2, n2, k2}>, eb: {b2 == Sd.Byte.to_u32(bt) : U32}, ep: {p2 == p : U32}) ->
  Byte<l, M, e, Con{bt, kp}, R.Name.guessed(True{}, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p, i)>:
  +on : Se.In<v, Se.Lt{i, Sd.Byte.to_u32(bt), p, n2, k2}> = (%eb : Se.In<v, Se.Lt{i, _, p, n2, k2}>; %ep : Se.In<v, Se.Lt{i, b2, _, n2, k2}>; in)
  +nz = not_zero(U32.is_zero(i), v, rows, ok, fl, l1, i, Sd.Byte.to_u32(bt), p, nb, Se.Reach.here{n2, k2, on}, {==})
  Byte.on{Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, l, i, {==}, Se.Sub.same{{==}}, tb,
    (%el : Rn.At<_, i, Con{bt, kp}>;
     %found_parts(v, rows, ok, fl, i, bt, p, k2, kp, nz, a, Rn.parts(v, rows, ok, i, Sd.Byte.to_u32(bt), p, n2, k2, on)) : Rn.At<v, i, _>;
     Rn.At{Sd.Byte.to_u32(bt), p, n2, on})}

def guess_at(+l: Se.Lts, +rows: Lf.Leaf<R.Letter>, +heads: Lf.Leaf<U32>, +dense: Lf.Leaf<U32>, +d: Nat, +v: Se.Lts, +el: {v == l : Se.Lts}, +M: Mg.Names, +e: Nat,
  +ok: Se.LtsOk(v, rows), +l1: {Nat.is_eq(Se.Len(v), 0n) == False{} : Bool}, +fl: {N.fits(32n, Se.Len(v)) == True{} : Bool}, tb: Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, l, M, e>,
  +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: {U32.is_zero(Sd.Byte.to_u32(bt)) == False{} : Bool}, a: Rn.At<v, p, kp>, +i: U32, +b2: U32, +p2: U32, -n2: U32, er: {P.At(R.Letter, rows, i) == R.Letter{b2, p2, n2} : R.Letter}, +em: {Se.Miss(Sd.Byte.to_u32(bt), p, b2, p2) == True{} : Bool}, s: Se.Letter.At<v, rows, i>) ->
  Byte<l, M, e, Con{bt, kp}, R.Name.guessed(True{}, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p, i)>:
  match s:
    case Se.Letter.At{+b3, +p3, +n3, k3, in, at}:
      +ee = Equal.trans(R.Letter, R.Letter{b3, p3, n3}, P.At(R.Letter, rows, i), R.Letter{b2, p2, n2}, Equal.sym(R.Letter, P.At(R.Letter, rows, i), R.Letter{b3, p3, n3}, at), er)
      guess_hit(l, rows, heads, dense, d, v, el, M, e, ok, l1, fl, tb, bt, p, kp, nb, a, i, b3, p3, n3, k3, in,
        Equal.trans(U32, b3, b2, Sd.Byte.to_u32(bt), Equal.cong(R.Letter, U32, x => Se.Row.b(x), R.Letter{b3, p3, n3}, R.Letter{b2, p2, n2}, ee), Equal.sym(U32, Sd.Byte.to_u32(bt), b2, Se.miss_b(Sd.Byte.to_u32(bt), p, b2, p2, em))),
        Equal.trans(U32, p3, p2, p, Equal.cong(R.Letter, U32, x => Se.Row.p(x), R.Letter{b3, p3, n3}, R.Letter{b2, p2, n2}, ee), Equal.sym(U32, p, p2, Se.miss_p(Sd.Byte.to_u32(bt), p, b2, p2, em))))

def guess_if(hit: Bool, +l: Se.Lts, +rows: Lf.Leaf<R.Letter>, +heads: Lf.Leaf<U32>, +dense: Lf.Leaf<U32>, +d: Nat, +v: Se.Lts, +el: {v == l : Se.Lts}, +M: Mg.Names, +e: Nat,
  +ok: Se.LtsOk(v, rows), +l1: {Nat.is_eq(Se.Len(v), 0n) == False{} : Bool}, +fl: {N.fits(32n, Se.Len(v)) == True{} : Bool}, tb: Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, l, M, e>,
  +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: {U32.is_zero(Sd.Byte.to_u32(bt)) == False{} : Bool}, a: Rn.At<v, p, kp>, +i: U32, +b2: U32, +p2: U32, -n2: U32, er: {P.At(R.Letter, rows, i) == R.Letter{b2, p2, n2} : R.Letter}, +h: {Bool.and(U32.is_lt(i, U.U(Se.Len(v))), Se.Miss(Sd.Byte.to_u32(bt), p, b2, p2)) == hit : Bool},
  old: Byte<l, M, e, Con{bt, kp}, R.Name.look(Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p)>) -> Byte<l, M, e, Con{bt, kp}, R.Name.guessed(hit, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p, i)>:
  match hit:
    case True{}:
      guess_at(l, rows, heads, dense, d, v, el, M, e, ok, l1, fl, tb, bt, p, kp, nb, a, i, b2, p2, n2, er, K.and.r(U32.is_lt(i, U.U(Se.Len(v))), Se.Miss(Sd.Byte.to_u32(bt), p, b2, p2), h),
        Se.letter_at(v, rows, ok, i,
          (%T.nat_u(Se.Len(v), fl) : {Nat.is_lt(U32.to_nat(i), _) == True{} : Bool};
           %Lo.lt_nat(i, U.U(Se.Len(v))) : {_ == True{} : Bool};
           K.and.l(U32.is_lt(i, U.U(Se.Len(v))), Se.Miss(Sd.Byte.to_u32(bt), p, b2, p2), h))))
    case False{}:
      old

def guess_row(x: R.Letter, +l: Se.Lts, +rows: Lf.Leaf<R.Letter>, +heads: Lf.Leaf<U32>, +dense: Lf.Leaf<U32>, +d: Nat, +v: Se.Lts, +el: {v == l : Se.Lts}, +M: Mg.Names, +e: Nat,
  +ok: Se.LtsOk(v, rows), +l1: {Nat.is_eq(Se.Len(v), 0n) == False{} : Bool}, +fl: {N.fits(32n, Se.Len(v)) == True{} : Bool}, tb: Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, l, M, e>,
  +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: {U32.is_zero(Sd.Byte.to_u32(bt)) == False{} : Bool}, a: Rn.At<v, p, kp>, +i: U32, er: {P.At(R.Letter, rows, i) == x : R.Letter}, old: Byte<l, M, e, Con{bt, kp}, R.Name.look(Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p)>) ->
  Byte<l, M, e, Con{bt, kp}, R.Name.guess((Ar.arr(R.Letter, rows), x), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p, i)>:
  match x:
    case R.Letter{+b2, +p2, n2}:
      guess_if(Bool.and(U32.is_lt(i, U.U(Se.Len(v))), Se.Miss(Sd.Byte.to_u32(bt), p, b2, p2)), l, rows, heads, dense, d, v, el, M, e, ok, l1, fl, tb, bt, p, kp, nb, a, i, b2, p2, n2, er, {==}, old)

def byte_tables(+n: Da.NM, +l: Se.Lts, +M: Mg.Names, +e: Nat, +tb: Rn.Tb<n, l, M, e>, +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: {U32.is_zero(Sd.Byte.to_u32(bt)) == False{} : Bool}, +a: Rn.At<l, p, kp>, t: Rn.Tb<n, l, M, e>) ->
  Byte<l, M, e, Con{bt, kp}, R.Name.byte(Da.na(n), Sd.Byte.to_u32(bt), p)>:
  match t:
    case Rn.Tb{+rows, +heads, +dense, +d, +v, +el, +en, +hd, he, fr, fh, fd, +ok, lk, hv, de, cv, bl, +ls, +l1, m1, ms}:
      +old = look_tables(n, l, M, e, tb, bt, p, kp, nb, a, tb)
      %Equal.sym(Da.NM, n, NMs(rows, heads, dense, d, Se.Len(v), M, e), en) : Byte<l, M, e, Con{bt, kp}, R.Name.byte(Da.na(_), Sd.Byte.to_u32(bt), p)>
      %Equal.sym(Array<R.Letter> & R.Letter, Array.get(R.Letter, Ar.arr(R.Letter, rows), U32.inc(p)), (Ar.arr(R.Letter, rows), P.At(R.Letter, rows, U32.inc(p))), P.get_is(R.Letter, rows, U32.inc(p))) :
        Byte<l, M, e, Con{bt, kp}, R.Name.guess(_, Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(len(M)), U.U(P.Pow(e)), Sd.Byte.to_u32(bt), p, U32.inc(p))>
      guess_row(P.At(R.Letter, rows, U32.inc(p)), l, rows, heads, dense, d, v, el, M, e, ok, l1, N.fits.le(32n, Se.Len(v), P.Pow(d), ls, Rn.pow_fit(d, hd)), (%en : Rn.Tb<_, l, M, e>; tb), bt, p, kp, nb,
        (%Equal.sym(Se.Lts, v, l, el) : Rn.At<_, p, kp>; a), U32.inc(p), {==}, (%en : Byte<l, M, e, Con{bt, kp}, Look(_, Sd.Byte.to_u32(bt), p)>; old))
