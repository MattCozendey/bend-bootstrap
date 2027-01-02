import Base
import ../../../Shared/shared.bend as Sd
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
import ./store_name.bend as Nm
import ./store_bits.bend as B
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ./top_data.bend as Da
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./top_over.bend as Ov
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/u32.bend as U3
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/digits.bend as Dg

# A letter of the reader's names
# ==============================

# The bytes
# ---------

# One letter at each place
# ------------------------

def lt_not(-G: Type, a: Nat, h: K.Yes(Nat.is_lt(a, a))) -> G:
  match a:
    case 0n:
      K.ff(G, h)
    case 1n+p:
      lt_not(G, p, h)

def above(-G: Type, -h: Se.Lt, +t: Se.Lts, -rows: Ar.Tree<R.Letter>, k: Se.LtOk<h, t, rows, Se.LtsOk(t, rows)>, +ft: K.Yes(N.fits(32n, Se.Len(t))), -e: Se.Lt, ep: {Se.Place(h) == Se.Place(e) : U32}, r: Se.Row.Is<t, rows, e>) -> G:
  match r:
    case Se.Row.Is{_, _, _, sm}:
      lt_not(G, Se.Len(t),
        (%Se.place_nat(t, Se.Place(h), Se.ei_of(h, t, rows, Se.one_of(h, t, rows, Se.LtsOk(t, rows), k)), ft) : K.Yes(Nat.is_lt(_, Se.Len(t)));
         %Equal.sym(U32, Se.Place(h), Se.Place(e), ep) : K.Yes(Nat.is_lt(U32.to_nat(_), Se.Len(t)));
         sm))

def place_one(l: Se.Lts, -rows: Ar.Tree<R.Letter>, +ok: Se.LtsOk(l, rows), fl: K.Yes(N.fits(32n, Se.Len(l))), -e: Se.Lt, -e2: Se.Lt, ep: {Se.Place(e) == Se.Place(e2) : U32}, x: Se.In<l, e>, y: Se.In<l, e2>) -> {e == e2 : Se.Lt}:
  match l:
    case Nil{}:
      Se.in_nil(e, {e == e2 : Se.Lt}, x)
    case Con{+h, +t}:
      +ft = N.fits.le(32n, Se.Len(t), 1n+Se.Len(t), K.lt.weak(Se.Len(t), 1n+Se.Len(t), A1.lt.next(Se.Len(t))), fl)
      {\{Se.Was.now: a => \{Se.Was.now: b => (%Equal.sym(Se.Lt, e2, h, b) : {e == _ : Se.Lt}; a); \{Se.Was.old: q3 => above({e == e2 : Se.Lt}, h, t, rows, ok, ft, e2, (%a : {Se.Place(_) == Se.Place(e2) : U32}; ep), Se.row_is(t, rows, e2, Se.rest_of(h, t, rows, Se.LtsOk(t, rows), ok), q3, ft)); \{}}}; \{Se.Was.old: q3 => \{Se.Was.now: b => above({e == e2 : Se.Lt}, h, t, rows, ok, ft, e, (%b : {Se.Place(_) == Se.Place(e) : U32}; Equal.sym(U32, Se.Place(e), Se.Place(e2), ep)), Se.row_is(t, rows, e, Se.rest_of(h, t, rows, Se.LtsOk(t, rows), ok), q3, ft)); \{Se.Was.old: q22 => place_one(t, rows, Se.rest_of(h, t, rows, Se.LtsOk(t, rows), ok), ft, e, e2, ep, q3, q22); \{}}}; \{}}} : @x2: Se.Was<h, t, e> -> @y2: Se.Was<h, t, e2> -> {e == e2 : Se.Lt}}(Se.was(h, t, e, x), Se.was(h, t, e2, y))

# the names of one place are one
def name_at(+l: Se.Lts, -rows: Ar.Tree<R.Letter>, ok: Se.LtsOk(l, rows), fl: K.Yes(N.fits(32n, Se.Len(l))), -i: U32, -k: Mg.Name, -k2: Mg.Name, x: Rn.At<l, i, k>, y: Rn.At<l, i, k2>) -> {k == k2 : Mg.Name}:
  match x y:
    case Rn.At{b, p, n, in} Rn.At{b2, p2, n2, in2}:
      %place_one(l, rows, ok, fl, Se.Lt{i, b, p, n, k}, Se.Lt{i, b2, p2, n2, k2}, {==}, in, in2) : {Rn.Lt.k(Se.Lt{i, b, p, n, k}) == Rn.Lt.k(_) : Mg.Name}
      {==}

# the letter that a walk found is the name
def found_parts(+l: Se.Lts, -rows: Ar.Tree<R.Letter>, ok: Se.LtsOk(l, rows), fl: K.Yes(N.fits(32n, Se.Len(l))), -i: U32, +bt: Word(8n), -p: U32, -k: Mg.Name, +kp: Mg.Name, nz: K.No(U32.is_zero(i)), a: Rn.At<l, p, kp>, x: Rn.Parts<l, i, Sd.Byte.to_u32(bt), p, k>) -> {k == Con{bt, kp} : Mg.Name}:
  match x:
    case Rn.Parts.nil{ei, _}:
      K.no.both({k == Con{bt, kp} : Mg.Name}, U32.is_zero(i), (%Equal.sym(U32, i, 0, ei) : K.Yes(U32.is_zero(_)); {==}), nz)
    case Rn.Parts.con{+c, +r, ek, eb, pr}:
      Equal.trans(Mg.Name, k, Con{c, r}, Con{bt, kp}, ek,
        (%Equal.sym(Word(8n), c, bt, (%Dg.byte(bt) : {c == _ : Word(8n)}; %Equal.sym(U32, Sd.Byte.to_u32(bt), Sd.Byte.to_u32(c), eb) : {c == Sd.Byte.from_u32(_) : Word(8n)}; Equal.sym(Word(8n), Sd.Byte.from_u32(Sd.Byte.to_u32(c)), c, Dg.byte(c)))) : {Con{_, r} == Con{bt, kp} : Mg.Name};
         %Equal.sym(Mg.Name, r, kp, name_at(l, rows, ok, fl, p, r, kp, pr, a)) : {Con{bt, _} == Con{bt, kp} : Mg.Name};
         {==}))

# No letter with the parts
# ------------------------

def Go(-b: U32, -p: U32, -all: Se.Lts, -heads: Ar.Tree<U32>, -d: Nat) -> Data:
  Se.Reach<all, P.At(U32, heads, U.U(Rn.Bucket(d, b, p))), b, p>

def has_go(+t: Se.Lts, +b: U32, +p: U32, -all: Se.Lts, -heads: Ar.Tree<U32>, -d: Nat, +nb: K.No(U32.is_zero(b)), h: K.Yes(Se.Has(t, b, p)), k: Rn.Linked(t, all, heads, d)) -> Go(b, p, all, heads, d):
  match t:
    case Nil{}:
      K.ff(Go(b, p, all, heads, d), h)
    case Con{Se.Lt{_, +b2, +p2, _, _}, +t}:
      Ar.Both{x, +y} = k
      -t1 = Go(b, p, all, heads, d)
      By.bool.of(Se.Miss(b, p, b2, p2), z => @h2: K.Yes(Bool.or(z, Se.Has(t, b, p))) -> t1, +ms => h2 => {\{Rn.Link.zero: e => K.no.both(t1, U32.is_zero(b), e, nb); \{Rn.Link.some: r => r; \{}}} : @k2: Rn.Link<b, p, all, heads, d> -> t1}((%Equal.sym(U32, b, b2, Se.miss_b(b, p, b2, p2, ms)) : Rn.Link<_, p, all, heads, d>; %Equal.sym(U32, p, p2, Se.miss_p(b, p, b2, p2, ms)) : Rn.Link<b2, _, all, heads, d>; x)), ms => h2 => has_go(t, b, p, all, heads, d, nb, h2, y))(h)

# The tables with a letter more
# -----------------------------

# what the reader has after it looked for a byte before a name
type Byte<-l: Se.Lts, -M: Mg.Names, -e: Nat, -k: Mg.Name, -r: R.Named> is Data:
  Byte.no{n: Da.NM, eq: {r == R.Named{Da.na(n), 0} : R.Named}, z: {Ov.NM.room(n) == 0 : U32}}
  Byte.on{n: Da.NM, l2: Se.Lts, x: U32, eq: {r == R.Named{Da.na(n), x} : R.Named}, up: Se.Sub<l, l2>, tb: Rn.Tb<n, l2, M, e>, at: Rn.At<l2, x, k>}

def tb_letter(
  +rows: Ar.Tree<R.Letter>, +heads: Ar.Tree<U32>, +dense: Ar.Tree<U32>, +d: Nat, +v: Se.Lts, +M: Mg.Names, +ln: Nat, el: {ln == Sd.Names.len(M) : Nat}, +e: Nat,
  +hd: K.Yes(Nat.is_le(d, 24n)), he: K.Yes(Nat.is_le(e, 24n)),
  +fr: P.Full(R.Letter, d, rows), +fh: P.Full(U32, d, heads), fd: P.Full(U32, d, dense),
  ok: Se.LtsOk(v, rows), +lk: Rn.Linked(v, v, heads, d), +hv: Ar.All<U32, x => Se.Nx<v, x>, heads>,
  de: Rn.Dense(v, dense, M), cv: Rn.Covered(Rn.Rest(M), v, dense), +bl: Rn.Blank(P.Pow(d), dense, Se.Len(v)), l1: K.No(Nat.is_eq(Se.Len(v), 0n)),
  m1: K.No(Nat.is_eq(Sd.Names.len(M), 0n)), ms: K.Yes(Nat.is_le(Sd.Names.len(M), P.Pow(e))),
  +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: K.No(U32.is_zero(Sd.Byte.to_u32(bt))), a: Rn.At<v, p, kp>, +hc: K.Yes(Nat.is_lt(Se.Len(v), P.Pow(d))),
  f: Go(Sd.Byte.to_u32(bt), p, v, heads, d) -> Empty, +g: Nat, +eg: {g == Rn.Bucket(d, Sd.Byte.to_u32(bt), p) : Nat}
) -> Rn.Tb<Da.NM{P.With(R.Letter, rows, U.U(Se.Len(v)), R.Letter{Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g))}), P.With(U32, heads, U.U(g), U.U(Se.Len(v))), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(Se.Len(v))), U.U(P.Pow(d)), dense, U.U(ln), U.U(P.Pow(e))},
    Con{Se.Lt{U.U(Se.Len(v)), Sd.Byte.to_u32(bt), p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, M, e>:
  match a:
    case Rn.At{pb, pp, pn, ip}:
      +t2 = U.U(Se.Len(v))
      +t1 = Sd.Byte.to_u32(bt)
      %Equal.sym(Nat, ln, Sd.Names.len(M), el) : Rn.Tb<Da.NM{P.With(R.Letter, rows, t2, R.Letter{t1, p, P.At(U32, heads, U.U(g))}), P.With(U32, heads, U.U(g), t2), U32.sub(U.U(P.Pow(d)), 1), U32.inc(t2), U.U(P.Pow(d)), dense, U.U(_), U.U(P.Pow(e))},
        Con{Se.Lt{t2, t1, p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, M, e>
      Rn.Tb{P.With(R.Letter, rows, t2, R.Letter{t1, p, P.At(U32, heads, U.U(g))}), P.With(U32, heads, U.U(g), t2), dense, d,
        Con{Se.Lt{t2, t1, p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, {==}, {==}, hd, he,
        P.with_full(R.Letter, d, rows, t2, R.Letter{t1, p, P.At(U32, heads, U.U(g))}, fr),
        P.with_full(U32, d, heads, U.U(g), t2, fh), fd,
        Se.LtOk.next{t2, p, P.At(U32, heads, U.U(g)), bt, kp, {==}, {==}, l1,
          P.with_same(R.Letter, rows, t2, R.Letter{t1, p, P.At(U32, heads, U.U(g))}), nb, pb, pp, pn, ip,
          P.at_all(U32, x => Se.Nx<v, x>, heads, U.U(g), hv), By.bool(Se.Has(v, t1, p), z => @g2: (@h: K.Yes(z) -> Go(t1, p, v, heads, d)) -> K.No(z), g2 => Empty.absurd(K.No(True{}), f(g2({==}))), g2 => {==})(h => has_go(v, t1, p, v, heads, d, nb, h, lk)),
          Rn.rows_keep(v, rows, R.Letter{t1, p, P.At(U32, heads, U.U(g))}, d, fr, Kp.pow_fits(d, hd), Se.Len(v), hc, K.le.refl(Se.Len(v)), ok)},
        Ar.Both{
          Rn.Link.some{ (%eg : Se.Reach<Con{Se.Lt{t2, t1, p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, P.At(U32, P.With(U32, heads, U.U(g), t2), U.U(_)), t1, p>; %Equal.sym(U32, P.At(U32, P.With(U32, heads, U.U(g), t2), U.U(g)), t2, P.with_same(U32, heads, U.U(g), t2)) : Se.Reach<Con{Se.Lt{t2, t1, p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, _, t1, p>; Se.Reach.here{P.At(U32, heads, U.U(g)), Con{bt, kp}, Se.In.here{v, {==}}})},
          Rn.linked_up(v, v, heads, d, fh, Kp.pow_fits(d, hd), g, (%Equal.sym(Nat, g, Rn.Bucket(d, t1, p), eg) : K.Yes(Nat.is_lt(_, P.Pow(d))); Rn.bucket_low(d, t1, p)), t2, t1, p, Con{bt, kp}, lk)},
        P.with_all(U32, x2 => Se.Nx<Con{Se.Lt{t2, t1, p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v}, x2>, heads, U.U(g), t2, Rn.firsts_up(Se.Lt{t2, t1, p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v, heads, hv), Se.Nx.some{t1, p, P.At(U32, heads, U.U(g)), Con{bt, kp}, Se.In.here{v, Equal.cong(Se.Lt, Se.Lts, z2 => Con{z2, v}, Se.Lt{t2, t1, p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, Se.Lt{t2, t1, p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, {==})}}),
        Ar.Both{Rn.Num.none{Rn.blank_new(dense, Se.Len(v), P.Pow(d), hc, bl)}, de},
        Rn.cov_up(Rn.Rest(M), Se.Lt{t2, t1, p, P.At(U32, heads, U.U(g)), Con{bt, kp}}, v, dense, cv),
        Rn.blank_more(P.Pow(d), dense, Se.Len(v), bl), K.lt.le(Se.Len(v), P.Pow(d), hc), {==}, m1, ms}

# The walk from the first letter of a chain
# -----------------------------------------

def or_ones(n: Nat, x: Word(n)) -> {Word.or(n, x, Word.not(n, Word.zero(n))) == Word.not(n, Word.zero(n)) : Word(n)}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, t}:
      %or_ones(p, t) : {WCon{True{}, Word.or(p, t, Word.not(p, Word.zero(p)))} == WCon{True{}, _} : Word(1n+p)}
      {==}
    case 1n++p WCon{False{}, t}:
      %or_ones(p, t) : {WCon{True{}, Word.or(p, t, Word.not(p, Word.zero(p)))} == WCon{True{}, _} : Word(1n+p)}
      {==}

# the tables of the reader, with n as numbers
def NMs(rows: Ar.Tree<R.Letter>, heads: Ar.Tree<U32>, dense: Ar.Tree<U32>, +d: Nat, c: Nat, M: Mg.Names, e: Nat) -> Da.NM:
  Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), dense, U.U(Sd.Names.len(M)), U.U(P.Pow(e))}

def lt_back(+c: Nat, +d: Nat, +hd: K.Yes(Nat.is_le(d, 24n)), ls: K.Yes(Nat.is_le(c, P.Pow(d))), ez: K.Yes(U32.is_lt(U.U(c), U.U(P.Pow(d))))) -> K.Yes(Nat.is_lt(c, P.Pow(d))):
  %U3.lt.nat(c, P.Pow(d), N.fits.le(32n, c, P.Pow(d), ls, Kp.pow_fits(d, hd)), Kp.pow_fits(d, hd)) : K.Yes(_)
  ez

def byte_on(-l: Se.Lts, -k: Mg.Name, +rows: Ar.Tree<R.Letter>, +heads: Ar.Tree<U32>, +dense: Ar.Tree<U32>, +d: Nat, +c: Nat, +M: Mg.Names, +e: Nat, -i: U32, +g: U32, +first: U32, +b: U32, +p: U32, +nk: Se.Lt, +v: Se.Lts, el: {v == l : Se.Lts},
  r: Ar.Both<Rn.Tb<Da.NM{P.With(R.Letter, rows, U.U(c), R.Letter{b, p, first}), P.With(U32, heads, g, U.U(c)), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(c)), U.U(P.Pow(d)), dense, U.U(Sd.Names.len(M)), U.U(P.Pow(e))}, Con{nk, v}, M, e>, Rn.At<Con{nk, v}, U.U(c), k>>) ->
  Byte<l, M, e, k, R.Name.put(1n, i, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), Ar.arr(U32, dense), U.U(Sd.Names.len(M)), U.U(P.Pow(e)), g, first, b, p)>:
  match r:
    case Ar.Both{tb, at}:
      -t3 = Array.set(U32, Ar.arr(U32, heads), g, U.U(c))
      +t2 = U.U(Sd.Names.len(M))
      +t1 = P.With(R.Letter, rows, U.U(c), R.Letter{b, p, first})
      %el : Byte<_, M, e, k, R.Name.put(1n, i, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), Ar.arr(U32, dense), t2, U.U(P.Pow(e)), g, first, b, p)>
      %Equal.sym(Array<R.Letter>, Array.set(R.Letter, Ar.arr(R.Letter, rows), U.U(c), R.Letter{b, p, first}), Ar.arr(R.Letter, t1), P.set_is(R.Letter, rows, U.U(c), R.Letter{b, p, first})) :
        Byte<v, M, e, k, R.Named{R.Names{_, t3, U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(c)), U.U(P.Pow(d)), Ar.arr(U32, dense), t2, U.U(P.Pow(e))}, U.U(c)}>
      %Equal.sym(Array<U32>, t3, Ar.arr(U32, P.With(U32, heads, g, U.U(c))), P.set_is(U32, heads, g, U.U(c))) :
        Byte<v, M, e, k, R.Named{R.Names{Ar.arr(R.Letter, t1), _, U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(c)), U.U(P.Pow(d)), Ar.arr(U32, dense), t2, U.U(P.Pow(e))}, U.U(c)}>
      Byte.on{Da.NM{t1, P.With(U32, heads, g, U.U(c)), U32.sub(U.U(P.Pow(d)), 1), U32.inc(U.U(c)), U.U(P.Pow(d)), dense, t2, U.U(P.Pow(e))},
        Con{nk, v}, U.U(c), {==}, Se.Sub.more{nk, v, Se.Sub.same{{==}}, {==}}, tb, at}

# the name by the finder
def Look(n: Da.NM, +b: U32, +p: U32) -> R.Named:
  match n:
    case Da.NM{rows, heads, mask, count, room, dense, used, most}:
      R.Name.look(Ar.arr(R.Letter, rows), Ar.arr(U32, heads), mask, count, room, Ar.arr(U32, dense), used, most, b, p)

def byte_tables(+n: Da.NM, +l: Se.Lts, +M: Mg.Names, +e: Nat, +tb: Rn.Tb<n, l, M, e>, +bt: Word(8n), +p: U32, +kp: Mg.Name, +nb: K.No(U32.is_zero(Sd.Byte.to_u32(bt))), +a: Rn.At<l, p, kp>, t: Rn.Tb<n, l, M, e>) ->
  Byte<l, M, e, Con{bt, kp}, R.Name.byte(Da.na(n), Sd.Byte.to_u32(bt), p)>:
  match t:
    case Rn.Tb{+rows, +heads, +dense, +d, +v, +el, +en, +hd, _, _, _, _, +ok, _, _, _, _, _, +ls, +l1, _, _}:
      -t16 = Ar.arr(U32, dense)
      -t15 = Ar.arr(U32, heads)
      -t12 = Ar.arr(R.Letter, rows)
      +t11 = U.U(Se.Len(v))
      +t10 = N.fits.le(32n, Se.Len(v), P.Pow(d), ls, Kp.pow_fits(d, hd))
      +t4 = U.U(Sd.Names.len(M))
      +t1 = Sd.Byte.to_u32(bt)
      +old = {\{Rn.Tb: +rows2 => +heads2 => +dense2 => +d2 => +v2 => +el2 => +en2 => +hd2 => he => fr => fh => fd => +ok2 => lk => +hv => de => cv => bl => +ls2 => +l12 => m1 => ms => (+t14 = N.fits.le(32n, Se.Len(v2), P.Pow(d2), ls2, Kp.pow_fits(d2, hd2)); (-t9 = Ar.arr(U32, dense2); (-t8 = Ar.arr(U32, heads2); (-t7 = Ar.arr(R.Letter, rows2); (+t6 = U.U(Se.Len(v2)); (+t3 = U.U(P.Pow(d2)); -t19 = Bool.pick(Nat, U32.is_lt(t6, t3), 1n, 2n); (%Equal.sym(Da.NM, n, NMs(rows2, heads2, dense2, d2, Se.Len(v2), M, e), en2) : Byte<l, M, e, Con{bt, kp}, Look(_, t1, p)>; +g = Rn.Bucket(d2, t1, p); +fl = t14; +hx = R.Letter.hash(t1, p); %Equal.sym(U32, U32.and(hx, U32.sub(t3, 1)), U.U(g), Equal.sym(U32, U.U(Tp.Place(d2, hx)), P.Wrap(t3, hx), U3.back(P.Wrap(t3, hx)))) : Byte<l, M, e, Con{bt, kp}, R.Name.first(Array.get(U32, t8, _), t7, U32.sub(t3, 1), t6, t3, t9, t4, U.U(P.Pow(e)), _, t1, p)>; %Equal.sym(Array<U32> & U32, Array.get(U32, t8, U.U(g)), (t8, P.At(U32, heads2, U.U(g))), P.get_is(U32, heads2, U.U(g))) : Byte<l, M, e, Con{bt, kp}, R.Name.first(_, t7, U32.sub(t3, 1), t6, t3, t9, t4, U.U(P.Pow(e)), U.U(g), t1, p)>; +i0 = P.At(U32, heads2, U.U(g)); -t5 = R.Seek.go(S.Steps.of(i0), R.Seek{t7, i0, U32.is_zero(i0)}, t1, p); +nx = P.at_all(U32, x => Se.Nx<v2, x>, heads2, U.U(g), hv); {\{Se.Sought.no: +i => q => ex => z => no2 => (%Equal.sym(R.Seek, t5, R.Seek{t7, i, q}, ex) : Byte<l, M, e, Con{bt, kp}, R.Name.found(_, t8, U32.sub(t3, 1), t6, t3, t9, t4, U.U(P.Pow(e)), U.U(g), i0, t1, p)>; %Equal.sym(Bool, U32.is_zero(i), True{}, z) : Byte<l, M, e, Con{bt, kp}, R.Name.put(Bool.pick(Nat, _, t19, 0n), i, t7, t8, U32.sub(t3, 1), t6, t3, t9, t4, U.U(P.Pow(e)), U.U(g), i0, t1, p)>; By.bool.of(U32.is_lt(t6, t3), z2 => Byte<l, M, e, Con{bt, kp}, R.Name.put(Bool.pick(Nat, z2, 1n, 2n), i, t7, t8, U32.sub(t3, 1), t6, t3, t9, t4, U.U(P.Pow(e)), U.U(g), i0, t1, p)>, ez => byte_on(l, Con{bt, kp}, rows2, heads2, dense2, d2, Se.Len(v2), M, e, i, U.U(g), i0, t1, p, Se.Lt{t6, t1, p, i0, Con{bt, kp}}, v2, el2, Ar.Both{ (%Equal.sym(U32, i0, P.At(U32, heads2, U.U(g)), {==}) : Rn.Tb<Da.NM{P.With(R.Letter, rows2, t6, R.Letter{t1, p, _}), P.With(U32, heads2, U.U(g), t6), U32.sub(t3, 1), U32.inc(t6), t3, dense2, t4, U.U(P.Pow(e))}, Con{Se.Lt{t6, t1, p, _, Con{bt, kp}}, v2}, M, e>; tb_letter(rows2, heads2, dense2, d2, v2, M, Sd.Names.len(M), {==}, e, hd2, he, fr, fh, fd, ok2, lk, hv, de, cv, bl, l12, m1, ms, bt, p, kp, nb, (%Equal.sym(Se.Lts, v2, l, el2) : Rn.At<_, p, kp>; a), lt_back(Se.Len(v2), d2, hd2, ls2, ez), r => no2((%Equal.sym(U32, i0, P.At(U32, heads2, U.U(g)), {==}) : Se.Reach<v2, _, t1, p>; r)), g, {==})), Rn.At{t1, p, i0, Se.In.here{v2, {==}}}}), ez => Byte.no{Da.NM{rows2, heads2, U32.sub(t3, 1), t6, 0, dense2, t4, U.U(P.Pow(e))}, {==}, {==}})); \{Se.Sought.yes: +i => q => ex => +nz => n2 => k => +in => (%Equal.sym(R.Seek, t5, R.Seek{t7, i, q}, ex) : Byte<l, M, e, Con{bt, kp}, R.Name.found(_, t8, U32.sub(t3, 1), t6, t3, t9, t4, U.U(P.Pow(e)), U.U(g), i0, t1, p)>; %Equal.sym(Bool, U32.is_zero(i), False{}, nz) : Byte<l, M, e, Con{bt, kp}, R.Name.put(Bool.pick(Nat, _, t19, 0n), i, t7, t8, U32.sub(t3, 1), t6, t3, t9, t4, U.U(P.Pow(e)), U.U(g), i0, t1, p)>; Byte.on{Da.NM{rows2, heads2, U32.sub(t3, 1), t6, t3, dense2, t4, U.U(P.Pow(e))}, l, i, {==}, Se.Sub.same{{==}}, (%en2 : Rn.Tb<_, l, M, e>; tb), (%el2 : Rn.At<_, i, Con{bt, kp}>; %found_parts(v2, rows2, ok2, t14, i, bt, p, k, kp, nz, (%Equal.sym(Se.Lts, v2, l, el2) : Rn.At<_, p, kp>; a), Rn.parts(v2, rows2, ok2, i, t1, p, n2, k, in)) : Rn.At<v2, i, _>; Rn.At{t1, p, n2, in})}); \{}}} : @s2: Se.Sought<v2, rows2, t5, i0, t1, p> -> Byte<l, M, e, Con{bt, kp}, R.Name.found(t5, t8, U32.sub(t3, 1), t6, t3, t9, t4, U.U(P.Pow(e)), U.U(g), i0, t1, p)>}(Se.seek(S.Steps.of(i0), v2, rows2, ok2, fl, Se.zero_at(v2, rows2, ok2, l12), t1, p, nb)(i0, nx, (%Equal.sym(U32, U32.or(i0, 4294967295), 4294967295, {\{U32: +w => (%Equal.sym(U32, 4294967295, U32{Word.not(32n, Word.zero(32n))}, {==}) : {U32.or(U32{w}, _) == _ : U32}; (%or_ones(32n, w) : {U32{Word.or(32n, w, Word.not(32n, Word.zero(32n)))} == U32{_} : U32}; {==})); \{}} : @x2: U32 -> {U32.or(x2, 4294967295) == 4294967295 : U32}}(i0)) : K.Yes(Nat.is_lt(U32.to_nat(i0), U32.to_nat(_))); %Na.lt.to(i0, 4294967295) : K.Yes(_); Q.lt.trans(i0, 16777216, 4294967295, Nm.small_24(i0, B.shape24(i0, (%U3.back(i0) : K.Yes(B.Fits(24n, _)); Kp.place_fits(d2, hd2, U32.to_nat(i0), K.lt.le.lt(U32.to_nat(i0), Se.Len(v2), P.Pow(d2), {\{Se.Nx.none: e2 => (%Equal.sym(U32, i0, 0, Q.eq.of(i0, 0, e2)) : K.Yes(Nat.is_lt(U32.to_nat(_), Se.Len(v2))); Se.pos_not(Se.Len(v2), l12)); \{Se.Nx.some: b => p2 => m => k2 => in2 => Se.place_lt(v2, rows2, Se.Lt{i0, b, p2, m, k2}, Se.cut(v2, rows2, Se.Lt{i0, b, p2, m, k2}, ok2, in2), fl); \{}}} : @nx2: Se.Nx<v2, i0> -> K.Yes(Nat.is_lt(U32.to_nat(i0), Se.Len(v2)))}(nx), ls2))), B.bits(i0))), {==}))))))))))); \{}} : @t2: Rn.Tb<n, l, M, e> -> Byte<l, M, e, Con{bt, kp}, Look(n, t1, p)>}(tb)
      %Equal.sym(Da.NM, n, NMs(rows, heads, dense, d, Se.Len(v), M, e), en) : Byte<l, M, e, Con{bt, kp}, R.Name.byte(Da.na(_), t1, p)>
      %Equal.sym(Array<R.Letter> & R.Letter, Array.get(R.Letter, t12, U32.inc(p)), (t12, P.At(R.Letter, rows, U32.inc(p))), P.get_is(R.Letter, rows, U32.inc(p))) :
        Byte<l, M, e, Con{bt, kp}, R.Name.guess(_, t15, U32.sub(U.U(P.Pow(d)), 1), t11, U.U(P.Pow(d)), t16, t4, U.U(P.Pow(e)), t1, p, U32.inc(p))>
      {\{R.Letter: +b2 => +p22 => n22 => er2 => (+t13 = Se.Miss(t1, p, b2, p22); By.bool.of(Bool.and(U32.is_lt(U32.inc(p), t11), t13), hit => Byte<l, M, e, Con{bt, kp}, R.Name.guessed(hit, t12, t15, U32.sub(U.U(P.Pow(d)), 1), t11, U.U(P.Pow(d)), t16, t4, U.U(P.Pow(e)), t1, p, U32.inc(p))>, +h => (+t18 = K.and.r(U32.is_lt(U32.inc(p), t11), t13, h); {\{Se.Letter.At: +b3 => +p3 => +n3 => k3 => in3 => at => (-t17: R.Letter = R.Letter{b3, p3, n3}; (+ee = Equal.trans(R.Letter, t17, P.At(R.Letter, rows, U32.inc(p)), R.Letter{b2, p22, n22}, Equal.sym(R.Letter, P.At(R.Letter, rows, U32.inc(p)), t17, at), er2); (+on : Se.In<v, Se.Lt{U32.inc(p), t1, p, n3, k3}> = (%{(%Equal.sym(U32, t1, b2, Se.miss_b(t1, p, b2, p22, t18)) : {b3 == _ : U32}; %ee : {Se.Row.b(t17) == Se.Row.b(_) : U32}; {==}) : {b3 == t1 : U32}} : Se.In<v, Se.Lt{U32.inc(p), _, p, n3, k3}>; %{(%Equal.sym(U32, p, p22, Se.miss_p(t1, p, b2, p22, t18)) : {p3 == _ : U32}; %ee : {Se.Row.p(t17) == Se.Row.p(_) : U32}; {==}) : {p3 == p : U32}} : Se.In<v, Se.Lt{U32.inc(p), b3, _, n3, k3}>; in3); +nz = By.bool.of(U32.is_zero(U32.inc(p)), z => K.No(U32.is_zero(U32.inc(p))), +e2 => Empty.absurd(K.No(U32.is_zero(U32.inc(p))), Se.reach_zero(v, rows, ok, t10, Se.zero_at(v, rows, ok, l1), U32.inc(p), t1, p, nb, Se.Reach.here{n3, k3, on}, Q.eq.of(U32.inc(p), 0, e2))), e2 => e2); Byte.on{Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), t11, U.U(P.Pow(d)), dense, t4, U.U(P.Pow(e))}, l, U32.inc(p), {==}, Se.Sub.same{{==}}, (%en : Rn.Tb<_, l, M, e>; tb), (%el : Rn.At<_, U32.inc(p), Con{bt, kp}>; %found_parts(v, rows, ok, t10, U32.inc(p), bt, p, k3, kp, nz, (%Equal.sym(Se.Lts, v, l, el) : Rn.At<_, p, kp>; a), Rn.parts(v, rows, ok, U32.inc(p), t1, p, n3, k3, on)) : Rn.At<v, U32.inc(p), _>; Rn.At{t1, p, n3, on})}))); \{}} : @s22: Se.Letter.At<v, rows, U32.inc(p)> -> Byte<l, M, e, Con{bt, kp}, R.Name.guessed(True{}, t12, t15, U32.sub(U.U(P.Pow(d)), 1), t11, U.U(P.Pow(d)), t16, t4, U.U(P.Pow(e)), t1, p, U32.inc(p))>}(Se.letter_at(v, rows, ok, U32.inc(p), (%T.nat_u(Se.Len(v), t10) : K.Yes(Nat.is_lt(U32.to_nat(U32.inc(p)), _)); %Na.lt.to(U32.inc(p), t11) : K.Yes(_); K.and.l(U32.is_lt(U32.inc(p), t11), t13, h))))), h => (%en : Byte<l, M, e, Con{bt, kp}, Look(_, t1, p)>; old))); \{}} : @x3: R.Letter -> @er2: {P.At(R.Letter, rows, U32.inc(p)) == x3 : R.Letter} -> Byte<l, M, e, Con{bt, kp}, R.Name.guess((t12, x3), t15, U32.sub(U.U(P.Pow(d)), 1), t11, U.U(P.Pow(d)), t16, t4, U.U(P.Pow(e)), t1, p, U32.inc(p))>}(P.At(R.Letter, rows, U32.inc(p)), {==})
