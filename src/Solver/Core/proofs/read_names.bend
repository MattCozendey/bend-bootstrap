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

# The tables of the reader's names
# ================================

# the chain that a letter is in
def Bucket(d: Nat, b: U32, p: U32) -> Nat:
  Tp.Place(d, R.Letter.hash(b, p))

type Link<-b: U32, -p: U32, -all: Se.Lts, -heads: Lf.Leaf<U32>, -d: Nat> is Data:
  Link.zero{e: {U32.is_zero(b) == True{} : Bool}}
  Link.some{r: Se.Reach<all, P.At(U32, heads, U.U(Bucket(d, b, p))), b, p>}

# each letter of l is in its chain
def Linked(l: Se.Lts, -all: Se.Lts, -heads: Lf.Leaf<U32>, -d: Nat) -> Data:
  match l:
    case Nil{}:
      Unit
    case Con{Se.Lt{_, +b, +p, _, _}, t}:
      Ar.Both<Link<b, p, all, heads, d>, Linked(t, all, heads, d)>

# x is 0, or the number of the name k
type Num<-M: Mg.Names, -k: Mg.Name, -x: U32> is Data:
  Num.none{e: {x == 0 : U32}}
  Num.some{h: {Mg.Names.has(M, x) == True{} : Bool}, e: {Mg.Names.get(M, x) == k : Mg.Name}}

def Dense(l: Se.Lts, -dense: Lf.Leaf<U32>, -M: Mg.Names) -> Data:
  match l:
    case Nil{}:
      Unit
    case Con{Se.Lt{+i, _, _, _, +k}, t}:
      Ar.Both<Num<M, k, P.At(U32, dense, i)>, Dense(t, dense, M)>

# a letter with a number is the name k
type Cov<-k: Mg.Name, -l: Se.Lts, -dense: Lf.Leaf<U32>> is Data:
  Cov{i: U32, b: U32, p: U32, n: U32, in: Se.In<l, Se.Lt{i, b, p, n, k}>, nz: {U32.is_zero(P.At(U32, dense, i)) == False{} : Bool}}

def Covered(M: Mg.Names, -l: Se.Lts, -dense: Lf.Leaf<U32>) -> Data:
  match M:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Ar.Both<Cov<k, l, dense>, Covered(rest, l, dense)>

# below n, the places from c on have no number
def Blank(n: Nat, -dense: Lf.Leaf<U32>, -c: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Ar.Both<{Bool.or(Nat.is_lt(p, c), U32.is_zero(P.At(U32, dense, U.U(p)))) == True{} : Bool}, Blank(p, dense, c)>

def Rest(M: Mg.Names) -> Mg.Names:
  match M:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# the letters are l, and the names with a number are M: 2^d letters, and 2^e numbers
type Tb<-n: Da.NM, -l: Se.Lts, -M: Mg.Names, -e: Nat> is Data:
  Tb{
    rows: Lf.Leaf<R.Letter>, heads: Lf.Leaf<U32>, dense: Lf.Leaf<U32>, d: Nat, v: Se.Lts, el: {v == l : Se.Lts},
    en: {n == Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), dense, U.U(List.length(&2, Mg.Name, M)), U.U(P.Pow(e))} : Da.NM},
    hd: {Nat.is_le(d, 24n) == True{} : Bool}, he: {Nat.is_le(e, 24n) == True{} : Bool},
    fr: P.Full(R.Letter, d, rows), fh: P.Full(U32, d, heads), fd: P.Full(U32, d, dense),
    ok: Se.LtsOk(v, rows), lk: Linked(v, v, heads, d), hv: Ar.All<U32, x => Se.Nx<v, x>, heads>,
    de: Dense(v, dense, M), cv: Covered(Rest(M), v, dense), bl: Blank(P.Pow(d), dense, Se.Len(v)),
    ls: {Nat.is_le(Se.Len(v), P.Pow(d)) == True{} : Bool}, l1: {Nat.is_eq(Se.Len(v), 0n) == False{} : Bool},
    m1: {Nat.is_eq(List.length(&2, Mg.Name, M), 0n) == False{} : Bool}, ms: {Nat.is_le(List.length(&2, Mg.Name, M), P.Pow(e)) == True{} : Bool}}

# l has the name k at the place x
type At<-l: Se.Lts, -x: U32, -k: Mg.Name> is Data:
  At{b: U32, p: U32, n: U32, in: Se.In<l, Se.Lt{x, b, p, n, k}>}

# Two letters are two names
# -------------------------

def miss_or(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def or_r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def Lt.b(e: Se.Lt) -> U32:
  match e:
    case Se.Lt{_, b, _, _, _}:
      b

def Lt.p(e: Se.Lt) -> U32:
  match e:
    case Se.Lt{_, _, p, _, _}:
      p

# a letter of l is one that Has finds
def has_was(+h: Se.Lt, +t: Se.Lts, +b: U32, +p: U32, -i: U32, -n: U32, -k: Mg.Name, w: Se.Was<h, t, Se.Lt{i, b, p, n, k}>, f: Se.In<t, Se.Lt{i, b, p, n, k}> -> {Se.Has(t, b, p) == True{} : Bool}) -> {Se.Has(Con{h, t}, b, p) == True{} : Bool}:
  match h w:
    case Se.Lt{+i2, +b2, +p2, +n2, +k2} Se.Was.now{+e}:
      miss_or(Se.Miss(b, p, b2, p2), Se.Has(t, b, p),
        (%Equal.cong(Se.Lt, U32, x => Lt.b(x), Se.Lt{i, b, p, n, k}, Se.Lt{i2, b2, p2, n2, k2}, e) : {Se.Miss(b, p, _, p2) == True{} : Bool};
         %Equal.cong(Se.Lt, U32, x => Lt.p(x), Se.Lt{i, b, p, n, k}, Se.Lt{i2, b2, p2, n2, k2}, e) : {Se.Miss(b, p, b, _) == True{} : Bool};
         Se.miss_same(b, p)))
    case Se.Lt{+i2, +b2, +p2, +n2, +k2} Se.Was.old{q}:
      or_r(Se.Miss(b, p, b2, p2), Se.Has(t, b, p), f(q))

def has_in(l: Se.Lts, +b: U32, +p: U32, -i: U32, -n: U32, -k: Mg.Name, x: Se.In<l, Se.Lt{i, b, p, n, k}>) -> {Se.Has(l, b, p) == True{} : Bool}:
  match l:
    case Nil{}:
      Se.in_nil(Se.Lt{i, b, p, n, k}, {Se.Has(Nil{}, b, p) == True{} : Bool}, x)
    case Con{+h, +t}:
      has_was(h, t, b, p, i, n, k, Se.was(h, t, Se.Lt{i, b, p, n, k}, x), y => has_in(t, b, p, i, n, k, y))

def ff2(-G: Type, -a: Bool, h: {a == True{} : Bool}, g: {a == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, a, True{}, Equal.sym(Bool, a, False{}, g), h))

# after the letter h no letter with its parts is in t
def once(-h: Se.Lt, +t: Se.Lts, -rows: Lf.Leaf<R.Letter>, -X: Data, k: Se.LtOk<h, t, rows, X>, +b: U32, +p: U32, eb: {Lt.b(h) == b : U32}, ep: {Lt.p(h) == p : U32}, -i: U32, -n: U32, -a: Mg.Name, y: Se.In<t, Se.Lt{i, b, p, n, a}>) -> Empty:
  match k:
    case Se.LtOk.zero{ee, et, at, r}:
      Se.in_nil(Se.Lt{i, b, p, n, a}, Empty, (%et : Se.In<_, Se.Lt{i, b, p, n, a}>; y))
    case Se.LtOk.next{i2, p2, n2, bt, kp, +ee, ei, ti, at, nb, pb, pp, pn, ip, nx, hu, r}:
      ff2(Empty, Se.Has(t, b, p), has_in(t, b, p, i, n, a, y),
        (%eb : {Se.Has(t, _, p) == False{} : Bool};
         %ep : {Se.Has(t, Lt.b(h), _) == False{} : Bool};
         %Equal.sym(Se.Lt, h, Se.Lt{i2, Sd.Byte.to_u32(bt), p2, n2, Con{bt, kp}}, ee) : {Se.Has(t, Lt.b(_), Lt.p(_)) == False{} : Bool};
         hu))

def bp_was(-h: Se.Lt, +t: Se.Lts, -rows: Lf.Leaf<R.Letter>, k: Se.LtOk<h, t, rows, Se.LtsOk(t, rows)>, +b: U32, +p: U32, -i: U32, -n: U32, -a: Mg.Name, -i2: U32, -n2: U32, -a2: Mg.Name,
  x: Se.Was<h, t, Se.Lt{i, b, p, n, a}>, y: Se.Was<h, t, Se.Lt{i2, b, p, n2, a2}>, f: Se.LtsOk(t, rows) -> Se.In<t, Se.Lt{i, b, p, n, a}> -> Se.In<t, Se.Lt{i2, b, p, n2, a2}> -> {i == i2 : U32}) -> {i == i2 : U32}:
  match x y:
    case Se.Was.now{e} Se.Was.now{e2}:
      Equal.cong(Se.Lt, U32, z => Se.Place(z), Se.Lt{i, b, p, n, a}, Se.Lt{i2, b, p, n2, a2}, Equal.trans(Se.Lt, Se.Lt{i, b, p, n, a}, h, Se.Lt{i2, b, p, n2, a2}, e, Equal.sym(Se.Lt, Se.Lt{i2, b, p, n2, a2}, h, e2)))
    case Se.Was.now{+e} Se.Was.old{q}:
      Empty.absurd({i == i2 : U32}, once(h, t, rows, Se.LtsOk(t, rows), k, b, p,
        Equal.cong(Se.Lt, U32, z => Lt.b(z), h, Se.Lt{i, b, p, n, a}, Equal.sym(Se.Lt, Se.Lt{i, b, p, n, a}, h, e)),
        Equal.cong(Se.Lt, U32, z => Lt.p(z), h, Se.Lt{i, b, p, n, a}, Equal.sym(Se.Lt, Se.Lt{i, b, p, n, a}, h, e)), i2, n2, a2, q))
    case Se.Was.old{q} Se.Was.now{+e}:
      Empty.absurd({i == i2 : U32}, once(h, t, rows, Se.LtsOk(t, rows), k, b, p,
        Equal.cong(Se.Lt, U32, z => Lt.b(z), h, Se.Lt{i2, b, p, n2, a2}, Equal.sym(Se.Lt, Se.Lt{i2, b, p, n2, a2}, h, e)),
        Equal.cong(Se.Lt, U32, z => Lt.p(z), h, Se.Lt{i2, b, p, n2, a2}, Equal.sym(Se.Lt, Se.Lt{i2, b, p, n2, a2}, h, e)), i, n, a, q))
    case Se.Was.old{q} Se.Was.old{q2}:
      f(Se.rest_of(h, t, rows, Se.LtsOk(t, rows), k), q, q2)

# the parts of a letter are its own
def bp_one(l: Se.Lts, -rows: Lf.Leaf<R.Letter>, ok: Se.LtsOk(l, rows), +b: U32, +p: U32, -i: U32, -n: U32, -a: Mg.Name, -i2: U32, -n2: U32, -a2: Mg.Name,
  x: Se.In<l, Se.Lt{i, b, p, n, a}>, y: Se.In<l, Se.Lt{i2, b, p, n2, a2}>) -> {i == i2 : U32}:
  match l:
    case Nil{}:
      Se.in_nil(Se.Lt{i, b, p, n, a}, {i == i2 : U32}, x)
    case Con{+h, +t}:
      bp_was(h, t, rows, ok, b, p, i, n, a, i2, n2, a2, Se.was(h, t, Se.Lt{i, b, p, n, a}, x), Se.was(h, t, Se.Lt{i2, b, p, n2, a2}, y), k => q => q2 => bp_one(t, rows, k, b, p, i, n, a, i2, n2, a2, q, q2))

# what the name of a letter is made of
type Parts<-l: Se.Lts, -i: U32, -b: U32, -p: U32, -k: Mg.Name> is Data:
  Parts.nil{ei: {i == 0 : U32}, ek: {k == Nil{} : Mg.Name}}
  Parts.con{c: Word(8n), r: Mg.Name, ek: {k == Con{c, r} : Mg.Name}, eb: {b == Sd.Byte.to_u32(c) : U32}, pr: At<l, p, r>}

def Lt.k(e: Se.Lt) -> Mg.Name:
  match e:
    case Se.Lt{_, _, _, _, k}:
      k

def PartsOf(-l: Se.Lts, e: Se.Lt) -> Data:
  match e:
    case Se.Lt{i, b, p, _, k}:
      Parts<l, i, b, p, k>

def parts_cut(-l: Se.Lts, -rows: Lf.Leaf<R.Letter>, -e: Se.Lt, c: Se.Cut<e, l, rows>) -> PartsOf(l, e):
  match c:
    case Se.Cut{t, Se.LtOk.zero{ee, et, at, r}, lt, up}:
      %Equal.sym(Se.Lt, e, Se.Lt{0, 0, 0, 0, Nil{}}, ee) : PartsOf(l, _)
      Parts.nil{{==}, {==}}
    case Se.Cut{t, Se.LtOk.next{i, p, n, +bt, +kp, ee, ei, ti, at, nb, pb, pp, pn, ip, nx, hu, r}, lt, up}:
      %Equal.sym(Se.Lt, e, Se.Lt{i, Sd.Byte.to_u32(bt), p, n, Con{bt, kp}}, ee) : PartsOf(l, _)
      Parts.con{bt, kp, {==}, {==}, At{pb, pp, pn, Se.in_sub(t, l, Se.Lt{p, pb, pp, pn, kp}, up, ip)}}

def parts(+l: Se.Lts, -rows: Lf.Leaf<R.Letter>, ok: Se.LtsOk(l, rows), -i: U32, -b: U32, -p: U32, -n: U32, -k: Mg.Name, x: Se.In<l, Se.Lt{i, b, p, n, k}>) -> Parts<l, i, b, p, k>:
  parts_cut(l, rows, Se.Lt{i, b, p, n, k}, Se.cut(l, rows, Se.Lt{i, b, p, n, k}, ok, x))

def Name.null(k: Mg.Name) -> Bool:
  match k:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def Name.head(k: Mg.Name) -> Word(8n):
  match k:
    case Nil{}:
      Word.zero(8n)
    case Con{c, _}:
      c

def Name.tail(k: Mg.Name) -> Mg.Name:
  match k:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def con_no(-G: Type, -c: Word(8n), -r: Mg.Name, -k: Mg.Name, e: {k == Con{c, r} : Mg.Name}, e2: {k == Nil{} : Mg.Name}) -> G:
  K.ff(G, Equal.cong(Mg.Name, Bool, x => Name.null(x), Con{c, r}, Nil{}, Equal.trans(Mg.Name, Con{c, r}, k, Nil{}, Equal.sym(Mg.Name, k, Con{c, r}, e), e2)))

def at_tail(-l: Se.Lts, -p: U32, -c: Word(8n), -r: Mg.Name, -c2: Word(8n), -r2: Mg.Name, e: {Con{c, r} == Con{c2, r2} : Mg.Name}, a: At<l, p, r2>) -> At<l, p, r>:
  %Equal.sym(Mg.Name, r, r2, Equal.cong(Mg.Name, Mg.Name, x => Name.tail(x), Con{c, r}, Con{c2, r2}, e)) : At<l, p, _>
  a

def byte_tail(-b: U32, -c: Word(8n), -r: Mg.Name, -c2: Word(8n), -r2: Mg.Name, e: {Con{c, r} == Con{c2, r2} : Mg.Name}, eb: {b == Sd.Byte.to_u32(c2) : U32}) -> {b == Sd.Byte.to_u32(c) : U32}:
  %Equal.sym(Word(8n), c, c2, Equal.cong(Mg.Name, Word(8n), x => Name.head(x), Con{c, r}, Con{c2, r2}, e)) : {b == Sd.Byte.to_u32(_) : U32}
  eb

# a name has one letter
def name_con(+l: Se.Lts, -rows: Lf.Leaf<R.Letter>, ok: Se.LtsOk(l, rows), +c: Word(8n), -i: U32, -b: U32, +p: U32, -n: U32, -k: Mg.Name, -i2: U32, -b2: U32, -p2: U32, -n2: U32, -k2: Mg.Name,
  x: Se.In<l, Se.Lt{i, b, p, n, k}>, y: Se.In<l, Se.Lt{i2, b2, p2, n2, k2}>, eb: {b == Sd.Byte.to_u32(c) : U32}, eb2: {b2 == Sd.Byte.to_u32(c) : U32}, ep: {p == p2 : U32}) -> {i == i2 : U32}:
  bp_one(l, rows, ok, Sd.Byte.to_u32(c), p, i, n, k, i2, n2, k2,
    (%eb : Se.In<l, Se.Lt{i, _, p, n, k}>; x),
    (%eb2 : Se.In<l, Se.Lt{i2, _, p, n2, k2}>; %Equal.sym(U32, p, p2, ep) : Se.In<l, Se.Lt{i2, b2, _, n2, k2}>; y))

def one_nil(-l: Se.Lts, -i: U32, -b: U32, -p: U32, -i2: U32, -b2: U32, -p2: U32, x: Parts<l, i, b, p, Nil{}>, y: Parts<l, i2, b2, p2, Nil{}>) -> {i == i2 : U32}:
  match x y:
    case Parts.nil{ei, ek} Parts.nil{ei2, ek2}:
      Equal.trans(U32, i, 0, i2, ei, Equal.sym(U32, i2, 0, ei2))
    case Parts.con{c, r, ek, eb, pr} _:
      con_no({i == i2 : U32}, c, r, Nil{}, ek, {==})
    case Parts.nil{ei, ek} Parts.con{c, r, ek2, eb, pr}:
      con_no({i == i2 : U32}, c, r, Nil{}, ek2, {==})

def one_con(+l: Se.Lts, -rows: Lf.Leaf<R.Letter>, ok: Se.LtsOk(l, rows), +c: Word(8n), -r: Mg.Name, -i: U32, -b: U32, +p: U32, -n: U32, -i2: U32, -b2: U32, -p2: U32, -n2: U32,
  x: Parts<l, i, b, p, Con{c, r}>, y: Parts<l, i2, b2, p2, Con{c, r}>, ix: Se.In<l, Se.Lt{i, b, p, n, Con{c, r}}>, iy: Se.In<l, Se.Lt{i2, b2, p2, n2, Con{c, r}}>, f: At<l, p, r> -> At<l, p2, r> -> {p == p2 : U32}) -> {i == i2 : U32}:
  match x y:
    case Parts.nil{ei, ek} _:
      con_no({i == i2 : U32}, c, r, Con{c, r}, {==}, ek)
    case Parts.con{c3, r3, ek, eb, pr} Parts.nil{ei2, ek2}:
      con_no({i == i2 : U32}, c, r, Con{c, r}, {==}, ek2)
    case Parts.con{c3, r3, +ek, eb, pr} Parts.con{c4, r4, +ek2, eb2, pr2}:
      name_con(l, rows, ok, c, i, b, p, n, Con{c, r}, i2, b2, p2, n2, Con{c, r}, ix, iy,
        byte_tail(b, c, r, c3, r3, ek, eb), byte_tail(b2, c, r, c4, r4, ek2, eb2),
        f(at_tail(l, p, c, r, c3, r3, ek, pr), at_tail(l, p2, c, r, c4, r4, ek2, pr2)))

def name_one(k: Mg.Name, +l: Se.Lts, -rows: Lf.Leaf<R.Letter>, +ok: Se.LtsOk(l, rows), -i: U32, -i2: U32, x: At<l, i, k>, y: At<l, i2, k>) -> {i == i2 : U32}:
  match k x y:
    case Nil{} At{b, p, n, in} At{b2, p2, n2, in2}:
      one_nil(l, i, b, p, i2, b2, p2, parts(l, rows, ok, i, b, p, n, Nil{}, in), parts(l, rows, ok, i2, b2, p2, n2, Nil{}, in2))
    case Con{+c, +r} At{b, +p, n, +in} At{b2, p2, n2, +in2}:
      one_con(l, rows, ok, c, r, i, b, p, n, i2, b2, p2, n2, parts(l, rows, ok, i, b, p, n, Con{c, r}, in), parts(l, rows, ok, i2, b2, p2, n2, Con{c, r}, in2), in, in2,
        a => a2 => name_one(r, l, rows, ok, p, p2, a, a2))

# A place of the tables
# ---------------------

def blank_go(-dense: Lf.Leaf<U32>, -c: Nat, r: Nat, -p: Nat, b: Blank(Nat.add(r, 1n+p), dense, c)) -> {Bool.or(Nat.is_lt(p, c), U32.is_zero(P.At(U32, dense, U.U(p)))) == True{} : Bool}:
  match r:
    case 0n:
      Ar.Both{x, _} = b
      x
    case 1n+q:
      Ar.Both{_, y} = b
      blank_go(dense, c, q, p, y)

def blank_at(-dense: Lf.Leaf<U32>, -c: Nat, +n: Nat, +p: Nat, h: {Nat.is_lt(p, n) == True{} : Bool}, b: Blank(n, dense, c)) -> {Bool.or(Nat.is_lt(p, c), U32.is_zero(P.At(U32, dense, U.U(p)))) == True{} : Bool}:
  blank_go(dense, c, Nat.sub(n, 1n+p), p,
    (%(Equal.sym(Nat, Nat.add(Nat.sub(n, 1n+p), 1n+p), n, Equal.trans(Nat, Nat.add(Nat.sub(n, 1n+p), 1n+p), Nat.add(1n+p, Nat.sub(n, 1n+p)), n, K.add.comm(Nat.sub(n, 1n+p), 1n+p), K.le.sub(1n+p, n, K.lt.le(p, n, h))))) : Blank(_, dense, c);
     b))

def not_lt_same(a: Nat) -> {Nat.is_lt(a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      not_lt_same(p)

# the first place that no letter has yet has no number
def blank_new(+dense: Lf.Leaf<U32>, +c: Nat, +n: Nat, h: {Nat.is_lt(c, n) == True{} : Bool}, b: Blank(n, dense, c)) -> {P.At(U32, dense, U.U(c)) == 0 : U32}:
  U.zero.eq(P.At(U32, dense, U.U(c)),
    (%not_lt_same(c) : {Bool.or(_, U32.is_zero(P.At(U32, dense, U.U(c)))) == True{} : Bool};
     blank_at(dense, c, n, c, h, b)))

def or_up(a: Bool, b: Bool, -z: Bool, h: {Bool.or(a, z) == True{} : Bool}, g: {Bool.or(Bool.not(a), b) == True{} : Bool}) -> {Bool.or(b, z) == True{} : Bool}:
  match a b:
    case _ True{}:
      {==}
    case False{} False{}:
      h
    case True{} False{}:
      K.ff({Bool.or(False{}, z) == True{} : Bool}, g)

def lt_or(p: Nat, c: Nat) -> {Bool.or(Bool.not(Nat.is_lt(p, c)), Nat.is_lt(p, 1n+c)) == True{} : Bool}:
  match p c:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+c:
      lt_or(p, c)

def blank_more(n: Nat, -dense: Lf.Leaf<U32>, +c: Nat, b: Blank(n, dense, c)) -> Blank(n, dense, 1n+c):
  match n:
    case 0n:
      b
    case 1n++p:
      Ar.Both{x, y} = b
      Ar.Both{or_up(Nat.is_lt(p, c), Nat.is_lt(p, 1n+c), U32.is_zero(P.At(U32, dense, U.U(p))), x, lt_or(p, c)), blank_more(p, dense, c, y)}

# A letter more
# -------------

def inc_u(-n: Nat) -> {U32.inc(U.U(n)) == U.U(1n+n) : U32}:
  {==}

def pow_fit(+d: Nat, hd: {Nat.is_le(d, 24n) == True{} : Bool}) -> {N.fits(32n, P.Pow(d)) == True{} : Bool}:
  Kp.pow_fits(d, hd)

def rows_put(-e: Se.Lt, -t: Se.Lts, -rows: Lf.Leaf<R.Letter>, -rows2: Lf.Leaf<R.Letter>, k: Se.LtOk<e, t, rows, Se.LtsOk(t, rows)>, ot: {P.At(R.Letter, rows2, U.U(Se.Len(t))) == P.At(R.Letter, rows, U.U(Se.Len(t))) : R.Letter}, f: Se.LtsOk(t, rows) -> Se.LtsOk(t, rows2)) ->
  Se.LtOk<e, t, rows2, Se.LtsOk(t, rows2)>:
  match k:
    case Se.LtOk.zero{ee, +et, at, r}:
      Se.LtOk.zero{ee, et, Equal.trans(R.Letter, P.At(R.Letter, rows2, 0), P.At(R.Letter, rows, 0), R.Letter{0, 0, 0}, (%et : {P.At(R.Letter, rows2, U.U(Se.Len(_))) == P.At(R.Letter, rows, U.U(Se.Len(_))) : R.Letter}; ot), at), f(r)}
    case Se.LtOk.next{+i, +p, +n, +bt, kp, ee, +ei, ti, at, nb, pb, pp, pn, ip, nx, hu, r}:
      Se.LtOk.next{i, p, n, bt, kp, ee, ei, ti,
        Equal.trans(R.Letter, P.At(R.Letter, rows2, i), P.At(R.Letter, rows, i), R.Letter{Sd.Byte.to_u32(bt), p, n},
          (%Equal.sym(U32, i, U.U(Se.Len(t)), ei) : {P.At(R.Letter, rows2, _) == P.At(R.Letter, rows, _) : R.Letter}; ot), at), nb, pb, pp, pn, ip, nx, hu, f(r)}

def rows_at(-e: Se.Lt, +t: Se.Lts, +rows: Lf.Leaf<R.Letter>, -v: R.Letter, +d: Nat, +fr: P.Full(R.Letter, d, rows), +fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +c: Nat, +hc: {Nat.is_lt(c, P.Pow(d)) == True{} : Bool},
  +h: {Nat.is_le(1n+Se.Len(t), c) == True{} : Bool}, k: Se.LtOk<e, t, rows, Se.LtsOk(t, rows)>, f: @g: {Nat.is_le(Se.Len(t), c) == True{} : Bool} -> Se.LtsOk(t, rows) -> Se.LtsOk(t, P.With(R.Letter, rows, U.U(c), v))) ->
  Se.LtOk<e, t, P.With(R.Letter, rows, U.U(c), v), Se.LtsOk(t, P.With(R.Letter, rows, U.U(c), v))>:
  +lt = K.le.lt(Se.Len(t), c, h)
  +ot = P.with_other(R.Letter, d, rows, c, Se.Len(t), v, fr, fp, hc, K.lt.le.lt(Se.Len(t), c, P.Pow(d), lt, K.lt.weak(c, P.Pow(d), hc)), Kp.ne_sym(Se.Len(t), c, K.lt.ne(Se.Len(t), c, lt)))
  rows_put(e, t, rows, P.With(R.Letter, rows, U.U(c), v), k, ot, f(K.lt.weak(Se.Len(t), c, lt)))

# a write at the place c leaves the letters of t, whose places are lower
def rows_keep(t: Se.Lts, +rows: Lf.Leaf<R.Letter>, -v: R.Letter, +d: Nat, +fr: P.Full(R.Letter, d, rows), +fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +c: Nat, +hc: {Nat.is_lt(c, P.Pow(d)) == True{} : Bool},
  h: {Nat.is_le(Se.Len(t), c) == True{} : Bool}, ok: Se.LtsOk(t, rows)) -> Se.LtsOk(t, P.With(R.Letter, rows, U.U(c), v)):
  match t:
    case Nil{}:
      ok
    case Con{e, +t}:
      rows_at(e, t, rows, v, d, fr, fp, c, hc, h, ok, g => k => rows_keep(t, rows, v, d, fr, fp, c, hc, g, k))

def reach_up(-h: Se.Lt, -l: Se.Lts, -i: U32, -b: U32, -p: U32, r: Se.Reach<l, i, b, p>) -> Se.Reach<Con{h, l}, i, b, p>:
  match r:
    case Se.Reach.here{n, k, in}:
      Se.Reach.here{n, k, Se.in_more(h, l, Se.Lt{i, b, p, n, k}, in)}
    case Se.Reach.more{b2, p2, n, k, in, r}:
      Se.Reach.more{b2, p2, n, k, Se.in_more(h, l, Se.Lt{i, b2, p2, n, k}, in), reach_up(h, l, n, b, p, r)}

# the new letter is the first one of its chain, and its next one is the first of before
def link_if(z: Bool, -l: Se.Lts, +heads: Lf.Leaf<U32>, +d: Nat, fh: P.Full(U32, d, heads), fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +g: Nat, hg: {Nat.is_lt(g, P.Pow(d)) == True{} : Bool}, +c: U32, -b0: U32, -p0: U32, -k0: Mg.Name,
  -b: U32, -p: U32, +j: Nat, hj: {Nat.is_lt(j, P.Pow(d)) == True{} : Bool}, +e: {Nat.is_eq(g, j) == z : Bool}, r: Se.Reach<l, P.At(U32, heads, U.U(j)), b, p>) ->
  Se.Reach<Con{Se.Lt{c, b0, p0, P.At(U32, heads, U.U(g)), k0}, l}, P.At(U32, P.With(U32, heads, U.U(g), c), U.U(j)), b, p>:
  match z:
    case True{}:
      %K.eq.nat(g, j, e) : Se.Reach<Con{Se.Lt{c, b0, p0, P.At(U32, heads, U.U(g)), k0}, l}, P.At(U32, P.With(U32, heads, U.U(g), c), U.U(_)), b, p>
      %Equal.sym(U32, P.At(U32, P.With(U32, heads, U.U(g), c), U.U(g)), c, P.with_same(U32, heads, U.U(g), c)) : Se.Reach<Con{Se.Lt{c, b0, p0, P.At(U32, heads, U.U(g)), k0}, l}, _, b, p>
      Se.Reach.more{b0, p0, P.At(U32, heads, U.U(g)), k0, Se.In.here{l, {==}},
        reach_up(Se.Lt{c, b0, p0, P.At(U32, heads, U.U(g)), k0}, l, P.At(U32, heads, U.U(g)), b, p, (%Equal.sym(Nat, g, j, K.eq.nat(g, j, e)) : Se.Reach<l, P.At(U32, heads, U.U(_)), b, p>; r))}
    case False{}:
      %Equal.sym(U32, P.At(U32, P.With(U32, heads, U.U(g), c), U.U(j)), P.At(U32, heads, U.U(j)), P.with_other(U32, d, heads, g, j, c, fh, fp, hg, hj, e)) : Se.Reach<Con{Se.Lt{c, b0, p0, P.At(U32, heads, U.U(g)), k0}, l}, _, b, p>
      reach_up(Se.Lt{c, b0, p0, P.At(U32, heads, U.U(g)), k0}, l, P.At(U32, heads, U.U(j)), b, p, r)

def bucket_low(+d: Nat, +b: U32, +p: U32) -> {Nat.is_lt(Bucket(d, b, p), P.Pow(d)) == True{} : Bool}:
  Tp.place_low(d, R.Letter.hash(b, p))

def link_up(-l: Se.Lts, +heads: Lf.Leaf<U32>, +d: Nat, fh: P.Full(U32, d, heads), fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +g: Nat, hg: {Nat.is_lt(g, P.Pow(d)) == True{} : Bool}, +c: U32, -b0: U32, -p0: U32, -k0: Mg.Name,
  +b: U32, +p: U32, r: Link<b, p, l, heads, d>) -> Link<b, p, Con{Se.Lt{c, b0, p0, P.At(U32, heads, U.U(g)), k0}, l}, P.With(U32, heads, U.U(g), c), d>:
  match r:
    case Link.zero{e}:
      Link.zero{e}
    case Link.some{r}:
      Link.some{link_if(Nat.is_eq(g, Bucket(d, b, p)), l, heads, d, fh, fp, g, hg, c, b0, p0, k0, b, p, Bucket(d, b, p), bucket_low(d, b, p), {==}, r)}

def linked_up(t: Se.Lts, -l: Se.Lts, +heads: Lf.Leaf<U32>, +d: Nat, +fh: P.Full(U32, d, heads), +fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +g: Nat, +hg: {Nat.is_lt(g, P.Pow(d)) == True{} : Bool}, +c: U32, -b0: U32, -p0: U32, -k0: Mg.Name,
  r: Linked(t, l, heads, d)) -> Linked(t, Con{Se.Lt{c, b0, p0, P.At(U32, heads, U.U(g)), k0}, l}, P.With(U32, heads, U.U(g), c), d):
  match t:
    case Nil{}:
      r
    case Con{Se.Lt{_, +b, +p, _, _}, t}:
      Ar.Both{x, y} = r
      Ar.Both{link_up(l, heads, d, fh, fp, g, hg, c, b0, p0, k0, b, p, x), linked_up(t, l, heads, d, fh, fp, g, hg, c, b0, p0, k0, y)}

def firsts_up(-h: Se.Lt, -l: Se.Lts, -a: Lf.Leaf<U32>, p: Ar.All<U32, x => Se.Nx<l, x>, a>) -> Ar.All<U32, x => Se.Nx<Con{h, l}, x>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, Se.nx_more(h, l, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, firsts_up(h, l, xs, l1), firsts_up(h, l, ys, l2), e}

def cov_up(M: Mg.Names, -h: Se.Lt, -l: Se.Lts, -dense: Lf.Leaf<U32>, c: Covered(M, l, dense)) -> Covered(M, Con{h, l}, dense):
  match M:
    case Nil{}:
      c
    case Con{+k, rest}:
      Ar.Both{Cov{i, b, p, n, in, nz}, y} = c
      Ar.Both{Cov{i, b, p, n, Se.in_more(h, l, Se.Lt{i, b, p, n, k}, in), nz}, cov_up(rest, h, l, dense, y)}
