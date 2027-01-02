import Base
import ../../../Shared/shared.bend as Sd
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./top_data.bend as Da
import ./top_over.bend as Ov
import ./known_terms.bend as Kt
import ./read_keep.bend as Rk
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./read_letter.bend as Rl
import ./read_number.bend as Rm
import ./store_is.bend as Si
import ../../../Shared/proofs/split.bend as By
import ./read_begin.bend as Re
import ../../../Shared/proofs/bools.bend as Bo

# Names for a list of bytes, in their order
# =========================================

# The empty tables
# ----------------

def fill_at(-T: Data, +d: Nat, +x: T, +i: U32) -> {P.At(T, Ar.Fill(T, d, x), i) == x : T}:
  P.at_all(T, y => {y == x : T}, Ar.Fill(T, d, x), i, Ar.new_all(T, y => {y == x : T}, d, x, {==}))
def blank(n: Nat, +d: Nat, +c: Nat) -> Rn.Blank(n, Ar.Fill(U32, d, 0), c):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      Ar.Both{
        Bo.or.r(Nat.is_lt(p, c), U32.is_zero(P.At(U32, Ar.Fill(U32, d, 0), U.U(p))), (%Equal.sym(U32, P.At(U32, Ar.Fill(U32, d, 0), U.U(p)), 0, fill_at(U32, d, 0, U.U(p))) : K.Yes(U32.is_zero(_)); {==})),
        blank(p, d, c)}

def le_one(n: Nat, h: K.Yes(Nat.is_lt(0n, n))) -> K.Yes(Nat.is_le(1n, n)):
  match n:
    case 0n:
      K.ff(K.Yes(Nat.is_le(1n, 0n)), h)
    case 1n+p:
      By.nat(p, n2 => K.Yes(Nat.is_le(0n, n2)), {==}, _ => {==})

def Zero() -> Se.Lts:
  [Se.Lt{0, 0, 0, 0, Nil{}}]

def New(letters: Nat, names: Nat) -> Da.NM:
  match letters:
    case +letters:
      Da.NM{
        Ar.Fill(R.Letter, letters, R.Letter{0, 0, 0}), Ar.Fill(U32, letters, 0), U32.sub(U.U(P.Pow(letters)), 1), 1, U.U(P.Pow(letters)),
        Ar.Fill(U32, letters, 0), 1, U.U(P.Pow(names))}

# the letter 0 is the empty name
def nil_at(l: Se.Lts, -rows: Ar.Tree<R.Letter>, ok: Se.LtsOk(l, rows), h: K.No(Nat.is_eq(Se.Len(l), 0n))) -> Rn.At<l, 0, Nil{}>:
  match l:
    case Nil{}:
      K.ft(Rn.At<l, 0, l>, h)
    case Con{h0, t}:
      match ok:
        case Se.LtOk.zero{ee, _, _, _}:
          %Equal.sym(Se.Lt, h0, Se.Lt{0, 0, 0, 0, Nil{}}, ee) : Rn.At<Con{_, t}, 0, Nil{}>
          Rn.At{0, 0, 0, Se.In.here{t, {==}}}
        case Se.LtOk.next{_, _, _, _, _, _, _, ti, _, _, _, _, _, _, _, _, r2}:
          {\{Rn.At: b => p => n => in => Rn.At{b, p, n, Se.in_more(h0, t, Se.Lt{0, b, p, n, Nil{}}, in)}; \{}} : @a2: Rn.At<t, 0, Nil{}> -> Rn.At<Con{h0, t}, 0, Nil{}>}(nil_at(t, rows, r2, ti))

type Of<-M: Mg.Names, -e: Nat, -k: Mg.Name, -r: R.Named> is Data:
  Of.no{n: Da.NM, x: U32, eq: {r == R.Named{Da.na(n), x} : R.Named}, z: {Ov.NM.room(n) == 0 : U32}}
  Of.on{n: Da.NM, l: Se.Lts, x: U32, eq: {r == R.Named{Da.na(n), x} : R.Named}, tb: Rn.Tb<n, l, M, e>, at: Rn.At<l, x, k>}

def of_full(-M: Mg.Names, -e: Nat, -k: Mg.Name, -r: R.Named, h: Ov.Full<r>) -> Of<M, e, k, r>:
  match h:
    case Ov.Full{+n, x, eq, d}:
      Of.no{n, x, eq, Q.eq.of(Ov.NM.room(n), 0, d)}

def room_no(-n: Da.NM, z: {Ov.NM.room(n) == 0 : U32}) -> K.Yes(U32.is_zero(Ov.NM.room(n))):
  %Equal.sym(U32, Ov.NM.room(n), 0, z) : K.Yes(U32.is_zero(_))
  {==}

def next(-M: Mg.Names, +M1: Mg.Names, em: {M1 == M : Mg.Names}, +e: Nat, +k: Mg.Name, +b: U32, +eb: {Sd.Byte.to_u32(Sd.Byte.from_u32(b)) == b : U32}, +nb: K.No(U32.is_zero(b)), -r: R.Named, h: Of<M1, e, k, r>) ->
  Of<M1, e, Con{Sd.Byte.from_u32(b), k}, Kn.Name.next(b, r)>:
  match h:
    case Of.no{+n, +x, eq, z}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Of<M1, e, Con{Sd.Byte.from_u32(b), k}, Kn.Name.next(b, _)>
      of_full(M1, e, Con{Sd.Byte.from_u32(b), k}, R.Name.byte(Da.na(n), b, x), Ov.full_of(R.Name.byte(Da.na(n), b, x), Ov.named_of(R.Name.byte(Da.na(n), b, x)), Ov.byte(n, b, x, room_no(n, z))))
    case Of.on{+n, +l, +x, eq, +tb, at}:
      +t1 = Sd.Byte.from_u32(b)
      -t2 = R.Name.byte(Da.na(n), Sd.Byte.to_u32(t1), x)
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Of<M1, e, Con{t1, k}, Kn.Name.next(b, _)>
      %eb : Of<M1, e, Con{t1, k}, R.Name.byte(Da.na(n), _, x)>
      {\{Rl.Byte.no: n2 => eq2 => z2 => Of.no{n2, 0, eq2, z2}; \{Rl.Byte.on: n2 => l2 => x2 => eq2 => _ => tb2 => at2 => Of.on{n2, l2, x2, eq2, tb2, at2}; \{}}} : @h2: Rl.Byte<l, M1, e, Con{t1, k}, t2> -> Of<M1, e, Con{t1, k}, t2>}(Rl.byte_tables(n, l, M1, e, tb, t1, x, k, (%Equal.sym(U32, Sd.Byte.to_u32(t1), b, eb) : K.No(U32.is_zero(_)); nb), at, tb))

# each number is a byte, and it is not 0
def Bytes(bs: List<&2, U32>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Bool.and(U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(b)), b), Bool.and(Bool.not(U32.is_zero(b)), Bytes(rest)))
def of(bs: List<&2, U32>, +n: Da.NM, +l: Se.Lts, +M: Mg.Names, +e: Nat, +tb: Rn.Tb<n, l, M, e>, +h: K.Yes(Bytes(bs))) -> Of<M, e, Kt.Nm(bs), Kn.Name.of(bs, Da.na(n))>:
  match bs:
    case Nil{}:
      Of.on{n, l, 0, {==}, tb, {\{Rn.Tb: rows => _ => _ => _ => v => el => _ => _ => _ => _ => _ => _ => ok => _ => _ => _ => _ => _ => _ => l1 => _ => _ => (%el : Rn.At<_, 0, Nil{}>; nil_at(v, rows, ok, l1)); \{}} : @t2: Rn.Tb<n, l, M, e> -> Rn.At<l, 0, Nil{}>}(tb)}
    case Con{+b, +rest}:
      -t4 = Bool.and(Bool.not(U32.is_zero(b)), Bytes(rest))
      +t3 = Sd.Byte.to_u32(Sd.Byte.from_u32(b))
      +t1 = K.and.r(U32.is_eq(t3, b), t4, h)
      next(M, M, {==}, e, Kt.Nm(rest), b,
        Q.eq.of(t3, b, K.and.l(U32.is_eq(t3, b), t4, h)),
        K.not.t(U32.is_zero(b), K.and.l(Bool.not(U32.is_zero(b)), Bytes(rest), t1)),
        Kn.Name.of(rest, Da.na(n)),
        of(rest, n, l, M, e, tb, K.and.r(Bool.not(U32.is_zero(b)), Bytes(rest), t1)))

# A name that has no number yet gets the next one
# -----------------------------------------------
type Added<-M: Mg.Names, -e: Nat, -r: R.Names> is Data:
  Added.no{n: Da.NM, eq: {r == Da.na(n) : R.Names}, z: {Ov.NM.room(n) == 0 : U32}}
  Added.on{n: Da.NM, l: Se.Lts, eq: {r == Da.na(n) : R.Names}, tb: Rn.Tb<n, l, M, e>}

def dense(+M: Mg.Names, +e: Nat, +k: Mg.Name, no: K.No(Th.Names.has(M, k)), -r: R.Named, h: Of<M, e, k, r>) -> Added<Rk.Named(M, k), e, Kn.Named.dense(r)>:
  match h:
    case Of.no{+n, +x, eq, z}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Added<Rk.Named(M, k), e, Kn.Named.dense(_)>
      {\{Ov.Full: +n2 => x2 => eq2 => d => (%Equal.sym(R.Named, R.Name.dense(Da.na(n), x), R.Named{Da.na(n2), x2}, eq2) : Added<Rk.Named(M, k), e, Kn.Named.names(_)>; Added.no{n2, {==}, Q.eq.of(Ov.NM.room(n2), 0, d)}); \{}} : @h2: Ov.Full<R.Name.dense(Da.na(n), x)> -> Added<Rk.Named(M, k), e, Kn.Named.names(R.Name.dense(Da.na(n), x))>}(Ov.full_of(R.Name.dense(Da.na(n), x), Ov.named_of(R.Name.dense(Da.na(n), x)), Ov.dense(n, x, room_no(n, z))))
    case Of.on{+n, +l, +x, eq, +tb, at}:
      -t2 = Rk.Named(M, k)
      -t1 = R.Name.dense(Da.na(n), x)
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Added<t2, e, Kn.Named.dense(_)>
      {\{Rm.Dense.no: +n3 => eq3 => z2 => (%Equal.sym(R.Named, t1, R.Named{Da.na(n3), 0}, eq3) : Added<t2, e, Kn.Named.names(_)>; Added.no{n3, {==}, z2}); \{Rm.Dense.old: _ => +x3 => _ => _ => h3 => g => K.ff(Added<t2, e, Kn.Named.names(t1)>, (%no : {_ == True{} : Bool}; (%g : K.Yes(Th.Names.has(M, _)); Si.has_go(M, U32.to_nat(x3), K.and.r(Bool.not(U32.is_zero(x3)), Nat.is_lt(U32.to_nat(x3), List.length(&2, Mg.Name, M)), h3))))); \{Rm.Dense.new: +n3 => x3 => eq3 => tb2 => _ => _ => _ => _ => (%Equal.sym(R.Named, t1, R.Named{Da.na(n3), x3}, eq3) : Added<t2, e, Kn.Named.names(_)>; Added.on{n3, l, {==}, tb2}); \{}}}} : @h4: Rm.Dense<l, M, e, k, t1> -> Added<t2, e, Kn.Named.names(t1)>}(Rm.number_tables(n, l, M, e, tb, x, k, at, tb))

def full_name(bs: List<&2, U32>, +n: Da.NM, +z: {Ov.NM.room(n) == 0 : U32}) -> Ov.Full<Kn.Name.of(bs, Da.na(n))>:
  match bs:
    case Nil{}:
      Ov.Full{n, 0, {==}, room_no(n, z)}
    case Con{+b, +rest}:
      -t1 = Kn.Name.of(rest, Da.na(n))
      {\{Ov.Full: +n2 => +x => eq => d => (%Equal.sym(R.Named, t1, R.Named{Da.na(n2), x}, eq) : Ov.Full<Kn.Name.next(b, _)>; Ov.full_of(R.Name.byte(Da.na(n2), b, x), Ov.named_of(R.Name.byte(Da.na(n2), b, x)), Ov.byte(n2, b, x, d))); \{}} : @h2: Ov.Full<t1> -> Ov.Full<Kn.Name.next(b, t1)>}(full_name(rest, n, z))

def one(+M: Mg.Names, +e: Nat, +bs: List<&2, U32>, hb: K.Yes(Bytes(bs)), no: K.No(Th.Names.has(M, Kt.Nm(bs))), -r: R.Names, h: Added<M, e, r>) -> Added<Rk.Named(M, Kt.Nm(bs)), e, Kn.Named.dense(Kn.Name.of(bs, r))>:
  match h:
    case Added.no{+n, eq, z}:
      %Equal.sym(R.Names, r, Da.na(n), eq) : Added<Rk.Named(M, Kt.Nm(bs)), e, Kn.Named.dense(Kn.Name.of(bs, _))>
      dense(M, e, Kt.Nm(bs), no, Kn.Name.of(bs, Da.na(n)), of_full(M, e, Kt.Nm(bs), Kn.Name.of(bs, Da.na(n)), full_name(bs, n, z)))
    case Added.on{+n, +l, eq, tb}:
      %Equal.sym(R.Names, r, Da.na(n), eq) : Added<Rk.Named(M, Kt.Nm(bs)), e, Kn.Named.dense(Kn.Name.of(bs, _))>
      dense(M, e, Kt.Nm(bs), no, Kn.Name.of(bs, Da.na(n)), of(bs, n, l, M, e, tb, hb))

# All names
# ---------

def Grow(ks: List<&2, List<&2, U32>>, +M: Mg.Names) -> Mg.Names:
  match ks:
    case Nil{}:
      M
    case Con{k, rest}:
      Grow(rest, Rk.Named(M, Kt.Nm(k)))

# the names are bytes, and each is new
def New.all(ks: List<&2, List<&2, U32>>, +M: Mg.Names) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      Bool.and(Bytes(k), Bool.and(Bool.not(Th.Names.has(M, Kt.Nm(k))), New.all(rest, Rk.Named(M, Kt.Nm(k)))))

def add(ks: List<&2, List<&2, U32>>, +M: Mg.Names, +e: Nat, -r: R.Names, +h: K.Yes(New.all(ks, M)), a: Added<M, e, r>) -> Added<Grow(ks, M), e, Kn.Names.add(ks, r)>:
  match ks:
    case Nil{}:
      a
    case Con{+k, +rest}:
      +t2 = Th.Names.has(M, Kt.Nm(k))
      -t1 = New.all(rest, Rk.Named(M, Kt.Nm(k)))
      +h2 = K.and.r(Bytes(k), Bool.and(Bool.not(t2), t1), h)
      add(rest, Rk.Named(M, Kt.Nm(k)), e, Kn.Named.dense(Kn.Name.of(k, r)), K.and.r(Bool.not(t2), t1, h2),
        one(M, e, k, K.and.l(Bytes(k), Bool.and(Bool.not(t2), t1), h),
          K.not.t(t2, K.and.l(Bool.not(t2), t1, h2)), r, a))
