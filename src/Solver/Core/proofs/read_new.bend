import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk
import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D
import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov
import ./known_terms.bend as Kt
import ./read_rel.bend as Rr
import ./top_shut.bend as Sh
import ./read_keep.bend as Rk
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./read_letter.bend as Rl
import ./read_number.bend as Rm
import ./read_named.bend as Rd
import ./store_labels.bend as Lb
import ./store_is.bend as Si
import ./read_stack.bend as Ss
import ./subst_terms.bend as Tms
import ./store_two.bend as Tw
import ./store_loose.bend as Lo
import ./store_bits.bend as B
import ./read_token.bend as Rt
import ../../../Compiler/Prims/proofs/kit.bend as Pr
import ../../../Shared/proofs/split.bend as By

# Names for a list of bytes, in their order
# =========================================

# The empty tables
# ----------------

def array_new(-T: Data, d: Nat, +x: T) -> {Array.new(T, d, x) == Ar.arr(T, Ar.Fill(T, d, x)) : Array<T>}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      %array_new(T, p, x) : {ANode{Array.new(T, p, x), Array.new(T, p, x)} == ANode{_, _} : Array<T>}
      {==}

def fill_full(-T: Data, d: Nat, +x: T) -> P.Full(T, d, Ar.Fill(T, d, x)):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      Ar.Both{fill_full(T, p, x), fill_full(T, p, x)}

def fill_at(-T: Data, +d: Nat, +x: T, +i: U32) -> {P.At(T, Ar.Fill(T, d, x), i) == x : T}:
  P.at_all(T, y => {y == x : T}, Ar.Fill(T, d, x), i, Ar.new_all(T, y => {y == x : T}, d, x, {==}))

def shln_u(d: Nat) -> {U32.shln(1, d) == U.U(P.Pow(d)) : U32}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(U32, U32.shln(1, p), U.U(P.Pow(p)), shln_u(p)) : {U32.shl(_) == U.U(Nat.double(P.Pow(p))) : U32}
      P.shl_u(P.Pow(p))

def or_right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def blank(n: Nat, +d: Nat, +c: Nat) -> Rn.Blank(n, Ar.Fill(U32, d, 0), c):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      Ar.Both{
        or_right(Nat.is_lt(p, c), U32.is_zero(P.At(U32, Ar.Fill(U32, d, 0), U.U(p))),
          (%Equal.sym(U32, P.At(U32, Ar.Fill(U32, d, 0), U.U(p)), 0, fill_at(U32, d, 0, U.U(p))) : {U32.is_zero(_) == True{} : Bool}; {==})),
        blank(p, d, c)}

def le_one(n: Nat, h: {Nat.is_lt(0n, n) == True{} : Bool}) -> {Nat.is_le(1n, n) == True{} : Bool}:
  match n:
    case 0n:
      K.ff({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case 1n+p:
      By.nat(p, n2 => {Nat.is_le(0n, n2) == True{} : Bool}, {==}, _ => {==})

def Zero() -> Se.Lts:
  [Se.Lt{0, 0, 0, 0, Nil{}}]

def New(letters: Nat, names: Nat) -> Da.NM:
  match letters:
    case +letters:
      Da.NM{
        Ar.Fill(R.Letter, letters, R.Letter{0, 0, 0}), Ar.Fill(U32, letters, 0), U32.sub(U.U(P.Pow(letters)), 1), 1, U.U(P.Pow(letters)),
        Ar.Fill(U32, letters, 0), 1, U.U(P.Pow(names))}

# the letter 0 is the empty name
def nil_at(l: Se.Lts, -rows: Ar.Tree<R.Letter>, ok: Se.LtsOk(l, rows), h: {Nat.is_eq(Se.Len(l), 0n) == False{} : Bool}) -> Rn.At<l, 0, Nil{}>:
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
      Of.no{n, x, eq, U.zero.eq(Ov.NM.room(n), d)}

def room_no(-n: Da.NM, z: {Ov.NM.room(n) == 0 : U32}) -> {U32.is_zero(Ov.NM.room(n)) == True{} : Bool}:
  %Equal.sym(U32, Ov.NM.room(n), 0, z) : {U32.is_zero(_) == True{} : Bool}
  {==}

def next(-M: Mg.Names, +M1: Mg.Names, em: {M1 == M : Mg.Names}, +e: Nat, +k: Mg.Name, +b: U32, +eb: {Sd.Byte.to_u32(Sd.Byte.from_u32(b)) == b : U32}, +nb: {U32.is_zero(b) == False{} : Bool}, -r: R.Named, h: Of<M1, e, k, r>) ->
  Of<M1, e, Con{Sd.Byte.from_u32(b), k}, Kn.Name.next(b, r)>:
  match h:
    case Of.no{+n, +x, eq, z}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Of<M1, e, Con{Sd.Byte.from_u32(b), k}, Kn.Name.next(b, _)>
      of_full(M1, e, Con{Sd.Byte.from_u32(b), k}, R.Name.byte(Da.na(n), b, x), Ov.full_of(R.Name.byte(Da.na(n), b, x), Ov.named_of(R.Name.byte(Da.na(n), b, x)), Ov.byte(n, b, x, room_no(n, z))))
    case Of.on{+n, +l, +x, eq, +tb, at}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Of<M1, e, Con{Sd.Byte.from_u32(b), k}, Kn.Name.next(b, _)>
      %eb : Of<M1, e, Con{Sd.Byte.from_u32(b), k}, R.Name.byte(Da.na(n), _, x)>
      {\{Rl.Byte.no: n2 => eq2 => z2 => Of.no{n2, 0, eq2, z2}; \{Rl.Byte.on: n2 => l2 => x2 => eq2 => _ => tb2 => at2 => Of.on{n2, l2, x2, eq2, tb2, at2}; \{}}} : @h2: Rl.Byte<l, M1, e, Con{Sd.Byte.from_u32(b), k}, R.Name.byte(Da.na(n), Sd.Byte.to_u32(Sd.Byte.from_u32(b)), x)> -> Of<M1, e, Con{Sd.Byte.from_u32(b), k}, R.Name.byte(Da.na(n), Sd.Byte.to_u32(Sd.Byte.from_u32(b)), x)>}(Rl.byte_tables(n, l, M1, e, tb, Sd.Byte.from_u32(b), x, k, (%Equal.sym(U32, Sd.Byte.to_u32(Sd.Byte.from_u32(b)), b, eb) : {U32.is_zero(_) == False{} : Bool}; nb), at, tb))

# each number is a byte, and it is not 0
def Bytes(bs: List<&2, U32>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Bool.and(U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(b)), b), Bool.and(Bool.not(U32.is_zero(b)), Bytes(rest)))

def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({b == False{} : Bool}, h)
    case False{}:
      {==}

def of(bs: List<&2, U32>, +n: Da.NM, +l: Se.Lts, +M: Mg.Names, +e: Nat, +tb: Rn.Tb<n, l, M, e>, +h: {Bytes(bs) == True{} : Bool}) -> Of<M, e, Kt.Nm(bs), Kn.Name.of(bs, Da.na(n))>:
  match bs:
    case Nil{}:
      Of.on{n, l, 0, {==}, tb, {\{Rn.Tb: rows => _ => _ => _ => v => el => _ => _ => _ => _ => _ => _ => ok => _ => _ => _ => _ => _ => _ => l1 => _ => _ => (%el : Rn.At<_, 0, Nil{}>; nil_at(v, rows, ok, l1)); \{}} : @t2: Rn.Tb<n, l, M, e> -> Rn.At<l, 0, Nil{}>}(tb)}
    case Con{+b, +rest}:
      next(M, M, {==}, e, Kt.Nm(rest), b,
        Q.eq.of(Sd.Byte.to_u32(Sd.Byte.from_u32(b)), b, K.and.l(U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(b)), b), Bool.and(Bool.not(U32.is_zero(b)), Bytes(rest)), h)),
        not_true(U32.is_zero(b), K.and.l(Bool.not(U32.is_zero(b)), Bytes(rest), K.and.r(U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(b)), b), Bool.and(Bool.not(U32.is_zero(b)), Bytes(rest)), h))),
        Kn.Name.of(rest, Da.na(n)),
        of(rest, n, l, M, e, tb, K.and.r(Bool.not(U32.is_zero(b)), Bytes(rest), K.and.r(U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(b)), b), Bool.and(Bool.not(U32.is_zero(b)), Bytes(rest)), h))))

# A name that has no number yet gets the next one
# -----------------------------------------------

# the name of a number of M is one of M
def go_has(M: Mg.Names, i: Nat, h: {Nat.is_lt(i, List.length(&2, Mg.Name, M)) == True{} : Bool}) -> {Th.Names.has(M, Mg.Names.go(M, i)) == True{} : Bool}:
  match M i:
    case Nil{} i:
      K.lt.zero({Th.Names.has(M, Mg.Names.go(M, i)) == True{} : Bool}, i, h)
    case Con{+k, +rest} 0n:
      Rn.miss_or(Sd.Name.is_eq(k, k), Th.Names.has(rest, k), Pr.name.refl(k))
    case Con{+k, +rest} 1n++j:
      or_right(Sd.Name.is_eq(k, Mg.Names.go(rest, j)), Th.Names.has(rest, Mg.Names.go(rest, j)), go_has(rest, j, h))

type Added<-M: Mg.Names, -e: Nat, -r: R.Names> is Data:
  Added.no{n: Da.NM, eq: {r == Da.na(n) : R.Names}, z: {Ov.NM.room(n) == 0 : U32}}
  Added.on{n: Da.NM, l: Se.Lts, eq: {r == Da.na(n) : R.Names}, tb: Rn.Tb<n, l, M, e>}

def dense(+M: Mg.Names, +e: Nat, +k: Mg.Name, no: {Th.Names.has(M, k) == False{} : Bool}, -r: R.Named, h: Of<M, e, k, r>) -> Added<Rk.Named(M, k), e, Kn.Named.dense(r)>:
  match h:
    case Of.no{+n, +x, eq, z}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Added<Rk.Named(M, k), e, Kn.Named.dense(_)>
      {\{Ov.Full: +n2 => +x2 => eq2 => d => (%Equal.sym(R.Named, R.Name.dense(Da.na(n), x), R.Named{Da.na(n2), x2}, eq2) : Added<Rk.Named(M, k), e, Kn.Named.names(_)>; Added.no{n2, {==}, U.zero.eq(Ov.NM.room(n2), d)}); \{}} : @h2: Ov.Full<R.Name.dense(Da.na(n), x)> -> Added<Rk.Named(M, k), e, Kn.Named.names(R.Name.dense(Da.na(n), x))>}(Ov.full_of(R.Name.dense(Da.na(n), x), Ov.named_of(R.Name.dense(Da.na(n), x)), Ov.dense(n, x, room_no(n, z))))
    case Of.on{+n, +l, +x, eq, +tb, at}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Added<Rk.Named(M, k), e, Kn.Named.dense(_)>
      {\{Rm.Dense.no: +n3 => eq3 => z2 => (%Equal.sym(R.Named, R.Name.dense(Da.na(n), x), R.Named{Da.na(n3), 0}, eq3) : Added<Rk.Named(M, k), e, Kn.Named.names(_)>; Added.no{n3, {==}, z2}); \{Rm.Dense.old: _ => +x3 => _ => _ => h3 => g => K.ff(Added<Rk.Named(M, k), e, Kn.Named.names(R.Name.dense(Da.na(n), x))>, Equal.trans(Bool, False{}, Th.Names.has(M, k), True{}, Equal.sym(Bool, Th.Names.has(M, k), False{}, no), (%g : {Th.Names.has(M, _) == True{} : Bool}; go_has(M, U32.to_nat(x3), K.and.r(Bool.not(U32.is_zero(x3)), Nat.is_lt(U32.to_nat(x3), List.length(&2, Mg.Name, M)), h3))))); \{Rm.Dense.new: +n3 => +x3 => eq3 => tb2 => _ => _ => _ => _ => (%Equal.sym(R.Named, R.Name.dense(Da.na(n), x), R.Named{Da.na(n3), x3}, eq3) : Added<Rk.Named(M, k), e, Kn.Named.names(_)>; Added.on{n3, l, {==}, tb2}); \{}}}} : @h4: Rm.Dense<l, M, e, k, R.Name.dense(Da.na(n), x)> -> Added<Rk.Named(M, k), e, Kn.Named.names(R.Name.dense(Da.na(n), x))>}(Rm.number_tables(n, l, M, e, tb, x, k, at, tb))

def full_name(bs: List<&2, U32>, +n: Da.NM, +z: {Ov.NM.room(n) == 0 : U32}) -> Ov.Full<Kn.Name.of(bs, Da.na(n))>:
  match bs:
    case Nil{}:
      Ov.Full{n, 0, {==}, room_no(n, z)}
    case Con{+b, +rest}:
      {\{Ov.Full: +n2 => +x => eq => d => (%Equal.sym(R.Named, Kn.Name.of(rest, Da.na(n)), R.Named{Da.na(n2), x}, eq) : Ov.Full<Kn.Name.next(b, _)>; Ov.full_of(R.Name.byte(Da.na(n2), b, x), Ov.named_of(R.Name.byte(Da.na(n2), b, x)), Ov.byte(n2, b, x, d))); \{}} : @h2: Ov.Full<Kn.Name.of(rest, Da.na(n))> -> Ov.Full<Kn.Name.next(b, Kn.Name.of(rest, Da.na(n)))>}(full_name(rest, n, z))

def one(+M: Mg.Names, +e: Nat, +bs: List<&2, U32>, hb: {Bytes(bs) == True{} : Bool}, no: {Th.Names.has(M, Kt.Nm(bs)) == False{} : Bool}, -r: R.Names, h: Added<M, e, r>) -> Added<Rk.Named(M, Kt.Nm(bs)), e, Kn.Named.dense(Kn.Name.of(bs, r))>:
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

def add(ks: List<&2, List<&2, U32>>, +M: Mg.Names, +e: Nat, -r: R.Names, +h: {New.all(ks, M) == True{} : Bool}, a: Added<M, e, r>) -> Added<Grow(ks, M), e, Kn.Names.add(ks, r)>:
  match ks:
    case Nil{}:
      a
    case Con{+k, +rest}:
      +h2 = K.and.r(Bytes(k), Bool.and(Bool.not(Th.Names.has(M, Kt.Nm(k))), New.all(rest, Rk.Named(M, Kt.Nm(k)))), h)
      add(rest, Rk.Named(M, Kt.Nm(k)), e, Kn.Named.dense(Kn.Name.of(k, r)), K.and.r(Bool.not(Th.Names.has(M, Kt.Nm(k))), New.all(rest, Rk.Named(M, Kt.Nm(k))), h2),
        one(M, e, k, K.and.l(Bytes(k), Bool.and(Bool.not(Th.Names.has(M, Kt.Nm(k))), New.all(rest, Rk.Named(M, Kt.Nm(k)))), h),
          not_true(Th.Names.has(M, Kt.Nm(k)), K.and.l(Bool.not(Th.Names.has(M, Kt.Nm(k))), New.all(rest, Rk.Named(M, Kt.Nm(k))), h2)), r, a))

def begun(+letters: Nat, +names: Nat, hl: {Nat.is_le(letters, 24n) == True{} : Bool}, hn: {Nat.is_le(names, 24n) == True{} : Bool}) -> Added<Con{Nil{}, Kt.Kt.names()}, names, Kn.Names.add(Kn.Known.names(), C.Names.new(letters, names))>:
  %{{==} : {Grow(Kn.Known.names(), [Nil{}]) == Con{Nil{}, Kt.Kt.names()} : Mg.Names}} : Added<_, names, Kn.Names.add(Kn.Known.names(), C.Names.new(letters, names))>
  add(Kn.Known.names(), [Nil{}], names, C.Names.new(letters, names), {==}, Added.on{New(letters, names), Zero(), (%Equal.sym(Array<R.Letter>, Array.new(R.Letter, letters, R.Letter{0, 0, 0}), Ar.arr(R.Letter, Ar.Fill(R.Letter, letters, R.Letter{0, 0, 0})), array_new(R.Letter, letters, R.Letter{0, 0, 0})) : {R.Names{_, Array.new(U32, letters, 0), U32.sub(U32.shln(1, letters), 1), 1, U32.shln(1, letters), Array.new(U32, letters, 0), 1, U32.shln(1, names)} == Da.na(New(letters, names)) : R.Names}; %Equal.sym(Array<U32>, Array.new(U32, letters, 0), Ar.arr(U32, Ar.Fill(U32, letters, 0)), array_new(U32, letters, 0)) : {R.Names{Ar.arr(R.Letter, Ar.Fill(R.Letter, letters, R.Letter{0, 0, 0})), _, U32.sub(U32.shln(1, letters), 1), 1, U32.shln(1, letters), _, 1, U32.shln(1, names)} == Da.na(New(letters, names)) : R.Names}; %Equal.sym(U32, U32.shln(1, letters), U.U(P.Pow(letters)), shln_u(letters)) : {R.Names{Ar.arr(R.Letter, Ar.Fill(R.Letter, letters, R.Letter{0, 0, 0})), Ar.arr(U32, Ar.Fill(U32, letters, 0)), U32.sub(_, 1), 1, _, Ar.arr(U32, Ar.Fill(U32, letters, 0)), 1, U32.shln(1, names)} == Da.na(New(letters, names)) : R.Names}; %Equal.sym(U32, U32.shln(1, names), U.U(P.Pow(names)), shln_u(names)) : {R.Names{Ar.arr(R.Letter, Ar.Fill(R.Letter, letters, R.Letter{0, 0, 0})), Ar.arr(U32, Ar.Fill(U32, letters, 0)), U32.sub(U.U(P.Pow(letters)), 1), 1, U.U(P.Pow(letters)), Ar.arr(U32, Ar.Fill(U32, letters, 0)), 1, _} == Da.na(New(letters, names)) : R.Names}; {==}), Rn.Tb{Ar.Fill(R.Letter, letters, R.Letter{0, 0, 0}), Ar.Fill(U32, letters, 0), Ar.Fill(U32, letters, 0), letters, Zero(), {==}, {==}, hl, hn, fill_full(R.Letter, letters, R.Letter{0, 0, 0}), fill_full(U32, letters, 0), fill_full(U32, letters, 0), Se.LtOk.zero{{==}, {==}, fill_at(R.Letter, letters, R.Letter{0, 0, 0}, 0), Unit{}}, Ar.Both{Rn.Link.zero{{==}}, Unit{}}, Ar.new_all(U32, x => Se.Nx<Zero(), x>, letters, 0, Se.Nx.none{{==}}), Ar.Both{Rn.Num.none{fill_at(U32, letters, 0, 0)}, Unit{}}, Unit{}, blank(P.Pow(letters), letters, 1n), le_one(P.Pow(letters), P.pow_pos(letters)), {==}, {==}, le_one(P.Pow(names), P.pow_pos(names))}})
