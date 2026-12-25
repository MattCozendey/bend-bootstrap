# Facts: what a found book is
# ===========================
#
# When the solver finds each def of a book, each def is typed and live, and no name is there
# twice. This is the law of the solver (Law.Book of src/Solver/Core/laws.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/impl.bend as C
import ../../../Solver/Core/laws.bend as La
import ../../../Solver/Core/write.bend as Wr
import ../../../Solver/Core/proofs/write.bend as Wp
import ../../../Solver/Core/proofs/laws.bend as Lp
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../Link/proofs/new_ptr.bend as Np
import ../impl.bend as F
import ./feed.bend as Fe

def Bs() -> Data:
  List<&2, Word(8n)>

# The answer
# ----------

def drop.at(m: Nat, bs: Bs(), +j: Nat) -> {La.Bytes.at(List.drop(&2, Word(8n), bs, m), j) == La.Bytes.at(bs, Nat.add(m, j)) : Maybe<&2, Word(8n)>}:
  match m bs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n++p Nil{}:
      {==}
    case 1n++p Con{_, +rest}:
      drop.at(p, rest, j)

def byte.back(b: Word(8n)) -> {Sd.Byte.from_u32(Sd.Byte.to_u32(b)) == b : Word(8n)}:
  match b:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      {==}

def byte.one(+b: Word(8n), h: {U32.is_eq(Sd.Byte.to_u32(b), 49) == True{} : Bool}) -> {b == Sd.Byte.from_u32(49) : Word(8n)}:
  %Q.eq.of(Sd.Byte.to_u32(b), 49, h) : {b == Sd.Byte.from_u32(_) : Word(8n)}
  Equal.sym(Word(8n), Sd.Byte.from_u32(Sd.Byte.to_u32(b)), b, byte.back(b))

def marks.at(n: Nat, +bs: Bs(), +j: Nat, h: {F.Marks.are_found(n, bs) == True{} : Bool}, l: {Nat.is_lt(j, n) == True{} : Bool}) -> {La.Bytes.at(bs, j) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}:
  match n bs j:
    case 0n _ _:
      K.lt.zero({La.Bytes.at(bs, j) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, j, l)
    case 1n+p Nil{} _:
      K.ff({La.Bytes.at(Nil{}, j) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, h)
    case 1n+p Con{+b, +rest} 0n:
      %Equal.sym(Word(8n), b, Sd.Byte.from_u32(49), byte.one(b, K.and.l(U32.is_eq(Sd.Byte.to_u32(b), 49), F.Marks.are_found(p, rest), h))) : {Some{_} == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}
      {==}
    case 1n+p Con{+b, +rest} 1n+i:
      marks.at(p, rest, i, K.and.r(U32.is_eq(Sd.Byte.to_u32(b), 49), F.Marks.are_found(p, rest), h), l)

# The book
# --------

def fits.of(+n: Nat, h: {Nat.is_eq(U32.to_nat(U32.from_nat(n)), n) == True{} : Bool}) -> {N.fits(32n, n) == True{} : Bool}:
  %N.u32.from(n) : {Nat.is_eq(U32.to_nat(_), n) == True{} : Bool}
  h

def place(+i: Nat, +f: {N.fits(32n, i) == True{} : Bool}) -> {i == U32.to_nat(U32.add(0, U32.from_nat(i))) : Nat}:
  %Equal.sym(U32, U32.add(0, U32.from_nat(i)), U32.from_nat(i), Np.zero.add(U32.from_nat(i))) : {i == U32.to_nat(_) : Nat}
  %Equal.sym(U32, U32.from_nat(i), U32{N.from(32n, i)}, N.u32.from(i)) : {i == U32.to_nat(_) : Nat}
  Equal.sym(Nat, N.to(32n, N.from(32n, i)), i, N.fits.eq(32n, i, f))

# each of the first n defs of ds, which has c, is found with a store of 2^rows terms
def founds(n: Nat, +ds: List<&2, Bk.Def>, +rows: U32, +e: U32, +c: Nat, +f: {N.fits(32n, c) == True{} : Bool}, +m: {F.Marks.are_found(c, F.Book.marks(rows, e, ds, U32.from_nat(c))) == True{} : Bool}, +l: {Nat.is_le(n, c) == True{} : Bool}) -> La.Founds(ds, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +cs = Fe.Commands(rows, e, ds)
      +q = La.Command.ask(0, U32.from_nat(c))
      Tuple{
        La.Found{cs, 0, U32.from_nat(c), p,
          (%Equal.sym(Bs(), La.Commands.book(cs, Nil{}), Wr.Write.book(ds), Fe.book(rows, e, ds)) : {Bk.Book.read(_) == Some{ds} : Maybe<List<&2, Bk.Def>>}; Wp.read_write(ds)),
          place(p, N.fits.le(32n, p, c, K.lt.weak(p, c, K.le.lt(p, c, l)), f)),
          (%Fe.core(rows, e, ds, C.Core.first()) : {La.Bytes.at(La.Reply.bytes(C.Core.run(q, _)), Nat.add(12n, p)) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>};
            (%drop.at(12n, La.Reply.bytes(C.Core.run(q, F.Book.core(rows, e, ds, C.Core.first()))), p) : {_ == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>};
              marks.at(c, F.Book.marks(rows, e, ds, U32.from_nat(c)), p, m, K.le.lt(p, c, l))))},
        founds(p, ds, rows, e, c, f, m, K.lt.weak(p, c, K.le.lt(p, c, l)))}

def Good(+ds: List<&2, Bk.Def>) -> Type:
  Sigma<D.Defs.Good(ds, 0n, ds), _ => La.Defs.Distinct(ds)>

def marks.good(+ds: List<&2, Bk.Def>, +rows: U32, +e: U32, f: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, m: {F.Marks.are_found(List.length(&2, Bk.Def, ds), F.Book.marks(rows, e, ds, U32.from_nat(List.length(&2, Bk.Def, ds)))) == True{} : Bool}) -> Good(ds):
  +c = List.length(&2, Bk.Def, ds)
  Lp.Law.Book()(ds, founds(c, ds, rows, e, c, f, m, K.le.refl(c)))

def try.if(found: Bool, short: Bool, -next: Bool, -G: Type, y: {found == True{} : Bool} -> G, g: {next == True{} : Bool} -> G, h: {F.Try.if(found, short, u => next) == True{} : Bool}) -> G:
  match found short:
    case True{} _:
      y({==})
    case False{} True{}:
      g(h)
    case False{} False{}:
      K.ff(G, h)

# one of the tries found it
def try.good(m: Nat, +rows: U32, +e: U32, +ds: List<&2, Bk.Def>, +f: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, h: {F.Book.try(m, rows, e, ds, List.length(&2, Bk.Def, ds)) == True{} : Bool}) -> Good(ds):
  match m:
    case 0n:
      marks.good(ds, rows, e, f, h)
    case 1n++p:
      +c = List.length(&2, Bk.Def, ds)
      +r = F.Book.marks(rows, e, ds, U32.from_nat(c))
      try.if(F.Marks.are_found(c, r), F.Marks.are_short(r), F.Book.try(p, U32.add(rows, 2), e, ds, c), Good(ds),
        x => marks.good(ds, rows, e, f, x), x => try.good(p, U32.add(rows, 2), e, ds, f, x), h)

# FACT: when the solver finds each def of ds, each one is typed and live, and no name is there twice
def found.good(+ds: List<&2, Bk.Def>, +k: U32, +h: {F.Defs.are_found(k, ds) == True{} : Bool}) -> Good(ds):
  +c = List.length(&2, Bk.Def, ds)
  +b = Nat.is_eq(U32.to_nat(U32.from_nat(c)), c)
  +e = F.Defs.log(ds)
  +rows = U32.sub(U32.max(e, 16), 4)
  try.good(U32.to_nat(U32.shr(U32.sub(U32.max(k, rows), rows))), rows, e, ds, fits.of(c, K.and.l(b, F.Defs.try(k, e, ds, c), h)), K.and.r(b, F.Defs.try(k, e, ds, c), h))
