# Facts about Wasm: sections
# ==========================
#
# The decoder on the sections of a module as the linker writes them: it cuts
# the bytes into sections, and reads the content of each one.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/decode.bend as Dc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ./leb.bend as L
import ./code.bend as C
import ./read.bend as R
import ./parts.bend as P
import ./func.bend as F
import ./items.bend as It
import ../../../Spirv/Link/proofs/terms.bend as Te

# Sections
# --------

# a section: its number, and its content
type Sec is Data:
  Sec{id: U32, c: List<&2, Word(8n)>}

def Sec.value(s: Sec) -> Dc.Wasm.Section:
  match s:
    case Sec{id, c}:
      Dc.Wasm.Section{Word.to_nat(8n, Sd.Byte.from_u32(id)), c}

def Secs.bytes(ss: List<&2, Sec>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      r
    case Con{Sec{id, c}, rest}:
      Sd.Byte.put(id, F.Sized(c, Secs.bytes(rest, r)))

def Secs.values(ss: List<&2, Sec>) -> List<&2, Dc.Wasm.Section>:
  match ss:
    case Nil{}:
      ss
    case Con{s, rest}:
      Con{Sec.value(s), Secs.values(rest)}

# whether 32 bits hold the size of each section
def Secs.fit(ss: List<&2, Sec>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{Sec{_, c}, rest}:
      N.fits(32n, Sd.Name.len(c)) && Secs.fit(rest)

def secs(ss: List<&2, Sec>, f: Nat, +h: K.Yes(Secs.fit(ss)), l: K.Yes(Nat.is_le(Sd.Name.len(Secs.bytes(ss, Nil{})), f))) ->
  {Dc.Wasm.decode.sections(f, Secs.bytes(ss, Nil{})) == Some{Secs.values(ss)} : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  match ss f:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{Sec{_, _}, _} 0n:
      K.ff({Dc.Wasm.decode.sections(0n, Secs.bytes(ss, Nil{})) == Some{Secs.values(ss)} : Maybe<&2, List<&2, Dc.Wasm.Section>>}, l)
    case Con{Sec{+id, +c}, +rest} 1n++e:
      -t1 = Sec.value(Sec{id, c})
      +m = Secs.bytes(rest, Nil{})
      +s = F.Sized(c, m)
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>, Dc.Wasm.decode.section(Sd.Byte.put(id, s)), L.Got(Dc.Wasm.Section, t1, m), (+v = Word.to_nat(8n, Sd.Byte.from_u32(id)); %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(F.Sized(c, m)), L.Got(Nat, Sd.Name.len(c), P.app(c, m)), F.count(Sd.Name.len(c), P.app(c, m), K.and.l(N.fits(32n, Sd.Name.len(c)), Secs.fit(rest), h), F.app.le(c, m))) : {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Section, _, n => s2 => Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section, d => Dc.Wasm.Section{v, d}, Dc.Wasm.decode.take(n, s2))) == L.Got(Dc.Wasm.Section, Dc.Wasm.Section{v, c}, m) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}; Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>, m2 => Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section, d => Dc.Wasm.Section{v, d}, m2), Dc.Wasm.decode.take(Sd.Name.len(c), P.app(c, m)), L.Got(List<&2, Word(8n)>, c, m), F.take(c, m)))) :
        {Dc.Wasm.decode.sections.got(_, r => Dc.Wasm.decode.sections(e, r)) == Some{Con{t1, Secs.values(rest)}} : Maybe<&2, List<&2, Dc.Wasm.Section>>}
      %secs(rest, e, K.and.r(N.fits(32n, Sd.Name.len(c)), Secs.fit(rest), h), K.le.trans(Sd.Name.len(m), Sd.Name.len(s), e, F.sized.le.r(c, m), l)) : {Dc.Wasm.decode.sections.cons(t1, Dc.Wasm.decode.sections(e, m)) == Dc.Wasm.decode.sections.cons(t1, _) : Maybe<&2, List<&2, Dc.Wasm.Section>>}
      {==}

# Contents
# --------

# a list of n items with the bytes r
def List.of(n: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  L.Uleb(U32.from_nat(n), r)


def of.bytes(+gs: List<&2, F.Fn>) -> List<&2, Word(8n)>:
  List.of(List.length(&2, F.Fn, gs), F.Fns.bytes(gs, Nil{}))


def fns.le(fs: List<&2, F.Fn>, +r: List<&2, Word(8n)>) -> K.Yes(Nat.is_le(List.length(&2, F.Fn, fs), Sd.Name.len(F.Fns.bytes(fs, r)))):
  match fs:
    case Nil{}:
      K.le.of_zero(Sd.Name.len(r))
    case Con{+f, +rest}:
      +t1 = F.Fn.body(f, Nil{})
      +m = F.Fns.bytes(rest, r)
      +b = F.Fn.body(f, m)
      It.more.le(List.length(&2, F.Fn, rest), L.Uleb(U32.from_nat(Sd.Name.len(t1)), b), b, It.more.uleb(U32.from_nat(Sd.Name.len(t1)), b),
        K.le.trans(List.length(&2, F.Fn, rest), Sd.Name.len(m), Sd.Name.len(b), fns.le(rest, r), F.skips.le(b, m, (%Equal.sym(List<&2, Word(8n)>, F.Fn.body(f, m), P.app(t1, m), F.body.app(f, m)) : R.Skips(_, m); (Sd.Name.len(t1), (%K.add.comm(Sd.Name.len(t1), Sd.Name.len(m)) : {Sd.Name.len(P.app(t1, m)) == _ : Nat}; F.len.app(t1, m)))))))

# One table, one memory, one element segment
# ------------------------------------------

# a table of n functions
def Table.bytes(n: U32) -> List<&2, Word(8n)>:
  Sd.Byte.put(1, Sd.Byte.put(112, Sd.Byte.put(0, L.Uleb(n, Nil{}))))


def Table.of(n: U32) -> Sx.Wasm.Table:
  Sx.Wasm.Table{Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{H.W64(0, n), None{}}, True{}, Sx.Wasm.Heaptype.func{}}, [Sx.Wasm.Instr.ref_null{Sx.Wasm.Heaptype.func{}}]}

# a memory of p pages at first, and one of 1 page
def Mem.bytes(p: U32) -> List<&2, Word(8n)>:
  Sd.Byte.put(2, Sd.Byte.put(0, L.Uleb(p, Sd.Byte.put(0, Sd.Byte.put(1, Nil{})))))

def bytes.of3() -> List<&2, Word(8n)>:
  Mem.bytes(Te.from_nat.of3())


def Mem.of(p: U32) -> Sx.Wasm.Memtype:
  Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{H.W64(0, p), None{}}}

def mem.item(+p: U32, +f: Nat) -> {Dc.Wasm.decode.items(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), 1n+f, 2n, Sd.Byte.put(0, L.Uleb(p, Sd.Byte.put(0, Sd.Byte.put(1, Nil{}))))) == L.Got(List<&2, Sx.Wasm.Memtype>, [Mem.of(p), It.Far()], Nil{}) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Memtype>>>}:
  +t1 = Sd.Byte.put(0, Sd.Byte.put(1, Nil{}))
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>, Dc.Wasm.decode.u64(L.Uleb(p, t1)), L.Got(Word(64n), H.W64(0, p), t1), L.u64(p, t1)) :
    {Dc.Wasm.decode.bind(Sx.Wasm.Memtype, List<&2, Sx.Wasm.Memtype>,
      Dc.Wasm.decode.bind(Word(64n), Sx.Wasm.Memtype, _, m => r => Dc.Wasm.decode.limits.max(False{}, Sx.Wasm.Addrtype.i32{}, m, r)),
      x => r => Dc.Wasm.decode.cons(Sx.Wasm.Memtype, x, Dc.Wasm.decode.items(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), f, 1n, r))) == L.Got(List<&2, Sx.Wasm.Memtype>, [Mem.of(p), It.Far()], Nil{}) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Memtype>>>}
  {==}

def room(-n: Nat, h: Sigma<&2, &2, Nat, j => {n == Nat.add(2n, j) : Nat}>) -> K.Yes(Nat.is_le(2n, 1n+n)):
  (+j, e) = h
  %Equal.sym(Nat, n, 2n+j, e) : K.Yes(Nat.is_le(2n, 1n+_))
  {==}

# the functions ys, from the start of table 0 on
def Elem.bytes(+ys: List<&2, U32>) -> List<&2, Word(8n)>:
  Sd.Byte.put(1, Sd.Byte.put(0, Sd.Byte.put(65, Sd.Byte.put(0, Sd.Byte.put(11, List.of(List.length(&2, U32, ys), It.Nums.bytes(ys, Nil{})))))))

def start() -> Sx.Wasm.Mode:
  Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}

def Elem.of(ys: List<&2, U32>) -> Sx.Wasm.Elem:
  Sx.Wasm.Elem{False{}, Sx.Wasm.Heaptype.func{}, Dc.Wasm.elem.funcs(ys), start()}
