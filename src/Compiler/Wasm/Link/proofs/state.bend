# Link: the state of a run, in Native and in Wasm
# ===============================================
#
# Locs: the first locals of a function are the words that its code has bound. Regs: the
# globals are the registers; the register hp may be in a local instead, less the cells that
# the code has made since (Hold). Mems: the words of the memory.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/memstep.bend as Ms
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ../../../../Shared/proofs/lin.bend as L
import ../../../../Shared/proofs/arith.bend as A1
import ../../shared/proofs/memw.bend as Mem
import ../../shared/proofs/mem.bend as Mem2
import ./terms.bend as Te
import ../../shared/proofs/code.bend as Co
import ./low.bend as Lo

def Wds() -> Data:
  List<&2, Nt.Wd>

# Locals
# ------

# the value v is the word w
def Val(+n: Nu.Nums, +w: Nt.Wd, -v: Sx.Wasm.Value) -> Data:
  Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2({v == Ps.Value(hi, lo) : Sx.Wasm.Value}, Re.Is(n, w, hi, lo))>>

def Locs(ws: Wds(), vs: Pc.Values(), +n: Nu.Nums) -> Data:
  match ws vs:
    case Nil{} _:
      Unit
    case Con{+w, rest} Con{+v, us}:
      K.P2(Val(n, w, v), Locs(rest, us, n))
    case Con{_, _} Nil{}:
      K.Yes(False{})

def Len(ws: Wds()) -> Nat:
  List.length(&2, Nt.Wd, ws)

def Yes.words(-us: Wds(), -i: Nat, -a: Nat, -pages: Nat) -> Data:
  K.Yes(Nat.is_le(Nat.add(Len(us), Nat.add(i, a)), A.Pages.words(pages)))


def Yes.Len(-ws: Wds(), -t: U32) -> Data:
  K.Yes(Nat.is_lt(Len(ws), U32.to_nat(t)))


def code.Len(c: Nt.Ins, ws: Wds(), t: U32, hp: Em.Hp, me: Em.Self) -> List<&2, Em.Instr>:
  Em.Ins.code(c, U32.from_nat(Len(ws)), Em.At{t, hp}, me)


def all_valid.Len(es: List<&2, Nt.Exp>, ws: Wds()) -> Bool:
  Nt.Exp.all_valid(es, Len(ws))


def is_valid.Len(e: Nt.Exp, ws: Wds()) -> Bool:
  Nt.Exp.is_valid(e, Len(ws))


def set.Len(ws: Wds(), ys: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Em.Put.set(U32.from_nat(Len(ws)), ys)

def op.extend_s(ws: Wds(), ys: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Em.Put.op(Em.Opcode.extend_s{}, set.Len(ws, ys))

def code.code(ws: Wds(), ys: List<&2, Em.Instr>, n: Nu.Nums) -> List<&2, Sx.Wasm.Instr>:
  Co.As.code(Lo.Low.code(op.extend_s(ws, ys), n), Nil{})


def LenV(vs: Pc.Values()) -> Nat:
  List.length(&2, Sx.Wasm.Value, vs)

def Yes.LenV(-j: U32, -ls: Pc.Values()) -> Data:
  K.Yes(Nat.is_lt(U32.to_nat(j), LenV(ls)))


def At(vs: Pc.Values(), i: Nat, v: Sx.Wasm.Value) -> Data:
  {List.get(&2, Sx.Wasm.Value, vs, i) == Some{v} : Maybe<&2, Sx.Wasm.Value>}

# the word of the local i
def val.at(+v: Sx.Wasm.Value, +us: Pc.Values(), -n: Nu.Nums, +w: Nt.Wd, h: Val(n, w, v)) -> Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(At(Con{v, us}, 0n, Ps.Value(hi, lo)), Re.Is(n, w, hi, lo))>>:
  (+hi, a) = h
  (+lo, b) = a
  (ev, r) = b
  (hi, (lo, (Equal.cong(Sx.Wasm.Value, Maybe<&2, Sx.Wasm.Value>, x => Some{x}, v, Ps.Value(hi, lo), ev), r)))

def locs.get(ws: Wds(), vs: Pc.Values(), i: Nat, -n: Nu.Nums, +w: Nt.Wd, h: Locs(ws, vs, n), e: {Nt.Wds.get(ws, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(At(vs, i, Ps.Value(hi, lo)), Re.Is(n, w, hi, lo))>>:
  match ws vs i:
    case Nil{} +vs0 +i0:
      K.none.some(Nt.Wd, Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(At(vs0, i0, Ps.Value(hi, lo)), Re.Is(n, w, hi, lo))>>, w, e)
    case Con{+x, _} Con{+v, +us} 0n:
      (hv, _) = h
      %K.some.inj(Nt.Wd, x, w, e) : Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(At(vs, 0n, Ps.Value(hi, lo)), Re.Is(n, _, hi, lo))>>
      val.at(v, us, n, x, hv)
    case Con{_, rest} Con{_, us} 1n+p:
      (_, hr) = h
      locs.get(rest, us, p, n, w, hr, e)
    case Con{_, _} Nil{} +i0:
      K.ff(Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(At(vs, i0, Ps.Value(hi, lo)), Re.Is(n, w, hi, lo))>>, h)

# a local past the first ones changes
def locs.past(ws: Wds(), vs: Pc.Values(), i: Nat, -n: Nu.Nums, +v: Sx.Wasm.Value, h: Locs(ws, vs, n), l: K.Yes(Nat.is_le(Len(ws), i))) -> Locs(ws, Te.set.of2(vs, i, v), n):
  match ws vs i:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Con{_, +us} 0n:
      K.ff(Locs(ws, Con{v, us}, n), l)
    case Con{_, rest} Con{_, us} 1n+p:
      (hv, hr) = h
      (hv, locs.past(rest, us, p, n, v, hr, l))
    case Con{_, _} Nil{} +i0:
      K.ff(Locs(ws, Te.set.of2(vs, i0, v), n), h)

# the next one is bound
def locs.snoc(ws: Wds(), vs: Pc.Values(), -n: Nu.Nums, +w: Nt.Wd, +v: Sx.Wasm.Value, h: Locs(ws, vs, n), l: K.Yes(Nat.is_lt(Len(ws), LenV(vs))), hw: Val(n, w, v)) -> Locs(Nt.Wds.snoc(ws, w), List.set(&2, Sx.Wasm.Value, vs, Len(ws), v), n):
  match ws vs:
    case Nil{} Con{_, _}:
      (hw, Unit{})
    case Nil{} Nil{}:
      K.ff(Locs(Nt.Wds.snoc(ws, w), List.set(&2, Sx.Wasm.Value, ws, Len(ws), v), n), l)
    case Con{_, rest} Con{_, us}:
      (hv, hr) = h
      (hv, locs.snoc(rest, us, n, w, v, hr, l, hw))
    case Con{_, _} Nil{}:
      K.ff(Locs(Nt.Wds.snoc(ws, w), List.set(&2, Sx.Wasm.Value, vs, Len(ws), v), n), h)

def snoc.len(ws: Wds(), -w: Nt.Wd) -> {Len(Nt.Wds.snoc(ws, w)) == 1n+Len(ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %snoc.len(rest, w) : {1n+Len(Nt.Wds.snoc(rest, w)) == 1n+_ : Nat}
      {==}

# one of the first ones changes
def locs.set(ws: Wds(), vs: Pc.Values(), i: Nat, -n: Nu.Nums, +w: Nt.Wd, +v: Sx.Wasm.Value, h: Locs(ws, vs, n), l: K.Yes(Nat.is_lt(i, Len(ws))), hw: Val(n, w, v)) -> Locs(Nt.Wds.set(ws, i, w), Te.set.of2(vs, i, v), n):
  match ws vs i:
    case Nil{} +vs0 +i0:
      K.lt.zero(Locs(Nt.Wds.set(ws, i0, w), Te.set.of2(vs0, i0, v), n), i0, l)
    case Con{_, _} Con{_, _} 0n:
      (_, hr) = h
      (hw, hr)
    case Con{_, rest} Con{_, us} 1n+p:
      (hv, hr) = h
      (hv, locs.set(rest, us, p, n, w, v, hr, l, hw))
    case Con{_, _} Nil{} +i0:
      K.ff(Locs(Nt.Wds.set(ws, i0, w), Te.set.of2(vs, i0, v), n), h)

def set.len(ws: Wds(), i: Nat, +w: Nt.Wd, l: K.Yes(Nat.is_lt(i, Len(ws)))) -> {Len(Nt.Wds.set(ws, i, w)) == Len(ws) : Nat}:
  match ws i:
    case Nil{} +i0:
      K.lt.zero({Len(Nt.Wds.set(ws, i0, w)) == Len(ws) : Nat}, i0, l)
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n++p:
      %set.len(rest, p, w, l) : {1n+Len(Nt.Wds.set(rest, p, w)) == 1n+_ : Nat}
      {==}

# The register hp
# ---------------

# the local h has the register hp, whose word is g, less j words of new cells. No cell is at
# the address 0
def Hold.of(j: Nat, +g: Nt.Wd, +i: Nat, +ls: Pc.Values(), +n: Nu.Nums) -> Data:
  match j:
    case 0n:
      Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(At(ls, i, Ps.Value(hi, lo)), Re.Is(n, g, hi, lo))>>
    case 1n+(+q):
      Sigma<&2, &2, Nat, a => K.P2(K.P2({g == Nt.Wd.adr{Nat.add(1n+q, a)} : Nt.Wd}, K.P2(K.Yes(N.fits(32n, Nat.add(1n+q, a))), K.Yes(Nat.is_lt(0n, a)))), Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(At(ls, i, Ps.Value(hi, lo)), Re.Is(n, Nt.Wd.adr{a}, hi, lo))>>)>

# k: these words, in bytes. When there are none, the global has the register too
def Hold(hp: Em.Hp, +g: Nt.Wd, +v: Sx.Wasm.Value, +ls: Pc.Values(), +n: Nu.Nums) -> Data:
  match hp:
    case Em.Hp.global{}:
      Val(n, g, v)
    case Em.Hp.local{h, +k}:
      +i = U32.to_nat(h)
      K.P2(L.When(U32.is_zero(k), At(ls, i, v)), Sigma<&2, &2, Nat, j => K.P2({k == U32.from_nat(Q.times2(3n, j)) : U32}, K.P2(Q.Yes.fits(j), Hold.of(j, g, i, ls, n)))>)

def Regs(hp: Em.Hp, gs: Wds(), gl: Pc.Values(), +ls: Pc.Values(), +n: Nu.Nums) -> Data:
  match gs gl:
    case Con{+g, rest} Con{+v, us}:
      K.P2(Hold(hp, g, v, ls, n), Locs(rest, us, n))
    case _ _:
      K.Yes(False{})

# Memory
# ------

# the words ms are those of mem from the word j on
def Mems(ms: Wds(), +j: Nat, +mem: Mm.Wasm.Bytes, +n: Nu.Nums) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{+w, rest}:
      +v = A.Mem.word(j, mem)
      K.P2(Re.Is(n, w, H.hi(v), H.lo(v)), Mems(rest, 1n+j, mem, n))

# a memory gives any word where nothing was written
def mems.get(ms: Wds(), i: Nat, +j: Nat, +mem: Mm.Wasm.Bytes, -n: Nu.Nums, h: Mems(ms, j, mem, n)) -> Re.Is(n, Nt.Mem.get(ms, i), H.hi(A.Mem.word(Nat.add(i, j), mem)), H.lo(A.Mem.word(Nat.add(i, j), mem))):
  match ms i:
    case Nil{} _:
      ({==}, Unit{})
    case Con{_, _} 0n:
      (a, _) = h
      a
    case Con{_, +rest} 1n++p:
      (_, b) = h
      %K.add.succ(p, j) : Re.Is(n, Nt.Mem.get(rest, p), H.hi(A.Mem.word(_, mem)), H.lo(A.Mem.word(_, mem)))
      mems.get(rest, p, 1n+j, mem, n, b)

# all of them are in a memory of p pages
def InMem(ms: Wds(), j: Nat, p: Nat) -> Data:
  K.Yes(Nat.is_le(Nat.add(Len(ms), j), A.Pages.words(p)))

def in.rest(-w: Nt.Wd, +rest: Wds(), +j: Nat, -p: Nat, h: InMem(Con{w, rest}, j, p)) -> InMem(rest, 1n+j, p):
  %Equal.sym(Nat, Nat.add(Len(rest), 1n+j), 1n+Nat.add(Len(rest), j), K.add.succ(Len(rest), j)) : K.Yes(Nat.is_le(_, A.Pages.words(p)))
  h

def in.first(-w: Nt.Wd, +rest: Wds(), +j: Nat, +p: Nat, h: InMem(Con{w, rest}, j, p)) -> A.Has(p, j):
  K.le.lt(j, A.Pages.words(p), K.le.trans(1n+j, 1n+Nat.add(Len(rest), j), A.Pages.words(p), (%K.add.comm(j, Len(rest)) : K.Yes(Nat.is_le(1n+j, 1n+_)); K.le.add(j, Len(rest)) : K.Yes(Nat.is_le(1n+j, 1n+Nat.add(Len(rest), j)))), h))

# a write of the word k does not change another one
def word.other(+k: Nat, +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +v: Word(64n), +few: A.Few(p), +hk: A.Has(p, k), +hj: A.Has(p, j), h: K.No(Nat.is_eq(k, j))) -> {A.Mem.word(j, A.Mem.set(k, mem, v)) == A.Mem.word(j, mem) : Word(64n)}:
  Mem.at.other(N.from(29n, j), N.from(29n, k), mem, v, A.other(j, k, A.index.fits(j, p, hj, few), A.index.fits(k, p, hk, few), h))

def is.move(-n: Nu.Nums, +w: Nt.Wd, +a: Word(64n), +b: Word(64n), e: {b == a : Word(64n)}, h: Re.Is(n, w, H.hi(a), H.lo(a))) -> Re.Is(n, w, H.hi(b), H.lo(b)):
  %Equal.sym(Word(64n), b, a, e) : Re.Is(n, w, H.hi(_), H.lo(_))
  h

# words after the word k
def mems.after(ms: Wds(), +j: Nat, +k: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +v: Word(64n), -n: Nu.Nums, +few: A.Few(p), +hk: A.Has(p, k), +l: K.Yes(Nat.is_lt(k, j)), +i: InMem(ms, j, p), h: Mems(ms, j, mem, n)) -> Mems(ms, j, A.Mem.set(k, mem, v), n):
  match ms:
    case Nil{}:
      Unit{}
    case Con{+w, +rest}:
      (a, b) = h
      (is.move(n, w, A.Mem.word(j, mem), A.Mem.word(j, A.Mem.set(k, mem, v)), word.other(k, j, p, mem, v, few, hk, in.first(w, rest, j, p, i), K.lt.ne(k, j, l)), a),
        mems.after(rest, 1n+j, k, p, mem, v, n, few, hk, K.lt.succ(k, j, l), in.rest(w, rest, j, p, i), b))

def raw.any(-n: Nu.Nums, -hi: U32, -lo: U32) -> Re.Is(n, Nt.Wd.raw{Nil{}}, hi, lo):
  ({==}, Unit{})

def word.new(-n: Nu.Nums, +w: Nt.Wd, +k: Nat, +mem: Mm.Wasm.Bytes, +v: Word(64n), h: Re.Is(n, w, H.hi(v), H.lo(v))) -> Re.Is(n, w, H.hi(A.Mem.word(k, A.Mem.set(k, mem, v))), H.lo(A.Mem.word(k, A.Mem.set(k, mem, v)))):
  is.move(n, w, v, A.Mem.word(k, A.Mem.set(k, mem, v)), A.word.set(k, mem, v), h)

def above(+k: Nat, +j: Nat) -> K.No(Nat.is_eq(1n+Nat.add(k, j), j)):
  %K.lt.ne(j, 1n+Nat.add(k, j), K.le.lt(j, 1n+Nat.add(k, j), (%K.add.comm(j, k) : K.Yes(Nat.is_le(1n+j, 1n+_)); K.le.add(j, k)))) : {Nat.is_eq(1n+Nat.add(k, j), j) == _ : Bool}
  Q.neq.sym(1n+Nat.add(k, j), j)

def nil.in(+j: Nat, +k: Nat, +p: Nat, h: A.Has(p, Nat.add(k, j))) -> InMem(Nil{}, j, p):
  K.le.trans(j, Nat.add(k, j), A.Pages.words(p), (%K.add.comm(j, k) : K.Yes(Nat.is_le(j, _)); K.le.add(j, k) : K.Yes(Nat.is_le(j, Nat.add(k, j)))), K.lt.weak(Nat.add(k, j), A.Pages.words(p), h))

# the word i of ms changes, and it is there after that
def mems.set(ms: Wds(), i: Nat, +j: Nat, +p: Nat, +mem: Mm.Wasm.Bytes, +w: Nt.Wd, +v: Word(64n), -n: Nu.Nums, +few: A.Few(p), +hk: A.Has(p, Nat.add(i, j)), +q: InMem(ms, j, p), h: Mems(ms, j, mem, n), hw: Re.Is(n, w, H.hi(v), H.lo(v))) ->
  Mems(Nt.Wds.set(ms, i, w), j, A.Mem.set(Nat.add(i, j), mem, v), n):
  match ms i:
    case Nil{} 0n:
      (word.new(n, w, j, mem, v, hw), Unit{})
    case Nil{} 1n++k:
      +t1 = A.Mem.set(1n+Nat.add(k, j), mem, v)
      (raw.any(n, H.hi(A.Mem.word(j, t1)), H.lo(A.Mem.word(j, t1))),
        (%K.add.succ(k, j) : Mems(Nt.Wds.set(ms, k, w), 1n+j, A.Mem.set(_, mem, v), n);
         mems.set(ms, k, 1n+j, p, mem, w, v, n, few, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : A.Has(p, _); hk : A.Has(p, Nat.add(k, 1n+j))), nil.in(1n+j, k, p, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : A.Has(p, _); hk : A.Has(p, Nat.add(k, 1n+j)))), Unit{}, hw)
         : Mems(Nt.Wds.set(ms, k, w), 1n+j, t1, n)))
    case Con{+x, +rest} 0n:
      (_, b) = h
      (word.new(n, w, j, mem, v, hw), mems.after(rest, 1n+j, j, p, mem, v, n, few, hk, A1.lt.next(j), in.rest(x, rest, j, p, q), b))
    case Con{+x, +rest} 1n++k:
      (a, b) = h
      (is.move(n, x, A.Mem.word(j, mem), A.Mem.word(j, A.Mem.set(1n+Nat.add(k, j), mem, v)), word.other(1n+Nat.add(k, j), j, p, mem, v, few, hk, in.first(x, rest, j, p, q), above(k, j)), a),
        (%K.add.succ(k, j) : Mems(Nt.Wds.set(rest, k, w), 1n+j, A.Mem.set(_, mem, v), n);
         mems.set(rest, k, 1n+j, p, mem, w, v, n, few, (%Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), K.add.succ(k, j)) : A.Has(p, _); hk : A.Has(p, Nat.add(k, 1n+j))), in.rest(x, rest, j, p, q), b, hw)
         : Mems(Nt.Wds.set(rest, k, w), 1n+j, A.Mem.set(1n+Nat.add(k, j), mem, v), n)))

# The memory of arrays
# --------------------

# the k words of mem from the word j on are ws, and Flat.word after them
def Cells(k: Nat, +j: Nat, ws: Wds(), +mem: Mm.Wasm.Bytes, +n: Nu.Nums) -> Data:
  match k ws:
    case 0n _:
      Unit
    case 1n+p Nil{}:
      +v = A.Mem.word(j, mem)
      K.P2(Re.Is(n, Nt.Flat.word(), H.hi(v), H.lo(v)), Cells(p, 1n+j, ws, mem, n))
    case 1n+p Con{+w, rest}:
      +v = A.Mem.word(j, mem)
      K.P2(Re.Is(n, w, H.hi(v), H.lo(v)), Cells(p, 1n+j, rest, mem, n))

# the second memory is the word w of Native
def Arrays(+w: Nt.Wd, +max: Nat, +mem: Ms.Two, +n: Nu.Nums) -> Data:
  K.P2({Nt.Flat.pages(w) == Ms.Two.q(mem) : Nat}, K.P2(K.Yes(Nat.is_le(Ms.Two.q(mem), max)), Cells(A.Pages.words(max), 0n, Nt.Flat.ws(w), Ms.Two.f(mem), n)))

# all the words of Native are in the two memories
def Within(+m: Wds(), +pages: Nat, +max: Nat, +mem: Ms.Two, +n: Nu.Nums) -> Data:
  K.P2(InMem(m, 0n, pages), K.P2(A.Has(pages, Nt.Flat.at()), Arrays(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n)))

# What an expression sees
# -----------------------

# the register hp is not in the local t
def Hp.apart(hp: Em.Hp, +t: U32) -> Data:
  match hp:
    case Em.Hp.global{}:
      Unit
    case Em.Hp.local{h, _}:
      K.No(Nat.is_eq(U32.to_nat(t), U32.to_nat(h)))

# at the place p, the locals ws, the memory m of so many pages and the registers gs
def Sees(p: Pc.Pl, +hp: Em.Hp, +ws: Wds(), +m: Wds(), +gs: Wds(), +pages: Nat) -> Data:
  match p:
    case Pc.Pl{_, _, +n, _, _, _, +ls, +t, +gl, +pg, +mem, _}:
      K.P2({pg == pages : Nat}, K.P2(Locs(ws, ls, n), K.P2(Regs(hp, gs, gl, ls, n), K.P2(Mems(m, 0n, Ms.Two.b(mem), n), K.P2(K.Yes(Nat.is_le(Len(ws), U32.to_nat(t))), Hp.apart(hp, t))))))

def sees.pages(p: Pc.Pl, -hp: Em.Hp, -ws: Wds(), -m: Wds(), -gs: Wds(), -pages: Nat, h: Sees(p, hp, ws, m, gs, pages)) -> {Ps.Pl.pages(p) == pages : Nat}:
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      (x, _) = h
      x

def sees.locs(p: Pc.Pl, -hp: Em.Hp, -ws: Wds(), -m: Wds(), -gs: Wds(), -pages: Nat, h: Sees(p, hp, ws, m, gs, pages)) -> Locs(ws, Pc.Pl.ls(p), Pc.Pl.n(p)):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      (_, h1) = h
      (x, _) = h1
      x

def sees.regs(p: Pc.Pl, -hp: Em.Hp, -ws: Wds(), -m: Wds(), -gs: Wds(), -pages: Nat, h: Sees(p, hp, ws, m, gs, pages)) -> Regs(hp, gs, Ps.Pl.gl(p), Pc.Pl.ls(p), Pc.Pl.n(p)):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      (_, h1) = h
      (_, h2) = h1
      (x, _) = h2
      x

def sees.tmp(p: Pc.Pl, -hp: Em.Hp, -ws: Wds(), -m: Wds(), -gs: Wds(), -pages: Nat, h: Sees(p, hp, ws, m, gs, pages)) -> K.Yes(Nat.is_le(Len(ws), U32.to_nat(Pc.Pl.t(p)))):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      (_, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (x, _) = h4
      x

def sees.apart(p: Pc.Pl, -hp: Em.Hp, -ws: Wds(), -m: Wds(), -gs: Wds(), -pages: Nat, h: Sees(p, hp, ws, m, gs, pages)) -> Hp.apart(hp, Pc.Pl.t(p)):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      (_, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      h5

def sees.word(p: Pc.Pl, -hp: Em.Hp, -ws: Wds(), +m: Wds(), -gs: Wds(), -pages: Nat, +j: Nat, h: Sees(p, hp, ws, m, gs, pages)) -> Re.Is(Pc.Pl.n(p), Nt.Mem.get(m, j), H.hi(Ps.Pl.word(p, j)), H.lo(Ps.Pl.word(p, j))):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, +mem, _}:
      (_, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (x, _) = h3
      %K.add.zero(j) : Re.Is(Pc.Pl.n(p), Nt.Mem.get(m, j), H.hi(A.Mem.word(_, Ms.Two.b(mem))), H.lo(A.Mem.word(_, Ms.Two.b(mem))))
      mems.get(m, j, 0n, Ms.Two.b(mem), Pc.Pl.n(p), x)

# the same in a block
def sees.in(p: Pc.Pl, -ps: Pc.Is(), -st: Pc.Els(), -hp: Em.Hp, -ws: Wds(), -m: Wds(), -gs: Wds(), -pages: Nat, h: Sees(p, hp, ws, m, gs, pages)) -> Sees(Ps.In(p, ps, st), hp, ws, m, gs, pages):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      h
