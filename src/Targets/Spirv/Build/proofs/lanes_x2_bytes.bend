# X2: the bytes of a program with lanes are its two modules and its code
# ======================================================================
#
# LAW decodes: Decodes of lanes_x2_right.bend for Modules.bytes of ../group.bend, from Built of lanes_x2.bend and `shaders` of two_modules.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/target.bend as T
import ../../Model/impl.bend as Sv
import ../../Shader/impl.bend as Sh
import ../../Machine/group.bend as G
import ../../Link/proofs/decode_prog.bend as Dp
import ../group.bend as Bg
import ./lanes_x2.bend as X
import ./lanes_x2_right.bend as Rg
import ./two_modules.bend as Tm

import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms

# the numbers of the words fit 32 bits
def wait.fits(-u: Unit) -> Tm.Fits(Sh.Dispatch.words(G.Wait.shader())):
  {==}

def Short(k: Nat, ws: List<&2, U32>) -> Bool:
  match k ws:
    case _ Nil{}:
      True{}
    case 0n Con{_, _}:
      False{}
    case 1n+p Con{_, rest}:
      Short(p, List.drop(&2, U32, rest, 4095n))

def Len(ws: List<&2, U32>) -> Nat:
  List.length(&2, U32, ws)

def drop.le(n: Nat, ws: List<&2, U32>) -> Gc.Le(Len(ws), Nat.add(n, Len(List.drop(&2, U32, ws, n)))):
  match n ws:
    case 0n Nil{}:
      {==}
    case 0n Con{_, +rest}:
      K.le.refl(Len(rest))
    case 1n+_ Nil{}:
      {==}
    case 1n+m Con{_, rest}:
      drop.le(m, rest)

def short.con(+p: Nat, +rest: List<&2, U32>, h: Gc.Le(Len(List.drop(&2, U32, rest, 4095n)), Nat.mul(p, 4096n))) -> Gc.Le(1n+Len(rest), Nat.add(4096n, Nat.mul(p, 4096n))):
  K.le.trans(Len(rest), Nat.add(4095n, Len(List.drop(&2, U32, rest, 4095n))), Nat.add(4095n, Nat.mul(p, 4096n)), drop.le(4095n, rest), K.le.mono(4095n, Len(List.drop(&2, U32, rest, 4095n)), Nat.mul(p, 4096n), h))

# so many pieces of 4096 words are enough
def short.le(k: Nat, ws: List<&2, U32>, h: {Short(k, ws) == True{} : Bool}) -> Gc.Le(Len(ws), Nat.mul(k, 4096n)):
  match k ws:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{_, _}:
      K.ff(Gc.Le(1n, 0n), h)
    case 1n++p Con{_, +rest}:
      short.con(p, rest, short.le(p, List.drop(&2, U32, rest, 4095n), h))

def pieces.fit(-u: Unit) -> {N.fits(Nms.n32(), Nat.mul(32n, 4096n)) == True{} : Bool}:
  {==}

def group.short(-u: Unit) -> {Short(32n, G.Group.words()) == True{} : Bool}:
  {==}

def group.fits(-u: Unit) -> Tm.Fits(Sh.Dispatch.words(G.Group.shader())):
  N.fits.le(Nms.n32(), Len(G.Group.words()), Nat.mul(32n, 4096n), short.le(32n, G.Group.words(), group.short(Unit{})), pieces.fit(Unit{}))

# for any two shaders, so that nobody computes their words here
def Bytes.of(+a: Sh.Shader, +b: Sh.Shader, +code: List<&2, U32>) -> T.Bytes():
  Bg.Two.bytes(Bg.Shader.back(a), Bg.Shader.back(b), code)

def decodes.of(+sa: Sh.Shader, +sb: Sh.Shader, +m: X.Made, +code: List<&2, U32>, +ec: {X.Made.code(m) == code : List<&2, U32>}, few: Dp.CodeFits(code), +a: Sv.Spirv.Part, +b: Sv.Spirv.Part, +ea: {Sv.Spirv.part(Sh.Dispatch.words(sa)) == Some{a} : Maybe<&2, Sv.Spirv.Part>},
  +eb: {Sv.Spirv.part(Sh.Dispatch.words(sb)) == Some{b} : Maybe<&2, Sv.Spirv.Part>}, +ep: {X.Made.parts(m) == [a, b] : List<&2, Sv.Spirv.Part>}, +fa: Tm.Fits(Sh.Dispatch.words(sa)), +fb: Tm.Fits(Sh.Dispatch.words(sb)), +w: T.Bytes(), +ew: {Bytes.of(sa, sb, code) == w : T.Bytes()}) -> Rg.Decodes(w, m):
  %ew : Rg.Decodes(_, m)
  %Equal.sym(List<&2, Sv.Spirv.Part>, X.Made.parts(m), [a, b], ep) : {Tm.Read(Bytes.of(sa, sb, code)) == Some{Sv.Spirv.Program{_, X.Made.code(m)}} : Maybe<&2, Sv.Spirv.Program>}
  %Equal.sym(List<&2, U32>, X.Made.code(m), code, ec) : {Tm.Read(Bytes.of(sa, sb, code)) == Some{Sv.Spirv.Program{[a, b], _}} : Maybe<&2, Sv.Spirv.Program>}
  Tm.shaders(sa, sb, code, fa, fb, a, b, ea, eb, few)

# LAW: Decodes of lanes_x2_right.bend, for the bytes that Modules.bytes of ../group.bend gives a program with forks
def decodes(+m: X.Made, +q: Fs.Prog, few: Dp.CodeFits(X.Made.code(m)), h: X.Built(m, q), +w: T.Bytes(), +ew: {Bytes.of(G.Wait.shader(), G.Group.shader(), X.Made.code(m)) == w : T.Bytes()}) -> Rg.Decodes(w, m):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{Tuple{+ea, Tuple{+eb, +ep}}, _}}}:
      decodes.of(G.Wait.shader(), G.Group.shader(), m, X.Made.code(m), {==}, few, a, b, ea, eb, ep, wait.fits(Unit{}), group.fits(Unit{}), w, ew)

def modules.is(+code: List<&2, U32>) -> {Bytes.of(G.Wait.shader(), G.Group.shader(), code) == Bg.Modules.bytes(True{}, code) : T.Bytes()}:
  {==}
