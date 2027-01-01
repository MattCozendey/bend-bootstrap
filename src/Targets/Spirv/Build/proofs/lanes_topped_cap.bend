# The start of a dispatch writes how many words a collection may keep (./lanes_topped.bend), and that is the word that the state says (Cap.now of ./lanes_sees.bend), when the number is the one of the mode.
#   topped   after the writes of Top
#   goes     on buffers with the same words and the same mode
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_watch.bend as Wa
import ./lanes_topped.bend as Td2

def Mu() -> Data:
  Maybe<&2, U32>

# x: the number that Top writes
def Says(l: Nat, +x: Nat, +v: Mm.Buffers, +two: Nat) -> Data:
  match l:
    case 0n:
      Hp.Ex(U32, m => Gc.And(S.Link.is(v, two, G.At.mode(), m), {x == Se.Cap.of(m) : Nat}))
    case 1n+_:
      {x == 0n : Nat}

def says.to(l: Nat, +x: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, md: Se.Mode.goes(l, u, v, two), h: Says(l, x, u, two)) -> Says(l, x, v, two):
  match l md h:
    case 0n md Tuple{+m, Tuple{a, e}}:
      (m, (md(m)(a), e))
    case 1n+_ _ h:
      h

def mode(l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +e: {S.Link(v, two, G.At.mode()) == S.Link(u, two, G.At.mode()) : Mu()}) -> Se.Mode.goes(l, u, v, two):
  match l:
    case 0n:
      +m => h => Equal.trans(Mu(), S.Link(v, two, G.At.mode()), S.Link(u, two, G.At.mode()), Some{m}, e, h)
    case 1n+_:
      Unit{}

def mode0(l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +e: Wa.Same0(u, v)) -> Se.Mode.goes(l, u, v, two):
  match l:
    case 0n:
      +m => h => Wa.link0(u, v, e, two, G.At.mode(), m, h)
    case 1n+_:
      Unit{}

def now(l: Nat, +s: S.Space, +x: Nat, +v: Mm.Buffers, +two: Nat, r: {Me.Read(v, 1, Se.Cap.at(s)) == Some{U32.from_nat(x)} : Mu()}, h: Says(l, x, v, two)) -> Se.Cap.now(l, s, v, two):
  match l h:
    case 0n Tuple{+m, Tuple{a, +e}}:
      (m, (a, (%e : {Me.Read(v, 1, Se.Cap.at(s)) == Some{U32.from_nat(_)} : Mu()}; r)))
    case 1n+_ +e:
      %e : {Me.Read(v, 1, Se.Cap.at(s)) == Some{U32.from_nat(_)} : Mu()}
      r

def at(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> {Ls.At(Td2.Late(b)) == Se.Cap.at(S.Space{start, lim, Nat.add(960n, b), old, r, y}) : U32}:
  %Equal.sym(Nat, Nat.sub(b, 0n), b, K.sub.zero(b)) : {Ls.At(Td2.Late(b)) == Gr.U(Nat.add(Nat.double(_), 1918n)) : U32}
  %K.add.comm(1918n, Nat.double(b)) : {Ls.At(Td2.Late(b)) == Gr.U(_) : U32}
  Ls.at.u(Td2.Late(b))

def first(s: Bool, +x: U32, +rest: Mu(), +e: {s == True{} : Bool}) -> {Bool.pick(Mu(), s, Some{x}, rest) == Some{x} : Mu()}:
  match s:
    case True{}:
      {==}
    case False{}:
      K.ff({rest == Some{x} : Mu()}, e)

# LEMMA. c: the count that Top writes
def topped(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +c: Nat, +x: Nat, +u: Mm.Buffers, t: St.There(Td2.Cs(b, c, x), u)) -> {Me.Read(St.After(Td2.Cs(b, c, x), u), 1, Se.Cap.at(S.Space{start, lim, Nat.add(960n, b), old, r, y})) == Some{U32.from_nat(x)} : Mu()}:
  %at(start, lim, b, old, r, y) : {Me.Read(St.After(Td2.Cs(b, c, x), u), 1, _) == Some{U32.from_nat(x)} : Mu()}
  Equal.trans(Mu(), Me.Read(St.After(Td2.Cs(b, c, x), u), 1, Ls.At(Td2.Late(b))), St.Get(Td2.Cs(b, c, x), u, 1, Ls.At(Td2.Late(b))), Some{U32.from_nat(x)}, St.get(Td2.Cs(b, c, x), u, 1, Ls.At(Td2.Late(b)), t),
    first(U32.is_eq(Ls.At(Td2.Late(b)), Ls.At(Td2.Late(b))), U32.from_nat(x), St.Get([St.Store{1, Ls.At(b), U32.from_nat(c)}], u, 1, Ls.At(Td2.Late(b))), Q.eq.same(Ls.At(Td2.Late(b)))))

# LEMMA. u: where Top wrote, and v0 the buffers on which the mode is known
def goes(+l: Nat, +s: S.Space, +x: Nat, +u: Mm.Buffers, +v0: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +e: Sc.Buffer.same(u, v, 1), +f: Wa.Same0(v0, v), r: {Me.Read(u, 1, Se.Cap.at(s)) == Some{U32.from_nat(x)} : Mu()}, h: Says(l, x, v0, two)) -> Se.Cap.now(l, s, v, two):
  now(l, s, x, v, two, Equal.trans(Mu(), Me.Read(v, 1, Se.Cap.at(s)), Me.Read(u, 1, Se.Cap.at(s)), Some{U32.from_nat(x)}, Equal.sym(Mu(), Me.Read(u, 1, Se.Cap.at(s)), Me.Read(v, 1, Se.Cap.at(s)), Se.cap.read(u, v, s, e)), r), says.to(l, x, v0, v, two, mode0(l, v0, v, two, f), h))
