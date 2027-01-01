import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Ng
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_done_like.bend as Dl

# From the end of a dispatch to the start of the next one
# =======================================================
#
# For Done.law. Near of ./lanes_solo.bend says how the next dispatch finds the buffers. LEMMA likes: that is a Likes of ./lanes_done_like.bend, with the words free that the end and the start of a dispatch write

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# Control
# -------

# the words of the spans are the same in both
def Alls(ps: Ck.Spans(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Ck.Span{+a, +n}, rest}:
      Gc.And(S.Words.both(n, m, 0, a, u, 0, a), Alls(rest, m, u))

def Eqs(+m: Mm.Buffers, +u: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(m, 0, i) == Me.Read(u, 0, i) : Mu()}

def span.at(+a: Nat, +n: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +h: Yes(Nat.is_le(a, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(n, a))), w: S.Words.both(n, m, 0, a, u, 0, a)) -> Eqs(m, u, i):
  +le = {K.and.l(Nat.is_le(a, U32.to_nat(i)), Nat.is_lt(U32.to_nat(i), Nat.add(n, a)), h) : Yes(Nat.is_le(a, U32.to_nat(i)))}
  +lt = {K.and.r(Nat.is_le(a, U32.to_nat(i)), Nat.is_lt(U32.to_nat(i), Nat.add(n, a)), h) : Yes(Nat.is_lt(U32.to_nat(i), Nat.add(n, a)))}
  %Ar.as.nat(i) : Eqs(m, u, _)
  %K.le.sub(a, U32.to_nat(i), le) : Eqs(m, u, Gr.U(_))
  Bh.both.at(n, Nat.sub(U32.to_nat(i), a), m, 0, a, u, Ng.sub.lt(a, U32.to_nat(i), n, le, (%K.add.comm(n, a) : Yes(Nat.is_lt(U32.to_nat(i), _)); lt)), w)

def alls.if(b: Bool, +a: Nat, +n: Nat, +rest: Ck.Spans(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +eb: {(Nat.is_le(a, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(n, a))) == b : Bool}, e: Yes(b || Ck.In(rest, U32.to_nat(i))), w: S.Words.both(n, m, 0, a, u, 0, a), k: Yes(Ck.In(rest, U32.to_nat(i))) -> Eqs(m, u, i)) -> Eqs(m, u, i):
  match b:
    case True{}:
      span.at(a, n, m, u, i, eb, w)
    case False{}:
      k(e)

def alls.at(ps: Ck.Spans(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +e: Yes(Ck.In(ps, U32.to_nat(i))), h: Alls(ps, m, u)) -> Eqs(m, u, i):
  match ps e h:
    case Nil{} e0 _:
      K.ff(Eqs(m, u, i), e0)
    case Con{Ck.Span{+a, +n}, +rest} +e0 Tuple{w, +more}:
      alls.if(Nat.is_le(a, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(n, a)), a, n, rest, m, u, i, {==}, e0, w, e1 => alls.at(rest, m, u, i, e1, more))

# One word, free or not
# ---------------------

def Some.at(+u: Mm.Buffers, +b: U32, +i: U32) -> Data:
  Sigma<&2, &2, U32, z => {Me.Read(u, b, i) == Some{z} : Mu()}>

def same.free(x: Mu(), +y: Mu(), +past: Bool, h: Sa.Alt(Yes(past), Sigma<&2, &2, U32, z => {y == Some{z} : Mu()}>)) -> Dl.Same(x, y, True{}, past):
  match x:
    case None{}:
      Unit{}
    case Some{_}:
      Inr{({==}, h)}

def same.eq(+x: Mu(), +y: Mu(), +free: Bool, +past: Bool, +e: {x == y : Mu()}) -> Dl.Same(x, y, free, past):
  %e : Dl.Same(x, _, free, past)
  Dl.same.refl(x, free, past)

def down(+i: U32, +j: U32, +n: U32, +le: Yes(Nat.is_le(U32.to_nat(i), U32.to_nat(j))), +l: Yes(U32.is_lt(j, n))) -> Yes(U32.is_lt(i, n)):
  %Equal.sym(Bool, U32.is_lt(i, n), Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), Ng.lt.to(i, n)) : Yes(_)
  K.le.lt.lt(U32.to_nat(i), U32.to_nat(j), U32.to_nat(n), le, (%Ng.lt.to(j, n) : Yes(_); l))

def less.of(+u: Mm.Buffers, +b: U32, +i: U32, +j: U32, +le: Yes(Nat.is_le(U32.to_nat(i), U32.to_nat(j))), h: W.In(u, b, j)) -> Some.at(u, b, i):
  (+n, g) = h
  (s, +l) = g
  Sa.in.some(u, b, i, (n, (s, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, n), down(i, j, 1073741824, le, K.and.l(U32.is_lt(j, 1073741824), U32.is_lt(j, n), l)), down(i, j, n, le, K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, n), l))))))

# a word before one that is there
def less(+u: Mm.Buffers, +b: U32, +i: U32, +j: U32, +le: Yes(Nat.is_le(U32.to_nat(i), U32.to_nat(j))), h: Some.at(u, b, j)) -> Some.at(u, b, i):
  (+y, e) = h
  less.of(u, b, i, j, le, K.p2.snd({Sa.Raw(u, b, j) == Some{y} : Mu()}, W.In(u, b, j), Sa.raw.read(u, b, j, y, e)))

# the last word of the machine is there
def Top(+links: Nat, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, j => K.P2({links == 1n+U32.to_nat(j) : Nat}, Some.at(v, 0, j))>

def not.le(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == False{} : Bool}) -> Yes(Nat.is_le(b, a)):
  match a b h:
    case +p 0n _:
      K.le.of_zero(p)
    case 0n 1n+(+q) e:
      K.ft(Yes(Nat.is_le(1n+q, 0n)), Equal.trans(Bool, True{}, Nat.is_le(1n, 1n+q), False{}, Equal.sym(Bool, Nat.is_le(0n, q), True{}, K.le.of_zero(q)), e))
    case 1n+p 1n+q e:
      not.le(p, q, e)

def under.of(past: Bool, +links: Nat, +i: U32, +j: U32, +u: Mm.Buffers, +e: {Nat.is_le(links, U32.to_nat(i)) == past : Bool}, +ej: {links == 1n+U32.to_nat(j) : Nat}, g: Some.at(u, 0, j)) -> Sa.Alt(Yes(past), Some.at(u, 0, i)):
  match past:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{less(u, 0, i, j, not.le(U32.to_nat(j), U32.to_nat(i), (%ej : {Nat.is_le(_, U32.to_nat(i)) == False{} : Bool}; e)), g)}

def under(+past: Bool, +links: Nat, +i: U32, +u: Mm.Buffers, +e: {Nat.is_le(links, U32.to_nat(i)) == past : Bool}, t: Top(links, u)) -> Sa.Alt(Yes(past), Some.at(u, 0, i)):
  (+j, t1) = t
  (+ej, g) = t1
  under.of(past, links, i, j, u, e, ej, g)

# LEMMA: a word of control
def control.if(b: Bool, +links: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +eb: {Ck.In(Dl.Control.kept(links, thirty, eight, waits), U32.to_nat(i)) == b : Bool}, h: Alls(Dl.Control.kept(links, thirty, eight, waits), m, u), t: Top(links, u)) ->
  Dl.Same(Me.Read(m, 0, i), Me.Read(u, 0, i), Dl.Control.free(i, links, thirty, eight, waits), Nat.is_le(links, U32.to_nat(i))):
  match b:
    case True{}:
      same.eq(Me.Read(m, 0, i), Me.Read(u, 0, i), Dl.Control.free(i, links, thirty, eight, waits), Nat.is_le(links, U32.to_nat(i)), alls.at(Dl.Control.kept(links, thirty, eight, waits), m, u, i, eb, h))
    case False{}:
      %Equal.sym(Bool, Ck.In(Dl.Control.kept(links, thirty, eight, waits), U32.to_nat(i)), False{}, eb) : Dl.Same(Me.Read(m, 0, i), Me.Read(u, 0, i), Bool.not(_), Nat.is_le(links, U32.to_nat(i)))
      same.free(Me.Read(m, 0, i), Me.Read(u, 0, i), Nat.is_le(links, U32.to_nat(i)), under(Nat.is_le(links, U32.to_nat(i)), links, i, u, {==}, t))

def control(+links: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +spare: U32, +m: Mm.Buffers, +u: Mm.Buffers, +h: Alls(Dl.Control.kept(links, thirty, eight, waits), m, u), +t: Top(links, u), n: Nat) -> Dl.Each(n, Dl.Free{links, thirty, eight, waits, spare}, m, u, 0):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (control.if(Ck.In(Dl.Control.kept(links, thirty, eight, waits), U32.to_nat(Gr.U(p))), links, thirty, eight, waits, m, u, Gr.U(p), {==}, h, t), control(links, thirty, eight, waits, spare, m, u, h, t, p))
