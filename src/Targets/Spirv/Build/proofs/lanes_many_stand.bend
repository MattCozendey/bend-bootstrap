import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_follow.bend as Fo
import ./lanes_solo.bend as So
import ./lanes_solo_call.bend as Ca
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_word.bend as Xw
import ./lanes_done_steps.bend as Dn
import ./lanes_done_parts.bend as Dp
import ./lanes_done_next.bend as Dx
import ./lanes_done_near.bend as Ne
import ./lanes_done_give.bend as Gi
import ./lanes_done_grow.bend as Gw
import ./lanes_done_begin.bend as Bg
import ./lanes_done_state.bend as Ds
import ./lanes_done_answer.bend as An
import ./lanes_many_whole.bend as Wh
import ./lanes_done_way.bend as Wa

# Where the first lane stands behind its last call
# ================================================
#
# For Done.law. The four laws of ./lanes_done_parts.bend speak of a way: turns and answers, one behind the other. The real lane takes the same turns, but between two of them a dispatch ends and the next one starts, and then the memory may be longer than that of the way. Stand: the part of the way,
# all that was done in it, the buffers m where the way is now, and how those of the real lane belong to them. LEMMA here: what holds when the next dispatch began with the buffers u

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# The four parts
# --------------

type Seg is Data:
  Seg.said{r: Fl.Val}
  Seg.asks{f: Maybe<&2, Fl.Val>}
  Seg.takes{f: Maybe<&2, Fl.Val>, x: Dp.Bytes()}
  Seg.first{f: Maybe<&2, Fl.Val>, x: Dp.Bytes()}

def Call(p: Seg) -> Bool:
  match p:
    case Seg.first{_, _}:
      True{}
    case _:
      False{}

def Waits(p: Seg) -> Bool:
  match p:
    case Seg.takes{_, _}:
      True{}
    case Seg.first{_, _}:
      True{}
    case _:
      False{}

# the most turns of the part
def Most(p: Seg, +x: Ss.Fix) -> Nat:
  match p:
    case Seg.said{+r}:
      Dn.Said.turns(x, r)
    case Seg.asks{_}:
      Dn.Asks.turns(x)
    case Seg.takes{_, +i}:
      Dn.Takes.turns(x, Dp.Len(i))
    case Seg.first{_, +i}:
      Dn.Takes.turns(x, Dp.Len(i))

def Part(+p: Seg, +z: X.Fixed) -> Wa.Part:
  Wa.Part.of(z, Call(p), Waits(p))

def Goal(p: Seg, +z: X.Fixed, +e: S.Cpu, +u: Mm.Buffers) -> Type:
  match p:
    case Seg.said{+r}:
      Dp.Said.goal(z, r, e, u)
    case Seg.asks{+f}:
      Dp.Asks.goal(z, f, e, u)
    case Seg.takes{+f, +x}:
      Dp.Takes.goal(z, f, x, e, u)
    case Seg.first{+f, +x}:
      Dp.First.goal(z, f, x, e, u)

# where the part starts. s: the next turn of the program starts there, o: what the lane says or wants, xs: what the host still has
def Start(p: Seg, +z: X.Fixed, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match p:
    case Seg.said{+r}:
      Gc.And({o == B.Says.gives{Fs.Val.turn(r)} : B.Says}, Gc.And(Dx.After(z, s, Fs.Val.turn(r), xs), Hp.Ex(Fl.Step, s0 => Hp.Ex(Dp.Words(), m => Hp.Ex(S.Space, x =>
        Gc.And(L.Turn.at(z, s0, xs), Gc.And(Ca.Home(X.Fixed.g(z), X.Fixed.x(z), v), Ca.At(X.Fixed.g(z), X.Fixed.x(z), s0, Ss.Call.done{r}, m, x, d, v))))))))
    case Seg.asks{+f}:
      Gc.And({o == B.Says.wants{} : B.Says}, Gc.And(Dx.Comes(z, s, f, xs), Gc.And(X.Fixed.fine(z), Dp.Wants(z, f, d, v))))
    case Seg.takes{+f, +x}:
      Gc.And({o == B.Says.wants{} : B.Says}, Hp.Ex(X.Bs(), rest => Gc.And({xs == Con{x, rest} : X.Bs()}, Gc.And({s == X.Start(f, x) : Fl.Step}, Gc.And(L.Turn.at(z, X.Start(f, x), rest), Gc.And(Gc.Le(1n, Dp.Len(x)), Dp.Told(z, f, x, d, v)))))))
    case Seg.first{+f, +x}:
      Gc.And({o == B.Says.has{} : B.Says}, Gc.And({s == X.Start(f, x) : Fl.Step}, Gc.And(L.Turn.at(z, X.Start(f, x), xs), Dp.Ready(z, f, x, d, v))))

def Laws() -> Type:
  Dp.Said.law() & Dp.Asks.law() & Dp.Takes.law() & Dp.First.law()

def Way(+p: Seg, +z: X.Fixed, +d: S.Cpu, +v: Mm.Buffers) -> Type:
  Dp.Way(e => u => Goal(p, z, e, u), Call(p), Waits(p), z, Most(p, X.Fixed.x(z)), d, v)

# LEMMA: the law of the part
def way(p: Seg, +z: X.Fixed, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +d: S.Cpu, +v: Mm.Buffers, h: Start(p, z, s, o, xs, d, v), ls: Laws()) -> Way(p, z, d, v):
  match p h ls:
    case Seg.said{+r} Tuple{_, Tuple{_, Tuple{+s0, Tuple{+m, Tuple{+x, Tuple{+t, Tuple{+ho, +at}}}}}}} Tuple{g, _}:
      g(z)(s0)(xs)(r)(m)(x)(d)(v)(t)(ho)(at)
    case Seg.asks{+f} Tuple{_, Tuple{_, Tuple{+fi, +w}}} Tuple{_, Tuple{g, _}}:
      g(z)(f)(d)(v)(fi)(w)
    case Seg.takes{+f, +x} Tuple{_, Tuple{+rest, Tuple{_, Tuple{_, Tuple{+t, Tuple{+l, +to}}}}}} Tuple{_, Tuple{_, Tuple{g, _}}}:
      g(z)(f)(x)(rest)(d)(v)(t)(l)(to)
    case Seg.first{+f, +x} Tuple{_, Tuple{_, Tuple{+t, +r}}} Tuple{_, Tuple{_, Tuple{_, g}}}:
      g(z)(f)(x)(xs)(d)(v)(t)(r)

# How many steps are left
# -----------------------

def Rest(p: Seg, +x: Ss.Fix, +xs: X.Bs()) -> Nat:
  match p:
    case Seg.said{_}:
      1n+Nat.double(Nat.add(Dn.Asks.turns(x), Nat.double(Dn.Takes.turns(x, Dn.First(xs)))))
    case Seg.asks{_}:
      1n+Nat.double(Nat.double(Dn.Takes.turns(x, Dn.First(xs))))
    case Seg.takes{_, +i}:
      1n+Nat.double(Dn.Takes.turns(x, Dp.Len(i)))
    case Seg.first{_, _}:
      1n

# behind a turn that asks the host, one step is for the answer
def Pend(keep: Bool, last: Bool) -> Nat:
  match keep last:
    case True{} False{}:
      1n
    case _ _:
      0n

def Few(+p: Seg, +z: X.Fixed, +xs: X.Bs(), +keep: Bool, +last: Bool, +t: Nat, +n: Nat) -> Data:
  Hp.Ex(Nat, r => Gc.And({Nat.add(t, r) == Most(p, X.Fixed.x(z)) : Nat}, Gc.Le(Nat.add(Pend(keep, last), Nat.add(Nat.double(r), Rest(p, X.Fixed.x(z), xs))), n)))

# The way so far
# --------------

def Two(+z: X.Fixed) -> Nat:
  N.Prog.two(X.Fixed.g(z))

# the part p came from its start to zc and m with the acts as
def Came(+p: Seg, +z: X.Fixed, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +as: Tr.Acts(), +last: Bool, +zc: S.Cpu, +m: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, v => Gc.And(Start(p, z, s, o, xs, d, v), Wa.Made(as, Part(p, z), Waits(p), last, d, v, zc, m)))), Gc.And(Wy.Single(as), Gc.And(S.Placed(zc), Wh.Whole(m, Two(z)))))

# the real lane with the buffers v is beside the way
def Live(+z: X.Fixed, +keep: Bool, +last: Bool, +as: Tr.Acts(), +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Ds.Inv(Two(z), Ds.Base(), keep, last, m, v), Gc.Alt({last == True{} : Bool}, {Wa.Hosts.last(as, False{}) == False{} : Bool}))

# the lane gave up. Nothing of its memory is needed then
def Dead(+keep: Bool, +last: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And({keep == True{} : Bool}, {last == False{} : Bool}), Gc.And(S.Control.is(m, 0, 6), S.Control.is(v, 0, 6)))

def Stand(+p: Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), as => Hp.Ex(Bool, last => Hp.Ex(Mm.Buffers, m => Gc.And(Gc.And(Came(p, z, s, o, xs, as, last, zc, m), Few(p, z, xs, keep, last, Wy.Turns(as), n)), Gc.Alt(Live(z, keep, last, as, m, v), Dead(keep, last, m, v))))))

# The next dispatch began
# -----------------------

# as Live, and the way may have an answer more
def Near(+z: X.Fixed, +keep: Bool, +last: Bool, +as: Tr.Acts(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Ds.Inv(Two(z), Ds.Base(), keep, last, m, u), Gc.Alt({keep == False{} : Bool}, Gc.Alt({last == True{} : Bool}, {Wa.Hosts.last(as, False{}) == False{} : Bool})))

def Here(+p: Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +last: Bool, +o: B.Says, +xs: X.Bs(), +as: Tr.Acts(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Came(p, z, s, o, xs, as, last, zc, m), Few(p, z, xs, keep, last, Wy.Turns(as), n)), Near(z, keep, last, as, m, u))

def calm.of(keep: Bool, last: Bool, +m: Mm.Buffers, h: Ds.Stage(keep, last, m)) -> Bg.Calm(keep, last, m):
  match keep last h:
    case True{} True{} _:
      Unit{}
    case True{} False{} _:
      Unit{}
    case False{} True{} h0:
      h0
    case False{} False{} Tuple{Tuple{+c, _}, +z}:
      (c, z)

def front.of(+two: Nat, +m: Mm.Buffers, h: Ds.Ground(m)) -> Hp.Ex(U32, p => Hp.Ex(U32, n => Bg.Front(two, m, p, n))):
  (+b, ((+p, +pm), ((+q, (+l, +e)), _))) = h
  (p, (U32.mul(q, 16384), (b, (pm, e))))

def begun(+two: Nat, +keep: Bool, +last: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +f: Ac.Fits(two), fr: Hp.Ex(U32, p => Hp.Ex(U32, n => Bg.Front(two, m, p, n))), c: Bg.Calm(keep, last, m), +h: Ne.Bond(two, Ds.Base(), keep, last, m, v), +n: So.Near(keep, two, v, u)) -> Bg.Begun(two, Ds.Base(), keep, last, m, u):
  (+p, (+k, +f0)) = fr
  Bg.begin(keep, last, two, Ds.Base(), m, v, u, p, k, c, f, f0, h, n)
