import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/host/low.bend as Lo
import ../../tuning.bend as Tun
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_follow.bend as Fo
import ./lanes_solo.bend as So
import ./lanes_x2.bend as X
import ./lanes_done_parts.bend as Dp
import ./lanes_done_near.bend as Ne
import ./lanes_done_give.bend as Gi
import ./lanes_done_begin.bend as Bg
import ./lanes_done_state.bend as Ds
import ./lanes_done_turn.bend as Du
import ./lanes_done_answer.bend as An
import ./lanes_done_whole.bend as Wh
import ./lanes_done_way.bend as Wa
import ./lanes_done_stand.bend as St
import ./lanes_done_closed.bend as Cl
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_done_turned.bend as Td
import ./lanes_x2_word.bend as Xw
import ./lanes_done_look.bend as Lk
import ./lanes_done_go.bend as Go
import ../../Model/impl.bend as Sv
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Flow/spec.bend as Fs
import ./lanes_solo_goes.bend as Ge
import ./lanes_done_put.bend as Pt
import ./lanes_done_served.bend as Se
import ./lanes_done_input.bend as In
import ./lanes_done_said.bend as Sa
import ./lanes_done_next.bend as Dx
import ./lanes_done_steps.bend as Dn
import ./lane_done_way.bend as Dw
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/ins.bend as I
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_x2_laws.bend as L
import ./lanes_done_end.bend as En

# The inputs
# ==========
#
# For Done.law, as ./lanes_done_end.bend. The way asks the host for the next input, or the program gets it. LEMMA end: all ends of the parts

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# The word 5
# ----------

# an answer with an input does not change it
def five.read(+m: Mm.Buffers, +a: U32, +x: Dp.Bytes(), +w: Mm.Buffers, o: Sigma<&2, &2, Mm.Buffer, b => K.P2({Mm.Buffers.at(Pt.Do(In.Say(x), m), 1) == Some{b} : Maybe<&2, Mm.Buffer>}, K.P2(Yes(Sv.Spirv.has(b, a, U32.from_nat(Dp.Len(x)))), {In.New(Pt.Do(In.Say(x), m), b, a, x) == w : Mm.Buffers}))>) -> {Me.Read(w, 0, 5) == Me.Read(m, 0, 5) : Mu()}:
  (+b, (_, (_, +e))) = o
  (%e : {Me.Read(_, 0, 5) == Me.Read(m, 0, 5) : Mu()}; Equal.trans(Mu(), Me.Read(In.New(Pt.Do(In.Say(x), m), b, a, x), 0, 5), Me.Read(Pt.Do(In.Say(x), m), 0, 5), Me.Read(m, 0, 5), In.new.word(Pt.Do(In.Say(x), m), b, a, x, 5), Pt.do.out(In.Say(x), m, 5, {==})))

def Five(+m: Mm.Buffers, +w: Mm.Buffers) -> Data:
  {Me.Read(w, 0, 5) == Me.Read(m, 0, 5) : Mu()}

def five.short(+m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +et: {U32.is_lt(n, U32.from_nat(Dp.Len(x))) == True{} : Bool}, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}) -> Five(m, w):
  +y = {Pt.Do(In.Say(x), m) : Mm.Buffers}
  %K.some.inj(Mm.Buffers, y, w, Equal.trans(MS(), Some{y}, Sv.Spirv.put(m, a, n, x), Some{w}, Equal.sym(MS(), Sv.Spirv.put(m, a, n, x), Some{y}, In.put.short(m, a, n, x, et)), e)) : Five(m, _)
  Pt.do.out(In.Say(x), m, 5, {==})

def five.long(+m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +et: {U32.is_lt(n, U32.from_nat(Dp.Len(x))) == False{} : Bool}, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}) -> Five(m, w):
  +y = {Pt.Do(In.Say(x), m) : Mm.Buffers}
  five.read(m, a, x, w, In.puts.some(Mm.Buffers.at(y, 1), y, a, x, w, {==}, Equal.trans(MS(), In.Puts(Mm.Buffers.at(y, 1), y, a, x), Sv.Spirv.put(m, a, n, x), Some{w}, Equal.sym(MS(), Sv.Spirv.put(m, a, n, x), In.Puts(Mm.Buffers.at(y, 1), y, a, x), In.put.long(m, a, n, x, et)), e)))

def five.put(t: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +et: {U32.is_lt(n, U32.from_nat(Dp.Len(x))) == t : Bool}, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}) -> Five(m, w):
  match t:
    case True{}:
      five.short(m, a, n, x, w, et, e)
    case False{}:
      five.long(m, a, n, x, w, et, e)

def five(+m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}, h: S.Control.is(B.Served(w), 5, 0)) -> S.Control.is(m, 5, 0):
  Equal.trans(Mu(), Me.Read(m, 0, 5), Me.Read(B.Served(w), 0, 5), Some{0}, Equal.trans(Mu(), Me.Read(m, 0, 5), Me.Read(w, 0, 5), Me.Read(B.Served(w), 0, 5), Equal.sym(Mu(), Me.Read(w, 0, 5), Me.Read(m, 0, 5), five.put(U32.is_lt(n, U32.from_nat(Dp.Len(x))), m, a, n, x, w, {==}, e)),
    Equal.sym(Mu(), Me.Read(B.Served(w), 0, 5), Me.Read(w, 0, 5), Pt.do.out(Se.Zero(), w, 5, {==}))), h)

# The length
# ----------

def long.at(+x: Dp.Bytes(), +ek: {U32.to_nat(U32.from_nat(Dp.Len(x))) == Dp.Len(x) : Nat}, h: {Sv.Spirv.is_short(x, 0) == True{} : Bool}) -> Gc.Le(1n, Dp.Len(x)):
  (%ek : Gc.Le(1n, _); K.lt.le(0n, U32.to_nat(U32.from_nat(Dp.Len(x))), Q.lt.nat(0, U32.from_nat(Dp.Len(x)), h)))

def none.at(x: Dp.Bytes(), +ek: {U32.to_nat(U32.from_nat(Dp.Len(x))) == Dp.Len(x) : Nat}, +h: {Sv.Spirv.is_short(x, 0) == False{} : Bool}) -> {x == Nil{} : Dp.Bytes()}:
  match x:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      +l = {Dp.Len(Con{y, r}) : Nat}
      K.ft({Con{y, r} == Nil{} : Dp.Bytes()}, Equal.trans(Bool, True{}, Nat.is_lt(0n, l), False{}, {==}, (%ek : {Nat.is_lt(0n, _) == False{} : Bool}; Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(U32.from_nat(l))), U32.is_lt(0, U32.from_nat(l)), False{}, Equal.sym(Bool, U32.is_lt(0, U32.from_nat(l)), Nat.is_lt(0n, U32.to_nat(U32.from_nat(l))), Na.lt.to(0, U32.from_nat(l))), h))))

# The steps
# ---------

def takes.left(+a: Nat, +k: Nat, le: Gc.Le(1n+Nat.double(Nat.double(a)), k)) -> Gc.Le(Nat.add(Nat.double(a), 1n+Nat.double(a)), k):
  %Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(a)), 1n+Nat.double(Nat.add(a, a)), En.sum(a, a)) : Gc.Le(_, k)
  (%Q.twice(a) : Gc.Le(1n+Nat.double(_), k); le)

def first.left(+a: Nat, +k: Nat, le: Gc.Le(1n+Nat.double(a), k)) -> Gc.Le(Nat.add(Nat.double(a), 1n), k):
  (%K.add.comm(1n, Nat.double(a)) : Gc.Le(_, k); le)

def less(+a: Nat, +k: Nat, le: Gc.Le(1n+Nat.double(Nat.double(a)), k)) -> Gc.Le(1n+Nat.double(a), k):
  K.le.trans(1n+Nat.double(a), 1n+Nat.double(Nat.double(a)), k, (%Equal.sym(Nat, Nat.double(Nat.double(a)), Nat.add(Nat.double(a), Nat.double(a)), Q.twice(Nat.double(a))) : Gc.Le(Nat.double(a), _); K.le.add(Nat.double(a), Nat.double(a))), le)

# The question for an input
# -------------------------

def Turns(+z: X.Fixed, +x: Dp.Bytes()) -> Nat:
  Dn.Takes.turns(X.Fixed.x(z), Dp.Len(x))

# the host told how long the input x is. t: then the program asks again, for these bytes. Else x is empty, and the program starts
def told(t: Bool, -P: B.Later(), +z: X.Fixed, +s: Fl.Step, +k: Nat, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +rest: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers, +pl: S.Placed(zc), +le: Gc.Le(1n+Nat.double(Nat.double(Turns(z, x))), k), +es: {s == X.Start(f, x) : Fl.Step}, +at: L.Turn.at(z, X.Start(f, x), rest), +ek: {U32.to_nat(U32.from_nat(Dp.Len(x))) == Dp.Len(x) : Nat}, +et: {Sv.Spirv.is_short(x, 0) == t : Bool},
  +to: Dp.Told(z, f, x, zc, m), +wh: Wh.Whole(m, St.Two(z)), +i: Ds.Inv(St.Two(z), Ds.Base(), True{}, True{}, m, v), go: En.Goes(P, z, s, k)) -> P(True{})(Bool.pick(B.Says, t, B.Says.wants{}, B.Says.has{}))(Bool.pick(X.Bs(), t, Con{x, rest}, rest))(zc)(v):
  match t:
    case True{}:
      go(St.Seg.takes{f, x})(True{})(B.Says.wants{})(Con{x, rest})(zc)(v)(En.begin(St.Seg.takes{f, x}, z, s, k, True{}, B.Says.wants{}, Con{x, rest}, zc, m, v, ({==}, (rest, ({==}, (es, (at, (long.at(x, ek, et), to)))))), pl, wh, i, takes.left(Turns(z, x), k, le)))
    case False{}:
      go(St.Seg.first{f, x})(True{})(B.Says.has{})(rest)(zc)(v)(En.begin(St.Seg.first{f, x}, z, s, k, True{}, B.Says.has{}, rest, zc, m, v, ({==}, (es, (at, Inr{(none.at(x, ek, et), to)}))), pl, wh, i, first.left(Turns(z, x), k, less(Turns(z, x), k, le))))

def scan.told(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +d: S.Cpu, +v: Mm.Buffers, h: Dp.Told(z, f, x, d, v)) -> En.Calm(St.Two(z), v):
  (_, r) = h
  En.calm.rests(z, f, 1n, d, v, r)

# what the host gives for the input x
def Given(-P: B.Later(), +x: Dp.Bytes(), +rest: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Type:
  Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w => Gc.And(B.Asked(u, a, n), Gc.And({Sv.Spirv.put(u, a, n, x) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & P(True{}, B.Wants(x, n), B.Inputs(x, n, rest), zc, B.Served(w))>>>

def asks.done(-P: B.Later(), +z: X.Fixed, +s: Fl.Step, +k: Nat, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +rest: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +pl: S.Placed(zc), +le: Gc.Le(1n+Nat.double(Nat.double(Turns(z, x))), k), +es: {s == X.Start(f, x) : Fl.Step}, +at: L.Turn.at(z, X.Start(f, x), rest), +fx: {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool},
  +ak: B.Asked(u, 0, 0), +to: Dp.Told(z, f, x, zc, B.Served(w)), h: In.Done(St.Two(z), u, 0, 0, x, w), go: En.Goes(P, z, s, k)) -> Given(P, x, rest, zc, u):
  (+w2, ((+eu, +cz), +i)) = h
  (0, (0, (w2, ((ak, (eu, cz)), told(Sv.Spirv.is_short(x, 0), P, z, s, k, f, x, rest, zc, B.Served(w), B.Served(w2), pl, le, es, at, In.fits.len(x, fx), {==}, to, Wh.none(B.Served(w), St.Two(z), K.p2.snd(S.Control.is(B.Served(w), 5, 0), N.Scan.none(B.Served(w), St.Two(z)), scan.told(z, f, x, zc, B.Served(w), to))), i, go)))))

def asks.with(-P: B.Later(), +z: X.Fixed, +s: Fl.Step, +k: Nat, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +rest: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +le: Gc.Le(1n+Nat.double(Nat.double(Turns(z, x))), k), +es: {s == X.Start(f, x) : Fl.Step}, +at: L.Turn.at(z, X.Start(f, x), rest), +fx: {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool},
  +a3: B.Asked(m, 0, 0), +ak: B.Asked(u, 0, 0), +u5: S.Control.is(u, 5, 0), +i: Ds.Inv(St.Two(z), Ds.Base(), True{}, False{}, m, u), h: Hp.Ex(Mm.Buffers, w => Gc.And({Sv.Spirv.put(m, 0, 0, x) == Some{w} : Maybe<&2, Mm.Buffers>}, Dp.Told(z, f, x, zc, B.Served(w)))), go: En.Goes(P, z, s, k)) -> Given(P, x, rest, zc, u):
  (+w, (+ew, +to)) = h
  asks.done(P, z, s, k, f, x, rest, zc, u, w, pl, le, es, at, fx, ak, to, In.input(St.Two(z), m, u, 0, 0, x, w, Xw.fits(z, fi), fx, Inl{{==}}, K.p2.fst(S.Control.is(m, 3, 0), S.Control.is(m, 4, 0), a3), K.p2.fst(S.Control.is(u, 3, 0), S.Control.is(u, 4, 0), ak),
    five(m, 0, 0, x, w, ew, K.p2.fst(S.Control.is(B.Served(w), 5, 0), N.Scan.none(B.Served(w), St.Two(z)), scan.told(z, f, x, zc, B.Served(w), to))), u5, ew, i), go)

def asks.input(xs: X.Bs(), -P: B.Later(), +z: X.Fixed, +s: Fl.Step, +k: Nat, +f: Maybe<&2, Fl.Val>, +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +le: Gc.Le(St.Rest(St.Seg.asks{f}, X.Fixed.x(z), xs), k), co: Dx.Comes(z, s, f, xs),
  +a3: B.Asked(m, 0, 0), +ak: B.Asked(u, 0, 0), +u5: S.Control.is(u, 5, 0), +i: Ds.Inv(St.Two(z), Ds.Base(), True{}, False{}, m, u), h: @+x: Dp.Bytes() -> {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool} -> Hp.Ex(Mm.Buffers, w => Gc.And({Sv.Spirv.put(m, 0, 0, x) == Some{w} : Maybe<&2, Mm.Buffers>}, Dp.Told(z, f, x, zc, B.Served(w)))), go: En.Goes(P, z, s, k)) -> B.Road.input(P, xs, zc, u):
  match xs le co:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} +l Tuple{+es, +at}:
      +fx => asks.with(P, z, s, k, f, x, rest, zc, m, u, fi, pl, l, es, at, fx, a3, ak, u5, i, h(x)(fx), go)
