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
import ./lanes_many_whole.bend as Wh
import ./lanes_done_way.bend as Wa
import ./lanes_many_stand.bend as St
import ./lanes_many_closed.bend as Cl
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_done_turned.bend as Td
import ./lanes_x2_word.bend as Xw
import ./lanes_many_look.bend as Lk
import ./lanes_many_go.bend as Go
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
import ./lanes_done_grow.bend as Gw
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_many_end.bend as En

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

# a lane that the host comes to has no high half of an answer
def High(+keep: Bool, +u: Mm.Buffers) -> Data:
  Gc.Alt({keep == False{} : Bool}, S.Control.is(u, 5, 0))

def high.of(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, n: So.Near(keep, two, v, u)) -> High(keep, u):
  match n:
    case Tuple{_, Tuple{Inl{x}, _}}:
      Inl{x}
    case Tuple{_, Tuple{Inr{Tuple{_, Tuple{x, _}}}, _}}:
      Inr{x}

def high(+keep: Bool, +u: Mm.Buffers, e: {keep == True{} : Bool}, h: High(keep, u)) -> S.Control.is(u, 5, 0):
  match h:
    case Inl{x}:
      K.ft(S.Control.is(u, 5, 0), Equal.trans(Bool, True{}, keep, False{}, Equal.sym(Bool, keep, True{}, e), x))
    case Inr{x}:
      x

# LEMMA
def asks.end(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +last: Bool, +f: Maybe<&2, Fl.Val>, +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +le: Gc.Le(St.Rest(St.Seg.asks{f}, X.Fixed.x(z), xs), k), +co: Dx.Comes(z, s, f, xs),
  +u5: High(keep, u), +a3: B.Asked(m, 0, 0), h: @+x: Dp.Bytes() -> {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool} -> Hp.Ex(Mm.Buffers, w => Gc.And({Sv.Spirv.put(m, 0, 0, x) == Some{w} : Maybe<&2, Mm.Buffers>}, Dp.Told(z, f, x, zc, B.Served(w)))), d: En.Side(St.Two(z), 1, keep, last, m, u), go: En.Goes(P, z, s, k)) -> En.To(P, C, T, G, z, s, xs, zc, u, B.Says.wants{}):
  ((ke, _), (+e, +a)) = d
  +i = {En.live(St.Two(z), 1, m, u, {==}, a) : Ds.Inv(St.Two(z), Ds.Base(), True{}, False{}, m, u)}
  En.to.at(P, C, T, G, z, s, xs, zc, u, B.Says.wants{}, 1, e, asks.input(xs, P, z, s, k, f, zc, m, u, fi, pl, le, co, a3, En.asked(St.Two(z), m, u, 0, 0, i, a3), high(keep, u, ke, u5), i, h, go))

# The input
# ---------

def has.wh(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +d: S.Cpu, +v: Mm.Buffers, h: Dp.Has(z, f, x, d, v)) -> Wh.Whole(v, St.Two(z)):
  Wh.none(v, St.Two(z), K.p2.snd(S.Control.is(v, 5, 0), N.Scan.none(v, St.Two(z)), En.calm.has(z, f, x, d, v, h)))

def has.five(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +d: S.Cpu, +v: Mm.Buffers, h: Dp.Has(z, f, x, d, v)) -> S.Control.is(v, 5, 0):
  K.p2.fst(S.Control.is(v, 5, 0), N.Scan.none(v, St.Two(z)), En.calm.has(z, f, x, d, v, h))

def takes.done(-P: B.Later(), +z: X.Fixed, +s: Fl.Step, +k: Nat, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +rest: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +a: U32, +n: U32, +w: Mm.Buffers, +pl: S.Placed(zc), +le: Gc.Le(1n+Nat.double(Turns(z, x)), k), +es: {s == X.Start(f, x) : Fl.Step}, +at: L.Turn.at(z, X.Start(f, x), rest), +ns: {Sv.Spirv.is_short(x, n) == False{} : Bool},
  +ak: B.Asked(u, a, n), +ha: Dp.Has(z, f, x, zc, B.Served(w)), h: In.Done(St.Two(z), u, a, n, x, w), go: En.Goes(P, z, s, k)) -> Given(P, x, rest, zc, u):
  (+w2, ((+eu, +cz), +i)) = h
  (a, (n, (w2, ((ak, (eu, cz)), (%Equal.sym(Bool, Sv.Spirv.is_short(x, n), False{}, ns) : P(True{})(Bool.pick(B.Says, _, B.Says.wants{}, B.Says.has{}))(Bool.pick(X.Bs(), _, Con{x, rest}, rest))(zc)(B.Served(w2));
    go(St.Seg.first{f, x})(True{})(B.Says.has{})(rest)(zc)(B.Served(w2))(En.begin(St.Seg.first{f, x}, z, s, k, True{}, B.Says.has{}, rest, zc, B.Served(w), B.Served(w2), ({==}, (es, (at, Inl{ha}))), pl, has.wh(z, f, x, zc, B.Served(w), ha), i, first.left(Turns(z, x), k, le))))))))

def Takes(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +e: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, n => Hp.Ex(Mm.Buffers, w => Gc.And(Gc.And(Gc.And(B.Asked(u, a, n), Dp.Past(a, n)), {Sv.Spirv.is_short(x, n) == False{} : Bool}), Gc.And({Sv.Spirv.put(u, a, n, x) == Some{w} : Maybe<&2, Mm.Buffers>}, Dp.Has(z, f, x, e, B.Served(w)))))))

def takes.with(-P: B.Later(), +z: X.Fixed, +s: Fl.Step, +k: Nat, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +rest: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +le: Gc.Le(1n+Nat.double(Turns(z, x)), k), +es: {s == X.Start(f, x) : Fl.Step}, +at: L.Turn.at(z, X.Start(f, x), rest), +fx: {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool},
  +u5: S.Control.is(u, 5, 0), +i: Ds.Inv(St.Two(z), Ds.Base(), True{}, False{}, m, u), h: Takes(z, f, x, zc, m), go: En.Goes(P, z, s, k)) -> Given(P, x, rest, zc, u):
  (+a, (+n, (+w, (((+am, +pa), +ns), (+ew, +ha))))) = h
  +ak = {En.asked(St.Two(z), m, u, a, n, i, am) : B.Asked(u, a, n)}
  takes.done(P, z, s, k, f, x, rest, zc, u, a, n, w, pl, le, es, at, ns, ak, ha, In.input(St.Two(z), m, u, a, n, x, w, Xw.fits(z, fi), fx, pa, K.p2.fst(S.Control.is(m, 3, a), S.Control.is(m, 4, n), am), K.p2.fst(S.Control.is(u, 3, a), S.Control.is(u, 4, n), ak), five(m, a, n, x, w, ew, has.five(z, f, x, zc, B.Served(w), ha)), u5, ew, i), go)

# LEMMA
def takes.end(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +last: Bool, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +rest: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +le: Gc.Le(1n+Nat.double(Turns(z, x)), k), +es: {s == X.Start(f, x) : Fl.Step}, +at: L.Turn.at(z, X.Start(f, x), rest),
  +u5: High(keep, u), +h: Takes(z, f, x, zc, m), d: En.Side(St.Two(z), 1, keep, last, m, u), go: En.Goes(P, z, s, k)) -> En.To(P, C, T, G, z, s, Con{x, rest}, zc, u, B.Says.wants{}):
  ((ke, _), (+e, +a)) = d
  +i = {En.live(St.Two(z), 1, m, u, {==}, a) : Ds.Inv(St.Two(z), Ds.Base(), True{}, False{}, m, u)}
  +v5 = {high(keep, u, ke, u5) : S.Control.is(u, 5, 0)}
  En.to.at(P, C, T, G, z, s, Con{x, rest}, zc, u, B.Says.wants{}, 1, e, +fx => takes.with(P, z, s, k, f, x, rest, zc, m, u, fi, pl, le, es, at, fx, v5, i, h, go))

# The first call
# --------------

# THE PROGRAM IS AT ITS CALL, on the way and in the real lane
def Arrival(+z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Type:
  Sigma<Maybe<&2, Fl.Val>, f => Sigma<Dp.Bytes(), x => Sigma<Tr.Acts(), as => Sigma<Bool, last => Sigma<Mm.Buffers, m =>
    Gc.And(Lk.Closes(St.Seg.first{f, x}, z, s, n, keep, B.Says.has{}, xs, zc, u, as, last, m), Gc.And(S.Control.is(u, 0, 0), Gc.And({N.Enters(X.Fixed.g(z), zc) == True{} : Bool}, Gc.And(N.Counted(m), Gc.And(B.Regs.there(m), B.Short.exact(X.Fixed.two(z), m)))))) & B.Arrives(X.Fixed.g(z), X.Fixed.x(z), s, zc, m)>>>>>

def puts.of(+two: Nat, +cap: U32, +m: Mm.Buffers, +w: Mm.Buffers, h: Gi.Host(two, cap, m, w)) -> N.Break.puts(m, w, two):
  ((p, _), _) = h
  p

def status.more(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +y: U32, +d: Mm.Buffer, h: Bg.More(two, Ds.Base(), m, u, y, d)) -> S.Control.is(u, 0, 0):
  (_, (+bd, (+ho, _))) = h
  Ds.status.same(two, False{}, False{}, Ds.Base(), Gw.Way(m, y, d), u, 0, An.zero.host(two, m, Gw.Way(m, y, d), puts.of(two, Bg.Most(), m, Gw.Way(m, y, d), ho)), bd)

def status(+z: X.Fixed, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +e: S.Control.is(m, 0, 0), b: Lk.Beside(z, keep, last, m, u)) -> S.Control.is(u, 0, 0):
  match b:
    case Inl{Tuple{_, Inl{+bd}}}:
      Ds.status.same(St.Two(z), keep, last, Ds.Base(), m, u, 0, e, bd)
    case Inl{Tuple{_, Inr{Tuple{_, Tuple{+y, Tuple{+d, mo}}}}}}:
      status.more(St.Two(z), m, u, y, d, mo)
    case Inr{Tuple{_, Tuple{+s6, _}}}:
      Empty.absurd(S.Control.is(u, 0, 0), Cl.ne(0, 6, Cl.one(m, 0, 0, 6, e, s6), {==}, {==}))

def Arrived(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +zc: S.Cpu, +m: Mm.Buffers) -> Type:
  S.Control.is(m, 0, 0) & B.Arrives(g, fx, s, zc, m)

def arrives.status(g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +zc: S.Cpu, +m: Mm.Buffers, h: B.Arrives(g, fx, s, zc, m)) -> Arrived(g, fx, s, zc, m):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+c, Tuple{a, Tuple{b, Tuple{d, Tuple{+e, f}}}}}:
      (e, (c, (a, (b, (d, (e, f))))))

def first.to(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +last: Bool, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +zc: S.Cpu, +as: Tr.Acts(), +m: Mm.Buffers, +u: Mm.Buffers, +es: {s == X.Start(f, x) : Fl.Step}, +cl: Lk.Closes(St.Seg.first{f, x}, z, s, n, keep, B.Says.has{}, xs, zc, u, as, last, m), +b: Lk.Beside(z, keep, last, m, u),
  +en: Gc.And({N.Enters(X.Fixed.g(z), zc) == True{} : Bool}, Gc.And(N.Counted(m), Gc.And(B.Regs.there(m), B.Short.exact(X.Fixed.two(z), m)))), h: Arrived(X.Fixed.g(z), X.Fixed.x(z), X.Start(f, x), zc, m), c: Arrival(z, s, n, keep, xs, zc, u) -> C) -> En.To(P, C, T, G, z, s, xs, zc, u, B.Says.has{}):
  (+e, a) = h
  +eu = {status(z, keep, last, m, u, e, b) : S.Control.is(u, 0, 0)}
  En.to.at(P, C, T, G, z, s, xs, zc, u, B.Says.has{}, 0, eu, Inl{c((f, (x, (as, (last, (m, ((cl, (eu, en)), (%Equal.sym(Fl.Step, s, X.Start(f, x), es) : B.Arrives(X.Fixed.g(z), X.Fixed.x(z), _, zc, m); a))))))))})

def stuck(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +keep: Bool, +last: Bool, +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +st: N.Stuck(X.Fixed.g(z), s), d: En.Side(St.Two(z), 6, keep, last, m, u)) -> En.To(P, C, T, G, z, s, xs, zc, u, B.Says.has{}):
  (_, (+e, _)) = d
  En.to.at(P, C, T, G, z, s, xs, zc, u, B.Says.has{}, 6, e, st)

# LEMMA
def first.end(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +last: Bool, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +zc: S.Cpu, +as: Tr.Acts(), +m: Mm.Buffers, +u: Mm.Buffers, +es: {s == X.Start(f, x) : Fl.Step}, +cl: Lk.Closes(St.Seg.first{f, x}, z, s, n, keep, B.Says.has{}, xs, zc, u, as, last, m), +b: Lk.Beside(z, keep, last, m, u),
  h: Dp.First.goal(z, f, x, zc, m), c: Arrival(z, s, n, keep, xs, zc, u) -> C) -> En.To(P, C, T, G, z, s, xs, zc, u, B.Says.has{}):
  match h:
    case Inl{Inl{Tuple{+e, +fr}}}:
      En.short(P, C, T, G, z, s, keep, last, B.Says.has{}, xs, zc, m, u, fr, En.side(keep, last, z, 5, m, u, e, {==}, b))
    case Inl{Inr{Tuple{+e, +st}}}:
      stuck(P, C, T, G, z, s, keep, last, xs, zc, m, u, (%Equal.sym(Fl.Step, s, X.Start(f, x), es) : N.Stuck(X.Fixed.g(z), _); st), En.side(keep, last, z, 6, m, u, e, {==}, b))
    case Inr{Tuple{+en, a}}:
      first.to(P, C, T, G, z, s, n, keep, last, f, x, xs, zc, as, m, u, es, cl, b, en, arrives.status(X.Fixed.g(z), X.Fixed.x(z), X.Start(f, x), zc, m, a), c)

# All ends
# --------

def takes.goal(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +last: Bool, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +rest: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +t0: Nat, +fe: St.Few(St.Seg.takes{f, x}, z, Con{x, rest}, keep, last, t0, 1n+k), +es: {s == X.Start(f, x) : Fl.Step}, +at: L.Turn.at(z, X.Start(f, x), rest),
  +u5: High(keep, u), +b: Lk.Beside(z, keep, last, m, u), h: Dp.Takes.goal(z, f, x, zc, m), go: En.Goes(P, z, s, k)) -> En.To(P, C, T, G, z, s, Con{x, rest}, zc, u, B.Says.wants{}):
  match h:
    case Inl{Tuple{+e, +fr}}:
      En.short(P, C, T, G, z, s, keep, last, B.Says.wants{}, Con{x, rest}, zc, m, u, fr, En.side(keep, last, z, 5, m, u, e, {==}, b))
    case Inr{Tuple{+e, +t}}:
      +d = {En.side(keep, last, z, 1, m, u, e, {==}, b) : En.Side(St.Two(z), 1, keep, last, m, u)}
      takes.end(P, C, T, G, z, s, k, keep, last, f, x, rest, zc, m, u, fi, pl, En.left.side(St.Seg.takes{f, x}, z, Con{x, rest}, St.Two(z), 1, keep, last, m, u, t0, k, d, fe), es, at, u5, t, d, go)

def asks.goal(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +last: Bool, +f: Maybe<&2, Fl.Val>, +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +t0: Nat, +fe: St.Few(St.Seg.asks{f}, z, xs, keep, last, t0, 1n+k), +co: Dx.Comes(z, s, f, xs),
  +u5: High(keep, u), +b: Lk.Beside(z, keep, last, m, u), h: Dp.Asks.goal(z, f, zc, m), go: En.Goes(P, z, s, k)) -> En.To(P, C, T, G, z, s, xs, zc, u, B.Says.wants{}):
  ((+e, +a3), g) = h
  +d = {En.side(keep, last, z, 1, m, u, e, {==}, b) : En.Side(St.Two(z), 1, keep, last, m, u)}
  asks.end(P, C, T, G, z, s, k, keep, last, f, xs, zc, m, u, fi, pl, En.left.side(St.Seg.asks{f}, z, xs, St.Two(z), 1, keep, last, m, u, t0, k, d, fe), co, u5, a3, g, d, go)

def end.of(p: St.Seg, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +last: Bool, +o: B.Says, +xs: X.Bs(), +d: S.Cpu, +v: Mm.Buffers, +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +m: Mm.Buffers, +fi: X.Fixed.fine(z), +u5: High(keep, u), +pl: S.Placed(zc), +b: Lk.Beside(z, keep, last, m, u),
  fe: St.Few(p, z, xs, keep, last, Wy.Turns(as), 1n+k), cl: Lk.Closes(p, z, s, 1n+k, keep, o, xs, zc, u, as, last, m), st: St.Start(p, z, s, o, xs, d, v), h: St.Goal(p, z, zc, m), go: En.Goes(P, z, s, k), c: Arrival(z, s, 1n+k, keep, xs, zc, u) -> C) -> En.To(P, C, T, G, z, s, xs, zc, u, o):
  match p fe cl st h:
    case St.Seg.said{+r} +fe0 _ Tuple{+eo, Tuple{+af, _}} h0:
      %Equal.sym(B.Says, o, B.Says.gives{Fs.Val.turn(r)}, eo) : En.To(P, C, T, G, z, s, xs, zc, u, _)
      En.said.end(P, C, T, G, z, s, k, keep, last, r, xs, zc, m, u, fi, pl, Wy.Turns(as), fe0, af, b, h0, go)
    case St.Seg.asks{+f} +fe0 _ Tuple{+eo, Tuple{+co, _}} h0:
      %Equal.sym(B.Says, o, B.Says.wants{}, eo) : En.To(P, C, T, G, z, s, xs, zc, u, _)
      asks.goal(P, C, T, G, z, s, k, keep, last, f, xs, zc, m, u, fi, pl, Wy.Turns(as), fe0, co, u5, b, h0, go)
    case St.Seg.takes{+f, +x} +fe0 _ Tuple{+eo, Tuple{+rest, Tuple{+ex, Tuple{+es, Tuple{+at, _}}}}} h0:
      %Equal.sym(B.Says, o, B.Says.wants{}, eo) : En.To(P, C, T, G, z, s, xs, zc, u, _)
      %Equal.sym(X.Bs(), xs, Con{x, rest}, ex) : En.To(P, C, T, G, z, s, _, zc, u, B.Says.wants{})
      takes.goal(P, C, T, G, z, s, k, keep, last, f, x, rest, zc, m, u, fi, pl, Wy.Turns(as), (%ex : St.Few(St.Seg.takes{f, x}, z, _, keep, last, Wy.Turns(as), 1n+k); fe0), es, at, u5, b, h0, go)
    case St.Seg.first{+f, +x} _ +cl0 Tuple{+eo, Tuple{+es, _}} h0:
      %Equal.sym(B.Says, o, B.Says.has{}, eo) : En.To(P, C, T, G, z, s, xs, zc, u, _)
      first.end(P, C, T, G, z, s, 1n+k, keep, last, f, x, xs, zc, as, m, u, es, (%eo : Lk.Closes(St.Seg.first{f, x}, z, s, 1n+k, keep, _, xs, zc, u, as, last, m); cl0), b, h0, c)

def end.by(+p: St.Seg, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +last: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +m: Mm.Buffers, +fi: X.Fixed.fine(z), +u5: High(keep, u), +cl: Lk.Closes(p, z, s, 1n+k, keep, o, xs, zc, u, as, last, m),
  e: Lk.Closes(p, z, s, 1n+k, keep, o, xs, zc, u, as, last, m), h: St.Goal(p, z, zc, m), go: En.Goes(P, z, s, k), c: Arrival(z, s, 1n+k, keep, xs, zc, u) -> C) -> En.To(P, C, T, G, z, s, xs, zc, u, o):
  ((((+d, (+v, (+st, _))), (_, (+pl, _))), +fe), +b) = e
  end.of(p, P, C, T, G, z, s, k, keep, last, o, xs, d, v, zc, u, as, m, fi, u5, pl, b, fe, cl, st, h, go, c)

# LEMMA
def end(+p: St.Seg, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +u5: High(keep, u), h: Lk.End(p, z, s, 1n+k, keep, o, xs, zc, u), go: En.Goes(P, z, s, k), c: Arrival(z, s, 1n+k, keep, xs, zc, u) -> C) -> En.To(P, C, T, G, z, s, xs, zc, u, o):
  (+as, (+last, (+m, (+cl, g)))) = h
  end.by(p, P, C, T, G, z, s, k, keep, last, o, xs, zc, u, as, m, fi, u5, cl, cl, g, go, c)
