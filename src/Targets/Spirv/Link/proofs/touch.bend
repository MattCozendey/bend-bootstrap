import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/operand_memory.bend as Om
import ../../Machine/proofs/op_memory.bend as Mo
import ../../Code/impl.bend as Cd
import ./state.bend as St
import ./refs.bend as Rf
import ./frames.bend as Fr
import ./writes.bend as Wr
import ../../Machine/proofs/turn_memory.bend as Mt
import ./rel.bend as Re
import ./exp.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Native/proofs/checked_plain.bend as Cp
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/words.bend as Mw
import ../../../shared/word.bend as Wo
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/quiet.bend as Qu
import ../../Model/shared/memory.bend as Mm
import ./ruled_ops.bend as Qo

# The words of the memory that a turn touches, as words of Native
# ================================================================
#
# A word of Native is two halves in the buffer 1. The machine side (../../Machine/proofs/may_memory.bend) asks of each half whether the rule allows the word of which it is a half.

def fits.of(+k: Nat, +h: {N.fits(Nms.n31(), k) == True{} : Bool}) -> {N.fits(Nms.n32(), k) == True{} : Bool}:
  Nu.small(Nms.n31(), k, {==}, h)

# the word of the half n
def word.u(+n: Nat, +h: {N.fits(Nms.n32(), n) == True{} : Bool}) -> {Mz.Word.of(Gr.U(n)) == N.to(Nms.n32(), N.from(Nms.n32(), Q.half(n))) : Nat}:
  +e : {U32.shrn(U32.from_nat(n), 1n) == U32.from_nat(Q.half(n)) : U32} = U321.shrn(1n, n, h)
  %N.u32.from(n) : {Mz.Word.of(_) == N.to(Nms.n32(), N.from(Nms.n32(), Q.half(n))) : Nat}
  %Equal.sym(U32, U32.shrn(U32.from_nat(n), 1n), U32.from_nat(Q.half(n)), e) : {U32.to_nat(_) == N.to(Nms.n32(), N.from(Nms.n32(), Q.half(n))) : Nat}
  %Equal.sym(U32, U32.from_nat(Q.half(n)), Gr.U(Q.half(n)), N.u32.from(Q.half(n))) : {U32.to_nat(_) == N.to(Nms.n32(), N.from(Nms.n32(), Q.half(n))) : Nat}
  {==}

def word.bit(+b: Bool, +k: Nat, +h: {N.fits(Nms.n31(), k) == True{} : Bool}) -> {Mz.Word.of(Gr.U(Q.bit(b, k))) == k : Nat}:
  Equal.trans(Nat, Mz.Word.of(Gr.U(Q.bit(b, k))), N.to(Nms.n32(), N.from(Nms.n32(), Q.half(Q.bit(b, k)))), k, word.u(Q.bit(b, k), Q.fits.bit(b, k, Nms.n31(), h)),
    (%Equal.sym(Nat, Q.half(Q.bit(b, k)), k, Q.bit.half(b, k)) : {N.to(Nms.n32(), N.from(Nms.n32(), _)) == k : Nat}; N.fits.eq(Nms.n32(), k, fits.of(k, h))))

def lo(+k: Nat, +h: {N.fits(Nms.n31(), k) == True{} : Bool}) -> {Mz.Word.of(St.At(k)) == k : Nat}:
  %Equal.sym(U32, St.At(k), Gr.U(Nat.double(k)), St.at.u(k)) : {Mz.Word.of(_) == k : Nat}
  word.bit(False{}, k, h)

def hi(+k: Nat, +h: {N.fits(Nms.n31(), k) == True{} : Bool}) -> {Mz.Word.of(U32.add(St.At(k), 1)) == k : Nat}:
  %Equal.sym(U32, U32.add(St.At(k), 1), Gr.U(1n+Nat.double(k)), St.at.next.u(k)) : {Mz.Word.of(_) == k : Nat}
  word.bit(True{}, k, h)

# both halves of a word that may be loaded, and stored
def loads(+zo: Ck.Rule, +k: Nat, +h: {N.fits(Nms.n31(), k) == True{} : Bool}, +o: {Ck.Ok(zo, k) == True{} : Bool}) -> Mz.Yes(Mo.Pair.ok(zo, St.At(k))):
  K.and.i(Om.Half.ok(zo, St.At(k)), Om.Half.ok(zo, U32.add(St.At(k), 1)),
    (%Equal.sym(Nat, Mz.Word.of(St.At(k)), k, lo(k, h)) : {Ck.Ok(zo, _) == True{} : Bool}; o),
    (%Equal.sym(Nat, Mz.Word.of(U32.add(St.At(k), 1)), k, hi(k, h)) : {Ck.Ok(zo, _) == True{} : Bool}; o))

def stores(+zo: Ck.Rule, +k: Nat, +h: {N.fits(Nms.n31(), k) == True{} : Bool}, +o: {Ck.Put.ok(zo, k) == True{} : Bool}) -> Mz.Yes(Mo.Pair.put(zo, St.At(k))):
  K.and.i(Mo.Half.put(zo, St.At(k)), Mo.Half.put(zo, U32.add(St.At(k), 1)),
    (%Equal.sym(Nat, Mz.Word.of(St.At(k)), k, lo(k, h)) : {Ck.Put.ok(zo, _) == True{} : Bool}; o),
    (%Equal.sym(Nat, Mz.Word.of(U32.add(St.At(k), 1)), k, hi(k, h)) : {Ck.Put.ok(zo, _) == True{} : Bool}; o))

# the byte rem of the word a
def eighth(+b0: Bool, +b1: Bool, +b2: Bool, +a: Nat) -> {Q.half(Q.half(Q.half(Q.bit(b0, Q.bit(b1, Q.bit(b2, a)))))) == a : Nat}:
  %Equal.sym(Nat, Q.half(Q.bit(b0, Q.bit(b1, Q.bit(b2, a)))), Q.bit(b1, Q.bit(b2, a)), Q.bit.half(b0, Q.bit(b1, Q.bit(b2, a)))) : {Q.half(Q.half(_)) == a : Nat}
  %Equal.sym(Nat, Q.half(Q.bit(b1, Q.bit(b2, a))), Q.bit(b2, a), Q.bit.half(b1, Q.bit(b2, a))) : {Q.half(_) == a : Nat}
  Q.bit.half(b2, a)

def below.zero(p: Nat, h: {Nat.is_lt(p, 0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match p h:
    case 0n g:
      g
    case 1n+_ g:
      g

def eighth.of(rem: Nat, +a: Nat, h: {Nat.is_lt(rem, 8n) == True{} : Bool}) -> {Q.half(Q.half(Q.half(Nat.add(rem, Q.times2(3n, a))))) == a : Nat}:
  match rem h:
    case 0n _:
      eighth(False{}, False{}, False{}, a)
    case 1n _:
      eighth(True{}, False{}, False{}, a)
    case 2n _:
      eighth(False{}, True{}, False{}, a)
    case 3n _:
      eighth(True{}, True{}, False{}, a)
    case 4n _:
      eighth(False{}, False{}, True{}, a)
    case 5n _:
      eighth(True{}, False{}, True{}, a)
    case 6n _:
      eighth(False{}, True{}, True{}, a)
    case 7n _:
      eighth(True{}, True{}, True{}, a)
    case 8n++p +g:
      K.ff({Q.half(Q.half(Q.half(Nat.add(8n+p, Q.times2(3n, a))))) == a : Nat}, below.zero(p, g))

# the half that holds a byte is one of its word
def byte(+a: Nat, +rem: Nat, +l: {Nat.is_lt(rem, 8n) == True{} : Bool}, +h: {N.fits(Nms.n32(), Nat.add(Q.times2(3n, a), rem)) == True{} : Bool}, +g: {N.fits(Nms.n32(), a) == True{} : Bool}) -> {Mz.Word.of(O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n)) == a : Nat}:
  +n = Nat.add(Q.times2(3n, a), rem)
  +h2 : {N.fits(Nms.n32(), Q.half(n)) == True{} : Bool} = Q.half.fits(n, Nms.n31(), h)
  +h4 : {N.fits(Nms.n32(), Q.half(Q.half(n))) == True{} : Bool} = Q.half.fits(Q.half(n), Nms.n31(), h2)
  %Equal.sym(U32, O.Right(Gr.U(n), 2n), Gr.U(Q.half(Q.half(n))), Nu.right(2n, n, h)) : {Mz.Word.of(_) == a : Nat}
  Equal.trans(Nat, Mz.Word.of(Gr.U(Q.half(Q.half(n)))), N.to(Nms.n32(), N.from(Nms.n32(), Q.half(Q.half(Q.half(n))))), a, word.u(Q.half(Q.half(n)), h4),
    (%K.add.comm(rem, Q.times2(3n, a)) : {N.to(Nms.n32(), N.from(Nms.n32(), Q.half(Q.half(Q.half(_))))) == a : Nat};
     %Equal.sym(Nat, Q.half(Q.half(Q.half(Nat.add(rem, Q.times2(3n, a))))), a, eighth.of(rem, a, l)) : {N.to(Nms.n32(), N.from(Nms.n32(), _)) == a : Nat};
     N.fits.eq(Nms.n32(), a, g)))

def fits.rem(rem: Nat, +a: Nat, +h: {N.fits(Nms.n29(), a) == True{} : Bool}, l: {Nat.is_lt(rem, 8n) == True{} : Bool}) -> {N.fits(Nms.n32(), Nat.add(rem, Q.times2(3n, a))) == True{} : Bool}:
  match rem l:
    case 0n _:
      Q.fits.bit(False{}, Q.bit(False{}, Q.bit(False{}, a)), Nms.n31(), Q.fits.bit(False{}, Q.bit(False{}, a), Nms.n30(), Q.fits.bit(False{}, a, Nms.n29(), h)))
    case 1n _:
      Q.fits.bit(True{}, Q.bit(False{}, Q.bit(False{}, a)), Nms.n31(), Q.fits.bit(False{}, Q.bit(False{}, a), Nms.n30(), Q.fits.bit(False{}, a, Nms.n29(), h)))
    case 2n _:
      Q.fits.bit(False{}, Q.bit(True{}, Q.bit(False{}, a)), Nms.n31(), Q.fits.bit(True{}, Q.bit(False{}, a), Nms.n30(), Q.fits.bit(False{}, a, Nms.n29(), h)))
    case 3n _:
      Q.fits.bit(True{}, Q.bit(True{}, Q.bit(False{}, a)), Nms.n31(), Q.fits.bit(True{}, Q.bit(False{}, a), Nms.n30(), Q.fits.bit(False{}, a, Nms.n29(), h)))
    case 4n _:
      Q.fits.bit(False{}, Q.bit(False{}, Q.bit(True{}, a)), Nms.n31(), Q.fits.bit(False{}, Q.bit(True{}, a), Nms.n30(), Q.fits.bit(True{}, a, Nms.n29(), h)))
    case 5n _:
      Q.fits.bit(True{}, Q.bit(False{}, Q.bit(True{}, a)), Nms.n31(), Q.fits.bit(False{}, Q.bit(True{}, a), Nms.n30(), Q.fits.bit(True{}, a, Nms.n29(), h)))
    case 6n _:
      Q.fits.bit(False{}, Q.bit(True{}, Q.bit(True{}, a)), Nms.n31(), Q.fits.bit(True{}, Q.bit(True{}, a), Nms.n30(), Q.fits.bit(True{}, a, Nms.n29(), h)))
    case 7n _:
      Q.fits.bit(True{}, Q.bit(True{}, Q.bit(True{}, a)), Nms.n31(), Q.fits.bit(True{}, Q.bit(True{}, a), Nms.n30(), Q.fits.bit(True{}, a, Nms.n29(), h)))
    case 8n++p +g:
      K.ff({N.fits(Nms.n32(), Nat.add(8n+p, Q.times2(3n, a))) == True{} : Bool}, below.zero(p, g))

# What the run of Native that keeps a rule says
# ---------------------------------------------

def Mu() -> Data:
  Maybe<&2, Nt.Wd>

def Wds() -> Data:
  List<&2, Nt.Wd>

def picked(b: Bool, +x: Mu(), +w: Nt.Wd, h: {Bool.pick(Mu(), b, x, None{}) == Some{w} : Mu()}) -> K.P2({b == True{} : Bool}, {x == Some{w} : Mu()}):
  match b h:
    case True{} g:
      ({==}, g)
    case False{} g:
      K.none.some(Nt.Wd, K.P2({False{} == True{} : Bool}, {x == Some{w} : Mu()}), w, g)

def load.split(+zo: Ck.Rule, +ws: Wds(), +pg: Nat, +xw: Nt.Wd, +i: Nat, +w: Nt.Wd, h: {Ck.Mem.load(zo, ws, pg, xw, i) == Some{w} : Mu()}) -> K.P2({Ck.Ok(zo, Ck.Adr(xw, i)) == True{} : Bool}, {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Mu()}):
  picked(Ck.Ok(zo, Ck.Adr(xw, i)), Nt.Mem.load(ws, pg, xw, i), w, h)

def load.plain(+zo: Ck.Rule, +ws: Wds(), +pg: Nat, +xw: Nt.Wd, +i: Nat, +w: Nt.Wd, h: {Ck.Mem.load(zo, ws, pg, xw, i) == Some{w} : Mu()}) -> {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Mu()}:
  K.p2.snd({Ck.Ok(zo, Ck.Adr(xw, i)) == True{} : Bool}, {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Mu()}, load.split(zo, ws, pg, xw, i, w, h))

def field.plain(+zo: Ck.Rule, +ok: Bool, +ws: Wds(), +pg: Nat, +xw: Nt.Wd, +i: Nat, +w: Nt.Wd, +h: {Ck.Exp.field.if(zo, ok, ws, pg, xw, i) == Some{w} : Mu()}) -> {Nt.Exp.field.if(ok, ws, pg, xw, i) == Some{w} : Mu()}:
  Cp.use(Nt.Wd, Ck.Exp.field.if(zo, ok, ws, pg, xw, i), Nt.Exp.field.if(ok, ws, pg, xw, i), w, Cp.field.if(ok, xw, zo, ws, pg, i), h)

def byte.plain(+zo: Ck.Rule, +ws: Wds(), +pg: Nat, +x: Mu(), +y: Mu(), +w: Nt.Wd, +h: {Ck.Exp.byte.run(zo, ws, pg, x, y) == Some{w} : Mu()}) -> {Nt.Exp.byte.run(ws, pg, x, y) == Some{w} : Mu()}:
  Cp.use(Nt.Wd, Ck.Exp.byte.run(zo, ws, pg, x, y), Nt.Exp.byte.run(ws, pg, x, y), w, Cp.byte.run(x, y, zo, ws, pg), h)

# an expression that has a value under the rule has it without the rule
def plain(+zo: Ck.Rule, +e: Nt.Exp, +vs: Wds(), +ws: Wds(), +gs: Wds(), +pg: Nat, +w: Nt.Wd, +h: {Ck.Exp.run(zo, e, vs, ws, gs, pg) == Some{w} : Mu()}) -> {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Mu()}:
  Cp.use(Nt.Wd, Ck.Exp.run(zo, e, vs, ws, gs, pg), Nt.Exp.run(e, vs, ws, gs, pg), w, Cp.exp(e, zo, vs, ws, gs, pg), h)

# Loads
# -----

# where the operand x and the place i in its cell say that the word is
def Place(+xl: U32, +i: Nat) -> U32:
  U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n))

def pair.at(+zo: Ck.Rule, +n: Re.Nums, +a: Nat, +i: Nat, +xl: U32, +e: {xl == Re.Number(n, Cd.Word32.k{Cd.Low8(a)}) : U32}, +f: {N.fits(Nms.n29(), Nat.add(i, a)) == True{} : Bool}, +o: {Ck.Ok(zo, Nat.add(i, a)) == True{} : Bool}) -> Mz.Yes(Mo.Pair.ok(zo, Place(xl, i))):
  +fa = N.fits.le(Nms.n29(), a, Nat.add(i, a), Li.le([i, a], [], Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==}), f)
  +el = {Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), e, Ex.number.k(n, Cd.Low8(a))) : {xl == Cd.Low8(a) : U32}}
  %Equal.sym(U32, xl, Cd.Low8(a), el) : Mz.Yes(Mo.Pair.ok(zo, Place(_, i)))
  %Equal.sym(U32, Place(Cd.Low8(a), i), St.At(Nat.add(a, i)), Rf.cell.addr(a, i, Dou.fits.times2(3n, Nms.n29(), a, fa))) : Mz.Yes(Mo.Pair.ok(zo, _))
  %K.add.comm(i, a) : Mz.Yes(Mo.Pair.ok(zo, St.At(_)))
  loads(zo, Nat.add(i, a), N.fits.le(Nms.n31(), Nat.add(i, a), Nat.add(i, a), K.le.refl(Nat.add(i, a)), N.fits.more(Nms.n29(), 2n, Nat.add(i, a), f)), o)

def pair.step(+zo: Ck.Rule, +n: Re.Nums, +ws: Wds(), +gs: Wds(), +pg: Nat, +cap: Nat, +oks: List<&2, Bool>, +m: Mm.Buffers, +a: Nat, +i: Nat, +w: Nt.Wd, +xl: U32, +e: {xl == Re.Number(n, Cd.Word32.k{Cd.Low8(a)}) : U32},
  his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m), h: K.P2({Nt.Mem.has(Nat.add(i, a), pg) == True{} : Bool}, {Nt.Mem.get(ws, Nat.add(i, a)) == w : Nt.Wd}), +o: {Ck.Ok(zo, Nat.add(i, a)) == True{} : Bool}) -> Mz.Yes(Mo.Pair.ok(zo, Place(xl, i))):
  (h0, _) = h
  pair.at(zo, n, a, i, xl, e, K.p2.fst({N.fits(Nms.n29(), Nat.add(i, a)) == True{} : Bool}, St.Has(n, Nt.Mem.get(ws, Nat.add(i, a)), m, 1, Nat.add(i, a)), Ex.mem.has.get(n, ws, gs, pg, cap, oks, m, Nat.add(i, a), h0, his)), o)

def pair(+zo: Ck.Rule, +n: Re.Nums, +ws: Wds(), +gs: Wds(), +pg: Nat, +cap: Nat, +oks: List<&2, Bool>, +m: Mm.Buffers, xw: Nt.Wd, +i: Nat, +w: Nt.Wd, +xl: U32, +xh: U32,
  rx: Re.Is(n, xw, xl, xh), hl: {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Mu()}, ho: {Ck.Ok(zo, Ck.Adr(xw, i)) == True{} : Bool}, his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m)) -> Mz.Yes(Mo.Pair.ok(zo, Place(xl, i))):
  Nv.wd.at.f2(0n, 15n, Mu(), xw, x => Nt.Mem.load(ws, pg, x, i), _ => None{},
    x => r => Re.Is(n, x, xl, xh) -> {r == Some{w} : Mu()} -> {Ck.Ok(zo, Ck.Adr(x, i)) == True{} : Bool} -> St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m) -> Mz.Yes(Mo.Pair.ok(zo, Place(xl, i))),
    _ => _ => bad => _ => _ => K.none.some(Nt.Wd, Mz.Yes(Mo.Pair.ok(zo, Place(xl, i))), w, bad), {==},
    +t => +d => +a => +u => h => got => ok => hs =>
      pair.step(zo, n, ws, gs, pg, cap, oks, m, a, i, w, xl, Re.whole.lo(n, Nt.Wd.ptr{t, d, a, u}, xl, xh, h), hs, Ex.mem.load.if.true(Nt.Mem.has(Nat.add(i, a), pg), ws, Nat.add(i, a), w, got), ok),
    +a => h => got => ok => hs =>
      pair.step(zo, n, ws, gs, pg, cap, oks, m, a, i, w, xl, Re.whole.lo(n, Nt.Wd.adr{a}, xl, xh, h), hs, Ex.mem.load.if.true(Nt.Mem.has(Nat.add(i, a), pg), ws, Nat.add(i, a), w, got), ok))(rx)(hl)(ho)(his)

def Loaded(+zo: Ck.Rule, +n: Re.Nums, +m: Mm.Buffers, +w: Nt.Wd, +xl: U32, +i: Nat) -> Data:
  Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), K.P2(O.Two(m, 1, Place(xl, i), wl, wh), Mz.Yes(Mo.Pair.ok(zo, Place(xl, i)))))>>

def loaded(+zo: Ck.Rule, +n: Re.Nums, +m: Mm.Buffers, +w: Nt.Wd, +xl: U32, +i: Nat, h: Ex.LoadBytes(n, m, w, xl, i), +p: Mz.Yes(Mo.Pair.ok(zo, Place(xl, i)))) -> Loaded(zo, n, m, w, xl, i):
  (+wl, (+wh, (r, t))) = h
  (wl, (wh, (r, (t, p))))

def load.of(+zo: Ck.Rule, +n: Re.Nums, +ws: Wds(), +gs: Wds(), +pg: Nat, +cap: Nat, +oks: List<&2, Bool>, +m: Mm.Buffers, +xw: Nt.Wd, +i: Nat, +w: Nt.Wd, +xl: U32, +xh: U32,
  +rx: Re.Is(n, xw, xl, xh), hl: K.P2({Ck.Ok(zo, Ck.Adr(xw, i)) == True{} : Bool}, {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Mu()}), +his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m)) -> Loaded(zo, n, m, w, xl, i):
  (o, +h) = hl
  loaded(zo, n, m, w, xl, i, Ex.mem.load.decode(n, ws, gs, pg, cap, oks, m, xw, i, w, xl, xh, rx, h, his), pair(zo, n, ws, gs, pg, cap, oks, m, xw, i, w, xl, xh, rx, h, o, his))

# LAW: a load that the rule allows gives the two halves of the word, and both may be read
def load.decode(+zo: Ck.Rule, +n: Re.Nums, +ws: Wds(), +gs: Wds(), +pg: Nat, +cap: Nat, +oks: List<&2, Bool>, +m: Mm.Buffers, +xw: Nt.Wd, +i: Nat, +w: Nt.Wd, +xl: U32, +xh: U32,
  +rx: Re.Is(n, xw, xl, xh), hl: {Ck.Mem.load(zo, ws, pg, xw, i) == Some{w} : Mu()}, +his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m)) -> Loaded(zo, n, m, w, xl, i):
  load.of(zo, n, ws, gs, pg, cap, oks, m, xw, i, w, xl, xh, rx, load.split(zo, ws, pg, xw, i, w, hl), his)

# the turn that loads the word
def load.seen(+ru: Qr.Rule, +x: Cd.Ref, +i: Nat, +xl: U32, +xh: U32, +nax: Ex.NotAny(x), +p: Mz.Yes(Mo.Pair.ok(Qr.Rule.zo(ru), Place(xl, i)))) -> Qo.Seen(ru, Ma.Op.load{}, x, Cd.Num(i), xl, xh, U32.from_nat(i), 0):
  +x1 => +x2 => +y1 => +y2 => vx => vy =>
    +ex = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, Ex.isval.eq(x, xl, xh, x1, x2, nax, vx))
    +ey = K.p2.fst({y1 == U32.from_nat(i) : U32}, {y2 == 0 : U32}, vy)
    +q : Mz.Yes(Mo.Pair.ok(Qr.Rule.zo(ru), U32.add(O.Right(x1, 2n), O.Left(y1, 1n)))) =
      (%Equal.sym(U32, x1, xl, ex) : Mz.Yes(Mo.Pair.ok(Qr.Rule.zo(ru), U32.add(O.Right(_, 2n), O.Left(y1, 1n))));
       %Equal.sym(U32, y1, U32.from_nat(i), ey) : Mz.Yes(Mo.Pair.ok(Qr.Rule.zo(ru), U32.add(O.Right(xl, 2n), O.Left(_, 1n)))); p)
    ({==}, +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +m => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm =>
      Mo.load(Qr.Rule.zo(ru), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, q))

# A byte
# ------

def raw.split(b: Bool, +x: Mu(), +rem: Nat, +w: Nt.Wd, h: {Nt.Raw.get(Bool.pick(Mu(), b, x, None{}), rem) == Some{w} : Mu()}) -> K.P2({b == True{} : Bool}, {Nt.Raw.get(x, rem) == Some{w} : Mu()}):
  match b h:
    case True{} g:
      ({==}, g)
    case False{} g:
      K.none.some(Nt.Wd, K.P2({False{} == True{} : Bool}, {Nt.Raw.get(x, rem) == Some{w} : Mu()}), w, g)

def ByteAt(+zo: Ck.Rule, +xl: U32, +yl: U32) -> Data:
  Mz.Yes(Om.Half.ok(zo, O.Right(U32.add(xl, yl), 2n)))

def half.at(+zo: Ck.Rule, +a: Nat, +rem: Nat, +xl: U32, +yl: U32, +e: {U32.add(xl, yl) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32}, +l: {Nat.is_lt(rem, 8n) == True{} : Bool}, +f: {N.fits(Nms.n29(), a) == True{} : Bool}, +o: {Ck.Ok(zo, a) == True{} : Bool}) -> ByteAt(zo, xl, yl):
  %Equal.sym(U32, U32.add(xl, yl), Gr.U(Nat.add(Q.times2(3n, a), rem)), e) : Mz.Yes(Om.Half.ok(zo, O.Right(_, 2n)))
  %Equal.sym(Nat, Mz.Word.of(O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n)), a, byte(a, rem, l, (%K.add.comm(rem, Q.times2(3n, a)) : {N.fits(Nms.n32(), _) == True{} : Bool}; fits.rem(rem, a, f, l)), Nu.small(Nms.n29(), a, {==}, f))) : {Ck.Ok(zo, _) == True{} : Bool}
  o

def half.of(+zo: Ck.Rule, p: Nt.Place, +b: Nat, +off: Nat, +w: Nt.Wd, +xl: U32, +yl: U32, +n: Re.Nums, +ws: Wds(), +gs: Wds(), +pg: Nat, +cap: Nat, +oks: List<&2, Bool>, +m: Mm.Buffers,
  +ep: {Nt.Place.of(off, b) == p : Nt.Place}, +exl: {xl == U32.shln(U32.from_nat(b), 3n) : U32}, +eyl: {yl == U32.from_nat(off) : U32},
  hb: {Ck.Mem.byte(zo, ws, pg, p) == Some{w} : Mu()}, his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m)) -> ByteAt(zo, xl, yl):
  match p ep hb:
    case Nt.Place{+a, +rem} ep0 hb0:
      +sp = Ex.place.of.spec(off, b)
      +hrem : {Nat.is_lt(rem, 8n) == True{} : Bool} =
        (%ep0 : {Nat.is_lt(Ex.Place.rem(_), 8n) == True{} : Bool};
         K.p2.fst({Nat.is_lt(Ex.Place.rem(Nt.Place.of(off, b)), 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, b), off) == Nat.add(Q.times2(3n, Ex.Place.a(Nt.Place.of(off, b))), Ex.Place.rem(Nt.Place.of(off, b))) : Nat}, sp))
      +es : {Nat.add(Q.times2(3n, b), off) == Nat.add(Q.times2(3n, a), rem) : Nat} =
        (%ep0 : {Nat.add(Q.times2(3n, b), off) == Nat.add(Q.times2(3n, Ex.Place.a(_)), Ex.Place.rem(_)) : Nat};
         K.p2.snd({Nat.is_lt(Ex.Place.rem(Nt.Place.of(off, b)), 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, b), off) == Nat.add(Q.times2(3n, Ex.Place.a(Nt.Place.of(off, b))), Ex.Place.rem(Nt.Place.of(off, b))) : Nat}, sp))
      +ea : {U32.add(xl, yl) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32} =
        (%Equal.sym(U32, xl, U32.shln(U32.from_nat(b), 3n), exl) : {U32.add(_, yl) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32};
         %Equal.sym(U32, yl, U32.from_nat(off), eyl) : {U32.add(U32.shln(U32.from_nat(b), 3n), _) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32};
         Ex.byte.addr.u32(b, off, a, rem, es))
      +hs = raw.split(Ck.Ok(zo, a), Nt.Mem.load(ws, pg, Nt.Wd.adr{a}, 0n), rem, w, hb0)
      +o = K.p2.fst({Ck.Ok(zo, a) == True{} : Bool}, {Nt.Raw.get(Nt.Mem.load(ws, pg, Nt.Wd.adr{a}, 0n), rem) == Some{w} : Mu()}, hs)
      +h1 = K.p2.snd({Ck.Ok(zo, a) == True{} : Bool}, {Nt.Raw.get(Nt.Mem.load(ws, pg, Nt.Wd.adr{a}, 0n), rem) == Some{w} : Mu()}, hs)
      +hit = K.p2.fst({Nt.Mem.has(a, pg) == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(ws, a)}, rem) == Some{w} : Mu()}, Ex.mem.byte.if.true(Nt.Mem.has(a, pg), ws, a, rem, w, h1))
      half.at(zo, a, rem, xl, yl, ea, hrem, K.p2.fst({N.fits(Nms.n29(), a) == True{} : Bool}, St.Has(n, Nt.Mem.get(ws, a), m, 1, a), Ex.mem.has.get(n, ws, gs, pg, cap, oks, m, a, hit, his)), o)

# what a byte that the rule allows gives, and its half may be read
def Byted(+zo: Ck.Rule, +n: Re.Nums, +m: Mm.Buffers, +w: Nt.Wd, +xl: U32, +yl: U32) -> Data:
  K.P2(ByteAt(zo, xl, yl), Sigma<&2, &2, U32, rl => Sigma<&2, &2, U32, rh => Sigma<&2, &2, U32, l =>
    K.P2(Re.Is(n, w, rl, rh),
      K.P2(F.At(m, 1, O.Right(U32.add(xl, yl), 2n), l),
        K.P2({U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(xl, yl), 3n))), 255) == rl : U32},
             {Wo.High(Wo.Kind.word(8n), 16) == rh : U32})))>>>)

def byte.decode(+zo: Ck.Rule, +p: Nt.Place, +b: Nat, +off: Nat, +w: Nt.Wd, +xl: U32, +yl: U32, +n: Re.Nums, +ws: Wds(), +gs: Wds(), +pg: Nat, +cap: Nat, +oks: List<&2, Bool>, +m: Mm.Buffers,
  +ep: {Nt.Place.of(off, b) == p : Nt.Place}, +exl: {xl == U32.shln(U32.from_nat(b), 3n) : U32}, +eyl: {yl == U32.from_nat(off) : U32},
  +hb: {Ck.Mem.byte(zo, ws, pg, p) == Some{w} : Mu()}, +his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m)) -> Byted(zo, n, m, w, xl, yl):
  (half.of(zo, p, b, off, w, xl, yl, n, ws, gs, pg, cap, oks, m, ep, exl, eyl, hb, his),
   Ex.mem.byte.decode.place(p, b, off, w, xl, yl, n, ws, gs, pg, cap, oks, m, ep, exl, eyl, Cp.use(Nt.Wd, Ck.Mem.byte(zo, ws, pg, p), Nt.Mem.byte(ws, pg, p), w, Cp.byte(p, zo, ws, pg), hb), his))

def byte.seen(+ru: Qr.Rule, +x: Cd.Ref, +y: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +nax: Ex.NotAny(x), +nay: Ex.NotAny(y), +p: ByteAt(Qr.Rule.zo(ru), xl, yl)) -> Qo.Seen(ru, Ma.Op.byte{}, x, y, xl, xh, yl, yh):
  +x1 => +x2 => +y1 => +y2 => vx => vy =>
    +ex = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, Ex.isval.eq(x, xl, xh, x1, x2, nax, vx))
    +ey = K.p2.fst({y1 == yl : U32}, {y2 == yh : U32}, Ex.isval.eq(y, yl, yh, y1, y2, nay, vy))
    +q : ByteAt(Qr.Rule.zo(ru), x1, y1) =
      (%Equal.sym(U32, x1, xl, ex) : ByteAt(Qr.Rule.zo(ru), _, y1); %Equal.sym(U32, y1, yl, ey) : ByteAt(Qr.Rule.zo(ru), xl, _); p)
    ({==}, +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +m => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm =>
      Mo.byte(Qr.Rule.zo(ru), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, q))

# Stores
# ------

# a word of which one byte may be stored may be loaded
def put.ok(zo: Ck.Rule, +x: Nat, h: {Ck.Byte.ok(zo, x) == True{} : Bool}) -> {Ck.Ok(zo, x) == True{} : Bool}:
  match zo h:
    case Ck.Rule{+lo, +seen, +off, +shut, +forks, +marks} +g0:
      +z = K.and.l(Ck.Past0(marks, x), Ck.Put.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x), g0)
      +g = {K.and.r(Ck.Past0(marks, x), Ck.Put.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x), g0) : {(Nat.is_le(lo, x) && (Bool.not(Ck.In(off, x)) && Bool.not(Ck.In(shut, x)))) == True{} : Bool}}
      +l = K.and.l(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)) && Bool.not(Ck.In(shut, x)), g)
      +r = K.and.l(Bool.not(Ck.In(off, x)), Bool.not(Ck.In(shut, x)), K.and.r(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)) && Bool.not(Ck.In(shut, x)), g))
      %Equal.sym(Bool, Nat.is_le(lo, x), True{}, l) : {(_ && (Ck.Past0(marks, x) && Bool.not(Ck.In(off, x)))) || Ck.In(seen, x) == True{} : Bool}
      %Equal.sym(Bool, Ck.Past0(marks, x), True{}, z) : {(True{} && (_ && Bool.not(Ck.In(off, x)))) || Ck.In(seen, x) == True{} : Bool}
      %Equal.sym(Bool, Bool.not(Ck.In(off, x)), True{}, r) : {(True{} && _) || Ck.In(seen, x) == True{} : Bool}
      {==}

# a word that the memory has
def fits.has(+w: Bool, +m: Mm.Buffers, +b: Nat, +pg: Nat, +hb: Li.Le(1n+b, Q.times2(13n, pg)), h: St.Counts(w, m, 1, Nms.n16(), pg)) -> {N.fits(Nms.n31(), b) == True{} : Bool}:
  (+q, (hle, (hlt, _))) = h
  +fq = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt))
  +hq : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle)))
  N.fits.more(Nms.n29(), 2n, b, N.fits.le(Nms.n29(), b, Q.times2(13n, q), Li.le([b, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hq, Unit{}), {==}), Dou.fits.times2(13n, Nms.n16(), q, fq)))

def store.mem(+zo: Ck.Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +i: Nat, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +b: Nat,
  +ea: {Place(x1, i) == St.At(b) : U32}, +f: {N.fits(Nms.n31(), b) == True{} : Bool}, +o: {Ck.Put.ok(zo, b) == True{} : Bool}) -> Qr.Mem(zo, 55, two, pc, fp, alt, sp, acc, e, U32.from_nat(i), x1, x2, y1, y2, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm =>
    Mo.store(zo, pc, fp, alt, sp, two, acc, e, U32.from_nat(i), x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm,
      (%Equal.sym(U32, Place(x1, i), St.At(b), ea) : Mz.Yes(Mo.Pair.put(zo, _)); stores(zo, b, f, o)))

# the half of the word b that has the byte
def half.pick(lo0: Bool, +zo: Ck.Rule, +b: Nat, +f: {N.fits(Nms.n31(), b) == True{} : Bool}) -> {Mz.Word.of(Bool.pick(U32, lo0, St.At(b), U32.add(St.At(b), 1))) == b : Nat}:
  match lo0:
    case True{}:
      lo(b, f)
    case False{}:
      hi(b, f)

def put.mem(+zo: Ck.Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +b: Nat, +is_lo: Bool,
  +ea: {O.Right(x1, 2n) == Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)) : U32}, +f: {N.fits(Nms.n31(), b) == True{} : Bool}, +o: {Ck.Byte.ok(zo, b) == True{} : Bool}) -> Qr.Mem(zo, 56, two, pc, fp, alt, sp, acc, e, 0, x1, x2, y1, y2, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm =>
    Mo.put(zo, pc, fp, alt, sp, two, acc, e, 0, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm,
      (%Equal.sym(U32, O.Right(x1, 2n), Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), ea) : Mz.Yes(Om.Half.ok(zo, _) && Mo.Half.put(zo, _));
       %Equal.sym(Nat, Mz.Word.of(Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1))), b, half.pick(is_lo, zo, b, f)) : {(Ck.Ok(zo, _) && Ck.Put.ok(zo, _)) == True{} : Bool};
       K.and.i(Ck.Ok(zo, b), Ck.Put.ok(zo, b), put.ok(zo, b, o), K.and.r(Ck.Rule.past0(zo, b), Ck.Put.ok(zo, b), o))))

def cell.mem(+zo: Ck.Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +i: Nat, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +h: U32, +b: Nat, +r: F.At(m, 0, 16, h),
  +ea: {Place(h, i) == St.At(b) : U32}, +f: {N.fits(Nms.n31(), b) == True{} : Bool}, +o: {Ck.Put.ok(zo, b) == True{} : Bool}) -> Qr.Mem(zo, 59, two, pc, fp, alt, sp, acc, e, U32.from_nat(i), x1, x2, y1, y2, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm =>
    Mo.cell(zo, pc, fp, alt, sp, two, acc, e, U32.from_nat(i), x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, h, r,
      (%Equal.sym(U32, Place(h, i), St.At(b), ea) : Mz.Yes(Mo.Pair.put(zo, _)); stores(zo, b, f, o)))

def add.three(+x: U32) -> {U32.add(U32.add(x, 2), 1) == U32.add(x, 3) : U32}:
  Gr.eq([], [x], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{2}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{3}}, {==})

def cell_two.mem(+zo: Ck.Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +i: Nat, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +h: U32, +b: Nat, +r: F.At(m, 0, 16, h),
  +ea: {Place(h, i) == St.At(b) : U32}, +ea2: {U32.add(Place(h, i), 2) == St.At(1n+b) : U32}, +f: {N.fits(Nms.n31(), b) == True{} : Bool}, +f2: {N.fits(Nms.n31(), 1n+b) == True{} : Bool},
  +o: {(Ck.Put.ok(zo, b) && Ck.Put.ok(zo, 1n+b)) == True{} : Bool}) -> Qr.Mem(zo, 60, two, pc, fp, alt, sp, acc, e, U32.from_nat(i), x1, x2, y1, y2, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm =>
    Mo.cell_two(zo, pc, fp, alt, sp, two, acc, e, U32.from_nat(i), x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, h, r,
      (%Equal.sym(U32, Place(h, i), St.At(b), ea) : Mz.Yes(Mo.Pair.put(zo, _)); stores(zo, b, f, K.and.l(Ck.Put.ok(zo, b), Ck.Put.ok(zo, 1n+b), o))),
      (%add.three(Place(h, i)) : Mz.Yes(Mo.Half.put(zo, U32.add(Place(h, i), 2)) && Mo.Half.put(zo, _));
       %Equal.sym(U32, U32.add(Place(h, i), 2), St.At(1n+b), ea2) : Mz.Yes(Mo.Half.put(zo, _) && Mo.Half.put(zo, U32.add(_, 1)));
       stores(zo, 1n+b, f2, K.and.r(Ck.Put.ok(zo, b), Ck.Put.ok(zo, 1n+b), o))))

# that turn is at no mark
def new.free(+zo: Ck.Rule, +two: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, i: Mt.Ins.got(zo, m, pc, fp, 49, e, d, xl, xh, yl, yh)) -> Qr.Free(two, m, pc):
  (+c, (_, (_, (_, (_, ((+ec, _), ((+en, _), _))))))) = i
  (Mk.other(m, pc, c, 49, ec, en, {==}), Mk.sure(m, U32.to_nat(two), pc, c, 49, ec, en, {==}))

# the turn that makes the cell
def new.fine(+ru: Qr.Rule, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers,
  +i: Mt.Ins(two, Qr.Rule.zo(ru), m, pc, fp, 49, e1, d1, x1, x2, y1, y2), h: Qr.Fine.end(ru, two, pc, fp, alt, sp, acc, m)) -> Qr.Fine(ru, two, pc, fp, alt, sp, acc, m):
  (Qr.fine.may(ru, 49, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, Mt.ins.got(two, Qr.Rule.zo(ru), m, pc, fp, 49, e1, d1, x1, x2, y1, y2, i), new.free(Qr.Rule.zo(ru), two, m, pc, fp, e1, d1, x1, x2, y1, y2, Mt.ins.got(two, Qr.Rule.zo(ru), m, pc, fp, 49, e1, d1, x1, x2, y1, y2, i)), Qr.hops.can(ru, two, pc, fp, alt, sp, acc, m, 49, e1, d1, x1, x2, y1, y2, Mt.ins.got(two, Qr.Rule.zo(ru), m, pc, fp, 49, e1, d1, x1, x2, y1, y2, i), Qr.hop.not(ru, 49, sp, {==})), Qr.still(Qr.Rule.zo(ru), 49, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, {==})), h)

# The words of a cell
# -------------------

def below.ne(p: Nat, j: Nat, l: Li.Le(1n+j, 1n+p), e: {Nat.is_eq(p, j) == False{} : Bool}) -> Li.Le(1n+j, p):
  match p j l e:
    case 0n 0n _ g:
      Equal.sym(Bool, True{}, False{}, g)
    case 0n 1n+_ g _:
      g
    case 1n++q 0n _ _:
      Li.le([q], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==})
    case 1n+q 1n+k g d:
      below.ne(q, k, g, d)

def puts.at.if(b: Bool, +zo: Ck.Rule, +a: Nat, +p: Nat, +j: Nat, +e: {Nat.is_eq(p, j) == b : Bool}, +l: Li.Le(1n+j, 1n+p), +h: {(Ck.Put.ok(zo, Nat.add(p, a)) && Ck.Puts.ok(zo, a, p)) == True{} : Bool},
  f: Li.Le(1n+j, p) -> {Ck.Put.ok(zo, Nat.add(j, a)) == True{} : Bool}) -> {Ck.Put.ok(zo, Nat.add(j, a)) == True{} : Bool}:
  match b:
    case True{}:
      %K.eq.nat(p, j, e) : {Ck.Put.ok(zo, Nat.add(_, a)) == True{} : Bool}
      K.and.l(Ck.Put.ok(zo, Nat.add(p, a)), Ck.Puts.ok(zo, a, p), h)
    case False{}:
      f(below.ne(p, j, l, e))

# the word j of a cell of n words
def puts.at(+zo: Ck.Rule, +a: Nat, n: Nat, +j: Nat, +l: Li.Le(1n+j, n), +h: {Ck.Puts.ok(zo, a, n) == True{} : Bool}) -> {Ck.Put.ok(zo, Nat.add(j, a)) == True{} : Bool}:
  match n l h:
    case 0n g _:
      K.ff({Ck.Put.ok(zo, Nat.add(j, a)) == True{} : Bool}, below.zero(j, K.le.lt(j, 0n, g)))
    case 1n++p +l0 +h0:
      puts.at.if(Nat.is_eq(p, j), zo, a, p, j, {==}, l0, h0, l1 => puts.at(zo, a, p, j, l1, K.and.r(Ck.Put.ok(zo, Nat.add(p, a)), Ck.Puts.ok(zo, a, p), h0)))

# two words of the fields that are left, and the fields after them
def puts.two(+zo: Ck.Rule, +a: Nat, +r: Nat, +i: Nat, +h: {Ck.Puts.ok(zo, a, 2n+Nat.add(r, i)) == True{} : Bool}) -> {(Ck.Put.ok(zo, Nat.add(i, a)) && Ck.Put.ok(zo, 1n+Nat.add(i, a))) == True{} : Bool}:
  K.and.i(Ck.Put.ok(zo, Nat.add(i, a)), Ck.Put.ok(zo, 1n+Nat.add(i, a)),
    puts.at(zo, a, 2n+Nat.add(r, i), i, Li.le([r, i], [], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}), h),
    puts.at(zo, a, 2n+Nat.add(r, i), 1n+i, Li.le([r, i], [], Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}), h))

def puts.move(+zo: Ck.Rule, +a: Nat, +r: Nat, +i: Nat, h: {Ck.Puts.ok(zo, a, 2n+Nat.add(r, i)) == True{} : Bool}) -> {Ck.Puts.ok(zo, a, Nat.add(r, 2n+i)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(r, 2n+i), 1n+Nat.add(r, 1n+i), K.add.succ(r, 1n+i)) : {Ck.Puts.ok(zo, a, _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(r, 1n+i), 1n+Nat.add(r, i), K.add.succ(r, i)) : {Ck.Puts.ok(zo, a, 1n+_) == True{} : Bool}
  h

def puts.all(+zo: Ck.Rule, +a: Nat, +r: Nat, h: {Ck.Puts.ok(zo, a, r) == True{} : Bool}) -> {Ck.Puts.ok(zo, a, Nat.add(r, 0n)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : {Ck.Puts.ok(zo, a, _) == True{} : Bool}
  h
