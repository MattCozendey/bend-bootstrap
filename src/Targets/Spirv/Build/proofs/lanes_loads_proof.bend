# lanes: the words of the call that goes on after the way back, the proof (lanes_loads.bend)
# =========================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as Fe
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as St
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/values.bend as V
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/control.bend as Ct
import ../../Link/proofs/may_slots.bend as Ms
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/turn_border.bend as Tb
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_loads.bend as Lo
import ./lanes_ticks.bend as Ti
import ./lanes_home.bend as Hm
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/order_inc.bend as Oi
import ./lanes_loads_turns.bend as Lt

# The words of the memory
# -----------------------

def word.if(k: Nat, i: Nat, +nn: Lr.Nums, +m: H.Mem(), +b: Nat, +v: Mm.Buffers, h: Ls.Words(Hp.Mem.words(k, m, b), nn, v, 1, b), lt: Gc.Le(1n+i, k)) -> Ls.Has(nn, Nt.Mem.get(m, Nat.add(i, b)), v, 1, Nat.add(i, b)):
  match k i h:
    case 0n i0 _:
      K.ff(Ls.Has(nn, Nt.Mem.get(m, Nat.add(i0, b)), v, 1, Nat.add(i0, b)), lt)
    case 1n+_ 0n Tuple{x, _}:
      x
    case 1n+k0 1n+(+j) Tuple{_, more}:
      %K.add.succ(j, b) : Ls.Has(nn, Nt.Mem.get(m, _), v, 1, _)
      word.if(k0, j, nn, m, 1n+b, v, more, lt)

def len(i: Nat, +m: H.Mem(), +a: Nat) -> {Nv.Wds.length(Hp.Mem.words(i, m, a)) == i : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(Hp.Mem.words(j, m, 1n+a)), j, len(j, m, 1n+a))

def snoc(i: Nat, +m: H.Mem(), +a: Nat) -> {Nt.Wds.snoc(Hp.Mem.words(i, m, a), Nt.Mem.get(m, Nat.add(i, a))) == Hp.Mem.words(1n+i, m, a) : H.Mem()}:
  match i:
    case 0n:
      {==}
    case 1n+(+j):
      %K.add.succ(j, a) : {Con{Nt.Mem.get(m, a), Nt.Wds.snoc(Hp.Mem.words(j, m, 1n+a), Nt.Mem.get(m, _))} == Hp.Mem.words(2n+j, m, a) : H.Mem()}
      Equal.cong(H.Mem(), H.Mem(), x => Con{Nt.Mem.get(m, a), x}, Nt.Wds.snoc(Hp.Mem.words(j, m, 1n+a), Nt.Mem.get(m, Nat.add(j, 1n+a))), Hp.Mem.words(1n+j, m, 1n+a), snoc(j, m, 1n+a))

# The arguments that are there
# ----------------------------

# one more
def placed(+nn: Lr.Nums, +m: H.Mem(), +a: Nat, +tp: Nat, +i: Nat, +v: Mm.Buffers, +lo: U32, +hi: U32, +v2: Mm.Buffers, +ro: Fr.Room(v, tp), +h1: Gc.Le(1n+i, tp), +p: W.Put(v, 0, Ls.At(Nat.add(Lo.A(tp), i)), lo, hi, v2), ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), lo, hi), h: Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Lo.A(tp))) -> Ls.Words(Hp.Mem.words(1n+i, m, a), nn, v2, 0, Lo.A(tp)):
  %snoc(i, m, a) : Ls.Words(_, nn, v2, 0, Lo.A(tp))
  Ls.words.put.snoc(Hp.Mem.words(i, m, a), v, 0, lo, hi, v2, nn, Nt.Mem.get(m, Nat.add(i, a)), Lo.A(tp), (%Equal.sym(Nat, Nv.Wds.length(Hp.Mem.words(i, m, a)), i, len(i, m, a)) : W.Put(v, 0, Ls.At(Nat.add(_, Lo.A(tp))), lo, hi, v2); %K.add.comm(Lo.A(tp), i) : W.Put(v, 0, Ls.At(_), lo, hi, v2); p),
    (%Equal.sym(Nat, Nv.Wds.length(Hp.Mem.words(i, m, a)), i, len(i, m, a)) : {Nu.fits(Nms.n31(), Nat.add(_, Lo.A(tp))) == True{} : Bool}; %K.add.comm(Lo.A(tp), i) : {Nu.fits(Nms.n31(), _) == True{} : Bool}; Fr.room.fits(v, tp, Nat.add(Lo.A(tp), i), ro, Lt.f.end(tp, True{}, i, h1))), ir, h)

def eq.swap(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.swap(p, q)

def behind(+q: Nat, +b: Nat, +qb: Gc.Le(1n+q, b)) -> {Nat.is_eq(b, q) == False{} : Bool}:
  %eq.swap(q, b) : {_ == False{} : Bool}
  K.lt.ne(q, b, K.le.lt(q, b, qb))

# a write before them leaves them
def under(ws: H.Mem(), +nn: Lr.Nums, +b: Nat, +q: Nat, +e: Nat, +v: Mm.Buffers, +l: U32, +h: U32, +v2: Mm.Buffers, +p: W.Put(v, 0, Ls.At(q), l, h, v2), +fe: {Nu.fits(Nms.n31(), e) == True{} : Bool}, +qb: Gc.Le(1n+q, b), +be: Gc.Le(Nat.add(Nv.Wds.length(ws), b), e), x: Ls.Words(ws, nn, v, 0, b)) -> Ls.Words(ws, nn, v2, 0, b):
  match ws x:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{y, more}:
      +b2 = {K.le.trans(b, 1n+Nat.add(Nv.Wds.length(rest), b), e, K.le.right(1n+Nv.Wds.length(rest), b), be) : Gc.Le(b, e)}
      +q2 = {K.le.trans(q, 1n+q, e, K.le.right(1n, q), K.le.trans(1n+q, b, e, qb, b2)) : Gc.Le(q, e)}
      (Ls.word.put.at(v, 0, q, l, h, v2, nn, w, b, p, Nu.fits.le(Nms.n31(), q, e, q2, fe), Nu.fits.le(Nms.n31(), b, e, b2, fe), behind(q, b, qb), y),
        under(rest, nn, 1n+b, q, e, v, l, h, v2, p, fe, K.le.trans(1n+q, b, 1n+b, qb, K.le.right(1n, b)), (%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+b), 1n+Nat.add(Nv.Wds.length(rest), b), K.add.succ(Nv.Wds.length(rest), b)) : Gc.Le(_, e); be), more))

# The slots of the two frames
# ---------------------------

def six(+tp: Nat, +bank: Bool, +j: Nat) -> Gc.Le(64n, Nat.add(Fr.Fp(1n, tp, bank), j)):
  K.le.trans(64n, Fr.Fp(1n, tp, bank), Nat.add(Fr.Fp(1n, tp, bank), j), Fr.fp.ge64(1n, tp, bank), K.le.add(Fr.Fp(1n, tp, bank), j))

def two.on(+f: Nat) -> Gc.Le(2n+f, Nat.add(f, 2n)):
  %K.add.comm(2n, f) : Gc.Le(2n+f, _)
  K.le.refl(2n+f)

def add.mono(+a: Nat, +b: Nat, +c: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.add(a, c), Nat.add(b, c)):
  Li.le([a, b, c], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (h, Unit{}), {==})

# the arguments are behind the three locals
def far(+tp: Nat, +i: Nat, +t3: Lt.Frames(tp)) -> Gc.Le(3n+Lo.F(tp), Nat.add(Lo.A(tp), i)):
  K.le.trans(3n+Lo.F(tp), Lo.A(tp), Nat.add(Lo.A(tp), i), (%K.add.comm(tp, Lo.F(tp)) : Gc.Le(3n+Lo.F(tp), _); add.mono(3n, tp, Lo.F(tp), t3)), K.le.add(Lo.A(tp), i))

def not.a(+f: Nat, +q: Nat, h: Gc.Le(1n+f, q)) -> {Nat.is_eq(f, q) == False{} : Bool}:
  K.lt.ne(f, q, K.le.lt(f, q, h))

def f1(+tp: Nat, +t3: Lt.Frames(tp)) -> Gc.Le(2n+Lo.F(tp), Fr.Frame.end(tp)):
  K.le.trans(2n+Lo.F(tp), 1n+Nat.add(Lo.F(tp), 1n), Fr.Frame.end(tp), (%K.add.comm(1n, Lo.F(tp)) : Gc.Le(2n+Lo.F(tp), 1n+_); K.le.refl(2n+Lo.F(tp))), Lt.f.end(tp, False{}, 1n, K.le.trans(2n, 3n, tp, {==}, t3)))

# LEMMA: a write into the local 2, and one of an argument
def keep.local(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers, +l: U32, +h: U32, +v2: Mm.Buffers, +t3: Lt.Frames(tp), +p: W.Put(v, 0, Ls.At(Nat.add(Lo.F(tp), 2n)), l, h, v2), k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v)) -> Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v2):
  Lt.keep(nn, ms, m, s, tp, a, fw, hf, ar, v, Nat.add(Lo.F(tp), 2n), l, h, v2, p, six(tp, False{}, 2n), Lt.f.end(tp, False{}, 2n, t3), not.a(Lo.F(tp), Nat.add(Lo.F(tp), 2n), K.le.trans(1n+Lo.F(tp), 2n+Lo.F(tp), Nat.add(Lo.F(tp), 2n), K.le.right(1n, 1n+Lo.F(tp)), two.on(Lo.F(tp)))), not.a(1n+Lo.F(tp), Nat.add(Lo.F(tp), 2n), two.on(Lo.F(tp))), f1(tp, t3), k)

def keep.arg(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +i: Nat, +v: Mm.Buffers, +l: U32, +h: U32, +v2: Mm.Buffers, +t3: Lt.Frames(tp), +h1: Gc.Le(1n+i, tp), +p: W.Put(v, 0, Ls.At(Nat.add(Lo.A(tp), i)), l, h, v2), k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v)) -> Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v2):
  +fa = {far(tp, i, t3) : Gc.Le(3n+Lo.F(tp), Nat.add(Lo.A(tp), i))}
  Lt.keep(nn, ms, m, s, tp, a, fw, hf, ar, v, Nat.add(Lo.A(tp), i), l, h, v2, p, six(tp, True{}, i), Lt.f.end(tp, True{}, i, h1), not.a(Lo.F(tp), Nat.add(Lo.A(tp), i), K.le.trans(1n+Lo.F(tp), 3n+Lo.F(tp), Nat.add(Lo.A(tp), i), K.le.right(2n, 1n+Lo.F(tp)), fa)), not.a(1n+Lo.F(tp), Nat.add(Lo.A(tp), i), K.le.trans(2n+Lo.F(tp), 3n+Lo.F(tp), Nat.add(Lo.A(tp), i), K.le.right(1n, 2n+Lo.F(tp)), fa)), f1(tp, t3), k)

# The code
# --------

def Blk(+xs: List<&2, Cd.Instr>, +nn: Lr.Nums, +v: Mm.Buffers, +pc: U32) -> Data:
  Sigma<&2, &2, U32, kc => Bl.Block(xs, nn, v, pc, kc)>

def blk.tail(x: Cd.Instr, +rest: List<&2, Cd.Instr>, +nn: Lr.Nums, +v: Mm.Buffers, +pc: U32, h: Blk(Con{x, rest}, nn, v, pc)) -> Blk(rest, nn, v, U32.add(pc, 4)):
  match x h:
    case Cd.Instr{_, +x0, +y0, _, _} Tuple{+kc, Tuple{_, Tuple{_, b}}}:
      (U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(x0, U32.sub(kc, pc)), Cd.Ref.mode(y0, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x0, U32.sub(kc, pc))))))), b)

def blk.put(+xs: List<&2, Cd.Instr>, +nn: Lr.Nums, +v: Mm.Buffers, +pc: U32, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +p: W.Put(v, 0, Ls.At(q), l, h, v2), b: Blk(xs, nn, v, pc)) -> Blk(xs, nn, v2, pc):
  match b:
    case (+kc, x):
      (kc, Bl.block.same3(xs, nn, v, v2, pc, kc, Bl.same3.put(v, 0, Ls.At(q), l, h, v2, p, {==}), x))

# What the state gives
# --------------------

def of.room(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers, k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v)) -> Fr.Room(v, tp):
  match k:
    case (x, _):
      x

def of.status(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers, k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v)) -> S.Control.is(v, 0, 0):
  match k:
    case (_, ((x, _), _)):
      x

def of.adr(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers, k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v)) -> {Me.Read(v, 0, Ls.At(Lo.F(tp))) == Some{Cd.Low8(a)} : Maybe<&2, U32>}:
  match k:
    case (_, (_, (x, _))):
      x

def of.fun(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers, k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v)) -> W.Holds(v, 0, Ls.At(1n+Lo.F(tp)), fw, hf):
  match k:
    case (_, (_, (_, (x, _)))):
      x

def of.count(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers, k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v)) -> Fe.At(v, 3, fw, ar):
  match k:
    case (_, (_, (_, (_, (x, _))))):
      x

def of.word(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers, +i: Nat, +lt: Gc.Le(1n+i, U32.to_nat(ar)), k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v)) -> Ls.Has(nn, Nt.Mem.get(m, Nat.add(i, a)), v, 1, Nat.add(i, a)):
  match k:
    case (_, (_, (_, (_, (_, (x, _)))))):
      word.if(U32.to_nat(ar), i, nn, m, a, v, x, lt)

def f20(+i: Nat, +ar: U32, +lt: Gc.Le(1n+i, U32.to_nat(ar)), +l41: Gc.Le(U32.to_nat(ar), 41n)) -> {Nu.fits(Nms.n20(), i) == True{} : Bool}:
  Nu.fits.le(Nms.n20(), i, 41n, K.le.trans(i, 1n+i, 41n, K.le.right(1n, i), K.le.trans(1n+i, U32.to_nat(ar), 41n, lt, l41)), {==})

# Where the machine comes to
# --------------------------

# from pc on, with the buffers v, it comes to the function fw, with all words
def Arr(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +pc: U32, +v: Mm.Buffers) -> Type:
  Sigma<&2, &1, Nat, +j => Sigma<&2, &1, Mm.Buffers, +w => Ti.Way(j, Nat.double(tp), S.Cpu{pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc}, v, S.Cpu{U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, acc}, w) & Gc.And(Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, w), Ls.Words(Lo.Words(m, a, ar), nn, w, 0, Lo.A(tp)))>>

def Tu(+tp: Nat, +acc: U32, +pc: U32, +v: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +v2: Mm.Buffers) -> Type:
  St.Turns(Gr.U(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v, False{}, pc2, fp2, alt2, 1, acc, v2)

def two.is(+tp: Nat, +acc: U32, +pc: U32, +v: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +v2: Mm.Buffers, t: St.Turns(U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v, False{}, pc2, fp2, alt2, 1, acc, v2)) -> Tu(tp, acc, pc, v, pc2, fp2, alt2, v2):
  %Nu.u32.from(Nat.double(tp)) : St.Turns(_, pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v, False{}, pc2, fp2, alt2, 1, acc, v2)
  t

def cons(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +pc: U32, +v: Mm.Buffers, +pc2: U32, +v2: Mm.Buffers, +st: S.Control.is(v, 0, 0), +um: Ti.Plain(v, pc), t: St.Turns(U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v, False{}, pc2, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v2), r: Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc2, v2)) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match r:
    case (+j, (+w, (way, fin))):
      (1n+j, (w, (Ti.more(j, Nat.double(tp), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v, pc2, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v2, S.Cpu{U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, acc}, w, st, um, two.is(tp, acc, pc, v, pc2, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), v2, t), way), fin)))

# None of these instructions has a mark
# -------------------------------------

def plain.two(+n: U32, +v: Mm.Buffers, +pc: U32, +ne: {U32.is_eq(n, 189) == False{} : Bool}, -tp: Nat, -e: U32, -d: U32, -xl: U32, -xh: U32, h: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => St.Ins(v, pc, U32.from_nat(Lo.F(tp)), n, e, d, xl, xh, yl, yh)>>) -> Ti.Plain(v, pc):
  match h:
    case Tuple{+yl, Tuple{+yh, x}}:
      Ti.plain(n, v, pc, ne, U32.from_nat(Lo.F(tp)), e, d, xl, xh, yl, yh, x)

def plain.one(+n: U32, +v: Mm.Buffers, +pc: U32, +ne: {U32.is_eq(n, 189) == False{} : Bool}, -tp: Nat, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, h: Sigma<&2, &2, U32, e => St.Ins(v, pc, U32.from_nat(Lo.F(tp)), n, e, d, xl, xh, yl, yh)>) -> Ti.Plain(v, pc):
  match h:
    case Tuple{+e, x}:
      Ti.plain(n, v, pc, ne, U32.from_nat(Lo.F(tp)), e, d, xl, xh, yl, yh, x)

# A move, and then the rest
# -------------------------

def move.put(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +i: Nat, +pc: U32, +kc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +t3: Lt.Frames(tp), +fa: Lt.Fit(a), +tl: Gc.Le(U32.to_nat(ar), tp), +l41: Gc.Le(U32.to_nat(ar), 41n), +lt: Gc.Le(1n+i, U32.to_nat(ar)), +hb: Bl.Block(Con{Lo.Moves(i), rest}, nn, v, pc, kc), +lo: U32, +hi: U32, +ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), lo, hi), +ho: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi), c: W.Can.two(v, 0, Ls.At(Nat.add(Lo.F(tp), 2n)), lo, hi), go: (@+v2: Mm.Buffers -> @+lo: U32 -> @+hi: U32 -> @+ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), lo, hi) -> @+p: W.Put(v, 0, Ls.At(Nat.add(Lo.F(tp), 2n)), lo, hi, v2) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, U32.add(pc, 4), v2))) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match c:
    case (+v2, +p):
      cons(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v, U32.add(pc, 4), v2, of.status(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), plain.two(6, v, pc, {==}, tp, U32.or(0, U32.from_nat(i)), 2, lo, hi, Lt.move.ins(nn, tp, a, i, pc, kc, acc, rest, v, lo, hi, of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), t3, fa, f20(i, ar, lt, l41), of.adr(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), ho, hb)), Lt.move.turn(tp, i, pc, acc, v, lo, hi, v2, of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), t3, p, Lt.move.ins(nn, tp, a, i, pc, kc, acc, rest, v, lo, hi, of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), t3, fa, f20(i, ar, lt, l41), of.adr(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), ho, hb)), go(v2)(lo)(hi)(ir)(p))

def move.word(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +i: Nat, +pc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +t3: Lt.Frames(tp), +fa: Lt.Fit(a), +tl: Gc.Le(U32.to_nat(ar), tp), +l41: Gc.Le(U32.to_nat(ar), 41n), +lt: Gc.Le(1n+i, U32.to_nat(ar)), hb: Blk(Con{Lo.Moves(i), rest}, nn, v, pc), x: Ls.Has(nn, Nt.Mem.get(m, Nat.add(i, a)), v, 1, Nat.add(i, a)), go: (@+v2: Mm.Buffers -> @+lo: U32 -> @+hi: U32 -> @+ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), lo, hi) -> @+p: W.Put(v, 0, Ls.At(Nat.add(Lo.F(tp), 2n)), lo, hi, v2) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, U32.add(pc, 4), v2))) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match hb x:
    case Tuple{+kc, +b} Tuple{+lo, Tuple{+hi, Tuple{+ir, +ho}}}:
      move.put(nn, ms, m, s, tp, a, fw, hf, ar, acc, i, pc, kc, rest, v, kp, t3, fa, tl, l41, lt, b, lo, hi, ir, ho, Fr.room.can(v, tp, Nat.add(Lo.F(tp), 2n), lo, hi, of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), Lt.f.end(tp, False{}, 2n, t3)), go)

# what the local 2 has then
def local.is(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers, +lo: U32, +hi: U32, +v2: Mm.Buffers, +t3: Lt.Frames(tp), +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), p: W.Put(v, 0, Ls.At(Nat.add(Lo.F(tp), 2n)), lo, hi, v2)) -> W.Holds(v2, 0, Ls.At(2n+Lo.F(tp)), lo, hi):
  %K.add.comm(Lo.F(tp), 2n) : W.Holds(v2, 0, Ls.At(_), lo, hi)
  W.puts.there(v, 0, Ls.At(Nat.add(Lo.F(tp), 2n)), lo, hi, v2, Ls.at.ne.next(Nat.add(Lo.F(tp), 2n), Fr.room.fits(v, tp, Nat.add(Lo.F(tp), 2n), of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), Lt.f.end(tp, False{}, 2n, t3))), p)

# and the arguments stay
def args.stay(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +i: Nat, +v: Mm.Buffers, +lo: U32, +hi: U32, +v2: Mm.Buffers, +t3: Lt.Frames(tp), +h1: Gc.Le(1n+i, tp), +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +p: W.Put(v, 0, Ls.At(Nat.add(Lo.F(tp), 2n)), lo, hi, v2), pl: Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Lo.A(tp))) -> Ls.Words(Hp.Mem.words(i, m, a), nn, v2, 0, Lo.A(tp)):
  under(Hp.Mem.words(i, m, a), nn, Lo.A(tp), Nat.add(Lo.F(tp), 2n), Fr.Frame.end(tp), v, lo, hi, v2, p, Fr.room.fits.end(v, tp, of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp)),
    (%K.add.comm(2n, Lo.F(tp)) : Gc.Le(1n+_, Lo.A(tp)); %K.add.comm(tp, Lo.F(tp)) : Gc.Le(3n+Lo.F(tp), _); add.mono(3n, tp, Lo.F(tp), t3)),
    (%Equal.sym(Nat, Nv.Wds.length(Hp.Mem.words(i, m, a)), i, len(i, m, a)) : Gc.Le(Nat.add(_, Lo.A(tp)), Fr.Frame.end(tp)); %K.add.comm(Lo.A(tp), i) : Gc.Le(_, Fr.Frame.end(tp)); K.le.trans(Nat.add(Lo.A(tp), i), 1n+Nat.add(Lo.A(tp), i), Fr.Frame.end(tp), K.le.right(1n, Nat.add(Lo.A(tp), i)), Lt.f.end(tp, True{}, i, h1))), pl)

# The end
# -------

def last.put(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +i: Nat, +pc: U32, +kc: U32, +v: Mm.Buffers, +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +t3: Lt.Frames(tp), +fa: Lt.Fit(a), +tl: Gc.Le(U32.to_nat(ar), tp), +l41: Gc.Le(U32.to_nat(ar), 41n), +ei: {1n+i == U32.to_nat(ar) : Nat}, +lt: Gc.Le(1n+i, U32.to_nat(ar)), +yl: U32, +yh: U32, +ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), yl, yh), +h2: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), +pl: Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Lo.A(tp)), +hb: Bl.Block([Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}], nn, v, pc, kc), c: W.Can.two(v, 0, Ls.At(Nat.add(Lo.A(tp), i)), yl, yh)) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match c:
    case (+v2, +p):
      +h1 = {K.le.trans(1n+i, U32.to_nat(ar), tp, lt, tl) : Gc.Le(1n+i, tp)}
      +ro = {of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp) : Fr.Room(v, tp)}
      (1n, (v2, (Ti.more(0n, Nat.double(tp), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v, U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, acc, v2, S.Cpu{U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, acc}, v2, of.status(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), Ti.plain(66, v, pc, {==}, U32.from_nat(Lo.F(tp)), U32.from_nat(i), ar, fw, hf, yl, yh, Lt.goto.ins(nn, tp, i, fw, hf, ar, pc, kc, Nil{}, v, yl, yh, ro, t3, f20(i, ar, lt, l41), of.fun(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), h2, hb)), two.is(tp, acc, pc, v, U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), v2,
          Lt.goto.turn(nn, tp, i, fw, hf, ar, pc, kc, acc, Nil{}, v, yl, yh, v2, ro, t3, f20(i, ar, lt, l41), h1, of.fun(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), h2, of.count(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), p, hb)), Ti.stop(Nat.double(tp), S.Cpu{U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, acc}, v2)),
        (keep.arg(nn, ms, m, s, tp, a, fw, hf, ar, i, v, yl, yh, v2, t3, h1, p, kp), (%ei : Ls.Words(Hp.Mem.words(_, m, a), nn, v2, 0, Lo.A(tp)); placed(nn, m, a, tp, i, v, yl, yh, v2, ro, h1, p, ir, pl))))))

def last(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +i: Nat, +pc: U32, +v: Mm.Buffers, +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +t3: Lt.Frames(tp), +fa: Lt.Fit(a), +tl: Gc.Le(U32.to_nat(ar), tp), +l41: Gc.Le(U32.to_nat(ar), 41n), +ei: {1n+i == U32.to_nat(ar) : Nat}, +lt: Gc.Le(1n+i, U32.to_nat(ar)), +yl: U32, +yh: U32, +ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), yl, yh), +h2: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), +pl: Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Lo.A(tp)), hb: Blk([Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}], nn, v, pc)) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match hb:
    case (+kc, +b):
      last.put(nn, ms, m, s, tp, a, fw, hf, ar, acc, i, pc, kc, v, kp, t3, fa, tl, l41, ei, lt, yl, yh, ir, h2, pl, b, Fr.room.can(v, tp, Nat.add(Lo.A(tp), i), yl, yh, of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), Lt.f.end(tp, True{}, i, K.le.trans(1n+i, U32.to_nat(ar), tp, lt, tl))))

# An argument, and then the rest
# ------------------------------

def arg.put(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +i: Nat, +pc: U32, +kc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +t3: Lt.Frames(tp), +fa: Lt.Fit(a), +tl: Gc.Le(U32.to_nat(ar), tp), +l41: Gc.Le(U32.to_nat(ar), 41n), +lt: Gc.Le(1n+i, U32.to_nat(ar)), +pl: Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Lo.A(tp)), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, v, pc, kc), +lo: U32, +hi: U32, +ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), lo, hi), +ho: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi), c: W.Can.two(v, 0, Ls.At(Nat.add(Lo.A(tp), i)), lo, hi), go: (@+v2: Mm.Buffers -> @+kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v2) -> @+pl: Ls.Words(Hp.Mem.words(1n+i, m, a), nn, v2, 0, Lo.A(tp)) -> @+hb: Blk(rest, nn, v2, U32.add(pc, 4)) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, U32.add(pc, 4), v2))) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match c:
    case (+v2, +p):
      +h1 = {K.le.trans(1n+i, U32.to_nat(ar), tp, lt, tl) : Gc.Le(1n+i, tp)}
      +ro = {of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp) : Fr.Room(v, tp)}
      cons(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v, U32.add(pc, 4), v2, of.status(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), plain.two(51, v, pc, {==}, tp, U32.or(0, U32.from_nat(i)), U32.from_nat(i), lo, hi, Lt.arg.ins(nn, tp, a, i, pc, kc, acc, rest, v, lo, hi, ro, t3, fa, f20(i, ar, lt, l41), of.adr(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), ho, hb)), Lt.arg.turn(tp, i, pc, acc, v, lo, hi, v2, ro, h1, p, Lt.arg.ins(nn, tp, a, i, pc, kc, acc, rest, v, lo, hi, ro, t3, fa, f20(i, ar, lt, l41), of.adr(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), ho, hb)),
        go(v2)(keep.arg(nn, ms, m, s, tp, a, fw, hf, ar, i, v, lo, hi, v2, t3, h1, p, kp))(placed(nn, m, a, tp, i, v, lo, hi, v2, ro, h1, p, ir, pl))(blk.put(rest, nn, v, U32.add(pc, 4), Nat.add(Lo.A(tp), i), lo, hi, v2, p, blk.tail(Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest, nn, v, pc, (kc, hb)))))

def arg.word(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +i: Nat, +pc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +t3: Lt.Frames(tp), +fa: Lt.Fit(a), +tl: Gc.Le(U32.to_nat(ar), tp), +l41: Gc.Le(U32.to_nat(ar), 41n), +lt: Gc.Le(1n+i, U32.to_nat(ar)), +pl: Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Lo.A(tp)), hb: Blk(Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, v, pc), x: Ls.Has(nn, Nt.Mem.get(m, Nat.add(i, a)), v, 1, Nat.add(i, a)), go: (@+v2: Mm.Buffers -> @+kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v2) -> @+pl: Ls.Words(Hp.Mem.words(1n+i, m, a), nn, v2, 0, Lo.A(tp)) -> @+hb: Blk(rest, nn, v2, U32.add(pc, 4)) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, U32.add(pc, 4), v2))) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match hb x:
    case Tuple{+kc, +b} Tuple{+lo, Tuple{+hi, Tuple{+ir, +ho}}}:
      arg.put(nn, ms, m, s, tp, a, fw, hf, ar, acc, i, pc, kc, rest, v, kp, t3, fa, tl, l41, lt, pl, b, lo, hi, ir, ho, Fr.room.can(v, tp, Nat.add(Lo.A(tp), i), lo, hi, of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), Lt.f.end(tp, True{}, i, K.le.trans(1n+i, U32.to_nat(ar), tp, lt, tl))), go)

# Two arguments, and then the rest
# --------------------------------

def two.put2(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +i: Nat, +pc: U32, +kc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +t3: Lt.Frames(tp), +fa: Lt.Fit(a), +tl: Gc.Le(U32.to_nat(ar), tp), +l41: Gc.Le(U32.to_nat(ar), 41n), +lt: Gc.Le(2n+i, U32.to_nat(ar)), +pl: Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Lo.A(tp)), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, v, pc, kc), +lo: U32, +hi: U32, +ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), lo, hi), +ho: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi),
  +yl: U32, +yh: U32, +ir2: Lr.Is(nn, Nt.Mem.get(m, Nat.add(1n+i, a)), yl, yh), +h2: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), +v2: Mm.Buffers, +p: W.Put(v, 0, Ls.At(Nat.add(Lo.A(tp), i)), lo, hi, v2), c: W.Can.two(v2, 0, Ls.At(Nat.add(Lo.A(tp), 1n+i)), yl, yh), go: (@+v2: Mm.Buffers -> @+kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v2) -> @+pl: Ls.Words(Hp.Mem.words(2n+i, m, a), nn, v2, 0, Lo.A(tp)) -> @+hb: Blk(rest, nn, v2, U32.add(pc, 4)) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, U32.add(pc, 4), v2))) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match c:
    case (+v3, +p2):
      +h2l = {K.le.trans(2n+i, U32.to_nat(ar), tp, lt, tl) : Gc.Le(2n+i, tp)}
      +h1 = {K.le.trans(1n+i, 2n+i, tp, K.le.right(1n, 1n+i), h2l) : Gc.Le(1n+i, tp)}
      +lt1 = {K.le.trans(1n+i, 2n+i, U32.to_nat(ar), K.le.right(1n, 1n+i), lt) : Gc.Le(1n+i, U32.to_nat(ar))}
      +ro = {of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp) : Fr.Room(v, tp)}
      +k2 = {keep.arg(nn, ms, m, s, tp, a, fw, hf, ar, i, v, lo, hi, v2, t3, h1, p, kp) : Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v2)}
      cons(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v, U32.add(pc, 4), v3, of.status(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), plain.one(52, v, pc, {==}, tp, U32.from_nat(i), lo, hi, yl, yh, Lt.two.ins(nn, tp, a, i, pc, kc, acc, rest, v, lo, hi, ro, t3, fa, f20(i, ar, lt1, l41), of.adr(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), ho, yl, yh, h2, hb)), Lt.two.turn(tp, i, pc, acc, v, lo, hi, yl, yh, v2, v3, ro, h2l, p, p2, Lt.two.ins(nn, tp, a, i, pc, kc, acc, rest, v, lo, hi, ro, t3, fa, f20(i, ar, lt1, l41), of.adr(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), ho, yl, yh, h2, hb)),
        go(v3)(keep.arg(nn, ms, m, s, tp, a, fw, hf, ar, 1n+i, v2, yl, yh, v3, t3, h2l, p2, k2))(placed(nn, m, a, tp, 1n+i, v2, yl, yh, v3, of.room(nn, ms, m, s, tp, a, fw, hf, ar, v2, k2), h2l, p2, ir2, placed(nn, m, a, tp, i, v, lo, hi, v2, ro, h1, p, ir, pl)))(blk.put(rest, nn, v2, U32.add(pc, 4), Nat.add(Lo.A(tp), 1n+i), yl, yh, v3, p2, blk.put(rest, nn, v, U32.add(pc, 4), Nat.add(Lo.A(tp), i), lo, hi, v2, p, blk.tail(Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest, nn, v, pc, (kc, hb))))))

def two.put(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +i: Nat, +pc: U32, +kc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +t3: Lt.Frames(tp), +fa: Lt.Fit(a), +tl: Gc.Le(U32.to_nat(ar), tp), +l41: Gc.Le(U32.to_nat(ar), 41n), +lt: Gc.Le(2n+i, U32.to_nat(ar)), +pl: Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Lo.A(tp)), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, v, pc, kc), +lo: U32, +hi: U32, +ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), lo, hi), +ho: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi),
  +yl: U32, +yh: U32, +ir2: Lr.Is(nn, Nt.Mem.get(m, Nat.add(1n+i, a)), yl, yh), +h2: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), c: W.Can.two(v, 0, Ls.At(Nat.add(Lo.A(tp), i)), lo, hi), go: (@+v2: Mm.Buffers -> @+kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v2) -> @+pl: Ls.Words(Hp.Mem.words(2n+i, m, a), nn, v2, 0, Lo.A(tp)) -> @+hb: Blk(rest, nn, v2, U32.add(pc, 4)) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, U32.add(pc, 4), v2))) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match c:
    case (+v2, +p):
      +h2l = {K.le.trans(2n+i, U32.to_nat(ar), tp, lt, tl) : Gc.Le(2n+i, tp)}
      +h1 = {K.le.trans(1n+i, 2n+i, tp, K.le.right(1n, 1n+i), h2l) : Gc.Le(1n+i, tp)}
      two.put2(nn, ms, m, s, tp, a, fw, hf, ar, acc, i, pc, kc, rest, v, kp, t3, fa, tl, l41, lt, pl, hb, lo, hi, ir, ho, yl, yh, ir2, h2, v2, p, Fr.room.can(v2, tp, Nat.add(Lo.A(tp), 1n+i), yl, yh, of.room(nn, ms, m, s, tp, a, fw, hf, ar, v2, keep.arg(nn, ms, m, s, tp, a, fw, hf, ar, i, v, lo, hi, v2, t3, h1, p, kp)), Lt.f.end(tp, True{}, 1n+i, h2l)), go)

def two.word(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +i: Nat, +pc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +t3: Lt.Frames(tp), +fa: Lt.Fit(a), +tl: Gc.Le(U32.to_nat(ar), tp), +l41: Gc.Le(U32.to_nat(ar), 41n), +lt: Gc.Le(2n+i, U32.to_nat(ar)), +pl: Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Lo.A(tp)), +yl: U32, +yh: U32, +ir2: Lr.Is(nn, Nt.Mem.get(m, Nat.add(1n+i, a)), yl, yh), +h2: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), hb: Blk(Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, v, pc), x: Ls.Has(nn, Nt.Mem.get(m, Nat.add(i, a)), v, 1, Nat.add(i, a)), go: (@+v2: Mm.Buffers -> @+kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v2) -> @+pl: Ls.Words(Hp.Mem.words(2n+i, m, a), nn, v2, 0, Lo.A(tp)) -> @+hb: Blk(rest, nn, v2, U32.add(pc, 4)) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, U32.add(pc, 4), v2))) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match hb x:
    case Tuple{+kc, +b} Tuple{+lo, Tuple{+hi, Tuple{+ir, +ho}}}:
      two.put(nn, ms, m, s, tp, a, fw, hf, ar, acc, i, pc, kc, rest, v, kp, t3, fa, tl, l41, lt, pl, b, lo, hi, ir, ho, yl, yh, ir2, h2, Fr.room.can(v, tp, Nat.add(Lo.A(tp), i), lo, hi, of.room(nn, ms, m, s, tp, a, fw, hf, ar, v, kp), Lt.f.end(tp, True{}, i, K.le.trans(1n+i, 2n+i, tp, K.le.right(1n, 1n+i), K.le.trans(2n+i, U32.to_nat(ar), tp, lt, tl)))), go)

# All of them
# -----------

def le.is(+x: Nat, +y: Nat, +z: Nat, +e: {y == z : Nat}, h: Gc.Le(x, y)) -> Gc.Le(x, z):
  %e : Gc.Le(x, _)
  h

def loop(k: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +acc: U32, +i: Nat, +pc: U32, +v: Mm.Buffers, +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v), +t3: Lt.Frames(tp), +fa: Lt.Fit(a), +tl: Gc.Le(U32.to_nat(ar), tp), +l41: Gc.Le(U32.to_nat(ar), 41n), +ei: {Nat.add(k, 1n+i) == U32.to_nat(ar) : Nat}, +pl: Ls.Words(Hp.Mem.words(i, m, a), nn, v, 0, Lo.A(tp)), +hb: Blk(Lo.Code(k, i, ar), nn, v, pc)) -> Arr(nn, ms, m, s, tp, a, fw, hf, ar, acc, pc, v):
  match k:
    case 0n:
      +lt = {le.is(1n+i, 1n+i, U32.to_nat(ar), ei, K.le.refl(1n+i)) : Gc.Le(1n+i, U32.to_nat(ar))}
      +h1 = {K.le.trans(1n+i, U32.to_nat(ar), tp, lt, tl) : Gc.Le(1n+i, tp)}
      move.word(nn, ms, m, s, tp, a, fw, hf, ar, acc, i, pc, [Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}], v, kp, t3, fa, tl, l41, lt, hb, of.word(nn, ms, m, s, tp, a, fw, hf, ar, v, i, lt, kp), +v2 => +lo => +hi => +ir => +p =>
        last(nn, ms, m, s, tp, a, fw, hf, ar, acc, i, U32.add(pc, 4), v2, keep.local(nn, ms, m, s, tp, a, fw, hf, ar, v, lo, hi, v2, t3, p, kp), t3, fa, tl, l41, ei, lt, lo, hi, ir, local.is(nn, ms, m, s, tp, a, fw, hf, ar, v, lo, hi, v2, t3, kp, p), args.stay(nn, ms, m, s, tp, a, fw, hf, ar, i, v, lo, hi, v2, t3, h1, kp, p, pl), blk.put([Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}], nn, v, U32.add(pc, 4), Nat.add(Lo.F(tp), 2n), lo, hi, v2, p, blk.tail(Lo.Moves(i), [Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}], nn, v, pc, hb))))
    case 1n:
      +lt = {le.is(1n+i, 2n+i, U32.to_nat(ar), ei, K.le.right(1n, 1n+i)) : Gc.Le(1n+i, U32.to_nat(ar))}
      arg.word(nn, ms, m, s, tp, a, fw, hf, ar, acc, i, pc, Lo.Code(0n, 1n+i, ar), v, kp, t3, fa, tl, l41, lt, pl, hb, of.word(nn, ms, m, s, tp, a, fw, hf, ar, v, i, lt, kp), +v2 => +kp2 => +pl2 => +hb2 => loop(0n, nn, ms, m, s, tp, a, fw, hf, ar, acc, 1n+i, U32.add(pc, 4), v2, kp2, t3, fa, tl, l41, ei, pl2, hb2))
    case 2n+(+j):
      +e2 = {Equal.trans(Nat, Nat.add(j, 3n+i), 2n+Nat.add(j, 1n+i), U32.to_nat(ar), Equal.trans(Nat, Nat.add(j, 3n+i), 1n+Nat.add(j, 2n+i), 2n+Nat.add(j, 1n+i), K.add.succ(j, 2n+i), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(j, 2n+i), 1n+Nat.add(j, 1n+i), K.add.succ(j, 1n+i))), ei) : {Nat.add(j, 3n+i) == U32.to_nat(ar) : Nat}}
      +lt = {le.is(2n+i, Nat.add(j, 3n+i), U32.to_nat(ar), e2, K.le.trans(2n+i, 3n+i, Nat.add(j, 3n+i), K.le.right(1n, 2n+i), K.le.right(j, 3n+i))) : Gc.Le(2n+i, U32.to_nat(ar))}
      +lt1 = {K.le.trans(1n+i, 2n+i, U32.to_nat(ar), K.le.right(1n, 1n+i), lt) : Gc.Le(1n+i, U32.to_nat(ar))}
      +h1 = {K.le.trans(1n+i, U32.to_nat(ar), tp, lt1, tl) : Gc.Le(1n+i, tp)}
      move.word(nn, ms, m, s, tp, a, fw, hf, ar, acc, 1n+i, pc, Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, Lo.Code(j, 2n+i, ar)}, v, kp, t3, fa, tl, l41, lt, hb, of.word(nn, ms, m, s, tp, a, fw, hf, ar, v, 1n+i, lt, kp), +v2 => +yl => +yh => +ir2 => +p =>
        two.word(nn, ms, m, s, tp, a, fw, hf, ar, acc, i, U32.add(pc, 4), Lo.Code(j, 2n+i, ar), v2, keep.local(nn, ms, m, s, tp, a, fw, hf, ar, v, yl, yh, v2, t3, p, kp), t3, fa, tl, l41, lt, args.stay(nn, ms, m, s, tp, a, fw, hf, ar, i, v, yl, yh, v2, t3, h1, kp, p, pl), yl, yh, ir2, local.is(nn, ms, m, s, tp, a, fw, hf, ar, v, yl, yh, v2, t3, kp, p),
          blk.put(Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, Lo.Code(j, 2n+i, ar)}, nn, v, U32.add(pc, 4), Nat.add(Lo.F(tp), 2n), yl, yh, v2, p, blk.tail(Lo.Moves(1n+i), Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, Lo.Code(j, 2n+i, ar)}, nn, v, pc, hb)), of.word(nn, ms, m, s, tp, a, fw, hf, ar, v2, i, lt1, keep.local(nn, ms, m, s, tp, a, fw, hf, ar, v, yl, yh, v2, t3, p, kp)),
          +v3 => +kp3 => +pl3 => +hb3 => loop(j, nn, ms, m, s, tp, a, fw, hf, ar, acc, 2n+i, U32.add(U32.add(pc, 4), 4), v3, kp3, t3, fa, tl, l41, e2, pl3, hb3)))

# The start of the call
# ---------------------

def called(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +w: Mm.Buffers, +c: Ss.Call, +pf: Lr.Place.at(nn, Ss.Call.fn(c), fw), +ho: S.Holds.all(m, S.Space.lay(s), Nil{}, Ss.Call.trees(c), Lo.Words(m, a, ar)), +ti: S.Space.is_tight(s), +fl: Ah.Flats(m, N.Pages.most()), ws: Ls.Words(Lo.Words(m, a, ar), nn, w, 0, Lo.A(tp)), k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, w)) ->
  N.Call.at(nn, ms, tp, 0n, c, N.Call.word(c, Lo.Words(m, a, ar)), S.Cpu{U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, 4294967295}, w, Hm.Cells(m, s), s):
  match k:
    case (_, (ca, (_, (_, (_, (_, (sp, (hi, (gf, (ar0, me)))))))))):
      (True{}, (fw, (Lo.Words(m, a, ar), (({==}, (Nu.u32.from(Lo.A(tp)), Nu.u32.from(Lo.F(tp)))), (pf, (Oi.u32.inc_eq(fw), (ws, (({==}, ho), (me, (sp, ((ti, hi), (ar0, (fl, ({==}, (ca, (gf, Unit{}))))))))))))))))

def comes(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +two: Nat, +pc: U32, +v: Mm.Buffers, +c: Ss.Call, +e2: {two == Nat.double(tp) : Nat}, +pf: Lr.Place.at(nn, Ss.Call.fn(c), fw), +ho: S.Holds.all(m, S.Space.lay(s), Nil{}, Ss.Call.trees(c), Lo.Words(m, a, ar)), +ti: S.Space.is_tight(s), +fl: Ah.Flats(m, N.Pages.most()), r: Arr(nn, ms, m, s, tp, a, fw, hf, ar, 4294967295, pc, v)) -> Hm.Comes(nn, ms, tp, two, c, m, s, S.Cpu{pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295}, v):
  match r:
    case (+j, (+w, (way, (kp, ws)))):
      (S.Cpu{U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, 4294967295}, (w, (j, (N.Call.word(c, Lo.Words(m, a, ar)), ((%Equal.sym(Nat, two, Nat.double(tp), e2) : N.Steps(j, _, S.Cpu{pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295}, v, S.Cpu{U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, 4294967295}, w); Ti.steps(j, Nat.double(tp), S.Cpu{pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295}, v, S.Cpu{U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, 4294967295}, w, way)), called(nn, ms, m, s, tp, a, fw, hf, ar, w, c, pf, ho, ti, fl, ws, kp))))))

# LAW
def loads() -> Lo.Loads.law():
  +nn => +ms => +m => +s => +tp => +two => +a => +fw => +hf => +ar => +k => +pc => +kc => +v => +c => e2 => +t3 => +tl => +l41 => +ek => +fa => +kp => +hb => pf => ho => ti => fl =>
    comes(nn, ms, m, s, tp, a, fw, hf, ar, two, pc, v, c, e2, pf, ho, ti, fl, loop(k, nn, ms, m, s, tp, a, fw, hf, ar, 4294967295, 0n, pc, v, kp, t3, fa, tl, l41, (%K.add.comm(1n, k) : {_ == U32.to_nat(ar) : Nat}; ek), Unit{}, (kc, hb)))
