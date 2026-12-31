import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/impl.bend as Sv
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/rel.bend as Re
import ./lanes_boot.bend as Lb

# The start with an open driver
# =============================
#
# A driver that refuses nothing and has the pages of the start gets the program to its first turn, and refuses nothing after it. The start asks for the frames of one lane (n pages of control), the cells (Pages) and one page of arrays; it
# is out of memory when one of these is refused. The slices of the other lanes may be refused: then it goes on without them.

# no end for want of memory, and the grows that are left are granted
def Goes(r: Ln.Res) -> Data:
  match r:
    case Ln.Oom{}:
      Empty
    case Ln.Ended{_, +gs}:
      {Sv.Spirv.grants(gs) == True{} : Bool}

def past(b: Bool, +y: Ln.Res, e: {b == False{} : Bool}, h: Goes(y)) -> Goes(Bool.pick(Ln.Res, b, Ln.Oom{}, y)):
  match b e:
    case True{} g:
      K.ft(Goes(Ln.Oom{}), g)
    case False{} _:
      h

def either(b: Bool, +x: Ln.Res, +y: Ln.Res, a: Goes(x), h: Goes(y)) -> Goes(Bool.pick(Ln.Res, b, x, y)):
  match b:
    case True{}:
      a
    case False{}:
      h

# a request that fits is granted
def granted(+gs: Ln.Grants(), +old: U32, +req: U32, +most: U32, h: {Sv.Spirv.grants(gs) == True{} : Bool}, +o: {U32.is_le(old, most) == True{} : Bool}, +t: Li.Le(Nat.add(U32.to_nat(old), U32.to_nat(req)), U32.to_nat(most))) ->
  {U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), U32.add(old, req)) == False{} : Bool}:
  Bt.grants.split.cps({U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), U32.add(old, req)) == False{} : Bool}, gs, h, +k => +e => _ =>
    (%Equal.sym(Maybe<&2, Nat>, Sv.Spirv.answer(gs), Some{k}, e) : {U32.is_lt(Sv.Spirv.grown(_, old, req, most), U32.add(old, req)) == False{} : Bool}; Bt.grown.ok(k, old, req, most, o, t)))

def slices(forks: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +q0: U32, +q1: U32, +q2: U32, +a: U32, +gs: Ln.Grants(), +h: {Sv.Spirv.grants(gs) == True{} : Bool}) -> Goes(Ln.Run(Lb.Slices(True{}, n, all, forks), nn, most, Lb.Known(nn, q0, q1, q2, a), gs)):
  match forks:
    case False{}:
      h
    case True{}:
      +q = Sv.Spirv.grown(Sv.Spirv.answer(gs), q0, U32.sub(all, n), most)
      +gs2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
      either(U32.is_lt(q, all), Ln.Ended{Lb.Known(nn, q, q1, q2, q), gs2}, Ln.Ended{Ln.State.put(Lb.Known(nn, q, q1, q2, q), 26n, Re.Lo(nn, Cd.Const(1, 0)), Re.Hi(nn, Cd.Const(1, 0))), gs2}, Gw.grants.rest(gs, h), Gw.grants.rest(gs, h))

def bytes(+forks: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +q0: U32, +q1: U32, +a: U32, +gs: Ln.Grants(), +h: {Sv.Spirv.grants(gs) == True{} : Bool}, +one: Li.Le(1n, U32.to_nat(most))) ->
  Goes(Ln.Run(Lb.Bytes(True{}, n, all, forks), nn, most, Ln.State{q0, q1, 0, a, [Ln.Reg{17n, q1, 0}, Lb.Const(nn, 16n, Lb.Pages()), Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs)):
  +q2 = Sv.Spirv.grown(Sv.Spirv.answer(gs), 0, 1, most)
  +gs2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
  past(U32.is_lt(q2, 1), Ln.Run(Lb.Slices(True{}, n, all, forks), nn, most, Lb.Known(nn, q0, q1, q2, q2), gs2), granted(gs, 0, 1, most, h, Lb.nothing(most), one), slices(forks, nn, most, n, all, q0, q1, q2, q2, gs2, Gw.grants.rest(gs, h)))

def cells(+forks: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +q0: U32, +a: U32, +gs: Ln.Grants(), +h: {Sv.Spirv.grants(gs) == True{} : Bool}, +room: Li.Le(U32.to_nat(Lb.Pages()), U32.to_nat(most))) ->
  Goes(Ln.Run(Lb.Cells(True{}, n, all, forks), nn, most, Ln.State{q0, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs)):
  +q1 = Sv.Spirv.grown(Sv.Spirv.answer(gs), 0, Lb.Pages(), most)
  +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
  past(U32.is_lt(q1, Lb.Pages()), Ln.Run(Lb.Bytes(True{}, n, all, forks), nn, most, Ln.State{q0, q1, 0, q1, [Ln.Reg{17n, q1, 0}, Lb.Const(nn, 16n, Lb.Pages()), Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs1), granted(gs, 0, Lb.Pages(), most, h, Lb.nothing(most), room),
    bytes(forks, nn, most, n, all, q0, q1, q1, gs1, Gw.grants.rest(gs, h), K.le.trans(1n, U32.to_nat(Lb.Pages()), U32.to_nat(most), {==}, room)))

# the frames of one lane need one or two pages
def Few(+n: U32) -> Data:
  Either<&2, &2, {n == 1 : U32}, {n == 2 : U32}>

# LAW: with n pages for the frames, a driver that is open and has the pages gets through the steps of the start
def steps(+forks: Bool, +nn: Re.Nums, +most: U32, +n: U32, +all: U32, +a: U32, +gs: Ln.Grants(), +h: {Sv.Spirv.grants(gs) == True{} : Bool}, +room: Li.Le(U32.to_nat(Lb.Pages()), U32.to_nat(most)), few: Few(n)) ->
  Goes(Ln.Run(Lb.Steps(True{}, n, all, forks), nn, most, Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs)):
  match few:
    case Inl{+e}:
      %Equal.sym(U32, n, 1, e) : Goes(Ln.Run(Lb.Steps(True{}, _, all, forks), nn, most, Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs))
      cells(forks, nn, most, 1, all, 1, a, gs, h, room)
    case Inr{+e}:
      +q0 = Sv.Spirv.grown(Sv.Spirv.answer(gs), 1, 1, most)
      +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, gs)
      %Equal.sym(U32, n, 2, e) : Goes(Ln.Run(Lb.Steps(True{}, _, all, forks), nn, most, Ln.State{1, 0, 0, a, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs))
      past(U32.is_lt(q0, 2), Ln.Run(Lb.Cells(True{}, 2, all, forks), nn, most, Ln.State{q0, 0, 0, q0, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}]}, gs1),
        granted(gs, 1, 1, most, h, Bt.u32.le.of.nat(1, most, K.le.trans(1n, U32.to_nat(Lb.Pages()), U32.to_nat(most), {==}, room)), K.le.trans(2n, U32.to_nat(Lb.Pages()), U32.to_nat(most), {==}, room)),
        cells(forks, nn, most, 2, all, q0, q0, gs1, Gw.grants.rest(gs, h), room))

# The pages of the frames
# -----------------------

def is_few(+n: U32) -> Bool:
  Bool.or(U32.is_eq(n, 1), U32.is_eq(n, 2))

# the frames of each number of values less than k
def All.few(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++p:
      is_few(Lk.Frames.pages(U32.from_nat(p))) && All.few(p)

def few.of(a: Bool, b: Bool, +n: U32, +ea: {U32.is_eq(n, 1) == a : Bool}, +eb: {U32.is_eq(n, 2) == b : Bool}, h: {Bool.or(a, b) == True{} : Bool}) -> Few(n):
  match a b h:
    case True{} _ _:
      Inl{Q.eq.of(n, 1, ea)}
    case False{} True{} _:
      Inr{Q.eq.of(n, 2, eb)}
    case False{} False{} g:
      K.ff(Few(n), g)

def few.in(b: Bool, +p: Nat, +top: Nat, +e: {Nat.is_eq(top, p) == b : Bool}, +l: {Nat.is_lt(top, 1n+p) == True{} : Bool}, +a: {is_few(Lk.Frames.pages(U32.from_nat(p))) == True{} : Bool}, r: {Nat.is_lt(top, p) == True{} : Bool} -> {is_few(Lk.Frames.pages(U32.from_nat(top))) == True{} : Bool}) ->
  {is_few(Lk.Frames.pages(U32.from_nat(top))) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nat, top, p, K.eq.nat(top, p, e)) : {is_few(Lk.Frames.pages(U32.from_nat(_))) == True{} : Bool}
      a
    case False{}:
      r(K.lt.before(top, p, l, e))

def few.at(k: Nat, +top: Nat, +l: {Nat.is_lt(top, k) == True{} : Bool}, +a: {All.few(k) == True{} : Bool}) -> {is_few(Lk.Frames.pages(U32.from_nat(top))) == True{} : Bool}:
  match k:
    case 0n:
      K.lt.zero({is_few(Lk.Frames.pages(U32.from_nat(top))) == True{} : Bool}, top, l)
    case 1n++p:
      few.in(Nat.is_eq(top, p), p, top, {==}, l, K.and.l(is_few(Lk.Frames.pages(U32.from_nat(p))), All.few(p), a), m => few.at(p, top, m, K.and.r(is_few(Lk.Frames.pages(U32.from_nat(p))), All.few(p), a)))

def all.few() -> {All.few(257n) == True{} : Bool}:
  {==}

# FACT: the frames of a function with at most 256 values, as the module of many lanes has it (Bodies.bytes.in of ../group.bend)
def few(+top: Nat, +l: {Nat.is_lt(top, 257n) == True{} : Bool}) -> Few(Lk.Frames.pages(U32.from_nat(top))):
  +n = Lk.Frames.pages(U32.from_nat(top))
  few.of(U32.is_eq(n, 1), U32.is_eq(n, 2), n, {==}, {==}, few.at(257n, top, l, all.few()))
