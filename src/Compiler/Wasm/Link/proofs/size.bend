# Link: a code has a byte or more for each thing in it
# ====================================================
#
# So a module whose size fits in 32 bits has no code that binds more locals than that.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/parts.bend as P
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/typed.bend as T
import ../../shared/proofs/valid.bend as V
import ./nums.bend as Nu
import ./low.bend as Lo
import ./adds.bend as Ad
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/shared.bend as Sd
import ../../../Spirv/Link/proofs/terms.bend as Te

def bytes.code(xs: List<&2, Em.Instr>, n: Nu.Nums, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  C.As.bytes(Lo.Low.code(xs, n), r)

def Bs() -> Data:
  List<&2, Word(8n)>

# The locals of a code
# --------------------

# the check of the locals on the code with numbers says the same
def seen(xs: List<&2, Em.Instr>, +cn: V.Cn, +n: Nu.Nums, +k: Nat, +lb: T.Labels()) -> {T.As.seen(Lo.Low.code(xs, n), cn, k) == Ad.Seen(xs, Ad.Cx{cn, n, Ad.Lim.at{k}, lb}) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Em.Instr.op{_}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.i64{_, _}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.mask{_}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.ctor{_, _, _}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.kind{_}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.lab{_}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.ref{_, _, _, _}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.i32{_}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.get{+i}, +rest}:
      %seen(rest, cn, n, k, lb) : {Bool.and(Nat.is_lt(U32.to_nat(i), k), T.As.seen(Lo.Low.code(rest, n), cn, k)) == Bool.and(Nat.is_lt(U32.to_nat(i), k), _) : Bool}
      {==}
    case Con{Em.Instr.set{+i}, +rest}:
      %seen(rest, cn, n, k, lb) : {Bool.and(Nat.is_lt(U32.to_nat(i), k), T.As.seen(Lo.Low.code(rest, n), cn, k)) == Bool.and(Nat.is_lt(U32.to_nat(i), k), _) : Bool}
      {==}
    case Con{Em.Instr.tee{+i}, +rest}:
      %seen(rest, cn, n, k, lb) : {Bool.and(Nat.is_lt(U32.to_nat(i), k), T.As.seen(Lo.Low.code(rest, n), cn, k)) == Bool.and(Nat.is_lt(U32.to_nat(i), k), _) : Bool}
      {==}
    case Con{Em.Instr.reg{+i}, +rest}:
      %seen(rest, cn, n, k, lb) : {Bool.and(T.Reg.seen(i, cn), T.As.seen(Lo.Low.code(rest, n), cn, k)) == Bool.and(T.Reg.seen(i, cn), _) : Bool}
      {==}
    case Con{Em.Instr.reg_set{+i}, +rest}:
      %seen(rest, cn, n, k, lb) : {Bool.and(T.Reg.seen(i, cn), T.As.seen(Lo.Low.code(rest, n), cn, k)) == Bool.and(T.Reg.seen(i, cn), _) : Bool}
      {==}
    case Con{Em.Instr.load{_}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.store{_}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.load8{}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.store8{}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.grow{}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.call{_}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.jump{Nt.Fn.def{_, _, _}}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.jump{Nt.Fn.rt{_}}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.goto{_}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.if{+a, +b}, +rest}:
      -t1 = T.As.seen(Lo.Low.code(rest, n), cn, k)
      +cx = {Ad.Cx{cn, n, Ad.Lim.at{k}, lb} : Ad.Cx}
      -t2 = Bool.and(Ad.Seen(a, cx), Bool.and(Ad.Seen(b, cx), Ad.Seen(rest, cx)))
      %Equal.sym(Bool, T.As.seen(Lo.Low.code(a, n), cn, k), Ad.Seen(a, cx), seen(a, cn, n, k, lb)) : {Bool.and(_, Bool.and(T.As.seen(Lo.Low.code(b, n), cn, k), t1)) == t2 : Bool}
      %Equal.sym(Bool, T.As.seen(Lo.Low.code(b, n), cn, k), Ad.Seen(b, cx), seen(b, cn, n, k, lb)) : {Bool.and(Ad.Seen(a, cx), Bool.and(_, t1)) == t2 : Bool}
      Equal.cong(Bool, Bool, x => Bool.and(Ad.Seen(a, cx), Bool.and(Ad.Seen(b, cx), x)), t1, Ad.Seen(rest, cx), seen(rest, cn, n, k, lb))
    case Con{Em.Instr.when{+a}, +rest}:
      +cx = {Ad.Cx{cn, n, Ad.Lim.at{k}, lb} : Ad.Cx}
      %Equal.sym(Bool, T.As.seen(Lo.Low.code(a, n), cn, k), Ad.Seen(a, cx), seen(a, cn, n, k, lb)) : {Bool.and(_, T.As.seen(Lo.Low.code(rest, n), cn, k)) == Bool.and(Ad.Seen(a, cx), Ad.Seen(rest, cx)) : Bool}
      Equal.cong(Bool, Bool, x => Bool.and(Ad.Seen(a, cx), x), T.As.seen(Lo.Low.code(rest, n), cn, k), Ad.Seen(rest, cx), seen(rest, cn, n, k, lb))
    case Con{Em.Instr.loop{+a}, +rest}:
      +cx = {Ad.Cx{cn, n, Ad.Lim.at{k}, lb} : Ad.Cx}
      %Equal.sym(Bool, T.As.seen(Lo.Low.code(a, n), cn, k), Ad.Seen(a, cx), seen(a, cn, n, k, lb)) : {Bool.and(_, T.As.seen(Lo.Low.code(rest, n), cn, k)) == Bool.and(Ad.Seen(a, cx), Ad.Seen(rest, cx)) : Bool}
      Equal.cong(Bool, Bool, x => Bool.and(Ad.Seen(a, cx), x), T.As.seen(Lo.Low.code(rest, n), cn, k), Ad.Seen(rest, cx), seen(rest, cn, n, k, lb))
    case Con{Em.Instr.br{_}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.flo{_, +i}, +rest}:
      %seen(rest, cn, n, k, lb) : {Bool.and(Nat.is_lt(U32.to_nat(i), k), T.As.seen(Lo.Low.code(rest, n), cn, k)) == Bool.and(Nat.is_lt(U32.to_nat(i), k), _) : Bool}
      {==}
    case Con{Em.Instr.flat_grow{}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.flat_store{}, +rest}:
      seen(rest, cn, n, k, lb)
    case Con{Em.Instr.flat_load{}, +rest}:
      seen(rest, cn, n, k, lb)
# Sizes
# -----


# a code of n sets before r
def Room(+n: Nat, +r: Bs(), s: Bs()) -> Data:
  K.Yes(Nat.is_le(Nat.add(Nat.double(n), Sd.Name.len(r)), Sd.Name.len(s)))

def room.one(+x: C.As, +n: Nat, +r: Bs(), +s: Bs(), h: Room(n, r, s)) -> Room(n, r, C.As.bytes([x], s)):
  K.le.trans(Nat.add(Nat.double(n), Sd.Name.len(r)), Sd.Name.len(s), Sd.Name.len(C.As.bytes([x], s)), h, (%Equal.sym(Bs(), C.As.bytes([x], s), P.app(C.As.bytes([x], Nil{}), s), P.code([x], Nil{}, s)) : K.Yes(Nat.is_le(Sd.Name.len(s), Sd.Name.len(_))); F.app.le.r(C.As.bytes([x], Nil{}), s)))

def room.put(-b: U32, +n: Nat, +r: Bs(), +s: Bs(), h: Room(n, r, s)) -> Room(n, r, Sd.Byte.put(b, s)):
  K.le.succ(Nat.add(Nat.double(n), Sd.Name.len(r)), Sd.Name.len(s), h)

# a sets before what has b sets before r
def room.sum(+a: Nat, +b: Nat, +r: Bs(), +s: Bs(), +u: Bs(), h: Room(a, s, u), g: Room(b, r, s)) -> Room(Nat.add(a, b), r, u):
  %Equal.sym(Nat, Nat.add(Nat.double(Nat.add(a, b)), Sd.Name.len(r)), Nat.add(Nat.double(a), Nat.add(Nat.double(b), Sd.Name.len(r))), (%Equal.sym(Nat, Nat.double(Nat.add(a, b)), Te.add.of4(a, b), Dou.double.add(a, b)) : {Nat.add(_, Sd.Name.len(r)) == Nat.add(Nat.double(a), Nat.add(Nat.double(b), Sd.Name.len(r))) : Nat}; K.add.assoc(Nat.double(a), Nat.double(b), Sd.Name.len(r)))) : K.Yes(Nat.is_le(_, Sd.Name.len(u)))
  K.le.trans(Nat.add(Nat.double(a), Nat.add(Nat.double(b), Sd.Name.len(r))), Nat.add(Nat.double(a), Sd.Name.len(s)), Sd.Name.len(u), K.le.mono(Nat.double(a), Nat.add(Nat.double(b), Sd.Name.len(r)), Sd.Name.len(s), g), h)

# each set of a local takes two bytes or more
def sets(xs: List<&2, Em.Instr>, +n: Nu.Nums, +r: Bs()) -> Room(Ad.Sets(xs), r, bytes.code(xs, n, r)):
  match xs:
    case Nil{}:
      K.le.refl(Sd.Name.len(r))
    case Con{Em.Instr.op{+o}, +rest}:
      room.one(C.As.op{Lo.Low.op(o)}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      room.one(C.As.i64{hi, lo}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.mask{+m}, +rest}:
      room.one(C.As.mask{Lo.Low.mask(m)}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}:
      room.one(C.As.ten{Em.Hi(Nu.Lab(n, k), flags), lo}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.kind{+k}, +rest}:
      room.one(C.As.four{Nu.Lab(n, k)}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.lab{+k}, +rest}:
      room.one(C.As.low{Em.Hi(Em.Kind.lab(), Em.Flag.data()), Fx.Cut(Nu.Lab(n, k))}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.ref{+hi, +s, +k, +u}, +rest}:
      room.one(C.As.low{hi, Fx.Cut(Nu.Fun(n, s, k, u))}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.i32{+x}, +rest}:
      room.one(C.As.i32{x}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.get{+i}, +rest}:
      room.one(C.As.get{i}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.set{+i}, +rest}:
      K.le.trans(1n+Nat.add(Nat.double(Ad.Sets(rest)), Sd.Name.len(r)), 1n+Sd.Name.len(bytes.code(rest, n, r)), Sd.Name.len(L.Uleb(i, bytes.code(rest, n, r))), sets(rest, n, r), It.more.uleb(i, bytes.code(rest, n, r)))
    case Con{Em.Instr.tee{+i}, +rest}:
      room.one(C.As.tee{i}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.reg{+i}, +rest}:
      room.one(C.As.reg{i}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      room.one(C.As.reg_set{i}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.load{+o}, +rest}:
      room.one(C.As.load{o}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.store{+o}, +rest}:
      room.one(C.As.store{o}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.load8{}, +rest}:
      room.one(C.As.load8{}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.store8{}, +rest}:
      room.one(C.As.store8{}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.grow{}, +rest}:
      room.one(C.As.grow{}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.call{+u}, +rest}:
      room.one(C.As.call{u}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.jump{Nt.Fn.def{+s, +k, +u}}, +rest}:
      room.one(C.As.tail{True{}, Nu.Fun(n, s, k, u)}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.jump{Nt.Fn.rt{+u}}, +rest}:
      room.one(C.As.tail{False{}, U32.from_nat(u)}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.goto{+t}, +rest}:
      room.one(C.As.goto{t}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +m = bytes.code(rest, n, r)
      +sb = C.As.bytes(Lo.Low.code(b, n), Sd.Byte.put(11, m))
      +sa = C.As.bytes(Lo.Low.code(a, n), Sd.Byte.put(5, sb))
      +hb = room.sum(Ad.Sets(b), Ad.Sets(rest), r, Sd.Byte.put(11, m), sb, sets(b, n, Sd.Byte.put(11, m)), room.put(11, Ad.Sets(rest), r, m, sets(rest, n, r)))
      +ha = room.sum(Ad.Sets(a), Nat.add(Ad.Sets(b), Ad.Sets(rest)), r, Sd.Byte.put(5, sb), sa, sets(a, n, Sd.Byte.put(5, sb)), room.put(5, Nat.add(Ad.Sets(b), Ad.Sets(rest)), r, sb, hb))
      %Equal.sym(Nat, Nat.add(Nat.add(Ad.Sets(a), Ad.Sets(b)), Ad.Sets(rest)), Nat.add(Ad.Sets(a), Nat.add(Ad.Sets(b), Ad.Sets(rest))), K.add.assoc(Ad.Sets(a), Ad.Sets(b), Ad.Sets(rest))) : Room(_, r, Sd.Byte.put(4, Sd.Byte.put(126, sa)))
      +t = Nat.add(Ad.Sets(a), Nat.add(Ad.Sets(b), Ad.Sets(rest)))
      room.put(4, t, r, Sd.Byte.put(126, sa), room.put(126, t, r, sa, ha))
    case Con{Em.Instr.when{+a}, +rest}:
      +m = bytes.code(rest, n, r)
      +sa = C.As.bytes(Lo.Low.code(a, n), Sd.Byte.put(11, m))
      +ha = room.sum(Ad.Sets(a), Ad.Sets(rest), r, Sd.Byte.put(11, m), sa, sets(a, n, Sd.Byte.put(11, m)), room.put(11, Ad.Sets(rest), r, m, sets(rest, n, r)))
      +t = Nat.add(Ad.Sets(a), Ad.Sets(rest))
      room.put(4, t, r, Sd.Byte.put(64, sa), room.put(64, t, r, sa, ha))
    case Con{Em.Instr.loop{+a}, +rest}:
      +m = bytes.code(rest, n, r)
      +sa = C.As.bytes(Lo.Low.code(a, n), Sd.Byte.put(11, m))
      +ha = room.sum(Ad.Sets(a), Ad.Sets(rest), r, Sd.Byte.put(11, m), sa, sets(a, n, Sd.Byte.put(11, m)), room.put(11, Ad.Sets(rest), r, m, sets(rest, n, r)))
      +t = Nat.add(Ad.Sets(a), Ad.Sets(rest))
      room.put(3, t, r, Sd.Byte.put(126, sa), room.put(126, t, r, sa, ha))
    case Con{Em.Instr.br{+d}, +rest}:
      room.one(C.As.br{d}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.flo{+o, +t}, +rest}:
      room.one(C.As.flo{o, t}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.flat_grow{}, +rest}:
      room.one(C.As.far_grow{}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.flat_store{}, +rest}:
      room.one(C.As.far_store{}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
    case Con{Em.Instr.flat_load{}, +rest}:
      room.one(C.As.far_load{}, Ad.Sets(rest), r, bytes.code(rest, n, r), sets(rest, n, r))
