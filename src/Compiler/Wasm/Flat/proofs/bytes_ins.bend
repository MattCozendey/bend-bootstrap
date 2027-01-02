# flat: the bytes of each instruction that Select writes for a plain block
# =======================================================================
#
# One lemma for each instruction: at most how many bytes Emit writes for it, from those of its
# words and of the code after it. r: the most bytes of the index of a local; o: of an offset.

import Base
import ../../../../Book/impl.bend as Bk
import ../../shared/leb.bend as Lb
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/sums.bend as U
import ../../../Code/impl.bend as Cd
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../../Select/impl.bend as Sl
import ../../../../Shared/proofs/lin.bend as L
import ../../Build/proofs/status_code.bend as Sc
import ../../Build/proofs/status_most.bend as Sm
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/proofs/arith.bend as A
import ../../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te
import ../../Link/proofs/terms.bend as Te2

def p.P() -> L.E:
  L.P{L.P{L.C{27n}, L.P{L.M{3n, L.V{1n}}, L.M{2n, L.V{2n}}}}, L.p.V2()}

def or.of2() -> U32:
  U32.or(64, Em.Wd.ptr.flags(False{}, 0n))

def add.of2(r: Nat, o: Nat) -> Nat:
  Nat.add(28n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o)))

def num.Hi() -> Pi.Pc:
  Pi.Pc.num{Em.Hi(Em.Kind.label(), 0), 0, 7n}

def Z(xs: Pi.Is()) -> Nat:
  Sc.Code.size(xs)

def z.Here(i: Nt.Ins, l: Nat, t: U32, w: Pi.Reg, p: Nat) -> Nat:
  Z(Em.Ins.put(i, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 16n))))


def z.put(i: Nt.Ins, l1: Nat, t: U32, w: Pi.Reg, p1: Nat) -> Nat:
  Z(Em.Ins.put(i, U32.from_nat(l1), Pi.Here(t, w, p1)))


# Where a code is
# ---------------

# what holds there: late: there may be new cells; t: the local for a word that is used twice; w:
# the register hp; p: the bytes of the new cells
def Ctx(+r: Nat, +o: Nat, late: Bool, t: U32, w: Pi.Reg, +p: Nat) -> Data:
  K.P2(K.Yes(Nat.is_le(Lk.Uleb.room(t), r)), K.P2(Pi.Reg.ok(w, r), K.P2(Pi.Some(late, p), Pi.Pend(o, p))))

def tmp(-r: Nat, -o: Nat, -late: Bool, -t: U32, -w: Pi.Reg, -p: Nat, cx: Ctx(r, o, late, t, w, p)) -> K.Yes(Nat.is_le(Lk.Uleb.room(t), r)):
  (ht, _) = cx
  ht

def hp(-r: Nat, -o: Nat, -late: Bool, -t: U32, -h: U32, -p: Nat, cx: Ctx(r, o, late, t, Pi.Reg.local{h}, p)) -> K.Yes(Nat.is_le(Lk.Uleb.room(h), r)):
  (_, r1) = cx
  (reg, _) = r1
  reg

def left(-r: Nat, -o: Nat, -late: Bool, -t: U32, -w: Pi.Reg, -p: Nat, cx: Ctx(r, o, late, t, w, p)) -> Pi.Pend(o, p):
  (_, r1) = cx
  (_, r2) = r1
  (_, pend) = r2
  pend

# the offsets of the words of a new cell
def two(-o: Nat, -p: Nat, h: Pi.Pend(o, p)) -> K.Yes(Nat.is_le(2n, o)):
  (a, _) = h
  a

def off(-o: Nat, -p: Nat, h: Pi.Pend(o, p)) -> K.Yes(Nat.is_le(Lk.Uleb.room(U32.from_nat(p)), o)):
  (_, h1) = h
  (_, h2) = h1
  (a, _) = h2
  a

def near(-o: Nat, -p: Nat, h: Pi.Pend(o, p)) -> K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(U32.from_nat(p), 8)), o)):
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (a, _) = h3
  a

# the bytes of the index of the local l
def Dx(l: Nat) -> Nat:
  Lk.Uleb.room(U32.from_nat(l))

# the pieces ps cost no more than e
def node(+ps: List<&2, Pi.Pc>, +r: Nat, +o: Nat, +late: Bool, +t: U32, +w: Pi.Reg, +p: Nat, +vs: List<&2, Nat>, cx: Ctx(r, o, late, t, w, p), +e: L.E, ok: Pi.All.ok(ps, r, o, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}),
  c: K.Yes(L.Sound(Nil{}, Pi.Cost.all(ps), e))) -> K.Yes(Nat.is_le(Z(Pi.Put.all(ps, t, w, p, Nil{})), L.Ev(e, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}))):
  (_, r1) = cx
  (reg, r2) = r1
  (some, pend) = r2
  +t1 = Pi.Put.all(ps, t, w, p, Nil{})
  +env = {Con{By.Late(late, r, o), Con{r, Con{o, vs}}} : List<&2, Nat>}
  +x = L.Ev(Pi.Cost.all(ps), env)
  K.le.trans(Z(t1), x, L.Ev(e, env),
    (%K.add.zero(x) : K.Yes(Nat.is_le(Z(t1), _)); Pi.all(ps, r, o, late, t, w, p, vs, reg, some, pend, Nil{}, ok) : K.Yes(Nat.is_le(Z(t1), x))),
    L.le.of(env, Nil{}, Pi.Cost.all(ps), e, {==}, c))

# node for the code xs and the bound y, as they are written elsewhere: Bend compares two codes
# by their instructions here, and would compute the bytes of each constant to compare two sizes
def nodes(-xs: Pi.Is(), -y: Nat, +ps: List<&2, Pi.Pc>, +r: Nat, +o: Nat, +late: Bool, +t: U32, +w: Pi.Reg, +p: Nat, +vs: List<&2, Nat>, cx: Ctx(r, o, late, t, w, p), +e: L.E, ok: Pi.All.ok(ps, r, o, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}),
  c: K.Yes(L.Sound(Nil{}, Pi.Cost.all(ps), e)),
  ex: {Pi.Put.all(ps, t, w, p, Nil{}) == xs : List<&2, Em.Instr>}, ey: {L.Ev(e, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}) == y : Nat}) -> K.Yes(Nat.is_le(Z(xs), y)):
  %ex : K.Yes(Nat.is_le(Z(_), y))
  %ey : K.Yes(Nat.is_le(Z(Pi.Put.all(ps, t, w, p, Nil{})), _))
  node(ps, r, o, late, t, w, p, vs, cx, e, ok, c)

# after a call the register hp is whole; after a new cell, its bytes are left to add
def whole(+c: Nt.Ins, +n: U32, +t: U32, w: Pi.Reg, -p: Nat) -> K.Yes(Nat.is_le(Z(Em.Ins.put(c, n, Em.At.whole(Pi.Here(t, w, p)))), Z(Em.Ins.put(c, n, Pi.Here(t, w, 0n))))):
  match w:
    case Pi.Reg.global{}:
      K.le.refl(Z(Em.Ins.put(c, n, Pi.Here(t, w, 0n))))
    case Pi.Reg.local{+h}:
      K.le.refl(Z(Em.Ins.put(c, n, Pi.Here(t, w, 0n))))

def past2(+c: Nt.Ins, +n: U32, +t: U32, w: Pi.Reg, +p: Nat) -> K.Yes(Nat.is_le(Z(Em.Ins.put(c, n, Em.At.past(Pi.Here(t, w, p), 2n))), Z(Em.Ins.put(c, n, Pi.Here(t, w, Nat.add(p, 16n)))))):
  match w:
    case Pi.Reg.global{}:
      K.le.refl(Z(Em.Ins.put(c, n, Pi.Here(t, w, Nat.add(p, 16n)))))
    case Pi.Reg.local{+h}:
      +t1 = Em.Ins.put(c, n, Em.At{t, Em.Hp.local{h, U32.add(U32.from_nat(p), 16)}})
      %U.add(p, 16n) : K.Yes(Nat.is_le(Z(t1), Z(Em.Ins.put(c, n, Em.At{t, Em.Hp.local{h, _}}))))
      K.le.refl(Z(t1))

def past3(+c: Nt.Ins, +n: U32, +t: U32, w: Pi.Reg, +p: Nat) -> K.Yes(Nat.is_le(Z(Em.Ins.put(c, n, Em.At.past(Pi.Here(t, w, p), 3n))), Z(Em.Ins.put(c, n, Pi.Here(t, w, Nat.add(p, 24n)))))):
  match w:
    case Pi.Reg.global{}:
      K.le.refl(Z(Em.Ins.put(c, n, Pi.Here(t, w, Nat.add(p, 24n)))))
    case Pi.Reg.local{+h}:
      +t1 = Em.Ins.put(c, n, Em.At{t, Em.Hp.local{h, U32.add(U32.from_nat(p), 24)}})
      %U.add(p, 24n) : K.Yes(Nat.is_le(Z(t1), Z(Em.Ins.put(c, n, Em.At{t, Em.Hp.local{h, _}}))))
      K.le.refl(Z(t1))

def any(+x: U32) -> K.Yes(Nat.is_le(Lk.Uleb.room(x), 5n)):
  Sm.room.le(5n, x)

def plain(+a: Nat, +n: Nat, h: K.Yes(Nat.is_le(a, n))) -> K.Yes(Nat.is_le(Nat.add(a, 0n), n)):
  %Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : K.Yes(Nat.is_le(_, n))
  h

# the same, once the high half is 1
def top(x: U32) -> K.Yes(Nat.is_le(Sc.Sleb.room(7n, 0, Lb.Leb.next(1, x)), 4n)):
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +y = {Lb.Leb.next(1, x) : U32}
      Nu.sleb.step(6n, y, 3n, Nu.sleb.step(5n, Lb.Leb.next(0, y), 2n, Nu.sleb.step(4n, Lb.Leb.next(0, Lb.Leb.next(0, y)), 1n, {==})))

def hdr2(f: Nt.Fn) -> K.Yes(Nat.is_le(Z(Em.Wd.put(Nt.Wd.hdr{2n, f}, Nil{})), 8n)):
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      +x = Lb.Leb.next(143, Lb.Leb.next(18304, U32.from_nat(u)))
      plain(Sc.Sleb.room(7n, 0, Lb.Leb.next(1, x)), 4n, A.le.to(Sc.Sleb.room(7n, 0, Lb.Leb.next(1, x)), 4n, 4n, top(x), {==}))

# The end of a code
# -----------------

# no result
def stuck(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +c0: Unit, +cx: Ctx(r, o, late, t, w, p)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Sl.Ins.stuck(), U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(2n, By.Late(late, r, o)))):
  node([Pi.Pc.save{}, Pi.Pc.i64{0, 2}], r, o, late, t, w, p, [], cx, L.P{L.C{2n}, L.V{0n}}, Unit{}, {==})

# run the unevaluated word e
def eval(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +e: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +cx: Ctx(r, o, late, t, w, p), +he: Pi.Cheap(e, a), +hk: Pi.Cheap(k, b)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Sl.Ins.eval(e, k), U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(50n, Nat.add(Nat.mul(3n, By.Late(late, r, o)), Nat.add(Nat.mul(4n, b), Nat.mul(8n, a)))))):
  +t2: Pi.Pc = Pi.Pc.exp{e, 3n}
  +t1: Pi.Pc = Pi.Pc.op{Em.Opcode.wrap{}}
  node([t2, Pi.Pc.i64{0, 36}, Pi.Pc.op{Em.Opcode.shr{}}, t1, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.save{}, t2, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{k, 4n}, t1, Pi.Pc.load{Em.Eight(0n), 1n}, t1, Pi.Pc.goto{Em.Type.words(2n)}], [t2, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 11}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.save{}, t2, Pi.Pc.exp{k, 4n}, t2, Pi.Pc.i64{0, 37}, Pi.Pc.op{Em.Opcode.shr{}}, t1, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[t2, t1, Pi.Pc.load{Em.Eight(0n), 1n}], [t2]}, t1, Pi.Pc.goto{Em.Type.words(2n)}], [Pi.Pc.save{}, t2, Pi.Pc.exp{k, 4n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.eval()}, 1n}]}]}], r, o, late, t, w, p, [a, b], cx, L.P{L.C{50n}, L.P{L.M{3n, L.V{0n}}, L.P{L.M{4n, L.V{4n}}, L.M{8n, L.V{3n}}}}}, (he, ((he, (hk, (hk, ({==}, Unit{})))), ((he, ((he, (hk, (he, ((he, ({==}, Unit{})), ((he, Unit{}), Unit{}))))), ((he, (hk, ({==}, Unit{}))), Unit{}))), Unit{}))), {==})

# call f with a list of arguments
def apply(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +q: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(f, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [f, x, k]}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(2n, Nat.add(By.Late(late, r, o), Nat.add(b, Nat.add(a, c)))))):
  node([Pi.Pc.save{}, Pi.Pc.exp{f, 3n}, Pi.Pc.exp{x, 5n}, Pi.Pc.exp{k, 4n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, 1n}], r, o, late, t, w, p, [a, b, c], cx, L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{4n}, L.P{L.V{3n}, L.V{5n}}}}}, (hf, (hx, (hk, (Sz.bool(q, q2 => K.Yes(Nat.is_le(Sc.Fn.size(Nt.Fn.rt{Sl.Rt.apply(q2)}), 1n)), {==}, {==}), Unit{})))), {==})
# Codes that go on
# ----------------


# the pair that a is, where there are no new cells
def pair.of(+r: Nat, +o: Nat, +l: Nat, +t: U32, +w: Pi.Reg, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, False{}, t, w, 0n), +ha: Pi.Cheap(a, na)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Sl.Ins.pair(a, c), U32.from_nat(l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(30n, Nat.mul(3n, r)), Nat.add(By.Late(False{}, r, o), Nat.add(Nat.mul(3n, na), Nat.add(Dx(l), Z(Pi.put.Here(c, l, t, w)))))))):
  +ht = tmp(r, o, False{}, t, w, 0n, cx)
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 6}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.i64{0, 3}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{a, 3n}, Pi.Pc.fill{}], [Pi.Pc.save{}, Pi.Pc.exp{a, 3n}, Pi.Pc.call{U32.from_nat(2n)}, Pi.Pc.back{}, Pi.Pc.tee{t}, Pi.Pc.mask{Em.Mask.none{}}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.when{[Pi.Pc.i64{0, 2}, Pi.Pc.op{Em.Opcode.return{}}]}, Pi.Pc.get{t}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, 0n))), 5n}], r, o, False{}, t, w, 0n, [na, Dx(l), Z(Pi.put.Here(c, l, t, w))], cx, L.P{L.P{L.C{30n}, L.M{3n, L.V{1n}}}, L.P{L.V{0n}, L.P{L.M{3n, L.V{3n}}, L.P{L.V{4n}, L.V{5n}}}}}, (ha, ((ha, Unit{}), ((ha, (ht, (Unit{}, (ht, Unit{})))), ({==}, whole(c, U32.from_nat(1n+l), t, w, 0n))))), {==})

# the constructor that a is, where there are no new cells
def ctor.of(+r: Nat, +o: Nat, +l: Nat, +t: U32, +w: Pi.Reg, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, False{}, t, w, 0n), +ha: Pi.Cheap(a, na)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Sl.Ins.norm(a, c), U32.from_nat(l), Pi.Here(t, w, 0n))), Nat.add(Nat.add(30n, Nat.mul(3n, r)), Nat.add(By.Late(False{}, r, o), Nat.add(Nat.mul(3n, na), Nat.add(Dx(l), Z(Pi.put.Here(c, l, t, w)))))))):
  +ht = tmp(r, o, False{}, t, w, 0n, cx)
  nodes(Em.Ins.put(Sl.Ins.norm(a, c), U32.from_nat(l), Pi.Here(t, w, 0n)), Nat.add(Nat.add(30n, Nat.mul(3n, r)), Nat.add(By.Late(False{}, r, o), Nat.add(Nat.mul(3n, na), Nat.add(Dx(l), Z(Pi.put.Here(c, l, t, w)))))), [Pi.Pc.exp{a, 3n}, Pi.Pc.num{Em.Hi(Em.Kind.nat(), 0), 0, 7n}, Pi.Pc.op{Em.Opcode.ge{}}, Pi.Pc.if{[Pi.Pc.exp{a, 3n}, Pi.Pc.fill{}], [Pi.Pc.save{}, Pi.Pc.exp{a, 3n}, Pi.Pc.call{U32.from_nat(1n)}, Pi.Pc.back{}, Pi.Pc.tee{t}, Pi.Pc.mask{Em.Mask.none{}}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.when{[Pi.Pc.i64{0, 2}, Pi.Pc.op{Em.Opcode.return{}}]}, Pi.Pc.get{t}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, 0n))), 5n}], r, o, False{}, t, w, 0n, [na, Dx(l), Z(Pi.put.Here(c, l, t, w))], cx, L.P{L.P{L.C{30n}, L.M{3n, L.V{1n}}}, L.P{L.V{0n}, L.P{L.M{3n, L.V{3n}}, L.P{L.V{4n}, L.V{5n}}}}}, (ha, ({==}, ((ha, Unit{}), ((ha, (ht, (Unit{}, (ht, Unit{})))), ({==}, whole(c, U32.from_nat(1n+l), t, w, 0n)))))), {==}, {==}, {==})

# a word in a local
def let.of(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.let{a, c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(1n, Nat.add(na, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p)))))))):
  +t1 = Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, p))
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{t1, 5n}], r, o, late, t, w, p, [na, Dx(l), Z(t1)], cx, L.P{L.C{1n}, L.p.V2()}, (ha, ({==}, K.le.refl(Z(t1)))), {==})

def first.dead(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Sl.Test.first(True{}), a, Sl.Exp.any(), c, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(12n, Nat.add(By.Late(late, r, o), Nat.add(na, z.put(c, l, t, w, p)))))):
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 6}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)), 4n}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], r, o, late, t, w, p, [na, z.put(c, l, t, w, p)], cx, L.P{L.C{12n}, L.P{L.V{0n}, L.P{L.V{3n}, L.V{4n}}}}, (ha, (K.le.refl(z.put(c, l, t, w, p)), (Unit{}, Unit{}))), {==})

def first.live(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +a: Nt.Exp, +c: Nt.Ins, +na: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Sl.Test.first(False{}), a, Sl.Exp.any(), c, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(15n, Nat.add(By.Late(late, r, o), Nat.add(na, z.put(c, l, t, w, p)))))):
  node([Pi.Pc.exp{a, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 7}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.i64{0, 2}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.code{Em.Ins.put(c, U32.from_nat(l), Pi.Here(t, w, p)), 4n}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], r, o, late, t, w, p, [na, z.put(c, l, t, w, p)], cx, L.P{L.C{15n}, L.P{L.V{0n}, L.P{L.V{3n}, L.V{4n}}}}, (ha, (K.le.refl(z.put(c, l, t, w, p)), (Unit{}, Unit{}))), {==})

# the word e for the frame k, unless e is none
def found(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +e: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +cx: Ctx(r, o, late, t, w, p), +he: Pi.Cheap(e, a), +hk: Pi.Cheap(k, b)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.none{}, e, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(e, k)}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(17n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(Nat.mul(2n, a), Nat.mul(2n, b)))))):
  node([Pi.Pc.exp{e, 3n}, Pi.Pc.mask{Em.Mask.none{}}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.save{}, Pi.Pc.i64{0, 2}], [Pi.Pc.save{}, Pi.Pc.exp{e, 3n}, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{k, 4n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(2n)}]}], r, o, late, t, w, p, [a, b], cx, L.P{L.C{17n}, L.P{L.M{2n, L.V{0n}}, L.P{L.M{2n, L.V{3n}}, L.M{2n, L.V{4n}}}}}, (he, (Unit{}, ((he, (hk, (hk, ({==}, Unit{})))), Unit{}))), {==})

# New cells
# ---------

# the flag that the word e gives, as the word at the offset i of the new cell
def flag.add(+r: Nat, +o: Nat, +a: Nat, +b: Nat, +z: Nat, h: K.Yes(Nat.is_le(a, r)), g: K.Yes(Nat.is_le(b, o))) -> K.Yes(Nat.is_le(1n+Nat.add(a, 3n+Nat.add(b, 1n+z)), Nat.add(Nat.add(5n, Nat.add(r, o)), z))):
  L.le([r, o, a, b, z], [L.F{L.V{2n}, L.V{0n}}, L.F{L.V{3n}, L.V{1n}}], L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.C{3n}, L.P{L.V{3n}, L.P{L.C{1n}, L.V{4n}}}}}}, L.P{L.p.C9(), L.V{4n}}, (h, (g, {==})))

def flag.put(e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Nat, +o: Nat, +h: U32, +i: U32, +x: Pi.Is(), hh: K.Yes(Nat.is_le(Lk.Uleb.room(h), r)), g: K.Yes(Nat.is_le(2n, o)), hi: K.Yes(Nat.is_le(Lk.Uleb.room(i), o))) ->
  K.Yes(Nat.is_le(Z(Em.Flags.put(Con{e, es}, h, i, x)), Nat.add(Nat.add(5n, Nat.add(r, o)), Z(Em.Flags.put(es, h, U32.add(i, 8), x))))):
  match e:
    case Nt.Exp.loc{+j}:
      L.le([r, o, Dx(j), Z(Em.Flags.put(es, h, U32.add(i, 8), x))], [L.F{L.V{2n}, L.C{5n}}, L.F{L.C{2n}, L.V{1n}}], L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}}, L.P{L.p.C9(), L.V{3n}}, (any(U32.from_nat(j)), (g, {==})))
    case Nt.Exp.imm{_}:
      L.le.up(Nat.add(5n, Nat.add(r, o)), Z(Em.Flags.put(es, h, U32.add(i, 8), x)))
    case Nt.Exp.reg{_}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)
    case Nt.Exp.load{_, _}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)
    case Nt.Exp.field{_, _, _}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)
    case Nt.Exp.byte{_, _}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)
    case Nt.Exp.op{_, _, _}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)
    case Nt.Exp.if{_, _, _, _, _}:
      flag.add(r, o, Lk.Uleb.room(h), Lk.Uleb.room(i), Z(Em.Flags.put(es, h, U32.add(i, 8), x)), hh, hi)

# Nu.high, in the words of bytes_piece.bend and of this file

def frame0(w: Pi.Reg, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +k: Nt.Exp, +c: Nt.Ins, +b: Nat, +cx: Ctx(r, o, late, t, w, p), +hk: Pi.Cheap(k, b)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.frame{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, k], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(b, Nat.add(Dx(l), z.Here(c, l, t, w, p)))))):
  match w:
    case Pi.Reg.global{}:
      node([Pi.Pc.op{Em.Opcode.unreachable{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 2n)), 5n}], r, o, late, t, Pi.Reg.global{}, p, [b, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n))))], cx, p.P(), ({==}, past2(c, U32.from_nat(1n+l), t, Pi.Reg.global{}, p)), {==})
    case Pi.Reg.local{+h}:
      +t1: Pi.Reg = Pi.Reg.local{h}
      +hh = hp(r, o, late, t, h, p, cx)
      node([Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.word{Nt.Wd.hdr{2n, f}, 8n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{k, 3n}, Pi.Pc.store{U32.add(U32.from_nat(p), 8)}, Pi.Pc.store{U32.from_nat(p)}, Pi.Pc.get{h}, Pi.Pc.num{Em.Hi(Em.Kind.frame(), or.of2()), U32.from_nat(p), 7n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, t1, p), 2n)), 5n}], r, o, late, t, t1, p, [b, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, t1, Nat.add(p, 16n))))], cx, p.P(), (hh, (hdr2(f), (hh, (hk, (near(o, p, left(r, o, late, t, t1, p, cx)), (off(o, p, left(r, o, late, t, t1, p, cx)), (hh, (Nu.high(Em.Hi(Em.Kind.frame(), or.of2()), U32.from_nat(p), {==}, {==}, {==}), ({==}, past2(c, U32.from_nat(1n+l), t, t1, p)))))))))), {==})

def frame1(w: Pi.Reg, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +k: Nt.Exp, +e: Nt.Exp, +c: Nt.Ins, +b: Nat, +a: Nat, +cx: Ctx(r, o, late, t, w, p), +hk: Pi.Cheap(k, b), +he: Pi.Cheap(e, a)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.frame{}, [Nt.Exp.imm{Nt.Wd.hdr{3n, f}}, k, e], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(31n, Nat.add(Nat.mul(4n, r), Nat.mul(3n, o))), Nat.add(b, Nat.add(a, Nat.add(Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, Nat.add(p, 24n)))))))))):
  match w:
    case Pi.Reg.global{}:
      node([Pi.Pc.op{Em.Opcode.unreachable{}}, Pi.Pc.bind{l, 5n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 3n)), 6n}], r, o, late, t, Pi.Reg.global{}, p, [b, a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 24n))))], cx, L.P{L.P{L.C{31n}, L.P{L.M{4n, L.V{1n}}, L.M{3n, L.V{2n}}}}, L.P{L.V{3n}, L.p.V5()}}, ({==}, past3(c, U32.from_nat(1n+l), t, Pi.Reg.global{}, p)), {==})
    case Pi.Reg.local{+h}:
      +t1 = left(r, o, late, t, Pi.Reg.local{h}, p, cx)
      +hh = hp(r, o, late, t, h, p, cx)
      node([Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.word{Nt.Wd.hdr{3n, f}, 8n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{k, 3n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{e, 4n}, Pi.Pc.store{U32.add(U32.add(U32.from_nat(p), 8), 8)}, Pi.Pc.store{U32.add(U32.from_nat(p), 8)}, Pi.Pc.store{U32.from_nat(p)}, Pi.Pc.get{h}, Pi.Pc.num{Em.Hi(Em.Kind.frame(), or.of2()), U32.from_nat(p), 7n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.bind{l, 5n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.local{h}, p), 3n)), 6n}], r, o, late, t, Pi.Reg.local{h}, p, [b, a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 24n))))], cx, L.P{L.P{L.C{31n}, L.P{L.M{4n, L.V{1n}}, L.M{3n, L.V{2n}}}}, L.P{L.V{3n}, L.p.V5()}}, (hh, ({\{Nt.Fn.def: _ => _ => _ => {==}; \{Nt.Fn.rt: u => (+x = Lb.Leb.next(207, Lb.Leb.next(26496, U32.from_nat(u))); plain(Sc.Sleb.room(7n, 0, Lb.Leb.next(1, x)), 4n, A.le.to(Sc.Sleb.room(7n, 0, Lb.Leb.next(1, x)), 4n, 4n, top(x), {==}))); \{}}} : @f2: Nt.Fn -> K.Yes(Nat.is_le(Z(Em.Wd.put(Nt.Wd.hdr{3n, f2}, Nil{})), 8n))}(f), (hh, (hk, (hh, (he, ({\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => a2 => a2; \{}}; \{}}; \{}}; \{}} : @h4: Pi.Pend(o, p) -> K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(U32.add(U32.from_nat(p), 8), 8)), o))}(t1), (near(o, p, t1), (off(o, p, t1), (hh, (Nu.high(Em.Hi(Em.Kind.frame(), or.of2()), U32.from_nat(p), {==}, {==}, {==}), ({==}, past3(c, U32.from_nat(1n+l), t, Pi.Reg.local{h}, p))))))))))))), {==})

def fn(w: Pi.Reg, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +e: Nt.Exp, +c: Nt.Ins, +a: Nat, +cx: Ctx(r, o, late, t, w, p), +he: Pi.Cheap(e, a)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.fun{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, e], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(a, Nat.add(Dx(l), z.Here(c, l, t, w, p)))))):
  match w:
    case Pi.Reg.global{}:
      node([Pi.Pc.op{Em.Opcode.unreachable{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 2n)), 5n}], r, o, late, t, Pi.Reg.global{}, p, [a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n))))], cx, p.P(), ({==}, past2(c, U32.from_nat(1n+l), t, Pi.Reg.global{}, p)), {==})
    case Pi.Reg.local{+h}:
      +t1: Pi.Reg = Pi.Reg.local{h}
      +hh = hp(r, o, late, t, h, p, cx)
      node([Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.word{Nt.Wd.hdr{2n, f}, 8n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{e, 3n}, Pi.Pc.store{U32.add(U32.from_nat(p), 8)}, Pi.Pc.store{U32.from_nat(p)}, Pi.Pc.get{h}, Pi.Pc.num{Em.Hi(Em.Kind.fun(), or.of2()), U32.from_nat(p), 7n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, t1, p), 2n)), 5n}], r, o, late, t, t1, p, [a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, t1, Nat.add(p, 16n))))], cx, p.P(), (hh, (hdr2(f), (hh, (he, (near(o, p, left(r, o, late, t, t1, p, cx)), (off(o, p, left(r, o, late, t, t1, p, cx)), (hh, (Nu.high(Em.Hi(Em.Kind.fun(), or.of2()), U32.from_nat(p), {==}, {==}, {==}), ({==}, past2(c, U32.from_nat(1n+l), t, t1, p)))))))))), {==})

def thunk(w: Pi.Reg, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +f: Nt.Fn, +e: Nt.Exp, +c: Nt.Ins, +a: Nat, +cx: Ctx(r, o, late, t, w, p), +he: Pi.Cheap(e, a)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.exp{}, [Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, e], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(27n, Nat.add(Nat.mul(3n, r), Nat.mul(2n, o))), Nat.add(a, Nat.add(Dx(l), z.Here(c, l, t, w, p)))))):
  match w:
    case Pi.Reg.global{}:
      node([Pi.Pc.op{Em.Opcode.unreachable{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 2n)), 5n}], r, o, late, t, Pi.Reg.global{}, p, [a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n))))], cx, p.P(), ({==}, past2(c, U32.from_nat(1n+l), t, Pi.Reg.global{}, p)), {==})
    case Pi.Reg.local{+h}:
      +t1: Pi.Reg = Pi.Reg.local{h}
      +hh = hp(r, o, late, t, h, p, cx)
      node([Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.word{Nt.Wd.hdr{2n, f}, 8n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{e, 3n}, Pi.Pc.store{U32.add(U32.from_nat(p), 8)}, Pi.Pc.store{U32.from_nat(p)}, Pi.Pc.get{h}, Pi.Pc.num{Em.Hi(Em.Kind.exp(), or.of2()), U32.from_nat(p), 7n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, t1, p), 2n)), 5n}], r, o, late, t, t1, p, [a, Dx(l), Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, t1, Nat.add(p, 16n))))], cx, p.P(), (hh, (hdr2(f), (hh, (he, (near(o, p, left(r, o, late, t, t1, p, cx)), (off(o, p, left(r, o, late, t, t1, p, cx)), (hh, (Nu.high(Em.Hi(Em.Kind.exp(), or.of2()), U32.from_nat(p), {==}, {==}, {==}), ({==}, past2(c, U32.from_nat(1n+l), t, t1, p)))))))))), {==})

# the pointer to the new cell of a pair: its flag is known, or it takes the flags of the words
def ptr.known(+r: Nat, +o: Nat, +a: Nat, +s: Nat, +z: Nat, h: K.Yes(Nat.is_le(a, r)), g: K.Yes(Nat.is_le(s, 7n))) -> K.Yes(Nat.is_le(1n+Nat.add(a, 1n+Nat.add(s, 1n+z)), Nat.add(add.of2(r, o), z))):
  L.le([r, o, a, s, z], [L.F{L.V{2n}, L.V{0n}}, L.F{L.V{3n}, L.C{7n}}], L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.C{1n}, L.P{L.V{3n}, L.P{L.C{1n}, L.V{4n}}}}}}, L.P{L.P{L.C{28n}, L.P{L.M{3n, L.V{0n}}, L.M{2n, L.V{1n}}}}, L.V{4n}}, (h, (g, {==})))

# its high half is known, so 7 bytes are enough
def ptr.size(q: Bk.Quan, d: Bool, +p: Nat) -> K.Yes(Nat.is_le(Sc.Sleb.room(10n, Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(d, 2n))), U32.from_nat(p)), 7n)):
  match q d:
    case Bk.Quan.Q0{} False{}:
      Nu.high(Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(d, 2n))), U32.from_nat(p), {==}, {==}, {==})
    case _ True{}:
      Nu.high(Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(d, 2n))), U32.from_nat(p), {==}, {==}, {==})
    case Bk.Quan.Q1{} False{}:
      Nu.high(Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(d, 2n))), U32.from_nat(p), {==}, {==}, {==})
    case Bk.Quan.Q2{} False{}:
      Nu.high(Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(d, 2n))), U32.from_nat(p), {==}, {==}, {==})
def tup(w: Pi.Reg, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +p: Nat, +q: Bk.Quan, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Ins, +na: Nat, +nb: Nat, +cx: Ctx(r, o, late, t, w, p), +ha: Pi.Cheap(a, na), +hb: Pi.Cheap(b, nb)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.cell{Nt.Cell.pair{q}, [a, b], c}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(Nat.add(8n, Nat.add(Nat.mul(2n, r), Nat.mul(2n, o))), Nat.add(na, Nat.add(nb, Nat.add(add.of2(r, o), 1n+Nat.add(Dx(l), z.Here(c, l, t, w, p)))))))):
  match w:
    case Pi.Reg.global{}:
      +t2 = Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, Nat.add(p, 16n)))
      +t1 = Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.global{}, p), 2n))
      node([Pi.Pc.op{Em.Opcode.unreachable{}}, Pi.Pc.code{Em.Put.set(U32.from_nat(l), t1), 5n}], r, o, late, t, Pi.Reg.global{}, p, [na, nb, Nat.add(add.of2(r, o), 1n+Nat.add(Dx(l), Z(t2)))], cx, L.P{L.P{L.C{8n}, L.P{L.M{2n, L.V{1n}}, L.M{2n, L.V{2n}}}}, L.p.V2()}, L.le([add.of2(r, o), Z(Em.Put.set(U32.from_nat(l), t1)), (1n+Nat.add(Dx(l), Z(t2)))], [L.F{L.V{1n}, L.V{2n}}], L.V{1n}, L.P{L.V{0n}, L.V{2n}}, (K.le.mono(1n+Dx(l), Z(t1), Z(t2), past2(c, U32.from_nat(1n+l), t, Pi.Reg.global{}, p)), {==})), {==})
    case Pi.Reg.local{+h}:
      +t11: L.E = L.P{L.C{10n}, L.P{L.M{2n, L.V{0n}}, L.M{2n, L.V{1n}}}}
      +t10 = Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(False{}, 2n)))
      +t8 = Em.Cell.seen(Nt.Cell.pair{q}, [a, b])
      +t7 = Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.local{h}, Nat.add(p, 16n)))
      +t5 = Em.Ins.put(c, U32.from_nat(1n+l), Em.At.past(Pi.Here(t, Pi.Reg.local{h}, p), 2n))
      +t4 = left(r, o, late, t, Pi.Reg.local{h}, p, cx)
      +hh = hp(r, o, late, t, h, p, cx)
      node([Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{a, 3n}, Pi.Pc.get{h}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.exp{b, 4n}, Pi.Pc.store{U32.add(U32.from_nat(p), 8)}, Pi.Pc.store{U32.from_nat(p)}, Pi.Pc.code{Em.New.put(t8, Nt.Cell.pair{q}, [a, b], h, U32.from_nat(p), Em.Put.set(U32.from_nat(l), t5)), 5n}], r, o, late, t, Pi.Reg.local{h}, p, [na, nb, Nat.add(add.of2(r, o), 1n+Nat.add(Dx(l), Z(t7)))], cx, L.P{L.P{L.C{8n}, L.P{L.M{2n, L.V{1n}}, L.M{2n, L.V{2n}}}}, L.p.V2()}, (hh, (ha, (hh, (hb, (near(o, p, t4), (off(o, p, t4), (+x = {Em.Put.set(U32.from_nat(l), t5) : Pi.Is()}; +t9 = Em.Flags.put([b], h, U32.add(U32.from_nat(p), 8), Em.Put.or(x)); +t6 = flag.put(b, Nil{}, r, o, h, U32.add(U32.from_nat(p), 8), Em.Put.or(x), hh, two(o, p, t4), near(o, p, t4)); +t3 = L.le([r, o, Z(Em.Flags.put([a, b], h, U32.from_nat(p), Em.Put.or(x))), Z(t9), Z(Em.Put.or(x))], [L.F{L.V{2n}, L.P{L.p.C9(), L.V{3n}}}, L.F{L.V{3n}, L.P{L.p.C9(), L.V{4n}}}], L.V{2n}, L.P{L.P{L.C{10n}, L.P{L.M{2n, L.V{0n}}, L.M{2n, L.V{1n}}}}, L.V{4n}}, (flag.put(a, [b], r, o, h, U32.from_nat(p), Em.Put.or(x), hh, two(o, p, t4), off(o, p, t4)), (t6, {==}))); +z = Z(t5); +y = Z(t7); K.le.trans(Z(Em.New.put(t8, Nt.Cell.pair{q}, [a, b], h, U32.from_nat(p), x)), Nat.add(add.of2(r, o), Z(x)), Nat.add(add.of2(r, o), 1n+Nat.add(Dx(l), y)), {\{Em.Known.no: ptr.known(r, o, Lk.Uleb.room(h), Sc.Sleb.room(10n, t10, U32.from_nat(p)), Z(x), hh, ptr.size(q, False{}, p)); \{Em.Known.yes: ptr.known(r, o, Lk.Uleb.room(h), Sc.Sleb.room(10n, Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(True{}, 2n))), U32.from_nat(p)), Z(x), hh, ptr.size(q, True{}, p)); \{Em.Known.part: L.le([r, o, Lk.Uleb.room(h), Sc.Sleb.room(10n, t10, U32.from_nat(p)), Z(Em.Flags.of(Nt.Cell.pair{q}, [a, b], h, U32.from_nat(p), Em.Put.or(x))), Z(x)], [L.F{L.V{2n}, L.V{0n}}, L.F{L.V{3n}, L.C{7n}}, L.F{L.V{4n}, L.P{t11, L.P{L.C{1n}, L.V{5n}}}}], L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.C{1n}, L.P{L.V{3n}, L.P{L.C{8n}, L.V{4n}}}}}}, L.P{L.P{L.C{28n}, L.P{L.M{3n, L.V{0n}}, L.M{2n, L.V{1n}}}}, L.V{5n}}, (hh, (ptr.size(q, False{}, p), ({\{Bk.Quan.Q0: L.le([r, o, Z(t9), Z(Em.Put.or(x))], [L.F{L.V{2n}, L.P{L.p.C9(), L.V{3n}}}], L.V{2n}, L.P{t11, L.V{3n}}, (t6, {==})); \{Bk.Quan.Q1: t3; \{Bk.Quan.Q2: t3; \{}}}} : @q2: Bk.Quan -> K.Yes(Nat.is_le(Z(Em.Flags.of(Nt.Cell.pair{q2}, [a, b], h, U32.from_nat(p), Em.Put.or(x))), Nat.add(Nat.add(10n, Nat.add(Nat.mul(2n, r), Nat.mul(2n, o))), Z(Em.Put.or(x)))))}(q), {==})))); \{}}}} : @k2: Em.Known -> K.Yes(Nat.is_le(Z(Em.New.put(k2, Nt.Cell.pair{q}, [a, b], h, U32.from_nat(p), x)), Nat.add(add.of2(r, o), Z(x))))}(t8), K.le.mono(add.of2(r, o), 1n+Nat.add(Dx(l), z), 1n+Nat.add(Dx(l), y), K.le.mono(Dx(l), z, y, past2(c, U32.from_nat(1n+l), t, Pi.Reg.local{h}, p))))))))))), {==})

# whether the word on the stack is the constructor k
def is.ctor(s: Nt.Special, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p)) ->
  K.Yes(Nat.is_le(Z(Em.Is.ctor(s, k, t, x)), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x)))):
  match s:
    case Nt.Special.zero{}:
      +ht = tmp(r, o, late, t, w, p, cx)
      nodes(Em.Is.ctor(Nt.Special.zero{}, k, t, x), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.word{Nt.Wd.nat{0n}, 8n}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.op{Em.Opcode.or32{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{28n}, L.M{2n, L.V{1n}}}, L.V{3n}}, (ht, ({==}, (ht, K.le.refl(Z(x))))), {==}, {==}, {==})
    case Nt.Special.succ{}:
      +ht2 = tmp(r, o, late, t, w, p, cx)
      nodes(Em.Is.ctor(Nt.Special.succ{}, k, t, x), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.num{Em.Hi(Em.Kind.nat(), Em.Flag.data()), 1, 7n}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.num{0, 4294967295, 5n}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.op{Em.Opcode.or32{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{28n}, L.M{2n, L.V{1n}}}, L.V{3n}}, (ht2, ({==}, (Pi.big.low(), (ht2, K.le.refl(Z(x)))))), {==}, {==}, {==})
    case Nt.Special.wnil{}:
      +ht3 = tmp(r, o, late, t, w, p, cx)
      nodes(Em.Is.ctor(Nt.Special.wnil{}, k, t, x), Nat.add(Nat.add(28n, Nat.mul(2n, r)), Z(x)), [Pi.Pc.tee{t}, Pi.Pc.word{Nt.Wd.word{0n, WNil{}}, 8n}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.op{Em.Opcode.or32{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{28n}, L.M{2n, L.V{1n}}}, L.V{3n}}, (ht3, ({==}, (ht3, K.le.refl(Z(x))))), {==}, {==}, {==})
    case Nt.Special.wcon{}:
      +ht4 = tmp(r, o, late, t, w, p, cx)
      node([Pi.Pc.tee{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, Em.Kind.word(1n)}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.i64{0, 32}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.op{Em.Opcode.or32{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{28n}, L.M{2n, L.V{1n}}}, L.V{3n}}, (ht4, (ht4, K.le.refl(Z(x)))), {==})
    case Nt.Special.u32{}:
      +ht5 = tmp(r, o, late, t, w, p, cx)
      node([Pi.Pc.tee{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, Em.Kind.u32()}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.op{Em.Opcode.or32{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{28n}, L.M{2n, L.V{1n}}}, L.V{3n}}, (ht5, (ht5, K.le.refl(Z(x)))), {==})
    case Nt.Special.none{}:
      node([Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.kind{k}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{28n}, L.M{2n, L.V{1n}}}, L.V{3n}}, K.le.refl(Z(x)), {==})

# the flags of a cell of n fields
def flags.few(n: Nat, few: K.Yes(Nat.is_lt(n, 16n))) -> K.Yes(Nat.is_le(Sc.Sleb.room(10n, 0, U32.or(Em.Flag.ptr(), U32.from_nat(n))), 1n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n++j:
      K.lt.zero(K.Yes(Nat.is_le(Sc.Sleb.room(10n, 0, U32.or(Em.Flag.ptr(), U32.from_nat(16n+j))), 1n)), j, few)

# whether it has n fields
def count(n: Nat, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: K.Yes(Nat.is_lt(n, 16n))) ->
  K.Yes(Nat.is_le(Z(Em.Is.count(n, x)), Nat.add(9n, Z(x)))):
  match n:
    case 0n:
      node([Pi.Pc.i64{0, 32}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 63}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.i64{0, Em.Flag.data()}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.C{9n}, L.V{3n}}, K.le.refl(Z(x)), {==})
    case 1n+(+m):
      %Equal.sym(Bool, Nat.is_lt(m, 15n), True{}, Bo.to(True{}, Cmp.is_lt(Nat.cmp(m, 15n)), Equal.sym(Bool, Cmp.is_lt(Nat.cmp(m, 15n)), True{}, few), {==})) : K.Yes(Nat.is_le(Z(Em.Is.count.if(_, 1n+m, x)), Nat.add(9n, Z(x))))
      node([Pi.Pc.i64{0, 32}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 47}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.num{0, U32.or(Em.Flag.ptr(), U32.from_nat(1n+m)), 1n}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.C{9n}, L.V{3n}}, (flags.few(1n+m, few), K.le.refl(Z(x))), {==})

# whether it is the constructor k with a cell of n fields
def cell(n: Nat, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: K.Yes(Nat.is_lt(n, 16n))) ->
  K.Yes(Nat.is_le(Z(Em.Is.cell(n, k, x)), Nat.add(20n, Z(x)))):
  match n:
    case 0n:
      node([Pi.Pc.ctor{k, Em.Flag.data(), 0}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.C{20n}, L.V{3n}}, K.le.refl(Z(x)), {==})
    case 1n+(+m):
      %Equal.sym(Bool, Nat.is_lt(m, 15n), True{}, Bo.to(True{}, Cmp.is_lt(Nat.cmp(m, 15n)), Equal.sym(Bool, Cmp.is_lt(Nat.cmp(m, 15n)), True{}, few), {==})) : K.Yes(Nat.is_le(Z(Em.Is.cell.if(_, 1n+m, k, x)), Nat.add(20n, Z(x))))
      node([Pi.Pc.mask{Em.Mask.no_data{}}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.ctor{k, U32.or(Em.Flag.ptr(), U32.from_nat(1n+m)), 0}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.C{20n}, L.V{3n}}, K.le.refl(Z(x)), {==})

def fields.any(same: Bool, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: K.Yes(Nat.is_lt(n, 16n))) ->
  K.Yes(Nat.is_le(Z(Em.Is.fields.if(same, n, t, x)), Nat.add(Nat.add(22n, Nat.mul(2n, r)), Z(x)))):
  match same:
    case True{}:
      +ht = tmp(r, o, late, t, w, p, cx)
      K.le.trans(Z(Em.Is.fields.if(True{}, n, t, x)), Nat.add(Nat.add(12n, Nat.mul(2n, r)), Nat.add(10n, Z(x))), Nat.add(Nat.add(22n, Nat.mul(2n, r)), Z(x)), nodes(Em.Is.fields.if(True{}, n, t, x), Nat.add(Nat.add(12n, Nat.mul(2n, r)), Nat.add(10n, Z(x))), [Pi.Pc.tee{t}, num.Hi(), Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.get{t}, Pi.Pc.code{Em.Is.count(n, Em.Put.either(x)), 3n}], r, o, late, t, w, p, [Nat.add(10n, Z(x))], cx, L.P{L.P{L.C{12n}, L.M{2n, L.V{1n}}}, L.V{3n}}, (ht, (Pi.big.label(), (ht, count(n, r, o, late, l, t, w, p, Em.Put.either(x), cx, few)))), {==}, {==}, {==}), L.le([r, o, Z(x)], Nil{}, L.P{L.P{L.C{12n}, L.M{2n, L.V{0n}}}, L.P{L.C{10n}, L.V{2n}}}, L.P{L.P{L.C{22n}, L.M{2n, L.V{0n}}}, L.V{2n}}, {==}))
    case False{}:
      +ht2 = tmp(r, o, late, t, w, p, cx)
      K.le.trans(Z(Em.Is.fields.if(False{}, n, t, x)), Nat.add(Nat.add(12n, Nat.mul(2n, r)), Nat.add(10n, Z(x))), Nat.add(Nat.add(22n, Nat.mul(2n, r)), Z(x)), nodes(Em.Is.fields.if(False{}, n, t, x), Nat.add(Nat.add(12n, Nat.mul(2n, r)), Nat.add(10n, Z(x))), [Pi.Pc.tee{t}, num.Hi(), Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.op{Em.Opcode.eqz32{}}, Pi.Pc.get{t}, Pi.Pc.code{Em.Is.count(n, Em.Put.both(x)), 3n}], r, o, late, t, w, p, [Nat.add(10n, Z(x))], cx, L.P{L.P{L.C{12n}, L.M{2n, L.V{1n}}}, L.V{3n}}, (ht2, (Pi.big.label(), (ht2, count(n, r, o, late, l, t, w, p, Em.Put.both(x), cx, few)))), {==}, {==}, {==}), L.le([r, o, Z(x)], Nil{}, L.P{L.P{L.C{12n}, L.M{2n, L.V{0n}}}, L.P{L.C{10n}, L.V{2n}}}, L.P{L.P{L.C{22n}, L.M{2n, L.V{0n}}}, L.V{2n}}, {==}))

# more room than is needed
def room(+z: Nat, +x: Nat, +a: Nat, +b: Nat, h: K.Yes.of5(z, a, x), g: K.Yes(Nat.is_le(a, b))) -> K.Yes.of5(z, b, x):
  L.le([z, x, a, b], [L.f.V4(), L.F{L.V{2n}, L.V{3n}}], L.V{0n}, L.P{L.V{3n}, L.V{1n}}, (h, (g, {==})))

# whether the constructor on the stack, of the label s, has n fields
def is.fields(s: Nt.Special, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: K.Yes(Nat.is_lt(n, 16n))) ->
  K.Yes(Nat.is_le(Z(Em.Is.fields(s, n, t, x)), Nat.add(Nat.add(22n, Nat.mul(2n, r)), Z(x)))):
  match s:
    case Nt.Special.zero{}:
      fields.any(Te2.is_eq.of2(s, n), r, o, late, l, t, w, p, n, x, cx, few)
    case Nt.Special.succ{}:
      fields.any(Te2.is_eq.of2(s, n), r, o, late, l, t, w, p, n, x, cx, few)
    case Nt.Special.wnil{}:
      fields.any(Te2.is_eq.of2(s, n), r, o, late, l, t, w, p, n, x, cx, few)
    case Nt.Special.wcon{}:
      fields.any(Te2.is_eq.of2(s, n), r, o, late, l, t, w, p, n, x, cx, few)
    case Nt.Special.u32{}:
      fields.any(Te2.is_eq.of2(s, n), r, o, late, l, t, w, p, n, x, cx, few)
    case Nt.Special.none{}:
      room(Z(Em.Is.count(n, x)), Z(x), 9n, Nat.add(22n, Nat.mul(2n, r)), count(n, r, o, late, l, t, w, p, x, cx, few), {==})

def exact.any(same: Bool, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nt.Special, +k: List<&2, Word(8n)>, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: K.Yes(Nat.is_lt(n, 16n))) ->
  K.Yes(Nat.is_le(Z(Em.Is.exact.if(same, s, k, n, t, x)), Nat.add(Nat.add(61n, Nat.mul(4n, r)), Z(x)))):
  match same:
    case True{}:
      +t1 = Te.get.packed(t, n, k, x)
      L.le([r, Z(Em.Is.ctor(s, k, t, t1)), Z(t1), Z(x)], [L.F{L.V{1n}, L.P{L.C{28n}, L.P{L.M{2n, L.V{0n}}, L.V{2n}}}}, L.F{L.V{2n}, L.P{L.P{L.C{33n}, L.M{2n, L.V{0n}}}, L.V{3n}}}], L.V{1n}, L.P{L.P{L.C{61n}, L.M{4n, L.V{0n}}}, L.V{3n}}, (is.ctor(s, r, o, late, l, t, w, p, k, t1, cx), ((+ht = tmp(r, o, late, t, w, p, cx); K.le.trans(Z(t1), Nat.add(Nat.add(11n, Nat.mul(2n, r)), Nat.add(22n, Z(x))), Nat.add(Nat.add(33n, Nat.mul(2n, r)), Z(x)), nodes(t1, Nat.add(Nat.add(11n, Nat.mul(2n, r)), Nat.add(22n, Z(x))), [Pi.Pc.get{t}, num.Hi(), Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.get{t}, Pi.Pc.code{Em.Is.cell(n, k, Em.Put.either(Em.Put.both(x))), 3n}], r, o, late, t, w, p, [Nat.add(22n, Z(x))], cx, L.P{L.P{L.C{11n}, L.M{2n, L.V{1n}}}, L.V{3n}}, (ht, (Pi.big.label(), (ht, cell(n, r, o, late, l, t, w, p, k, Em.Put.either(Em.Put.both(x)), cx, few)))), {==}, {==}, {==}), L.le([r, o, Z(x)], Nil{}, L.P{L.P{L.C{11n}, L.M{2n, L.V{0n}}}, L.P{L.C{22n}, L.V{2n}}}, L.P{L.P{L.C{33n}, L.M{2n, L.V{0n}}}, L.V{2n}}, {==}))), {==})))
    case False{}:
      room(Z(Em.Is.cell(n, k, x)), Z(x), 20n, Nat.add(61n, Nat.mul(4n, r)), cell(n, r, o, late, l, t, w, p, k, x, cx, few), {==})

# whether it is the constructor k, of the label s, with n fields
def is.exact(s: Nt.Special, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: List<&2, Word(8n)>, +n: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +few: K.Yes(Nat.is_lt(n, 16n))) ->
  K.Yes(Nat.is_le(Z(Em.Is.exact(s, k, n, t, x)), Nat.add(Nat.add(61n, Nat.mul(4n, r)), Z(x)))):
  match s:
    case Nt.Special.zero{}:
      exact.any(Te2.is_eq.of2(s, n), r, o, late, l, t, w, p, s, k, n, x, cx, few)
    case Nt.Special.succ{}:
      exact.any(Te2.is_eq.of2(s, n), r, o, late, l, t, w, p, s, k, n, x, cx, few)
    case Nt.Special.wnil{}:
      exact.any(Te2.is_eq.of2(s, n), r, o, late, l, t, w, p, s, k, n, x, cx, few)
    case Nt.Special.wcon{}:
      exact.any(Te2.is_eq.of2(s, n), r, o, late, l, t, w, p, s, k, n, x, cx, few)
    case Nt.Special.u32{}:
      exact.any(Te2.is_eq.of2(s, n), r, o, late, l, t, w, p, s, k, n, x, cx, few)
    case Nt.Special.none{}:
      room(Z(Em.Is.cell(n, k, x)), Z(x), 20n, Nat.add(61n, Nat.mul(4n, r)), cell(n, r, o, late, l, t, w, p, k, x, cx, few), {==})

# the field i of a constructor of the label s
def field(s: Nt.Special, i: Nat, +r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +x: Pi.Is(), +cx: Ctx(r, o, late, t, w, p), +hi: K.Yes(Nat.is_lt(i, 16n))) ->
  K.Yes(Nat.is_le(Z(Em.Field.put(s, i, t, x)), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)))):
  match s i:
    case Nt.Special.none{} +j:
      node([Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(j), 1n}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{47n}, L.M{4n, L.V{1n}}}, L.V{3n}}, (Pi.near(j, hi), K.le.refl(Z(x))), {==})
    case Nt.Special.succ{} +j:
      +ht = tmp(r, o, late, t, w, p, cx)
      nodes(Em.Field.put(Nt.Special.succ{}, j, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, num.Hi(), Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.get{t}, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.sub{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(j), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{47n}, L.M{4n, L.V{1n}}}, L.V{3n}}, (ht, (Pi.big.label(), ((ht, Unit{}), ((ht, (Pi.near(j, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})
    case Nt.Special.zero{} +j:
      +ht2 = tmp(r, o, late, t, w, p, cx)
      nodes(Em.Field.put(Nt.Special.zero{}, j, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, num.Hi(), Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.get{t}, Pi.Pc.num{Em.Hi(33, 0), 0, 7n}, Pi.Pc.op{Em.Opcode.add{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(j), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{47n}, L.M{4n, L.V{1n}}}, L.V{3n}}, (ht2, (Pi.big.label(), ((ht2, (Pi.big.bool(), Unit{})), ((ht2, (Pi.near(j, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})
    case Nt.Special.wnil{} +j:
      +ht3 = tmp(r, o, late, t, w, p, cx)
      nodes(Em.Field.put(Nt.Special.wnil{}, j, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, num.Hi(), Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.get{t}, Pi.Pc.num{Em.Hi(33, 0), 0, 7n}, Pi.Pc.op{Em.Opcode.add{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(j), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{47n}, L.M{4n, L.V{1n}}}, L.V{3n}}, (ht3, (Pi.big.label(), ((ht3, (Pi.big.bool(), Unit{})), ((ht3, (Pi.near(j, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})
    case Nt.Special.u32{} +j:
      +ht4 = tmp(r, o, late, t, w, p, cx)
      nodes(Em.Field.put(Nt.Special.u32{}, j, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, num.Hi(), Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.get{t}, Pi.Pc.num{Em.Hi(33, 0), 0, 7n}, Pi.Pc.op{Em.Opcode.add{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(j), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{47n}, L.M{4n, L.V{1n}}}, L.V{3n}}, (ht4, (Pi.big.label(), ((ht4, (Pi.big.bool(), Unit{})), ((ht4, (Pi.near(j, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})
    case Nt.Special.wcon{} 0n:
      +ht5 = tmp(r, o, late, t, w, p, cx)
      nodes(Em.Field.put(Nt.Special.wcon{}, 0n, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, num.Hi(), Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.word{Nt.Wd.ctor{Nt.Name.bool(True{})}, 11n}, Pi.Pc.word{Nt.Wd.ctor{Nt.Name.bool(False{})}, 11n}, Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.op{Em.Opcode.select{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{47n}, L.M{4n, L.V{1n}}}, L.V{3n}}, (ht5, (Pi.big.label(), (({==}, ({==}, (ht5, Unit{}))), ((ht5, (Pi.near(0n, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})
    case Nt.Special.wcon{} 1n+(+j):
      +ht6 = tmp(r, o, late, t, w, p, cx)
      nodes(Em.Field.put(Nt.Special.wcon{}, 1n+j, t, x), Nat.add(Nat.add(47n, Nat.mul(4n, r)), Z(x)), [Pi.Pc.tee{t}, num.Hi(), Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.get{t}, Pi.Pc.mask{Em.Mask.high{}}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.num{Em.Hi(1, 0), 0, 6n}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.get{t}, Pi.Pc.num{0, 4294967295, 5n}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.or{}}], [Pi.Pc.get{t}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(1n+j), 1n}]}, Pi.Pc.code{x, 3n}], r, o, late, t, w, p, [Z(x)], cx, L.P{L.P{L.C{47n}, L.M{4n, L.V{1n}}}, L.V{3n}}, (ht6, (Pi.big.label(), ((ht6, ({==}, (ht6, (Pi.big.low(), Unit{})))), ((ht6, (Pi.near(1n+j, hi), Unit{})), K.le.refl(Z(x)))))), {==}, {==}, {==})

# the same for a function that is known
def fun.dead(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +g: Nt.Fn, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(Nt.Exp.imm{Nt.Wd.fun{g}}, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g}}, Sl.Call.words(True{}, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k)}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(39n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))))):
  nodes(Em.Ins.put(Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g}}, Sl.Call.words(True{}, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k)}, U32.from_nat(l), Pi.Here(t, w, p)), Nat.add(39n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))), [Pi.Pc.save{}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.fun{g}}, 3n}, Pi.Pc.exp{x, 5n}, Pi.Pc.exp{k, 4n}, Pi.Pc.word{Nt.Wd.nil{}, 8n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.fun{g}}, 3n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(4n)}], r, o, late, t, w, p, [a, b, c], cx, L.P{L.C{39n}, L.P{L.M{2n, L.V{0n}}, L.P{L.V{4n}, L.P{L.M{5n, L.V{3n}}, L.V{5n}}}}}, (hf, (hx, (hk, (Pi.wd.nil(), (hf, Unit{}))))), {==}, {==}, {==})

# call the function f, whose argument is dead
def app.dead(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(f, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(True{}, f, x, k)}, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(39n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))))):
  nodes(Em.Ins.put(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(True{}, f, x, k)}, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p)), Nat.add(39n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))), [Pi.Pc.exp{f, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 10}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.save{}, Pi.Pc.exp{f, 3n}, Pi.Pc.exp{x, 5n}, Pi.Pc.exp{k, 4n}, Pi.Pc.word{Nt.Wd.nil{}, 8n}, Pi.Pc.exp{f, 3n}, Pi.Pc.i64{0, 37}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.exp{f, 3n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}], [Pi.Pc.exp{f, 3n}]}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(4n)}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], r, o, late, t, w, p, [a, b, c], cx, L.P{L.C{39n}, L.P{L.M{2n, L.V{0n}}, L.P{L.V{4n}, L.P{L.M{5n, L.V{3n}}, L.V{5n}}}}}, (hf, ((hf, (hx, (hk, (Pi.wd.nil(), (hf, ((hf, ({==}, Unit{})), ((hf, Unit{}), Unit{}))))))), (Unit{}, Unit{}))), {==}, {==}, {==})

# the same for a function that is known
def fun.live(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +g: Nt.Fn, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(Nt.Exp.imm{Nt.Wd.fun{g}}, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g}}, Sl.Call.words(False{}, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k)}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(31n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))))):
  node([Pi.Pc.save{}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.fun{g}}, 3n}, Pi.Pc.exp{x, 5n}, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.fun{g}}, 3n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(3n)}], r, o, late, t, w, p, [a, b, c], cx, L.P{L.C{31n}, L.P{L.M{2n, L.V{0n}}, L.P{L.V{4n}, L.P{L.M{5n, L.V{3n}}, L.V{5n}}}}}, (hf, (hx, (hk, (hf, Unit{})))), {==})

# call the function f, whose argument is live
def app.live(+r: Nat, +o: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +a: Nat, +b: Nat, +c: Nat, +cx: Ctx(r, o, late, t, w, p), +hf: Pi.Cheap(f, a), +hx: Pi.Cheap(x, c), +hk: Pi.Cheap(k, b)) ->
  K.Yes(Nat.is_le(Z(Em.Ins.put(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(False{}, f, x, k)}, Sl.Ins.stuck()}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(31n, Nat.add(Nat.mul(2n, By.Late(late, r, o)), Nat.add(b, Nat.add(Nat.mul(5n, a), c)))))):
  node([Pi.Pc.exp{f, 3n}, Pi.Pc.i64{0, 39}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.i64{0, 10}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.save{}, Pi.Pc.exp{f, 3n}, Pi.Pc.exp{x, 5n}, Pi.Pc.exp{k, 4n}, Pi.Pc.exp{f, 3n}, Pi.Pc.i64{0, 37}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.exp{f, 3n}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}], [Pi.Pc.exp{f, 3n}]}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.goto{Em.Type.words(3n)}], [Pi.Pc.save{}, Pi.Pc.i64{0, 2}]}], r, o, late, t, w, p, [a, b, c], cx, L.P{L.C{31n}, L.P{L.M{2n, L.V{0n}}, L.P{L.V{4n}, L.P{L.M{5n, L.V{3n}}, L.V{5n}}}}}, (hf, ((hf, (hx, (hk, (hf, ((hf, ({==}, Unit{})), ((hf, Unit{}), Unit{})))))), (Unit{}, Unit{}))), {==})
