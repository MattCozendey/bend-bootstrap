# flat: the bytes of a function are at most its cost
# ==================================================
#
# The count of a function (bytes.bend: Fun.cost) has three numbers, for the three classes. Which
# one holds depends on how many locals the code has in the end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../Link/proofs/locals.bend as Lc
import ../../../Select/impl.bend as Sl
import ../../../../Shared/proofs/lin.bend as L
import ../../Build/proofs/status_code.bend as Sc
import ./bare.bend as Ba
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_fun.bend as Fu
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/proofs/arith.bend as A
import ../../shared/leb.bend as Leb
import ../../../../Shared/proofs/eight.bend as Eig
import ../../../Spirv/Link/proofs/terms.bend as Te

# a function has 1 to 4 words
def add.of2(+nw: Nat) -> Nat:
  Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, Nat.add(nw, 0n))))))))))))))))))))))))))))))))

def Four(nw: Nat) -> Data:
  match nw:
    case 1n:
      Unit
    case 2n:
      Unit
    case 3n:
      Unit
    case 4n:
      Unit
    case _:
      Empty

def tested.top(m: Nat, +f: Nt.Fn, +nw: Nat, +i: Nt.Ins) -> {Fi.Top(Fu.Tested(m, f, nw, i), nw) == Fi.Top(i, nw) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      %Equal.sym(Nat, Lc.Last(i, nw, Nat.max(nw, 0n)), Nat.max(Fi.Top(i, nw), Nat.max(nw, 0n)), Fi.last.max(i, nw, Nat.max(nw, 0n))) : {_ == Fi.Top(i, nw) : Nat}
      %Equal.sym(Nat, Nat.max(nw, 0n), nw, A.max.zero(nw)) : {Nat.max(Fi.Top(i, nw), _) == Fi.Top(i, nw) : Nat}
      Fi.max.more(Fi.Top(i, nw), nw, Fi.top.ge(i, nw))

# the bytes of the test, for each place of the register hp
def Room(w: Pi.Reg, r: Nat) -> Nat:
  match w:
    case Pi.Reg.global{}:
      20n
    case Pi.Reg.local{_}:
      19n+r

# it takes x8 bytes to push the words that it asks for, in bytes, and x1 to push their number
def Asks(m: Nat, +x8: Nat, +x1: Nat) -> Data:
  match m:
    case 0n:
      Unit
    case 1n+(+q):
      K.P2(Pi.Cheap(Nt.Exp.imm{Nt.Wd.adr{1n+q}}, x8), Pi.Cheap(Nt.Exp.imm{Nt.Wd.num{1n+q}}, x1))

def tested.size(m: Nat, nw: Nat, w: Pi.Reg, +r: Nat, +o: Nat, +t: U32, +f: Nt.Fn, +i: Nt.Ins, +x8: Nat, +x1: Nat, four: Four(nw), asks: Asks(m, x8, x1), +cx: In.Ctx(r, o, False{}, t, w, 0n)) ->
  K.Yes(Nat.is_le(In.Z(Em.Ins.put(Fu.Tested(m, f, nw, i), U32.from_nat(nw), Pi.Here(t, w, 0n))), Nat.add(Nat.add(Room(w, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, nw)))), In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(t, w, 0n)))))):
  match m nw w:
    case 0n +k +v:
      L.le.up(Nat.add(Room(v, r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, k)))), In.Z(Em.Ins.put(i, U32.from_nat(k), Pi.Here(t, v, 0n))))
    case 1n+(+q) 1n Pi.Reg.global{}:
      (h8, h1) = asks
      +t1 = Em.Ins.put(i, U32.from_nat(1n), Pi.Here(t, Pi.Reg.global{}, 0n))
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(1n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 1n, i), U32.from_nat(1n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{2n}}}}, L.V{3n}}, (In.node([Pi.Pc.reg{1}, Pi.Pc.reg{0}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(1n)}, 1n}], [Pi.Pc.code{t1, 6n}]}], r, o, False{}, t, Pi.Reg.global{}, 0n, [x8, x1, 2n, In.Z(t1)], cx, L.P{L.C{20n}, L.P{L.V{3n}, L.p.V5()}}, (h8, (({==}, (h1, (Fu.hdr0(f), ({==}, Unit{})))), (K.le.refl(In.Z(t1)), Unit{}))), {==}), {==}))
    case 1n+(+q) 1n Pi.Reg.local{+h}:
      (h8, h1) = asks
      +t2 = Em.Ins.put(i, U32.from_nat(1n), Pi.Here(t, Pi.Reg.local{h}, 0n))
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(1n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 1n, i), U32.from_nat(1n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{2n}}}}, L.V{3n}}, ((+hh = In.hp(r, o, False{}, t, h, 0n, cx); In.node([Pi.Pc.reg{1}, Pi.Pc.get{h}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(1n)}, 1n}], [Pi.Pc.code{t2, 6n}]}], r, o, False{}, t, Pi.Reg.local{h}, 0n, [x8, x1, 2n, In.Z(t2)], cx, L.P{L.P{L.C{19n}, L.V{1n}}, L.P{L.V{3n}, L.p.V5()}}, (hh, (h8, (({==}, (h1, (Fu.hdr0(f), ({==}, Unit{})))), (K.le.refl(In.Z(t2)), Unit{})))), {==})), {==}))
    case 1n+(+q) 2n Pi.Reg.global{}:
      (h8, h1) = asks
      +t3 = Em.Ins.put(i, U32.from_nat(2n), Pi.Here(t, Pi.Reg.global{}, 0n))
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(2n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 2n, i), U32.from_nat(2n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{4n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{4n}}}}, L.V{3n}}, (In.node([Pi.Pc.reg{1}, Pi.Pc.reg{0}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(2n)}, 1n}], [Pi.Pc.code{t3, 6n}]}], r, o, False{}, t, Pi.Reg.global{}, 0n, [x8, x1, 2n, In.Z(t3)], cx, L.P{L.C{20n}, L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.M{2n, L.V{5n}}, L.V{6n}}}}}, (h8, (({==}, ({==}, (h1, (Fu.hdr0(f), ({==}, Unit{}))))), (K.le.refl(In.Z(t3)), Unit{}))), {==}), {==}))
    case 1n+(+q) 2n Pi.Reg.local{+h}:
      (h8, h1) = asks
      +t4 = Em.Ins.put(i, U32.from_nat(2n), Pi.Here(t, Pi.Reg.local{h}, 0n))
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(2n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 2n, i), U32.from_nat(2n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{4n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{4n}}}}, L.V{3n}}, ((+hh = In.hp(r, o, False{}, t, h, 0n, cx); In.node([Pi.Pc.reg{1}, Pi.Pc.get{h}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(2n)}, 1n}], [Pi.Pc.code{t4, 6n}]}], r, o, False{}, t, Pi.Reg.local{h}, 0n, [x8, x1, 2n, In.Z(t4)], cx, L.P{L.P{L.C{19n}, L.V{1n}}, L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.M{2n, L.V{5n}}, L.V{6n}}}}}, (hh, (h8, (({==}, ({==}, (h1, (Fu.hdr0(f), ({==}, Unit{}))))), (K.le.refl(In.Z(t4)), Unit{})))), {==})), {==}))
    case 1n+(+q) 3n Pi.Reg.global{}:
      (h8, h1) = asks
      +t5 = Em.Ins.put(i, U32.from_nat(3n), Pi.Here(t, Pi.Reg.global{}, 0n))
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(3n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 3n, i), U32.from_nat(3n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{6n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{6n}}}}, L.V{3n}}, (In.node([Pi.Pc.reg{1}, Pi.Pc.reg{0}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{2n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(3n)}, 1n}], [Pi.Pc.code{t5, 6n}]}], r, o, False{}, t, Pi.Reg.global{}, 0n, [x8, x1, 2n, In.Z(t5)], cx, L.P{L.C{20n}, L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.M{3n, L.V{5n}}, L.V{6n}}}}}, (h8, (({==}, ({==}, ({==}, (h1, (Fu.hdr0(f), ({==}, Unit{})))))), (K.le.refl(In.Z(t5)), Unit{}))), {==}), {==}))
    case 1n+(+q) 3n Pi.Reg.local{+h}:
      (h8, h1) = asks
      +t6 = Em.Ins.put(i, U32.from_nat(3n), Pi.Here(t, Pi.Reg.local{h}, 0n))
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(3n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 3n, i), U32.from_nat(3n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{6n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{6n}}}}, L.V{3n}}, ((+hh = In.hp(r, o, False{}, t, h, 0n, cx); In.node([Pi.Pc.reg{1}, Pi.Pc.get{h}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{2n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(3n)}, 1n}], [Pi.Pc.code{t6, 6n}]}], r, o, False{}, t, Pi.Reg.local{h}, 0n, [x8, x1, 2n, In.Z(t6)], cx, L.P{L.P{L.C{19n}, L.V{1n}}, L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.M{3n, L.V{5n}}, L.V{6n}}}}}, (hh, (h8, (({==}, ({==}, ({==}, (h1, (Fu.hdr0(f), ({==}, Unit{})))))), (K.le.refl(In.Z(t6)), Unit{})))), {==})), {==}))
    case 1n+(+q) 4n Pi.Reg.global{}:
      (h8, h1) = asks
      +t7 = Em.Ins.put(i, U32.from_nat(4n), Pi.Here(t, Pi.Reg.global{}, 0n))
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(4n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 4n, i), U32.from_nat(4n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{8n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.C{20n}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{8n}}}}, L.V{3n}}, (In.node([Pi.Pc.reg{1}, Pi.Pc.reg{0}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{2n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{3n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(4n)}, 1n}], [Pi.Pc.code{t7, 6n}]}], r, o, False{}, t, Pi.Reg.global{}, 0n, [x8, x1, 2n, In.Z(t7)], cx, L.P{L.C{20n}, L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.M{4n, L.V{5n}}, L.V{6n}}}}}, (h8, (({==}, ({==}, ({==}, ({==}, (h1, (Fu.hdr0(f), ({==}, Unit{}))))))), (K.le.refl(In.Z(t7)), Unit{}))), {==}), {==}))
    case 1n+(+q) 4n Pi.Reg.local{+h}:
      (h8, h1) = asks
      +t8 = Em.Ins.put(i, U32.from_nat(4n), Pi.Here(t, Pi.Reg.local{h}, 0n))
      L.le([r, x8, x1, In.Z(Em.Ins.put(i, U32.from_nat(4n), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Fu.Tested(1n+q, f, 4n, i), U32.from_nat(4n), Pi.Here(t, w, 0n)))], [L.F{L.V{4n}, L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.C{8n}, L.V{3n}}}}}}], L.V{4n}, L.P{L.P{L.P{L.C{19n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{8n}}}}, L.V{3n}}, ((+hh = In.hp(r, o, False{}, t, h, 0n, cx); In.node([Pi.Pc.reg{1}, Pi.Pc.get{h}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.adr{1n+q}}, 3n}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.op{Em.Opcode.lt{}}, Pi.Pc.if{[Pi.Pc.exp{Nt.Exp.loc{0n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{1n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{2n}, 5n}, Pi.Pc.exp{Nt.Exp.loc{3n}, 5n}, Pi.Pc.exp{Nt.Exp.imm{Nt.Wd.num{1n+q}}, 4n}, Pi.Pc.word{Nt.Wd.hdr{0n, f}, 8n}, Pi.Pc.jump{Nt.Fn.rt{Sl.Rt.collect(4n)}, 1n}], [Pi.Pc.code{t8, 6n}]}], r, o, False{}, t, Pi.Reg.local{h}, 0n, [x8, x1, 2n, In.Z(t8)], cx, L.P{L.P{L.C{19n}, L.V{1n}}, L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.M{4n, L.V{5n}}, L.V{6n}}}}}, (hh, (h8, (({==}, ({==}, ({==}, ({==}, (h1, (Fu.hdr0(f), ({==}, Unit{}))))))), (K.le.refl(In.Z(t8)), Unit{})))), {==})), {==}))
    case 1n+_ 0n _:
      match four:
    case 1n+_ 5n+_ _:
      match four:

# The whole function
# ------------------

# where Emit keeps hp: in a local when the code makes cells
def Home(cells: Bool, m: U32) -> Pi.Reg:
  match cells:
    case False{}:
      Pi.Reg.global{}
    case True{}:
      Pi.Reg.local{U32.inc(m)}

def Begin(cells: Bool, r: Nat) -> Nat:
  match cells:
    case False{}:
      0n
    case True{}:
      3n+r

# its size and its locals, the register hp, and the code c
def body.load(cells: Bool, +m: U32, +ty: U32, +n: U32, +c: Nt.Ins, +r: Nat, +q: Nat, +y: Nat, a: K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(2, U32.sub(m, n))), q)), b: K.Yes(Nat.is_le(Lk.Uleb.room(U32.inc(m)), r)), h: K.Yes(Nat.is_le(In.Z(Em.Ins.put(c, n, Pi.Here(m, Home(cells, m), 0n))), y))) ->
  K.Yes(Nat.is_le(7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, cells}, ty, n, c)), Nat.add(Nat.add(10n, Nat.add(q, Begin(cells, r))), y))):
  match cells:
    case False{}:
      L.le([Lk.Uleb.room(U32.add(2, U32.sub(m, n))), q, In.Z(Em.Ins.put(c, n, Pi.Here(m, Pi.Reg.global{}, 0n))), y], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}], L.P{L.C{7n}, L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.C{1n}}}, L.P{L.V{2n}, L.C{1n}}}}, L.P{L.P{L.C{10n}, L.P{L.V{1n}, L.C{0n}}}, L.V{3n}}, (a, (h, {==})))
    case True{}:
      L.le([Lk.Uleb.room(U32.add(2, U32.sub(m, n))), q, In.Z(Em.Ins.put(c, n, Pi.Here(m, Pi.Reg.local{U32.inc(m)}, 0n))), y, Lk.Uleb.room(U32.inc(m)), r], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{4n}, L.V{5n}}], L.P{L.C{7n}, L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.C{1n}}}, L.P{L.P{L.C{2n}, L.P{L.C{1n}, L.P{L.V{4n}, L.V{2n}}}}, L.C{1n}}}}, L.P{L.P{L.C{10n}, L.P{L.V{1n}, L.P{L.C{3n}, L.V{5n}}}}, L.V{3n}}, (a, (h, (b, {==}))))

# in any class: g are the bytes that the first locals give back, s those of other functions
def body.class(+cells: Bool, +m: U32, +ty: U32, +nw: Nat, +f: Nt.Fn, +i: Nt.Ins, +k: Nat, +r: Nat, +o: Nat, +q: Nat, +x8: Nat, +x1: Nat, +g: Nat, +s: Nat, +c: Nat, four: Four(nw), a: K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(2, U32.sub(m, U32.from_nat(nw)))), q)), b: K.Yes(Nat.is_le(Lk.Uleb.room(U32.inc(m)), r)),
  asks: Asks(k, x8, x1), cx: In.Ctx(r, o, False{}, m, Home(cells, m), 0n), h: K.Yes(Nat.is_le(Nat.add(Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, Home(cells, m), 0n))), g), s), c))) ->
  K.Yes(Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, cells}, ty, U32.from_nat(nw), Fu.Tested(k, f, nw, i))), s), g), Nat.add(Nat.add(32n, Nat.add(Nat.mul(2n, r), Nat.add(q, Nat.add(x8, x1)))), Nat.add(Nat.mul(2n, nw), c)))):
  +t1 = Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m, Home(cells, m), 0n))
  +y = Nat.add(Nat.add(Room(Home(cells, m), r), Nat.add(x8, Nat.add(x1, Nat.mul(2n, nw)))), In.Z(t1))
  L.le([7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, cells}, ty, U32.from_nat(nw), Fu.Tested(k, f, nw, i))), q, Begin(cells, r), Room(Home(cells, m), r), x8, x1, nw, In.Z(t1), g, s, c, r], [L.F{L.V{0n}, L.P{L.P{L.C{10n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.V{5n}, L.M{2n, L.V{6n}}}}}, L.V{7n}}}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.P{L.C{22n}, L.M{2n, L.V{11n}}}}, L.F{L.P{L.P{L.V{7n}, L.V{8n}}, L.V{9n}}, L.V{10n}}], L.P{L.P{L.V{0n}, L.V{9n}}, L.V{8n}}, L.P{L.P{L.C{32n}, L.P{L.M{2n, L.V{11n}}, L.P{L.V{1n}, L.P{L.V{4n}, L.V{5n}}}}}, L.P{L.M{2n, L.V{6n}}, L.V{10n}}}, (body.load(cells, m, ty, U32.from_nat(nw), Fu.Tested(k, f, nw, i), r, q, y, a, b, tested.size(k, nw, Home(cells, m), r, o, m, f, i, x8, x1, four, asks, cx)), (Sz.bool(cells, cells2 => K.Yes(Nat.is_le(Nat.add(Begin(cells2, r), Room(Home(cells2, m), r)), Nat.add(22n, Nat.mul(2n, r)))), L.le([r], Nil{}, L.P{L.P{L.C{3n}, L.V{0n}}, L.P{L.C{19n}, L.V{0n}}}, L.P{L.C{22n}, L.M{2n, L.V{0n}}}, {==}), {==}), (h, {==}))))

# Small and medium functions
# --------------------------

# how many locals there are besides the words, and the two of Emit
def locals.few(+t: Nat, +nw: Nat, h: K.Yes(Nat.is_le(1n+nw, t))) -> K.Yes(Nat.is_le(Nat.add(2n, Nat.sub(t, 1n+nw)), 1n+t)):
  +d = Nat.sub(t, 1n+nw)
  L.le([t, nw, d], [L.F{L.p.C11(), L.V{0n}}], L.P{L.C{2n}, L.V{2n}}, L.P{L.C{1n}, L.V{0n}}, ((%Equal.sym(Nat, Nat.add(1n+nw, d), t, K.le.sub(1n+nw, t, h)) : K.Yes(Nat.is_le(_, t)); K.le.refl(t) : K.Yes(Nat.is_le(1n+Nat.add(nw, d), t))), {==}))

def locals.num(+t: Nat, +nw: Nat, h: K.Yes(Nat.is_le(nw, t))) -> {U32.add(2, Te.sub.of2(t, nw)) == U32.from_nat(Nat.add(2n, Nat.sub(t, nw))) : U32}:
  %Equal.sym(U32, Te.sub.of2(t, nw), U32.from_nat(Nat.sub(t, nw)), U.sub(t, nw, h)) : {U32.add(2, _) == U32.from_nat(Nat.add(2n, Nat.sub(t, nw))) : U32}
  U.add(2n, Nat.sub(t, nw))

# the bits b of the locals are the bits of their number
def locals.fit(nw: Nat, +t: Nat, +b: Nat, four: Four(nw), +h: K.Yes(Nat.is_le(nw, t)), f: K.Yes(N.fits(b, 1n+t))) -> K.Yes(N.fits(b, Nat.add(2n, Nat.sub(t, nw)))):
  match nw:
    case 1n:
      N.fits.le(b, Nat.add(2n, Nat.sub(t, 1n)), 1n+t, locals.few(t, 0n, h), f)
    case 2n:
      N.fits.le(b, Nat.add(2n, Nat.sub(t, 2n)), 1n+t, locals.few(t, 1n, h), f)
    case 3n:
      N.fits.le(b, Nat.add(2n, Nat.sub(t, 3n)), 1n+t, locals.few(t, 2n, h), f)
    case 4n:
      N.fits.le(b, Nat.add(2n, Nat.sub(t, 4n)), 1n+t, locals.few(t, 3n, h), f)
    case 0n:
      match four:
    case 5n+_:
      match four:

def go.small(+cells: Bool, +t: Nat, +f: K.Yes(N.fits(7n, 1n+t))) -> K.Yes(Fi.Go(Fi.Cls.small{}, t, U32.from_nat(t), Home(cells, U32.from_nat(t)))):
  +m = U32.from_nat(t)
  K.and.i(N.fits(7n, 1n+t), Fi.Homes(m, Home(cells, m), 1n), f, K.and.i(Nat.is_le(Lk.Uleb.room(m), 1n), Fi.Reg.small(Home(cells, m), 1n), Nu.room7(t, N.fits.pred(7n, t, f)), Sz.bool(cells, cells2 => K.Yes(Fi.Reg.small(Home(cells2, U32.from_nat(t)), 1n)), Nu.room7(1n+t, f), {==})))

# What a function gives back
# --------------------------

def not.le(a: Nat, b: Nat, h: K.No(Nat.is_le(a, b))) -> K.Yes(Nat.is_le(1n+b, a)):
  match a b:
    case 0n 0n:
      K.ft(K.Yes(Nat.is_le(1n, 0n)), h)
    case 0n 1n+(+q):
      K.ft(K.Yes(Nat.is_le(2n+q, 0n)), h)
    case 1n+(+p) 0n:
      K.le.of_zero(p)
    case 1n+p 1n+q:
      not.le(p, q, h)

def gain.mid(nw: Nat, +t: Nat, four: Four(nw), h: K.Yes(Nat.is_le(127n, t))) -> K.Yes(Nat.is_le(123n, Fi.Gain(Fi.Cls.mid{}, nw, t))):
  match nw:
    case 1n:
      %Equal.sym(Nat, Nat.min(t, 127n), 127n, K.min.far(t, 127n, h)) : K.Yes(Nat.is_le(123n, Nat.sub(_, 1n)))
      {==}
    case 2n:
      %Equal.sym(Nat, Nat.min(t, 127n), 127n, K.min.far(t, 127n, h)) : K.Yes(Nat.is_le(123n, Nat.sub(_, 2n)))
      {==}
    case 3n:
      %Equal.sym(Nat, Nat.min(t, 127n), 127n, K.min.far(t, 127n, h)) : K.Yes(Nat.is_le(123n, Nat.sub(_, 3n)))
      {==}
    case 4n:
      %Equal.sym(Nat, Nat.min(t, 127n), 127n, K.min.far(t, 127n, h)) : K.Yes(Nat.is_le(123n, Nat.sub(_, 4n)))
      {==}
    case 0n:
      match four:
    case 5n+_:
      match four:

def gain.large(nw: Nat, +t: Nat, four: Four(nw), h: K.Yes(Nat.is_le(1671n, t))) -> K.Yes(Nat.is_le(5000n, Fi.Gain(Fi.Cls.large{}, nw, t))):
  match nw:
    case 1n:
      %Equal.sym(Nat, Nat.min(t, 1671n), 1671n, K.min.far(t, 1671n, h)) : K.Yes(Nat.is_le(5000n, Nat.mul(3n, Nat.sub(_, 1n))))
      {==}
    case 2n:
      %Equal.sym(Nat, Nat.min(t, 1671n), 1671n, K.min.far(t, 1671n, h)) : K.Yes(Nat.is_le(5000n, Nat.mul(3n, Nat.sub(_, 2n))))
      {==}
    case 3n:
      %Equal.sym(Nat, Nat.min(t, 1671n), 1671n, K.min.far(t, 1671n, h)) : K.Yes(Nat.is_le(5000n, Nat.mul(3n, Nat.sub(_, 3n))))
      {==}
    case 4n:
      %Equal.sym(Nat, Nat.min(t, 1671n), 1671n, K.min.far(t, 1671n, h)) : K.Yes(Nat.is_le(5000n, Nat.mul(3n, Nat.sub(_, 4n))))
      {==}
    case 0n:
      match four:
    case 5n+_:
      match four:

# Each class
# ----------

# Emit counts the locals of a code after its test right
def tested.seen(+k: Nat, +f: Nt.Fn, +nw: Nat, +i: Nt.Ins, +h: K.Yes(N.fits(32n, Fi.Top(i, nw)))) ->
  {Em.Ins.seen(Fu.Tested(k, f, nw, i), U32.from_nat(nw), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(Fi.Top(i, nw)), Lc.Cells(Fu.Tested(k, f, nw, i), False{})} : Em.Seen}:
  +c = Fu.Tested(k, f, nw, i)
  %tested.top(k, f, nw, i) : {Em.Ins.seen(c, U32.from_nat(nw), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(_), Lc.Cells(c, False{})} : Em.Seen}
  Fu.seen(c, nw, 0n, False{}, Fi.Top(c, nw), K.le.refl(Fi.Top(c, nw)), (%Equal.sym(Nat, Fi.Top(c, nw), Fi.Top(i, nw), tested.top(k, f, nw, i)) : K.Yes(N.fits(32n, _)); h : K.Yes(N.fits(32n, Fi.Top(c, nw)))))

# All classes
# -----------

def sub.back(a: Nat, c: Nat) -> K.Yes(Nat.is_le(a, Nat.add(Nat.sub(a, c), c))):
  match a c:
    case 0n +c0:
      K.le.of_zero(Nat.add(Nat.sub(0n, c0), c0))
    case 1n+(+p) 0n:
      %Equal.sym(Nat, Nat.add(1n+p, 0n), 1n+p, K.add.zero(1n+p)) : K.Yes(Nat.is_le(1n+p, _))
      K.le.refl(1n+p)
    case 1n+(+p) 1n+(+q):
      %Equal.sym(Nat, Nat.add(Nat.sub(p, q), 1n+q), 1n+Nat.add(Nat.sub(p, q), q), K.add.succ(Nat.sub(p, q), q)) : K.Yes(Nat.is_le(1n+p, _))
      sub.back(p, q)

# n bytes, of which g come back, are at most the cost
def back.le(+n: Nat, +g: Nat, +d: Nat, +w: Nat, +x: Nat, +b: Nat, +c: Nat, +c1: Nat, h: K.Yes(Nat.is_le(Nat.add(n, g), Nat.add(c, Nat.add(w, Nat.add(x, b))))), u: K.Yes(Nat.is_le(d, g)), v: K.Yes(Nat.is_le(c, c1))) -> K.Yes(Nat.is_le(n, Nat.add(Nat.sub(Nat.add(c1, Nat.add(w, x)), d), b))):
  +y = Nat.sub(Nat.add(c1, Nat.add(w, x)), d)
  L.le([n, g, d, w, x, b, c, c1, y], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{6n}, L.p.V2()}}, L.F{L.V{2n}, L.V{1n}}, L.F{L.V{6n}, L.V{7n}}, L.F{L.P{L.V{7n}, L.P{L.V{3n}, L.V{4n}}}, L.P{L.V{8n}, L.V{2n}}}], L.V{0n}, L.P{L.V{8n}, L.V{5n}}, (h, (u, (v, (sub.back(Nat.add(c1, Nat.add(w, x)), d), {==})))))

# FACT: the function f of nw words with the code of g, and s more bytes, is at most its cost and b
# more, when the code is so in each class
def fun.load(g: Sl.Gen, +f: Nt.Fn, +nw: Nat, +s: Nat, +b: Nat, +x: Nat, +m: Nat, +y: Nat, +four: Four(nw),
  h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(g, Fi.Cls.small{}, nw, t, w, 0n, s, Nat.add(x, b)), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(g, Fi.Cls.mid{}, nw, t, w, 0n, s, Nat.add(m, b)),
  h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Gen.fits(g, Fi.Cls.large{}, nw, t, w, 0n, s, Nat.add(y, b))) -> K.Yes(Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(Sl.Gen.fun(g, f, nw))), s), Nat.add(By.Fun.cost(nw, x, m, y), b))):
  match g:
    case Sl.Gen{+i, +k}:
      -t14 = Nat.add(60n, Nat.add(Nat.mul(2n, nw), Nat.add(y, b)))
      -t13 = Nat.add(47n, Nat.add(Nat.mul(2n, nw), Nat.add(m, b)))
      -t12 = Nat.add(42n, Nat.add(Nat.mul(2n, nw), Nat.add(x, b)))
      +t10: Fi.Cls = Fi.Cls.small{}
      +t5 = Em.Type.words(nw)
      +t1 = Fu.Tested(k, f, nw, i)
      +t18 = Lc.Cells(t1, False{})
      +t4 = Em.Ins.seen(t1, U32.from_nat(nw), Em.Seen{0, False{}})
      +t3 = Ba.put(Nt.Fun{f, nw, t1})
      %Equal.sym(Nt.Fun, Sl.Fun.of(k, f, nw, i), Nt.Fun{f, nw, t1}, Sz.nat(k, m2 => {Sl.Fun.of(m2, f, nw, i) == Nt.Fun{f, nw, Fu.Tested(m2, f, nw, i)} : Nt.Fun}, {==}, _ => {==})) : K.Yes(Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(_)), s), Nat.add(By.Fun.cost(nw, x, m, y), b)))
      {\{True: _ => +e72 => e142 => (+t2 = Fi.Top(i, nw); +u = Fi.top.ge(i, nw); +n = Nat.add(7n+Sc.Fun.size(t3), s); +w2 = Nat.mul(2n, nw); +a1 = Nat.add(42n, Nat.add(w2, x)); +a2 = Nat.sub(Nat.add(47n, Nat.add(w2, m)), 123n); +a3 = Nat.sub(Nat.add(61n, Nat.add(w2, y)), 5000n); +cells = t18; +t11 = Home(cells, U32.from_nat(t2)); +l = A.max.l(a1, Nat.max(a2, a3)); L.le([n, a1, b, Nat.max(a1, Nat.max(a2, a3)), w2, x], [L.F{L.P{L.V{0n}, L.C{0n}}, L.P{L.C{42n}, L.P{L.V{4n}, L.P{L.V{5n}, L.V{2n}}}}}, L.F{L.P{L.C{42n}, L.P{L.V{4n}, L.V{5n}}}, L.V{3n}}], L.V{0n}, L.P{L.V{3n}, L.V{2n}}, ({\{Tuple: h12 => \{Tuple: _ => h32 => (+m23 = U32.from_nat(t2); -t16 = U32.add(2, U32.sub(m23, U32.from_nat(nw))); +w3 = Home(cells, m23); +go = go.small(cells, t2, e72); %Equal.sym(Em.Seen, t4, Em.Seen{m23, cells}, tested.seen(k, f, nw, i, N.fits.pred(32n, t2, N.fits.more(7n, 25n, 1n+t2, e72)))) : K.Yes(Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(_, t5, U32.from_nat(nw), t1)), s), Fi.Gain(t10, nw, t2)), t12)); body.class(cells, m23, t5, nw, f, i, k, 1n, 2n, 1n, 4n, 3n, Fi.Gain(t10, nw, t2), s, Nat.add(x, b), four, (%Equal.sym(U32, t16, U32.from_nat(Nat.add(2n, Nat.sub(t2, nw))), locals.num(t2, nw, u)) : K.Yes(Nat.is_le(Lk.Uleb.room(_), 1n)); Nu.room7(Nat.add(2n, Nat.sub(t2, nw)), locals.fit(nw, t2, 7n, four, u, e72)) : K.Yes(Nat.is_le(Lk.Uleb.room(t16), 1n))), Nu.room7(1n+t2, e72), Sz.nat(k, k2 => @+h: K.Yes(Nat.is_le(k2, Nat.mul(32n, t2))) -> Asks(k2, 4n, 3n), +h => Unit{}, +q => h => (+g3 = Fu.fits.words(7n, 1n+q, t2, h, e72); +t8 = N.fits.more(16n, 4n, Q.times2(3n, 1n+q), Fu.fits.eight(13n, 1n+q, g3)); (In.plain(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(1n+q), 29n), U32.shln(U32.from_nat(1n+q), 3n)), 3n, Nu.eight.of(1n+q, 3n, Eig.small(1n+q, N.fits.more(20n, 12n, Q.times2(3n, 1n+q), t8)), Nu.signed20(Q.times2(3n, 1n+q), t8))), In.plain(Sc.Sleb.room(10n, 0, U32.from_nat(1n+q)), 2n, Nu.signed13(1n+q, g3)))))(A.le.left(k, add.of2(nw), add.of2(t2), h12)), Fi.ctx(t10, False{}, nw, t2, m23, w3, 0n, go, u, ({==}, K.le.of_zero(Nat.mul(24n, nw)))), Fi.imp.e(Fi.Go(t10, t2, m23, w3), Nat.is_le(Nat.add(Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m23, w3, 0n))), Fi.Gain(t10, nw, t2)), s), Nat.add(x, b)), h32, go))); \{}}; \{}} : @p2: Fi.Within(k, t2, In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(U32.from_nat(t2), t11, 0n))), t10, nw, U32.from_nat(t2), t11, s, Nat.add(x, b)) -> K.Yes(Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(t3), s), Fi.Gain(t10, nw, t2)), t12))}(h1(U32.from_nat(t2), t11)), (l, {==})))); \{False: \{True: e72 => +e142 => (+t2 = Fi.Top(i, nw); +u = Fi.top.ge(i, nw); +n = Nat.add(7n+Sc.Fun.size(t3), s); +w2 = Nat.mul(2n, nw); +a1 = Nat.add(42n, Nat.add(w2, x)); +a2 = Nat.sub(Nat.add(47n, Nat.add(w2, m)), 123n); +a3 = Nat.sub(Nat.add(61n, Nat.add(w2, y)), 5000n); +cells = t18; +t6 = Home(cells, U32.from_nat(t2)); +l = K.le.trans(a2, Nat.max(a2, a3), Nat.max(a1, Nat.max(a2, a3)), A.max.l(a2, a3), A.max.r(a1, Nat.max(a2, a3))); L.le([n, a2, b, Nat.max(a1, Nat.max(a2, a3))], [L.f.V2(), L.F{L.V{1n}, L.V{3n}}], L.V{0n}, L.P{L.V{3n}, L.V{2n}}, (back.le(n, Fi.Gain(Fi.Cls.mid{}, nw, t2), 123n, w2, m, b, 47n, 47n, {\{Tuple: h13 => \{Tuple: _ => h33 => (+m3 = U32.from_nat(t2); -t17 = U32.add(2, U32.sub(m3, U32.from_nat(nw))); +w4 = Home(cells, m3); +go2 = {(+m22 = U32.from_nat(t2); K.and.i(N.fits(14n, 1n+t2), Fi.Homes(m22, Home(cells, m22), 2n), e142, K.and.i(Nat.is_le(Lk.Uleb.room(m22), 2n), Fi.Reg.small(Home(cells, m22), 2n), Nu.room14(t2, N.fits.pred(14n, t2, e142)), Sz.bool(cells, cells2 => K.Yes(Fi.Reg.small(Home(cells2, U32.from_nat(t2)), 2n)), Nu.room14(1n+t2, e142), {==})))) : K.Yes(Fi.Go(Fi.Cls.mid{}, t2, U32.from_nat(t2), t6))}; %Equal.sym(Em.Seen, t4, Em.Seen{m3, cells}, tested.seen(k, f, nw, i, N.fits.pred(32n, t2, N.fits.more(14n, 18n, 1n+t2, e142)))) : K.Yes(Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(_, t5, U32.from_nat(nw), t1)), s), Fi.Gain(Fi.Cls.mid{}, nw, t2)), t13)); body.class(cells, m3, t5, nw, f, i, k, 2n, 3n, 2n, 5n, 4n, Fi.Gain(Fi.Cls.mid{}, nw, t2), s, Nat.add(m, b), four, (%Equal.sym(U32, t17, U32.from_nat(Nat.add(2n, Nat.sub(t2, nw))), locals.num(t2, nw, u)) : K.Yes(Nat.is_le(Lk.Uleb.room(_), 2n)); Nu.room14(Nat.add(2n, Nat.sub(t2, nw)), locals.fit(nw, t2, 14n, four, u, e142)) : K.Yes(Nat.is_le(Lk.Uleb.room(t17), 2n))), Nu.room14(1n+t2, e142), Sz.nat(k, k22 => @+h4: K.Yes(Nat.is_le(k22, Nat.mul(32n, t2))) -> Asks(k22, 5n, 4n), +h4 => Unit{}, +q2 => h4 => (+t9 = N.from(27n, Q.times2(3n, 1n+q2)); (+g2 = Fu.fits.words(14n, 1n+q2, t2, h4, e142); +t7 = N.fits.more(23n, 4n, Q.times2(3n, 1n+q2), Fu.fits.eight(20n, 1n+q2, g2)); (In.plain(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(1n+q2), 29n), U32.shln(U32.from_nat(1n+q2), 3n)), 4n, Nu.eight.of(1n+q2, 4n, Eig.small(1n+q2, N.fits.more(27n, 5n, Q.times2(3n, 1n+q2), t7)), (%Equal.trans(U32, U32{Nu.Low(27n, 5n, t9)}, U32{N.from(32n, Q.times2(3n, 1n+q2))}, U32.from_nat(Q.times2(3n, 1n+q2)), (%N.pad(Q.times2(3n, 1n+q2), 27n, 5n, t7) : {U32{Nu.Low(27n, 5n, t9)} == U32{_} : U32}; {==}), Equal.sym(U32, U32.from_nat(Q.times2(3n, 1n+q2)), U32{N.from(32n, Q.times2(3n, 1n+q2))}, N.u32.from(Q.times2(3n, 1n+q2)))) : K.Yes(Nat.is_le(Sc.Sleb.room(10n, 0, _), 4n)); Nu.low27(t9)))), In.plain(Sc.Sleb.room(10n, 0, U32.from_nat(1n+q2)), 3n, Nu.signed20(1n+q2, g2))))))(A.le.left(k, add.of2(nw), add.of2(t2), h13)), Fi.ctx(Fi.Cls.mid{}, False{}, nw, t2, m3, w4, 0n, go2, u, ({==}, K.le.of_zero(Nat.mul(24n, nw)))), Fi.imp.e(Fi.Go(Fi.Cls.mid{}, t2, m3, w4), Nat.is_le(Nat.add(Nat.add(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m3, w4, 0n))), Fi.Gain(Fi.Cls.mid{}, nw, t2)), s), Nat.add(m, b)), h33, go2))); \{}}; \{}} : @p3: Fi.Within(k, t2, In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(U32.from_nat(t2), t6, 0n))), Fi.Cls.mid{}, nw, U32.from_nat(t2), t6, s, Nat.add(m, b)) -> K.Yes(Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(t3), s), Fi.Gain(Fi.Cls.mid{}, nw, t2)), t13))}(h2(U32.from_nat(t2), t6)), gain.mid(nw, t2, four, Sz.bool.of(Nat.is_le(127n, t2), c2 => K.Yes(Nat.is_le(127n, t2)), e2 => e2, e2 => K.ft(K.Yes(Nat.is_le(127n, t2)), (%N.fits.le(7n, 1n+t2, 127n, not.le(127n, t2, e2), {==}) : {_ == False{} : Bool}; e72)))), {==}), (l, {==})))); \{False: e72 => e142 => (+t2 = Fi.Top(i, nw); +u = Fi.top.ge(i, nw); +n = Nat.add(7n+Sc.Fun.size(t3), s); +w2 = Nat.mul(2n, nw); +a1 = Nat.add(42n, Nat.add(w2, x)); +a2 = Nat.sub(Nat.add(47n, Nat.add(w2, m)), 123n); +a3 = Nat.sub(Nat.add(61n, Nat.add(w2, y)), 5000n); +cells = t18; +l = K.le.trans(a3, Nat.max(a2, a3), Nat.max(a1, Nat.max(a2, a3)), A.max.r(a2, a3), A.max.r(a1, Nat.max(a2, a3))); L.le([n, a3, b, Nat.max(a1, Nat.max(a2, a3))], [L.f.V2(), L.F{L.V{1n}, L.V{3n}}], L.V{0n}, L.P{L.V{3n}, L.V{2n}}, (back.le(n, Fi.Gain(Fi.Cls.large{}, nw, t2), 5000n, w2, y, b, 60n, 61n, {\{Em.Seen: +m4 => +cells3 => (+t15 = Home(cells3, m4); {\{Tuple: _ => \{Tuple: _ => h34 => body.class(cells3, m4, t5, nw, f, i, k, 5n, 5n, 5n, 7n, 6n, Fi.Gain(Fi.Cls.large{}, nw, Fi.Top(i, nw)), s, Nat.add(y, b), four, In.any(U32.add(2, U32.sub(m4, U32.from_nat(nw)))), In.any(U32.inc(m4)), Sz.nat(k, k23 => Asks(k23, 7n, 6n), Unit{}, +q3 => (In.plain(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(1n+q3), 29n), U32.shln(U32.from_nat(1n+q3), 3n)), 6n, (+hi = U32.shrn(U32.from_nat(1n+q3), 29n); +lo = U32.shln(U32.from_nat(1n+q3), 3n); Nu.sleb.any(9n, hi, lo, 5n, (%Equal.sym(U32, U32.shrn(hi, 7n), 0, Fu.shift.zero(U32.from_nat(1n+q3))) : K.Yes(Nat.is_le(Sc.Sleb.room(9n, _, Leb.Leb.next(hi, lo)), 5n)); Nu.low(4n, Leb.Leb.next(hi, lo)) : K.Yes(Nat.is_le(Sc.Sleb.room(9n, U32.shrn(hi, 7n), Leb.Leb.next(hi, lo)), 5n)))))), In.plain(Sc.Sleb.room(10n, 0, U32.from_nat(1n+q3)), 5n, Nu.low(5n, U32.from_nat(1n+q3))))), (In.any(m4), (Fi.reg.any(t15), ({==}, Fi.pend.large(0n)))), h34); \{}}; \{}} : @p22: Fi.Within(k, Fi.Top(i, nw), In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(m4, t15, 0n))), Fi.Cls.large{}, nw, m4, t15, s, Nat.add(y, b)) -> K.Yes(Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m4, cells3}, t5, U32.from_nat(nw), t1)), s), Fi.Gain(Fi.Cls.large{}, nw, Fi.Top(i, nw))), t14))}(h3(m4, t15))); \{}} : @e3: Em.Seen -> K.Yes(Nat.is_le(Nat.add(Nat.add(7n+Sc.Fun.size(Em.Fun.body(e3, t5, U32.from_nat(nw), t1)), s), Fi.Gain(Fi.Cls.large{}, nw, Fi.Top(i, nw))), t14))}(t4), gain.large(nw, t2, four, Sz.bool.of(Nat.is_le(1671n, t2), c => K.Yes(Nat.is_le(1671n, t2)), e => e, e => K.ft(K.Yes(Nat.is_le(1671n, t2)), (%N.fits.le(14n, 1n+t2, 1n+1671n, K.le.succ(1n+t2, 1671n, not.le(1671n, t2, e)), {==}) : {_ == False{} : Bool}; e142)))), {==}), (l, {==})))); \{}}}; \{}}} : @c72: Bool -> @c142: Bool -> @+e72: {N.fits(7n, 1n+Fi.Top(i, nw)) == c72 : Bool} -> @+e142: {N.fits(14n, 1n+Fi.Top(i, nw)) == c142 : Bool} -> K.Yes(Nat.is_le(Nat.add(7n+Sc.Fun.size(t3), s), Nat.add(By.Fun.cost(nw, x, m, y), b)))}(N.fits(7n, 1n+Fi.Top(i, nw)), N.fits(14n, 1n+Fi.Top(i, nw)), {==}, {==})
