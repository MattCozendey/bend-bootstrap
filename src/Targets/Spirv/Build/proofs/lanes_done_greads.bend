# What such a turn reads of control: the words of the machine, its links, its frames, and where its values go
# ==========================================================================================================

import Base
import ../../Shader/impl.bend as Sh
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/first_known.bend as Fk
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_mine.bend as Km
import ../../Machine/proofs/known_reads.bend as Rd
import ../../Machine/proofs/idle_known.bend as Ik
import ../../Machine/proofs/turn_zones.bend as Tz
import ./lanes_done_gzones.bend as Z

def R(+ks: Z.Us(), +lo: U32, +n: U32) -> Km.Zone:
  Km.Zone{False{}, ks, lo, n}

def Zones() -> Km.Zones():
  [R(Nil{}, 0, 128), R([2], 0, 128), R([17], 0, 84), R([18], 0, 84), R([5, 5], 128, 4), R([13], 0, 4), R([14], 0, 4)]

def Env.fair(+c: Sh.Code, +n: U32, e: Kn.Env, +sd: Kn.Side) -> Bool:
  match e:
    case Kn.Env{+v, +w}:
      Rd.Code.fair(c, False{}, G.Fc(), Z.No(), n, n, v, w, Fk.Fars(), sd, Zones())

def Whole(+c: Sh.Code) -> Sh.Code:
  G.Seq(c, Tz.Tail())

def Fair.at(+o: Ma.Op, +c: Sh.Code, +q: U32, +l: U32, +sd: Kn.Side) -> Data:
  Z.Yes(Env.fair(Whole(c), Ma.Op.number(o), Z.Env(Ma.Op.number(o), Z.No(), q, l), sd))

def Goto.fair(+more: List<&2, Kn.Rule>, +yl: Kn.Fact, +q: U32, +l: U32, +w: Kn.Fact) -> Data:
  Z.Yes(Env.fair(Whole(G.Group.op(Ma.Op.goto_one{})), Ma.Op.number(Ma.Op.goto_one{}), Z.Goto.env(yl, q, l, w), Z.Goto.side(more)))

def t.jump_one.none.zero() -> Fair.at(Ma.Op.jump_one{}, G.Group.op(Ma.Op.jump_one{}), G.Mode.none(), 0, Tz.Plain.side()):
  {==}

def t.jump_one.new.zero() -> Fair.at(Ma.Op.jump_one{}, G.Group.op(Ma.Op.jump_one{}), G.Mode.new(), 0, Tz.Plain.side()):
  {==}

def t.jump_one.new.late() -> Fair.at(Ma.Op.jump_one{}, G.Group.op(Ma.Op.jump_one{}), G.Mode.new(), 2, Tz.Plain.side()):
  {==}

def t.jump_two.none.zero() -> Fair.at(Ma.Op.jump_two{}, G.Group.op(Ma.Op.jump_two{}), G.Mode.none(), 0, Tz.Plain.side()):
  {==}

def t.jump_two.new.zero() -> Fair.at(Ma.Op.jump_two{}, G.Group.op(Ma.Op.jump_two{}), G.Mode.new(), 0, Tz.Plain.side()):
  {==}

def t.jump_two.new.late() -> Fair.at(Ma.Op.jump_two{}, G.Group.op(Ma.Op.jump_two{}), G.Mode.new(), 2, Tz.Plain.side()):
  {==}

def t.new.none.zero() -> Fair.at(Ma.Op.new{}, G.Group.op(Ma.Op.new{}), G.Mode.none(), 0, Tz.Plain.side()):
  {==}

def t.new.new.zero() -> Fair.at(Ma.Op.new{}, G.Group.op(Ma.Op.new{}), G.Mode.new(), 0, Tz.Plain.side()):
  {==}

def t.new.new.late() -> Fair.at(Ma.Op.new{}, G.Group.op(Ma.Op.new{}), G.Mode.new(), 2, Tz.Plain.side()):
  {==}

def t.store.none.zero() -> Fair.at(Ma.Op.store{}, G.Group.op(Ma.Op.store{}), G.Mode.none(), 0, Tz.Plain.side()):
  {==}

def t.store.new.zero() -> Fair.at(Ma.Op.store{}, G.Group.op(Ma.Op.store{}), G.Mode.new(), 0, Tz.Plain.side()):
  {==}

def t.store.new.late() -> Fair.at(Ma.Op.store{}, G.Group.op(Ma.Op.store{}), G.Mode.new(), 2, Tz.Plain.side()):
  {==}

def t.put.none.zero() -> Fair.at(Ma.Op.put{}, G.Group.op(Ma.Op.put{}), G.Mode.none(), 0, Tz.Plain.side()):
  {==}

def t.put.new.zero() -> Fair.at(Ma.Op.put{}, G.Group.op(Ma.Op.put{}), G.Mode.new(), 0, Tz.Plain.side()):
  {==}

def t.put.new.late() -> Fair.at(Ma.Op.put{}, G.Group.op(Ma.Op.put{}), G.Mode.new(), 2, Tz.Plain.side()):
  {==}

def t.flat_get.none.zero() -> Fair.at(Ma.Op.flat_get{}, G.Group.op(Ma.Op.flat_get{}), G.Mode.none(), 0, Tz.Plain.side()):
  {==}

def t.flat_get.new.zero() -> Fair.at(Ma.Op.flat_get{}, G.Group.op(Ma.Op.flat_get{}), G.Mode.new(), 0, Tz.Plain.side()):
  {==}

def t.flat_get.new.late() -> Fair.at(Ma.Op.flat_get{}, G.Group.op(Ma.Op.flat_get{}), G.Mode.new(), 2, Tz.Plain.side()):
  {==}

def t.flat_set.none.zero() -> Fair.at(Ma.Op.flat_set{}, G.Group.op(Ma.Op.flat_set{}), G.Mode.none(), 0, Tz.Plain.side()):
  {==}

def t.flat_set.new.zero() -> Fair.at(Ma.Op.flat_set{}, G.Group.op(Ma.Op.flat_set{}), G.Mode.new(), 0, Tz.Plain.side()):
  {==}

def t.flat_set.new.late() -> Fair.at(Ma.Op.flat_set{}, G.Group.op(Ma.Op.flat_set{}), G.Mode.new(), 2, Tz.Plain.side()):
  {==}

def t.host.none.zero() -> Fair.at(Ma.Op.host{}, G.Group.op(Ma.Op.host{}), G.Mode.none(), 0, Tz.Plain.side()):
  {==}

def t.host.new.zero() -> Fair.at(Ma.Op.host{}, G.Group.op(Ma.Op.host{}), G.Mode.new(), 0, Tz.Plain.side()):
  {==}

def t.host.new.late() -> Fair.at(Ma.Op.host{}, G.Group.op(Ma.Op.host{}), G.Mode.new(), 2, Tz.Plain.side()):
  {==}

def t.return.none.zero() -> Fair.at(Ma.Op.return{}, Tz.Return(), G.Mode.none(), 0, Tz.Side(Nil{}, Nil{})):
  {==}

def t.return.new.zero() -> Fair.at(Ma.Op.return{}, Tz.Return(), G.Mode.new(), 0, Tz.Side(Nil{}, Nil{})):
  {==}

def t.return.new.late() -> Fair.at(Ma.Op.return{}, Tz.Return(), G.Mode.new(), 2, Tz.Side(Nil{}, Nil{})):
  {==}

def t.go.none.zero() -> Fair.at(Ma.Op.go{}, G.Group.op(Ma.Op.go{}), G.Mode.none(), 0, Tz.Plain.side()):
  {==}

def t.go.new.zero() -> Fair.at(Ma.Op.go{}, G.Group.op(Ma.Op.go{}), G.Mode.new(), 0, Tz.Plain.side()):
  {==}

def t.go.new.late() -> Fair.at(Ma.Op.go{}, G.Group.op(Ma.Op.go{}), G.Mode.new(), 2, Tz.Plain.side()):
  {==}

def t.goto_low.none.zero() -> Goto.fair(Nil{}, Z.N(G.Bottom.bytes()), G.Mode.none(), 0, Z.Watches()):
  {==}

def t.goto_at.none.zero.w0() -> Goto.fair(Z.Bare(), Z.N(0), G.Mode.none(), 0, Z.N(0)):
  {==}

def t.goto_far.none.zero.w0() -> Goto.fair(List.append(&2, Kn.Rule, Z.Far(0), Z.Bare()), Ik.Sym(20), G.Mode.none(), 0, Z.N(0)):
  {==}

def t.goto_at.none.zero.w4() -> Goto.fair(Z.Bare(), Z.N(4294967295), G.Mode.none(), 0, Z.N(4294967295)):
  {==}

def t.goto_far.none.zero.w4() -> Goto.fair(List.append(&2, Kn.Rule, Z.Far(4294967295), Z.Bare()), Ik.Sym(20), G.Mode.none(), 0, Z.N(4294967295)):
  {==}

def t.goto_low.new.zero() -> Goto.fair(Nil{}, Z.N(G.Bottom.bytes()), G.Mode.new(), 0, Z.Watches()):
  {==}

def t.goto_at.new.zero.w0() -> Goto.fair(Z.Bare(), Z.N(0), G.Mode.new(), 0, Z.N(0)):
  {==}

def t.goto_far.new.zero.w0() -> Goto.fair(List.append(&2, Kn.Rule, Z.Far(0), Z.Bare()), Ik.Sym(20), G.Mode.new(), 0, Z.N(0)):
  {==}

def t.goto_at.new.zero.w4() -> Goto.fair(Z.Bare(), Z.N(4294967295), G.Mode.new(), 0, Z.N(4294967295)):
  {==}

def t.goto_far.new.zero.w4() -> Goto.fair(List.append(&2, Kn.Rule, Z.Far(4294967295), Z.Bare()), Ik.Sym(20), G.Mode.new(), 0, Z.N(4294967295)):
  {==}

def t.goto_low.new.late() -> Goto.fair(Nil{}, Z.N(G.Bottom.bytes()), G.Mode.new(), 2, Z.Watches()):
  {==}

def t.goto_at.new.late.w0() -> Goto.fair(Z.Bare(), Z.N(0), G.Mode.new(), 2, Z.N(0)):
  {==}

def t.goto_far.new.late.w0() -> Goto.fair(List.append(&2, Kn.Rule, Z.Far(0), Z.Bare()), Ik.Sym(20), G.Mode.new(), 2, Z.N(0)):
  {==}

def t.goto_at.new.late.w4() -> Goto.fair(Z.Bare(), Z.N(4294967295), G.Mode.new(), 2, Z.N(4294967295)):
  {==}

def t.goto_far.new.late.w4() -> Goto.fair(List.append(&2, Kn.Rule, Z.Far(4294967295), Z.Bare()), Ik.Sym(20), G.Mode.new(), 2, Z.N(4294967295)):
  {==}
