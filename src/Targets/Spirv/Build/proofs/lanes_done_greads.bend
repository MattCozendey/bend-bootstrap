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
  [R(Nil{}, 0, 128), R([2], 0, 128), R([17], 0, 84), R([18], 0, 84), R([5, 5], 128, 4)]

def With(+more: Km.Zones()) -> Km.Zones():
  Fk.Cat(more, Zones())

def Env.fair(+c: Sh.Code, e: Kn.Env, +sd: Kn.Side, +zs: Km.Zones()) -> Bool:
  match e:
    case Kn.Env{+v, +w}:
      Rd.Code.fair(c, False{}, G.Fc(), Z.No(), 0, 0, v, w, Fk.Fars(), sd, zs)

def Whole(+c: Sh.Code) -> Sh.Code:
  G.Seq(c, Tz.Tail())

def Fair(+c: Sh.Code, +p: Kn.Env, +sd: Kn.Side, +zs: Km.Zones()) -> Data:
  Z.Yes(Env.fair(Whole(c), p, sd, zs))

def At(+o: Ma.Op, +c: Sh.Code, +m: Z.Mode, +k: Bool, +sd: Kn.Side, +zs: Km.Zones()) -> Data:
  Fair(c, Z.Env(Tz.Code.of(k, o), m), sd, zs)

# Each operation
# --------------

def t.jump_one(m: Z.Mode, k: Bool) -> At(Ma.Op.jump_one{}, G.Group.op(Ma.Op.jump_one{}), m, k, Tz.Plain.side(), With([R([14], 0, 2)])):
  match m k:
    case Z.Mode.none{} True{}:
      {==}
    case Z.Mode.none{} False{}:
      {==}
    case Z.Mode.new{} True{}:
      {==}
    case Z.Mode.new{} False{}:
      {==}
    case Z.Mode.late{} True{}:
      {==}
    case Z.Mode.late{} False{}:
      {==}

def t.jump_two(m: Z.Mode, k: Bool) -> At(Ma.Op.jump_two{}, G.Group.op(Ma.Op.jump_two{}), m, k, Tz.Plain.side(), With([R([14], 0, 4)])):
  match m k:
    case Z.Mode.none{} True{}:
      {==}
    case Z.Mode.none{} False{}:
      {==}
    case Z.Mode.new{} True{}:
      {==}
    case Z.Mode.new{} False{}:
      {==}
    case Z.Mode.late{} True{}:
      {==}
    case Z.Mode.late{} False{}:
      {==}

def t.new(m: Z.Mode, k: Bool) -> At(Ma.Op.new{}, G.Group.op(Ma.Op.new{}), m, k, Tz.Plain.side(), With([R([13], 0, 2)])):
  match m k:
    case Z.Mode.none{} True{}:
      {==}
    case Z.Mode.none{} False{}:
      {==}
    case Z.Mode.new{} True{}:
      {==}
    case Z.Mode.new{} False{}:
      {==}
    case Z.Mode.late{} True{}:
      {==}
    case Z.Mode.late{} False{}:
      {==}

# a go without a mark
def t.go(m: Z.Mode) -> At(Ma.Op.go{}, G.Group.op(Ma.Op.go{}), m, False{}, Tz.Plain.side(), With(Nil{})):
  match m:
    case Z.Mode.none{}:
      {==}
    case Z.Mode.new{}:
      {==}
    case Z.Mode.late{}:
      {==}

def t.store(m: Z.Mode, k: Bool) -> At(Ma.Op.store{}, G.Group.op(Ma.Op.store{}), m, k, Tz.Plain.side(), With(Nil{})):
  match m k:
    case Z.Mode.none{} True{}:
      {==}
    case Z.Mode.none{} False{}:
      {==}
    case Z.Mode.new{} True{}:
      {==}
    case Z.Mode.new{} False{}:
      {==}
    case Z.Mode.late{} True{}:
      {==}
    case Z.Mode.late{} False{}:
      {==}

def t.put(m: Z.Mode, k: Bool) -> At(Ma.Op.put{}, G.Group.op(Ma.Op.put{}), m, k, Tz.Plain.side(), With(Nil{})):
  match m k:
    case Z.Mode.none{} True{}:
      {==}
    case Z.Mode.none{} False{}:
      {==}
    case Z.Mode.new{} True{}:
      {==}
    case Z.Mode.new{} False{}:
      {==}
    case Z.Mode.late{} True{}:
      {==}
    case Z.Mode.late{} False{}:
      {==}

def t.flat_get(m: Z.Mode, k: Bool) -> At(Ma.Op.flat_get{}, G.Group.op(Ma.Op.flat_get{}), m, k, Tz.Plain.side(), With([R([13], 0, 2)])):
  match m k:
    case Z.Mode.none{} True{}:
      {==}
    case Z.Mode.none{} False{}:
      {==}
    case Z.Mode.new{} True{}:
      {==}
    case Z.Mode.new{} False{}:
      {==}
    case Z.Mode.late{} True{}:
      {==}
    case Z.Mode.late{} False{}:
      {==}

def t.flat_set(m: Z.Mode, k: Bool) -> At(Ma.Op.flat_set{}, G.Group.op(Ma.Op.flat_set{}), m, k, Tz.Plain.side(), With(Nil{})):
  match m k:
    case Z.Mode.none{} True{}:
      {==}
    case Z.Mode.none{} False{}:
      {==}
    case Z.Mode.new{} True{}:
      {==}
    case Z.Mode.new{} False{}:
      {==}
    case Z.Mode.late{} True{}:
      {==}
    case Z.Mode.late{} False{}:
      {==}

def t.host(m: Z.Mode, k: Bool) -> At(Ma.Op.host{}, G.Group.op(Ma.Op.host{}), m, k, Tz.Plain.side(), With(Nil{})):
  match m k:
    case Z.Mode.none{} True{}:
      {==}
    case Z.Mode.none{} False{}:
      {==}
    case Z.Mode.new{} True{}:
      {==}
    case Z.Mode.new{} False{}:
      {==}
    case Z.Mode.late{} True{}:
      {==}
    case Z.Mode.late{} False{}:
      {==}

def t.return(m: Z.Mode, k: Bool) -> At(Ma.Op.return{}, Tz.Return(), m, k, Tz.Side(Nil{}, Nil{}), With(Nil{})):
  match m k:
    case Z.Mode.none{} True{}:
      {==}
    case Z.Mode.none{} False{}:
      {==}
    case Z.Mode.new{} True{}:
      {==}
    case Z.Mode.new{} False{}:
      {==}
    case Z.Mode.late{} True{}:
      {==}
    case Z.Mode.late{} False{}:
      {==}

def t.goto_one(m: Z.Mode, y: Z.Value) -> Fair(Z.Goto.code(), Z.Goto.env(Z.No(), y, m), Z.Goto.side(y), With([R([14], 0, 2)])):
  match m y:
    case Z.Mode.none{} Z.Value.low{}:
      {==}
    case Z.Mode.none{} Z.Value.at{True{}}:
      {==}
    case Z.Mode.none{} Z.Value.at{False{}}:
      {==}
    case Z.Mode.none{} Z.Value.far{True{}}:
      {==}
    case Z.Mode.none{} Z.Value.far{False{}}:
      {==}
    case Z.Mode.new{} Z.Value.low{}:
      {==}
    case Z.Mode.new{} Z.Value.at{True{}}:
      {==}
    case Z.Mode.new{} Z.Value.at{False{}}:
      {==}
    case Z.Mode.new{} Z.Value.far{True{}}:
      {==}
    case Z.Mode.new{} Z.Value.far{False{}}:
      {==}
    case Z.Mode.late{} Z.Value.low{}:
      {==}
    case Z.Mode.late{} Z.Value.at{True{}}:
      {==}
    case Z.Mode.late{} Z.Value.at{False{}}:
      {==}
    case Z.Mode.late{} Z.Value.far{True{}}:
      {==}
    case Z.Mode.late{} Z.Value.far{False{}}:
      {==}

def t.wrong(m: Z.Mode, y: Z.Value) -> Fair(Z.Goto.code(), Z.Goto.env(Ik.Sym(16), y, m), Z.Wrong.side(y), With(Nil{})):
  match m y:
    case Z.Mode.none{} Z.Value.low{}:
      {==}
    case Z.Mode.none{} Z.Value.at{True{}}:
      {==}
    case Z.Mode.none{} Z.Value.at{False{}}:
      {==}
    case Z.Mode.none{} Z.Value.far{True{}}:
      {==}
    case Z.Mode.none{} Z.Value.far{False{}}:
      {==}
    case Z.Mode.new{} Z.Value.low{}:
      {==}
    case Z.Mode.new{} Z.Value.at{True{}}:
      {==}
    case Z.Mode.new{} Z.Value.at{False{}}:
      {==}
    case Z.Mode.new{} Z.Value.far{True{}}:
      {==}
    case Z.Mode.new{} Z.Value.far{False{}}:
      {==}
    case Z.Mode.late{} Z.Value.low{}:
      {==}
    case Z.Mode.late{} Z.Value.at{True{}}:
      {==}
    case Z.Mode.late{} Z.Value.at{False{}}:
      {==}
    case Z.Mode.late{} Z.Value.far{True{}}:
      {==}
    case Z.Mode.late{} Z.Value.far{False{}}:
      {==}
