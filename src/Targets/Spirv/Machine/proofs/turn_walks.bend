# What the passes of the first lane write that are no turns
# =========================================================
#
# In such a pass the lane brings its place to the parked one (10), or back from there (11), or it looks for its entries (12). The symbols are those of ./first_zones.bend; 9 is the place in the frames from which on a pass of 11 writes, and c how
# many of the next 8 words are in the frames.

import Base
import ../../Shader/impl.bend as Sh
import ../group.bend as G
import ../impl.bend as Ma
import ./first_known.bend as Fk
import ./idle_known.bend as Ik
import ./known.bend as Kn
import ./known_mine.bend as Km
import ./known_paths.bend as Kp
import ./known_roads.bend as Kr
import ./turn_zones.bend as Tz
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ./banks_text.bend as Bn
import ./lane_union.bend as Lu
import ./known_control.bend as Kc
import ./known_reads.bend as Rd

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vars(+b: Bool, +s: Kn.Fact, +ch: Kn.Fact) -> List<&2, Kn.Var>:
  [Kn.Var{G.On(), Fk.Num(1)}, Kn.Var{G.Base(), Fk.Num(0)}, Kn.Var{G.Me(), Fk.Num(0)}, Kn.Var{G.Bank(), Fk.Num(Fk.Bit(b))}, Kn.Var{G.Rel(), Ik.Sym(2)}, Kn.Var{Ma.Two(), Ik.Sym(5)}, Kn.Var{G.Stage(), s}, Kn.Var{G.CH(), ch}, Kn.Var{G.T(), Tz.No()}, Kn.Var{G.T2(), Tz.No()}, Kn.Var{G.J(), Tz.No()}, Kn.Var{G.U0(), Tz.No()}, Kn.Var{G.Ent(), Tz.No()}, Kn.Var{G.Fc(), Tz.No()}, Kn.Var{G.Ripe(), Tz.No()}, Kn.Var{G.Ready(), Tz.No()}, Kn.Var{G.Spec(), Tz.No()}, Kn.Var{G.Aged(), Tz.No()}, Kn.Var{G.Watch(), Tz.No()}, Kn.Var{G.Phase(), Tz.No()}, Kn.Var{G.Mode(), Tz.No()}, Kn.Var{G.KF(), Tz.No()}, Kn.Var{G.CL(), Tz.No()}, Kn.Var{G.KL(), Tz.No()}, Kn.Var{G.KH(), Tz.No()}, Kn.Var{G.Aside(), Tz.No()}, Kn.Var{G.Join(), Tz.No()}, Kn.Var{Ma.Run(), Tz.No()}, Kn.Var{Ma.Left(), Tz.No()}, Kn.Var{Ma.Sp(), Tz.No()}, Kn.Var{Ma.Fp(), Tz.No()}, Kn.Var{Ma.Alt(), Tz.No()}, Kn.Var{Ma.Acc(), Tz.No()}, Kn.Var{Ma.Pc(), Tz.No()}, Kn.Var{G.Late.var(), Tz.No()}, Kn.Var{G.Wish(), Tz.No()}, Kn.Var{G.Flat(), Tz.No()}, Kn.Var{G.Taken(), Tz.No()}, Kn.Var{G.Turns(), Tz.No()}]

def Fair(+c: Sh.Code, +env: Kn.Env, +sd: Kn.Side, +zs: Km.Zones()) -> Data:
  Yes(Kc.Code.fair(c, 0, 0, env, Fk.Fars(), sd, zs))

# the words that the lane writes back
def Back.rules(+c: U32) -> List<&2, Kn.Rule>:
  [Kn.Rule{12, [9], 0, [5, 5], 0, [], Fk.Bit(U32.is_lt(0, c))}, Kn.Rule{12, [9], 1, [5, 5], 0, [], Fk.Bit(U32.is_lt(1, c))}, Kn.Rule{12, [9], 2, [5, 5], 0, [], Fk.Bit(U32.is_lt(2, c))}, Kn.Rule{12, [9], 3, [5, 5], 0, [], Fk.Bit(U32.is_lt(3, c))}, Kn.Rule{12, [9], 4, [5, 5], 0, [], Fk.Bit(U32.is_lt(4, c))}, Kn.Rule{12, [9], 5, [5, 5], 0, [], Fk.Bit(U32.is_lt(5, c))}, Kn.Rule{12, [9], 6, [5, 5], 0, [], Fk.Bit(U32.is_lt(6, c))}, Kn.Rule{12, [9], 7, [5, 5], 0, [], Fk.Bit(U32.is_lt(7, c))}]

def Back.zones(+b: Bool, +c: U32) -> Km.Zones():
  Con{Tz.W([5, 5, 9], 128, c), Tz.Own(b)}

def at.ten(b: Bool) -> Fair(G.Park.pass(), Kn.Env{Vars(b, Fk.Num(10), Tz.No()), Nil{}}, Tz.Side(Nil{}, Nil{}), Tz.Own(b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.twelve(b: Bool) -> Fair(G.Learn.pass(), Kn.Env{Vars(b, Fk.Num(12), Tz.No()), Nil{}}, Tz.Side(Nil{}, Nil{}), Tz.Own(b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Back(+b: Bool, +c: U32) -> Data:
  Fair(G.Park.pass(), Kn.Env{Vars(b, Fk.Num(11), Ik.Sym(9)), Nil{}}, Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(c)}, Nil{}), Back.zones(b, c))

def at.back0(b: Bool) -> Back(b, 0):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.back1(b: Bool) -> Back(b, 1):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.back2(b: Bool) -> Back(b, 2):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.back3(b: Bool) -> Back(b, 3):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.back4(b: Bool) -> Back(b, 4):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.back5(b: Bool) -> Back(b, 5):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.back6(b: Bool) -> Back(b, 6):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.back7(b: Bool) -> Back(b, 7):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.back8(b: Bool) -> Back(b, 8):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def End(+b: Bool, +k: Nat) -> Data:
  Fair(Lu.End(), Kn.Env{Con{Kn.Var{G.Vars(), Fk.Num(Gr.U(Bn.Pow(k)))}, Vars(b, Tz.No(), Tz.No())}, Nil{}}, Tz.Side(Nil{}, Nil{}), Fk.Zones(b, k))

def at.end(b: Bool, k: Nat, +h: Yes(Nat.is_lt(k, 7n))) -> End(b, k):
  match b k:
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case True{} 1n+(1n+(1n+(1n+(1n+(1n+(1n+k)))))):
      K.lt.zero(End(True{}, 7n+k), k, h)
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case False{} 1n+(1n+(1n+(1n+(1n+(1n+(1n+k)))))):
      K.lt.zero(End(False{}, 7n+k), k, h)

# What the passes read
# --------------------

def Few() -> Kn.Fact:
  Kn.Fact.one{Nil{}, [0, 1, 2, 3, 4, 5, 6, 7, 8]}

def Look() -> Km.Zones():
  [Km.Zone{False{}, Nil{}, 0, 128}, Km.Zone{False{}, [2], 0, 128}]

def Reads(+c: Sh.Code, +v: List<&2, Kn.Var>, +sd: Kn.Side, +zs: Km.Zones()) -> Data:
  Yes(Rd.Code.fair(c, True{}, G.Fc(), Few(), 0, 0, v, Nil{}, Fk.Fars(), sd, zs))

# the same, whatever the lane knows at the end
def Reads.any(+c: Sh.Code, +v: List<&2, Kn.Var>, +sd: Kn.Side, +zs: Km.Zones()) -> Data:
  Yes(Rd.Code.fair(c, False{}, G.Fc(), Few(), 0, 0, v, Nil{}, Fk.Fars(), sd, zs))

def read.ten(b: Bool) -> Reads(G.Learn.pass(), Vars(b, Fk.Num(12), Tz.No()), Tz.Side(Nil{}, Nil{}), Look()):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.back0(b: Bool) -> Reads(G.Park.pass(), Vars(b, Fk.Num(11), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(0)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 0}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.there0(b: Bool) -> Reads.any(G.Park.pass(), Vars(b, Fk.Num(10), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(0)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 0}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.back1(b: Bool) -> Reads(G.Park.pass(), Vars(b, Fk.Num(11), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(1)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 1}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.there1(b: Bool) -> Reads.any(G.Park.pass(), Vars(b, Fk.Num(10), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(1)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 1}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.back2(b: Bool) -> Reads(G.Park.pass(), Vars(b, Fk.Num(11), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(2)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 2}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.there2(b: Bool) -> Reads.any(G.Park.pass(), Vars(b, Fk.Num(10), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(2)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 2}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.back3(b: Bool) -> Reads(G.Park.pass(), Vars(b, Fk.Num(11), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(3)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 3}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.there3(b: Bool) -> Reads.any(G.Park.pass(), Vars(b, Fk.Num(10), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(3)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 3}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.back4(b: Bool) -> Reads(G.Park.pass(), Vars(b, Fk.Num(11), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(4)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 4}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.there4(b: Bool) -> Reads.any(G.Park.pass(), Vars(b, Fk.Num(10), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(4)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 4}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.back5(b: Bool) -> Reads(G.Park.pass(), Vars(b, Fk.Num(11), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(5)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 5}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.there5(b: Bool) -> Reads.any(G.Park.pass(), Vars(b, Fk.Num(10), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(5)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 5}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.back6(b: Bool) -> Reads(G.Park.pass(), Vars(b, Fk.Num(11), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(6)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 6}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.there6(b: Bool) -> Reads.any(G.Park.pass(), Vars(b, Fk.Num(10), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(6)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 6}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.back7(b: Bool) -> Reads(G.Park.pass(), Vars(b, Fk.Num(11), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(7)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 7}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.there7(b: Bool) -> Reads.any(G.Park.pass(), Vars(b, Fk.Num(10), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(7)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 7}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.back8(b: Bool) -> Reads(G.Park.pass(), Vars(b, Fk.Num(11), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(8)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 8}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.there8(b: Bool) -> Reads.any(G.Park.pass(), Vars(b, Fk.Num(10), Ik.Sym(9)), Tz.Side(Con{Kn.Rule{8, [5], 64, [], 1, [5, 5], 128}, Back.rules(8)}, Nil{}), Con{Km.Zone{False{}, [5, 5, 9], 128, 8}, Look()}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def read.any(b: Bool) -> Yes(Rd.Code.fair(Lu.End(), False{}, G.Fc(), Few(), 0, 0, Con{Kn.Var{G.Fc(), Few()}, Vars(b, Tz.No(), Tz.No())}, Nil{}, Fk.Fars(), Tz.Side(Nil{}, Nil{}), Look())):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}
