# Build: each function of a program has the size of its bytes
# ===========================================================
#
# The bodies of an object that Object made say how many bytes their parts have (Link/proofs:
# object.bend). Each function of a program is in the object of its home (num_known.bend), or it
# is the function for a free number.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../Names/impl.bend as Nm
import ../../../../Shared/proofs/kit.bend as Kt
import ../../shared/proofs/func.bend as F
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/low.bend as Lo
import ../../Link/proofs/nums.bend as Ns
import ../../Link/proofs/named.bend as Nd
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_known.bend as Nk
import ../../../Build/proofs/kit.bend as K
import ./walk_codes.bend as Cd
import ../../../../Shared/proofs/split.bend as By

# Objects
# -------

def Bodies.sized(bs: List<&2, Ob.Body>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Cd.Sized(b), Bodies.sized(rest))

# numbers for no name at all: the size does not depend on them
def No.nums() -> Ns.Nums:
  Ns.Nums.none()

def all.sized(bs: List<&2, Ob.Body>, fs: List<&2, Em.Body>, +t: Ob.Tables, h: Oj.All(bs, fs, No.nums(), t)) -> Bodies.sized(bs):
  match bs fs:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} Con{+f, +more}:
      (x, y) = h
      ({\{Ob.Body: _ => +m => +ps => \{Tuple: _ => \{Tuple: hm => hp => (+c = Ob.Parts.bytes(ps, Ns.Rows(No.nums(), t), Nil{}); Equal.trans(Nat, m, F.len(c), Cd.Parts.size(ps), (%Equal.sym(Cd.Bs(), c, F.Fn.body(Lo.Low.fn(f, No.nums()), Nil{}), hp) : {m == F.len(_) : Nat}; hm), Equal.trans(Nat, F.len(c), Nat.add(Cd.Parts.size(ps), 0n), Cd.Parts.size(ps), Cd.parts.len(ps, Ns.Rows(No.nums(), t), Nil{}), Kt.add.zero(Cd.Parts.size(ps))))); \{}}; \{}}; \{}} : @b2: Ob.Body -> @h2: Oj.One(b2, f, No.nums(), t) -> Cd.Sized(b2)}(b, x), all.sized(rest, more, t, y))
    case Con{_, _} Nil{}:
      K.ft(Bodies.sized(bs), h)

# the object of the functions fs, from nothing
def Made(fs: List<&2, Em.Body>) -> Ob.Obj:
  Oj.adds(fs, Ob.Obj.empty())

def made.sized(+fs: List<&2, Em.Body>) -> Bodies.sized(Oj.Obj.bs(Made(fs))):
  +o = Ob.Obj.empty()
  +t = Oj.Obj.tabs(Made(fs))
  all.sized(Oj.Obj.bs(Made(fs)), Kt.rev(Em.Body, fs, Nil{}), t,
    Oj.adds.all(fs, o, Nil{}, No.nums(), t, Oj.no.tabs(), Oj.fwd.own(o, Made(fs), Oj.adds.fwd(fs, o, Oj.no.tabs())), Nd.subs.refl(t), Unit{}))

def adds.app(xs: List<&2, Em.Body>, +ys: List<&2, Em.Body>, +o: Ob.Obj) -> {Oj.adds(List.append(&2, Em.Body, xs, ys), o) == Oj.adds(ys, Oj.adds(xs, o)) : Ob.Obj}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      adds.app(rest, ys, Ob.Obj.add(x, o))

def of.made(+ds: List<&2, Nt.Fun>) -> {Ob.Obj.of(ds) == Made(Oj.Funs.put(ds)) : Ob.Obj}:
  Oj.funs(ds, Ob.Obj.empty())

# FACT: the object of some functions
def of.sized(+ds: List<&2, Nt.Fun>) -> Bodies.sized(Oj.Obj.bs(Ob.Obj.of(ds))):
  %Equal.sym(Ob.Obj, Ob.Obj.of(ds), Made(Oj.Funs.put(ds)), of.made(ds)) : Bodies.sized(Oj.Obj.bs(_))
  made.sized(Oj.Funs.put(ds))

def Ends() -> List<&2, Em.Body>:
  [Md.Export.alloc(), Md.Export.run(), Md.Export.save(), Md.Export.load()]

def with.made(+rs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>) -> {Made(List.append(&2, Em.Body, Oj.Funs.put(rs), List.append(&2, Em.Body, Oj.Funs.put(fs), Ends()))) == Lk.Runtime.with(Ob.Obj.of(rs), fs) : Ob.Obj}:
  +a = Oj.Funs.put(rs)
  +b = Oj.Funs.put(fs)
  +e = Ends()
  %{{==} : {Oj.adds(Ends(), Ob.Obj.funs(fs, Ob.Obj.of(rs))) == Lk.Runtime.with(Ob.Obj.of(rs), fs) : Ob.Obj}} : {Made(List.append(&2, Em.Body, a, List.append(&2, Em.Body, b, e))) == _ : Ob.Obj}
  %Equal.sym(Ob.Obj, Ob.Obj.funs(fs, Ob.Obj.of(rs)), Oj.adds(b, Ob.Obj.of(rs)), Oj.funs(fs, Ob.Obj.of(rs))) : {Made(List.append(&2, Em.Body, a, List.append(&2, Em.Body, b, e))) == Oj.adds(e, _) : Ob.Obj}
  %Equal.sym(Ob.Obj, Ob.Obj.of(rs), Made(a), of.made(rs)) : {Made(List.append(&2, Em.Body, a, List.append(&2, Em.Body, b, e))) == Oj.adds(e, Oj.adds(b, _)) : Ob.Obj}
  %adds.app(b, e, Made(a)) : {Made(List.append(&2, Em.Body, a, List.append(&2, Em.Body, b, e))) == _ : Ob.Obj}
  adds.app(a, List.append(&2, Em.Body, b, e), Ob.Obj.empty())

# FACT: that of the runtime rs with the functions fs, which start the program
def with.sized(+rs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>) -> Bodies.sized(Oj.Obj.bs(Lk.Runtime.with(Ob.Obj.of(rs), fs))):
  %with.made(rs, fs) : Bodies.sized(Oj.Obj.bs(_))
  made.sized(List.append(&2, Em.Body, Oj.Funs.put(rs), List.append(&2, Em.Body, Oj.Funs.put(fs), Ends())))

# The functions of an object
# --------------------------

def rev.sized(bs: List<&2, Ob.Body>, +r: List<&2, Ob.Body>, h: Bodies.sized(bs), g: Bodies.sized(r)) -> Bodies.sized(Lk.Bodies.rev(bs, r)):
  match bs:
    case Nil{}:
      g
    case Con{+b, +rest}:
      (x, y) = h
      rev.sized(rest, Con{b, r}, y, (x, g))

def bodies.sized(o: Ob.Obj, h: Bodies.sized(Oj.Obj.bs(o))) -> Bodies.sized(Lk.Obj.bodies(o)):
  match o:
    case Ob.Obj{_, _, +bs, _}:
      rev.sized(bs, Nil{}, h, Unit{})

def get.sized(bs: List<&2, Ob.Body>, u: Nat, +b: Ob.Body, h: Bodies.sized(bs), e: {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}) -> Cd.Sized(b):
  match bs u:
    case Nil{} +n:
      K.ff(Cd.Sized(b), Equal.cong(Maybe<&2, Ob.Body>, Bool, m3 => Maybe.is_some(&2, Ob.Body, m3), None{}, Some{b}, e))
    case Con{+x, _} 0n:
      (a, _) = h
      %Equal.cong(Maybe<&2, Ob.Body>, Ob.Body, m => By.maybe(Ob.Body, m, m2 => Ob.Body, x, b2 => b2), Some{x}, Some{b}, e) : Cd.Sized(_)
      a
    case Con{_, +rest} 1n+p:
      (_, y) = h
      get.sized(rest, p, b, y, e)

# Programs
# --------

def Parts.sized(ps: List<&2, Nu.Part>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nu.Part{_, o}, rest}:
      K.P2(Bodies.sized(Lk.Obj.bodies(o)), Parts.sized(rest))

def find.sized(ps: List<&2, Nu.Part>, +h: Nt.Home, +o: Ob.Obj, s: Parts.sized(ps), e: {Nu.Parts.find(ps, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> Bodies.sized(Lk.Obj.bodies(o)):
  match ps:
    case Nil{}:
      K.ff(Bodies.sized(Lk.Obj.bodies(o)), Equal.cong(Maybe<&2, Ob.Obj>, Bool, m => Maybe.is_some(&2, Ob.Obj, m), None{}, Some{o}, e))
    case Con{Nu.Part{+i, +x}, +rest}:
      (a, b) = s
      By.bool(Nu.Home.is_eq(h, i), hit => @e2: {Nu.Parts.find.if(hit, x, u => Nu.Parts.find(rest, h)) == Some{o} : Maybe<&2, Ob.Obj>} -> Bodies.sized(Lk.Obj.bodies(o)), e2 => (%Equal.cong(Maybe<&2, Ob.Obj>, Ob.Obj, m0 => By.maybe(Ob.Obj, m0, m2 => Ob.Obj, x, o2 => o2), Some{x}, Some{o}, e2) : Bodies.sized(Lk.Obj.bodies(_)); a), e2 => find.sized(rest, h, o, b, e2))(e)

# FACT: each function of a program with such parts has the size of its bytes
def slots.sized(ss: List<&2, Nu.Slot>, +ps: List<&2, Nu.Part>, k: Nk.Slots.known(ss, ps), +s: Parts.sized(ps)) -> Cd.All.sized(ss):
  match ss:
    case Nil{}:
      Unit{}
    case Con{Nu.Slot.empty{}, +rest}:
      ({==}, slots.sized(rest, ps, k, s))
    case Con{Nu.Slot.fn{+h, +u, +b}, +rest}:
      ((+o, (e, g)), k2) = k
      (get.sized(Lk.Obj.bodies(o), u, b, find.sized(ps, h, o, s, e), g), slots.sized(rest, ps, k2, s))
