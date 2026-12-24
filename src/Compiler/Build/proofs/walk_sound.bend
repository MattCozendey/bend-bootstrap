# Build: each function of a program has the size of its bytes
# ===========================================================
#
# The bodies of an object that Object made say how many bytes their parts have (Link/proofs:
# out.bend, object.bend). Each function of a program is in the object of its home
# (num_known.bend), or it is the function for a free number.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/out.bend as Ot
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_known.bend as Nk
import ./kit.bend as K
import ./walk_codes.bend as Cd

# Objects
# -------

def Bodies.sized(bs: List<&2, Ob.Body>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Cd.Sized(b), Bodies.sized(rest))

def with.sized.one(o: Ob.Out, -ty: U32, -n: Nat, -z: Nat, -bs: List<&2, Ob.Body>, ho: Ot.Ok(o), hb: Bodies.sized(bs)) -> Bodies.sized(Oj.Obj.bs(Ob.Obj.with(o, ty, n, z, bs))):
  match o:
    case Ob.Out{+i, +w, +ps, +m, +tb}:
      (Equal.sym(Nat, Ot.Parts.size(Ot.parts(Ob.Out{i, w, ps, m, tb})), m, Ot.ok.parts(Ob.Out{i, w, ps, m, tb}, ho)), hb)

def add.sized(b: Em.Body, o: Ob.Obj, h: Bodies.sized(Oj.Obj.bs(o))) -> Bodies.sized(Oj.Obj.bs(Ob.Obj.add(b, o))):
  match b o:
    case Em.Body{+ty, +ls, +xs} Ob.Obj{+n, +z, +bs, +tb}:
      with.sized.one(Oj.Body.out(Em.Body{ty, ls, xs}, tb), ty, n, z, bs, Oj.body.ok(Em.Body{ty, ls, xs}, tb), h)

def adds.sized(fs: List<&2, Em.Body>, +o: Ob.Obj, h: Bodies.sized(Oj.Obj.bs(o))) -> Bodies.sized(Oj.Obj.bs(Oj.adds(fs, o))):
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      adds.sized(rest, Ob.Obj.add(f, o), add.sized(f, o, h))

# the object of the functions fs, from nothing
def Made(fs: List<&2, Em.Body>) -> Ob.Obj:
  Oj.adds(fs, Ob.Obj.empty())

def made.sized(+fs: List<&2, Em.Body>) -> Bodies.sized(Oj.Obj.bs(Made(fs))):
  adds.sized(fs, Ob.Obj.empty(), Unit{})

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

def with.ends(+o: Ob.Obj, +fs: List<&2, Nt.Fun>) -> {Oj.adds(Ends(), Ob.Obj.funs(fs, o)) == Lk.Runtime.with(o, fs) : Ob.Obj}:
  {==}

def with.made(+rs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>) -> {Made(List.append(&2, Em.Body, Oj.Funs.put(rs), List.append(&2, Em.Body, Oj.Funs.put(fs), Ends()))) == Lk.Runtime.with(Ob.Obj.of(rs), fs) : Ob.Obj}:
  +a = Oj.Funs.put(rs)
  +b = Oj.Funs.put(fs)
  +e = Ends()
  %with.ends(Ob.Obj.of(rs), fs) : {Made(List.append(&2, Em.Body, a, List.append(&2, Em.Body, b, e))) == _ : Ob.Obj}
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

def none.body(-G: Type, -b: Ob.Body, e: {None{} == Some{b} : Maybe<&2, Ob.Body>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Ob.Body>, Bool, m => Maybe.is_some(&2, Ob.Body, m), None{}, Some{b}, e))

def body.or(m: Maybe<&2, Ob.Body>, d: Ob.Body) -> Ob.Body:
  match m:
    case Some{b}:
      b
    case None{}:
      d

def get.sized(bs: List<&2, Ob.Body>, u: Nat, +b: Ob.Body, h: Bodies.sized(bs), e: {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}) -> Cd.Sized(b):
  match bs u:
    case Nil{} +n:
      none.body(Cd.Sized(b), b, e)
    case Con{+x, +rest} 0n:
      (a, _) = h
      %Equal.cong(Maybe<&2, Ob.Body>, Ob.Body, m => body.or(m, x), Some{x}, Some{b}, e) : Cd.Sized(_)
      a
    case Con{+x, +rest} 1n+p:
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

def obj.or(m: Maybe<&2, Ob.Obj>, d: Ob.Obj) -> Ob.Obj:
  match m:
    case Some{o}:
      o
    case None{}:
      d

def find.if(hit: Bool, +x: Ob.Obj, -m: Maybe<&2, Ob.Obj>, +o: Ob.Obj, a: Bodies.sized(Lk.Obj.bodies(x)), e: {Nu.Parts.find.if(hit, x, u => m) == Some{o} : Maybe<&2, Ob.Obj>}, f: @q: {m == Some{o} : Maybe<&2, Ob.Obj>} -> Bodies.sized(Lk.Obj.bodies(o))) -> Bodies.sized(Lk.Obj.bodies(o)):
  match hit:
    case True{}:
      %Equal.cong(Maybe<&2, Ob.Obj>, Ob.Obj, m0 => obj.or(m0, x), Some{x}, Some{o}, e) : Bodies.sized(Lk.Obj.bodies(_))
      a
    case False{}:
      f(e)

def find.sized(ps: List<&2, Nu.Part>, +h: Nt.Home, +o: Ob.Obj, s: Parts.sized(ps), e: {Nu.Parts.find(ps, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> Bodies.sized(Lk.Obj.bodies(o)):
  match ps:
    case Nil{}:
      K.ff(Bodies.sized(Lk.Obj.bodies(o)), Equal.cong(Maybe<&2, Ob.Obj>, Bool, m => Maybe.is_some(&2, Ob.Obj, m), None{}, Some{o}, e))
    case Con{Nu.Part{+i, +x}, +rest}:
      (a, b) = s
      find.if(Nu.Home.is_eq(h, i), x, Nu.Parts.find(rest, h), o, a, e, q => find.sized(rest, h, o, b, q))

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
