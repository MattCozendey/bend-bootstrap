# Link: the homes of a source, with their functions
# ==================================================
#
# The linker gets an object for each home. Here a home has its functions as slots of a
# module (Home): the object is the one of their codes (Obj). at, has: what is at a number
# of the object is the function of this number.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./named.bend as Nd
import ./object.bend as Oj
import ./slots.bend as Sl

def Ss() -> Data:
  List<&2, Sl.Slot>

# Objects
# -------

def Codes(ts: Ss()) -> List<&2, Em.Body>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Sl.Slot.body(t), Codes(rest)}

def Obj(ts: Ss()) -> Ob.Obj:
  Oj.adds(Codes(ts), Ob.Obj.empty())

# the functions ds, then r
def Funs(ds: List<&2, Nt.Fun>, r: Ss()) -> Ss():
  match ds:
    case Nil{}:
      r
    case Con{d, rest}:
      Con{Sl.Slot.fun{d}, Funs(rest, r)}

def funs.app(ds: List<&2, Nt.Fun>, +es: List<&2, Nt.Fun>, +r: Ss()) -> {Funs(List.append(&2, Nt.Fun, ds, es), r) == Funs(ds, Funs(es, r)) : Ss()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.cong(Ss(), Ss(), x => Con{Sl.Slot.fun{d}, x}, Funs(List.append(&2, Nt.Fun, rest, es), r), Funs(rest, Funs(es, r)), funs.app(rest, es, r))

def adds.funs(ds: List<&2, Nt.Fun>, +r: Ss(), +o: Ob.Obj) -> {Oj.adds(Codes(Funs(ds, r)), o) == Oj.adds(Codes(r), Ob.Obj.funs(ds, o)) : Ob.Obj}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      adds.funs(rest, r, Ob.Obj.add(Em.Fun.put(d), o))

def obj.of(+ds: List<&2, Nt.Fun>) -> {Ob.Obj.of(ds) == Obj(Funs(ds, Nil{})) : Ob.Obj}:
  Equal.sym(Ob.Obj, Obj(Funs(ds, Nil{})), Ob.Obj.of(ds), adds.funs(ds, Nil{}, Ob.Obj.empty()))

def Exports() -> Ss():
  [Sl.Slot.alloc{}, Sl.Slot.run{}]

# the runtime rs with the functions ss that start the program
def obj.rt(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>) -> {Lk.Runtime.with(Ob.Obj.of(rs), ss) == Obj(Funs(List.append(&2, Nt.Fun, rs, ss), Exports())) : Ob.Obj}:
  +o = Ob.Obj.empty()
  +p = Ob.Obj.funs(rs, o)
  %Equal.sym(Ss(), Funs(List.append(&2, Nt.Fun, rs, ss), Exports()), Funs(rs, Funs(ss, Exports())), funs.app(rs, ss, Exports())) : {Lk.Runtime.with(Ob.Obj.of(rs), ss) == Obj(_) : Ob.Obj}
  Equal.sym(Ob.Obj, Oj.adds(Codes(Funs(rs, Funs(ss, Exports()))), o), Oj.adds(Codes(Exports()), Ob.Obj.funs(ss, p)),
    Equal.trans(Ob.Obj, Oj.adds(Codes(Funs(rs, Funs(ss, Exports()))), o), Oj.adds(Codes(Funs(ss, Exports())), p), Oj.adds(Codes(Exports()), Ob.Obj.funs(ss, p)), adds.funs(rs, Funs(ss, Exports()), o), adds.funs(ss, Exports(), p)))

# The functions of an object
# --------------------------

def all.rev(bs: List<&2, Ob.Body>, fs: List<&2, Em.Body>, +xs: List<&2, Ob.Body>, +ys: List<&2, Em.Body>, +n: Nu.Nums, +t: Ob.Tables, a: Oj.All(bs, fs, n, t), b: Oj.All(xs, ys, n, t)) -> Oj.All(Lk.Bodies.rev(bs, xs), K.rev(Em.Body, fs, ys), n, t):
  match bs fs:
    case Nil{} Nil{}:
      b
    case Con{+x, +rest} Con{+f, +more}:
      (h, r) = a
      all.rev(rest, more, Con{x, xs}, Con{f, ys}, n, t, r, (h, b))
    case Nil{} Con{+f, +more}:
      K.ft(Oj.All(xs, K.rev(Em.Body, Con{f, more}, ys), n, t), a)
    case Con{+x, +rest} Nil{}:
      K.ft(Oj.All(Lk.Bodies.rev(Con{x, rest}, xs), ys, n, t), a)

def bodies.of(o: Ob.Obj) -> {Lk.Obj.bodies(o) == Lk.Bodies.rev(Oj.Obj.bs(o), Nil{}) : List<&2, Ob.Body>}:
  match o:
    case Ob.Obj{_, _, _, _}:
      {==}

def tabs.of(o: Ob.Obj) -> {Lk.Obj.tables(o) == Oj.Obj.tabs(o) : Ob.Tables}:
  match o:
    case Ob.Obj{_, _, _, _}:
      {==}

# an object has its last function first; n: any numbers
def raw(+ts: Ss(), +n: Nu.Nums) -> Oj.All(Oj.Obj.bs(Obj(ts)), K.rev(Em.Body, Codes(ts), Nil{}), n, Oj.Obj.tabs(Obj(ts))):
  +o = Ob.Obj.empty()
  +fs = Codes(ts)
  Oj.adds.all(fs, o, Nil{}, n, Oj.Obj.tabs(Oj.adds(fs, o)), Oj.no.tabs(), Oj.fwd.own(o, Oj.adds(fs, o), Oj.adds.fwd(fs, o, Oj.no.tabs())), Nd.subs.refl(Oj.Obj.tabs(Oj.adds(fs, o))), Unit{})

# in their order
def whole(+ts: Ss(), +n: Nu.Nums) -> Oj.All(Lk.Obj.bodies(Obj(ts)), Codes(ts), n, Oj.Obj.tabs(Obj(ts))):
  +fs = Codes(ts)
  +t = Oj.Obj.tabs(Obj(ts))
  +bs = Oj.Obj.bs(Obj(ts))
  +e = {Equal.trans(List<&2, Em.Body>, K.rev(Em.Body, K.rev(Em.Body, fs, Nil{}), Nil{}), K.app(Em.Body, fs, Nil{}), fs, K.rev.rev(Em.Body, fs, Nil{}, Nil{}), K.app.nil(Em.Body, fs)) : {K.rev(Em.Body, K.rev(Em.Body, fs, Nil{}), Nil{}) == fs : List<&2, Em.Body>}}
  %Equal.sym(List<&2, Ob.Body>, Lk.Obj.bodies(Obj(ts)), Lk.Bodies.rev(bs, Nil{}), bodies.of(Obj(ts))) : Oj.All(_, fs, n, t)
  %e : Oj.All(Lk.Bodies.rev(bs, Nil{}), _, n, t)
  all.rev(bs, K.rev(Em.Body, fs, Nil{}), Nil{}, Nil{}, n, t, raw(ts, n), Unit{})

# the function b of an object with the tables t is the slot number u of ts
def Is(-ts: Ss(), -u: Nat, -b: Ob.Body, -n: Nu.Nums, -t: Ob.Tables) -> Data:
  Sigma<&2, &2, Sl.Slot, s => K.P2({List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}, Oj.One(b, Sl.Slot.body(s), n, t))>

def at(bs: List<&2, Ob.Body>, ts: Ss(), u: Nat, +b: Ob.Body, +n: Nu.Nums, +t: Ob.Tables, a: Oj.All(bs, Codes(ts), n, t), e: {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}) -> Is(ts, u, b, n, t):
  match bs ts u:
    case Nil{} +ts0 +u0:
      K.none.some(Ob.Body, Is(ts0, u0, b, n, t), b, e)
    case Con{+x, +rest} Con{+s, +more} 0n:
      (h, _) = a
      (s, ({==}, (%K.some.inj(Ob.Body, x, b, e) : Oj.One(_, Sl.Slot.body(s), n, t); h)))
    case Con{_, +rest} Con{_, +more} 1n+v:
      (_, r) = a
      at(rest, more, v, b, n, t, r, e)
    case Con{+x, +rest} Nil{} +u0:
      K.ft(Is(Nil{}, u0, b, n, t), a)

# the slot number u of ts is a function of the object
def Has(-bs: List<&2, Ob.Body>, -u: Nat) -> Data:
  Sigma<&2, &2, Ob.Body, b => {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}>

def has(bs: List<&2, Ob.Body>, ts: Ss(), u: Nat, +s: Sl.Slot, -n: Nu.Nums, -t: Ob.Tables, a: Oj.All(bs, Codes(ts), n, t), e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}) -> Has(bs, u):
  match bs ts u:
    case +bs0 Nil{} +u0:
      K.none.some(Sl.Slot, Has(bs0, u0), s, e)
    case Con{+b, _} Con{_, _} 0n:
      (b, {==})
    case Con{_, +rest} Con{_, +more} 1n+v:
      (_, r) = a
      has(rest, more, v, s, n, t, r, e)
    case Nil{} Con{_, _} +u0:
      K.ft(Has(Nil{}, u0), a)
