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
import ./nums.bend as Nu
import ./object.bend as Oj
import ./x86_emit.bend as Xe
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
  [Sl.Slot.alloc{}, Sl.Slot.run{}, Sl.Slot.save{}, Sl.Slot.load{}]

# the runtime rs with the functions ss that start the program
def obj.rt(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>) -> {Lk.Runtime.with(Ob.Obj.of(rs), ss) == Obj(Funs(List.append(&2, Nt.Fun, rs, ss), Exports())) : Ob.Obj}:
  +o = Ob.Obj.empty()
  +p = Ob.Obj.funs(rs, o)
  %Equal.sym(Ss(), Funs(List.append(&2, Nt.Fun, rs, ss), Exports()), Funs(rs, Funs(ss, Exports())), funs.app(rs, ss, Exports())) : {Lk.Runtime.with(Ob.Obj.of(rs), ss) == Obj(_) : Ob.Obj}
  Equal.sym(Ob.Obj, Oj.adds(Codes(Funs(rs, Funs(ss, Exports()))), o), Oj.adds(Codes(Exports()), Ob.Obj.funs(ss, p)),
    Equal.trans(Ob.Obj, Oj.adds(Codes(Funs(rs, Funs(ss, Exports()))), o), Oj.adds(Codes(Funs(ss, Exports())), p), Oj.adds(Codes(Exports()), Ob.Obj.funs(ss, p)), adds.funs(rs, Funs(ss, Exports()), o), adds.funs(ss, Exports(), p)))

# The functions of an object
# --------------------------

def all.rev(bs: List<&2, Ob.Body>, fs: List<&2, Em.Body>, +xs: List<&2, Ob.Body>, +ys: List<&2, Em.Body>, +n: Nu.Nums, +t: Ob.Tables, a: Xe.All(bs, fs, n, t), b: Xe.All(xs, ys, n, t)) -> Xe.All(Lk.Bodies.rev(bs, xs), K.rev(Em.Body, fs, ys), n, t):
  match bs fs:
    case Nil{} Nil{}:
      b
    case Con{+x, +rest} Con{+f, +more}:
      (h, r) = a
      all.rev(rest, more, Con{x, xs}, Con{f, ys}, n, t, r, (h, b))
    case Nil{} Con{+f, +more}:
      K.ft(Xe.All(xs, K.rev(Em.Body, Con{f, more}, ys), n, t), a)
    case Con{+x, +rest} Nil{}:
      K.ft(Xe.All(Lk.Bodies.rev(Con{x, rest}, xs), ys, n, t), a)

def bodies.of(o: Ob.Obj) -> {Lk.Obj.bodies(o) == Lk.Bodies.rev(Oj.Obj.bs(o), Nil{}) : List<&2, Ob.Body>}:
  match o:
    case Ob.Obj{_, _, _, _}:
      {==}

def tabs.of(o: Ob.Obj) -> {Lk.Obj.tables(o) == Oj.Obj.tabs(o) : Ob.Tables}:
  match o:
    case Ob.Obj{_, _, _, _}:
      {==}

# an object has its last function first; n: any numbers
def raw(+ts: Ss(), +n: Nu.Nums) -> Xe.All(Oj.Obj.bs(Obj(ts)), K.rev(Em.Body, Codes(ts), Nil{}), n, Oj.Obj.tabs(Obj(ts))):
  +o = Ob.Obj.empty()
  +fs = Codes(ts)
  Xe.adds.all(fs, o, Nil{}, n, Oj.Obj.tabs(Oj.adds(fs, o)), Xe.no.tabs(), Xe.obj.fwd.own(o, Oj.adds(fs, o), Xe.adds.fwd(fs, o, Xe.no.tabs())), Xe.subs.refl(Oj.Obj.tabs(Oj.adds(fs, o))), Unit{})

# in their order
def whole(+ts: Ss(), +n: Nu.Nums) -> Xe.All(Lk.Obj.bodies(Obj(ts)), Codes(ts), n, Oj.Obj.tabs(Obj(ts))):
  +fs = Codes(ts)
  +t = Oj.Obj.tabs(Obj(ts))
  +bs = Oj.Obj.bs(Obj(ts))
  +e = {Equal.trans(List<&2, Em.Body>, K.rev(Em.Body, K.rev(Em.Body, fs, Nil{}), Nil{}), K.app(Em.Body, fs, Nil{}), fs, K.rev.rev(Em.Body, fs, Nil{}, Nil{}), K.app.nil(Em.Body, fs)) : {K.rev(Em.Body, K.rev(Em.Body, fs, Nil{}), Nil{}) == fs : List<&2, Em.Body>}}
  %Equal.sym(List<&2, Ob.Body>, Lk.Obj.bodies(Obj(ts)), Lk.Bodies.rev(bs, Nil{}), bodies.of(Obj(ts))) : Xe.All(_, fs, n, t)
  %e : Xe.All(Lk.Bodies.rev(bs, Nil{}), _, n, t)
  all.rev(bs, K.rev(Em.Body, fs, Nil{}), Nil{}, Nil{}, n, t, raw(ts, n), Unit{})

# the function b of an object with the tables t is the slot number u of ts
def Is(-ts: Ss(), -u: Nat, -b: Ob.Body, -n: Nu.Nums, -t: Ob.Tables) -> Data:
  Sigma<&2, &2, Sl.Slot, s => K.P2({List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}, Xe.One(b, Sl.Slot.body(s), n, t))>

def at(bs: List<&2, Ob.Body>, ts: Ss(), u: Nat, +b: Ob.Body, +n: Nu.Nums, +t: Ob.Tables, a: Xe.All(bs, Codes(ts), n, t), e: {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}) -> Is(ts, u, b, n, t):
  match bs ts u:
    case Nil{} +ts0 +u0:
      K.none.some(Ob.Body, Is(ts0, u0, b, n, t), b, e)
    case Con{+x, +rest} Con{+s, +more} 0n:
      (h, _) = a
      (s, ({==}, (%K.some.inj(Ob.Body, x, b, e) : Xe.One(_, Sl.Slot.body(s), n, t); h)))
    case Con{_, +rest} Con{_, +more} 1n+v:
      (_, r) = a
      at(rest, more, v, b, n, t, r, e)
    case Con{+x, +rest} Nil{} +u0:
      K.ft(Is(Nil{}, u0, b, n, t), a)

# the slot number u of ts is a function of the object
def Has(-bs: List<&2, Ob.Body>, -u: Nat) -> Data:
  Sigma<&2, &2, Ob.Body, b => {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}>

def has(bs: List<&2, Ob.Body>, ts: Ss(), u: Nat, +s: Sl.Slot, -n: Nu.Nums, -t: Ob.Tables, a: Xe.All(bs, Codes(ts), n, t), e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}) -> Has(bs, u):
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

def Slot.non_empty(s: Sl.Slot) -> Bool:
  match s:
    case Sl.Slot.empty{}:
      False{}
    case _:
      True{}

def Non_empty(ts: Ss()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{s, rest}:
      Slot.non_empty(s) && Non_empty(rest)

def non_empty.funs(ds: List<&2, Nt.Fun>, +r: Ss(), h: {Non_empty(r) == True{} : Bool}) -> {Non_empty(Funs(ds, r)) == True{} : Bool}:
  match ds:
    case Nil{}:
      h
    case Con{_, rest}:
      non_empty.funs(rest, r, h)

def non_empty.at(ts: Ss(), u: Nat, +s: Sl.Slot, h: {Non_empty(ts) == True{} : Bool}, e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}) -> {Slot.non_empty(s) == True{} : Bool}:
  match ts u:
    case Nil{} _:
      K.none.some(Sl.Slot, {Slot.non_empty(s) == True{} : Bool}, s, e)
    case Con{+t, +rest} 0n:
      %K.some.inj(Sl.Slot, t, s, e) : {Slot.non_empty(_) == True{} : Bool}
      K.and.l(Slot.non_empty(t), Non_empty(rest), h)
    case Con{+t, +rest} 1n+v:
      non_empty.at(rest, v, s, K.and.r(Slot.non_empty(t), Non_empty(rest), h), e)
