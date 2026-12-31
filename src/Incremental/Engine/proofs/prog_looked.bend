# The engine: the homes that a compile looks at
# =============================================
#
# The search proposes some homes, and those of the defs that changed come to them (Looked).
# renew takes only these from the proposal, each with its object now; the other ones stay as
# they were. What the tests of the engine say of a list, they say of each home of it.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./prog_one.bend as Po
import ../../../Shared/proofs/bools.bend as Pn
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/shared/proofs/walk_ends.bend as We
import ../../../Targets/shared/backend.bend as Be
import ../core.bend as Co
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/proofs/home_map.bend as Hp

def Name() -> Data:
  List<&2, Word(8n)>

def Homes() -> Data:
  List<&2, Nt.Home>

def Seens(-TO: Data) -> Data:
  Hm.Homes<Wk.Seen<TO>>

def Seen(-TO: Data) -> Data:
  Maybe<&2, Wk.Seen<TO>>

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def F(b: Bool) -> Data:
  {b == False{} : Bool}

# Homes that differ
# -----------------

# a home that is not h, the other way round
def home.ne(+h: Nt.Home, +i: Nt.Home, e: F(Nt.Home.is_eq(h, i))) -> Hp.Apart(i, h):
  Equal.trans(Bool, Cmp.is_eq(Hm.Home.cmp(i, h)), Nt.Home.is_eq(i, h), False{}, O.home.by(i, h), We.home.ne(h, i, Nt.Home.is_eq(i, h), {==}, e))

# The new table
# -------------

# what renew takes of the home i
def Now(-R: Data, -TO: Data, -L: Data, +i: Nt.Home, +ps: Seens(TO), +st: Co.Engine<R, TO, L>) -> Seen(TO):
  Co.Seen.with(TO, Hm.Homes.get(Wk.Seen<TO>, i, ps), Co.Engine.object(R, TO, L, i, st))

def renew.if(b: Bool, +u: Nt.Home, +i: Nt.Home, +ps: Seens(Ob.Obj), +st: En.Engine, +r: Seens(Ob.Obj), +x: Bool, +old: Seen(Ob.Obj), +e: {Nt.Home.is_eq(u, i) == b : Bool}, +d: T(Tu.Home.is_def(i)), ih: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, r) == Bool.pick(Seen(Ob.Obj), x, Now(Ob.Obj, Ob.Obj, Lk.Linked, i, ps, st), old) : Seen(Ob.Obj)}) ->
  {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hm.Homes.set(Wk.Seen<Ob.Obj>, u, Now(Ob.Obj, Ob.Obj, Lk.Linked, u, ps, st), r)) == Bool.pick(Seen(Ob.Obj), Bool.or(b, x), Now(Ob.Obj, Ob.Obj, Lk.Linked, i, ps, st), old) : Seen(Ob.Obj)}:
  match b:
    case True{}:
      %Equal.sym(Nt.Home, u, i, Same.home.eq(u, i, e)) : {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hm.Homes.set(Wk.Seen<Ob.Obj>, _, Now(Ob.Obj, Ob.Obj, Lk.Linked, _, ps, st), r)) == Now(Ob.Obj, Ob.Obj, Lk.Linked, i, ps, st) : Seen(Ob.Obj)}
      Hp.get.set(Wk.Seen<Ob.Obj>, i, Now(Ob.Obj, Ob.Obj, Lk.Linked, i, ps, st), r, d)
    case False{}:
      Equal.trans(Seen(Ob.Obj), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hm.Homes.set(Wk.Seen<Ob.Obj>, u, Now(Ob.Obj, Ob.Obj, Lk.Linked, u, ps, st), r)), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, r), Bool.pick(Seen(Ob.Obj), x, Now(Ob.Obj, Ob.Obj, Lk.Linked, i, ps, st), old), Hp.get.other(Wk.Seen<Ob.Obj>, u, i, Now(Ob.Obj, Ob.Obj, Lk.Linked, u, ps, st), r, home.ne(u, i, e)), ih)

# FACT: the homes us are as in ps, each with its object in st, and the other ones as in was
def renew.get(us: Homes(), +ps: Seens(Ob.Obj), +st: En.Engine, +was: Seens(Ob.Obj), +i: Nt.Home, +d: T(Tu.Home.is_def(i))) ->
  {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, En.Homes.renew(us, ps, st, was)) == Bool.pick(Seen(Ob.Obj), En.Homes.are_in(us, i), Now(Ob.Obj, Ob.Obj, Lk.Linked, i, ps, st), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, was)) : Seen(Ob.Obj)}:
  match us:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      %Po.homes.or(u, rest, i) :
        {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, En.Homes.renew(Con{u, rest}, ps, st, was)) == Bool.pick(Seen(Ob.Obj), _, Now(Ob.Obj, Ob.Obj, Lk.Linked, i, ps, st), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, was)) : Seen(Ob.Obj)}
      renew.if(Nt.Home.is_eq(u, i), u, i, ps, st, En.Homes.renew(rest, ps, st, was), En.Homes.are_in(rest, i), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, was), {==}, d, renew.get(rest, ps, st, was, i, d))

# Each home once
# --------------

def Marks() -> Data:
  Hm.Homes<Unit>

def marked(+i: Nt.Home, +t: Marks()) -> Bool:
  Wk.Homes.has(Unit, i, t)

def Mark(+h: Nt.Home, +t: Marks()) -> Marks():
  Hm.Homes.set(Unit, h, Some{Unit{}}, t)

# whether i is marked once h is
def mark.if(b: Bool, +h: Nt.Home, +i: Nt.Home, +t: Marks(), +e: {Nt.Home.is_eq(h, i) == b : Bool}, +d: T(Tu.Home.is_def(i))) -> {marked(i, Mark(h, t)) == Bool.or(b, marked(i, t)) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nt.Home, h, i, Same.home.eq(h, i, e)) : {marked(i, Mark(_, t)) == True{} : Bool}
      %Equal.sym(Maybe<&2, Unit>, Hm.Homes.get(Unit, i, Mark(i, t)), Some{Unit{}}, Hp.get.set(Unit, i, Some{Unit{}}, t, d)) : {Maybe.is_some(&2, Unit, _) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Unit>, Hm.Homes.get(Unit, i, Mark(h, t)), Hm.Homes.get(Unit, i, t), Hp.get.other(Unit, h, i, Some{Unit{}}, t, home.ne(h, i, e))) : {Maybe.is_some(&2, Unit, _) == marked(i, t) : Bool}
      {==}

def mark(+h: Nt.Home, +i: Nt.Home, +t: Marks(), +d: T(Tu.Home.is_def(i))) -> {marked(i, Mark(h, t)) == Bool.or(Nt.Home.is_eq(h, i), marked(i, t)) : Bool}:
  mark.if(Nt.Home.is_eq(h, i), h, i, t, {==}, d)

def once.in.if(b: Bool, +h: Nt.Home, +i: Nt.Home, +t: Marks(), +rest: Homes(), +d: T(Tu.Home.is_def(i)), +eb: {marked(h, t) == b : Bool}, e: T(Bool.or(Nt.Home.is_eq(h, i), En.Homes.are_in(rest, i))),
  ih: (@+u: Marks() -> T(En.Homes.are_in(rest, i)) -> T(Bool.or(marked(i, u), En.Homes.are_in(Hm.Homes.once(rest, u), i))))) -> T(Bool.or(marked(i, t), En.Homes.are_in(Hm.Homes.once.if(b, h, t, u => Hm.Homes.once(rest, u)), i))):
  match b:
    case True{}:
      Pn.or.case(Nt.Home.is_eq(h, i), En.Homes.are_in(rest, i), T(Bool.or(marked(i, t), En.Homes.are_in(Hm.Homes.once(rest, t), i))), e, x => Pn.or.l(marked(i, t), En.Homes.are_in(Hm.Homes.once(rest, t), i), (%Same.home.eq(h, i, x) : T(marked(_, t)); eb)), x => ih(t)(x))
    case False{}:
      +more = En.Homes.are_in(Hm.Homes.once(rest, Mark(h, t)), i)
      +one = Nt.Home.is_eq(h, i)
      %Po.homes.or(h, Hm.Homes.once(rest, Mark(h, t)), i) : T(Bool.or(marked(i, t), _))
      Pn.or.case(one, En.Homes.are_in(rest, i), T(Bool.or(marked(i, t), Bool.or(one, more))), e, x => Pn.or.r(marked(i, t), Bool.or(one, more), Pn.or.l(one, more, x)),
        x => Pn.or.case(marked(i, Mark(h, t)), more, T(Bool.or(marked(i, t), Bool.or(one, more))), ih(Mark(h, t))(x),
          y => Pn.or.case(one, marked(i, t), T(Bool.or(marked(i, t), Bool.or(one, more))), (%mark(h, i, t, d) : T(_); y), z => Pn.or.r(marked(i, t), Bool.or(one, more), Pn.or.l(one, more, z)), z => Pn.or.l(marked(i, t), Bool.or(one, more), z)),
          y => Pn.or.r(marked(i, t), Bool.or(one, more), Pn.or.r(one, more, y))))

# FACT: once has each def of hs, but for the marked ones
def once.in(hs: Homes(), +t: Marks(), +i: Nt.Home, +d: T(Tu.Home.is_def(i)), e: T(En.Homes.are_in(hs, i))) -> T(Bool.or(marked(i, t), En.Homes.are_in(Hm.Homes.once(hs, t), i))):
  match hs:
    case Nil{}:
      K.ff(T(Bool.or(marked(i, t), False{})), e)
    case Con{+h, +rest}:
      once.in.if(marked(h, t), h, i, t, rest, d, {==}, Po.homes.open(h, rest, i, e), +u => x => once.in(rest, u, i, d, x))

def not.or.r(a: Bool, -b: Bool, h: F(Bool.or(a, b))) -> F(b):
  match a:
    case True{}:
      K.ft(F(b), h)
    case False{}:
      h

def not.both(-b: Bool, x: T(b), y: F(b), -g: Data) -> g:
  K.ff(g, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, y), x))

def once.new.if(b: Bool, +h: Nt.Home, +i: Nt.Home, +t: Marks(), +rest: Homes(), +d: T(Tu.Home.is_def(i)), +eb: {marked(h, t) == b : Bool}, e: T(En.Homes.are_in(Hm.Homes.once.if(b, h, t, u => Hm.Homes.once(rest, u)), i)),
  ih: (@+u: Marks() -> T(En.Homes.are_in(Hm.Homes.once(rest, u), i)) -> F(marked(i, u)))) -> F(marked(i, t)):
  match b:
    case True{}:
      ih(t)(e)
    case False{}:
      Po.homes.case(h, Hm.Homes.once(rest, Mark(h, t)), i, F(marked(i, t)), e, x => (%Same.home.eq(h, i, x) : F(marked(_, t)); eb), x => not.or.r(Nt.Home.is_eq(h, i), marked(i, t), (%mark(h, i, t, d) : F(_); ih(Mark(h, t))(x))))

# FACT: and none of the marked ones
def once.new(hs: Homes(), +t: Marks(), +i: Nt.Home, +d: T(Tu.Home.is_def(i)), e: T(En.Homes.are_in(Hm.Homes.once(hs, t), i))) -> F(marked(i, t)):
  match hs:
    case Nil{}:
      K.ff(F(marked(i, t)), e)
    case Con{+h, +rest}:
      once.new.if(marked(h, t), h, i, t, rest, d, {==}, e, +u => x => once.new(rest, u, i, d, x))

# each def of the list is there once
def Once(us: Homes()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+h, +rest}:
      K.P2(F(Bool.and(Tu.Home.is_def(h), En.Homes.are_in(rest, h))), Once(rest))

def once.head.if(b: Bool, d: Bool, +h: Nt.Home, +t: Marks(), +rest: Homes(), +ed: {Tu.Home.is_def(h) == d : Bool}, eb: {En.Homes.are_in(Hm.Homes.once(rest, Mark(h, t)), h) == b : Bool}) -> F(Bool.and(d, b)):
  match b d:
    case True{} True{}:
      not.both(marked(h, Mark(h, t)), (%Equal.sym(Bool, marked(h, Mark(h, t)), Bool.or(Nt.Home.is_eq(h, h), marked(h, t)), mark(h, h, t, ed)) : T(_); Pn.or.l(Nt.Home.is_eq(h, h), marked(h, t), Same.home.refl(h))), once.new(rest, Mark(h, t), h, ed, eb), F(True{}))
    case False{} True{}:
      {==}
    case _ False{}:
      {==}

def once.is.if(b: Bool, +h: Nt.Home, +t: Marks(), +rest: Homes(), ih: (@+u: Marks() -> Once(Hm.Homes.once(rest, u)))) -> Once(Hm.Homes.once.if(b, h, t, u => Hm.Homes.once(rest, u))):
  match b:
    case True{}:
      ih(t)
    case False{}:
      (once.head.if(En.Homes.are_in(Hm.Homes.once(rest, Mark(h, t)), h), Tu.Home.is_def(h), h, t, rest, {==}, {==}), ih(Mark(h, t)))

# FACT: once has each def once
def once.is(hs: Homes(), +t: Marks()) -> Once(Hm.Homes.once(hs, t)):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      once.is.if(marked(h, t), h, t, rest, +u => once.is(rest, u))

def none.marked(i: Nt.Home) -> F(marked(i, Hm.Homes.none(Unit))):
  match i:
    case Nt.Home.def{Nt.Side.call{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def once.has(+hs: Homes(), +i: Nt.Home, +d: T(Tu.Home.is_def(i)), e: T(En.Homes.are_in(hs, i))) -> T(En.Homes.are_in(Hm.Homes.once(hs, Hm.Homes.none(Unit)), i)):
  (%none.marked(i) : T(Bool.or(_, En.Homes.are_in(Hm.Homes.once(hs, Hm.Homes.none(Unit)), i))); once.in(hs, Hm.Homes.none(Unit), i, d, e))

# The homes of some defs
# ----------------------

def Three(+k: Name(), r: Homes()) -> Homes():
  Con{Nt.Home.def{Nt.Side.call{}, k}, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}}

# each home of the def k is one of the three
def three.in(s: Nt.Side, +k: Name(), +r: Homes()) -> T(En.Homes.are_in(Three(k, r), Nt.Home.def{s, k})):
  match s:
    case Nt.Side.call{}:
      +h = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      Po.homes.head(h, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}, h, Same.home.refl(h))
    case Nt.Side.value{}:
      +h = {Nt.Home.def{Nt.Side.value{}, k} : Nt.Home}
      Po.homes.tail(Nt.Home.def{Nt.Side.call{}, k}, Con{h, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}, h, Po.homes.head(h, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}, h, Same.home.refl(h)))
    case Nt.Side.tree{}:
      +h = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      Po.homes.tail(Nt.Home.def{Nt.Side.call{}, k}, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{h, r}}, h, Po.homes.tail(Nt.Home.def{Nt.Side.value{}, k}, Con{h, r}, h,
        Po.homes.head(h, r, h, Same.home.refl(h))))

def three.out(+k: Name(), +r: Homes(), +i: Nt.Home, e: T(En.Homes.are_in(r, i))) -> T(En.Homes.are_in(Three(k, r), i)):
  Po.homes.tail(Nt.Home.def{Nt.Side.call{}, k}, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}, i, Po.homes.tail(Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}, i,
    Po.homes.tail(Nt.Home.def{Nt.Side.tree{}, k}, r, i, e)))

# FACT: the homes of the defs ks, and those of r
def names.homes(ks: List<&2, Name()>, +r: Homes(), +s: Nt.Side, +j: Name(), e: T(Bool.or(Co.Names.has(ks, j), En.Homes.are_in(r, Nt.Home.def{s, j})))) -> T(En.Homes.are_in(Be.Names.homes(ks, r), Nt.Home.def{s, j})):
  match ks:
    case Nil{}:
      e
    case Con{+k, +rest}:
      +h = {Nt.Home.def{s, j} : Nt.Home}
      +old = En.Homes.are_in(r, h)
      +new = En.Homes.are_in(Three(k, r), h)
      names.homes(rest, Three(k, r), s, j, Pn.or.case(Bool.or(Sd.Name.is_eq(k, j), Co.Names.has(rest, j)), old, T(Bool.or(Co.Names.has(rest, j), new)), e,
        x => Pn.or.case(Sd.Name.is_eq(k, j), Co.Names.has(rest, j), T(Bool.or(Co.Names.has(rest, j), new)), x,
          y => Pn.or.r(Co.Names.has(rest, j), new, (%Np.name.eq(k, j, y) : T(En.Homes.are_in(Three(k, r), Nt.Home.def{s, _})); three.in(s, k, r))), y => Pn.or.l(Co.Names.has(rest, j), new, y)),
        x => Pn.or.r(Co.Names.has(rest, j), new, three.out(k, r, h, x))))

# What a test says of one home
# ----------------------------

def held.at(ls: Homes(), +hs: Seens(Ob.Obj), +ss: Homes(), +i: Nt.Home, a: T(En.Homes.are_held(ls, hs, ss)), e: T(En.Homes.are_in(ls, i))) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), i, hs, ss)):
  match ls:
    case Nil{}:
      K.ff(T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), i, hs, ss)), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), h, hs, ss), En.Homes.are_held(rest, hs, ss)))}
      Po.homes.case(h, rest, i, T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), i, hs, ss)), e,
        x => (%Same.home.eq(h, i, x) : T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, _, hs), _, hs, ss)); K.and.l(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), h, hs, ss), En.Homes.are_held(rest, hs, ss), b)),
        x => held.at(rest, hs, ss, i, K.and.r(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), h, hs, ss), En.Homes.are_held(rest, hs, ss), b), x))

# the home j is there, or has no def
def Fits(-TO: Data, +j: Nt.Home, +hs: Seens(TO), +ds: Nm.Trie<Bk.Def>) -> Bool:
  Bool.or(Wk.Homes.has(Wk.Seen<TO>, j, hs), Be.Home.is_free(j, ds))

def there.at(ls: Homes(), +hs: Seens(Ob.Obj), +ds: Nm.Trie<Bk.Def>, +i: Nt.Home, a: T(En.Homes.are_there(ls, hs, ds)), e: T(En.Homes.are_in(ls, i))) -> T(Fits(Ob.Obj, i, hs, ds)):
  match ls:
    case Nil{}:
      K.ff(T(Fits(Ob.Obj, i, hs, ds)), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(Fits(Ob.Obj, h, hs, ds), En.Homes.are_there(rest, hs, ds)))}
      Po.homes.case(h, rest, i, T(Fits(Ob.Obj, i, hs, ds)), e, x => (%Same.home.eq(h, i, x) : T(Fits(Ob.Obj, _, hs, ds)); K.and.l(Fits(Ob.Obj, h, hs, ds), En.Homes.are_there(rest, hs, ds), b)),
        x => there.at(rest, hs, ds, i, K.and.r(Fits(Ob.Obj, h, hs, ds), En.Homes.are_there(rest, hs, ds), b), x))

def apart.at(ls: Homes(), +j: Nt.Home, +hs: Seens(Ob.Obj), +i: Nt.Home, a: T(En.Homes.are_apart(ls, j, hs)), e: T(En.Homes.are_in(ls, i))) -> T(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), j))):
  match ls:
    case Nil{}:
      K.ff(T(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), j))), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), j)), En.Homes.are_apart(rest, j, hs)))}
      Po.homes.case(h, rest, i, T(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), j))), e,
        x => (%Same.home.eq(h, i, x) : T(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, _, hs), j))); K.and.l(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), j)), En.Homes.are_apart(rest, j, hs), b)),
        x => apart.at(rest, j, hs, i, K.and.r(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), j)), En.Homes.are_apart(rest, j, hs), b), x))

# what are_fine says of the home i
def Fine(+i: Nt.Home, +hs: Seens(Ob.Obj), +was: Seens(Ob.Obj), +ss: Homes(), +st: En.Engine) -> Bool:
  Bool.and(En.Seen.is_fine(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), i, hs, ss, st), En.Homes.are_held(En.Seen.homes(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, was)), hs, ss))

def fine.at(us: Homes(), +hs: Seens(Ob.Obj), +was: Seens(Ob.Obj), +ss: Homes(), +st: En.Engine, +i: Nt.Home, a: T(En.Homes.are_fine(us, hs, was, ss, st)), e: T(En.Homes.are_in(us, i))) -> T(Fine(i, hs, was, ss, st)):
  match us:
    case Nil{}:
      K.ff(T(Fine(i, hs, was, ss, st)), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(Fine(h, hs, was, ss, st), En.Homes.are_fine(rest, hs, was, ss, st)))}
      Po.homes.case(h, rest, i, T(Fine(i, hs, was, ss, st)), e, x => (%Same.home.eq(h, i, x) : T(Fine(_, hs, was, ss, st)); K.and.l(Fine(h, hs, was, ss, st), En.Homes.are_fine(rest, hs, was, ss, st), b)),
        x => fine.at(rest, hs, was, ss, st, i, K.and.r(Fine(h, hs, was, ss, st), En.Homes.are_fine(rest, hs, was, ss, st), b), x))
