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
import ../../../Targets/Wasm/Link/proofs/num_order.bend as O
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./prog_one.bend as Po
import ../../../Shared/proofs/bools.bend as Pn
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/shared/walk.bend as Wk
import ../../../Shared/proofs/order.bend as Ord

def Name() -> Data:
  List<&2, Word(8n)>

def Homes() -> Data:
  List<&2, Nt.Home>

def Seens() -> Data:
  Hm.Homes<Wk.Seen<Ob.Obj>>

def Seen() -> Data:
  Maybe<&2, Wk.Seen<Ob.Obj>>

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def F(b: Bool) -> Data:
  {b == False{} : Bool}

# Homes that differ
# -----------------

def flip.eq(c: Cmp, h: F(Cmp.is_eq(c))) -> F(Cmp.is_eq(Ord.flip(c))):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      h
    case GT{}:
      {==}

# a home that is not h, the other way round
def home.ne(+h: Nt.Home, +i: Nt.Home, e: F(En.Home.is_eq(h, i))) -> F(En.Home.is_eq(i, h)):
  %Equal.sym(Cmp, Lk.Home.cmp(i, h), Ord.flip(Lk.Home.cmp(h, i)), O.home.flip(h, i)) : F(Cmp.is_eq(_))
  flip.eq(Lk.Home.cmp(h, i), e)

# The new table
# -------------

# what renew takes of the home i
def Now(+i: Nt.Home, +ps: Seens(), +st: En.Engine) -> Seen():
  En.Seen.with(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, ps), En.Engine.object(i, st))

def renew.if(b: Bool, +u: Nt.Home, +i: Nt.Home, +ps: Seens(), +st: En.Engine, +r: Seens(), +x: Bool, +old: Seen(), +e: {En.Home.is_eq(u, i) == b : Bool}, +d: T(E.Def.is(i)), ih: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, r) == Bool.pick(Seen(), x, Now(i, ps, st), old) : Seen()}) ->
  {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hm.Homes.set(Wk.Seen<Ob.Obj>, u, Now(u, ps, st), r)) == Bool.pick(Seen(), Bool.or(b, x), Now(i, ps, st), old) : Seen()}:
  match b:
    case True{}:
      %Equal.sym(Nt.Home, u, i, Po.home.eq(u, i, e)) : {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hm.Homes.set(Wk.Seen<Ob.Obj>, _, Now(_, ps, st), r)) == Now(i, ps, st) : Seen()}
      Me.get.set(Wk.Seen<Ob.Obj>, i, Now(i, ps, st), r, d)
    case False{}:
      Equal.trans(Seen(), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hm.Homes.set(Wk.Seen<Ob.Obj>, u, Now(u, ps, st), r)), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, r), Bool.pick(Seen(), x, Now(i, ps, st), old), Me.get.other(Wk.Seen<Ob.Obj>, u, i, Now(u, ps, st), r, home.ne(u, i, e)), ih)

# FACT: the homes us are as in ps, each with its object in st, and the other ones as in was
def renew.get(us: Homes(), +ps: Seens(), +st: En.Engine, +was: Seens(), +i: Nt.Home, +d: T(E.Def.is(i))) ->
  {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, En.Homes.renew(us, ps, st, was)) == Bool.pick(Seen(), En.Homes.are_in(us, i), Now(i, ps, st), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, was)) : Seen()}:
  match us:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      renew.if(En.Home.is_eq(u, i), u, i, ps, st, En.Homes.renew(rest, ps, st, was), En.Homes.are_in(rest, i), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, was), {==}, d, renew.get(rest, ps, st, was, i, d))

# Each home once
# --------------

def Marks() -> Data:
  Hm.Homes<Unit>

def marked(+i: Nt.Home, +t: Marks()) -> Bool:
  Wk.Homes.has(Unit, i, t)

def Mark(+h: Nt.Home, +t: Marks()) -> Marks():
  Hm.Homes.set(Unit, h, Some{Unit{}}, t)

# whether i is marked once h is
def mark.if(b: Bool, +h: Nt.Home, +i: Nt.Home, +t: Marks(), +e: {En.Home.is_eq(h, i) == b : Bool}, +d: T(E.Def.is(i))) -> {marked(i, Mark(h, t)) == Bool.or(b, marked(i, t)) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nt.Home, h, i, Po.home.eq(h, i, e)) : {marked(i, Mark(_, t)) == True{} : Bool}
      %Equal.sym(Maybe<&2, Unit>, Hm.Homes.get(Unit, i, Mark(i, t)), Some{Unit{}}, Me.get.set(Unit, i, Some{Unit{}}, t, d)) : {Maybe.is_some(&2, Unit, _) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Unit>, Hm.Homes.get(Unit, i, Mark(h, t)), Hm.Homes.get(Unit, i, t), Me.get.other(Unit, h, i, Some{Unit{}}, t, home.ne(h, i, e))) : {Maybe.is_some(&2, Unit, _) == marked(i, t) : Bool}
      {==}

def mark(+h: Nt.Home, +i: Nt.Home, +t: Marks(), +d: T(E.Def.is(i))) -> {marked(i, Mark(h, t)) == Bool.or(En.Home.is_eq(h, i), marked(i, t)) : Bool}:
  mark.if(En.Home.is_eq(h, i), h, i, t, {==}, d)

def once.in.if(b: Bool, +h: Nt.Home, +i: Nt.Home, +t: Marks(), +rest: Homes(), +d: T(E.Def.is(i)), +eb: {marked(h, t) == b : Bool}, e: T(Bool.or(En.Home.is_eq(h, i), En.Homes.are_in(rest, i))),
  ih: (@+u: Marks() -> T(En.Homes.are_in(rest, i)) -> T(Bool.or(marked(i, u), En.Homes.are_in(Lk.Homes.once(rest, u), i))))) -> T(Bool.or(marked(i, t), En.Homes.are_in(Lk.Homes.once.if(b, h, t, u => Lk.Homes.once(rest, u)), i))):
  match b:
    case True{}:
      Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(rest, i), T(Bool.or(marked(i, t), En.Homes.are_in(Lk.Homes.once(rest, t), i))), e, x => Po.in.l(marked(i, t), En.Homes.are_in(Lk.Homes.once(rest, t), i), (%Po.home.eq(h, i, x) : T(marked(_, t)); eb)), x => ih(t)(x))
    case False{}:
      +more = En.Homes.are_in(Lk.Homes.once(rest, Mark(h, t)), i)
      +one = En.Home.is_eq(h, i)
      Pn.or.case(one, En.Homes.are_in(rest, i), T(Bool.or(marked(i, t), Bool.or(one, more))), e, x => Po.in.r(marked(i, t), Bool.or(one, more), Po.in.l(one, more, x)),
        x => Pn.or.case(marked(i, Mark(h, t)), more, T(Bool.or(marked(i, t), Bool.or(one, more))), ih(Mark(h, t))(x),
          y => Pn.or.case(one, marked(i, t), T(Bool.or(marked(i, t), Bool.or(one, more))), (%mark(h, i, t, d) : T(_); y), z => Po.in.r(marked(i, t), Bool.or(one, more), Po.in.l(one, more, z)), z => Po.in.l(marked(i, t), Bool.or(one, more), z)),
          y => Po.in.r(marked(i, t), Bool.or(one, more), Po.in.r(one, more, y))))

# FACT: once has each def of hs, but for the marked ones
def once.in(hs: Homes(), +t: Marks(), +i: Nt.Home, +d: T(E.Def.is(i)), e: T(En.Homes.are_in(hs, i))) -> T(Bool.or(marked(i, t), En.Homes.are_in(Lk.Homes.once(hs, t), i))):
  match hs:
    case Nil{}:
      K.ff(T(Bool.or(marked(i, t), False{})), e)
    case Con{+h, +rest}:
      once.in.if(marked(h, t), h, i, t, rest, d, {==}, e, +u => x => once.in(rest, u, i, d, x))

def not.or.r(a: Bool, -b: Bool, h: F(Bool.or(a, b))) -> F(b):
  match a:
    case True{}:
      K.ft(F(b), h)
    case False{}:
      h

def not.both(-b: Bool, x: T(b), y: F(b), -g: Data) -> g:
  K.ff(g, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, y), x))

def once.new.if(b: Bool, +h: Nt.Home, +i: Nt.Home, +t: Marks(), +rest: Homes(), +d: T(E.Def.is(i)), +eb: {marked(h, t) == b : Bool}, e: T(En.Homes.are_in(Lk.Homes.once.if(b, h, t, u => Lk.Homes.once(rest, u)), i)),
  ih: (@+u: Marks() -> T(En.Homes.are_in(Lk.Homes.once(rest, u), i)) -> F(marked(i, u)))) -> F(marked(i, t)):
  match b:
    case True{}:
      ih(t)(e)
    case False{}:
      Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(Lk.Homes.once(rest, Mark(h, t)), i), F(marked(i, t)), e, x => (%Po.home.eq(h, i, x) : F(marked(_, t)); eb), x => not.or.r(En.Home.is_eq(h, i), marked(i, t), (%mark(h, i, t, d) : F(_); ih(Mark(h, t))(x))))

# FACT: and none of the marked ones
def once.new(hs: Homes(), +t: Marks(), +i: Nt.Home, +d: T(E.Def.is(i)), e: T(En.Homes.are_in(Lk.Homes.once(hs, t), i))) -> F(marked(i, t)):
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
      K.P2(F(Bool.and(E.Def.is(h), En.Homes.are_in(rest, h))), Once(rest))

def once.head.if(b: Bool, d: Bool, +h: Nt.Home, +t: Marks(), +rest: Homes(), +ed: {E.Def.is(h) == d : Bool}, eb: {En.Homes.are_in(Lk.Homes.once(rest, Mark(h, t)), h) == b : Bool}) -> F(Bool.and(d, b)):
  match b d:
    case True{} True{}:
      not.both(marked(h, Mark(h, t)), (%Equal.sym(Bool, marked(h, Mark(h, t)), Bool.or(En.Home.is_eq(h, h), marked(h, t)), mark(h, h, t, ed)) : T(_); Po.in.l(En.Home.is_eq(h, h), marked(h, t), Po.home.same(h))), once.new(rest, Mark(h, t), h, ed, eb), F(True{}))
    case False{} True{}:
      {==}
    case _ False{}:
      {==}

def once.is.if(b: Bool, +h: Nt.Home, +t: Marks(), +rest: Homes(), ih: (@+u: Marks() -> Once(Lk.Homes.once(rest, u)))) -> Once(Lk.Homes.once.if(b, h, t, u => Lk.Homes.once(rest, u))):
  match b:
    case True{}:
      ih(t)
    case False{}:
      (once.head.if(En.Homes.are_in(Lk.Homes.once(rest, Mark(h, t)), h), E.Def.is(h), h, t, rest, {==}, {==}), ih(Mark(h, t)))

# FACT: once has each def once
def once.is(hs: Homes(), +t: Marks()) -> Once(Lk.Homes.once(hs, t)):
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

def once.has(+hs: Homes(), +i: Nt.Home, +d: T(E.Def.is(i)), e: T(En.Homes.are_in(hs, i))) -> T(En.Homes.are_in(Lk.Homes.once(hs, Hm.Homes.none(Unit)), i)):
  (%none.marked(i) : T(Bool.or(_, En.Homes.are_in(Lk.Homes.once(hs, Hm.Homes.none(Unit)), i))); once.in(hs, Hm.Homes.none(Unit), i, d, e))

# The homes of some defs
# ----------------------

def Three(+k: Name(), r: Homes()) -> Homes():
  Con{Nt.Home.def{Nt.Side.call{}, k}, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}}

# each home of the def k is one of the three
def three.in(s: Nt.Side, +k: Name(), +r: Homes()) -> T(En.Homes.are_in(Three(k, r), Nt.Home.def{s, k})):
  match s:
    case Nt.Side.call{}:
      +h = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      Po.in.l(En.Home.is_eq(h, h), En.Homes.are_in(Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}, h), Po.home.same(h))
    case Nt.Side.value{}:
      +h = {Nt.Home.def{Nt.Side.value{}, k} : Nt.Home}
      Po.in.r(En.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k}, h), En.Homes.are_in(Con{h, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}, h), Po.in.l(En.Home.is_eq(h, h), En.Homes.are_in(Con{Nt.Home.def{Nt.Side.tree{}, k}, r}, h), Po.home.same(h)))
    case Nt.Side.tree{}:
      +h = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      Po.in.r(En.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k}, h), En.Homes.are_in(Con{Nt.Home.def{Nt.Side.value{}, k}, Con{h, r}}, h), Po.in.r(En.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k}, h), En.Homes.are_in(Con{h, r}, h),
        Po.in.l(En.Home.is_eq(h, h), En.Homes.are_in(r, h), Po.home.same(h))))

def three.out(+k: Name(), +r: Homes(), +i: Nt.Home, e: T(En.Homes.are_in(r, i))) -> T(En.Homes.are_in(Three(k, r), i)):
  Po.in.r(En.Home.is_eq(Nt.Home.def{Nt.Side.call{}, k}, i), En.Homes.are_in(Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}, i), Po.in.r(En.Home.is_eq(Nt.Home.def{Nt.Side.value{}, k}, i), En.Homes.are_in(Con{Nt.Home.def{Nt.Side.tree{}, k}, r}, i),
    Po.in.r(En.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, k}, i), En.Homes.are_in(r, i), e)))

# FACT: the homes of the defs ks, and those of r
def names.homes(ks: List<&2, Name()>, +r: Homes(), +s: Nt.Side, +j: Name(), e: T(Bool.or(En.Names.has(ks, j), En.Homes.are_in(r, Nt.Home.def{s, j})))) -> T(En.Homes.are_in(En.Names.homes(ks, r), Nt.Home.def{s, j})):
  match ks:
    case Nil{}:
      e
    case Con{+k, +rest}:
      +h = {Nt.Home.def{s, j} : Nt.Home}
      +old = En.Homes.are_in(r, h)
      +new = En.Homes.are_in(Three(k, r), h)
      names.homes(rest, Three(k, r), s, j, Pn.or.case(Bool.or(Sd.Name.is_eq(k, j), En.Names.has(rest, j)), old, T(Bool.or(En.Names.has(rest, j), new)), e,
        x => Pn.or.case(Sd.Name.is_eq(k, j), En.Names.has(rest, j), T(Bool.or(En.Names.has(rest, j), new)), x,
          y => Po.in.r(En.Names.has(rest, j), new, (%Np.name.eq(k, j, y) : T(En.Homes.are_in(Three(k, r), Nt.Home.def{s, _})); three.in(s, k, r))), y => Po.in.l(En.Names.has(rest, j), new, y)),
        x => Po.in.r(En.Names.has(rest, j), new, three.out(k, r, h, x))))

# What a test says of one home
# ----------------------------

def held.at(ls: Homes(), +hs: Seens(), +ss: Homes(), +i: Nt.Home, a: T(En.Homes.are_held(ls, hs, ss)), e: T(En.Homes.are_in(ls, i))) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), i, hs, ss)):
  match ls:
    case Nil{}:
      K.ff(T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), i, hs, ss)), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), h, hs, ss), En.Homes.are_held(rest, hs, ss)))}
      Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(rest, i), T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), i, hs, ss)), e,
        x => (%Po.home.eq(h, i, x) : T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, _, hs), _, hs, ss)); K.and.l(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), h, hs, ss), En.Homes.are_held(rest, hs, ss), b)),
        x => held.at(rest, hs, ss, i, K.and.r(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), h, hs, ss), En.Homes.are_held(rest, hs, ss), b), x))

# the home j is there, or has no def
def Fits(+j: Nt.Home, +hs: Seens(), +ds: Nm.Trie<Bk.Def>) -> Bool:
  Bool.or(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, hs), En.Home.is_free(j, ds))

def there.at(ls: Homes(), +hs: Seens(), +ds: Nm.Trie<Bk.Def>, +i: Nt.Home, a: T(En.Homes.are_there(ls, hs, ds)), e: T(En.Homes.are_in(ls, i))) -> T(Fits(i, hs, ds)):
  match ls:
    case Nil{}:
      K.ff(T(Fits(i, hs, ds)), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(Fits(h, hs, ds), En.Homes.are_there(rest, hs, ds)))}
      Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(rest, i), T(Fits(i, hs, ds)), e, x => (%Po.home.eq(h, i, x) : T(Fits(_, hs, ds)); K.and.l(Fits(h, hs, ds), En.Homes.are_there(rest, hs, ds), b)),
        x => there.at(rest, hs, ds, i, K.and.r(Fits(h, hs, ds), En.Homes.are_there(rest, hs, ds), b), x))

def apart.at(ls: Homes(), +j: Nt.Home, +hs: Seens(), +i: Nt.Home, a: T(En.Homes.are_apart(ls, j, hs)), e: T(En.Homes.are_in(ls, i))) -> T(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), j))):
  match ls:
    case Nil{}:
      K.ff(T(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), j))), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), j)), En.Homes.are_apart(rest, j, hs)))}
      Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(rest, i), T(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), j))), e,
        x => (%Po.home.eq(h, i, x) : T(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, _, hs), j))); K.and.l(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), j)), En.Homes.are_apart(rest, j, hs), b)),
        x => apart.at(rest, j, hs, i, K.and.r(Bool.not(En.Seen.names(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, hs), j)), En.Homes.are_apart(rest, j, hs), b), x))

# what are_fine says of the home i
def Fine(+i: Nt.Home, +hs: Seens(), +was: Seens(), +ss: Homes(), +st: En.Engine) -> Bool:
  Bool.and(En.Seen.is_fine(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), i, hs, ss, st), En.Homes.are_held(En.Seen.homes(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, was)), hs, ss))

def fine.at(us: Homes(), +hs: Seens(), +was: Seens(), +ss: Homes(), +st: En.Engine, +i: Nt.Home, a: T(En.Homes.are_fine(us, hs, was, ss, st)), e: T(En.Homes.are_in(us, i))) -> T(Fine(i, hs, was, ss, st)):
  match us:
    case Nil{}:
      K.ff(T(Fine(i, hs, was, ss, st)), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(Fine(h, hs, was, ss, st), En.Homes.are_fine(rest, hs, was, ss, st)))}
      Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(rest, i), T(Fine(i, hs, was, ss, st)), e, x => (%Po.home.eq(h, i, x) : T(Fine(_, hs, was, ss, st)); K.and.l(Fine(h, hs, was, ss, st), En.Homes.are_fine(rest, hs, was, ss, st), b)),
        x => fine.at(rest, hs, was, ss, st, i, K.and.r(Fine(h, hs, was, ss, st), En.Homes.are_fine(rest, hs, was, ss, st), b), x))
