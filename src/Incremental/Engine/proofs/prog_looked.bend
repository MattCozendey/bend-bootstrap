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
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Shared/proofs/kit.bend as K
import ./prog_one.bend as Po
import ../../../Shared/proofs/bools.bend as Pn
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

def renew.if(-TR: Data, -TO: Data, -TL: Data, b: Bool, +u: Nt.Home, +i: Nt.Home, +ps: Seens(TO), +st: Co.Engine<TR, TO, TL>, +r: Seens(TO), +x: Bool, +old: Seen(TO), +e: {Nt.Home.is_eq(u, i) == b : Bool}, +d: T(Tu.Home.is_def(i)), ih: {Hm.Homes.get(Wk.Seen<TO>, i, r) == Bool.pick(Seen(TO), x, Now(TR, TO, TL, i, ps, st), old) : Seen(TO)}) ->
  {Hm.Homes.get(Wk.Seen<TO>, i, Hm.Homes.set(Wk.Seen<TO>, u, Now(TR, TO, TL, u, ps, st), r)) == Bool.pick(Seen(TO), Bool.or(b, x), Now(TR, TO, TL, i, ps, st), old) : Seen(TO)}:
  match b:
    case True{}:
      %Equal.sym(Nt.Home, u, i, Same.home.eq(u, i, e)) : {Hm.Homes.get(Wk.Seen<TO>, i, Hm.Homes.set(Wk.Seen<TO>, _, Now(TR, TO, TL, _, ps, st), r)) == Now(TR, TO, TL, i, ps, st) : Seen(TO)}
      Hp.get.set(Wk.Seen<TO>, i, Now(TR, TO, TL, i, ps, st), r, d)
    case False{}:
      Equal.trans(Seen(TO), Hm.Homes.get(Wk.Seen<TO>, i, Hm.Homes.set(Wk.Seen<TO>, u, Now(TR, TO, TL, u, ps, st), r)), Hm.Homes.get(Wk.Seen<TO>, i, r), Bool.pick(Seen(TO), x, Now(TR, TO, TL, i, ps, st), old), Hp.get.other(Wk.Seen<TO>, u, i, Now(TR, TO, TL, u, ps, st), r, home.ne(u, i, e)), ih)

# FACT: the homes us are as in ps, each with its object in st, and the other ones as in was
def renew.get(~TR: Data, ~TO: Data, ~TL: Data, us: Homes(), +ps: Seens(TO), +st: Co.Engine<TR, TO, TL>, +was: Seens(TO), +i: Nt.Home, +d: T(Tu.Home.is_def(i))) ->
  {Hm.Homes.get(Wk.Seen<TO>, i, Co.Homes.renew(~Co.Engine<TR, TO, TL>, ~TO, ~(h => s => Co.Engine.object(TR, TO, TL, h, s)), us, ps, st, was)) == Bool.pick(Seen(TO), Be.Homes.are_in.by(~Nt.Home.is_eq, us, i), Now(TR, TO, TL, i, ps, st), Hm.Homes.get(Wk.Seen<TO>, i, was)) : Seen(TO)}:
  match us:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      %Po.homes.or(u, rest, i) :
        {Hm.Homes.get(Wk.Seen<TO>, i, Co.Homes.renew(~Co.Engine<TR, TO, TL>, ~TO, ~(h => s => Co.Engine.object(TR, TO, TL, h, s)), Con{u, rest}, ps, st, was)) == Bool.pick(Seen(TO), _, Now(TR, TO, TL, i, ps, st), Hm.Homes.get(Wk.Seen<TO>, i, was)) : Seen(TO)}
      renew.if(TR, TO, TL, Nt.Home.is_eq(u, i), u, i, ps, st, Co.Homes.renew(~Co.Engine<TR, TO, TL>, ~TO, ~(h => s => Co.Engine.object(TR, TO, TL, h, s)), rest, ps, st, was), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), Hm.Homes.get(Wk.Seen<TO>, i, was), {==}, d, renew.get(~TR, ~TO, ~TL, rest, ps, st, was, i, d))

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

def once.in.if(b: Bool, +h: Nt.Home, +i: Nt.Home, +t: Marks(), +rest: Homes(), +d: T(Tu.Home.is_def(i)), +eb: {marked(h, t) == b : Bool}, e: T(Bool.or(Nt.Home.is_eq(h, i), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i))),
  ih: (@+u: Marks() -> T(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i)) -> T(Bool.or(marked(i, u), Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(rest, u), i))))) -> T(Bool.or(marked(i, t), Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once.if(b, h, t, u => Hm.Homes.once(rest, u)), i))):
  match b:
    case True{}:
      Pn.or.case(Nt.Home.is_eq(h, i), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), T(Bool.or(marked(i, t), Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(rest, t), i))), e, x => Pn.or.l(marked(i, t), Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(rest, t), i), (%Same.home.eq(h, i, x) : T(marked(_, t)); eb)), x => ih(t)(x))
    case False{}:
      +more = Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(rest, Mark(h, t)), i)
      +one = Nt.Home.is_eq(h, i)
      %Po.homes.or(h, Hm.Homes.once(rest, Mark(h, t)), i) : T(Bool.or(marked(i, t), _))
      Pn.or.case(one, Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), T(Bool.or(marked(i, t), Bool.or(one, more))), e, x => Pn.or.r(marked(i, t), Bool.or(one, more), Pn.or.l(one, more, x)), x => Pn.or.case(marked(i, Mark(h, t)), more, T(Bool.or(marked(i, t), Bool.or(one, more))), ih(Mark(h, t))(x), y => Pn.or.case(one, marked(i, t), T(Bool.or(marked(i, t), Bool.or(one, more))), (%mark(h, i, t, d) : T(_); y), z => Pn.or.r(marked(i, t), Bool.or(one, more), Pn.or.l(one, more, z)), z => Pn.or.l(marked(i, t), Bool.or(one, more), z)), y => Pn.or.r(marked(i, t), Bool.or(one, more), Pn.or.r(one, more, y))))

# FACT: once has each def of hs, but for the marked ones
def once.in(hs: Homes(), +t: Marks(), +i: Nt.Home, +d: T(Tu.Home.is_def(i)), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, hs, i))) -> T(Bool.or(marked(i, t), Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(hs, t), i))):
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

def once.new.if(b: Bool, +h: Nt.Home, +i: Nt.Home, +t: Marks(), +rest: Homes(), +d: T(Tu.Home.is_def(i)), +eb: {marked(h, t) == b : Bool}, e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once.if(b, h, t, u => Hm.Homes.once(rest, u)), i)),
  ih: (@+u: Marks() -> T(Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(rest, u), i)) -> F(marked(i, u)))) -> F(marked(i, t)):
  match b:
    case True{}:
      ih(t)(e)
    case False{}:
      Po.homes.case(h, Hm.Homes.once(rest, Mark(h, t)), i, F(marked(i, t)), e, x => (%Same.home.eq(h, i, x) : F(marked(_, t)); eb), x => not.or.r(Nt.Home.is_eq(h, i), marked(i, t), (%mark(h, i, t, d) : F(_); ih(Mark(h, t))(x))))

# FACT: and none of the marked ones
def once.new(hs: Homes(), +t: Marks(), +i: Nt.Home, +d: T(Tu.Home.is_def(i)), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(hs, t), i))) -> F(marked(i, t)):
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
      K.P2(F(Bool.and(Tu.Home.is_def(h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h))), Once(rest))

def once.head.if(b: Bool, d: Bool, +h: Nt.Home, +t: Marks(), +rest: Homes(), +ed: {Tu.Home.is_def(h) == d : Bool}, eb: {Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(rest, Mark(h, t)), h) == b : Bool}) -> F(Bool.and(d, b)):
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
      (once.head.if(Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(rest, Mark(h, t)), h), Tu.Home.is_def(h), h, t, rest, {==}, {==}), ih(Mark(h, t)))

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

def once.has(+hs: Homes(), +i: Nt.Home, +d: T(Tu.Home.is_def(i)), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, hs, i))) -> T(Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(hs, Hm.Homes.none(Unit)), i)):
  (%none.marked(i) : T(Bool.or(_, Be.Homes.are_in.by(~Nt.Home.is_eq, Hm.Homes.once(hs, Hm.Homes.none(Unit)), i))); once.in(hs, Hm.Homes.none(Unit), i, d, e))

# The homes of some defs
# ----------------------

def Three(+k: Name(), r: Homes()) -> Homes():
  Con{Nt.Home.def{Nt.Side.call{}, k}, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}}

# each home of the def k is one of the three
def three.in(s: Nt.Side, +k: Name(), +r: Homes()) -> T(Be.Homes.are_in.by(~Nt.Home.is_eq, Three(k, r), Nt.Home.def{s, k})):
  match s:
    case Nt.Side.call{}:
      +h = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      Po.homes.head(h, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}, h, Same.home.refl(h))
    case Nt.Side.value{}:
      +h = {Nt.Home.def{Nt.Side.value{}, k} : Nt.Home}
      Po.homes.tail(Nt.Home.def{Nt.Side.call{}, k}, Con{h, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}, h, Po.homes.head(h, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}, h, Same.home.refl(h)))
    case Nt.Side.tree{}:
      +h = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      Po.homes.tail(Nt.Home.def{Nt.Side.call{}, k}, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{h, r}}, h, Po.homes.tail(Nt.Home.def{Nt.Side.value{}, k}, Con{h, r}, h, Po.homes.head(h, r, h, Same.home.refl(h))))

def three.out(+k: Name(), +r: Homes(), +i: Nt.Home, e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, r, i))) -> T(Be.Homes.are_in.by(~Nt.Home.is_eq, Three(k, r), i)):
  Po.homes.tail(Nt.Home.def{Nt.Side.call{}, k}, Con{Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}}, i, Po.homes.tail(Nt.Home.def{Nt.Side.value{}, k}, Con{Nt.Home.def{Nt.Side.tree{}, k}, r}, i, Po.homes.tail(Nt.Home.def{Nt.Side.tree{}, k}, r, i, e)))

# FACT: the homes of the defs ks, and those of r
def names.homes(ks: List<&2, Name()>, +r: Homes(), +s: Nt.Side, +j: Name(), e: T(Bool.or(Co.Names.has(ks, j), Be.Homes.are_in.by(~Nt.Home.is_eq, r, Nt.Home.def{s, j})))) -> T(Be.Homes.are_in.by(~Nt.Home.is_eq, Be.Names.homes(ks, r), Nt.Home.def{s, j})):
  match ks:
    case Nil{}:
      e
    case Con{+k, +rest}:
      +h = {Nt.Home.def{s, j} : Nt.Home}
      +old = Be.Homes.are_in.by(~Nt.Home.is_eq, r, h)
      +new = Be.Homes.are_in.by(~Nt.Home.is_eq, Three(k, r), h)
      names.homes(rest, Three(k, r), s, j, Pn.or.case(Bool.or(Sd.Name.is_eq(k, j), Co.Names.has(rest, j)), old, T(Bool.or(Co.Names.has(rest, j), new)), e, x => Pn.or.case(Sd.Name.is_eq(k, j), Co.Names.has(rest, j), T(Bool.or(Co.Names.has(rest, j), new)), x, y => Pn.or.r(Co.Names.has(rest, j), new, (%Np.name.eq(k, j, y) : T(Be.Homes.are_in.by(~Nt.Home.is_eq, Three(k, r), Nt.Home.def{s, _})); three.in(s, k, r))), y => Pn.or.l(Co.Names.has(rest, j), new, y)), x => Pn.or.r(Co.Names.has(rest, j), new, three.out(k, r, h, x))))

# What a test says of one home
# ----------------------------

def held.at(~TO: Data, ~nam: TO -> Nt.Home -> Bool, ls: Homes(), +hs: Seens(TO), +ss: Homes(), +i: Nt.Home, a: T(Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, ls, hs, ss)), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, ls, i))) -> T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, hs), i, hs, ss)):
  match ls:
    case Nil{}:
      K.ff(T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, hs), i, hs, ss)), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, h, hs), h, hs, ss), Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, rest, hs, ss)))}
      Po.homes.case(h, rest, i, T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, hs), i, hs, ss)), e, x => (%Same.home.eq(h, i, x) : T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, _, hs), _, hs, ss)); K.and.l(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, h, hs), h, hs, ss), Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, rest, hs, ss), b)), x => held.at(~TO, ~nam, rest, hs, ss, i, K.and.r(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, h, hs), h, hs, ss), Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, rest, hs, ss), b), x))

# the home j is there, or has no def
def Fits(-TO: Data, +j: Nt.Home, +hs: Seens(TO), +ds: Nm.Trie<Bk.Def>) -> Bool:
  Bool.or(Wk.Homes.has(Wk.Seen<TO>, j, hs), Be.Home.is_free(j, ds))

def there.at(-TO: Data, ls: Homes(), +hs: Seens(TO), +ds: Nm.Trie<Bk.Def>, +i: Nt.Home, a: T(Co.Homes.are_there(TO, ls, hs, ds)), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, ls, i))) -> T(Fits(TO, i, hs, ds)):
  match ls:
    case Nil{}:
      K.ff(T(Fits(TO, i, hs, ds)), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(Fits(TO, h, hs, ds), Co.Homes.are_there(TO, rest, hs, ds)))}
      Po.homes.case(h, rest, i, T(Fits(TO, i, hs, ds)), e, x => (%Same.home.eq(h, i, x) : T(Fits(TO, _, hs, ds)); K.and.l(Fits(TO, h, hs, ds), Co.Homes.are_there(TO, rest, hs, ds), b)), x => there.at(TO, rest, hs, ds, i, K.and.r(Fits(TO, h, hs, ds), Co.Homes.are_there(TO, rest, hs, ds), b), x))

def apart.at(~TO: Data, ~nam: TO -> Nt.Home -> Bool, ls: Homes(), +j: Nt.Home, +hs: Seens(TO), +i: Nt.Home, a: T(Co.Homes.are_apart(~TO, ~nam, ls, j, hs)), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, ls, i))) -> T(Bool.not(Co.Seen.names(~TO, ~nam, Hm.Homes.get(Wk.Seen<TO>, i, hs), j))):
  match ls:
    case Nil{}:
      K.ff(T(Bool.not(Co.Seen.names(~TO, ~nam, Hm.Homes.get(Wk.Seen<TO>, i, hs), j))), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(Bool.not(Co.Seen.names(~TO, ~nam, Hm.Homes.get(Wk.Seen<TO>, h, hs), j)), Co.Homes.are_apart(~TO, ~nam, rest, j, hs)))}
      Po.homes.case(h, rest, i, T(Bool.not(Co.Seen.names(~TO, ~nam, Hm.Homes.get(Wk.Seen<TO>, i, hs), j))), e, x => (%Same.home.eq(h, i, x) : T(Bool.not(Co.Seen.names(~TO, ~nam, Hm.Homes.get(Wk.Seen<TO>, _, hs), j))); K.and.l(Bool.not(Co.Seen.names(~TO, ~nam, Hm.Homes.get(Wk.Seen<TO>, h, hs), j)), Co.Homes.are_apart(~TO, ~nam, rest, j, hs), b)), x => apart.at(~TO, ~nam, rest, j, hs, i, K.and.r(Bool.not(Co.Seen.names(~TO, ~nam, Hm.Homes.get(Wk.Seen<TO>, h, hs), j)), Co.Homes.are_apart(~TO, ~nam, rest, j, hs), b), x))

# what are_fine says of the home i
def Fine(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +i: Nt.Home, +hs: Seens(TO), +was: Seens(TO), +ss: Homes(), +st: Co.Engine<TR, TO, TL>) -> Bool:
  Bool.and(Co.Seen.is_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, hs), i, hs, ss, Co.Engine.defs(TR, TO, TL, st), Co.Engine.users(TR, TO, TL, st)), Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, Co.Seen.homes(~TO, ~hom, Hm.Homes.get(Wk.Seen<TO>, i, was)), hs, ss))

def fine.at(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, us: Homes(), +hs: Seens(TO), +was: Seens(TO), +ss: Homes(), +st: Co.Engine<TR, TO, TL>, +i: Nt.Home, a: T(Co.Homes.are_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, us, hs, was, ss, Co.Engine.defs(TR, TO, TL, st), Co.Engine.users(TR, TO, TL, st))), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, us, i))) -> T(Fine(~TR, ~TO, ~TL, ~hom, ~nam, i, hs, was, ss, st)):
  match us:
    case Nil{}:
      K.ff(T(Fine(~TR, ~TO, ~TL, ~hom, ~nam, i, hs, was, ss, st)), e)
    case Con{+h, +rest}:
      +b = {a : T(Bool.and(Fine(~TR, ~TO, ~TL, ~hom, ~nam, h, hs, was, ss, st), Co.Homes.are_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, rest, hs, was, ss, Co.Engine.defs(TR, TO, TL, st), Co.Engine.users(TR, TO, TL, st))))}
      Po.homes.case(h, rest, i, T(Fine(~TR, ~TO, ~TL, ~hom, ~nam, i, hs, was, ss, st)), e, x => (%Same.home.eq(h, i, x) : T(Fine(~TR, ~TO, ~TL, ~hom, ~nam, _, hs, was, ss, st)); K.and.l(Fine(~TR, ~TO, ~TL, ~hom, ~nam, h, hs, was, ss, st), Co.Homes.are_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, rest, hs, was, ss, Co.Engine.defs(TR, TO, TL, st), Co.Engine.users(TR, TO, TL, st)), b)), x => fine.at(~TR, ~TO, ~TL, ~hom, ~nam, rest, hs, was, ss, st, i, K.and.r(Fine(~TR, ~TO, ~TL, ~hom, ~nam, h, hs, was, ss, st), Co.Homes.are_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, rest, hs, was, ss, Co.Engine.defs(TR, TO, TL, st), Co.Engine.users(TR, TO, TL, st)), b), x))
