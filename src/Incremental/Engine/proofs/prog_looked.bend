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
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./prog_one.bend as Po
import ./prog_names.bend as Pn
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/order.bend as Ord
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Compiler/Drive/proofs/terms.bend as Te
import ../../../Compiler/Flat/proofs/terms.bend as Te2

def Name() -> Data:
  List<&2, Word(8n)>

def Homes() -> Data:
  List<&2, Nt.Home>

def Seens() -> Data:
  Lk.Homes<Bui.Seen>

def Seen() -> Data:
  Maybe<&2, Bui.Seen>



# a home that is not h, the other way round
def home.ne(+h: Nt.Home, +i: Nt.Home, e: K.No(En.Home.is_eq(h, i))) -> K.No(En.Home.is_eq(i, h)):
  %Equal.sym(Cmp, Lk.Home.cmp(i, h), Ord.flip(Lk.Home.cmp(h, i)), O.home.flip(h, i)) : K.No(Cmp.is_eq(_))
  By.cmp(Lk.Home.cmp(h, i), c => @h2: K.No(Cmp.is_eq(c)) -> K.No(Cmp.is_eq(Ord.flip(c))), h2 => {==}, h2 => h2, h2 => {==})(e)

# The new table
# -------------

# what renew takes of the home i
def Now(+i: Nt.Home, +ps: Seens(), +st: En.Engine) -> Seen():
  En.Seen.with(Lk.Homes.get(Bui.Seen, i, ps), En.Engine.object(i, st))

# FACT: the homes us are as in ps, each with its object in st, and the other ones as in was
def renew.get(us: Homes(), +ps: Seens(), +st: En.Engine, +was: Seens(), +i: Nt.Home, +d: K.Yes(E.Def.is(i))) ->
  {Lk.Homes.get(Bui.Seen, i, En.Homes.renew(us, ps, st, was)) == Bool.pick(Seen(), En.Homes.are_in(us, i), Now(i, ps, st), Lk.Homes.get(Bui.Seen, i, was)) : Seen()}:
  match us:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +t1 = En.Homes.renew(rest, ps, st, was)
      -t2 = Lk.Homes.get(Bui.Seen, i, Lk.Homes.set(Bui.Seen, u, Now(u, ps, st), t1))
      By.bool.of(En.Home.is_eq(u, i), b => {t2 == Bool.pick(Seen(), Bool.or(b, En.Homes.are_in(rest, i)), Now(i, ps, st), Lk.Homes.get(Bui.Seen, i, was)) : Seen()}, +e => (%Equal.sym(Nt.Home, u, i, Po.home.eq(u, i, e)) : {Lk.Homes.get(Bui.Seen, i, Lk.Homes.set(Bui.Seen, _, Now(_, ps, st), t1)) == Now(i, ps, st) : Seen()}; Me.get.set(Bui.Seen, i, Now(i, ps, st), t1, d)), e => (%renew.get(rest, ps, st, was, i, d) : {t2 == _ : Seen()}; Me.get.other(Bui.Seen, u, i, Now(u, ps, st), t1, home.ne(u, i, e))))

# Each home once
# --------------

def Marks() -> Data:
  Lk.Homes<Unit>

def marked(+i: Nt.Home, +t: Marks()) -> Bool:
  Bui.Homes.has(Unit, i, t)

def Mark(+h: Nt.Home, +t: Marks()) -> Marks():
  Lk.Homes.set(Unit, h, Some{Unit{}}, t)

def mark(+h: Nt.Home, +i: Nt.Home, +t: Marks(), +d: K.Yes(E.Def.is(i))) -> {marked(i, Mark(h, t)) == Bool.or(En.Home.is_eq(h, i), marked(i, t)) : Bool}:
  By.bool.of(En.Home.is_eq(h, i), b => {marked(i, Mark(h, t)) == Bool.or(b, marked(i, t)) : Bool}, +e => (%Equal.sym(Nt.Home, h, i, Po.home.eq(h, i, e)) : K.Yes(marked(i, Mark(_, t))); %Equal.sym(Maybe<&2, Unit>, Lk.Homes.get(Unit, i, Mark(i, t)), Some{Unit{}}, Me.get.set(Unit, i, Some{Unit{}}, t, d)) : K.Yes(Maybe.is_some(&2, Unit, _)); {==}), e => (%Equal.sym(Maybe<&2, Unit>, Lk.Homes.get(Unit, i, Mark(h, t)), Lk.Homes.get(Unit, i, t), Me.get.other(Unit, h, i, Some{Unit{}}, t, home.ne(h, i, e))) : {Maybe.is_some(&2, Unit, _) == marked(i, t) : Bool}; {==}))

# FACT: once has each def of hs, but for the marked ones
def once.in(hs: Homes(), +t: Marks(), +i: Nt.Home, +d: K.Yes(E.Def.is(i)), +e: K.Yes(En.Homes.are_in(hs, i))) -> K.Yes(Bool.or(marked(i, t), En.Homes.are_in(Lk.Homes.once(hs, t), i))):
  match hs:
    case Nil{}:
      K.ff(K.Yes(Bool.or(marked(i, t), False{})), e)
    case Con{+h, +rest}:
      By.bool.of(marked(h, t), b => K.Yes(Bool.or(marked(i, t), En.Homes.are_in(Lk.Homes.once.if(b, h, t, u2 => Lk.Homes.once(rest, u2)), i))), +eb => Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(rest, i), K.Yes(Bool.or(marked(i, t), En.Homes.are_in(Lk.Homes.once(rest, t), i))), e, x2 => Bo.or.l(marked(i, t), En.Homes.are_in(Lk.Homes.once(rest, t), i), (%Po.home.eq(h, i, x2) : K.Yes(marked(_, t)); eb)), x2 => once.in(rest, t, i, d, x2)), eb => (+more = En.Homes.are_in(Lk.Homes.once(rest, Mark(h, t)), i); +one = En.Home.is_eq(h, i); -t1 = Bool.or(one, more); -t2 = K.Yes(Bool.or(marked(i, t), t1)); Pn.or.case(one, En.Homes.are_in(rest, i), t2, e, x2 => Bo.or.r(marked(i, t), t1, Bo.or.l(one, more, x2)), x2 => Pn.or.case(marked(i, Mark(h, t)), more, t2, once.in(rest, Mark(h, t), i, d, x2), y => Pn.or.case(one, marked(i, t), t2, (%mark(h, i, t, d) : K.Yes(_); y), z => Bo.or.r(marked(i, t), t1, Bo.or.l(one, more, z)), z => Bo.or.l(marked(i, t), t1, z)), y => Bo.or.r(marked(i, t), t1, Bo.or.r(one, more, y))))))

def not.both(-b: Bool, x: K.Yes(b), y: K.No(b), -g: Data) -> g:
  K.ff(g, (%y : {_ == True{} : Bool}; x))

# FACT: and none of the marked ones
def once.new(hs: Homes(), +t: Marks(), +i: Nt.Home, +d: K.Yes(E.Def.is(i)), e: K.Yes(En.Homes.are_in(Lk.Homes.once(hs, t), i))) -> K.No(marked(i, t)):
  match hs:
    case Nil{}:
      K.ff(K.No(marked(i, t)), e)
    case Con{+h, +rest}:
      -t1 = K.No(marked(i, t))
      By.bool.of(marked(h, t), b => @e2: K.Yes(En.Homes.are_in(Lk.Homes.once.if(b, h, t, u => Lk.Homes.once(rest, u)), i)) -> t1, +eb => e2 => once.new(rest, t, i, d, e2), eb => e2 => Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(Lk.Homes.once(rest, Mark(h, t)), i), t1, e2, x2 => (%Po.home.eq(h, i, x2) : K.No(marked(_, t)); eb), x2 => By.bool(En.Home.is_eq(h, i), a => @h2: K.No(Bool.or(a, marked(i, t))) -> t1, h2 => K.ft(t1, h2), h2 => h2)((%mark(h, i, t, d) : K.No(_); once.new(rest, Mark(h, t), i, d, x2)))))(e)

# each def of the list is there once
def Once(us: Homes()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+h, +rest}:
      K.P2(K.No(Bool.and(E.Def.is(h), En.Homes.are_in(rest, h))), Once(rest))

# FACT: once has each def once
def once.is(hs: Homes(), +t: Marks()) -> Once(Lk.Homes.once(hs, t)):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      By.bool(marked(h, t), b => Once(Lk.Homes.once.if(b, h, t, u2 => Lk.Homes.once(rest, u2))), once.is(rest, t), (By.bool.of(En.Homes.are_in(Lk.Homes.once(rest, Mark(h, t)), h), b2 => K.No(Bool.and(E.Def.is(h), b2)), eb => By.bool.of(E.Def.is(h), d => K.No(Bool.and(d, True{})), +ed => not.both(marked(h, Mark(h, t)), (%Equal.sym(Bool, marked(h, Mark(h, t)), Bool.or(En.Home.is_eq(h, h), marked(h, t)), mark(h, h, t, ed)) : K.Yes(_); Bo.or.l(En.Home.is_eq(h, h), marked(h, t), Po.home.same(h))), once.new(rest, Mark(h, t), h, ed, eb), K.No(True{})), ed => {==}), eb => By.bool.of(E.Def.is(h), d => K.No(Bool.and(d, False{})), ed => {==}, ed => {==})), once.is(rest, Mark(h, t))))

def once.has(+hs: Homes(), +i: Nt.Home, +d: K.Yes(E.Def.is(i)), e: K.Yes(En.Homes.are_in(hs, i))) -> K.Yes(En.Homes.are_in(Lk.Homes.once(hs, Lk.Homes.none(Unit)), i)):
  (%{\{Nt.Home.def: \{Nt.Side.call: _ => {==}; \{Nt.Side.value: _ => {==}; \{Nt.Side.tree: _ => {==}; \{}}}}; \{Nt.Home.rt: {==}; \{}}} : @i2: Nt.Home -> K.No(marked(i2, Lk.Homes.none(Unit)))}(i) : K.Yes(Bool.or(_, En.Homes.are_in(Lk.Homes.once(hs, Lk.Homes.none(Unit)), i))); once.in(hs, Lk.Homes.none(Unit), i, d, e))

# The homes of some defs
# ----------------------

def Three(+k: Name(), r: Homes()) -> Homes():
  Con{Te2.def.call(k), Con{Te.def.value(k), Con{Te2.def.tree2(k), r}}}

# FACT: the homes of the defs ks, and those of r
def names.homes(ks: List<&2, Name()>, +r: Homes(), +s: Nt.Side, +j: Name(), e: K.Yes(Bool.or(Sd.Names.has(ks, j), En.Homes.are_in(r, Nt.Home.def{s, j})))) -> K.Yes(En.Homes.are_in(En.Names.homes(ks, r), Nt.Home.def{s, j})):
  match ks:
    case Nil{}:
      e
    case Con{+k, +rest}:
      +t3 = Te.def.value(k)
      +t2 = Te2.def.tree2(k)
      +t1 = Sd.Names.has(rest, j)
      +h = {Nt.Home.def{s, j} : Nt.Home}
      +old = En.Homes.are_in(r, h)
      +new = En.Homes.are_in(Three(k, r), h)
      names.homes(rest, Three(k, r), s, j, Pn.or.case(Bool.or(Sd.Name.is_eq(k, j), t1), old, K.Yes(Bool.or(t1, new)), e,
        x => Pn.or.case(Sd.Name.is_eq(k, j), t1, K.Yes(Bool.or(t1, new)), x,
          y => Bo.or.r(t1, new, (%Np.name.eq(k, j, y) : K.Yes(En.Homes.are_in(Three(k, r), Nt.Home.def{s, _})); {\{Nt.Side.call: (+h2 = {Te2.def.call(k) : Nt.Home}; Bo.or.l(En.Home.is_eq(h2, h2), En.Homes.are_in(Con{t3, Con{t2, r}}, h2), Po.home.same(h2))); \{Nt.Side.value: (+h2 = {t3 : Nt.Home}; Bo.or.r(En.Home.is_eq(Te2.def.call(k), h2), En.Homes.are_in(Con{h2, Con{t2, r}}, h2), Bo.or.l(En.Home.is_eq(h2, h2), En.Homes.are_in(Con{t2, r}, h2), Po.home.same(h2)))); \{Nt.Side.tree: (+h2 = {t2 : Nt.Home}; Bo.or.r(En.Home.is_eq(Te2.def.call(k), h2), En.Homes.are_in(Con{t3, Con{h2, r}}, h2), Bo.or.r(En.Home.is_eq(t3, h2), En.Homes.are_in(Con{h2, r}, h2), Bo.or.l(En.Home.is_eq(h2, h2), En.Homes.are_in(r, h2), Po.home.same(h2))))); \{}}}} : @s2: Nt.Side -> K.Yes(En.Homes.are_in(Three(k, r), Nt.Home.def{s2, k}))}(s))), y => Bo.or.l(t1, new, y)),
        x => Bo.or.r(t1, new, Bo.or.r(En.Home.is_eq(Te2.def.call(k), h), En.Homes.are_in(Con{t3, Con{t2, r}}, h), Bo.or.r(En.Home.is_eq(t3, h), En.Homes.are_in(Con{t2, r}, h), Bo.or.r(En.Home.is_eq(t2, h), En.Homes.are_in(r, h), x))))))

# What a test says of one home
# ----------------------------

def held.at(ls: Homes(), +hs: Seens(), +ss: Homes(), +i: Nt.Home, a: K.Yes(En.Homes.are_held(ls, hs, ss)), e: K.Yes(En.Homes.are_in(ls, i))) -> K.Yes(En.Seen.is_held(Lk.Homes.get(Bui.Seen, i, hs), i, hs, ss)):
  match ls:
    case Nil{}:
      K.ff(K.Yes(En.Seen.is_held(Lk.Homes.get(Bui.Seen, i, hs), i, hs, ss)), e)
    case Con{+h, +rest}:
      -t2 = En.Homes.are_held(rest, hs, ss)
      +t1 = En.Seen.is_held(Lk.Homes.get(Bui.Seen, h, hs), h, hs, ss)
      +b = {a : K.Yes(Bool.and(t1, t2))}
      Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(rest, i), K.Yes(En.Seen.is_held(Lk.Homes.get(Bui.Seen, i, hs), i, hs, ss)), e,
        x => (%Po.home.eq(h, i, x) : K.Yes(En.Seen.is_held(Lk.Homes.get(Bui.Seen, _, hs), _, hs, ss)); K.and.l(t1, t2, b)),
        x => held.at(rest, hs, ss, i, K.and.r(t1, t2, b), x))

# the home j is there, or has no def
def Fits(+j: Nt.Home, +hs: Seens(), +ds: Nm.Trie<Bk.Def>) -> Bool:
  Bool.or(Bui.Homes.has(Bui.Seen, j, hs), En.Home.is_free(j, ds))

def there.at(ls: Homes(), +hs: Seens(), +ds: Nm.Trie<Bk.Def>, +i: Nt.Home, a: K.Yes(En.Homes.are_there(ls, hs, ds)), e: K.Yes(En.Homes.are_in(ls, i))) -> K.Yes(Fits(i, hs, ds)):
  match ls:
    case Nil{}:
      K.ff(K.Yes(Fits(i, hs, ds)), e)
    case Con{+h, +rest}:
      -t1 = En.Homes.are_there(rest, hs, ds)
      +b = {a : K.Yes(Bool.and(Fits(h, hs, ds), t1))}
      Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(rest, i), K.Yes(Fits(i, hs, ds)), e, x => (%Po.home.eq(h, i, x) : K.Yes(Fits(_, hs, ds)); K.and.l(Fits(h, hs, ds), t1, b)),
        x => there.at(rest, hs, ds, i, K.and.r(Fits(h, hs, ds), t1, b), x))

def apart.at(ls: Homes(), +j: Nt.Home, +hs: Seens(), +i: Nt.Home, a: K.Yes(En.Homes.are_apart(ls, j, hs)), e: K.Yes(En.Homes.are_in(ls, i))) -> K.Yes(Bool.not(En.Seen.names(Lk.Homes.get(Bui.Seen, i, hs), j))):
  match ls:
    case Nil{}:
      K.ff(K.Yes(Bool.not(En.Seen.names(Lk.Homes.get(Bui.Seen, i, hs), j))), e)
    case Con{+h, +rest}:
      -t2 = En.Homes.are_apart(rest, j, hs)
      +t1 = En.Seen.names(Lk.Homes.get(Bui.Seen, h, hs), j)
      +b = {a : K.Yes(Bool.and(Bool.not(t1), t2))}
      Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(rest, i), K.Yes(Bool.not(En.Seen.names(Lk.Homes.get(Bui.Seen, i, hs), j))), e,
        x => (%Po.home.eq(h, i, x) : K.Yes(Bool.not(En.Seen.names(Lk.Homes.get(Bui.Seen, _, hs), j))); K.and.l(Bool.not(t1), t2, b)),
        x => apart.at(rest, j, hs, i, K.and.r(Bool.not(t1), t2, b), x))

# what are_fine says of the home i
def Fine(+i: Nt.Home, +hs: Seens(), +was: Seens(), +ss: Homes(), +st: En.Engine) -> Bool:
  Bool.and(En.Seen.is_fine(Lk.Homes.get(Bui.Seen, i, hs), i, hs, ss, st), En.Homes.are_held(En.Seen.homes(Lk.Homes.get(Bui.Seen, i, was)), hs, ss))

def fine.at(us: Homes(), +hs: Seens(), +was: Seens(), +ss: Homes(), +st: En.Engine, +i: Nt.Home, a: K.Yes(En.Homes.are_fine(us, hs, was, ss, st)), e: K.Yes(En.Homes.are_in(us, i))) -> K.Yes(Fine(i, hs, was, ss, st)):
  match us:
    case Nil{}:
      K.ff(K.Yes(Fine(i, hs, was, ss, st)), e)
    case Con{+h, +rest}:
      +t2 = Fine(h, hs, was, ss, st)
      -t1 = En.Homes.are_fine(rest, hs, was, ss, st)
      +b = {a : K.Yes(Bool.and(t2, t1))}
      Pn.or.case(En.Home.is_eq(h, i), En.Homes.are_in(rest, i), K.Yes(Fine(i, hs, was, ss, st)), e, x => (%Po.home.eq(h, i, x) : K.Yes(Fine(_, hs, was, ss, st)); K.and.l(t2, t1, b)),
        x => fine.at(rest, hs, was, ss, st, i, K.and.r(t2, t1, b), x))
