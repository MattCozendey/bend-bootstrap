# The engine: the users of a name use it
# ======================================
#
# tab_history.bend: a def is among the users of each name that it uses. Here the other way
# round (exact.ok), and that the names of an entry are the name of its def and those that its
# objects come from, as long as no object names another def (narrow.ok).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Shared/proofs/kit.bend as Kt
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ./picks.bend as Pk
import ./moves.bend as Mv
import ./entries.bend as En
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Table() -> Data:
  Nm.Trie<Names()>

def without.out(ks: Names(), +k: List<&2, Word(8n)>) -> St.Out(Eg.Names.without(ks, k), k):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => St.Out(Eg.Names.without.if(b, j, Eg.Names.without(rest, k)), k), e => without.out(rest, k), e => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, e) : Kt.No(Bool.or(_, Sd.Names.has(Eg.Names.without(rest, k), k))); without.out(rest, k)))

def without.inv.if(b: Bool, c: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, x) == c : Bool}, h: St.In(Eg.Names.without.if(b, j, Eg.Names.without(ks, k)), x), f: St.In(Eg.Names.without(ks, k), x) -> St.In(ks, x)) -> Kt.Yes(Bool.or(c, Sd.Names.has(ks, x))):
  match b c:
    case True{} _:
      Bo.or.r(c, Sd.Names.has(ks, x), f(h))
    case False{} True{}:
      {==}
    case False{} False{}:
      f((%e : Kt.Yes(Bool.or(_, Sd.Names.has(Eg.Names.without(ks, k), x))); h : St.In(Eg.Names.without(ks, k), x)))

def without.inv(ks: Names(), +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: St.In(Eg.Names.without(ks, k), x)) -> St.In(ks, x):
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      without.inv.if(Sd.Name.is_eq(j, k), Sd.Name.is_eq(j, x), j, rest, k, x, {==}, h, y => without.inv(rest, k, x, y))

# Users
# -----

# x is a user of i after a set at j: it is one of ks, when i is j, or it was one
def set.inv(b: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, i) == b : Bool}, f: Kt.Yes(b) -> St.In(ks, x) -> Kt.Yes(Us.Reg(us, i, x)), h: Kt.Yes(Us.Reg(Eg.Users.set(j, ks, us), i, x))) -> Kt.Yes(Us.Reg(us, i, x)):
  match b:
    case True{}:
      f({==}, (%Us.set.same(j, ks, us) : St.In(_, x); (%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : Kt.Yes(Us.Reg(Eg.Users.set(j, ks, us), _, x)); h)))
    case False{}:
      (%Us.set.other(j, ks, us, i, e) : St.In(_, x); h)

def reg.at(+j: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, -us: Table(), -x: List<&2, Word(8n)>, e: Kt.Yes(Sd.Name.is_eq(j, i)), h: Kt.Yes(Us.Reg(us, j, x))) -> Kt.Yes(Us.Reg(us, i, x)):
  %Np.name.eq(j, i, e) : Kt.Yes(Us.Reg(us, _, x))
  h

# another user than k was one before k came
def add.other(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: Kt.No(Sd.Name.is_eq(k, x)), h: Kt.Yes(Us.Reg(Eg.Users.add(js, k, us), i, x))) -> Kt.Yes(Us.Reg(us, i, x)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      set.inv(Sd.Name.is_eq(j, i), j, Con{k, Eg.Users.get(us, j)}, us, i, x, {==}, y => z => reg.at(j, i, us, x, y, Bo.or.not(Sd.Name.is_eq(k, x), Sd.Names.has(Eg.Users.get(us, j), x), z, n)),
        add.other(rest, k, Te.set.get(j, k, us), i, x, n, h))

# k is a user of each of the names js now, and of those that it was one of
def add.mine(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, h: Kt.Yes(Us.Reg(Eg.Users.add(js, k, us), i, k))) -> Kt.Yes(Bool.or(Sd.Names.has(js, i), Us.Reg(us, i, k))):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, i), b => Kt.Yes(Bool.or(Bool.or(b, Sd.Names.has(rest, i)), Us.Reg(us, i, k))), e => {==}, e => (%Us.set.other(j, Con{k, Eg.Users.get(us, j)}, us, i, e) : Kt.Yes(Bool.or(Sd.Names.has(rest, i), Sd.Names.has(_, k))); add.mine(rest, k, Te.set.get(j, k, us), i, h)))

# a user after a drop was one
def drop.inv(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: Kt.Yes(Us.Reg(Eg.Users.drop(js, k, us), i, x))) -> Kt.Yes(Us.Reg(us, i, x)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      set.inv(Sd.Name.is_eq(j, i), j, Eg.Names.without(Eg.Users.get(us, j), k), us, i, x, {==}, y => z => reg.at(j, i, us, x, y, without.inv(Eg.Users.get(us, j), k, x, z)),
        drop.inv(rest, k, Te.set.without(j, us, k), i, x, h))

# k is no user of the names js any more
def drop.mine(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, n: St.In(js, i)) -> Kt.No(Us.Reg(Eg.Users.drop(js, k, us), i, k)):
  match js:
    case Nil{}:
      Kt.ff(Kt.No(Us.Reg(us, i, k)), n)
    case Con{+j, +rest}:
      +t1 = Te.set.without(j, us, k)
      +t2 = Us.Reg(Eg.Users.drop(rest, k, t1), i, k)
      By.bool.of(Sd.Name.is_eq(j, i), b => @n2: Kt.Yes(Bool.or(b, Sd.Names.has(rest, i))) -> Kt.No(t2), +e => n2 => Bo.not.in(t2, Us.Reg(t1, i, k), x2 => drop.inv(rest, k, t1, i, k, x2), (%Np.name.eq(j, i, e) : Kt.No(Us.Reg(t1, _, k)); %Equal.sym(Names(), Eg.Users.get(t1, j), Eg.Names.without(Eg.Users.get(us, j), k), Us.set.same(j, Eg.Names.without(Eg.Users.get(us, j), k), us)) : Kt.No(Sd.Names.has(_, k)); without.out(Eg.Users.get(us, j), k))), e => n2 => drop.mine(rest, k, t1, i, n2))(n)

def others.sub(js: Names(), +s: Eg.Picked, +i: List<&2, Word(8n)>, h: St.In(Eg.Picked.others(js, s), i)) -> St.In(js, i):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      +t1 = Eg.Picked.others(rest, s)
      Kt.or_map(Sd.Name.is_eq(j, i), Sd.Names.has(t1, i), Sd.Names.has(rest, i), By.bool(Eg.Picked.has(s, j), b => @h2: St.In(Eg.Picked.others.if(b, j, t1), i) -> St.In(Con{j, t1}, i), h2 => St.in.there(j, t1, i, h2), h2 => h2)(h), x => others.sub(rest, s, i, x))

# FACT: another def is a user as before
def move.other(+old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: Kt.No(Sd.Name.is_eq(k, x)), h: Kt.Yes(Us.Reg(Eg.Users.move(old, new, k, us), i, x))) -> Kt.Yes(Us.Reg(us, i, x)):
  drop.inv(Te.others.names(old, new), k, us, i, x, add.other(Te.others.names(new, old), k, Eg.Users.drop(Te.others.names(old, new), k, us), i, x, n, h))

# FACT: k is a user of the new names alone
def move.mine(+old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +gn: St.Good(new), h: Kt.Yes(Us.Reg(Eg.Users.move(old, new, k, us), i, k)), r: Kt.Yes(Us.Reg(us, i, k)) -> St.In(Eg.Picked.names(old), i)) -> St.In(Eg.Picked.names(new), i):
  +t3 = Te.others.names(old, new)
  +t2 = Eg.Picked.names(new)
  +t1 = Eg.Users.drop(t3, k, us)
  -t4 = Us.Reg(t1, i, k)
  By.bool.of(Sd.Names.has(Te.others.names(new, old), i), b => @h2: Kt.Yes(Bool.or(b, t4)) -> St.In(t2, i), +e => By.bool.of(Eg.Picked.has(new, i), c => @h2: Kt.Yes(Bool.or(True{}, t4)) -> St.In(t2, i), f => h2 => others.sub(t2, old, i, e), f => h2 => others.sub(t2, old, i, e)), e => By.bool.of(Eg.Picked.has(new, i), c => @h2: Kt.Yes(Bool.or(False{}, t4)) -> St.In(t2, i), +f => h2 => (%St.picked.has(new, i, gn) : {_ == True{} : Bool}; f), f => h2 => (+g = {h2 : Kt.Yes(t4)}; Kt.ft(St.In(t2, i), (%g : {_ == False{} : Bool}; drop.mine(t3, k, us, i, St.others.in(Eg.Picked.names(old), new, i, f, r(drop.inv(t3, k, us, i, k, g)))))))))(add.mine(Te.others.names(new, old), k, t1, i, h))

# After a move
# ------------

def renew.out(js: Names(), +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +us: Table(), +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +o: St.Out(js, k), h: Kt.Yes(Us.Reg(Eg.Users.renew(js, ds, es, us), i, k))) -> Kt.Yes(Us.Reg(us, i, k)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      move.other(Eg.Picked.of(Te.names.get(j, es)), En.Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)), j, us, i, k, Kt.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o),
        renew.out(rest, ds, es, En.Moved(ds, es, j, us), i, k, Kt.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o), h))

# FACT: a def that is done again is a user of its new names alone
def renew.in(js: Names(), +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +us: Table(), +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, n: St.In(js, k), u: St.Once(js), h: Kt.Yes(Us.Reg(Eg.Users.renew(js, ds, es, us), i, k)), r: Kt.Yes(Us.Reg(us, i, k)) -> St.In(Te.names.get(k, es), i)) ->
  St.In(En.names.Renewed(ds, k, es), i):
  match js:
    case Nil{}:
      Kt.ff(St.In(En.names.Renewed(ds, k, es), i), n)
    case Con{+j, +rest}:
      +t3 = En.Moved(ds, es, j, us)
      +t2 = En.Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es))
      +t1 = Te.names.get(j, es)
      {\{True: +e2 => n2 => (+q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e2)); %Np.name.eq(j, k, e2) : St.In(Eg.Picked.names(En.Renewed(ds, _, Nm.Trie.get(Eg.Entry, _, es))), i); move.mine(Eg.Picked.of(t1), t2, j, us, i, En.renewed.good(Nm.Trie.get(Bk.Def, j, ds), t1), renew.out(rest, ds, es, t3, i, j, Kt.p2.fst(St.Out(rest, j), St.Once(rest), u), (%q : Kt.Yes(Us.Reg(Eg.Users.renew(rest, ds, es, t3), i, _)); h)), x2 => St.of.here(t1, i, (%q : St.In(Eg.Entry.names(Nm.Trie.get(Eg.Entry, _, es)), i); r((%Np.name.eq(j, k, e2) : Kt.Yes(Us.Reg(us, i, _)); x2)))))); \{False: e2 => n2 => renew.in(rest, ds, es, t3, i, k, n2, Kt.p2.snd(St.Out(rest, j), St.Once(rest), u), h, x2 => r(move.other(Eg.Picked.of(t1), t2, j, us, i, k, e2, x2))); \{}}} : @b2: Bool -> @+e2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @n2: Kt.Yes(Bool.or(b2, Sd.Names.has(rest, k))) -> St.In(En.names.Renewed(ds, k, es), i)}(Sd.Name.is_eq(j, k), {==}, n)

# FACT: a user of a name has it among its names
def exact.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +u: Kt.Yes(Us.Reg(Eg.Engine.users(Op.run(h, n)), i, k))) -> St.In(Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), i):
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      +t1 = Op.run(rest, n)
      -t2 = Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, t1), k))
      By.bool.of(Sd.Names.has(Ag.Again(m, t1), k), b => St.In(t2, i), +e2 => (%Equal.sym(Names(), t2, Hi.Renewed(m, t1, k), Hi.names.again(m, t1, k, e2)) : St.In(_, i); renew.in(Ag.Again(m, t1), Mv.Move.defs(m, t1), Eg.Engine.entries(t1), Eg.Engine.users(t1), i, k, e2, Ag.again.once(m, t1), u, x => exact.ok(rest, n, k, i, x))), +e2 => (%Equal.sym(Names(), t2, Eg.Entry.names(Ag.Entry.at(t1, k)), Hi.names.stay(m, t1, k, e2)) : St.In(_, i); exact.ok(rest, n, k, i, renew.out(Ag.Again(m, t1), Mv.Move.defs(m, t1), Eg.Engine.entries(t1), Eg.Engine.users(t1), i, k, e2, u))))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +t3 = Op.run(rest, n)
      +t5 = Eg.Entry.names(Ag.Entry.at(t3, j))
      Hi.made.case(+st => Kt.Yes(Us.Reg(Eg.Engine.users(st), i, k)) -> St.In(Eg.Entry.names(Ag.Entry.at(st, k)), i), s, j, t3, x => exact.ok(rest, n, k, i, x),
        +o => f => e => +x => (-t4 = Eg.Engine.keep(o, s, j, t3); By.bool.of(Sd.Name.is_eq(j, k), b2 => St.In(Eg.Entry.names(Ag.Entry.at(t4, k)), i), +e3 => (+q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e3)); %Np.name.eq(j, k, e3) : St.In(Eg.Entry.names(Ag.Entry.at(t4, _)), i); %Equal.sym(Names(), Eg.Entry.names(Ag.Entry.at(t4, j)), Eg.Picked.names(Hi.New(o, j, t3)), Hi.kept.names(o, s, j, t3)) : St.In(_, i); move.mine(Eg.Picked.of(t5), Hi.New(o, j, t3), j, Eg.Engine.users(t3), i, Hi.new.good(o, j, t3), (%Hi.kept.users(o, s, j, t3) : Kt.Yes(Us.Reg(_, i, j)); (%q : Kt.Yes(Us.Reg(Eg.Engine.users(t4), i, _)); x)), x2 => St.of.here(t5, i, (%q : St.In(Eg.Entry.names(Ag.Entry.at(t3, _)), i); exact.ok(rest, n, k, i, (%Np.name.eq(j, k, e3) : Kt.Yes(Us.Reg(Eg.Engine.users(t3), i, _)); x2)))))), +e3 => (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(t4, k), Ag.Entry.at(t3, k), Hi.kept.other(o, s, j, t3, k, e3)) : St.In(Eg.Entry.names(_), i); exact.ok(rest, n, k, i, move.other(Eg.Picked.of(t5), Hi.New(o, j, t3), j, Eg.Engine.users(t3), i, k, e3, (%Hi.kept.users(o, s, j, t3) : Kt.Yes(Us.Reg(_, i, k)); x)))))))(u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => Kt.Yes(Us.Reg(us, i, k)) -> St.In(Te.names.get(k, es), i), Op.run(rest, n), pl, la, x => exact.ok(rest, n, k, i, x))(u)

# Names of entries
# ----------------

def Has(o: Maybe<&2, Bui.Out>, +x: List<&2, Word(8n)>) -> Bool:
  match o:
    case Some{o0}:
      Sd.Names.has(Bui.Out.names(o0), x)
    case None{}:
      False{}

# whether an object of the entry e comes from the name x
def Comes(e: Maybe<&2, Eg.Entry>, +x: List<&2, Word(8n)>) -> Bool:
  match e:
    case Some{Eg.Entry{_, c, v, t}}:
      Bool.or(Has(c, x), Bool.or(Has(v, x), Has(t, x)))
    case None{}:
      False{}

def Old(e: Maybe<&2, Eg.Entry>) -> Eg.Entry:
  Maybe.default(&2, Eg.Entry, e, Eg.Entry.empty(Nil{}))

def used.with(e: Eg.Entry, s: Nt.Side, -o: Bui.Out, +ks: Names()) -> {Eg.Entry.used(Some{Eg.Entry.with(e, s, o, ks)}) == ks : Names()}:
  match e s:
    case Eg.Entry{_, _, _, _} Nt.Side.call{}:
      {==}
    case Eg.Entry{_, Some{_}, _, _} Nt.Side.value{}:
      {==}
    case Eg.Entry{_, None{}, _, _} Nt.Side.value{}:
      {==}
    case Eg.Entry{_, Some{_}, _, _} Nt.Side.tree{}:
      {==}
    case Eg.Entry{_, None{}, Some{_}, _} Nt.Side.tree{}:
      {==}
    case Eg.Entry{_, None{}, None{}, _} Nt.Side.tree{}:
      {==}

def has.none(o: Maybe<&2, Bui.Out>, +x: List<&2, Word(8n)>, e: {o == None{} : Maybe<&2, Bui.Out>}) -> Kt.No(Has(o, x)):
  %Equal.sym(Maybe<&2, Bui.Out>, o, None{}, e) : Kt.No(Has(_, x))
  {==}

def kept.wide(+o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.is_wide(Eg.Engine.keep(o, s, j, st)) == Bool.or(Hi.Wide(Hi.Fits(o, j, st)), Eg.Engine.is_wide(st)) : Bool}:
  -t1 = Hi.Wide(Hi.Fits(o, j, st))
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(Hi.New(o, j, st), t1, o, s, j, st), Hi.keep.is(o, s, j, st)) : {Eg.Engine.is_wide(_) == Bool.or(t1, Eg.Engine.is_wide(st)) : Bool}
  {\{Eg.Notes: _ => _ => _ => _ => {==}; \{}} : @nt2: Eg.Notes -> {Eg.Notes.wide(Eg.Notes.made(nt2, t1, Nt.Home.def{s, j})) == Bool.or(t1, Eg.Notes.wide(nt2)) : Bool}}(Eg.Engine.notes(st))

def none.used(e: Maybe<&2, Eg.Entry>, c: {Eg.Entry.out(e, Nt.Side.call{}) == None{} : Maybe<&2, Bui.Out>}, v: {Eg.Entry.out(e, Nt.Side.value{}) == None{} : Maybe<&2, Bui.Out>}, t: {Eg.Entry.out(e, Nt.Side.tree{}) == None{} : Maybe<&2, Bui.Out>}) -> {Eg.Entry.used(e) == Nil{} : Names()}:
  match e:
    case None{}:
      {==}
    case Some{Eg.Entry{_, None{}, None{}, None{}}}:
      {==}
    case Some{Eg.Entry{+ks, Some{+o}, _, _}}:
      Kt.none.some(Bui.Out, {ks == Nil{} : Names()}, o, Equal.sym(Maybe<&2, Bui.Out>, Some{o}, None{}, c))
    case Some{Eg.Entry{+ks, None{}, Some{+o}, _}}:
      Kt.none.some(Bui.Out, {ks == Nil{} : Names()}, o, Equal.sym(Maybe<&2, Bui.Out>, Some{o}, None{}, v))
    case Some{Eg.Entry{+ks, None{}, None{}, Some{+o}}}:
      Kt.none.some(Bui.Out, {ks == Nil{} : Names()}, o, Equal.sym(Maybe<&2, Bui.Out>, Some{o}, None{}, t))

def narrow.move(b: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +e: {Sd.Names.has(Ag.Again(m, st), k) == b : Bool}, +h: St.In(Eg.Entry.used(Ag.Entry.at(Mv.Move.run(m, st), k)), x), ih: St.In(Ag.used.at(st, k), x) -> Kt.Yes(Comes(Ag.Entry.at(st, k), x))) -> Kt.Yes(Comes(Ag.Entry.at(Mv.Move.run(m, st), k), x)):
  match b:
    case True{}:
      +ks = Eg.Picked.names(En.Renewed(Mv.Move.defs(m, st), k, Ag.get.drop(k, m, st)))
      Kt.ff(Kt.Yes(Comes(Ag.Entry.at(Mv.Move.run(m, st), k), x)), (%{\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @ks2: Names() -> {Eg.Entry.used(Eg.Entry.bare(ks2)) == Nil{} : Names()}}(ks) : St.In(_, x);
        %En.renew.in(Ag.Again(m, st), Mv.Move.defs(m, st), Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st)), k, e, Ag.again.once(m, st)) : St.In(Eg.Entry.used(_), x); h))
    case False{}:
      +t4 = Hi.entry.stays(m, st, k, e)
      +t3 = Ag.Dropped(m, st)
      +t2 = Ag.get.drop(k, m, st)
      +t1 = Eg.Engine.entries(st)
      %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, st), k), t2, t4) : Kt.Yes(Comes(_, x))
      By.bool.of(Sd.Names.has(t3, k), b2 => Kt.Yes(Comes(t2, x)), +e2 => Kt.ff(Kt.Yes(Comes(t2, x)), (%none.used(t2, En.drop.in(t3, t1, k, Nt.Side.call{}, e2), En.drop.in(t3, t1, k, Nt.Side.value{}, e2), En.drop.in(t3, t1, k, Nt.Side.tree{}, e2)) : St.In(_, x); (%t4 : St.In(Eg.Entry.used(_), x); h))), +e2 => (%Equal.sym(Maybe<&2, Eg.Entry>, t2, Nm.Trie.get(Eg.Entry, k, t1), En.drop.out(t3, t1, k, e2)) : Kt.Yes(Comes(_, x)); ih((%En.drop.out(t3, t1, k, e2) : St.In(Eg.Entry.used(_), x); (%t4 : St.In(Eg.Entry.used(_), x); h)))))

# FACT: when no object names another def that it does not come from, the names of an entry with
# an object are the name of its def, and those that its objects come from
def narrow.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +nx: Kt.No(Sd.Name.is_eq(k, x)), w: Kt.No(Eg.Engine.is_wide(Op.run(h, n))), u: St.In(Eg.Entry.used(Ag.Entry.at(Op.run(h, n), k)), x)) -> Kt.Yes(Comes(Ag.Entry.at(Op.run(h, n), k), x)):
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      +t1 = Op.run(rest, n)
      +v = {(%{{==} : {Eg.Engine.is_wide(Mv.Move.run(m, t1)) == Eg.Engine.is_wide(t1) : Bool}} : Kt.No(_); w) : Kt.No(Eg.Engine.is_wide(t1))}
      narrow.move(Sd.Names.has(Ag.Again(m, t1), k), m, t1, k, x, {==}, u, y => narrow.ok(rest, n, k, x, nx, v, y))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +t2 = Op.run(rest, n)
      -t7 = Eg.Engine.is_wide(t2)
      +t3 = Ag.Entry.at(t2, j)
      Hi.made.case(+st => Kt.No(Eg.Engine.is_wide(st)) -> St.In(Ag.used.at(st, k), x) -> Kt.Yes(Comes(Ag.Entry.at(st, k), x)), s, j, t2, a => c => narrow.ok(rest, n, k, x, nx, a, c),
        +o => f => z => +a => +c => (-t8 = Eg.Picked.names(Hi.From(o, j, t2)); (+t6 = Hi.Wide(Hi.Fits(o, j, t2)); (-t5 = Eg.Engine.keep(o, s, j, t2); (+t4 = Sd.Names.has(Bui.Out.names(o), x); By.bool.of(Sd.Name.is_eq(j, k), b => Kt.Yes(Comes(Ag.Entry.at(t5, k), x)), +e => (+v2 = {(%kept.wide(o, s, j, t2) : Kt.No(_); a) : Kt.No(Bool.or(t6, t7))}; +q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)); %Np.name.eq(j, k, e) : Kt.Yes(Comes(Ag.Entry.at(t5, _), x)); %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(t5, j), Some{Hi.Kept(o, s, j, t2)}, Hi.kept.here(o, s, j, t2)) : Kt.Yes(Comes(_, x)); {\{Eg.Entry: _ => +c3 => +v3 => +t => (-t9 = Bool.or(Has(v3, x), Has(t, x)); \{Nt.Side.call: z5 => h5 => {\{True: _ => h2 => z2 => {==}; \{False: \{True: h2 => z2 => Kt.ft(Kt.Yes(t9), z2); \{False: h2 => z2 => h2; \{}}}; \{}}} : @n2: Bool -> @a22: Bool -> @h2: Kt.Yes(Bool.or(n2, Bool.or(a22, t9))) -> @z2: Kt.No(a22) -> Kt.Yes(Bool.or(n2, t9))}(t4, Has(c3, x), h5, has.none(c3, x, z5)); \{Nt.Side.value: z5 => h5 => {\{True: \{True: _ => h3 => z3 => {==}; \{False: _ => h3 => z3 => {==}; \{}}}; \{False: \{True: _ => h3 => z3 => {==}; \{False: \{True: h3 => z3 => Kt.ft(Kt.Yes(Has(t, x)), z3); \{False: h3 => z3 => h3; \{}}}; \{}}}; \{}}} : @n3: Bool -> @a3: Bool -> @b2: Bool -> @h3: Kt.Yes(Bool.or(n3, Bool.or(a3, Bool.or(b2, Has(t, x))))) -> @z3: Kt.No(b2) -> Kt.Yes(Bool.or(a3, Bool.or(n3, Has(t, x))))}(t4, Has(c3, x), Has(v3, x), h5, has.none(v3, x, z5)); \{Nt.Side.tree: z5 => h5 => {\{True: \{True: _ => _ => h4 => z4 => {==}; \{False: \{True: _ => h4 => z4 => {==}; \{False: _ => h4 => z4 => {==}; \{}}}; \{}}}; \{False: \{True: _ => _ => h4 => z4 => {==}; \{False: \{True: _ => h4 => z4 => {==}; \{False: \{True: h4 => z4 => Kt.ft(Kt.Yes(False{}), z4); \{False: h4 => z4 => h4; \{}}}; \{}}}; \{}}}; \{}}} : @n4: Bool -> @a4: Bool -> @b3: Bool -> @c22: Bool -> @h4: Kt.Yes(Bool.or(n4, Bool.or(a4, Bool.or(b3, c22)))) -> @z4: Kt.No(c22) -> Kt.Yes(Bool.or(a4, Bool.or(b3, n4)))}(t4, Has(c3, x), Has(v3, x), Has(t, x), h5, has.none(t, x, z5)); \{}}}}); \{}} : @e3: Eg.Entry -> @s3: Nt.Side -> @z5: {Eg.Entry.out(Some{e3}, s3) == None{} : Maybe<&2, Bui.Out>} -> @h5: Kt.Yes(Bool.or(t4, Comes(Some{e3}, x))) -> Kt.Yes(Comes(Some{Eg.Entry.with(e3, s3, o, Eg.Picked.names(Hi.New(o, j, t2)))}, x))}(Old(t3), s, (%z : {Eg.Entry.out(Some{Old(t3)}, s) == _ : Maybe<&2, Bui.Out>}; {\{Some: \{Eg.Entry: _ => _ => _ => _ => _ => {==}; \{}}; \{None: \{Nt.Side.call: {==}; \{Nt.Side.value: {==}; \{Nt.Side.tree: {==}; \{}}}}; \{}}} : @e2: Maybe<&2, Eg.Entry> -> @s2: Nt.Side -> {Eg.Entry.out(Some{Old(e2)}, s2) == Eg.Entry.out(e2, s2) : Maybe<&2, Bui.Out>}}(t3, s)), (%Equal.sym(Bool, Comes(Some{Old(t3)}, x), Comes(t3, x), By.maybe(Eg.Entry, t3, +e4 => {Comes(Some{Old(e4)}, x) == Comes(e4, x) : Bool}, {==}, _ => {==})) : Kt.Yes(Bool.or(t4, _)); Kt.or_map(t4, Sd.Names.has(Eg.Picked.names(Eg.Picked.of(Eg.Entry.used(t3))), x), Comes(t3, x), St.adds.inv(Bui.Out.names(o), Eg.Picked.of(Eg.Entry.used(t3)), x, {\{Eg.Fit.all: w2 => h6 => h6; \{Eg.Fit.own: w2 => h6 => Bo.or.not(Sd.Name.is_eq(j, x), Sd.Names.has(t8, x), St.add.inv.if(Eg.Picked.has(Hi.From(o, j, t2), j), j, Hi.From(o, j, t2), x, h6), (%q : Kt.No(Sd.Name.is_eq(_, x)); nx)); \{Eg.Fit.no: w2 => h6 => Kt.ft(St.In(t8, x), w2); \{}}}} : @f2: Eg.Fit -> @w2: Kt.No(Hi.Wide(f2)) -> @h6: St.In(Eg.Picked.names(Hi.New.if(f2, o, j, t2)), x) -> St.In(t8, x)}(Hi.Fits(o, j, t2), Kt.or.l(t6, t7, v2), (%used.with(Old(t3), s, o, Eg.Picked.names(Hi.New(o, j, t2))) : St.In(_, x); %Hi.kept.here(o, s, j, t2) : St.In(Eg.Entry.used(_), x); %q : St.In(Eg.Entry.used(Ag.Entry.at(t5, _)), x); c))), y2 => (%q : Kt.Yes(Comes(Ag.Entry.at(t2, _), x)); narrow.ok(rest, n, k, x, nx, Kt.or.r(t6, t7, v2), (%Np.name.eq(j, k, e) : St.In(Eg.Entry.used(Ag.Entry.at(t2, _)), x); St.of.inv(Eg.Entry.used(t3), x, y2)))))))), +e => (+v2 = {(%kept.wide(o, s, j, t2) : Kt.No(_); a) : Kt.No(Bool.or(t6, t7))}; %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(t5, k), Ag.Entry.at(t2, k), Hi.kept.other(o, s, j, t2, k, e)) : Kt.Yes(Comes(_, x)); narrow.ok(rest, n, k, x, nx, Kt.or.r(t6, t7, v2), (%Hi.kept.other(o, s, j, t2, k, e) : St.In(Eg.Entry.used(_), x); c)))))))))(w, u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      +v = {(%{\{Eg.Engine: _ => _ => _ => _ => _ => _ => \{Eg.Notes: _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}} : @st2: Eg.Engine -> {Eg.Engine.is_wide(Eg.Engine.linked(Eg.Engine.with(st2, la), pl)) == Eg.Engine.is_wide(st2) : Bool}}(Op.run(rest, n)) : Kt.No(_); w) : Kt.No(Eg.Engine.is_wide(Op.run(rest, n)))}
      Hi.last.case(rt => ds => kn => +es => us => ws => St.In(Eg.Entry.used(Nm.Trie.get(Eg.Entry, k, es)), x) -> Kt.Yes(Comes(Nm.Trie.get(Eg.Entry, k, es), x)), Op.run(rest, n), pl, la, y => narrow.ok(rest, n, k, x, nx, v, y))(u)
