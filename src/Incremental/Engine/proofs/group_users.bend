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
import ../../../Compiler/Build/proofs/kit.bend as K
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

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Table() -> Data:
  Nm.Trie<Names()>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def without.out(ks: Names(), +k: List<&2, Word(8n)>) -> St.Out(Eg.Names.without(ks, k), k):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => St.Out(Eg.Names.without.if(b, j, Eg.Names.without(rest, k)), k), e => without.out(rest, k), e => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, e) : {Bool.or(_, Eg.Names.has(Eg.Names.without(rest, k), k)) == False{} : Bool}; without.out(rest, k)))

def without.inv.if(b: Bool, c: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, x) == c : Bool}, h: St.In(Eg.Names.without.if(b, j, Eg.Names.without(ks, k)), x), f: St.In(Eg.Names.without(ks, k), x) -> St.In(ks, x)) -> {Bool.or(c, Eg.Names.has(ks, x)) == True{} : Bool}:
  match b c:
    case True{} _:
      St.or.r(c, Eg.Names.has(ks, x), f(h))
    case False{} True{}:
      {==}
    case False{} False{}:
      f((%e : {Bool.or(_, Eg.Names.has(Eg.Names.without(ks, k), x)) == True{} : Bool}; h : St.In(Eg.Names.without(ks, k), x)))

def without.inv(ks: Names(), +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: St.In(Eg.Names.without(ks, k), x)) -> St.In(ks, x):
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      without.inv.if(Sd.Name.is_eq(j, k), Sd.Name.is_eq(j, x), j, rest, k, x, {==}, h, y => without.inv(rest, k, x, y))

# Users
# -----

# x is a user of i after a set at j: it is one of ks, when i is j, or it was one
def set.inv(b: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, i) == b : Bool}, f: Yes(b) -> St.In(ks, x) -> Yes(Us.Reg(us, i, x)), h: Yes(Us.Reg(Eg.Users.set(j, ks, us), i, x))) -> Yes(Us.Reg(us, i, x)):
  match b:
    case True{}:
      f({==}, (%Us.set.same(j, ks, us) : St.In(_, x); (%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : Yes(Us.Reg(Eg.Users.set(j, ks, us), _, x)); h)))
    case False{}:
      (%Us.set.other(j, ks, us, i, e) : St.In(_, x); h)

def reg.at(+j: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, -us: Table(), -x: List<&2, Word(8n)>, e: Yes(Sd.Name.is_eq(j, i)), h: Yes(Us.Reg(us, j, x))) -> Yes(Us.Reg(us, i, x)):
  %Np.name.eq(j, i, e) : Yes(Us.Reg(us, _, x))
  h

# another user than k was one before k came
def add.other(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(k, x) == False{} : Bool}, h: Yes(Us.Reg(Eg.Users.add(js, k, us), i, x))) -> Yes(Us.Reg(us, i, x)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      set.inv(Sd.Name.is_eq(j, i), j, Con{k, Eg.Users.get(us, j)}, us, i, x, {==}, y => z => reg.at(j, i, us, x, y, St.or.rest(Sd.Name.is_eq(k, x), Eg.Names.has(Eg.Users.get(us, j), x), z, n)),
        add.other(rest, k, Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), i, x, n, h))

# k is a user of each of the names js now, and of those that it was one of
def add.mine(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, h: Yes(Us.Reg(Eg.Users.add(js, k, us), i, k))) -> Yes(Bool.or(Eg.Names.has(js, i), Us.Reg(us, i, k))):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, i), b => Yes(Bool.or(Bool.or(b, Eg.Names.has(rest, i)), Us.Reg(us, i, k))), e => {==}, e => (%Us.set.other(j, Con{k, Eg.Users.get(us, j)}, us, i, e) : Yes(Bool.or(Eg.Names.has(rest, i), Eg.Names.has(_, k))); add.mine(rest, k, Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), i, h)))

# a user after a drop was one
def drop.inv(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: Yes(Us.Reg(Eg.Users.drop(js, k, us), i, x))) -> Yes(Us.Reg(us, i, x)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      set.inv(Sd.Name.is_eq(j, i), j, Eg.Names.without(Eg.Users.get(us, j), k), us, i, x, {==}, y => z => reg.at(j, i, us, x, y, without.inv(Eg.Users.get(us, j), k, x, z)),
        drop.inv(rest, k, Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i, x, h))

# k is no user of the names js any more
def drop.mine(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, n: St.In(js, i)) -> {Us.Reg(Eg.Users.drop(js, k, us), i, k) == False{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Us.Reg(us, i, k) == False{} : Bool}, n)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, i), b => @n2: Yes(Bool.or(b, Eg.Names.has(rest, i))) -> {Us.Reg(Eg.Users.drop(rest, k, Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us)), i, k) == False{} : Bool}, +e => n2 => Ag.not.in(Us.Reg(Eg.Users.drop(rest, k, Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us)), i, k), Us.Reg(Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i, k), x2 => drop.inv(rest, k, Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i, k, x2), (%Np.name.eq(j, i, e) : {Us.Reg(Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), _, k) == False{} : Bool}; %Equal.sym(Names(), Eg.Users.get(Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), j), Eg.Names.without(Eg.Users.get(us, j), k), Us.set.same(j, Eg.Names.without(Eg.Users.get(us, j), k), us)) : {Eg.Names.has(_, k) == False{} : Bool}; without.out(Eg.Users.get(us, j), k))), +e => n2 => drop.mine(rest, k, Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i, n2))(n)

def or.map(a: Bool, -b: Bool, +c: Bool, h: Yes(Bool.or(a, b)), f: Yes(b) -> Yes(c)) -> Yes(Bool.or(a, c)):
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def others.sub(js: Names(), +s: Eg.Picked, +i: List<&2, Word(8n)>, h: St.In(Eg.Picked.others(js, s), i)) -> St.In(js, i):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      or.map(Sd.Name.is_eq(j, i), Eg.Names.has(Eg.Picked.others(rest, s), i), Eg.Names.has(rest, i), By.bool(Eg.Picked.has(s, j), b => @h2: St.In(Eg.Picked.others.if(b, j, Eg.Picked.others(rest, s)), i) -> St.In(Con{j, Eg.Picked.others(rest, s)}, i), h2 => St.in.there(j, Eg.Picked.others(rest, s), i, h2), h2 => h2)(h), x => others.sub(rest, s, i, x))

# FACT: another def is a user as before
def move.other(+old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(k, x) == False{} : Bool}, h: Yes(Us.Reg(Eg.Users.move(old, new, k, us), i, x))) -> Yes(Us.Reg(us, i, x)):
  drop.inv(Eg.Picked.others(Eg.Picked.names(old), new), k, us, i, x, add.other(Eg.Picked.others(Eg.Picked.names(new), old), k, Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, x, n, h))

# FACT: k is a user of the new names alone
def move.mine(+old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +gn: St.Good(new), h: Yes(Us.Reg(Eg.Users.move(old, new, k, us), i, k)), r: Yes(Us.Reg(us, i, k)) -> St.In(Eg.Picked.names(old), i)) -> St.In(Eg.Picked.names(new), i):
  By.bool.of(Eg.Names.has(Eg.Picked.others(Eg.Picked.names(new), old), i), b => @h2: Yes(Bool.or(b, Us.Reg(Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, k))) -> St.In(Eg.Picked.names(new), i), +e => By.bool.of(Eg.Picked.has(new, i), c => @h2: Yes(Bool.or(True{}, Us.Reg(Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, k))) -> St.In(Eg.Picked.names(new), i), +f => h2 => others.sub(Eg.Picked.names(new), old, i, e), +f => h2 => others.sub(Eg.Picked.names(new), old, i, e)), +e => By.bool.of(Eg.Picked.has(new, i), c => @h2: Yes(Bool.or(False{}, Us.Reg(Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, k))) -> St.In(Eg.Picked.names(new), i), +f => h2 => Equal.trans(Bool, Eg.Names.has(Eg.Picked.names(new), i), Eg.Picked.has(new, i), True{}, Equal.sym(Bool, Eg.Picked.has(new, i), Eg.Names.has(Eg.Picked.names(new), i), St.picked.has(new, i, gn)), f), +f => h2 => (+g = {h2 : Yes(Us.Reg(Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, k))}; K.ft(St.In(Eg.Picked.names(new), i), Equal.trans(Bool, True{}, Us.Reg(Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, k), False{}, Equal.sym(Bool, Us.Reg(Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, k), True{}, g), drop.mine(Eg.Picked.others(Eg.Picked.names(old), new), k, us, i, St.others.in(Eg.Picked.names(old), new, i, f, r(drop.inv(Eg.Picked.others(Eg.Picked.names(old), new), k, us, i, k, g)))))))))(add.mine(Eg.Picked.others(Eg.Picked.names(new), old), k, Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, h))

# After a move
# ------------

def renew.out(js: Names(), +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +us: Table(), +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +o: St.Out(js, k), h: Yes(Us.Reg(Eg.Users.renew(js, ds, es, us), i, k))) -> Yes(Us.Reg(us, i, k)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      move.other(Eg.Picked.of(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es))), En.Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)), j, us, i, k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o),
        renew.out(rest, ds, es, En.Moved(ds, es, j, us), i, k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o), h))

# FACT: a def that is done again is a user of its new names alone
def renew.in(js: Names(), +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +us: Table(), +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, n: St.In(js, k), u: St.Once(js), h: Yes(Us.Reg(Eg.Users.renew(js, ds, es, us), i, k)), r: Yes(Us.Reg(us, i, k)) -> St.In(Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es)), i)) ->
  St.In(Eg.Picked.names(En.Renewed(ds, k, Nm.Trie.get(Eg.Entry, k, es))), i):
  match js:
    case Nil{}:
      K.ff(St.In(Eg.Picked.names(En.Renewed(ds, k, Nm.Trie.get(Eg.Entry, k, es))), i), n)
    case Con{+j, +rest}:
      {\{True: +e2 => n2 => (+q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e2)); %Np.name.eq(j, k, e2) : St.In(Eg.Picked.names(En.Renewed(ds, _, Nm.Trie.get(Eg.Entry, _, es))), i); move.mine(Eg.Picked.of(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es))), En.Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)), j, us, i, En.renewed.good(Nm.Trie.get(Bk.Def, j, ds), Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es))), renew.out(rest, ds, es, En.Moved(ds, es, j, us), i, j, K.p2.fst(St.Out(rest, j), St.Once(rest), u), (%q : Yes(Us.Reg(Eg.Users.renew(rest, ds, es, En.Moved(ds, es, j, us)), i, _)); h)), x2 => St.of.here(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es)), i, (%q : St.In(Eg.Entry.names(Nm.Trie.get(Eg.Entry, _, es)), i); r((%Np.name.eq(j, k, e2) : Yes(Us.Reg(us, i, _)); x2)))))); \{False: +e2 => n2 => renew.in(rest, ds, es, En.Moved(ds, es, j, us), i, k, n2, K.p2.snd(St.Out(rest, j), St.Once(rest), u), h, x2 => r(move.other(Eg.Picked.of(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es))), En.Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)), j, us, i, k, e2, x2))); \{}}} : @b2: Bool -> @+e2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @n2: Yes(Bool.or(b2, Eg.Names.has(rest, k))) -> St.In(Eg.Picked.names(En.Renewed(ds, k, Nm.Trie.get(Eg.Entry, k, es))), i)}(Sd.Name.is_eq(j, k), {==}, n)

# FACT: a user of a name has it among its names
def exact.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +u: Yes(Us.Reg(Eg.Engine.users(Op.run(h, n)), i, k))) -> St.In(Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), i):
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      By.bool.of(Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), b => St.In(Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, Op.run(rest, n)), k)), i), +e2 => (%Equal.sym(Names(), Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, Op.run(rest, n)), k)), Hi.Renewed(m, Op.run(rest, n), k), Hi.names.again(m, Op.run(rest, n), k, e2)) : St.In(_, i); renew.in(Ag.Again(m, Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)), Eg.Engine.users(Op.run(rest, n)), i, k, e2, Ag.again.once(m, Op.run(rest, n)), u, x => exact.ok(rest, n, k, i, x))), +e2 => (%Equal.sym(Names(), Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, Op.run(rest, n)), k)), Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k)), Hi.names.stay(m, Op.run(rest, n), k, e2)) : St.In(_, i); exact.ok(rest, n, k, i, renew.out(Ag.Again(m, Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)), Eg.Engine.users(Op.run(rest, n)), i, k, e2, u))))
    case Con{Op.Op.made{+s, +j}, +rest}:
      Hi.made.case(+st => Yes(Us.Reg(Eg.Engine.users(st), i, k)) -> St.In(Eg.Entry.names(Ag.Entry.at(st, k)), i), s, j, Op.run(rest, n), x => exact.ok(rest, n, k, i, x),
        +o => f => e => +x => By.bool.of(Sd.Name.is_eq(j, k), b2 => St.In(Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), k)), i), +e3 => (+q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e3)); %Np.name.eq(j, k, e3) : St.In(Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), _)), i); %Equal.sym(Names(), Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), j)), Eg.Picked.names(Hi.New(o, j, Op.run(rest, n))), Hi.kept.names(o, s, j, Op.run(rest, n))) : St.In(_, i); move.mine(Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), j))), Hi.New(o, j, Op.run(rest, n)), j, Eg.Engine.users(Op.run(rest, n)), i, Hi.new.good(o, j, Op.run(rest, n)), (%Hi.kept.users(o, s, j, Op.run(rest, n)) : Yes(Us.Reg(_, i, j)); (%q : Yes(Us.Reg(Eg.Engine.users(Eg.Engine.keep(o, s, j, Op.run(rest, n))), i, _)); x)), x2 => St.of.here(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), j)), i, (%q : St.In(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), _)), i); exact.ok(rest, n, k, i, (%Np.name.eq(j, k, e3) : Yes(Us.Reg(Eg.Engine.users(Op.run(rest, n)), i, _)); x2)))))), +e3 => (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), k), Ag.Entry.at(Op.run(rest, n), k), Hi.kept.other(o, s, j, Op.run(rest, n), k, e3)) : St.In(Eg.Entry.names(_), i); exact.ok(rest, n, k, i, move.other(Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), j))), Hi.New(o, j, Op.run(rest, n)), j, Eg.Engine.users(Op.run(rest, n)), i, k, e3, (%Hi.kept.users(o, s, j, Op.run(rest, n)) : Yes(Us.Reg(_, i, k)); x))))))(u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => Yes(Us.Reg(us, i, k)) -> St.In(Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es)), i), Op.run(rest, n), pl, la, x => exact.ok(rest, n, k, i, x))(u)

# Names of entries
# ----------------

def Has(o: Maybe<&2, Bui.Out>, +x: List<&2, Word(8n)>) -> Bool:
  match o:
    case Some{o0}:
      Eg.Names.has(Bui.Out.names(o0), x)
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

def has.none(o: Maybe<&2, Bui.Out>, +x: List<&2, Word(8n)>, e: {o == None{} : Maybe<&2, Bui.Out>}) -> {Has(o, x) == False{} : Bool}:
  %Equal.sym(Maybe<&2, Bui.Out>, o, None{}, e) : {Has(_, x) == False{} : Bool}
  {==}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def kept.wide(+o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.is_wide(Eg.Engine.keep(o, s, j, st)) == Bool.or(Hi.Wide(Hi.Fits(o, j, st)), Eg.Engine.is_wide(st)) : Bool}:
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(Hi.New(o, j, st), Hi.Wide(Hi.Fits(o, j, st)), o, s, j, st), Hi.keep.is(o, s, j, st)) : {Eg.Engine.is_wide(_) == Bool.or(Hi.Wide(Hi.Fits(o, j, st)), Eg.Engine.is_wide(st)) : Bool}
  {\{Eg.Notes: _ => _ => _ => _ => {==}; \{}} : @nt2: Eg.Notes -> {Eg.Notes.wide(Eg.Notes.made(nt2, Hi.Wide(Hi.Fits(o, j, st)), Nt.Home.def{s, j})) == Bool.or(Hi.Wide(Hi.Fits(o, j, st)), Eg.Notes.wide(nt2)) : Bool}}(Eg.Engine.notes(st))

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

def narrow.move(b: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +e: {Eg.Names.has(Ag.Again(m, st), k) == b : Bool}, +h: St.In(Eg.Entry.used(Ag.Entry.at(Mv.Move.run(m, st), k)), x), ih: St.In(Eg.Entry.used(Ag.Entry.at(st, k)), x) -> Yes(Comes(Ag.Entry.at(st, k), x))) -> Yes(Comes(Ag.Entry.at(Mv.Move.run(m, st), k), x)):
  match b:
    case True{}:
      +ks = Eg.Picked.names(En.Renewed(Mv.Move.defs(m, st), k, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st)))))
      K.ff(Yes(Comes(Ag.Entry.at(Mv.Move.run(m, st), k), x)), (%{\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @ks2: Names() -> {Eg.Entry.used(Eg.Entry.bare(ks2)) == Nil{} : Names()}}(ks) : St.In(_, x);
        %En.renew.in(Ag.Again(m, st), Mv.Move.defs(m, st), Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st)), k, e, Ag.again.once(m, st)) : St.In(Eg.Entry.used(_), x); h))
    case False{}:
      %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, st), k), Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))), Hi.entry.stays(m, st, k, e)) : Yes(Comes(_, x))
      By.bool.of(Eg.Names.has(Ag.Dropped(m, st), k), b2 => Yes(Comes(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))), x)), +e2 => K.ff(Yes(Comes(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))), x)), (%none.used(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))), En.drop.in(Ag.Dropped(m, st), Eg.Engine.entries(st), k, Nt.Side.call{}, e2), En.drop.in(Ag.Dropped(m, st), Eg.Engine.entries(st), k, Nt.Side.value{}, e2), En.drop.in(Ag.Dropped(m, st), Eg.Engine.entries(st), k, Nt.Side.tree{}, e2)) : St.In(_, x); (%Hi.entry.stays(m, st, k, e) : St.In(Eg.Entry.used(_), x); h))), +e2 => (%Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))), Nm.Trie.get(Eg.Entry, k, Eg.Engine.entries(st)), En.drop.out(Ag.Dropped(m, st), Eg.Engine.entries(st), k, e2)) : Yes(Comes(_, x)); ih((%En.drop.out(Ag.Dropped(m, st), Eg.Engine.entries(st), k, e2) : St.In(Eg.Entry.used(_), x); (%Hi.entry.stays(m, st, k, e) : St.In(Eg.Entry.used(_), x); h)))))

# FACT: when no object names another def that it does not come from, the names of an entry with
# an object are the name of its def, and those that its objects come from
def narrow.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +nx: {Sd.Name.is_eq(k, x) == False{} : Bool}, w: No(Eg.Engine.is_wide(Op.run(h, n))), u: St.In(Eg.Entry.used(Ag.Entry.at(Op.run(h, n), k)), x)) -> Yes(Comes(Ag.Entry.at(Op.run(h, n), k), x)):
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      +v = {(%{{==} : {Eg.Engine.is_wide(Mv.Move.run(m, Op.run(rest, n))) == Eg.Engine.is_wide(Op.run(rest, n)) : Bool}} : No(_); w) : No(Eg.Engine.is_wide(Op.run(rest, n)))}
      narrow.move(Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), m, Op.run(rest, n), k, x, {==}, u, y => narrow.ok(rest, n, k, x, nx, v, y))
    case Con{Op.Op.made{+s, +j}, +rest}:
      Hi.made.case(+st => No(Eg.Engine.is_wide(st)) -> St.In(Eg.Entry.used(Ag.Entry.at(st, k)), x) -> Yes(Comes(Ag.Entry.at(st, k), x)), s, j, Op.run(rest, n), a => c => narrow.ok(rest, n, k, x, nx, a, c),
        +o => f => z => +a => +c => By.bool.of(Sd.Name.is_eq(j, k), b => Yes(Comes(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), k), x)), +e => (+v2 = {(%kept.wide(o, s, j, Op.run(rest, n)) : No(_); a) : No(Bool.or(Hi.Wide(Hi.Fits(o, j, Op.run(rest, n))), Eg.Engine.is_wide(Op.run(rest, n))))}; +q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)); %Np.name.eq(j, k, e) : Yes(Comes(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), _), x)); %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), j), Some{Hi.Kept(o, s, j, Op.run(rest, n))}, Hi.kept.here(o, s, j, Op.run(rest, n))) : Yes(Comes(_, x)); {\{Eg.Entry: _ => +c3 => +v3 => +t => \{Nt.Side.call: z5 => h5 => {\{True: _ => h2 => z2 => {==}; \{False: \{True: h2 => z2 => K.ft(Yes(Bool.or(Has(v3, x), Has(t, x))), z2); \{False: h2 => z2 => h2; \{}}}; \{}}} : @n2: Bool -> @a22: Bool -> @h2: Yes(Bool.or(n2, Bool.or(a22, Bool.or(Has(v3, x), Has(t, x))))) -> @z2: {a22 == False{} : Bool} -> Yes(Bool.or(n2, Bool.or(Has(v3, x), Has(t, x))))}(Eg.Names.has(Bui.Out.names(o), x), Has(c3, x), h5, has.none(c3, x, z5)); \{Nt.Side.value: z5 => h5 => {\{True: \{True: _ => h3 => z3 => {==}; \{False: _ => h3 => z3 => {==}; \{}}}; \{False: \{True: _ => h3 => z3 => {==}; \{False: \{True: h3 => z3 => K.ft(Yes(Has(t, x)), z3); \{False: h3 => z3 => h3; \{}}}; \{}}}; \{}}} : @n3: Bool -> @a3: Bool -> @b2: Bool -> @h3: Yes(Bool.or(n3, Bool.or(a3, Bool.or(b2, Has(t, x))))) -> @z3: {b2 == False{} : Bool} -> Yes(Bool.or(a3, Bool.or(n3, Has(t, x))))}(Eg.Names.has(Bui.Out.names(o), x), Has(c3, x), Has(v3, x), h5, has.none(v3, x, z5)); \{Nt.Side.tree: z5 => h5 => {\{True: \{True: _ => _ => h4 => z4 => {==}; \{False: \{True: _ => h4 => z4 => {==}; \{False: _ => h4 => z4 => {==}; \{}}}; \{}}}; \{False: \{True: _ => _ => h4 => z4 => {==}; \{False: \{True: _ => h4 => z4 => {==}; \{False: \{True: h4 => z4 => K.ft({False{} == True{} : Bool}, z4); \{False: h4 => z4 => h4; \{}}}; \{}}}; \{}}}; \{}}} : @n4: Bool -> @a4: Bool -> @b3: Bool -> @c22: Bool -> @h4: Yes(Bool.or(n4, Bool.or(a4, Bool.or(b3, c22)))) -> @z4: {c22 == False{} : Bool} -> Yes(Bool.or(a4, Bool.or(b3, n4)))}(Eg.Names.has(Bui.Out.names(o), x), Has(c3, x), Has(v3, x), Has(t, x), h5, has.none(t, x, z5)); \{}}}}; \{}} : @e3: Eg.Entry -> @s3: Nt.Side -> @z5: {Eg.Entry.out(Some{e3}, s3) == None{} : Maybe<&2, Bui.Out>} -> @h5: Yes(Bool.or(Eg.Names.has(Bui.Out.names(o), x), Comes(Some{e3}, x))) -> Yes(Comes(Some{Eg.Entry.with(e3, s3, o, Eg.Picked.names(Hi.New(o, j, Op.run(rest, n))))}, x))}(Old(Ag.Entry.at(Op.run(rest, n), j)), s, Equal.trans(Maybe<&2, Bui.Out>, Eg.Entry.out(Some{Old(Ag.Entry.at(Op.run(rest, n), j))}, s), Eg.Entry.out(Ag.Entry.at(Op.run(rest, n), j), s), None{}, {\{Some: \{Eg.Entry: _ => _ => _ => _ => _ => {==}; \{}}; \{None: \{Nt.Side.call: {==}; \{Nt.Side.value: {==}; \{Nt.Side.tree: {==}; \{}}}}; \{}}} : @e2: Maybe<&2, Eg.Entry> -> @s2: Nt.Side -> {Eg.Entry.out(Some{Old(e2)}, s2) == Eg.Entry.out(e2, s2) : Maybe<&2, Bui.Out>}}(Ag.Entry.at(Op.run(rest, n), j), s), z), (%Equal.sym(Bool, Comes(Some{Old(Ag.Entry.at(Op.run(rest, n), j))}, x), Comes(Ag.Entry.at(Op.run(rest, n), j), x), By.maybe(Eg.Entry, Ag.Entry.at(Op.run(rest, n), j), +e4 => {Comes(Some{Old(e4)}, x) == Comes(e4, x) : Bool}, {==}, _ => {==})) : Yes(Bool.or(Eg.Names.has(Bui.Out.names(o), x), _)); or.map(Eg.Names.has(Bui.Out.names(o), x), Eg.Names.has(Eg.Picked.names(Eg.Picked.of(Eg.Entry.used(Ag.Entry.at(Op.run(rest, n), j)))), x), Comes(Ag.Entry.at(Op.run(rest, n), j), x), St.adds.inv(Bui.Out.names(o), Eg.Picked.of(Eg.Entry.used(Ag.Entry.at(Op.run(rest, n), j))), x, {\{Eg.Fit.all: w2 => h6 => h6; \{Eg.Fit.own: w2 => h6 => St.or.rest(Sd.Name.is_eq(j, x), Eg.Names.has(Eg.Picked.names(Hi.From(o, j, Op.run(rest, n))), x), St.add.inv.if(Eg.Picked.has(Hi.From(o, j, Op.run(rest, n)), j), j, Hi.From(o, j, Op.run(rest, n)), x, h6), (%q : {Sd.Name.is_eq(_, x) == False{} : Bool}; nx)); \{Eg.Fit.no: w2 => h6 => K.ft(St.In(Eg.Picked.names(Hi.From(o, j, Op.run(rest, n))), x), w2); \{}}}} : @f2: Eg.Fit -> @w2: No(Hi.Wide(f2)) -> @h6: St.In(Eg.Picked.names(Hi.New.if(f2, o, j, Op.run(rest, n))), x) -> St.In(Eg.Picked.names(Hi.From(o, j, Op.run(rest, n))), x)}(Hi.Fits(o, j, Op.run(rest, n)), St.or.no.l(Hi.Wide(Hi.Fits(o, j, Op.run(rest, n))), Eg.Engine.is_wide(Op.run(rest, n)), v2), (%used.with(Old(Ag.Entry.at(Op.run(rest, n), j)), s, o, Eg.Picked.names(Hi.New(o, j, Op.run(rest, n)))) : St.In(_, x); %Hi.kept.here(o, s, j, Op.run(rest, n)) : St.In(Eg.Entry.used(_), x); %q : St.In(Eg.Entry.used(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), _)), x); c))), y2 => (%q : Yes(Comes(Ag.Entry.at(Op.run(rest, n), _), x)); narrow.ok(rest, n, k, x, nx, St.or.no.r(Hi.Wide(Hi.Fits(o, j, Op.run(rest, n))), Eg.Engine.is_wide(Op.run(rest, n)), v2), (%Np.name.eq(j, k, e) : St.In(Eg.Entry.used(Ag.Entry.at(Op.run(rest, n), _)), x); St.of.inv(Eg.Entry.used(Ag.Entry.at(Op.run(rest, n), j)), x, y2)))))))), +e => (+v2 = {(%kept.wide(o, s, j, Op.run(rest, n)) : No(_); a) : No(Bool.or(Hi.Wide(Hi.Fits(o, j, Op.run(rest, n))), Eg.Engine.is_wide(Op.run(rest, n))))}; %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), k), Ag.Entry.at(Op.run(rest, n), k), Hi.kept.other(o, s, j, Op.run(rest, n), k, e)) : Yes(Comes(_, x)); narrow.ok(rest, n, k, x, nx, St.or.no.r(Hi.Wide(Hi.Fits(o, j, Op.run(rest, n))), Eg.Engine.is_wide(Op.run(rest, n)), v2), (%Hi.kept.other(o, s, j, Op.run(rest, n), k, e) : St.In(Eg.Entry.used(_), x); c)))))(w, u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      +v = {(%{\{Eg.Engine: _ => _ => _ => _ => _ => _ => \{Eg.Notes: _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}} : @st2: Eg.Engine -> {Eg.Engine.is_wide(Eg.Engine.linked(Eg.Engine.with(st2, la), pl)) == Eg.Engine.is_wide(st2) : Bool}}(Op.run(rest, n)) : No(_); w) : No(Eg.Engine.is_wide(Op.run(rest, n)))}
      Hi.last.case(rt => ds => kn => +es => us => ws => St.In(Eg.Entry.used(Nm.Trie.get(Eg.Entry, k, es)), x) -> Yes(Comes(Nm.Trie.get(Eg.Entry, k, es), x)), Op.run(rest, n), pl, la, y => narrow.ok(rest, n, k, x, nx, v, y))(u)
