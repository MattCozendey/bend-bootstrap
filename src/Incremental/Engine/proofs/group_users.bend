# The engine: the users of a name use it
# ======================================
#
# tab_history.bend: a def is among the users of each name that it uses. Here the other way
# round (exact.ok), and that the names of an entry are the name of its def and those that its
# objects come from, as long as no object names another def (narrow.ok).

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Shared/proofs/kit.bend as Kt
import ../core.bend as Co
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./entries.bend as En
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/shared.bend as Cfg

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Table() -> Data:
  Nm.Trie<Names()>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Lists without a name
# --------------------

def without.out.if(b: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, o: St.Out(ks, k)) -> St.Out(Co.Names.without.if(b, j, ks), k):
  match b:
    case True{}:
      o
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, e) : {Bool.or(_, Co.Names.has(ks, k)) == False{} : Bool}
      o

def without.out(ks: Names(), +k: List<&2, Word(8n)>) -> St.Out(Co.Names.without(ks, k), k):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      without.out.if(Sd.Name.is_eq(j, k), j, Co.Names.without(rest, k), k, {==}, without.out(rest, k))

def without.inv.if(b: Bool, c: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, x) == c : Bool}, h: St.In(Co.Names.without.if(b, j, Co.Names.without(ks, k)), x), f: St.In(Co.Names.without(ks, k), x) -> St.In(ks, x)) -> {Bool.or(c, Co.Names.has(ks, x)) == True{} : Bool}:
  match b c:
    case True{} _:
      Bo.or.r(c, Co.Names.has(ks, x), f(h))
    case False{} True{}:
      {==}
    case False{} False{}:
      f((%e : {Bool.or(_, Co.Names.has(Co.Names.without(ks, k), x)) == True{} : Bool}; h : St.In(Co.Names.without(ks, k), x)))

def without.inv(ks: Names(), +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: St.In(Co.Names.without(ks, k), x)) -> St.In(ks, x):
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      without.inv.if(Sd.Name.is_eq(j, k), Sd.Name.is_eq(j, x), j, rest, k, x, {==}, h, y => without.inv(rest, k, x, y))

# Users
# -----

# x is a user of i after a set at j: it is one of ks, when i is j, or it was one
def set.inv(b: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, i) == b : Bool}, f: Yes(b) -> St.In(ks, x) -> Yes(Us.Reg(us, i, x)), h: Yes(Us.Reg(Co.Users.set(j, ks, us), i, x))) -> Yes(Us.Reg(us, i, x)):
  match b:
    case True{}:
      f({==}, (%Us.set.same(j, ks, us) : St.In(_, x); (%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : Yes(Us.Reg(Co.Users.set(j, ks, us), _, x)); h)))
    case False{}:
      (%Us.set.other(j, ks, us, i, e) : St.In(_, x); h)

def reg.at(+j: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, -us: Table(), -x: List<&2, Word(8n)>, e: Yes(Sd.Name.is_eq(j, i)), h: Yes(Us.Reg(us, j, x))) -> Yes(Us.Reg(us, i, x)):
  %Np.name.eq(j, i, e) : Yes(Us.Reg(us, _, x))
  h

# another user than k was one before k came
def add.other(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(k, x) == False{} : Bool}, h: Yes(Us.Reg(Co.Users.add(js, k, us), i, x))) -> Yes(Us.Reg(us, i, x)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      set.inv(Sd.Name.is_eq(j, i), j, Con{k, Co.Users.get(us, j)}, us, i, x, {==}, y => z => reg.at(j, i, us, x, y, St.or.rest(Sd.Name.is_eq(k, x), Co.Names.has(Co.Users.get(us, j), x), z, n)), add.other(rest, k, Co.Users.set(j, Con{k, Co.Users.get(us, j)}, us), i, x, n, h))

def mine.if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, i) == b : Bool}, h: Yes(Bool.or(Co.Names.has(rest, i), Us.Reg(Co.Users.set(j, Con{k, Co.Users.get(us, j)}, us), i, k)))) ->
  Yes(Bool.or(Bool.or(b, Co.Names.has(rest, i)), Us.Reg(us, i, k))):
  match b:
    case True{}:
      {==}
    case False{}:
      %Us.set.other(j, Con{k, Co.Users.get(us, j)}, us, i, e) : Yes(Bool.or(Co.Names.has(rest, i), Co.Names.has(_, k)))
      h

# k is a user of each of the names js now, and of those that it was one of
def add.mine(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, h: Yes(Us.Reg(Co.Users.add(js, k, us), i, k))) -> Yes(Bool.or(Co.Names.has(js, i), Us.Reg(us, i, k))):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      mine.if(Sd.Name.is_eq(j, i), j, rest, k, us, i, {==}, add.mine(rest, k, Co.Users.set(j, Con{k, Co.Users.get(us, j)}, us), i, h))

# a user after a drop was one
def drop.inv(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: Yes(Us.Reg(Co.Users.drop(js, k, us), i, x))) -> Yes(Us.Reg(us, i, x)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      set.inv(Sd.Name.is_eq(j, i), j, Co.Names.without(Co.Users.get(us, j), k), us, i, x, {==}, y => z => reg.at(j, i, us, x, y, without.inv(Co.Users.get(us, j), k, x, z)), drop.inv(rest, k, Co.Users.set(j, Co.Names.without(Co.Users.get(us, j), k), us), i, x, h))

def gone.here(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +e: Yes(Sd.Name.is_eq(j, i))) -> {Us.Reg(Co.Users.set(j, Co.Names.without(Co.Users.get(us, j), k), us), i, k) == False{} : Bool}:
  %Np.name.eq(j, i, e) : {Us.Reg(Co.Users.set(j, Co.Names.without(Co.Users.get(us, j), k), us), _, k) == False{} : Bool}
  %Equal.sym(Names(), Co.Users.get(Co.Users.set(j, Co.Names.without(Co.Users.get(us, j), k), us), j), Co.Names.without(Co.Users.get(us, j), k), Us.set.same(j, Co.Names.without(Co.Users.get(us, j), k), us)) : {Co.Names.has(_, k) == False{} : Bool}
  without.out(Co.Users.get(us, j), k)

def gone.if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, i) == b : Bool}, n: Yes(Bool.or(b, Co.Names.has(rest, i))),
  next: St.In(rest, i) -> {Us.Reg(Co.Users.drop(rest, k, Co.Users.set(j, Co.Names.without(Co.Users.get(us, j), k), us)), i, k) == False{} : Bool}) -> {Us.Reg(Co.Users.drop(rest, k, Co.Users.set(j, Co.Names.without(Co.Users.get(us, j), k), us)), i, k) == False{} : Bool}:
  match b:
    case True{}:
      Ag.not.in(Us.Reg(Co.Users.drop(rest, k, Co.Users.set(j, Co.Names.without(Co.Users.get(us, j), k), us)), i, k), Us.Reg(Co.Users.set(j, Co.Names.without(Co.Users.get(us, j), k), us), i, k), x => drop.inv(rest, k, Co.Users.set(j, Co.Names.without(Co.Users.get(us, j), k), us), i, k, x), gone.here(j, k, us, i, e))
    case False{}:
      next(n)

# k is no user of the names js any more
def drop.mine(js: Names(), +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, n: St.In(js, i)) -> {Us.Reg(Co.Users.drop(js, k, us), i, k) == False{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Us.Reg(us, i, k) == False{} : Bool}, n)
    case Con{+j, +rest}:
      gone.if(Sd.Name.is_eq(j, i), j, rest, k, us, i, {==}, n, x => drop.mine(rest, k, Co.Users.set(j, Co.Names.without(Co.Users.get(us, j), k), us), i, x))

def others.if(b: Bool, +j: List<&2, Word(8n)>, +ks: Names(), +i: List<&2, Word(8n)>, h: St.In(Co.Picked.others.if(b, j, ks), i)) -> St.In(Con{j, ks}, i):
  match b:
    case True{}:
      St.in.there(j, ks, i, h)
    case False{}:
      h

def or.map(a: Bool, -b: Bool, +c: Bool, h: Yes(Bool.or(a, b)), f: Yes(b) -> Yes(c)) -> Yes(Bool.or(a, c)):
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def others.sub(js: Names(), +s: Co.Picked, +i: List<&2, Word(8n)>, h: St.In(Co.Picked.others(js, s), i)) -> St.In(js, i):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      or.map(Sd.Name.is_eq(j, i), Co.Names.has(Co.Picked.others(rest, s), i), Co.Names.has(rest, i), others.if(Co.Picked.has(s, j), j, Co.Picked.others(rest, s), i, h), x => others.sub(rest, s, i, x))

# FACT: another def is a user as before
def move.other(+old: Co.Picked, +new: Co.Picked, +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(k, x) == False{} : Bool}, h: Yes(Us.Reg(Co.Users.move(old, new, k, us), i, x))) -> Yes(Us.Reg(us, i, x)):
  drop.inv(Co.Picked.others(Co.Picked.names(old), new), k, us, i, x, add.other(Co.Picked.others(Co.Picked.names(new), old), k, Co.Users.drop(Co.Picked.others(Co.Picked.names(old), new), k, us), i, x, n, h))

def mine.new(b: Bool, c: Bool, +old: Co.Picked, +new: Co.Picked, +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +gn: St.Good(new), +e: {Co.Names.has(Co.Picked.others(Co.Picked.names(new), old), i) == b : Bool}, +f: {Co.Picked.has(new, i) == c : Bool},
  h: Yes(Bool.or(b, Us.Reg(Co.Users.drop(Co.Picked.others(Co.Picked.names(old), new), k, us), i, k))), r: Yes(Us.Reg(us, i, k)) -> St.In(Co.Picked.names(old), i)) -> St.In(Co.Picked.names(new), i):
  match b c:
    case True{} _:
      others.sub(Co.Picked.names(new), old, i, e)
    case False{} True{}:
      Equal.trans(Bool, Co.Names.has(Co.Picked.names(new), i), Co.Picked.has(new, i), True{}, Equal.sym(Bool, Co.Picked.has(new, i), Co.Names.has(Co.Picked.names(new), i), St.picked.has(new, i, gn)), f)
    case False{} False{}:
      +g = {h : Yes(Us.Reg(Co.Users.drop(Co.Picked.others(Co.Picked.names(old), new), k, us), i, k))}
      K.ft(St.In(Co.Picked.names(new), i), Equal.trans(Bool, True{}, Us.Reg(Co.Users.drop(Co.Picked.others(Co.Picked.names(old), new), k, us), i, k), False{}, Equal.sym(Bool, Us.Reg(Co.Users.drop(Co.Picked.others(Co.Picked.names(old), new), k, us), i, k), True{}, g),
        drop.mine(Co.Picked.others(Co.Picked.names(old), new), k, us, i, St.others.in(Co.Picked.names(old), new, i, f, r(drop.inv(Co.Picked.others(Co.Picked.names(old), new), k, us, i, k, g))))))

# FACT: k is a user of the new names alone
def move.mine(+old: Co.Picked, +new: Co.Picked, +k: List<&2, Word(8n)>, +us: Table(), +i: List<&2, Word(8n)>, +gn: St.Good(new), h: Yes(Us.Reg(Co.Users.move(old, new, k, us), i, k)), r: Yes(Us.Reg(us, i, k)) -> St.In(Co.Picked.names(old), i)) -> St.In(Co.Picked.names(new), i):
  mine.new(Co.Names.has(Co.Picked.others(Co.Picked.names(new), old), i), Co.Picked.has(new, i), old, new, k, us, i, gn, {==}, {==}, add.mine(Co.Picked.others(Co.Picked.names(new), old), k, Co.Users.drop(Co.Picked.others(Co.Picked.names(old), new), k, us), i, h), r)

# After a move
# ------------

def renew.out(-O: Data, js: Names(), +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<O>>, +us: Table(), +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +o: St.Out(js, k), h: Yes(Us.Reg(Co.Users.renew(O, js, ds, es, us), i, k))) -> Yes(Us.Reg(us, i, k)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      move.other(Co.Picked.of(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es))), En.Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)), j, us, i, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o), renew.out(O, rest, ds, es, En.Moved(O, ds, es, j, us), i, k, Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o), h))

def renew.if(-O: Data, b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<O>>, +us: Table(), +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, n: Yes(Bool.or(b, Co.Names.has(rest, k))), u: St.Once(Con{j, rest}),
  h: Yes(Us.Reg(Co.Users.renew(O, rest, ds, es, En.Moved(O, ds, es, j, us)), i, k)), r: Yes(Us.Reg(us, i, k)) -> St.In(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)), i),
  next: St.In(rest, k) -> St.Once(rest) -> Yes(Us.Reg(Co.Users.renew(O, rest, ds, es, En.Moved(O, ds, es, j, us)), i, k)) -> (Yes(Us.Reg(En.Moved(O, ds, es, j, us), i, k)) -> St.In(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)), i)) -> St.In(Co.Picked.names(En.Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, es))), i)) ->
  St.In(Co.Picked.names(En.Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, es))), i):
  match b:
    case True{}:
      +q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e))
      %Np.name.eq(j, k, e) : St.In(Co.Picked.names(En.Renewed(O, ds, _, Nm.Trie.get(Co.Entry<O>, _, es))), i)
      move.mine(Co.Picked.of(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es))), En.Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)), j, us, i, En.renewed.good(Nm.Trie.get(Bk.Def, j, ds), Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es))), renew.out(O, rest, ds, es, En.Moved(O, ds, es, j, us), i, j, K.p2.fst(St.Out(rest, j), St.Once(rest), u), (%q : Yes(Us.Reg(Co.Users.renew(O, rest, ds, es, En.Moved(O, ds, es, j, us)), i, _)); h)), x => St.of.here(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es)), i, (%q : St.In(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, _, es)), i); r((%Np.name.eq(j, k, e) : Yes(Us.Reg(us, i, _)); x)))))
    case False{}:
      next(n, K.p2.snd(St.Out(rest, j), St.Once(rest), u), h, x => r(move.other(Co.Picked.of(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es))), En.Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)), j, us, i, k, e, x)))

# FACT: a def that is done again is a user of its new names alone
def renew.in(-O: Data, js: Names(), +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<O>>, +us: Table(), +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, n: St.In(js, k), u: St.Once(js), h: Yes(Us.Reg(Co.Users.renew(O, js, ds, es, us), i, k)), r: Yes(Us.Reg(us, i, k)) -> St.In(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)), i)) ->
  St.In(Co.Picked.names(En.Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, es))), i):
  match js:
    case Nil{}:
      K.ff(St.In(Co.Picked.names(En.Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, es))), i), n)
    case Con{+j, +rest}:
      renew.if(O, Sd.Name.is_eq(j, k), j, rest, ds, es, us, i, k, {==}, n, u, h, r, x => y => z => w => renew.in(O, rest, ds, es, En.Moved(O, ds, es, j, us), i, k, x, y, z, w))

def exact.move(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, b: Bool, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Co.Names.has(Ag.Again(TR, TO, TL, m, st), k) == b : Bool}, h: Yes(Us.Reg(Co.Engine.users(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st)), i, k)),
  ih: Yes(Us.Reg(Co.Engine.users(TR, TO, TL, st), i, k)) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i)) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k)), i):
  match b:
    case True{}:
      %Equal.sym(Names(), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k)), Hi.Renewed(TR, TO, TL, m, st, k), Hi.names.again(~lim, ~TR, ~TO, ~TL, m, st, k, e)) : St.In(_, i)
      renew.in(TO, Ag.Again(TR, TO, TL, m, st), Mv.Move.defs(TR, TO, TL, m, st), Co.Engine.entries(TR, TO, TL, st), Co.Engine.users(TR, TO, TL, st), i, k, e, Ag.again.once(TR, TO, TL, m, st), h, ih)
    case False{}:
      %Equal.sym(Names(), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k)), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), Hi.names.stay(~lim, ~TR, ~TO, ~TL, m, st, k, e)) : St.In(_, i)
      ih(renew.out(TO, Ag.Again(TR, TO, TL, m, st), Mv.Move.defs(TR, TO, TL, m, st), Co.Engine.entries(TR, TO, TL, st), Co.Engine.users(TR, TO, TL, st), i, k, e, h))

def exact.keep(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, b: Bool, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: Yes(Us.Reg(Co.Engine.users(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)), i, k)),
  ih: Yes(Us.Reg(Co.Engine.users(TR, TO, TL, st), i, k)) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i)) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), k)), i):
  match b:
    case True{}:
      +q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e))
      %Np.name.eq(j, k, e) : St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), _)), i)
      %Equal.sym(Names(), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), j)), Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st)), Hi.kept.names(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : St.In(_, i)
      move.mine(Co.Picked.of(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j))), Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st), j, Co.Engine.users(TR, TO, TL, st), i, Hi.new.good(~TR, ~TO, ~TL, ~hom, o, j, st), (%Hi.kept.users(~TR, ~TO, ~TL, ~hom, o, s, j, st) : Yes(Us.Reg(_, i, j)); (%q : Yes(Us.Reg(Co.Engine.users(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)), i, _)); h)), x => St.of.here(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j)), i, (%q : St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, _)), i); ih((%Np.name.eq(j, k, e) : Yes(Us.Reg(Co.Engine.users(TR, TO, TL, st), i, _)); x)))))
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), k), Ag.Entry.at(TR, TO, TL, st, k), Hi.kept.other(~TR, ~TO, ~TL, ~hom, o, s, j, st, k, e)) : St.In(Co.Entry.names(TO, _), i)
      ih(move.other(Co.Picked.of(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j))), Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st), j, Co.Engine.users(TR, TO, TL, st), i, k, e, (%Hi.kept.users(~TR, ~TO, ~TL, ~hom, o, s, j, st) : Yes(Us.Reg(_, i, k)); h)))

# FACT: a user of a name has it among its names
def exact.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, u: Yes(Us.Reg(Co.Engine.users(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), i, k))) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), i):
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      exact.move(~lim, ~TR, ~TO, ~TL, Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), k), m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, i, {==}, u, x => exact.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, x))
    case Con{Op.Op.made{+s, +j}, +rest}:
      Hi.made.case(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st => Yes(Us.Reg(Co.Engine.users(TR, TO, TL, st), i, k)) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i), s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), x => exact.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, x), +o => f => e => x => exact.keep(~TR, ~TO, ~TL, ~hom, Sd.Name.is_eq(j, k), o, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, i, {==}, x, y => exact.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, y)))(u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(TR, TO, TL, rt => ds => kn => es => us => ws => Yes(Us.Reg(us, i, k)) -> St.In(Co.Entry.names(TO, Nm.Trie.get(Co.Entry<TO>, k, es)), i), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, x => exact.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, x))(u)

# Names of entries
# ----------------

def Has(-O: Data, o: Maybe<&2, Wk.Out<O>>, +x: List<&2, Word(8n)>) -> Bool:
  match o:
    case Some{o0}:
      Co.Names.has(Wk.Out.names(O, o0), x)
    case None{}:
      False{}

# whether an object of the entry e comes from the name x
def Comes(-O: Data, e: Maybe<&2, Co.Entry<O>>, +x: List<&2, Word(8n)>) -> Bool:
  match e:
    case Some{Co.Entry{_, c, v, t}}:
      Bool.or(Has(O, c, x), Bool.or(Has(O, v, x), Has(O, t, x)))
    case None{}:
      False{}

def Old(-O: Data, e: Maybe<&2, Co.Entry<O>>) -> Co.Entry<O>:
  Maybe.default(&2, Co.Entry<O>, e, Co.Entry.empty(O, Nil{}))

def comes.old(-O: Data, e: Maybe<&2, Co.Entry<O>>, +x: List<&2, Word(8n)>) -> {Comes(O, Some{Old(O, e)}, x) == Comes(O, e, x) : Bool}:
  match e:
    case Some{_}:
      {==}
    case None{}:
      {==}

def out.old(-O: Data, e: Maybe<&2, Co.Entry<O>>, s: Nt.Side) -> {Co.Entry.out(O, Some{Old(O, e)}, s) == Co.Entry.out(O, e, s) : Maybe<&2, Wk.Out<O>>}:
  match e s:
    case Some{Co.Entry{_, _, _, _}} _:
      {==}
    case None{} Nt.Side.call{}:
      {==}
    case None{} Nt.Side.value{}:
      {==}
    case None{} Nt.Side.tree{}:
      {==}

def used.with(-O: Data, e: Co.Entry<O>, s: Nt.Side, -o: Wk.Out<O>, +ks: Names()) -> {Co.Entry.used(O, Some{Co.Entry.with(O, e, s, o, ks)}) == ks : Names()}:
  match e s:
    case Co.Entry{_, _, _, _} Nt.Side.call{}:
      {==}
    case Co.Entry{_, Some{_}, _, _} Nt.Side.value{}:
      {==}
    case Co.Entry{_, None{}, _, _} Nt.Side.value{}:
      {==}
    case Co.Entry{_, Some{_}, _, _} Nt.Side.tree{}:
      {==}
    case Co.Entry{_, None{}, Some{_}, _} Nt.Side.tree{}:
      {==}
    case Co.Entry{_, None{}, None{}, _} Nt.Side.tree{}:
      {==}

# a new object in place of none
def three.new(n: Bool, a: Bool, +b: Bool, +c: Bool, h: Yes(Bool.or(n, Bool.or(a, Bool.or(b, c)))), z: {a == False{} : Bool}) -> Yes(Bool.or(n, Bool.or(b, c))):
  match n a:
    case True{} _:
      {==}
    case False{} True{}:
      K.ft(Yes(Bool.or(b, c)), z)
    case False{} False{}:
      h

def swap(n: Bool, a: Bool, b: Bool, +c: Bool, h: Yes(Bool.or(n, Bool.or(a, Bool.or(b, c)))), z: {b == False{} : Bool}) -> Yes(Bool.or(a, Bool.or(n, c))):
  match n a b:
    case True{} True{} _:
      {==}
    case True{} False{} _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      K.ft(Yes(c), z)
    case False{} False{} False{}:
      h

def swap3(n: Bool, a: Bool, b: Bool, c: Bool, h: Yes(Bool.or(n, Bool.or(a, Bool.or(b, c)))), z: {c == False{} : Bool}) -> Yes(Bool.or(a, Bool.or(b, n))):
  match n a b c:
    case True{} True{} _ _:
      {==}
    case True{} False{} True{} _:
      {==}
    case True{} False{} False{} _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} _:
      {==}
    case False{} False{} False{} True{}:
      K.ft({False{} == True{} : Bool}, z)
    case False{} False{} False{} False{}:
      h

def has.none(-O: Data, o: Maybe<&2, Wk.Out<O>>, +x: List<&2, Word(8n)>, e: {o == None{} : Maybe<&2, Wk.Out<O>>}) -> {Has(O, o, x) == False{} : Bool}:
  %Equal.sym(Maybe<&2, Wk.Out<O>>, o, None{}, e) : {Has(O, _, x) == False{} : Bool}
  {==}

# FACT: a name of the new object o, or of an old one
def comes.with(-O: Data, e: Co.Entry<O>, s: Nt.Side, +o: Wk.Out<O>, -ks: Names(), +x: List<&2, Word(8n)>, z: {Co.Entry.out(O, Some{e}, s) == None{} : Maybe<&2, Wk.Out<O>>}, h: Yes(Bool.or(Co.Names.has(Wk.Out.names(O, o), x), Comes(O, Some{e}, x)))) -> Yes(Comes(O, Some{Co.Entry.with(O, e, s, o, ks)}, x)):
  match e s:
    case Co.Entry{_, +c, +v, +t} Nt.Side.call{}:
      three.new(Co.Names.has(Wk.Out.names(O, o), x), Has(O, c, x), Has(O, v, x), Has(O, t, x), h, has.none(O, c, x, z))
    case Co.Entry{_, +c, +v, +t} Nt.Side.value{}:
      swap(Co.Names.has(Wk.Out.names(O, o), x), Has(O, c, x), Has(O, v, x), Has(O, t, x), h, has.none(O, v, x, z))
    case Co.Entry{_, +c, +v, +t} Nt.Side.tree{}:
      swap3(Co.Names.has(Wk.Out.names(O, o), x), Has(O, c, x), Has(O, v, x), Has(O, t, x), h, has.none(O, t, x, z))

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def notes.wide(nt: Co.Notes, +w: Bool, +h: Nt.Home) -> {Co.Notes.wide(Co.Notes.made(nt, w, h)) == Bool.or(w, Co.Notes.wide(nt)) : Bool}:
  match nt:
    case Co.Notes{_, _, _, _}:
      {==}

def kept.wide(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Co.Engine.is_wide(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)) == Bool.or(Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), Co.Engine.is_wide(TR, TO, TL, st)) : Bool}:
  %Equal.sym(Co.Engine<TR, TO, TL>, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), Co.Engine.keep.of(TR, TO, TL, Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st), Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), o, s, j, st), Hi.keep.is(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : {Co.Engine.is_wide(TR, TO, TL, _) == Bool.or(Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), Co.Engine.is_wide(TR, TO, TL, st)) : Bool}
  notes.wide(Co.Engine.notes(TR, TO, TL, st), Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), Nt.Home.def{s, j})

# another name than that of the def itself
def new.inv(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, f: Co.Fit, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +x: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, x) == False{} : Bool}, w: No(Hi.Wide(f)), h: St.In(Co.Picked.names(Hi.New.if(~TR, ~TO, ~TL, ~hom, f, o, j, st)), x)) -> St.In(Co.Picked.names(Hi.From(TR, TO, TL, o, j, st)), x):
  match f:
    case Co.Fit.all{}:
      h
    case Co.Fit.own{}:
      St.or.rest(Sd.Name.is_eq(j, x), Co.Names.has(Co.Picked.names(Hi.From(TR, TO, TL, o, j, st)), x), St.add.inv.if(Co.Picked.has(Hi.From(TR, TO, TL, o, j, st), j), j, Hi.From(TR, TO, TL, o, j, st), x, h), n)
    case Co.Fit.no{}:
      K.ft(St.In(Co.Picked.names(Hi.From(TR, TO, TL, o, j, st)), x), w)

# the names of the object o and the old ones
def from.inv(-R: Data, -O: Data, -L: Data, +o: Wk.Out<O>, +j: List<&2, Word(8n)>, +st: Co.Engine<R, O, L>, +x: List<&2, Word(8n)>, h: St.In(Co.Picked.names(Hi.From(R, O, L, o, j, st)), x), f: St.In(Co.Entry.used(O, Ag.Entry.at(R, O, L, st, j)), x) -> Yes(Comes(O, Ag.Entry.at(R, O, L, st, j), x))) -> Yes(Bool.or(Co.Names.has(Wk.Out.names(O, o), x), Comes(O, Ag.Entry.at(R, O, L, st, j), x))):
  or.map(Co.Names.has(Wk.Out.names(O, o), x), Co.Names.has(Co.Picked.names(Co.Picked.of(Co.Entry.used(O, Ag.Entry.at(R, O, L, st, j)))), x), Comes(O, Ag.Entry.at(R, O, L, st, j), x), St.adds.inv(Wk.Out.names(O, o), Co.Picked.of(Co.Entry.used(O, Ag.Entry.at(R, O, L, st, j))), x, h), y => f(St.of.inv(Co.Entry.used(O, Ag.Entry.at(R, O, L, st, j)), x, y)))

def narrow.here(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +x: List<&2, Word(8n)>, +nx: {Sd.Name.is_eq(j, x) == False{} : Bool}, +w: No(Bool.or(Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), Co.Engine.is_wide(TR, TO, TL, st))), z: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, st, j), s) == None{} : Maybe<&2, Wk.Out<TO>>}, h: St.In(Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st)), x),
  ih: No(Co.Engine.is_wide(TR, TO, TL, st)) -> St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j)), x) -> Yes(Comes(TO, Ag.Entry.at(TR, TO, TL, st, j), x))) -> Yes(Comes(TO, Some{Hi.Kept(~TR, ~TO, ~TL, ~hom, o, s, j, st)}, x)):
  comes.with(TO, Old(TO, Ag.Entry.at(TR, TO, TL, st, j)), s, o, Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st)), x, Equal.trans(Maybe<&2, Wk.Out<TO>>, Co.Entry.out(TO, Some{Old(TO, Ag.Entry.at(TR, TO, TL, st, j))}, s), Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, st, j), s), None{}, out.old(TO, Ag.Entry.at(TR, TO, TL, st, j), s), z), (%Equal.sym(Bool, Comes(TO, Some{Old(TO, Ag.Entry.at(TR, TO, TL, st, j))}, x), Comes(TO, Ag.Entry.at(TR, TO, TL, st, j), x), comes.old(TO, Ag.Entry.at(TR, TO, TL, st, j), x)) : Yes(Bool.or(Co.Names.has(Wk.Out.names(TO, o), x), _));
     from.inv(TR, TO, TL, o, j, st, x, new.inv(~TR, ~TO, ~TL, ~hom, Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st), o, j, st, x, nx, Bo.or.f.l(Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), Co.Engine.is_wide(TR, TO, TL, st), w), h), y => ih(Bo.or.f.r(Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), Co.Engine.is_wide(TR, TO, TL, st), w), y))))

def narrow.keep(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, b: Bool, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +nx: {Sd.Name.is_eq(k, x) == False{} : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}, +z: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, st, j), s) == None{} : Maybe<&2, Wk.Out<TO>>}, +w: No(Co.Engine.is_wide(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st))), h: St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), k)), x),
  ih: No(Co.Engine.is_wide(TR, TO, TL, st)) -> St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, k)), x) -> Yes(Comes(TO, Ag.Entry.at(TR, TO, TL, st, k), x))) -> Yes(Comes(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), k), x)):
  match b:
    case True{}:
      +v = {(%kept.wide(~TR, ~TO, ~TL, ~hom, o, s, j, st) : No(_); w) : No(Bool.or(Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), Co.Engine.is_wide(TR, TO, TL, st)))}
      +q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e))
      %Np.name.eq(j, k, e) : Yes(Comes(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), _), x))
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), j), Some{Hi.Kept(~TR, ~TO, ~TL, ~hom, o, s, j, st)}, Hi.kept.here(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : Yes(Comes(TO, _, x))
      narrow.here(~TR, ~TO, ~TL, ~hom, o, s, j, st, x, (%q : {Sd.Name.is_eq(_, x) == False{} : Bool}; nx), v, z, (%used.with(TO, Old(TO, Ag.Entry.at(TR, TO, TL, st, j)), s, o, Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st))) : St.In(_, x); %Hi.kept.here(~TR, ~TO, ~TL, ~hom, o, s, j, st) : St.In(Co.Entry.used(TO, _), x); %q : St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), _)), x); h), a => c => (%q : Yes(Comes(TO, Ag.Entry.at(TR, TO, TL, st, _), x)); ih(a, (%Np.name.eq(j, k, e) : St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, _)), x); c))))
    case False{}:
      +v = {(%kept.wide(~TR, ~TO, ~TL, ~hom, o, s, j, st) : No(_); w) : No(Bool.or(Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), Co.Engine.is_wide(TR, TO, TL, st)))}
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), k), Ag.Entry.at(TR, TO, TL, st, k), Hi.kept.other(~TR, ~TO, ~TL, ~hom, o, s, j, st, k, e)) : Yes(Comes(TO, _, x))
      ih(Bo.or.f.r(Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), Co.Engine.is_wide(TR, TO, TL, st), v), (%Hi.kept.other(~TR, ~TO, ~TL, ~hom, o, s, j, st, k, e) : St.In(Co.Entry.used(TO, _), x); h))

# an entry without objects
def bare.used(-O: Data, ks: Names()) -> {Co.Entry.used(O, Co.Entry.bare(O, ks)) == Nil{} : Names()}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def none.used(-O: Data, e: Maybe<&2, Co.Entry<O>>, c: {Co.Entry.out(O, e, Nt.Side.call{}) == None{} : Maybe<&2, Wk.Out<O>>}, v: {Co.Entry.out(O, e, Nt.Side.value{}) == None{} : Maybe<&2, Wk.Out<O>>}, t: {Co.Entry.out(O, e, Nt.Side.tree{}) == None{} : Maybe<&2, Wk.Out<O>>}) -> {Co.Entry.used(O, e) == Nil{} : Names()}:
  match e:
    case None{}:
      {==}
    case Some{Co.Entry{+ks, None{}, None{}, None{}}}:
      {==}
    case Some{Co.Entry{+ks, Some{+o}, _, _}}:
      Kt.none.some(Wk.Out<O>, {ks == Nil{} : Names()}, o, Equal.sym(Maybe<&2, Wk.Out<O>>, Some{o}, None{}, c))
    case Some{Co.Entry{+ks, None{}, Some{+o}, _}}:
      Kt.none.some(Wk.Out<O>, {ks == Nil{} : Names()}, o, Equal.sym(Maybe<&2, Wk.Out<O>>, Some{o}, None{}, v))
    case Some{Co.Entry{+ks, None{}, None{}, Some{+o}}}:
      Kt.none.some(Wk.Out<O>, {ks == Nil{} : Names()}, o, Equal.sym(Maybe<&2, Wk.Out<O>>, Some{o}, None{}, t))

def drop.here(-O: Data, b: Bool, +js: Names(), +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +e: {Co.Names.has(js, k) == b : Bool}, h: St.In(Co.Entry.used(O, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, js, es))), x), ih: St.In(Co.Entry.used(O, Nm.Trie.get(Co.Entry<O>, k, es)), x) -> Yes(Comes(O, Nm.Trie.get(Co.Entry<O>, k, es), x))) ->
  Yes(Comes(O, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, js, es)), x)):
  match b:
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<O>>, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, js, es)), Nm.Trie.get(Co.Entry<O>, k, es), En.drop.out(O, js, es, k, e)) : Yes(Comes(O, _, x))
      ih((%En.drop.out(O, js, es, k, e) : St.In(Co.Entry.used(O, _), x); h))
    case True{}:
      K.ff(Yes(Comes(O, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, js, es)), x)), (%none.used(O, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, js, es)), En.drop.in(O, js, es, k, Nt.Side.call{}, e), En.drop.in(O, js, es, k, Nt.Side.value{}, e), En.drop.in(O, js, es, k, Nt.Side.tree{}, e)) : St.In(_, x); h))

def move.wide(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>) -> {Co.Engine.is_wide(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st)) == Co.Engine.is_wide(TR, TO, TL, st) : Bool}:
  {==}

def narrow.move(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, b: Bool, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +e: {Co.Names.has(Ag.Again(TR, TO, TL, m, st), k) == b : Bool}, h: St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k)), x), ih: St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, k)), x) -> Yes(Comes(TO, Ag.Entry.at(TR, TO, TL, st, k), x))) -> Yes(Comes(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k), x)):
  match b:
    case True{}:
      +ks = Co.Picked.names(En.Renewed(TO, Mv.Move.defs(TR, TO, TL, m, st), k, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st)))))
      K.ff(Yes(Comes(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k), x)), (%bare.used(TO, ks) : St.In(_, x);
        %En.renew.in(TO, Ag.Again(TR, TO, TL, m, st), Mv.Move.defs(TR, TO, TL, m, st), Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st)), k, e, Ag.again.once(TR, TO, TL, m, st)) : St.In(Co.Entry.used(TO, _), x); h))
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k), Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st))), Hi.entry.stays(~lim, ~TR, ~TO, ~TL, m, st, k, e)) : Yes(Comes(TO, _, x))
      drop.here(TO, Co.Names.has(Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), k), Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st), k, x, {==}, (%Hi.entry.stays(~lim, ~TR, ~TO, ~TL, m, st, k, e) : St.In(Co.Entry.used(TO, _), x); h), ih)

def last.wide(-R: Data, -O: Data, -L: Data, st: Co.Engine<R, O, L>, -pl: Bool, -la: Co.Last<O, L>) -> {Co.Engine.is_wide(R, O, L, Co.Engine.linked(R, O, L, Co.Engine.with(R, O, L, st, la), pl)) == Co.Engine.is_wide(R, O, L, st) : Bool}:
  match st:
    case Co.Engine{_, _, _, _, _, _, Co.Notes{_, _, _, _}, _, _}:
      {==}

# FACT: when no object names another def that it does not come from, the names of an entry with
# an object are the name of its def, and those that its objects come from
def narrow.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +nx: {Sd.Name.is_eq(k, x) == False{} : Bool}, w: No(Co.Engine.is_wide(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), u: St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), x)) -> Yes(Comes(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), x)):
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      +v = {(%move.wide(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)) : No(_); w) : No(Co.Engine.is_wide(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)))}
      narrow.move(~lim, ~TR, ~TO, ~TL, Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), k), m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, x, {==}, u, y => narrow.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, x, nx, v, y))
    case Con{Op.Op.made{+s, +j}, +rest}:
      Hi.made.case(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st => No(Co.Engine.is_wide(TR, TO, TL, st)) -> St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, k)), x) -> Yes(Comes(TO, Ag.Entry.at(TR, TO, TL, st, k), x)), s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), a => c => narrow.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, x, nx, a, c), +o => f => z => +a => c => narrow.keep(~TR, ~TO, ~TL, ~hom, Sd.Name.is_eq(j, k), o, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, x, nx, {==}, z, a, c, y => d => narrow.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, x, nx, y, d)))(w, u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      +v = {(%last.wide(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la) : No(_); w) : No(Co.Engine.is_wide(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)))}
      Hi.last.case(TR, TO, TL, rt => ds => kn => es => us => ws => St.In(Co.Entry.used(TO, Nm.Trie.get(Co.Entry<TO>, k, es)), x) -> Yes(Comes(TO, Nm.Trie.get(Co.Entry<TO>, k, es), x)), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, y => narrow.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, x, nx, v, y))(u)
