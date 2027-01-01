# The engine: a load or an edit keeps the turns
# =============================================
#
# A move changes nothing of the last program but the defs that it marks (Alike). A home whose
# def has no mark after the move had none before it (quiet), and keeps its object.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../core.bend as Co
import ./sets.bend as St
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ./told.bend as Tt
import ../../../Compiler/shared.bend as Cfg
import ./tab_laws.bend as Pf
# the proof of a law that is used here

def Name() -> Data:
  List<&2, Word(8n)>

# Marks
# -----

def set.quiet(b: Bool, +j: Name(), +t: Nm.Trie<Unit>, +k: Name(), e: {Sd.Name.is_eq(k, j) == b : Bool}, h: {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, t))) == False{} : Bool}) -> {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, t)) == False{} : Bool}:
  match b:
    case True{}:
      K.ft({Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, t)) == False{} : Bool}, (%Np.get.same(Unit, j, Some{Unit{}}, t) : {Maybe.is_some(&2, Unit, _) == False{} : Bool};
         %Np.name.eq(k, j, e) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Nm.Trie.set(Unit, j, Some{Unit{}}, t))) == False{} : Bool};
         h))
    case False{}:
      %Np.get.other(Unit, k, j, Some{Unit{}}, t, e) : {Maybe.is_some(&2, Unit, _) == False{} : Bool}
      h

def if.quiet(b: Bool, +j: Name(), s: Co.Picked, +k: Name(), h: {Co.Picked.has(Co.Picked.if(b, j, s), k) == False{} : Bool}) -> {Co.Picked.has(s, k) == False{} : Bool}:
  match b s:
    case True{} _:
      h
    case False{} Co.Picked{_, +t}:
      set.quiet(Sd.Name.is_eq(k, j), j, t, k, {==}, h)

# a set with more names has the ones that it had
def adds.quiet(js: List<&2, Name()>, +s: Co.Picked, +k: Name(), h: {Co.Picked.has(Co.Picked.adds(js, s), k) == False{} : Bool}) -> {Co.Picked.has(s, k) == False{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      if.quiet(Co.Picked.has(s, j), j, s, k, adds.quiet(rest, Co.Picked.add(j, s), k, h))

# The last program
# ----------------

# a and b differ in their marks at most, and b has no mark that a does not have
def Alike(-O: Data, -L: Data, -a: Co.Last<O, L>, -b: Co.Last<O, L>) -> Data:
  K.P2({Co.Last.linked(O, L, a) == Co.Last.linked(O, L, b) : L}, K.P2({Co.Last.homes(O, L, a) == Co.Last.homes(O, L, b) : Hm.Homes<Wk.Seen<O>>}, K.P2({Co.Last.rank(O, L, a) == Co.Last.rank(O, L, b) : Nat}, K.P2({Co.Last.start(O, L, a) == Co.Last.start(O, L, b) : List<&2, Nt.Home>}, {Co.Last.odd(O, L, a) == Co.Last.odd(O, L, b) : List<&2, Nt.Home>}))))

def alike.changed(-O: Data, -L: Data, -js: List<&2, Name()>, la: Co.Last<O, L>) -> Alike(O, L, Co.Last.changed(O, L, js, la), la):
  match la:
    case Co.Last{_, _, _, _, _, _}:
      ({==}, ({==}, ({==}, ({==}, {==}))))

def alike.trans(-O: Data, -L: Data, -a: Co.Last<O, L>, -b: Co.Last<O, L>, -c: Co.Last<O, L>, p: Alike(O, L, a, b), q: Alike(O, L, b, c)) -> Alike(O, L, a, c):
  (p1, r1) = p
  (p2, r2) = r1
  (p3, r3) = r2
  (p4, p5) = r3
  (q1, s1) = q
  (q2, s2) = s1
  (q3, s3) = s2
  (q4, q5) = s3
  (Equal.trans(L, Co.Last.linked(O, L, a), Co.Last.linked(O, L, b), Co.Last.linked(O, L, c), p1, q1), (Equal.trans(Hm.Homes<Wk.Seen<O>>, Co.Last.homes(O, L, a), Co.Last.homes(O, L, b), Co.Last.homes(O, L, c), p2, q2),
    (Equal.trans(Nat, Co.Last.rank(O, L, a), Co.Last.rank(O, L, b), Co.Last.rank(O, L, c), p3, q3), (Equal.trans(List<&2, Nt.Home>, Co.Last.start(O, L, a), Co.Last.start(O, L, b), Co.Last.start(O, L, c), p4, q4),
      Equal.trans(List<&2, Nt.Home>, Co.Last.odd(O, L, a), Co.Last.odd(O, L, b), Co.Last.odd(O, L, c), p5, q5)))))

def quiet.changed(-O: Data, -L: Data, +js: List<&2, Name()>, la: Co.Last<O, L>, +k: Name(), h: {Co.Picked.has(Co.Last.changes(O, L, Co.Last.changed(O, L, js, la)), k) == False{} : Bool}) -> {Co.Picked.has(Co.Last.changes(O, L, la), k) == False{} : Bool}:
  match la:
    case Co.Last{_, _, _, _, _, +ch}:
      adds.quiet(js, ch, k, h)

# b is a with some defs marked, twice
def Moved(-O: Data, -L: Data, -b: Co.Last<O, L>, -a: Co.Last<O, L>) -> Data:
  Sigma<&2, &2, List<&2, Name()>, js => Sigma<&2, &2, List<&2, Name()>, ks => {b == Co.Last.changed(O, L, ks, Co.Last.changed(O, L, js, a)) : Co.Last<O, L>}>>

def renewed(-R: Data, -O: Data, -L: Data, +js: List<&2, Name()>, +r: Co.Ifaces, +st: Co.Engine<R, O, L>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +fs: Co.Facts, +fd: Bool) -> Moved(O, L, Co.Engine.last(R, O, L, Co.Engine.renew(R, O, L, js, r, st, ds, sg, fs, fd)), Co.Engine.last(R, O, L, st)):
  (js, (Co.Picked.names(Co.Users.all(Co.Ifaces.changed(r), Co.Engine.users(R, O, L, st), Co.Picked.empty())), {==}))

def moved.of(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, +js: List<&2, Name()>, +ss: Co.Picked, +st: Co.Engine<TR, TO, TL>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +fs: Co.Facts, +fd: Bool) -> Moved(TO, TL, Co.Engine.last(TR, TO, TL, Co.Engine.move.of(~lim, TR, TO, TL, js, ss, st, ds, sg, fs, fd)), Co.Engine.last(TR, TO, TL, st)):
  renewed(TR, TO, TL, js, Co.Ifaces.redo(~lim, js, Co.Engine.defs(TR, TO, TL, st), ds, fd, Nt.Bool.is_eq(fd, Bd.Known.found(Co.Engine.known(TR, TO, TL, st))), sg, ss, Co.Ifaces{Bd.Known.ifaces(Co.Engine.known(TR, TO, TL, st)), Nil{}}), st, ds, sg, fs, fd)

def moved(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>) -> Moved(TO, TL, Co.Engine.last(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st)), Co.Engine.last(TR, TO, TL, st)):
  +r = Co.Diff.of(Mv.Move.names(TR, TO, TL, m, st), Co.Engine.defs(TR, TO, TL, st), Bd.Known.sigs(Co.Engine.known(TR, TO, TL, st)), Mv.Move.defs(TR, TO, TL, m, st), Mv.Move.sigs(TR, TO, TL, m, st), Co.Diff{Co.Picked.empty(), Co.Picked.empty()})
  +ts = Mv.Move.types(TR, TO, TL, m, st)
  +a = Co.Facts.move(Co.Types.same(Mv.Move.names(TR, TO, TL, m, st), Co.Engine.types(TR, TO, TL, st), ts), Mv.Move.names(TR, TO, TL, m, st), ts, Bd.Known.found(Co.Engine.known(TR, TO, TL, st)), Co.Facts.kept(Co.Engine.facts(TR, TO, TL, st)))
  moved.of(~lim, ~TR, ~TO, ~TL, Co.Redo(Nt.Bool.is_eq(Co.Answer.fd(a), Bd.Known.found(Co.Engine.known(TR, TO, TL, st))), Co.Again(r, Co.Engine.defs(TR, TO, TL, st), Co.Engine.users(TR, TO, TL, st), Co.Engine.lookers(TR, TO, TL, st)), Co.Engine.defs(TR, TO, TL, st), Mv.Move.defs(TR, TO, TL, m, st)), Co.Diff.sigs(r), st, Mv.Move.defs(TR, TO, TL, m, st), Mv.Move.sigs(TR, TO, TL, m, st), Co.Facts{ts, Co.Answer.kept(a)}, Co.Answer.fd(a))

def moved.alike(-O: Data, -L: Data, -b: Co.Last<O, L>, +a: Co.Last<O, L>, h: Moved(O, L, b, a)) -> Alike(O, L, b, a):
  (+js, r) = h
  (+ks, e) = r
  %Equal.sym(Co.Last<O, L>, b, Co.Last.changed(O, L, ks, Co.Last.changed(O, L, js, a)), e) : Alike(O, L, _, a)
  alike.trans(O, L, Co.Last.changed(O, L, ks, Co.Last.changed(O, L, js, a)), Co.Last.changed(O, L, js, a), a, alike.changed(O, L, ks, Co.Last.changed(O, L, js, a)), alike.changed(O, L, js, a))

def moved.quiet(-O: Data, -L: Data, -b: Co.Last<O, L>, +a: Co.Last<O, L>, +k: Name(), h: Moved(O, L, b, a), g: {Co.Picked.has(Co.Last.changes(O, L, b), k) == False{} : Bool}) -> {Co.Picked.has(Co.Last.changes(O, L, a), k) == False{} : Bool}:
  (+js, r) = h
  (+ks, e) = r
  quiet.changed(O, L, js, a, k, quiet.changed(O, L, ks, Co.Last.changed(O, L, js, a), k, (%e : {Co.Picked.has(Co.Last.changes(O, L, _), k) == False{} : Bool}; g)))

# the marks are a set that adds has made
def changed.good(-O: Data, -L: Data, +js: List<&2, Name()>, la: Co.Last<O, L>, g: St.Good(Co.Last.changes(O, L, la))) -> St.Good(Co.Last.changes(O, L, Co.Last.changed(O, L, js, la))):
  match la:
    case Co.Last{_, _, _, _, _, +ch}:
      St.adds.good(js, ch, g)

def moved.good(-O: Data, -L: Data, -b: Co.Last<O, L>, +a: Co.Last<O, L>, h: Moved(O, L, b, a), g: St.Good(Co.Last.changes(O, L, a))) -> St.Good(Co.Last.changes(O, L, b)):
  (+js, r) = h
  (+ks, e) = r
  %Equal.sym(Co.Last<O, L>, b, Co.Last.changed(O, L, ks, Co.Last.changed(O, L, js, a)), e) : St.Good(Co.Last.changes(O, L, _))
  changed.good(O, L, ks, Co.Last.changed(O, L, js, a), changed.good(O, L, js, a, g))

# One home
# --------

# what Stays says, by its parts
def Held(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +i: Nt.Home, +o: TO, +hs: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, b: Bool, +st: Co.Engine<TR, TO, TL>) -> Data:
  K.P2({Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, hs)) == Some{o} : Maybe<&2, TO>}, K.P2({Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, hs), i, hs, ss) == True{} : Bool}, La.Unless(b, K.P2({Co.Engine.object(TR, TO, TL, i, st) == Some{o} : Maybe<&2, TO>}, {Co.Homes.are_there(TO, hom(o), hs, Co.Engine.defs(TR, TO, TL, st)) == True{} : Bool}))))

def unless.get(b: Bool, -p: Data, e: {b == False{} : Bool}, h: La.Unless(b, p)) -> p:
  match b:
    case True{}:
      K.ft(p, e)
    case False{}:
      h

# the defs that a home had no def for: they are the same, or there are none now
def free.if(b: Bool, c: Bool, -d: Bool, h: {Bool.or(b, c) == True{} : Bool}, f: La.Unless(Bool.not(c), {d == True{} : Bool})) -> {Bool.or(b, d) == True{} : Bool}:
  match b c:
    case True{} _:
      {==}
    case False{} True{}:
      f
    case False{} False{}:
      K.ff({d == True{} : Bool}, h)

def there(-O: Data, js: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Bk.Def>, h: {Co.Homes.are_there(O, js, hs, ds) == True{} : Bool}, f: La.Free(js, ds, es)) -> {Co.Homes.are_there(O, js, hs, es) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      (f1, f2) = f
      +a = Bool.or(Wk.Homes.has(Wk.Seen<O>, j, hs), Be.Home.is_free(j, ds))
      +c = Bool.or(Wk.Homes.has(Wk.Seen<O>, j, hs), Be.Home.is_free(j, es))
      +g = {h : {Bool.and(a, Co.Homes.are_there(O, rest, hs, ds)) == True{} : Bool}}
      K.and.i(c, Co.Homes.are_there(O, rest, hs, es), free.if(Wk.Homes.has(Wk.Seen<O>, j, hs), Be.Home.is_free(j, ds), Be.Home.is_free(j, es), K.and.l(a, Co.Homes.are_there(O, rest, hs, ds), g), f1), there(O, rest, hs, ds, es, K.and.r(a, Co.Homes.are_there(O, rest, hs, ds), g), f2))

# what a home has in the engine st, when the homes hs are there
def Has(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +i: Nt.Home, +o: TO, +hs: Hm.Homes<Wk.Seen<TO>>, +st: Co.Engine<TR, TO, TL>) -> Data:
  K.P2({Co.Engine.object(TR, TO, TL, i, st) == Some{o} : Maybe<&2, TO>}, {Co.Homes.are_there(TO, hom(o), hs, Co.Engine.defs(TR, TO, TL, st)) == True{} : Bool})

def has.after(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +i: Nt.Home, +o: TO, +hs: Hm.Homes<Wk.Seen<TO>>, +st: Co.Engine<TR, TO, TL>, +su: Co.Engine<TR, TO, TL>, q: K.P2({Co.Engine.object(TR, TO, TL, i, su) == Some{o} : Maybe<&2, TO>}, La.Free(hom(o), Co.Engine.defs(TR, TO, TL, st), Co.Engine.defs(TR, TO, TL, su))),
  t: {Co.Homes.are_there(TO, hom(o), hs, Co.Engine.defs(TR, TO, TL, st)) == True{} : Bool}) -> Has(~TR, ~TO, ~TL, ~hom, i, o, hs, su):
  (a, f) = q
  (a, there(TO, hom(o), hs, Co.Engine.defs(TR, TO, TL, st), Co.Engine.defs(TR, TO, TL, su), t, f))

# the engine before the move m, and after it
def Old(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL)) -> Co.Engine<TR, TO, TL>:
  Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)

def New(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +m: Mv.Move) -> Co.Engine<TR, TO, TL>:
  Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.move{m}, h}, n)

# a home whose def has no mark now keeps its object
def has.kept(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +m: Mv.Move, +i: Nt.Home, +o: TO, +hs: Hm.Homes<Wk.Seen<TO>>, +quiet: {Co.Picked.has(Co.Last.changes(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m))), Be.Home.name(i)) == False{} : Bool}, g: Has(~TR, ~TO, ~TL, ~hom, i, o, hs, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))) -> Has(~TR, ~TO, ~TL, ~hom, i, o, hs, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)):
  (+has, t) = g
  has.after(~TR, ~TO, ~TL, ~hom, i, o, hs, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h), New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m), La.a_quiet_def_stays(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m, i, o, has, quiet), t)

def last.moved(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +m: Mv.Move) -> Moved(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)), Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))):
  moved(~lim, ~TR, ~TO, ~TL, m, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))

# b: whether the def of the home has a mark after the move
def third(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, b: Bool, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +m: Mv.Move, +i: Nt.Home, +o: TO, +hs: Hm.Homes<Wk.Seen<TO>>, +e: {Co.Picked.has(Co.Last.changes(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m))), Be.Home.name(i)) == b : Bool},
  g: La.Unless(Co.Picked.has(Co.Last.changes(TO, TL, Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))), Be.Home.name(i)), Has(~TR, ~TO, ~TL, ~hom, i, o, hs, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h)))) -> La.Unless(b, Has(~TR, ~TO, ~TL, ~hom, i, o, hs, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m))):
  match b:
    case True{}:
      Unit{}
    case False{}:
      has.kept(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m, i, o, hs, e, unless.get(Co.Picked.has(Co.Last.changes(TO, TL, Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))), Be.Home.name(i)), Has(~TR, ~TO, ~TL, ~hom, i, o, hs, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h)), moved.quiet(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)), Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h)), Be.Home.name(i), last.moved(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m), e), g))

# All homes
# ---------

def held(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +m: Mv.Move, +i: Nt.Home, +o: TO, +hs: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, g: Held(~TR, ~TO, ~TL, ~hom, ~nam, i, o, hs, ss, Co.Picked.has(Co.Last.changes(TO, TL, Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))), Be.Home.name(i)), Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))) ->
  Held(~TR, ~TO, ~TL, ~hom, ~nam, i, o, hs, ss, Co.Picked.has(Co.Last.changes(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m))), Be.Home.name(i)), New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)):
  (a, r) = g
  (b, c) = r
  (a, (b, third(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Picked.has(Co.Last.changes(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m))), Be.Home.name(i)), n, h, m, i, o, hs, {==}, c)))

def stays(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +m: Mv.Move, +i: Nt.Home, +o: TO, a: Alike(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)), Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))), g: La.Stays(~TR, ~TO, ~TL, ~hom, ~nam, i, o, Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h)), Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))) -> La.Stays(~TR, ~TO, ~TL, ~hom, ~nam, i, o, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)), New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)):
  (_, r1) = a
  (eh, r2) = r1
  (_, r3) = r2
  (es, _) = r3
  +la = Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))
  +lb = Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m))
  +b = Co.Picked.has(Co.Last.changes(TO, TL, lb), Be.Home.name(i))
  %Equal.sym(Hm.Homes<Wk.Seen<TO>>, Co.Last.homes(TO, TL, lb), Co.Last.homes(TO, TL, la), eh) : Held(~TR, ~TO, ~TL, ~hom, ~nam, i, o, _, Co.Last.start(TO, TL, lb), b, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m))
  %Equal.sym(List<&2, Nt.Home>, Co.Last.start(TO, TL, lb), Co.Last.start(TO, TL, la), es) : Held(~TR, ~TO, ~TL, ~hom, ~nam, i, o, Co.Last.homes(TO, TL, la), _, b, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m))
  held(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, n, h, m, i, o, Co.Last.homes(TO, TL, la), Co.Last.start(TO, TL, la), g)

def stay(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, g: G.Reg(TO), +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +m: Mv.Move, +a: Alike(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)), Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))), s: La.Stay(~TR, ~TO, ~TL, ~hom, ~nam, g, Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h)), Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))) -> La.Stay(~TR, ~TO, ~TL, ~hom, ~nam, g, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)), New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (x, y) = s
      (stays(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, n, h, m, i, o, a, x), stay(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, rest, n, h, m, a, y))

# Turns
# -----

def kept(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, ts: Tn.Turns(TR, TO), +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +m: Mv.Move, +a: Alike(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)), Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))), k: La.Kept.in(~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ts, Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h)), Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h), Op.Seed.runtime(TR, n))) -> La.Kept.in(~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ts, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)), New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m), Op.Seed.runtime(TR, n)):
  match ts:
    case Nil{}:
      (_, r1) = a
      (_, r2) = r1
      (er, _) = r2
      Equal.trans(Nat, Co.Last.rank(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m))), Co.Last.rank(TO, TL, Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))), 0n, er, k)
    case Con{+t, +rest}:
      (el, r1) = a
      (eh, r2) = r1
      (_, r3) = r2
      (es, eo) = r3
      (k1, q1) = k
      (k2, q2) = q1
      (kt, qt) = q2
      (k3, q3) = qt
      (k4, q4) = q3
      (kg, q5) = q4
      (k5, k6) = q5
      +ts0 = {Con{t, rest} : Tn.Turns(TR, TO)}
      +la = Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))
      +lb = Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m))
      (Equal.trans(TL, Co.Last.linked(TO, TL, lb), Co.Last.linked(TO, TL, la), Tt.Linked(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, ts0, Op.Seed.runtime(TR, n)), el, k1), (k2, (kt,
        (Equal.trans(List<&2, Nt.Home>, Co.Last.odd(TO, TL, lb), Co.Last.odd(TO, TL, la), Tt.Odd(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, ts0, Op.Seed.runtime(TR, n)), eo, k3), (Equal.trans(List<&2, Nt.Home>, Co.Last.start(TO, TL, lb), Co.Last.start(TO, TL, la), sth(Tn.Turn.runtime(TR, TO, t)), es, k4),
          (moved.good(TO, TL, lb, la, last.moved(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m), kg), ((%Equal.sym(Hm.Homes<Wk.Seen<TO>>, Co.Last.homes(TO, TL, lb), Co.Last.homes(TO, TL, la), eh) : La.Table(TO, _, Tn.Turns.homes(TR, TO, ts0)); k5), stay(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, Tn.Turns.homes(TR, TO, ts0), n, h, m, a, k6))))))))

def La.a_move_keeps_the_turns(lim, TR, TO, TL, P, mk, hom, nam, sth, str, emp, lnk, n, h, m, ts, k):
  kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ts, n, h, m, moved.alike(TO, TL, Co.Engine.last(TR, TO, TL, New(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)), Co.Engine.last(TR, TO, TL, Old(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h)), last.moved(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m)), k)
