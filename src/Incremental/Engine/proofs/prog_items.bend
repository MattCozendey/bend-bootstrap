# The engine: the homes that a walk found, as a program
# =====================================================
#
# The items of a walk (Targets/Wasm/Build/proofs/walk_ok.bend) are in the order in which they came. A
# program is a list of homes in their order (num_reg.bend). Both have the same objects: get.

import Base
import ../../../Shared/proofs/word.bend as Wo
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_order.bend as Or
import ../../../Targets/shared/proofs/label_sorted.bend as Sr
import ../../../Targets/Wasm/Link/proofs/num_reg.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/shared/proofs/walk_homes.bend as H
import ../../../Targets/shared/proofs/walk_step.bend as S
import ../../../Targets/Wasm/Build/proofs/walk_book.bend as Wb
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/parts.bend as Pt
import ../core.bend as Co
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/homes.bend as Hm

# The program of some items
# -------------------------

def Reg(qs: List<&2, H.Item<Ob.Obj>>) -> G.Reg():
  match qs:
    case Nil{}:
      Nil{}
    case Con{H.Item{+s, +k, +v}, rest}:
      G.Reg.set(Reg(rest), Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v))

def reg.is(qs: List<&2, H.Item<Ob.Obj>>) -> G.Is(Reg(qs)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      G.put.is(Some{S.Seen.obj(Ob.Obj, v)}, Reg(rest), Nt.Home.def{s, k}, reg.is(rest))

# the edits that a walk makes give this program
def reg.edits(qs: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Nb.Part>) -> {G.Reg.edits(Nb.Parts.edits(Wb.Items.parts(qs, r)), Nil{}) == G.Reg.edits(Nb.Parts.edits(r), Reg(qs)) : G.Reg()}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      reg.edits(rest, Con{Pt.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)}, r})

# Two homes
# ---------

def home.ne(+i: Nt.Home, +h: Nt.Home, +e: {Nt.Home.is_eq(i, h) == False{} : Bool}) -> {Cmp.is_eq(Hm.Home.cmp(h, i)) == False{} : Bool}:
  E.not.by(Cmp.is_eq(Hm.Home.cmp(h, i)), x =>
    (%Same.home.refl(i) : {_ == False{} : Bool};
     (%Or.home.eq(h, i, Wo.is_eq.cmp(Hm.Home.cmp(h, i), x)) : {Nt.Home.is_eq(i, _) == False{} : Bool}; e)))

def home.ne.l(+i: Nt.Home, +h: Nt.Home, +e: {Nt.Home.is_eq(i, h) == False{} : Bool}) -> {Cmp.is_eq(Hm.Home.cmp(i, h)) == False{} : Bool}:
  E.not.by(Cmp.is_eq(Hm.Home.cmp(i, h)), x =>
    (%Same.home.refl(i) : {_ == False{} : Bool};
     (%Equal.sym(Nt.Home, i, h, Or.home.eq(i, h, Wo.is_eq.cmp(Hm.Home.cmp(i, h), x))) : {Nt.Home.is_eq(i, _) == False{} : Bool}; e)))

# Objects
# -------

def obj.some(v: Wk.Seen<Ob.Obj>) -> {Some{S.Seen.obj(Ob.Obj, v)} == Wk.Seen.obj(Ob.Obj, Some{v}) : G.Obj()}:
  match v:
    case Wk.Seen{_, _, _}:
      {==}

def get.if(hit: Bool, +i: Nt.Home, +h: Nt.Home, +v: Wk.Seen<Ob.Obj>, +x: G.Obj(), +m: Maybe<&2, Wk.Seen<Ob.Obj>>, +e: {Nt.Home.is_eq(i, h) == hit : Bool}, ih: {x == Wk.Seen.obj(Ob.Obj, m) : G.Obj()}) ->
  {Sr.At(Ob.Obj, Hm.Home.cmp(h, i), Some{S.Seen.obj(Ob.Obj, v)}, x) == Wk.Seen.obj(Ob.Obj, H.Items.find.if(Ob.Obj, hit, v, u => m)) : G.Obj()}:
  match hit:
    case True{}:
      %Same.home.eq(i, h, e) : {Sr.At(Ob.Obj, Hm.Home.cmp(_, i), Some{S.Seen.obj(Ob.Obj, v)}, x) == Wk.Seen.obj(Ob.Obj, Some{v}) : G.Obj()}
      %Equal.sym(Cmp, Hm.Home.cmp(i, i), EQ{}, Or.home.refl(i)) : {Sr.At(Ob.Obj, _, Some{S.Seen.obj(Ob.Obj, v)}, x) == Wk.Seen.obj(Ob.Obj, Some{v}) : G.Obj()}
      obj.some(v)
    case False{}:
      %Equal.sym(G.Obj(), Sr.At(Ob.Obj, Hm.Home.cmp(h, i), Some{S.Seen.obj(Ob.Obj, v)}, x), x, E.at.no(Ob.Obj, Hm.Home.cmp(h, i), Some{S.Seen.obj(Ob.Obj, v)}, x, home.ne(i, h, e))) : {_ == Wk.Seen.obj(Ob.Obj, m) : G.Obj()}
      ih

# FACT: the program has the object of each item, and no other home
def get(qs: List<&2, H.Item<Ob.Obj>>, +h: Nt.Home) -> {G.Get(Reg(qs), h) == Wk.Seen.obj(Ob.Obj, H.Items.find(Ob.Obj, qs, h)) : G.Obj()}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      +i = {Nt.Home.def{s, k} : Nt.Home}
      Equal.trans(G.Obj(), G.Get(G.Reg.set(Reg(rest), i, S.Seen.obj(Ob.Obj, v)), h), Sr.At(Ob.Obj, Hm.Home.cmp(h, i), Some{S.Seen.obj(Ob.Obj, v)}, G.Get(Reg(rest), h)), Wk.Seen.obj(Ob.Obj, H.Items.find.if(Ob.Obj, Nt.Home.is_eq(i, h), v, u => H.Items.find(Ob.Obj, rest, h))),
        G.get.set(Reg(rest), i, S.Seen.obj(Ob.Obj, v), h),
        get.if(Nt.Home.is_eq(i, h), i, h, v, G.Get(Reg(rest), h), H.Items.find(Ob.Obj, rest, h), {==}, get(rest, h)))

# The edits are fair
# ------------------

def none.hit(-O: Data, hit: Bool, -v: Wk.Seen<O>, -m: Maybe<&2, Wk.Seen<O>>, e: {H.Items.find.if(O, hit, v, u => m) == None{} : Maybe<&2, Wk.Seen<O>>}) -> {hit == False{} : Bool}:
  match hit:
    case True{}:
      S.none.some(O, {True{} == False{} : Bool}, v, Equal.sym(Maybe<&2, Wk.Seen<O>>, Some{v}, None{}, e))
    case False{}:
      {==}

def none.rest(-O: Data, hit: Bool, -v: Wk.Seen<O>, -m: Maybe<&2, Wk.Seen<O>>, e: {H.Items.find.if(O, hit, v, u => m) == None{} : Maybe<&2, Wk.Seen<O>>}) -> {m == None{} : Maybe<&2, Wk.Seen<O>>}:
  match hit:
    case True{}:
      S.none.some(O, {m == None{} : Maybe<&2, Wk.Seen<O>>}, v, Equal.sym(Maybe<&2, Wk.Seen<O>>, Some{v}, None{}, e))
    case False{}:
      e

# no part of r is of the home of an item
def Apart(qs: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Nb.Part>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2({E.Edited(Nb.Parts.edits(r), Nt.Home.def{s, k}) == None{} : E.Edit()}, Apart(rest, r))

def apart.none(ms: List<&2, H.Item<Ob.Obj>>) -> Apart(ms, Nil{}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{_, _, _}, rest}:
      ({==}, apart.none(rest))

def skip.edit(b: Bool, -e: Be.Edit<Ob.Obj>, -r: E.Edit(), h: {b == False{} : Bool}, x: {r == None{} : E.Edit()}) -> {E.Edited.if(b, e, r) == None{} : E.Edit()}:
  match b:
    case True{}:
      K.ft({E.Edited.if(True{}, e, r) == None{} : E.Edit()}, h)
    case False{}:
      x

def apart.con(ms: List<&2, H.Item<Ob.Obj>>, +i: Nt.Home, +o: Ob.Obj, +r: List<&2, Nb.Part>, a: Apart(ms, r), +n: {H.Items.find(Ob.Obj, ms, i) == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>}) -> Apart(ms, Con{Pt.Part{i, o}, r}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+t, +j, +w}, +rest}:
      (x, y) = a
      +g = {Nt.Home.def{t, j} : Nt.Home}
      (skip.edit(Cmp.is_eq(Hm.Home.cmp(g, i)), Be.Edit{i, None{}, Some{o}}, E.Edited(Nb.Parts.edits(r), g), home.ne.l(g, i, none.hit(Ob.Obj, Nt.Home.is_eq(g, i), w, H.Items.find(Ob.Obj, rest, i), n)), x),
        apart.con(rest, i, o, r, y, none.rest(Ob.Obj, Nt.Home.is_eq(g, i), w, H.Items.find(Ob.Obj, rest, i), n)))

def fair.parts(qs: List<&2, H.Item<Ob.Obj>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, +r: List<&2, Nb.Part>, ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, obj), a: Apart(qs, r), f: E.Fair(Nb.Parts.edits(r), Nil{})) -> E.Fair(Nb.Parts.edits(Wb.Items.parts(qs, r)), Nil{}):
  match qs:
    case Nil{}:
      f
    case Con{H.Item{+s, +k, +v}, +rest}:
      (_, (n, (_, (_, o)))) = ok
      (x, y) = a
      +p = {Pt.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)} : Nb.Part}
      fair.parts(rest, ss, obj, Con{p, r}, o, apart.con(rest, Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v), r, y, n), ({==}, ({==}, (x, f))))

# FACT: each home of a walk is new, and it is there once
def fair(+qs: List<&2, H.Item<Ob.Obj>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, obj)) -> E.Fair(Nb.Parts.edits(Wb.Items.parts(qs, Nil{})), Nil{}):
  fair.parts(qs, ss, obj, Nil{}, ok, apart.none(qs), Unit{})

# Homes of the program
# --------------------

# each part of gs is what one finds in g
def Gets(gs: G.Reg(), +g: G.Reg()) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Pt.Part{h, o}, rest}:
      K.P2({G.Get(g, h) == Some{o} : G.Obj()}, Gets(rest, g))

def part.refl(+a: Nb.Part) -> {G.cmp(a, a) == EQ{} : Cmp}:
  Or.home.refl(G.home(a))

def find.key(g: G.Reg(), +h: Nt.Home, +o: Ob.Obj) -> {Lb.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)) == Lb.Sorted.find(~Nb.Part, ~G.cmp, g, Pt.Part{h, o}) : Maybe<&2, Nb.Part>}:
  match g:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      %find.key(rest, h, o) : {Lb.Sorted.find(~Nb.Part, ~G.cmp, Con{p, rest}, G.Key(h)) == Lb.Sorted.find.if(Nb.Part, Hm.Home.cmp(h, G.home(p)), p, u => _) : Maybe<&2, Nb.Part>}
      {==}

def gets.of(gs: G.Reg(), +g: G.Reg(), a: Sr.All(Nb.Part, gs, x => Sr.Has(~Nb.Part, ~G.cmp, g, x))) -> Gets(gs, g):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+h, +o}, +rest}:
      (x, y) = a
      (Equal.cong(Maybe<&2, Nb.Part>, G.Obj(), m => G.Its(m), Lb.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)), Some{Pt.Part{h, o}},
         Equal.trans(Maybe<&2, Nb.Part>, Lb.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)), Lb.Sorted.find(~Nb.Part, ~G.cmp, g, Pt.Part{h, o}), Some{Pt.Part{h, o}}, find.key(g, h, o), x)),
        gets.of(rest, g, y))

def gets(+qs: List<&2, H.Item<Ob.Obj>>) -> Gets(Reg(qs), Reg(qs)):
  gets.of(Reg(qs), Reg(qs), Sr.self.all(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, ~part.refl, Reg(qs), reg.is(qs)))
