# The engine: the homes that a walk found, as a program
# =====================================================
#
# The items of a walk (Targets/Wasm/Build/proofs/walk_ok.bend) are in the order in which they came. A
# program is a list of homes in their order (num_reg.bend). Both have the same objects: get.

import Base
import ../../../Shared/proofs/word.bend as Wo
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/home_order.bend as Or
import ../../../Targets/shared/proofs/label_sorted.bend as Sr
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/shared/proofs/walk_homes.bend as H
import ../../../Targets/shared/proofs/walk_step.bend as S
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/turns.bend as Tu

# The program of some items
# -------------------------

def Reg(-TO: Data, qs: List<&2, H.Item<TO>>) -> G.Reg(TO):
  match qs:
    case Nil{}:
      Nil{}
    case Con{H.Item{+s, +k, +v}, rest}:
      G.Reg.set(TO, Reg(TO, rest), Nt.Home.def{s, k}, S.Seen.obj(TO, v))

def reg.is(-TO: Data, qs: List<&2, H.Item<TO>>) -> G.Is(TO, Reg(TO, qs)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      G.put.is(TO, Some{S.Seen.obj(TO, v)}, Reg(TO, rest), Nt.Home.def{s, k}, reg.is(TO, rest))

# the edits that a walk with the items qs makes, the oldest first, then r
def Items.edits(-O: Data, qs: List<&2, H.Item<O>>, r: List<&2, Be.Edit<O>>) -> List<&2, Be.Edit<O>>:
  match qs:
    case Nil{}:
      r
    case Con{H.Item{s, k, v}, rest}:
      Items.edits(O, rest, Con{Be.Edit{Nt.Home.def{s, k}, None{}, Some{S.Seen.obj(O, v)}}, r})

# they give this program
def reg.edits(-TO: Data, qs: List<&2, H.Item<TO>>, +r: List<&2, Be.Edit<TO>>) -> {G.Reg.edits(TO, Items.edits(TO, qs, r), Nil{}) == G.Reg.edits(TO, r, Reg(TO, qs)) : G.Reg(TO)}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      reg.edits(TO, rest, Con{Be.Edit{Nt.Home.def{s, k}, None{}, Some{S.Seen.obj(TO, v)}}, r})

# Two homes
# ---------

def home.ne(+i: Nt.Home, +h: Nt.Home, +e: {Nt.Home.is_eq(i, h) == False{} : Bool}) -> {Cmp.is_eq(Hm.Home.cmp(h, i)) == False{} : Bool}:
  G.not.by(Cmp.is_eq(Hm.Home.cmp(h, i)), x =>
    (%Same.home.refl(i) : {_ == False{} : Bool};
     (%Or.home.eq(h, i, Wo.is_eq.cmp(Hm.Home.cmp(h, i), x)) : {Nt.Home.is_eq(i, _) == False{} : Bool}; e)))

def home.ne.l(+i: Nt.Home, +h: Nt.Home, +e: {Nt.Home.is_eq(i, h) == False{} : Bool}) -> {Cmp.is_eq(Hm.Home.cmp(i, h)) == False{} : Bool}:
  G.not.by(Cmp.is_eq(Hm.Home.cmp(i, h)), x =>
    (%Same.home.refl(i) : {_ == False{} : Bool};
     (%Equal.sym(Nt.Home, i, h, Or.home.eq(i, h, Wo.is_eq.cmp(Hm.Home.cmp(i, h), x))) : {Nt.Home.is_eq(i, _) == False{} : Bool}; e)))

# Objects
# -------

def obj.some(-TO: Data, v: Wk.Seen<TO>) -> {Some{S.Seen.obj(TO, v)} == Wk.Seen.obj(TO, Some{v}) : Maybe<&2, TO>}:
  match v:
    case Wk.Seen{_, _, _}:
      {==}

def get.if(-TO: Data, hit: Bool, +i: Nt.Home, +h: Nt.Home, +v: Wk.Seen<TO>, +x: Maybe<&2, TO>, +m: Maybe<&2, Wk.Seen<TO>>, +e: {Nt.Home.is_eq(i, h) == hit : Bool}, ih: {x == Wk.Seen.obj(TO, m) : Maybe<&2, TO>}) ->
  {Sr.At(TO, Hm.Home.cmp(h, i), Some{S.Seen.obj(TO, v)}, x) == Wk.Seen.obj(TO, H.Items.find.if(TO, hit, v, u => m)) : Maybe<&2, TO>}:
  match hit:
    case True{}:
      %Same.home.eq(i, h, e) : {Sr.At(TO, Hm.Home.cmp(_, i), Some{S.Seen.obj(TO, v)}, x) == Wk.Seen.obj(TO, Some{v}) : Maybe<&2, TO>}
      %Equal.sym(Cmp, Hm.Home.cmp(i, i), EQ{}, Or.home.refl(i)) : {Sr.At(TO, _, Some{S.Seen.obj(TO, v)}, x) == Wk.Seen.obj(TO, Some{v}) : Maybe<&2, TO>}
      obj.some(TO, v)
    case False{}:
      %Equal.sym(Maybe<&2, TO>, Sr.At(TO, Hm.Home.cmp(h, i), Some{S.Seen.obj(TO, v)}, x), x, G.at.no(TO, Hm.Home.cmp(h, i), Some{S.Seen.obj(TO, v)}, x, home.ne(i, h, e))) : {_ == Wk.Seen.obj(TO, m) : Maybe<&2, TO>}
      ih

# FACT: the program has the object of each item, and no other home
def get(-TO: Data, qs: List<&2, H.Item<TO>>, +h: Nt.Home) -> {G.Get(TO, Reg(TO, qs), h) == Wk.Seen.obj(TO, H.Items.find(TO, qs, h)) : Maybe<&2, TO>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      +i = {Nt.Home.def{s, k} : Nt.Home}
      Equal.trans(Maybe<&2, TO>, G.Get(TO, G.Reg.set(TO, Reg(TO, rest), i, S.Seen.obj(TO, v)), h), Sr.At(TO, Hm.Home.cmp(h, i), Some{S.Seen.obj(TO, v)}, G.Get(TO, Reg(TO, rest), h)), Wk.Seen.obj(TO, H.Items.find.if(TO, Nt.Home.is_eq(i, h), v, u => H.Items.find(TO, rest, h))),
        G.get.set(TO, Reg(TO, rest), i, S.Seen.obj(TO, v), h),
        get.if(TO, Nt.Home.is_eq(i, h), i, h, v, G.Get(TO, Reg(TO, rest), h), H.Items.find(TO, rest, h), {==}, get(TO, rest, h)))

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

# no edit of r is of the home of an item
def Apart(-TO: Data, qs: List<&2, H.Item<TO>>, +r: List<&2, Be.Edit<TO>>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2({Tu.Edited(TO, r, Nt.Home.def{s, k}) == None{} : Maybe<&2, Be.Edit<TO>>}, Apart(TO, rest, r))

def apart.none(-TO: Data, ms: List<&2, H.Item<TO>>) -> Apart(TO, ms, Nil{}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{_, _, _}, rest}:
      ({==}, apart.none(TO, rest))

def skip.edit(-TO: Data, b: Bool, -e: Be.Edit<TO>, -r: Maybe<&2, Be.Edit<TO>>, h: {b == False{} : Bool}, x: {r == None{} : Maybe<&2, Be.Edit<TO>>}) -> {Tu.Edited.if(TO, b, e, r) == None{} : Maybe<&2, Be.Edit<TO>>}:
  match b:
    case True{}:
      K.ft({Tu.Edited.if(TO, True{}, e, r) == None{} : Maybe<&2, Be.Edit<TO>>}, h)
    case False{}:
      x

def apart.con(-TO: Data, ms: List<&2, H.Item<TO>>, +i: Nt.Home, +o: TO, +r: List<&2, Be.Edit<TO>>, a: Apart(TO, ms, r), +n: {H.Items.find(TO, ms, i) == None{} : Maybe<&2, Wk.Seen<TO>>}) -> Apart(TO, ms, Con{Be.Edit{i, None{}, Some{o}}, r}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+t, +j, +w}, +rest}:
      (x, y) = a
      +g = {Nt.Home.def{t, j} : Nt.Home}
      (skip.edit(TO, Cmp.is_eq(Hm.Home.cmp(g, i)), Be.Edit{i, None{}, Some{o}}, Tu.Edited(TO, r, g), home.ne.l(g, i, none.hit(TO, Nt.Home.is_eq(g, i), w, H.Items.find(TO, rest, i), n)), x),
        apart.con(TO, rest, i, o, r, y, none.rest(TO, Nt.Home.is_eq(g, i), w, H.Items.find(TO, rest, i), n)))

def fair.parts(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, qs: List<&2, H.Item<TO>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, TO>, +r: List<&2, Be.Edit<TO>>, ok: S.Items.ok(TO, hom, qs, ss, obj), a: Apart(TO, qs, r), f: Tu.Fair(TO, r, Nil{})) -> Tu.Fair(TO, Items.edits(TO, qs, r), Nil{}):
  match qs:
    case Nil{}:
      f
    case Con{H.Item{+s, +k, +v}, +rest}:
      (_, (n, (_, (_, o)))) = ok
      (x, y) = a
      +p = {Be.Edit{Nt.Home.def{s, k}, None{}, Some{S.Seen.obj(TO, v)}} : Be.Edit<TO>}
      fair.parts(~TO, ~hom, rest, ss, obj, Con{p, r}, o, apart.con(TO, rest, Nt.Home.def{s, k}, S.Seen.obj(TO, v), r, y, n), ({==}, ({==}, (x, f))))

# FACT: each home of a walk is new, and it is there once
def fair(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, +qs: List<&2, H.Item<TO>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, TO>, ok: S.Items.ok(TO, hom, qs, ss, obj)) -> Tu.Fair(TO, Items.edits(TO, qs, Nil{}), Nil{}):
  fair.parts(~TO, ~hom, qs, ss, obj, Nil{}, ok, apart.none(TO, qs), Unit{})

# Homes of the program
# --------------------

# each part of gs is what one finds in g
def Gets(-TO: Data, gs: G.Reg(TO), +g: G.Reg(TO)) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Pt.Part{h, o}, rest}:
      K.P2({G.Get(TO, g, h) == Some{o} : Maybe<&2, TO>}, Gets(TO, rest, g))

def gets.of(-TO: Data, gs: G.Reg(TO), +g: G.Reg(TO), a: Sr.All(Nb.Part, gs, x => G.Has(TO, g, x))) -> Gets(TO, gs, g):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+h, +o}, +rest}:
      (x, y) = a
      (G.has.get(TO, g, h, o, x), gets.of(TO, rest, g, y))

def gets(-TO: Data, +qs: List<&2, H.Item<TO>>) -> Gets(TO, Reg(TO, qs), Reg(TO, qs)):
  gets.of(TO, Reg(TO, qs), Reg(TO, qs), G.self.all(TO, Reg(TO, qs), reg.is(TO, qs)))
