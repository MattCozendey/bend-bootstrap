# The engine: the homes that a walk found, as a program
# =====================================================
#
# The items of a walk (Compiler/Wasm/Build/proofs/walk_ok.bend) are in the order in which they came. A
# program is a list of homes in their order (num_reg.bend). Both have the same objects: get.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as Or
import ../../../Compiler/Wasm/Link/proofs/num_sorted.bend as Sr
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Wasm/Build/proofs/walk_homes.bend as H
import ../../../Compiler/Wasm/Build/proofs/walk_step.bend as S
import ../../../Compiler/Wasm/Build/proofs/walk_book.bend as Wb
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# The program of some items
# -------------------------

def Reg(qs: List<&2, H.Item>) -> G.Reg():
  match qs:
    case Nil{}:
      qs
    case Con{H.Item{+s, +k, +v}, rest}:
      G.Reg.set(Reg(rest), Nt.Home.def{s, k}, S.Seen.obj(v))

def reg.is(qs: List<&2, H.Item>) -> G.Is(Reg(qs)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      G.put.is(Some{S.Seen.obj(v)}, Reg(rest), Nt.Home.def{s, k}, reg.is(rest))

# the edits that a walk makes give this program
def reg.edits(qs: List<&2, H.Item>, +r: List<&2, Nb.Part>) -> {G.Reg.edits(Nb.Parts.edits(Wb.Items.parts(qs, r)), Nil{}) == G.Reg.edits(Nb.Parts.edits(r), Reg(qs)) : G.Reg()}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      reg.edits(rest, Con{Nb.Part{Nt.Home.def{s, k}, S.Seen.obj(v)}, r})

# Objects
# -------

def obj.some(v: Bui.Seen) -> {Some{S.Seen.obj(v)} == Bui.Seen.obj(Some{v}) : G.Obj()}:
  match v:
    case Bui.Seen{_, _, _}:
      {==}

# FACT: the program has the object of each item, and no other home
def get(qs: List<&2, H.Item>, +h: Nt.Home) -> {G.Get(Reg(qs), h) == Bui.Seen.obj(H.Items.find(qs, h)) : G.Obj()}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      +i = {Nt.Home.def{s, k} : Nt.Home}
      Equal.trans(G.Obj(), G.Get(G.Reg.set(Reg(rest), i, S.Seen.obj(v)), h), Sr.At(Ob.Obj, Lk.Home.cmp(h, i), Some{S.Seen.obj(v)}, G.Get(Reg(rest), h)), Bui.Seen.obj(H.Items.find.if(Nt.Home.is_eq(i, h), v, u => H.Items.find(rest, h))),
        G.get.set(Reg(rest), i, S.Seen.obj(v), h),
        By.bool.of(Nt.Home.is_eq(i, h), hit => {Sr.At(Ob.Obj, Lk.Home.cmp(h, i), Some{S.Seen.obj(v)}, G.Get(Reg(rest), h)) == Bui.Seen.obj(H.Items.find.if(hit, v, u2 => H.Items.find(rest, h))) : G.Obj()}, +e => (%H.home.eq(i, h, e) : {Sr.At(Ob.Obj, Lk.Home.cmp(_, i), Some{S.Seen.obj(v)}, G.Get(Reg(rest), h)) == Bui.Seen.obj(Some{v}) : G.Obj()}; %Equal.sym(Cmp, Lk.Home.cmp(i, i), EQ{}, Or.home.refl(i)) : {Sr.At(Ob.Obj, _, Some{S.Seen.obj(v)}, G.Get(Reg(rest), h)) == Bui.Seen.obj(Some{v}) : G.Obj()}; obj.some(v)), +e => (%Equal.sym(G.Obj(), Sr.At(Ob.Obj, Lk.Home.cmp(h, i), Some{S.Seen.obj(v)}, G.Get(Reg(rest), h)), G.Get(Reg(rest), h), E.at.no(Ob.Obj, Lk.Home.cmp(h, i), Some{S.Seen.obj(v)}, G.Get(Reg(rest), h), E.not.by(Cmp.is_eq(Lk.Home.cmp(h, i)), x => (%H.home.refl(i) : {_ == False{} : Bool}; (%Or.home.eq(h, i, E.is.eq(Lk.Home.cmp(h, i), x)) : {Nt.Home.is_eq(i, _) == False{} : Bool}; e))))) : {_ == Bui.Seen.obj(H.Items.find(rest, h)) : G.Obj()}; get(rest, h))))

# no part of r is of the home of an item
def Apart(qs: List<&2, H.Item>, +r: List<&2, Nb.Part>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2({E.Edited(Nb.Parts.edits(r), Nt.Home.def{s, k}) == None{} : E.Edit()}, Apart(rest, r))

def apart.none(ms: List<&2, H.Item>) -> Apart(ms, Nil{}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{_, _, _}, rest}:
      ({==}, apart.none(rest))

def apart.con(ms: List<&2, H.Item>, +i: Nt.Home, +o: Ob.Obj, +r: List<&2, Nb.Part>, a: Apart(ms, r), +n: {H.Items.find(ms, i) == None{} : Maybe<&2, Bui.Seen>}) -> Apart(ms, Con{Nb.Part{i, o}, r}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+t, +j, +w}, +rest}:
      (x, y) = a
      +g = {Nt.Home.def{t, j} : Nt.Home}
      (By.bool(Cmp.is_eq(Lk.Home.cmp(g, i)), b => @h: {b == False{} : Bool} -> {E.Edited.if(b, Lk.Edit{i, None{}, Some{o}}, E.Edited(Nb.Parts.edits(r), g)) == None{} : E.Edit()}, h => K.ft({E.Edited.if(True{}, Lk.Edit{i, None{}, Some{o}}, E.Edited(Nb.Parts.edits(r), g)) == None{} : E.Edit()}, h), h => x)(E.not.by(Cmp.is_eq(Lk.Home.cmp(g, i)), x2 => (%H.home.refl(g) : {_ == False{} : Bool}; (%Equal.sym(Nt.Home, g, i, Or.home.eq(g, i, E.is.eq(Lk.Home.cmp(g, i), x2))) : {Nt.Home.is_eq(g, _) == False{} : Bool}; By.bool(Nt.Home.is_eq(g, i), hit => @e: {H.Items.find.if(hit, w, u => H.Items.find(rest, i)) == None{} : Maybe<&2, Bui.Seen>} -> {hit == False{} : Bool}, e => S.none.some({True{} == False{} : Bool}, w, Equal.sym(Maybe<&2, Bui.Seen>, Some{w}, None{}, e)), e => {==})(n))))),
        apart.con(rest, i, o, r, y, By.bool(Nt.Home.is_eq(g, i), hit2 => @e2: {H.Items.find.if(hit2, w, u => H.Items.find(rest, i)) == None{} : Maybe<&2, Bui.Seen>} -> {H.Items.find(rest, i) == None{} : Maybe<&2, Bui.Seen>}, e2 => S.none.some({H.Items.find(rest, i) == None{} : Maybe<&2, Bui.Seen>}, w, Equal.sym(Maybe<&2, Bui.Seen>, Some{w}, None{}, e2)), e2 => e2)(n)))

def fair.parts(qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, +r: List<&2, Nb.Part>, ok: S.Items.ok(qs, ss, obj), a: Apart(qs, r), f: E.Fair(Nb.Parts.edits(r), Nil{})) -> E.Fair(Nb.Parts.edits(Wb.Items.parts(qs, r)), Nil{}):
  match qs:
    case Nil{}:
      f
    case Con{H.Item{+s, +k, +v}, +rest}:
      (_, (n, (_, (_, o)))) = ok
      (x, y) = a
      +p = {Nb.Part{Nt.Home.def{s, k}, S.Seen.obj(v)} : Nb.Part}
      fair.parts(rest, ss, obj, Con{p, r}, o, apart.con(rest, Nt.Home.def{s, k}, S.Seen.obj(v), r, y, n), ({==}, ({==}, (x, f))))

# FACT: each home of a walk is new, and it is there once
def fair(+qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(qs, ss, obj)) -> E.Fair(Nb.Parts.edits(Wb.Items.parts(qs, Nil{})), Nil{}):
  fair.parts(qs, ss, obj, Nil{}, ok, apart.none(qs), Unit{})

# Homes of the program
# --------------------

# each part of gs is what one finds in g
def Gets(gs: G.Reg(), +g: G.Reg()) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nb.Part{h, o}, rest}:
      K.P2({G.Get(g, h) == Some{o} : G.Obj()}, Gets(rest, g))

def part.refl(+a: Nb.Part) -> {G.cmp(a, a) == EQ{} : Cmp}:
  Or.home.refl(G.home(a))

def find.key(g: G.Reg(), +h: Nt.Home, +o: Ob.Obj) -> {Lk.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)) == Lk.Sorted.find(~Nb.Part, ~G.cmp, g, Nb.Part{h, o}) : Maybe<&2, Nb.Part>}:
  match g:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      %find.key(rest, h, o) : {Lk.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)) == Lk.Sorted.find.if(Nb.Part, Lk.Home.cmp(h, G.home(p)), p, u => _) : Maybe<&2, Nb.Part>}
      {==}

def gets.of(gs: G.Reg(), +g: G.Reg(), a: Sr.All(Nb.Part, gs, x => Sr.Has(~Nb.Part, ~G.cmp, g, x))) -> Gets(gs, g):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+h, +o}, +rest}:
      (x, y) = a
      (Equal.cong(Maybe<&2, Nb.Part>, G.Obj(), m => G.Its(m), Lk.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)), Some{Nb.Part{h, o}},
         Equal.trans(Maybe<&2, Nb.Part>, Lk.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)), Lk.Sorted.find(~Nb.Part, ~G.cmp, g, Nb.Part{h, o}), Some{Nb.Part{h, o}}, find.key(g, h, o), x)),
        gets.of(rest, g, y))

def gets(+qs: List<&2, H.Item>) -> Gets(Reg(qs), Reg(qs)):
  gets.of(Reg(qs), Reg(qs), Sr.self.all(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, ~part.refl, Reg(qs), reg.is(qs)))
