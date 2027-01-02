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
import ../../../Compiler/Wasm/Build/proofs/walk_homes.bend as H
import ../../../Compiler/Wasm/Build/proofs/walk_step.bend as S
import ../../../Compiler/Wasm/Build/proofs/walk_book.bend as Wb
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/proofs/kit.bend as K1
import ./prog_one.bend as Sprog_o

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
      -t1 = G.Get(Reg(rest), h)
      +i = {Nt.Home.def{s, k} : Nt.Home}
      -t2 = Sr.At(Ob.Obj, Lk.Home.cmp(h, i), Some{S.Seen.obj(v)}, t1)
      %By.bool.of(Nt.Home.is_eq(i, h), hit => {t2 == Bui.Seen.obj(H.Items.find.if(hit, v, u2 => H.Items.find(rest, h))) : G.Obj()}, +e => (%H.home.eq(i, h, e) : {Sr.At(Ob.Obj, Lk.Home.cmp(_, i), Some{S.Seen.obj(v)}, t1) == Bui.Seen.obj(Some{v}) : G.Obj()}; %Equal.sym(Cmp, Lk.Home.cmp(i, i), EQ{}, Or.home.refl(i)) : {Sr.At(Ob.Obj, _, Some{S.Seen.obj(v)}, t1) == Bui.Seen.obj(Some{v}) : G.Obj()}; obj.some(v)), e => (%Equal.sym(G.Obj(), t2, t1, E.at.no(Ob.Obj, Lk.Home.cmp(h, i), Some{S.Seen.obj(v)}, t1, E.not.by(Cmp.is_eq(Lk.Home.cmp(h, i)), x => (%H.home.refl(i) : K1.No(_); (%Or.eq.cmp(h, i, x) : K1.No(Nt.Home.is_eq(i, _)); e))))) : {_ == Bui.Seen.obj(H.Items.find(rest, h)) : G.Obj()}; get(rest, h))) : {G.Get(G.Reg.set(Reg(rest), i, S.Seen.obj(v)), h) == _ : G.Obj()}
      G.get.set(Reg(rest), i, S.Seen.obj(v), h)

# no part of r is of the home of an item
def Apart(qs: List<&2, H.Item>, +r: List<&2, Nb.Part>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K1.P2({E.Edited(Nb.Parts.edits(r), Nt.Home.def{s, k}) == None{} : E.Edit()}, Apart(rest, r))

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
      -t1 = H.Items.find(rest, i)
      +g = {Nt.Home.def{t, j} : Nt.Home}
      (By.bool(Cmp.is_eq(Lk.Home.cmp(g, i)), b => @h: K1.No(b) -> {E.Edited.if(b, Lk.Edit{i, None{}, Some{o}}, E.Edited(Nb.Parts.edits(r), g)) == None{} : E.Edit()}, h => K1.ft({E.Edited.if(True{}, Lk.Edit{i, None{}, Some{o}}, E.Edited(Nb.Parts.edits(r), g)) == None{} : E.Edit()}, h), h => x)(E.not.by(Cmp.is_eq(Lk.Home.cmp(g, i)), x2 => (%H.home.refl(g) : K1.No(_); (%Equal.sym(Nt.Home, g, i, Or.eq.cmp(g, i, x2)) : K1.No(Nt.Home.is_eq(g, _)); By.bool(Nt.Home.is_eq(g, i), hit => @e: {H.Items.find.if(hit, w, u => t1) == None{} : Maybe<&2, Bui.Seen>} -> K1.No(hit), e => S.none.some(K1.No(True{}), w, Equal.sym(Maybe<&2, Bui.Seen>, Some{w}, None{}, e)), e => {==})(n))))),
        apart.con(rest, i, o, r, y, By.bool(Nt.Home.is_eq(g, i), hit2 => @e2: {H.Items.find.if(hit2, w, u => t1) == None{} : Maybe<&2, Bui.Seen>} -> {t1 == None{} : Maybe<&2, Bui.Seen>}, e2 => S.none.some({t1 == None{} : Maybe<&2, Bui.Seen>}, w, Equal.sym(Maybe<&2, Bui.Seen>, Some{w}, None{}, e2)), e2 => e2)(n)))

def fair.parts(qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, +r: List<&2, Nb.Part>, ok: S.Items.ok(qs, ss, obj), a: Apart(qs, r), f: E.Fair(Nb.Parts.edits(r), Nil{})) -> E.Fair(Nb.Parts.edits(Wb.Items.parts(qs, r)), Nil{}):
  match qs:
    case Nil{}:
      f
    case Con{H.Item{+s, +k, +v}, +rest}:
      (_, (n, (_, (_, o)))) = ok
      (x, y) = a
      +p = {Nb.Part{Nt.Home.def{s, k}, S.Seen.obj(v)} : Nb.Part}
      fair.parts(rest, ss, obj, Con{p, r}, o, apart.con(rest, Nt.Home.def{s, k}, S.Seen.obj(v), r, y, n), ({==}, ({==}, (x, f))))

# Homes of the program
# --------------------

# each part of gs is what one finds in g
def Gets(gs: G.Reg(), +g: G.Reg()) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nb.Part{h, o}, rest}:
      K1.P2({G.Get(g, h) == Some{o} : G.Obj()}, Gets(rest, g))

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
      -t1 = Lk.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h))
      (Equal.cong(Maybe<&2, Nb.Part>, G.Obj(), m => G.Its(m), t1, Some{Nb.Part{h, o}},
         (%x : {t1 == _ : Maybe<&2, Nb.Part>}; find.key(g, h, o))),
        gets.of(rest, g, y))

def gets(+qs: List<&2, H.Item>) -> Gets(Reg(qs), Reg(qs)):
  gets.of(Reg(qs), Reg(qs), Sr.self.all(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, ~Sprog_o.part.refl, Reg(qs), reg.is(qs)))
