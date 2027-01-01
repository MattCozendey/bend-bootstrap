# The engine: a program with these homes
# ======================================
#
# Two programs are twins when both are made by turns, whatever they were, and have the same
# homes and the same runtime. The one from nothing is made by a single turn (one_laws). The
# facts of all turns (laws.bend, F) say what a program has for its homes; so twins have the
# same object, the same numbers and the same labels for each name.

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_func.bend as F
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Targets/Wasm/Link/proofs/num_hash.bend as Hs
import ../../../Targets/Wasm/Link/proofs/num_same.bend as Sm
import ../../../Targets/Wasm/Link/proofs/num_pages.bend as Pa
import ../../../Targets/Wasm/Link/proofs/num_step.bend as Sp
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ./turns.bend as Tn
import ./laws.bend as Lw
import ./link_laws.bend as Li
import ./turn_homes.bend as Th
import ./all_laws.bend as Al
import ./one_tries.bend as Ot
import ./one_numbers.bend as Nu
import ../../../Shared/proofs/nums.bend as Nms
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

def Name() -> Data:
  List<&2, Word(8n)>

# what the program l has for the def k of the side s. a: the hash of k, or any number
def Find(+l: Lk.Linked, +s: Nt.Side, +a: U32, +k: Name()) -> Maybe<&2, Lk.Member>:
  Nm.Trie.find(Lk.Member, Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l)), a, a, k)

# turns made the program l, and it has the homes g and the runtime rt
def Made(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj) -> Data:
  Sigma<&2, &2, Tn.Turn(Ob.Obj, Ob.Obj), t => Sigma<&2, &2, Tn.Turns(Ob.Obj, Ob.Obj), ts => K.P2({l == Tn.Turns.linked(Con{t, ts}) : Lk.Linked}, K.P2({g == Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}) : G.Reg(Ob.Obj)}, K.P2({rt == Tn.Turn.runtime(Ob.Obj, Ob.Obj, t) : Ob.Obj}, K.P2(Li.Comes(t, ts), Li.Few(l)))))>>

def Twins(+l: Lk.Linked, +m: Lk.Linked) -> Data:
  Sigma<&2, &2, G.Reg(Ob.Obj), g => Sigma<&2, &2, Ob.Obj, rt => K.P2(Made(l, g, rt), Made(m, g, rt))>>

# What a program has
# ------------------

def made.runtime(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, h: Made(l, g, rt)) -> {Lk.Linked.runtime(l) == rt : Ob.Obj}:
  match h:
    case Tuple{+t, Tuple{+ts, Tuple{+el, Tuple{+eg, Tuple{+er, Tuple{+co, fe}}}}}}:
      %Equal.sym(Lk.Linked, l, Tn.Turns.linked(Con{t, ts}), el) : {Lk.Linked.runtime(_) == rt : Ob.Obj}
      %Equal.sym(Ob.Obj, rt, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), er) : {Lk.Linked.runtime(Tn.Turns.linked(Con{t, ts})) == _ : Ob.Obj}
      Li.the_turns_runtime(t, ts)

def made.count(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, h: Made(l, g, rt)) -> {Lk.Linked.count(l) == Sa.Count(g) : Nat}:
  match h:
    case Tuple{+t, Tuple{+ts, Tuple{+el, Tuple{+eg, Tuple{+er, Tuple{+co, fe}}}}}}:
      %Equal.sym(Lk.Linked, l, Tn.Turns.linked(Con{t, ts}), el) : {Lk.Linked.count(_) == Sa.Count(g) : Nat}
      %Equal.sym(G.Reg(Ob.Obj), g, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), eg) : {Lk.Linked.count(Tn.Turns.linked(Con{t, ts})) == Sa.Count(_) : Nat}
      Li.the_turns_count(t, ts, co)

def made.pages(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, h: Made(l, g, rt)) -> Sa.Paged(Lk.Pages.depth(), g, l):
  match h:
    case Tuple{+t, Tuple{+ts, Tuple{+el, Tuple{+eg, Tuple{+er, Tuple{+co, fe}}}}}}:
      +few = {(%el : Li.Few(_); fe) : Li.Few(Tn.Turns.linked(Con{t, ts}))}
      %Equal.sym(Lk.Linked, l, Tn.Turns.linked(Con{t, ts}), el) : Sa.Paged(Lk.Pages.depth(), g, _)
      %Equal.sym(G.Reg(Ob.Obj), g, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), eg) : Sa.Paged(Lk.Pages.depth(), _, Tn.Turns.linked(Con{t, ts}))
      Li.the_turns_pages(t, ts, co, few)

def made.object(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, h: Made(l, g, rt), +i: Nt.Home, d: {Tu.Home.is_def(i) == True{} : Bool}) -> {Me.Its(Lk.Linked.members(l), i) == G.Get(Ob.Obj, g, i) : Maybe<&2, Ob.Obj>}:
  match h:
    case Tuple{+t, Tuple{+ts, Tuple{+el, Tuple{+eg, Tuple{+er, Tuple{+co, fe}}}}}}:
      %Equal.sym(Lk.Linked, l, Tn.Turns.linked(Con{t, ts}), el) : {Me.Its(Lk.Linked.members(_), i) == G.Get(Ob.Obj, g, i) : Maybe<&2, Ob.Obj>}
      %Equal.sym(G.Reg(Ob.Obj), g, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), eg) : {Me.Its(Lk.Linked.members(Tn.Turns.linked(Con{t, ts})), i) == G.Get(Ob.Obj, _, i) : Maybe<&2, Ob.Obj>}
      Li.the_turns_objects(t, ts, co, i, d)

def made.number(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, h: Made(l, g, rt), +i: Nt.Home, d: {Tu.Home.is_def(i) == True{} : Bool}, +u: Nat, low: {N.fits(Nms.n32(), u) == True{} : Bool}, +b: Ob.Body) -> {Nb.Num.fn(l, i, u) == Sa.Where(l, F.Fn(i, u, b)) : U32}:
  match h:
    case Tuple{+t, Tuple{+ts, Tuple{+el, Tuple{+eg, Tuple{+er, Tuple{+co, fe}}}}}}:
      +few = {(%el : Li.Few(_); fe) : Li.Few(Tn.Turns.linked(Con{t, ts}))}
      %Equal.sym(Lk.Linked, l, Tn.Turns.linked(Con{t, ts}), el) : {Nb.Num.fn(_, i, u) == Sa.Where(_, F.Fn(i, u, b)) : U32}
      Li.the_turns_numbers(t, ts, co, few, i, d, u, low, b)

def made.at(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, h: Made(l, g, rt), +c: U32) -> {Lb.Labels.at(Lk.Linked.labels(l), c) == Lb.Labels.at(Lk.Linked.labels(Nb.Parts.linked(rt, g)), c) : List<&2, Lb.Use>}:
  match h:
    case Tuple{+t, Tuple{+ts, Tuple{+el, Tuple{+eg, Tuple{+er, Tuple{+co, fe}}}}}}:
      %Equal.sym(Lk.Linked, l, Tn.Turns.linked(Con{t, ts}), el) : {Lb.Labels.at(Lk.Linked.labels(_), c) == Lb.Labels.at(Lk.Linked.labels(Nb.Parts.linked(rt, g)), c) : List<&2, Lb.Use>}
      %Equal.sym(Ob.Obj, rt, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), er) : {Lb.Labels.at(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts})), c) == Lb.Labels.at(Lk.Linked.labels(Nb.Parts.linked(_, g)), c) : List<&2, Lb.Use>}
      %Equal.sym(G.Reg(Ob.Obj), g, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), eg) : {Lb.Labels.at(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts})), c) == Lb.Labels.at(Lk.Linked.labels(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), _)), c) : List<&2, Lb.Use>}
      Li.the_turns_labels(t, ts, co, c)

def made.others(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, h: Made(l, g, rt)) -> {Lb.Labels.others(Lk.Linked.labels(l)) == Lb.Labels.others(Lk.Linked.labels(Nb.Parts.linked(rt, g))) : List<&2, Name()>}:
  match h:
    case Tuple{+t, Tuple{+ts, Tuple{+el, Tuple{+eg, Tuple{+er, Tuple{+co, fe}}}}}}:
      %Equal.sym(Lk.Linked, l, Tn.Turns.linked(Con{t, ts}), el) : {Lb.Labels.others(Lk.Linked.labels(_)) == Lb.Labels.others(Lk.Linked.labels(Nb.Parts.linked(rt, g))) : List<&2, Name()>}
      %Equal.sym(Ob.Obj, rt, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), er) : {Lb.Labels.others(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts}))) == Lb.Labels.others(Lk.Linked.labels(Nb.Parts.linked(_, g))) : List<&2, Name()>}
      %Equal.sym(G.Reg(Ob.Obj), g, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), eg) : {Lb.Labels.others(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts}))) == Lb.Labels.others(Lk.Linked.labels(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), _))) : List<&2, Name()>}
      Li.the_turns_others(t, ts, co)

def made.hashes(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, h: Made(l, g, rt)) -> Ot.All(Lk.Linked.members(l)):
  match h:
    case Tuple{+t, Tuple{+ts, Tuple{+el, Tuple{+eg, Tuple{+er, Tuple{+co, fe}}}}}}:
      %Equal.sym(Lk.Linked, l, Tn.Turns.linked(Con{t, ts}), el) : Ot.All(Lk.Linked.members(_))
      Ot.turns(Con{t, ts})

# What twins have
# ---------------

def twins.runtime(+l: Lk.Linked, +m: Lk.Linked, q: Twins(l, m)) -> {Lk.Linked.runtime(l) == Lk.Linked.runtime(m) : Ob.Obj}:
  match q:
    case Tuple{+g, Tuple{+rt, Tuple{+a, b0}}}:
      +b = {b0 : Made(m, g, rt)}
      Equal.trans(Ob.Obj, Lk.Linked.runtime(l), rt, Lk.Linked.runtime(m), made.runtime(l, g, rt, a), Equal.sym(Ob.Obj, Lk.Linked.runtime(m), rt, made.runtime(m, g, rt, b)))

def twins.count(+l: Lk.Linked, +m: Lk.Linked, q: Twins(l, m)) -> {Lk.Linked.count(l) == Lk.Linked.count(m) : Nat}:
  match q:
    case Tuple{+g, Tuple{+rt, Tuple{+a, b0}}}:
      +b = {b0 : Made(m, g, rt)}
      Equal.trans(Nat, Lk.Linked.count(l), Sa.Count(g), Lk.Linked.count(m), made.count(l, g, rt, a), Equal.sym(Nat, Lk.Linked.count(m), Sa.Count(g), made.count(m, g, rt, b)))

def twins.at(+l: Lk.Linked, +m: Lk.Linked, +q: Twins(l, m), +c: U32) -> {Lb.Labels.at(Lk.Linked.labels(l), c) == Lb.Labels.at(Lk.Linked.labels(m), c) : List<&2, Lb.Use>}:
  match q:
    case Tuple{+g, Tuple{+rt, Tuple{+a, b0}}}:
      +b = {b0 : Made(m, g, rt)}
      Equal.trans(List<&2, Lb.Use>, Lb.Labels.at(Lk.Linked.labels(l), c), Lb.Labels.at(Lk.Linked.labels(Nb.Parts.linked(rt, g)), c), Lb.Labels.at(Lk.Linked.labels(m), c), made.at(l, g, rt, a, c), Equal.sym(List<&2, Lb.Use>, Lb.Labels.at(Lk.Linked.labels(m), c), Lb.Labels.at(Lk.Linked.labels(Nb.Parts.linked(rt, g)), c), made.at(m, g, rt, b, c)))

def twins.others(+l: Lk.Linked, +m: Lk.Linked, +q: Twins(l, m)) -> {Lb.Labels.others(Lk.Linked.labels(l)) == Lb.Labels.others(Lk.Linked.labels(m)) : List<&2, Name()>}:
  match q:
    case Tuple{+g, Tuple{+rt, Tuple{+a, b0}}}:
      +b = {b0 : Made(m, g, rt)}
      Equal.trans(List<&2, Name()>, Lb.Labels.others(Lk.Linked.labels(l)), Lb.Labels.others(Lk.Linked.labels(Nb.Parts.linked(rt, g))), Lb.Labels.others(Lk.Linked.labels(m)), made.others(l, g, rt, a), Equal.sym(List<&2, Name()>, Lb.Labels.others(Lk.Linked.labels(m)), Lb.Labels.others(Lk.Linked.labels(Nb.Parts.linked(rt, g))), made.others(m, g, rt, b)))

# the number of pages, and where they are
def width.is(l: Lk.Linked, m: Lk.Linked, en: {Lk.Linked.count(l) == Lk.Linked.count(m) : Nat}) -> {Lk.Linked.width(l) == Lk.Linked.width(m) : U32}:
  match l m:
    case Lk.Linked{_, _, _, +n, _} Lk.Linked{_, _, _, +n2, _}:
      Equal.cong(Nat, U32, x => Lk.Form.count(Lk.Form.of(U32.from_nat(x))), n, n2, en)

def layout.is(l: Lk.Linked, m: Lk.Linked, +er: {Lk.Linked.runtime(l) == Lk.Linked.runtime(m) : Ob.Obj}, +en: {Lk.Linked.count(l) == Lk.Linked.count(m) : Nat}) -> {Lk.Linked.layout(l) == Lk.Linked.layout(m) : Lk.Layout}:
  match l m:
    case Lk.Linked{+rt, _, _, +n, _} Lk.Linked{+rt2, _, _, +n2, _}:
      %er : {Lk.Layout{U32.from_nat(Lk.Runtime.end(rt)), Lk.Form.places(Lk.Form.of(U32.from_nat(n)))} == Lk.Layout{U32.from_nat(Lk.Runtime.end(_)), Lk.Form.places(Lk.Form.of(U32.from_nat(n2)))} : Lk.Layout}
      %en : {Lk.Layout{U32.from_nat(Lk.Runtime.end(rt)), Lk.Form.places(Lk.Form.of(U32.from_nat(n)))} == Lk.Layout{U32.from_nat(Lk.Runtime.end(rt)), Lk.Form.places(Lk.Form.of(U32.from_nat(_)))} : Lk.Layout}
      {==}

def pages.is(+deep: Nat, +dp: Hs.Deep(deep), +l: Lk.Linked, +m: Lk.Linked, +g: G.Reg(Ob.Obj), +ew: {Lk.Linked.width(l) == Lk.Linked.width(m) : U32}, +ey: {Lk.Linked.layout(l) == Lk.Linked.layout(m) : Lk.Layout}, a: Sa.Paged(deep, g, l), b: Sa.Paged(deep, g, m)) -> {Lk.Linked.pages(l) == Lk.Linked.pages(m) : Lk.Pages}:
  Sm.right.same(deep, g, Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.pages(l), Lk.Linked.pages(m), dp, Sp.paged.right(deep, g, l, a), (%Equal.sym(U32, Lk.Linked.width(l), Lk.Linked.width(m), ew) : Pa.Right(deep, g, _, Lk.Linked.layout(l), Lk.Linked.pages(m)); (%Equal.sym(Lk.Layout, Lk.Linked.layout(l), Lk.Linked.layout(m), ey) : Pa.Right(deep, g, Lk.Linked.width(m), _, Lk.Linked.pages(m)); Sp.paged.right(deep, g, m, b))))

def twins.pages(+l: Lk.Linked, +m: Lk.Linked, +q: Twins(l, m)) -> {Lk.Linked.pages(l) == Lk.Linked.pages(m) : Lk.Pages}:
  match q:
    case Tuple{+g, Tuple{+rt, Tuple{+a, b0}}}:
      +b = {b0 : Made(m, g, rt)}
      +tw = {(g, (rt, (a, b))) : Twins(l, m)}
      +en = twins.count(l, m, tw)
      pages.is(Lk.Pages.depth(), Hs.deep(), l, m, g, width.is(l, m, en), layout.is(l, m, twins.runtime(l, m, tw), en), made.pages(l, g, rt, a), made.pages(m, g, rt, b))

# the numbers of the slots are the same
def where.is(l: Lk.Linked, m: Lk.Linked, +z: Lk.Func, +er: {Lk.Linked.runtime(l) == Lk.Linked.runtime(m) : Ob.Obj}, +en: {Lk.Linked.count(l) == Lk.Linked.count(m) : Nat}, +et: {Lk.Linked.pages(l) == Lk.Linked.pages(m) : Lk.Pages}) -> {Sa.Where(l, z) == Sa.Where(m, z) : U32}:
  match l m:
    case Lk.Linked{+rt, +ms1, +ls1, +n, +t} Lk.Linked{+rt2, +ms2, +ls2, +n2, +t2}:
      %er : {Sa.Where(Lk.Linked{rt, ms1, ls1, n, t}, z) == Sa.Where(Lk.Linked{_, ms2, ls2, n2, t2}, z) : U32}
      %en : {Sa.Where(Lk.Linked{rt, ms1, ls1, n, t}, z) == Sa.Where(Lk.Linked{rt, ms2, ls2, _, t2}, z) : U32}
      %et : {Sa.Where(Lk.Linked{rt, ms1, ls1, n, t}, z) == Sa.Where(Lk.Linked{rt, ms2, ls2, n, _}, z) : U32}
      {==}

# one finds nothing by a wrong hash
def miss(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, h: Made(l, g, rt), +s: Nt.Side, +a: U32, +k: Name(), +ne: {U32.is_eq(a, Nm.Name.hash(k)) == False{} : Bool}) -> {Find(l, s, a, k) == None{} : Maybe<&2, Lk.Member>}:
  Ot.wrong(Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l)), a, a, k, Ot.side(s, Lk.Linked.members(l), made.hashes(l, g, rt, h)), ne)

# the right hash, or another one
def object.if(b: Bool, +l: Lk.Linked, +m: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +x: Made(l, g, rt), +y: Made(m, g, rt), +s: Nt.Side, +a: U32, +k: Name(), +eb: {U32.is_eq(a, Nm.Name.hash(k)) == b : Bool}) -> {Lk.Member.obj(Find(l, s, a, k)) == Lk.Member.obj(Find(m, s, a, k)) : Maybe<&2, Ob.Obj>}:
  match b:
    case True{}:
      %Equal.sym(U32, a, Nm.Name.hash(k), Q.eq.of(a, Nm.Name.hash(k), eb)) : {Lk.Member.obj(Find(l, s, _, k)) == Lk.Member.obj(Find(m, s, _, k)) : Maybe<&2, Ob.Obj>}
      Equal.trans(Maybe<&2, Ob.Obj>, Lk.Member.obj(Find(l, s, Nm.Name.hash(k), k)), G.Get(Ob.Obj, g, Nt.Home.def{s, k}), Lk.Member.obj(Find(m, s, Nm.Name.hash(k), k)), Np.to.find(Lk.Member, m1 => {Lk.Member.obj(m1) == G.Get(Ob.Obj, g, Nt.Home.def{s, k}) : Maybe<&2, Ob.Obj>}, k, Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l)), made.object(l, g, rt, x, Nt.Home.def{s, k}, {==})), Equal.sym(Maybe<&2, Ob.Obj>, Lk.Member.obj(Find(m, s, Nm.Name.hash(k), k)), G.Get(Ob.Obj, g, Nt.Home.def{s, k}), Np.to.find(Lk.Member, m1 => {Lk.Member.obj(m1) == G.Get(Ob.Obj, g, Nt.Home.def{s, k}) : Maybe<&2, Ob.Obj>}, k, Hm.Homes.side(Lk.Member, s, Lk.Linked.members(m)), made.object(m, g, rt, y, Nt.Home.def{s, k}, {==}))))
    case False{}:
      %Equal.sym(Maybe<&2, Lk.Member>, Find(l, s, a, k), None{}, miss(l, g, rt, x, s, a, k, eb)) : {Lk.Member.obj(_) == Lk.Member.obj(Find(m, s, a, k)) : Maybe<&2, Ob.Obj>}
      %Equal.sym(Maybe<&2, Lk.Member>, Find(m, s, a, k), None{}, miss(m, g, rt, y, s, a, k, eb)) : {None{} == Lk.Member.obj(_) : Maybe<&2, Ob.Obj>}
      {==}

def twins.obj(+l: Lk.Linked, +m: Lk.Linked, +q: Twins(l, m), +s: Nt.Side, +a: U32, +k: Name()) -> {Lk.Member.obj(Find(l, s, a, k)) == Lk.Member.obj(Find(m, s, a, k)) : Maybe<&2, Ob.Obj>}:
  match q:
    case Tuple{+g, Tuple{+rt, Tuple{+a1, b0}}}:
      +b = {b0 : Made(m, g, rt)}
      object.if(U32.is_eq(a, Nm.Name.hash(k)), l, m, g, rt, a1, b, s, a, k, {==})

def number.of(+l: Lk.Linked, +m: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +x: Made(l, g, rt), +y: Made(m, g, rt), +s: Nt.Side, +k: Name(), +u: Nat, +low: {N.fits(Nms.n32(), u) == True{} : Bool}) -> {Ob.Fns.at(Lk.Member.fns(Find(l, s, Nm.Name.hash(k), k)), u) == Ob.Fns.at(Lk.Member.fns(Find(m, s, Nm.Name.hash(k), k)), u) : U32}:
  +q = {(g, (rt, (x, y))) : Twins(l, m)}
  +i = {Nt.Home.def{s, k} : Nt.Home}
  +z = F.Fn(i, u, Ob.Body.filler())
  Equal.trans(U32, Ob.Fns.at(Lk.Member.fns(Find(l, s, Nm.Name.hash(k), k)), u), Sa.Where(l, z), Ob.Fns.at(Lk.Member.fns(Find(m, s, Nm.Name.hash(k), k)), u), Np.to.find(Lk.Member, m1 => {Ob.Fns.at(Lk.Member.fns(m1), u) == Sa.Where(l, z) : U32}, k, Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l)), made.number(l, g, rt, x, i, {==}, u, low, Ob.Body.filler())),
    Equal.trans(U32, Sa.Where(l, z), Sa.Where(m, z), Ob.Fns.at(Lk.Member.fns(Find(m, s, Nm.Name.hash(k), k)), u), where.is(l, m, z, twins.runtime(l, m, q), twins.count(l, m, q), twins.pages(l, m, q)),
      Equal.sym(U32, Ob.Fns.at(Lk.Member.fns(Find(m, s, Nm.Name.hash(k), k)), u), Sa.Where(m, z), Np.to.find(Lk.Member, m1 => {Ob.Fns.at(Lk.Member.fns(m1), u) == Sa.Where(m, z) : U32}, k, Hm.Homes.side(Lk.Member, s, Lk.Linked.members(m)), made.number(m, g, rt, y, i, {==}, u, low, Ob.Body.filler())))))

def number.if(b: Bool, +l: Lk.Linked, +m: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +x: Made(l, g, rt), +y: Made(m, g, rt), +s: Nt.Side, +a: U32, +k: Name(), +u: Nat, +eb: {U32.is_eq(a, Nm.Name.hash(k)) == b : Bool}) -> {Ob.Fns.at(Lk.Member.fns(Find(l, s, a, k)), u) == Ob.Fns.at(Lk.Member.fns(Find(m, s, a, k)), u) : U32}:
  match b:
    case True{}:
      %Equal.sym(U32, a, Nm.Name.hash(k), Q.eq.of(a, Nm.Name.hash(k), eb)) : {Ob.Fns.at(Lk.Member.fns(Find(l, s, _, k)), u) == Ob.Fns.at(Lk.Member.fns(Find(m, s, _, k)), u) : U32}
      Nu.agree(Lk.Member.fns(Find(l, s, Nm.Name.hash(k), k)), Lk.Member.fns(Find(m, s, Nm.Name.hash(k), k)), u, +w => +low => number.of(l, m, g, rt, x, y, s, k, w, low))
    case False{}:
      %Equal.sym(Maybe<&2, Lk.Member>, Find(l, s, a, k), None{}, miss(l, g, rt, x, s, a, k, eb)) : {Ob.Fns.at(Lk.Member.fns(_), u) == Ob.Fns.at(Lk.Member.fns(Find(m, s, a, k)), u) : U32}
      %Equal.sym(Maybe<&2, Lk.Member>, Find(m, s, a, k), None{}, miss(m, g, rt, y, s, a, k, eb)) : {Ob.Fns.at(Lk.Member.fns(None{}), u) == Ob.Fns.at(Lk.Member.fns(_), u) : U32}
      {==}

def twins.num(+l: Lk.Linked, +m: Lk.Linked, +q: Twins(l, m), +s: Nt.Side, +a: U32, +k: Name(), +u: Nat) -> {Ob.Fns.at(Lk.Member.fns(Find(l, s, a, k)), u) == Ob.Fns.at(Lk.Member.fns(Find(m, s, a, k)), u) : U32}:
  match q:
    case Tuple{+g, Tuple{+rt, Tuple{+a1, b0}}}:
      +b = {b0 : Made(m, g, rt)}
      number.if(U32.is_eq(a, Nm.Name.hash(k)), l, m, g, rt, a1, b, s, a, k, u, {==})
