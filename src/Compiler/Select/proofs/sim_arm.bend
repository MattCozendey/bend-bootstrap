# selection: the cases of a constructor
# =====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../Prims/proofs/kit.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Na
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_good.bend as Sg
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_make.bend as Mk
import ./sim_seen.bend as Sk
import ./sim_open.bend as Op
import ./valid_fun.bend as Vf
import ../../../Shared/proofs/split.bend as By

# A constructor that can be no array
# ----------------------------------

# the kind of flat array that the cell z can be
def Tree.kind(z: Gc.Tree) -> Sl.Tree:
  match z:
    case Gc.Tree.cell{Nt.Cell.ctor{k, n}, _, _}:
      Sl.Tree.of(k, n)
    case _:
      Sl.Tree.none{}

def Val.kind(v: Fl.Val) -> Sl.Tree:
  Tree.kind(Re.Tree.of(v))

def tree.kind(z: Gc.Tree, +a: Sv.Ad, e: {Tree.kind(z) == Sl.Tree.none{} : Sl.Tree}) -> {Sv.Tree.word(z, a) == Sv.Tree.cell(z, Sv.Ad.a(a), Sv.Ad.u(a)) : Nt.Wd}:
  match z:
    case Gc.Tree.leaf{_}:
      {==}
    case Gc.Tree.cell{+t, +d, +zs}:
      match t:
        case Nt.Cell.ctor{+k, +n}:
          %Equal.sym(Sl.Tree, Sl.Tree.of(k, n), Sl.Tree.none{}, e) : {Sv.Ad.word(Sl.Tree.if(d, _), a, Nt.Wd.ptr{t, d, Sv.Ad.a(a), Sv.Ad.u(a)}) == Nt.Wd.ptr{t, d, Sv.Ad.a(a), Sv.Ad.u(a)} : Nt.Wd}
          By.bool(d, d2 => {Sv.Ad.word(Sl.Tree.if(d2, Sl.Tree.none{}), a, Nt.Wd.ptr{t, d, Sv.Ad.a(a), Sv.Ad.u(a)}) == Nt.Wd.ptr{t, d, Sv.Ad.a(a), Sv.Ad.u(a)} : Nt.Wd}, {==}, {==})
        case Nt.Cell.pair{_}:
          {==}
        case Nt.Cell.con{}:
          {==}
        case Nt.Cell.fun{}:
          {==}
        case Nt.Cell.exp{}:
          {==}
        case Nt.Cell.frame{}:
          {==}
    case Gc.Tree.nil{}:
      {==}
    case Gc.Tree.con{_, _}:
      {==}

# its word is a cell
def val.cell(+v: Fl.Val, +a: Sv.Ad, no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}) -> {Sv.Val.word(v, a) == Sv.Val.cell(v, Sv.Ad.a(a), Sv.Ad.u(a)) : Nt.Wd}:
  tree.kind(Re.Tree.of(v), a, no)

def is.no(b: Bool, +t: Sl.Tree, some: {Sk.Is.none(t) == False{} : Bool}, e: {Sl.Tree.if(b, t) == Sl.Tree.none{} : Sl.Tree}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({b == False{} : Bool}, Equal.trans(Bool, b, Sk.Is.none(t), False{}, Equal.sym(Bool, Sk.Is.none(t), b, Equal.cong(Sl.Tree, Bool, t => Sk.Is.none(t), t, Sl.Tree.none{}, e)), some))
    case False{}:
      {==}

def no.name.two(a: Bool, b: Bool) -> {Bool.not(a && False{}) && Bool.not(b && False{}) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def solid.of(+k: List<&2, Word(8n)>, n: Nat, e: {Sl.Tree.of(k, n) == Sl.Tree.none{} : Sl.Tree}) -> {Ah.Cell.is_solid(Nt.Cell.ctor{k, n}) == True{} : Bool}:
  match n:
    case 0n:
      no.name.two(Na.Name.same(k, Sl.Name.leaf()), Na.Name.same(k, Sl.Name.node()))
    case 1n:
      {\{True: \{True: e2 => K.ft({Bool.not(True{} && True{}) && Bool.not(True{} && False{}) == True{} : Bool}, e2); \{False: e2 => K.ft({Bool.not(True{} && True{}) && Bool.not(False{} && False{}) == True{} : Bool}, e2); \{}}}; \{False: \{True: e2 => {==}; \{False: e2 => {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @e2: {a2 == False{} : Bool} -> {Bool.not(a2 && True{}) && Bool.not(b2 && False{}) == True{} : Bool}}(Na.Name.same(k, Sl.Name.leaf()), Na.Name.same(k, Sl.Name.node()), is.no(Na.Name.same(k, Sl.Name.leaf()), Sl.Tree.leaf{}, {==}, e))
    case 2n:
      {\{True: \{True: e3 => K.ft({Bool.not(True{} && False{}) && Bool.not(True{} && True{}) == True{} : Bool}, e3); \{False: e3 => {==}; \{}}}; \{False: \{True: e3 => K.ft({Bool.not(False{} && False{}) && Bool.not(True{} && True{}) == True{} : Bool}, e3); \{False: e3 => {==}; \{}}}; \{}}} : @a3: Bool -> @b3: Bool -> @e3: {b3 == False{} : Bool} -> {Bool.not(a3 && False{}) && Bool.not(b3 && True{}) == True{} : Bool}}(Na.Name.same(k, Sl.Name.leaf()), Na.Name.same(k, Sl.Name.node()), is.no(Na.Name.same(k, Sl.Name.node()), Sl.Tree.node{}, {==}, e))
    case 3n+_:
      no.name.two(Na.Name.same(k, Sl.Name.leaf()), Na.Name.same(k, Sl.Name.node()))

# One field
# ---------

# the tree of the field i
def tree.at(vs: Fl.Val, i: Nat, +u: Fl.Val, at: {Fl.Val.at(vs, i) == Some{u} : Maybe<&2, Fl.Val>}) -> {Hp.Tree.at(Re.Val.tree(vs, True{}), i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}:
  match vs i:
    case Fl.Val.con{+a1, _} 0n:
      Equal.cong(Fl.Val, Maybe<&2, Gc.Tree>, v => Some{Re.Tree.of(v)}, a1, u, K.some.inj(Fl.Val, a1, u, at))
    case Fl.Val.con{_, b1} 1n+j:
      tree.at(b1, j, u, at)
    case Fl.Val.lab{+k1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.rfl{} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.opq{} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.ctor{+k1, +vs1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.nat{+n1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.u32{+u1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.word{+n1, +w1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.odd{+k1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.fun{+f1, +vs1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.exp{+f1, +vs1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.nil{} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(vs, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)

def at.lt(vs: Fl.Val, i: Nat, +u: Fl.Val, at: {Fl.Val.at(vs, i) == Some{u} : Maybe<&2, Fl.Val>}) -> Ss.T(Nat.is_lt(i, Fl.Val.length(vs))):
  match vs i:
    case Fl.Val.con{_, _} 0n:
      {==}
    case Fl.Val.con{_, b1} 1n+j:
      at.lt(b1, j, u, at)
    case Fl.Val.lab{+k1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.rfl{} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.opq{} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.ctor{+k1, +vs1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.nat{+n1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.u32{+u1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.word{+n1, +w1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.odd{+k1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.fun{+f1, +vs1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.exp{+f1, +vs1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)
    case Fl.Val.nil{} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(vs))), u, at)

# e, a constructor of the name j with the word w, gives its field i
def Field(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +u: Fl.Val) -> Data:
  Se.Evals(Nt.Exp.field{j, e, i}, Re.Tree.of(u), ls, h)

# the field i of the constructor w
def Field.of(h: Ss.Here, w: Nt.Wd, i: Nat) -> Maybe<&2, Nt.Wd>:
  match h:
    case Ss.Here{ms, _, +g0, _, _}:
      Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i)

def field.run(h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, l: Ss.T(Nt.Label.is(Nt.Wd.label(w), j)), c: Ss.T(Nat.is_lt(i, Nt.Wd.count(w)))) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, e, i}, ls) == Field.of(h, w, i) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(ms, r, g0), e, ls), Some{w}, g) : {Nt.Exp.field.run(ms, Hp.Eng.pages(g0), j, _, i) == Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Bool, Nt.Label.is(Nt.Wd.label(w), j) && Nat.is_lt(i, Nt.Wd.count(w)), True{}, K.and.i(Nt.Label.is(Nt.Wd.label(w), j), Nat.is_lt(i, Nt.Wd.count(w)), l, c)) :
        {Nt.Exp.field.if(_, ms, Hp.Eng.pages(g0), w, i) == Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i) : Maybe<&2, Nt.Wd>}
      {==}

def View.fields(c: Maybe<&2, Fl.View>) -> Fl.Val:
  match c:
    case Some{Fl.View{_, vs}}:
      vs
    case None{}:
      Fl.Val.nil{}

# the fields of v as Flow sees them
def Val.fields(v: Fl.Val) -> Fl.Val:
  View.fields(Fl.Val.view(v))

def Is.cell(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      True{}
    case _:
      False{}

def part.eq(h: Ss.Here, +w: Nt.Wd, +i: Nat, +y: Nt.Wd, e: {Nt.Wd.part(w, i) == Some{y} : Maybe<&2, Nt.Wd>}, s: {Is.cell(w) == False{} : Bool}) -> {Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, _, +g0, _, _}:
      match w:
        case Nt.Wd.ptr{_, _, _, _}:
          K.ft({Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i) == Some{y} : Maybe<&2, Nt.Wd>}, s)
        case Nt.Wd.ctor{_}:
          e
        case Nt.Wd.odd{_}:
          e
        case Nt.Wd.lab{_}:
          e
        case Nt.Wd.rfl{}:
          e
        case Nt.Wd.opq{}:
          e
        case Nt.Wd.nil{}:
          e
        case Nt.Wd.nat{_}:
          e
        case Nt.Wd.word{_, _}:
          e
        case Nt.Wd.u32{_}:
          e
        case Nt.Wd.fun{_}:
          e
        case Nt.Wd.exp{_}:
          e
        case Nt.Wd.none{}:
          e
        case Nt.Wd.hdr{_, _}:
          e
        case Nt.Wd.fwd{_}:
          e
        case Nt.Wd.adr{_}:
          e
        case Nt.Wd.num{_}:
          e
        case Nt.Wd.slot{_, _}:
          e
        case Nt.Wd.raw{_}:
          e
        case Nt.Wd.arr{_, _, _, _}:
          e
        case Nt.Wd.flat{_, _}:
          e

# a field of a number is a word with no cell
def part.has(+h: Ss.Here, +w: Nt.Wd, +i: Nat, +o: Fl.Val, +u: Fl.Val, e: {Nt.Wd.part(w, i) == Some{Sl.Wd.of(o)} : Maybe<&2, Nt.Wd>}, s: {Is.cell(w) == False{} : Bool}, flat: Ss.T(Fl.Val.is_flat(o)), q: {o == u : Fl.Val}) -> Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))):
  %q : Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(_), y)))
  (Sl.Wd.of(o), (part.eq(h, w, i, Sl.Wd.of(o), e, s), Sp.flat.holds(o, h, flat)))

def cell.has(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +i: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +ub: Bool, +u: Fl.Val, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.ptr{t, d, a, ub}} : Maybe<&2, Nt.Wd>},
  r: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e, i}, ls) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y)))) -> Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Nt.Wd.ptr{t, d, a, ub}, i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))):
  match r:
    case Tuple{+y, Tuple{b, holds}}:
      (y, (Equal.trans(Maybe<&2, Nt.Wd>, Field.of(h, Nt.Wd.ptr{t, d, a, ub}, i), Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e, i}, ls), Some{y}, {\{Ss.Here: +ms => +r2 => +g0 => +new => +old => g2 => (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(ms, r2, g0), e, ls), Some{Nt.Wd.ptr{t, d, a, ub}}, g2) : {Field.of(Ss.Here{ms, r2, g0, new, old}, Nt.Wd.ptr{t, d, a, ub}, i) == Nt.Exp.load.run(ms, Hp.Eng.pages(g0), _, i) : Maybe<&2, Nt.Wd>}; {==}); \{}} : @h2: Ss.Here -> @g2: {Nt.State.exp(Ss.Here.state(h2), e, ls) == Some{Nt.Wd.ptr{t, d, a, ub}} : Maybe<&2, Nt.Wd>} -> {Field.of(h2, Nt.Wd.ptr{t, d, a, ub}, i) == Nt.State.exp(Ss.Here.state(h2), Nt.Exp.load{e, i}, ls) : Maybe<&2, Nt.Wd>}}(h, g), b), holds))

# the field i of the value v, a constructor whose word e gives
def field.has(v: Fl.Val, i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +ua: Bool, +u: Fl.Val, +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.cell(v, a, ua)), +at: {Fl.Val.at(Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) ->
  Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))):
  match v i:
    case Fl.Val.ctor{+i1, Fl.Val.con{+a1, +b1}} +i0:
      cell.has(h, ls, e, i0, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(v), a, ua, u, g,
        Sh.load(x, fine, h, live, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, solid.of(i1, 1n+Fl.Val.length(b1), no), Fl.Val.is_data(v), Re.Val.tree(Fl.Val.con{a1, b1}, True{}), Sv.Val.cell(v, a, ua), holds, i0, Re.Tree.of(u), tree.at(Fl.Val.con{a1, b1}, i0, u, at), Sp.tree.value(u), e, ls, g))
    case Fl.Val.ctor{+i1, Fl.Val.lab{+k2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.rfl{}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.opq{}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.tup{+q2, +a2, +b2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.ctor{+k2, +vs2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.nat{+n2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.u32{+u2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.word{+n2, +w2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.odd{+k2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.fun{+f2, +vs2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.exp{+f2, +vs2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.nil{}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nat{0n} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nat{1n+(+n1)} 0n:
      part.has(h, Nt.Wd.nat{1n+n1}, 0n, Fl.Val.nat{n1}, u, {==}, {==}, Sg.fits.less(n1, 1n+n1, Sg.le.one(n1), good), K.some.inj(Fl.Val, Fl.Val.nat{n1}, u, at))
    case Fl.Val.nat{1n+(+n1)} 1n+(+i1):
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.nat{1n+n1}, a, ua), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.u32{U32{+w1}} 0n:
      part.has(h, Nt.Wd.u32{w1}, 0n, Fl.Val.word{32n, w1}, u, {==}, {==}, {==}, K.some.inj(Fl.Val, Fl.Val.word{32n, w1}, u, at))
    case Fl.Val.u32{U32{+w1}} 1n+(+i1):
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{0n, +w1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 0n:
      part.has(h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 0n, Fl.Val.bool(c1), u, {==}, {==}, By.bool(c1, b => Ss.T(Fl.Val.is_flat(Fl.Val.bool(b))), {==}, {==}), K.some.inj(Fl.Val, Fl.Val.bool(c1), u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 1n:
      part.has(h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 1n, Fl.Val.word{n1, w1}, u, {==}, {==}, Sg.le.pred(n1, 32n, good), K.some.inj(Fl.Val, Fl.Val.word{n1, w1}, u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 2n+(+i1):
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.word{1n+n1, WCon{c1, w1}}, a, ua), 2n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.lab{+k1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.rfl{} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.opq{} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.odd{+k1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.fun{+f1, +vs1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.exp{+f1, +vs1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nil{} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.con{+a1, +b1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)

def field.give(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +u: Fl.Val, +w: Nt.Wd, q: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, e, i}, ls) == Field.of(h, w, i) : Maybe<&2, Nt.Wd>}, r: Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y)))) ->
  Field(h, ls, e, j, i, u):
  match r:
    case Tuple{+y, Tuple{b, holds}}:
      (y, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, e, i}, ls), Field.of(h, w, i), Some{y}, q, b), holds))

def count.fields(c: Maybe<&2, Fl.View>) -> {Sv.View.count(c) == Fl.Val.length(View.fields(c)) : Nat}:
  match c:
    case Some{Fl.View{_, _}}:
      {==}
    case None{}:
      {==}

# Lists of fields
# ---------------

def Val.rest(vs: Fl.Val) -> Fl.Val:
  match vs:
    case Fl.Val.con{_, b1}:
      b1
    case _:
      Fl.Val.nil{}

# the list vs without its first i values
def Val.drop(vs: Fl.Val, i: Nat) -> Fl.Val:
  match i:
    case 0n:
      vs
    case 1n+j:
      Val.rest(Val.drop(vs, j))

def Val.head(vs: Fl.Val) -> Maybe<&2, Fl.Val>:
  match vs:
    case Fl.Val.con{a1, _}:
      Some{a1}
    case _:
      None{}

def drop.con(i: Nat, +a1: Fl.Val, +b1: Fl.Val) -> {Val.drop(Fl.Val.con{a1, b1}, 1n+i) == Val.drop(b1, i) : Fl.Val}:
  match i:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Fl.Val, Fl.Val, y => Val.rest(y), Val.drop(Fl.Val.con{a1, b1}, 1n+j), Val.drop(b1, j), drop.con(j, a1, b1))

def drop.nil(i: Nat, +vs: Fl.Val, e: {Val.rest(vs) == Fl.Val.nil{} : Fl.Val}) -> {Val.drop(vs, 1n+i) == Fl.Val.nil{} : Fl.Val}:
  match i:
    case 0n:
      e
    case 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, e)) : {Val.rest(_) == Fl.Val.nil{} : Fl.Val}
      {==}

# the value at i is the first one of what is left after i values
def at.drop(vs: Fl.Val, i: Nat) -> {Fl.Val.at(vs, i) == Val.head(Val.drop(vs, i)) : Maybe<&2, Fl.Val>}:
  match vs i:
    case Fl.Val.con{_, _} 0n:
      {==}
    case Fl.Val.con{+a1, +b1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Val.drop(b1, j), drop.con(j, a1, b1)) : {Fl.Val.at(b1, j) == Val.head(_) : Maybe<&2, Fl.Val>}
      at.drop(b1, j)
    case Fl.Val.lab{_} 0n:
      {==}
    case Fl.Val.lab{+k1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.rfl{} 0n:
      {==}
    case Fl.Val.rfl{} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.opq{} 0n:
      {==}
    case Fl.Val.opq{} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.tup{_, _, _} 0n:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.ctor{_, _} 0n:
      {==}
    case Fl.Val.ctor{+k1, +vs1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.nat{_} 0n:
      {==}
    case Fl.Val.nat{+n1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.u32{_} 0n:
      {==}
    case Fl.Val.u32{+u1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.word{_, _} 0n:
      {==}
    case Fl.Val.word{+n1, +w1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.odd{_} 0n:
      {==}
    case Fl.Val.odd{+k1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.fun{_, _} 0n:
      {==}
    case Fl.Val.fun{+f1, +vs1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.exp{_, _} 0n:
      {==}
    case Fl.Val.exp{+f1, +vs1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.nil{} 0n:
      {==}
    case Fl.Val.nil{} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), vs, drop.nil(j, vs, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}

def drop.at(+vs: Fl.Val, +i: Nat, +u: Fl.Val, +us: Fl.Val, e: {Val.drop(vs, i) == Fl.Val.con{u, us} : Fl.Val}) -> {Fl.Val.at(vs, i) == Some{u} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(vs, i), Val.head(Val.drop(vs, i)), at.drop(vs, i)) : {_ == Some{u} : Maybe<&2, Fl.Val>}
  %Equal.sym(Fl.Val, Val.drop(vs, i), Fl.Val.con{u, us}, e) : {Val.head(_) == Some{u} : Maybe<&2, Fl.Val>}
  {==}

def drop.next(+vs: Fl.Val, +i: Nat, +u: Fl.Val, +us: Fl.Val, e: {Val.drop(vs, i) == Fl.Val.con{u, us} : Fl.Val}) -> {Val.drop(vs, 1n+i) == us : Fl.Val}:
  Equal.cong(Fl.Val, Fl.Val, y => Val.rest(y), Val.drop(vs, i), Fl.Val.con{u, us}, e)

# the values of an environment, then the list vs
# Fields from a cell
# ------------------

# each of the values us, which the cell in the local l has from the word i on, is a value of the environment
def loads.at(r: Nat, us: Fl.Val, +x: Ss.Fix, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +l: Nat, +i: Nat, +w: Nt.Wd, +t: Nt.Cell, +d1: Bool, +vs: Fl.Val, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>},
  +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, +holds: Ss.Here.holds(h, Gc.Tree.cell{t, d1, Re.Val.tree(vs, True{})}, w), +drop: {Val.drop(vs, i) == us : Fl.Val}, len: {Fl.Val.length(us) == r : Nat}, +gu: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{}))) ->
  Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room):
  match r us:
    case 0n Fl.Val.nil{}:
      %Equal.sym(Fl.Val, Fl.Val.append(e, us), e, Op.append.nil(e, ge)) : Sp.At(x, Sp.Pt{env, k, m, ls, h, _, fs}, room)
      at
    case 1n+(+r1) Fl.Val.con{+a1, +b1}:
      %Op.append.snoc(e, a1, b1) : Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, _, fs}, room)
      loads.at(r1, b1, x, room, Sl.Env.snoc(env, Nt.Exp.load{Nt.Exp.loc{l}, i}), k, m, ls, h, Fl.Val.snoc(e, a1), fs,
        Sp.at.value(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, Nt.Exp.load{Nt.Exp.loc{l}, i}, a1, (w, (t, (d1, (Re.Val.tree(vs, True{}), (g, (solid, (holds, tree.at(vs, i, a1, drop.at(vs, i, a1, b1, drop))))))))), K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu))),
        l, 1n+i, w, t, d1, vs, g, solid, holds, drop.next(vs, i, a1, b1, drop), K.succ.inj(Fl.Val.length(b1), r1, len), K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu),
        Sp.good.snoc(e, a1, ge, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu))))
    case 0n Fl.Val.con{+a1, +b1}:
      K.zero.succ(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), Fl.Val.length(b1), Equal.sym(Nat, 1n+Fl.Val.length(b1), 0n, len))
    case 1n+(+r1) Fl.Val.nil{}:
      K.zero.succ(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), r1, len)
    case 0n Fl.Val.lab{_}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 0n Fl.Val.rfl{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 0n Fl.Val.opq{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 0n Fl.Val.tup{_, _, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 0n Fl.Val.ctor{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 0n Fl.Val.nat{_}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 0n Fl.Val.u32{_}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 0n Fl.Val.word{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 0n Fl.Val.odd{_}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 0n Fl.Val.fun{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 0n Fl.Val.exp{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.lab{_}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.rfl{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.opq{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.tup{_, _, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.ctor{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.nat{_}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.u32{_}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.word{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.odd{_}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.fun{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)
    case 1n+(+r1) Fl.Val.exp{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room), gu)

# Fields in locals
# ----------------

def field.by(+v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}, r: Hp.Ex(Sv.Ad, a => St.Has(h, ls, e, v, a))) -> Field(h, ls, e, j, i, u):
  match r:
    case Tuple{+a, Tuple{+g, holds}}:
      +w = Sv.Val.cell(v, Sv.Ad.a(a), Sv.Ad.u(a))
      field.give(h, ls, e, j, i, u, w, field.run(h, ls, e, j, i, w, (%val.cell(v, a, no) : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nt.Wd.label(w), Sv.View.label(Fl.Val.view(v)), Sv.word.label(v, Sv.Ad.a(a), Sv.Ad.u(a), term)) : Ss.T(Nt.Label.is(_, j)); label), (%Equal.sym(Nat, Nt.Wd.count(w), Sv.View.count(Fl.Val.view(v)), Sv.word.count(v, Sv.Ad.a(a), Sv.Ad.u(a), term)) : Ss.T(Nat.is_lt(i, _)); %Equal.sym(Nat, Sv.View.count(Fl.Val.view(v)), Fl.Val.length(Val.fields(v)), count.fields(Fl.Val.view(v))) : Ss.T(Nat.is_lt(i, _)); at.lt(Val.fields(v), i, u, at))), field.has(v, i, x, fine, h, live, ls, e, Sv.Ad.a(a), Sv.Ad.u(a), u, no, good, (%val.cell(v, a, no) : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%val.cell(v, a, no) : Ss.Here.holds(h, Re.Tree.of(v), _); holds), at))

def lets.sim(r: Nat, us: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +live: Ss.Here.live(x, h), +ea: Nt.Exp, +v: Fl.Val, +i: Nat, +j: List<&2, Word(8n)>,
  +term: Ss.T(Fl.Val.is_term(v)), +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +drop: {Val.drop(Val.fields(v), i) == us : Fl.Val},
  len: {Fl.Val.length(us) == r : Nat}, +gu: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(r, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r, m, Nil{}), env), k, Nat.add(r, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match r us:
    case 0n Fl.Val.nil{}:
      %Equal.sym(Fl.Val, Fl.Val.append(e, us), e, Op.append.nil(e, ge)) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      ih(Sp.Pt{env, k, m, ls, h, e, fs}, at)
    case 1n+(+r1) Fl.Val.con{+a1, +b1}:
      %Op.append.snoc(e, a1, b1) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      %K.add.succ(r1, m) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Fl.Val.snoc(e, a1), b1), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.field{j, ea, i}, Sl.Ins.fields(r1, j, ea, 1n+i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r1, 1n+m, Nil{}), Sl.Env.snoc(env, Nt.Exp.loc{m})), k, _)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      {\{Tuple: +w2 => \{Tuple: g => holds2 => St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Fl.Val.snoc(e, a1), b1), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.field{j, ea, i}, Sl.Ins.fields(r1, j, ea, 1n+i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r1, 1n+m, Nil{}), Sl.Env.snoc(env, Nt.Exp.loc{m})), k, Nat.add(r1, 1n+m))))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sl.Ins.fields(r1, j, ea, 1n+i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r1, 1n+m, Nil{}), Sl.Env.snoc(env, Nt.Exp.loc{m})), k, Nat.add(r1, 1n+m)))), Nt.Wds.snoc(ls, w2), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.field{j, ea, i}, Sl.Ins.fields(r1, j, ea, 1n+i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r1, 1n+m, Nil{}), Sl.Env.snoc(env, Nt.Exp.loc{m})), k, Nat.add(r1, 1n+m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x), w2, g), lets.sim(r1, b1, x, fine, n, c, room, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m, Nt.Wds.snoc(ls, w2), h, Fl.Val.snoc(e, a1), fs, Sp.at.value(x, room, Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, w2, h), Sp.at.local(x, 0n, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w2, h, live, Sh.after.refl(h)), Nt.Exp.loc{m}, a1, Sp.at.last(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w2, h, Re.Tree.of(a1), holds2), K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu))), live, ea, v, 1n+i, j, term, no, good, Se.exp.next(ea, Re.Tree.of(v), ls, h, h, 0n, Sh.after.refl(h), w2, holds), label, drop.next(Val.fields(v), i, a1, b1, drop), K.succ.inj(Fl.Val.length(b1), r1, len), K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu), Sp.good.snoc(e, a1, ge, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu))), ih)); \{}}; \{}} : @r2: Se.Evals(Nt.Exp.field{j, ea, i}, Re.Tree.of(a1), ls, h) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Fl.Val.snoc(e, a1), b1), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.field{j, ea, i}, Sl.Ins.fields(r1, j, ea, 1n+i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r1, 1n+m, Nil{}), Sl.Env.snoc(env, Nt.Exp.loc{m})), k, Nat.add(r1, 1n+m))))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(field.by(v, i, x, fine, h, live, ls, ea, j, a1, term, no, good, label, drop.at(Val.fields(v), i, a1, b1, drop), St.has.of(h, ls, ea, v, Se.exp.eval(ea, x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds))))
    case 0n Fl.Val.con{+a1, +b1}:
      K.zero.succ(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), Fl.Val.length(b1), Equal.sym(Nat, 1n+Fl.Val.length(b1), 0n, len))
    case 1n+(+r1) Fl.Val.nil{}:
      K.zero.succ(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), r1, len)
    case 0n Fl.Val.lab{_}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.rfl{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.opq{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.tup{_, _, _}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.ctor{_, _}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.nat{_}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.u32{_}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.word{_, _}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.odd{_}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.fun{_, _}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.exp{_, _}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.lab{_}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.rfl{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.opq{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.tup{_, _, _}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.ctor{_, _}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.nat{_}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.u32{_}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.word{_, _}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.odd{_}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.fun{_, _}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.exp{_, _}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)

# The case of a constructor
# -------------------------

def Is.load(s: Sl.Fields) -> Bool:
  match s:
    case Sl.Fields.load{}:
      True{}
    case Sl.Fields.let{}:
      False{}

# a constructor that can be a number has its fields in locals
def no.load(-g: Data, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, label: Ss.T(Sd.Name.is_eq(i1, j)), +es: {Sl.Fields.of(Nt.Special.of(j)) == Sl.Fields.load{} : Sl.Fields}, closed: {Is.load(Sl.Fields.of(Nt.Special.of(i1))) == False{} : Bool}) -> g:
  K.ff(g, (%closed : {_ == True{} : Bool}; %Equal.sym(List<&2, Word(8n)>, i1, j, Nm.name.eq(i1, j, label)) : {Is.load(Sl.Fields.of(Nt.Special.of(_))) == True{} : Bool};
    %Equal.sym(Sl.Fields, Sl.Fields.of(Nt.Special.of(j)), Sl.Fields.load{}, es) : {Is.load(_) == True{} : Bool}; {==}))

# the fields of a cell in the local l
def arm.loads(v: Fl.Val, +x: Ss.Fix, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +r: Nat, +j: List<&2, Word(8n)>, +l: Nat, +a: Nat, +ua: Bool, +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.cell(v, a, ua)), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})),
  +es: {Sl.Fields.of(Nt.Special.of(j)) == Sl.Fields.load{} : Sl.Fields}) -> Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room):
  match v:
    case Fl.Val.ctor{+i1, Fl.Val.con{+a1, +b1}}:
      loads.at(r, Fl.Val.con{a1, b1}, x, room, env, k, m, ls, h, e, fs, at, l, 0n, Sv.Val.cell(v, a, ua), Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(v), Fl.Val.con{a1, b1},
        {\{Ss.Here: _ => _ => _ => _ => _ => g2 => g2; \{}} : @h2: Ss.Here -> @g2: {Nt.State.exp(Ss.Here.state(h2), Nt.Exp.loc{l}, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>} -> {Nt.Wds.get(ls, l) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>}}(h, g), solid.of(i1, 1n+Fl.Val.length(b1), no), holds, {==}, len, Sg.view.good(v, good), ge)
    case Fl.Val.ctor{_, Fl.Val.nil{}}:
      By.nat(r, r2 => @len2: {0n == r2 : Nat} -> Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r2, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.nil{}), fs}, room), len2 => (%Equal.sym(Fl.Val, Fl.Val.append(e, Fl.Val.nil{}), e, Op.append.nil(e, ge)) : Sp.At(x, Sp.Pt{env, k, m, ls, h, _, fs}, room); at), +r1 => len2 => K.zero.succ(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.nil{}), fs}, room), r1, len2))(len)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), good)
    case Fl.Val.nat{0n}:
      no.load(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), Nt.Name.zero(), j, label, es, {==})
    case Fl.Val.nat{1n+(+n1)}:
      no.load(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.nat{1n+n1})), fs}, room), Nt.Name.succ(), j, label, es, {==})
    case Fl.Val.u32{U32{+w1}}:
      no.load(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), Nt.Name.u32(), j, label, es, {==})
    case Fl.Val.word{0n, +w1}:
      no.load(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), Pg.Program.name.wnil(), j, label, es, {==})
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      no.load(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.word{1n+n1, WCon{c1, w1}})), fs}, room), Pg.Program.name.wcon(), j, label, es, {==})
    case Fl.Val.lab{_}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), label)
    case Fl.Val.rfl{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), label)
    case Fl.Val.opq{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), label)
    case Fl.Val.tup{_, _, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), label)
    case Fl.Val.odd{_}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), label)
    case Fl.Val.fun{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), label)
    case Fl.Val.exp{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), label)
    case Fl.Val.nil{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), label)
    case Fl.Val.con{_, _}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room), label)

def fields.are(t: Maybe<&2, Fl.View>, h: Ss.T(Sg.Fields.good(t))) -> Ss.T(Re.Val.is_good(View.fields(t), Re.Place.fields{})):
  match t:
    case Some{Fl.View{_, _}}:
      h
    case None{}:
      {==}

# the fields in locals, one after the other
def arm.lets(+v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +live: Ss.Here.live(x, h), +r: Nat, +j: List<&2, Word(8n)>, +ea: Nt.Exp, +term: Ss.T(Fl.Val.is_term(v)), +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Val.fields(v)) == r : Nat}, ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r, m, Nil{}), env), k, Nat.add(r, m)), 0n, i => Sl.Ins.fields(r, j, ea, 0n, i))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r, m, Nil{}), env), k, Nat.add(r, m)), 0n, i => Sl.Ins.fields(r, j, ea, 0n, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
    lets.sim(r, Val.fields(v), x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, ea, v, 0n, j, term, no, good, holds, label, {==}, len, fields.are(Fl.Val.view(v), Sg.view.good(v, good)), ge, ih))

# a value of the name j with r fields is a cell when the case is of no array
def kind.none(v: Fl.Val, +j: List<&2, Word(8n)>, +r: Nat, label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Val.fields(v)) == r : Nat}, no: {Sl.Tree.of(j, r) == Sl.Tree.none{} : Sl.Tree}) -> {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}:
  match v:
    case Fl.Val.ctor{+i1, +us}:
      match us:
        case Fl.Val.con{_, +b}:
          %Equal.sym(List<&2, Word(8n)>, i1, j, Nm.name.eq(i1, j, label)) : {Sl.Tree.of(_, 1n+Fl.Val.length(b)) == Sl.Tree.none{} : Sl.Tree}
          %Equal.sym(Nat, 1n+Fl.Val.length(b), r, len) : {Sl.Tree.of(j, _) == Sl.Tree.none{} : Sl.Tree}
          no
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{_, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{_}:
          {==}
        case Fl.Val.u32{_}:
          {==}
        case Fl.Val.word{_, _}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      K.ff({Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, label)
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      K.ff({Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, label)
    case Fl.Val.exp{_, _}:
      K.ff({Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, label)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      K.ff({Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, label)

def is.leaf(v: Fl.Val, label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), Sl.Name.leaf()))) -> Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}):
  match v:
    case Fl.Val.ctor{+i1, +us}:
      (us, Equal.cong(List<&2, Word(8n)>, Fl.Val, i => Fl.Val.ctor{i, us}, i1, Sl.Name.leaf(), Nm.name.eq(i1, Sl.Name.leaf(), label)))
    case Fl.Val.lab{_}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.rfl{}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.opq{}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.tup{_, _, _}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.odd{_}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.fun{_, _}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.exp{_, _}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.nil{}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.con{_, _}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.nat{0n}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.nat{1n+(+n1)}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.nat{1n+n1} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.u32{U32{_}}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.word{0n, _}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.word{1n+n1, WCon{c1, w1}} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)

def is.node(v: Fl.Val, label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), Sl.Name.node()))) -> Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}):
  match v:
    case Fl.Val.ctor{+i1, +us}:
      (us, Equal.cong(List<&2, Word(8n)>, Fl.Val, i => Fl.Val.ctor{i, us}, i1, Sl.Name.node(), Nm.name.eq(i1, Sl.Name.node(), label)))
    case Fl.Val.lab{_}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.rfl{}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.opq{}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.tup{_, _, _}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.odd{_}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.fun{_, _}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.exp{_, _}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.nil{}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.con{_, _}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.nat{0n}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.nat{1n+(+n1)}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.nat{1n+n1} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.u32{U32{_}}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.word{0n, _}:
      K.ff(Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.word{1n+n1, WCon{c1, w1}} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)

# the code of the case, once the constructor is the right one
def arm.hit(+s: Sl.Fields, +ea: Nt.Exp, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +live: Ss.Here.live(x, h), +r: Nat, +j: List<&2, Word(8n)>, +big: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)),
  +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +len: {Fl.Val.length(Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), es: {Sl.Fields.of(Nt.Special.of(j)) == s : Sl.Fields}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  {\{Sl.Tree.none: +big2 => _ => +et2 => {\{Sl.Fields.load: \{Nt.Exp.loc: +l => holds2 => +g2 => es2 => ih(Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, arm.loads(v, x, room, env, k, m, ls, h, e, fs, at, r, j, l, Sv.Ad.a(a), Sv.Ad.u(a), kind.none(v, j, r, label, len, et2), good, (%val.cell(v, a, kind.none(v, j, r, label, len, et2)) : {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g2), (%val.cell(v, a, kind.none(v, j, r, label, len, et2)) : Ss.Here.holds(h, Re.Tree.of(v), _); hw), label, len, ge, es2)); \{Nt.Exp.imm: +w1 => holds2 => +g2 => es2 => arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.imm{w1}, term, kind.none(v, j, r, label, len, et2), good, holds2, label, len, ge, ih); \{Nt.Exp.reg: +i1 => holds2 => +g2 => es2 => arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.reg{i1}, term, kind.none(v, j, r, label, len, et2), good, holds2, label, len, ge, ih); \{Nt.Exp.load: +x1 => +i1 => holds2 => +g2 => es2 => arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.load{x1, i1}, term, kind.none(v, j, r, label, len, et2), good, holds2, label, len, ge, ih); \{Nt.Exp.field: +k1 => +x1 => +i1 => holds2 => +g2 => es2 => arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.field{k1, x1, i1}, term, kind.none(v, j, r, label, len, et2), good, holds2, label, len, ge, ih); \{Nt.Exp.byte: +x1 => +y1 => holds2 => +g2 => es2 => arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.byte{x1, y1}, term, kind.none(v, j, r, label, len, et2), good, holds2, label, len, ge, ih); \{Nt.Exp.op: +o1 => +x1 => +y1 => holds2 => +g2 => es2 => arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.op{o1, x1, y1}, term, kind.none(v, j, r, label, len, et2), good, holds2, label, len, ge, ih); \{Nt.Exp.if: +o1 => +x1 => +y1 => +u1 => +v1 => holds2 => +g2 => es2 => arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.if{o1, x1, y1, u1, v1}, term, kind.none(v, j, r, label, len, et2), good, holds2, label, len, ge, ih); \{}}}}}}}}}; \{Sl.Fields.let: +ea0 => holds2 => +g2 => es2 => arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, ea0, term, kind.none(v, j, r, label, len, et2), good, holds2, label, len, ge, ih); \{}}} : @s2: Sl.Fields -> @ea2: Nt.Exp -> @holds2: Se.Exp.holds(ea2, Re.Tree.of(v), ls, h) -> @+g2: {Nt.State.exp(Ss.Here.state(h), ea2, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>} -> @es2: {Sl.Fields.of(Nt.Special.of(j)) == s2 : Sl.Fields} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s2, Sl.Tree.none{}, r, j, ea2, m, env, env29 => n29 => Sl.Code.gen(c, env29, k, n29))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(s, ea, holds, g, es); \{Sl.Tree.leaf: +big2 => \{Tuple: +ej => +er => +et2 => {\{Tuple: +us => q0 => (+q3 = {q0 : {v == Fl.Val.ctor{Sl.Name.leaf(), us} : Fl.Val}}; %Equal.sym(Fl.Val, v, Fl.Val.ctor{Sl.Name.leaf(), us}, q3) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(_)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, m, env, env24 => n24 => Sl.Code.gen(c, env24, k, n24))), ls, Ss.Here.state(h), Ss.Fix.fs(x))); +good1 = {(%q3 : Ss.T(Re.Val.is_good(Val.fields(_), Re.Place.fields{})); fields.are(Fl.Val.view(v), Sg.view.good(v, good))) : Ss.T(Re.Val.is_good(us, Re.Place.fields{}))}; {\{Tuple: +u => q02 => (+q2 = {q02 : {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}}; %Equal.sym(Fl.Val, us, Fl.Val.con{u, Fl.Val.nil{}}, q2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, _), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, m, env, env22 => n22 => Sl.Code.gen(c, env22, k, n22))), ls, Ss.Here.state(h), Ss.Fix.fs(x))); Op.leaf.hit(s, ea, r, j, x, fine, n, c, room, env, k, m, ls, h, e, fs, big2, u, Sv.Val.word(v, a), g, (%q2 : Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), _}), Sv.Val.word(v, a)); (%q3 : Ss.Here.holds(h, Re.Tree.of(_), Sv.Val.word(v, a)); hw)), (%q2 : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good1), ge, ih)); \{}} : @two2: Hp.Ex(Fl.Val, u2 => {us == Fl.Val.con{u2, Fl.Val.nil{}} : Fl.Val}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, m, env, env23 => n23 => Sl.Code.gen(c, env23, k, n23))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Op.one.field(us, good1, (%q3 : {Fl.Val.length(Val.fields(_)) == 1n : Nat}; (%er : {Fl.Val.length(Val.fields(v)) == _ : Nat}; len))))); \{}} : @what2: Hp.Ex(Fl.Val, us2 => {v == Fl.Val.ctor{Sl.Name.leaf(), us2} : Fl.Val}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, m, env, env25 => n25 => Sl.Code.gen(c, env25, k, n25))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(is.leaf(v, (%ej : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), _)); label))); \{}}; \{Sl.Tree.node: +big2 => \{Tuple: +ej => +er => +et2 => {\{Tuple: +us3 => q03 => (+q4 = {q03 : {v == Fl.Val.ctor{Sl.Name.node(), us3} : Fl.Val}}; %Equal.sym(Fl.Val, v, Fl.Val.ctor{Sl.Name.node(), us3}, q4) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(_)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, m, env, env26 => n26 => Sl.Code.gen(c, env26, k, n26))), ls, Ss.Here.state(h), Ss.Fix.fs(x))); +good12 = {(%q4 : Ss.T(Re.Val.is_good(Val.fields(_), Re.Place.fields{})); fields.are(Fl.Val.view(v), Sg.view.good(v, good))) : Ss.T(Re.Val.is_good(us3, Re.Place.fields{}))}; {\{Tuple: +u3 => \{Tuple: +v2 => q022 => (+q22 = {q022 : {us3 == Fl.Val.con{u3, Fl.Val.con{v2, Fl.Val.nil{}}} : Fl.Val}}; %Equal.sym(Fl.Val, us3, Fl.Val.con{u3, Fl.Val.con{v2, Fl.Val.nil{}}}, q22) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, _), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, m, env, env222 => n222 => Sl.Code.gen(c, env222, k, n222))), ls, Ss.Here.state(h), Ss.Fix.fs(x))); Op.node.hit(s, ea, r, j, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u3, v2, Sv.Val.word(v, a), g, (%q22 : Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), _}), Sv.Val.word(v, a)); (%q4 : Ss.Here.holds(h, Re.Tree.of(_), Sv.Val.word(v, a)); hw)), (%q22 : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good12), ge, ih)); \{}}; \{}} : @two22: Hp.Ex(Fl.Val, u22 => Hp.Ex(Fl.Val, v3 => {us3 == Fl.Val.con{u22, Fl.Val.con{v3, Fl.Val.nil{}}} : Fl.Val})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us3), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, m, env, env232 => n232 => Sl.Code.gen(c, env232, k, n232))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Op.two.fields(us3, good12, (%q4 : {Fl.Val.length(Val.fields(_)) == 2n : Nat}; (%er : {Fl.Val.length(Val.fields(v)) == _ : Nat}; len))))); \{}} : @what3: Hp.Ex(Fl.Val, us4 => {v == Fl.Val.ctor{Sl.Name.node(), us4} : Fl.Val}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, m, env, env27 => n27 => Sl.Code.gen(c, env27, k, n27))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(is.node(v, (%ej : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), _)); label))); \{}}; \{}}}} : @t2: Sl.Tree -> @+big2: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Vf.Tree.room(t2), room)) -> @what4: Mk.Is.of(t2, j, r) -> @+et2: {Sl.Tree.of(j, r) == t2 : Sl.Tree} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, t2, r, j, ea, m, env, env210 => n210 => Sl.Code.gen(c, env210, k, n210))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Sl.Tree.of(j, r), big, Mk.of(j, r), {==})

# The three codes
# ---------------

# what Flow does when the name is the right one (b1), and the number of fields us too (b2)
def Arm.step(b1: Bool, b2: Bool, us: Fl.Val, c: Fl.Code, o: Fl.Code, d: Fl.Code, e: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.Step:
  match b1 b2:
    case True{} True{}:
      Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}
    case True{} False{}:
      Fl.Step.next{Fl.State{o, e, fs}}
    case False{} _:
      Fl.Step.next{Fl.State{d, e, fs}}

# the run of the tests of an arm; the first two codes are used when their tests say so
def arm.run(only: Bool, b1: Bool, b2: Bool, +x: Ss.Fix, +n: Nat, +us: Fl.Val, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +j: List<&2, Word(8n)>, +r: Nat, +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t1: {Nt.Test.run(Nt.Test.ctor{j}, w, Nt.Wd.none{}) == Some{b1} : Maybe<&2, Bool>}, t2: Ss.T(b1) -> {Nt.Test.run(Nt.Test.count{j, r}, w, Nt.Wd.none{}) == Some{b2} : Maybe<&2, Bool>},
  t3: {Nt.Test.run(Nt.Test.exact{j, r}, w, Nt.Wd.none{}) == Some{Bool.and(b1, b2)} : Maybe<&2, Bool>}, +z1: Nt.Ins, +z2: Nt.Ins, +z3: Nt.Ins, same: Ss.T(only) -> Ss.T(b1) -> Ss.T(Bool.not(b2)) -> {Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)) == Nt.Ins.run(n, z2, ls, Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res},
  i1: Ss.T(b1) -> Ss.T(b2) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, z1, ls, Ss.Here.state(h), Ss.Fix.fs(x))), i2: Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Nt.Ins.run(n, z2, ls, Ss.Here.state(h), Ss.Fix.fs(x))), i3: Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Arm.step(b1, b2, us, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(only, j, r, ea, z1, z2, z3), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match only b1 b2:
    case True{} True{} True{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exact{j, r}, ea, Sl.Exp.any(), z1, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z1, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, only, Nt.Test.exact{j, r}, ea, z1, z3, ls, h, Ss.Fix.fs(x), w, g, t3), i1({==}, {==}))
    case True{} True{} False{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exact{j, r}, ea, Sl.Exp.any(), z1, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, b2, Nt.Test.exact{j, r}, ea, z1, z3, ls, h, Ss.Fix.fs(x), w, g, t3), St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z2, ls, Ss.Here.state(h), Ss.Fix.fs(x)), same({==}, {==}, {==}), i2))
    case True{} False{} _:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exact{j, r}, ea, Sl.Exp.any(), z1, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, b1, Nt.Test.exact{j, r}, ea, z1, z3, ls, h, Ss.Fix.fs(x), w, g, t3), i3)
    case False{} True{} True{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{j}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, b1, Nt.Test.ctor{j}, ea, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, Ss.Fix.fs(x), w, g, t1), St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z1, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, b1, Nt.Test.count{j, r}, ea, z1, z2, ls, h, Ss.Fix.fs(x), w, g, t2({==})), i1({==}, {==})))
    case False{} True{} False{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{j}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, b1, Nt.Test.ctor{j}, ea, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, Ss.Fix.fs(x), w, g, t1), St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z2, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, only, Nt.Test.count{j, r}, ea, z1, z2, ls, h, Ss.Fix.fs(x), w, g, t2({==})), i2))
    case False{} False{} _:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{j}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, only, Nt.Test.ctor{j}, ea, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, Ss.Fix.fs(x), w, g, t1), i3)

# a code that is stuck
def stuck.code(o: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, h: Ss.T(Sl.Code.is_stuck(o))) -> {Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}:
  match o:
    case Fl.Code.stuck{}:
      {==}
    case Fl.Code.op{_, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.push{_, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.open{_, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.split{_, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.unpair{_, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.pair{_, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.data{_, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.rfl{_, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.mat{_, _, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.norm{_, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.more{_, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.num{_, _, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.test{_, _, _, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.len{_, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.at{_, _, _, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.ret{_}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.eval{_}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.app{_, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.apply{_, _, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.jump{_, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.min{_, _}:
      K.ff({Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)

def exact.test(+v: Fl.Val, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +r: Nat, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), name: {Sv.View.label(Fl.Val.view(v)) == Some{i1} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Nt.Test.run(Nt.Test.exact{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Bool.and(Sd.Name.is_eq(i1, j), Nat.is_eq(r, Fl.Val.length(Val.fields(v))))} : Maybe<&2, Bool>}:
  %count.fields(Fl.Val.view(v)) : {Nt.Test.run(Nt.Test.exact{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Bool.and(Sd.Name.is_eq(i1, j), Nat.is_eq(r, _))} : Maybe<&2, Bool>}
  %name : {Nt.Test.run(Nt.Test.exact{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(_, j), Nat.is_eq(r, Sv.View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}
  Sk.test.exact(v, j, r, a, term)

def count.test(+v: Fl.Val, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +r: Nat, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), name: {Sv.View.label(Fl.Val.view(v)) == Some{i1} : Maybe<&2, List<&2, Word(8n)>>}, label: Ss.T(Sd.Name.is_eq(i1, j))) ->
  {Nt.Test.run(Nt.Test.count{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Nat.is_eq(r, Fl.Val.length(Val.fields(v)))} : Maybe<&2, Bool>}:
  %count.fields(Fl.Val.view(v)) : {Nt.Test.run(Nt.Test.count{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Nat.is_eq(r, _)} : Maybe<&2, Bool>}
  %label : {Nt.Test.run(Nt.Test.count{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Nt.Test.count.if(_, r, Sv.View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}
  %name : {Nt.Test.run(Nt.Test.count{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(_, j), r, Sv.View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}
  Sk.test.count(v, j, r, a, term)

# Values of one name in the cases of others
# ----------------------------------------

# the word w is one of the name i1: of a constructor whose number of fields is not r, or of a pair
# that is none
def Named(+w: Nt.Wd, +i1: List<&2, Word(8n)>, +r: Nat) -> Data:
  Either<&2, &2, {w == Nt.Wd.odd{i1} : Nt.Wd}, Sigma<&2, &2, Fl.Val, v => Sigma<&2, &2, Sv.Ad, a => Sigma<&2, &2, {w == Sv.Val.word(v, a) : Nt.Wd}, _ => Sigma<&2, &2, Ss.T(Fl.Val.is_term(v)), _ => Sigma<&2, &2, {Sv.View.label(Fl.Val.view(v)) == Some{i1} : Maybe<&2, List<&2, Word(8n)>>}, _ => {Nat.is_eq(r, Fl.Val.length(Val.fields(v))) == False{} : Bool}>>>>>>

# a pair that is no constructor is seen as itself
def seen.odd(t: Sl.Tree, +o: Nt.Test, +i1: List<&2, Word(8n)>) -> {Nt.Test.run(o, Sk.Seen(t, Nt.Wd.odd{i1}), Nt.Wd.none{}) == Nt.Test.run(o, Nt.Wd.odd{i1}, Nt.Wd.none{}) : Maybe<&2, Bool>}:
  match t:
    case Sl.Tree.none{}:
      {==}
    case Sl.Tree.leaf{}:
      {==}
    case Sl.Tree.node{}:
      {==}

# the test for an array says if w is one
def named.known(+w: Nt.Wd, +i1: List<&2, Word(8n)>, +r: Nat, h: Named(w, i1, r)) -> Sk.Is.known(w):
  match h:
    case Inl{e}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.odd{i1}, e) : Sk.Is.known(_)
      {==}
    case Inr{Tuple{+v, Tuple{+a, Tuple{e, Tuple{t, _}}}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), e) : Sk.Is.known(_)
      Sk.known(v, a, t)

# the label test
def named.ctor(+w: Nt.Wd, +i1: List<&2, Word(8n)>, +r: Nat, +i: List<&2, Word(8n)>, h: Named(w, i1, r)) -> {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{Sd.Name.is_eq(i1, i)} : Maybe<&2, Bool>}:
  match h:
    case Inl{e}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.odd{i1}, e) : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{Sd.Name.is_eq(i1, i)} : Maybe<&2, Bool>}
      seen.odd(Sl.Tree.named(i), Nt.Test.ctor{i}, i1)
    case Inr{Tuple{+v, Tuple{+a, Tuple{e, Tuple{t, Tuple{+name, _}}}}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), e) : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{Sd.Name.is_eq(i1, i)} : Maybe<&2, Bool>}
      %name : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Nt.Label.is(_, i)} : Maybe<&2, Bool>}
      Sk.test.ctor(v, i, a, t)

# a case that is not for w: b says if the name fits
def arm.pass(only: Bool, b: Bool, +i: List<&2, Word(8n)>, +r: Nat, +ea: Nt.Exp, +z1: Nt.Ins, +z2: Nt.Ins, +z3: Nt.Ins, +z: Nt.Ins, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t1: {Nt.Test.run(Nt.Test.ctor{i}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}, t2: Ss.T(b) -> {Nt.Test.run(Nt.Test.count{i, r}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t3: {Nt.Test.run(Nt.Test.exact{i, r}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  e2: Ss.T(b) -> {Nt.Ins.run(n, z2, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs) : Nt.Res}, e3: {Nt.Ins.run(n, z3, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs) : Nt.Res}) ->
  {Nt.Ins.run(n, Sl.Arm.ins(only, i, r, ea, z1, z2, z3), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs) : Nt.Res}:
  match only b:
    case True{} _:
      Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exact{i, r}, ea, Sl.Exp.any(), z1, z3}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z3, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs), St.run.one(n, False{}, Nt.Test.exact{i, r}, ea, z1, z3, ls, h, fs, w, g, t3), e3)
    case False{} True{}:
      Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{i}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs),
        St.run.one(n, b, Nt.Test.ctor{i}, ea, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, fs, w, g, t1),
        Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z2, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs), St.run.one(n, only, Nt.Test.count{i, r}, ea, z1, z2, ls, h, fs, w, g, t2({==})), e2({==})))
    case False{} False{}:
      Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{i}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z3, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs),
        St.run.one(n, only, Nt.Test.ctor{i}, ea, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, fs, w, g, t1), e3)

def not.false(b: Bool, h: Ss.T(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({b == False{} : Bool}, h)
    case False{}:
      {==}

def atom.same(a: Fl.Atom, b: Fl.Atom, h: Ss.T(Sl.Atom.is_same(a, b))) -> {a == b : Fl.Atom}:
  match a b:
    case Fl.Atom.loc{+i} Fl.Atom.loc{+j}:
      Equal.cong(Nat, Fl.Atom, n => Fl.Atom.loc{n}, i, j, K.eq.nat(i, j, h))
    case Fl.Atom.loc{_} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{_} Fl.Atom.loc{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{_} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)

# FACT: a code that has no result for w runs as a stuck one
def without.run(l: Nat, c: Fl.Code, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +ij: {i1 == j : List<&2, Word(8n)>}, +named: Named(w, i1, r),
  +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: Ss.T(Sl.Code.is_without(l, c, a, j, r))) ->
  {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}:
  match l c:
    case 0n Fl.Code.stuck{}:
      {==}
    case 1n+_ Fl.Code.stuck{}:
      {==}
    case 1n+(+p) Fl.Code.arm{+b, +i, +q, +c1, +o1, +d1}:
      +x2 = Sl.Arm.is_apart(Nat.is_eq(q, r), o1, i, j)
      +x3 = Sl.Code.is_without(p, d1, a, j, r)
      +t2 = K.and.r(Sl.Atom.is_same(a, b), Bool.and(x2, x3), t)
      +gb = {(%atom.same(a, b, K.and.l(Sl.Atom.is_same(a, b), Bool.and(x2, x3), t)) : {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, _), ls) == Some{w} : Maybe<&2, Nt.Wd>}; g) : {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{w} : Maybe<&2, Nt.Wd>}}
      +ea = Sl.Atom.exp(env, b)
      +g1 = Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(i)), Sl.Tree.of(i, q), q, i, ea, m, env, env2 => n2 => Sl.Code.gen(c1, env2, k, n2))
      +g2 = Sl.Code.gen(o1, env, k, m)
      +g3 = Sl.Code.gen(d1, env, k, m)
      +only = Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(i)), o1, d1, b, i, q)
      %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or3(g1, g2, g3, ch => co => cm => Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), ch, co, cm))), Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), Sn.Gen.code(g1), Sn.Gen.code(g2), Sn.Gen.code(g3)), Sn.code.or3(g1, g2, g3, ch => co => cm => Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), ch, co, cm))) :
        {Nt.Ins.run(n, _, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}
      By.bool.of(Nat.is_eq(q, r), same => @+t3: Ss.T(Sl.Arm.is_apart(same, o1, i, j)) -> {Nt.Ins.run(n, Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), Sn.Gen.code(g1), Sn.Gen.code(Sl.Code.gen(o1, env, k, m)), Sn.Gen.code(g3)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, +es => +t3 => (%Equal.sym(Nat, q, r, K.eq.nat(q, r, es)) : {Nt.Ins.run(n, Sl.Arm.ins(only, i, _, Sl.Exp.seen(Sl.Tree.named(i), ea), Sn.Gen.code(g1), Sn.Gen.code(Sl.Code.gen(o1, env, k, m)), Sn.Gen.code(g3)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}; arm.pass(only, Sd.Name.is_eq(i1, i), i, r, Sl.Exp.seen(Sl.Tree.named(i), ea), Sn.Gen.code(g1), Sn.Gen.code(Sl.Code.gen(o1, env, k, m)), Sn.Gen.code(g3), Sl.Ins.stuck(), n, ls, h, fs, Sk.Seen(Sl.Tree.named(i), w), Sk.seen.exp(Sl.Tree.named(i), h, ea, ls, w, gb, named.known(w, i1, r, named)), named.ctor(w, i1, r, i, named), l2 => {\{Inl: e3 => (%Equal.sym(Nt.Wd, w, Nt.Wd.odd{i1}, e3) : {Nt.Test.run(Nt.Test.count{i, r}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; seen.odd(Sl.Tree.named(i), Nt.Test.count{i, r}, i1)); \{Inr: \{Tuple: +v3 => \{Tuple: +a4 => \{Tuple: e3 => \{Tuple: t6 => \{Tuple: +name3 => few2 => (%Equal.sym(Nt.Wd, w, Sv.Val.word(v3, a4), e3) : {Nt.Test.run(Nt.Test.count{i, r}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; %few2 : {Nt.Test.run(Nt.Test.count{i, r}, Sk.Seen(Sl.Tree.named(i), Sv.Val.word(v3, a4)), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; count.test(v3, i1, i, r, a4, t6, name3, l2)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @h4: Named(w, i1, r) -> {Nt.Test.run(Nt.Test.count{i, r}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}}(named), {\{Inl: e2 => (%Equal.sym(Nt.Wd, w, Nt.Wd.odd{i1}, e2) : {Nt.Test.run(Nt.Test.exact{i, r}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; seen.odd(Sl.Tree.named(i), Nt.Test.exact{i, r}, i1)); \{Inr: \{Tuple: +v2 => \{Tuple: +a3 => \{Tuple: e2 => \{Tuple: t5 => \{Tuple: +name2 => few => (%Equal.sym(Nt.Wd, w, Sv.Val.word(v2, a3), e2) : {Nt.Test.run(Nt.Test.exact{i, r}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.exact{i, r}, Sk.Seen(Sl.Tree.named(i), Sv.Val.word(v2, a3)), Nt.Wd.none{}), Some{Bool.and(Sd.Name.is_eq(i1, i), Nat.is_eq(r, Fl.Val.length(Val.fields(v2))))}, Some{False{}}, exact.test(v2, i1, i, r, a3, t5, name2), (%Equal.sym(Bool, Nat.is_eq(r, Fl.Val.length(Val.fields(v2))), False{}, few) : {Some{Bool.and(Sd.Name.is_eq(i1, i), _)} == Some{False{}} : Maybe<&2, Bool>}; %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(i1, i), False{}), False{}, K.and.f(Sd.Name.is_eq(i1, i))) : {Some{_} == Some{False{}} : Maybe<&2, Bool>}; {==}))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @h3: Named(w, i1, r) -> {Nt.Test.run(Nt.Test.exact{i, r}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}}(named), _ => (%Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Code.gen(o1, env, k, m)), Sl.Ins.stuck(), stuck.code(o1, env, k, m, t3)) : {Nt.Ins.run(n, _, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}; {==}), without.run(p, d1, a, j, r, env, k, m, n, ls, h, fs, w, i1, ij, named, g, K.and.r(x2, x3, t2)))), +es => +t3 => (+ne = {(%Equal.sym(List<&2, Word(8n)>, i1, j, ij) : {Sd.Name.is_eq(_, i) == False{} : Bool}; Np.name.sym(i, j, (%Np.same.is(i, j) : {_ == False{} : Bool}; not.false(Na.Name.same(i, j), t3) : {Sd.Name.is_eq(i, j) == False{} : Bool}))) : {Sd.Name.is_eq(i1, i) == False{} : Bool}}; arm.pass(only, False{}, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), Sn.Gen.code(g1), Sn.Gen.code(Sl.Code.gen(o1, env, k, m)), Sn.Gen.code(g3), Sl.Ins.stuck(), n, ls, h, fs, Sk.Seen(Sl.Tree.named(i), w), Sk.seen.exp(Sl.Tree.named(i), h, ea, ls, w, gb, named.known(w, i1, r, named)), (%ne : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; named.ctor(w, i1, r, i, named)), l2 => K.ff({Nt.Test.run(Nt.Test.count{i, q}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, l2), {\{Inl: e => (%Equal.sym(Nt.Wd, w, Nt.Wd.odd{i1}, e) : {Nt.Test.run(Nt.Test.exact{i, q}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; seen.odd(Sl.Tree.named(i), Nt.Test.exact{i, q}, i1)); \{Inr: \{Tuple: +v => \{Tuple: +a2 => \{Tuple: e => \{Tuple: t4 => \{Tuple: +name => _ => (%Equal.sym(Nt.Wd, w, Sv.Val.word(v, a2), e) : {Nt.Test.run(Nt.Test.exact{i, q}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.exact{i, q}, Sk.Seen(Sl.Tree.named(i), Sv.Val.word(v, a2)), Nt.Wd.none{}), Some{Bool.and(Sd.Name.is_eq(i1, i), Nat.is_eq(q, Fl.Val.length(Val.fields(v))))}, Some{False{}}, exact.test(v, i1, i, q, a2, t4, name), (%Equal.sym(Bool, Sd.Name.is_eq(i1, i), False{}, ne) : {Some{Bool.and(_, Nat.is_eq(q, Fl.Val.length(Val.fields(v))))} == Some{False{}} : Maybe<&2, Bool>}; {==}))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: Named(w, i1, r) -> {Nt.Test.run(Nt.Test.exact{i, q}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}}(named), l2 => K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(o1, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, l2), without.run(p, d1, a, j, r, env, k, m, n, ls, h, fs, w, i1, ij, named, g, K.and.r(x2, x3, t2)))))(K.and.l(x2, x3, t2))
    case 0n Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.op{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.op{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.push{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.push{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.open{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.open{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.split{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.split{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.unpair{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.unpair{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.pair{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.pair{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.data{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.data{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.rfl{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.rfl{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.mat{_, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.mat{_, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.norm{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.norm{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.more{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.more{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.num{_, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.num{_, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.test{_, _, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.test{_, _, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.len{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.len{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.at{_, _, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.at{_, _, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.put{_, _, _, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.put{_, _, _, _, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.ret{_}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.ret{_}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.eval{_}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.eval{_}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.app{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.app{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.apply{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.apply{_, _, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.jump{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.jump{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.min{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(_) Fl.Code.min{_, _}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)

# the third code runs as the second one, for a value of the name j with another number of fields
def out.same(+l: Nat, +o: Fl.Code, +d: Fl.Code, +b: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +named: Named(w, i1, r), +ea: Nt.Exp, +eb: {Sl.Atom.exp(env, b) == ea : Nt.Exp},
  +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: Ss.T(Sl.Code.is_stuck(o) && Sl.Code.is_without(l, d, b, j, r)), +q: Ss.T(Sd.Name.is_eq(i1, j))) -> {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), ls, Ss.Here.state(h), fs) : Nt.Res}:
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sl.Ins.stuck(), stuck.code(o, env, k, m, K.and.l(Sl.Code.is_stuck(o), Sl.Code.is_without(l, d, b, j, r), t))) : {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, _, ls, Ss.Here.state(h), fs) : Nt.Res}
  without.run(l, d, b, j, r, env, k, m, n, ls, h, fs, w, i1, Np.name.eq(i1, j, q), named,
    (%Equal.sym(Nt.Exp, Sl.Atom.exp(env, b), ea, eb) : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{w} : Maybe<&2, Nt.Wd>}; g), K.and.r(Sl.Code.is_stuck(o), Sl.Code.is_without(l, d, b, j, r), t))

# for a constructor of the name i1
def arm.view(+v: Fl.Val, +i1: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +big: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +live: Ss.Here.live(x, h), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), +ea: Nt.Exp, +b: Fl.Atom, +eb: {Sl.Atom.exp(env, b) == ea : Nt.Exp}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), +name: {Sv.View.label(Fl.Val.view(v)) == Some{i1} : Maybe<&2, List<&2, Word(8n)>>},
  flow: {Fl.Step.arm(v, j, r, c, o, d, e, fs) == Fl.Step.arm.if(Sd.Name.is_eq(i1, j), r, Val.fields(v), c, o, d, e, fs) : Fl.Step}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: Sn.Sim(x, n, o, Sp.Pt{env, k, m, ls, h, e, fs}), i3: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(v, j, r, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  +us = Val.fields(v)
  +b1 = Sd.Name.is_eq(i1, j)
  +b2 = Nat.is_eq(r, Fl.Val.length(us))
  %Equal.sym(Fl.Step, Fl.Step.arm(v, j, r, c, o, d, e, fs), Arm.step(b1, b2, us, c, o, d, e, fs), Equal.trans(Fl.Step, Fl.Step.arm(v, j, r, c, o, d, e, fs), Fl.Step.arm.if(b1, r, us, c, o, d, e, fs), Arm.step(b1, b2, us, c, o, d, e, fs), flow, {\{True: \{True: q2 => (%Equal.sym(Bool, Nat.is_eq(r, Fl.Val.length(us)), True{}, q2) : {Fl.Step.arm.hit(_, us, c, o, e, fs) == Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}} : Fl.Step}; {==}); \{False: q2 => (%Equal.sym(Bool, Nat.is_eq(r, Fl.Val.length(us)), False{}, q2) : {Fl.Step.arm.hit(_, us, c, o, e, fs) == Fl.Step.next{Fl.State{o, e, fs}} : Fl.Step}; {==}); \{}}}; \{False: _ => q2 => {==}; \{}}} : @b12: Bool -> @b22: Bool -> @q2: {Nat.is_eq(r, Fl.Val.length(us)) == b22 : Bool} -> {Fl.Step.arm.if(b12, r, us, c, o, d, e, fs) == Arm.step(b12, b22, us, c, o, d, e, fs) : Fl.Step}}(b1, b2, {==}))) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, _, Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  arm.run(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), b1, b2, x, n, us, c, o, d, e, fs, j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), ls, h, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Sk.seen.exp(Sl.Tree.named(j), h, ea, ls, Sv.Val.word(v, a), g, Sk.known(v, a, term)),
    (%name : {Nt.Test.run(Nt.Test.ctor{j}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Nt.Label.is(_, j)} : Maybe<&2, Bool>}; Sk.test.ctor(v, j, a, term)),
    b => count.test(v, i1, j, r, a, term, name, b),
    exact.test(v, i1, j, r, a, term, name),
    Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), p => q => z => out.same(Sl.Arm.reach(Sl.Fields.of(Nt.Special.of(j))), o, d, b, j, r, env, k, m, n, ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), i1, Inr{(v, (a, ({==}, (term, (name, not.false(Nat.is_eq(r, Fl.Val.length(us)), z))))))}, ea, eb, g, p, q),
    p => q => arm.hit(Sl.Fields.of(Nt.Special.of(j)), ea, v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, big, a, term, good, holds, g, hw,
      (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sv.View.label(Fl.Val.view(v)), Some{i1}, name) : Ss.T(Nt.Label.is(_, j)); p), Equal.sym(Nat, r, Fl.Val.length(us), K.eq.nat(r, Fl.Val.length(us), q)), ge, {==}, ih),
    i2, i3)

def arm.use(v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +big: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +live: Ss.Here.live(x, h), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), +ea: Nt.Exp, +b: Fl.Atom, +eb: {Sl.Atom.exp(env, b) == ea : Nt.Exp}, +a: Sv.Ad, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: Sn.Sim(x, n, o, Sp.Pt{env, k, m, ls, h, e, fs}), i3: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(v, j, r, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.ctor{+i1, +us}:
      arm.view(v, i1, x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.nat{0n}:
      arm.view(v, Nt.Name.zero(), x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.nat{1n+(+n1)}:
      arm.view(Fl.Val.nat{1n+n1}, Nt.Name.succ(), x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.u32{U32{+w1}}:
      arm.view(v, Nt.Name.u32(), x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.word{0n, +w1}:
      arm.view(v, Pg.Program.name.wnil(), x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      arm.view(Fl.Val.word{1n+n1, WCon{c1, w1}}, Pg.Program.name.wcon(), x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.lab{_}:
      Inl{(0n, {==})}
    case Fl.Val.rfl{}:
      Inl{(0n, {==})}
    case Fl.Val.opq{}:
      Inl{(0n, {==})}
    case Fl.Val.tup{_, _, _}:
      Inl{(0n, {==})}
    case Fl.Val.odd{+k1}:
      +us2 = {Fl.Val.nil{} : Fl.Val}
      +b1 = Sd.Name.is_eq(k1, j)
      +b2 = {False{} : Bool}
      %Equal.sym(Fl.Step, Fl.Step.pick(b1, o, d, e, fs), Arm.step(b1, b2, us2, c, o, d, e, fs), By.bool(b1, b12 => {Fl.Step.pick(b12, o, d, e, fs) == Arm.step(b12, False{}, us2, c, o, d, e, fs) : Fl.Step}, {==}, {==})) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, _, Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env22 => n22 => Sl.Code.gen(c, env22, k, n22))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      arm.run(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), b1, b2, x, n, us2, c, o, d, e, fs, j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), ls, h, Sk.Seen(Sl.Tree.named(j), Nt.Wd.odd{k1}), Sk.seen.exp(Sl.Tree.named(j), h, ea, ls, Nt.Wd.odd{k1}, g, {==}), seen.odd(Sl.Tree.named(j), Nt.Test.ctor{j}, k1), b3 => seen.odd(Sl.Tree.named(j), Nt.Test.count{j, r}, k1), (%Equal.sym(Bool, Bool.and(b1, False{}), False{}, K.and.f(b1)) : {Nt.Test.run(Nt.Test.exact{j, r}, Sk.Seen(Sl.Tree.named(j), Nt.Wd.odd{k1}), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; seen.odd(Sl.Tree.named(j), Nt.Test.exact{j, r}, k1)), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env22 => n22 => Sl.Code.gen(c, env22, k, n22))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), p => q2 => z => out.same(Sl.Arm.reach(Sl.Fields.of(Nt.Special.of(j))), o, d, b, j, r, env, k, m, n, ls, h, Ss.Fix.fs(x), Nt.Wd.odd{k1}, k1, Inl{{==}}, ea, eb, g, p, q2), p => q2 => K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us2), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env22 => n22 => Sl.Code.gen(c, env22, k, n22))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), q2), i2, i3)
    case Fl.Val.fun{_, _}:
      Inl{(0n, {==})}
    case Fl.Val.exp{_, _}:
      Inl{(0n, {==})}
    case Fl.Val.nil{}:
      Inl{(0n, {==})}
    case Fl.Val.con{_, _}:
      Inl{(0n, {==})}

def ends.or3(-x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +g: Sl.Gen, +i: Sl.Gen, +l: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  h: Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, f(Sn.Gen.code(g), Sn.Gen.code(i), Sn.Gen.code(l)), ls, s, fs))) -> Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.or3(g, i, l, f)), ls, s, fs)):
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or3(g, i, l, f)), f(Sn.Gen.code(g), Sn.Gen.code(i), Sn.Gen.code(l)), Sn.code.or3(g, i, l, f)) : Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, _, ls, s, fs))
  h

def sim.arm(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +big: Sp.At(x, p, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: Sn.Sim(x, n, o, p), i3: Sn.Sim(x, n, d, p)) ->
  Sn.Sim(x, n, Fl.Code.arm{b, j, r, c, o, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.arm{b, j, r, c, o, d}, e, fs} : Fl.State}
      +ea = Sl.Atom.exp(env, b)
      ends.or3(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2)), Sl.Code.gen(o, env, k, m), Sl.Code.gen(d, env, k, m), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), ch, co, cm), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.any(x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, v => Fl.Step.arm(v, j, r, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.any.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.arm(v, j, r, c, o, d, e, fs), {==}, {==}),
          +v => +a => +ev => given => {\{Tuple: good => \{Tuple: g => hw => \{Tuple: holds => _ => arm.use(v, x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, {\{Tuple: live => _ => live; \{}} : @at2: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room) -> Ss.Here.live(x, h)}(at), {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: ge => _ => ge; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @at3: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room) -> Ss.T(Re.Val.is_good(e, Re.Place.held{}))}(at), Sl.Atom.exp(env, b), b, {==}, a, good, holds, g, hw, ih, i2, i3); \{}}; \{}}; \{}} : @given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a) -> @hold2: Gc.And(Se.Exp.holds(Sl.Atom.exp(env, b), Re.Tree.of(v), ls, h), Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(v, j, r, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, b)), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sl.Atom.exp(env, b), m, env, env23 => n23 => Sl.Code.gen(c, env23, k, n23))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(given, Sn.atom.holds(b, p, x, room, at, fits, v, ev))))
