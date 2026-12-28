# selection: the constructor that is read in a value
# ==================================================
#
# The code Rt.Ctor(e, c) binds the constructor that the value of e is, and goes on with c. For
# pairs it is the constructor that Rt.strict makes of them, whose fields are at fixed words of
# the memory (law strict). Dr.Val.read says which one it is.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./sim_good.bend as Sg
import ../../Names/impl.bend as Na
import ./sim_seen.bend as Sk
import ./sim_arm.bend as Sm
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./strict_fields.bend as Sf
import ./strict.bend as St

# What Rt.strict makes
# --------------------

# at most n good fields
def Few(m: Maybe<&2, Fl.Val>, +n: Nat) -> Data:
  match m:
    case Some{+vs}:
      Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.Le(Fl.Val.length(vs), n))
    case None{}:
      Unit

def few.end(b: Bool, +n: Nat) -> Few(Fl.Fields.end(b), n):
  match b:
    case True{}:
      ({==}, K.le.of_zero(n))
    case False{}:
      Unit{}

def few.con(m: Maybe<&2, Fl.Val>, +a: Fl.Val, +n: Nat, +ta: Ss.T(Fl.Val.is_term(a)), +ga: Ss.T(Re.Val.is_good(a, Re.Place.value{})), h: Few(m, n)) -> Few(Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, m), 1n+n):
  match m h:
    case Some{+vs} Tuple{g, le}:
      (K.and.i(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(vs, Re.Place.fields{}), K.and.i(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), ta, ga), g), le)
    case None{} _:
      Unit{}

def few.ctor(ok: Bool, +k: List<&2, Word(8n)>, +vs: Fl.Val, +n: Nat, g: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), e: {Nat.is_lt(Fl.Val.length(vs), n) == ok : Bool}) -> Few(Fl.Fields.ctor(ok, Fl.Val.con{Fl.Val.lab{k}, vs}), n):
  match ok:
    case True{}:
      (g, K.lt.le(Fl.Val.length(vs), n, e))
    case False{}:
      Unit{}

def few.pick(b: Bool, m: Maybe<&2, Fl.Val>, +n: Nat, h: Few(m, n)) -> Few(Bool.pick(Maybe<&2, Fl.Val>, b, None{}, m), n):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h

def few.view(c: Maybe<&2, Fl.View>, +n: Nat, g: Ss.T(Sg.Fields.good(c))) -> Few(Ds.Fields.open(c, n), n):
  match c:
    case Some{Fl.View{+k, +vs}}:
      few.pick(Ds.View.leaf(Some{Fl.View{k, vs}}), Fl.Fields.view(Some{Fl.View{k, vs}}, n), n, few.ctor(Nat.is_lt(Fl.Val.length(vs), n), k, vs, n, g, {==}))
    case None{}:
      Unit{}

# the fields that the pairs of a good value hold
def few.fields(n: Nat, v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Few(Ds.Strict.fields(n, v), n):
  match n v:
    case +n0 Fl.Val.lab{+k}:
      few.end(Sd.Name.is_eq(k, Rf.Unit.name()), n0)
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      few.con(Ds.Strict.fields(p, b), a, p, Rf.tup.a(a, b, good), Rf.tup.ga(a, b, good), few.fields(p, b, Rf.tup.gb(a, b, good)))
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q0{}, +a, +b}:
      Unit{}
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q2{}, +a, +b}:
      Unit{}
    case 0n Fl.Val.tup{+q, +a, +b}:
      Unit{}
    case 0n Fl.Val.rfl{}:
      few.view(Fl.Val.view(Fl.Val.rfl{}), 0n, Sg.view.good(Fl.Val.rfl{}, good))
    case 1n+(+p) Fl.Val.rfl{}:
      few.view(Fl.Val.view(Fl.Val.rfl{}), 1n+p, Sg.view.good(Fl.Val.rfl{}, good))
    case 0n Fl.Val.opq{}:
      few.view(Fl.Val.view(Fl.Val.opq{}), 0n, Sg.view.good(Fl.Val.opq{}, good))
    case 1n+(+p) Fl.Val.opq{}:
      few.view(Fl.Val.view(Fl.Val.opq{}), 1n+p, Sg.view.good(Fl.Val.opq{}, good))
    case 0n Fl.Val.ctor{+k0, +vs0}:
      few.view(Fl.Val.view(Fl.Val.ctor{k0, vs0}), 0n, Sg.view.good(Fl.Val.ctor{k0, vs0}, good))
    case 1n+(+p) Fl.Val.ctor{+k0, +vs0}:
      few.view(Fl.Val.view(Fl.Val.ctor{k0, vs0}), 1n+p, Sg.view.good(Fl.Val.ctor{k0, vs0}, good))
    case 0n Fl.Val.nat{+n0}:
      few.view(Fl.Val.view(Fl.Val.nat{n0}), 0n, Sg.view.good(Fl.Val.nat{n0}, good))
    case 1n+(+p) Fl.Val.nat{+n0}:
      few.view(Fl.Val.view(Fl.Val.nat{n0}), 1n+p, Sg.view.good(Fl.Val.nat{n0}, good))
    case 0n Fl.Val.u32{+u0}:
      few.view(Fl.Val.view(Fl.Val.u32{u0}), 0n, Sg.view.good(Fl.Val.u32{u0}, good))
    case 1n+(+p) Fl.Val.u32{+u0}:
      few.view(Fl.Val.view(Fl.Val.u32{u0}), 1n+p, Sg.view.good(Fl.Val.u32{u0}, good))
    case 0n Fl.Val.word{+n0, +w0}:
      few.view(Fl.Val.view(Fl.Val.word{n0, w0}), 0n, Sg.view.good(Fl.Val.word{n0, w0}, good))
    case 1n+(+p) Fl.Val.word{+n0, +w0}:
      few.view(Fl.Val.view(Fl.Val.word{n0, w0}), 1n+p, Sg.view.good(Fl.Val.word{n0, w0}, good))
    case 0n Fl.Val.odd{+k0}:
      few.view(Fl.Val.view(Fl.Val.odd{k0}), 0n, Sg.view.good(Fl.Val.odd{k0}, good))
    case 1n+(+p) Fl.Val.odd{+k0}:
      few.view(Fl.Val.view(Fl.Val.odd{k0}), 1n+p, Sg.view.good(Fl.Val.odd{k0}, good))
    case 0n Fl.Val.fun{+f0, +vs0}:
      few.view(Fl.Val.view(Fl.Val.fun{f0, vs0}), 0n, Sg.view.good(Fl.Val.fun{f0, vs0}, good))
    case 1n+(+p) Fl.Val.fun{+f0, +vs0}:
      few.view(Fl.Val.view(Fl.Val.fun{f0, vs0}), 1n+p, Sg.view.good(Fl.Val.fun{f0, vs0}, good))
    case 0n Fl.Val.exp{+f0, +vs0}:
      few.view(Fl.Val.view(Fl.Val.exp{f0, vs0}), 0n, Sg.view.good(Fl.Val.exp{f0, vs0}, good))
    case 1n+(+p) Fl.Val.exp{+f0, +vs0}:
      few.view(Fl.Val.view(Fl.Val.exp{f0, vs0}), 1n+p, Sg.view.good(Fl.Val.exp{f0, vs0}, good))
    case 0n Fl.Val.nil{}:
      few.view(Fl.Val.view(Fl.Val.nil{}), 0n, Sg.view.good(Fl.Val.nil{}, good))
    case 1n+(+p) Fl.Val.nil{}:
      few.view(Fl.Val.view(Fl.Val.nil{}), 1n+p, Sg.view.good(Fl.Val.nil{}, good))
    case 0n Fl.Val.con{+a0, +b0}:
      few.view(Fl.Val.view(Fl.Val.con{a0, b0}), 0n, Sg.view.good(Fl.Val.con{a0, b0}, good))
    case 1n+(+p) Fl.Val.con{+a0, +b0}:
      few.view(Fl.Val.view(Fl.Val.con{a0, b0}), 1n+p, Sg.view.good(Fl.Val.con{a0, b0}, good))

# a constructor with at most 15 good fields, or none
def Shape(u: Fl.Val) -> Data:
  match u:
    case Fl.Val.ctor{_, +vs}:
      Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.Le(Fl.Val.length(vs), 15n))
    case Fl.Val.odd{_}:
      Unit
    case _:
      Empty

def shape.of(m: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, h: Few(m, 15n)) -> Shape(Fl.Norm.of(k, m)):
  match m:
    case Some{+vs}:
      h
    case None{}:
      Unit{}

def shape.tup(a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> Shape(Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a, b})):
  match a:
    case Fl.Val.lab{+k}:
      shape.of(Ds.Strict.fields(15n, b), k, few.fields(15n, b, good))
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def strict.shape(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Shape(Ds.Val.strict(v)):
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      shape.tup(a, b, Rf.tup.gb(a, b, good))
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

# The word of the constructor
# ---------------------------

# the constructor u that Rt.strict made has its fields from the address j on
def Made(u: Fl.Val, c: Ss.Here, +j: Nat) -> Data:
  match u c:
    case Fl.Val.ctor{_, +vs} Ss.Here{+m, _, +g, +new, +old}:
      Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.And(Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, j), Gc.Le(Nat.add(Fl.Val.length(vs), j), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))))
    case Fl.Val.odd{_} _:
      Unit
    case _ _:
      Empty

# a name that no constructor of an array has
def named.leaf(b: Bool, +u: Sl.Tree, e: {Sl.Tree.or(Sl.Tree.if(b, Sl.Tree.leaf{}), u) == Sl.Tree.none{} : Sl.Tree}) -> {Sl.Tree.if(b, Sl.Tree.leaf{}) == Sl.Tree.none{} : Sl.Tree}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

def named.node(b: Bool, +u: Sl.Tree, e: {Sl.Tree.or(Sl.Tree.if(b, Sl.Tree.leaf{}), u) == Sl.Tree.none{} : Sl.Tree}) -> {u == Sl.Tree.none{} : Sl.Tree}:
  match b:
    case True{}:
      K.ft({u == Sl.Tree.none{} : Sl.Tree}, Equal.cong(Sl.Tree, Bool, t => Bool.not(Sk.Is.none(t)), Sl.Tree.leaf{}, Sl.Tree.none{}, e))
    case False{}:
      e

def named.kind(+k: List<&2, Word(8n)>, r: Nat, nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}) -> {Sl.Tree.of(k, r) == Sl.Tree.none{} : Sl.Tree}:
  match r:
    case 0n:
      {==}
    case 1n:
      named.leaf(Na.Name.same(k, Sl.Name.leaf()), Sl.Tree.if(Na.Name.same(k, Sl.Name.node()), Sl.Tree.node{}), nn)
    case 2n:
      named.node(Na.Name.same(k, Sl.Name.leaf()), Sl.Tree.if(Na.Name.same(k, Sl.Name.node()), Sl.Tree.node{}), nn)
    case 3n+_:
      {==}

# in the heap c the word w is the constructor u: it is a value of c, or Rt.strict made it
def Opened(+c: Ss.Here, +u: Fl.Val, +w: Nt.Wd) -> Data:
  Gc.Alt(Hp.Ex(Sv.Ad, j => Gc.And({w == Sv.Val.word(u, j) : Nt.Wd}, Gc.And(Ss.T(Fl.Val.is_term(u)), Gc.And(Ss.T(Re.Val.is_good(u, Re.Place.value{})), Ss.Here.holds(c, Re.Tree.of(u), Sv.Val.word(u, j)))))),
    Hp.Ex(Nat, j => Gc.And({w == Sv.Val.cell(u, j, False{}) : Nt.Wd}, Made(u, c, j))))

# whether the constructor c has the name k and n fields
def Is.exact(+c: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>, +n: Nat) -> Bool:
  Bool.and(Nt.Label.is(Sv.View.label(c), k), Nat.is_eq(n, Sv.View.count(c)))

def made.exact(u: Fl.Val, +c: Ss.Here, +j: Nat, +k: List<&2, Word(8n)>, +n: Nat, m: Made(u, c, j)) -> {Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}:
  match u:
    case Fl.Val.ctor{+k0, +vs0}:
      Sv.test.exact(Fl.Val.ctor{k0, vs0}, k, n, j, False{}, {==})
    case Fl.Val.odd{+k0}:
      {==}
    case Fl.Val.lab{+k0}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.lab{k0}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.lab{k0}), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.rfl{}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.rfl{}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.rfl{}), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.opq{}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.opq{}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.opq{}), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.tup{+q0, +a0, +b0}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.tup{q0, a0, b0}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.tup{q0, a0, b0}), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.nat{+n0}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.nat{n0}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.nat{n0}), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.u32{+u0}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.u32{u0}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.u32{u0}), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.word{+n0, +w0}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.word{n0, w0}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.word{n0, w0}), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.fun{+f0, +vs0}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.fun{f0, vs0}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.fun{f0, vs0}), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.exp{+f0, +vs0}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.exp{f0, vs0}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.exp{f0, vs0}), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.nil{}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.nil{}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.nil{}), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.con{+a0, +b0}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(Fl.Val.con{a0, b0}, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(Fl.Val.con{a0, b0}), k, n)} : Maybe<&2, Bool>}, m)

# LEMMA: the test of its name and of the number of its fields
def open.exact(+u: Fl.Val, +c: Ss.Here, +w: Nt.Wd, +k: List<&2, Word(8n)>, +n: Nat, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, o: Opened(c, u, w)) -> {Nt.Test.run(Nt.Test.exact{k, n}, w, Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}:
  match o:
    case Inl{Tuple{+j, Tuple{e, Tuple{term, _}}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.word(u, j), e) : {Nt.Test.run(Nt.Test.exact{k, n}, _, Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}
      %nn : {Nt.Test.run(Nt.Test.exact{k, n}, Sk.Seen(_, Sv.Val.word(u, j)), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}
      Sk.test.exact(u, k, n, j, term)
    case Inr{Tuple{+j, Tuple{e, m}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.cell(u, j, False{}), e) : {Nt.Test.run(Nt.Test.exact{k, n}, _, Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}
      made.exact(u, c, j, k, n, m)

# the field i of a cell at j that Rt.strict wrote
def made.load(c: Ss.Here, +vs: Fl.Val, +j: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +i: Nat, +f: Fl.Val, +at: {Fl.Val.at(vs, i) == Some{f} : Maybe<&2, Fl.Val>}, m: Made(Fl.Val.ctor{Rf.Unit.name(), vs}, c, j)) ->
  Hp.Ex(Nt.Wd, y => Gc.And({Sm.Field.of(c, Nt.Wd.ptr{t, d, j, ou}, i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(c, Re.Tree.of(f), y))):
  match c m:
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{_, Tuple{+hl, le}}:
      +l = Fl.Val.length(vs)
      +end = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
      +lt = K.lt.le(i, l, Sm.at.lt(vs, i, f, at))
      (Nt.Mem.get(m0, Nat.add(i, j)), (O.load.ptr(m0, Hp.Eng.pages(g), end, t, d, j, ou, i, {==}, L.lin([i, l, j, end], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (le, Unit{})), {==})),
        Ah.load.at(Re.Val.tree(vs, True{}), m0, new, old, j, hl, i, Re.Tree.of(f), Sm.tree.at(vs, i, f, at))))

def ctor.field(n: Nat, +c: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k0: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +i: Nat, +vs: Fl.Val, +f: Fl.Val, +j: Nat, +d: Bool, +en: {Fl.Val.length(vs) == n : Nat}, +g: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{Sv.Tree.cell(Re.Ctor.tree(n, k0, d, Re.Val.tree(vs, True{})), j, False{})} : Maybe<&2, Nt.Wd>},
  +label: Ss.T(Sd.Name.is_eq(k0, k)), +at: {Fl.Val.at(vs, i) == Some{f} : Maybe<&2, Fl.Val>}, m: Made(Fl.Val.ctor{Rf.Unit.name(), vs}, c, j)) -> Sm.Field(c, ls, e, k, i, f):
  match n:
    case 0n:
      K.lt.zero(Sm.Field(c, ls, e, k, i, f), i, (%en : Ss.T(Nat.is_lt(i, _)); Sm.at.lt(vs, i, f, at) : Ss.T(Nat.is_lt(i, 0n))))
    case 1n+(+p):
      +w = {Nt.Wd.ptr{Nt.Cell.ctor{k0, 1n+p}, d, j, False{}} : Nt.Wd}
      Sm.field.give(c, ls, e, k, i, f, w, Sm.field.run(c, ls, e, k, i, w, g, label, (%en : Ss.T(Nat.is_lt(i, _)); Sm.at.lt(vs, i, f, at) : Ss.T(Nat.is_lt(i, 1n+p)))), made.load(c, vs, j, Nt.Cell.ctor{k0, 1n+p}, d, False{}, i, f, at, m))

def made.same(c: Ss.Here, -k: List<&2, Word(8n)>, -k2: List<&2, Word(8n)>, +vs: Fl.Val, -j: Nat, m: Made(Fl.Val.ctor{k, vs}, c, j)) -> Made(Fl.Val.ctor{k2, vs}, c, j):
  match c:
    case Ss.Here{_, _, _, _, _}:
      m

def made.field(u: Fl.Val, +c: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +i: Nat, +f: Fl.Val, +j: Nat, +g: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{Sv.Val.cell(u, j, False{})} : Maybe<&2, Nt.Wd>}, +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), k)), +at: {Fl.Val.at(Sm.Val.fields(u), i) == Some{f} : Maybe<&2, Fl.Val>},
  m: Made(u, c, j)) -> Sm.Field(c, ls, e, k, i, f):
  match u:
    case Fl.Val.ctor{+k0, +vs0}:
      ctor.field(Fl.Val.length(vs0), c, ls, e, k0, k, i, vs0, f, j, Fl.Val.is_data(Fl.Val.ctor{k0, vs0}), {==}, g, label, at, made.same(c, k0, Rf.Unit.name(), vs0, j, m))
    case Fl.Val.odd{+k0}:
      K.ff(Sm.Field(c, ls, e, k, i, f), label)
    case Fl.Val.lab{+k0}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.rfl{}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.opq{}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.tup{+q0, +a0, +b0}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.nat{+n0}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.u32{+u0}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.word{+n0, +w0}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.fun{+f0, +vs0}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.exp{+f0, +vs0}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.nil{}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.con{+a0, +b0}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)

# LEMMA: its field i, by an instruction that asks for a constructor of the name k
def open.field(+u: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Ss.Here, +live: Ss.Here.live(x, c), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +f: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), k)),
  +at: {Fl.Val.at(Sm.Val.fields(u), i) == Some{f} : Maybe<&2, Fl.Val>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, o: Opened(c, u, w)) -> Sm.Field(c, ls, e, k, i, f):
  match o:
    case Inl{Tuple{+j, Tuple{+ew, Tuple{+term, Tuple{+good, holds}}}}}:
      Sm.field.by(u, i, x, fine, c, live, ls, e, k, f, term, Sm.kind.none(u, k, Fl.Val.length(Sm.Val.fields(u)), label, {==}, named.kind(k, Fl.Val.length(Sm.Val.fields(u)), nn)), good, label, at, (j, ((%ew : {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), holds)))
    case Inr{Tuple{+j, Tuple{+ew, m}}}:
      made.field(u, c, ls, e, k, i, f, j, (%ew : {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), label, at, m)

# The run
# -------

# the end of the memory is past the fields that Rt.strict makes
def end.low(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h)) -> Gc.Le(24n, Rf.End(h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +lv = Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)
      %Gr.live.pages(y, q, max, r, g, new, old, lv) : Gc.Le(24n, _)
      Sf.end.low(y, layout, q, max, r, g, new, old, lv, spare)

def made.of(u: Fl.Val, h: Ss.Here, +m: List<&2, Nt.Wd>, +low: Gc.Le(24n, Rf.End(h)), shape: Shape(u), fields: Ds.Here.fields(h, u, m, Rt.Strict.fields())) -> Made(u, Ds.Here.with(h, m), Rt.Strict.fields()):
  match u h shape:
    case Fl.Val.ctor{_, +vs} Ss.Here{+m0, +r, +g, +new, +old} Tuple{+good, few}:
      +end = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
      (good, (fields, L.lin([Fl.Val.length(vs), end], L.P{L.V{0n}, L.C{8n}}, L.V{1n}, [L.F{L.V{0n}, L.C{15n}}, L.F{L.C{24n}, L.V{1n}}], (few, (low, Unit{})), {==})))
    case Fl.Val.odd{_} Ss.Here{_, _, _, _, _} _:
      Unit{}
    case Fl.Val.lab{+k0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.lab{k0}, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.rfl{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.rfl{}, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.opq{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.opq{}, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.tup{+q0, +a0, +b0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.tup{q0, a0, b0}, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.nat{+n0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.nat{n0}, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.u32{+u0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.u32{u0}, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.word{+n0, +w0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.word{n0, w0}, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.fun{+f0, +vs0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.fun{f0, vs0}, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.exp{+f0, +vs0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.exp{f0, vs0}, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.nil{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.nil{}, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.con{+a0, +b0} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(Fl.Val.con{a0, b0}, Ds.Here.with(h, m), Rt.Strict.fields()), no)

def ctor.some.at(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +j: Nat) -> {Nt.Test.run(Nt.Test.none{}, Sv.Tree.cell(Re.Ctor.tree(n, k, d, xs), j, False{}), Sv.Tree.cell(Re.Ctor.tree(n, k, d, xs), j, False{})) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the word of what Rt.strict makes is not none
def made.some(u: Fl.Val, +j: Nat, shape: Shape(u)) -> {Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}:
  match u:
    case Fl.Val.ctor{+k0, +vs0}:
      ctor.some.at(Fl.Val.length(vs0), k0, Fl.Val.is_data(Fl.Val.ctor{k0, vs0}), Re.Val.tree(vs0, True{}), j)
    case Fl.Val.odd{+k0}:
      {==}
    case Fl.Val.lab{+k0}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.lab{k0}, j, False{}), Sv.Val.cell(Fl.Val.lab{k0}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.rfl{}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.rfl{}, j, False{}), Sv.Val.cell(Fl.Val.rfl{}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.opq{}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.opq{}, j, False{}), Sv.Val.cell(Fl.Val.opq{}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.tup{+q0, +a0, +b0}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.tup{q0, a0, b0}, j, False{}), Sv.Val.cell(Fl.Val.tup{q0, a0, b0}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.nat{+n0}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.nat{n0}, j, False{}), Sv.Val.cell(Fl.Val.nat{n0}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.u32{+u0}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.u32{u0}, j, False{}), Sv.Val.cell(Fl.Val.u32{u0}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.word{+n0, +w0}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.word{n0, w0}, j, False{}), Sv.Val.cell(Fl.Val.word{n0, w0}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.fun{+f0, +vs0}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.fun{f0, vs0}, j, False{}), Sv.Val.cell(Fl.Val.fun{f0, vs0}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.exp{+f0, +vs0}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.exp{f0, vs0}, j, False{}), Sv.Val.cell(Fl.Val.exp{f0, vs0}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.nil{}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.nil{}, j, False{}), Sv.Val.cell(Fl.Val.nil{}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.con{+a0, +b0}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(Fl.Val.con{a0, b0}, j, False{}), Sv.Val.cell(Fl.Val.con{a0, b0}, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)

def with.self(x: Ss.Fix, h: Ss.Here, +live: Ss.Here.live(x, h), +a: Nat, +k: Nat) -> Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, Ds.Here.keeps(h, m, a, k))):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (m, ({==}, (Ah.keeps.refl(m, new, old), ({==}, Sh.flats.top(x, m, r, g, new, old, live)))))

# the run r, of n steps, takes more of them, or it goes on with d after the constructor u in a
# new local
def Goes(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +u: Fl.Val, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(1n+Ss.Helper.steps(x), n, r), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nt.Wd, w => Gc.And({r == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, w), Ds.Here.with(h, m)) : Nt.Res}, Gc.And(Ds.Here.keeps(h, m, a, k), Opened(Ds.Here.with(h, m), u, w))))))

# the value v is a constructor itself
def own.goes(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +w: Nt.Wd, +r: Nt.Res, +e: {r == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, w), h) : Nt.Res}, +o: Opened(h, v, w), s: Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, Ds.Here.keeps(h, m, a, k)))) ->
  Goes(x, h, a, k, n, d, ls, v, r):
  (+m, (+eh, keeps)) = s
  Inr{(m, (w, ((%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {r == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, w), _) : Nt.Res}; e : {r == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, w), Ds.Here.with(h, m)) : Nt.Res}),
    (keeps, (%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : Opened(_, v, w); o : Opened(Ds.Here.with(h, m), v, w))))))}

# the code after Rt.strict, whose run is r1
def Next(+x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +r1: Nt.Res) -> Nt.Res:
  Nt.Res.need(r1, w => s2 => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

def strict.goes(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +r1: Nt.Res, s: St.Says(Sf.Given{h, a, k}, Ds.Val.strict(v), Ss.Helper.steps(x), n, r1)) ->
  Goes(x, h, a, k, 1n+n, d, ls, Ds.Val.strict(v), Next(x, 1n+n, d, ls, r1)):
  match s:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Goes(x, h, a, k, 1n+n, d, ls, Ds.Val.strict(v), Next(x, 1n+n, d, ls, _))
      Inl{({==}, lt)}
    case Inr{Tuple{+m, Tuple{+e, Tuple{+keeps, fields}}}}:
      +u = Ds.Val.strict(v)
      +w = Sv.Val.cell(u, Rt.Strict.fields(), False{})
      +shape = strict.shape(v, good)
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))}, e) : Goes(x, h, a, k, 1n+n, d, ls, u, Next(x, 1n+n, d, ls, _))
      Inr{(m, (w, (Sr.need.some(w, Ss.Here.state(Ds.Here.with(h, m)), w => s2 => Nt.Ins.run(1n+n, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)), made.some(u, Rt.Strict.fields(), shape)),
        (keeps, Inr{(Rt.Strict.fields(), ({==}, made.of(u, h, m, end.low(x, fine, h, live, spare), shape, fields)))}))))}

def ctor.none(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +past: Ds.Here.past(h, a), +k: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +test: {Nt.State.test(Ss.Here.state(h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls) == Some{False{}} : Maybe<&2, Bool>}) -> Goes(x, h, a, k, n, d, ls, Ds.Val.strict(v), Rf.Runs(x, n, Rt.Ctor(e, d), ls, h)):
  match n:
    case 0n:
      Inl{(Sr.res.fix(Nt.State.test(Ss.Here.state(h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls), False{}, Nt.State.exp(Ss.Here.state(h), e, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), u => Nt.Res.more{}, test), {==})}
    case 1n+(+p):
      +r1 = St.Strict(x, p, w, h)
      +one = Sr.run.fix.call(p, Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.Rt.strict(), [e], d, ls, Ss.Here.state(h), Ss.Fix.fs(x), [w], r1, test, Rk.exps.con(h, e, Nil{}, ls, w, Nil{}, ev, Rk.exps.nil(h, ls)), {==})
      %Equal.sym(Nt.Res, Rf.Runs(x, 1n+p, Rt.Ctor(e, d), ls, h), Next(x, 1n+p, d, ls, r1), one) : Goes(x, h, a, k, 1n+p, d, ls, Ds.Val.strict(v), _)
      strict.goes(x, fine, h, live, spare, a, k, p, d, ls, v, good, r1, Ds.strict(x, fine, h, live, spare, v, term, good, other, w, holds, a, past, k, p))

# b: v is a constructor itself
def ctor.if(b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == b : Bool}, +j: Sv.Ad, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j)), +a: Nat, +past: Ds.Here.past(h, a), +k: Nat, +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +test: {Nt.State.test(Ss.Here.state(h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}) -> Goes(x, h, a, k, n, d, ls, Bool.pick(Fl.Val, b, v, Ds.Val.strict(v)), Rf.Runs(x, n, Rt.Ctor(e, d), ls, h)):
  match b:
    case True{}:
      +w = Sv.Val.word(v, j)
      own.goes(x, h, a, k, n, d, ls, v, w, Rf.Runs(x, n, Rt.Ctor(e, d), ls, h), Sr.run.fix.has(n, Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.Rt.strict(), [e], d, ls, Ss.Here.state(h), Ss.Fix.fs(x), w, test, ev), Inl{(j, ({==}, (term, (good, holds))))}, with.self(x, h, live, a, k))
    case False{}:
      ctor.none(n, x, fine, h, live, spare, v, term, good, other, Sv.Val.word(v, j), holds, a, past, k, e, d, ls, ev, test)

def some.is(c: Maybe<&2, Fl.View>) -> {Maybe.is_some(&2, Fl.View, c) == Rf.Is.some(c) : Bool}:
  match c:
    case Some{_}:
      {==}
    case None{}:
      {==}

def open.word(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +past: Ds.Here.past(h, a), +k: Nat, +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, o: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd})) -> Goes(x, h, a, k, n, d, ls, Dr.Val.read(v), Rf.Runs(x, n, Rt.Ctor(e, d), ls, h)):
  (+j, ew1) = o
  +ew = {ew1 : {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd}}
  +b = Maybe.is_some(&2, Fl.View, Fl.Val.view(v))
  +hj = {(%ew : Ss.Here.holds(h, Re.Tree.of(v), _); holds) : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j))}
  +ej = {(%ew : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; ev) : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}}
  +same = Equal.trans(Bool, Sv.Is.ctor(v), Rf.Is.some(Fl.Val.view(v)), b, Rf.ctor.view(v, term), Equal.sym(Bool, b, Rf.Is.some(Fl.Val.view(v)), some.is(Fl.Val.view(v))))
  ctor.if(b, x, fine, h, live, spare, v, term, good, {==}, j, hj, a, past, k, n, e, d, ls, ej,
    Rk.test.one(h, Nt.Test.is_ctor{}, e, ls, Sv.Val.word(v, j), b, ej, Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, j), Nt.Wd.none{}), Some{Sv.Is.ctor(v)}, Some{b}, Sv.test.is_ctor(v, j, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sv.Is.ctor(v), b, same))))

# LAW: Rt.Ctor(e, d) runs d with the constructor that is read in v, the value of e, in a new local
def open.run(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +past: Ds.Here.past(h, a), +k: Nat, +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> Goes(x, h, a, k, n, d, ls, Dr.Val.read(v), Rf.Runs(x, n, Rt.Ctor(e, d), ls, h)):
  open.word(x, fine, h, live, spare, v, term, good, w, holds, a, past, k, n, e, d, ls, ev, Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))
