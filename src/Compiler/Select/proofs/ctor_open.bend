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
import ../../../Shared/proofs/lin.bend as L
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
import ../../../Shared/proofs/split.bend as By

# What Rt.strict makes
# --------------------

# at most n good fields
def Few(m: Maybe<&2, Fl.Val>, +n: Nat) -> Data:
  match m:
    case Some{+vs}:
      Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.Le(Fl.Val.length(vs), n))
    case None{}:
      Unit

def few.view(+c: Maybe<&2, Fl.View>, +n: Nat, g: Ss.T(Sg.Fields.good(c))) -> Few(Ds.Fields.open(c, n), n):
  match c:
    case Some{Fl.View{+k, +vs}}:
      By.bool(Ds.View.leaf(c), b => Few(Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.view(c, n)), n), Unit{}, By.bool.of(Nat.is_lt(Fl.Val.length(vs), n), ok => Few(Fl.Fields.ctor(ok, Fl.Val.con{Fl.Val.lab{k}, vs}), n), e => (g, K.lt.le(Fl.Val.length(vs), n, e)), e => Unit{}))
    case None{}:
      Unit{}

# the fields that the pairs of a good value hold
def few.fields(n: Nat, v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Few(Ds.Strict.fields(n, v), n):
  match n v:
    case +n0 Fl.Val.lab{+k}:
      By.bool(Sd.Name.is_eq(k, Rf.Unit.name()), b2 => Few(Fl.Fields.end(b2), n0), ({==}, K.le.of_zero(n0)), Unit{})
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      {\{Some: +vs => \{Tuple: g => le => (K.and.i(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(vs, Re.Place.fields{}), K.and.i(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Rf.tup.a(a, b, good), Rf.tup.ga(a, b, good)), g), le); \{}}; \{None: _ => Unit{}; \{}}} : @m2: Maybe<&2, Fl.Val> -> @h2: Few(m2, p) -> Few(Maybe.map(&2, Fl.Val, Fl.Val, vs2 => Fl.Val.con{a, vs2}, m2), 1n+p)}(Ds.Strict.fields(p, b), few.fields(p, b, Rf.tup.gb(a, b, good)))
    case 1n+(_) Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case 1n+(_) Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case 0n Fl.Val.tup{_, _, _}:
      Unit{}
    case 0n Fl.Val.rfl{}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.rfl{}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))
    case 0n Fl.Val.opq{}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.opq{}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))
    case 0n Fl.Val.ctor{+k0, +vs0}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.ctor{+k0, +vs0}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))
    case 0n Fl.Val.nat{+n0}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.nat{+n0}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))
    case 0n Fl.Val.u32{+u0}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.u32{+u0}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))
    case 0n Fl.Val.word{+n0, +w0}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.word{+n0, +w0}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))
    case 0n Fl.Val.odd{+k0}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.odd{+k0}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))
    case 0n Fl.Val.fun{+f0, +vs0}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.fun{+f0, +vs0}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))
    case 0n Fl.Val.exp{+f0, +vs0}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.exp{+f0, +vs0}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))
    case 0n Fl.Val.nil{}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.nil{}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))
    case 0n Fl.Val.con{+a0, +b0}:
      few.view(Fl.Val.view(v), 0n, Sg.view.good(v, good))
    case 1n+(+p) Fl.Val.con{+a0, +b0}:
      few.view(Fl.Val.view(v), 1n+p, Sg.view.good(v, good))

# a constructor with at most 15 good fields, or none
def Shape(u: Fl.Val) -> Data:
  match u:
    case Fl.Val.ctor{_, +vs}:
      Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.Le(Fl.Val.length(vs), 15n))
    case Fl.Val.odd{_}:
      Unit
    case _:
      Empty

def strict.shape(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Shape(Ds.Val.strict(v)):
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      {\{Fl.Val.lab: +k => By.maybe(Fl.Val, Ds.Strict.fields(15n, b), m => @h: Few(m, 15n) -> Shape(Fl.Norm.of(k, m)), h => Unit{}, _ => h => h)(few.fields(15n, b, Rf.tup.gb(a, b, good))); \{Fl.Val.rfl: Unit{}; \{Fl.Val.opq: Unit{}; \{Fl.Val.tup: _ => _ => _ => Unit{}; \{Fl.Val.ctor: _ => _ => Unit{}; \{Fl.Val.nat: _ => Unit{}; \{Fl.Val.u32: _ => Unit{}; \{Fl.Val.word: _ => _ => Unit{}; \{Fl.Val.odd: _ => Unit{}; \{Fl.Val.fun: _ => _ => Unit{}; \{Fl.Val.exp: _ => _ => Unit{}; \{Fl.Val.nil: Unit{}; \{Fl.Val.con: _ => _ => Unit{}; \{}}}}}}}}}}}}}} : @a2: Fl.Val -> Shape(Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a2, b}))}(a)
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
      By.bool(Na.Name.same(k, Sl.Name.leaf()), b => @e: {Sl.Tree.or(Sl.Tree.if(b, Sl.Tree.leaf{}), Sl.Tree.if(Na.Name.same(k, Sl.Name.node()), Sl.Tree.node{})) == Sl.Tree.none{} : Sl.Tree} -> {Sl.Tree.if(b, Sl.Tree.leaf{}) == Sl.Tree.none{} : Sl.Tree}, e => e, e => {==})(nn)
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
      Sv.test.exact(u, k, n, j, False{}, {==})
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.lab{_}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.rfl{}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.opq{}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.tup{_, _, _}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.nat{_}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.u32{_}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.word{_, _}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.fun{_, _}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.exp{_, _}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.nil{}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)
    case Fl.Val.con{_, _}:
      Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}, m)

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

def made.field(+u: Fl.Val, +c: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +i: Nat, +f: Fl.Val, +j: Nat, +g: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{Sv.Val.cell(u, j, False{})} : Maybe<&2, Nt.Wd>}, +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), k)), +at: {Fl.Val.at(Sm.Val.fields(u), i) == Some{f} : Maybe<&2, Fl.Val>},
  m: Made(u, c, j)) -> Sm.Field(c, ls, e, k, i, f):
  match u:
    case Fl.Val.ctor{+k0, +vs0}:
      By.nat.of(Fl.Val.length(vs0), n => @+g2: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{Sv.Tree.cell(Re.Ctor.tree(n, k0, Fl.Val.is_data(u), Re.Val.tree(vs0, True{})), j, False{})} : Maybe<&2, Nt.Wd>} -> Sm.Field(c, ls, e, k, i, f), +en => +g2 => K.lt.zero(Sm.Field(c, ls, e, k, i, f), i, (%en : Ss.T(Nat.is_lt(i, _)); Sm.at.lt(vs0, i, f, at) : Ss.T(Nat.is_lt(i, 0n)))), +p => +en => +g2 => (+w = {Nt.Wd.ptr{Nt.Cell.ctor{k0, 1n+p}, Fl.Val.is_data(u), j, False{}} : Nt.Wd}; Sm.field.give(c, ls, e, k, i, f, w, Sm.field.run(c, ls, e, k, i, w, g2, label, (%en : Ss.T(Nat.is_lt(i, _)); Sm.at.lt(vs0, i, f, at) : Ss.T(Nat.is_lt(i, 1n+p)))), {\{Ss.Here: +m0 => _ => +g3 => +new => +old => \{Tuple: _ => \{Tuple: +hl => le => (+l = Fl.Val.length(vs0); +end = Nat.mul(Hp.Eng.pages(g3), Nt.Page.words()); +lt = K.lt.le(i, l, Sm.at.lt(vs0, i, f, at)); (Nt.Mem.get(m0, Nat.add(i, j)), (O.load.ptr(m0, Hp.Eng.pages(g3), end, Nt.Cell.ctor{k0, 1n+p}, Fl.Val.is_data(u), j, False{}, i, {==}, L.le([i, l, j, end], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, (lt, (le, {==})))), Ah.load.at(Re.Val.tree(vs0, True{}), m0, new, old, j, hl, i, Re.Tree.of(f), Sm.tree.at(vs0, i, f, at))))); \{}}; \{}}; \{}} : @c2: Ss.Here -> @m2: Made(Fl.Val.ctor{Rf.Unit.name(), vs0}, c2, j) -> Hp.Ex(Nt.Wd, y => Gc.And({Sm.Field.of(c2, Nt.Wd.ptr{Nt.Cell.ctor{k0, 1n+p}, Fl.Val.is_data(u), j, False{}}, i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(c2, Re.Tree.of(f), y)))}(c, {\{Ss.Here: _ => _ => _ => _ => _ => m3 => m3; \{}} : @c3: Ss.Here -> @m3: Made(Fl.Val.ctor{k0, vs0}, c3, j) -> Made(Fl.Val.ctor{Rf.Unit.name(), vs0}, c3, j)}(c, m)))))(g)
    case Fl.Val.odd{_}:
      K.ff(Sm.Field(c, ls, e, k, i, f), label)
    case Fl.Val.lab{_}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.rfl{}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.opq{}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.tup{_, _, _}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.nat{_}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.u32{_}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.word{_, _}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.fun{_, _}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.exp{_, _}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.nil{}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)
    case Fl.Val.con{_, _}:
      Empty.absurd(Sm.Field(c, ls, e, k, i, f), m)

# LEMMA: its field i, by an instruction that asks for a constructor of the name k
def open.field(+u: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Ss.Here, +live: Ss.Here.live(x, c), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +f: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), k)),
  +at: {Fl.Val.at(Sm.Val.fields(u), i) == Some{f} : Maybe<&2, Fl.Val>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, o: Opened(c, u, w)) -> Sm.Field(c, ls, e, k, i, f):
  match o:
    case Inl{Tuple{+j, Tuple{+ew, Tuple{+term, Tuple{+good, holds}}}}}:
      Sm.field.by(u, i, x, fine, c, live, ls, e, k, f, term, Sm.kind.none(u, k, Fl.Val.length(Sm.Val.fields(u)), label, {==}, named.kind(k, Fl.Val.length(Sm.Val.fields(u)), nn)), good, label, at, (j, ((%ew : {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), holds)))
    case Inr{Tuple{+j, Tuple{+ew, m}}}:
      made.field(u, c, ls, e, k, i, f, j, (%ew : {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), label, at, m)

def made.of(u: Fl.Val, h: Ss.Here, +m: List<&2, Nt.Wd>, +low: Gc.Le(24n, Rf.End(h)), shape: Shape(u), fields: Ds.Here.fields(h, u, m, Rt.Strict.fields())) -> Made(u, Ds.Here.with(h, m), Rt.Strict.fields()):
  match u h shape:
    case Fl.Val.ctor{_, +vs} Ss.Here{_, _, +g, _, _} Tuple{+good, few}:
      +end = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
      (good, (fields, L.le([Fl.Val.length(vs), end], [L.F{L.V{0n}, L.C{15n}}, L.F{L.C{24n}, L.V{1n}}], L.P{L.V{0n}, L.C{8n}}, L.V{1n}, (few, (low, {==})))))
    case Fl.Val.odd{_} Ss.Here{_, _, _, _, _} _:
      Unit{}
    case Fl.Val.lab{_} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.rfl{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.opq{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.tup{_, _, _} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.nat{_} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.u32{_} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.word{_, _} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.fun{_, _} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.exp{_, _} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.nil{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)
    case Fl.Val.con{_, _} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Made(u, Ds.Here.with(h, m), Rt.Strict.fields()), no)

# the word of what Rt.strict makes is not none
def made.some(+u: Fl.Val, +j: Nat, shape: Shape(u)) -> {Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}:
  match u:
    case Fl.Val.ctor{+k0, +vs0}:
      By.nat(Fl.Val.length(vs0), n => {Nt.Test.run(Nt.Test.none{}, Sv.Tree.cell(Re.Ctor.tree(n, k0, Fl.Val.is_data(u), Re.Val.tree(vs0, True{})), j, False{}), Sv.Tree.cell(Re.Ctor.tree(n, k0, Fl.Val.is_data(u), Re.Val.tree(vs0, True{})), j, False{})) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.lab{_}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.rfl{}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.opq{}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.tup{_, _, _}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.nat{_}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.u32{_}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.word{_, _}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.fun{_, _}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.exp{_, _}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.nil{}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)
    case Fl.Val.con{_, _}:
      Empty.absurd({Nt.Test.run(Nt.Test.none{}, Sv.Val.cell(u, j, False{}), Sv.Val.cell(u, j, False{})) == Some{False{}} : Maybe<&2, Bool>}, shape)

def with.self(x: Ss.Fix, h: Ss.Here, +live: Ss.Here.live(x, h), +a: Nat, +k: Nat) -> Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, Ds.Here.keeps(h, m, a, k))):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (m, ({==}, (Ah.keeps.refl(m, new, old), ({==}, Sh.flats.top(x, m, r, g, new, old, live)))))

# the run r, of n steps, takes more of them, or it goes on with d after the constructor u in a
# new local
def Goes(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +u: Fl.Val, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(1n+Ss.Helper.steps(x), n, r), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nt.Wd, w => Gc.And({r == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, w), Ds.Here.with(h, m)) : Nt.Res}, Gc.And(Ds.Here.keeps(h, m, a, k), Opened(Ds.Here.with(h, m), u, w))))))

# the code after Rt.strict, whose run is r1
def Next(+x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +r1: Nt.Res) -> Nt.Res:
  Nt.Res.need(r1, w => s2 => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

# LAW: Rt.Ctor(e, d) runs d with the constructor that is read in v, the value of e, in a new local
def open.run(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +past: Ds.Here.past(h, a), +k: Nat, +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> Goes(x, h, a, k, n, d, ls, Dr.Val.read(v), Rf.Runs(x, n, Rt.Ctor(e, d), ls, h)):
  {\{Tuple: +j => ew1 => (+ew = {ew1 : {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd}}; +b = Maybe.is_some(&2, Fl.View, Fl.Val.view(v)); +hj = {(%ew : Ss.Here.holds(h, Re.Tree.of(v), _); holds) : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j))}; +ej = {(%ew : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; ev) : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}}; +same = Equal.trans(Bool, Sv.Is.ctor(v), Rf.Is.some(Fl.Val.view(v)), b, Rf.ctor.view(v, term), Equal.sym(Bool, b, Rf.Is.some(Fl.Val.view(v)), By.maybe(Fl.View, Fl.Val.view(v), c => {Maybe.is_some(&2, Fl.View, c) == Rf.Is.some(c) : Bool}, {==}, _ => {==}))); By.bool(b, b2 => @+other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == b2 : Bool} -> @+test: {Nt.State.test(Ss.Here.state(h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls) == Some{b2} : Maybe<&2, Bool>} -> Goes(x, h, a, k, n, d, ls, Bool.pick(Fl.Val, b2, v, Ds.Val.strict(v)), Rf.Runs(x, n, Rt.Ctor(e, d), ls, h)), +other => +test => (+w2 = Sv.Val.word(v, j); {\{Tuple: +m => \{Tuple: +eh => keeps => Inr{(m, (w2, ((%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {Rf.Runs(x, n, Rt.Ctor(e, d), ls, h) == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, w2), _) : Nt.Res}; Sr.run.fix.has(n, Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.Rt.strict(), [e], d, ls, Ss.Here.state(h), Ss.Fix.fs(x), w2, test, ej) : {Rf.Runs(x, n, Rt.Ctor(e, d), ls, h) == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, w2), Ds.Here.with(h, m)) : Nt.Res}), (keeps, (%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : Opened(_, v, w2); Inl{(j, ({==}, (term, (good, hj))))} : Opened(Ds.Here.with(h, m), v, w2))))))}; \{}}; \{}} : @s2: Hp.Ex(List<&2, Nt.Wd>, m2 => Gc.And({Ds.Here.with(h, m2) == h : Ss.Here}, Ds.Here.keeps(h, m2, a, k))) -> Goes(x, h, a, k, n, d, ls, v, Rf.Runs(x, n, Rt.Ctor(e, d), ls, h))}(with.self(x, h, live, a, k))), +other => +test => {\{Zero: Inl{(Sr.res.fix(Nt.State.test(Ss.Here.state(h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls), False{}, Nt.State.exp(Ss.Here.state(h), e, ls), w3 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w3), Ss.Here.state(h), Ss.Fix.fs(x)), u => Nt.Res.more{}, test), {==})}; \{Succ: +p => (+r1 = St.Strict(x, p, Sv.Val.word(v, j), h); +one = Sr.run.fix.call(p, Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.Rt.strict(), [e], d, ls, Ss.Here.state(h), Ss.Fix.fs(x), [Sv.Val.word(v, j)], r1, test, Rk.exps.con(h, e, Nil{}, ls, Sv.Val.word(v, j), Nil{}, ej, Rk.exps.nil(h, ls)), {==}); %Equal.sym(Nt.Res, Rf.Runs(x, 1n+p, Rt.Ctor(e, d), ls, h), Next(x, 1n+p, d, ls, r1), one) : Goes(x, h, a, k, 1n+p, d, ls, Ds.Val.strict(v), _); {\{Inl: \{Tuple: e2 => lt => (%Equal.sym(Nt.Res, r1, Nt.Res.more{}, e2) : Goes(x, h, a, k, 1n+p, d, ls, Ds.Val.strict(v), Next(x, 1n+p, d, ls, _)); Inl{({==}, lt)}); \{}}; \{Inr: \{Tuple: +m3 => \{Tuple: +e2 => \{Tuple: +keeps2 => fields => (+u2 = Ds.Val.strict(v); +w22 = Sv.Val.cell(u2, Rt.Strict.fields(), False{}); +shape = strict.shape(v, good); %Equal.sym(Nt.Res, r1, Nt.Res.ret{w22, Ss.Here.state(Ds.Here.with(h, m3))}, e2) : Goes(x, h, a, k, 1n+p, d, ls, u2, Next(x, 1n+p, d, ls, _)); Inr{(m3, (w22, (Sr.need.some(w22, Ss.Here.state(Ds.Here.with(h, m3)), w22 => s22 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w22), s22, Ss.Fix.fs(x)), made.some(u2, Rt.Strict.fields(), shape)), (keeps2, Inr{(Rt.Strict.fields(), ({==}, made.of(u2, h, m3, {\{Ss.Fix: +y => +q => +max => +st => +ps => \{Tuple: +layout => _ => \{Ss.Here: +m22 => +r => +g => +new => +old => live2 => +spare2 => (+lv = Sh.live.out(y, q, max, st, ps, m22, r, g, new, old, live2); %Gr.live.pages(y, q, max, r, g, new, old, lv) : Gc.Le(24n, _); Sf.end.low(y, layout, q, max, r, g, new, old, lv, spare2)); \{}}; \{}}; \{}} : @x2: Ss.Fix -> @fine2: Ss.Fix.fine(x2) -> @h2: Ss.Here -> @live2: Ss.Here.live(x2, h2) -> @+spare2: Ds.Here.spare(x2, h2) -> Gc.Le(24n, Rf.End(h2))}(x, fine, h, live, spare), shape, fields)))}))))}); \{}}; \{}}; \{}}; \{}}} : @s3: St.Says(Sf.Given{h, a, k}, Ds.Val.strict(v), Ss.Helper.steps(x), p, r1) -> Goes(x, h, a, k, 1n+p, d, ls, Ds.Val.strict(v), Next(x, 1n+p, d, ls, r1))}(Ds.strict(x, fine, h, live, spare, v, term, good, other, Sv.Val.word(v, j), hj, a, past, k, p))); \{}}} : @n2: Nat -> Goes(x, h, a, k, n2, d, ls, Ds.Val.strict(v), Rf.Runs(x, n2, Rt.Ctor(e, d), ls, h))}(n))({==})(Rk.test.one(h, Nt.Test.is_ctor{}, e, ls, Sv.Val.word(v, j), b, ej, Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, j), Nt.Wd.none{}), Some{Sv.Is.ctor(v)}, Some{b}, Sv.test.is_ctor(v, j, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, o2 => Some{o2}, Sv.Is.ctor(v), b, same))))); \{}} : @+o3: Hp.Ex(Sv.Ad, j2 => {w == Sv.Tree.word(Re.Tree.of(v), j2) : Nt.Wd}) -> Goes(x, h, a, k, n, d, ls, Dr.Val.read(v), Rf.Runs(x, n, Rt.Ctor(e, d), ls, h))}(Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))
