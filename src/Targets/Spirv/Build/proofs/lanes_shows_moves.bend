# lanes: Top before the end of a pass, on other buffers
# =====================================================
#
# Top reads two words of the slice: where the memory of the lane begins, and the phase of the last entry. LEMMA late: when the lane runs it on its slice bs, then it runs so on each view u that has the same memory and these two words
# (Alike), with the same two words written and the same variables after it. This is La.late of ./lanes_shows_late.bend with the run on u.
#
#   t    the first word of the memory of the lane
#   c    how many entries there are

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/pass_far.bend as Pf
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_among.bend as Pa
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_lane_ends.bend as En
import ./lanes_top.bend as Tp
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_quiet.bend as Qu

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Lk(+two: Nat) -> Nat:
  Sl.Slice.links(two)

# The steps of a run on the view
# ------------------------------

def set.run(+i: U32, +e: Sh.Exp, +d: Sh.Code, +us: Vs(), +u: Bs(), +ws: Vs(), +w: Bs(), +x: U32, h: {Lv.Eval(e, 0, us, u) == Some{x} : Mu()}, r: Lv.Ran(d, 0, Me.With(U32, us, i, 0, x), u, ws, w)) -> Lv.Ran(Sh.Code.set{i, e, d}, 0, us, u, ws, w):
  Lv.bind(U32, Me.St, Lv.Eval(e, 0, us, u), x => Lv.Run(d, 0, Me.With(U32, us, i, 0, x), u), x, Some{Me.St{ws, w}}, h, r)

def put.run(+i: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +us: Vs(), +u: Bs(), +ws: Vs(), +w: Bs(), +j: U32, +x: U32, hi: {Lv.Eval(i, 0, us, u) == Some{j} : Mu()}, he: {Lv.Eval(e, 0, us, u) == Some{x} : Mu()}, t: W.In(u, 1, j), r: Lv.Ran(d, 0, us, St.Do(u, 1, j, x), ws, w)) -> Lv.Ran(Sh.Code.put{1, i, e, d}, 0, us, u, ws, w):
  Lv.bind(U32, Me.St, Lv.Eval(i, 0, us, u), +j => Maybe.bind(&2, U32, Me.St, Lv.Eval(e, 0, us, u), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, 1, j, x), ds => Lv.Run(d, 0, us, ds))), j, Some{Me.St{ws, w}}, hi,
    Lv.bind(U32, Me.St, Lv.Eval(e, 0, us, u), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, 1, j, x), ds => Lv.Run(d, 0, us, ds)), x, Some{Me.St{ws, w}}, he,
      Lv.bind(Mm.Buffers, Me.St, Me.Write(u, 1, j, x), ds => Lv.Run(d, 0, us, ds), St.Do(u, 1, j, x), Some{Me.St{ws, w}}, St.do.is(u, 1, j, x, t), r)))

def when.no(+t: Sh.Exp, +a: Sh.Code, +us: Vs(), +u: Bs(), +x: U32, h: {Lv.Eval(t, 0, us, u) == Some{x} : Mu()}, q: {U32.is_ne(x, 0) == False{} : Bool}) -> Lv.Ran(G.When(t, a), 0, us, u, us, u):
  Ta.asked(t, a, Ma.End(), Ma.End(), us, u, us, u, us, u, x, h, (%Equal.sym(Bool, U32.is_ne(x, 0), False{}, q) : {Lv.Arm(_, a, Ma.End(), 0, us, u) == Some{Me.St{us, u}} : End()}; {==}), {==})

def when.yes(+t: Sh.Exp, +a: Sh.Code, +us: Vs(), +u: Bs(), +ws: Vs(), +w: Bs(), +x: U32, h: {Lv.Eval(t, 0, us, u) == Some{x} : Mu()}, q: {U32.is_ne(x, 0) == True{} : Bool}, r: Lv.Ran(a, 0, us, u, ws, w)) -> Lv.Ran(G.When(t, a), 0, us, u, ws, w):
  Ta.asked(t, a, Ma.End(), Ma.End(), us, u, ws, w, ws, w, x, h, (%Equal.sym(Bool, U32.is_ne(x, 0), True{}, q) : {Lv.Arm(_, a, Ma.End(), 0, us, u) == Some{Me.St{ws, w}} : End()}; r), {==})

# The frame of the last entry
# ---------------------------

# the place of it, when f is the word where the memory of the lane begins
def Root.exp(+f: Sh.Exp) -> Sh.Exp:
  Ma.Sub(Ma.Add(f, Ma.Shl(Ma.Sub(G.V(G.Ent()), G.K(1)), 1)), G.K(1918))

def Spot(+t: U32, +e: U32) -> U32:
  U32.sub(U32.add(t, U32.shln(U32.sub(e, 1), 1n)), 1918)

def Twice() -> Sh.Exp:
  Ma.Shl(Ma.Sub(G.V(G.Ent()), G.K(1)), 1)

def twice.at(+n: U32, +us: Vs(), +bs: Bs(), +e: U32, +he: Tw.Is(us, G.Ent(), e)) -> {Lv.Eval(Twice(), n, us, bs) == Some{U32.shln(U32.sub(e, 1), 1n)} : Mu()}:
  +h0 = {Lv.bind(U32, U32, Me.At(U32, us, G.Ent(), 0), x => Some{U32.sub(x, 1)}, e, Some{U32.sub(e, 1)}, he, {==}) : {Lv.Eval(Ma.Sub(G.V(G.Ent()), G.K(1)), n, us, bs) == Some{U32.sub(e, 1)} : Mu()}}
  Lv.bind(U32, U32, Lv.Eval(Ma.Sub(G.V(G.Ent()), G.K(1)), n, us, bs), x => Me.Bin.eval(Sh.Bin.shl{}, x, 1), U32.sub(e, 1), Some{U32.shln(U32.sub(e, 1), 1n)}, h0, Tp.shl1(U32.sub(e, 1)))

def sum.at(+f: Sh.Exp, +n: U32, +us: Vs(), +bs: Bs(), +t: U32, +y: U32, +hf: {Lv.Eval(f, n, us, bs) == Some{t} : Mu()}, +hy: {Lv.Eval(Twice(), n, us, bs) == Some{y} : Mu()}) -> {Lv.Eval(Ma.Add(f, Twice()), n, us, bs) == Some{U32.add(t, y)} : Mu()}:
  Lv.bind(U32, U32, Lv.Eval(f, n, us, bs), +a => Maybe.bind(&2, U32, U32, Lv.Eval(Twice(), n, us, bs), b => Some{U32.add(a, b)}), t, Some{U32.add(t, y)}, hf, Lv.bind(U32, U32, Lv.Eval(Twice(), n, us, bs), b => Some{U32.add(t, b)}, y, Some{U32.add(t, y)}, hy, {==}))

def spot.at(+f: Sh.Exp, +n: U32, +us: Vs(), +bs: Bs(), +t: U32, +e: U32, +hf: {Lv.Eval(f, n, us, bs) == Some{t} : Mu()}, +he: Tw.Is(us, G.Ent(), e)) -> {Lv.Eval(Root.exp(f), n, us, bs) == Some{Spot(t, e)} : Mu()}:
  Lv.bind(U32, U32, Lv.Eval(Ma.Add(f, Twice()), n, us, bs), a => Some{U32.sub(a, 1918)}, U32.add(t, U32.shln(U32.sub(e, 1), 1n)), Some{Spot(t, e)}, sum.at(f, n, us, bs, t, U32.shln(U32.sub(e, 1), 1n), hf, twice.at(n, us, bs, e, he)), {==})

def root.at(+f: Sh.Exp, +n: U32, +us: Vs(), +bs: Bs(), +t: U32, +e: U32, +hf: {Lv.Eval(f, n, us, bs) == Some{t} : Mu()}, +he: Tw.Is(us, G.Ent(), e)) -> {Lv.Eval(Sh.Exp.at{1, Root.exp(f)}, n, us, bs) == Me.Read(bs, 1, Spot(t, e)) : Mu()}:
  Lv.bind(U32, U32, Lv.Eval(Root.exp(f), n, us, bs), j => Me.Read(bs, 1, j), Spot(t, e), Me.Read(bs, 1, Spot(t, e)), spot.at(f, n, us, bs, t, e, hf, he), {==})

# The phase of the last entry
# ---------------------------

def link.there(+l: Nat, +two: Nat, +e: Nat, +us: Vs(), +bs: Bs(), +v: Bs(), +x: U32, +f: Pc.Fits(Sl.Slice.size(two)), +hb: Tw.Is(us, G.Base(), Gr.U(En.At(l, two))), +hr: Tw.Is(us, G.Rel(), Gr.U(Lk(two))), +he: Tw.Is(us, G.Ent(), Gr.U(e)), +w: S.View.of(bs, l, two, v), h: S.Link.is(v, two, Gr.U(En.Last(e)), x)) -> {Lv.Eval(Tw.Phase(), Gr.U(l), us, bs) == Some{x} : Mu()}:
  Lv.bind(U32, U32, Lv.Eval(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.Last(1))), Gr.U(l), us, bs), j => Me.Read(bs, 0, j), Gr.U(Nat.add(En.At(l, two), Nat.add(Lk(two), En.Last(e)))), Some{x}, Pf.link.at(Gr.U(l), two, En.At(l, two), En.Last(e), us, bs, hb, hr, G.Last(1), En.last.at(Gr.U(l), us, bs, e, he)), Sw.link.slot(bs, l, two, v, En.Last(e), x, f, w, h))

# the lane reads the word of its view
def link.of(+l: Nat, +two: Nat, +e: Nat, +us: Vs(), +bs: Bs(), +v: Bs(), +m: U32, sm: Sw.Small(two), +hb: Tw.Is(us, G.Base(), Gr.U(En.At(l, two))), +hr: Tw.Is(us, G.Rel(), Gr.U(Lk(two))), +he: Tw.Is(us, G.Ent(), Gr.U(e)), +w: S.View.of(bs, l, two, v), +hm: {Lv.Eval(Tw.Phase(), Gr.U(l), us, bs) == Some{m} : Mu()}, s: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(En.Last(e)), x)>) -> S.Link.is(v, two, Gr.U(En.Last(e)), m):
  match sm s:
    case Tuple{+f, _} Tuple{+x, +h}:
      %Tw.same(Lv.Eval(Tw.Phase(), Gr.U(l), us, bs), x, m, link.there(l, two, e, us, bs, v, x, f, hb, hr, he, w, h), hm) : S.Link.is(v, two, Gr.U(En.Last(e)), _)
      h

# and on a view that has this word it is the same
def phase.view(+two: Nat, +e: Nat, +us: Vs(), +u: Bs(), +m: U32, +hr: Tw.Is(us, G.Rel(), Gr.U(Lk(two))), +he: Tw.Is(us, G.Ent(), Gr.U(e)), h: S.Link.is(u, two, Gr.U(En.Last(e)), m)) -> {Lv.Eval(G.M(G.Last(1)), 0, us, u) == Some{m} : Mu()}:
  +j = {Lv.bind(U32, U32, Me.At(U32, us, G.Rel(), 0), +a => Maybe.bind(&2, U32, U32, Lv.Eval(G.Last(1), 0, us, u), b => Some{U32.add(a, b)}), Gr.U(Lk(two)), Some{U32.add(Gr.U(Lk(two)), Gr.U(En.Last(e)))}, hr,
    Lv.bind(U32, U32, Lv.Eval(G.Last(1), 0, us, u), b => Some{U32.add(Gr.U(Lk(two)), b)}, Gr.U(En.Last(e)), Some{U32.add(Gr.U(Lk(two)), Gr.U(En.Last(e)))}, En.last.at(0, us, u, e, he), {==})) : {Lv.Eval(Ma.Add(G.V(G.Rel()), G.Last(1)), 0, us, u) == Some{U32.add(Gr.U(Lk(two)), Gr.U(En.Last(e)))} : Mu()}}
  Lv.bind(U32, U32, Lv.Eval(Ma.Add(G.V(G.Rel()), G.Last(1)), 0, us, u), a => Me.Read(u, 0, a), U32.add(Gr.U(Lk(two)), Gr.U(En.Last(e))), Some{m}, j, h)

# The last entry
# --------------

def First() -> Sh.Exp:
  Ma.Shr(G.Reg(54), 2)

def Older() -> Sh.Code:
  G.When(Tw.Older(), Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()))

def Entry() -> Sh.Code:
  Ma.Let(G.Watch(), Sh.Exp.at{1, Root.exp(First())}, Older())

def Tail() -> Sh.Code:
  Ma.Let(G.Watch(), G.None32(), Ma.Let(G.Phase(), G.K(0), G.When(G.V(G.Ent()), Entry())))

# the variables that stay
def Has(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs()) -> Data:
  Gc.And(Gc.And(Tw.Is(us, G.Ent(), Gr.U(c)), Tw.Is(us, G.Rel(), Gr.U(Lk(two)))), Gc.And(Tw.Is(us, G.Base(), Gr.U(En.At(l, two))), {Lv.Eval(Tw.First(), Gr.U(l), us, bs) == Some{t} : Mu()}))

def has.set(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +j: U32, +x: U32, +w1: {Lv.Exp.free(G.V(G.Ent()), j) == True{} : Bool}, +w2: {Lv.Exp.free(G.V(G.Rel()), j) == True{} : Bool}, +w3: {Lv.Exp.free(G.V(G.Base()), j) == True{} : Bool}, +w4: {Lv.Exp.free(Tw.First(), j) == True{} : Bool}, h: Has(l, two, c, t, us, bs)) -> Has(l, two, c, t, Me.With(U32, us, j, 0, x), bs):
  match h:
    case Tuple{Tuple{a, b}, Tuple{d, e}}:
      ((Lv.eval.to(G.V(G.Ent()), j, x, 0, us, bs, Gr.U(c), w1, a), Lv.eval.to(G.V(G.Rel()), j, x, 0, us, bs, Gr.U(Lk(two)), w2, b)), (Lv.eval.to(G.V(G.Base()), j, x, 0, us, bs, Gr.U(En.At(l, two)), w3, d), Lv.eval.to(Tw.First(), j, x, Gr.U(l), us, bs, t, w4, e)))

# u: has the words that the lane reads of bs. ws: the variables at the end
def Alike(+l: Nat, +two: Nat, +c: Nat, +t: U32, +v: Bs(), +u: Bs(), +bs: Bs(), +ws: Vs()) -> Data:
  Gc.And(Gc.And(Sw.Small(two), Gc.Le(c, 24n)), Gc.And(S.View.of(bs, l, two, v), Gc.And(Gc.Alt({S.Link(u, two, Gr.U(En.Last(c))) == S.Link(v, two, Gr.U(En.Last(c))) : Mu()}, {Lv.Eval(Tw.Older(), 0, ws, u) == Some{0} : Mu()}),
    Gc.And({Me.Read(bs, 1, Spot(t, Gr.U(c))) == Me.Read(u, 1, Spot(t, Gr.U(c))) : Mu()}, {Lv.Eval(First(), 0, ws, u) == Some{t} : Mu()}))))

def older.set(+us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +u: Bs(), +n: U32, +m: U32, h: {Lv.Eval(G.M(G.Last(1)), 0, us, u) == Some{m} : Mu()}, r: Lv.Ran(Ma.End(), n, Me.With(U32, us, G.Phase(), 0, m), bs, ws, cs)) -> Lv.Ran(Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()), 0, us, u, ws, u):
  set.run(G.Phase(), G.M(G.Last(1)), Ma.End(), us, u, ws, u, m, h, (%Lv.end.vs(Me.With(U32, us, G.Phase(), 0, m), bs, ws, cs, r) : {Some{Me.St{Me.With(U32, us, G.Phase(), 0, m), u}} == Some{Me.St{_, u}} : End()}; {==}))

def older.phase(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +v: Bs(), +u: Bs(), +m: U32, +q: U32, h: Has(l, two, c, t, us, bs), a: Alike(l, two, c, t, v, u, bs, ws), +hq: {U32.is_ne(q, 0) == True{} : Bool}, +ho: {Lv.Eval(Tw.Older(), Gr.U(l), ws, bs) == Some{q} : Mu()}, +hm: {Lv.Eval(Tw.Phase(), Gr.U(l), us, bs) == Some{m} : Mu()}) -> {Lv.Eval(G.M(G.Last(1)), 0, us, u) == Some{m} : Mu()}:
  match h a:
    case Tuple{Tuple{+he, +hr}, Tuple{+hb, _}} Tuple{Tuple{+sm, +le}, Tuple{+w, Tuple{Inl{+e}, _}}}:
      +x = {link.of(l, two, c, us, bs, v, m, sm, hb, hr, he, w, hm, Ln.there(bs, two, l, v, En.Last(c), En.last.low(c, le), sm, w)) : S.Link.is(v, two, Gr.U(En.Last(c)), m)}
      phase.view(two, c, us, u, m, hr, he, Equal.trans(Mu(), S.Link(u, two, Gr.U(En.Last(c))), S.Link(v, two, Gr.U(En.Last(c))), Some{m}, e, x))
    case _ Tuple{_, Tuple{_, Tuple{Inr{+e}, _}}}:
      K.ft({Lv.Eval(G.M(G.Last(1)), 0, us, u) == Some{m} : Mu()}, Equal.trans(Bool, True{}, U32.is_ne(q, 0), False{}, Equal.sym(Bool, U32.is_ne(q, 0), True{}, hq), (%Equal.sym(U32, q, 0, Tw.same(Lv.Eval(Tw.Older(), 0, ws, u), q, 0, ho, e)) : {U32.is_ne(_, 0) == False{} : Bool}; {==})))

def older.step(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +q: U32, +h: Has(l, two, c, t, us, bs), +a: Alike(l, two, c, t, v, u, bs, ws), +hq: {U32.is_ne(q, 0) == True{} : Bool}, +ho: {Lv.Eval(Tw.Older(), Gr.U(l), ws, bs) == Some{q} : Mu()}, k: Tw.Step(G.Phase(), Tw.Phase(), Ma.End(), Gr.U(l), us, bs, ws, cs)) -> Lv.Ran(Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()), 0, us, u, ws, u):
  match k:
    case (+m, (+e, +r)):
      older.set(us, bs, ws, cs, u, Gr.U(l), m, older.phase(l, two, c, t, us, bs, ws, v, u, m, q, h, a, hq, ho, e), r)

def older.arm(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +q: U32, +h: Has(l, two, c, t, us, bs), +a: Alike(l, two, c, t, v, u, bs, ws), +ho: {Lv.Eval(Tw.Older(), Gr.U(l), ws, bs) == Some{q} : Mu()}, +hu: {Lv.Eval(Tw.Older(), 0, us, u) == Some{q} : Mu()}, k: Tw.Asked(Ma.Let(G.Phase(), Tw.Phase(), Ma.End()), Gr.U(l), us, bs, ws, cs, U32.is_ne(q, 0))) -> Lv.Ran(Older(), 0, us, u, ws, u):
  match k:
    case Inl{Tuple{+e, +f}}:
      %f : Lv.Ran(Older(), 0, us, u, _, u)
      when.no(Tw.Older(), Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()), us, u, q, hu, e)
    case Inr{Tuple{+e, +r}}:
      when.yes(Tw.Older(), Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()), us, u, ws, u, q, hu, e, older.step(l, two, c, t, us, bs, ws, cs, v, u, q, h, a, e, ho, Tw.set.split(G.Phase(), Tw.Phase(), Ma.End(), Gr.U(l), us, bs, ws, cs, r)))

def older(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +h: Has(l, two, c, t, us, bs), +a: Alike(l, two, c, t, v, u, bs, ws), +r: Lv.Ran(Tw.Phases(), Gr.U(l), us, bs, ws, cs), k: Hp.Ex(U32, q => Gc.And({Lv.Eval(Tw.Older(), Gr.U(l), us, bs) == Some{q} : Mu()}, Tw.Asked(Ma.Let(G.Phase(), Tw.Phase(), Ma.End()), Gr.U(l), us, bs, ws, cs, U32.is_ne(q, 0))))) -> Lv.Ran(Older(), 0, us, u, ws, u):
  match k:
    case (+q, (+e, +x)):
      older.arm(l, two, c, t, us, bs, ws, cs, v, u, q, h, a, Lv.after(Tw.Phases(), Lv.Fact.exp{Tw.Older(), Gr.U(l), bs, Some{q}}, Gr.U(l), us, bs, ws, cs, {==}, r, e), e, x)

def root.view(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +v: Bs(), +u: Bs(), +x: U32, h: Has(l, two, c, t, us, bs), a: Alike(l, two, c, t, v, u, bs, ws), +e: {Lv.Eval(Tw.Root(), Gr.U(l), us, bs) == Some{x} : Mu()}) -> {Lv.Eval(Sh.Exp.at{1, Root.exp(First())}, 0, us, u) == Some{x} : Mu()}:
  match h a:
    case Tuple{Tuple{+he, _}, Tuple{_, +hf}} Tuple{_, Tuple{_, Tuple{_, Tuple{+rd, +fu}}}}:
      +j = Spot(t, Gr.U(c))
      Equal.trans(Mu(), Lv.Eval(Sh.Exp.at{1, Root.exp(First())}, 0, us, u), Me.Read(u, 1, j), Some{x}, root.at(First(), 0, us, u, t, Gr.U(c), fu, he), Equal.trans(Mu(), Me.Read(u, 1, j), Me.Read(bs, 1, j), Some{x}, Equal.sym(Mu(), Me.Read(bs, 1, j), Me.Read(u, 1, j), rd),
        Equal.trans(Mu(), Me.Read(bs, 1, j), Lv.Eval(Tw.Root(), Gr.U(l), us, bs), Some{x}, Equal.sym(Mu(), Lv.Eval(Tw.Root(), Gr.U(l), us, bs), Me.Read(bs, 1, j), root.at(Tw.First(), Gr.U(l), us, bs, t, Gr.U(c), hf, he)), e)))

def entry(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +h: Has(l, two, c, t, us, bs), +a: Alike(l, two, c, t, v, u, bs, ws), k: Tw.Step(G.Watch(), Tw.Root(), Tw.Phases(), Gr.U(l), us, bs, ws, cs)) -> Lv.Ran(Entry(), 0, us, u, ws, u):
  match k:
    case (+x, (+e, +r)):
      set.run(G.Watch(), Sh.Exp.at{1, Root.exp(First())}, Older(), us, u, ws, u, x, root.view(l, two, c, t, us, bs, ws, v, u, x, h, a, e),
        older(l, two, c, t, Me.With(U32, us, G.Watch(), 0, x), bs, ws, cs, v, u, has.set(l, two, c, t, us, bs, G.Watch(), x, {==}, {==}, {==}, {==}, h), a, r, Tw.asked(Tw.Older(), Ma.Let(G.Phase(), Tw.Phase(), Ma.End()), Gr.U(l), Me.With(U32, us, G.Watch(), 0, x), bs, ws, cs, r)))

def tail.arm(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +h: Has(l, two, c, t, us, bs), +a: Alike(l, two, c, t, v, u, bs, ws), k: Hp.Ex(U32, q => Gc.And({Lv.Eval(G.V(G.Ent()), Gr.U(l), us, bs) == Some{q} : Mu()}, Tw.Asked(Tw.Entry(), Gr.U(l), us, bs, ws, cs, U32.is_ne(q, 0))))) -> Lv.Ran(G.When(G.V(G.Ent()), Entry()), 0, us, u, ws, u):
  match k:
    case Tuple{+q, Tuple{+e, Inl{Tuple{+f, +g}}}}:
      %g : Lv.Ran(G.When(G.V(G.Ent()), Entry()), 0, us, u, _, u)
      when.no(G.V(G.Ent()), Entry(), us, u, q, e, f)
    case Tuple{+q, Tuple{+e, Inr{Tuple{+f, +r}}}}:
      when.yes(G.V(G.Ent()), Entry(), us, u, ws, u, q, e, f, entry(l, two, c, t, us, bs, ws, cs, v, u, h, a, Tw.set.split(G.Watch(), Tw.Root(), Tw.Phases(), Gr.U(l), us, bs, ws, cs, r)))

def tail(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +h: Has(l, two, c, t, us, bs), +a: Alike(l, two, c, t, v, u, bs, ws), +r: Lv.Ran(Tw.Tail(), Gr.U(l), us, bs, ws, cs)) -> Lv.Ran(Tail(), 0, us, u, ws, u):
  +h1 = {has.set(l, two, c, t, us, bs, G.Watch(), 4294967295, {==}, {==}, {==}, {==}, h) : Has(l, two, c, t, Me.With(U32, us, G.Watch(), 0, 4294967295), bs)}
  tail.arm(l, two, c, t, Tw.Cleared(us), bs, ws, cs, v, u, has.set(l, two, c, t, Me.With(U32, us, G.Watch(), 0, 4294967295), bs, G.Phase(), 0, {==}, {==}, {==}, {==}, h1), a, Tw.asked(G.V(G.Ent()), Tw.Entry(), Gr.U(l), Tw.Cleared(us), bs, ws, cs, r))

# The five values
# ---------------

# d: what comes behind them on the slice, and on the view
def Next(+l: Nat, +two: Nat, +c: Nat, +t: U32, +bs: Bs(), +ws: Vs(), +cs: Bs(), +u: Bs(), +d: Sh.Code, +d2: Sh.Code) -> Type:
  @+us: Vs() -> Has(l, two, c, t, us, bs) -> Lv.Ran(d, Gr.U(l), us, bs, ws, cs) -> Lv.Ran(d2, 0, us, u, ws, u)

def value.go(+l: Nat, +two: Nat, +c: Nat, +t: U32, +bs: Bs(), +ws: Vs(), +cs: Bs(), +u: Bs(), +d: Sh.Code, +d2: Sh.Code, +i: U32, +e: Sh.Exp, +b: {Ta.Blind.exp(e) == True{} : Bool}, +w1: {Lv.Exp.free(G.V(G.Ent()), i) == True{} : Bool}, +w2: {Lv.Exp.free(G.V(G.Rel()), i) == True{} : Bool}, +w3: {Lv.Exp.free(G.V(G.Base()), i) == True{} : Bool}, +w4: {Lv.Exp.free(Tw.First(), i) == True{} : Bool}, next: Next(l, two, c, t, bs, ws, cs, u, d, d2), +us: Vs(), +h: Has(l, two, c, t, us, bs), s: Tw.Step(i, e, d, Gr.U(l), us, bs, ws, cs)) -> Lv.Ran(Sh.Code.set{i, e, d2}, 0, us, u, ws, u):
  match s:
    case (+x, (+v, +r)):
      set.run(i, e, d2, us, u, ws, u, x, Ta.ev.to(e, Gr.U(l), us, bs, u, x, b, v), next(Me.With(U32, us, i, 0, x))(has.set(l, two, c, t, us, bs, i, x, w1, w2, w3, w4, h))(r))

def value(+l: Nat, +two: Nat, +c: Nat, +t: U32, +bs: Bs(), +ws: Vs(), +cs: Bs(), +u: Bs(), +d: Sh.Code, +d2: Sh.Code, +i: U32, +e: Sh.Exp, +b: {Ta.Blind.exp(e) == True{} : Bool}, +w1: {Lv.Exp.free(G.V(G.Ent()), i) == True{} : Bool}, +w2: {Lv.Exp.free(G.V(G.Rel()), i) == True{} : Bool}, +w3: {Lv.Exp.free(G.V(G.Base()), i) == True{} : Bool}, +w4: {Lv.Exp.free(Tw.First(), i) == True{} : Bool}, next: Next(l, two, c, t, bs, ws, cs, u, d, d2)) -> Next(l, two, c, t, bs, ws, cs, u, Sh.Code.set{i, e, d}, Sh.Code.set{i, e, d2}):
  +us => +h => +r => value.go(l, two, c, t, bs, ws, cs, u, d, d2, i, e, b, w1, w2, w3, w4, next, us, h, Tw.set.split(i, e, d, Gr.U(l), us, bs, ws, cs, r))

def V5() -> Sh.Code:
  Ma.Let(G.Ready(), Tw.Ready(), Tail())

def V4() -> Sh.Code:
  Ma.Let(G.Spec(), Tw.Spec(), V5())

def V3() -> Sh.Code:
  Ma.Let(G.Ripe(), Tw.Clip(G.Ripe()), V4())

def V2() -> Sh.Code:
  Ma.Let(G.Fc(), Tw.Clip(G.Fc()), V3())

def Seven() -> Sh.Code:
  Ma.Let(G.Aged(), Tw.Clip(G.Aged()), V2())

def seven(+l: Nat, +two: Nat, +c: Nat, +t: U32, +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +a: Alike(l, two, c, t, v, u, bs, ws)) -> Next(l, two, c, t, bs, ws, cs, u, Tw.Seven(), Seven()):
  value(l, two, c, t, bs, ws, cs, u, Tw.D2(), V2(), G.Aged(), Tw.Clip(G.Aged()), {==}, {==}, {==}, {==}, {==},
    value(l, two, c, t, bs, ws, cs, u, Tw.D3(), V3(), G.Fc(), Tw.Clip(G.Fc()), {==}, {==}, {==}, {==}, {==},
      value(l, two, c, t, bs, ws, cs, u, Tw.D4(), V4(), G.Ripe(), Tw.Clip(G.Ripe()), {==}, {==}, {==}, {==}, {==},
        value(l, two, c, t, bs, ws, cs, u, Tw.D5(), V5(), G.Spec(), Tw.Spec(), {==}, {==}, {==}, {==}, {==},
          value(l, two, c, t, bs, ws, cs, u, Tw.Tail(), Tail(), G.Ready(), Tw.Ready(), {==}, {==}, {==}, {==}, {==},
            +us => +h => +r => tail(l, two, c, t, us, bs, ws, cs, v, u, h, a, r))))))

# The two words, and Top
# ----------------------

def J1(+t: U32) -> U32:
  U32.sub(t, 1920)

def J2(+t: U32) -> U32:
  U32.sub(t, 2)

def Place(+k: U32) -> Sh.Exp:
  Ma.Sub(First(), G.K(k))

def TwoPut() -> Sh.Code:
  Ma.Put(1, Place(2), Tw.Keeps(), Seven())

def Top() -> Sh.Code:
  Ma.Put(1, Place(1920), G.V(G.Ent()), TwoPut())

def top.is() -> {Top() == G.Top() : Sh.Code}:
  {==}

def place.at(+k: U32, +us: Vs(), +u: Bs(), +t: U32, h: {Lv.Eval(First(), 0, us, u) == Some{t} : Mu()}) -> {Lv.Eval(Place(k), 0, us, u) == Some{U32.sub(t, k)} : Mu()}:
  Lv.bind(U32, U32, Lv.Eval(First(), 0, us, u), a => Some{U32.sub(a, k)}, t, Some{U32.sub(t, k)}, h, {==})

def first.do(+us: Vs(), +u: Bs(), +j: U32, +x: U32, +t: U32, +i: W.In(u, 1, j), h: {Lv.Eval(First(), 0, us, u) == Some{t} : Mu()}) -> {Lv.Eval(First(), 0, us, St.Do(u, 1, j, x)) == Some{t} : Mu()}:
  Equal.trans(Mu(), Lv.Eval(First(), 0, us, St.Do(u, 1, j, x)), Lv.Eval(First(), 0, us, u), Some{t}, Lv.eval.off(First(), 1, j, x, 0, us, u, St.Do(u, 1, j, x), St.do.is(u, 1, j, x, i), {==}), h)

# as Alike, before the two writes
def Before(+l: Nat, +two: Nat, +c: Nat, +t: U32, +v: Bs(), +u: Bs(), +bs: Bs(), +ws: Vs()) -> Data:
  Gc.And(Gc.And(Sw.Small(two), Gc.Le(c, 24n)), Gc.And(S.View.of(bs, l, two, v), Gc.And(Gc.Alt({S.Link(u, two, Gr.U(En.Last(c))) == S.Link(v, two, Gr.U(En.Last(c))) : Mu()}, {Lv.Eval(Tw.Older(), 0, ws, u) == Some{0} : Mu()}),
    Gc.And(Sc.Buffer.same(u, bs, 1), {Lv.Eval(First(), 0, ws, u) == Some{t} : Mu()}))))

def Two(+u: Bs(), +t: U32, +x: U32, +y: U32) -> Bs():
  St.Do(St.Do(u, 1, J1(t), x), 1, J2(t), y)

# the word i of b is the same in both, after both writes
def two.word(+v: Bs(), +w: Bs(), +t: U32, +x: U32, +y: U32, +b: U32, +i: U32, +v1: W.In(v, 1, J1(t)), +w1: W.In(w, 1, J1(t)), +v2: W.In(St.Do(v, 1, J1(t), x), 1, J2(t)), +w2: W.In(St.Do(w, 1, J1(t), x), 1, J2(t)), e: {Me.Read(v, b, i) == Me.Read(w, b, i) : Mu()}) -> {Me.Read(Two(v, t, x, y), b, i) == Me.Read(Two(w, t, x, y), b, i) : Mu()}:
  Pa.do.word(St.Do(v, 1, J1(t), x), St.Do(w, 1, J1(t), x), 1, J2(t), y, b, i, v2, w2, Pa.do.word(v, w, 1, J1(t), x, b, i, v1, w1, e))

# the second place is there still
def in.two(+v: Bs(), +t: U32, +x: U32, +i1: W.In(v, 1, J1(t)), i2: W.In(v, 1, J2(t))) -> W.In(St.Do(v, 1, J1(t), x), 1, J2(t)):
  W.in.move(v, St.Do(v, 1, J1(t), x), 1, J2(t), St.do.size(v, 1, J1(t), x, 1, i1), i2)

def alike.alt(+two: Nat, +c: Nat, +t: U32, +v: Bs(), +u: Bs(), +ws: Vs(), +x: U32, +y: U32, +v1: W.In(v, 1, J1(t)), +u1: W.In(u, 1, J1(t)), +v2: W.In(St.Do(v, 1, J1(t), x), 1, J2(t)), +u2: W.In(St.Do(u, 1, J1(t), x), 1, J2(t)), a: Gc.Alt({S.Link(u, two, Gr.U(En.Last(c))) == S.Link(v, two, Gr.U(En.Last(c))) : Mu()}, {Lv.Eval(Tw.Older(), 0, ws, u) == Some{0} : Mu()})) ->
    Gc.Alt({S.Link(Two(u, t, x, y), two, Gr.U(En.Last(c))) == S.Link(Two(v, t, x, y), two, Gr.U(En.Last(c))) : Mu()}, {Lv.Eval(Tw.Older(), 0, ws, Two(u, t, x, y)) == Some{0} : Mu()}):
  match a:
    case Inl{+e}:
      Inl{two.word(u, v, t, x, y, 0, U32.add(Gr.U(Lk(two)), Gr.U(En.Last(c))), u1, v1, u2, v2, e)}
    case Inr{e}:
      Inr{e}

def alike(+l: Nat, +two: Nat, +c: Nat, +t: U32, +v: Bs(), +u: Bs(), +bs: Bs(), +ws: Vs(), +x: U32, +y: U32, +i1: W.In(bs, 1, J1(t)), +i2: W.In(bs, 1, J2(t)), b: Before(l, two, c, t, v, u, bs, ws)) -> Alike(l, two, c, t, Two(v, t, x, y), Two(u, t, x, y), Two(bs, t, x, y), ws):
  match b:
    case Tuple{+sm, Tuple{+w, Tuple{+a, Tuple{+e, +f}}}}:
      +ev = {Qu.one.of(v, bs, Gr.U(En.At(l, two)), Sl.Slice.size(two), w) : Sc.Buffer.same(v, bs, 1)}
      +v1 = {Qu.there.one(v, bs, 1, J1(t), ev, i1) : W.In(v, 1, J1(t))}
      +u1 = {Qu.there.one(u, bs, 1, J1(t), e, i1) : W.In(u, 1, J1(t))}
      +v2 = {in.two(v, t, x, v1, Qu.there.one(v, bs, 1, J2(t), ev, i2)) : W.In(St.Do(v, 1, J1(t), x), 1, J2(t))}
      +u2 = {in.two(u, t, x, u1, Qu.there.one(u, bs, 1, J2(t), e, i2)) : W.In(St.Do(u, 1, J1(t), x), 1, J2(t))}
      +b2 = {in.two(bs, t, x, i1, i2) : W.In(St.Do(bs, 1, J1(t), x), 1, J2(t))}
      +ps = {La.Puts(La.Two.both{x, y}, t) : St.Stores()}
      (sm, (Qu.after(ps, v, bs, Gr.U(En.At(l, two)), Sl.Slice.size(two), (Qu.there.one(v, bs, 1, J2(t), ev, i2), (v1, Unit{})), (i2, (i1, Unit{})), {==}, w), (alike.alt(two, c, t, v, u, ws, x, y, v1, u1, v2, u2, a),
        (two.word(bs, u, t, x, y, 1, Spot(t, Gr.U(c)), i1, u1, b2, u2, Equal.sym(Mu(), Me.Read(u, 1, Spot(t, Gr.U(c))), Me.Read(bs, 1, Spot(t, Gr.U(c))), Pe.buf.read(bs, u, 1, Spot(t, Gr.U(c)), e))), first.do(ws, St.Do(u, 1, J1(t), x), J2(t), y, t, u2, first.do(ws, u, J1(t), x, t, u1, f))))))

def has.two(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +x: U32, +y: U32, +i1: W.In(bs, 1, J1(t)), +i2: W.In(bs, 1, J2(t)), h: Has(l, two, c, t, us, bs)) -> Has(l, two, c, t, us, Two(bs, t, x, y)):
  match h:
    case Tuple{a, Tuple{b, +e}}:
      +b1 = St.Do(bs, 1, J1(t), x)
      (a, (b, La.first.after(Gr.U(l), us, b1, St.Do(b1, 1, J2(t), y), J2(t), y, t, St.do.is(b1, 1, J2(t), y, in.two(bs, t, x, i1, i2)), La.first.after(Gr.U(l), us, bs, b1, J1(t), x, t, St.do.is(bs, 1, J1(t), x, i1), e))))

def top.run(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +x: U32, +y: U32, +h: Has(l, two, c, t, us, bs), +b: Before(l, two, c, t, v, u, bs, ws), +i1: W.In(bs, 1, J1(t)), +i2: W.In(bs, 1, J2(t)), +hx: Tw.Is(us, G.Ent(), x), +hy: {Lv.Eval(Tw.Keeps(), Gr.U(l), us, bs) == Some{y} : Mu()},
  +r: Lv.Ran(Tw.Seven(), Gr.U(l), us, Two(bs, t, x, y), ws, cs)) -> Lv.Ran(G.Top(), 0, us, u, ws, Two(u, t, x, y)):
  (_, (_, (_, (+e, +f)))) = b
  +u1 = {Qu.there.one(u, bs, 1, J1(t), e, i1) : W.In(u, 1, J1(t))}
  +u2 = {in.two(u, t, x, u1, Qu.there.one(u, bs, 1, J2(t), e, i2)) : W.In(St.Do(u, 1, J1(t), x), 1, J2(t))}
  +d = {St.Do(u, 1, J1(t), x) : Bs()}
  put.run(Place(1920), G.V(G.Ent()), TwoPut(), us, u, ws, Two(u, t, x, y), J1(t), x, place.at(1920, us, u, t, f), hx, u1,
    put.run(Place(2), Tw.Keeps(), Seven(), us, d, ws, Two(u, t, x, y), J2(t), y, place.at(2, us, d, t, first.do(us, u, J1(t), x, t, u1, f)), Ta.ev.to(Tw.Keeps(), Gr.U(l), us, bs, d, y, {==}, hy), u2,
      seven(l, two, c, t, Two(bs, t, x, y), ws, cs, Two(v, t, x, y), Two(u, t, x, y), alike(l, two, c, t, v, u, bs, ws, x, y, i1, i2, b))(us)(has.two(l, two, c, t, us, bs, x, y, i1, i2, h))(r)))

# What the run is
# ---------------

# a code c on the view, from vs, as the lane ran it from bs to us, ds
def Ran(+c: Sh.Code, +t: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +v: Bs(), +u: Bs()) -> Data:
  Hp.Ex(La.Two, p => Gc.And(Gc.And(St.There(La.Puts(p, t), bs), {ds == St.After(La.Puts(p, t), bs) : Bs()}), Gc.And(La.Sets(La.Late.vars(), vs, us), Gc.And(Gc.And(St.There(La.Puts(p, t), u), Lv.Ran(c, 0, vs, u, us, St.After(La.Puts(p, t), u))), Gc.And(St.There(La.Puts(p, t), v), Lv.Ran(c, 0, vs, v, us, St.After(La.Puts(p, t), v)))))))

def top.close(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +x: U32, +y: U32, +h: Has(l, two, c, t, us, bs), +b: Before(l, two, c, t, v, u, bs, ws), +b0: Before(l, two, c, t, v, v, bs, ws), +i1: W.In(bs, 1, J1(t)), +i2: W.In(St.Do(bs, 1, J1(t), x), 1, J2(t)), +hx: Tw.Is(us, G.Ent(), x), +hy: {Lv.Eval(Tw.Keeps(), Gr.U(l), us, bs) == Some{y} : Mu()},
  +r: Lv.Ran(Tw.Seven(), Gr.U(l), us, Two(bs, t, x, y), ws, cs), k: La.Left(La.Late.vars(), us, Two(bs, t, x, y), ws, cs)) -> Ran(G.Top(), t, us, bs, ws, cs, v, u):
  (_, (_, (_, (+e, _)))) = b
  (_, (_, (_, (+e0, _)))) = b0
  (+g, +s) = k
  +j2 = {W.in.move(St.Do(bs, 1, J1(t), x), bs, 1, J2(t), Equal.sym(Mu(), W.Size(St.Do(bs, 1, J1(t), x), 1), W.Size(bs, 1), St.do.size(bs, 1, J1(t), x, 1, i1)), i2) : W.In(bs, 1, J2(t))}
  +tb = {(j2, (i1, Unit{})) : St.There(La.Puts(La.Two.both{x, y}, t), bs)}
  (La.Two.both{x, y}, ((tb, g), (s, ((Qu.there.both(La.Two.both{x, y}, t, u, bs, e, tb), top.run(l, two, c, t, us, bs, ws, cs, v, u, x, y, h, b, i1, j2, hx, hy, r)), (Qu.there.both(La.Two.both{x, y}, t, v, bs, e0, tb), top.run(l, two, c, t, us, bs, ws, cs, v, v, x, y, h, b0, i1, j2, hx, hy, r))))))

def has.ent(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), h: Has(l, two, c, t, us, bs)) -> {Lv.Eval(Tw.First(), Gr.U(l), us, bs) == Some{t} : Mu()}:
  (_, (_, e)) = h
  e

def top.last(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +es: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +x: U32, +y: U32, +h: Has(l, two, c, t, us, bs), +b: Before(l, two, c, t, v, u, bs, ws), +b0: Before(l, two, c, t, v, v, bs, ws), +hx: Tw.Is(us, G.Ent(), x), +i1: W.In(bs, 1, J1(t)), +hy: {Lv.Eval(Tw.Keeps(), Gr.U(l), us, bs) == Some{y} : Mu()}, a: Gc.And(W.In(St.Do(bs, 1, J1(t), x), 1, J2(t)), {es == Two(bs, t, x, y) : Bs()}), +r: Lv.Ran(Tw.Seven(), Gr.U(l), us, es, ws, cs)) -> Ran(G.Top(), t, us, bs, ws, cs, v, u):
  (+i2, +e) = a
  top.close(l, two, c, t, us, bs, ws, cs, v, u, x, y, h, b, b0, i1, i2, hx, hy, (%e : Lv.Ran(Tw.Seven(), Gr.U(l), us, _, ws, cs); r), La.sets(Tw.Seven(), La.Late.vars(), {==})(Gr.U(l))(us)(Two(bs, t, x, y))(ws)(cs)((%e : Lv.Ran(Tw.Seven(), Gr.U(l), us, _, ws, cs); r)))

def top.two(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +x: U32, +h: Has(l, two, c, t, us, bs), +b: Before(l, two, c, t, v, u, bs, ws), +b0: Before(l, two, c, t, v, v, bs, ws), +hx: Tw.Is(us, G.Ent(), x), a: Gc.And(W.In(bs, 1, J1(t)), {ds == St.Do(bs, 1, J1(t), x) : Bs()}), r: Lv.Wrote(1, Tw.Place(2), Tw.Keeps(), Tw.Seven(), Gr.U(l), us, ds, ws, cs)) -> Ran(G.Top(), t, us, bs, ws, cs, v, u):
  match a r:
    case Tuple{+i1, +e1} Tuple{+j, Tuple{+y, Tuple{+es, Tuple{+vj, Tuple{+vy, Tuple{+w, +r}}}}}}:
      +d = {St.Do(bs, 1, J1(t), x) : Bs()}
      +f1 = {La.first.after(Gr.U(l), us, bs, d, J1(t), x, t, St.do.is(bs, 1, J1(t), x, i1), has.ent(l, two, c, t, us, bs, h)) : {Lv.Eval(Tw.First(), Gr.U(l), us, d) == Some{t} : Mu()}}
      +vj2 = {(%e1 : {Lv.Eval(Tw.Place(2), Gr.U(l), us, _) == Some{j} : Mu()}; vj) : {Lv.Eval(Tw.Place(2), Gr.U(l), us, d) == Some{j} : Mu()}}
      +e2 = {Tw.same(Lv.Eval(Tw.Place(2), Gr.U(l), us, d), j, J2(t), vj2, La.place(t, 2, Gr.U(l), us, d, f1)) : {j == J2(t) : U32}}
      +w2 = {(%e2 : {Me.Write(d, 1, _, y) == Some{es} : Maybe<&2, Bs()>}; (%e1 : {Me.Write(_, 1, j, y) == Some{es} : Maybe<&2, Bs()>}; w)) : {Me.Write(d, 1, J2(t), y) == Some{es} : Maybe<&2, Bs()>}}
      top.last(l, two, c, t, us, bs, es, ws, cs, v, u, x, y, h, b, b0, hx, i1, vy, La.do.of(d, 1, J2(t), y, es, w2), r)

def top.one(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +h: Has(l, two, c, t, us, bs), +b: Before(l, two, c, t, v, u, bs, ws), +b0: Before(l, two, c, t, v, v, bs, ws), r: Lv.Wrote(1, Tw.Place(1920), G.V(G.Ent()), Ma.Put(1, Tw.Place(2), Tw.Keeps(), Tw.Seven()), Gr.U(l), us, bs, ws, cs)) -> Ran(G.Top(), t, us, bs, ws, cs, v, u):
  match r:
    case (+j, (+x, (+ds, (+vj, (+vx, (+w, +r)))))):
      +e = {Tw.same(Lv.Eval(Tw.Place(1920), Gr.U(l), us, bs), j, J1(t), vj, La.place(t, 1920, Gr.U(l), us, bs, has.ent(l, two, c, t, us, bs, h))) : {j == J1(t) : U32}}
      +g = {(%e : {Me.Write(bs, 1, _, x) == Some{ds} : Maybe<&2, Bs()>}; w) : {Me.Write(bs, 1, J1(t), x) == Some{ds} : Maybe<&2, Bs()>}}
      top.two(l, two, c, t, us, bs, ds, ws, cs, v, u, x, h, b, b0, vx, La.do.of(bs, 1, J1(t), x, ds, g), Lv.wrote(1, Tw.Place(2), Tw.Keeps(), Tw.Seven(), Gr.U(l), us, ds, ws, cs, r))

# LEMMA
def top(+l: Nat, +two: Nat, +c: Nat, +t: U32, +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +u: Bs(), +h: Has(l, two, c, t, us, bs), +b: Before(l, two, c, t, v, u, bs, ws), +b0: Before(l, two, c, t, v, v, bs, ws), r: Lv.Ran(Tw.Top(), Gr.U(l), us, bs, ws, cs)) -> Ran(G.Top(), t, us, bs, ws, cs, v, u):
  top.one(l, two, c, t, us, bs, ws, cs, v, u, h, b, b0, Lv.wrote(1, Tw.Place(1920), G.V(G.Ent()), Ma.Put(1, Tw.Place(2), Tw.Keeps(), Tw.Seven()), Gr.U(l), us, bs, ws, cs, r))

# Top.late
# --------

def Bare(+vs: Vs()) -> Vs():
  Me.With(U32, vs, G.Goes(), 0, 0)

def Again0(+vs: Vs()) -> Vs():
  Me.With(U32, Bare(vs), G.Again(), 0, 0)

def sets.pre(+vs: Vs(), +us: Vs(), s: La.Sets(La.Late.vars(), Again0(vs), us)) -> La.Sets(La.Late.vars(), vs, us):
  La.sets.trans(La.Late.vars(), vs, Again0(vs), us, La.sets.trans(La.Late.vars(), vs, Bare(vs), Again0(vs), La.sets.one(La.Late.vars(), vs, G.Goes(), 0, {==}), La.sets.one(La.Late.vars(), Bare(vs), G.Again(), 0, {==})), s)

# on the view from the variables with the mark cleared
def Late(+t: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +v: Bs(), +u: Bs()) -> Data:
  Hp.Ex(La.Two, p => Gc.And(Gc.And(St.There(La.Puts(p, t), bs), {ds == St.After(La.Puts(p, t), bs) : Bs()}), Gc.And(La.Sets(La.Late.vars(), vs, us), Gc.And(Gc.And(St.There(La.Puts(p, t), u), Lv.Ran(G.Top.late(), 0, Bare(vs), u, us, St.After(La.Puts(p, t), u))), Gc.And(St.There(La.Puts(p, t), v), Lv.Ran(G.Top.late(), 0, Bare(vs), v, us, St.After(La.Puts(p, t), v)))))))

def late.top(+l: Nat, +two: Nat, +c: Nat, +t: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +v: Bs(), +u: Bs(), +h: Has(l, two, c, t, vs, bs), +b: Before(l, two, c, t, v, u, bs, us), +b0: Before(l, two, c, t, v, v, bs, us), s: Tw.Step(G.Again(), G.K(0), Tw.Top(), Gr.U(l), Bare(vs), bs, us, ds)) -> Ran(G.Top(), t, Again0(vs), bs, us, ds, v, u):
  match s:
    case (+x, (+e, +r)):
      top(l, two, c, t, Again0(vs), bs, us, ds, v, u, has.set(l, two, c, t, Bare(vs), bs, G.Again(), 0, {==}, {==}, {==}, {==}, has.set(l, two, c, t, vs, bs, G.Goes(), 0, {==}, {==}, {==}, {==}, h)), b, b0,
        (%Equal.sym(U32, 0, x, K.some.inj(U32, 0, x, e)) : Lv.Ran(Tw.Top(), Gr.U(l), Me.With(U32, Bare(vs), G.Again(), 0, _), bs, us, ds); r))

def late.yes(+t: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +v: Bs(), +u: Bs(), +x: U32, +ex: {Lv.Eval(G.V(G.Again()), 0, Bare(vs), u) == Some{x} : Mu()}, +q: {U32.is_ne(x, 0) == True{} : Bool}, r: Ran(G.Top(), t, Again0(vs), bs, us, ds, v, u)) -> Late(t, vs, bs, us, ds, v, u):
  match r:
    case (+p, (a, (s, ((b, +r), (b0, +r0))))):
      +w = {St.After(La.Puts(p, t), u) : Bs()}
      +w0 = {St.After(La.Puts(p, t), v) : Bs()}
      (p, (a, (sets.pre(vs, us, s), ((b, when.yes(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Bare(vs), u, us, w, x, ex, q, set.run(G.Again(), G.K(0), G.Top(), Bare(vs), u, us, w, 0, {==}, r))), (b0, when.yes(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Bare(vs), v, us, w0, x, ex, q, set.run(G.Again(), G.K(0), G.Top(), Bare(vs), v, us, w0, 0, {==}, r0)))))))

def late.arm(q: Bool, +l: Nat, +two: Nat, +c: Nat, +t: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +v: Bs(), +u: Bs(), +x: U32, +h: Has(l, two, c, t, vs, bs), +b: Before(l, two, c, t, v, u, bs, us), +b0: Before(l, two, c, t, v, v, bs, us), +ex: {Lv.Eval(G.V(G.Again()), 0, Bare(vs), u) == Some{x} : Mu()}, +e: {U32.is_ne(x, 0) == q : Bool}, +r: {Lv.Arm(q, Ma.Let(G.Again(), G.K(0), Tw.Top()), Ma.End(), Gr.U(l), Bare(vs), bs) == Some{Me.St{us, ds}} : End()}) -> Late(t, vs, bs, us, ds, v, u):
  match q:
    case True{}:
      late.yes(t, vs, bs, us, ds, v, u, x, ex, e, late.top(l, two, c, t, vs, bs, us, ds, v, u, h, b, b0, Tw.set.split(G.Again(), G.K(0), Tw.Top(), Gr.U(l), Bare(vs), bs, us, ds, r)))
    case False{}:
      (La.Two.none{}, ((Unit{}, Equal.sym(Bs(), bs, ds, Lv.end.bs(Bare(vs), bs, us, ds, r))), ((%Lv.end.vs(Bare(vs), bs, us, ds, r) : La.Sets(La.Late.vars(), vs, _); La.sets.one(La.Late.vars(), vs, G.Goes(), 0, {==})), ((Unit{},
        (%Lv.end.vs(Bare(vs), bs, us, ds, r) : Lv.Ran(G.Top.late(), 0, Bare(vs), u, _, u); when.no(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Bare(vs), u, x, ex, e))), (Unit{},
        (%Lv.end.vs(Bare(vs), bs, us, ds, r) : Lv.Ran(G.Top.late(), 0, Bare(vs), v, _, v); when.no(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Bare(vs), v, x, ex, e)))))))

def late.if(+l: Nat, +two: Nat, +c: Nat, +t: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +v: Bs(), +u: Bs(), +h: Has(l, two, c, t, vs, bs), +b: Before(l, two, c, t, v, u, bs, us), +b0: Before(l, two, c, t, v, v, bs, us), r: Lv.Chose(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), Tw.Top()), Ma.End(), Ma.End(), Gr.U(l), Bare(vs), bs, us, ds)) -> Late(t, vs, bs, us, ds, v, u):
  match r:
    case (+x, (+ys, (+es, (+ex, (+a, +r))))):
      +k1 = Lv.end.vs(ys, es, us, ds, r)
      +k2 = Lv.end.bs(ys, es, us, ds, r)
      late.arm(U32.is_ne(x, 0), l, two, c, t, vs, bs, us, ds, v, u, x, h, b, b0, ex, {==}, (%k1 : {Lv.Arm(U32.is_ne(x, 0), Ma.Let(G.Again(), G.K(0), Tw.Top()), Ma.End(), Gr.U(l), Bare(vs), bs) == Some{Me.St{_, ds}} : End()}; (%k2 : {Lv.Arm(U32.is_ne(x, 0), Ma.Let(G.Again(), G.K(0), Tw.Top()), Ma.End(), Gr.U(l), Bare(vs), bs) == Some{Me.St{ys, _}} : End()}; a)))

# LEMMA. With the mark cleared, as La.late
def late(+l: Nat, +two: Nat, +c: Nat, +t: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +v: Bs(), +u: Bs(), +h: Has(l, two, c, t, vs, bs), +b: Before(l, two, c, t, v, u, bs, us), +b0: Before(l, two, c, t, v, v, bs, us), r: Lv.Ran(Pe.Late(), Gr.U(l), Bare(vs), bs, us, ds)) -> Late(t, vs, bs, us, ds, v, u):
  late.if(l, two, c, t, vs, bs, us, ds, v, u, h, b, b0, Lv.chose(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), Tw.Top()), Ma.End(), Ma.End(), Gr.U(l), Bare(vs), bs, us, ds, r))
