# selection: a function of arrays, the short way and the long one
# ==============================================================
#
# For an array that is flat the function makes its result in one step. Else it runs the code of
# its block. Both do what Flow does.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/limits.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_tree.bend as At
import ../../Runtime/proofs/arr_num.bend as An2
import ../../Runtime/proofs/arr_made.bend as Am
import ../../Runtime/proofs/arr_els.bend as Ae
import ../../Runtime/proofs/arr_set.bend as As2
import ../../Runtime/proofs/arr_copy.bend as Ac
import ../../Runtime/proofs/arr_node.bend as An
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_pt.bend as Sp
import ./sim_val.bend as Sv
import ./sim_end.bend as Sn
import ./sim_run.bend as Sr
import ./sim_test.bend as St
import ./sim_call.bend as Sc
import ./sim_array.bend as Ar
import ./sim_flat.bend as Sf
import ./sim_node.bend as Nd
import ./sim_make.bend as Mk
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_end.bend as We
import ./walk_tree.bend as Wt
import ./walk_runs.bend as Rn
import ./walk_test.bend as Wx
import ./walk_wrong.bend as Wr
import ./walk_go.bend as Go

# Steps of Flow before the end
# ----------------------------

def run.back(+j: Nat, +i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +u: Fl.Step, +v: Fl.Step, +e: {Fl.State.run(j, bs, t) == u : Fl.Step}, f: {Fl.State.run(i, bs, u) == v : Fl.Step}) -> {Fl.State.run(Nat.add(j, i), bs, t) == v : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(j, i), bs, t), Fl.State.run(i, bs, Fl.State.run(j, bs, t)), v, Wf.run.add(j, i, bs, t), (%Equal.sym(Fl.Step, Fl.State.run(j, bs, t), u, e) : {Fl.State.run(i, bs, _) == v : Fl.Step}; f))

def ends.back(+j: Nat, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +t: Fl.Step, +u: Fl.Step, -r: Nt.Res, +e: {Fl.State.run(j, Ss.Fix.bs(x), t) == u : Fl.Step}, h: Ss.Ends(x, b, k, n, u, r)) -> Ss.Ends(x, b, k, n, t, r):
  match h:
    case Inl{(+i, f)}:
      Inl{(Nat.add(j, i), run.back(j, i, Ss.Fix.bs(x), t, u, Fl.Step.wrong{}, e, f))}
    case Inr{Inl{((+i, f), g)}}:
      Inr{Inl{((Nat.add(j, i), run.back(j, i, Ss.Fix.bs(x), t, u, Fl.Step.stuck{}, e, f)), g)}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{(s, Inl{g})}}}}:
      Inr{Inr{Inr{Inl{(s, Inl{g})}}}}
    case Inr{Inr{Inr{Inl{(s, Inr{(+i, (+v, (f, g)))})}}}}:
      Inr{Inr{Inr{Inl{(s, Inr{(Nat.add(j, i), (v, (run.back(j, i, Ss.Fix.bs(x), t, u, Fl.Step.next{v}, e, f), g)))})}}}}
    case Inr{Inr{Inr{Inr{(+i, (+s, (c, (p, (f, g)))))}}}}:
      Inr{Inr{Inr{Inr{(Nat.add(j, i), (s, (c, (p, (run.back(j, i, Ss.Fix.bs(x), t, u, Fl.Step.next{s}, e, f), g)))))}}}}

# The array
# ---------

# a is the array of the elements t, and its flat array is part of es
def Opened(+a: Fl.Val, +ds: List<&2, A.Blk>, +p: Nat, +s: Nat, +k: Nat, +es: List<&2, A.El>, +t: W.Tr) -> Data:
  K.P2(A.Dir.sees(ds, p, es), K.P2(Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), K.P2(Gc.Le(k, Nt.Flat.depth()), K.P2(A.Els.fine(es),
    K.P2({a == W.Tr.val(t) : Fl.Val}, K.P2(Ss.T(W.Tr.is(k, t)), {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(k, s, es) : Gc.Tree}))))))

def open.eq(+a: Fl.Val, +t: W.Tr, +k: Nat, +s: Nat, +es: List<&2, A.El>, +ea: {a == W.Tr.val(t) : Fl.Val}, ist: Ss.T(W.Tr.is(k, t)), tree: {Re.Tree.of(a) == A.Els.tree(k, s, es) : Gc.Tree}) -> K.P2({a == W.Tr.val(t) : Fl.Val}, K.P2(Ss.T(W.Tr.is(k, t)), {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(k, s, es) : Gc.Tree})):
  (ea, (ist, (%ea : {Re.Tree.of(_) == A.Els.tree(k, s, es) : Gc.Tree}; tree)))

def open.tr(+a: Fl.Val, +ds: List<&2, A.Blk>, +p: Nat, +s: Nat, +k: Nat, +es: List<&2, A.El>, +sees: A.Dir.sees(ds, p, es), +len: Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), +deep: Gc.Le(k, Nt.Flat.depth()), +el: A.Els.fine(es), +tree: {Re.Tree.of(a) == A.Els.tree(k, s, es) : Gc.Tree}, i: Wt.Is(k, a)) -> Hp.Ex(W.Tr, t => Opened(a, ds, p, s, k, es, t)):
  match i:
    case Tuple{+t, Tuple{ea, ist}}:
      (t, (sees, (len, (deep, (el, open.eq(a, t, k, s, es, ea, ist, tree))))))

def open.of(+a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +good: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +ds: List<&2, A.Blk>, +p: Nat, +s: Nat, +k: Nat, +es: List<&2, A.El>, +sees: A.Dir.sees(ds, p, es), +len: Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), +deep: Gc.Le(k, Nt.Flat.depth()), +el: A.Els.fine(es), +tree: {Re.Tree.of(a) == A.Els.tree(k, s, es) : Gc.Tree}) -> Hp.Ex(W.Tr, t => Opened(a, ds, p, s, k, es, t)):
  open.tr(a, ds, p, s, k, es, sees, len, deep, el, tree, Wt.is.array(k, s, es, a, term, good, tree))

def open(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +good: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +p: Nat, +s: Nat, +k: Nat, arr: A.Arr(ds, p, s, k, Re.Tree.of(a))) -> Hp.Ex(List<&2, A.El>, es => Hp.Ex(W.Tr, t => Opened(a, ds, p, s, k, es, t))):
  match arr:
    case Tuple{+es, Tuple{+sees, Tuple{+len, Tuple{_, tree}}}}:
      +flat = Rn.flat.now(x, h, ds, f)
      +fl = Nt.State.flat(Ss.Here.state(h))
      (es, open.of(a, term, good, ds, p, s, k, es, sees, len, An.deep.sees(fl, ds, Ss.Fix.max(x), p, es, k, s, flat, len, sees), Am.dir.fine(ds, Nt.Flat.ws(fl), p, es, As2.flat.in(fl, ds, Ss.Fix.max(x), flat), sees), tree))

# The element of an array
# -----------------------

def Elem(+h: Ss.Here, +b: Fl.Val, +w: Nt.Wd) -> Data:
  K.P2(Ss.T(Fl.Val.is_term(b)), K.P2(Ss.T(Re.Val.is_good(b, Re.Place.value{})), Ss.Here.holds(h, Re.Tree.of(b), w)))

def scalar.plain(+w: Nt.Wd, h: {A.Wd.is_scalar(w) == True{} : Bool}) -> Ss.T(Gc.Wd.is_plain(w)):
  K.and.l(Gc.Wd.is_plain(w), Bool.not(A.Wd.is_arr(w)), K.and.r(Nt.Wd.is_data(w), Gc.Wd.is_plain(w) && Bool.not(A.Wd.is_arr(w)), h))

def elem.of(+h: Ss.Here, +b: Fl.Val, +w: Nt.Wd, +sc: {A.Wd.is_scalar(w) == True{} : Bool}, a: Wt.At(b, w)) -> Elem(h, b, w):
  match a:
    case Tuple{term, Tuple{good, e}}:
      (term, (good, (%Equal.sym(Gc.Tree, Re.Tree.of(b), Gc.Tree.leaf{w}, e) : Ss.Here.holds(h, _, w); Sp.leaf.here(h, w, scalar.plain(w, sc)))))

def in.len(+j: Nat, +n: Nat, +s: Nat, +l: Nat, lt: Wf.Lt(j, n), len: Gc.Le(Nat.add(n, s), l)) -> Gc.Le(1n+Nat.add(j, s), l):
  L.lin([j, n, s, l], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (len, Unit{})), {==})

# Get
# ---

# the words of a function: the values, then the frame
def L6(+w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd) -> List<&2, Nt.Wd>:
  [w0, w1, w2, w3, w4, wk]

def to.fits(+j: Nat, fj: W.Fits(j)) -> {U32.to_nat(U.U(j)) == j : Nat}:
  %Equal.sym(U32, U.U(j), U32{N.from(32n, j)}, N.u32.from(j)) : {U32.to_nat(_) == j : Nat}
  N.fits.eq(32n, j, fj)

def num.run(u: U32, +j: Nat, fj: W.Fits(j), e: {U32.to_nat(u) == j : Nat}) -> {Nt.Exp.op.run(Nt.Op.num{}, Some{Wx.Wu(u)}, Wx.None1()) == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}:
  match u:
    case U32{+w}:
      %Equal.sym(Nat, U32.to_nat(U32{w}), j, e) : {Nt.Wd.fit(Nt.Wd.num{_}) == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Bool, Nt.Nat.fits(j), True{}, (%Equal.sym(Bool, Nt.Nat.fits(j), N.fits(32n, j), Li.fits.eq(j)) : {_ == True{} : Bool}; fj)) : {Nt.Op.fit(_, Nt.Wd.num{j}) == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}
      {==}

def num.exp(h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +j: Nat, +fj: W.Fits(j), g: {Nt.Wds.get(ls, l) == Some{Wx.Wu(U.U(j))} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.num(Nt.Exp.loc{l}), ls) == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, l), Some{Wx.Wu(U.U(j))}, g) : {Nt.Exp.op.run(Nt.Op.num{}, _, Wx.None1()) == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}
      num.run(U.U(j), j, fj, to.fits(j, fj))

# The end of both ways
# --------------------

# the pair of a and b goes to the frame below, where Flow gets to a return of this pair
def pair.end(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nat, +t: Fl.Step, +a: Fl.Val, +b: Fl.Val, +ea: Nt.Exp, +eb: Nt.Exp, +n: Nat, +l: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +wa: Nt.Wd, +wb: Nt.Wd, +wk: Nt.Wd,
  +ea2: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{wa} : Maybe<&2, Nt.Wd>}, +eb2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{wb} : Maybe<&2, Nt.Wd>}, new: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), n) == Some{w} : Maybe<&2, Nt.Wd>}, low: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), l) == Some{wk} : Maybe<&2, Nt.Wd>},
  +one: Elem(h, a, wa), +two: Elem(h, b, wb), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), reach: Wf.Reach(Ss.Fix.bs(x), t, W.Both(a, b), fs)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, q, t, Nt.Ins.run(q, Sl.Ins.both(ea, eb, n, Nt.Exp.loc{l}), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match one two reach:
    case Tuple{ta, Tuple{ga, ha}} Tuple{tb, Tuple{gb, hb}} Tuple{+m, Tuple{+e, Tuple{+c, Tuple{r, at}}}}:
      +res = Nt.Ins.run(q, Sl.Ins.both(ea, eb, n, Nt.Exp.loc{l}), ls, Ss.Here.state(h), Ss.Fix.fs(x))
      ends.back(m, x, Sn.Code.steps(x), 1n, q, t, Fl.Step.next{Fl.State{Fl.Code.ret{c}, e, fs}}, res, r,
        We.pair(x, fine, q, Fl.State{Fl.Code.ret{c}, e, fs}, a, b, ea, eb, n, l, ls, h, live, room, wa, wb, wk, ea2, eb2, new, low, ha, hb, ta, ga, tb, gb, fs, gf, hk, We.returns(x, e, c, W.Both(a, b), fs, at, {==})))

def more.end(+x: Ss.Fix, +t: Fl.Step, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Nd.Enough(x), p, Ss.Helper.run(x, p, u, ws, h))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (r, l) = g
  Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.call(p, u, es, d, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, Nt.Res.more{}, a, r), l)

# The element, by a call
# ----------------------

def Get.es() -> List<&2, Nt.Exp>:
  [Nt.Exp.loc{1n}, Sl.Exp.num(Nt.Exp.loc{3n})]

def get.exps(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +w1: Nt.Wd, +j: Nat, +fj: W.Fits(j), g1: {Nt.Wds.get(ls, 1n) == Some{w1} : Maybe<&2, Nt.Wd>}, g3: {Nt.Wds.get(ls, 3n) == Some{Wx.Wu(U.U(j))} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(Ss.Here.state(h), Get.es(), ls) == Some{[w1, Nt.Wd.num{j}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  Sc.exps.con(h, Nt.Exp.loc{1n}, [Sl.Exp.num(Nt.Exp.loc{3n})], ls, w1, [Nt.Wd.num{j}], Ar.loc.exp(h, 1n, ls, w1, g1), Sc.exps.one(h, Sl.Exp.num(Nt.Exp.loc{3n}), ls, Nt.Wd.num{j}, num.exp(h, 3n, ls, j, fj, g3)))

def get.back(+x: Ss.Fix, +h: Ss.Here, +t: Fl.Step, +q: Nat, +es: List<&2, A.El>, +j: Nat, +ws: List<&2, Nt.Wd>, +ls: List<&2, Nt.Wd>, +d: Nt.Ins, +ex: {Nt.State.exps(Ss.Here.state(h), Get.es(), ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Rn.Gets(x, h, es, j, q, Ss.Helper.run(x, q, Sl.Rt.array.get(), ws, h)),
  e: Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+q, t, Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, A.El.wd(A.Els.get(es, j))), Ss.Here.state(h), Ss.Fix.fs(x)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+q, t, Nt.Ins.run(1n+q, Nt.Ins.call{Sl.Rt.array.get(), Get.es(), d}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match g:
    case Inl{more}:
      more.end(x, t, q, Sl.Rt.array.get(), Get.es(), d, ls, h, ws, ex, more)
    case Inr{r}:
      Sc.call.ret(x, Sn.Code.steps(x), 1n, q, t, Sl.Rt.array.get(), Get.es(), d, ls, h, Ss.Fix.fs(x), ws, A.El.wd(A.Els.get(es, j)), h, ex, r, e)

# the call gives the element j, then the code d goes on with it
def get.call(n0: Nat, +x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +t: Fl.Step, +a: Fl.Val, +ga: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +p: Nat, +s: Nat, +k: Nat, +es: List<&2, A.El>, +tr: W.Tr, o: Opened(a, ds, p, s, k, es, tr), +j: Nat, +fj: W.Fits(j), +lt: Wf.Lt(j, W.Size(k)), +ls: List<&2, Nt.Wd>, +d: Nt.Ins,
  +g1: {Nt.Wds.get(ls, 1n) == Some{Nt.Wd.arr{p, s, k}} : Maybe<&2, Nt.Wd>}, +g3: {Nt.Wds.get(ls, 3n) == Some{Wx.Wu(U.U(j))} : Maybe<&2, Nt.Wd>},
  go: @+w: Nt.Wd -> Elem(h, W.Tr.at(k, tr, j), w) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, t, Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n0, t, Nt.Ins.run(n0, Nt.Ins.call{Sl.Rt.array.get(), Get.es(), d}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n0 o:
    case 0n _:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, t, Nt.Ins.run(0n, Nt.Ins.call{Sl.Rt.array.get(), Get.es(), d}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==})
    case 1n+(+q) Tuple{+sees, Tuple{+len, Tuple{_, Tuple{+el, Tuple{+ea, Tuple{+ist, tree}}}}}}:
      +ex = get.exps(h, ls, Nt.Wd.arr{p, s, k}, j, fj, g1, g3)
      +ln = in.len(j, W.Size(k), s, A.Els.len(es), lt, len)
      +w = A.El.wd(A.Els.get(es, Nat.add(j, s)))
      get.back(x, h, t, q, es, Nat.add(j, s), [Nt.Wd.arr{p, s, k}, Nt.Wd.num{j}], ls, d, ex, Rn.get(x, h, ds, f, p, s, k, j, es, sees, ln, q),
        go(w, elem.of(h, W.Tr.at(k, tr, j), w, Am.wd.fine(es, Nat.add(j, s), el, Ae.get.some(es, Nat.add(j, s), ln)), Wt.at.tree(k, tr, j, s, es, ist, (%ea : Ss.T(Re.Val.is_good(_, Re.Place.value{})); ga), lt, tree))))

# The words of the start
# ----------------------

# the word w holds the value v
def Has(+h: Ss.Here, +v: Fl.Val, +w: Nt.Wd) -> Data:
  K.P2(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Ss.Here.holds(h, Re.Tree.of(v), w))

def has.good(-h: Ss.Here, -v: Fl.Val, -w: Nt.Wd, a: Has(h, v, w)) -> Ss.T(Re.Val.is_good(v, Re.Place.value{})):
  (g, _) = a
  g

def has.holds(-h: Ss.Here, -v: Fl.Val, -w: Nt.Wd, a: Has(h, v, w)) -> Ss.Here.holds(h, Re.Tree.of(v), w):
  (_, b) = a
  b

def has.word(+h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, a: Has(h, v, w)) -> Hp.Ex(Sv.Ad, b => {w == Sv.Val.word(v, b) : Nt.Wd}):
  Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), has.holds(h, v, w, a))

def vs.at(+v: Fl.Val, +w: Nt.Wd, i: Hp.Ex(Sv.Ad, b => {w == Sv.Val.word(v, b) : Nt.Wd})) -> Wx.Vs(w):
  match i:
    case Tuple{+b, e}:
      %Equal.sym(Nt.Wd, w, Sv.Val.word(v, b), e) : Wx.Vs(_)
      Wx.word.vs(v, b)

def vs.of(+h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +a: Has(h, v, w)) -> Wx.Vs(w):
  vs.at(v, w, has.word(h, v, w, a))

def known.at(+v: Fl.Val, +w: Nt.Wd, +u: U32, +e: {w == Wx.Wu(u) : Nt.Wd}, i: Hp.Ex(Sv.Ad, b => {w == Sv.Val.word(v, b) : Nt.Wd})) -> Wx.Known(v, u):
  match i:
    case Tuple{+b, eb}:
      Wx.known(v, b, u, Equal.trans(Nt.Wd, Sv.Val.word(v, b), w, Wx.Wu(u), Equal.sym(Nt.Wd, w, Sv.Val.word(v, b), eb), e))

def known.of(+h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +a: Has(h, v, w), +u: U32, +e: {w == Wx.Wu(u) : Nt.Wd}) -> Wx.Known(v, u):
  known.at(v, w, u, e, has.word(h, v, w, a))

def flag.at(+v: Fl.Val, +w: Nt.Wd, +b: Bool, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +e: {Wx.T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, w) == Some{True{}} : Maybe<&2, Bool>}, i: Hp.Ex(Sv.Ad, a => {w == Sv.Val.word(v, a) : Nt.Wd})) -> Wx.Flag(v, b):
  match i:
    case Tuple{+a, ea}:
      Wx.flag(v, a, b, good, (%ea : {Wx.T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, _) == Some{True{}} : Maybe<&2, Bool>}; e))

def flag.of(+h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +a: Has(h, v, w), +b: Bool, +e: {Wx.T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, w) == Some{True{}} : Maybe<&2, Bool>}) -> Wx.Flag(v, b):
  flag.at(v, w, b, has.good(h, v, w, a), e, has.word(h, v, w, a))

# The start of get
# ----------------

def Get.at(+fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{Sl.Code.get(fh, fl, fr), Wf.E1(ty, Wf.E1(a, Wf.E1(n, Wf.E1(i, Wf.E1(z, Fl.Val.nil{}))))), fs}}

# a tree that no array stands for
def No() -> Gc.Tree:
  Gc.Tree.leaf{Nt.Wd.rfl{}}

# what an array of the tree z must be
def Stands(+j: Nat, +tr: W.Tr, +z: Gc.Tree) -> Data:
  Gc.Alt(Wt.Has(j, tr, z), {z == No() : Gc.Tree})

def Wd.is_flat(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.arr{_, _, _}:
      True{}
    case _:
      False{}

def no.arr.of(+m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +p: Nat, +i: Nat, a: Gc.Holds(No(), m, new, old, Nt.Wd.arr{p, 0n, i})) -> Empty:
  (e, _) = a
  K.ff(Empty, Equal.cong(Nt.Wd, Bool, Wd.is_flat, Nt.Wd.rfl{}, Nt.Wd.arr{p, 0n, i}, e))

def no.arr(h: Ss.Here, +p: Nat, +i: Nat, a: Ss.Here.holds(h, No(), Nt.Wd.arr{p, 0n, i})) -> Empty:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      no.arr.of(m, new, old, p, i, Ah.leaf(Nt.Wd.rfl{}, m, new, old, Nt.Wd.arr{p, 0n, i}, a))

def stands.has(+h: Ss.Here, +j: Nat, +tr: W.Tr, +z: Gc.Tree, +p: Nat, +i: Nat, s: Stands(j, tr, z), a: Ss.Here.holds(h, z, Nt.Wd.arr{p, 0n, i})) -> Wt.Has(j, tr, z):
  match s:
    case Inl{b}:
      b
    case Inr{e}:
      Empty.absurd(Wt.Has(j, tr, z), no.arr(h, p, i, (%e : Ss.Here.holds(h, _, Nt.Wd.arr{p, 0n, i}); a)))

def kept.data(+v: Fl.Val, +w: Nt.Wd, k: Wx.Kept(v, w)) -> Ss.T(Fl.Val.is_data(v)):
  (d, _) = k
  d

def some.eq(-u: Nt.Wd, -v: Nt.Wd, e: {u == v : Nt.Wd}) -> {Some{u} == Some{v} : Maybe<&2, Nt.Wd>}:
  Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, y => Some{y}, u, v, e)

def get.end(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +n0: Nat, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +ta: Ss.T(Fl.Val.is_term(a)), +p: Nat, +s: Nat, +k: Nat, +ew: {w1 == Nt.Wd.arr{p, s, k} : Nt.Wd}, +es: List<&2, A.El>, +tr: W.Tr, +o: Opened(a, ds, p, s, k, es, tr), +j: Nat, +fj: W.Fits(j), +lt: Wf.Lt(j, W.Size(k)), +ei: {w3 == Wx.Wu(U.U(j)) : Nt.Wd},
  g: Go.Goes(Ss.Fix.bs(x), Get.at(fh, fl, fr, ty, a, n, i, z, fs), W.Both(a, W.Tr.at(k, tr, j)), fs)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, Nt.Ins.call{Sl.Rt.array.get(), Get.es(), Sl.Ins.both(Nt.Exp.loc{1n}, Nt.Exp.loc{6n}, 7n, Nt.Exp.loc{5n})}, L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))):
  match g:
    case Inl{w}:
      Inl{w}
    case Inr{r}:
      get.call(n0, x, h, ds, f, Get.at(fh, fl, fr, ty, a, n, i, z, fs), a, has.good(h, a, w1, v1), p, s, k, es, tr, o, j, fj, lt, L6(w0, w1, w2, w3, w4, wk), Sl.Ins.both(Nt.Exp.loc{1n}, Nt.Exp.loc{6n}, 7n, Nt.Exp.loc{5n}), some.eq(w1, Nt.Wd.arr{p, s, k}, ew), some.eq(w3, Wx.Wu(U.U(j)), ei),
        +w => el => pair.end(x, fine, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), a, W.Tr.at(k, tr, j), Nt.Exp.loc{1n}, Nt.Exp.loc{6n}, 7n, 5n, [w0, w1, w2, w3, w4, wk, w], h, live, room, w1, w, wk, Ar.loc.exp(h, 1n, [w0, w1, w2, w3, w4, wk, w], w1, {==}), Ar.loc.exp(h, 6n, [w0, w1, w2, w3, w4, wk, w], w, {==}), +y => {==}, +y => {==}, (ta, (has.good(h, a, w1, v1), has.holds(h, a, w1, v1))), el, fs, gf, hk, r))

# The test of the short way
# -------------------------

# the test says no, or it gives the word w
def off(+x: Ss.Fix, +n: Nat, -t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, no: {Nt.State.exp(Ss.Here.state(h), e, ls) == Wx.Nil1() : Maybe<&2, Nt.Wd>}, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x)))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.arr{}, e, i, c), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.arr{}, e, i, c), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.arr{}, e, i, c, ls, h, Ss.Fix.fs(x), Nt.Wd.nil{}, no, {==}), slow)

def on(+x: Ss.Fix, +n: Nat, -t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +p: Nat, +s: Nat, +k: Nat, yes: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.arr{p, s, k}} : Maybe<&2, Nt.Wd>}, fast: Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, i, ls, Ss.Here.state(h), Ss.Fix.fs(x)))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.arr{}, e, i, c), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.arr{}, e, i, c), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, i, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.arr{}, e, i, c, ls, h, Ss.Fix.fs(x), Nt.Wd.arr{p, s, k}, yes, {==}), fast)

# what the words say of the numbers: the element i, and what the flag must be
def Asks(+k: Nat, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w3: Nt.Wd) -> Data:
  Hp.Ex(Nat, j => K.P2(W.Fits(j), K.P2(Wf.Lt(j, W.Size(k)), K.P2({w3 == Wx.Wu(U.U(j)) : Nt.Wd}, K.P2(Wx.Known(n, U.U(W.Size(k))), K.P2(Wx.Known(i, U.U(j)), Wx.Flag(z, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(k)))))))))))

def asks.at(+h: Ss.Here, +k: Nat, +fk: W.Fits(W.Size(k)), +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +u: U32, +e2: {w2 == Wx.Wu(U.U(W.Size(k))) : Nt.Wd}, +e3: {w3 == Wx.Wu(u) : Nt.Wd}, +lt: {U32.is_lt(u, U.U(W.Size(k))) == True{} : Bool},
  +e4: {Wx.T1(Nt.Test.exact{Nt.Name.bool(U32.is_lt(u, U32.shr(U.U(W.Size(k))))), 0n}, w4) == Some{True{}} : Maybe<&2, Bool>}, p: Go.Place(u)) -> Asks(k, n, i, z, w3):
  match p:
    case Tuple{+j, Tuple{+fj, Tuple{+ej, _}}}:
      (j, (fj, (Go.lt.of(j, W.Size(k), fj, fk, (%ej : {U32.is_lt(_, U.U(W.Size(k))) == True{} : Bool}; lt)), ((%ej : {w3 == Wx.Wu(_) : Nt.Wd}; e3), (known.of(h, n, w2, v2, U.U(W.Size(k)), e2), (known.of(h, i, w3, v3, U.U(j), (%ej : {w3 == Wx.Wu(_) : Nt.Wd}; e3)),
        flag.of(h, z, w4, v4, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(k)))), (%ej : {Wx.T1(Nt.Test.exact{Nt.Name.bool(U32.is_lt(_, U32.shr(U.U(W.Size(k))))), 0n}, w4) == Some{True{}} : Maybe<&2, Bool>}; e4))))))))

def asks(+h: Ss.Here, +k: Nat, +fk: W.Fits(W.Size(k)), +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), f: Wx.Fits(U.U(W.Size(k)), w2, w3, w4)) -> Asks(k, n, i, z, w3):
  match f:
    case Tuple{+u, Tuple{+e2, Tuple{+e3, Tuple{+lt, e4}}}}:
      asks.at(h, k, fk, n, i, z, w2, w3, w4, v2, v3, v4, u, e2, e3, lt, e4, Go.place(u))

# Get, both ways
# --------------

def get.goes(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +ds: List<&2, A.Blk>, +p: Nat, +s: Nat, +k: Nat, +fk: W.Fits(W.Size(k)), +es: List<&2, A.El>, +tr: W.Tr, o: Opened(a, ds, p, s, k, es, tr), +j: Nat, +lt: Wf.Lt(j, W.Size(k)), +qn: Wx.Known(n, U.U(W.Size(k))), +qi: Wx.Known(i, U.U(j)), +qz: Wx.Flag(z, U32.is_lt(U.U(j), U32.shr(U.U(W.Size(k)))))) -> Go.Goes(Ss.Fix.bs(x), Get.at(fh, fl, fr, ty, a, n, i, z, fs), W.Both(a, W.Tr.at(k, tr, j)), fs):
  match o:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ea, Tuple{+ist, _}}}}}}:
      %Equal.sym(Fl.Val, a, W.Tr.val(tr), ea) : Go.Goes(Ss.Fix.bs(x), Get.at(fh, fl, fr, ty, _, n, i, z, fs), W.Both(_, W.Tr.at(k, tr, j)), fs)
      Go.get(k, tr, Ss.Fix.bs(x), fh, fl, fr, j, ty, fs, ist, lt, fk, find, f1, f2, n, i, z, qn, qi, qz)

def get.hit(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +n0: Nat, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +ta: Ss.T(Fl.Val.is_term(a)), +p: Nat, +s: Nat, +k: Nat, +ew: {w1 == Nt.Wd.arr{p, s, k} : Nt.Wd}, +fk: W.Fits(W.Size(k)), +es: List<&2, A.El>, +tr: W.Tr, +o: Opened(a, ds, p, s, k, es, tr), q: Asks(k, n, i, z, w3)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, Nt.Ins.call{Sl.Rt.array.get(), Get.es(), Sl.Ins.both(Nt.Exp.loc{1n}, Nt.Exp.loc{6n}, 7n, Nt.Exp.loc{5n})}, L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))):
  match q:
    case Tuple{+j, Tuple{+fj, Tuple{+lt, Tuple{+ei, Tuple{+qn, Tuple{+qi, qz}}}}}}:
      get.end(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, n0, ds, f, ta, p, s, k, ew, es, tr, o, j, fj, lt, ei, get.goes(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, ds, p, s, k, fk, es, tr, o, j, lt, qn, qi, qz))

def Get.inside() -> Nt.Exp:
  Sl.Exp.inside(Nt.Exp.loc{1n}, Nt.Exp.loc{2n}, Nt.Exp.loc{3n}, Nt.Exp.loc{4n}, Nt.Exp.loc{1n})

def get.says(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, c, L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +ta: Ss.T(Fl.Val.is_term(a)), +p: Nat, +s: Nat, +k: Nat, +ew: {w1 == Nt.Wd.arr{p, s, k} : Nt.Wd}, +fk: W.Fits(W.Size(k)), +es: List<&2, A.El>, +tr: W.Tr, +o: Opened(a, ds, p, s, k, es, tr),
  +e: {Nt.State.exp(Ss.Here.state(h), Get.inside(), L6(w0, w1, w2, w3, w4, wk)) == Wx.Inside(U.U(W.Size(k)), w2, w3, w4, Some{w1}) : Maybe<&2, Nt.Wd>}, q: Wx.Says(Wx.Inside(U.U(W.Size(k)), w2, w3, w4, Some{w1}), Some{w1}, Wx.Fits(U.U(W.Size(k)), w2, w3, w4))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.get{}, c, d), L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))):
  match q:
    case Inl{no}:
      off(x, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Get.inside(), Nt.Ins.call{Sl.Rt.array.get(), Get.es(), Sl.Ins.both(Nt.Exp.loc{1n}, Nt.Exp.loc{6n}, 7n, Nt.Exp.loc{5n})}, c, L6(w0, w1, w2, w3, w4, wk), h, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Get.inside(), L6(w0, w1, w2, w3, w4, wk)), Wx.Inside(U.U(W.Size(k)), w2, w3, w4, Some{w1}), Wx.Nil1(), e, no), slow)
    case Inr{Tuple{fits, yes}}:
      on(x, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Get.inside(), Nt.Ins.call{Sl.Rt.array.get(), Get.es(), Sl.Ins.both(Nt.Exp.loc{1n}, Nt.Exp.loc{6n}, 7n, Nt.Exp.loc{5n})}, c, L6(w0, w1, w2, w3, w4, wk), h, p, s, k, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Get.inside(), L6(w0, w1, w2, w3, w4, wk)), Wx.Inside(U.U(W.Size(k)), w2, w3, w4, Some{w1}), Some{Nt.Wd.arr{p, s, k}}, e, Equal.trans(Maybe<&2, Nt.Wd>, Wx.Inside(U.U(W.Size(k)), w2, w3, w4, Some{w1}), Some{w1}, Some{Nt.Wd.arr{p, s, k}}, yes, some.eq(w1, Nt.Wd.arr{p, s, k}, ew))),
        get.hit(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, n0, ds, f, ta, p, s, k, ew, fk, es, tr, o, asks(h, k, fk, n, i, z, w2, w3, w4, v2, v3, v4, fits)))

def size.fit(+k: Nat, +le: Gc.Le(k, Nt.Flat.depth())) -> W.Fits(W.Size(k)):
  %Li.fits.eq(W.Size(k)) : {_ == True{} : Bool}
  An2.size.fits(k, le)

def opened.deep(-a: Fl.Val, -ds: List<&2, A.Blk>, -p: Nat, -s: Nat, -k: Nat, -es: List<&2, A.El>, -tr: W.Tr, o: Opened(a, ds, p, s, k, es, tr)) -> Gc.Le(k, Nt.Flat.depth()):
  match o:
    case Tuple{_, Tuple{_, Tuple{deep, _}}}:
      deep

def get.tr(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, c, L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +ta: Ss.T(Fl.Val.is_term(a)), +p: Nat, +s: Nat, +k: Nat, +ew: {w1 == Nt.Wd.arr{p, s, k} : Nt.Wd}, +es: List<&2, A.El>, +tr: W.Tr, +o: Opened(a, ds, p, s, k, es, tr)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.get{}, c, d), L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))):
  get.says(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, c, d, n0, slow, ds, f, ta, p, s, k, ew, size.fit(k, opened.deep(a, ds, p, s, k, es, tr, o)), es, tr, o,
        Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Get.inside(), L6(w0, w1, w2, w3, w4, wk)), Wx.Inside(U.U(W.Size(k)), w2, w3, w4, Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{1n}, L6(w0, w1, w2, w3, w4, wk))), Wx.Inside(U.U(W.Size(k)), w2, w3, w4, Some{w1}), Wx.inside.exp(h, Nt.Exp.loc{1n}, Nt.Exp.loc{2n}, Nt.Exp.loc{3n}, Nt.Exp.loc{4n}, Nt.Exp.loc{1n}, L6(w0, w1, w2, w3, w4, wk), p, s, k, w2, w3, w4, Ar.loc.exp(h, 1n, L6(w0, w1, w2, w3, w4, wk), Nt.Wd.arr{p, s, k}, some.eq(w1, Nt.Wd.arr{p, s, k}, ew)), Ar.loc.exp(h, 2n, L6(w0, w1, w2, w3, w4, wk), w2, {==}), Ar.loc.exp(h, 3n, L6(w0, w1, w2, w3, w4, wk), w3, {==}), Ar.loc.exp(h, 4n, L6(w0, w1, w2, w3, w4, wk), w4, {==})),
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, r => Wx.Inside(U.U(W.Size(k)), w2, w3, w4, r), Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{1n}, L6(w0, w1, w2, w3, w4, wk)), Some{w1}, Ar.loc.exp(h, 1n, L6(w0, w1, w2, w3, w4, wk), w1, {==}))), Wx.inside(U.U(W.Size(k)), w2, w3, w4, Some{w1}, vs.of(h, n, w2, v2), vs.of(h, i, w3, v3), vs.of(h, z, w4, v4)))

def get.es(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, c, L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +ta: Ss.T(Fl.Val.is_term(a)), +p: Nat, +s: Nat, +k: Nat, +ew: {w1 == Nt.Wd.arr{p, s, k} : Nt.Wd}, +es: List<&2, A.El>, o: Hp.Ex(W.Tr, t => Opened(a, ds, p, s, k, es, t))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.get{}, c, d), L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))):
  match o:
    case Tuple{+tr, t}:
      get.tr(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, c, d, n0, slow, ds, f, ta, p, s, k, ew, es, tr, t)

def get.arr(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, c, L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +ta: Ss.T(Fl.Val.is_term(a)), +p: Nat, +s: Nat, +k: Nat, +ew: {w1 == Nt.Wd.arr{p, s, k} : Nt.Wd}, o: Hp.Ex(List<&2, A.El>, es => Hp.Ex(W.Tr, t => Opened(a, ds, p, s, k, es, t)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.get{}, c, d), L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))):
  match o:
    case Tuple{+es, t}:
      get.es(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, c, d, n0, slow, ds, f, ta, p, s, k, ew, es, t)

def get.shape(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, c, L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +ta: Ss.T(Fl.Val.is_term(a)), q: An.Shape(ds, w1, Re.Tree.of(a))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.get{}, c, d), L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))):
  match q:
    case Inl{no}:
      off(x, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Get.inside(), Nt.Ins.call{Sl.Rt.array.get(), Get.es(), Sl.Ins.both(Nt.Exp.loc{1n}, Nt.Exp.loc{6n}, 7n, Nt.Exp.loc{5n})}, c, L6(w0, w1, w2, w3, w4, wk), h, Wx.inside.no(h, Nt.Exp.loc{1n}, Nt.Exp.loc{2n}, Nt.Exp.loc{3n}, Nt.Exp.loc{4n}, Nt.Exp.loc{1n}, L6(w0, w1, w2, w3, w4, wk), w1, Ar.loc.exp(h, 1n, L6(w0, w1, w2, w3, w4, wk), w1, {==}), no), slow)
    case Inr{Tuple{+p, Tuple{+s, Tuple{+k, Tuple{ew, arr}}}}}:
      get.arr(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, c, d, n0, slow, ds, f, ta, p, s, k, ew, open(x, h, ds, f, a, ta, has.good(h, a, w1, v1), p, s, k, arr))

def get.ds(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, c, L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))), +ta: Ss.T(Fl.Val.is_term(a)), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.get{}, c, d), L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))):
  get.shape(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, c, d, n0, slow, ds, f, ta, Nd.shape.here(h, Re.Tree.of(a), w1, ds, Ss.Fix.max(x), Nd.flats.is(x, h, ds, f), Mk.tree.whole(a), has.holds(h, a, w1, v1)))

def get.term(b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, c, L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))), fl0: Hp.Ex(List<&2, A.Blk>, ds => Nd.Flats(x, h, ds)), +tb: {Fl.Val.is_term(a) == b : Bool}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.get{}, c, d), L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))):
  match b fl0:
    case False{} _:
      Inl{Wr.get.array(a, Ss.Fix.bs(x), fh, fl, fr, ty, n, i, z, fs, tb)}
    case True{} Tuple{+ds, f}:
      get.ds(x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, c, d, n0, slow, tb, ds, f)

# LAW: get does what Flow does, by the array in one step or by the code c of its block
def get(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +fh: Nt.Fn, +fl: Nt.Fn, +fr: Nt.Fn, +find: Wf.Is.at(Ss.Fix.bs(x), fh, Fl.Way.run{}, 5n, Sl.Code.get(fh, fl, fr)), +f1: Wf.Is.at(Ss.Fix.bs(x), fl, Fl.Way.frame{}, 3n, Sl.Code.back(True{})), +f2: Wf.Is.at(Ss.Fix.bs(x), fr, Fl.Way.frame{}, 3n, Sl.Code.back(False{})), +ty: Fl.Val, +a: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +wk: Nt.Wd, +v1: Has(h, a, w1), +v2: Has(h, n, w2), +v3: Has(h, i, w3), +v4: Has(h, z, w4), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +c: Nt.Ins, +d: Nt.Ins, +n0: Nat, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, c, L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n0, Get.at(fh, fl, fr, ty, a, n, i, z, fs), Nt.Ins.run(n0, Sl.Walk.fast(Sl.Walk.get{}, c, d), L6(w0, w1, w2, w3, w4, wk), Ss.Here.state(h), Ss.Fix.fs(x))):
  get.term(Fl.Val.is_term(a), x, fine, h, live, room, fh, fl, fr, find, f1, f2, ty, a, n, i, z, w0, w1, w2, w3, w4, wk, v1, v2, v3, v4, fs, gf, hk, c, d, n0, slow, Nd.flats(x, h, live), {==})
