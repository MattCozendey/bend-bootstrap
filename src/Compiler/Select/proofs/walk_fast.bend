# selection: a function of arrays, the short way and the long one
# ==============================================================
#
# For an array that is flat the function makes its result in one step. Else it runs the code of
# its block. Both do what Flow does.

import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../../Native/proofs/limits.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_tree.bend as At
import ../../Runtime/proofs/arr_made.bend as Am
import ../../Runtime/proofs/arr_cell.bend as Ace
import ../../Runtime/proofs/arr_set.bend as As2
import ../../Runtime/proofs/arr_node.bend as An
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_pt.bend as Sp
import ./sim_val.bend as Sv
import ./sim_end.bend as Sn
import ./sim_run.bend as Sr
import ./sim_test.bend as St
import ./sim_flat.bend as Sf
import ./sim_node.bend as Nd
import ./sim_make.bend as Mk
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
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
def Opened(+a: Fl.Val, +ds: List<&2, A.Blk>, +p: Nat, +s: Nat, +k: Nat, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>) -> Data:
  K.P2(A.Dir.sees(ds, p, sh, es), K.P2(Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), K.P2(Gc.Le(k, Nt.Flat.depth()), K.P2(Gc.And(A.Sh.fine(sh), A.Els.fine(A.Sh.r(sh), es)),
    K.P2({a == W.Tr.val(t) : Fl.Val}, K.P2(Ss.T(W.Tr.is(k, t)), {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}))))))

def open.eq(+a: Fl.Val, +t: Lf.Leaf<Fl.Val>, +k: Nat, +s: Nat, +sh: A.Sh, +es: List<&2, A.Row()>, +ea: {a == W.Tr.val(t) : Fl.Val}, ist: Ss.T(W.Tr.is(k, t)), tree: {Re.Tree.of(a) == A.Els.tree(sh, k, s, es) : Gc.Tree}) -> K.P2({a == W.Tr.val(t) : Fl.Val}, K.P2(Ss.T(W.Tr.is(k, t)), {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree})):
  (ea, (ist, (%ea : {Re.Tree.of(_) == A.Els.tree(sh, k, s, es) : Gc.Tree}; tree)))

def open.tr(+a: Fl.Val, +ds: List<&2, A.Blk>, +p: Nat, +s: Nat, +k: Nat, +sh: A.Sh, +es: List<&2, A.Row()>, +sees: A.Dir.sees(ds, p, sh, es), +len: Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), +deep: Gc.Le(k, Nt.Flat.depth()), +el: Gc.And(A.Sh.fine(sh), A.Els.fine(A.Sh.r(sh), es)), +tree: {Re.Tree.of(a) == A.Els.tree(sh, k, s, es) : Gc.Tree}, i: Wt.Is(k, a)) -> Hp.Ex(Lf.Leaf<Fl.Val>, t => Opened(a, ds, p, s, k, sh, es, t)):
  match i:
    case Tuple{+t, Tuple{ea, ist}}:
      (t, (sees, (len, (deep, (el, open.eq(a, t, k, s, sh, es, ea, ist, tree))))))

def open.of(+a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +good: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +ds: List<&2, A.Blk>, +p: Nat, +s: Nat, +k: Nat, +sh: A.Sh, +es: List<&2, A.Row()>, +sees: A.Dir.sees(ds, p, sh, es), +len: Gc.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(es)), +deep: Gc.Le(k, Nt.Flat.depth()), +el: Gc.And(A.Sh.fine(sh), A.Els.fine(A.Sh.r(sh), es)), +tree: {Re.Tree.of(a) == A.Els.tree(sh, k, s, es) : Gc.Tree}) -> Hp.Ex(Lf.Leaf<Fl.Val>, t => Opened(a, ds, p, s, k, sh, es, t)):
  open.tr(a, ds, p, s, k, sh, es, sees, len, deep, el, tree, Wt.is.array(k, sh, s, es, a, term, good, tree))

def open(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +a: Fl.Val, +term: Ss.T(Fl.Val.is_term(a)), +good: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +p: Nat, +s: Nat, +k: Nat, arr: A.Arr(ds, p, s, k, Re.Tree.of(a))) -> Hp.Ex(A.Sh, sh => Hp.Ex(List<&2, A.Row()>, es => Hp.Ex(Lf.Leaf<Fl.Val>, t => Opened(a, ds, p, s, k, sh, es, t)))):
  match arr:
    case Tuple{+sh, Tuple{+es, Tuple{+sees, Tuple{+len, Tuple{_, tree}}}}}:
      +flat = Rn.flat.now(x, h, ds, f)
      +fl = Nt.State.flat(Ss.Here.state(h))
      (sh, (es, open.of(a, term, good, ds, p, s, k, sh, es, sees, len, An.deep.sees(fl, ds, Ss.Fix.max(x), p, sh, es, k, s, flat, len, sees), Ace.dir.fine(ds, Nt.Flat.ws(fl), p, sh, es, Ace.flat.in(fl, ds, Ss.Fix.max(x), flat), sees), tree)))

# The element of an array
# -----------------------

def in.len(+j: Nat, +n: Nat, +s: Nat, +l: Nat, lt: Wf.Lt(j, n), len: Gc.Le(Nat.add(n, s), l)) -> Gc.Le(1n+Nat.add(j, s), l):
  L.lin([j, n, s, l], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (len, Unit{})), {==})

# Get
# ---

def to.fits(+j: Nat, fj: W.Fits(j)) -> {U32.to_nat(U.U(j)) == j : Nat}:
  %Equal.sym(U32, U.U(j), U32{N.from(32n, j)}, N.u32.from(j)) : {U32.to_nat(_) == j : Nat}
  N.fits.eq(32n, j, fj)

def num.run(u: U32, +j: Nat, fj: W.Fits(j), e: {U32.to_nat(u) == j : Nat}) -> {Nt.Exp.op.run(Nt.Op.num{}, Some{Wx.Wu(u)}, Wx.None1()) == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}:
  match u:
    case U32{+w}:
      %Equal.sym(Nat, U32.to_nat(U32{w}), j, e) : {Nt.Wd.fit(Nt.Wd.num{_}) == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Bool, Nt.Nat.fits(j), True{}, (%Equal.sym(Bool, Nt.Nat.fits(j), N.fits(32n, j), Li.fits.eq(j)) : {_ == True{} : Bool}; fj)) : {Nt.Op.fit(_, Nt.Wd.num{j}) == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}
      {==}

# The end of both ways
# --------------------

def more.end(+x: Ss.Fix, +t: Fl.Step, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Nd.Enough(x), p, Ss.Helper.run(x, p, u, ws, h))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (r, l) = g
  Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.call(p, u, es, d, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, Nt.Res.more{}, a, r), l)

# The element, by a call
# ----------------------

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

def kept.data(+v: Fl.Val, +w: Nt.Wd, k: Wx.Kept(v, w)) -> Ss.T(Fl.Val.is_data(v)):
  (d, _) = k
  d

# The test of the short way
# -------------------------

# the test says no, or it gives the word w
def off(+x: Ss.Fix, +n: Nat, -t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, no: {Nt.State.exp(Ss.Here.state(h), e, ls) == Wx.Nil1() : Maybe<&2, Nt.Wd>}, slow: Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x)))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.arr{}, e, i, c), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.arr{}, e, i, c), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.arr{}, e, i, c, ls, h, Ss.Fix.fs(x), Nt.Wd.nil{}, no, {==}), slow)

def on(+x: Ss.Fix, +n: Nat, -t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +p: Nat, +s: Nat, +k: Nat, +uw: Bool, yes: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.arr{p, s, k, uw}} : Maybe<&2, Nt.Wd>}, fast: Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, i, ls, Ss.Here.state(h), Ss.Fix.fs(x)))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.arr{}, e, i, c), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.If(Nt.Test.arr{}, e, i, c), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, i, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.arr{}, e, i, c, ls, h, Ss.Fix.fs(x), Nt.Wd.arr{p, s, k, uw}, yes, {==}), fast)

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
