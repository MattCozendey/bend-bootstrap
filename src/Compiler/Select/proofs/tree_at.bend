# selection: Rt.tree.at finds what Flow finds
# ===========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_does.bend as D
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_state.bend as As
import ../../Runtime/proofs/arr_els.bend as Ae
import ../../Runtime/proofs/arr_cell.bend as Ace
import ../../Runtime/proofs/arr_fast.bend as Aq
import ../../Runtime/proofs/arr_half.bend as Af
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_pt.bend as Sp
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_node.bend as Nd
import ./sim_row.bend as Sw
import ./sim_funs.bend as Sd
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_tree.bend as Wt
import ./walk_fast.bend as Fa
import ./walk_runs.bend as Rn
import ./tree_spec.bend as Ts
import ./tree_num.bend as Tn
import ./tree_flow.bend as Tf
import ./tree_view.bend as Tv
import ./tree_look.bend as Lk
import ./tree_kit.bend as Tk
import ./tree_run.bend as Tu
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By

# The code
# --------

def Eq.test() -> Nt.Test:
  Nt.Test.rel{Nt.Rel.eq{}}

def Lt.test() -> Nt.Test:
  Nt.Test.rel{Nt.Rel.lt{}}

def Flat.in() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.lt{}, Rt.L(2n), Rt.L(1n), Aq.Read.code(), Tu.None.code())

def Flat.code() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Flat.in(), Tu.None.code())

def Leaf.val() -> Nt.Ins:
  Rt.If1(Nt.Test.data{}, Rt.L(3n), Nt.Ins.ret{Rt.L(3n)}, Tu.None.code())

def Leaf.load() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.load{Rt.L(0n), 0n}, Leaf.val()}

def Leaf.in() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(2n), Rt.W(Tn.Wn(0n)), Leaf.load(), Tu.None.code())

def Leaf.code() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(1n), Rt.One(), Leaf.in(), Tu.None.code())

def Side.es(b: Bool) -> List<&2, Nt.Exp>:
  match b:
    case True{}:
      [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(3n), Rt.L(2n)]
    case False{}:
      [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(3n), Rt.Op.u32(Nt.Prim.u32_sub{}, Rt.L(2n), Rt.L(3n))]

def Node.go(b: Bool) -> Nt.Ins:
  Rt.Go(Sl.Rt.tree.at(), Side.es(b))

def Node.in() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.lt{}, Rt.L(2n), Rt.L(3n), Node.go(True{}), Node.go(False{}))

def Leaf.only() -> Nt.Ins:
  Rt.If1(Tk.Leaf.test(), Rt.L(0n), Leaf.code(), Tu.None.code())

def Half.code() -> Nt.Ins:
  Rt.Tree.half(Rt.L(1n), 3n, Node.in())

# of a cell, a node first: it is the case at each level but the last
def Cell.code() -> Nt.Ins:
  Rt.If1(Tk.Node.test(), Rt.L(0n), Half.code(), Leaf.only())

def Code() -> Nt.Ins:
  Rt.If1(Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code())

def Args(+w: Nt.Wd, +n: Nat, +i: Nat) -> List<&2, Nt.Wd>:
  [w, Tn.Wn(n), Tn.Wn(i)]

def Fd(+x: Ss.Fix, +h: Ss.Here, +o: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  Ts.Finds(x, Sl.Row.most(), h, o, r)

def G(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +i: Nat, +q: Nat, +c: Nt.Ins) -> Data:
  Fd(x, h, Fl.Val.look(v, n, i), Tk.Run(x, q, c, Args(w, n, i), h))

def loc0(+h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat) -> Tk.Exp.is(h, Rt.L(0n), Args(w, n, i), w):
  Tk.loc(h, 0n, Args(w, n, i), w, {==})

def loc1(+h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat) -> Tk.Exp.is(h, Rt.L(1n), Args(w, n, i), Tn.Wn(n)):
  Tk.loc(h, 1n, Args(w, n, i), Tn.Wn(n), {==})

def loc2(+h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat) -> Tk.Exp.is(h, Rt.L(2n), Args(w, n, i), Tn.Wn(i)):
  Tk.loc(h, 2n, Args(w, n, i), Tn.Wn(i), {==})

# the test of two numbers
def eq.is(+a: Nat, +b: Nat, +fa: W.Fits(a), +fb: W.Fits(b), +c: Bool, e: {Nat.is_eq(a, b) == c : Bool}) -> {Nt.Test.run(Eq.test(), Tn.Wn(a), Tn.Wn(b)) == Some{c} : Maybe<&2, Bool>}:
  %e : {Nt.Test.run(Eq.test(), Tn.Wn(a), Tn.Wn(b)) == Some{_} : Maybe<&2, Bool>}
  Tn.test.eq(a, b, fa, fb)

def lt.is(+a: Nat, +b: Nat, +fa: W.Fits(a), +fb: W.Fits(b), +c: Bool, e: {Nat.is_lt(a, b) == c : Bool}) -> {Nt.Test.run(Lt.test(), Tn.Wn(a), Tn.Wn(b)) == Some{c} : Maybe<&2, Bool>}:
  %e : {Nt.Test.run(Lt.test(), Tn.Wn(a), Tn.Wn(b)) == Some{_} : Maybe<&2, Bool>}
  Tn.test.lt(a, b, fa, fb)

def off.three(b: Bool, c: Bool, +o: Maybe<&2, Fl.Val>) -> {Fl.Val.when((b && False{}) && c, o) == None{} : Maybe<&2, Fl.Val>}:
  match b c:
    case True{} _:
      {==}
    case False{} _:
      {==}

def leaf.load(+x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +u: Fl.Val, fu: Tk.Fine(u), +w: Nt.Wd, +n: Nat, +i: Nat, +q: Nat, +e1: {Nat.is_eq(n, 1n) == True{} : Bool}, +e2: {Nat.is_eq(i, 0n) == True{} : Bool}, p: Tk.Part(h, Nt.Exp.load{Rt.L(0n), 0n}, Args(w, n, i), u)) -> G(x, h, W.Leaf(u), w, n, i, q, Leaf.load()):
  match fu p:
    case Tuple{+term, +good} Tuple{+y, Tuple{g, holds0}}:
      +holds = {holds0 : Ss.Here.holds(h, Re.Tree.of(u), y)}
      Tk.let(r => Fd(x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, Nt.Exp.load{Rt.L(0n), 0n}, Leaf.val(), Args(w, n, i), h, y, g,
        By.bool.of(Fl.Val.is_data(u), b => Fd(x, h, Fl.Val.look(W.Leaf(u), n, i), Tk.Run(x, q, Leaf.val(), [w, Tn.Wn(n), Tn.Wn(i), y], h)), +eb => (+l4 = {[w, Tn.Wn(n), Tn.Wn(i), y] : List<&2, Nt.Wd>}; Tk.one(r2 => Fd(x, h, Fl.Val.look(W.Leaf(u), n, i), r2), x, q, True{}, Nt.Test.data{}, Rt.L(3n), Nt.Ins.ret{Rt.L(3n)}, Tu.None.code(), l4, h, y, Tk.loc(h, 3n, l4, y, {==}), (%eb : {Nt.Test.run(Nt.Test.data{}, y, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Rf.data.word(u, y, term, good, Sv.tree.word(Re.Tree.of(u), h, y, Sp.tree.value(u), holds))), (%Equal.sym(Bool, Nat.is_eq(n, 1n), True{}, e1) : Fd(x, h, Fl.Val.when((_ && Nat.is_eq(i, 0n)) && Fl.Val.is_data(u), Some{u}), Tk.Run(x, q, Nt.Ins.ret{Rt.L(3n)}, l4, h)); %Equal.sym(Bool, Nat.is_eq(i, 0n), True{}, e2) : Fd(x, h, Fl.Val.when(_ && Fl.Val.is_data(u), Some{u}), Tk.Run(x, q, Nt.Ins.ret{Rt.L(3n)}, l4, h)); %Equal.sym(Bool, Fl.Val.is_data(u), True{}, eb) : Fd(x, h, Fl.Val.when(_, Some{u}), Tk.Run(x, q, Nt.Ins.ret{Rt.L(3n)}, l4, h)); Tk.ret(r2 => Fd(x, h, Some{u}, r2), x, q, Rt.L(3n), l4, h, y, Tk.loc(h, 3n, l4, y, {==}), ((term, good), Rk.gives.old(x, Sl.Row.most(), h, Re.Tree.of(u), y, live, holds)))))), +eb => (+l4 = {[w, Tn.Wn(n), Tn.Wn(i), y] : List<&2, Nt.Wd>}; Tk.one(r2 => Fd(x, h, Fl.Val.look(W.Leaf(u), n, i), r2), x, q, False{}, Nt.Test.data{}, Rt.L(3n), Nt.Ins.ret{Rt.L(3n)}, Tu.None.code(), l4, h, y, Tk.loc(h, 3n, l4, y, {==}), (%eb : {Nt.Test.run(Nt.Test.data{}, y, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Rf.data.word(u, y, term, good, Sv.tree.word(Re.Tree.of(u), h, y, Sp.tree.value(u), holds))), Tu.none.run(x, q, Sl.Row.most(), l4, h, live, Fl.Val.look(W.Leaf(u), n, i), (%Equal.sym(Bool, Fl.Val.is_data(u), False{}, eb) : {Fl.Val.when((Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n)) && _, Some{u}) == None{} : Maybe<&2, Fl.Val>}; By.bool(Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n), b2 => {Fl.Val.when(b2 && False{}, Some{u}) == None{} : Maybe<&2, Fl.Val>}, {==}, {==})))))))

def leaf.in(+x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +u: Fl.Val, fu: Tk.Fine(u), +w: Nt.Wd, +n: Nat, +i: Nat, +fi: W.Fits(i), +q: Nat, +e1: {Nat.is_eq(n, 1n) == True{} : Bool}, p: Tk.Part(h, Nt.Exp.load{Rt.L(0n), 0n}, Args(w, n, i), u), k: Ae.Known(Nat.is_eq(i, 0n))) -> G(x, h, W.Leaf(u), w, n, i, q, Leaf.in()):
  match k:
    case Inl{+e2}:
      Tk.two(r => Fd(x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, True{}, Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Leaf.load(), Tu.None.code(), Args(w, n, i), h, Tn.Wn(i), Tn.Wn(0n), loc2(h, w, n, i), Tk.imm(h, Tn.Wn(0n), Args(w, n, i)), eq.is(i, 0n, fi, {==}, True{}, e2), leaf.load(x, h, live, u, fu, w, n, i, q, e1, e2, p))
    case Inr{+e2}:
      Tk.two(r => Fd(x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, False{}, Eq.test(), Rt.L(2n), Rt.W(Tn.Wn(0n)), Leaf.load(), Tu.None.code(), Args(w, n, i), h, Tn.Wn(i), Tn.Wn(0n), loc2(h, w, n, i), Tk.imm(h, Tn.Wn(0n), Args(w, n, i)), eq.is(i, 0n, fi, {==}, False{}, e2),
        Tu.none.run(x, q, Sl.Row.most(), Args(w, n, i), h, live, Fl.Val.look(W.Leaf(u), n, i), (%Equal.sym(Bool, Nat.is_eq(i, 0n), False{}, e2) : {Fl.Val.when((Nat.is_eq(n, 1n) && _) && Fl.Val.is_data(u), Some{u}) == None{} : Maybe<&2, Fl.Val>}; off.three(Nat.is_eq(n, 1n), Fl.Val.is_data(u), Some{u}))))

def leaf(+x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +u: Fl.Val, fu: Tk.Fine(u), +w: Nt.Wd, +n: Nat, +i: Nat, +fn: W.Fits(n), +fi: W.Fits(i), +q: Nat, p: Tk.Part(h, Nt.Exp.load{Rt.L(0n), 0n}, Args(w, n, i), u), k: Ae.Known(Nat.is_eq(n, 1n))) -> G(x, h, W.Leaf(u), w, n, i, q, Leaf.code()):
  match k:
    case Inl{+e1}:
      Tk.two(r => Fd(x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, True{}, Eq.test(), Rt.L(1n), Rt.One(), Leaf.in(), Tu.None.code(), Args(w, n, i), h, Tn.Wn(n), Tn.Wn(1n), loc1(h, w, n, i), Tk.imm(h, Tn.Wn(1n), Args(w, n, i)), eq.is(n, 1n, fn, {==}, True{}, e1), leaf.in(x, h, live, u, fu, w, n, i, fi, q, e1, p, Ae.known(Nat.is_eq(i, 0n))))
    case Inr{+e1}:
      Tk.two(r => Fd(x, h, Fl.Val.look(W.Leaf(u), n, i), r), x, q, False{}, Eq.test(), Rt.L(1n), Rt.One(), Leaf.in(), Tu.None.code(), Args(w, n, i), h, Tn.Wn(n), Tn.Wn(1n), loc1(h, w, n, i), Tk.imm(h, Tn.Wn(1n), Args(w, n, i)), eq.is(n, 1n, fn, {==}, False{}, e1),
        Tu.none.run(x, q, Sl.Row.most(), Args(w, n, i), h, live, Fl.Val.look(W.Leaf(u), n, i), Lk.look.leaf.size(u, n, i, e1)))

# A cell of two halves
# --------------------

def Before(e: Nat, +x: Ss.Fix, +h: Ss.Here) -> Type:
  match e:
    case 0n:
      Unit
    case 1n+(+p):
      @+v: Fl.Val -> @+w: Nt.Wd -> @+n: Nat -> @+i: Nat -> @+q: Nat -> Tk.Fine(v) -> Ss.Here.holds(h, Re.Tree.of(v), w) -> {N.fits(p, n) == True{} : Bool} -> W.Fits(n) -> W.Fits(i) -> Gc.Le(Nat.add(p, 12n+Tu.End(h)), q) ->
        Fd(x, h, Fl.Val.look(v, n, i), Ss.Helper.run(x, q, Sl.Rt.tree.at(), Args(w, n, i), h))

# the number of the element in its half
def Place(b: Bool, +i: Nat, +m: Nat) -> Nat:
  match b:
    case True{}:
      i
    case False{}:
      Nat.sub(i, m)

def Ls4(+w: Nt.Wd, +n: Nat, +i: Nat) -> List<&2, Nt.Wd>:
  [w, Tn.Wn(n), Tn.Wn(i), Tn.Wn(Nt.Nat.half(n))]

def place.fits(b: Bool, +i: Nat, +m: Nat, +fi: W.Fits(i)) -> W.Fits(Place(b, i, m)):
  match b:
    case True{}:
      fi
    case False{}:
      Tn.fits.sub(i, m, fi)

# the element is in the half b
def node.go(+p: Nat, q: Nat, +b: Bool, +x: Ss.Fix, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +i: Nat, +v: Fl.Val, +fv: Tk.Fine(v), +fp: {N.fits(1n+p, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i), +steps: Gc.Le(Nat.add(p, 13n+Tu.End(h)), q), +e: {Nat.is_lt(i, Nt.Nat.half(n)) == b : Bool},
  part: Tk.Part(h, Nt.Exp.load{Rt.L(0n), Af.Half.i(b)}, Ls4(w, n, i), v), ih: Before(1n+p, x, h)) -> Fd(x, h, Fl.Val.look(v, Nt.Nat.half(n), Place(b, i, Nt.Nat.half(n))), Tk.Run(x, q, Node.go(b), Ls4(w, n, i), h)):
  match q part:
    case 0n _:
      K.ff(Fd(x, h, Fl.Val.look(v, Nt.Nat.half(n), Place(b, i, Nt.Nat.half(n))), Tk.Run(x, 0n, Node.go(b), Ls4(w, n, i), h)), L.le([p, Tu.End(h)], [L.F{L.P{L.V{0n}, L.P{L.C{13n}, L.V{1n}}}, L.C{0n}}], L.C{1n}, L.C{0n}, (steps, {==})))
    case 1n+(+q1) Tuple{+y, Tuple{g, holds}}:
      +m = Nt.Nat.half(n)
      Tk.go(r => Fd(x, h, Fl.Val.look(v, m, Place(b, i, m)), r), x, q1, Sl.Rt.tree.at(), Side.es(b), Ls4(w, n, i), h, Args(y, m, Place(b, i, m)), By.bool(b, b2 => @g2: Tk.Exp.is(h, Nt.Exp.load{Rt.L(0n), Af.Half.i(b2)}, Ls4(w, n, i), y) -> @+e2: {Nat.is_lt(i, Nt.Nat.half(n)) == b2 : Bool} -> {Nt.State.exps(Ss.Here.state(h), Side.es(b2), Ls4(w, n, i)) == Some{Args(y, Nt.Nat.half(n), Place(b2, i, Nt.Nat.half(n)))} : Maybe<&2, List<&2, Nt.Wd>>}, g2 => +e2 => (+m2 = Nt.Nat.half(n); Rk.exps.con(h, Nt.Exp.load{Rt.L(0n), 0n}, [Rt.L(3n), Rt.L(2n)], Ls4(w, n, i), y, [Tn.Wn(m2), Tn.Wn(i)], g2, Rk.exps.two(h, Rt.L(3n), Rt.L(2n), Ls4(w, n, i), Tn.Wn(m2), Tn.Wn(i), Tk.loc(h, 3n, Ls4(w, n, i), Tn.Wn(m2), {==}), Tk.loc(h, 2n, Ls4(w, n, i), Tn.Wn(i), {==})))), g2 => +e2 => (+m2 = Nt.Nat.half(n); +s = {Rt.Op.u32(Nt.Prim.u32_sub{}, Rt.L(2n), Rt.L(3n)) : Nt.Exp}; Rk.exps.con(h, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.L(3n), s], Ls4(w, n, i), y, [Tn.Wn(m2), Tn.Wn(Nat.sub(i, m2))], g2, Rk.exps.two(h, Rt.L(3n), s, Ls4(w, n, i), Tn.Wn(m2), Tn.Wn(Nat.sub(i, m2)), Tk.loc(h, 3n, Ls4(w, n, i), Tn.Wn(m2), {==}), Tk.sub(h, Rt.L(2n), Rt.L(3n), Ls4(w, n, i), i, m2, K.lt.not(i, m2, e2), Tk.loc(h, 2n, Ls4(w, n, i), Tn.Wn(i), {==}), Tk.loc(h, 3n, Ls4(w, n, i), Tn.Wn(m2), {==}))))))(g)(e),
        ih(v)(y)(m)(Place(b, i, m))(q1)(fv)(holds)(Tu.fits.next(p, n, fp))(Tn.fits.half(n, fn))(place.fits(b, i, m, fi))(L.le([p, Tu.End(h), q1], [L.F{L.P{L.V{0n}, L.P{L.C{13n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}}], L.P{L.V{0n}, L.P{L.C{12n}, L.V{1n}}}, L.V{2n}, (steps, {==}))))

# LAW: the element i of a flat array of n elements. The second local is of no use
def flat.read(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +p: Nat, +s: Nat, +k: Nat, +u: Bool, +sh: A.Sh, +es: List<&2, A.Row()>, +t: W.Tr, o: Fa.Opened(v, ds, p, s, k, sh, es, t), +i: Nat, +fi: W.Fits(i), +lt: Tn.Lt(i, W.Size(k)), +aa: Nt.Wd, q: Nat, +steps: Gc.Le(11n+Tu.End(h), q)) ->
  Fd(x, h, Fl.Val.look(v, W.Size(k), i), Tk.Run(x, q, Aq.Read.code(), [Nt.Wd.arr{p, s, k, u}, aa, Tn.Wn(i)], h)):
  match o q:
    case _ 0n:
      K.ff(Fd(x, h, Fl.Val.look(v, W.Size(k), i), Tk.Run(x, 0n, Aq.Read.code(), [Nt.Wd.arr{p, s, k, u}, aa, Tn.Wn(i)], h)), steps)
    case Tuple{+sees, Tuple{+len, Tuple{_, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}} 1n+(+q1):
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +l3 = {[Nt.Wd.arr{p, s, k, u}, aa, Tn.Wn(i)] : List<&2, Nt.Wd>}
      +l1 = {K.lt.le(i, W.Size(k), lt) : Wf.Lt(i, W.Size(k))}
      +st = Ss.Here.state(h)
      +fl = Nt.State.flat(st)
      +now = {Rn.flat.now(x, h, ds, f) : A.Flat.is(fl, ds, Ss.Fix.max(x))}
      %Equal.sym(Fl.Val, v, W.Tr.val(t), ea) : Fd(x, h, Fl.Val.look(_, W.Size(k), i), Tk.Run(x, 1n+q1, Aq.Read.code(), l3, h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.look(W.Tr.val(t), W.Size(k), i), Some{W.Tr.at(k, t, i)}, Lk.look.hit(k, t, ist, i, lt)) : Fd(x, h, _, Tk.Run(x, 1n+q1, Aq.Read.code(), l3, h))
      {\{Tuple: +u3 => \{Tuple: does => got => Tk.res.same(r => Fd(x, h, Some{W.Tr.at(k, t, i)}, r), Tk.Run(x, 1n+q1, Aq.Read.code(), l3, h), u3, D.does.ok(Aq.Read.code(), q1, l3, Ss.Here.state(h), Ss.Fix.fs(x), u3, does), {\{Tuple: +ft => +fe => \{Tuple: +term => \{Tuple: +good2 => +e => \{Tuple: +u2 => \{Tuple: +ev => reads => ((term, good2), (%Equal.sym(Gc.Tree, Re.Tree.of(W.Tr.at(k, t, i)), A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s)))), e) : Ss.Gives(x, Sl.Row.most(), h, _, u3); %Equal.sym(Maybe<&2, A.Row()>, A.Els.get(es, Nat.add(i, s)), Some{u2}, ev) : Ss.Gives(x, Sl.Row.most(), h, A.Row.tree(sh, A.Row.or(_)), u3); Sw.reads(x, fine, h, live, room, sh, u2, ft, Ae.fine.get(A.Sh.r(sh), es, Nat.add(i, s), u2, fe, ev), u3, reads))); \{}}; \{}}; \{}}; \{}}; \{}} : @+sh2: Gc.And(A.Sh.fine(sh), A.Els.fine(A.Sh.r(sh), es)) -> @+at2: Wt.At(W.Tr.at(k, t, i), A.Row.tree(sh, A.Row.or(A.Els.get(es, Nat.add(i, s))))) -> @g2: Ace.Got(sh, es, Nat.add(i, s), Ss.Here.state(h), u3) -> Fd(x, h, Some{W.Tr.at(k, t, i)}, u3)}(el, Wt.at.tree(k, t, i, sh, s, es, ist, (%ea : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good), l1, tree), got)); \{}}; \{}} : @g3: Aq.Read.of(q1, l3, Ss.Here.state(h), Ss.Fix.fs(x), sh, es, Nat.add(i, s)) -> Fd(x, h, Some{W.Tr.at(k, t, i)}, Tk.Run(x, 1n+q1, Aq.Read.code(), l3, h))}(Aq.read.run(q1, p, s, k, u, aa, Tn.Wn(i), i, ds, sh, es, Ss.Fix.max(x), st, Ss.Fix.fs(x), Sd.get.found(x), Fa.num.run(U.U(i), i, fi, Fa.to.fits(i, fi)), As.flat.cap(fl, ds, Ss.Fix.max(x), Nd.flats.most(x, h, ds, f), now), now, sees, Fa.in.len(i, W.Size(k), s, A.Els.len(es), l1, len), Sw.roomy(x, fine, h, live, room), steps))

# An array that is no flat one
# ----------------------------

def cell.of(+e: Nat, +q: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +deep: Tv.Deep(w), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +n: Nat, +i: Nat, +fe: {N.fits(e, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i), +steps: Gc.Le(Nat.add(e, 12n+Tu.End(h)), q), s: Tk.Sort(v, w), ih: Before(e, x, h)) ->
  G(x, h, v, w, n, i, q, Cell.code()):
  match s:
    case Inl{Tuple{Tuple{+u, ev0}, t}}:
      +ev = {ev0 : {v == W.Leaf(u) : Fl.Val}}
      +sn = Tk.exact.of(v, w, Sl.Name.node(), 2n, term, Tk.celled(h, v, w, term, deep, holds))
      Tk.one(r => Fd(x, h, Fl.Val.look(v, n, i), r), x, q, False{}, Tk.Node.test(), Rt.L(0n), Half.code(), Leaf.only(), Args(w, n, i), h, w, loc0(h, w, n, i), (%ev : Tk.Says(Tk.Node.test(), w, Tf.Is(_, Sl.Name.node(), 2n)); sn),
      Tk.one(r => Fd(x, h, Fl.Val.look(v, n, i), r), x, q, True{}, Tk.Leaf.test(), Rt.L(0n), Leaf.code(), Tu.None.code(), Args(w, n, i), h, w, loc0(h, w, n, i), t,
        (%Equal.sym(Fl.Val, v, W.Leaf(u), ev) : G(x, h, _, w, n, i, q, Leaf.code());
          leaf(x, h, live, u, Tk.leaf.fine(u, (%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good)), w, n, i, fn, fi, q, Tk.leaf.part(x, fine, h, live, u, w, deep, (%ev : Ss.Here.holds(h, Re.Tree.of(_), w); holds), Rt.L(0n), Args(w, n, i), loc0(h, w, n, i)), Ae.known(Nat.is_eq(n, 1n))))))
    case Inr{Tuple{_, Inl{Tuple{Tuple{+a, Tuple{+c, ev0}}, t}}}}:
      +ev = {ev0 : {v == W.Node(a, c) : Fl.Val}}
        Tk.one(r => Fd(x, h, Fl.Val.look(v, n, i), r), x, q, True{}, Tk.Node.test(), Rt.L(0n), Half.code(), Leaf.only(), Args(w, n, i), h, w, loc0(h, w, n, i), t,
          (%Equal.sym(Fl.Val, v, W.Node(a, c), ev) : G(x, h, _, w, n, i, q, Rt.Tree.half(Rt.L(1n), 3n, Node.in()));
            Tu.half(r => Fd(x, h, Fl.Val.look(W.Node(a, c), n, i), r), x, q, n, fn, 3n, Args(w, n, i), h, Node.in(), loc1(h, w, n, i), {==}, {==},
              By.bool.of(Fl.Half.is(n, Nt.Nat.half(n)), k => Fd(x, h, Fl.Val.look(W.Node(a, c), n, i), Tk.Run(x, q, Sr.Pick(k, Node.in(), Tu.None.code()), Ls4(w, n, i), h)), +e1 => (+m = Nt.Nat.half(n); +b = Nat.is_lt(i, m); +ls = Ls4(w, n, i); Tk.two(r2 => Fd(x, h, Fl.Val.look(W.Node(a, c), n, i), r2), x, q, b, Lt.test(), Rt.L(2n), Rt.L(3n), Node.go(True{}), Node.go(False{}), ls, h, Tn.Wn(i), Tn.Wn(m), Tk.loc(h, 2n, ls, Tn.Wn(i), {==}), Tk.loc(h, 3n, ls, Tn.Wn(m), {==}), Tn.test.lt(i, m, fi, Tn.fits.half(n, fn)), By.bool(b, +b3 => @k2: Fd(x, h, Fl.Val.look(W.Node(a, c), n, i), Tk.Run(x, q, Node.go(b3), ls, h)) -> Fd(x, h, Fl.Val.look(W.Node(a, c), n, i), Tk.Run(x, q, Sr.Pick(b3, Node.go(True{}), Node.go(False{})), ls, h)), k2 => k2, k2 => k2)(By.nat(e, +e3 => @+fe2: {N.fits(e3, n) == True{} : Bool} -> @+steps2: Gc.Le(Nat.add(e3, 12n+Tu.End(h)), q) -> @ih2: Before(e3, x, h) -> Fd(x, h, Fl.Val.look(W.Node(a, c), n, i), Tk.Run(x, q, Node.go(b), Ls4(w, n, i), h)), +fe2 => +steps2 => ih2 => K.ff(Fd(x, h, Fl.Val.look(W.Node(a, c), n, i), Tk.Run(x, q, Node.go(b), Ls4(w, n, i), h)), (%Tu.fits.zero(n, fe2) : {Fl.Half.is(_, Nt.Nat.half(_)) == True{} : Bool}; e1)), +p => +fe2 => +steps2 => ih2 => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.look(W.Node(a, c), n, i), Fl.Val.look(Tk.Side(b, a, c), Nt.Nat.half(n), Place(b, i, Nt.Nat.half(n))), By.bool(b, +b2 => @+e2: {Nat.is_lt(i, Nt.Nat.half(n)) == b2 : Bool} -> {Fl.Val.look(W.Node(a, c), n, i) == Fl.Val.look(Tk.Side(b2, a, c), Nt.Nat.half(n), Place(b2, i, Nt.Nat.half(n))) : Maybe<&2, Fl.Val>}, +e2 => (+m2 = Nt.Nat.half(n); %Equal.sym(Bool, Fl.Half.is(n, m2), True{}, e1) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, m2), Fl.Val.look(a, m2, i), Fl.Val.look(c, m2, Nat.sub(i, m2)))) == Fl.Val.look(a, m2, i) : Maybe<&2, Fl.Val>}; %Equal.sym(Bool, Nat.is_lt(i, m2), True{}, e2) : {Fl.Pick.val(_, Fl.Val.look(a, m2, i), Fl.Val.look(c, m2, Nat.sub(i, m2))) == Fl.Val.look(a, m2, i) : Maybe<&2, Fl.Val>}; {==}), +e2 => (+m2 = Nt.Nat.half(n); %Equal.sym(Bool, Fl.Half.is(n, m2), True{}, e1) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, m2), Fl.Val.look(a, m2, i), Fl.Val.look(c, m2, Nat.sub(i, m2)))) == Fl.Val.look(c, m2, Nat.sub(i, m2)) : Maybe<&2, Fl.Val>}; %Equal.sym(Bool, Nat.is_lt(i, m2), False{}, e2) : {Fl.Pick.val(_, Fl.Val.look(a, m2, i), Fl.Val.look(c, m2, Nat.sub(i, m2))) == Fl.Val.look(c, m2, Nat.sub(i, m2)) : Maybe<&2, Fl.Val>}; {==}))({==})) : Fd(x, h, _, Tk.Run(x, q, Node.go(b), Ls4(w, n, i), h)); node.go(p, q, b, x, h, w, n, i, Tk.Side(b, a, c), Tk.node.fine(b, a, c, (%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good)), fe2, fn, fi, (%Equal.sym(Nat, Nat.add(p, 13n+Tu.End(h)), 1n+Nat.add(p, 12n+Tu.End(h)), K.add.succ(p, 12n+Tu.End(h))) : Gc.Le(_, q); steps2), {==}, Tk.node.part(b, x, fine, h, live, a, c, w, deep, (%ev : Ss.Here.holds(h, Re.Tree.of(_), w); holds), Rt.L(0n), Ls4(w, n, i), Tk.loc(h, 0n, Ls4(w, n, i), w, {==})), ih2)))(fe)(steps)(ih)))), +e1 => (+m = Nt.Nat.half(n); Tu.none.run(x, q, Sl.Row.most(), Ls4(w, n, i), h, live, Fl.Val.look(W.Node(a, c), n, i), (%Equal.sym(Bool, Fl.Half.is(n, m), False{}, e1) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, m), Fl.Val.look(a, m, i), Fl.Val.look(c, m, Nat.sub(i, m)))) == None{} : Maybe<&2, Fl.Val>}; {==})))))))
    case Inr{Tuple{no, Inr{Tuple{no2, Tuple{f1, f2}}}}}:
      Tk.one(r => Fd(x, h, Fl.Val.look(v, n, i), r), x, q, False{}, Tk.Node.test(), Rt.L(0n), Half.code(), Leaf.only(), Args(w, n, i), h, w, loc0(h, w, n, i), no2,
        Tk.one(r => Fd(x, h, Fl.Val.look(v, n, i), r), x, q, False{}, Tk.Leaf.test(), Rt.L(0n), Leaf.code(), Tu.None.code(), Args(w, n, i), h, w, loc0(h, w, n, i), no,
          Tu.none.run(x, q, Sl.Row.most(), Args(w, n, i), h, live, Fl.Val.look(v, n, i), Tf.none.look(v, n, i, f1, f2))))

# Rt.tree.at with q steps
def step(+e: Nat, +q: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, f: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +n: Nat, +i: Nat, +fe: {N.fits(e, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i), +steps: Gc.Le(Nat.add(e, 12n+Tu.End(h)), q), ih: Before(e, x, h)) ->
  Fd(x, h, Fl.Val.look(v, n, i), Ss.Helper.run(x, q, Sl.Rt.tree.at(), Args(w, n, i), h)):
  match f:
    case Tuple{+term, +good}:
      Tk.fun(r => Fd(x, h, Fl.Val.look(v, n, i), r), x, q, Sl.Rt.tree.at(), 3n, Code(), Args(w, n, i), h, Tk.at.found(x), {==}, {\{Inl: +deep => Tk.one(r5 => Fd(x, h, Fl.Val.look(v, n, i), r5), x, q, False{}, Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code(), Args(w, n, i), h, w, loc0(h, w, n, i), deep, cell.of(e, q, x, fine, h, live, v, term, good, w, deep, holds, n, i, fe, fn, fi, steps, Tk.kind(h, v, w, term, good, deep, holds), ih)); \{Inr: \{Tuple: +ds => \{Tuple: +f2 => \{Tuple: +p => \{Tuple: +s => \{Tuple: +k => \{Tuple: +u => \{Tuple: +ew => \{Tuple: +sh => \{Tuple: +es => \{Tuple: +t => \{Tuple: +sees => \{Tuple: +len => \{Tuple: +deep2 => \{Tuple: +el => \{Tuple: +ea => \{Tuple: +ist => tree0 => (+tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}; +w1 = {Nt.Wd.arr{p, s, k, u} : Nt.Wd}; %Equal.sym(Nt.Wd, w, w1, ew) : G(x, h, v, _, n, i, q, Code()); Tk.one(r4 => Fd(x, h, Fl.Val.look(v, n, i), r4), x, q, True{}, Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code(), Args(w1, n, i), h, w1, loc0(h, w1, n, i), {==}, {\{Inl: +e3 => (+w3 = {Nt.Wd.arr{p, s, k, u} : Nt.Wd}; Tk.two(r3 => Fd(x, h, Fl.Val.look(v, n, i), r3), x, q, True{}, Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Flat.in(), Tu.None.code(), Args(w3, n, i), h, Tn.Wn(n), Tn.Wn(W.Size(k)), loc1(h, w3, n, i), Tk.count(h, Rt.L(0n), Args(w3, n, i), p, s, k, u, loc0(h, w3, n, i)), eq.is(n, W.Size(k), fn, Tn.fits.pow(k, Tv.deep.lt(k, deep2)), True{}, e3), (%Equal.sym(Nat, n, W.Size(k), K.eq.nat(n, W.Size(k), e3)) : G(x, h, v, w3, _, i, q, Flat.in()); {\{Inl: +e2 => (+w2 = {Nt.Wd.arr{p, s, k, u} : Nt.Wd}; Tk.two(r2 => Fd(x, h, Fl.Val.look(v, W.Size(k), i), r2), x, q, True{}, Lt.test(), Rt.L(2n), Rt.L(1n), Aq.Read.code(), Tu.None.code(), Args(w2, W.Size(k), i), h, Tn.Wn(i), Tn.Wn(W.Size(k)), loc2(h, w2, W.Size(k), i), loc1(h, w2, W.Size(k), i), lt.is(i, W.Size(k), fi, Tn.fits.pow(k, Tv.deep.lt(k, deep2)), True{}, e2), flat.read(x, fine, h, live, room, ds, f2, v, good, p, s, k, u, sh, es, t, (sees, (len, (deep2, (el, (ea, (ist, tree)))))), i, fi, e2, Tn.Wn(W.Size(k)), q, L.le([e, Tu.End(h), q], [L.F{L.P{L.V{0n}, L.P{L.C{12n}, L.V{1n}}}, L.V{2n}}], L.P{L.C{11n}, L.V{1n}}, L.V{2n}, (steps, {==}))))); \{Inr: +e2 => (+w2 = {Nt.Wd.arr{p, s, k, u} : Nt.Wd}; Tk.two(r2 => Fd(x, h, Fl.Val.look(v, W.Size(k), i), r2), x, q, False{}, Lt.test(), Rt.L(2n), Rt.L(1n), Aq.Read.code(), Tu.None.code(), Args(w2, W.Size(k), i), h, Tn.Wn(i), Tn.Wn(W.Size(k)), loc2(h, w2, W.Size(k), i), loc1(h, w2, W.Size(k), i), lt.is(i, W.Size(k), fi, Tn.fits.pow(k, Tv.deep.lt(k, deep2)), False{}, e2), Tu.none.run(x, q, Sl.Row.most(), Args(w2, W.Size(k), i), h, live, Fl.Val.look(v, W.Size(k), i), (%Equal.sym(Fl.Val, v, W.Tr.val(t), ea) : {Fl.Val.look(_, W.Size(k), i) == None{} : Maybe<&2, Fl.Val>}; Lk.look.out(k, t, ist, i, e2))))); \{}}} : @z2: Ae.Known(Nat.is_lt(i, W.Size(k))) -> G(x, h, v, Nt.Wd.arr{p, s, k, u}, W.Size(k), i, q, Flat.in())}(Ae.known(Nat.is_lt(i, W.Size(k))))))); \{Inr: +e3 => (+w3 = {Nt.Wd.arr{p, s, k, u} : Nt.Wd}; Tk.two(r3 => Fd(x, h, Fl.Val.look(v, n, i), r3), x, q, False{}, Eq.test(), Rt.L(1n), Sl.Exp.count(Rt.L(0n)), Flat.in(), Tu.None.code(), Args(w3, n, i), h, Tn.Wn(n), Tn.Wn(W.Size(k)), loc1(h, w3, n, i), Tk.count(h, Rt.L(0n), Args(w3, n, i), p, s, k, u, loc0(h, w3, n, i)), eq.is(n, W.Size(k), fn, Tn.fits.pow(k, Tv.deep.lt(k, deep2)), False{}, e3), Tu.none.run(x, q, Sl.Row.most(), Args(w3, n, i), h, live, Fl.Val.look(v, n, i), (%Equal.sym(Fl.Val, v, W.Tr.val(t), ea) : {Fl.Val.look(_, n, i) == None{} : Maybe<&2, Fl.Val>}; Lk.look.size(k, t, ist, n, i, e3))))); \{}}} : @z3: Ae.Known(Nat.is_eq(n, W.Size(k))) -> G(x, h, v, Nt.Wd.arr{p, s, k, u}, n, i, q, Flat.code())}(Ae.known(Nat.is_eq(n, W.Size(k)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @z4: Tv.View(x, h, v, w) -> G(x, h, v, w, n, i, q, Code())}(Tv.view(x, h, live, v, term, good, w, holds)))

def walk(e: Nat, +q: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, f: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +n: Nat, +i: Nat, +fe: {N.fits(e, n) == True{} : Bool}, +fn: W.Fits(n), +fi: W.Fits(i), +steps: Gc.Le(Nat.add(e, 12n+Tu.End(h)), q)) ->
  Fd(x, h, Fl.Val.look(v, n, i), Ss.Helper.run(x, q, Sl.Rt.tree.at(), Args(w, n, i), h)):
  match e:
    case 0n:
      step(0n, q, x, fine, h, live, room, v, f, w, holds, n, i, fe, fn, fi, steps, Unit{})
    case 1n+(+p):
      step(1n+p, q, x, fine, h, live, room, v, f, w, holds, n, i, fe, fn, fi, steps, v2 => w2 => n2 => i2 => q2 => f2 => h2 => fe2 => fn2 => fi2 => s2 => walk(p, q2, x, fine, h, live, room, v2, f2, w2, h2, n2, i2, fe2, fn2, fi2, s2))

def all.steps(+x: Ss.Fix, +h: Ss.Here, live: Ss.Here.live(x, h)) -> Gc.Le(Nat.add(32n, 12n+Tu.End(h)), Nd.Enough(x)):
  L.le([Tu.End(h), Tu.Most(x), Nd.Enough(x)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{64n}, L.V{1n}}, L.V{2n}}], L.P{L.C{32n}, L.P{L.C{12n}, L.V{0n}}}, L.V{2n}, (Tu.end.max(x, h, live), (Tu.enough(x), {==})))

def u.word(+a: U32) -> {Tn.Wn(U32.to_nat(a)) == Ts.Wu(a) : Nt.Wd}:
  Equal.cong(U32, Nt.Wd, u => Ts.Wu(u), U.U(U32.to_nat(a)), a, U321.back(a))

def all.args(+w: Nt.Wd, +a: U32, +b: U32) -> {Args(w, U32.to_nat(a), U32.to_nat(b)) == [w, Ts.Wu(a), Ts.Wu(b)] : List<&2, Nt.Wd>}:
  %u.word(a) : {Args(w, U32.to_nat(a), U32.to_nat(b)) == [w, _, Ts.Wu(b)] : List<&2, Nt.Wd>}
  %u.word(b) : {Args(w, U32.to_nat(a), U32.to_nat(b)) == [w, Tn.Wn(U32.to_nat(a)), _] : List<&2, Nt.Wd>}
  {==}

def Ts.look(x, fine, h, live, room, v, term, good, a, b, w, holds, n):
  Tu.later(x, Sl.Row.most(), h, Fl.Val.look(v, U32.to_nat(a), U32.to_nat(b)), n, Sl.Rt.tree.at(), [w, Ts.Wu(a), Ts.Wu(b)],
    (%all.args(w, a, b) : Fd(x, h, Fl.Val.look(v, U32.to_nat(a), U32.to_nat(b)), Ss.Helper.run(x, Nd.Enough(x), Sl.Rt.tree.at(), _, h));
      walk(32n, Nd.Enough(x), x, fine, h, live, room, v, (term, good), w, holds, U32.to_nat(a), U32.to_nat(b), Dou.fits.u32(a), Dou.fits.u32(a), Dou.fits.u32(b), all.steps(x, h, live))))
