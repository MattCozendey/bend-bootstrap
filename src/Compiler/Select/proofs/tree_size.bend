# selection: how many elements an array has
# =========================================
#
# Rt.tree.size goes down the first halves of an array, with a number that doubles, until it finds
# a flat array or a leaf.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/numop.bend as Q
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_spec.bend as A
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./walk_val.bend as W
import ./walk_fast.bend as Fa
import ./rt_kit.bend as Rk
import ./tree_spec.bend as Ts
import ./tree_num.bend as Tn
import ./tree_flow.bend as Tf
import ./tree_view.bend as Tv
import ./tree_kit.bend as Tk

# Numbers
# -------

# m levels more
def Up(+m: Nat, d: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match d:
    case Some{k}:
      Some{Nat.add(m, k)}
    case None{}:
      None{}

def double.one(n: Nat) -> {Nat.is_eq(Nat.double(n), 1n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def size.one(m: Nat) -> {Nat.is_eq(W.Size(1n+m), 1n) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      double.one(W.Size(1n+p))

# n is less than 2^31 when it can grow
def Lt.word(+m: Nat, +b: Bool) -> Data:
  {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Tn.Wn(W.Size(m)), Ts.Wu(2147483648)) == Some{b} : Maybe<&2, Bool>}

def lt.some(+m: Nat, +p: Nat, +e: {1n+Nat.add(p, m) == 31n : Nat}, +f: W.Fits(W.Size(1n+Nat.add(p, m)))) -> Lt.word(m, True{}):
  %Tn.size.top(1n+Nat.add(p, m), e) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Tn.Wn(W.Size(m)), Ts.Wu(_)) == Some{True{}} : Maybe<&2, Bool>}
  %Tn.size.up(m, p) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Tn.Wn(W.Size(m)), Tn.Wn(W.Size(1n+Nat.add(p, m)))) == Some{_} : Maybe<&2, Bool>}
  Tn.test.lt(W.Size(m), W.Size(1n+Nat.add(p, m)), Tn.fits.lt(W.Size(m), W.Size(1n+Nat.add(p, m)), Tn.size.up(m, p), f), f)

def lt.top(+m: Nat, +p: Nat, +e: {1n+Nat.add(p, m) == 31n : Nat}) -> Lt.word(m, True{}):
  lt.some(m, p, e, Tn.fits.pow(1n+Nat.add(p, m), (%Equal.sym(Nat, 1n+Nat.add(p, m), 31n, e) : Gc.Le(_, 31n); {==})))

def lt.end(+m: Nat, +e: {m == 31n : Nat}) -> Lt.word(m, False{}):
  %Equal.sym(U32, U32.from_nat(W.Size(m)), 2147483648, Tn.size.top(m, e)) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Ts.Wu(_), Ts.Wu(2147483648)) == Some{False{}} : Maybe<&2, Bool>}
  {==}

# The code
# --------

def Small() -> Nt.Exp:
  Rt.W(Sl.Wd.of(Fl.Val.u32{2147483648}))

def Half.es() -> List<&2, Nt.Exp>:
  [Sl.Exp.half(0n, True{}), Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(1n), Rt.L(1n))]

def None.code() -> Nt.Ins:
  Rt.Ret(Nt.Wd.nil{})

def Next.code() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.lt{}, Rt.L(1n), Small(), Rt.Go(Sl.Rt.tree.size(), Half.es()), None.code())

def Flat.code() -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(1n), Rt.One(), Nt.Ins.ret{Sl.Exp.count(Rt.L(0n))}, Rt.If.rel(Nt.Rel.eq{}, Sl.Exp.count(Rt.L(0n)), Rt.One(), Nt.Ins.ret{Rt.L(1n)}, Next.code()))

def Node.code() -> Nt.Ins:
  Rt.If1(Tk.Node.test(), Rt.L(0n), Next.code(), None.code())

def Cell.code() -> Nt.Ins:
  Rt.If1(Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Node.code())

def Code() -> Nt.Ins:
  Rt.If1(Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code())

# The walk
# --------

def Args(+w: Nt.Wd, +m: Nat) -> List<&2, Nt.Wd>:
  [w, Tn.Wn(W.Size(m))]

# r is the size for the depth d after m levels, or there were less than 1 + e steps
def Said(+e: Nat, +m: Nat, +d: Maybe<&2, Nat>, +h: Ss.Here, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Tk.Short(1n+e, n, r), {r == Nt.Res.ret{Ts.Size.wd(Fl.Size.of(Up(m, d))), Ss.Here.state(h)} : Nt.Res})

def Says(+x: Ss.Fix, +h: Ss.Here, +e: Nat, +m: Nat, +v: Fl.Val, +w: Nt.Wd, +n: Nat) -> Data:
  Said(e, m, Fl.Val.depth(v), h, n, Ss.Helper.run(x, n, Sl.Rt.tree.size(), Args(w, m), h))

# what is known for one halving less
def Before(e: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat) -> Type:
  match e:
    case 0n:
      Unit
    case 1n+(+p):
      @+v: Fl.Val -> @+w: Nt.Wd -> @+n: Nat -> Tk.Fine(v) -> Ss.Here.holds(h, Re.Tree.of(v), w) -> Says(x, h, p, 1n+m, v, w, n)

def said.last(-e: Nat, -m: Nat, +d: Maybe<&2, Nat>, +h: Ss.Here, -n: Nat, +w: Nt.Wd, q: {w == Ts.Size.wd(Fl.Size.of(Up(m, d))) : Nt.Wd}) -> Said(e, m, d, h, n, Nt.Res.ret{w, Ss.Here.state(h)}):
  Inr{Equal.cong(Nt.Wd, Nt.Res, y => Nt.Res.ret{y, Ss.Here.state(h)}, w, Ts.Size.wd(Fl.Size.of(Up(m, d))), q)}

# too many levels
def big.when(b: Bool, +u: U32, e: {b == False{} : Bool}) -> {Nt.Wd.nil{} == Ts.Size.wd(Fl.Val.when(b, Some{Fl.Val.u32{u}})) : Nt.Wd}:
  match b:
    case True{}:
      K.ft({Nt.Wd.nil{} == Ts.Size.wd(Some{Fl.Val.u32{u}}) : Nt.Wd}, e)
    case False{}:
      {==}

def lt.none(k: Nat) -> {Nat.is_lt(k, 0n) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def big.lt(k: Nat, +m: Nat, +e: {m == 31n : Nat}) -> {Nat.is_lt(Nat.add(m, 1n+k), 32n) == False{} : Bool}:
  %Equal.sym(Nat, m, 31n, e) : {Nat.is_lt(Nat.add(_, 1n+k), 32n) == False{} : Bool}
  lt.none(k)

def big.depth(d: Maybe<&2, Nat>, +m: Nat, +e: {m == 31n : Nat}) -> {Nt.Wd.nil{} == Ts.Size.wd(Fl.Size.of(Up(m, Fl.Depth.node(True{}, d)))) : Nt.Wd}:
  match d:
    case Some{+k}:
      big.when(Nat.is_lt(Nat.add(m, 1n+k), 32n), U32.from_nat(W.Size(Nat.add(m, 1n+k))), big.lt(k, m, e))
    case None{}:
      {==}

# one level more
def up.node(d: Maybe<&2, Nat>, +m: Nat) -> {Up(1n+m, d) == Up(m, Fl.Depth.node(True{}, d)) : Maybe<&2, Nat>}:
  match d:
    case Some{+k}:
      Equal.cong(Nat, Maybe<&2, Nat>, y => Some{y}, 1n+Nat.add(m, k), Nat.add(m, 1n+k), Equal.sym(Nat, Nat.add(m, 1n+k), 1n+Nat.add(m, k), K.add.succ(m, k)))
    case None{}:
      {==}

def later(+p: Nat, +m: Nat, +d: Maybe<&2, Nat>, +h: Ss.Here, +n: Nat, -r: Nt.Res, s: Said(p, 1n+m, d, h, n, r)) -> Said(1n+p, m, Fl.Depth.node(True{}, d), h, 1n+n, r):
  match s:
    case Inl{Tuple{g, l}}:
      Inl{(g, l)}
    case Inr{g}:
      Inr{(%up.node(d, m) : {r == Nt.Res.ret{Ts.Size.wd(Fl.Size.of(_)), Ss.Here.state(h)} : Nt.Res}; g)}

# what v = Node(a, c) gives, when the test of the number goes on
def next.go(+p: Nat, n: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat, +a: Fl.Val, +w: Nt.Wd, fa: Tk.Fine(a), i: Tk.Part(h, Sl.Exp.half(0n, True{}), Args(w, m), a), ih: Before(1n+p, x, h, m)) -> Said(1n+p, m, Fl.Depth.node(True{}, Fl.Val.depth(a)), h, n, Tk.Run(x, n, Rt.Go(Sl.Rt.tree.size(), Half.es()), Args(w, m), h)):
  match n i:
    case 0n _:
      Inl{({==}, {==})}
    case 1n+(+q) Tuple{+y, Tuple{g, holds}}:
      Tk.go(r => Said(1n+p, m, Fl.Depth.node(True{}, Fl.Val.depth(a)), h, 1n+q, r), x, q, Sl.Rt.tree.size(), Half.es(), Args(w, m), h, Args(y, 1n+m),
        Rk.exps.two(h, Sl.Exp.half(0n, True{}), Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(1n), Rt.L(1n)), Args(w, m), y, Tn.Wn(W.Size(1n+m)), g, Tk.shl(h, Rt.L(1n), Args(w, m), W.Size(m), Tk.loc(h, 1n, Args(w, m), Tn.Wn(W.Size(m)), {==}))),
        later(p, m, Fl.Val.depth(a), h, q, Ss.Helper.run(x, q, Sl.Rt.tree.size(), Args(y, 1n+m), h), ih(a)(y)(q)(fa)(holds)))

def next(e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat, +em: {Nat.add(e, m) == 31n : Nat}, +a: Fl.Val, +w: Nt.Wd, fa: Tk.Fine(a), i: Tk.Part(h, Sl.Exp.half(0n, True{}), Args(w, m), a), ih: Before(e, x, h, m)) -> Said(e, m, Fl.Depth.node(True{}, Fl.Val.depth(a)), h, n, Tk.Run(x, n, Next.code(), Args(w, m), h)):
  match e:
    case 0n:
      +d = Fl.Depth.node(True{}, Fl.Val.depth(a))
      Tk.two(r => Said(0n, m, d, h, n, r), x, n, False{}, Nt.Test.rel{Nt.Rel.lt{}}, Rt.L(1n), Small(), Rt.Go(Sl.Rt.tree.size(), Half.es()), None.code(), Args(w, m), h, Tn.Wn(W.Size(m)), Ts.Wu(2147483648), Tk.loc(h, 1n, Args(w, m), Tn.Wn(W.Size(m)), {==}), Tk.imm(h, Ts.Wu(2147483648), Args(w, m)),
        lt.end(m, em),
        Tk.ret(r => Said(0n, m, d, h, n, r), x, n, Rt.W(Nt.Wd.nil{}), Args(w, m), h, Nt.Wd.nil{}, Tk.imm(h, Nt.Wd.nil{}, Args(w, m)), said.last(0n, m, d, h, n, Nt.Wd.nil{}, big.depth(Fl.Val.depth(a), m, em))))
    case 1n+(+p):
      +d = Fl.Depth.node(True{}, Fl.Val.depth(a))
      Tk.two(r => Said(1n+p, m, d, h, n, r), x, n, True{}, Nt.Test.rel{Nt.Rel.lt{}}, Rt.L(1n), Small(), Rt.Go(Sl.Rt.tree.size(), Half.es()), None.code(), Args(w, m), h, Tn.Wn(W.Size(m)), Ts.Wu(2147483648), Tk.loc(h, 1n, Args(w, m), Tn.Wn(W.Size(m)), {==}), Tk.imm(h, Ts.Wu(2147483648), Args(w, m)),
        lt.top(m, p, em),
        next.go(p, n, x, h, m, a, w, fa, i, ih))

# A flat array
# ------------

def size.at(+k: Nat, le: Gc.Le(k, 31n)) -> {Tn.Wn(W.Size(k)) == Ts.Size.wd(Fl.Size.of(Some{k})) : Nt.Wd}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Size.of(Some{k}), Some{W.Num(W.Size(k))}, Tv.size.lt(k, le)) : {Tn.Wn(W.Size(k)) == Ts.Size.wd(_) : Nt.Wd}
  {==}

def m.le(+e: Nat, +m: Nat, em: {Nat.add(e, m) == 31n : Nat}) -> Gc.Le(m, 31n):
  %em : Gc.Le(m, _)
  %K.add.comm(m, e) : Gc.Le(m, _)
  K.le.add(m, e)

def one.no(+m: Nat, +f: W.Fits(W.Size(1n+m))) -> {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(W.Size(1n+m)), Tn.Wn(1n)) == Some{False{}} : Maybe<&2, Bool>}:
  %size.one(m) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(W.Size(1n+m)), Tn.Wn(1n)) == Some{_} : Maybe<&2, Bool>}
  Tn.test.eq(W.Size(1n+m), 1n, f, {==})

# the first half of the tree t
def Tr.first(t: W.Tr) -> Fl.Val:
  match t:
    case W.Tr.node{a, _}:
      W.Tr.val(a)
    case W.Tr.leaf{_}:
      Fl.Val.nil{}

def Tr.second(t: W.Tr) -> Fl.Val:
  match t:
    case W.Tr.node{_, b}:
      W.Tr.val(b)
    case W.Tr.leaf{_}:
      Fl.Val.nil{}

def tr.node(+p: Nat, t: W.Tr, ist: Ss.T(W.Tr.is(1n+p, t))) -> {W.Tr.val(t) == W.Node(Tr.first(t), Tr.second(t)) : Fl.Val}:
  match t:
    case W.Tr.node{_, _}:
      {==}
    case W.Tr.leaf{+e}:
      K.ff({W.Tr.val(W.Tr.leaf{e}) == W.Node(Fl.Val.nil{}, Fl.Val.nil{}) : Fl.Val}, ist)

def tr.depth(+p: Nat, t: W.Tr, +ist: Ss.T(W.Tr.is(1n+p, t))) -> {Fl.Val.depth(Tr.first(t)) == Some{p} : Maybe<&2, Nat>}:
  match t:
    case W.Tr.node{+a, +b}:
      Tv.depth(p, a, K.and.l(W.Tr.is(p, a), W.Tr.is(p, b), ist))
    case W.Tr.leaf{+e}:
      K.ff({Fl.Val.depth(Fl.Val.nil{}) == Some{p} : Maybe<&2, Nat>}, ist)

def G(+x: Ss.Fix, +h: Ss.Here, +e: Nat, +m: Nat, +v: Fl.Val, +w: Nt.Wd, +n: Nat, +c: Nt.Ins) -> Data:
  Said(e, m, Fl.Val.depth(v), h, n, Tk.Run(x, n, c, Args(w, m), h))

def loc0(+h: Ss.Here, +w: Nt.Wd, +m: Nat) -> Tk.Exp.is(h, Rt.L(0n), Args(w, m), w):
  Tk.loc(h, 0n, Args(w, m), w, {==})

def loc1(+h: Ss.Here, +w: Nt.Wd, +m: Nat) -> Tk.Exp.is(h, Rt.L(1n), Args(w, m), Tn.Wn(W.Size(m))):
  Tk.loc(h, 1n, Args(w, m), Tn.Wn(W.Size(m)), {==})

# the array is a node: its first half
def half(+e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == 31n : Nat}, +v: Fl.Val, +a: Fl.Val, +c: Fl.Val, +ev: {v == W.Node(a, c) : Fl.Val}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: Ss.Here.holds(h, Re.Tree.of(v), w), ih: Before(e, x, h, m)) -> G(x, h, e, m, v, w, n, Next.code()):
  %Equal.sym(Fl.Val, v, W.Node(a, c), ev) : G(x, h, e, m, _, w, n, Next.code())
  next(e, n, x, h, m, em, a, w, Tk.node.fine(True{}, a, c, (%ev : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good)),
    Tk.node.half(True{}, x, fine, h, live, a, c, w, (%ev : Ss.Here.holds(h, Re.Tree.of(_), w); holds), 0n, Args(w, m), {==}), ih)

# n is the size
def ret.n(+e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +m: Nat, +le: Gc.Le(m, 31n), +v: Fl.Val, +ed: {Fl.Val.depth(v) == Some{0n} : Maybe<&2, Nat>}, +w: Nt.Wd) -> G(x, h, e, m, v, w, n, Nt.Ins.ret{Rt.L(1n)}):
  %Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(v), Some{0n}, ed) : Said(e, m, _, h, n, Tk.Run(x, n, Nt.Ins.ret{Rt.L(1n)}, Args(w, m), h))
  Tk.ret(r => Said(e, m, Some{0n}, h, n, r), x, n, Rt.L(1n), Args(w, m), h, Tn.Wn(W.Size(m)), loc1(h, w, m), said.last(e, m, Some{0n}, h, n, Tn.Wn(W.Size(m)),
    (%Equal.sym(Nat, Nat.add(m, 0n), m, K.add.zero(m)) : {Tn.Wn(W.Size(m)) == Ts.Size.wd(Fl.Size.of(Some{_})) : Nt.Wd}; size.at(m, le))))

def cell.of(+e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == 31n : Nat}, +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: Ss.Here.holds(h, Re.Tree.of(v), w), s: Tk.Sort(v, w), ih: Before(e, x, h, m)) -> G(x, h, e, m, v, w, n, Cell.code()):
  match s:
    case Inl{Tuple{Tuple{+u, ev}, t}}:
      Tk.one(r => Said(e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Node.code(), Args(w, m), h, w, loc0(h, w, m), t,
        ret.n(e, n, x, h, m, m.le(e, m, em), v, (%Equal.sym(Fl.Val, v, W.Leaf(u), ev) : {Fl.Val.depth(_) == Some{0n} : Maybe<&2, Nat>}; {==}), w))
    case Inr{Tuple{no, Inl{Tuple{Tuple{+a, Tuple{+c, ev}}, t}}}}:
      Tk.one(r => Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Node.code(), Args(w, m), h, w, loc0(h, w, m), no,
        Tk.one(r => Said(e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Tk.Node.test(), Rt.L(0n), Next.code(), None.code(), Args(w, m), h, w, loc0(h, w, m), t,
          half(e, n, x, fine, h, live, m, em, v, a, c, ev, good, w, holds, ih)))
    case Inr{Tuple{no, Inr{Tuple{no2, Tuple{f1, f2}}}}}:
      Tk.one(r => Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Leaf.test(), Rt.L(0n), Nt.Ins.ret{Rt.L(1n)}, Node.code(), Args(w, m), h, w, loc0(h, w, m), no,
        Tk.one(r => Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Tk.Node.test(), Rt.L(0n), Next.code(), None.code(), Args(w, m), h, w, loc0(h, w, m), no2,
          (%Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(v), None{}, Tf.none.depth(v, f1, f2)) : Said(e, m, _, h, n, Tk.Run(x, n, None.code(), Args(w, m), h));
            Tk.ret(r => Said(e, m, None{}, h, n, r), x, n, Rt.W(Nt.Wd.nil{}), Args(w, m), h, Nt.Wd.nil{}, Tk.imm(h, Nt.Wd.nil{}, Args(w, m)), said.last(e, m, None{}, h, n, Nt.Wd.nil{}, {==})))))

def cell(+e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == 31n : Nat}, +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd,
  +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +deep: Tv.Deep(w), s: Tk.Sort(v, w), ih: Before(e, x, h, m)) -> G(x, h, e, m, v, w, n, Code()):
  Tk.one(r => Said(e, m, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code(), Args(w, m), h, w, loc0(h, w, m), deep,
    cell.of(e, n, x, fine, h, live, m, em, v, good, w, holds, s, ih))


# the first call: the count of the array
def flat.first(+e: Nat, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +p: Nat, +s: Nat, +k: Nat, +le: Gc.Le(k, 31n), +ed: {Fl.Val.depth(v) == Some{k} : Maybe<&2, Nat>}) -> G(x, h, e, 0n, v, Nt.Wd.arr{p, s, k}, n, Flat.code()):
  +w = {Nt.Wd.arr{p, s, k} : Nt.Wd}
  %Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(v), Some{k}, ed) : Said(e, 0n, _, h, n, Tk.Run(x, n, Flat.code(), Args(w, 0n), h))
  Tk.two(r => Said(e, 0n, Some{k}, h, n, r), x, n, True{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(1n), Rt.One(), Nt.Ins.ret{Sl.Exp.count(Rt.L(0n))}, Rt.If.rel(Nt.Rel.eq{}, Sl.Exp.count(Rt.L(0n)), Rt.One(), Nt.Ins.ret{Rt.L(1n)}, Next.code()), Args(w, 0n), h, Tn.Wn(1n), Tn.Wn(1n),
    loc1(h, w, 0n), Tk.imm(h, Tn.Wn(1n), Args(w, 0n)), {==},
    Tk.ret(r => Said(e, 0n, Some{k}, h, n, r), x, n, Sl.Exp.count(Rt.L(0n)), Args(w, 0n), h, Tn.Wn(W.Size(k)), Tk.count(h, Rt.L(0n), Args(w, 0n), p, s, k, loc0(h, w, 0n)), said.last(e, 0n, Some{k}, h, n, Tn.Wn(W.Size(k)), size.at(k, le))))

def one.is(+k: Nat, +b: Bool, +f: W.Fits(W.Size(k)), e: {Nat.is_eq(W.Size(k), 1n) == b : Bool}) -> {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(W.Size(k)), Tn.Wn(1n)) == Some{b} : Maybe<&2, Bool>}:
  %e : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(W.Size(k)), Tn.Wn(1n)) == Some{_} : Maybe<&2, Bool>}
  Tn.test.eq(W.Size(k), 1n, f, {==})

# a later call: the number is no 1
def flat.more(k: Nat, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +m: Nat, +em: {Nat.add(e, 1n+m) == 31n : Nat}, +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +p: Nat, +s: Nat, +le: Gc.Le(k, 31n),
  +holds: Ss.Here.holds(h, Re.Tree.of(v), Nt.Wd.arr{p, s, k}), +t: W.Tr, +ist: Ss.T(W.Tr.is(k, t)), +ev: {v == W.Tr.val(t) : Fl.Val}, ih: Before(e, x, h, 1n+m)) -> G(x, h, e, 1n+m, v, Nt.Wd.arr{p, s, k}, n, Rt.If.rel(Nt.Rel.eq{}, Sl.Exp.count(Rt.L(0n)), Rt.One(), Nt.Ins.ret{Rt.L(1n)}, Next.code())):
  match k:
    case 0n:
      +w = {Nt.Wd.arr{p, s, 0n} : Nt.Wd}
      Tk.two(r => Said(e, 1n+m, Fl.Val.depth(v), h, n, r), x, n, True{}, Nt.Test.rel{Nt.Rel.eq{}}, Sl.Exp.count(Rt.L(0n)), Rt.One(), Nt.Ins.ret{Rt.L(1n)}, Next.code(), Args(w, 1n+m), h, Tn.Wn(W.Size(0n)), Tn.Wn(1n),
        Tk.count(h, Rt.L(0n), Args(w, 1n+m), p, s, 0n, loc0(h, w, 1n+m)), Tk.imm(h, Tn.Wn(1n), Args(w, 1n+m)), one.is(0n, True{}, {==}, {==}),
        ret.n(e, n, x, h, 1n+m, m.le(e, 1n+m, em), v, (%Equal.sym(Fl.Val, v, W.Tr.val(t), ev) : {Fl.Val.depth(_) == Some{0n} : Maybe<&2, Nat>}; Tv.depth(0n, t, ist)), w))
    case 1n+(+q):
      +w = {Nt.Wd.arr{p, s, 1n+q} : Nt.Wd}
      Tk.two(r => Said(e, 1n+m, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.rel{Nt.Rel.eq{}}, Sl.Exp.count(Rt.L(0n)), Rt.One(), Nt.Ins.ret{Rt.L(1n)}, Next.code(), Args(w, 1n+m), h, Tn.Wn(W.Size(1n+q)), Tn.Wn(1n),
        Tk.count(h, Rt.L(0n), Args(w, 1n+m), p, s, 1n+q, loc0(h, w, 1n+m)), Tk.imm(h, Tn.Wn(1n), Args(w, 1n+m)), one.is(1n+q, False{}, Tn.fits.pow(1n+q, le), size.one(q)),
        half(e, n, x, fine, h, live, 1n+m, em, v, Tr.first(t), Tr.second(t), Equal.trans(Fl.Val, v, W.Tr.val(t), W.Node(Tr.first(t), Tr.second(t)), ev, tr.node(q, t, ist)), good, w, holds, ih))

def flat.of(m: Nat, +e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +em: {Nat.add(e, m) == 31n : Nat}, +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +p: Nat, +s: Nat, +k: Nat, +le: Gc.Le(k, 31n),
  +holds: Ss.Here.holds(h, Re.Tree.of(v), Nt.Wd.arr{p, s, k}), +t: W.Tr, +ist: Ss.T(W.Tr.is(k, t)), +ev: {v == W.Tr.val(t) : Fl.Val}, ih: Before(e, x, h, m)) -> G(x, h, e, m, v, Nt.Wd.arr{p, s, k}, n, Flat.code()):
  match m:
    case 0n:
      flat.first(e, n, x, h, v, p, s, k, le, (%Equal.sym(Fl.Val, v, W.Tr.val(t), ev) : {Fl.Val.depth(_) == Some{k} : Maybe<&2, Nat>}; Tv.depth(k, t, ist)))
    case 1n+(+q):
      +w = {Nt.Wd.arr{p, s, k} : Nt.Wd}
      Tk.two(r => Said(e, 1n+q, Fl.Val.depth(v), h, n, r), x, n, False{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(1n), Rt.One(), Nt.Ins.ret{Sl.Exp.count(Rt.L(0n))}, Rt.If.rel(Nt.Rel.eq{}, Sl.Exp.count(Rt.L(0n)), Rt.One(), Nt.Ins.ret{Rt.L(1n)}, Next.code()), Args(w, 1n+q), h, Tn.Wn(W.Size(1n+q)), Tn.Wn(1n),
        loc1(h, w, 1n+q), Tk.imm(h, Tn.Wn(1n), Args(w, 1n+q)), one.no(q, Tn.fits.pow(1n+q, m.le(e, 1n+q, em))),
        flat.more(k, e, n, x, fine, h, live, q, em, v, good, p, s, le, holds, t, ist, ev, ih))

def flat(+e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == 31n : Nat}, +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), f: Tv.Flat(x, h, v, w), ih: Before(e, x, h, m)) -> G(x, h, e, m, v, w, n, Code()):
  match f:
    case Tuple{+ds, Tuple{_, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{_, Tuple{_, Tuple{+deep, Tuple{_, Tuple{+ea, Tuple{+ist, _}}}}}}}}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{p, s, k}, ew) : G(x, h, e, m, v, _, n, Code())
      Tk.one(r => Said(e, m, Fl.Val.depth(v), h, n, r), x, n, True{}, Nt.Test.arr{}, Rt.L(0n), Flat.code(), Cell.code(), Args(Nt.Wd.arr{p, s, k}, m), h, Nt.Wd.arr{p, s, k}, loc0(h, Nt.Wd.arr{p, s, k}, m), {==},
        flat.of(m, e, n, x, fine, h, live, em, v, good, p, s, k, Tv.deep.lt(k, deep), (%ew : Ss.Here.holds(h, Re.Tree.of(v), _); holds), t, ist, ea, ih))

def view(+e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == 31n : Nat}, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), i: Tv.View(x, h, v, w), ih: Before(e, x, h, m)) -> G(x, h, e, m, v, w, n, Code()):
  match i:
    case Inl{+deep}:
      cell(e, n, x, fine, h, live, m, em, v, good, w, holds, deep, Tk.kind(h, v, w, term, good, deep, holds), ih)
    case Inr{f}:
      flat(e, n, x, fine, h, live, m, em, v, good, w, holds, f, ih)

def step(+e: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == 31n : Nat}, +v: Fl.Val, f: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), ih: Before(e, x, h, m)) -> Says(x, h, e, m, v, w, n):
  match f:
    case Tuple{+term, +good}:
      Tk.fun(r => Said(e, m, Fl.Val.depth(v), h, n, r), x, n, Sl.Rt.tree.size(), 2n, Code(), Args(w, m), h, Tk.size.found(x), {==}, view(e, n, x, fine, h, live, m, em, v, term, good, w, holds, Tv.view(x, h, live, v, term, good, w, holds), ih))

def walk(e: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +m: Nat, +em: {Nat.add(e, m) == 31n : Nat}, +v: Fl.Val, +w: Nt.Wd, +n: Nat, f: Tk.Fine(v), +holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> Says(x, h, e, m, v, w, n):
  match e:
    case 0n:
      step(0n, n, x, fine, h, live, m, em, v, f, w, holds, Unit{})
    case 1n+(+p):
      step(1n+p, n, x, fine, h, live, m, em, v, f, w, holds, v2 => w2 => n2 => f2 => h2 => walk(p, x, fine, h, live, 1n+m, Equal.trans(Nat, Nat.add(p, 1n+m), 1n+Nat.add(p, m), 31n, K.add.succ(p, m), em), v2, w2, n2, f2, h2))

def up.zero(d: Maybe<&2, Nat>) -> {Up(0n, d) == d : Maybe<&2, Nat>}:
  match d:
    case Some{_}:
      {==}
    case None{}:
      {==}

def last(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +n: Nat, -r: Nt.Res, s: Said(31n, 0n, Fl.Val.depth(v), h, n, r)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), {r == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res}):
  match s:
    case Inl{Tuple{g, l}}:
      Inl{(g, K.lt.le.lt(n, 32n, Ss.Helper.steps(x), l, K.le.add(32n, Nat.add(32n, Ss.Far(x)))))}
    case Inr{g}:
      Inr{(%up.zero(Fl.Val.depth(v)) : {r == Nt.Res.ret{Ts.Size.wd(Fl.Size.of(_)), Ss.Here.state(h)} : Nt.Res}; g)}

def Ts.size(x, fine, h, live, v, term, good, w, holds, n):
  last(x, h, v, n, Ss.Helper.run(x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h), walk(31n, x, fine, h, live, 0n, {==}, v, w, n, (term, good), holds))
