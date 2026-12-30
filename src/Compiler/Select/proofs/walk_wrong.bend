# selection: the array functions with values of no term
# ======================================================
#
# A list of values that stands where one value must be is wrong in Flow, where the function looks
# at it.

import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ../../Flow/proofs/view.bend as Fv

def Wrong(+bs: List<&2, Fl.Block>, +t: Fl.Step) -> Data:
  Hp.Ex(Nat, m => {Fl.State.run(m, bs, t) == Fl.Step.wrong{} : Fl.Step})

def wrong.run(+j: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +u: Fl.Step, e: {Fl.State.run(j, bs, t) == u : Fl.Step}, w: Wrong(bs, u)) -> Wrong(bs, t):
  match w:
    case Tuple{+m, f}:
      (Nat.add(j, m), Equal.trans(Fl.Step, Fl.State.run(Nat.add(j, m), bs, t), Fl.State.run(m, bs, Fl.State.run(j, bs, t)), Fl.Step.wrong{}, Wf.run.add(j, m, bs, t), (%Equal.sym(Fl.Step, Fl.State.run(j, bs, t), u, e) : {Fl.State.run(m, bs, _) == Fl.Step.wrong{} : Fl.Step}; f)))

def E1(+a: Fl.Val, rest: Fl.Val) -> Fl.Val:
  Fl.Val.con{a, rest}

def No(+v: Fl.Val) -> Data:
  {Fl.Val.is_term(v) == False{} : Bool}

def None.num(+v: Fl.Val) -> Data:
  {Fl.Val.number(v) == None{} : Maybe<&2, Nt.Number>}

def no.wrong(v: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, -st: Fl.Val -> Fl.Step, h1: No(v),
  ho: @+a: List<&2, Word(8n)> -> {Fl.State.run(k, bs, st(Fl.Val.odd{a})) == Fl.Step.wrong{} : Fl.Step},
  hn: {Fl.State.run(k, bs, st(Fl.Val.nil{})) == Fl.Step.wrong{} : Fl.Step},
  hc: @+a: Fl.Val -> @+b: Fl.Val -> {Fl.State.run(k, bs, st(Fl.Val.con{a, b})) == Fl.Step.wrong{} : Fl.Step}) -> Wrong(bs, st(v)):
  (k, Fv.val.nonterm.elim(v, u => {Fl.State.run(k, bs, st(u)) == Fl.Step.wrong{} : Fl.Step}, h1, ho, hn, hc))

def nonnum.wrong(v: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, -st: Fl.Val -> Fl.Step, h1: None.num(v),
  e: {Fv.val.mask_num(Fl.Step, u => Fl.State.run(k, bs, st(u)), _ => Fl.Step.wrong{}) == Fv.val.def_f(Fl.Step, _ => Fl.Step.wrong{}) : Fl.Val -> Fl.Step}) -> Wrong(bs, st(v)):
  (k, Fv.val.nonnum.f(Fl.Step, v, u => Fl.State.run(k, bs, st(u)), _ => Fl.Step.wrong{}, _ => r => {r == Fl.Step.wrong{} : Fl.Step}, h1, _ => {==}, e))

# Each value
# ----------

def get.array(a: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(a)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(a, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}):
  no.wrong(a, 1n, bs, u => Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(u, E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def get.flag(z: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(z)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(z, Fl.Val.nil{}))))), fs}}):
  no.wrong(z, 5n, bs, u => Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(u, Fl.Val.nil{}))))), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def get.count(b: Bool, n: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +i: Fl.Val, +fs: List<&2, Fl.Frame>, h1: None.num(n)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(Fl.Val.bool(b), Fl.Val.nil{}))))), fs}}):
  match b:
    case True{}:
      nonnum.wrong(n, 8n, bs, u => Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(u, E1(i, E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}, h1, {==})
    case False{}:
      nonnum.wrong(n, 8n, bs, u => Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(u, E1(i, E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}, h1, {==})

def get.place(b: Bool, i: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: U32, +fs: List<&2, Fl.Frame>, h1: None.num(i)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(i, E1(Fl.Val.bool(b), Fl.Val.nil{}))))), fs}}):
  match b:
    case True{}:
      nonnum.wrong(i, 9n, bs, u => Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(u, E1(Fl.Val.bool(True{}), Fl.Val.nil{}))))), fs}}, h1, {==})
    case False{}:
      nonnum.wrong(i, 9n, bs, u => Fl.Step.next{Fl.State{Sl.Code.get(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(u, E1(Fl.Val.bool(False{}), Fl.Val.nil{}))))), fs}}, h1, {==})

def set.array(a: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +z: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(a)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(a, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}):
  no.wrong(a, 1n, bs, u => Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(u, E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def set.flag(z: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: Fl.Val, +i: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(z)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(z, Fl.Val.nil{})))))), fs}}):
  no.wrong(z, 5n, bs, u => Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(u, Fl.Val.nil{})))))), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def set.count(b: Bool, n: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +i: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: None.num(n)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(n, E1(i, E1(v, E1(Fl.Val.bool(b), Fl.Val.nil{})))))), fs}}):
  match b:
    case True{}:
      nonnum.wrong(n, 8n, bs, u => Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(u, E1(i, E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}, h1, {==})
    case False{}:
      nonnum.wrong(n, 8n, bs, u => Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(u, E1(i, E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}, h1, {==})

def set.place(b: Bool, i: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +x: Fl.Val, +y: Fl.Val, +ty: Fl.Val, +n: U32, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: None.num(i)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(i, E1(v, E1(Fl.Val.bool(b), Fl.Val.nil{})))))), fs}}):
  match b:
    case True{}:
      nonnum.wrong(i, 9n, bs, u => Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(u, E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}, h1, {==})
    case False{}:
      nonnum.wrong(i, 9n, bs, u => Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Node(x, y), E1(Fl.Val.u32{n}, E1(u, E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}, h1, {==})

def size.array(a: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(a)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(a, Fl.Val.nil{})), fs}}):
  no.wrong(a, 1n, bs, u => Fl.Step.next{Fl.State{Sl.Code.size(h, l), E1(ty, E1(u, Fl.Val.nil{})), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def new.count(n: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: None.num(n)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(n, E1(v, Fl.Val.nil{}))), fs}}):
  nonnum.wrong(n, 1n, bs, u => Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(u, E1(v, Fl.Val.nil{}))), fs}}, h1, {==})

def new.zero(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(v, Fl.Val.nil{}))), fs}}):
  no.wrong(v, 2n, bs, u => Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{0n}, E1(u, Fl.Val.nil{}))), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def new.more(v: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +p: Nat, +fs: List<&2, Fl.Frame>, h1: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(v, Fl.Val.nil{}))), fs}}):
  no.wrong(v, 2n, bs, u => Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{1n+p}, E1(u, Fl.Val.nil{}))), fs}}, h1, _ => {==}, {==}, _ => _ => {==})

def new.value(+n: Nat, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h1: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), E1(ty, E1(Fl.Val.nat{n}, E1(v, Fl.Val.nil{}))), fs}}):
  match n:
    case 0n:
      new.zero(v, bs, h, l, r, ty, fs, h1)
    case 1n+(+p):
      new.more(v, bs, h, l, r, ty, p, fs, h1)

# The value to put
# ----------------

def put.go(b: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +p: Nat, +x: Lf.Leaf<Fl.Val>, +y: Lf.Leaf<Fl.Val>, +i: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +lt: Wf.Lt(i, W.Size(1n+p)), +f: W.Fits(W.Size(1n+p)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +e: {Nat.is_lt(i, W.Size(p)) == b : Bool},
  low: Wf.Lt(i, W.Size(p)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(x), E1(W.Num(W.Size(p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(Wf.is.low(i, p)), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}), high: Wf.Lt(Nat.sub(i, W.Size(p)), W.Size(p)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(y), E1(W.Num(W.Size(p)), E1(W.Num(Nat.sub(i, W.Size(p))), E1(v, E1(Fl.Val.bool(Wf.is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}}})) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(b), Fl.Val.nil{})))))), fs}}):
  match b:
    case True{}:
      +l1 = {K.lt.le(i, W.Size(p), e) : Wf.Lt(i, W.Size(p))}
      wrong.run(10n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(True{}), Fl.Val.nil{})))))), fs}}, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(x), E1(W.Num(W.Size(p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(Wf.is.low(i, p)), Fl.Val.nil{})))))), Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}}}, Wf.set.low.n(bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, p, i, v, fs, find, f, Wf.fits.half(p, f), Wf.fits.lt(i, W.Size(1n+p), lt, f)), low(l1))
    case False{}:
      +l2 = {K.lt.not(i, W.Size(p), e) : W.T(Nat.is_le(W.Size(p), i))}
      +l3 = {Wf.rest.lt(i, W.Size(p), l2, lt) : Wf.Lt(Nat.sub(i, W.Size(p)), W.Size(p))}
      wrong.run(12n, bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(False{}), Fl.Val.nil{})))))), fs}}, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(y), E1(W.Num(W.Size(p)), E1(W.Num(Nat.sub(i, W.Size(p))), E1(v, E1(Fl.Val.bool(Wf.is.low(Nat.sub(i, W.Size(p)), p)), Fl.Val.nil{})))))), Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}}}, Wf.set.high.n(bs, h, l, r, W.Tr.val(x), W.Tr.val(y), ty, p, i, v, fs, find, f, Wf.fits.half(p, f), Wf.fits.lt(i, W.Size(1n+p), lt, f), l2, Wf.fits.lt(Nat.sub(i, W.Size(p)), W.Size(p), l3, Wf.fits.half(p, f))), high(l3))

# LAW: an array gets no value of no term
def put(k: Nat, t: Lf.Leaf<Fl.Val>, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +r: Nt.Fn, +i: Nat, +v: Fl.Val, +ty: Fl.Val, +fs: List<&2, Fl.Frame>, +ist: W.T(W.Tr.is(k, t)), +lt: Wf.Lt(i, W.Size(k)), +f: W.Fits(W.Size(k)), +find: Wf.Is.at(bs, h, Fl.Way.run{}, 6n, Sl.Code.set(h, l, r)), +no: No(v)) -> Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(t), E1(W.Num(W.Size(k)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(Wf.is.low(i, k)), Fl.Val.nil{})))))), fs}}):
  match k t:
    case 0n Lf.Leaf.one{+e}:
      (3n, Wf.set.leaf.wrong(bs, h, l, r, e, ty, W.Num(W.Size(0n)), W.Num(i), v, Fl.Val.bool(Wf.is.low(i, 0n)), fs, no))
    case 1n+(+p) Lf.Leaf.two{+x, +y}:
      %Equal.sym(Bool, Wf.is.low(i, 1n+p), Nat.is_lt(i, W.Size(p)), Wf.z.eq(i, p)) : Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(_), Fl.Val.nil{})))))), fs}})
      put.go(Nat.is_lt(i, W.Size(p)), bs, h, l, r, p, x, y, i, v, ty, fs, lt, f, find, {==},
        lt2 => put(p, x, bs, h, l, r, i, v, ty, Con{Fl.Frame{l, E1(W.Tr.val(y), E1(ty, Fl.Val.nil{}))}, fs}, K.and.l(W.Tr.is(p, x), W.Tr.is(p, y), ist), lt2, Wf.fits.half(p, f), find, no),
        lt2 => put(p, y, bs, h, l, r, Nat.sub(i, W.Size(p)), v, ty, Con{Fl.Frame{r, E1(W.Tr.val(x), E1(ty, Fl.Val.nil{}))}, fs}, K.and.r(W.Tr.is(p, x), W.Tr.is(p, y), ist), lt2, Wf.fits.half(p, f), find, no))
    case 0n Lf.Leaf.two{+x, +y}:
      K.ff(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.two{x, y}), E1(W.Num(W.Size(0n)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(Wf.is.low(i, 0n)), Fl.Val.nil{})))))), fs}}), ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff(Wrong(bs, Fl.Step.next{Fl.State{Sl.Code.set(h, l, r), E1(ty, E1(W.Tr.val(Lf.Leaf.one{e}), E1(W.Num(W.Size(1n+p)), E1(W.Num(i), E1(v, E1(Fl.Val.bool(Wf.is.low(i, 1n+p)), Fl.Val.nil{})))))), fs}}), ist)
