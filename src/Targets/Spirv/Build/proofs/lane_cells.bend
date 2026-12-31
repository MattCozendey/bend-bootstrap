# The cells of the next call are the old ones
# ===========================================
#
# FACT cells: Same.cells of lanes_block.bend, from what the start of a function (lane_enter.bend), its body with the mark (own_heap.bend) and lane_frames.bend say. FACT start: the words of a call hold their trees with the mark.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/proofs/view.bend as Vf
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ../../../../Compiler/Runtime/proofs/lane_marked.bend as Mk
import ../../../../Compiler/Runtime/proofs/lane_marked_own.bend as Mw
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/own/frames_good.bend as Sg
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lane_enter.bend as En
import ./lane_frames.bend as Fr
import ./lane_roots.bend as Rs
import ./lane_tight.bend as Ti

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Blks() -> Data:
  List<&2, A.Blk>

def Fms() -> Data:
  List<&2, Fl.Frame>

# The words of a call
# -------------------

# behind the frames there is one word more when the argument is dead
def Tail(b: Bool) -> Gc.Tree:
  match b:
    case True{}:
      Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.nil{}}, Gc.Tree.nil{}}
    case False{}:
      Gc.Tree.nil{}

def Block.xs(w: Fl.Way, +f: Nt.Fn, vs: Fl.Val) -> Gc.Tree:
  match w vs:
    case Fl.Way.run{} vs0:
      Re.Val.tree(vs0, True{})
    case Fl.Way.exp{} vs0:
      Gc.Tree.con{Re.Tree.of(Fl.Val.exp{f, vs0}), Gc.Tree.nil{}}
    case Fl.Way.fun{_} Fl.Val.con{x, cs}:
      Gc.Tree.con{Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(x), Gc.Tree.nil{}}}
    case Fl.Way.frame{} Fl.Val.con{v, _}:
      Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}
    case _ _:
      Gc.Tree.nil{}

# the trees before those of the frames
def Xs(c: Ss.Call) -> Gc.Tree:
  match c:
    case Ss.Call.done{v}:
      Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}
    case Ss.Call.block{+f, w, vs, _}:
      Block.xs(w, f, vs)
    case Ss.Call.eval{v, _}:
      Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}
    case Ss.Call.apply{_, f, p, _}:
      Gc.Tree.con{Re.Tree.of(f), Gc.Tree.con{Re.Tree.of(p), Gc.Tree.nil{}}}
    case Ss.Call.call{_, q, f, x, _}:
      Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.lab{q}}, Gc.Tree.con{Re.Tree.of(f), Gc.Tree.con{Re.Tree.of(x), Gc.Tree.nil{}}}}

def Way.flag(w: Fl.Way) -> Bool:
  match w:
    case Fl.Way.fun{d}:
      d
    case _:
      False{}

def Flag(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.block{_, w, _, _}:
      Way.flag(w)
    case _:
      False{}

def Frames(+c: Ss.Call) -> Gc.Tree:
  Re.Frames.tree(S.Call.frames(c))

def All(+c: Ss.Call) -> Gc.Tree:
  Re.Trees.append(Xs(c), Gc.Tree.con{Frames(c), Tail(Flag(c))})

def fun.eq(d: Bool, +f: Nt.Fn, +x: Fl.Val, +cs: Fl.Val, +fs: Fms()) -> {Re.Block.trees(Fl.Way.fun{d}, f, Fl.Val.con{x, cs}, fs) == All(Ss.Call.block{f, Fl.Way.fun{d}, Fl.Val.con{x, cs}, fs}) : Gc.Tree}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def block.eq(w: Fl.Way, vs: Fl.Val, +f: Nt.Fn, +fs: Fms(), suits: Ss.T(Ss.Way.suits(w, vs))) -> {Re.Block.trees(w, f, vs, fs) == All(Ss.Call.block{f, w, vs, fs}) : Gc.Tree}:
  match w vs:
    case Fl.Way.run{} +vs0:
      {==}
    case Fl.Way.exp{} +vs0:
      {==}
    case Fl.Way.fun{+d} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.fun{d}, u), u => {Re.Block.trees(Fl.Way.fun{d}, f, u, fs) == All(Ss.Call.block{f, Fl.Way.fun{d}, u, fs}) : Gc.Tree}, suits, {==}, +u => +cs => _ => fun.eq(d, f, u, cs, fs))
    case Fl.Way.frame{} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.frame{}, u), u => {Re.Block.trees(Fl.Way.frame{}, f, u, fs) == All(Ss.Call.block{f, Fl.Way.frame{}, u, fs}) : Gc.Tree}, suits, {==}, +u => +cs => _ => {==})

def suits.of(+w: Fl.Way, +vs: Fl.Val, +fs: Fms(), g: Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs))) -> Ss.T(Ss.Way.suits(w, vs)):
  K.and.l(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), g))

# LEMMA: the trees of a call are values, its frames, and that word
def all.eq(c: Ss.Call, g: Ss.T(Ss.Call.is_good(c))) -> {Ss.Call.trees(c) == All(c) : Gc.Tree}:
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.eq(w, vs, f, fs, suits.of(w, vs, fs, g))
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def block.free(w: Fl.Way, +f: Nt.Fn, vs: Fl.Val, suits: Ss.T(Ss.Way.suits(w, vs))) -> Fr.Free(Block.xs(w, f, vs)):
  match w vs:
    case Fl.Way.run{} +vs0:
      Fr.value(vs0, True{})
    case Fl.Way.exp{} +vs0:
      (Fr.value(Fl.Val.exp{f, vs0}, False{}), Unit{})
    case Fl.Way.fun{+d} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.fun{d}, u), u => Fr.Free(Block.xs(Fl.Way.fun{d}, f, u)), suits, {==}, +u => +cs => _ => (Fr.value(Fl.Val.fun{f, cs}, False{}), (Fr.value(u, False{}), Unit{})))
    case Fl.Way.frame{} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.frame{}, u), u => Fr.Free(Block.xs(Fl.Way.frame{}, f, u)), suits, {==}, +u => +cs => _ => (Fr.value(u, False{}), Unit{}))

def xs.free(c: Ss.Call, g: Ss.T(Ss.Call.is_good(c))) -> Fr.Free(Xs(c)):
  match c:
    case Ss.Call.done{+v}:
      (Fr.value(v, False{}), Unit{})
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.free(w, f, vs, suits.of(w, vs, fs, g))
    case Ss.Call.eval{+v, _}:
      (Fr.value(v, False{}), Unit{})
    case Ss.Call.apply{_, +f, +p, _}:
      (Fr.value(f, False{}), (Fr.value(p, False{}), Unit{}))
    case Ss.Call.call{_, _, +f, +x, _}:
      (Unit{}, (Fr.value(f, False{}), (Fr.value(x, False{}), Unit{})))

# the word behind those of the trees xs
def At(xs: Gc.Tree, ws: Words()) -> Nt.Wd:
  match xs ws:
    case Gc.Tree.con{_, rest} Con{_, more}:
      At(rest, more)
    case _ Con{w, _}:
      w
    case _ _:
      Nt.Wd.none{}

def Pick(b: Bool, ws: Words(), +v: Nt.Wd) -> Nt.Wd:
  match b:
    case True{}:
      N.Words.near(ws, v)
    case False{}:
      N.Words.last(ws, v)

def fun.word(d: Bool, +f: Nt.Fn, +vs: Fl.Val, +fs: Fms(), +ws: Words()) -> {N.Call.word(Ss.Call.block{f, Fl.Way.fun{d}, vs, fs}, ws) == Pick(d, ws, Nt.Wd.none{}) : Nt.Wd}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def block.word(w: Fl.Way, +f: Nt.Fn, +vs: Fl.Val, +fs: Fms(), +ws: Words()) -> {N.Call.word(Ss.Call.block{f, w, vs, fs}, ws) == Pick(Way.flag(w), ws, Nt.Wd.none{}) : Nt.Wd}:
  match w:
    case Fl.Way.run{}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.fun{+d}:
      fun.word(d, f, vs, fs, ws)
    case Fl.Way.frame{}:
      {==}

def word.eq(c: Ss.Call, +ws: Words()) -> {N.Call.word(c, ws) == Pick(Flag(c), ws, Nt.Wd.none{}) : Nt.Wd}:
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.word(w, f, vs, fs, ws)
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def is_zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def no.zero(-X: Data, +n: Nat, e: {1n+n == 0n : Nat}) -> X:
  K.ff(X, Equal.cong(Nat, Bool, is_zero, 1n+n, 0n, e))

def zero.no(-X: Data, +n: Nat, e: {0n == 1n+n : Nat}) -> X:
  K.ft(X, Equal.cong(Nat, Bool, is_zero, 0n, 1n+n, e))

def less(+a: Nat, +b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, pred, 1n+a, 1n+b, e)

def is_con(xs: Gc.Tree) -> Bool:
  match xs:
    case Gc.Tree.con{_, _}:
      True{}
    case _:
      False{}

def at.here(xs: Gc.Tree, +w: Nt.Wd, +more: Words(), h: {is_con(xs) == False{} : Bool}) -> {At(xs, Con{w, more}) == w : Nt.Wd}:
  match xs:
    case Gc.Tree.nil{}:
      {==}
    case Gc.Tree.leaf{_}:
      {==}
    case Gc.Tree.cell{_, _, _}:
      {==}
    case Gc.Tree.con{+x, +rest}:
      K.ft({At(Gc.Tree.con{x, rest}, Con{w, more}) == w : Nt.Wd}, h)

def base.near(ws: Words(), +v: Nt.Wd, +xs: Gc.Tree, +hx: {is_con(xs) == False{} : Bool}, len: {List.length(&2, Nt.Wd, ws) == 2n : Nat}) -> {N.Words.near(ws, v) == At(xs, ws) : Nt.Wd}:
  match ws len:
    case Con{+w, Con{+u, Nil{}}} _:
      Equal.sym(Nt.Wd, At(xs, Con{w, Con{u, Nil{}}}), w, at.here(xs, w, Con{u, Nil{}}, hx))
    case Nil{} e:
      zero.no({N.Words.near(Nil{}, v) == At(xs, Nil{}) : Nt.Wd}, 1n, e)
    case Con{+w, Nil{}} e:
      zero.no({N.Words.near(Con{w, Nil{}}, v) == At(xs, Con{w, Nil{}}) : Nt.Wd}, 0n, less(0n, 1n, e))
    case Con{+w, Con{+u, Con{+x, +more}}} e:
      no.zero({N.Words.near(Con{w, Con{u, Con{x, more}}}, v) == At(xs, Con{w, Con{u, Con{x, more}}}) : Nt.Wd}, List.length(&2, Nt.Wd, more), less(1n+List.length(&2, Nt.Wd, more), 0n, less(2n+List.length(&2, Nt.Wd, more), 1n, e)))

def base.last(ws: Words(), +v: Nt.Wd, +xs: Gc.Tree, +hx: {is_con(xs) == False{} : Bool}, len: {List.length(&2, Nt.Wd, ws) == 1n : Nat}) -> {N.Words.last(ws, v) == At(xs, ws) : Nt.Wd}:
  match ws len:
    case Con{+w, Nil{}} _:
      Equal.sym(Nt.Wd, At(xs, Con{w, Nil{}}), w, at.here(xs, w, Nil{}, hx))
    case Nil{} e:
      zero.no({N.Words.last(Nil{}, v) == At(xs, Nil{}) : Nt.Wd}, 0n, e)
    case Con{+w, Con{+u, +more}} e:
      no.zero({N.Words.last(Con{w, Con{u, more}}, v) == At(xs, Con{w, Con{u, more}}) : Nt.Wd}, List.length(&2, Nt.Wd, more), less(1n+List.length(&2, Nt.Wd, more), 0n, e))

def base(b: Bool, +ws: Words(), +v: Nt.Wd, +xs: Gc.Tree, +hx: {is_con(xs) == False{} : Bool}, +f: Gc.Tree, len: {List.length(&2, Nt.Wd, ws) == 1n+Gc.Tree.count(Tail(b)) : Nat}) -> {Pick(b, ws, v) == At(xs, ws) : Nt.Wd}:
  match b:
    case True{}:
      base.near(ws, v, xs, hx, len)
    case False{}:
      base.last(ws, v, xs, hx, len)

def zero.count(xs: Gc.Tree, +ys: Gc.Tree, -X: Data, +f: Gc.Tree, e: {0n == Gc.Tree.count(Re.Trees.append(xs, Gc.Tree.con{f, Tail(True{})})) : Nat}) -> X:
  match xs e:
    case Gc.Tree.con{_, +rest} e0:
      zero.no(X, Gc.Tree.count(Re.Trees.append(rest, Gc.Tree.con{f, Tail(True{})})), e0)
    case Gc.Tree.nil{} e0:
      zero.no(X, 1n, e0)
    case Gc.Tree.leaf{_} e0:
      zero.no(X, 1n, e0)
    case Gc.Tree.cell{_, _, _} e0:
      zero.no(X, 1n, e0)

def pick.step(b: Bool, +w: Nt.Wd, more: Words(), +v: Nt.Wd, +rest: Gc.Tree, +f: Gc.Tree, l: {List.length(&2, Nt.Wd, more) == Gc.Tree.count(Re.Trees.append(rest, Gc.Tree.con{f, Tail(b)})) : Nat}) -> {Pick(b, Con{w, more}, v) == Pick(b, more, w) : Nt.Wd}:
  match b more l:
    case False{} _ _:
      {==}
    case True{} Con{_, _} _:
      {==}
    case True{} Nil{} e:
      zero.count(rest, Gc.Tree.con{f, Tail(True{})}, {Pick(True{}, Con{w, Nil{}}, v) == Pick(True{}, Nil{}, w) : Nt.Wd}, f, e)

# the word that Call.word takes stands behind those of the values
def pick(xs: Gc.Tree, +b: Bool, +f: Gc.Tree, ws: Words(), +v: Nt.Wd, +len: {List.length(&2, Nt.Wd, ws) == Gc.Tree.count(Re.Trees.append(xs, Gc.Tree.con{f, Tail(b)})) : Nat}) -> {Pick(b, ws, v) == At(xs, ws) : Nt.Wd}:
  match xs ws:
    case Gc.Tree.nil{} +ws0:
      base(b, ws0, v, Gc.Tree.nil{}, {==}, f, len)
    case Gc.Tree.leaf{+x} +ws0:
      base(b, ws0, v, Gc.Tree.leaf{x}, {==}, f, len)
    case Gc.Tree.cell{+t, +d, +ys} +ws0:
      base(b, ws0, v, Gc.Tree.cell{t, d, ys}, {==}, f, len)
    case Gc.Tree.con{+x, +rest} Nil{}:
      zero.no({Pick(b, Nil{}, v) == At(Gc.Tree.con{x, rest}, Nil{}) : Nt.Wd}, Gc.Tree.count(Re.Trees.append(rest, Gc.Tree.con{f, Tail(b)})), len)
    case Gc.Tree.con{+x, +rest} Con{+w, +more}:
      +l = {less(List.length(&2, Nt.Wd, more), Gc.Tree.count(Re.Trees.append(rest, Gc.Tree.con{f, Tail(b)})), len) : {List.length(&2, Nt.Wd, more) == Gc.Tree.count(Re.Trees.append(rest, Gc.Tree.con{f, Tail(b)})) : Nat}}
      Equal.trans(Nt.Wd, Pick(b, Con{w, more}, v), Pick(b, more, w), At(rest, more), pick.step(b, w, more, v, rest, f, l), pick(rest, b, f, more, w, l))

# LEMMA
def word.at(+c: Ss.Call, +ws: Words(), +len: {List.length(&2, Nt.Wd, ws) == Gc.Tree.count(All(c)) : Nat}) -> {N.Call.word(c, ws) == At(Xs(c), ws) : Nt.Wd}:
  Equal.trans(Nt.Wd, N.Call.word(c, ws), Pick(Flag(c), ws, Nt.Wd.none{}), At(Xs(c), ws), word.eq(c, ws), pick(Xs(c), Flag(c), Frames(c), ws, Nt.Wd.none{}, len))

# The words hold them
# -------------------

# F is a chain of n frames, and w is its word
def Chained(+n: Nat, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Gc.Tree, y => Gc.And(Fr.Chain(n, y), Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w})))

def chained(+fs: Fms(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, h: Lo.Holds(Re.Frames.tree(fs), m, new, old, ks, w)) -> Chained(Bl.Len(fs), m, new, old, ks, w):
  match h:
    case Inl{p}:
      (Re.Frames.tree(fs), (Fr.chain.rep(fs, Nil{}, Re.Frames.tree(fs), Ah.rep.refl(Nil{}, Re.Frames.tree(fs))), p))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+y, Tuple{r, p}}}}}:
      (y, (Fr.chain.rep(fs, ds, y, r), p))

# the word behind those of the values holds the tree f
def last.lo(xs: Gc.Tree, +f: Gc.Tree, +t: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), ws: Words(), h: Lo.Holds.all(Re.Trees.append(xs, Gc.Tree.con{f, t}), m, new, old, ks, ws)) -> Lo.Holds(f, m, new, old, ks, At(xs, ws)):
  match xs ws h:
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{_, b}:
      last.lo(rest, f, t, m, new, old, ks, more, b)
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.nil{} Con{+w, +more} Tuple{a, _}:
      a
    case Gc.Tree.nil{} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Con{+w, +more} Tuple{a, _}:
      a
    case Gc.Tree.leaf{_} Nil{} e:
      match e:
    case Gc.Tree.cell{_, _, _} Con{+w, +more} Tuple{a, _}:
      a
    case Gc.Tree.cell{_, _, _} Nil{} e:
      match e:

def last.mw(xs: Gc.Tree, +f: Gc.Tree, +t: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, ws: Words(), h: Mw.Holds.all(Re.Trees.append(xs, Gc.Tree.con{f, t}), m, new, old, ks, dp, wb, ws)) -> Mw.Holds(f, m, new, old, ks, dp, wb, At(xs, ws)):
  match xs ws h:
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{_, b}:
      last.mw(rest, f, t, m, new, old, ks, dp, wb, more, b)
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.nil{} Con{+w, +more} Tuple{a, _}:
      a
    case Gc.Tree.nil{} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Con{+w, +more} Tuple{a, _}:
      a
    case Gc.Tree.leaf{_} Nil{} e:
      match e:
    case Gc.Tree.cell{_, _, _} Con{+w, +more} Tuple{a, _}:
      a
    case Gc.Tree.cell{_, _, _} Nil{} e:
      match e:

# The start
# ---------

# a word of a value has no mark
def free.one(+z: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, +z0: Fr.Free(z), h: Lo.Holds(z, m, new, old, ks, w)) -> Mw.Holds(z, m, new, old, ks, dp, wb, w):
  match h:
    case Inl{p}:
      Inl{(p, Fr.free.at(z, dp, wb, m, Gc.At.word{w}, z0))}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{+r, p}}}}}:
      Inr{(ds, (dir, (y, (r, (p, Fr.free.at(y, dp, wb, m, Gc.At.word{w}, Fr.free.rep(ds, z, y, r, z0)))))))}

# the word of the frames has it at the word that waits, after j frames
def frames.one(+j: Nat, +fs: Fms(), +dp: Nat, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, +e: {Bl.Len(fs) == Nat.add(j, dp) : Nat}, h: Lo.Holds(Re.Frames.tree(fs), m, new, old, ks, w)) -> Mw.Holds(Re.Frames.tree(fs), m, new, old, ks, dp, N.Frame.down(j, m, w), w):
  match h:
    case Inl{+p}:
      Inl{(p, Fr.start(j, Re.Frames.tree(fs), dp, m, new, old, ks, w, p, (%e : Fr.Chain(_, Re.Frames.tree(fs)); Fr.chain.rep(fs, Nil{}, Re.Frames.tree(fs), Ah.rep.refl(Nil{}, Re.Frames.tree(fs))))))}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{+r, +p}}}}}:
      Inr{(ds, (dir, (y, (r, (p, Fr.start(j, y, dp, m, new, old, ks, w, p, (%e : Fr.Chain(_, y); Fr.chain.rep(fs, ds, y, r))))))))}

def tail.mark(b: Bool, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, ws: Words(), h: Lo.Holds.all(Tail(b), m, new, old, ks, ws)) -> Mw.Holds.all(Tail(b), m, new, old, ks, dp, wb, ws):
  match b ws h:
    case False{} Nil{} _:
      Unit{}
    case False{} Con{_, _} e:
      match e:
    case True{} Con{+w, Nil{}} Tuple{a, _}:
      (free.one(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, ks, dp, wb, w, Unit{}, a), Unit{})
    case True{} Nil{} e:
      match e:
    case True{} Con{_, Con{_, _}} Tuple{_, e}:
      match e:

def start.all(xs: Gc.Tree, +b: Bool, +j: Nat, +fs: Fms(), +dp: Nat, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +v: Nt.Wd, ws: Words(), z: Fr.Free(xs), +e: {Bl.Len(fs) == Nat.add(j, dp) : Nat}, +ev: {At(xs, ws) == v : Nt.Wd}, h: Lo.Holds.all(Re.Trees.append(xs, Gc.Tree.con{Re.Frames.tree(fs), Tail(b)}), m, new, old, ks, ws)) ->
  Mw.Holds.all(Re.Trees.append(xs, Gc.Tree.con{Re.Frames.tree(fs), Tail(b)}), m, new, old, ks, dp, N.Frame.down(j, m, v), ws):
  match xs ws z ev h:
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{zx, zr} +e1 Tuple{a, c}:
      (free.one(x, m, new, old, ks, dp, N.Frame.down(j, m, v), w, zx, a), start.all(rest, b, j, fs, dp, m, new, old, ks, v, more, zr, e, e1, c))
    case Gc.Tree.con{_, _} Nil{} _ _ f:
      match f:
    case Gc.Tree.nil{} Con{+w, +more} _ +e1 Tuple{a, c}:
      ((%e1 : Mw.Holds(Re.Frames.tree(fs), m, new, old, ks, dp, N.Frame.down(j, m, _), w); frames.one(j, fs, dp, m, new, old, ks, w, e, a)), tail.mark(b, m, new, old, ks, dp, N.Frame.down(j, m, v), more, c))
    case Gc.Tree.nil{} Nil{} _ _ f:
      match f:
    case Gc.Tree.leaf{_} Con{+w, +more} _ +e1 Tuple{a, c}:
      ((%e1 : Mw.Holds(Re.Frames.tree(fs), m, new, old, ks, dp, N.Frame.down(j, m, _), w); frames.one(j, fs, dp, m, new, old, ks, w, e, a)), tail.mark(b, m, new, old, ks, dp, N.Frame.down(j, m, v), more, c))
    case Gc.Tree.leaf{_} Nil{} _ _ f:
      match f:
    case Gc.Tree.cell{_, _, _} Con{+w, +more} _ +e1 Tuple{a, c}:
      ((%e1 : Mw.Holds(Re.Frames.tree(fs), m, new, old, ks, dp, N.Frame.down(j, m, _), w); frames.one(j, fs, dp, m, new, old, ks, w, e, a)), tail.mark(b, m, new, old, ks, dp, N.Frame.down(j, m, v), more, c))
    case Gc.Tree.cell{_, _, _} Nil{} _ _ f:
      match f:

# How many frames wait
# --------------------

# a frame that gets its value is one more
def More(c: Ss.Call) -> Nat:
  match c:
    case Ss.Call.block{_, Fl.Way.frame{}, _, _}:
      1n
    case _:
      0n

def frame.len(+f: Nt.Fn, +vs: Fl.Val, +fs: Fms(), suits: Ss.T(Ss.Way.suits(Fl.Way.frame{}, vs))) -> {Bl.Len(S.Call.frames(Ss.Call.block{f, Fl.Way.frame{}, vs, fs})) == 1n+Bl.Len(fs) : Nat}:
  Vf.val.at(12n, vs, u => Ss.Way.suits(Fl.Way.frame{}, u), u => {Bl.Len(S.Call.frames(Ss.Call.block{f, Fl.Way.frame{}, u, fs})) == 1n+Bl.Len(fs) : Nat}, suits, {==}, +u => +cs => _ => {==})

def block.len(w: Fl.Way, +f: Nt.Fn, +vs: Fl.Val, +fs: Fms(), suits: Ss.T(Ss.Way.suits(w, vs))) -> {Bl.Len(S.Call.frames(Ss.Call.block{f, w, vs, fs})) == Nat.add(More(Ss.Call.block{f, w, vs, fs}), Bl.Len(fs)) : Nat}:
  match w:
    case Fl.Way.run{}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.fun{_}:
      {==}
    case Fl.Way.frame{}:
      frame.len(f, vs, fs, suits)

def len(c: Ss.Call, g: Ss.T(Ss.Call.is_good(c))) -> {Bl.Len(S.Call.frames(c)) == Nat.add(More(c), Bl.Len(Bl.Call.below(c))) : Nat}:
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.len(w, f, vs, fs, suits.of(w, vs, fs, g))
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def block.under(w: Fl.Way, +f: Nt.Fn, +vs: Fl.Val, +fs: Fms(), +m: Words(), +v: Nt.Wd) -> {Bl.Call.under(Ss.Call.block{f, w, vs, fs}, m, v) == N.Frame.down(More(Ss.Call.block{f, w, vs, fs}), m, v) : Nt.Wd}:
  match w:
    case Fl.Way.run{}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.fun{_}:
      {==}
    case Fl.Way.frame{}:
      {==}

def under(c: Ss.Call, +m: Words(), +v: Nt.Wd) -> {Bl.Call.under(c, m, v) == N.Frame.down(More(c), m, v) : Nt.Wd}:
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.under(w, f, vs, fs, m, v)
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def split(+c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), h: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws)) -> Lo.Holds.all(All(c), m, new, old, ks, ws):
  %all.eq(c, good) : Lo.Holds.all(_, m, new, old, ks, ws)
  h

def the.word(+c: Ss.Call, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), h: Lo.Holds.all(All(c), m, new, old, ks, ws)) -> {At(Xs(c), ws) == N.Call.word(c, ws) : Nt.Wd}:
  Equal.sym(Nt.Wd, N.Call.word(c, ws), At(Xs(c), ws), word.at(c, ws, Ti.all.count(All(c), m, new, old, ks, ws, h)))

# FACT start
def start(+c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +h: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws)) -> Mw.Holds.all(Ss.Call.trees(c), m, new, old, ks, Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m, N.Call.word(c, ws)), ws):
  +h1 = {split(c, good, m, new, old, ks, ws, h) : Lo.Holds.all(All(c), m, new, old, ks, ws)}
  %Equal.sym(Gc.Tree, Ss.Call.trees(c), All(c), all.eq(c, good)) : Mw.Holds.all(_, m, new, old, ks, Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m, N.Call.word(c, ws)), ws)
  %Equal.sym(Nt.Wd, Bl.Call.under(c, m, N.Call.word(c, ws)), N.Frame.down(More(c), m, N.Call.word(c, ws)), under(c, m, N.Call.word(c, ws))) : Mw.Holds.all(All(c), m, new, old, ks, Bl.Len(Bl.Call.below(c)), _, ws)
  start.all(Xs(c), Flag(c), More(c), S.Call.frames(c), Bl.Len(Bl.Call.below(c)), m, new, old, ks, N.Call.word(c, ws), ws, xs.free(c, good), len(c, good), the.word(c, m, new, old, ks, ws, h1), h1)

# The end
# -------

def Marked(+n: Nat, +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Gc.Tree, y => Gc.And(Fr.Chain(n, y), Gc.And(Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w}), Mk.At(y, dp, wb, m, Gc.At.word{w}))))

def marked(+fs: Fms(), +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, h: Mw.Holds(Re.Frames.tree(fs), m, new, old, ks, dp, wb, w)) -> Marked(Bl.Len(fs), dp, wb, m, new, old, ks, w):
  match h:
    case Inl{Tuple{p, k}}:
      (Re.Frames.tree(fs), (Fr.chain.rep(fs, Nil{}, Re.Frames.tree(fs), Ah.rep.refl(Nil{}, Re.Frames.tree(fs))), (p, k)))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+y, Tuple{r, Tuple{p, k}}}}}}:
      (y, (Fr.chain.rep(fs, ds, y, r), (p, k)))

def end.of(+j: Nat, +n: Nat, +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, +e: {Nat.add(j, dp) == n : Nat}, h: Marked(n, dp, wb, m, new, old, ks, w)) -> {N.Frame.down(j, m, w) == wb : Nt.Wd}:
  (+y, (c, (p, k))) = h
  Fr.end(j, y, dp, wb, m, new, old, ks, w, p, (%Equal.sym(Nat, Nat.add(j, dp), n, e) : Fr.Chain(_, y); c), k)

def sub.back(+a: Nat, +b: Nat, +le: Gc.Le(a, b)) -> {Nat.add(Nat.sub(b, a), a) == b : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(b, a), a), Nat.add(a, Nat.sub(b, a)), b, K.add.comm(Nat.sub(b, a), a), K.le.sub(a, b, le))

# LEMMA: the frames of the next call come to the word of the mark
def end(+d: Ss.Call, +good: Ss.T(Ss.Call.is_good(d)), +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +us: Words(), +le: Gc.Le(dp, Bl.Len(S.Call.frames(d))), +h: Mw.Holds.all(Ss.Call.trees(d), m, new, old, ks, dp, wb, us), +len: {List.length(&2, Nt.Wd, us) == Gc.Tree.count(Ss.Call.trees(d)) : Nat}) ->
  {N.Frame.down(Nat.sub(Bl.Len(S.Call.frames(d)), dp), m, N.Call.word(d, us)) == wb : Nt.Wd}:
  +n = Bl.Len(S.Call.frames(d))
  +l = {(%all.eq(d, good) : {List.length(&2, Nt.Wd, us) == Gc.Tree.count(_) : Nat}; len) : {List.length(&2, Nt.Wd, us) == Gc.Tree.count(All(d)) : Nat}}
  %Equal.sym(Nt.Wd, N.Call.word(d, us), At(Xs(d), us), word.at(d, us, l)) : {N.Frame.down(Nat.sub(n, dp), m, _) == wb : Nt.Wd}
  end.of(Nat.sub(n, dp), n, dp, wb, m, new, old, ks, At(Xs(d), us), sub.back(dp, n, le),
    marked(S.Call.frames(d), dp, wb, m, new, old, ks, At(Xs(d), us), last.mw(Xs(d), Frames(d), Tail(Flag(d)), m, new, old, ks, dp, wb, us, (%all.eq(d, good) : Mw.Holds.all(_, m, new, old, ks, dp, wb, us); h))))

# What stays
# ----------

def deeper.next(+i: Nat, +dp: Nat, +m: Words(), +ks: Spots(), +n: Words(), +k: Gc.Tree, +w: Nt.Wd, b: Fr.Below(k, m, ks, n, w),
  ih: @+new3: Spots() -> @+old3: Spots() -> @+new4: Spots() -> @+old4: Spots() -> @+k0: Hp.Keeps(m, new3, old3, n, new4, old4) -> Sh.Sees.at(k, m, new3, old3, ks, Gc.At.word{N.Frame.next(m, w)}) -> {Bl.Downs(dp, n, N.Frame.down(i, m, N.Frame.next(m, w))) == Bl.Downs(dp, m, N.Frame.down(i, m, N.Frame.next(m, w))) : Words()}) ->
  {Bl.Downs(dp, n, N.Frame.down(i, m, N.Frame.next(m, w))) == Bl.Downs(dp, m, N.Frame.down(i, m, N.Frame.next(m, w))) : Words()}:
  (+new3, (+old3, (+new4, (+old4, (+k0, (s1, _)))))) = b
  ih(new3)(old3)(new4)(old4)(k0)(s1)

# the chain after j frames
def deeper(j: Nat, +dp: Nat, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), y: Gc.Tree, +w: Nt.Wd, c: Fr.Chain(Nat.add(j, dp), y), s: Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w})) ->
  {Bl.Downs(dp, n, N.Frame.down(j, m, w)) == Bl.Downs(dp, m, N.Frame.down(j, m, w)) : Words()}:
  match j y c s:
    case 0n +y0 c0 s0:
      Fr.kept(dp, y0, m, new, old, ks, n, new2, old2, keeps, ss, w, s0, c0)
    case 1n+(+i) Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} Tuple{_, Tuple{_, Tuple{+fk, _}}} s0:
      deeper.next(i, dp, m, ks, n, k, w, Fr.below(t, d, Nat.add(i, dp), a, k, rest, m, new, old, ks, n, new2, old2, keeps, ss, w, s0, fk),
        +new3 => +old3 => +new4 => +old4 => k0 => s1 => deeper(i, dp, m, new3, old3, ks, n, new4, old4, k0, ss, k, N.Frame.next(m, w), fk, s1))
    case 1n+_ Gc.Tree.nil{} e _:
      match e:
    case 1n+_ Gc.Tree.leaf{_} e _:
      match e:
    case 1n+_ Gc.Tree.con{_, _} e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.nil{}} e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} e _:
      match e:

def deep(+j: Nat, +dp: Nat, +n0: Nat, +e: {n0 == Nat.add(j, dp) : Nat}, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +w: Nt.Wd, h: Chained(n0, m, new, old, ks, w)) ->
  {Bl.Downs(dp, n, N.Frame.down(j, m, w)) == Bl.Downs(dp, m, N.Frame.down(j, m, w)) : Words()}:
  (+y, (c, s)) = h
  deeper(j, dp, m, new, old, ks, n, new2, old2, keeps, ss, y, w, (%e : Fr.Chain(_, y); c), s)

# LEMMA: the frames that wait have the same words while the cells stay
def stays(+c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +ws: Words(), +f: Chained(Bl.Len(S.Call.frames(c)), m, new, old, ks, N.Call.word(c, ws))) ->
  {Bl.Downs(Bl.Len(Bl.Call.below(c)), n, Bl.Call.under(c, m, N.Call.word(c, ws))) == Bl.Downs(Bl.Len(Bl.Call.below(c)), m, Bl.Call.under(c, m, N.Call.word(c, ws))) : Words()}:
  %Equal.sym(Nt.Wd, Bl.Call.under(c, m, N.Call.word(c, ws)), N.Frame.down(More(c), m, N.Call.word(c, ws)), under(c, m, N.Call.word(c, ws))) : {Bl.Downs(Bl.Len(Bl.Call.below(c)), n, _) == Bl.Downs(Bl.Len(Bl.Call.below(c)), m, _) : Words()}
  deep(More(c), Bl.Len(Bl.Call.below(c)), Bl.Len(S.Call.frames(c)), len(c, good), m, new, old, ks, n, new2, old2, keeps, ss, N.Call.word(c, ws), f)

# the word of the frames of a call is that of such a chain
def the.chain(+c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), h: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws)) -> Chained(Bl.Len(S.Call.frames(c)), m, new, old, ks, N.Call.word(c, ws)):
  +h1 = {split(c, good, m, new, old, ks, ws, h) : Lo.Holds.all(All(c), m, new, old, ks, ws)}
  %the.word(c, m, new, old, ks, ws, h1) : Chained(Bl.Len(S.Call.frames(c)), m, new, old, ks, _)
  chained(S.Call.frames(c), m, new, old, ks, At(Xs(c), ws), last.lo(Xs(c), Frames(c), Tail(Flag(c)), m, new, old, ks, ws, h1))

# A collection
# ------------

def Went(+f: Gc.Tree, +ds: Blks(), +ss: Gw.Steps(), +m: Words(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd) -> Data:
  Hp.Ex(Gc.Tree, y => Gc.And(A.Rep(ds, f, y), Gw.Went.at(y, ss, m, Gc.At.word{w}, n, Gc.At.word{v})))

def went.last(xs: Gc.Tree, +f: Gc.Tree, +t: Gc.Tree, +ds: Blks(), ys: Gc.Tree, +ss: Gw.Steps(), +m: Words(), ws: Words(), +n: Words(), vs: Words(), r: A.Rep(ds, Re.Trees.append(xs, Gc.Tree.con{f, t}), ys), h: Lc.Went.all(ys, ss, m, ws, n, vs)) -> Went(f, ds, ss, m, At(xs, ws), n, At(xs, vs)):
  match xs ys ws vs r h:
    case Gc.Tree.con{+x, +rest} Gc.Tree.con{+y, +more} Con{+w, +wm} Con{+v, +vm} Tuple{_, r1} Tuple{_, h1}:
      went.last(rest, f, t, ds, more, ss, m, wm, n, vm, r1, h1)
    case Gc.Tree.con{_, _} Gc.Tree.con{_, _} Nil{} _ _ e:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.con{_, _} Con{_, _} Nil{} _ e:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.nil{} _ _ e _:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.leaf{_} _ _ e _:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.cell{_, _, _} _ _ e _:
      match e:
    case Gc.Tree.nil{} Gc.Tree.con{+y, +more} Con{+w, +wm} Con{+v, +vm} Tuple{r0, _} Tuple{h0, _}:
      (y, (r0, h0))
    case Gc.Tree.nil{} Gc.Tree.con{_, _} Nil{} _ _ e:
      match e:
    case Gc.Tree.nil{} Gc.Tree.con{_, _} Con{_, _} Nil{} _ e:
      match e:
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _ e _:
      match e:
    case Gc.Tree.nil{} Gc.Tree.leaf{_} _ _ e _:
      match e:
    case Gc.Tree.nil{} Gc.Tree.cell{_, _, _} _ _ e _:
      match e:
    case Gc.Tree.leaf{_} Gc.Tree.con{+y, +more} Con{+w, +wm} Con{+v, +vm} Tuple{r0, _} Tuple{h0, _}:
      (y, (r0, h0))
    case Gc.Tree.leaf{_} Gc.Tree.con{_, _} Nil{} _ _ e:
      match e:
    case Gc.Tree.leaf{_} Gc.Tree.con{_, _} Con{_, _} Nil{} _ e:
      match e:
    case Gc.Tree.leaf{_} Gc.Tree.nil{} _ _ e _:
      match e:
    case Gc.Tree.leaf{_} Gc.Tree.leaf{_} _ _ e _:
      match e:
    case Gc.Tree.leaf{_} Gc.Tree.cell{_, _, _} _ _ e _:
      match e:
    case Gc.Tree.cell{_, _, _} Gc.Tree.con{+y, +more} Con{+w, +wm} Con{+v, +vm} Tuple{r0, _} Tuple{h0, _}:
      (y, (r0, h0))
    case Gc.Tree.cell{_, _, _} Gc.Tree.con{_, _} Nil{} _ _ e:
      match e:
    case Gc.Tree.cell{_, _, _} Gc.Tree.con{_, _} Con{_, _} Nil{} _ e:
      match e:
    case Gc.Tree.cell{_, _, _} Gc.Tree.nil{} _ _ e _:
      match e:
    case Gc.Tree.cell{_, _, _} Gc.Tree.leaf{_} _ _ e _:
      match e:
    case Gc.Tree.cell{_, _, _} Gc.Tree.cell{_, _, _} _ _ e _:
      match e:

def went.chain(+fs: Fms(), +ds: Blks(), +ss: Gw.Steps(), +m: Words(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, h: Went(Re.Frames.tree(fs), ds, ss, m, w, n, v)) -> {Fr.Adrs(Bl.Len(fs), n, v) == Bl.Moved(ss, Fr.Adrs(Bl.Len(fs), m, w)) : Words()}:
  (+y, (r, g)) = h
  Fr.went(Bl.Len(fs), y, ss, m, w, n, v, Fr.chain.rep(fs, ds, y, r), g)

def by.adrs(+n0: Nat, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, h: Chained(n0, m, new, old, ks, w)) -> {Bl.Downs(n0, m, w) == Fr.Adrs(n0, m, w) : Words()}:
  (+y, (c, s)) = h
  Fr.adrs(n0, y, m, new, old, ks, w, s, c)

def rest(ws: Words()) -> Words():
  match ws:
    case Nil{}:
      Nil{}
    case Con{_, more}:
      more

# the words after j frames
def tails(j: Nat, +dp: Nat, +ss: Gw.Steps(), +m: Words(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, e: {Bl.Downs(Nat.add(j, dp), n, v) == Bl.Moved(ss, Bl.Downs(Nat.add(j, dp), m, w)) : Words()}) -> {Bl.Downs(dp, n, N.Frame.down(j, n, v)) == Bl.Moved(ss, Bl.Downs(dp, m, N.Frame.down(j, m, w))) : Words()}:
  match j:
    case 0n:
      e
    case 1n+(+i):
      tails(i, dp, ss, m, N.Frame.next(m, w), n, N.Frame.next(n, v), Equal.cong(Words(), Words(), rest, Bl.Downs(1n+Nat.add(i, dp), n, v), Bl.Moved(ss, Bl.Downs(1n+Nat.add(i, dp), m, w)), e))

# LEMMA: where the frames that wait went
def frames.went(+c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ds: Blks(), +ys: Gc.Tree, +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ws: Words(), +n: Words(), +new2: Spots(), +old2: Spots(), +vs: Words(), +ks: Spots(), r: A.Rep(ds, Ss.Call.trees(c), ys), h: Lc.Went.all(ys, ss, m, ws, n, vs),
  +h1: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws), +h2: Lo.Holds.all(Ss.Call.trees(c), n, new2, old2, ks, vs)) ->
  {Bl.Downs(Bl.Len(Bl.Call.below(c)), n, Bl.Call.under(c, n, N.Call.word(c, vs))) == Bl.Moved(ss, Bl.Downs(Bl.Len(Bl.Call.below(c)), m, Bl.Call.under(c, m, N.Call.word(c, ws)))) : Words()}:
  +w = N.Call.word(c, ws)
  +v = N.Call.word(c, vs)
  +n0 = Bl.Len(S.Call.frames(c))
  +dp = Bl.Len(Bl.Call.below(c))
  +g = {(%the.word(c, n, new2, old2, ks, vs, split(c, good, n, new2, old2, ks, vs, h2)) : {Fr.Adrs(n0, n, _) == Bl.Moved(ss, Fr.Adrs(n0, m, w)) : Words()};
    %the.word(c, m, new, old, ks, ws, split(c, good, m, new, old, ks, ws, h1)) : {Fr.Adrs(n0, n, At(Xs(c), vs)) == Bl.Moved(ss, Fr.Adrs(n0, m, _)) : Words()};
    went.chain(S.Call.frames(c), ds, ss, m, At(Xs(c), ws), n, At(Xs(c), vs), went.last(Xs(c), Frames(c), Tail(Flag(c)), ds, ys, ss, m, ws, n, vs, (%all.eq(c, good) : A.Rep(ds, _, ys); r), h))) : {Fr.Adrs(n0, n, v) == Bl.Moved(ss, Fr.Adrs(n0, m, w)) : Words()}}
  +a = {by.adrs(n0, m, new, old, ks, w, the.chain(c, good, m, new, old, ks, ws, h1)) : {Bl.Downs(n0, m, w) == Fr.Adrs(n0, m, w) : Words()}}
  +b = {by.adrs(n0, n, new2, old2, ks, v, the.chain(c, good, n, new2, old2, ks, vs, h2)) : {Bl.Downs(n0, n, v) == Fr.Adrs(n0, n, v) : Words()}}
  +all = {Equal.trans(Words(), Bl.Downs(n0, n, v), Fr.Adrs(n0, n, v), Bl.Moved(ss, Bl.Downs(n0, m, w)), b, (%Equal.sym(Words(), Bl.Downs(n0, m, w), Fr.Adrs(n0, m, w), a) : {Fr.Adrs(n0, n, v) == Bl.Moved(ss, _) : Words()}; g)) : {Bl.Downs(n0, n, v) == Bl.Moved(ss, Bl.Downs(n0, m, w)) : Words()}}
  %Equal.sym(Nt.Wd, Bl.Call.under(c, n, v), N.Frame.down(More(c), n, v), under(c, n, v)) : {Bl.Downs(dp, n, _) == Bl.Moved(ss, Bl.Downs(dp, m, Bl.Call.under(c, m, w))) : Words()}
  %Equal.sym(Nt.Wd, Bl.Call.under(c, m, w), N.Frame.down(More(c), m, w), under(c, m, w)) : {Bl.Downs(dp, n, N.Frame.down(More(c), n, v)) == Bl.Moved(ss, Bl.Downs(dp, m, _)) : Words()}
  tails(More(c), dp, ss, m, w, n, v, (%len(c, good) : {Bl.Downs(_, n, v) == Bl.Moved(ss, Bl.Downs(_, m, w)) : Words()}; all))

# The watched words
# -----------------

def watch.went(i: Nat, zs: Gc.Tree, vs: Gc.Tree, +ds: Blks(), +ss: Gw.Steps(), +m: Words(), +a: Nat, +n: Words(), r: A.Rep(ds, zs, vs), f: Bl.Watches(zs), +le: Gc.Le(i, Gc.Tree.count(zs)), h: Gw.Went.at(Lc.take(i, vs), ss, m, Gc.At.list{a}, n, Gc.At.list{a})) ->
  {Hp.Mem.words(i, n, a) == Bl.Moved(ss, Hp.Mem.words(i, m, a)) : Words()}:
  match i zs vs r f h:
    case 0n _ _ _ _ _:
      {==}
    case 1n+(+p) Gc.Tree.con{Gc.Tree.cell{+t, +d, +xs}, +more} Gc.Tree.con{Gc.Tree.cell{+u, +e, +ys}, +rs} Tuple{_, r1} Tuple{_, f1} Tuple{Tuple{+g, _}, h1}:
      Fr.went.con(Nt.Mem.get(n, a), Gw.Steps.word(ss, Nt.Mem.get(m, a)), Hp.Mem.words(p, n, 1n+a), Bl.Moved(ss, Hp.Mem.words(p, m, 1n+a)), Equal.sym(Nt.Wd, Gw.Steps.word(ss, Nt.Mem.get(m, a)), Nt.Mem.get(n, a), g), watch.went(p, more, rs, ds, ss, m, 1n+a, n, r1, f1, le, h1))
    case 1n+(+p) Gc.Tree.con{Gc.Tree.cell{+t, +d, +xs}, +more} Gc.Tree.con{Gc.Tree.leaf{+w}, _} Tuple{r0, _} Tuple{+f0, _} _:
      Fr.frame.not({Hp.Mem.words(1n+p, n, a) == Bl.Moved(ss, Hp.Mem.words(1n+p, m, a)) : Words()}, ds, d, xs, w, (%f0 : A.Rep(ds, Gc.Tree.cell{_, d, xs}, Gc.Tree.leaf{w}); r0))
    case 1n+(+p) Gc.Tree.nil{} _ _ _ _:
      K.ff({Hp.Mem.words(1n+p, n, a) == Bl.Moved(ss, Hp.Mem.words(1n+p, m, a)) : Words()}, le)
    case 1n+_ Gc.Tree.leaf{_} _ _ e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, _} _ _ e _:
      match e:
    case 1n+_ Gc.Tree.con{Gc.Tree.nil{}, _} _ _ e _:
      match e:
    case 1n+_ Gc.Tree.con{Gc.Tree.leaf{_}, _} _ _ e _:
      match e:
    case 1n+_ Gc.Tree.con{Gc.Tree.con{_, _}, _} _ _ e _:
      match e:
    case 1n+_ Gc.Tree.con{Gc.Tree.cell{_, _, _}, _} Gc.Tree.nil{} e _ _:
      match e:
    case 1n+_ Gc.Tree.con{Gc.Tree.cell{_, _, _}, _} Gc.Tree.leaf{_} e _ _:
      match e:
    case 1n+_ Gc.Tree.con{Gc.Tree.cell{_, _, _}, _} Gc.Tree.cell{_, _, _} e _ _:
      match e:
    case 1n+_ Gc.Tree.con{Gc.Tree.cell{_, _, _}, _} Gc.Tree.con{Gc.Tree.nil{}, _} Tuple{e, _} _ _:
      match e:
    case 1n+_ Gc.Tree.con{Gc.Tree.cell{_, _, _}, _} Gc.Tree.con{Gc.Tree.con{_, _}, _} Tuple{e, _} _ _:
      match e:

def none.moved(ws: Words()) -> {ws == Bl.Moved(Nil{}, ws) : Words()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +more}:
      Equal.cong(Words(), Words(), vs => Con{w, vs}, more, Bl.Moved(Nil{}, more), none.moved(more))

def keep.le(b: Bool, +most: Nat, +all: Nat, e: {Nat.is_lt(most, all) == b : Bool}) -> Gc.Le(Bool.pick(Nat, b, most, all), all):
  match b:
    case True{}:
      K.le.trans(most, 1n+most, all, K.le.succ(most, most, K.le.refl(most)), K.lt.le(most, all, e))
    case False{}:
      K.le.refl(all)

# no more frames are left than there were
def kept.le(+x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, +i: Nat, k: En.Kept(x, xs, zs, i)) -> Gc.Le(i, Gc.Tree.count(zs)):
  match k:
    case Inl{e}:
      %Equal.sym(Nat, i, Gc.Tree.count(zs), e) : Gc.Le(_, Gc.Tree.count(zs))
      K.le.refl(Gc.Tree.count(zs))
    case Inr{e}:
      %Equal.sym(Nat, i, Lq.Keep(x, Gc.Tree.count(xs), Gc.Tree.count(zs)), e) : Gc.Le(_, Gc.Tree.count(zs))
      keep.le(Nat.is_lt(Lq.Most(x, Gc.Tree.count(xs)), Gc.Tree.count(zs)), Lq.Most(x, Gc.Tree.count(xs)), Gc.Tree.count(zs), {==})

# The next call
# -------------

# from the start of the function to its own code
def Moved(+w: Nat, +i: Nat, +c: Ss.Call, +ws: Words(), +m: Words(), +ws2: Words(), +m2: Words()) -> Data:
  Hp.Ex(Gw.Steps(), ss => Gc.And({Hp.Mem.words(i, m2, 1n+w) == Bl.Moved(ss, Hp.Mem.words(i, m, 1n+w)) : Words()},
    {Bl.Downs(Bl.Len(Bl.Call.below(c)), m2, Bl.Call.under(c, m2, N.Call.word(c, ws2))) == Bl.Moved(ss, Bl.Downs(Bl.Len(Bl.Call.below(c)), m, Bl.Call.under(c, m, N.Call.word(c, ws)))) : Words()}))

# FACT gone: a collection moves the watched words and the frames that wait in one way
def gone(+w: Nat, +x: Nat, +i: Nat, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +zs: Gc.Tree, +watch: Bl.Watches(zs), +k: En.Kept(x, Ss.Call.trees(c), zs, i), +ks: Spots(), +m: Words(), +new: Spots(), +old: Spots(), +ws: Words(), +m2: Words(), +new2: Spots(), +old2: Spots(), +ws2: Words(),
  +h1: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws), +h2: Lo.Holds.all(Ss.Call.trees(c), m2, new2, old2, ks, ws2), g: En.Gone(m, ws, m2, ws2, w, Ss.Call.trees(c), zs, i)) -> Moved(w, i, c, ws, m, ws2, m2):
  match g:
    case Inl{Tuple{+em, +ew}}:
      %Equal.sym(Words(), m2, m, em) : Moved(w, i, c, ws, m, ws2, _)
      %Equal.sym(Words(), ws2, ws, ew) : Moved(w, i, c, ws, m, _, m)
      (Nil{}, (none.moved(Hp.Mem.words(i, m, 1n+w)), none.moved(Bl.Downs(Bl.Len(Bl.Call.below(c)), m, Bl.Call.under(c, m, N.Call.word(c, ws))))))
    case Inr{Tuple{+ss, Tuple{+ds, Tuple{+ys, Tuple{+vs, Tuple{Tuple{rx, rz}, Tuple{wx, wz}}}}}}}:
      (ss, (watch.went(i, zs, vs, ds, ss, m, 1n+w, m2, rz, watch, kept.le(x, Ss.Call.trees(c), zs, i, k), wz), frames.went(c, good, ds, ys, ss, m, new, old, ws, m2, new2, old2, ws2, ks, rx, wx, h1, h2)))

# FACT
def cells(+w: Nat, +i: Nat, +few: Gc.Le(i, 958n), +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ks: Spots(), +m: Words(), +ws: Words(), +m2: Words(), +new2: Spots(), +old2: Spots(), +ws2: Words(), +h2: Lo.Holds.all(Ss.Call.trees(c), m2, new2, old2, ks, ws2), mv: Moved(w, i, c, ws, m, ws2, m2),
  +d: Ss.Call, +gd: Ss.T(Ss.Call.is_good(d)), +n: Words(), +new3: Spots(), +old3: Spots(), +us: Words(), +le: Gc.Le(Bl.Len(Bl.Call.below(c)), Bl.Len(S.Call.frames(d))), +h3: Mw.Holds.all(Ss.Call.trees(d), n, new3, old3, ks, Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)), us),
  +lu: {List.length(&2, Nt.Wd, us) == Gc.Tree.count(Ss.Call.trees(d)) : Nat}, +keeps: Hp.Keeps(m2, new2, old2, n, new3, old3), +sk: Hp.Spots.same(ks, m2, n), +wa: {Hp.Mem.words(i, n, 1n+w) == Hp.Mem.words(i, m2, 1n+w) : Words()}) -> Bl.Same.cells(w, i, c, ws, m, d, us, n):
  (+ss, (e1, e2)) = mv
  +dp = Bl.Len(Bl.Call.below(c))
  +wb = Bl.Call.under(c, m2, N.Call.word(c, ws2))
  (ss, (le, (Equal.trans(Words(), Hp.Mem.words(i, n, 1n+w), Hp.Mem.words(i, m2, 1n+w), Bl.Moved(ss, Hp.Mem.words(i, m, 1n+w)), wa, e1),
    (%Equal.sym(Nt.Wd, N.Frame.down(Nat.sub(Bl.Len(S.Call.frames(d)), dp), n, N.Call.word(d, us)), wb, end(d, gd, dp, wb, n, new3, old3, ks, us, le, h3, lu)) : {Bl.Downs(dp, n, _) == Bl.Moved(ss, Bl.Downs(dp, m, Bl.Call.under(c, m, N.Call.word(c, ws)))) : Words()};
      Equal.trans(Words(), Bl.Downs(dp, n, wb), Bl.Downs(dp, m2, wb), Bl.Moved(ss, Bl.Downs(dp, m, Bl.Call.under(c, m, N.Call.word(c, ws)))), stays(c, good, m2, new2, old2, ks, n, new3, old3, keeps, sk, ws2, the.chain(c, good, m2, new2, old2, ks, ws2, h2)), e2)))))
