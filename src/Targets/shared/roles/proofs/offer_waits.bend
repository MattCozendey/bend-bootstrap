# The frame of a cut waits for a term
# ===================================
#
# A block with a cut has no branch before its first push, and only one push. ../../../../Compiler/Drive/proofs/offer_prog.bend says that this frame then waits
# for a term. FACT firsts: so it is with each frame that a cut of a program of a book offers, and it is not the frame of the runtime that joins a list.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Drive/proofs/den.bend as D
import ../../../../Compiler/Drive/proofs/run.bend as N
import ../../../../Compiler/Drive/proofs/run_book.bend as B
import ../../../../Compiler/Drive/proofs/offer_prog.bend as Op
import ../../../../Compiler/Flat/proofs/offer_plain.bend as Of
import ../../../Spirv/tuning.bend as Tus
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./cut_first.bend as Cf

def T(-b: Bool) -> Data:
  {b == True{} : Bool}

def No(-b: Bool) -> Data:
  {b == False{} : Bool}

def MC() -> Data:
  Maybe<&2, Fl.Code>

# The walk of the scan
# --------------------

def Reads.calls(s: Nc.Reads) -> Bool:
  match s:
    case Nc.Reads{_, c, _}:
      c

def hide.calls(-t: Bool, s: Nc.Reads, h: T(Reads.calls(s))) -> T(Reads.calls(Nc.Reads.hide(t, s))):
  match s:
    case Nc.Reads{_, _, _}:
      h

def hide.last(t: Bool, s: Nc.Reads, h: No(Cu.Reads.is_last(s))) -> No(Cu.Reads.is_last(Nc.Reads.hide(t, s))):
  match t s:
    case True{} Nc.Reads{_, _, _}:
      h
    case False{} Nc.Reads{_, _, _}:
      {==}

def op.calls(+t: Bool, m: Maybe<&2, Nc.Holes()>, +c: Fl.Code, +n: Nat, +ws: List<&2, Nc.Rejoin>, h: @+x: Nc.Holes() -> T(Reads.calls(Nc.Code.scan(c, n, x, ws)))) -> T(Reads.calls(Nc.Reads.op(t, m, x => Nc.Code.scan(c, n, x, ws), ws))):
  match m:
    case Some{+x}:
      hide.calls(t, Nc.Code.scan(c, n, x, ws), h(x))
    case None{}:
      {==}

def op.last(+t: Bool, m: Maybe<&2, Nc.Holes()>, +c: Fl.Code, +n: Nat, h: @+x: Nc.Holes() -> No(Cu.Reads.is_last(Nc.Code.scan(c, n, x, Nil{})))) -> No(Cu.Reads.is_last(Nc.Reads.op(t, m, x => Nc.Code.scan(c, n, x, Nil{}), Nil{}))):
  match m:
    case Some{+x}:
      hide.last(t, Nc.Code.scan(c, n, x, Nil{}), h(x))
    case None{}:
      {==}

def use.calls(t: Bool, -s: Nc.Reads, -ws: List<&2, Nc.Rejoin>, h: T(Reads.calls(s))) -> T(Reads.calls(Nc.Reads.use(t, s, ws))):
  match t:
    case True{}:
      h
    case False{}:
      {==}

def use.last(t: Bool, -s: Nc.Reads, h: No(Cu.Reads.is_last(s))) -> No(Cu.Reads.is_last(Nc.Reads.use(t, s, Nil{}))):
  match t:
    case True{}:
      h
    case False{}:
      {==}

def push.calls(-g: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), s: Nc.Reads, -ws: List<&2, Nc.Rejoin>) -> T(Reads.calls(Nc.Reads.push(g, as, hs, s, ws))):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      {==}
    case Nc.Reads{True{}, False{}, _}:
      {==}
    case Nc.Reads{False{}, True{}, _}:
      {==}
    case Nc.Reads{False{}, False{}, _}:
      {==}

def there.last(b: Bool, -w: Nc.Rejoin) -> No(Cu.Reads.is_last(Nc.Reads{b, True{}, [w]})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def push.last(+g: Nt.Fn, +as: List<&2, Fl.Atom>, +hs: Nc.Holes(), s: Nc.Reads, h: T(Reads.calls(s))) -> No(Cu.Reads.is_last(Nc.Reads.push(g, as, hs, s, Nil{}))):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      there.last(Nc.Atoms.are_there(as, hs), Nc.Rejoin{g, Nc.Holes.frame(as, hs)})
    case Nc.Reads{False{}, True{}, _}:
      {==}
    case Nc.Reads{True{}, False{}, +ws}:
      K.ff(No(Cu.Reads.is_last(Nc.Reads.push(g, as, hs, Nc.Reads{True{}, False{}, ws}, Nil{}))), h)
    case Nc.Reads{False{}, False{}, +ws}:
      K.ff(No(Cu.Reads.is_last(Nc.Reads.push(g, as, hs, Nc.Reads{False{}, False{}, ws}, Nil{}))), h)

# a code that comes to a push has a call
def lead.calls(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +ws: List<&2, Nc.Rejoin>, +h: Of.Yes(Of.Lead(c))) -> T(Reads.calls(Nc.Code.scan(c, n, hs, ws))):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      push.calls(g, as, hs, Nc.Code.scan(d, n, hs, ws), ws)
    case Fl.Code.op{+o, +d}:
      op.calls(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), d, 1n+n, ws, +x => lead.calls(d, 1n+n, x, ws, h))
    case Fl.Code.open{+a, +d}:
      use.calls(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, ws), ws, lead.calls(d, 2n+n, hs, ws, h))
    case Fl.Code.unpair{+a, +d}:
      use.calls(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 3n+n, hs, ws), ws, lead.calls(d, 3n+n, hs, ws, h))
    case Fl.Code.split{_, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.pair{_, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.data{_, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.rfl{_, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.norm{_, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.mat{_, _, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.more{_, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.num{_, _, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.test{_, _, _, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.len{_, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.at{_, _, _, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.ret{_}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.eval{_}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.app{_, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.apply{_, _, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.jump{_, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.min{_, _}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)
    case Fl.Code.stuck{}:
      K.ff(T(Reads.calls(Nc.Code.scan(c, n, hs, ws))), h)

# with two more pushes a push is not the last one
def dbl.last(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +h: Of.Yes(Of.Dbl(c))) -> No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      push.last(g, as, hs, Nc.Code.scan(d, n, hs, Nil{}), lead.calls(d, n, hs, Nil{}, h))
    case Fl.Code.op{+o, +d}:
      op.last(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), d, 1n+n, +x => dbl.last(d, 1n+n, x, h))
    case Fl.Code.open{+a, +d}:
      use.last(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 2n+n, hs, Nil{}), dbl.last(d, 2n+n, hs, h))
    case Fl.Code.unpair{+a, +d}:
      use.last(Nc.Atom.is_there(a, hs), Nc.Code.scan(d, 3n+n, hs, Nil{}), dbl.last(d, 3n+n, hs, h))
    case Fl.Code.split{_, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.pair{_, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.data{_, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.rfl{_, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.norm{_, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.mat{_, _, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.more{_, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.num{_, _, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.test{_, _, _, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.len{_, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.at{_, _, _, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.ret{_}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.eval{_}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.app{_, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.apply{_, _, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.jump{_, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.min{_, _}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)
    case Fl.Code.stuck{}:
      K.ff(No(Cu.Reads.is_last(Nc.Code.scan(c, n, hs, Nil{}))), h)

# The walk of the cut
# -------------------

def map.use(m: MC(), -f: Fl.Code -> Fl.Code, -r: Fl.Code, -G: Type, q: {Maybe.map(&2, Fl.Code, Fl.Code, f, m) == Some{r} : MC()}, k: @+x: Fl.Code -> @e: {m == Some{x} : MC()} -> G) -> G:
  match m:
    case Some{+x}:
      k(x, {==})
    case None{}:
      K.none.some(Fl.Code, G, r, q)

def bind.use(hs: Maybe<&2, Nc.Holes()>, +c: Fl.Code, +n: Nat, +e: Cu.End, -f: Fl.Code -> Fl.Code, -r: Fl.Code, -G: Type, q: {Cu.Code.bind(hs, h => Cu.Code.cut(c, n, h, e), f) == Some{r} : MC()}, k: @+h: Nc.Holes() -> @+x: Fl.Code -> @e: {Cu.Code.cut(c, n, h, e) == Some{x} : MC()} -> G) -> G:
  match hs:
    case Some{+h}:
      map.use(Cu.Code.cut(c, n, h, e), f, r, G, q, k(h))
    case None{}:
      K.none.some(Fl.Code, G, r, q)

def last.true(b: Bool, -c: Fl.Code, -r: Fl.Code, q: {Cu.Code.when(b, c) == Some{r} : MC()}) -> T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Fl.Code, T(False{}), r, q)

def push.fine(b: Bool, -E: D.Env, -g: Nt.Fn, +d: Fl.Code, +n: Nat, +hs: Nc.Holes(), +e: {Of.Dbl(d) == b : Bool}, h: Of.Unless(b, Of.Fine(E, g)), l: T(Cu.Reads.is_last(Nc.Code.scan(d, n, hs, Nil{})))) -> Of.Fine(E, g):
  match b:
    case False{}:
      h
    case True{}:
      +s = Cu.Reads.is_last(Nc.Code.scan(d, n, hs, Nil{}))
      K.ft(Of.Fine(E, g), Equal.trans(Bool, True{}, s, False{}, Equal.sym(Bool, s, True{}, l), dbl.last(d, n, hs, e)))

def cut.fine(c: Fl.Code, -E: D.Env, +n: Nat, +hs: Nc.Holes(), +e: Cu.End, -r: Fl.Code, +g: Nt.Fn, +h: Of.Off(E, c), q: {Cu.Code.cut(c, n, hs, e) == Some{r} : MC()}, +p: {Cf.Push.of(c) == Some{g} : Maybe<&2, Nt.Fn>}) -> Of.Fine(E, g):
  match c:
    case Fl.Code.push{+f, +as, +d}:
      %K.some.inj(Nt.Fn, f, g, p) : Of.Fine(E, _)
      push.fine(Of.Dbl(d), E, f, d, n, hs, {==}, h, last.true(Cu.Reads.is_last(Nc.Code.scan(d, n, hs, Nil{})), Cu.End.code(e, f, as, d), r, q))
    case Fl.Code.op{+o, +d}:
      bind.use(Nc.Op.holes(o, n, hs), d, 1n+n, e, x => Fl.Code.op{o, x}, r, Of.Fine(E, g), q, +j => +x => i => cut.fine(d, E, 1n+n, j, e, x, g, h, i, p))
    case Fl.Code.open{+a, +d}:
      bind.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, 2n+n, e, x => Fl.Code.open{a, x}, r, Of.Fine(E, g), q, +j => +x => i => cut.fine(d, E, 2n+n, j, e, x, g, h, i, p))
    case Fl.Code.split{+z, +a, +d}:
      bind.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, 2n+n, e, x => Fl.Code.split{z, a, x}, r, Of.Fine(E, g), q, +j => +x => i => cut.fine(d, E, 2n+n, j, e, x, g, h, i, p))
    case Fl.Code.unpair{+a, +d}:
      bind.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, 3n+n, e, x => Fl.Code.unpair{a, x}, r, Of.Fine(E, g), q, +j => +x => i => cut.fine(d, E, 3n+n, j, e, x, g, h, i, p))
    case Fl.Code.pair{+z, +a, +d}:
      bind.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, 2n+n, e, x => Fl.Code.pair{z, a, x}, r, Of.Fine(E, g), q, +j => +x => i => cut.fine(d, E, 2n+n, j, e, x, g, h, i, p))
    case Fl.Code.data{+a, +d}:
      bind.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, n, e, x => Fl.Code.data{a, x}, r, Of.Fine(E, g), q, +j => +x => i => cut.fine(d, E, n, j, e, x, g, h, i, p))
    case Fl.Code.rfl{+a, +d}:
      bind.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, n, e, x => Fl.Code.rfl{a, x}, r, Of.Fine(E, g), q, +j => +x => i => cut.fine(d, E, n, j, e, x, g, h, i, p))
    case Fl.Code.norm{+a, +d}:
      bind.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, 1n+n, e, x => Fl.Code.norm{a, x}, r, Of.Fine(E, g), q, +j => +x => i => cut.fine(d, E, 1n+n, j, e, x, g, h, i, p))
    case Fl.Code.mat{_, _, _, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.more{_, _, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.num{_, _, _, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.test{_, _, _, _, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.len{_, _, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.at{_, _, _, _, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.ret{_}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.eval{_}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.app{_, _, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.jump{_, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.min{_, _}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)
    case Fl.Code.stuck{}:
      K.none.some(Fl.Code, Of.Fine(E, g), r, q)

# The frames of a program
# -----------------------

# the frame of a list is none of them
def three.join(g: Nt.Fn, vs: Fl.Val, -fs: List<&2, Fl.Frame>, h: No(Of.Three(g))) -> No(N.Frames.join(Con{Fl.Frame{g, vs}, fs})):
  match g vs:
    case Nt.Fn.def{Nt.Side.tree{}, _, 3n} _:
      K.ft(No(N.Frames.join(Con{Fl.Frame{g, vs}, fs})), h)
    case Nt.Fn.rt{_} _:
      {==}
    case Nt.Fn.def{Nt.Side.call{}, _, _} _:
      {==}
    case Nt.Fn.def{Nt.Side.value{}, _, _} _:
      {==}
    case Nt.Fn.def{Nt.Side.tree{}, _, 0n} _:
      {==}
    case Nt.Fn.def{Nt.Side.tree{}, _, 1n} _:
      {==}
    case Nt.Fn.def{Nt.Side.tree{}, _, 2n} _:
      {==}
    case Nt.Fn.def{Nt.Side.tree{}, _, 4n+_} _:
      {==}

def fine.waits(-E: D.Env, +g: Nt.Fn, h: Of.Fine(E, g)) -> No(N.Fn.waits(E, g)) & (@+vs: Fl.Val -> @+fs: List<&2, Fl.Frame> -> No(N.Frames.join(Con{Fl.Frame{g, vs}, fs}))):
  (a, b) = h
  (a, vs => fs => three.join(g, vs, fs, b))

def offer.fine(-E: D.Env, +bs: List<&2, Fl.Block>, +g: Nt.Fn, a: Of.Blocks.off(E, bs), o: Cf.Offers(bs, g)) -> Of.Fine(E, g):
  (+f, (+n, (+c, (+r, (e, (q, p)))))) = o
  cut.fine(c, E, n, [0n], Cu.End.call{}, r, g, Op.find.off(E, bs, f, Fl.Block{f, Fl.Way.frame{}, n, c}, a, e), q, p)

# FACT
def firsts(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs), +g: Nt.Fn, o: Cf.Offers(Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs)), g)) ->
  {N.Fn.waits(B.Book.env(~limits, n, ds, hs), g) == False{} : Bool} & (@+vs: Fl.Val -> @+fs: List<&2, Fl.Frame> -> {N.Frames.join(Con{Fl.Frame{g, vs}, fs}) == False{} : Bool}):
  +E = B.Book.env(~limits, n, ds, hs)
  fine.waits(E, g, offer.fine(E, Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs)), g, Op.prog.off(~limits, n, ds, hs), o))

# with the limits of the targets, so that the solver sees them
def wasm.firsts(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +g: Nt.Fn, o: Cf.Offers(Fs.Prog.blocks(Bp.Book.prog(~Tune.limits(), n, ds, hs)), g)) ->
  {N.Fn.waits(B.Book.env(~Tune.limits(), n, ds, hs), g) == False{} : Bool} & (@+vs: Fl.Val -> @+fs: List<&2, Fl.Frame> -> {N.Frames.join(Con{Fl.Frame{g, vs}, fs}) == False{} : Bool}):
  firsts(~Tune.limits(), n, ds, hs, ok, g, o)

def spirv.firsts(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~Tus.limits(), n, ds, hs), +g: Nt.Fn, o: Cf.Offers(Fs.Prog.blocks(Bp.Book.prog(~Tus.limits(), n, ds, hs)), g)) ->
  {N.Fn.waits(B.Book.env(~Tus.limits(), n, ds, hs), g) == False{} : Bool} & (@+vs: Fl.Val -> @+fs: List<&2, Fl.Frame> -> {N.Frames.join(Con{Fl.Frame{g, vs}, fs}) == False{} : Bool}):
  firsts(~Tus.limits(), n, ds, hs, ok, g, o)
