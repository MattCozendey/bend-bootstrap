import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./board_text.bend as Bt
import ./lets.bend as L
import ./writes.bend as Wr
import ./cells.bend as C
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ../../Shader/impl.bend as Sh
import ../../../../Shared/proofs/kit.bend as K
import ./areas_then.bend as T

# Code that sets variables, and writes nothing
# ============================================
#
# So the memory stays the very same, and each step is an equation between two runs. The state of a run is as in ./areas_run.bend: us was set since the start.

def Xs() -> Data:
  List<&2, U32>

# a variable gets the value v
def set.by(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +bs: Mm.Buffers, +rs: A.Areas(), +v: A.Val, he: {R.Num(e, n, us, vs, bs, rs) == Some{A.Real(v, rs)} : Maybe<&2, U32>}) ->
    {R.Run(Sh.Code.set{i, e, d}, n, us, vs, bs, rs) == R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, R.Num(e, n, us, vs, bs, rs), Some{A.Real(v, rs)}, he) :
    {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(G.Group.slice(d), n, 0, 0, Me.With(U32, L.Puts(V.Un(us, rs), vs), i, 0, y), bs)) == R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>}
  {==}

def set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {V.Sx(e, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>}) ->
    {R.Run(Sh.Code.set{i, e, d}, n, us, vs, bs, rs) == R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>}:
  set.by(i, e, d, n, us, vs, bs, rs, v, R.value(e, n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, h))

# the variable i has the value v already
def same(+i: U32, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {V.Sx(Sh.Exp.var{i}, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>}) ->
    {L.Puts(V.Un(us, rs), vs) == L.Puts(V.Un(Con{V.Fact{i, v}, us}, rs), vs) : Xs()}:
  +ws = L.Puts(V.Un(us, rs), vs)
  Equal.sym(Xs(), Me.With(U32, ws, i, 0, A.Real(v, rs)), ws, L.with.self(ws, i, 0, A.Real(v, rs), R.value(Sh.Exp.var{i}, n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, h)))

# whether the variable i gets a new value: q. old: the value before, v: the one after
def set.if(q: Bool, +i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +new: A.Val, +old: A.Val, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s),
    +hn: {V.Sx(e, us, fs, ps, rs) == Some{new} : Maybe<&2, A.Val>}, +ho: {V.Sx(Sh.Exp.var{i}, us, fs, ps, rs) == Some{old} : Maybe<&2, A.Val>}, hv: {Bool.pick(A.Val, q, new, old) == v : A.Val}) ->
    {T.Goes(Bool.pick(Maybe<&2, Me.St>, q, R.Run(Sh.Code.set{i, e, Ma.End()}, n, us, vs, bs, rs), R.Run(Ma.End(), n, us, vs, bs, rs)), d, n) == R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>}:
  match q:
    case True{}:
      %hv : {T.Goes(R.Run(Sh.Code.set{i, e, Ma.End()}, n, us, vs, bs, rs), d, n) == R.Run(d, n, Con{V.Fact{i, _}, us}, vs, bs, rs) : Maybe<&2, Me.St>}
      %Equal.sym(Maybe<&2, Me.St>, R.Run(Sh.Code.set{i, e, Ma.End()}, n, us, vs, bs, rs), R.Run(Ma.End(), n, Con{V.Fact{i, new}, us}, vs, bs, rs), set(i, e, Ma.End(), n, us, vs, fs, ps, bs, rs, s, new, r, fi, su, hn)) :
        {T.Goes(_, d, n) == R.Run(d, n, Con{V.Fact{i, new}, us}, vs, bs, rs) : Maybe<&2, Me.St>}
      {==}
    case False{}:
      %hv : {R.Run(d, n, us, vs, bs, rs) == R.Run(d, n, Con{V.Fact{i, _}, us}, vs, bs, rs) : Maybe<&2, Me.St>}
      %same(i, n, us, vs, fs, ps, bs, rs, s, old, r, fi, su, ho) : {R.Run(d, n, us, vs, bs, rs) == T.Code(d, n, _, bs) : Maybe<&2, Me.St>}
      {==}

def when(+q: Bool, +t: Sh.Exp, +i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +tv: A.Val, +new: A.Val, +old: A.Val, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s),
    +ht: {V.Sx(t, us, fs, ps, rs) == Some{tv} : Maybe<&2, A.Val>}, +hq: {U32.is_ne(A.Real(tv, rs), 0) == q : Bool}, +hn: {V.Sx(e, us, fs, ps, rs) == Some{new} : Maybe<&2, A.Val>}, +ho: {V.Sx(Sh.Exp.var{i}, us, fs, ps, rs) == Some{old} : Maybe<&2, A.Val>}, +hv: {Bool.pick(A.Val, q, new, old) == v : A.Val}) ->
    {R.Run(G.Seq(G.When(t, Ma.Let(i, e, Ma.End())), d), n, us, vs, bs, rs) == R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>}:
  +c = Ma.Let(i, e, Ma.End())
  Equal.trans(Maybe<&2, Me.St>, R.Run(G.Seq(G.When(t, c), d), n, us, vs, bs, rs), T.Goes(R.Run(Bool.pick(Sh.Code, U32.is_ne(A.Real(tv, rs), 0), c, Ma.End()), n, us, vs, bs, rs), d, n), R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs),
    (%T.ask(t, c, Ma.End(), n, us, vs, fs, ps, bs, rs, s, tv, r, fi, su, ht) : {R.Run(G.Seq(G.When(t, c), d), n, us, vs, bs, rs) == T.Goes(_, d, n) : Maybe<&2, Me.St>}; {==}),
    (%Equal.sym(Bool, U32.is_ne(A.Real(tv, rs), 0), q, hq) : {T.Goes(R.Run(Bool.pick(Sh.Code, _, c, Ma.End()), n, us, vs, bs, rs), d, n) == R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>};
     %T.either(q, c, Ma.End(), n, L.Puts(V.Un(us, rs), vs), bs) : {T.Goes(_, d, n) == R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>};
     set.if(q, i, e, d, n, us, vs, fs, ps, bs, rs, s, new, old, v, r, fi, su, hn, ho, hv)))

# a part of two parts
def goes.two(m: Maybe<&2, Me.St>, +b: Sh.Code, +d: Sh.Code, +n: U32) -> {T.Goes(T.Goes(m, b, n), d, n) == T.Goes(m, G.Seq(b, d), n) : Maybe<&2, Me.St>}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

def assoc(+a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +bs: Mm.Buffers, +rs: A.Areas()) -> {R.Run(G.Seq(G.Seq(a, b), d), n, us, vs, bs, rs) == R.Run(G.Seq(a, G.Seq(b, d)), n, us, vs, bs, rs) : Maybe<&2, Me.St>}:
  goes.two(R.Run(a, n, us, vs, bs, rs), b, d, n)

# an expression of two expressions
def two(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +a: U32, +b: U32, hx: {V.Num(x, n, vs, bs) == Some{a} : Maybe<&2, U32>}, hy: {V.Num(y, n, vs, bs) == Some{b} : Maybe<&2, U32>}) -> {V.Num(Sh.Exp.op{o, x, y}, n, vs, bs) == Me.Bin.eval(o, a, b) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, V.Num(x, n, vs, bs), Some{a}, hx) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, V.Num(y, n, vs, bs), b => Me.Bin.eval(o, a, b))) == Me.Bin.eval(o, a, b) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, V.Num(y, n, vs, bs), Some{b}, hy) : {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(o, a, b)) == Me.Bin.eval(o, a, b) : Maybe<&2, U32>}
  {==}

def three(+c: Sh.Exp, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +a: U32, +b: U32, +d: U32, hc: {V.Num(c, n, vs, bs) == Some{a} : Maybe<&2, U32>}, hx: {V.Num(x, n, vs, bs) == Some{b} : Maybe<&2, U32>}, hy: {V.Num(y, n, vs, bs) == Some{d} : Maybe<&2, U32>}) ->
    {V.Num(Sh.Exp.pick{c, x, y}, n, vs, bs) == Some{Me.Pick(a, b, d)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, V.Num(c, n, vs, bs), Some{a}, hc) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, V.Num(x, n, vs, bs), +b => Maybe.bind(&2, U32, U32, V.Num(y, n, vs, bs), d => Some{Me.Pick(a, b, d)}))) == Some{Me.Pick(a, b, d)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, V.Num(x, n, vs, bs), Some{b}, hx) : {Maybe.bind(&2, U32, U32, _, +b => Maybe.bind(&2, U32, U32, V.Num(y, n, vs, bs), d => Some{Me.Pick(a, b, d)})) == Some{Me.Pick(a, b, d)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, V.Num(y, n, vs, bs), Some{d}, hy) : {Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(a, b, d)}) == Some{Me.Pick(a, b, d)} : Maybe<&2, U32>}
  {==}

# a word of the buffer 0, wherever it is: s: where the slice of this lane starts
def word(+x: Sh.Exp, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +s: U32, +a: U32, hs: Bt.Vars.has(vs, G.Base(), s), hx: {V.Num(x, n, vs, bs) == Some{a} : Maybe<&2, U32>}) -> {V.Num(Sh.Exp.at{0, x}, n, vs, bs) == Me.Read(bs, 0, U32.add(s, a)) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Base(), 0), Some{s}, hs) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, V.Num(x, n, vs, bs), b => Some{U32.add(a, b)})), j => Me.Read(bs, 0, j)) == Me.Read(bs, 0, U32.add(s, a)) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, V.Num(x, n, vs, bs), Some{a}, hx) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, b => Some{U32.add(s, b)}), j => Me.Read(bs, 0, j)) == Me.Read(bs, 0, U32.add(s, a)) : Maybe<&2, U32>}
  {==}

# a question in a question
def two.if(q1: Bool, +q2: Bool, +t: Sh.Exp, +i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +tv: A.Val, +new: A.Val, +old: A.Val, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s),
    +ht: {V.Sx(t, us, fs, ps, rs) == Some{tv} : Maybe<&2, A.Val>}, +hq: {U32.is_ne(A.Real(tv, rs), 0) == q2 : Bool}, +hn: {V.Sx(e, us, fs, ps, rs) == Some{new} : Maybe<&2, A.Val>}, +ho: {V.Sx(Sh.Exp.var{i}, us, fs, ps, rs) == Some{old} : Maybe<&2, A.Val>}, hv: {Bool.pick(A.Val, q1 && q2, new, old) == v : A.Val}) ->
    {T.Goes(R.Run(Bool.pick(Sh.Code, q1, G.When(t, Ma.Let(i, e, Ma.End())), Ma.End()), n, us, vs, bs, rs), d, n) == R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>}:
  match q1:
    case True{}:
      when(q2, t, i, e, d, n, us, vs, fs, ps, bs, rs, s, tv, new, old, v, r, fi, su, ht, hq, hn, ho, hv)
    case False{}:
      %hv : {R.Run(d, n, us, vs, bs, rs) == R.Run(d, n, Con{V.Fact{i, _}, us}, vs, bs, rs) : Maybe<&2, Me.St>}
      %same(i, n, us, vs, fs, ps, bs, rs, s, old, r, fi, su, ho) : {R.Run(d, n, us, vs, bs, rs) == T.Code(d, n, _, bs) : Maybe<&2, Me.St>}
      {==}

def when.two(+q1: Bool, +q2: Bool, +t1: Sh.Exp, +t: Sh.Exp, +i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +t1v: A.Val, +tv: A.Val, +new: A.Val, +old: A.Val, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s),
    +h1: {V.Sx(t1, us, fs, ps, rs) == Some{t1v} : Maybe<&2, A.Val>}, +g1: {U32.is_ne(A.Real(t1v, rs), 0) == q1 : Bool}, +ht: {V.Sx(t, us, fs, ps, rs) == Some{tv} : Maybe<&2, A.Val>}, +hq: {U32.is_ne(A.Real(tv, rs), 0) == q2 : Bool}, +hn: {V.Sx(e, us, fs, ps, rs) == Some{new} : Maybe<&2, A.Val>}, +ho: {V.Sx(Sh.Exp.var{i}, us, fs, ps, rs) == Some{old} : Maybe<&2, A.Val>},
    +hv: {Bool.pick(A.Val, q1 && q2, new, old) == v : A.Val}) -> {R.Run(G.Seq(G.When(t1, G.When(t, Ma.Let(i, e, Ma.End()))), d), n, us, vs, bs, rs) == R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>}:
  +c = G.When(t, Ma.Let(i, e, Ma.End()))
  Equal.trans(Maybe<&2, Me.St>, R.Run(G.Seq(G.When(t1, c), d), n, us, vs, bs, rs), T.Goes(R.Run(Bool.pick(Sh.Code, U32.is_ne(A.Real(t1v, rs), 0), c, Ma.End()), n, us, vs, bs, rs), d, n), R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs),
    (%T.ask(t1, c, Ma.End(), n, us, vs, fs, ps, bs, rs, s, t1v, r, fi, su, h1) : {R.Run(G.Seq(G.When(t1, c), d), n, us, vs, bs, rs) == T.Goes(_, d, n) : Maybe<&2, Me.St>}; {==}),
    (%Equal.sym(Bool, U32.is_ne(A.Real(t1v, rs), 0), q1, g1) : {T.Goes(R.Run(Bool.pick(Sh.Code, _, c, Ma.End()), n, us, vs, bs, rs), d, n) == R.Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>};
     two.if(q1, q2, t, i, e, d, n, us, vs, fs, ps, bs, rs, s, tv, new, old, v, r, fi, su, ht, hq, hn, ho, hv)))
