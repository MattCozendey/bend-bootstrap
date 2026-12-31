import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ./together.bend as T
import ./together_order.bend as Or
import ./writes.bend as W

# A run that needs only control and the code of the program
# =========================================================
#
# When a code comes to its end in a memory that has these two buffers alone, it touches no other one, as a word that is not there has no meaning. So with all buffers it does the same, and the others are the very same
# after it. A lane without work is such a run: no proof about its words has to speak of the memory and the arrays.

def Buf() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Empty.buffers() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.none{}}

def Two(a: Buf(), b: Buf()) -> Mm.Buffers:
  match a b:
    case None{} None{}:
      Empty.buffers()
    case Some{d} None{}:
      Mm.Buffers.with(Empty.buffers(), 0, d)
    case None{} Some{e}:
      Mm.Buffers.with(Empty.buffers(), 3, e)
    case Some{d} Some{e}:
      Mm.Buffers.with(Mm.Buffers.with(Empty.buffers(), 0, d), 3, e)

# control and the code of the program
def Only(+m: Mm.Buffers) -> Mm.Buffers:
  Two(Mm.Buffers.at(m, 0), Mm.Buffers.at(m, 3))

# the code has no write into the code of the program
def Spares(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Spares(d)
    case Sh.Code.put{b, _, _, d}:
      Bool.not(U32.is_eq(3, b)) && Spares(d)
    case Sh.Code.if{_, a, b, d}:
      Spares(a) && (Spares(b) && Spares(d))
    case Sh.Code.switch{_, a, d}:
      Spares(a) && Spares(d)
    case Sh.Code.case{a, d}:
      Spares(a) && Spares(d)

def Same(+m: Mm.Buffers, +cs: Mm.Buffers, +k: U32) -> Data:
  {Mm.Buffers.at(cs, k) == Mm.Buffers.at(m, k) : Buf()}

# all buffers but control are the very same
def Stay(+m: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  K.P2(Same(m, cs, 1), K.P2(Same(m, cs, 2), Same(m, cs, 3)))

def stay.self(+m: Mm.Buffers) -> Stay(m, m):
  ({==}, ({==}, {==}))

def stay.then(+a: Mm.Buffers, +b: Mm.Buffers, +c: Mm.Buffers, h: Stay(a, b), g: Stay(b, c)) -> Stay(a, c):
  (h1, (h2, h3)) = h
  (g1, (g2, g3)) = g
  (Equal.trans(Buf(), Mm.Buffers.at(c, 1), Mm.Buffers.at(b, 1), Mm.Buffers.at(a, 1), g1, h1), (Equal.trans(Buf(), Mm.Buffers.at(c, 2), Mm.Buffers.at(b, 2), Mm.Buffers.at(a, 2), g2, h2), Equal.trans(Buf(), Mm.Buffers.at(c, 3), Mm.Buffers.at(b, 3), Mm.Buffers.at(a, 3), g3, h3)))

# r: the run with all buffers. s: how the run ends that has the two
def Gives(+r: End(), s: Me.St, +m: Mm.Buffers) -> Data:
  match s:
    case Me.St{+ws, +ds}:
      Sigma<&2, &2, Mm.Buffers, cs => K.P2({r == Some{Me.St{ws, cs}} : End()}, K.P2({ds == Only(cs) : Mm.Buffers}, Stay(m, cs)))>

# The two buffers
# ---------------

def two.first(a: Buf(), b: Buf()) -> {Mm.Buffers.at(Two(a, b), 0) == a : Buf()}:
  match a b:
    case None{} None{}:
      {==}
    case Some{d} None{}:
      {==}
    case None{} Some{e}:
      {==}
    case Some{d} Some{e}:
      {==}

def two.last(a: Buf(), b: Buf()) -> {Mm.Buffers.at(Two(a, b), 3) == b : Buf()}:
  match a b:
    case None{} None{}:
      {==}
    case Some{d} None{}:
      {==}
    case None{} Some{e}:
      {==}
    case Some{d} Some{e}:
      {==}

def empty.at(k: U32) -> {Mm.Buffers.at(Empty.buffers(), k) == None{} : Buf()}:
  match k:
    case U32{WCon{False{}, _}}:
      {==}
    case U32{WCon{True{}, _}}:
      {==}

def two.other(a: Buf(), b: Buf(), +k: U32, +h: {U32.is_eq(k, 0) == False{} : Bool}, +g: {U32.is_eq(k, 3) == False{} : Bool}) -> {Mm.Buffers.at(Two(a, b), k) == None{} : Buf()}:
  match a b:
    case None{} None{}:
      empty.at(k)
    case Some{+d} None{}:
      Equal.trans(Buf(), Mm.Buffers.at(Mm.Buffers.with(Empty.buffers(), 0, d), k), Mm.Buffers.at(Empty.buffers(), k), None{}, W.with.other(Empty.buffers(), 0, d, k, h), empty.at(k))
    case None{} Some{+e}:
      Equal.trans(Buf(), Mm.Buffers.at(Mm.Buffers.with(Empty.buffers(), 3, e), k), Mm.Buffers.at(Empty.buffers(), k), None{}, W.with.other(Empty.buffers(), 3, e, k, g), empty.at(k))
    case Some{+d} Some{+e}:
      +m = Mm.Buffers.with(Empty.buffers(), 0, d)
      Equal.trans(Buf(), Mm.Buffers.at(Mm.Buffers.with(m, 3, e), k), Mm.Buffers.at(m, k), None{}, W.with.other(m, 3, e, k, g), Equal.trans(Buf(), Mm.Buffers.at(m, k), Mm.Buffers.at(Empty.buffers(), k), None{}, W.with.other(Empty.buffers(), 0, d, k, h), empty.at(k)))

def two.write(+d: Mm.Buffer, +x: Mm.Buffer, b: Buf()) -> {Mm.Buffers.with(Two(Some{d}, b), 0, x) == Two(Some{x}, b) : Mm.Buffers}:
  match b:
    case None{}:
      {==}
    case Some{e}:
      {==}

# One word
# --------

def near(+m: Mm.Buffers, +k: U32, +j: U32, +x: U32, +e: {Mm.Buffers.at(Only(m), k) == Mm.Buffers.at(m, k) : Buf()}, h: {Me.Read(Only(m), k, j) == Some{x} : Mu()}) -> {Me.Read(m, k, j) == Some{x} : Mu()}:
  (%e : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, j)) == Some{x} : Mu()}; h)

def read.of(p: Bool, q: Bool, +m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +ep: {U32.is_eq(b, 0) == p : Bool}, +eq: {U32.is_eq(b, 3) == q : Bool}, h: {Me.Read(Only(m), b, j) == Some{x} : Mu()}) -> {Me.Read(m, b, j) == Some{x} : Mu()}:
  match p q:
    case True{} _:
      %Equal.sym(U32, b, 0, No.eq.of(b, 0, ep)) : {Me.Read(m, _, j) == Some{x} : Mu()}
      near(m, 0, j, x, two.first(Mm.Buffers.at(m, 0), Mm.Buffers.at(m, 3)), (%No.eq.of(b, 0, ep) : {Me.Read(Only(m), _, j) == Some{x} : Mu()}; h))
    case False{} True{}:
      %Equal.sym(U32, b, 3, No.eq.of(b, 3, eq)) : {Me.Read(m, _, j) == Some{x} : Mu()}
      near(m, 3, j, x, two.last(Mm.Buffers.at(m, 0), Mm.Buffers.at(m, 3)), (%No.eq.of(b, 3, eq) : {Me.Read(Only(m), _, j) == Some{x} : Mu()}; h))
    case False{} False{}:
      K.none.some(U32, ({Me.Read(m, b, j) == Some{x} : Mu()}), x, (%two.other(Mm.Buffers.at(m, 0), Mm.Buffers.at(m, 3), b, ep, eq) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, j)) == Some{x} : Mu()}; h))

def read(+m: Mm.Buffers, +b: U32, +j: U32, +x: U32, h: {Me.Read(Only(m), b, j) == Some{x} : Mu()}) -> {Me.Read(m, b, j) == Some{x} : Mu()}:
  read.of(U32.is_eq(b, 0), U32.is_eq(b, 3), m, b, j, x, {==}, {==}, h)

# the memory after a write
def Wrote(+m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +ds: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({Me.Write(m, b, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, K.P2({ds == Only(cs) : Mm.Buffers}, Stay(m, cs)))>

def wrote.has(z: Bool, +m: Mm.Buffers, +j: U32, +x: U32, +ds: Mm.Buffers, +d: Mm.Buffer, +e: {Mm.Buffers.at(m, 0) == Some{d} : Buf()}, +ez: {Me.Has(d, j) == z : Bool},
  h: {Bool.pick(Maybe<&2, Mm.Buffers>, z, Some{Mm.Buffers.with(Two(Some{d}, Mm.Buffers.at(m, 3)), 0, Mm.Buffer.with_word(d, j, Me.Word.of(x)))}, None{}) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> Wrote(m, 0, j, x, ds):
  match z:
    case False{}:
      K.none.some(Mm.Buffers, Wrote(m, 0, j, x, ds), ds, h)
    case True{}:
      +y = Mm.Buffer.with_word(d, j, Me.Word.of(x))
      +cs = Mm.Buffers.with(m, 0, y)
      +e3 = {W.with.other(m, 0, y, 3, {==}) : Same(m, cs, 3)}
      (cs, ((%Equal.sym(Buf(), Mm.Buffers.at(m, 0), Some{d}, e) : {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, c => Me.Write.of(m, 0, j, x, c)) == Some{cs} : Maybe<&2, Mm.Buffers>}; %Equal.sym(Bool, Me.Has(d, j), True{}, ez) : {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{cs}, None{}) == Some{cs} : Maybe<&2, Mm.Buffers>}; {==}),
        ((%K.some.inj(Mm.Buffers, Mm.Buffers.with(Two(Some{d}, Mm.Buffers.at(m, 3)), 0, y), ds, h) : {_ == Only(cs) : Mm.Buffers};
          %Equal.sym(Buf(), Mm.Buffers.at(cs, 0), Some{y}, W.with.same(m, 0, y)) : {Mm.Buffers.with(Two(Some{d}, Mm.Buffers.at(m, 3)), 0, y) == Two(_, Mm.Buffers.at(cs, 3)) : Mm.Buffers};
          %Equal.sym(Buf(), Mm.Buffers.at(cs, 3), Mm.Buffers.at(m, 3), e3) : {Mm.Buffers.with(Two(Some{d}, Mm.Buffers.at(m, 3)), 0, y) == Two(Some{y}, _) : Mm.Buffers};
          two.write(d, y, Mm.Buffers.at(m, 3))),
          (W.with.other(m, 0, y, 1, {==}), (W.with.other(m, 0, y, 2, {==}), e3)))))

def wrote.at(a: Buf(), +m: Mm.Buffers, +j: U32, +x: U32, +ds: Mm.Buffers, +e: {Mm.Buffers.at(m, 0) == a : Buf()}, h: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, c => Me.Write.of(Two(a, Mm.Buffers.at(m, 3)), 0, j, x, c)) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> Wrote(m, 0, j, x, ds):
  match a:
    case None{}:
      K.none.some(Mm.Buffers, Wrote(m, 0, j, x, ds), ds, h)
    case Some{+d}:
      wrote.has(Me.Has(d, j), m, j, x, ds, d, e, {==}, h)

def wrote.of(p: Bool, +m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +ds: Mm.Buffers, +ep: {U32.is_eq(b, 0) == p : Bool}, +eq: {U32.is_eq(b, 3) == False{} : Bool}, h: {Me.Write(Only(m), b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> Wrote(m, b, j, x, ds):
  match p:
    case True{}:
      %Equal.sym(U32, b, 0, No.eq.of(b, 0, ep)) : Wrote(m, _, j, x, ds)
      wrote.at(Mm.Buffers.at(m, 0), m, j, x, ds, {==}, (%two.first(Mm.Buffers.at(m, 0), Mm.Buffers.at(m, 3)) : {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, c => Me.Write.of(Only(m), 0, j, x, c)) == Some{ds} : Maybe<&2, Mm.Buffers>}; (%No.eq.of(b, 0, ep) : {Me.Write(Only(m), _, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}; h)))
    case False{}:
      K.none.some(Mm.Buffers, Wrote(m, b, j, x, ds), ds, (%two.other(Mm.Buffers.at(m, 0), Mm.Buffers.at(m, 3), b, ep, eq) : {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, c => Me.Write.of(Only(m), b, j, x, c)) == Some{ds} : Maybe<&2, Mm.Buffers>}; h))

def not.of(a: Bool, h: Yes(Bool.not(a))) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ff(({True{} == False{} : Bool}), h)
    case False{}:
      {==}

def write(+m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +ds: Mm.Buffers, +g: Yes(Bool.not(U32.is_eq(3, b))), h: {Me.Write(Only(m), b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> Wrote(m, b, j, x, ds):
  wrote.of(U32.is_eq(b, 0), m, b, j, x, ds, {==}, Equal.trans(Bool, U32.is_eq(b, 3), U32.is_eq(3, b), False{}, Or.eq.sym(b, 3), not.of(U32.is_eq(3, b), g)), h)

# A code
# ------

def exp(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, n, vs, Only(m)) == Some{x} : Mu()}) -> {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}:
  match e:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{_}:
      h
    case Sh.Exp.lane{}:
      h
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, ({Me.Exp.eval(Sh.Exp.at{b, i}, n, vs, m) == Some{x} : Mu()}), Me.Exp.eval(i, n, vs, Only(m)), j => Me.Read(Only(m), b, j), x, h,
        +j => +p => +q => (%Equal.sym(Mu(), Me.Exp.eval(i, n, vs, m), Some{j}, exp(i, n, vs, m, j, p)) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(m, b, j)) == Some{x} : Mu()}; read(m, b, j, x, q)))
    case Sh.Exp.op{+o, +a, +b}:
      X.given(U32, U32, ({Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, m) == Some{x} : Mu()}), Me.Exp.eval(a, n, vs, Only(m)), +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, Only(m)), z => Me.Bin.eval(o, y, z)), x, h,
        +y => +p => +q => X.given(U32, U32, ({Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, m) == Some{x} : Mu()}), Me.Exp.eval(b, n, vs, Only(m)), z => Me.Bin.eval(o, y, z), x, q,
          +z => +p2 => +q2 => (%Equal.sym(Mu(), Me.Exp.eval(a, n, vs, m), Some{y}, exp(a, n, vs, m, y, p)) : {Maybe.bind(&2, U32, U32, _, +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, m), z => Me.Bin.eval(o, y, z))) == Some{x} : Mu()};
            %Equal.sym(Mu(), Me.Exp.eval(b, n, vs, m), Some{z}, exp(b, n, vs, m, z, p2)) : {Maybe.bind(&2, U32, U32, _, z => Me.Bin.eval(o, y, z)) == Some{x} : Mu()}; q2)))
    case Sh.Exp.ones{+a}:
      X.given(U32, U32, ({Me.Exp.eval(Sh.Exp.ones{a}, n, vs, m) == Some{x} : Mu()}), Me.Exp.eval(a, n, vs, Only(m)), y => Some{Me.Ones(y)}, x, h,
        +y => +p => +q => (%Equal.sym(Mu(), Me.Exp.eval(a, n, vs, m), Some{y}, exp(a, n, vs, m, y, p)) : {Maybe.bind(&2, U32, U32, _, y => Some{Me.Ones(y)}) == Some{x} : Mu()}; q))
    case Sh.Exp.pick{+c, +a, +b}:
      X.given(U32, U32, ({Me.Exp.eval(Sh.Exp.pick{c, a, b}, n, vs, m) == Some{x} : Mu()}), Me.Exp.eval(c, n, vs, Only(m)), +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(a, n, vs, Only(m)), +z => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, Only(m)), w => Some{Me.Pick(y, z, w)})), x, h,
        +y => +p => +q => X.given(U32, U32, ({Me.Exp.eval(Sh.Exp.pick{c, a, b}, n, vs, m) == Some{x} : Mu()}), Me.Exp.eval(a, n, vs, Only(m)), +z => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, Only(m)), w => Some{Me.Pick(y, z, w)}), x, q,
          +z => +p2 => +q2 => X.given(U32, U32, ({Me.Exp.eval(Sh.Exp.pick{c, a, b}, n, vs, m) == Some{x} : Mu()}), Me.Exp.eval(b, n, vs, Only(m)), w => Some{Me.Pick(y, z, w)}, x, q2,
            +w => +p3 => +q3 => (%Equal.sym(Mu(), Me.Exp.eval(c, n, vs, m), Some{y}, exp(c, n, vs, m, y, p)) : {Maybe.bind(&2, U32, U32, _, +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(a, n, vs, m), +z => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, m), w => Some{Me.Pick(y, z, w)}))) == Some{x} : Mu()};
              %Equal.sym(Mu(), Me.Exp.eval(a, n, vs, m), Some{z}, exp(a, n, vs, m, z, p2)) : {Maybe.bind(&2, U32, U32, _, +z => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, m), w => Some{Me.Pick(y, z, w)})) == Some{x} : Mu()};
              %Equal.sym(Mu(), Me.Exp.eval(b, n, vs, m), Some{w}, exp(b, n, vs, m, w, p3)) : {Maybe.bind(&2, U32, U32, _, w => Some{Me.Pick(y, z, w)}) == Some{x} : Mu()}; q3))))

# what comes after the memory cs, where only control was written since m
def since(-r: End(), s: Me.St, +m: Mm.Buffers, +cs: Mm.Buffers, +k: Stay(m, cs), h: Gives(r, s, cs)) -> Gives(r, s, m):
  match s h:
    case Me.St{+us, +ds} Tuple{+es, Tuple{q, Tuple{o, g}}}:
      (es, (q, (o, stay.then(m, cs, es, k, g))))

# the value of an expression, then f
def after(-f: U32 -> End(), +e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, s: Me.St, +p: {Me.Exp.eval(e, n, vs, Only(m)) == Some{x} : Mu()}, h: Gives(f(x), s, m)) -> Gives(Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), f), s, m):
  %Equal.sym(Mu(), Me.Exp.eval(e, n, vs, m), Some{x}, exp(e, n, vs, m, x, p)) : Gives(Maybe.bind(&2, U32, Me.St, _, f), s, m)
  h

# a write, then the rest
def put.then(+b: U32, +j: U32, +x: U32, -f: Mm.Buffers -> End(), +m: Mm.Buffers, +ds: Mm.Buffers, +s: Me.St, w: Wrote(m, b, j, x, ds), k: @+cs: Mm.Buffers -> @+o: {ds == Only(cs) : Mm.Buffers} -> Gives(f(cs), s, cs)) -> Gives(Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), f), s, m):
  match w:
    case Tuple{+cs, Tuple{+e, Tuple{+o, +g}}}:
      %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, b, j, x), Some{cs}, e) : Gives(Maybe.bind(&2, Mm.Buffers, Me.St, _, f), s, m)
      since(f(cs), s, m, cs, g, k(cs)(o))

# a run, then another one
def run.then(+r: End(), -f: List<&2, U32> -> Mm.Buffers -> End(), +ws: List<&2, U32>, +m: Mm.Buffers, +ds: Mm.Buffers, +s: Me.St, x: Gives(r, Me.St{ws, ds}, m), k: @+cs: Mm.Buffers -> @+o: {ds == Only(cs) : Mm.Buffers} -> Gives(f(ws)(cs), s, cs)) -> Gives(Me.St.then(r, f), s, m):
  match x:
    case Tuple{+cs, Tuple{+e, Tuple{+o, +g}}}:
      %Equal.sym(End(), r, Some{Me.St{ws, cs}}, e) : Gives(Me.St.then(_, f), s, m)
      since(f(ws)(cs), s, m, cs, g, k(cs)(o))

def picked(z: Bool, +a: End(), +b: End(), -a2: End(), -b2: End(), +s: Me.St, +m: Mm.Buffers, h: {Bool.pick(End(), z, a2, b2) == Some{s} : End()}, fa: {a2 == Some{s} : End()} -> Gives(a, s, m), fb: {b2 == Some{s} : End()} -> Gives(b, s, m)) -> Gives(Bool.pick(End(), z, a, b), s, m):
  match z:
    case True{}:
      fa(h)
    case False{}:
      fb(h)

def ended(+vs: List<&2, U32>, +m: Mm.Buffers, s: Me.St, h: {Some{Me.St{vs, Only(m)}} == Some{s} : End()}) -> Gives(Some{Me.St{vs, m}}, s, m):
  %K.some.inj(Me.St, Me.St{vs, Only(m)}, s, h) : Gives(Some{Me.St{vs, m}}, _, m)
  (m, ({==}, ({==}, stay.self(m))))

# LAW: a code that comes to its end with these two buffers does the same with all, and leaves the others
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +w: Yes(Spares(c)), h: {Me.Code.run(c, n, k, i, vs, Only(m)) == Some{s} : End()}) -> Gives(Me.Code.run(c, n, k, i, vs, m), s, m):
  match c:
    case Sh.Code.end{}:
      ended(vs, m, s, h)
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Gives(Me.Code.run(Sh.Code.set{v, e, d}, n, k, i, vs, m), s, m), Me.Exp.eval(e, n, vs, Only(m)), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), Only(m)), s, h,
        +x => +p => +q => after(x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), e, n, vs, m, x, s, p, code(d, n, k, i, Me.With(U32, vs, v, 0, x), m, s, w, q)))
    case Sh.Code.put{+b, +a, +e, +d}:
      X.given(U32, Me.St, Gives(Me.Code.run(Sh.Code.put{b, a, e, d}, n, k, i, vs, m), s, m), Me.Exp.eval(a, n, vs, Only(m)), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, Only(m)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(Only(m), b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs))), s, h,
        +j => +p => +q => after(+j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs))), a, n, vs, m, j, s, p,
          X.given(U32, Me.St, Gives(Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs))), s, m), Me.Exp.eval(e, n, vs, Only(m)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(Only(m), b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)), s, q,
            +x => +p2 => +q2 => after(x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)), e, n, vs, m, x, s, p2,
              X.given(Mm.Buffers, Me.St, Gives(Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)), s, m), Me.Write(Only(m), b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs), s, q2,
                +ds => +p3 => +q3 => put.then(b, j, x, cs => Me.Code.run(d, n, k, i, vs, cs), m, ds, s, write(m, b, j, x, ds, K.and.l(Bool.not(U32.is_eq(3, b)), Spares(d), w), p3),
                  +cs => +o => code(d, n, k, i, vs, cs, s, K.and.r(Bool.not(U32.is_eq(3, b)), Spares(d), w), (%o : {Me.Code.run(d, n, k, i, vs, _) == Some{s} : End()}; q3))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +wr = K.and.r(Spares(a), Spares(b) && Spares(d), w)
      X.given(U32, Me.St, Gives(Me.Code.run(Sh.Code.if{t, a, b, d}, n, k, i, vs, m), s, m), Me.Exp.eval(t, n, vs, Only(m)), x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, Only(m)), Me.Code.run(b, n, k, i, vs, Only(m))), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        +x => +p => +q => after(x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), t, n, vs, m, x, s, p,
          C.ran(Gives(Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, m), Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, Only(m)), Me.Code.run(b, n, k, i, vs, Only(m))), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
            +us => +ds => +p2 => +q2 => run.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), us, m, ds, s,
              picked(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Me.Code.run(a, n, k, i, vs, Only(m)), Me.Code.run(b, n, k, i, vs, Only(m)), Me.St{us, ds}, m, p2,
                h1 => code(a, n, k, i, vs, m, Me.St{us, ds}, K.and.l(Spares(a), Spares(b) && Spares(d), w), h1), h1 => code(b, n, k, i, vs, m, Me.St{us, ds}, K.and.l(Spares(b), Spares(d), wr), h1)),
              +cs => +o => code(d, n, k, i, us, cs, s, K.and.r(Spares(b), Spares(d), wr), (%o : {Me.Code.run(d, n, k, i, us, _) == Some{s} : End()}; q2))))))
    case Sh.Code.switch{+e, +a, +d}:
      X.given(U32, Me.St, Gives(Me.Code.run(Sh.Code.switch{e, a, d}, n, k, i, vs, m), s, m), Me.Exp.eval(e, n, vs, Only(m)), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, Only(m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        +x => +p => +q => after(x => Me.St.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), e, n, vs, m, x, s, p,
          C.ran(Gives(Me.St.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, m), Me.Code.run(a, n, x, 0, vs, Only(m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
            +us => +ds => +p2 => +q2 => run.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs), us, m, ds, s, code(a, n, x, 0, vs, m, Me.St{us, ds}, K.and.l(Spares(a), Spares(d), w), p2),
              +cs => +o => code(d, n, k, i, us, cs, s, K.and.r(Spares(a), Spares(d), w), (%o : {Me.Code.run(d, n, k, i, us, _) == Some{s} : End()}; q2))))))
    case Sh.Code.case{+a, +d}:
      picked(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(d, n, k, U32.inc(i), vs, m), Me.Code.run(a, n, k, i, vs, Only(m)), Me.Code.run(d, n, k, U32.inc(i), vs, Only(m)), s, m, h,
        h1 => code(a, n, k, i, vs, m, s, K.and.l(Spares(a), Spares(d), w), h1), h1 => code(d, n, k, U32.inc(i), vs, m, s, K.and.r(Spares(a), Spares(d), w), h1))

# A loop, and a whole lane
# ------------------------

def last(z: Bool, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, h: {Bool.pick(End(), z, None{}, Some{Me.St{vs, Only(m)}}) == Some{s} : End()}) -> Gives(Bool.pick(End(), z, None{}, Some{Me.St{vs, m}}), s, m):
  match z:
    case True{}:
      K.none.some(Me.St, Gives(None{}, s, m), s, h)
    case False{}:
      ended(vs, m, s, h)

def loop(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +w: Yes(Spares(b)), h: {Lo.Loop.run(k, t, b, n, vs, Only(m)) == Some{s} : End()}) -> Gives(Lo.Loop.run(k, t, b, n, vs, m), s, m):
  match k:
    case 0n:
      X.given(U32, Me.St, Gives(Lo.Loop.run(0n, t, b, n, vs, m), s, m), Me.Exp.eval(t, n, vs, Only(m)), x => Bool.pick(End(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, Only(m)}}), s, h,
        +x => +p => +q => after(x => Bool.pick(End(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), t, n, vs, m, x, s, p, last(U32.is_ne(x, 0), vs, m, s, q)))
    case 1n++j:
      X.given(U32, Me.St, Gives(Lo.Loop.run(1n+j, t, b, n, vs, m), s, m), Me.Exp.eval(t, n, vs, Only(m)), x => Bool.pick(End(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, Only(m)), us => cs => Lo.Loop.run(j, t, b, n, us, cs)), Some{Me.St{vs, Only(m)}}), s, h,
        +x => +p => +q => after(x => Bool.pick(End(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), us => cs => Lo.Loop.run(j, t, b, n, us, cs)), Some{Me.St{vs, m}}), t, n, vs, m, x, s, p,
          picked(U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), us => cs => Lo.Loop.run(j, t, b, n, us, cs)), Some{Me.St{vs, m}}, Me.St.then(Me.Code.run(b, n, 0, 0, vs, Only(m)), us => cs => Lo.Loop.run(j, t, b, n, us, cs)), Some{Me.St{vs, Only(m)}}, s, m, q,
            h1 => C.ran(Gives(Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), us => cs => Lo.Loop.run(j, t, b, n, us, cs)), s, m), Me.Code.run(b, n, 0, 0, vs, Only(m)), us => cs => Lo.Loop.run(j, t, b, n, us, cs), s, h1,
              +us => +ds => +p2 => +q2 => run.then(Me.Code.run(b, n, 0, 0, vs, m), us => cs => Lo.Loop.run(j, t, b, n, us, cs), us, m, ds, s, code(b, n, 0, 0, vs, m, Me.St{us, ds}, w, p2),
                +cs => +o => loop(j, t, b, n, us, cs, s, w, (%o : {Lo.Loop.run(j, t, b, n, us, _) == Some{s} : End()}; q2)))),
            h1 => ended(vs, m, s, h1))))

# the three codes of a shader have no write into the code of the program
def Shader.spares(s: Sh.Shader) -> Bool:
  match s:
    case Sh.Shader{_, a, _, b, c}:
      Spares(a) && (Spares(b) && Spares(c))

# LAW: a lane that comes to its end with these two buffers does the same with all, and leaves the others
def lane(d: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers, +s: Me.St, +w: Yes(Shader.spares(d)), h: {T.Run(d, vs, k, n, Only(m)) == Some{s} : End()}) -> Gives(T.Run(d, vs, k, n, m), s, m):
  match d:
    case Sh.Shader{+z, +a, +t, +b, +c}:
      +wr = K.and.r(Spares(a), Spares(b) && Spares(c), w)
      C.ran(Gives(T.Run(Sh.Shader{z, a, t, b, c}, vs, k, n, m), s, m), Me.St.then(Me.Code.run(a, n, 0, 0, vs, Only(m)), us => cs => Lo.Loop.run(k, t, b, n, us, cs)), us => cs => Me.Code.run(c, n, 0, 0, us, cs), s, h,
        +us => +ds => +p => +q => run.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), us => cs => Lo.Loop.run(k, t, b, n, us, cs)), us => cs => Me.Code.run(c, n, 0, 0, us, cs), us, m, ds, s,
          C.ran(Gives(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), us => cs => Lo.Loop.run(k, t, b, n, us, cs)), Me.St{us, ds}, m), Me.Code.run(a, n, 0, 0, vs, Only(m)), us => cs => Lo.Loop.run(k, t, b, n, us, cs), Me.St{us, ds}, p,
            +xs => +es => +p2 => +q2 => run.then(Me.Code.run(a, n, 0, 0, vs, m), us => cs => Lo.Loop.run(k, t, b, n, us, cs), xs, m, es, Me.St{us, ds}, code(a, n, 0, 0, vs, m, Me.St{xs, es}, K.and.l(Spares(a), Spares(b) && Spares(c), w), p2),
              +cs => +o => loop(k, t, b, n, xs, cs, Me.St{us, ds}, K.and.l(Spares(b), Spares(c), wr), (%o : {Lo.Loop.run(k, t, b, n, xs, _) == Some{Me.St{us, ds}} : End()}; q2)))),
          +cs => +o => code(c, n, 0, 0, us, cs, s, K.and.r(Spares(b), Spares(c), wr), (%o : {Me.Code.run(c, n, 0, 0, us, _) == Some{s} : End()}; q))))
