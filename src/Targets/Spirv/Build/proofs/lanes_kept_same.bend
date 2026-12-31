import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/writes.bend as W
import ./lanes_lane.bend as La

# To save what is there changes no word
# =====================================
#
# A lane that has loaded its links and saves them at once (Kept.code of ./lanes_lane.bend) writes in each word what it holds. The trees of the memory may be others then, but all words are the same.

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Run(+c: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> End():
  Me.Code.run(G.Group.slice(c), n, 0, 0, vs, bs)

# the link k has the value x, and so has the variable i
type Held is Data:
  Held{k: U32, i: U32, x: U32}

def Code(hs: List<&2, Held>) -> Sh.Code:
  match hs:
    case Nil{}:
      Ma.End()
    case Con{Held{+k, +i, _}, rest}:
      G.Hold(G.K(k), G.V(i), Code(rest))

def Holds(hs: List<&2, Held>, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{Held{+k, +i, +x}, rest}:
      Gc.And(Gc.And({V.Num(G.M(G.K(k)), n, vs, bs) == Some{x} : Maybe<&2, U32>}, Bt.Vars.has(vs, i, x)), Holds(rest, n, vs, bs))

def At(c: Sh.Code) -> Sh.Exp:
  match c:
    case Sh.Code.put{_, a, _, _}:
      a
    case _:
      G.K(0)

def Mk(+k: U32) -> Sh.Code:
  G.Group.slice(G.Hold(G.K(k), G.K(0), Ma.End()))

# where the link k is
def Place(+k: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Maybe<&2, U32>:
  Me.Exp.eval(At(Mk(k)), n, vs, bs)

# One write
# ---------

def near(p: Bool, q: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, +b: U32, +i: U32, +ep: {U32.is_eq(b, 0) == p : Bool}, +eq: {U32.is_eq(i, j) == q : Bool}, e: {Bool.or(Bool.not(p), Bool.not(q)) == False{} : Bool}, +w: {Me.Write(bs, 0, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, +h: {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  match p q e:
    case False{} _ e:
      K.ft({Me.Read(cs, b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}, e)
    case True{} False{} e:
      K.ft({Me.Read(cs, b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}, e)
    case True{} True{} _:
      %Equal.sym(U32, b, 0, No.eq.of(b, 0, ep)) : {Me.Read(cs, _, i) == Me.Read(bs, _, i) : Maybe<&2, U32>}
      %Equal.sym(U32, i, j, No.eq.of(i, j, eq)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Some{x}, Me.Read(bs, 0, j), W.there(bs, 0, j, x, cs, w), Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, j), Some{x}, h))

def word.if(z: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, +b: U32, +i: U32, +e: {W.Apart(0, j, b, i) == z : Bool}, +w: {Me.Write(bs, 0, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, +h: {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  match z:
    case True{}:
      W.other(bs, 0, j, x, cs, b, i, w, e)
    case False{}:
      near(U32.is_eq(b, 0), U32.is_eq(i, j), bs, cs, j, x, b, i, {==}, {==}, e, w, h)

def word(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, +b: U32, +i: U32, +w: {Me.Write(bs, 0, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, +h: {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  word.if(W.Apart(0, j, b, i), bs, cs, j, x, b, i, {==}, w, h)

# the others are held in the memory after it
def num(m: Maybe<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, +y: U32, +w: {Me.Write(bs, 0, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, +h: {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}, g: {Maybe.bind(&2, U32, U32, m, a => Me.Read(bs, 0, a)) == Some{y} : Maybe<&2, U32>}) -> {Maybe.bind(&2, U32, U32, m, a => Me.Read(cs, 0, a)) == Some{y} : Maybe<&2, U32>}:
  match m:
    case None{}:
      g
    case Some{+a}:
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, a), Me.Read(bs, 0, a), Some{y}, word(bs, cs, j, x, 0, a, w, h), g)

def holds(hs: List<&2, Held>, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, +w: {Me.Write(bs, 0, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, +h: {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}, a: Holds(hs, n, vs, bs)) -> Holds(hs, n, vs, cs):
  match hs a:
    case Nil{} _:
      Unit{}
    case Con{Held{+k, +i, +y}, +rest} Tuple{Tuple{+g, +v}, more}:
      ((num(Place(k, n, vs, bs), bs, cs, j, x, y, w, h, g), v), holds(rest, n, vs, bs, cs, j, x, w, h, more))

# All of them
# -----------

def put(m: Maybe<&2, U32>, +x: U32, +bs: Mm.Buffers, h: {Maybe.bind(&2, U32, U32, m, a => Me.Read(bs, 0, a)) == Some{x} : Maybe<&2, U32>}) -> Sigma<&2, &2, U32, j => K.P2({m == Some{j} : Maybe<&2, U32>}, {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>})>:
  match m:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, U32, j => K.P2({None{} == Some{j} : Maybe<&2, U32>}, {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>})>, x, h)
    case Some{+a}:
      (a, ({==}, h))

def wrote(w: Maybe<&2, Mm.Buffers>, +rest: List<&2, Held>, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St, +b: U32, +i: U32, +j: U32, +x: U32, +e: {Me.Write(bs, 0, j, x) == w : Maybe<&2, Mm.Buffers>}, +hr: {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}, +more: Holds(rest, n, vs, bs), run: {Maybe.bind(&2, Mm.Buffers, Me.St, w, cs => Run(Code(rest), n, vs, cs)) == Some{y} : End()},
    go: @+cs: Mm.Buffers -> Holds(rest, n, vs, cs) -> {Run(Code(rest), n, vs, cs) == Some{y} : End()} -> {Me.Read(C.St.bs(y), b, i) == Me.Read(cs, b, i) : Maybe<&2, U32>}) -> {Me.Read(C.St.bs(y), b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  match w:
    case None{}:
      K.none.some(Me.St, {Me.Read(C.St.bs(y), b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}, y, run)
    case Some{+cs}:
      Equal.trans(Maybe<&2, U32>, Me.Read(C.St.bs(y), b, i), Me.Read(cs, b, i), Me.Read(bs, b, i), go(cs)(holds(rest, n, vs, bs, cs, j, x, e, hr, more))(run), word(bs, cs, j, x, b, i, e, hr))

def placed(+rest: List<&2, Held>, +k: U32, +v: U32, +x: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St, +b: U32, +i: U32, +hv: Bt.Vars.has(vs, v, x), +more: Holds(rest, n, vs, bs), +run: {Run(Code(Con{Held{k, v, x}, rest}), n, vs, bs) == Some{y} : End()}, p: Sigma<&2, &2, U32, j => K.P2({Place(k, n, vs, bs) == Some{j} : Maybe<&2, U32>}, {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>})>,
    go: @+cs: Mm.Buffers -> Holds(rest, n, vs, cs) -> {Run(Code(rest), n, vs, cs) == Some{y} : End()} -> {Me.Read(C.St.bs(y), b, i) == Me.Read(cs, b, i) : Maybe<&2, U32>}) -> {Me.Read(C.St.bs(y), b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  match p:
    case Tuple{+j, Tuple{+ej, +hr}}:
      wrote(Me.Write(bs, 0, j, x), rest, n, vs, bs, y, b, i, j, x, {==}, hr, more, (%hv : {Maybe.bind(&2, U32, Me.St, _, z => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, j, z), cs => Run(Code(rest), n, vs, cs))) == Some{y} : End()};
        %ej : {Maybe.bind(&2, U32, Me.St, _, +q => Maybe.bind(&2, U32, Me.St, Me.At(U32, vs, v, 0), z => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, q, z), cs => Run(Code(rest), n, vs, cs)))) == Some{y} : End()}; run), go)

# LEMMA. y: the state after it
def same(hs: List<&2, Held>, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St, +b: U32, +i: U32, +a: Holds(hs, n, vs, bs), run: {Run(Code(hs), n, vs, bs) == Some{y} : End()}) -> {Me.Read(C.St.bs(y), b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  match hs a run:
    case Nil{} _ run:
      %K.some.inj(Me.St, Me.St{vs, bs}, y, run) : {Me.Read(C.St.bs(_), b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}
      {==}
    case Con{Held{+k, +v, +x}, +rest} Tuple{Tuple{+g, +hv}, +more} +run:
      placed(rest, k, v, x, n, vs, bs, y, b, i, hv, more, run, put(Place(k, n, vs, bs), x, bs, g), cs => m => r => same(rest, n, vs, cs, y, b, i, m, r))

# What a lane keeps
# -----------------

def Six(+m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32) -> List<&2, Held>:
  [Held{45, G.Ripe(), rp}, Held{20, G.Ent(), m}, Held{21, G.Join(), jo}, Held{22, G.Spec(), se}, Held{44, G.Fc(), fc}, Held{G.At.ready(), G.Ready(), rd}]

# cs: the memory after it
def Kept(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, Held>, hs => Hp.Ex(U32, n => Hp.Ex(Xs(), vs => Hp.Ex(Me.St, y => Gc.And(Holds(hs, n, vs, bs), Gc.And({Run(Code(hs), n, vs, bs) == Some{y} : End()}, {C.St.bs(y) == cs : Mm.Buffers}))))))

def read.one(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +i: U32, k: Kept(bs, cs)) -> {Me.Read(cs, b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  match k:
    case Tuple{+hs, Tuple{+n, Tuple{+vs, Tuple{+y, Tuple{+a, Tuple{+run, +e}}}}}}:
      %e : {Me.Read(_, b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}
      same(hs, n, vs, bs, y, b, i, a, run)

# one of the two is the memory after it
def Same(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.Alt(Kept(bs, cs), Kept(cs, bs))

def flip(+bs: Mm.Buffers, +cs: Mm.Buffers, k: Same(bs, cs)) -> Same(cs, bs):
  match k:
    case Inl{+a}:
      Inr{a}
    case Inr{+a}:
      Inl{a}

# LEMMA. What the one has, the other one has too
def read(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +i: U32, +x: U32, k: Same(bs, cs), h: {Me.Read(cs, b, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, b, i) == Some{x} : Maybe<&2, U32>}:
  match k:
    case Inl{+a}:
      Equal.trans(Maybe<&2, U32>, Me.Read(bs, b, i), Me.Read(cs, b, i), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(cs, b, i), Me.Read(bs, b, i), read.one(bs, cs, b, i, a)), h)
    case Inr{+a}:
      Equal.trans(Maybe<&2, U32>, Me.Read(bs, b, i), Me.Read(cs, b, i), Some{x}, read.one(cs, bs, b, i, a), h)

# LEMMA. Kept.code gives such a memory
def saved(+m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St, +a: Holds(Six(m, jo, se, rd, fc, rp), n, vs, bs), +run: {Run(La.Kept.code(), n, vs, bs) == Some{y} : End()}) -> Same(bs, C.St.bs(y)):
  Inl{(Six(m, jo, se, rd, fc, rp), (n, (vs, (y, (a, (run, {==}))))))}

# The sizes
# ---------

def sized.wrote(w: Maybe<&2, Mm.Buffers>, +rest: List<&2, Held>, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St, +b: U32, +j: U32, +x: U32, +e: {Me.Write(bs, 0, j, x) == w : Maybe<&2, Mm.Buffers>}, +hr: {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}, +more: Holds(rest, n, vs, bs), run: {Maybe.bind(&2, Mm.Buffers, Me.St, w, cs => Run(Code(rest), n, vs, cs)) == Some{y} : End()},
    go: @+cs: Mm.Buffers -> Holds(rest, n, vs, cs) -> {Run(Code(rest), n, vs, cs) == Some{y} : End()} -> {W.Size(C.St.bs(y), b) == W.Size(cs, b) : Maybe<&2, U32>}) -> {W.Size(C.St.bs(y), b) == W.Size(bs, b) : Maybe<&2, U32>}:
  match w:
    case None{}:
      K.none.some(Me.St, {W.Size(C.St.bs(y), b) == W.Size(bs, b) : Maybe<&2, U32>}, y, run)
    case Some{+cs}:
      Equal.trans(Maybe<&2, U32>, W.Size(C.St.bs(y), b), W.Size(cs, b), W.Size(bs, b), go(cs)(holds(rest, n, vs, bs, cs, j, x, e, hr, more))(run), W.size(bs, 0, j, x, cs, b, e))

def sized.placed(+rest: List<&2, Held>, +k: U32, +v: U32, +x: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St, +b: U32, +hv: Bt.Vars.has(vs, v, x), +more: Holds(rest, n, vs, bs), +run: {Run(Code(Con{Held{k, v, x}, rest}), n, vs, bs) == Some{y} : End()}, p: Sigma<&2, &2, U32, j => K.P2({Place(k, n, vs, bs) == Some{j} : Maybe<&2, U32>}, {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>})>,
    go: @+cs: Mm.Buffers -> Holds(rest, n, vs, cs) -> {Run(Code(rest), n, vs, cs) == Some{y} : End()} -> {W.Size(C.St.bs(y), b) == W.Size(cs, b) : Maybe<&2, U32>}) -> {W.Size(C.St.bs(y), b) == W.Size(bs, b) : Maybe<&2, U32>}:
  match p:
    case Tuple{+j, Tuple{+ej, +hr}}:
      sized.wrote(Me.Write(bs, 0, j, x), rest, n, vs, bs, y, b, j, x, {==}, hr, more, (%hv : {Maybe.bind(&2, U32, Me.St, _, z => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, j, z), cs => Run(Code(rest), n, vs, cs))) == Some{y} : End()};
        %ej : {Maybe.bind(&2, U32, Me.St, _, +q => Maybe.bind(&2, U32, Me.St, Me.At(U32, vs, v, 0), z => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, q, z), cs => Run(Code(rest), n, vs, cs)))) == Some{y} : End()}; run), go)

def sized(hs: List<&2, Held>, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St, +b: U32, +a: Holds(hs, n, vs, bs), run: {Run(Code(hs), n, vs, bs) == Some{y} : End()}) -> {W.Size(C.St.bs(y), b) == W.Size(bs, b) : Maybe<&2, U32>}:
  match hs a run:
    case Nil{} _ run:
      %K.some.inj(Me.St, Me.St{vs, bs}, y, run) : {W.Size(C.St.bs(_), b) == W.Size(bs, b) : Maybe<&2, U32>}
      {==}
    case Con{Held{+k, +v, +x}, +rest} Tuple{Tuple{+g, +hv}, +more} +run:
      sized.placed(rest, k, v, x, n, vs, bs, y, b, hv, more, run, put(Place(k, n, vs, bs), x, bs, g), cs => m => r => sized(rest, n, vs, cs, y, b, m, r))

def size.one(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, k: Kept(bs, cs)) -> {W.Size(cs, b) == W.Size(bs, b) : Maybe<&2, U32>}:
  match k:
    case Tuple{+hs, Tuple{+n, Tuple{+vs, Tuple{+y, Tuple{+a, Tuple{+run, +e}}}}}}:
      %e : {W.Size(_, b) == W.Size(bs, b) : Maybe<&2, U32>}
      sized(hs, n, vs, bs, y, b, a, run)

# LEMMA. Both have the same size
def size(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, k: Same(bs, cs)) -> {W.Size(cs, b) == W.Size(bs, b) : Maybe<&2, U32>}:
  match k:
    case Inl{+a}:
      size.one(bs, cs, b, a)
    case Inr{+a}:
      Equal.sym(Maybe<&2, U32>, W.Size(bs, b), W.Size(cs, b), size.one(cs, bs, b, a))
