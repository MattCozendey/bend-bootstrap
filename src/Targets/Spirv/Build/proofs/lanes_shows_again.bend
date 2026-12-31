# lanes: the end of a pass after the lane showed
# ==============================================
#
# After Show the lane looks at its last frame again and gives the values of the jump, which are those that it would have given before. LEMMA back: a list of variables that sets each of the others again hides them. LAW runs: the end of the
# pass from the state after Show, from its run without Show.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/pass_end.bend as Pe
import ./lanes_steps.bend as T
import ./lanes_lane_call.bend as Lc
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta

def Vs() -> Data:
  List<&2, U32>

# Variables that are set again
# ----------------------------

def under.if(q: Bool, +rs: Vs(), +ss: Vs(), +j: U32, +z: U32, +i: U32, +x: U32, +e: {U32.is_eq(j, i) == q : Bool}, +g: {Me.With(U32, rs, i, 0, x) == Me.With(U32, ss, i, 0, x) : Vs()}) -> {Me.With(U32, Me.With(U32, rs, j, 0, z), i, 0, x) == Me.With(U32, Me.With(U32, ss, j, 0, z), i, 0, x) : Vs()}:
  match q:
    case True{}:
      %Equal.sym(U32, j, i, Q.eq.of(j, i, e)) : {Me.With(U32, Me.With(U32, rs, _, 0, z), i, 0, x) == Me.With(U32, Me.With(U32, ss, _, 0, z), i, 0, x) : Vs()}
      Equal.trans(Vs(), Me.With(U32, Me.With(U32, rs, i, 0, z), i, 0, x), Me.With(U32, rs, i, 0, x), Me.With(U32, Me.With(U32, ss, i, 0, z), i, 0, x), Lv.twice(rs, i, 0, z, x), Equal.trans(Vs(), Me.With(U32, rs, i, 0, x), Me.With(U32, ss, i, 0, x), Me.With(U32, Me.With(U32, ss, i, 0, z), i, 0, x), g,
        Equal.sym(Vs(), Me.With(U32, Me.With(U32, ss, i, 0, z), i, 0, x), Me.With(U32, ss, i, 0, x), Lv.twice(ss, i, 0, z, x))))
    case False{}:
      Equal.trans(Vs(), Me.With(U32, Me.With(U32, rs, j, 0, z), i, 0, x), Me.With(U32, Me.With(U32, rs, i, 0, x), j, 0, z), Me.With(U32, Me.With(U32, ss, j, 0, z), i, 0, x), Lv.swap(rs, j, i, 0, z, x, e),
        Equal.trans(Vs(), Me.With(U32, Me.With(U32, rs, i, 0, x), j, 0, z), Me.With(U32, Me.With(U32, ss, i, 0, x), j, 0, z), Me.With(U32, Me.With(U32, ss, j, 0, z), i, 0, x), Equal.cong(Vs(), Vs(), u => Me.With(U32, u, j, 0, z), Me.With(U32, rs, i, 0, x), Me.With(U32, ss, i, 0, x), g),
          Equal.sym(Vs(), Me.With(U32, Me.With(U32, ss, j, 0, z), i, 0, x), Me.With(U32, Me.With(U32, ss, i, 0, x), j, 0, z), Lv.swap(ss, j, i, 0, z, x, e))))

def under(us: Le.Sets(), +vs: Vs(), +i: U32, +x: U32, +y: U32) -> {Me.With(U32, Le.Puts(us, Me.With(U32, vs, i, 0, y)), i, 0, x) == Me.With(U32, Le.Puts(us, vs), i, 0, x) : Vs()}:
  match us:
    case Nil{}:
      Lv.twice(vs, i, 0, y, x)
    case Con{Le.Known{+j, +z}, +rest}:
      under.if(U32.is_eq(j, i), Le.Puts(rest, Me.With(U32, vs, i, 0, y)), Le.Puts(rest, vs), j, z, i, x, {==}, under(rest, vs, i, x, y))

# us sets i
def Has(us: Le.Sets(), +i: U32) -> Bool:
  match us:
    case Nil{}:
      False{}
    case Con{Le.Known{j, _}, rest}:
      Bool.or(U32.is_eq(j, i), Has(rest, i))

def hide.if(q: Bool, +rest: Le.Sets(), +vs: Vs(), +j: U32, +z: U32, +i: U32, +y: U32, +e: {U32.is_eq(j, i) == q : Bool}, g: {Has(rest, i) == True{} : Bool} -> {Le.Puts(rest, Me.With(U32, vs, i, 0, y)) == Le.Puts(rest, vs) : Vs()}, w: {Bool.or(q, Has(rest, i)) == True{} : Bool}) -> {Me.With(U32, Le.Puts(rest, Me.With(U32, vs, i, 0, y)), j, 0, z) == Me.With(U32, Le.Puts(rest, vs), j, 0, z) : Vs()}:
  match q:
    case True{}:
      %Equal.sym(U32, j, i, Q.eq.of(j, i, e)) : {Me.With(U32, Le.Puts(rest, Me.With(U32, vs, i, 0, y)), _, 0, z) == Me.With(U32, Le.Puts(rest, vs), _, 0, z) : Vs()}
      under(rest, vs, i, z, y)
    case False{}:
      Equal.cong(Vs(), Vs(), u => Me.With(U32, u, j, 0, z), Le.Puts(rest, Me.With(U32, vs, i, 0, y)), Le.Puts(rest, vs), g(w))

def hide(us: Le.Sets(), +vs: Vs(), +i: U32, +y: U32, w: {Has(us, i) == True{} : Bool}) -> {Le.Puts(us, Me.With(U32, vs, i, 0, y)) == Le.Puts(us, vs) : Vs()}:
  match us w:
    case Nil{} w:
      K.ff({Me.With(U32, vs, i, 0, y) == vs : Vs()}, w)
    case Con{Le.Known{+j, +z}, +rest} w:
      hide.if(U32.is_eq(j, i), rest, vs, j, z, i, y, {==}, g => hide(rest, vs, i, y, g), w)

# the variables js as vs has them
def Olds(js: List<&2, U32>, +vs: Vs()) -> Le.Sets():
  match js:
    case Nil{}:
      Nil{}
    case Con{+i, rest}:
      Con{Le.Known{i, T.D(vs, i)}, Olds(rest, vs)}

def olds.if(q: Bool, +b: Bool, +c: Bool, g: {b == True{} : Bool} -> {c == True{} : Bool}, h: {Bool.or(q, b) == True{} : Bool}) -> {Bool.or(q, c) == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      g(h)

def olds(js: List<&2, U32>, +vs: Vs(), +i: U32, h: {Bt.Numbers.has(js, i) == True{} : Bool}) -> {Has(Olds(js, vs), i) == True{} : Bool}:
  match js h:
    case Nil{} h:
      h
    case Con{+k, +rest} h:
      olds.if(U32.is_eq(k, i), Bt.Numbers.has(rest, i), Has(Olds(rest, vs), i), g => olds(rest, vs, i, g), h)

def all.ok(js: List<&2, U32>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{i, rest}:
      Le.Ok(i) && all.ok(rest)

def olds.has(js: List<&2, U32>, +vs: Vs(), +r: Le.Room(vs), +o: {all.ok(js) == True{} : Bool}) -> Le.Has.all(Olds(js, vs), vs):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      (T.held(vs, i, r, K.and.l(Le.Ok(i), all.ok(rest), o)), olds.has(rest, vs, r, K.and.r(Le.Ok(i), all.ok(rest), o)))

def hides(us: Le.Sets(), +js: List<&2, U32>, +xs: Vs(), +vs: Vs(), +f: Le.Yes(Le.Sets.of(us, js))) -> {Le.Puts(Olds(js, xs), Le.Puts(us, vs)) == Le.Puts(Olds(js, xs), vs) : Vs()}:
  match us:
    case Nil{}:
      {==}
    case Con{Le.Known{+i, +x}, +rest}:
      Equal.trans(Vs(), Le.Puts(Olds(js, xs), Me.With(U32, Le.Puts(rest, vs), i, 0, x)), Le.Puts(Olds(js, xs), Le.Puts(rest, vs)), Le.Puts(Olds(js, xs), vs), hide(Olds(js, xs), Le.Puts(rest, vs), i, x, olds(js, xs, i, K.and.l(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), f))),
        hides(rest, js, xs, vs, K.and.r(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), f)))

# LEMMA
def back(+js: List<&2, U32>, +vs: Vs(), +ws: Vs(), +r: Le.Room(vs), +o: {all.ok(js) == True{} : Bool}, s: La.Sets(js, vs, ws)) -> {Le.Puts(Olds(js, vs), ws) == vs : Vs()}:
  match s:
    case (+us, (+e, (_, +f))):
      %Equal.sym(Vs(), ws, Le.Puts(us, vs), e) : {Le.Puts(Olds(js, vs), _) == vs : Vs()}
      Equal.trans(Vs(), Le.Puts(Olds(js, vs), Le.Puts(us, vs)), Le.Puts(Olds(js, vs), vs), vs, hides(us, js, vs, vs, f), Le.selfs(Olds(js, vs), vs, olds.has(js, vs, r, o)))

# A code that names none of the variables
# ---------------------------------------

def Frees(js: List<&2, U32>, +c: Sh.Code) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{i, rest}:
      Lv.Free(c, i) && Frees(rest, c)

def frees.if(q: Bool, +k: U32, +i: U32, +rest: List<&2, U32>, +c: Sh.Code, +e: {U32.is_eq(k, i) == q : Bool}, +w: {Lv.Free(c, k) && Frees(rest, c) == True{} : Bool}, next: {Bt.Numbers.has(rest, i) == True{} : Bool} -> {Lv.Free(c, i) == True{} : Bool}, h: {Bool.or(q, Bt.Numbers.has(rest, i)) == True{} : Bool}) -> {Lv.Free(c, i) == True{} : Bool}:
  match q:
    case True{}:
      %Q.eq.of(k, i, e) : {Lv.Free(c, _) == True{} : Bool}
      K.and.l(Lv.Free(c, k), Frees(rest, c), w)
    case False{}:
      next(h)

def frees(js: List<&2, U32>, +i: U32, +c: Sh.Code, +w: {Frees(js, c) == True{} : Bool}, h: {Bt.Numbers.has(js, i) == True{} : Bool}) -> {Lv.Free(c, i) == True{} : Bool}:
  match js h:
    case Nil{} h:
      K.ff({Lv.Free(c, i) == True{} : Bool}, h)
    case Con{+k, +rest} h:
      frees.if(U32.is_eq(k, i), k, i, rest, c, {==}, w, g => frees(rest, i, c, K.and.r(Lv.Free(c, k), Frees(rest, c), w), g), h)

def free(us: Le.Sets(), +js: List<&2, U32>, +c: Sh.Code, +w: {Frees(js, c) == True{} : Bool}, +f: Le.Yes(Le.Sets.of(us, js))) -> {Ta.Free(us, c) == True{} : Bool}:
  match us:
    case Nil{}:
      {==}
    case Con{Le.Known{+i, _}, +rest}:
      K.and.i(Lv.Free(c, i), Ta.Free(rest, c), frees(js, i, c, w, K.and.l(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), f)), free(rest, js, c, w, K.and.r(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), f)))

# The runs
# --------

# LEMMA: the last part from the variables vs with others ut, for which it ran from us
def end(+ut: Le.Sets(), +vs: Vs(), +us: Vs(), +ws: Vs(), +v: Mm.Buffers, +u: Mm.Buffers, +r: Le.Room(vs), +s: La.Sets(La.Late.vars(), vs, us), +w: {Ta.Free(ut, Ta.End.code()) == True{} : Bool}, h: Lv.Ran(Ta.End.code(), 0, us, v, ws, u)) -> Lv.Ran(Ta.End.code(), 0, Le.Puts(ut, vs), v, Le.Puts(ut, Le.Puts(Olds(La.Late.vars(), vs), ws)), u):
  +os = Olds(La.Late.vars(), vs)
  Ta.free(ut, Ta.End.code(), 0, vs, v, Le.Puts(os, ws), u, w, (%back(La.Late.vars(), vs, us, r, {==}, s) : Lv.Ran(Ta.End.code(), 0, _, v, Le.Puts(os, ws), u); Ta.free(os, Ta.End.code(), 0, us, v, ws, u, {==}, h)))

def cleared(+vs: Vs()) -> Vs():
  Me.With(U32, vs, G.Goes(), 0, 0)

def none(+vs: Vs()) -> Vs():
  Me.With(U32, cleared(vs), G.Again(), 0, 0)

def seq(+a: Sh.Code, +d: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, ha: Lv.Ran(a, 0, vs, v, us, u), hd: Lv.Ran(d, 0, us, u, ws, w)) -> Lv.Ran(G.Seq(a, d), 0, vs, v, ws, w):
  Equal.trans(Maybe<&2, Me.St>, Lv.Run(G.Seq(a, d), 0, vs, v), Lv.Run(d, 0, us, u), Some{Me.St{ws, w}}, Le.seq(a, d, 0, vs, v, us, u, ha), hd)

# LEMMA: with Again 1
def runs(+vs: Vs(), +v: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +a: Tw.Is(cleared(vs), G.Again(), 1), +top: Lv.Ran(G.Top(), 0, none(vs), v, us, u), +h: Lv.Ran(Ta.End.code(), 0, us, u, ws, w)) -> Lv.Ran(Lc.Quiet.code(), 0, vs, v, ws, w):
  +ask = Ta.asked(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Ma.End(), Ma.End(), cleared(vs), v, us, u, us, u, 1, a, top, {==})
  seq(Lc.Clear.code(), Lc.Tail.code(), vs, v, cleared(vs), v, ws, w, {==}, seq(G.Top.late(), Ta.End.code(), cleared(vs), v, us, u, ws, w, ask, h))

# LEMMA: with Again 0
def quiet(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +a: Tw.Is(cleared(vs), G.Again(), 0), +h: Lv.Ran(Ta.End.code(), 0, cleared(vs), v, ws, w)) -> Lv.Ran(Lc.Quiet.code(), 0, vs, v, ws, w):
  +ask = Ta.asked(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Ma.End(), Ma.End(), cleared(vs), v, cleared(vs), v, cleared(vs), v, 0, a, {==}, {==})
  seq(Lc.Clear.code(), Lc.Tail.code(), vs, v, cleared(vs), v, ws, w, {==}, seq(G.Top.late(), Ta.End.code(), cleared(vs), v, cleared(vs), v, ws, w, ask, h))
