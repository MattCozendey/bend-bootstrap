# X2: what an answer of the host leaves, and how the first module starts
# ======================================================================
#
# LEMMA codes: Codes.law of ./lanes_x2_ask.bend. No answer touches buffer 3, where the code is. LEMMA starts: Starts.law there. The word 1 is 0, so the host starts the first module.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/wait_lanes.bend as Gl
import ../../Model/impl.bend as Sv
import ../../Model/shared/decode.bend as De
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/wait_tree.bend as Gt
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_boots_host.bend as H
import ./lanes_loop.bend as Lo
import ./lanes_wait_starts.bend as Wt
import ./lanes_x2.bend as X
import ./lanes_x2_wait.bend as Xw
import ./lanes_x2_once.bend as O
import ./lanes_x2_pages.bend as Pg
import ./lanes_x2_ask.bend as Ak

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# The code
# --------

def Same(+m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {Mm.Buffers.at(u, 3) == Mm.Buffers.at(m, 3) : MB()}

def Each(+m: Mm.Buffers, r: MS()) -> Data:
  match r:
    case None{}:
      Unit
    case Some{u}:
      Same(m, u)

def word(+m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, h: Same(m, u)) -> Same(m, Sv.Spirv.with_control(u, i, x)):
  Equal.trans(MB(), Mm.Buffers.at(Sv.Spirv.with_control(u, i, x), 3), Mm.Buffers.at(u, 3), Mm.Buffers.at(m, 3), H.other(u, i, x, 3, {==}), h)

def put.has(q: Bool, +m: Mm.Buffers, +c1: Mm.Buffers, +d: Mm.Buffer, h: Same(m, c1)) -> Each(m, Bool.pick(MS(), q, Some{Mm.Buffers.with(c1, 1, d)}, None{})):
  match q:
    case True{}:
      Equal.trans(MB(), Mm.Buffers.at(Mm.Buffers.with(c1, 1, d), 3), Mm.Buffers.at(c1, 3), Mm.Buffers.at(m, 3), W.with.other(c1, 1, d, 3, {==}), h)
    case False{}:
      Unit{}

def put.of(b: MB(), +m: Mm.Buffers, +c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, h: Same(m, c1)) -> Each(m, H.Input(c1, a, k, xs, b)):
  match b:
    case None{}:
      Unit{}
    case Some{+d}:
      put.has(Sv.Spirv.has(d, a, k), m, c1, Sv.Spirv.write(xs, Ln.U32.div4(a), d), h)

def put.if(q: Bool, +m: Mm.Buffers, +c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, h: Same(m, c1)) -> Each(m, Bool.pick(MS(), q, Some{c1}, H.Input(c1, a, k, xs, Mm.Buffers.at(c1, 1)))):
  match q:
    case True{}:
      h
    case False{}:
      put.of(Mm.Buffers.at(c1, 1), m, c1, a, k, xs, h)

def put(+m: Mm.Buffers, +a: U32, +i: U32, +xs: List<&2, Word(8n)>) -> Each(m, Sv.Spirv.put(m, a, i, xs)):
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  put.if(U32.is_lt(i, k), m, Sv.Spirv.with_control(m, 4, k), a, k, xs, word(m, m, 4, k, {==}))

def pages(b: Mm.Buffer, +m: Mm.Buffers, +a: U32, +p: U32, +n: {U32.is_eq(3, a) == False{} : Bool}) -> Same(m, Sv.Spirv.with_pages(m, a, b, p)):
  match b:
    case Mm.Buffer{+z, +ws, +cs}:
      word(m, Mm.Buffers.with(m, a, H.Page(Mm.Buffer{z, ws, cs}, p)), 4, p, W.with.other(m, a, H.Page(Mm.Buffer{z, ws, cs}, p), 3, n))

def grow.of(b: MB(), +m: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +n: {U32.is_eq(3, a) == False{} : Bool}) -> Each(m, H.Grow(m, a, i, x, most, b)):
  match b:
    case None{}:
      Unit{}
    case Some{+d}:
      pages(d, m, a, H.Grown(x, i, most, d), n)

def grow.if(q: Bool, +m: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +e: {U32.is_lt(a, 3) == q : Bool}) -> Each(m, Bool.pick(MS(), q, H.Grow(m, a, i, x, most, Mm.Buffers.at(m, a)), None{})):
  match q e:
    case True{} l:
      grow.of(Mm.Buffers.at(m, a), m, a, i, x, most, Pg.three.of(a, c => {U32.is_eq(3, c) == False{} : Bool}, l, {==}, {==}, {==}))
    case False{} _:
      Unit{}

def granted(q: Bool, +m: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +most: U32) -> Each(m, Md.Granted.if(q, m, a, i, x, most)):
  match q:
    case True{}:
      grow.if(U32.is_lt(a, 3), m, a, i, x, most, {==})
    case False{}:
      word(m, m, 4, 0, {==})

def Told(+m: Mm.Buffers, r: Maybe<&2, X.Told>) -> Data:
  match r:
    case None{}:
      Unit
    case Some{X.Told{u, _, _}}:
      Same(m, u)

def told(r: MS(), +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), h: Each(m, r)) -> Told(m, X.Told.with(r, xs, qs)):
  match r h:
    case None{} _:
      Unit{}
    case Some{+u} f:
      f

def told.input(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +xs: X.Bs(), +qs: X.Bs()) -> Told(m, X.Told.input(ok, m, a, n, x, xs, qs)):
  match ok:
    case True{}:
      told(Sv.Spirv.put(m, a, n, x), m, Bool.pick(X.Bs(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs, put(m, a, n, x))
    case False{}:
      Unit{}

def told.ask(x: Maybe<&2, List<&2, Word(8n)>>, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs()) -> Told(m, X.Told.ask(x, m, xs, qs)):
  match x:
    case Some{+y}:
      {==}
    case None{}:
      Unit{}

def answer(q: X.Asking, +m: Mm.Buffers, +a: U32, +n: U32, xs: X.Bs(), +qs: X.Bs(), +most: U32) -> Told(m, X.Answer(q, m, a, n, xs, qs, most)):
  match q xs:
    case X.Asking.none{} +ys:
      {==}
    case X.Asking.input{} Con{+x, +ys}:
      told.input(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, ys, qs)
    case X.Asking.input{} Nil{}:
      Unit{}
    case X.Asking.said{} +ys:
      told.ask(Sv.Spirv.said(m, a, n), m, ys, qs)
    case X.Asking.pages{+x} +ys:
      told(Md.Granted(m, a, n, x, most), m, ys, qs, granted(Md.Has.host(most), m, a, n, x, Md.Cap(most)))

# LEMMA
def codes() -> Ak.Codes.law():
  +z => +q => +m => +xs => +qs => +m1 => +xs1 => +qs1 => +e => c =>
    Equal.trans(MB(), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), Mm.Buffers.at(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3), (%e : Told(m, _); answer(q, m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), xs, qs, X.Fixed.most(z))), c)

# The start
# ---------

def Go(+z: X.Fixed, +ps: List<&2, Sv.Spirv.Part>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers) -> Data:
  {Lo.Next.is_go(Sv.Spirv.dispatch(Sv.Spirv.Host{ps, X.Fixed.groups(z), X.Fixed.most(z)}, bs, order, ts, gs, xs, qs)) == True{} : Bool}

def starts.at(+z: X.Fixed, +n: Nat, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +hw: Gc.Le(1249n, n), +de: {De.Module.decode(G.Wait.words(), [1852399981, 0]) == Some{Gt.Module(n)} : Maybe<&2, Sx.Module>}, +one: {Sv.Spirv.control(bs, 1) == 0 : U32}, h: Xw.One(z)) ->
  {Lo.Next.is_go(Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs)) == True{} : Bool}:
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+ea, Tuple{+ep, _}}}}:
      +e1 = {Xw.part.is(G.Wait.words(), n, a, de, ea) : {Wt.Wait.part(n) == a : Sv.Spirv.Part}}
      +e2 = {(%Equal.sym(Sv.Spirv.Part, Wt.Wait.part(n), a, e1) : {X.Made.parts(X.Fixed.m(z)) == [_, b] : List<&2, Sv.Spirv.Part>}; ep) : {X.Made.parts(X.Fixed.m(z)) == [Wt.Wait.part(n), b] : List<&2, Sv.Spirv.Part>}}
      %Equal.sym(List<&2, Sv.Spirv.Part>, X.Made.parts(X.Fixed.m(z)), [Wt.Wait.part(n), b], e2) : Go(z, _, order, ts, gs, xs, qs, bs)
      %Equal.sym(Sv.Spirv.Next, Sv.Spirv.dispatch(Sv.Spirv.Host{[Wt.Wait.part(n), b], X.Fixed.groups(z), X.Fixed.most(z)}, bs, order, ts, gs, xs, qs), Sv.Spirv.Next.go{Sv.Spirv.State{Wt.Begun(n, Sv.Spirv.groups(ts, X.Fixed.groups(z)), Sv.Spirv.turn(ts), bs), Gl.Code(n), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}},
        Wt.goes(b, n, X.Fixed.groups(z), X.Fixed.most(z), bs, order, ts, gs, xs, qs, one, Wt.begins(Sv.Spirv.turn(ts), n, hw))) : {Lo.Next.is_go(_) == True{} : Bool}
      {==}

def named(+ts: X.Rounds(), +bs: Mm.Buffers, +b: Bool, +m: Mm.Buffers, +one: S.Control.is(Ak.Buf(bs, ts), 1, 0), h: X.One.like(True{}, b, Ak.Buf(bs, ts), m)) -> {Sv.Spirv.control(bs, 1) == 0 : U32}:
  match h:
    case Tuple{_, Tuple{+size, Tuple{Tuple{+rm, _}, Tuple{+n, Tuple{+a, Tuple{+st, _}}}}}}:
      Wt.names(size, bs, Sv.Spirv.turn(ts), rm, K.p2.fst({W.Size(Ak.Buf(bs, ts), 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, {W.Size(Md.Ready(m, n), 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, O.sizes(a, Ak.Buf(bs, ts), Md.Ready(m, n), size, st)), one)

# LEMMA
def starts() -> Ak.Starts.law():
  +z => +order => +ts => +gs => +xs => +qs => +bs => fine => +b => +m => lk => one => starts.at(z, Xw.Len(), order, ts, gs, xs, qs, bs, Xw.words(), Gt.tree(), named(ts, bs, b, m, one, lk), Xw.one.of(z, fine))
