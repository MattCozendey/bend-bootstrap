import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/lane.bend as L
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/code.bend as C
import ../../../Shader/proofs/loop.bend as Lo
import ../../../Shader/proofs/shader.bend as S
import ../../impl.bend as Ma
import ../run.bend as R
import ../together.bend as T
import ../may_loose.bend as My
import ../may_wide.bend as Wd
import ../touched.bend as To
import ../wait.bend as Wa
import ../group_turn.bend as Gt
import ../../../../../Shared/proofs/u32.bend as U
import ./model.bend as Md
import ./serve.bend as Sr
import ./turns.bend as Tu
import ./sure.bend as Su
import ./may.bend as Hm

# A dispatch of the machine touches no word of the question
# =========================================================
#
# LEMMA dispatch: when each turn of a run touches only the words of control that it may (./may.bend), the touches of each dispatch are fine for the module that counts and asks
# (Touches.are_fine of ../wait.bend): the premise `fine` of its lemma `wait`.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# From the check of a turn to the check of the question
# -----------------------------------------------------

def among(hs: Wa.Words(), +i: U32) -> {My.Among(hs, i) == Wa.Words.has(hs, i) : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      %among(rest, i) : {(U32.is_eq(h, i) || My.Among(rest, i)) == (U32.is_eq(h, i) || _) : Bool}
      {==}

def off(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def not.of(b: Bool, h: {b == False{} : Bool}) -> Yes(Bool.not(b)):
  match b:
    case True{}:
      K.ft(Yes(False{}), h)
    case False{}:
      {==}

# each word of hs is one of the question
def Part(hs: Wa.Words()) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{+h, rest}:
      Wa.Words.has(Wa.Asks(), h) && Part(rest)

def part.pick(b: Bool, +h: U32, +ws: Wa.Words(), k: Yes(Wa.Words.has(Wa.Asks(), h)), +g: Yes(Part(ws))) -> Yes(Part(Bool.pick(Wa.Words(), b, ws, Con{h, ws}))):
  match b:
    case True{}:
      g
    case False{}:
      K.and.i(Wa.Words.has(Wa.Asks(), h), Part(ws), k, g)

def part.less(hs: Wa.Words(), +q: U32, h: Yes(Part(hs))) -> Yes(Part(Wa.Words.less(hs, q))):
  match hs h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} +h0:
      part.pick(U32.is_eq(x, q), x, Wa.Words.less(rest, q), K.and.l(Wa.Words.has(Wa.Asks(), x), Part(rest), h0), part.less(rest, q, K.and.r(Wa.Words.has(Wa.Asks(), x), Part(rest), h0)))

def part.not.if(b: Bool, +x: U32, +i: U32, +c: Bool, e: {U32.is_eq(x, i) == b : Bool}, k: Yes(Wa.Words.has(Wa.Asks(), x)), n: {Wa.Words.has(Wa.Asks(), i) == False{} : Bool}, g: {c == False{} : Bool}) -> {(b || c) == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Wa.Words.has(Wa.Asks(), i), False{},
        Equal.sym(Bool, Wa.Words.has(Wa.Asks(), i), True{}, (%U.u32.eq(x, i, e) : Yes(Wa.Words.has(Wa.Asks(), _)); k)), n))
    case False{}:
      g

# a word that is not of the question is not in hs
def part.not(hs: Wa.Words(), +i: U32, h: Yes(Part(hs)), +n: {Wa.Words.has(Wa.Asks(), i) == False{} : Bool}) -> {Wa.Words.has(hs, i) == False{} : Bool}:
  match hs h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} +h0:
      part.not.if(U32.is_eq(x, i), x, i, Wa.Words.has(rest, i), {==}, K.and.l(Wa.Words.has(Wa.Asks(), x), Part(rest), h0), n, part.not(rest, i, K.and.r(Wa.Words.has(Wa.Asks(), x), Part(rest), h0), n))

# A touch of another buffer
# -------------------------

def cases.yes(n: Nat) -> Sr.Cases(n, _ => {True{} == True{} : Bool}):
  match n:
    case 0n: {==}
    case 1n+p: (r => {==}, cases.yes(p))

def other(k: Bool, w: Word(Nu.n32()), +i: U32, +hs: Wa.Words(), z: {Sr.Zero(Nu.n32(), w) == False{} : Bool}) -> Yes(Wa.Touch.is_fine(T.Touch{k, U32{w}, i}, hs)):
  match k:
    case True{}:
      Sr.lowest(Nu.n32(), x => {Wa.Touch.is_fine(T.Touch{True{}, U32{x}, i}, hs) == True{} : Bool}, w, z, cases.yes(Nu.n32()))
    case False{}:
      Sr.lowest(Nu.n32(), x => {Wa.Touch.is_fine(T.Touch{False{}, U32{x}, i}, hs) == True{} : Bool}, w, z, cases.yes(Nu.n32()))

def not.or(a: Bool, +b: Bool, h: Yes(Bool.not(a || b))) -> Yes(Bool.not(b)):
  match a:
    case True{}:
      K.ff(Yes(Bool.not(b)), h)
    case False{}:
      h

def not.under(a: Bool, +b: Bool, +c: Bool, h: Yes(Bool.not(a || (b || c)))) -> Yes(Bool.not(a || c)):
  match a:
    case True{}:
      K.ff(Yes(False{}), h)
    case False{}:
      not.or(b, c, h)

# a turn does not read the word 3 either
def zero.may(k: Bool, +i: U32, +two: U32, h: Yes(Wd.Touch.may(two, T.Touch{k, 0, i}))) -> Yes(Wa.Touch.is_fine(T.Touch{k, 0, i}, Wa.Asks())):
  match k h:
    case True{} h0:
      (%among(Wa.Asks.own(), i) : Yes(Bool.not(_)); Wd.shorter([1, 46, 47, 48, 49], [2, 6, 7, 8, 9, 10], i, K.and.l(Bool.not(My.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10], i)), U32.is_lt(i, 128) || U32.is_lt(i, My.End(two)), h0)))
    case False{} h0:
      (%among(Wa.Asks(), i) : Yes(Bool.not(_)); not.under(U32.is_eq(1, i), U32.is_eq(3, i), My.Among([46, 47, 48, 49], i), K.and.l(Bool.not(My.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(My.Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), K.and.l(My.Reads(i), My.Under(two, i), h0))))

def touch.may(z: Bool, k: Bool, +w: Word(Nu.n32()), +i: U32, +two: U32, +e: {Sr.Zero(Nu.n32(), w) == z : Bool}, +h: Yes(Wd.Touch.may(two, T.Touch{k, U32{w}, i}))) -> Yes(Wa.Touch.is_fine(T.Touch{k, U32{w}, i}, Wa.Asks())):
  match z:
    case True{}:
      +o = Sr.zero.is(Nu.n32(), w, e)
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), o) : Yes(Wa.Touch.is_fine(T.Touch{k, U32{_}, i}, Wa.Asks()))
      zero.may(k, i, two, (%o : Yes(Wd.Touch.may(two, T.Touch{k, U32{_}, i})); h))
    case False{}:
      other(k, w, i, Wa.Asks(), e)

def zero.part(k: Bool, +i: U32, +hs: Wa.Words(), +p: Yes(Part(hs)), h: Yes(Wa.Touch.is_fine(T.Touch{k, 0, i}, Wa.Asks()))) -> Yes(Wa.Touch.is_fine(T.Touch{k, 0, i}, hs)):
  match k h:
    case True{} h0:
      h0
    case False{} h0:
      not.of(Wa.Words.has(hs, i), part.not(hs, i, p, off(Wa.Words.has(Wa.Asks(), i), h0)))

def touch.part(z: Bool, k: Bool, +w: Word(Nu.n32()), +i: U32, +hs: Wa.Words(), +e: {Sr.Zero(Nu.n32(), w) == z : Bool}, +p: Yes(Part(hs)), +h: Yes(Wa.Touch.is_fine(T.Touch{k, U32{w}, i}, Wa.Asks()))) -> Yes(Wa.Touch.is_fine(T.Touch{k, U32{w}, i}, hs)):
  match z:
    case True{}:
      +o = Sr.zero.is(Nu.n32(), w, e)
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), o) : Yes(Wa.Touch.is_fine(T.Touch{k, U32{_}, i}, hs))
      zero.part(k, i, hs, p, (%o : Yes(Wa.Touch.is_fine(T.Touch{k, U32{_}, i}, Wa.Asks())); h))
    case False{}:
      other(k, w, i, hs, e)

# Touches
# -------

def Free(ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Wa.Touch.is_fine(t, Wa.Asks()) && Free(rest)

def free.may(ts: T.Touches(), +two: U32, h: Yes(Wd.Touches.may(two, ts))) -> Yes(Free(ts)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{T.Touch{+k, U32{+w}, +i}, +rest} +h0:
      K.and.i(Wa.Touch.is_fine(T.Touch{k, U32{w}, i}, Wa.Asks()), Free(rest), touch.may(Sr.Zero(Nu.n32(), w), k, w, i, two, {==}, K.and.l(Wd.Touch.may(two, T.Touch{k, U32{w}, i}), Wd.Touches.may(two, rest), h0)),
        free.may(rest, two, K.and.r(Wd.Touch.may(two, T.Touch{k, U32{w}, i}), Wd.Touches.may(two, rest), h0)))

def free.both(xs: T.Touches(), +ys: T.Touches(), h: Yes(Free(xs)), g: Yes(Free(ys))) -> Yes(Free(T.Both(xs, ys))):
  match xs h:
    case Nil{} _:
      g
    case Con{+t, +rest} +h0:
      K.and.i(Wa.Touch.is_fine(t, Wa.Asks()), Free(T.Both(rest, ys)), K.and.l(Wa.Touch.is_fine(t, Wa.Asks()), Free(rest), h0), free.both(rest, ys, K.and.r(Wa.Touch.is_fine(t, Wa.Asks()), Free(rest), h0), g))

def left.pick(b: Bool, +hs: Wa.Words(), +i: U32, +p: Yes(Part(hs))) -> Yes(Part(Bool.pick(Wa.Words(), b, Wa.Words.less(hs, i), hs))):
  match b:
    case True{}:
      part.less(hs, i, p)
    case False{}:
      p

def left.part(k: Bool, +b: U32, +i: U32, +hs: Wa.Words(), +p: Yes(Part(hs))) -> Yes(Part(Wa.Touch.left(T.Touch{k, b, i}, hs))):
  match k:
    case True{}:
      left.pick(U32.is_eq(b, 0), hs, i, p)
    case False{}:
      p

def fine.of(ts: T.Touches(), +hs: Wa.Words(), +p: Yes(Part(hs)), h: Yes(Free(ts))) -> Yes(Wa.Touches.are_fine(ts, hs)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{T.Touch{+k, U32{+w}, +i}, +rest} +h0:
      +t : T.Touch = T.Touch{k, U32{w}, i}
      K.and.i(Wa.Touch.is_fine(t, hs), Wa.Touches.are_fine(rest, Wa.Touch.left(t, hs)), touch.part(Sr.Zero(Nu.n32(), w), k, w, i, hs, {==}, p, K.and.l(Wa.Touch.is_fine(t, Wa.Asks()), Free(rest), h0)),
        fine.of(rest, Wa.Touch.left(t, hs), left.part(k, U32{w}, i, hs, p), K.and.r(Wa.Touch.is_fine(t, Wa.Asks()), Free(rest), h0)))

# The turns
# ---------

def Again(+p: Nat, +r: Md.Rest, +most: U32) -> Type:
  @+vs: List<&2, U32> -> @+m: Mm.Buffers -> @+b: Nat -> L.Le(p, b) -> Yes(Hm.Steps.may(p, Md.Cfg.on{vs, m, b, r}, most)) -> Yes(Free(T.Loop.touches(p, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, m)))

def loop.after(y: Maybe<&2, Me.St>, +p: Nat, +q: Nat, +r: Md.Rest, +most: U32, +le: L.Le(p, q), h: Yes(Hm.Steps.may(p, Md.On(y, q, r), most)), ih: Again(p, r, most)) ->
  Yes(Free(T.After(y, ws => ds => T.Loop.touches(p, Ma.V(Ma.Run()), Ma.Turn(), 0, ws, ds)))):
  match y h:
    case None{} _:
      {==}
    case Some{Me.St{+ws, +ds}} h0:
      ih(ws)(ds)(q)(le)(h0)

def loop.turn(b: Nat, +p: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32, +le: L.Le(1n+p, b), +t: Yes(Su.Turn.may(vs, m, r)), h: Yes(Hm.Steps.may(p, Md.Turn(b, vs, m, r), most)), ih: Again(p, r, most)) ->
  Yes(Free(T.Both(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), T.After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => T.Loop.touches(p, Ma.V(Ma.Run()), Ma.Turn(), 0, ws, ds))))):
  match b le h:
    case 0n le0 _:
      K.ff(Yes(Free(T.Both(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), T.After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => T.Loop.touches(p, Ma.V(Ma.Run()), Ma.Turn(), 0, ws, ds))))), le0)
    case 1n++q +le0 h0:
      free.both(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), T.After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => T.Loop.touches(p, Ma.V(Ma.Run()), Ma.Turn(), 0, ws, ds)),
        free.may(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), Maybe.default(&2, U32, Me.At(U32, vs, Ma.Two(), 0), 0), Su.touches(vs, m, r, t)),
        loop.after(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), p, q, r, most, le0, h0, ih))

def loop.pick(z: Bool, +w: Word(Nu.n32()), +p: Nat, +b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32, +n: {U32.is_ne(U32{w}, 0) == z : Bool}, +le: L.Le(1n+p, b),
  +h: Yes(Hm.Run.may(Some{U32{w}}, vs, m, r) && Hm.Steps.may(p, Md.Step.on(Some{U32{w}}, vs, m, b, r, most), most)), ih: Again(p, r, most)) ->
  Yes(Free(Bool.pick(T.Touches(), z, T.Both(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), T.After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => T.Loop.touches(p, Ma.V(Ma.Run()), Ma.Turn(), 0, ws, ds))), Nil{}))):
  match z:
    case True{}:
      +o = Tu.is_zero(Sr.Zero(Nu.n32(), w), w, {==}, n)
      loop.turn(b, p, vs, m, r, most, le,
        (%Hm.run.word(w, vs, m, r, o) : Yes(_);
          K.and.l(Hm.Run.may(Some{U32{w}}, vs, m, r), Hm.Steps.may(p, Md.Step.on(Some{U32{w}}, vs, m, b, r, most), most), h)),
        (%Tu.another(w, vs, m, b, r, most, o) : Yes(Hm.Steps.may(p, _, most)); K.and.r(Hm.Run.may(Some{U32{w}}, vs, m, r), Hm.Steps.may(p, Md.Step.on(Some{U32{w}}, vs, m, b, r, most), most), h)), ih)
    case False{}:
      {==}

def loop.next(y: Maybe<&2, U32>, +p: Nat, +b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32, +le: L.Le(1n+p, b), h: Yes(Hm.Run.may(y, vs, m, r) && Hm.Steps.may(p, Md.Step.on(y, vs, m, b, r, most), most)), ih: Again(p, r, most)) ->
  Yes(Free(T.Next(y, x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), T.After(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), ws => ds => T.Loop.touches(p, Ma.V(Ma.Run()), Ma.Turn(), 0, ws, ds))), Nil{})))):
  match y h:
    case None{} _:
      {==}
    case Some{U32{+w}} h0:
      loop.pick(U32.is_ne(U32{w}, 0), w, p, b, vs, m, r, most, {==}, le, h0, ih)

def loop(k: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +le: L.Le(k, b), h: Yes(Hm.Steps.may(k, Md.Cfg.on{vs, m, b, r}, most))) -> Yes(Free(T.Loop.touches(k, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, m))):
  match k le h:
    case 0n _ _:
      {==}
    case 1n++p +le0 h0:
      loop.next(Me.At(U32, vs, 0, 0), p, b, vs, m, r, most, le0, h0, +ws => +ds => +q => +g => t => loop(p, ws, ds, q, r, most, g, t))

# The dispatch
# ------------

# The code before the turns reads the state, so the rule of a turn does not hold for it. Here each place of control is a number in the text
def Place.free(k: Bool, i: Sh.Exp) -> Bool:
  match i:
    case Sh.Exp.k{+c}:
      Wa.Touch.is_fine(T.Touch{k, 0, c}, Wa.Asks())
    case _:
      False{}

def Sites.free(ss: To.Sites()) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{To.Site{k, b, i}, rest}:
      (Bool.not(U32.is_eq(b, 0)) || Place.free(k, i)) && Sites.free(rest)

def place.zero(i: Sh.Exp, +k: Bool, +j: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, e: {Me.Exp.eval(i, 0, ws, ds) == Some{j} : Maybe<&2, U32>}, h: Yes(Place.free(k, i))) -> Yes(Wa.Touch.is_fine(T.Touch{k, 0, j}, Wa.Asks())):
  match i:
    case Sh.Exp.k{+c}:
      %K.some.inj(U32, c, j, e) : Yes(Wa.Touch.is_fine(T.Touch{k, 0, _}, Wa.Asks()))
      h
    case Sh.Exp.var{_}:
      K.ff(Yes(Wa.Touch.is_fine(T.Touch{k, 0, j}, Wa.Asks())), h)
    case Sh.Exp.at{_, _}:
      K.ff(Yes(Wa.Touch.is_fine(T.Touch{k, 0, j}, Wa.Asks())), h)
    case Sh.Exp.op{_, _, _}:
      K.ff(Yes(Wa.Touch.is_fine(T.Touch{k, 0, j}, Wa.Asks())), h)
    case Sh.Exp.ones{_}:
      K.ff(Yes(Wa.Touch.is_fine(T.Touch{k, 0, j}, Wa.Asks())), h)
    case Sh.Exp.pick{_, _, _}:
      K.ff(Yes(Wa.Touch.is_fine(T.Touch{k, 0, j}, Wa.Asks())), h)
    case Sh.Exp.lane{}:
      K.ff(Yes(Wa.Touch.is_fine(T.Touch{k, 0, j}, Wa.Asks())), h)

def place.free(z: Bool, +i: Sh.Exp, +k: Bool, +w: Word(Nu.n32()), +j: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +o: {Sr.Zero(Nu.n32(), w) == z : Bool}, +e: {Me.Exp.eval(i, 0, ws, ds) == Some{j} : Maybe<&2, U32>}, +h: Yes(Bool.not(U32.is_eq(U32{w}, 0)) || Place.free(k, i))) ->
  Yes(Wa.Touch.is_fine(T.Touch{k, U32{w}, j}, Wa.Asks())):
  match z:
    case True{}:
      +q = Sr.zero.is(Nu.n32(), w, o)
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), q) : Yes(Wa.Touch.is_fine(T.Touch{k, U32{_}, j}, Wa.Asks()))
      place.zero(i, k, j, ws, ds, e, (%q : Yes(Bool.not(U32.is_eq(U32{_}, 0)) || Place.free(k, i)); h))
    case False{}:
      other(k, w, j, Wa.Asks(), o)

def sites.one(ss: To.Sites(), +t: T.Touch, +ws: List<&2, U32>, +ds: Mm.Buffers, h: To.One.of(ss, t, 0, ws, ds), q: Yes(Sites.free(ss))) -> Yes(Wa.Touch.is_fine(t, Wa.Asks())):
  match ss t h:
    case Nil{} +t0 h0:
      Empty.absurd(Yes(Wa.Touch.is_fine(t0, Wa.Asks())), h0)
    case Con{To.Site{+v, +c, +e}, +rest} T.Touch{+k, U32{+w}, +j} Inl{((ev, eb), ej)}:
      place.free(Sr.Zero(Nu.n32(), w), e, k, w, j, ws, ds, {==}, ej, (%Equal.sym(U32, U32{w}, c, eb) : Yes(Bool.not(U32.is_eq(_, 0)) || Place.free(k, e)); %Equal.sym(Bool, k, v, ev) : Yes(Bool.not(U32.is_eq(c, 0)) || Place.free(_, e));
        K.and.l(Bool.not(U32.is_eq(c, 0)) || Place.free(v, e), Sites.free(rest), q)))
    case Con{To.Site{+v, +c, +e}, +rest} +t0 Inr{h0}:
      sites.one(rest, t0, ws, ds, h0, K.and.r(Bool.not(U32.is_eq(c, 0)) || Place.free(v, e), Sites.free(rest), q))

def sites.all(ts: T.Touches(), +ss: To.Sites(), +fs: List<&2, U32>, +vs: List<&2, U32>, h: To.All.reached(ts, ss, fs, 0, vs), +q: Yes(Sites.free(ss))) -> Yes(Free(ts)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} Tuple{(+ws, (+ds, (_, h0))), more}:
      K.and.i(Wa.Touch.is_fine(t, Wa.Asks()), Free(rest), sites.one(ss, t, ws, ds, h0, q), sites.all(rest, ss, fs, vs, more, q))

# the code before and after the turns
def outside(+c: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +q: Yes(Sites.free(To.Code.sites(c, Nil{}))), +l: Yes(To.Code.leaves(c, Nil{}))) -> Yes(Free(T.Code.touches(c, 0, 0, 0, vs, m))):
  sites.all(T.Code.touches(c, 0, 0, 0, vs, m), To.Code.sites(c, Nil{}), Nil{}, vs, To.code(c, Nil{}, 0, 0, 0, Nil{}, vs, vs, m, l, Unit{}), q)

# LEMMA. k: the turns that the dispatch has at most, not more than the b of the model. us and m1: the machine when it has read its state. vs and m2: after the last turn
def dispatch(+k: Nat, +m: Mm.Buffers, +us: List<&2, U32>, +m1: Mm.Buffers, +vs: List<&2, U32>, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +le: L.Le(k, b), +start: Gt.Runs(Wa.Begin.code(), 0, 0, Wa.Zeros(), m, us, m1),
  +turns: {Wa.Loops(k, us, m1) == Some{Me.St{vs, m2}} : R.End()}, +h: Yes(Hm.Steps.may(k, Md.Cfg.on{us, m1, b, r}, most))) -> Yes(Wa.Touches.are_fine(Wa.Touched(k, m), Wa.Asks())):
  %Equal.sym(T.Touches(), Wa.Touched(k, m), Wa.Parts(k, us, m1, vs, m2, m), Wa.touched(k, m, us, m1, vs, m2, start, turns)) : Yes(Wa.Touches.are_fine(_, Wa.Asks()))
  +ta = T.Code.touches(Wa.Begin.code(), 0, 0, 0, Wa.Zeros(), m)
  +tl = T.Loop.touches(k, Ma.V(Ma.Run()), Ma.Turn(), 0, us, m1)
  +tc = T.Code.touches(Wa.Ended.code(), 0, 0, 0, vs, m2)
  fine.of(T.Both(ta, T.Both(tl, tc)), Wa.Asks(), {==}, free.both(ta, T.Both(tl, tc), outside(Wa.Begin.code(), Wa.Zeros(), m, {==}, {==}),
    free.both(tl, tc, loop(k, us, m1, b, r, most, le, h), outside(Wa.Ended.code(), vs, m2, {==}, {==}))))

# LEMMA. The same for a dispatch that ends, from the buffers m that the host gives it
def ended(+k: Nat, +m: Mm.Buffers, +ws: List<&2, U32>, +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +le: L.Le(k, b), run: {S.Shader.run(Ma.Machine.shader(), k, 0, m) == Some{Me.St{ws, m2}} : R.End()},
  +h: Yes(Hm.Steps.may(k, Md.On(Md.Load(m), b, r), most))) -> Yes(Wa.Touches.are_fine(Wa.Touched(k, m), Wa.Asks())):
  C.ran(Yes(Wa.Touches.are_fine(Wa.Touched(k, m), Wa.Asks())), Me.St.then(R.Run(Wa.Begin.code(), 0, 0, Wa.Zeros(), m), vs => u => Wa.Loops(k, vs, u)), vs => u => R.Run(Wa.Ended.code(), 0, 0, vs, u), Me.St{ws, m2}, run, vs => mb => q => _ =>
    C.ran(Yes(Wa.Touches.are_fine(Wa.Touched(k, m), Wa.Asks())), R.Run(Wa.Begin.code(), 0, 0, Wa.Zeros(), m), vs => u => Wa.Loops(k, vs, u), Me.St{vs, mb}, q, us => ma => +x => y =>
      dispatch(k, m, us, ma, vs, mb, b, r, most, le, x, y, (%x : Yes(Hm.Steps.may(k, Md.On(_, b, r), most)); h))))
