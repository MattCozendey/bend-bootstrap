# Who gets the new call
# =====================
#
# The call goes to a side, or it is answered at once: nobody has a value for it, so who offered it must run it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./atoms.bend as At
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./ended.bend as En
import ./sees.bend as Se
import ./talk_steps.bend as Ts
import ./row_start.bend as Rw
import ./wake.bend as Wa
import ./left.bend as Gs
import ./fork_born.bend as Fb
import ./send_new.bend as Sd
import ./answer.bend as An1
import ./stop_no.bend as Sn1
import ./tidy_no.bend as Tn1
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the call c is there, and nobody has it
def Mid(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks()) -> Data:
  K.P2(W.Spots(y => I.Local(m, d, g, I.X{[c], [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), K.P2(Rs.Rest(m, Re.Held{h, Nil{}}, 0n, 0n), K.P2({I.call(m, c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}, Fb.Born(l, m, w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}))))

# to: who got it. None: it has the answer that nobody has a value for it
def gone(to: Maybe<&2, L.Who>, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks()) -> L.Call:
  match to:
    case Some{w2}:
      L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}
    case None{}:
      L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}

def End(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks()) -> Data:
  Sigma<&2, &2, Maybe<&2, L.Who>, to => K.P2(St.Fine(n, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Fb.Born(l, n, w, t, c, gone(to, node, w, t, under, root, parts, away)))>

# Steps that change no call
# -------------------------

def set.if(b: Bool, +l: L.Link, +w: L.Who, +v: L.Who, +s: L.Side, e: {L.Who.is_same(w, v) == b : Bool}, h: {Fb.face(s) == Fb.face(L.Link.side(l, w)) : Fb.Face}) -> {Fb.face(L.Link.side(L.Link.set(l, w, s), v)) == Fb.face(L.Link.side(l, v)) : Fb.Face}:
  match b:
    case True{}:
      %Se.who.is(w, v, e) : {Fb.face(L.Link.side(L.Link.set(l, w, s), _)) == Fb.face(L.Link.side(l, _)) : Fb.Face}
      %Equal.sym(L.Side, L.Link.side(L.Link.set(l, w, s), w), s, Rw.side.set(l, w, s)) : {Fb.face(_) == Fb.face(L.Link.side(l, w)) : Fb.Face}
      h
    case False{}:
      %Equal.sym(L.Side, L.Link.side(L.Link.set(l, w, s), v), L.Link.side(l, v), Ts.set.other(l, w, v, s, e)) : {Fb.face(_) == Fb.face(L.Link.side(l, v)) : Fb.Face}
      {==}

def set.calm(+l: L.Link, +w: L.Who, +s: L.Side, +h: {Fb.face(s) == Fb.face(L.Link.side(l, w)) : Fb.Face}, o: {Gs.old(s) == Gs.old(L.Link.side(l, w)) : Gs.Old}) -> Fb.Calm(l, L.Link.set(l, w, s)):
  Tuple{At.set.calls(l, w, s), Tuple{W.Three{set.if(L.Who.is_same(w, L.Who.one{}), l, w, L.Who.one{}, s, {==}, h), set.if(L.Who.is_same(w, L.Who.two{}), l, w, L.Who.two{}, s, {==}, h), set.if(L.Who.is_same(w, L.Who.out{}), l, w, L.Who.out{}, s, {==}, h)},
    Tuple{Gs.set(l, w, s, L.Who.one{}, o), At.set.shapes(l, w, s)}}}

def self.calm(+l: L.Link) -> Fb.Calm(l, l):
  Tuple{{==}, Tuple{W.Three{{==}, {==}, {==}}, Tuple{{==}, {==}}}}

def near.face(s: L.Side, -t: L.Marks()) -> {Fb.face(L.Side.with_near(s, t)) == Fb.face(s) : Fb.Face}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def near.old(s: L.Side, -t: L.Marks()) -> {Gs.old(L.Side.with_near(s, t)) == Gs.old(s) : Gs.Old}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def near.calm(+l: L.Link, +w: L.Who, +t: L.Marks()) -> Fb.Calm(l, L.Link.set(l, w, L.Side.with_near(L.Link.side(l, w), t))):
  set.calm(l, w, L.Side.with_near(L.Link.side(l, w), t), near.face(L.Link.side(l, w), t), near.old(L.Link.side(l, w), t))

def work.face(s: L.Side, -c: U32) -> {Fb.face(L.Side.add_work(s, c)) == Fb.face(s) : Fb.Face}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def work.old(s: L.Side, -c: U32) -> {Gs.old(L.Side.add_work(s, c)) == Gs.old(s) : Gs.Old}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def push.face(s: L.Side, -f: Bool, x: L.What, -c: U32) -> {Fb.face(L.Side.push(s, f, x, c)) == Fb.face(s) : Fb.Face}:
  match s x:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _} L.What.answer{}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _} L.What.submit{}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _} L.What.cancel{}:
      {==}

def push.if(b: Bool, +l: L.Link, +w: L.Who, +s: L.Side, +h: {Fb.face(s) == Fb.face(L.Link.side(l, w)) : Fb.Face}, o: {Gs.old(s) == Gs.old(L.Link.side(l, w)) : Gs.Old}) -> Fb.Calm(l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      self.calm(l)
    case False{}:
      set.calm(l, w, s, h, o)

def push.calm(+l: L.Link, +w: L.Who, +f: Bool, +x: L.What, +c: U32) -> Fb.Calm(l, L.Link.push(l, w, f, x, c)):
  push.if(I.s.dead(l, w), l, w, L.Side.push(L.Link.side(l, w), f, x, c), push.face(L.Link.side(l, w), f, x, c), Gs.keep.push(L.Link.side(l, w), f, x, c))

# No side takes it
# ----------------

def no.calls(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks()) -> {L.Link.calls(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c)) == L.Link.calls(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away})) : L.Dict(L.Call)}:
  Equal.trans(L.Dict(L.Call), L.Link.calls(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c)), L.Link.calls(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c)), L.Link.calls(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away})), At.push.calls(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), At.set.calls(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, L.Side.with_near(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w)), c))))

def no.call(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks()) -> {I.call(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}} : Maybe<&2, L.Call>}:
  St.call.to(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), c, Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}}, no.calls(l, m, d, g, h, c, node, w, t, under, root, parts, away), St.call.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}))

def no.spots(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(m, c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}, +s: W.Spots(y => I.Local(m, d, g, I.X{[c], [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y))) -> W.Spots(y => I.Local(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)):
  +a = {An1.answer(m, d, g, c, node, w, t, under, root, L.Runs.none{}, parts, away, [c], [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, hx, s, {==}) : W.Spots(y => I.Local(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), d, g, I.X{[c], [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y))}
  +hy = {no.call(l, m, d, g, h, c, node, w, t, under, root, parts, away) : {I.call(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}} : Maybe<&2, L.Call>}}
  +b = {Sn1.stop_no(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), d, g, c, Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, a, (%Equal.sym(Maybe<&2, L.Call>, I.call(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), c), Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}}, hy) : So(Bool.not(I.there(L.Call, _, z => I.Runs.goes(L.Call.runs(z))))); {==}),
    (%Equal.sym(Maybe<&2, L.Call>, I.call(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), c), Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}}, hy) : So(Bool.not(I.there(L.Call, _, z => L.Call.is_open(z)) && I.there(L.Call, _, z => L.Answer.is_none(L.Call.answer(z))))); {==})) : W.Spots(y => I.Local(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), d, g, I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y))}
  Tn1.tidy_no(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), d, g, c, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, b,
    (%Equal.sym(Maybe<&2, L.Call>, I.call(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), c), Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}}, hy) : So(Bool.not(Maybe.is_some(&2, L.Call, _)) || (I.there(L.Call, _, z => L.Call.is_open(z)) || Bool.not(I.there(L.Call, _, z => L.Runs.is_none(L.Call.runs(z)))))); {==}), En.done.due(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}, hy, {==}, I.x.freed(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, c)))

def no.rest(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(m, c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}, +r: Rs.Rest(m, Re.Held{h, Nil{}}, 0n, 0n)) -> Rs.Rest(L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), Re.Held{h, Nil{}}, 0n, 0n):
  Rs.rest.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c, Re.Held{h, Nil{}}, 0n, 0n, Rs.rest.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c, Re.Held{h, Nil{}}, 0n, 0n, Rs.rest.put(m, Re.Held{h, Nil{}}, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}, 0n, 0n, 0n, 0n, hx, {==}, Rs.fits.of(m, Re.Held{h, Nil{}}, 0n, 0n, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, hx, r),
    Rs.step.same(W.count(~Unit, parts), I.one_if(Maybe.is_some(&2, U32, under)), 0n, 0n), r)))

def no.is(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), hx: {I.call(m, c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}) -> {L.Link.no(m, c) == L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c) : L.Link}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(m, c), Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}}, hx) : {L.Link.answer.if(L.Call.is_open(Maybe.default(&2, L.Call, _, L.Call.none())) && L.Answer.is_none(L.Call.answer(Maybe.default(&2, L.Call, _, L.Call.none()))), m, c, Maybe.default(&2, L.Call, _, L.Call.none()), L.Answer.local{}) == L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c) : L.Link}
  {==}

# LAW: nobody has a value for it
def no(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), x: Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> End(l, L.Link.no(m, c), d, g, h, c, node, w, t, under, root, parts, away):
  match x:
    case Tuple{+s, Tuple{+r, Tuple{+hx, b}}}:
      %Equal.sym(L.Link, L.Link.no(m, c), L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), no.is(l, m, d, g, h, c, node, w, t, under, root, parts, away, hx)) : End(l, _, d, g, h, c, node, w, t, under, root, parts, away)
      (None{}, Tuple{Tuple{no.spots(l, m, d, g, h, c, node, w, t, under, root, parts, away, hx, s), no.rest(l, m, d, g, h, c, node, w, t, under, root, parts, away, hx, r)}, Fb.born.calm(l, L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}, Fb.born.put(l, m, w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}, b),
        Fb.calm.then(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), L.Link.push(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c), near.calm(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, Tr.Tree.del(~Unit, L.Side.near(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w)), c)), push.calm(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}), w, c), w)), c), L.What.answer{}, c)))})

# w2 takes it
# -----------

def edit.is(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +w2: L.Who, hx: {I.call(m, c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}) -> {L.Link.edit(m, c, z => L.Call.with_runs(z, L.Runs.new{w2})) == L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}) : L.Link}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(m, c), Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}}, hx) : {L.Link.edit.if(Maybe.is_some(&2, L.Call, _), m, c, L.Call.with_runs(Maybe.default(&2, L.Call, _, L.Call.none()), L.Runs.new{w2})) == L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}) : L.Link}
  {==}

def fit.work(s: L.Side, +c: U32, h: W.Fits.side(s)) -> W.Fits.side(L.Side.add_work(s, c)):
  match s h:
    case L.Side{_, _, _, +ws, _, _, _, _, _, _, _, _, _, _} Tuple{a, b}:
      Tuple{Ks.fit.add(~Unit, ws, c, Unit{}, a), b}

def work.kept(s: L.Side, -c: U32) -> {Re.kept(L.Side.add_work(s, c)) == Re.kept(s) : Re.Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rest.side(+l: L.Link, +w: L.Who, +s: L.Side, +h: Re.Held, ek: {Re.kept(s) == Re.kept(L.Link.side(l, w)) : Re.Kept}, f: W.Fits.side(L.Link.side(l, w)) -> W.Fits.side(s), r: Rs.Rest(l, h, 0n, 0n)) -> Rs.Rest(L.Link.set(l, w, s), h, 0n, 0n):
  match r:
    case Tuple{a, +b}:
      Rs.rest.keep(l, L.Link.set(l, w, s), h, 0n, 0n, Re.set.seen(l, w, s, ek), At.set.calls(l, w, s), Rs.fitted.set(l, w, s, f(Rs.fitted.at(l, w, b)), b), a)

def take.rest(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +w2: L.Who, +hx: {I.call(m, c) == Some{L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}} : Maybe<&2, L.Call>}, +r: Rs.Rest(m, Re.Held{h, Nil{}}, 0n, 0n)) -> Rs.Rest(L.Link.push(L.Link.set(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2, L.Side.add_work(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c)), w2, False{}, L.What.submit{}, c), Re.Held{h, Nil{}}, 0n, 0n):
  Rs.rest.push(L.Link.set(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2, L.Side.add_work(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c)), w2, False{}, L.What.submit{}, c, Re.Held{h, Nil{}}, 0n, 0n, rest.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2, L.Side.add_work(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c), Re.Held{h, Nil{}}, work.kept(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c), z => fit.work(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c, z),
    Rs.rest.put(m, Re.Held{h, Nil{}}, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}, 0n, 0n, 0n, 0n, hx, {==}, Rs.fits.of(m, Re.Held{h, Nil{}}, 0n, 0n, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, hx, r), Rs.step.same(W.count(~Unit, parts), I.one_if(Maybe.is_some(&2, U32, under)), 0n, 0n), r)))

def take.born(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +w2: L.Who, b: Fb.Born(l, m, w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away})) -> Fb.Born(l, L.Link.push(L.Link.set(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2, L.Side.add_work(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c)), w2, False{}, L.What.submit{}, c), w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}):
  Fb.born.calm(l, L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), L.Link.push(L.Link.set(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2, L.Side.add_work(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c)), w2, False{}, L.What.submit{}, c), w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}, Fb.born.put(l, m, w, t, c, L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}, b), Fb.calm.then(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), L.Link.set(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2, L.Side.add_work(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c)), L.Link.push(L.Link.set(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2, L.Side.add_work(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c)), w2, False{}, L.What.submit{}, c), set.calm(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2, L.Side.add_work(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c), work.face(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c), work.old(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c)), push.calm(L.Link.set(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2, L.Side.add_work(L.Link.side(L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), w2), c)), w2, False{}, L.What.submit{}, c)))

# LAW: w2 gets it
def take(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +w2: L.Who, +hw: So(Bool.not(L.Who.is_same(w, w2))), +hd: So(Bool.not(I.s.dead(m, w2))), +hm: So(Tt.so(L.Who.is_same(w2, L.Who.one{}), Bool.not(L.Link.main(m)))), +hr: So(L.Who.is_same(w2, L.Who.out{}) || (L.Who.is_same(w, L.Who.out{}) || I.s.near(m, w, c))), +hu: Ev.Every(j => So(Tt.so(I.is_at(under, j), Bool.not(I.c.stops(m, j))))), +hn: So(Bool.not(I.s.named(m, w, c))), -other: L.Link -> L.Link, x: Mid(l, m, d, g, h, c, node, w, t, under, root, parts, away)) -> End(l, L.Link.send(True{}, m, c, w2, other), d, g, h, c, node, w, t, under, root, parts, away):
  match x:
    case Tuple{+s, Tuple{+r, Tuple{+hx, b}}}:
      %Equal.sym(L.Link, L.Link.edit(m, c, z => L.Call.with_runs(z, L.Runs.new{w2})), L.Link.put(m, c, L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}), edit.is(l, m, d, g, h, c, node, w, t, under, root, parts, away, w2, hx)) : End(l, L.Link.push(L.Link.set(_, w2, L.Side.add_work(L.Link.side(_, w2), c)), w2, False{}, L.What.submit{}, c), d, g, h, c, node, w, t, under, root, parts, away)
      (Some{w2}, Tuple{Tuple{Sd.send_new(m, d, g, c, node, w, t, under, root, w2, parts, away, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, hx, s, hw, hd, hm, hr, hu, hn), take.rest(l, m, d, g, h, c, node, w, t, under, root, parts, away, w2, hx, r)}, take.born(l, m, d, g, h, c, node, w, t, under, root, parts, away, w2, b)})
