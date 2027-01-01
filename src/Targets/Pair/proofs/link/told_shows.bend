# A new offer, call by call
# =========================
#
# Without the new call the link is what it was. So this is the step that ends a call, the other way round.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./tokens.bend as Tk
import ./build.bend as Nb
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_sight.bend as Si

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A part does not show in its parent
# ----------------------------------

def part.opn(+c: U32, x: L.Call) -> {Tc.Call.opn(Nb.part.f(c, x)) == Tc.Call.opn(x) : Maybe<&2, Tc.Opn>}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def part.has(+c: U32, x: L.Call) -> {Tc.Call.has(Nb.part.f(c, x)) == Tc.Call.has(x) : Maybe<&2, Tc.Has>}:
  match x:
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      {==}

def part.new(+c: U32, x: L.Call) -> {Tc.Call.new(Nb.part.f(c, x)) == Tc.Call.new(x) : Maybe<&2, Tc.Has>}:
  match x:
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      {==}

def part.val(+c: U32, x: L.Call) -> {Tc.Call.val(Nb.part.f(c, x)) == Tc.Call.val(x) : Maybe<&2, Tc.Val>}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.value{_}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.none{}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.local{}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

# Each call
# ---------

def Each.on(-l: L.Link, -z: L.Link, -c: U32, -y: L.Call, -k: U32) -> Data:
  K.P2({Tc.opn(z, k) == Tb.pick(Tc.Opn, U32.is_eq(c, k), Tc.Call.opn(y), Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}, K.P2({Tc.has(z, k) == Tb.pick(Tc.Has, U32.is_eq(c, k), Tc.Call.has(y), Tc.has(l, k)) : Maybe<&2, Tc.Has>},
    K.P2({Tc.new(z, k) == Tb.pick(Tc.Has, U32.is_eq(c, k), Tc.Call.new(y), Tc.new(l, k)) : Maybe<&2, Tc.Has>}, {Tc.val(z, k) == Tb.pick(Tc.Val, U32.is_eq(c, k), Tc.Call.val(y), Tc.val(l, k)) : Maybe<&2, Tc.Val>})))

def on.goal(q: Si.Path, k: U32) -> Data:
  match q:
    case Si.Path{l, _, _, z, c, _, _, y}:
      Each.on(l, z, c, y, k)

def on.each(+q: Si.Path, +h: Si.Calls(q), +k: U32) -> on.goal(q, k):
  match q:
    case Si.Path{+l, +a, +b, +z, +c, +under, +x, +y}:
      +p = {Si.Path{l, a, b, z, c, under, x, y} : Si.Path}
      Tuple{Si.asked(Tc.Opn, p, k, Tc.Call.opn, (+v) => part.opn(c, v), h), Tuple{Si.asked(Tc.Has, p, k, Tc.Call.has, (+v) => part.has(c, v), h),
        Tuple{Si.asked(Tc.Has, p, k, Tc.Call.new, (+v) => part.new(c, v), h), Si.asked(Tc.Val, p, k, Tc.Call.val, (+v) => part.val(c, v), h)}}}

# The other way round
# -------------------

type Two is Data:
  Two{l: L.Link, z: L.Link, c: U32, y: L.Call, w: L.Who}

def know(q: Two) -> Data:
  match q:
    case Two{l, z, c, y, w}:
      K.P2(Ev.Every(k => Each.on(l, z, c, y, k)), K.P2({I.call(l, c) == None{} : Maybe<&2, L.Call>}, K.P2({Tc.Call.has(y) == None{} : Maybe<&2, Tc.Has>}, K.P2({I.call(z, c) == Some{y} : Maybe<&2, L.Call>}, So(L.Who.is_same(L.Call.from(y), w))))))

def none.at(-B: Data, -l: L.Link, +c: U32, +k: U32, -f: L.Call -> Maybe<&2, B>, h: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, e: {U32.is_eq(c, k) == True{} : Bool}) -> {Tc.ask(B, l, k, f) == None{} : Maybe<&2, B>}:
  %Q.eq.of(c, k, e) : {Tc.ask(B, l, _, f) == None{} : Maybe<&2, B>}
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, h) : {I.by(L.Call, B, _, f) == None{} : Maybe<&2, B>}
  {==}

def opn.back(-B: Data, b: Bool, -n: Maybe<&2, B>, -u: Maybe<&2, B>, -o: Maybe<&2, B>, e: {n == Tb.pick(B, b, u, o) : Maybe<&2, B>}, h: {b == True{} : Bool} -> {o == None{} : Maybe<&2, B>}) -> {o == Tb.pick(B, b || False{}, None{}, n) : Maybe<&2, B>}:
  match b:
    case True{}:
      h({==})
    case False{}:
      Equal.sym(Maybe<&2, B>, n, o, e)

def has.back(-B: Data, b: Bool, -n: Maybe<&2, B>, -u: Maybe<&2, B>, -o: Maybe<&2, B>, hu: {u == None{} : Maybe<&2, B>}, e: {n == Tb.pick(B, b, u, o) : Maybe<&2, B>}, h: {b == True{} : Bool} -> {o == None{} : Maybe<&2, B>}) -> {o == n : Maybe<&2, B>}:
  match b:
    case True{}:
      Equal.trans(Maybe<&2, B>, o, None{}, n, h({==}), Equal.sym(Maybe<&2, B>, n, None{}, Equal.trans(Maybe<&2, B>, n, u, None{}, e, hu)))
    case False{}:
      Equal.sym(Maybe<&2, B>, n, o, e)

def few.back(-B: Data, b: Bool, -n: Maybe<&2, B>, -u: Maybe<&2, B>, o: Maybe<&2, B>, e: {n == Tb.pick(B, b, u, o) : Maybe<&2, B>}, h: {b == True{} : Bool} -> {o == None{} : Maybe<&2, B>}) -> Tc.Few(B, o, n):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, B>, o, None{}, h({==})) : Tc.Few(B, _, n)
      Unit{}
    case False{}:
      Tc.few.eq(B, o, n, Equal.sym(Maybe<&2, B>, n, o, e))

def turn.goal(q: Two, +k: U32) -> Data:
  match q:
    case Two{l, z, +c, _, _}:
      Tc.Turn.on(False{}, z, l, [c], Nil{}, k)

def turn.of(+l: L.Link, +z: L.Link, +c: U32, +y: L.Call, +k: U32, hh: {Tc.Call.has(y) == None{} : Maybe<&2, Tc.Has>}, h1: {U32.is_eq(c, k) == True{} : Bool} -> {Tc.opn(l, k) == None{} : Maybe<&2, Tc.Opn>}, h2: {U32.is_eq(c, k) == True{} : Bool} -> {Tc.has(l, k) == None{} : Maybe<&2, Tc.Has>},
  h3: {U32.is_eq(c, k) == True{} : Bool} -> {Tc.new(l, k) == None{} : Maybe<&2, Tc.Has>}, h4: {U32.is_eq(c, k) == True{} : Bool} -> {Tc.val(l, k) == None{} : Maybe<&2, Tc.Val>}, h: Each.on(l, z, c, y, k)) -> Tc.Turn.on(False{}, z, l, [c], Nil{}, k):
  match h:
    case Tuple{a, Tuple{b, Tuple{d, e}}}:
      Tuple{opn.back(Tc.Opn, U32.is_eq(c, k), Tc.opn(z, k), Tc.Call.opn(y), Tc.opn(l, k), a, h1), Tuple{has.back(Tc.Has, U32.is_eq(c, k), Tc.has(z, k), Tc.Call.has(y), Tc.has(l, k), hh, b, h2),
        Tuple{few.back(Tc.Has, U32.is_eq(c, k), Tc.new(z, k), Tc.Call.new(y), Tc.new(l, k), d, h3), few.back(Tc.Val, U32.is_eq(c, k), Tc.val(z, k), Tc.Call.val(y), Tc.val(l, k), e, h4)}}}

def turn.each(+q: Two, +h: know(q), +k: U32) -> turn.goal(q, k):
  match q h:
    case Two{+l, +z, +c, +y, +w} Tuple{+hk, Tuple{+hc, Tuple{+hh, _}}}:
      +b = {U32.is_eq(c, k) : Bool}
      turn.of(l, z, c, y, k, hh, (+e) => none.at(Tc.Opn, l, c, k, Tc.Call.opn, hc, e), (+e) => none.at(Tc.Has, l, c, k, Tc.Call.has, hc, e), (+e) => none.at(Tc.Has, l, c, k, Tc.Call.new, hc, e), (+e) => none.at(Tc.Val, l, c, k, Tc.Call.val, hc, e), Ev.out(j => Each.on(l, z, c, y, j), hk, k))

# What is new
# -----------

def ok.goal(q: Two, +k: U32) -> Data:
  match q:
    case Two{l, z, +c, _, _}:
      Tk.Ok.at(I.has([c], k), I.has(Nil{}, k), l, z, k)

def ok.if(b: Bool, +l: L.Link, +z: L.Link, -y: L.Call, +k: U32, d: {Tc.new(z, k) == Tb.pick(Tc.Has, b, Tc.Call.new(y), Tc.new(l, k)) : Maybe<&2, Tc.Has>}, e: {Tc.val(z, k) == Tb.pick(Tc.Val, b, Tc.Call.val(y), Tc.val(l, k)) : Maybe<&2, Tc.Val>}) -> Tk.Ok.at(b || False{}, False{}, l, z, k):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Tuple{Tc.few.eq(Tc.Has, Tc.new(z, k), Tc.new(l, k), d), Tc.few.eq(Tc.Val, Tc.val(z, k), Tc.val(l, k), e)}

def ok.of(+l: L.Link, +z: L.Link, +c: U32, -y: L.Call, +k: U32, h: Each.on(l, z, c, y, k)) -> Tk.Ok.at(U32.is_eq(c, k) || False{}, False{}, l, z, k):
  match h:
    case Tuple{_, Tuple{_, Tuple{d, e}}}:
      ok.if(U32.is_eq(c, k), l, z, y, k, d, e)

def ok.each(+q: Two, +h: know(q), +k: U32) -> ok.goal(q, k):
  match q h:
    case Two{+l, +z, +c, +y, +w} Tuple{+hk, _}:
      ok.of(l, z, c, y, k, Ev.out(j => Each.on(l, z, c, y, j), hk, k))

def old.goal(q: Two, +k: U32) -> Data:
  match q:
    case Two{l, +z, _, _, +w}:
      Tl.Older.at(l, z, w, k)

def old.if(b: Bool, +l: L.Link, +z: L.Link, +c: U32, +y: L.Call, +w: L.Who, +k: U32, eb: {U32.is_eq(c, k) == b : Bool}, hz: {I.call(z, c) == Some{y} : Maybe<&2, L.Call>}, hw: So(L.Who.is_same(L.Call.from(y), w)), a: {Tc.opn(z, k) == Tb.pick(Tc.Opn, b, Tc.Call.opn(y), Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}) -> Tl.Older.at(l, z, w, k):
  match b:
    case True{}:
      %Q.eq.of(c, k, eb) : Tl.Older.at(l, z, w, _)
      %Equal.sym(Bool, I.c.from(z, c, w), True{}, Equal.trans(Bool, I.c.from(z, c, w), L.Who.is_same(L.Call.from(y), w), True{}, At.of.at(z, c, y, v => L.Who.is_same(L.Call.from(v), w), hz), hw)) : W.Unless(_, Tc.Few(Tc.Opn, Tc.opn(z, c), Tc.opn(l, c)))
      Unit{}
    case False{}:
      S.unless(I.c.from(z, k, w), Tc.Few(Tc.Opn, Tc.opn(z, k), Tc.opn(l, k)), Tc.few.eq(Tc.Opn, Tc.opn(z, k), Tc.opn(l, k), a))

def old.of(+l: L.Link, +z: L.Link, +c: U32, +y: L.Call, +w: L.Who, +k: U32, hz: {I.call(z, c) == Some{y} : Maybe<&2, L.Call>}, hw: So(L.Who.is_same(L.Call.from(y), w)), h: Each.on(l, z, c, y, k)) -> Tl.Older.at(l, z, w, k):
  match h:
    case Tuple{a, _}:
      old.if(U32.is_eq(c, k), l, z, c, y, w, k, {==}, hz, hw, a)

def old.each(+q: Two, +h: know(q), +k: U32) -> old.goal(q, k):
  match q h:
    case Two{+l, +z, +c, +y, +w} Tuple{+hk, Tuple{_, Tuple{_, Tuple{+hz, +hw}}}}:
      old.of(l, z, c, y, w, k, hz, hw, Ev.out(j => Each.on(l, z, c, y, j), hk, k))

# LAW: each of them
def turns(+q: Two, +h: know(q)) -> Ev.Every(k => turn.goal(q, k)):
  Ev.in(~Two, ~know, ~turn.goal, ~turn.each, q, h)

def oks(+q: Two, +h: know(q)) -> Ev.Every(k => ok.goal(q, k)):
  Ev.in(~Two, ~know, ~ok.goal, ~ok.each, q, h)

def olds(+q: Two, +h: know(q)) -> Ev.Every(k => old.goal(q, k)):
  Ev.in(~Two, ~know, ~old.goal, ~old.each, q, h)

def ons(+q: Si.Path, +h: Si.Calls(q)) -> Ev.Every(k => on.goal(q, k)):
  Ev.in(~Si.Path, ~Si.Calls, ~on.goal, ~on.each, q, h)
