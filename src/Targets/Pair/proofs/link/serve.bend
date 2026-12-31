# Who gets a new call
# ===================
#
# Link.send gives the call to one that can take it. Link.no gives it back with the answer local. In both ways the link is fine after it, and only the call has changed.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./atoms.bend as At
import ./gets.bend as Ge
import ./look.bend as Lo
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ../../../../Shared/proofs/tree.bend as Tp
import ./stops.bend as St
import ./free.bend as Fr
import ./ended.bend as En
import ./tidy_no.bend as Tn
import ./traces.bend as Tc
import ./release_run.bend as Rn
import ./alike.bend as Al
import ./arrive.bend as Ar
import ./sends.bend as Sd
import ./firm.bend as Fm

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the new call. r: who runs it. a: its answer
type Fresh is Data:
  Fresh{node: U32, w1: L.Who, t0: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>}

def call(x: Fresh, r: L.Runs, a: L.Answer) -> L.Call:
  match x:
    case Fresh{node, w1, t0, under, root}:
      L.Call{node, w1, t0, under, root, True{}, r, a, Tr.Tree.none{}, Tr.Tree.none{}}

def Fresh.from(x: Fresh) -> L.Who:
  match x:
    case Fresh{_, w, _, _, _}:
      w

# somebody will hear of it, or it is back
def is.sent(r: L.Runs, a: L.Answer) -> Bool:
  match r a:
    case L.Runs.new{_} L.Answer.none{}:
      True{}
    case L.Runs.none{} L.Answer.local{}:
      True{}
    case _ _:
      False{}

# only the call c is not as before
def Only(-l: L.Link, -m: L.Link, +c: U32, y: L.Call) -> Data:
  K.P2({L.Link.calls(m) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, y) : L.Dict(L.Call)}, Fm.Same(l, m))

def Sent(+l: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, +c: U32, +x: Fresh) -> Type:
  Sigma<L.Runs, r => Sigma<L.Answer, a => K.P2(St.Fine(m, q, Nil{}, p, 0n), K.P2(So(is.sent(r, a)), Only(l, m, c, call(x, r, a))))>>

# before it: the call is there, and nobody has it
def Waits(+l: L.Link, +q: St.Mid, -p: Nat, +c: U32, +x: Fresh) -> Data:
  K.P2(St.Fine(l, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), Nil{}, p, 0n), {I.call(l, c) == Some{call(x, L.Runs.none{}, L.Answer.none{})} : Maybe<&2, L.Call>})

def done(+q: St.Mid) -> St.Mid:
  Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{})

# Back
# ----

def or.true(a: Bool) -> So(a || True{}):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def back.fine(+l: L.Link, +q: St.Mid, -p: Nat, +c: U32, +y: L.Call, +hy: {I.call(l, c) == Some{y} : Maybe<&2, L.Call>}, ho: {L.Call.is_open(y) == True{} : Bool}, f: St.Fine(l, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), Nil{}, p, 0n), hr: So(Bool.not(I.c.open(l, c) && (I.c.silent(l, c) && Bool.not(I.c.goes(l, c)))) || I.x.freed(l, I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c))) ->
  St.Fine(l, done(q), Nil{}, p, 0n):
  match f:
    case Tuple{+old, r}:
      Tuple{Tn.tidy_no(l, St.Mid.d(q), St.Mid.g(q), c, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old,
          (%Equal.sym(Bool, I.c.open(l, c), True{}, Fr.at.is(l, c, y, z => L.Call.is_open(z), True{}, hy, ho)) : So(Bool.not(I.c.has(l, c)) || (_ || Bool.not(I.c.idle(l, c)))); or.true(Bool.not(I.c.has(l, c)))), hr), r}

def far.push(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who, +f: Bool) -> Only(l, L.Link.push(L.Link.far(L.Link.put(l, c, y), w, c), w, f, L.What.answer{}, c), c, y):
  +a = {L.Link.put(l, c, y) : L.Link}
  +b = {L.Link.far(a, w, c) : L.Link}
  +m = {L.Link.push(b, w, f, L.What.answer{}, c) : L.Link}
  Tuple{Equal.trans(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(b), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.push.calls(b, w, f, L.What.answer{}, c),
      Equal.trans(L.Dict(L.Call), L.Link.calls(b), L.Link.calls(a), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.set.calls(a, w, L.Side.with_near(L.Link.side(a, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(a, w)), c))), At.put.calls(l, c, y))),
    Fm.then(l, a, m, Fm.put(l, c, y), Fm.then(a, b, m, Fm.far(a, w, c), Fm.push(b, w, f, L.What.answer{}, c)))}

def only.at(+l: L.Link, -m: L.Link, +c: U32, +y: L.Call, g: Only(l, m, c, y)) -> {I.call(m, c) == Some{y} : Maybe<&2, L.Call>}:
  match g:
    case Tuple{e, _}:
      %Equal.sym(L.Dict(L.Call), L.Link.calls(m), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), e) : {Tr.Tree.get(~L.Call, _, c) == Some{y} : Maybe<&2, L.Call>}
      Tp.get.same(~L.Call, L.Link.calls(l), c, y)

def no.fine(-l: L.Link, +m: L.Link, +q: St.Mid, -p: Nat, +c: U32, +z: L.Call, +hz: {I.call(m, c) == Some{z} : Maybe<&2, L.Call>}, ho: {L.Call.is_open(z) == True{} : Bool},
  h: K.P2(Fr.Thens(False{}, l, m, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), So(Bool.not(I.c.open(m, c) && (I.c.silent(m, c) && Bool.not(I.c.goes(m, c)))) || I.x.freed(m, I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c)))) -> St.Fine(m, done(q), Nil{}, p, 0n):
  match h:
    case Tuple{Tuple{f, _}, hr}:
      back.fine(m, q, p, c, z, hz, ho, f, hr)

# LAW: the call comes back
def no(+l: L.Link, +q: St.Mid, +p: Nat, +c: U32, x: Fresh, w0: Waits(l, q, p, c, x)) -> Sent(l, L.Link.no(l, c), done(q), p, c, x):
  match x w0:
    case Fresh{+node, +w1, +t0, +under, +root} Tuple{+f, +hx}:
      +y = {L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      +z = {L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.local{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      +a = {L.Link.far(L.Link.put(l, c, z), w1, c) : L.Link}
      +m = {L.Link.push(a, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(a, w1)), c), L.What.answer{}, c) : L.Link}
      +h = {En.answer.local(l, q, c, Nil{}, node, w1, t0, under, root, Tr.Tree.none{}, Tr.Tree.none{}, p, hx, f) : K.P2(Fr.Thens(False{}, l, m, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), Nil{}, p, 0n, Nil{}, [c]), So(Bool.not(I.c.open(m, c) && (I.c.silent(m, c) && Bool.not(I.c.goes(m, c)))) || I.x.freed(m, I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, c)))}
      +g = {far.push(l, c, z, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(a, w1)), c)) : Only(l, m, c, z)}
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{y}, hx) : Sent(l, L.Link.answer.if(L.Call.is_open(St.read(_)) && L.Answer.is_none(L.Call.answer(St.read(_))), l, c, St.read(_), L.Answer.local{}), done(q), p, c, Fresh{node, w1, t0, under, root})
      Tuple{L.Runs.none{}, Tuple{L.Answer.local{}, Tuple{no.fine(l, m, q, p, c, z, only.at(l, m, c, z, g), {==}, h), Tuple{{==}, g}}}}

# To somebody
# -----------

def so.true(a: Bool) -> So(Tt.so(a, True{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def can.one(m: Bool, d: Bool, -s: Bool, h: So((Bool.not(m) && Bool.not(d)) && s)) -> K.P2(So(Bool.not(d)), So(Tt.so(m, False{}))):
  match m d:
    case False{} False{}:
      Tuple{{==}, {==}}
    case True{} +e:
      K.ff(K.P2(So(Bool.not(e)), So(False{})), h)
    case False{} True{}:
      K.ff(K.P2(So(False{}), So(True{})), h)

def can.dead(+l: L.Link, w: L.Who, +c: U32, h: So(L.Link.can(l, w, c))) -> K.P2(So(Bool.not(I.s.dead(l, w))), So(Tt.so(L.Link.main(l), Bool.not(L.Who.is_same(w, L.Who.one{}))))):
  match w:
    case L.Who.one{}:
      can.one(L.Link.main(l), I.s.dead(l, L.Who.one{}), U32.is_lt(c, L.Link.slots(l)), h)
    case L.Who.two{}:
      Tuple{K.and.l(Bool.not(I.s.dead(l, L.Who.two{})), U32.is_lt(c, L.Link.slots(l)), h), so.true(L.Link.main(l))}
    case L.Who.out{}:
      K.ff(K.P2(So(Bool.not(I.s.dead(l, L.Who.out{}))), So(Tt.so(L.Link.main(l), True{}))), h)

def fits.work(s: L.Side, +c: U32, h: W.Fits.side(s)) -> W.Fits.side(L.Side.add_work(s, c)):
  match s h:
    case L.Side{_, _, _, +work, _, _, _, _, _, _, _, _, _, _} Tuple{a, d}:
      Tuple{Ks.fit.add(~Unit, work, c, Unit{}, a), d}

def kept.work(s: L.Side, -c: U32) -> {Re.kept(L.Side.add_work(s, c)) == Re.kept(s) : Re.Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rest.work(+l: L.Link, +w: L.Who, +c: U32, +h: Re.Held, -p: Nat, -o: Nat, r: Rs.Rest(l, h, p, o)) -> Rs.Rest(L.Link.set(l, w, L.Side.add_work(L.Link.side(l, w), c)), h, p, o):
  match r:
    case Tuple{t, +g}:
      +s = {L.Side.add_work(L.Link.side(l, w), c) : L.Side}
      Rs.rest.keep(l, L.Link.set(l, w, s), h, p, o, Re.set.seen(l, w, s, kept.work(L.Link.side(l, w), c)), At.set.calls(l, w, s), Rs.fitted.set(l, w, s, fits.work(L.Link.side(l, w), c, Rs.fitted.at(l, w, g)), g), t)

def sent.of(+m: L.Link, +c: U32, +w: L.Who) -> L.Link:
  L.Link.push(L.Link.set(m, w, L.Side.add_work(L.Link.side(m, w), c)), w, False{}, L.What.submit{}, c)

# the call c goes to w
def goes(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who) -> L.Link:
  +a = {L.Link.put(l, c, y) : L.Link}
  L.Link.push(L.Link.set(a, w, L.Side.add_work(L.Link.side(a, w), c)), w, False{}, L.What.submit{}, c)

def goes.only(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who) -> Only(l, goes(l, c, y, w), c, y):
  +a = {L.Link.put(l, c, y) : L.Link}
  +b = {L.Link.set(a, w, L.Side.add_work(L.Link.side(a, w), c)) : L.Link}
  +m = {L.Link.push(b, w, False{}, L.What.submit{}, c) : L.Link}
  Tuple{Equal.trans(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(b), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.push.calls(b, w, False{}, L.What.submit{}, c),
      Equal.trans(L.Dict(L.Call), L.Link.calls(b), L.Link.calls(a), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.set.calls(a, w, L.Side.add_work(L.Link.side(a, w), c)), At.put.calls(l, c, y))),
    Fm.then(l, a, m, Fm.put(l, c, y), Fm.then(a, b, m, Fm.work(a, w, c), Fm.push(b, w, False{}, L.What.submit{}, c)))}

# w1 does not wait for the call by its name, and it is near when a role has it
def Free(+l: L.Link, +q: St.Mid, +c: U32, +w1: L.Who, +w: L.Who) -> Data:
  K.P2(So(Tt.so(L.Runs.is_near(L.Runs.new{w}), L.Who.is_same(w1, L.Who.out{}) || I.s.near(l, w1, c))), So(I.s.runs(l, w1) || (I.x.over(I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, w1) || Bool.not(I.s.named(l, w1, c)))))

# LAW: w gets the call
def give(+l: L.Link, +q: St.Mid, +p: Nat, +c: U32, x: Fresh, +w: L.Who, w0: Waits(l, q, p, c, x), +hd: So(Bool.not(I.s.dead(l, w))), +hm: So(Tt.so(L.Link.main(l), Bool.not(L.Who.is_same(w, L.Who.one{})))), +hw: So(Bool.not(L.Who.is_same(Fresh.from(x), w))), hf: Free(l, q, c, Fresh.from(x), w)) ->
  Sent(l, L.Link.send(True{}, l, c, w, z => z), done(q), p, c, x):
  match x w0 hf:
    case Fresh{+node, +w1, +t0, +under, +root} Tuple{Tuple{+old, +r}, +hx} Tuple{+h1, +h2}:
      +y = {L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      +z = {L.Call{node, w1, t0, under, root, True{}, L.Runs.new{w}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
      +a = {L.Link.put(l, c, z) : L.Link}
      +b = {L.Link.set(a, w, L.Side.add_work(L.Link.side(a, w), c)) : L.Link}
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{y}, hx) : Sent(l, sent.of(L.Link.edit.if(Maybe.is_some(&2, L.Call, _), l, c, L.Call.with_runs(St.read(_), L.Runs.new{w})), c, w), done(q), p, c, Fresh{node, w1, t0, under, root})
      Tuple{L.Runs.new{w}, Tuple{L.Answer.none{}, Tuple{Tuple{Sd.sends(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, t0, under, root, w, Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, old, hd, hw, hm, h1, h2),
          Rs.rest.push(b, w, False{}, L.What.submit{}, c, St.Mid.h(q), p, 0n, rest.work(a, w, c, St.Mid.h(q), p, 0n, Rs.rest.put(l, St.Mid.h(q), c, y, z, p, 0n, p, 0n, hx, {==}, Tuple{Unit{}, Unit{}}, Rs.step.same(0n, I.one_if(Maybe.is_some(&2, U32, under)), p, 0n), r)))},
        Tuple{{==}, goes.only(l, c, z, w)}}}}
# A call of the outside
# ---------------------

def can.out(+l: L.Link, w: L.Who, +c: U32, h: So(L.Link.can(l, w, c))) -> So(Bool.not(L.Who.is_same(L.Who.out{}, w))):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      h

def or.r(a: Bool, b: Bool, -c: Bool, h: So(c)) -> So(a || (b || c)):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      h

def out.free(+l: L.Link, +q: St.Mid, -p: Nat, +c: U32, +w: L.Who, f: St.Fine(l, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), Nil{}, p, 0n)) -> Free(l, q, c, L.Who.out{}, w):
  match f:
    case Tuple{+old, _}:
      Tuple{so.true(L.Runs.is_near(L.Runs.new{w})), or.r(I.s.runs(l, L.Who.out{}), I.x.over(I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, L.Who.out{}), Bool.not(I.s.named(l, L.Who.out{}, c)),
        Ge.alone(l, St.Mid.d(q), St.Mid.g(q), I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}, old, L.Who.one{}, c, 0, 0))}

# to w, or what else is done
def send(b: Bool, +l: L.Link, +q: St.Mid, +p: Nat, +c: U32, +node: U32, +t0: U32, +w: L.Who, -other: L.Link -> L.Link, +hb: {L.Link.can(l, w, c) == b : Bool}, +w0: Waits(l, q, p, c, Fresh{node, L.Who.out{}, t0, None{}, None{}}), h: Sent(l, other(l), done(q), p, c, Fresh{node, L.Who.out{}, t0, None{}, None{}})) ->
  Sent(l, L.Link.send(b, l, c, w, other), done(q), p, c, Fresh{node, L.Who.out{}, t0, None{}, None{}}):
  match b:
    case True{}:
      +d = {can.dead(l, w, c, hb) : K.P2(So(Bool.not(I.s.dead(l, w))), So(Tt.so(L.Link.main(l), Bool.not(L.Who.is_same(w, L.Who.one{})))))}
      give(l, q, p, c, Fresh{node, L.Who.out{}, t0, None{}, None{}}, w, w0, K.p2.fst(So(Bool.not(I.s.dead(l, w))), So(Tt.so(L.Link.main(l), Bool.not(L.Who.is_same(w, L.Who.one{})))), d), K.p2.snd(So(Bool.not(I.s.dead(l, w))), So(Tt.so(L.Link.main(l), Bool.not(L.Who.is_same(w, L.Who.one{})))), d), can.out(l, w, c, hb),
        out.free(l, q, p, c, w, K.p2.fst(St.Fine(l, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), Nil{}, p, 0n), {I.call(l, c) == Some{call(Fresh{node, L.Who.out{}, t0, None{}, None{}}, L.Runs.none{}, L.Answer.none{})} : Maybe<&2, L.Call>}, w0)))
    case False{}:
      h

# LAW: a call of the outside goes to a helper that lives, or comes back
def serve(+c: U32, +w: L.Who, +l: L.Link, +q: St.Mid, +p: Nat, +node: U32, +t0: U32, +w0: Waits(l, q, p, c, Fresh{node, L.Who.out{}, t0, None{}, None{}})) -> Sent(l, L.Link.serve(c, w, l), done(q), p, c, Fresh{node, L.Who.out{}, t0, None{}, None{}}):
  send(L.Link.can(l, w, c), l, q, p, c, node, t0, w, (+m) => L.Link.send(L.Link.can(m, L.Who.two{}, c), m, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c))), {==}, w0,
    send(L.Link.can(l, L.Who.two{}, c), l, q, p, c, node, t0, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c)), {==}, w0,
      send(L.Link.can(l, L.Who.one{}, c), l, q, p, c, node, t0, L.Who.one{}, j => L.Link.no(j, c), {==}, w0, no(l, q, p, c, Fresh{node, L.Who.out{}, t0, None{}, None{}}, w0))))

# the next one of the places
def placed(l: L.Link, ps: List<&2, L.Who>) -> L.Link:
  L.Link.with_places(l, ps)

def shift.alike(l: L.Link, +ps: List<&2, L.Who>) -> Lo.Alike(l, placed(l, ps)):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone}:
      +a = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone} : L.Link}
      +b = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, ps, ask, asked, loose, gone} : L.Link}
      Tuple{{==}, Tuple{{==}, Tuple{W.Three{{==}, {==}, {==}}, Tuple{Rn.nodes.eq(a, b, {==}), Rn.kids.eq(a, b, {==})}}}}

def shift.seen(l: L.Link, -ps: List<&2, L.Who>) -> {Re.seen(placed(l, ps)) == Re.seen(l) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def shift.calls(l: L.Link, -ps: List<&2, L.Who>) -> {L.Link.calls(placed(l, ps)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def shift.side(l: L.Link, -ps: List<&2, L.Who>, w: L.Who) -> {L.Link.side(placed(l, ps), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def shift.firm(l: L.Link, -ps: List<&2, L.Who>) -> Fm.Same(l, placed(l, ps)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# LAW: the places say nothing of the link
def shift.fine(+l: L.Link, +ps: List<&2, L.Who>, +q: St.Mid, -p: Nat, -o: Nat, f: St.Fine(l, q, Nil{}, p, o)) -> St.Fine(placed(l, ps), q, Nil{}, p, o):
  match f:
    case Tuple{+old, Tuple{t, +g}}:
      +m = {placed(l, ps) : L.Link}
      Tuple{Al.alike(l, St.Mid.d(q), St.Mid.g(q), m, Nil{}, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, shift.alike(l, ps)),
        Rs.rest.keep(l, m, St.Mid.h(q), p, o, shift.seen(l, ps), shift.calls(l, ps), Rs.fitted.same(l, m, L.Link.side(l, L.Who.one{}), shift.side(l, ps, L.Who.one{}), shift.side(l, ps, L.Who.two{}), shift.side(l, ps, L.Who.out{}), g), t)}

def shift(+l: L.Link, +ps: List<&2, L.Who>, +q: St.Mid, -p: Nat, +c: U32, +x: Fresh, w0: Waits(l, q, p, c, x)) -> Waits(placed(l, ps), q, p, c, x):
  match w0:
    case Tuple{f, h}:
      Tuple{shift.fine(l, ps, Fr.with(q, [c], Nil{}, Nil{}, Nil{}), p, 0n, f), (%Equal.sym(L.Dict(L.Call), L.Link.calls(placed(l, ps)), L.Link.calls(l), shift.calls(l, ps)) : {Tr.Tree.get(~L.Call, _, c) == Some{call(x, L.Runs.none{}, L.Answer.none{})} : Maybe<&2, L.Call>}; h)}

# LAW: whatever the places are
def place(l: L.Link, +q: St.Mid, +p: Nat, +c: U32, +node: U32, +t0: U32, w0: Waits(l, q, p, c, Fresh{node, L.Who.out{}, t0, None{}, None{}})) -> Sent(l, L.Place.take(l, w => m => L.Link.serve(c, w, m), m => L.Link.serve(c, L.Who.two{}, m)), done(q), p, c, Fresh{node, L.Who.out{}, t0, None{}, None{}}):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Con{+w, +ps}, +ask, +asked, +loose, +gone}:
      serve(c, w, L.Link{main, cap, slots, names, shapes, calls, one, two, out, ps, ask, asked, loose, gone}, q, p, node, t0, shift(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Con{w, ps}, ask, asked, loose, gone}, ps, q, p, c, Fresh{node, L.Who.out{}, t0, None{}, None{}}, w0))
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Nil{}, +ask, +asked, +loose, +gone}:
      serve(c, L.Who.two{}, L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, asked, loose, gone}, q, p, node, t0, w0)
