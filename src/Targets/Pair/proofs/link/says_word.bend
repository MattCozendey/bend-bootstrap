# The word of the user
# ====================
#
# LAW begin, LAW response: main of the pair waits for the user, and the outside brings the word. The heap gets its bytes, and role one has the word.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./supply.bend as Su
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cut.bend as Rc
import ./line.bend as Ln
import ./arrive.bend as Ar
import ./block_link.bend as Bk
import ./wide.bend as Wi
import ./born.bend as Bn
import ./aside.bend as As
import ./room.bend as Rm
import ./rekey.bend as Rk
import ./says_law.bend as Sl
import ./step.bend as Sp
import ../../../../Shared/proofs/tree.bend as Tp
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./unkey.bend as Uk
import ./says_block.bend as Sb
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./direct.bend as Dc
import ./sees.bend as Se
import ./sees_value.bend as Sv
import ./talk_value.bend as Tv
import ./talk_over.bend as To
import ./talk_rows.bend as Rt
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as Es
import ./ended.bend as Ed
import ./evict.bend as Ec
import ./says_evict.bend as Sv0
import ./call_over.bend as Co
import ./rest_use.bend as Us
import ./call_token.bend as Ct
import ./opens.bend as Os
import ./says_over.bend as So0
import ./firm.bend as Fm
import ./serve.bend as Se0
import ./new_call.bend as Nc
import ./says_submit.bend as Sm
import ./says_call.bend as Sc
import ./word.bend as Wo
import ../../../../Shared/proofs/lin.bend as Li

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The bytes of the word
# ---------------------

type Mb is Data:
  Mb{l: L.Link, e: Bl.Mean, n: U32, bs: T.Bytes()}

def more(e: Bl.Mean, n: U32, bs: T.Bytes()) -> Bl.Mean:
  match e:
    case Bl.Mean{d, b, o, ns}:
      Bl.Mean{d, Tr.Tree.add(~T.Bytes(), b, n, bs), o, ns}

def more.know(q: Mb) -> Data:
  match q:
    case Mb{+l, e, n, _}:
      K.P2({I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, Bl.Blocks(l, e))

def more.goal(q: Mb, +j: U32) -> Data:
  match q:
    case Mb{l, e, n, bs}:
      Bl.Block.at(Tc.bone(Unit{}, I.shape(l, j)), more(e, n, bs), j)

def more.at(m: Maybe<&2, L.Shape>, +l: L.Link, +d: I.Items(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +ns: Bo.Names, +n: U32, +bs: T.Bytes(), +j: U32, +em: {I.shape(l, j) == m : Maybe<&2, L.Shape>}, hs: {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}, h: Bl.Block.at(Tc.bone(Unit{}, m), Bl.Mean{d, b, o, ns}, j)) ->
  Bl.Block.at(Tc.bone(Unit{}, m), Bl.Mean{d, Tr.Tree.add(~T.Bytes(), b, n, bs), o, ns}, j):
  match m h:
    case None{} _:
      Unit{}
    case Some{L.Shape{+cs, +sz, +us}} Tuple{+a, +c}:
      Tuple{(%Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j), Tr.Tree.get(~T.Bytes(), b, j), Rm.get.not(b, n, bs, j, Bn.not.new(U32.is_eq(n, j), l, n, j, {==}, hs, (%Equal.sym(Maybe<&2, L.Shape>, I.shape(l, j), Some{L.Shape{cs, sz, us}}, em) : So(Maybe.is_some(&2, L.Shape, _)); {==})))) :
          {Bl.says(ns, Bl.vals(cs, d), _) == I.item(d, j) : Maybe<&2, Bo.Item>}; a), c}

def more.each(+q: Mb, +h: more.know(q), +j: U32) -> more.goal(q, j):
  match q h:
    case Mb{+l, Bl.Mean{+d, +b, +o, +ns}, +n, +bs} Tuple{+hs, +hb}:
      more.at(I.shape(l, j), l, d, b, o, ns, n, bs, j, {==}, hs, Ev.out(i => Bl.Block.at(Tc.bone(Unit{}, I.shape(l, i)), Bl.Mean{d, b, o, ns}, i), hb, j))

# The count of the bodies
# -----------------------

def spoken(+l: L.Link, +s: Ro.Say<L.Body>) -> L.Link:
  L.Link.user(l, s)

def Seen.word(s: Re.Seen, us: L.Us()) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, e, _, g, h, i, j, k, m, n}:
      Re.Seen{a, b, c, d, e, us, g, h, i, j, k, m, n}

def spoken.seen(l: L.Link, +s: Ro.Say<L.Body>) -> {Re.seen(spoken(l, s)) == Seen.word(Re.seen(l), L.Say.body(s)) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}

def spoken.calls(l: L.Link, -s: Ro.Say<L.Body>) -> {L.Link.calls(spoken(l, s)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

type Wn is Data:
  Wn{l: L.Link, h: I.Ranks(), n: U32, z: Nat}

def Node.at(-s: Re.Seen, -t: L.Dict(L.Call), +h: I.Ranks(), +j: U32) -> Data:
  Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, j)

def node.know(q: Wn) -> Data:
  match q:
    case Wn{+l, +h, +n, _}:
      K.P2({Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, K.P2({L.Side.user(L.Link.side(l, L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, Ev.Every(j => Node.at(Re.seen(l), L.Link.calls(l), h, j))))

def node.goal(q: Wn, +j: U32) -> Data:
  match q:
    case Wn{+l, +h, +n, z}:
      Node.at(Seen.word(Re.seen(l), [n]), L.Link.calls(l), Tr.Tree.add(~Nat, h, n, z), j)

def shape.same(s: Re.Seen, -us: L.Us(), -j: U32) -> {Re.shape(Seen.word(s, us), j) == Re.shape(s, j) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def others.same(s: Re.Seen, -us: L.Us(), -x: Nat, -j: U32) -> {Re.others(Seen.word(s, us), x, j) == Re.others(s, x, j) : Nat}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def one.more(+a: Nat, +r: Nat, +i: Nat) -> {Nat.add(a, Nat.add(Nat.add(i, 0n), r)) == Nat.add(i, Nat.add(a, r)) : Nat}:
  Li.eq([a, r, i], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{2n}, Li.E.k{0n}}, Li.E.v{1n}}}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}, {==})

def bodies.more(s: Re.Seen, +n: U32, +j: U32, +e: {Re.bodies(s, j) == Re.bodies(Seen.word(s, Nil{}), j) : Nat}) -> {Re.bodies(Seen.word(s, [n]), j) == Nat.add(I.one_if(U32.is_eq(n, j)), Re.bodies(Seen.word(s, Nil{}), j)) : Nat}:
  match s:
    case Re.Seen{+a, _, _, _, _, _, +g, +h, +i, _, _, _, _}:
      one.more(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, j))), Nat.add(I.times(L.Body.name(g), j), Nat.add(I.times(h, j), I.times(i, j))), I.one_if(U32.is_eq(n, j)))

def word.none(l: L.Link, h: {L.Side.user(L.Link.side(l, L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}) -> {Re.seen(l) == Seen.word(Re.seen(l), Nil{}) : Re.Seen}:
  match l:
    case L.Link{+m, +c, +s, +n, +sh, +cs, L.Side{+v, +k, +o, +w, +ct, +wt, +aw, +nr, +dr, +us, +fi, +nw, +ru, +de}, +two, +out, +p, +a, +as, +lo, +go}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, Re.Seen, z => Re.seen(L.Link{m, c, s, n, sh, cs, L.Side{v, k, o, w, ct, wt, aw, nr, dr, z, fi, nw, ru, de}, two, out, p, a, as, lo, go}), us, None{}, h)

def node.none(m: Maybe<&2, L.Shape>, -g: Maybe<&2, Nat>, -u: Nat, -z: Nat, h: W.Node.is(m, g, u), e: {g == None{} : Maybe<&2, Nat>}) -> W.Node.is(m, Some{z}, u):
  match m h:
    case None{} h:
      h
    case Some{+y} Tuple{_, a}:
      K.none.some(Nat, W.Node.is(Some{y}, Some{z}, u), W.Shape.size(y), Equal.trans(Maybe<&2, Nat>, None{}, g, Some{W.Shape.size(y)}, Equal.sym(Maybe<&2, Nat>, g, None{}, e), a))

# with the size of the new body
def node.pick(b: Bool, +m: Maybe<&2, L.Shape>, +z: Nat, +g: Maybe<&2, Nat>, +u: Nat, +k: Nat, hm: So(b) -> {g == None{} : Maybe<&2, Nat>}, h: K.P2(W.Node.is(m, g, u), {k == I.one_if(Maybe.is_some(&2, Nat, g)) : Nat})) -> K.P2(W.Node.is(m, Tb.pick(Nat, b, Some{z}, g), u), {Nat.add(I.one_if(b), k) == I.one_if(Maybe.is_some(&2, Nat, Tb.pick(Nat, b, Some{z}, g))) : Nat}):
  match b h:
    case False{} Tuple{x, y}:
      Tuple{x, y}
    case True{} Tuple{+x, y}:
      +e = {hm({==}) : {g == None{} : Maybe<&2, Nat>}}
      Tuple{node.none(m, g, u, z, x, e), (%Equal.sym(Nat, k, 0n, (%e : {k == I.one_if(Maybe.is_some(&2, Nat, _)) : Nat}; y)) : {Nat.add(1n, _) == 1n : Nat}; {==})}

def node.each(+q: Wn, +hs: node.know(q), +j: U32) -> node.goal(q, j):
  match q hs:
    case Wn{+l, +h, +n, +z} Tuple{+hn, Tuple{+hu, +ho}}:
      +s = {Re.seen(l) : Re.Seen}
      +x = {I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), j) : Nat}
      +h1 = {Tr.Tree.add(~Nat, h, n, z) : I.Ranks()}
      +es = {word.none(l, hu) : {s == Seen.word(s, Nil{}) : Re.Seen}}
      +eb = {Equal.cong(Re.Seen, Nat, y => Re.bodies(y, j), s, Seen.word(s, Nil{}), es) : {Re.bodies(s, j) == Re.bodies(Seen.word(s, Nil{}), j) : Nat}}
      %Equal.sym(Maybe<&2, L.Shape>, Re.shape(Seen.word(s, [n]), j), Re.shape(s, j), shape.same(s, [n], j)) : K.P2(W.Node.is(_, Tr.Tree.get(~Nat, h1, j), Re.others(Seen.word(s, [n]), x, j)), {Re.bodies(Seen.word(s, [n]), j) == I.one_if(L.Dict.has(~Nat, h1, j)) : Nat})
      %Equal.sym(Nat, Re.others(Seen.word(s, [n]), x, j), Re.others(s, x, j), others.same(s, [n], x, j)) : K.P2(W.Node.is(Re.shape(s, j), Tr.Tree.get(~Nat, h1, j), _), {Re.bodies(Seen.word(s, [n]), j) == I.one_if(L.Dict.has(~Nat, h1, j)) : Nat})
      %Equal.sym(Nat, Re.bodies(Seen.word(s, [n]), j), Nat.add(I.one_if(U32.is_eq(n, j)), Re.bodies(Seen.word(s, Nil{}), j)), bodies.more(s, n, j, eb)) : K.P2(W.Node.is(Re.shape(s, j), Tr.Tree.get(~Nat, h1, j), Re.others(s, x, j)), {_ == I.one_if(L.Dict.has(~Nat, h1, j)) : Nat})
      %eb : K.P2(W.Node.is(Re.shape(s, j), Tr.Tree.get(~Nat, h1, j), Re.others(s, x, j)), {Nat.add(I.one_if(U32.is_eq(n, j)), _) == I.one_if(L.Dict.has(~Nat, h1, j)) : Nat})
      %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, h1, j), Tb.pick(Nat, U32.is_eq(n, j), Some{z}, Tr.Tree.get(~Nat, h, j)), Tb.dict.add(~Nat, h, n, z, j)) : K.P2(W.Node.is(Re.shape(s, j), _, Re.others(s, x, j)), {Nat.add(I.one_if(U32.is_eq(n, j)), Re.bodies(s, j)) == I.one_if(Maybe.is_some(&2, Nat, _)) : Nat})
      node.pick(U32.is_eq(n, j), Re.shape(s, j), z, Tr.Tree.get(~Nat, h, j), Re.others(s, x, j), Re.bodies(s, j), e => (%Q.eq.of(n, j, e) : {Tr.Tree.get(~Nat, h, _) == None{} : Maybe<&2, Nat>}; hn), Ev.out(i => Node.at(s, L.Link.calls(l), h, i), ho, j))

# The rest of the link
# --------------------

def spare.same(s: Re.Seen, -us: L.Us()) -> {Re.spare(s) == Re.spare(Seen.word(s, us)) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def views.same(s: Re.Seen, -us: L.Us(), h: Re.Views(s)) -> Re.Views(Seen.word(s, us)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def table(+l: L.Link, +h: I.Ranks(), +n: U32, +z: Nat, +s: Ro.Say<L.Body>, +hs: {L.Say.body(s) == [n] : L.Us()}, +hn: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hu: {L.Side.user(L.Link.side(l, L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, t: Re.Table(Re.seen(l), L.Link.calls(l), Re.Held{h, Nil{}}, 0n, 0n)) ->
  Re.Table(Re.seen(spoken(l, s)), L.Link.calls(spoken(l, s)), Re.Held{Tr.Tree.add(~Nat, h, n, z), Nil{}}, 0n, 0n):
  match t:
    case Tuple{a, Tuple{+b, Tuple{c, Tuple{d, e}}}}:
      %Equal.sym(L.Dict(L.Call), L.Link.calls(spoken(l, s)), L.Link.calls(l), spoken.calls(l, s)) : Re.Table(Re.seen(spoken(l, s)), _, Re.Held{Tr.Tree.add(~Nat, h, n, z), Nil{}}, 0n, 0n)
      %Equal.sym(Re.Seen, Re.seen(spoken(l, s)), Seen.word(Re.seen(l), [n]), (%hs : {Re.seen(spoken(l, s)) == Seen.word(Re.seen(l), _) : Re.Seen}; spoken.seen(l, s))) : Re.Table(_, L.Link.calls(l), Re.Held{Tr.Tree.add(~Nat, h, n, z), Nil{}}, 0n, 0n)
      Tuple{a, Tuple{Ev.in(~Wn, ~node.know, ~node.goal, ~node.each, Wn{l, h, n, z}, Tuple{hn, Tuple{hu, b}}),
        Tuple{(%spare.same(Re.seen(l), [n]) : Re.Count(_, L.Link.calls(l), 0n, 0n); c), Tuple{(%spare.same(Re.seen(l), [n]) : Su.Free(~L.Call, _, L.Link.calls(l)); d), views.same(Re.seen(l), [n], e)}}}}

def fitted(l: L.Link, -s: Ro.Say<L.Body>, h: Rs.Fitted(l)) -> Rs.Fitted(spoken(l, s)):
  match l h:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} W.Three{a, b, c}:
      W.Three{a, b, c}

def fine(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +n: U32, +z: Nat, +s: Ro.Say<L.Body>, +hs: {L.Say.body(s) == [n] : L.Us()}, +hn: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hu: {L.Side.user(L.Link.side(l, L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>},
  +hm: {L.Link.main(l) == True{} : Bool}, +hw: {I.s.waits_user(l, L.Who.one{}) == True{} : Bool}, f: Sp.Stood(l, d, g, h)) -> Sp.Stood(spoken(l, s), d, g, Tr.Tree.add(~Nat, h, n, z)):
  match f:
    case Tuple{+a, Tuple{b, c}}:
      Tuple{Wo.word(l, d, g, s, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, a, hm, hw), Tuple{table(l, h, n, z, s, hs, hn, hu, b), fitted(l, s, c)}}

# What the sides see
# ------------------

def spoken.side(l: L.Link, -s: Ro.Say<L.Body>, w: L.Who) -> {Ts.seen(L.Link.side(spoken(l, s), w)) == Ts.seen(L.Link.side(l, w)) : Ts.Seen}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def spoken.roles(l: L.Link, -s: Ro.Say<L.Body>) -> {Sl.roles(spoken(l, s)) == Sl.roles(l) : Sl.Roles}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}

def spoken.shapes(l: L.Link, -s: Ro.Say<L.Body>) -> {L.Link.shapes(spoken(l, s)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def spoken.out(l: L.Link, -s: Ro.Say<L.Body>) -> {L.Link.side(spoken(l, s), L.Who.out{}) == L.Link.side(l, L.Who.out{}) : L.Side}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def spoken.user(l: L.Link, +s: Ro.Say<L.Body>) -> {L.Side.user(L.Link.side(spoken(l, s), L.Who.one{})) == Some{s} : Maybe<&2, Ro.Say<L.Body>>}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}

type Rq is Data:
  Rq{d: I.Items(), l: L.Link, s: Ro.Say<L.Body>, w: L.Who}

def role.know(q: Rq) -> Data:
  Unit

def role.goal(q: Rq, +k: U32) -> Data:
  match q:
    case Rq{+d, +l, s, +w}:
      Sl.Same.at(d, l, d, spoken(l, s), w, k)

def role.each(+q: Rq, +h: Unit, +k: U32) -> role.goal(q, k):
  match q:
    case Rq{+d, +l, +s, +w}:
      Ln.role.same(d, l, spoken(l, s), w, k, spoken.calls(l, s), spoken.side(l, s, w))

def beside(+d: I.Items(), +l: L.Link, +s: Ro.Say<L.Body>) -> Sl.Beside(d, l, d, spoken(l, s)):
  Tuple{spoken.roles(l, s), Tuple{Ev.in(~Rq, ~role.know, ~role.goal, ~role.each, Rq{d, l, s, L.Who.one{}}, Unit{}), Tuple{Ev.in(~Rq, ~role.know, ~role.goal, ~role.each, Rq{d, l, s, L.Who.two{}}, Unit{}), As.older.calls(l, spoken(l, s), spoken.calls(l, s))}}}

# the talk after the word
def heard(t: Ro.Talk, rs: List<&2, T.Bytes()>) -> Ro.Talk:
  match t:
    case Ro.Talk{got, sent, lent, _, open, work, _, asked}:
      Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rs, asked}

type Hq is Data:
  Hq{d: I.Items(), l: L.Link, s: Ro.Say<L.Body>, t: Ro.Talk, rs: List<&2, T.Bytes()>}

def heard.know(q: Hq) -> Data:
  match q:
    case Hq{+d, +l, _, +t, _}:
      Ev.Every(k => {Ta.talk4(t, k) == Ta.out4(d, l, k) : Ta.Four})

def heard.goal(q: Hq, +k: U32) -> Data:
  match q:
    case Hq{+d, +l, s, t, rs}:
      {Ta.talk4(heard(t, rs), k) == Ta.out4(d, spoken(l, s), k) : Ta.Four}

def heard.is(t: Ro.Talk, -rs: List<&2, T.Bytes()>, -k: U32) -> {Ta.talk4(heard(t, rs), k) == Ta.talk4(t, k) : Ta.Four}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def heard.each(+q: Hq, +h: heard.know(q), +k: U32) -> heard.goal(q, k):
  match q:
    case Hq{+d, +l, +s, +t, +rs}:
      Equal.trans(Ta.Four, Ta.talk4(heard(t, rs), k), Ta.talk4(t, k), Ta.out4(d, spoken(l, s), k), heard.is(t, rs, k), Equal.trans(Ta.Four, Ta.talk4(t, k), Ta.out4(d, l, k), Ta.out4(d, spoken(l, s), k), Ev.out(j => {Ta.talk4(t, j) == Ta.out4(d, l, j) : Ta.Four}, h, k),
        Equal.sym(Ta.Four, Ta.side4(d, spoken(l, s), L.Who.out{}, k), Ta.side4(d, l, L.Who.out{}, k), Ts.same.at(d, l, spoken(l, s), L.Who.out{}, k, spoken.calls(l, s), spoken.side(l, s, L.Who.out{})))))

def heard.once(t: Ro.Talk, -rs: List<&2, T.Bytes()>, h: W.Once(t)) -> W.Once(heard(t, rs)):
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def talks(+d: I.Items(), +l: L.Link, +s: Ro.Say<L.Body>, +t: Ro.Talk, +rs: List<&2, T.Bytes()>, h: Sl.Talks(l, d, t)) -> Sl.Talks(spoken(l, s), d, heard(t, rs)):
  match h:
    case Tuple{+a, o}:
      Tuple{Ev.in(~Hq, ~heard.know, ~heard.goal, ~heard.each, Hq{d, l, s, t, rs}, a), heard.once(t, rs, o)}
