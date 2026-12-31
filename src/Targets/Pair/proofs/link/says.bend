# The law of the outside
# ======================
#
# LAW says: the text is in says_law.bend. First the body of the last request can go, then comes the row.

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
import ./says_word.bend as Wd
import ./says_main.bend as Mn
import ./lose.bend as Lo2
import ../../nest.bend as Ne
import ./says_blocks.bend as Bs
import ./says_cancel.bend as Sx
import ./says_one.bend as On
import ./says_two.bend as Tw
import ./release_rest.bend as Rr
import ./alike.bend as Al
import ./look.bend as Lk0
import ./says_row.bend as Sw

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The start
# ---------

def Seen.next(s: Re.Seen) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, e, f, g, h, i, j, k, m, n}:
      Re.Seen{a, b, c, d, e, f, g, Nil{}, List.append(&2, U32, h, i), j, k, m, n}

def next.seen(l: L.Link, -ps: List<&2, L.Who>) -> {Re.seen(L.Link.next(l, ps)) == Seen.next(Re.seen(l)) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def next.calls(l: L.Link, -ps: List<&2, L.Who>) -> {L.Link.calls(L.Link.next(l, ps)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def next.side(l: L.Link, -ps: List<&2, L.Who>, w: L.Who) -> {L.Link.side(L.Link.next(l, ps), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def next.shapes(l: L.Link, -ps: List<&2, L.Who>) -> {L.Link.shapes(L.Link.next(l, ps)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def next.near(l: L.Link, -ps: List<&2, L.Who>) -> As.Near(l, L.Link.next(l, ps)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def next.main(l: L.Link, -ps: List<&2, L.Who>) -> {L.Link.main(L.Link.next(l, ps)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def next.alike(+l: L.Link, +ps: List<&2, L.Who>) -> Lk0.Alike(l, L.Link.next(l, ps)):
  +m = {L.Link.next(l, ps) : L.Link}
  Tuple{next.main(l, ps), Tuple{next.calls(l, ps), Tuple{W.Three{Equal.cong(L.Side, L.Side, z => Lk0.bare(z), L.Link.side(m, L.Who.one{}), L.Link.side(l, L.Who.one{}), next.side(l, ps, L.Who.one{})), Equal.cong(L.Side, L.Side, z => Lk0.bare(z), L.Link.side(m, L.Who.two{}), L.Link.side(l, L.Who.two{}), next.side(l, ps, L.Who.two{})),
      Equal.cong(L.Side, L.Side, z => Lk0.bare(z), L.Link.side(m, L.Who.out{}), L.Link.side(l, L.Who.out{}), next.side(l, ps, L.Who.out{}))}, Tuple{Rn.nodes.eq(l, m, next.shapes(l, ps)), Rn.kids.eq(l, m, next.shapes(l, ps))}}}}

def bodies.next(s: Re.Seen, +j: U32) -> {Re.bodies(Seen.next(s), j) == Re.bodies(s, j) : Nat}:
  match s:
    case Re.Seen{+a, _, _, _, _, +f, +g, +h, +i, _, _, _, _}:
      Equal.cong(Nat, Nat, z => Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, j))), Nat.add(I.times(f, j), Nat.add(I.times(L.Body.name(g), j), z))), I.times(List.append(&2, U32, h, i), j), Nat.add(I.times(h, j), I.times(i, j)), Rr.times.append(h, i, j))

def shape.next(s: Re.Seen, -j: U32) -> {Re.shape(Seen.next(s), j) == Re.shape(s, j) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def others.next(s: Re.Seen, -x: Nat, -j: U32) -> {Re.others(Seen.next(s), x, j) == Re.others(s, x, j) : Nat}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def spare.next(s: Re.Seen) -> {Re.spare(s) == Re.spare(Seen.next(s)) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def views.next(s: Re.Seen, h: Re.Views(s)) -> Re.Views(Seen.next(s)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

type Nq is Data:
  Nq{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held}

def node.know(q: Nq) -> Data:
  match q:
    case Nq{s, t, +h}:
      Ev.Every(j => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j))

def node.goal(q: Nq, +j: U32) -> Data:
  match q:
    case Nq{s, t, +h}:
      Re.Node.of(Seen.next(s), I.sum(~L.Call, ~I.call.uses, t, j), h, j)

def node.each(+q: Nq, +hs: node.know(q), +j: U32) -> node.goal(q, j):
  match q:
    case Nq{+s, +t, +h}:
      +x = {Re.owed(h, I.sum(~L.Call, ~I.call.uses, t, j), j) : Nat}
      %Equal.sym(Maybe<&2, L.Shape>, Re.shape(Seen.next(s), j), Re.shape(s, j), shape.next(s, j)) : K.P2(W.Node.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(Seen.next(s), x, j)), {Re.bodies(Seen.next(s), j) == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat})
      %Equal.sym(Nat, Re.others(Seen.next(s), x, j), Re.others(s, x, j), others.next(s, x, j)) : K.P2(W.Node.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), _), {Re.bodies(Seen.next(s), j) == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat})
      %Equal.sym(Nat, Re.bodies(Seen.next(s), j), Re.bodies(s, j), bodies.next(s, j)) : K.P2(W.Node.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, x, j)), {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat})
      Ev.out(i => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, i), h, i), hs, j)

def table(+l: L.Link, +ps: List<&2, L.Who>, +h: Re.Held, t: Re.Table(Re.seen(l), L.Link.calls(l), h, 0n, 0n)) -> Re.Table(Re.seen(L.Link.next(l, ps)), L.Link.calls(L.Link.next(l, ps)), h, 0n, 0n):
  match t:
    case Tuple{a, Tuple{+b, Tuple{c, Tuple{d, e}}}}:
      +s = {Re.seen(l) : Re.Seen}
      %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.next(l, ps)), L.Link.calls(l), next.calls(l, ps)) : Re.Table(Re.seen(L.Link.next(l, ps)), _, h, 0n, 0n)
      %Equal.sym(Re.Seen, Re.seen(L.Link.next(l, ps)), Seen.next(s), next.seen(l, ps)) : Re.Table(_, L.Link.calls(l), h, 0n, 0n)
      Tuple{a, Tuple{Ev.in(~Nq, ~node.know, ~node.goal, ~node.each, Nq{s, L.Link.calls(l), h}, b), Tuple{(%spare.next(s) : Re.Count(_, L.Link.calls(l), 0n, 0n); c), Tuple{(%spare.next(s) : Su.Free(~L.Call, _, L.Link.calls(l)); d), views.next(s, e)}}}}

def fitted(l: L.Link, -ps: List<&2, L.Who>, h: Rs.Fitted(l)) -> Rs.Fitted(L.Link.next(l, ps)):
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} W.Three{a, b, c}:
      W.Three{a, b, c}

def fine(+l: L.Link, +ps: List<&2, L.Who>, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), f: Sp.Stood(l, d, g, h)) -> Sp.Stood(L.Link.next(l, ps), d, g, h):
  match f:
    case Tuple{+a, Tuple{b, c}}:
      Tuple{Al.alike(l, d, g, L.Link.next(l, ps), Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, a, next.alike(l, ps)), Tuple{table(l, ps, Re.Held{h, Nil{}}, b), fitted(l, ps, c)}}

type Nt0 is Data:
  Nt0{l: L.Link, d: I.Items(), t: Ro.Talk, ps: List<&2, L.Who>}

def talk.know(q: Nt0) -> Data:
  match q:
    case Nt0{+l, +d, +t, _}:
      Ev.Every(k => {Ta.talk4(t, k) == Ta.out4(d, l, k) : Ta.Four})

def talk.goal(q: Nt0, +k: U32) -> Data:
  match q:
    case Nt0{+l, +d, +t, ps}:
      {Ta.talk4(t, k) == Ta.out4(d, L.Link.next(l, ps), k) : Ta.Four}

def talk.each(+q: Nt0, +h: talk.know(q), +k: U32) -> talk.goal(q, k):
  match q:
    case Nt0{+l, +d, +t, +ps}:
      +m = {L.Link.next(l, ps) : L.Link}
      Equal.trans(Ta.Four, Ta.talk4(t, k), Ta.out4(d, l, k), Ta.out4(d, m, k), Ev.out(j => {Ta.talk4(t, j) == Ta.out4(d, l, j) : Ta.Four}, h, k),
        Equal.sym(Ta.Four, Ta.side4(d, m, L.Who.out{}, k), Ta.side4(d, l, L.Who.out{}, k), Ts.same.at(d, l, m, L.Who.out{}, k, next.calls(l, ps), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(m, L.Who.out{}), L.Link.side(l, L.Who.out{}), next.side(l, ps, L.Who.out{})))))

def like.self(-t: Ro.Talk) -> As.Like(t, t):
  Tuple{{==}, Tuple{{==}, {==}}}

# all that holds before the first command
def start(+f: R.Fix, +a: Ro.Talk, +ps: List<&2, L.Who>, st: Sl.Stands(f), wd: Sl.Words(f, a), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f))) ->
  Sp.Here(As.at(R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), L.Link.next(R.Fix.l0(f), ps), R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f)), a):
  match f st:
    case R.Fix{+r, +main, +t, +l, +w, +d, +g, +h, +o, +ns, +names, +b} Tuple{+f0, Tuple{+hb, Tuple{+hp, Tuple{Tuple{+ht, +hu}, +ha}}}}:
      +m = {L.Link.next(l, ps) : L.Link}
      Tuple{Ln.tokens.calls(r, l, m, d, next.calls(l, ps), tk),
        Tuple{Tuple{fine(l, ps, d, g, h, f0), Tuple{Rk.blocks(l, m, Bl.Mean{d, b, o, ns}, Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(m), L.Link.shapes(l), next.shapes(l, ps)), hb), Tuple{hp, Tuple{Tuple{Ev.in(~Nt0, ~talk.know, ~talk.goal, ~talk.each, Nt0{l, d, t, ps}, ht), hu},
              (%Equal.sym(L.Side, L.Link.side(m, L.Who.out{}), L.Link.side(l, L.Who.out{}), next.side(l, ps, L.Who.out{})) : {L.Side.is_idle(_) == True{} : Bool}; ha)}}}},
          As.words(r, main, t, l, d, g, h, o, ns, names, b, a, t, m, d, h, o, names, b, next.near(l, ps), like.self(t), As.word.self(L.Side.user(L.Link.side(l, L.Who.one{})), b), wd)}}

# What main waits for
# -------------------

def asking(w: L.Wait, r: Bool, u: Ro.Wait, -os: Ro.Table(Ro.Open), -l: L.Link, h: {I.is.waiting(r, w, u, os, l) == True{} : Bool}) -> So(Tt.so(I.is_user(w) && Bool.not(r), I.Wait.is_asking(u))):
  match w r u:
    case L.Wait.user{} False{} Ro.Wait.begin{}:
      {==}
    case L.Wait.user{} False{} Ro.Wait.response{}:
      {==}
    case L.Wait.user{} False{} Ro.Wait.none{}:
      h
    case L.Wait.user{} False{} Ro.Wait.any{_}:
      h
    case L.Wait.user{} True{} _:
      {==}
    case L.Wait.none{} _ _:
      {==}
    case L.Wait.any{} _ _:
      {==}
    case L.Wait.named{_, _} _ _:
      {==}

def main.lives(m: Bool, z: Bool, p: Bool, -Q: Data, -y: Bool, hm: So(Tt.so(p, m)), hd: Su.Fa(m && z), hq: W.Unless(z, Q), f: Q -> So(Tt.so(p, y))) -> So(Tt.so(p, y)):
  match m z p:
    case _ _ False{}:
      {==}
    case True{} False{} True{}:
      f(hq)
    case True{} True{} True{}:
      K.ft(So(y), hd)
    case False{} _ True{}:
      K.ff(So(y), hm)

def main.word(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none())) -> So(Tt.so(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))), L.Link.main(l))):
  Tt.by(4n, [Tt.F.so{Tt.F.or{Tt.F.v{2n}, Tt.F.and{Tt.F.v{0n}, Tt.F.not{Tt.F.v{1n}}}}, Tt.F.and{Tt.F.v{3n}, Tt.F.v{0n}}}], Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.not{Tt.F.v{1n}}}, Tt.F.v{3n}},
    [I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), L.Side.runs(L.Link.side(l, L.Who.one{})), I.s.word(l, L.Who.one{}), L.Link.main(l)], Tuple{Ge.word(l, d, g, Sp.none(), s, L.Who.one{}, 0, 0, 0), Unit{}}, Unit{}, {==})

def stood.of(+f: R.Fix, st: Sl.Stands(f)) -> Sp.Stood(R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), R.Fix.h(f)):
  match st:
    case Tuple{x, _}:
      x

def held(+f: R.Fix, +a: Ro.Talk, +ps: List<&2, L.Who>, +em: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +f0: Sp.Stood(R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), R.Fix.h(f)), hw: W.Waiting(R.Fix.l0(f), L.Who.one{}, a), hd: Su.Fa(R.Fix.main(f) && I.s.dead(R.Fix.l0(f), L.Who.one{}))) -> Sw.Held(L.Link.next(R.Fix.l0(f), ps), R.Fix.main(f), a):
  +l = {R.Fix.l0(f) : L.Link}
  +sd = {L.Link.side(l, L.Who.one{}) : L.Side}
  +m = {L.Link.next(l, ps) : L.Link}
  Tuple{Equal.trans(Bool, R.Fix.main(f), L.Link.main(l), L.Link.main(m), em, Equal.sym(Bool, L.Link.main(m), L.Link.main(l), next.main(l, ps))),
    (%Equal.sym(L.Side, L.Link.side(m, L.Who.one{}), sd, next.side(l, ps, L.Who.one{})) : So(Tt.so(I.is_user(L.Side.wait(_)) && Bool.not(L.Side.runs(_)), I.Wait.is_asking(W.wait(a))));
      main.lives(L.Link.main(l), I.s.dead(l, L.Who.one{}), I.is_user(L.Side.wait(sd)) && Bool.not(L.Side.runs(sd)), {I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(sd), W.wait(a), W.open(a), l) == True{} : Bool}, I.Wait.is_asking(W.wait(a)), main.word(l, R.Fix.d(f), R.Fix.g(f), Sp.spots(l, R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), f0)),
        (%em : Su.Fa(_ && I.s.dead(l, L.Who.one{})); hd), hw, h => asking(L.Side.wait(sd), L.Side.runs(sd), W.wait(a), W.open(a), l, h)))}

# The law
# -------

def took.at(+f: R.Fix, +a: Ro.Talk, +u: Ro.Talk, +l: L.Link, +m: L.Link, +names: L.Supply, +b: L.Dict(T.Bytes()), z: Sp.To(As.at(R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), l, R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f)), a, u, m, names, b)) ->
  Sigma<I.Items(), d => Sigma<I.Ranks(), h => Sigma<I.Ranks(), o => Sl.Took.at(f, a, l, Sl.after(f, u, m, d, h, o, Ne.Heap{names, b}))>>>:
  match z:
    case Tuple{+d, Tuple{+h, Tuple{+o, Tuple{Tuple{tk, Tuple{st, wd}}, w}}}}:
      Tuple{d, Tuple{h, Tuple{o, Tuple{tk, Tuple{st, Tuple{w, wd}}}}}}

def took(x: On.Said(), +f: R.Fix, +a: Ro.Talk, +u: Ro.Talk, +l: L.Link, z: Sw.SaysTo(As.at(R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), l, R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f)), a, u, l, x)) -> Sl.Took(f, a, u, l, x):
  match x:
    case Ne.Says{Ne.Heap{+names, +b}, +ss}:
      took.at(f, a, u, l, L.Link.says(ss, l), names, b, z)

# LAW: when the outside says a right row and its claims hold, the link after it is right for the talk after it, and the roles see nothing of it
def says(-u0: Unit) -> Sl.Law(u0):
  +f => +a => +ss => +ps => +u => +cs => +em => +st => hw => wd => _ => hd => tk => e => hc => room =>
    took(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Sl.heap(f), Nil{}}), f, a, u, L.Link.next(R.Fix.l0(f), ps),
      Sw.says(ss, R.Fix.r(f), R.Fix.main(f), R.Fix.g(f), R.Fix.ns(f), a, L.Link.next(R.Fix.l0(f), ps), Nil{}, R.Fix.t(f), L.Link.next(R.Fix.l0(f), ps), R.Fix.d(f), R.Fix.h(f), R.Fix.a(f), R.Fix.names(f), R.Fix.b(f), u, cs,
        {==}, held(f, a, ps, em, stood.of(f, st), hw, hd), room, e, hc, start(f, a, ps, st, wd, tk)))
