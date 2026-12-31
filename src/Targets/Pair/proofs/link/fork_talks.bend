# The bond after a new call
# =========================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt
import ./rows.bend as R
import ./still.bend as Sl
import ./message_make.bend as Me
import ./rest_word.bend as Lt
import ./stuck.bend as Sk
import ./roles.bend as Rk
import ./relabel.bend as Rb
import ./bond.bend as Bd
import ./fork_look.bend as Fo
import ./fork_born.bend as Fb
import ./fork_end.bend as Fe
import ./fork_choice.bend as Fc9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def runs(to: Maybe<&2, L.Who>) -> L.Runs:
  match to:
    case Some{w2}:
      L.Runs.new{w2}
    case None{}:
      L.Runs.none{}

def ans(to: Maybe<&2, L.Who>) -> L.Answer:
  match to:
    case Some{_}:
      L.Answer.none{}
    case None{}:
      L.Answer.local{}

def gone.is(to: Maybe<&2, L.Who>, -node: U32, -w: L.Who, -t: U32, -under: Maybe<&2, U32>, -root: Maybe<&2, U32>, -parts: L.Marks(), -away: L.Marks()) -> {Fe.gone(to, node, w, t, under, root, parts, away) == L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away} : L.Call}:
  match to:
    case Some{_}:
      {==}
    case None{}:
      {==}

def nobody(to: Maybe<&2, L.Who>, -v: L.Who) -> {I.is_with(runs(to), v) == False{} : Bool}:
  match to:
    case Some{_}:
      {==}
    case None{}:
      {==}

def grew(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away))) -> Fo.Grew(l, n, c, L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away}):
  %gone.is(to, node, w, t, under, root, parts, away) : Fo.Grew(l, n, c, _)
  Fc9.grew(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away), b)

def Face.seen(f: Fb.Face) -> Ts.Seen:
  match f:
    case Fb.Face{o, Tc.CalmSide{v, k, _, _, _, _, _, _}}:
      Ts.Seen{v, k, o}

def seen.is(s: L.Side) -> {Face.seen(Fb.face(s)) == Ts.seen(s) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def seen.with(s: L.Side, -o: L.Dict(U32)) -> {Face.seen(Fb.Face{o, Tc.calm.side(s)}) == Ts.Seen{L.Side.view(s), L.Side.keys(s), o} : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def side(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +v: L.Who) -> Fo.Side.at(l, n, w, t, c, v):
  %seen.is(L.Link.side(n, v)) : {_ == Ts.Seen{L.Side.view(L.Link.side(l, v)), L.Side.keys(L.Link.side(l, v)), Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c)} : Ts.Seen}
  %seen.with(L.Link.side(l, v), Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c)) : {Face.seen(Fb.face(L.Link.side(n, v))) == _ : Ts.Seen}
  Equal.cong(Fb.Face, Ts.Seen, z => Face.seen(z), Fb.face(L.Link.side(n, v)), Fb.Face{Fo.opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c), Tc.calm.side(L.Link.side(l, v))}, Fc9.faces(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away), b, v))

# Questions that do not see the list
# -----------------------------------

def opn.blind(-a: U32, -b: L.Who, -c: U32, -d: Maybe<&2, U32>, -e: Maybe<&2, U32>, f: Bool, -g: L.Runs, -h: L.Answer, -p: L.Marks(), -i: L.Marks()) -> {Tc.Call.opn(L.Call{a, b, c, d, e, f, g, h, p, i}) == Tc.Call.opn(L.Call{a, b, c, d, e, f, g, h, Tr.Tree.none{}, i}) : Maybe<&2, Tc.Opn>}:
  match f:
    case True{}:
      {==}
    case False{}:
      {==}

def new.blind(-a: U32, -b: L.Who, -c: U32, -d: Maybe<&2, U32>, -e: Maybe<&2, U32>, -f: Bool, g: L.Runs, -h: L.Answer, -p: L.Marks(), -i: L.Marks()) -> {Tc.Call.new(L.Call{a, b, c, d, e, f, g, h, p, i}) == Tc.Call.new(L.Call{a, b, c, d, e, f, g, h, Tr.Tree.none{}, i}) : Maybe<&2, Tc.Has>}:
  match g:
    case L.Runs.new{_}:
      {==}
    case L.Runs.at{_}:
      {==}
    case L.Runs.stop{_}:
      {==}
    case L.Runs.none{}:
      {==}

def val.blind(-a: U32, -b: L.Who, -c: U32, -d: Maybe<&2, U32>, -e: Maybe<&2, U32>, f: Bool, -g: L.Runs, h: L.Answer, -p: L.Marks(), -i: L.Marks()) -> {Tc.Call.val(L.Call{a, b, c, d, e, f, g, h, p, i}) == Tc.Call.val(L.Call{a, b, c, d, e, f, g, h, Tr.Tree.none{}, i}) : Maybe<&2, Tc.Val>}:
  match f h:
    case True{} L.Answer.value{_}:
      {==}
    case True{} L.Answer.none{}:
      {==}
    case True{} L.Answer.local{}:
      {==}
    case False{} L.Answer.value{_}:
      {==}
    case False{} L.Answer.none{}:
      {==}
    case False{} L.Answer.local{}:
      {==}

# The other talks
# ---------------

type Oth is Data:
  Oth{l: L.Link, n: L.Link, d: I.Items(), g: I.Ranks(), c: U32, node: U32, w: L.Who, t: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>, parts: L.Marks(), away: L.Marks(), to: Maybe<&2, L.Who>, v: L.Who}

def oth.know(q: Oth) -> Data:
  match q:
    case Oth{+l, +n, +d, +g, +c, +node, +w, +t, +under, +root, +parts, +away, +to, +v}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), K.P2(Fo.New(l, c), K.P2(Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), {L.Who.is_same(w, v) == False{} : Bool})))

def oth.goal(q: Oth, +k: U32) -> Data:
  match q:
    case Oth{l, n, d, _, _, _, _, _, _, _, _, _, _, v}:
      Ta.Same.at(d, l, n, v, k)

def oth.each(+q: Oth, +h: oth.know(q), +k: U32) -> oth.goal(q, k):
  match q h:
    case Oth{+l, +n, +d, +g, +c, +node, +w, +t, +under, +root, +parts, +away, +to, +v} Tuple{+old, Tuple{+hn, Tuple{+b, +e}}}:
      Fo.other.side(v, l, n, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, c, node, w, t, under, root, runs(to), ans(to), parts, away, grew(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b), hn, side(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, v), k, e, nobody(to, v))

def others.if(b0: Bool, +l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +v: L.Who, +e: {L.Who.is_same(w, v) == b0 : Bool}) -> W.Unless(b0, Ev.Every(k => Ta.Same.at(d, l, n, v, k))):
  match b0:
    case True{}:
      Unit{}
    case False{}:
      Ev.in(~Oth, ~oth.know, ~oth.goal, ~oth.each, Oth{l, n, d, g, c, node, w, t, under, root, parts, away, to, v}, Tuple{old, Tuple{hn, Tuple{b, e}}})

def others(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away))) -> Ta.Others(d, l, n, w):
  W.Three{others.if(L.Who.is_same(w, L.Who.one{}), l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, L.Who.one{}, {==}), others.if(L.Who.is_same(w, L.Who.two{}), l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, L.Who.two{}, {==}), others.if(L.Who.is_same(w, L.Who.out{}), l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, L.Who.out{}, {==})}

# What it waits for
# -----------------

def opn.has(+l: L.Link, +j: U32, h: So(I.c.open(l, j))) -> So(I.c.has(l, j)):
  Rb.has.of(I.call(l, j), z => L.Call.is_open(z), h)

def stay(cs: L.Us(), +l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), h: Sl.Opens(cs, l)) -> Wt.Stay(cs, l, n):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{+j, +r} Tuple{+a, z}:
      +e = {Fo.ask.old(Tc.Opn, l, n, c, L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away}, j, Tc.Call.opn, grew(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b), hn, opn.has(l, j, a), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => opn.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => opn.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => opn.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10)) : {Tc.opn(n, j) == Tc.opn(l, j) : Maybe<&2, Tc.Opn>}}
      Tuple{Tuple{a, (%Sl.seen.open(I.call(n, j)) : {_ == True{} : Bool}; %Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(n, j), Tc.opn(l, j), e) : {Maybe.is_some(&2, Tc.Opn, _) == True{} : Bool}; Equal.trans(Bool, Maybe.is_some(&2, Tc.Opn, Tc.opn(l, j)), I.c.open(l, j), True{}, Sl.seen.open(I.call(l, j)), a))}, Tuple{e, stay(r, l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, z)}}

def waits.if(b0: Bool, +l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +v: L.Who, +y: Ro.Wait, +os: Ro.Table(Ro.Open), +e: {I.s.runs(l, v) == b0 : Bool}, h: So(I.is.waiting(b0, L.Side.wait(L.Link.side(l, v)), y, os, l))) -> So(I.is.waiting(b0, L.Side.wait(L.Link.side(l, v)), y, os, n)):
  match b0:
    case True{}:
      Rk.still.runs(y, L.Side.wait(L.Link.side(l, v)), os, l, n, h)
    case False{}:
      Wt.waiting.stay(False{}, L.Side.wait(L.Link.side(l, v)), y, os, l, n, stay(I.Wait.names(L.Side.wait(L.Link.side(l, v))), l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, Sl.named.open(I.Wait.names(L.Side.wait(L.Link.side(l, v))), I.Wait.names(L.Side.wait(L.Link.side(l, v))), l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, v, {==}, Ev.in(~Sl.All, ~Sl.all.know, ~Sl.all.goal, ~Sl.all.each, Sl.All{I.Wait.names(L.Side.wait(L.Link.side(l, v)))}, Unit{}), (%Equal.sym(Bool, I.s.runs(l, v), False{}, e) : So(Bool.not(_)); {==}), {==}, old)), h)

def role.at(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +v: L.Who, +u: Ro.Talk, +r: Rk.is.role(v), +e: {L.Who.is_same(w, v) == False{} : Bool}, h: K.P2(Ta.Talks(l, d, v, u), So(I.is.waiting(I.s.runs(l, v), L.Side.wait(L.Link.side(l, v)), W.wait(u), W.open(u), l)))) ->
  K.P2(Ta.Talks(n, d, v, u), So(I.is.waiting(I.s.runs(n, v), L.Side.wait(L.Link.side(n, v)), W.wait(u), W.open(u), n))):
  match h:
    case Tuple{a, z}:
      Tuple{Rk.talks(l, n, d, v, u, r, Rk.others.at(d, l, n, w, v, e, others(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b)), a),
        (%Equal.sym(Bool, I.s.runs(n, v), I.s.runs(l, v), Fc9.runs.eq(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away), b, v)) : So(I.is.waiting(_, L.Side.wait(L.Link.side(n, v)), W.wait(u), W.open(u), n)); %Equal.sym(L.Wait, L.Side.wait(L.Link.side(n, v)), L.Side.wait(L.Link.side(l, v)), Fc9.wait.eq(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away), b, v)) : So(I.is.waiting(I.s.runs(l, v), _, W.wait(u), W.open(u), n));
          waits.if(I.s.runs(l, v), l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, v, W.wait(u), W.open(u), {==}, z))}

def role(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +v: L.Who, +u: Ro.Talk, +r: Rk.is.role(v), +e: {L.Who.is_same(w, v) == False{} : Bool}, h: Sk.Rl(l, d, v, u)) -> Sk.Rl(n, d, v, u):
  %Equal.sym(Bool, I.s.dead(n, v), I.s.dead(l, v), Fc9.dead.eq(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away), b, v)) : W.Unless(_, K.P2(Ta.Talks(n, d, v, u), So(I.is.waiting(I.s.runs(n, v), L.Side.wait(L.Link.side(n, v)), W.wait(u), W.open(u), n))))
  Lt.unless.map(I.s.dead(l, v), K.P2(Ta.Talks(l, d, v, u), So(I.is.waiting(I.s.runs(l, v), L.Side.wait(L.Link.side(l, v)), W.wait(u), W.open(u), l))), K.P2(Ta.Talks(n, d, v, u), So(I.is.waiting(I.s.runs(n, v), L.Side.wait(L.Link.side(n, v)), W.wait(u), W.open(u), n))), z => role.at(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, v, u, r, e, z), h)

def awake(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +v: L.Who, h: R.Awake(l, v)) -> R.Awake(n, v):
  Bd.awake.eq(l, n, v, Fc9.runs.eq(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away), b, v), Fc9.dead.eq(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away), b, v), h)

def out(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +u: Ro.Talk, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, h: K.P2(Me.Talks(l, d, u), R.Awake(l, L.Who.out{}))) -> K.P2(Me.Talks(n, d, u), R.Awake(n, L.Who.out{})):
  match h:
    case Tuple{+a, z}:
      Tuple{Rk.out(l, n, d, w, u, e, others(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b), a), awake(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, L.Who.out{}, z)}

def seat(v: L.Who, +l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +u: Ro.Talk, +e: {L.Who.is_same(w, v) == False{} : Bool}, h: Bd.Seat(l, d, v, u)) -> Bd.Seat(n, d, v, u):
  match v:
    case L.Who.one{}:
      role(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, L.Who.one{}, u, Unit{}, e, h)
    case L.Who.two{}:
      role(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, L.Who.two{}, u, Unit{}, e, h)
    case L.Who.out{}:
      out(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, u, e, h)

def seat.if(b0: Bool, +l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +v: L.Who, +u: Ro.Talk, +e: {L.Who.is_same(w, v) == b0 : Bool}, h: W.Unless(b0, Bd.Seat(l, d, v, u))) -> W.Unless(b0, Bd.Seat(n, d, v, u)):
  match b0:
    case True{}:
      Unit{}
    case False{}:
      seat(v, l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, u, e, h)

# LAW: the other sides
def seats(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +p: Bd.P, h: Bd.Seats(l, d, w, p)) -> Bd.Seats(n, d, w, p):
  match h:
    case W.Three{x, y, z}:
      W.Three{seat.if(L.Who.is_same(w, L.Who.one{}), l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, L.Who.one{}, Bd.talk(p, L.Who.one{}), {==}, x), seat.if(L.Who.is_same(w, L.Who.two{}), l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, L.Who.two{}, Bd.talk(p, L.Who.two{}), {==}, y), seat.if(L.Who.is_same(w, L.Who.out{}), l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, L.Who.out{}, Bd.talk(p, L.Who.out{}), {==}, z)}

# The talk of w
# -------------

def add(w: L.Who, u: Ro.Talk, +t: U32, under: Maybe<&2, U32>, o: Pa.Offer) -> Ro.Talk:
  match w u:
    case L.Who.one{} Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, t, Ro.Open{under, o}), work, rest, asked}
    case L.Who.two{} Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, t, Ro.Open{under, o}), work, rest, asked}
    case L.Who.out{} Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, wait, open, Ro.Table.put(~Pa.Offer, work, t, o), rest, asked}

def add.tab(w: L.Who, u: Ro.Talk, +t: U32, +under: Maybe<&2, U32>, +o: Pa.Offer, +k: U32) -> {Ta.talk4(add(w, u, t, under, o), k) == Fo.offered(w, Ta.talk4(u, k), U32.is_eq(t, k), under, o) : Ta.Four}:
  match w u:
    case L.Who.one{} Ro.Talk{+a1, +a2, +a3, +a4, +os, +ws, +a7, +a8}:
      Equal.cong(Maybe<&2, Ro.Open>, Ta.Four, z => Ta.Four{Ro.Table.get(~Bo.Item, a1, k), Ro.Table.get(~Bo.Item, a2, k), z, Ro.Table.get(~Pa.Offer, ws, k)}, Ro.Table.get(~Ro.Open, Ro.Table.put(~Ro.Open, os, t, Ro.Open{under, o}), k), Tb.pick(Ro.Open, U32.is_eq(t, k), Some{Ro.Open{under, o}}, Ro.Table.get(~Ro.Open, os, k)), Tb.table.put(~Ro.Open, os, t, Ro.Open{under, o}, k))
    case L.Who.two{} Ro.Talk{+a1, +a2, +a3, +a4, +os, +ws, +a7, +a8}:
      Equal.cong(Maybe<&2, Ro.Open>, Ta.Four, z => Ta.Four{Ro.Table.get(~Bo.Item, a1, k), Ro.Table.get(~Bo.Item, a2, k), z, Ro.Table.get(~Pa.Offer, ws, k)}, Ro.Table.get(~Ro.Open, Ro.Table.put(~Ro.Open, os, t, Ro.Open{under, o}), k), Tb.pick(Ro.Open, U32.is_eq(t, k), Some{Ro.Open{under, o}}, Ro.Table.get(~Ro.Open, os, k)), Tb.table.put(~Ro.Open, os, t, Ro.Open{under, o}, k))
    case L.Who.out{} Ro.Talk{+a1, +a2, +a3, +a4, +os, +ws, +a7, +a8}:
      Equal.cong(Maybe<&2, Pa.Offer>, Ta.Four, z => Ta.Four{Ro.Table.get(~Bo.Item, a1, k), Ro.Table.get(~Bo.Item, a2, k), Ro.Table.get(~Ro.Open, os, k), z}, Ro.Table.get(~Pa.Offer, Ro.Table.put(~Pa.Offer, ws, t, o), k), Tb.pick(Pa.Offer, U32.is_eq(t, k), Some{o}, Ro.Table.get(~Pa.Offer, ws, k)), Tb.table.put(~Pa.Offer, ws, t, o, k))

def add.once(w: L.Who, u: Ro.Talk, +t: U32, -under: Maybe<&2, U32>, -o: Pa.Offer, h: W.Once(u)) -> W.Once(add(w, u, t, under, o)):
  match w u h:
    case L.Who.one{} Ro.Talk{_, _, _, _, +os, _, _, _} Tuple{a, Tuple{b, Tuple{c, e}}}:
      Tuple{a, Tuple{b, Tuple{Op.once.put(~Ro.Open, os, t, Ro.Open{under, o}, c), e}}}
    case L.Who.two{} Ro.Talk{_, _, _, _, +os, _, _, _} Tuple{a, Tuple{b, Tuple{c, e}}}:
      Tuple{a, Tuple{b, Tuple{Op.once.put(~Ro.Open, os, t, Ro.Open{under, o}, c), e}}}
    case L.Who.out{} Ro.Talk{_, _, _, _, _, +ws, _, _} Tuple{a, Tuple{b, Tuple{c, e}}}:
      Tuple{a, Tuple{b, Tuple{c, Op.once.put(~Pa.Offer, ws, t, o, e)}}}

def own.side(w0: L.Who, +l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +o: Pa.Offer, +ho: {I.offer(d, L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away}) == Some{o} : Maybe<&2, Pa.Offer>}, +k: U32, +ew: {w == w0 : L.Who}) -> {Ta.side4(d, n, w0, k) == Fo.offered(w0, Ta.side4(d, l, w0, k), U32.is_eq(t, k), under, o) : Ta.Four}:
  match w0:
    case L.Who.one{}:
      %ew : {Ta.role4(d, n, _, k) == Ta.Four{I.role.got(d, l, _, k), I.role.sent(d, l, _, k), Tb.pick(Ro.Open, U32.is_eq(t, k), Some{Ro.Open{under, o}}, I.role.open(d, l, _, k)), I.role.work(d, l, _, k)} : Ta.Four}
      Fo.role.own(l, n, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, c, node, w, t, under, root, runs(to), ans(to), parts, away, grew(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b), hn, side(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, w), k, o, ho, nobody(to, w))
    case L.Who.two{}:
      %ew : {Ta.role4(d, n, _, k) == Ta.Four{I.role.got(d, l, _, k), I.role.sent(d, l, _, k), Tb.pick(Ro.Open, U32.is_eq(t, k), Some{Ro.Open{under, o}}, I.role.open(d, l, _, k)), I.role.work(d, l, _, k)} : Ta.Four}
      Fo.role.own(l, n, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, c, node, w, t, under, root, runs(to), ans(to), parts, away, grew(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b), hn, side(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, w), k, o, ho, nobody(to, w))
    case L.Who.out{}:
      Fo.out.own(l, n, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, c, node, w, t, under, root, runs(to), ans(to), parts, away, grew(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b), hn, side(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, w), k, o, ho, nobody(to, L.Who.out{}), ew)

type Ow3 is Data:
  Ow3{q: Oth, u: Ro.Talk, o: Pa.Offer}

def ow.know(q: Ow3) -> Data:
  match q:
    case Ow3{Oth{+l, +n, +d, +g, +c, +node, +w, +t, +under, +root, +parts, +away, +to, _}, +u, +o}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), K.P2(Fo.New(l, c), K.P2(Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), K.P2({I.offer(d, L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away}) == Some{o} : Maybe<&2, Pa.Offer>}, Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(d, l, w, k) : Ta.Four})))))

def ow.goal(q: Ow3, +k: U32) -> Data:
  match q:
    case Ow3{Oth{_, n, d, _, _, _, +w, +t, under, _, _, _, _, _}, u, o}:
      {Ta.talk4(add(w, u, t, under, o), k) == Ta.side4(d, n, w, k) : Ta.Four}

def ow.each(+q: Ow3, +h: ow.know(q), +k: U32) -> ow.goal(q, k):
  match q h:
    case Ow3{Oth{+l, +n, +d, +g, +c, +node, +w, +t, +under, +root, +parts, +away, +to, _}, +u, +o} Tuple{+old, Tuple{+hn, Tuple{+b, Tuple{+ho, +a}}}}:
      Equal.trans(Ta.Four, Ta.talk4(add(w, u, t, under, o), k), Fo.offered(w, Ta.talk4(u, k), U32.is_eq(t, k), under, o), Ta.side4(d, n, w, k), add.tab(w, u, t, under, o, k),
        Equal.trans(Ta.Four, Fo.offered(w, Ta.talk4(u, k), U32.is_eq(t, k), under, o), Fo.offered(w, Ta.side4(d, l, w, k), U32.is_eq(t, k), under, o), Ta.side4(d, n, w, k),
          Equal.cong(Ta.Four, Ta.Four, z => Fo.offered(w, z, U32.is_eq(t, k), under, o), Ta.talk4(u, k), Ta.side4(d, l, w, k), Ev.out(i => {Ta.talk4(u, i) == Ta.side4(d, l, w, i) : Ta.Four}, a, k)),
          Equal.sym(Ta.Four, Ta.side4(d, n, w, k), Fo.offered(w, Ta.side4(d, l, w, k), U32.is_eq(t, k), under, o), own.side(w, l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b, o, ho, k, {==}))))

# LAW: the talk of w has the offer
def tabs(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +u: Ro.Talk, +o: Pa.Offer, +ho: {I.offer(d, L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away}) == Some{o} : Maybe<&2, Pa.Offer>}, h: Bd.Tabs(l, d, w, u)) -> Bd.Tabs(n, d, w, add(w, u, t, under, o)):
  match h:
    case Tuple{+a, z}:
      Tuple{Ev.in(~Ow3, ~ow.know, ~ow.goal, ~ow.each, Ow3{Oth{l, n, d, g, c, node, w, t, under, root, parts, away, to, L.Who.one{}}, u, o}, Tuple{old, Tuple{hn, Tuple{b, Tuple{ho, a}}}}), add.once(w, u, t, under, o, z)}

# The proof that comes with it
# ----------------------------

type Tk3 is Data:
  Tk3{l: L.Link, n: L.Link, c: U32, y: L.Call}

def tk.know(q: Tk3) -> Data:
  match q:
    case Tk3{+l, n, +c, +y}:
      K.P2(Fo.Grew(l, n, c, y), Fo.New(l, c))

def tk.goal(q: Tk3, +k: U32) -> Data:
  match q:
    case Tk3{l, n, +c, _}:
      Tk.Ok.at(I.has([c], k), I.has(Nil{}, k), l, n, k)

def tk.if(b0: Bool, +l: L.Link, +n: L.Link, +c: U32, +y: L.Call, +k: U32, +h: Fo.Grew(l, n, c, y), +e: {U32.is_eq(c, k) == b0 : Bool}) -> Tk.Ok.at(b0 || False{}, False{}, l, n, k):
  match b0:
    case True{}:
      Unit{}
    case False{}:
      Tuple{Tc.few.eq(Tc.Has, Tc.new(n, k), Tc.new(l, k), (%e : {Tc.new(n, k) == Tb.pick(Tc.Has, _, Tc.Call.new(y), Tc.new(l, k)) : Maybe<&2, Tc.Has>}; Fo.ask(Tc.Has, l, n, c, y, k, Tc.Call.new, h, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => new.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => new.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => new.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10)))),
        Tc.few.eq(Tc.Val, Tc.val(n, k), Tc.val(l, k), (%e : {Tc.val(n, k) == Tb.pick(Tc.Val, _, Tc.Call.val(y), Tc.val(l, k)) : Maybe<&2, Tc.Val>}; Fo.ask(Tc.Val, l, n, c, y, k, Tc.Call.val, h, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => val.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => val.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => val.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10))))}

def tk.each(+q: Tk3, +h: tk.know(q), +k: U32) -> tk.goal(q, k):
  match q h:
    case Tk3{+l, +n, +c, +y} Tuple{+a, _}:
      tk.if(U32.is_eq(c, k), l, n, c, y, k, a, {==})

def new.at(to: Maybe<&2, L.Who>, +r: Ro.Run, +d: I.Items(), -m: Maybe<&2, Tc.Has>, -v: Maybe<&2, Tc.Val>, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +ho: {Ro.Item.offer(I.item(d, node)) == Some{o} : Maybe<&2, Pa.Offer>}, em: {m == Tc.Call.new(L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away}) : Maybe<&2, Tc.Has>}, ev: {v == Tc.Call.val(L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away}) : Maybe<&2, Tc.Val>}, t0: Ro.Claim.holds(r, Ro.Claim.real{o})) -> (Tk.New(r, d, m) & Tk.Val(r, d, v)):
  match to:
    case Some{+w2}:
      %Equal.sym(Maybe<&2, Tc.Has>, m, Some{Tc.Has{node, w2, root}}, em) : Tk.New(r, d, _) & Tk.Val(r, d, v)
      %Equal.sym(Maybe<&2, Tc.Val>, v, None{}, ev) : Tk.New(r, d, Some{Tc.Has{node, w2, root}}) & Tk.Val(r, d, _)
      Tuple{(%Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(I.item(d, node)), Some{o}, ho) : Tk.Real(r, _); t0), Unit{}}
    case None{}:
      %Equal.sym(Maybe<&2, Tc.Has>, m, None{}, em) : Tk.New(r, d, _) & Tk.Val(r, d, v)
      %Equal.sym(Maybe<&2, Tc.Val>, v, None{}, ev) : Unit & Tk.Val(r, d, _)
      Tuple{Unit{}, Unit{}}

# LAW: the call comes with its proof
def tokens(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +parts: L.Marks(), +away: L.Marks(), +to: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +hn: Fo.New(l, c), +b: Fb.Born(l, n, w, t, c, Fe.gone(to, node, w, t, under, root, parts, away)), +r: Ro.Run, +o: Pa.Offer, +ho: {Ro.Item.offer(I.item(d, node)) == Some{o} : Maybe<&2, Pa.Offer>}, t0: Ro.Claim.holds(r, Ro.Claim.real{o}), h: Tk.Tokens(r, l, d)) -> Tk.Tokens(r, n, d):
  Tk.add(r, l, n, d, c, Ev.in(~Tk3, ~tk.know, ~tk.goal, ~tk.each, Tk3{l, n, c, L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away}}, Tuple{grew(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b), hn}), new.at(to, r, d, Tc.new(n, c), Tc.val(n, c), node, w, t, under, root, parts, away, o, ho, Fo.here(Tc.Has, l, n, c, L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away}, Tc.Call.new, grew(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => new.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => new.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => new.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10)), Fo.here(Tc.Val, l, n, c, L.Call{node, w, t, under, root, True{}, runs(to), ans(to), parts, away}, Tc.Call.val, grew(l, n, d, g, c, node, w, t, under, root, parts, away, to, old, hn, b), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => val.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => val.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => val.blind(z1, z2, z3, z4, z5, z6, z7, z8, z9, z10)), t0), h)
