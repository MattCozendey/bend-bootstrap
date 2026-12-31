# The outside does not need a call any longer
# ===========================================
#
# LAW cancel: the talk loses the call and its offers for it, and Link.drop closes it.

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
import ./out_shut.bend as Os0

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def like(t: Ro.Talk, -c: U32) -> As.Like(t, Sa.stopped(t, c)):
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, {==}}}

type St0 is Data:
  St0{l: L.Link, m: L.Link, d: I.Items(), u: Ro.Talk, t: U32}

def stop.know(q: St0) -> Data:
  match q:
    case St0{l, m, d, u, +t}:
      K.P2(Sl.Talks(l, d, u), Ev.Every(k => {Ta.out4(d, m, k) == Rt.stopped4(Ta.out4(d, l, k), t, U32.is_eq(t, k)) : Ta.Four}))

def stop.goal(q: St0, +k: U32) -> Data:
  match q:
    case St0{_, m, d, u, +t}:
      {Ta.talk4(Sa.stopped(u, t), k) == Ta.out4(d, m, k) : Ta.Four}

def stop.each(+q: St0, +h: stop.know(q), +k: U32) -> stop.goal(q, k):
  match q h:
    case St0{+l, +m, +d, +u, +t} Tuple{Tuple{+a, +o}, +e}:
      %Equal.sym(Ta.Four, Ta.out4(d, m, k), Rt.stopped4(Ta.out4(d, l, k), t, U32.is_eq(t, k)), Ev.out(j => {Ta.out4(d, m, j) == Rt.stopped4(Ta.out4(d, l, j), t, U32.is_eq(t, j)) : Ta.Four}, e, k)) : {Ta.talk4(Sa.stopped(u, t), k) == _ : Ta.Four}
      %Ev.out(j => {Ta.talk4(u, j) == Ta.out4(d, l, j) : Ta.Four}, a, k) : {Ta.talk4(Sa.stopped(u, t), k) == Rt.stopped4(_, t, U32.is_eq(t, k)) : Ta.Four}
      Rt.stopped.tab(u, t, k, o)

def talks(+l: L.Link, +m: L.Link, +d: I.Items(), +u: Ro.Talk, +t: U32, +e: Ev.Every(k => {Ta.out4(d, m, k) == Rt.stopped4(Ta.out4(d, l, k), t, U32.is_eq(t, k)) : Ta.Four}), +h: Sl.Talks(l, d, u)) -> Sl.Talks(m, d, Sa.stopped(u, t)):
  Tuple{Ev.in(~St0, ~stop.know, ~stop.goal, ~stop.each, St0{l, m, d, u, t}, Tuple{h, e}), Rt.stopped.once(u, t, Sb.talks.once(l, d, u, h))}

def End(+l: L.Link, +c: U32, +x: L.Call) -> L.Link:
  Cs.closing(l, c, x)

# three names of the link after the call: each is changed for the next where the call is made of variables
def part.is(+l: L.Link, +c: U32, +node: U32, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks()) -> {Cs.close.part.link(L.Link.free_all(Tr.Tree.keys(~Unit, away), l), c, node, L.Who.out{}, t, under, root, runs, ans, parts) == End(l, c, L.Call{node, L.Who.out{}, t, under, root, True{}, runs, ans, parts, away}) : L.Link}:
  {==}

def end.is(+l: L.Link, +c: U32, +node: U32, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks()) -> {End(l, c, L.Call{node, L.Who.out{}, t, under, root, True{}, runs, ans, parts, away}) == L.Link.close.if(L.Call.is_open(St.read(Some{L.Call{node, L.Who.out{}, t, under, root, True{}, runs, ans, parts, away}})), l, c, St.read(Some{L.Call{node, L.Who.out{}, t, under, root, True{}, runs, ans, parts, away}})) : L.Link}:
  {==}

def with.is(+d: I.Items(), +g: I.Ranks(), +h: I.Ranks()) -> {Fr.with(Sv0.q0(d, g, h), Nil{}, Nil{}, Nil{}, Nil{}) == Sv0.q0(d, g, h) : St.Mid}:
  {==}

def shut(+r: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +t: U32, +c: U32, +node: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(),
  +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, t, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +hc: {Se.tick(l, L.Who.out{}, t) == Some{c} : Maybe<&2, U32>}, tk: Tk.Tokens(r, l, d), st: Sl.Stands(As.at(r, main, u, l, d, g, h, o, ns, names, b)), wd: Sl.Words(As.at(r, main, u, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, u, l, d, g, h, o, ns, names, b), a, Sa.stopped(u, t), End(l, c, L.Call{node, L.Who.out{}, t, under, root, True{}, runs, ans, parts, away}), names, b):
  match st:
    case Tuple{+f, Tuple{+hb, Tuple{+hp, Tuple{+ht, +ha}}}}:
      +x = {L.Call{node, L.Who.out{}, t, under, root, True{}, runs, ans, parts, away} : L.Call}
      +m = {End(l, c, L.Call{node, L.Who.out{}, t, under, root, True{}, runs, ans, parts, away}) : L.Link}
      +q = {Sv0.q0(d, g, h) : St.Mid}
      +done = {Fr.undone(Tr.Tree.keys(~Unit, away)) : L.Us()}
      +y = {(%part.is(l, c, node, t, under, root, runs, ans, parts, away) : Fr.Then(l, _, q, Nil{}, 0n, 0n, [c], done);
        %with.is(d, g, h) : Fr.Then(l, Cs.close.part.link(L.Link.free_all(Tr.Tree.keys(~Unit, away), l), c, node, L.Who.out{}, t, under, root, runs, ans, parts), _, Nil{}, 0n, 0n, [c], done);
        Cs.close.out(l, q, c, Nil{}, node, t, under, root, runs, ans, parts, away, 0n, hx, f)) : Fr.Then(l, m, q, Nil{}, 0n, 0n, [c], done)}
      +fm = {Fr.then.fine(l, m, q, Nil{}, 0n, 0n, [c], done, y) : Sp.Stood(m, d, g, h)}
      +tt = {Fr.then.turn(l, m, q, Nil{}, 0n, 0n, [c], done, y) : Tc.Turn(l, m, [c], done)}
      +kn = {Tuple{hx, Tuple{Cs.fit.away(parts, away, Rs.fits.of(l, Re.Held{h, Nil{}}, 0n, 0n, c, x, hx, Sb.rest.of(l, q, f))), Tuple{Sp.spots(l, d, g, h, f), Tuple{Sp.spots(m, d, g, h, fm), Tuple{hc, Tuple{tt, Unit{}}}}}}} : Os0.know(Os0.Sh{l, m, d, g, Sp.none(), Sp.none(), L.Who.out{}, c, node, t, under, root, runs, ans, parts, away})}
      +t2 = {Tc.turn.weak(True{}, l, m, [c], done, tt) : Tv.Turned(l, m, [c], done)}
      +ec = {Co.calm.of(l, m, [c], done, t2) : {Tc.calm(m) == Tc.calm(l) : Tc.Calm}}
      Tuple{d, Tuple{h, Tuple{o, Tuple{Tuple{Tk.turn(r, l, m, d, [c], done, tt, tk),
            Tuple{Tuple{fm, Tuple{Rk.blocks(l, m, Bl.Mean{d, b, o, ns}, Co.bones(l, m, ec), hb), Tuple{hp, Tuple{talks(l, m, d, u, t, Os0.outside(l, m, d, g, Sp.none(), Sp.none(), c, node, t, under, root, runs, ans, parts, away, kn), ht), Co.awake(l, m, L.Who.out{}, Tv.side.turn(l, m, [c], done, L.Who.out{}, t2), ha)}}}},
              As.words(r, main, u, l, d, g, h, o, ns, names, b, a, Sa.stopped(u, t), m, d, h, o, names, b, As.calm(l, m, ec), like(u, t), As.word.self(L.Side.user(L.Link.side(l, L.Who.one{})), b), wd)}},
          So0.beside.of(d, l, m, Os0.others(l, m, d, g, Sp.none(), Sp.none(), c, node, t, under, root, runs, ans, parts, away, kn), As.calm(l, m, ec), As.older.few(l, m, Co.older(l, m, [c], done, t2)))}}}}

# which call it is
def Goal(+r: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +t: U32, +c: U32, +m: Maybe<&2, L.Call>) -> Type:
  Sp.To(As.at(r, main, u, l, d, g, h, o, ns, names, b), a, Sa.stopped(u, t), L.Link.close.if(L.Call.is_open(St.read(m)), l, c, St.read(m)), names, b)

def cancel.at(m: Maybe<&2, L.Call>, +r: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +t: U32, +c: U32, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, +hc: {Se.tick(l, L.Who.out{}, t) == Some{c} : Maybe<&2, U32>},
  +hn: So(Se.is_of(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), L.Who.out{}, t)), tk: Tk.Tokens(r, l, d), st: Sl.Stands(As.at(r, main, u, l, d, g, h, o, ns, names, b)), wd: Sl.Words(As.at(r, main, u, l, d, g, h, o, ns, names, b), a)) -> Goal(r, main, u, l, d, g, h, o, ns, names, b, a, t, c, m):
  match m:
    case Some{L.Call{+node, L.Who.out{}, +j, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      +ej = {Q.eq.of(j, t, hn) : {j == t : U32}}
      %Equal.sym(U32, j, t, ej) : Goal(r, main, u, l, d, g, h, o, ns, names, b, a, t, c, Some{L.Call{node, L.Who.out{}, _, under, root, True{}, runs, ans, parts, away}})
      %end.is(l, c, node, t, under, root, runs, ans, parts, away) : Sp.To(As.at(r, main, u, l, d, g, h, o, ns, names, b), a, Sa.stopped(u, t), _, names, b)
      shut(r, main, u, l, d, g, h, o, ns, names, b, a, t, c, node, under, root, runs, ans, parts, away, (%ej : {I.call(l, c) == Some{L.Call{node, L.Who.out{}, _, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}; hx), hc, tk, st, wd)
    case Some{L.Call{+node, L.Who.one{}, +j, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      K.ff(Goal(r, main, u, l, d, g, h, o, ns, names, b, a, t, c, Some{L.Call{node, L.Who.one{}, j, under, root, True{}, runs, ans, parts, away}}), hn)
    case Some{L.Call{+node, L.Who.two{}, +j, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      K.ff(Goal(r, main, u, l, d, g, h, o, ns, names, b, a, t, c, Some{L.Call{node, L.Who.two{}, j, under, root, True{}, runs, ans, parts, away}}), hn)
    case Some{L.Call{+node, +w, +j, +under, +root, False{}, +runs, +ans, +parts, +away}}:
      K.ff(Goal(r, main, u, l, d, g, h, o, ns, names, b, a, t, c, Some{L.Call{node, w, j, under, root, False{}, runs, ans, parts, away}}), hn)
    case None{}:
      K.ff(Goal(r, main, u, l, d, g, h, o, ns, names, b, a, t, c, None{}), hn)

def spots.of(+r: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), st: Sl.Stands(As.at(r, main, u, l, d, g, h, o, ns, names, b))) -> K.P2(Wi.Spots(l, d, g, Sp.none()), Sl.Talks(l, d, u)):
  match st:
    case Tuple{+f, Tuple{_, Tuple{_, Tuple{ht, _}}}}:
      Tuple{Sp.spots(l, d, g, h, f), ht}

def drop.if(m: Maybe<&2, U32>, +r: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +t: U32, +em: {Se.tick(l, L.Who.out{}, t) == m : Maybe<&2, U32>}, +s: Wi.Spots(l, d, g, Sp.none()),
  hw: So(Maybe.is_some(&2, Pa.Offer, I.by(U32, Pa.Offer, m, c => I.by(L.Call, Pa.Offer, I.call(l, c), x => I.offer(d, x))))), tk: Tk.Tokens(r, l, d), st: Sl.Stands(As.at(r, main, u, l, d, g, h, o, ns, names, b)), wd: Sl.Words(As.at(r, main, u, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, u, l, d, g, h, o, ns, names, b), a, Sa.stopped(u, t), L.Link.drop(l, m), names, b):
  match m:
    case Some{+c}:
      cancel.at(I.call(l, c), r, main, u, l, d, g, h, o, ns, names, b, a, t, c, {==}, em, Se.names(l, d, g, Sp.none(), s, L.Who.out{}, t, c, em), tk, st, wd)
    case None{}:
      K.ff(Sp.To(As.at(r, main, u, l, d, g, h, o, ns, names, b), a, Sa.stopped(u, t), l, names, b), hw)

# LAW: the outside does not need the call t
def cancel(+r: Ro.Run, +main: Bool, +u: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +t: U32, e: So(Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, W.work(u), t))), y: Sp.Here(As.at(r, main, u, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, u, l, d, g, h, o, ns, names, b), a, Sa.stopped(u, t), L.Link.drop(l, L.Link.by_ticket(l, L.Who.out{}, t)), names, b):
  match y:
    case Tuple{tk, Tuple{+st, wd}}:
      +z = {spots.of(r, main, u, l, d, g, h, o, ns, names, b, st) : K.P2(Wi.Spots(l, d, g, Sp.none()), Sl.Talks(l, d, u))}
      drop.if(Se.tick(l, L.Who.out{}, t), r, main, u, l, d, g, h, o, ns, names, b, a, t, {==}, K.p2.fst(Wi.Spots(l, d, g, Sp.none()), Sl.Talks(l, d, u), z), (%Sc.work.is(l, d, u, t, K.p2.snd(Wi.Spots(l, d, g, Sp.none()), Sl.Talks(l, d, u), z)) : So(Maybe.is_some(&2, Pa.Offer, _)); e), tk, st, wd)
