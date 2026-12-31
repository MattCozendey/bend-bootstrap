# The message of a role: the state of the pair, and what role one sees
# ====================================================================
#
# Told of pair_parts.bend with Sight of pair_sight.bend beside it. Good and a right message can be used once, so both come together (told_both.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./supply.bend as Su
import ./tokens.bend as Tk
import ./sizes_out.bend as Zo
import ./dues.bend as Du
import ./notes.bend as Nn
import ./rows.bend as R
import ./roles.bend as Rk
import ./says_law.bend as Sl
import ./told_law.bend as Tl
import ./pair_fit.bend as Pf
import ./pair_free.bend as Pr
import ./pair_heap.bend as Ph
import ./pair_grow.bend as Pg
import ./told_names.bend as Na
import ./told_stand.bend as Sd
import ./told_mid.bend as Mi
import ./told_small.bend as Sm
import ./told_calm.bend as Ca
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp
import ./marks.bend as Ma
import ./looks.bend as Lk
import ./told_both.bend as Tb9
import ./told_pair.bend as Tp
import ./pair_sight.bend as Sg

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Marked(+v: L.Who, +x: Tl.Now) -> Data:
  Tb9.Marked(v, x)

def mid.one(+f: R.Fix, +mk: Ma.Marks(L.Who.one{}, R.Fix.l0(f)), +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -N: (Ro.Talk -> Type), +hr: {I.s.runs(R.Fix.l0(f), L.Who.one{}) == True{} : Bool}, +fr: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), a, N),
  g: Sl.Stands(f) & Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Mi.Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))) -> Mi.Got(f, a, b, L.Who.one{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f)), N) & Marked(L.Who.one{}, Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f))):
  match g:
    case Tuple{st, g1}:
      Tb9.one(f, L.Who.one{}, mk, a, b, m, N, g1, Sd.of.runs(f, L.Who.one{}, hr, st), fr, h)

def mid.two(+f: R.Fix, +mk: Ma.Marks(L.Who.one{}, R.Fix.l0(f)), +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -N: (Ro.Talk -> Type), +hr: {I.s.runs(R.Fix.l0(f), L.Who.two{}) == True{} : Bool}, +fr: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))), h: Tl.Right(m, R.Fix.r(f), False{}, R.Fix.ns(f), b, N),
  g: Sl.Stands(f) & Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Mi.Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))) -> Mi.Got(f, a, b, L.Who.two{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)), N) & Marked(L.Who.one{}, Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))):
  match g:
    case Tuple{st, g1}:
      Tb9.two(f, L.Who.one{}, mk, a, b, m, N, g1, Sd.of.runs(f, L.Who.two{}, hr, st), fr, h)

def goods(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +ds: Ps.Dues, +t: Ro.Talk, +l: L.Link, +ow: L.Who, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +ps: List<&2, Tl.Piece>, +last: Ro.Last, +x: Tl.Now, -N: (Ro.Talk -> Type),
  k: Sm.Stays(w, last, l, Sm.Now.link(x)) -> Tp.SizedIn(ds, x), h: Mi.Got(R.Fix{r, main, t, l, ow, d, g, z, o, ns, names, bs}, a, b, w, ps, last, x, N) & Marked(L.Who.one{}, x)) -> Tp.Out(Pp.Env{r, main, ns, ds}, t, a, b, w, Tl.lends(ps, Ro.Talk.lent(Pp.pick(w, a, b))), Tp.out(x), N) & Marked(L.Who.one{}, x):
  match h:
    case Tuple{a1, b1}:
      Tuple{Tp.good(r, main, ns, ds, t, l, ow, d, g, z, o, names, bs, a, b, w, ps, last, x, N, k, a1), b1}

def two.at(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +k: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), +ds: Ps.Dues, +mk: Ma.Marks(L.Who.one{}, l), +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -N: (Ro.Talk -> Type), +hr: {I.s.runs(l, L.Who.two{}) == True{} : Bool}, +fr: Tl.Room(Tl.now(m, l, L.Who.two{}, Ne.Heap{names, bs})), h: Tl.Right(m, r, False{}, ns, b, N), sm: Ps.Sized(ds, Ne.Heap{names, bs}, l), g: Sl.Stands(R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs}) & Ps.Mid(R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs}, a, b)) ->
  Tp.Out(Pp.Env{r, main, ns, ds}, t, a, b, L.Who.two{}, Tl.lends(Tl.Message.ps(m), Ro.Talk.lent(b)), Tp.out(Tl.now(m, l, L.Who.two{}, Ne.Heap{names, bs})), N) & Marked(L.Who.one{}, Tl.now(m, l, L.Who.two{}, Ne.Heap{names, bs})):
  match g:
    case Tuple{st, g1}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs} : R.Fix}
      goods(r, main, ns, ds, t, l, L.Who.out{}, d, k, z, o, names, bs, a, b, L.Who.two{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)), N,
        s => Tp.two.sized(f, ds, m, sm, Tp.grown(f, m, L.Who.two{}, fr, st), s), mid.two(f, mk, a, b, m, N, hr, fr, h, Tp.stand(f, a, b, Mi.before(f, a, b, g1))))

def at(w: L.Who, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +ds: Ps.Dues, +t: Ro.Talk, +l: L.Link, +mk: Ma.Marks(L.Who.one{}, l), +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, +n: Nat, -N: (Ro.Talk -> Type), rl: Rk.is.role(w), g: Pp.Good(Pp.Env{r, main, ns, ds}, t, l, Ne.Heap{names, bs}, a, b), +hr: {I.s.runs(l, w) == True{} : Bool},
  +fr: Tl.Room(Tl.now(m, l, w, Ne.Heap{names, bs})), kp: {Ro.Due.is_kept(Pp.due(Pp.Env{r, main, ns, ds}, w), n) == True{} : Bool}, ft: Tp.Le(Du.need(Tl.Message.last(m)), n), h: Tl.Right(m, r, Pp.leads(Pp.Env{r, main, ns, ds}, w), ns, Pp.pick(w, a, b), N)) ->
  Tp.Out(Pp.Env{r, main, ns, ds}, t, a, b, w, Tl.lends(Tl.Message.ps(m), Ro.Talk.lent(Pp.pick(w, a, b))), Tp.out(Tl.now(m, l, w, Ne.Heap{names, bs})), N) & Marked(L.Who.one{}, Tl.now(m, l, w, Ne.Heap{names, bs})):
  match w rl g kp:
    case L.Who.one{} _ Tuple{+d, Tuple{+k, Tuple{+z, Tuple{+o, Tuple{g1, Tuple{sm, _}}}}}} kp1:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs} : R.Fix}
      goods(r, main, ns, ds, t, l, L.Who.out{}, d, k, z, o, names, bs, a, b, L.Who.one{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, l, L.Who.one{}, Ne.Heap{names, bs}), N, +s => Tp.sized.one(Tl.now(m, l, L.Who.one{}, Ne.Heap{names, bs}), ds, Tl.Message.last(m), l, Tp.small.one(ds, l, m, Ne.Heap{names, bs}, n, sm, kp1, ft, s), s),
        mid.one(f, mk, a, b, m, N, hr, fr, h, Tp.stand(f, a, b, Mi.before(f, a, b, g1))))
    case L.Who.two{} _ Tuple{+d, Tuple{+k, Tuple{+z, Tuple{+o, Tuple{g1, sm}}}}} _:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs} : R.Fix}
      two.at(r, main, ns, t, l, d, k, z, o, names, bs, ds, mk, a, b, m, N, hr, fr, h, sm, Tp.stands.fst(f, a, b, g1))
    case L.Who.out{} e _ _:
      Empty.absurd(Tp.Out(Pp.Env{r, main, ns, ds}, t, a, b, L.Who.out{}, Tl.lends(Tl.Message.ps(m), Ro.Talk.lent(Pp.pick(L.Who.out{}, a, b))), Tp.out(Tl.now(m, l, L.Who.out{}, Ne.Heap{names, bs})), N) & Marked(L.Who.one{}, Tl.now(m, l, L.Who.out{}, Ne.Heap{names, bs})), e)

# n: the link and the bodies after the message
def Both(+e: Pp.Env, +t: Ro.Talk, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +xs: List<&2, Ro.Spot>, +n: Pp.Now, N: (Ro.Talk -> Type)) -> Type:
  Sigma<Ro.Talk, v => N(v) & {Ro.Talk.lent(v) == xs : List<&2, Ro.Spot>} & Pp.Good(e, t, Pp.Now.l(n), Pp.Now.h(n), Pp.put.one(w, a, v), Pp.put.two(w, b, v)) & Sg.Sight(Pp.Now.l(n))>

def joined(+e: Pp.Env, +t: Ro.Talk, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +xs: List<&2, Ro.Spot>, +x: Tl.Now, -N: (Ro.Talk -> Type), lo: Lk.Looks(L.Who.one{}, Sm.Now.link(x)), h: Tp.Out(e, t, a, b, w, xs, Tp.out(x), N) & Marked(L.Who.one{}, x)) -> Both(e, t, a, b, w, xs, Tp.out(x), N):
  match h:
    case Tuple{Tuple{+v, Tuple{n, Tuple{le, g}}}, mk}:
      Tuple{v, Tuple{n, Tuple{le, Tuple{g, (%Sg.out.is(x) : Sg.Sight(_); Tuple{mk, lo})}}}}

# LAW: Told of pair_parts.bend with Sight
def told(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Tp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +m: Ro.Tell, +y: X, -N: (Ro.Talk -> Type), rl: Rk.is.role(w), g: Pp.Good(e, t, l, h, a, b), +hr: {I.s.runs(l, w) == True{} : Bool},
  fr: Pp.Free(Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w))), kp: {Ro.Due.is_kept(Pp.due(e, w), Zo.Tell.all(m)) == True{} : Bool}, hm: Ro.Tell.is_right(~X, ~read, m, Pp.Env.r(e), Pp.leads(e, w), Pp.Env.ns(e), y, Pp.pick(w, a, b), N), s: Sg.Sight(l)) ->
  Both(e, t, a, b, w, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(Pp.pick(w, a, b))), Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w), N):
  match e h g fr kp hm s:
    case Pp.Env{+r, +main, +ns, +ds} Ne.Heap{+names, +bs} g1 fr1 kp1 hm1 Tuple{+mk, lo}:
      +e1 = {Pp.Env{r, main, ns, ds} : Pp.Env}
      +hp = {Ne.Heap{names, bs} : Tp.Heap()}
      +ms = {Na.message(~X, ~read, m, y) : Tl.Message}
      +x = {Tl.now(ms, l, w, hp) : Tl.Now}
      +n = {Pp.now(~X, ~read, m, y, L.Link.taken(l, w), hp, w) : Pp.Now}
      +u = {Pp.pick(w, a, b) : Ro.Talk}
      +en = {Tp.named(~X, ~read, m, y, l, hp, w) : {n == Tp.out(x) : Pp.Now}}
      %Equal.sym(Pp.Now, n, Tp.out(x), en) : Both(e1, t, a, b, w, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(u)), _, N)
      %Equal.sym(List<&2, Ro.Spot>, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(u)), Tl.lends(Tl.Message.ps(ms), Ro.Talk.lent(u)), Tp.lent(~X, ~read, m, y, Ro.Talk.lent(u))) : Both(e1, t, a, b, w, _, Tp.out(x), N)
      joined(e1, t, a, b, w, Tl.lends(Tl.Message.ps(ms), Ro.Talk.lent(u)), x, N, Sg.looks(ms, l, w, hp, lo), at(w, r, main, ns, ds, t, l, mk, names, bs, a, b, ms, Zo.Tell.all(m), N, rl, g1, hr, Tp.room(x, (%en : Pp.Free(Pp.Now.l(_), Pp.Now.h(_)); fr1)), kp1, Tp.fits(~X, ~read, m, y), Na.right(~X, ~read, m, r, Pp.leads(e1, w), ns, y, u, N, hm1)))

# as a law: the text of Told of pair_parts.bend with Sight at its two ends
def Law(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Type:
  @+e: Pp.Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Pp.Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+w: L.Who -> @+m: Ro.Tell -> @+y: X -> @-N: (Ro.Talk -> Type) -> Rk.is.role(w) -> Pp.Good(e, t, l, h, a, b) -> {I.s.runs(l, w) == True{} : Bool} ->
    Pp.Free(Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w))) -> {Ro.Due.is_kept(Pp.due(e, w), Nat.add(Ro.size(Ro.Tell.bytes(m)), Ro.Tell.size(m))) == True{} : Bool} -> Ro.Tell.is_right(~X, ~read, m, Pp.Env.r(e), Pp.leads(e, w), Pp.Env.ns(e), y, Pp.pick(w, a, b), N) -> Sg.Sight(l) ->
      Both(e, t, a, b, w, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(Pp.pick(w, a, b))), Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w), N)

def proven(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Law(~X, ~read):
  +e => +t => +l => +h => +a => +b => +w => +m => +y => N => rl => g => hr => fr => kp => hm => s => told(~X, ~read, e, t, l, h, a, b, w, m, y, N, rl, g, hr, fr, kp, hm, s)

# A use with real types, so that our solver checks the templates above
def real.told(-u: Unit) -> Law(~Unit, ~Na.nothing):
  proven(~Unit, ~Na.nothing)
