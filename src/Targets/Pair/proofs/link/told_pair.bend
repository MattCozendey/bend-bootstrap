# LAW: Told of pair_parts.bend
# ============================
#
# told_mid.bend, for a message in the memory of any role.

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

def Heap() -> Data:
  Ne.Heap<T.Bytes()>

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# The names
# ---------

def out(x: Tl.Now) -> Pp.Now:
  match x:
    case Tl.Now{l, h}:
      Pp.Now{l, h}

def by.parts(p: Ne.Parts<T.Bytes()>, -l: L.Link, -w: L.Who, -ns: Nn.Notes(), -last: Ro.Last, -q: Maybe<&2, L.Body>) -> {Pp.now.parts(p, L.Link.taken(l, w), w, ns, last, q) == out(Tl.now.parts(p, l, w, ns, last, q)) : Pp.Now}:
  match p:
    case Ne.Parts{_, _}:
      {==}

def by.asked(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, k: Ne.Asked<T.Bytes()>, +y: X, +l: L.Link, +w: L.Who, +es: List<&2, Ro.Entry>, +ns: Nn.Notes(), +last: Ro.Last) ->
  {Pp.now.asked(~X, ~read, k, y, L.Link.taken(l, w), w, es, ns, last) == out(Tl.now.asked(k, Na.pieces(~X, ~read, es, y), l, w, ns, last)) : Pp.Now}:
  match k:
    case Ne.Asked{+hp, +q}:
      %Equal.sym(Ne.Parts<T.Bytes()>, Ne.Parts.name(~T.Bytes(), ~X, ~read, ~Nil{}, es, y, Ne.Parts{hp, Nil{}}), Tl.parts(Na.pieces(~X, ~read, es, y), Ne.Parts{hp, Nil{}}), Na.parts(~X, ~read, es, y, Ne.Parts{hp, Nil{}})) :
        {Pp.now.parts(_, L.Link.taken(l, w), w, ns, last, q) == out(Tl.now.parts(Tl.parts(Na.pieces(~X, ~read, es, y), Ne.Parts{hp, Nil{}}), l, w, ns, last, q)) : Pp.Now}
      by.parts(Tl.parts(Na.pieces(~X, ~read, es, y), Ne.Parts{hp, Nil{}}), l, w, ns, last, q)

def named(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +y: X, +l: L.Link, +hp: Heap(), +w: L.Who) -> {Pp.now(~X, ~read, m, y, L.Link.taken(l, w), hp, w) == out(Tl.now(Na.message(~X, ~read, m, y), l, w, hp)) : Pp.Now}:
  match m:
    case Ro.Tell{+es, +ns, +last}:
      %Equal.sym(Ne.Asked<T.Bytes()>, Ne.Last.name(~T.Bytes(), ~X, ~read, ~Nil{}, last, y, hp), Tl.request(last, Na.asked(~X, ~read, last, y), hp), Na.request(~X, ~read, last, y, hp)) :
        {Pp.now.asked(~X, ~read, _, y, L.Link.taken(l, w), w, es, ns, last) == out(Tl.now.asked(Tl.request(last, Na.asked(~X, ~read, last, y), hp), Na.pieces(~X, ~read, es, y), l, w, ns, last)) : Pp.Now}
      by.asked(~X, ~read, Tl.request(last, Na.asked(~X, ~read, last, y), hp), y, l, w, es, ns, last)

def lent(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +y: X, +xs: List<&2, Ro.Spot>) -> {Ne.Entries.lend(Pp.entries(m), xs) == Tl.lends(Tl.Message.ps(Na.message(~X, ~read, m, y)), xs) : List<&2, Ro.Spot>}:
  match m:
    case Ro.Tell{+es, _, _}:
      Na.lends(~X, ~read, es, y, xs)

# The law
# -------

# n: the link and the bodies after the message
def Out(+e: Pp.Env, +t: Ro.Talk, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +xs: List<&2, Ro.Spot>, +n: Pp.Now, N: (Ro.Talk -> Type)) -> Type:
  Sigma<Ro.Talk, v => N(v) & {Ro.Talk.lent(v) == xs : List<&2, Ro.Spot>} & Pp.Good(e, t, Pp.Now.l(n), Pp.Now.h(n), Pp.put.one(w, a, v), Pp.put.two(w, b, v))>

def room(x: Tl.Now, h: Pp.Free(Pp.Now.l(out(x)), Pp.Now.h(out(x)))) -> Tl.Room(x):
  match x h:
    case Tl.Now{+l, +hp} h1:
      Sd.or.no(L.Link.is_full(l), Ne.Heap.is_full(T.Bytes(), hp), h1)

# the size of the message m
def Fits(m: Ro.Tell, ms: Tl.Message) -> Data:
  Le(Du.need(Tl.Message.last(ms)), Zo.Tell.all(m))

def fits(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +y: X) -> Fits(m, Na.message(~X, ~read, m, y)):
  match m:
    case Ro.Tell{+es, +ns, +last}:
      Du.need.less(es, ns, last)

# what the pair owes still holds
def small.one(+d: Ps.Dues, +l: L.Link, +ms: Tl.Message, +hp: Heap(), +n: Nat, h: Ps.Small(d, l), k: {Ro.Due.is_kept(Ps.Dues.one(d), n) == True{} : Bool}, f: Le(Du.need(Tl.Message.last(ms)), n),
  s: Sm.Stays(L.Who.one{}, Tl.Message.last(ms), l, Sm.Now.link(Tl.now(ms, l, L.Who.one{}, hp)))) -> Ps.Small(d, Sm.Now.link(Tl.now(ms, l, L.Who.one{}, hp))):
  match s:
    case Tuple{a, Tuple{b, c}}:
      Sm.one(d, l, Sm.Now.link(Tl.now(ms, l, L.Who.one{}, hp)), Du.need(Tl.Message.last(ms)), n, h, a, b, Sm.bound(ms, l, hp, c), k, f)

def small.two(+d: Ps.Dues, +last: Ro.Last, +l: L.Link, +m: L.Link, h: Ps.Small(d, l), s: Sm.Stays(L.Who.two{}, last, l, m)) -> Ps.Small(d, m):
  match s:
    case Tuple{a, Tuple{b, Tuple{c, e}}}:
      Sm.two(d, l, m, h, a, b, c, e)

def SizedIn(d: Ps.Dues, x: Tl.Now) -> Data:
  match x:
    case Tl.Now{+m, h}:
      Ps.Sized(d, h, m)

def sized.one(x: Tl.Now, +d: Ps.Dues, +last: Ro.Last, +l: L.Link, a: Ps.Small(d, Sm.Now.link(x)), s: Sm.Stays(L.Who.one{}, last, l, Sm.Now.link(x))) -> SizedIn(d, x):
  match x a s:
    case Tl.Now{+m, +h} a Tuple{_, Tuple{w, _}}:
      Tuple{a, Pf.quiet(h, m, w)}

def sized.two(x: Tl.Now, +d: Ps.Dues, +last: Ro.Last, +l: L.Link, +z: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), a: Ps.Small(d, Sm.Now.link(x)), s: Sm.Stays(L.Who.two{}, last, l, Sm.Now.link(x)), +nd: Ph.Nodes(l, z), +sz: Ph.Sizes(bs, z), g: Pg.InNow(bs, x), k: Pf.Worded(Ne.Heap{names, bs}, l)) -> SizedIn(d, x):
  match x a s g:
    case Tl.Now{+m, Ne.Heap{+nm, +c}} a Tuple{_, Tuple{u, _}} +g:
      Tuple{a, Pf.same(Ne.Heap{nm, c}, l, m, u, Pf.more(l, names, bs, nm, c, z, nd, sz, g, k))}

def grown(+f: R.Fix, +m: Tl.Message, +w: L.Who, +room: Tl.Room(Tl.now(m, R.Fix.l0(f), w, Sl.heap(f))), h: Sl.Stands(f)) -> K.P2(Ph.Nodes(R.Fix.l0(f), R.Fix.h(f)), K.P2(Ph.Sizes(R.Fix.b(f), R.Fix.h(f)), Pg.InNow(R.Fix.b(f), Tl.now(m, R.Fix.l0(f), w, Sl.heap(f))))):
  match h:
    case Tuple{fl, Tuple{_, Tuple{Tuple{+fr, sz}, _}}}:
      Tuple{Pr.nodes.of(R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), fl), Tuple{sz, Pg.now(m, R.Fix.l0(f), w, R.Fix.names(f), R.Fix.b(f), fr, room)}}

def two.sized(+f: R.Fix, +ds: Ps.Dues, +m: Tl.Message, sm: Ps.Sized(ds, Sl.heap(f), R.Fix.l0(f)), g: K.P2(Ph.Nodes(R.Fix.l0(f), R.Fix.h(f)), K.P2(Ph.Sizes(R.Fix.b(f), R.Fix.h(f)), Pg.InNow(R.Fix.b(f), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))))),
  +s: Sm.Stays(L.Who.two{}, Tl.Message.last(m), R.Fix.l0(f), Sm.Now.link(Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))))) -> SizedIn(ds, Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))):
  match sm g:
    case Tuple{a, k} Tuple{+nd, Tuple{+sz, gr}}:
      +x = {Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)) : Tl.Now}
      sized.two(x, ds, Tl.Message.last(m), R.Fix.l0(f), R.Fix.h(f), R.Fix.names(f), R.Fix.b(f), small.two(ds, Tl.Message.last(m), R.Fix.l0(f), Sm.Now.link(x), a, s), s, nd, sz, gr, k)

# the state gives what the clause needs, and is given back
def stands.fst(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, h: Ps.Mid(f, a, b)) -> Sl.Stands(f) & Ps.Mid(f, a, b):
  match h:
    case Tuple{Tuple{t, Tuple{+st, r}}, z}:
      Tuple{st, Tuple{Tuple{t, Tuple{st, r}}, z}}

def good(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +ds: Ps.Dues, +t: Ro.Talk, +l: L.Link, +ow: L.Who, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +ps: List<&2, Tl.Piece>, +last: Ro.Last, x: Tl.Now, -N: (Ro.Talk -> Type),
  k: Sm.Stays(w, last, l, Sm.Now.link(x)) -> SizedIn(ds, x), h: Mi.Got(R.Fix{r, main, t, l, ow, d, g, z, o, ns, names, bs}, a, b, w, ps, last, x, N)) -> Out(Pp.Env{r, main, ns, ds}, t, a, b, w, Tl.lends(ps, Ro.Talk.lent(Pp.pick(w, a, b))), out(x), N):
  match x k h:
    case Tl.Now{+m, Ne.Heap{+nm, +b2}} k1 Tuple{+v, Tuple{n, Tuple{s, Tuple{le, Tuple{+d2, Tuple{+g2, Tuple{+z2, Tuple{+o2, md}}}}}}}}:
      Tuple{v, Tuple{n, Tuple{le, Tuple{d2, Tuple{g2, Tuple{z2, Tuple{o2, Tuple{md, k1(s)}}}}}}}}

def stand(-f: R.Fix, -a: Ro.Talk, -b: Ro.Talk, h: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Mi.Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))) -> Sl.Stands(f) & Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Mi.Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))):
  match h:
    case Tuple{tk, Tuple{Tuple{+st, r}, ow}}:
      Tuple{st, Tuple{tk, Tuple{Tuple{st, r}, ow}}}

def mid.one(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -N: (Ro.Talk -> Type), +hr: {I.s.runs(R.Fix.l0(f), L.Who.one{}) == True{} : Bool}, +fr: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), a, N),
  g: Sl.Stands(f) & Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Mi.Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))) -> Mi.Got(f, a, b, L.Who.one{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f)), N):
  match g:
    case Tuple{st, g1}:
      Mi.one(f, a, b, m, N, g1, Sd.of.runs(f, L.Who.one{}, hr, st), fr, h)

def mid.two(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -N: (Ro.Talk -> Type), +hr: {I.s.runs(R.Fix.l0(f), L.Who.two{}) == True{} : Bool}, +fr: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))), h: Tl.Right(m, R.Fix.r(f), False{}, R.Fix.ns(f), b, N),
  g: Sl.Stands(f) & Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Mi.Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))) -> Mi.Got(f, a, b, L.Who.two{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)), N):
  match g:
    case Tuple{st, g1}:
      Mi.two(f, a, b, m, N, g1, Sd.of.runs(f, L.Who.two{}, hr, st), fr, h)

def two.at(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +k: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), +ds: Ps.Dues, +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -N: (Ro.Talk -> Type), +hr: {I.s.runs(l, L.Who.two{}) == True{} : Bool}, +fr: Tl.Room(Tl.now(m, l, L.Who.two{}, Ne.Heap{names, bs})), h: Tl.Right(m, r, False{}, ns, b, N), sm: Ps.Sized(ds, Ne.Heap{names, bs}, l), g: Sl.Stands(R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs}) & Ps.Mid(R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs}, a, b)) ->
  Out(Pp.Env{r, main, ns, ds}, t, a, b, L.Who.two{}, Tl.lends(Tl.Message.ps(m), Ro.Talk.lent(b)), out(Tl.now(m, l, L.Who.two{}, Ne.Heap{names, bs})), N):
  match g:
    case Tuple{st, g1}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs} : R.Fix}
      good(r, main, ns, ds, t, l, L.Who.out{}, d, k, z, o, names, bs, a, b, L.Who.two{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)), N,
        s => two.sized(f, ds, m, sm, grown(f, m, L.Who.two{}, fr, st), s), mid.two(f, a, b, m, N, hr, fr, h, stand(f, a, b, Mi.before(f, a, b, g1))))

# the role w spoke. n: the size of its message
def at(w: L.Who, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +ds: Ps.Dues, +t: Ro.Talk, +l: L.Link, +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, +n: Nat, -N: (Ro.Talk -> Type), rl: Rk.is.role(w), g: Pp.Good(Pp.Env{r, main, ns, ds}, t, l, Ne.Heap{names, bs}, a, b), +hr: {I.s.runs(l, w) == True{} : Bool},
  +fr: Tl.Room(Tl.now(m, l, w, Ne.Heap{names, bs})), kp: {Ro.Due.is_kept(Pp.due(Pp.Env{r, main, ns, ds}, w), n) == True{} : Bool}, ft: Le(Du.need(Tl.Message.last(m)), n), h: Tl.Right(m, r, Pp.leads(Pp.Env{r, main, ns, ds}, w), ns, Pp.pick(w, a, b), N)) ->
  Out(Pp.Env{r, main, ns, ds}, t, a, b, w, Tl.lends(Tl.Message.ps(m), Ro.Talk.lent(Pp.pick(w, a, b))), out(Tl.now(m, l, w, Ne.Heap{names, bs})), N):
  match w rl g kp:
    case L.Who.one{} _ Tuple{+d, Tuple{+k, Tuple{+z, Tuple{+o, Tuple{g1, Tuple{sm, _}}}}}} kp1:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs} : R.Fix}
      good(r, main, ns, ds, t, l, L.Who.out{}, d, k, z, o, names, bs, a, b, L.Who.one{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, l, L.Who.one{}, Ne.Heap{names, bs}), N, +s => sized.one(Tl.now(m, l, L.Who.one{}, Ne.Heap{names, bs}), ds, Tl.Message.last(m), l, small.one(ds, l, m, Ne.Heap{names, bs}, n, sm, kp1, ft, s), s),
        mid.one(f, a, b, m, N, hr, fr, h, stand(f, a, b, Mi.before(f, a, b, g1))))
    case L.Who.two{} _ Tuple{+d, Tuple{+k, Tuple{+z, Tuple{+o, Tuple{g1, sm}}}}} _:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs} : R.Fix}
      two.at(r, main, ns, t, l, d, k, z, o, names, bs, ds, a, b, m, N, hr, fr, h, sm, stands.fst(f, a, b, g1))
    case L.Who.out{} e _ _:
      Empty.absurd(Out(Pp.Env{r, main, ns, ds}, t, a, b, L.Who.out{}, Tl.lends(Tl.Message.ps(m), Ro.Talk.lent(Pp.pick(L.Who.out{}, a, b))), out(Tl.now(m, l, L.Who.out{}, Ne.Heap{names, bs})), N), e)

def told(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +m: Ro.Tell, +y: X, -N: (Ro.Talk -> Type), rl: Rk.is.role(w), g: Pp.Good(e, t, l, h, a, b), +hr: {I.s.runs(l, w) == True{} : Bool},
  fr: Pp.Free(Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w))), kp: {Ro.Due.is_kept(Pp.due(e, w), Zo.Tell.all(m)) == True{} : Bool}, hm: Ro.Tell.is_right(~X, ~read, m, Pp.Env.r(e), Pp.leads(e, w), Pp.Env.ns(e), y, Pp.pick(w, a, b), N)) ->
  Out(e, t, a, b, w, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(Pp.pick(w, a, b))), Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w), N):
  match e h g fr kp hm:
    case Pp.Env{+r, +main, +ns, +ds} Ne.Heap{+names, +bs} g1 fr1 kp1 hm1:
      +e1 = {Pp.Env{r, main, ns, ds} : Pp.Env}
      +hp = {Ne.Heap{names, bs} : Heap()}
      +ms = {Na.message(~X, ~read, m, y) : Tl.Message}
      +x = {Tl.now(ms, l, w, hp) : Tl.Now}
      +n = {Pp.now(~X, ~read, m, y, L.Link.taken(l, w), hp, w) : Pp.Now}
      +u = {Pp.pick(w, a, b) : Ro.Talk}
      +en = {named(~X, ~read, m, y, l, hp, w) : {n == out(x) : Pp.Now}}
      %Equal.sym(Pp.Now, n, out(x), en) : Out(e1, t, a, b, w, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(u)), _, N)
      %Equal.sym(List<&2, Ro.Spot>, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(u)), Tl.lends(Tl.Message.ps(ms), Ro.Talk.lent(u)), lent(~X, ~read, m, y, Ro.Talk.lent(u))) : Out(e1, t, a, b, w, _, out(x), N)
      at(w, r, main, ns, ds, t, l, names, bs, a, b, ms, Zo.Tell.all(m), N, rl, g1, hr, room(x, (%en : Pp.Free(Pp.Now.l(_), Pp.Now.h(_)); fr1)), kp1, fits(~X, ~read, m, y), Na.right(~X, ~read, m, r, Pp.leads(e1, w), ns, y, u, N, hm1))

# LAW: the exact text of pair_parts.bend
def proven(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Pp.Told(~X, ~read):
  +e => +t => +l => +h => +a => +b => +w => +m => +y => N => rl => g => hr => fr => kp => hm => told(~X, ~read, e, t, l, h, a, b, w, m, y, N, rl, g, hr, fr, kp, hm)

# Uses with real types, so that our solver checks the templates above
def real.told(-u: Unit) -> Pp.Told(~Unit, ~Na.nothing):
  proven(~Unit, ~Na.nothing)

def real.calm(-u: Unit) -> Pp.Told.calm(Unit{}):
  Ca.proven(Unit{})
