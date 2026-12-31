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
import ./notes.bend as Nn
import ./rows.bend as R
import ./roles.bend as Rk
import ./says_law.bend as Sl
import ./told_law.bend as Tl
import ./told_names.bend as Na
import ./told_stand.bend as Sd
import ./told_mid.bend as Mi
import ./told_calm.bend as Ca
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp

def Heap() -> Data:
  Ne.Heap<T.Bytes()>

# The step is taken in
# --------------------

def side.same(s: L.Side, h: {L.Side.runs(s) == False{} : Bool}) -> {L.Side.with_runs(s, False{}) == s : L.Side}:
  match s:
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +a10, +a11, +a12, +r, +x}:
      %h : {L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, _, x} == L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, r, x} : L.Side}
      {==}

def set.same(l: L.Link, w: L.Who) -> {L.Link.set(l, w, L.Link.side(l, w)) == l : L.Link}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def taken.same(+l: L.Link, +w: L.Who, h: {I.s.runs(l, w) == False{} : Bool}) -> {L.Link.taken(l, w) == l : L.Link}:
  Equal.trans(L.Link, L.Link.taken(l, w), L.Link.set(l, w, L.Link.side(l, w)), l, Equal.cong(L.Side, L.Link, z => L.Link.set(l, w, z), L.Side.with_runs(L.Link.side(l, w), False{}), L.Link.side(l, w), side.same(L.Link.side(l, w), h)), set.same(l, w))

# The names
# ---------

def out(x: Tl.Now) -> Pp.Now:
  match x:
    case Tl.Now{l, h}:
      Pp.Now{l, h}

def by.parts(p: Ne.Parts<T.Bytes()>, +l: L.Link, +w: L.Who, +ns: Nn.Notes(), +last: Ro.Last, +q: Maybe<&2, L.Body>, h: {L.Link.taken(l, w) == l : L.Link}) -> {Pp.now.parts(p, l, w, ns, last, q) == out(Tl.now.parts(p, l, w, ns, last, q)) : Pp.Now}:
  match p:
    case Ne.Parts{+hp, +ps}:
      %Equal.sym(L.Link, L.Link.taken(l, w), l, h) : {Pp.Now{L.Link.told(l, w, ps, ns, last, q), hp} == Pp.Now{L.Link.told(_, w, ps, ns, last, q), hp} : Pp.Now}
      {==}

def by.asked(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, k: Ne.Asked<T.Bytes()>, +y: X, +l: L.Link, +w: L.Who, +es: List<&2, Ro.Entry>, +ns: Nn.Notes(), +last: Ro.Last, h: {L.Link.taken(l, w) == l : L.Link}) ->
  {Pp.now.asked(~X, ~read, k, y, l, w, es, ns, last) == out(Tl.now.asked(k, Na.pieces(~X, ~read, es, y), l, w, ns, last)) : Pp.Now}:
  match k:
    case Ne.Asked{+hp, +q}:
      %Equal.sym(Ne.Parts<T.Bytes()>, Ne.Parts.name(~T.Bytes(), ~X, ~read, ~Nil{}, es, y, Ne.Parts{hp, Nil{}}), Tl.parts(Na.pieces(~X, ~read, es, y), Ne.Parts{hp, Nil{}}), Na.parts(~X, ~read, es, y, Ne.Parts{hp, Nil{}})) :
        {Pp.now.parts(_, l, w, ns, last, q) == out(Tl.now.parts(Tl.parts(Na.pieces(~X, ~read, es, y), Ne.Parts{hp, Nil{}}), l, w, ns, last, q)) : Pp.Now}
      by.parts(Tl.parts(Na.pieces(~X, ~read, es, y), Ne.Parts{hp, Nil{}}), l, w, ns, last, q, h)

def named(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +y: X, +l: L.Link, +hp: Heap(), +w: L.Who, h: {L.Link.taken(l, w) == l : L.Link}) -> {Pp.now(~X, ~read, m, y, l, hp, w) == out(Tl.now(Na.message(~X, ~read, m, y), l, w, hp)) : Pp.Now}:
  match m:
    case Ro.Tell{+es, +ns, +last}:
      %Equal.sym(Ne.Asked<T.Bytes()>, Ne.Last.name(~T.Bytes(), ~X, ~read, ~Nil{}, last, y, hp), Tl.request(last, Na.asked(~X, ~read, last, y), hp), Na.request(~X, ~read, last, y, hp)) :
        {Pp.now.asked(~X, ~read, _, y, l, w, es, ns, last) == out(Tl.now.asked(Tl.request(last, Na.asked(~X, ~read, last, y), hp), Na.pieces(~X, ~read, es, y), l, w, ns, last)) : Pp.Now}
      by.asked(~X, ~read, Tl.request(last, Na.asked(~X, ~read, last, y), hp), y, l, w, es, ns, last, h)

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

def good(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +ow: L.Who, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +ps: List<&2, Tl.Piece>, x: Tl.Now, -N: (Ro.Talk -> Type),
  h: Mi.Got(R.Fix{r, main, t, l, ow, d, g, z, o, ns, names, bs}, a, b, w, ps, x, N)) -> Out(Pp.Env{r, main, ns}, t, a, b, w, Tl.lends(ps, Ro.Talk.lent(Pp.pick(w, a, b))), out(x), N):
  match x h:
    case Tl.Now{+m, Ne.Heap{+nm, +b2}} h1:
      h1

# the role w spoke
def at(w: L.Who, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, +l: L.Link, +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -N: (Ro.Talk -> Type), rl: Rk.is.role(w), g: Pp.Good(Pp.Env{r, main, ns}, t, l, Ne.Heap{names, bs}, a, b), +hr: Pp.Ran(l, w),
  +fr: Tl.Room(Tl.now(m, l, w, Ne.Heap{names, bs})), h: Tl.Right(m, r, Pp.leads(Pp.Env{r, main, ns}, w), ns, Pp.pick(w, a, b), N)) -> Out(Pp.Env{r, main, ns}, t, a, b, w, Tl.lends(Tl.Message.ps(m), Ro.Talk.lent(Pp.pick(w, a, b))), out(Tl.now(m, l, w, Ne.Heap{names, bs})), N):
  match w rl g:
    case L.Who.one{} _ Tuple{+d, Tuple{+k, Tuple{+z, Tuple{+o, g1}}}}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs} : R.Fix}
      good(r, main, ns, t, l, L.Who.out{}, d, k, z, o, names, bs, a, b, L.Who.one{}, Tl.Message.ps(m), Tl.now(m, l, L.Who.one{}, Ne.Heap{names, bs}), N, Mi.one(f, a, b, m, N, Mi.before(f, a, b, g1), hr, fr, h))
    case L.Who.two{} _ Tuple{+d, Tuple{+k, Tuple{+z, Tuple{+o, g1}}}}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs} : R.Fix}
      good(r, main, ns, t, l, L.Who.out{}, d, k, z, o, names, bs, a, b, L.Who.two{}, Tl.Message.ps(m), Tl.now(m, l, L.Who.two{}, Ne.Heap{names, bs}), N, Mi.two(f, a, b, m, N, Mi.before(f, a, b, g1), hr, fr, h))
    case L.Who.out{} e _:
      Empty.absurd(Out(Pp.Env{r, main, ns}, t, a, b, L.Who.out{}, Tl.lends(Tl.Message.ps(m), Ro.Talk.lent(Pp.pick(L.Who.out{}, a, b))), out(Tl.now(m, l, L.Who.out{}, Ne.Heap{names, bs})), N), e)

def ran.runs(-l: L.Link, -w: L.Who, h: Pp.Ran(l, w)) -> {I.s.runs(l, w) == False{} : Bool}:
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def told(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +m: Ro.Tell, +y: X, -N: (Ro.Talk -> Type), rl: Rk.is.role(w), g: Pp.Good(e, t, l, h, a, b), +hr: Pp.Ran(l, w),
  fr: Pp.Free(Pp.Now.l(Pp.now(~X, ~read, m, y, l, h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, l, h, w))), hm: Ro.Tell.is_right(~X, ~read, m, Pp.Env.r(e), Pp.leads(e, w), Pp.Env.ns(e), y, Pp.pick(w, a, b), N)) ->
  Out(e, t, a, b, w, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(Pp.pick(w, a, b))), Pp.now(~X, ~read, m, y, l, h, w), N):
  match e h g fr hm:
    case Pp.Env{+r, +main, +ns} Ne.Heap{+names, +bs} g1 fr1 hm1:
      +e1 = {Pp.Env{r, main, ns} : Pp.Env}
      +hp = {Ne.Heap{names, bs} : Heap()}
      +ms = {Na.message(~X, ~read, m, y) : Tl.Message}
      +x = {Tl.now(ms, l, w, hp) : Tl.Now}
      +n = {Pp.now(~X, ~read, m, y, l, hp, w) : Pp.Now}
      +u = {Pp.pick(w, a, b) : Ro.Talk}
      +en = {named(~X, ~read, m, y, l, hp, w, taken.same(l, w, ran.runs(l, w, hr))) : {n == out(x) : Pp.Now}}
      %Equal.sym(Pp.Now, n, out(x), en) : Out(e1, t, a, b, w, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(u)), _, N)
      %Equal.sym(List<&2, Ro.Spot>, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(u)), Tl.lends(Tl.Message.ps(ms), Ro.Talk.lent(u)), lent(~X, ~read, m, y, Ro.Talk.lent(u))) : Out(e1, t, a, b, w, _, out(x), N)
      at(w, r, main, ns, t, l, names, bs, a, b, ms, N, rl, g1, hr, room(x, (%en : Pp.Free(Pp.Now.l(_), Pp.Now.h(_)); fr1)), Na.right(~X, ~read, m, r, Pp.leads(e1, w), ns, y, u, N, hm1))

# LAW: the exact text of pair_parts.bend
def proven(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Pp.Told(~X, ~read):
  +e => +t => +l => +h => +a => +b => +w => +m => +y => N => rl => g => hr => fr => hm => told(~X, ~read, e, t, l, h, a, b, w, m, y, N, rl, g, hr, fr, hm)

# Uses with real types, so that our solver checks the templates above
def real.told(-u: Unit) -> Pp.Told(~Unit, ~Na.nothing):
  proven(~Unit, ~Na.nothing)

def real.calm(-u: Unit) -> Pp.Told.calm(Unit{}):
  Ca.proven(Unit{})
