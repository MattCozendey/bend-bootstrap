# The start of a role and the dues
# ================================
#
# The row that starts a role is not longer than its due allows, and what the pair keeps to be said stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./rows.bend as R
import ./row_start.bend as Rw
import ./sizes.bend as Sz
import ./sizes_row.bend as Sr
import ./lessens.bend as Le0
import ./tally.bend as Ta
import ./tally_evict.bend as Te
import ./dues.bend as Du
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# What stays
# ----------

type Tri is Data:
  Tri{cap: Nat, ask: Maybe<&2, L.Body>, cs: L.Us()}

def tri(+l: L.Link) -> Tri:
  Tri{L.Link.cap(l), L.Link.ask(l), Le0.names(L.Link.side(l, L.Who.one{}))}

def Same(-l: L.Link, -m: L.Link) -> Data:
  {tri(m) == tri(l) : Tri}

def of.still(s: Le0.Still) -> Tri:
  match s:
    case Le0.Still{_, a, b, c}:
      Tri{a, b, c}

def of.kin(s: Te.Kin) -> Tri:
  match s:
    case Te.Kin{_, a, b, c, _}:
      Tri{a, b, c}

def set(l: L.Link, w: L.Who, -s: L.Side, e: {Le0.names(s) == Le0.names(L.Link.side(l, w)) : L.Us()}) -> Same(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{_, +cap, _, _, _, _, +one, _, _, _, +ask, _, _, _} L.Who.one{}:
      Equal.cong(L.Us(), Tri, cs => Tri{cap, ask, cs}, Le0.names(s), Le0.names(one), e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def runs(s: L.Side) -> {Le0.names(L.Side.with_runs(s, True{})) == Le0.names(s) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def last(y: L.Line, +l: L.Link, +m: L.Link, +w: L.Who, -rev: Ta.Puts(), -room: Nat, a: Same(l, m), b: Te.Evicts(m, rev, room, y)) -> Same(l, Pp.Launch.link(L.Line.start.if(True{}, y, w))):
  match y b:
    case L.Line{+k, _, _, _} Tuple{e, _}:
      Equal.trans(Tri, tri(L.Link.set(k, w, L.Side.with_runs(L.Link.side(k, w), True{}))), tri(k), tri(l), set(k, w, L.Side.with_runs(L.Link.side(k, w), True{}), runs(L.Link.side(k, w))),
        Equal.trans(Tri, tri(k), tri(m), tri(l), Equal.cong(Te.Kin, Tri, z => of.kin(z), Te.kin(k), Te.kin(m), e), a))

def start(x: L.Line, +l: L.Link, -u: Sr.Heard(), +w: L.Who, -h: Sz.Heap(), a: Ta.Tally(h, Sr.Begin(l, L.Link.cap(l), u), x)) -> Same(l, Pp.Launch.link(L.Line.start(x, w))):
  match x a:
    case L.Line{+m, +rev, +room, True{}} Tuple{e, _}:
      last(L.Line.evict(L.Line{m, rev, room, True{}}, w), l, m, w, rev, room, Equal.cong(Le0.Still, Tri, z => of.still(z), Le0.still(m), Le0.still(l), e), Te.evict(m, rev, room, True{}, w))
    case L.Line{+m, _, _, False{}} Tuple{e, _}:
      Equal.cong(Le0.Still, Tri, z => of.still(z), Le0.still(m), Le0.still(l), e)

# LAW: the room, the request and the names of role one stay
def kept(b: Bool, +l: L.Link, +w: L.Who, +h: Sz.Heap(), f: Sz.Shapes.fit(h, l)) -> Same(l, Pp.Launch.link(L.Link.launch.if(b, l, w))):
  match b:
    case True{}:
      +o = {L.Wait.is_none(L.Side.wait(L.Link.side(l, w))) : Bool}
      start(L.Link.line(w, L.Line{l, Nil{}, L.Link.cap(l), o}), l, L.Side.user(L.Link.side(l, w)), w, h, Sr.line(l, w, L.Link.cap(l), o, h, f))
    case False{}:
      {==}

def Tri.cap(x: Tri) -> Nat:
  match x:
    case Tri{a, _, _}:
      a

def Tri.ask(x: Tri) -> Maybe<&2, L.Body>:
  match x:
    case Tri{_, a, _}:
      a

def Tri.cs(x: Tri) -> L.Us():
  match x:
    case Tri{_, _, a}:
      a

def small.of(all: Ro.Due, one: Ro.Due, +cap: Nat, +l: L.Link, +m: L.Link, h: Ps.Small.of(all, one, cap, l), +e: Same(l, m), +hw: Le(Sz.Word.size(L.Side.user(L.Link.side(m, L.Who.one{}))), Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{}))))) -> Ps.Small.of(all, one, cap, m):
  match all one h:
    case Ro.Due{True{}, _, +long, _} Ro.Due{True{}, _, _, +most} Tuple{x, Tuple{y, Tuple{z, k}}}:
      Tuple{Equal.trans(Nat, L.Link.cap(m), L.Link.cap(l), cap, Equal.cong(Tri, Nat, q => Tri.cap(q), tri(m), tri(l), e), x), Tuple{K.le.trans(Sz.Word.size(L.Side.user(L.Link.side(m, L.Who.one{}))), Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{}))), long, hw, y),
        Tuple{(%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), Equal.cong(Tri, Maybe<&2, L.Body>, q => Tri.ask(q), tri(m), tri(l), e)) : Le(Sz.Ask.size(_), most); z),
          (%Equal.sym(L.Us(), Le0.names(L.Link.side(m, L.Who.one{})), Le0.names(L.Link.side(l, L.Who.one{})), Equal.cong(Tri, L.Us(), q => Tri.cs(q), tri(m), tri(l), e)) : Le(List.length(&2, U32, _), most); k)}}}
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _} _:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{True{}, _, _, _} _:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{False{}, _, _, _} _:
      Unit{}

def small(d: Ps.Dues, +l: L.Link, +m: L.Link, h: Ps.Small(d, l), +e: Same(l, m), +hw: Le(Sz.Word.size(L.Side.user(L.Link.side(m, L.Who.one{}))), Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{}))))) -> Ps.Small(d, m):
  match d h:
    case Ps.Dues{+all, +one, _, +cap} h1:
      small.of(all, one, cap, l, m, h1, e, hw)

# The row
# -------

def zeros(+n: Nat, +a: Nat, +b: Nat, h: Le(Nat.add(a, 0n), Nat.add(b, 0n))) -> Le(a, b):
  %K.add.zero(a) : Le(_, b)
  %K.add.zero(b) : Le(Nat.add(a, 0n), _)
  h

def counts(+l: L.Link, +q: St.Mid, h: St.Fine(l, q, Nil{}, 0n, 0n)) -> W.Counts(l):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{Tuple{a, b}, _}}}, _}}:
      Tuple{a, zeros(0n, Re.parts(L.Link.calls(l)), Re.parted(L.Link.calls(l)), b)}

# what the due of the pair says of the link. n: the size of the word that starts the role
def Allows(all: Ro.Due, -cap: Nat, -l: L.Link, -n: Nat) -> Data:
  match all:
    case Ro.Due{True{}, _, +long, _}:
      K.P2({L.Link.cap(l) == cap : Nat}, Le(n, long))
    case Ro.Due{False{}, _, _, _}:
      Unit

def allows(all: Ro.Due, one: Ro.Due, +cap: Nat, +l: L.Link, +n: Nat, hn: Le(n, Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{})))), c: Ps.Covers.role(all, one, cap), h: Ps.Small.of(all, one, cap, l)) -> Allows(all, cap, l, n):
  match all one c h:
    case Ro.Due{True{}, _, +long, _} Ro.Due{True{}, _, _, _} _ Tuple{x, Tuple{y, _}}:
      Tuple{x, K.le.trans(n, Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{}))), long, hn, y)}
    case Ro.Due{True{}, +f, +long, +m} Ro.Due{False{}, _, _, _} e _:
      Empty.absurd(Allows(Ro.Due{True{}, f, long, m}, cap, l, n), e)
    case Ro.Due{False{}, _, _, _} Ro.Due{True{}, _, _, _} _ _:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{False{}, _, _, _} _ _:
      Unit{}

def fits.of(all: Ro.Due, d: Ro.Due, +cap: Nat, +l: L.Link, +w: L.Who, +n: Nat, c: Ps.Covers.role(all, d, cap), a: Allows(all, cap, l, Sz.Word.size(L.Side.user(L.Link.side(l, w)))), hc: W.Counts(l),
  hn: Le(n, Sz.Row.most(L.Link.cap(l), Sz.Word.size(L.Side.user(L.Link.side(l, w))), Sz.turns(l)))) -> Ps.Fits(d, n):
  match all d c a:
    case Ro.Due{True{}, _, +long, _} Ro.Due{True{}, _, +most, _} Tuple{_, c2} Tuple{+x, y}:
      +u = {Sz.Word.size(L.Side.user(L.Link.side(l, w))) : Nat}
      K.le.trans(n, Du.Long(cap, long), most, K.le.trans(n, Sz.Row.most(L.Link.cap(l), u, Sz.turns(l)), Du.Long(cap, long), hn,
        (%x : Le(Sz.Row.most(L.Link.cap(l), u, Sz.turns(l)), Du.Long(_, long)); Du.row.grows(L.Link.cap(l), u, long, Sz.turns(l), Nat.mul(4n, Du.numbers()), y, Du.turns.limit(l, hc)))), c2)
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _} _ _:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{True{}, +f, +most, +m} e _:
      Empty.absurd(Ps.Fits(Ro.Due{True{}, f, most, m}, n), e)
    case Ro.Due{False{}, _, _, _} Ro.Due{False{}, _, _, _} _ _:
      Unit{}

def row.of(x: L.Launch, -h: Sz.Heap(), -n: Nat, a: Sz.Row.fits(h, Sz.Launch.row(x), n)) -> Sz.Row.fits(h, Sz.Launch.row(x), n):
  a

# the due of the role w
def due(d: Ps.Dues, w: L.Who) -> Ro.Due:
  match w:
    case L.Who.one{}:
      Ps.Dues.one(d)
    case _:
      Ps.Dues.two(d)

# LAW: the row ss of w is as long as the due of w allows. fs, fw: the heap has the bytes that the link says
def fits(d: Ps.Dues, w: L.Who, +l: L.Link, +n: Nat, +hn: Le(Sz.Word.size(L.Side.user(L.Link.side(l, w))), Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{})))), c: Ps.Covers(d), h: Ps.Small(d, l), hc: W.Counts(l),
  hr: Le(n, Sz.Row.most(L.Link.cap(l), Sz.Word.size(L.Side.user(L.Link.side(l, w))), Sz.turns(l)))) -> Ps.Fits(due(d, w), n):
  match d w c h:
    case Ps.Dues{+all, +one, +two, +cap} L.Who.one{} Tuple{+c1, _} h1:
      fits.of(all, one, cap, l, L.Who.one{}, n, c1, allows(all, one, cap, l, Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{}))), hn, c1, h1), hc, hr)
    case Ps.Dues{+all, +one, +two, +cap} L.Who.two{} Tuple{+c1, Tuple{c2, _}} h1:
      fits.of(all, two, cap, l, L.Who.two{}, n, c2, allows(all, one, cap, l, Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.two{}))), hn, c1, h1), hc, hr)
    case Ps.Dues{+all, +one, +two, +cap} L.Who.out{} Tuple{+c1, Tuple{c2, _}} h1:
      fits.of(all, two, cap, l, L.Who.out{}, n, c2, allows(all, one, cap, l, Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.out{}))), hn, c1, h1), hc, hr)
