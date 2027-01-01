# All lanes of x2, from the laws of one lane
# ==========================================
#
# THE JOIN. Turns.law of ./lanes_x2_down.bend asks for each dispatch what its lanes need. Here it follows from one list of open laws (All): for the start of a lane, for its end, for each way to begin, for the way back, for a lane that
# takes its task up again and for each kind of turn, one law on the next state and one law on the touches, and the law on the word of the first lane.
#
# A law is a function, and a function can be used once. So All comes as often as it is asked for (Gen). When each law of All is a closed def, Gen is a loop that writes them down.

import Base
import ./lanes_lane.bend as L
import ./lanes_lane_proof.bend as Lj
import ./lanes_close.bend as Cl
import ./lanes_end_law.bend as Ed
import ./lanes_main.bend as M
import ./lanes_null_agree.bend as Ag
import ./lanes_null_kept.bend as Ke
import ./lanes_null_lands.bend as Nl
import ./lanes_stay_deal.bend as De
import ./lanes_stay_dispatch.bend as Sd
import ./lanes_stay_kind.bend as Ki
import ./lanes_stay_lane.bend as Sl
import ./lanes_stay_laws.bend as Ws
import ./lanes_stay_mine.bend as Mi
import ./lanes_stay_one.bend as So
import ./lanes_stay_places.bend as Pl
import ./lanes_stay_cells.bend as Cc
import ./lanes_stay_ways.bend as Wy
import ./lanes_x2.bend as X
import ./lanes_x2_down.bend as Dn
import ./lanes_x2_laws.bend as Lw
import ./lanes_x2_turns.bend as Xt
import ../../../../Compiler/Flow/impl.bend as Fl

# The laws
# --------

# the deal of the start: who has which words
def Of() -> So.Rel():
  De.Of(Pl.Rel())

def Way.both(+q: L.Way) -> Type:
  Wy.Way.at(q) & Mi.Decide.touch(Of(), q)

def Kind.both(+q: L.Deed) -> Type:
  Ki.Kind.law(q) & Mi.Turn.touch(Of(), q)

def Ways() -> Type:
  @+q: L.Way -> Way.both(q)

def Kinds() -> Type:
  @+q: L.Deed -> Kind.both(q)

def Sames() -> Type:
  Mi.Same.law(Of()) & Mi.Same.law(Of())

def All() -> Type:
  (Wy.Start.law() & Mi.Start.touch(Of())) & (Mi.End.touch(Of()) & (Ways() & ((Wy.Back.at() & Mi.Back.touch(Of())) & ((Wy.Resume.at() & Mi.Resume.touch(Of())) & (Kinds() & Sames())))))

def Copies(n: Nat, -A: Type) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      A & Copies(p, A)

# enough for the kinds of one pass
def Row() -> Type:
  Copies(27n, All())

def Rows() -> Type:
  @+n: Nat -> Copies(n, Row())

# what the laws of one lane take
def Lane() -> Type:
  Rows() & (Rows() & (Rows() & (All() & All())))

# PREMISE, for all: the laws, as often as the lanes need them
def Gen() -> Type:
  @+n: Nat -> Copies(n, Lane())

# One of them
# -----------

def fst(-A: Type, -B: Type, p: A & B) -> A:
  match p:
    case Tuple{a, _}:
      a

def snd(-A: Type, -B: Type, p: A & B) -> B:
  match p:
    case Tuple{_, b}:
      b

def way.rule(w: Ways()) -> @+q: L.Way -> Wy.Way.at(q):
  +q => fst(Wy.Way.at(q), Mi.Decide.touch(Of(), q), w(q))

def way.touch(w: Ways()) -> @+q: L.Way -> Mi.Decide.touch(Of(), q):
  +q => snd(Wy.Way.at(q), Mi.Decide.touch(Of(), q), w(q))

def start.rule(a: All()) -> Wy.Start.law():
  match a:
    case Tuple{Tuple{r, _}, _}:
      r

def ways.of(a: All()) -> Ways():
  match a:
    case Tuple{_, Tuple{_, Tuple{w, _}}}:
      w

def back.rule(a: All()) -> Wy.Back.at():
  match a:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{r, _}, _}}}}:
      r

def resume.rule(a: All()) -> Wy.Resume.at():
  match a:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{r, _}, _}}}}}:
      r

def kind.rule(+q: L.Deed, a: All()) -> Ki.Kind.law(q):
  match a:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{k, _}}}}}}:
      fst(Ki.Kind.law(q), Mi.Turn.touch(Of(), q), k(q))

# The next state
# --------------

def turn(+q: L.Deed, a: All()) -> L.Turn.law(q):
  Ki.turn(q, kind.rule(q, a))

def way(+q: L.Way, a: All()) -> L.Decide.law(q):
  Wy.decide(q, way.rule(ways.of(a), q))

def turn.laws(r: Row()) -> L.Turn.laws():
  match r:
    case Tuple{a0, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, Tuple{a8, Tuple{a9, Tuple{a10, Tuple{a11, Tuple{a12, Tuple{a13, Tuple{a14, Tuple{a15, Tuple{a16, Tuple{a17, Tuple{a18, Tuple{a19, Tuple{a20, Tuple{a21, Tuple{a22, Tuple{a23, Tuple{a24, Tuple{a25, Tuple{a26, _}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      (turn(L.Deed.fails{}, a0), (turn(L.Deed.plain{}, a1), (turn(L.Deed.arrays{}, a2), (turn(L.Deed.bulk{}, a3), (turn(L.Deed.pushes{}, a4), (turn(L.Deed.asks{}, a5), (turn(L.Deed.again{}, a6), (turn(L.Deed.returns{}, a7), (turn(L.Deed.inner{}, a8), (turn(L.Deed.collected{}, a9), (turn(L.Deed.last{}, a10), (turn(L.Deed.calls{}, a11), (turn(L.Deed.notes{}, a12), (turn(L.Deed.skips{}, a13), (turn(L.Deed.joins{}, a14), (turn(L.Deed.says{}, a15), (turn(L.Deed.adopts{}, a16), (turn(L.Deed.pops{}, a17), (turn(L.Deed.gets{}, a18), (turn(L.Deed.leaves{}, a19), (turn(L.Deed.parks{}, a20), (turn(L.Deed.beside{}, a21), (turn(L.Deed.learns{}, a22), (turn(L.Deed.lates{}, a23), (turn(L.Deed.halts{}, a24), (turn(L.Deed.wants{}, a25), turn(L.Deed.shows{}, a26)))))))))))))))))))))))))))

def turn.copies(n: Nat, rs: Copies(n, Row())) -> L.Turn.copies(n):
  match n rs:
    case 0n _:
      Unit{}
    case 1n+p Tuple{r, rs}:
      (turn.laws(r), turn.copies(p, rs))

def next.laws(+k: Nat, rs: Copies(2n+k, Row())) -> Lj.Laws(k):
  match rs:
    case Tuple{Tuple{s, Tuple{b, Tuple{r, Tuple{w0, Tuple{w1, Tuple{w2, Tuple{w3, Tuple{w4, Tuple{w5, Tuple{w6, _}}}}}}}}}}, rs}:
      (Wy.start(start.rule(s)), (Ed.end.law(), ((way(L.Way.owner{}, w0), (way(L.Way.away{}, w1), (way(L.Way.enters{}, w2), (way(L.Way.leaves{}, w3), (way(L.Way.ended{}, w4), (way(L.Way.works{}, w5), way(L.Way.idle{}, w6))))))), (Wy.back(back.rule(b)), (Wy.resume(resume.rule(r)), turn.copies(1n+k, rs))))))

# LEMMA. Lane.law of ./lanes_lane.bend
def lane(g: Rows()) -> L.Lane.law():
  Lj.lane(+k => next.laws(k, g(2n+k)))

# The touches
# -----------

def start.tools(a: All()) -> Wy.Start.law() & Mi.Start.touch(Of()) & Mi.Same.law(Of()):
  match a:
    case Tuple{Tuple{r, t}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{m, _}}}}}}}:
      (r, (t, m))

def end.tools(a: All()) -> L.End.law() & Mi.End.touch(Of()):
  match a:
    case Tuple{_, Tuple{t, _}}:
      (Ed.end.law(), t)

def way.join(+q: L.Way, w: Way.both(q), m: Sames()) -> Wy.Way.at(q) & Mi.Decide.touch(Of(), q) & (Mi.Same.law(Of()) & Mi.Same.law(Of())):
  match w:
    case Tuple{r, t}:
      (r, (t, m))

def way.tools(+q: L.Way, a: All()) -> Wy.Way.at(q) & Mi.Decide.touch(Of(), q) & (Mi.Same.law(Of()) & Mi.Same.law(Of())):
  match a:
    case Tuple{_, Tuple{_, Tuple{w, Tuple{_, Tuple{_, Tuple{_, m}}}}}}:
      way.join(q, w(q), m)

def back.tools(a: All()) -> Wy.Back.at() & Mi.Back.touch(Of()) & Mi.Same.law(Of()):
  match a:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{r, t}, Tuple{_, Tuple{_, Tuple{m, _}}}}}}}:
      (r, (t, m))

def resume.tools(a: All()) -> Wy.Resume.at() & Mi.Resume.touch(Of()) & Mi.Same.law(Of()):
  match a:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{r, t}, Tuple{_, Tuple{m, _}}}}}}}:
      (r, (t, m))

def kind.join(+q: L.Deed, k: Kind.both(q), m: Mi.Same.law(Of())) -> Ki.Kind.law(q) & Mi.Turn.touch(Of(), q) & Mi.Same.law(Of()):
  match k:
    case Tuple{r, t}:
      (r, (t, m))

def kind.tools(+q: L.Deed, a: All()) -> Ki.Kind.law(q) & Mi.Turn.touch(Of(), q) & Mi.Same.law(Of()):
  match a:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{k, Tuple{m, _}}}}}}}:
      kind.join(q, k(q), m)

def first(r: Row()) -> All():
  match r:
    case Tuple{a, _}:
      a

def turn.tools(n: Nat, rs: Copies(n, Row())) -> Ws.Turn.tools(n, Of()):
  match n rs:
    case 0n _:
      Unit{}
    case 1n+p Tuple{r, rs}:
      (+q => kind.tools(q, first(r)), turn.tools(p, rs))

def stay.tools(+k: Nat, rs: Copies(2n+k, Row())) -> Ws.Tools(k, Of()):
  match rs:
    case Tuple{Tuple{s, Tuple{e, Tuple{w, Tuple{b, Tuple{r, _}}}}}, rs}:
      (start.tools(s), (end.tools(e), (+q => way.tools(q, w), (back.tools(b), (resume.tools(r), turn.tools(1n+k, rs))))))

# LEMMA. One.law of ./lanes_stay_lane.bend
def stays(g: Rows()) -> Sl.One.law(Ws.Seen(Of())):
  Sl.lane(Ws.Mine(Of()), Ws.Asks(Of()), Ws.Seen(Of()), +k => Ws.laws(k, Of(), stay.tools(k, g(2n+k))))

# What the lanes before leave
# ---------------------------

def kept(a: All()) -> Ag.Kept.law(Of()):
  match a:
    case Tuple{Tuple{_, t}, Tuple{e, Tuple{w, Tuple{_, Tuple{_, Tuple{_, m}}}}}}:
      Ke.kept(Pl.Rel(), t, way.touch(w), Nl.land(Pl.Rel(), e), m)

def kepts(l: Nat, rs: Copies(l, Row())) -> Ag.Kepts(l, Of()):
  match l rs:
    case 0n _:
      Unit{}
    case 1n+p Tuple{r, rs}:
      (kept(first(r)), kepts(p, rs))

# The lanes of a dispatch
# -----------------------

# LEMMA
def one(h: Lane()) -> Sd.One(Of()):
  match h:
    case Tuple{g1, Tuple{g2, Tuple{g3, Tuple{a1, a2}}}}:
      (stays(g1), (lane(g2), (start.rule(a1), (way.rule(ways.of(a2)), +l => kepts(l, g3(l))))))

def rights(k: Nat, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Lw.Legal(z, s)) -> Sl.Rights(k, X.Turn.of(z, s, r, e, w)):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      ((Xt.one(z, s, r, e, w, l), Xt.one(z, s, r, e, w, l)), rights(p, z, s, r, e, w, l))

def ones(n: Nat, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Lw.Legal(z, s), hs: Copies(n, Lane())) -> Sd.Ones(n, X.Turn.of(z, s, r, e, w), d, Of()):
  match n hs:
    case 0n _:
      Unit{}
    case 1n+p Tuple{h, hs}:
      ((one(h), (Xt.rights(3n+M.Disp.k(d), z, s, r, e, w, l), (Xt.one(z, s, r, e, w, l), rights(3n+M.Disp.k(d), z, s, r, e, w, l)))), ones(p, z, s, r, e, w, d, l, hs))

def outs(n: Nat) -> So.Outs(n, Of()):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (De.out(Pl.Rel()), outs(p))

# LAW: Turns.law of ./lanes_x2_down.bend
def turns(g: Gen()) -> Dn.Turns.law(Of()):
  +z => +s => +r => +e => +w => +d => +l =>
    (ones(M.Turn.w(X.Turn.of(z, s, r, e, w)), z, s, r, e, w, d, l, g(M.Turn.w(X.Turn.of(z, s, r, e, w)))),
      ((Xt.rests(Nat.sub(M.Disp.n(d), M.Turn.w(X.Turn.of(z, s, r, e, w)))), (Xt.rests(Nat.sub(M.Disp.n(d), M.Turn.w(X.Turn.of(z, s, r, e, w)))), outs(Nat.sub(M.Disp.n(d), M.Turn.w(X.Turn.of(z, s, r, e, w)))))),
        (Cc.deal(), Cl.close())))
