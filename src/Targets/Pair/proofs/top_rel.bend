# The coordinator with its host, and the pair of nest.bend: when they are at the same point
# =========================================================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../control.bend as C
import ../instances.bend as I
import ../link.bend as L
import ../nest.bend as N
import ../role.bend as Ro
import ../top.bend as To
import ./top_text.bend as X
import ./top_mem.bend as M
import ./top_heap.bend as He
import ./top_facts.bend as Fa
import ./top_row.bend as Rw
import ./top_heard.bend as Hd
import ./top_flags.bend as F
import ./top_tells.bend as Te
import ./top_moves.bend as Mo
import ./top_host.bend as Ho
import ./top_nest.bend as Ne

def MX() -> Data:
  Maybe<&2, H.Pulse<I.X>>

# the slot is what the link says. x: the role of the pair, run: its step
def Agree(+f: F.Flag, a: Ho.Act, +x: I.X, +run: MX()) -> Data:
  match a:
    case Ho.Act.idle{+y}: K.P2({f == F.Flag{False{}, False{}} : F.Flag}, {y == x : I.X})
    case Ho.Act.runs{_, +p}: K.P2({f == F.Flag{True{}, False{}} : F.Flag}, {run == Some{p} : MX()})
    case Ho.Act.ended{_}: Empty
    case Ho.Act.gone{}: {f == F.Flag{False{}, True{}} : F.Flag}

def ran(w: L.Who, x: I.X, row: T.Bytes()) -> MX():
  I.step(Fa.live(w), False{}, x, row)

def flag(l: L.Link, w: L.Who) -> F.Flag:
  Mo.at(F.flags(l), w)

type Rels<-A: Data, -B: Data, -C: Data, -D: Data, -E: Data, -G: Data> is Data:
  Rels{same: A, one: B, two: C, places: D, main: E, lives: G}

# THE RELATION. x: the heap of the coordinator, t, m: the table and the memory of the host, a, b: its slots
def Rel(y: Ne.Y, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act) -> Data:
  match y:
    case Ne.Y{+ya, +yb, +l, +z, _, +ra, _, +rb}:
      Rels<He.Same(x, z, t, m), Agree(flag(l, L.Who.one{}), a, ya, ran(L.Who.one{}, ya, ra)), Agree(flag(l, L.Who.two{}), b, yb, ran(L.Who.two{}, yb, rb)),
        Te.Ps(l, Nil{}), Ne.Is.main(l), {Mo.Flag.dead(flag(l, L.Who.one{})) == False{} : Bool}>

# with another link that has the same flags
def move(y: Ne.Y, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +l: L.Link, e: F.E(Ne.link(y), l), h: Rel(y, t, m, x, a, b)) -> Rel(Ne.with_link(y, l), t, m, x, a, b):
  match y:
    case Ne.Y{+ya, +yb, +k, +z, _, +ra, _, +rb}:
      %Equal.sym(F.Flags, F.flags(l), F.flags(k), e) :
        Rels<He.Same(x, z, t, m), Agree(Mo.at(_, L.Who.one{}), a, ya, ran(L.Who.one{}, ya, ra)), Agree(Mo.at(_, L.Who.two{}), b, yb, ran(L.Who.two{}, yb, rb)),
          {Te.places(_) == Nil{} : List<&2, L.Who>}, {Ne.Flags.main(_) == True{} : Bool}, {Mo.Flag.dead(Mo.at(_, L.Who.one{})) == False{} : Bool}>
      h

# The flags after a change of one side
# ------------------------------------

def put.same(p: F.Flags, w: L.Who, -f: F.Flag) -> {Mo.at(Mo.put(p, w, f), w) == f : F.Flag}:
  match p w:
    case F.Flags{_, _, _, _, _} L.Who.one{}: {==}
    case F.Flags{_, _, _, _, _} L.Who.two{}: {==}
    case F.Flags{_, _, _, _, _} L.Who.out{}: {==}

def put.one(p: F.Flags, -f: F.Flag) -> {Mo.at(Mo.put(p, L.Who.two{}, f), L.Who.one{}) == Mo.at(p, L.Who.one{}) : F.Flag}:
  match p:
    case F.Flags{_, _, _, _, _}: {==}

def put.two(p: F.Flags, -f: F.Flag) -> {Mo.at(Mo.put(p, L.Who.one{}, f), L.Who.two{}) == Mo.at(p, L.Who.two{}) : F.Flag}:
  match p:
    case F.Flags{_, _, _, _, _}: {==}

def put.places(p: F.Flags, w: L.Who, -f: F.Flag) -> {Te.places(Mo.put(p, w, f)) == Te.places(p) : List<&2, L.Who>}:
  match p w:
    case F.Flags{_, _, _, _, _} L.Who.one{}: {==}
    case F.Flags{_, _, _, _, _} L.Who.two{}: {==}
    case F.Flags{_, _, _, _, _} L.Who.out{}: {==}

# what m has when the side w of l has the new flag f
def P(-l: L.Link, -m: L.Link, -w: L.Who, -f: F.Flag) -> Data:
  {F.flags(m) == Mo.put(F.flags(l), w, f) : F.Flags}

def p.same(+l: L.Link, -m: L.Link, +w: L.Who, -f: F.Flag, e: P(l, m, w, f)) -> {flag(m, w) == f : F.Flag}:
  Equal.trans(F.Flag, Mo.at(F.flags(m), w), Mo.at(Mo.put(F.flags(l), w, f), w), f, Equal.cong(F.Flags, F.Flag, z => Mo.at(z, w), F.flags(m), Mo.put(F.flags(l), w, f), e), put.same(F.flags(l), w, f))

def p.one(+l: L.Link, -m: L.Link, -f: F.Flag, e: P(l, m, L.Who.two{}, f)) -> {flag(m, L.Who.one{}) == flag(l, L.Who.one{}) : F.Flag}:
  Equal.trans(F.Flag, Mo.at(F.flags(m), L.Who.one{}), Mo.at(Mo.put(F.flags(l), L.Who.two{}, f), L.Who.one{}), Mo.at(F.flags(l), L.Who.one{}), Equal.cong(F.Flags, F.Flag, z => Mo.at(z, L.Who.one{}), F.flags(m), Mo.put(F.flags(l), L.Who.two{}, f), e), put.one(F.flags(l), f))

def p.two(+l: L.Link, -m: L.Link, -f: F.Flag, e: P(l, m, L.Who.one{}, f)) -> {flag(m, L.Who.two{}) == flag(l, L.Who.two{}) : F.Flag}:
  Equal.trans(F.Flag, Mo.at(F.flags(m), L.Who.two{}), Mo.at(Mo.put(F.flags(l), L.Who.one{}, f), L.Who.two{}), Mo.at(F.flags(l), L.Who.two{}), Equal.cong(F.Flags, F.Flag, z => Mo.at(z, L.Who.two{}), F.flags(m), Mo.put(F.flags(l), L.Who.one{}, f), e), put.two(F.flags(l), f))

def p.places(+l: L.Link, -m: L.Link, +w: L.Who, -f: F.Flag, -ps: List<&2, L.Who>, e: P(l, m, w, f), h: Te.Ps(l, ps)) -> Te.Ps(m, ps):
  K.trans3(List<&2, L.Who>, Te.places(F.flags(m)), Te.places(Mo.put(F.flags(l), w, f)), Te.places(F.flags(l)), ps, Equal.cong(F.Flags, List<&2, L.Who>, z => Te.places(z), F.flags(m), Mo.put(F.flags(l), w, f), e), put.places(F.flags(l), w, f), h)

def p.main(+l: L.Link, -m: L.Link, +w: L.Who, -f: F.Flag, e: P(l, m, w, f), h: Ne.Is.main(l)) -> Ne.Is.main(m):
  K.trans3(Bool, Ne.Flags.main(F.flags(m)), Ne.Flags.main(Mo.put(F.flags(l), w, f)), Ne.Flags.main(F.flags(l)), True{}, Equal.cong(F.Flags, Bool, z => Ne.Flags.main(z), F.flags(m), Mo.put(F.flags(l), w, f), e), Ne.put.main(F.flags(l), w, f), h)

def agree.as(-f: F.Flag, -g: F.Flag, -a: Ho.Act, -x: I.X, -run: MX(), e: {g == f : F.Flag}, h: Agree(f, a, x, run)) -> Agree(g, a, x, run):
  %Equal.sym(F.Flag, g, f, e) : Agree(_, a, x, run)
  h

# LEMMA: the helper changes. yb, rb: the helper of the pair and its row, z: the heap, b: the slot
def turn.two(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +k: L.Link, +f: F.Flag, +yb2: I.X, +z2: N.Heap<T.Bytes()>, +lb2: List<&2, Ro.Spot>, +rb2: T.Bytes(), +t2: C.Table, +m2: M.Mem(), +x2: N.Heap<H.Range>, +b2: Ho.Act,
  +e: P(l, k, L.Who.two{}, f), same: He.Same(x2, z2, t2, m2), new: Agree(f, b2, yb2, ran(L.Who.two{}, yb2, rb2)), h: Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b)) -> Rel(Ne.Y{ya, yb2, k, z2, la, ra, lb2, rb2}, t2, m2, x2, a, b2):
  match h:
    case Rels{_, one, _, places, main, lives}:
      Rels{same, agree.as(flag(l, L.Who.one{}), flag(k, L.Who.one{}), a, ya, ran(L.Who.one{}, ya, ra), p.one(l, k, f, e), one), agree.as(f, flag(k, L.Who.two{}), b2, yb2, ran(L.Who.two{}, yb2, rb2), p.same(l, k, L.Who.two{}, f, e), new),
        p.places(l, k, L.Who.two{}, f, Nil{}, e, places), p.main(l, k, L.Who.two{}, f, e, main), (%Equal.sym(F.Flag, flag(k, L.Who.one{}), flag(l, L.Who.one{}), p.one(l, k, f, e)) : {Mo.Flag.dead(_) == False{} : Bool}; lives)}

# LEMMA: main changes
def turn.one(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +k: L.Link, +r: Bool, +ya2: I.X, +z2: N.Heap<T.Bytes()>, +la2: List<&2, Ro.Spot>, +ra2: T.Bytes(), +t2: C.Table, +m2: M.Mem(), +x2: N.Heap<H.Range>, +a2: Ho.Act,
  +e: P(l, k, L.Who.one{}, F.Flag{r, False{}}), same: He.Same(x2, z2, t2, m2), new: Agree(F.Flag{r, False{}}, a2, ya2, ran(L.Who.one{}, ya2, ra2)), h: Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b)) -> Rel(Ne.Y{ya2, yb, k, z2, la2, ra2, lb, rb}, t2, m2, x2, a2, b):
  match h:
    case Rels{_, _, two, places, main, _}:
      +f: F.Flag = F.Flag{r, False{}}
      Rels{same, agree.as(f, flag(k, L.Who.one{}), a2, ya2, ran(L.Who.one{}, ya2, ra2), p.same(l, k, L.Who.one{}, f, e), new), agree.as(flag(l, L.Who.two{}), flag(k, L.Who.two{}), b, yb, ran(L.Who.two{}, yb, rb), p.two(l, k, f, e), two),
        p.places(l, k, L.Who.one{}, f, Nil{}, e, places), p.main(l, k, L.Who.one{}, f, e, main), (%Equal.sym(F.Flag, flag(k, L.Who.one{}), f, p.same(l, k, L.Who.one{}, f, e)) : {Mo.Flag.dead(_) == False{} : Bool}; {==})}

# What a slot is, from what the link says
# ---------------------------------------

def flag.no(-G: Type, -a: Bool, -b: Bool, -c: Bool, -d: Bool, +h: {F.Flag{a, b} == F.Flag{c, d} : F.Flag}, no: {a == c : Bool} -> {b == d : Bool} -> G) -> G:
  no(Equal.cong(F.Flag, Bool, z => Mo.Flag.runs(z), F.Flag{a, b}, F.Flag{c, d}, h))(Equal.cong(F.Flag, Bool, z => Mo.Flag.dead(z), F.Flag{a, b}, F.Flag{c, d}, h))

# a role that is idle
def idle(a: Ho.Act, +f: F.Flag, +x: I.X, +run: MX(), e: {f == F.Flag{False{}, False{}} : F.Flag}, h: Agree(f, a, x, run)) -> {a == Ho.Act.idle{x} : Ho.Act}:
  match a h:
    case Ho.Act.idle{+y} Tuple{_, s}: Equal.cong(I.X, Ho.Act, z => Ho.Act.idle{z}, y, x, s)
    case Ho.Act.runs{+y, +p} Tuple{g, _}: flag.no({Ho.Act.runs{y, p} == Ho.Act.idle{x} : Ho.Act}, True{}, False{}, False{}, False{}, Equal.trans(F.Flag, F.Flag{True{}, False{}}, f, F.Flag{False{}, False{}}, Equal.sym(F.Flag, f, F.Flag{True{}, False{}}, g), e), u => v => K.ft({Ho.Act.runs{y, p} == Ho.Act.idle{x} : Ho.Act}, u))
    case Ho.Act.ended{+y} no: Empty.absurd({Ho.Act.ended{y} == Ho.Act.idle{x} : Ho.Act}, no)
    case Ho.Act.gone{} g: flag.no({Ho.Act.gone{} == Ho.Act.idle{x} : Ho.Act}, False{}, True{}, False{}, False{}, Equal.trans(F.Flag, F.Flag{False{}, True{}}, f, F.Flag{False{}, False{}}, Equal.sym(F.Flag, f, F.Flag{False{}, True{}}, g), e), u => v => K.ft({Ho.Act.gone{} == Ho.Act.idle{x} : Ho.Act}, v))

# a role that runs
def Going(a: Ho.Act, +run: MX()) -> Data:
  +a = a
  M.Ex(I.X, y => M.Ex(H.Pulse<I.X>, p => K.P2({a == Ho.Act.runs{y, p} : Ho.Act}, {run == Some{p} : MX()})))

def runs.no(-G: Type, -f: F.Flag, -d: Bool, e: {Mo.Flag.runs(f) == True{} : Bool}, g: {f == F.Flag{False{}, d} : F.Flag}) -> G:
  K.ff(G, (%e : {False{} == _ : Bool}; Equal.sym(Bool, Mo.Flag.runs(f), False{}, Equal.cong(F.Flag, Bool, z => Mo.Flag.runs(z), f, F.Flag{False{}, d}, g))))

def going(a: Ho.Act, +f: F.Flag, +x: I.X, +run: MX(), e: {Mo.Flag.runs(f) == True{} : Bool}, h: Agree(f, a, x, run)) -> Going(a, run):
  match a h:
    case Ho.Act.runs{+y, +p} Tuple{_, s}: Tuple{y, Tuple{p, Tuple{{==}, s}}}
    case Ho.Act.idle{+y} Tuple{g, _}: runs.no(Going(Ho.Act.idle{y}, run), f, False{}, e, g)
    case Ho.Act.ended{+y} no: Empty.absurd(Going(Ho.Act.ended{y}, run), no)
    case Ho.Act.gone{} g: runs.no(Going(Ho.Act.gone{}, run), f, True{}, e, g)

# a role that does not run can be stopped
def still(a: Ho.Act, +f: F.Flag, +x: I.X, +run: MX(), e: {Mo.Flag.runs(f) == False{} : Bool}, h: Agree(f, a, x, run)) -> Ho.Act.still(a):
  match a h:
    case Ho.Act.idle{_} _: Unit{}
    case Ho.Act.ended{_} _: Unit{}
    case Ho.Act.gone{} _: Unit{}
    case Ho.Act.runs{+y, +p} Tuple{g, _}: K.ft(Empty, (%e : {True{} == _ : Bool}; Equal.sym(Bool, Mo.Flag.runs(f), True{}, Equal.cong(F.Flag, Bool, z => Mo.Flag.runs(z), f, F.Flag{True{}, False{}}, g))))

# a step that starts is fine
def some.get(-A: Data, m: Maybe<&2, A>, h: {Maybe.is_some(&2, A, m) == True{} : Bool}) -> M.Ex(A, p => {m == Some{p} : Maybe<&2, A>}):
  match m:
    case Some{+p}: Tuple{p, {==}}
    case None{}: K.ff(M.Ex(A, p => {None{} == Some{p} : Maybe<&2, A>}), h)
