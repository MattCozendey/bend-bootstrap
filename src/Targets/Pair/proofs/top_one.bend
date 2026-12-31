# The coordinator takes in main: lost, an end, a message with its offers
# ======================================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/bind.bend as Bi
import ../control.bend as C
import ../instances.bend as I
import ../link.bend as L
import ../nest.bend as N
import ../read.bend as Rd
import ../role.bend as Ro
import ../top.bend as To
import ./link/message.bend as Me
import ./top_text.bend as X
import ./top_exact.bend as Ex
import ./top_mem.bend as M
import ./top_heap.bend as He
import ./top_facts.bend as Fa
import ./top_flags.bend as F
import ./top_tells.bend as Te
import ./top_moves.bend as Mo
import ./top_packet.bend as Pa
import ./top_heard.bend as Hd
import ./top_host.bend as Ho
import ./top_loop.bend as Lo
import ./top_nest.bend as Ne
import ./top_rel.bend as Re
import ./top_go.bend as Go
import ./top_out.bend as Ou
import ./top_sim.bend as Si
import ./top_turn.bend as Tu
import ./top_help.bend as Hp
import ./top_main.bend as Ma

# The link between two messages
# -----------------------------

def asked(l: L.Link) -> L.Us():
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, xs, _, _}: xs

def taken.next(l: L.Link, -ps: List<&2, L.Who>, calm: {asked(l) == Nil{} : L.Us()}) -> {L.Link.taken(L.Link.next(l, ps), L.Who.one{}) == L.Link.with_places(L.Link.taken(l, L.Who.one{}), ps) : L.Link}:
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +qs, +ask, +xs, +loose, +gone}:
      %Equal.sym(L.Us(), xs, Nil{}, calm) : {L.Link{main, cap, slots, names, shapes, calls, L.Side.rests(L.Side.with_runs(one, False{}), L.Wait.none{}, Tr.Tree.none{}, Nil{}), two, out, ps, ask, Nil{}, loose, List.append(&2, U32, _, gone)}
        == L.Link{main, cap, slots, names, shapes, calls, L.Side.rests(L.Side.with_runs(one, False{}), L.Wait.none{}, Tr.Tree.none{}, Nil{}), two, out, ps, ask, _, loose, gone} : L.Link}
      {==}

def side.next(l: L.Link, -ps: List<&2, L.Who>) -> {L.Link.side(L.Link.next(l, ps), L.Who.one{}) == L.Link.side(l, L.Who.one{}) : L.Side}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def side.taken(l: L.Link) -> {L.Link.side(L.Link.taken(l, L.Who.one{}), L.Who.two{}) == L.Link.side(l, L.Who.two{}) : L.Side}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def with_places(l: L.Link, ps: List<&2, L.Who>) -> Te.G(l, L.Link.with_places(l, ps), ps):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

# The places of the offers
# ------------------------

# how many calls of the message go to the helper
def Offers(ns: List<&2, Ro.Note>, is_dead: Bool, yes: Bool) -> Nat:
  match is_dead yes:
    case False{} True{}: Te.forks(ns)
    case _ _: 0n

def Tell.places(t: Maybe<&2, Ro.Tell>, is_dead: Bool, yes: Bool) -> Nat:
  match t:
    case Some{Ro.Tell{_, ns, _}}: Offers(ns, is_dead, yes)
    case None{}: 0n

def Pulse.places(p: H.Pulse<I.X>, is_dead: Bool, yes: Bool) -> Nat:
  match p:
    case H.Pulse.reply{_, bs}: Tell.places(Rd.Tell.read(bs), is_dead, yes)
    case H.Pulse.end{_, _}: 0n

def forks.twos(ns: List<&2, Ro.Note>) -> {To.Notes.forks(ns) == Fa.twos(Te.forks(ns)) : List<&2, L.Who>}:
  match ns:
    case Nil{}: {==}
    case Con{Ro.Note.fork{_, _, _}, +rest}: Equal.cong(List<&2, L.Who>, List<&2, L.Who>, z => Con{L.Who.two{}, z}, To.Notes.forks(rest), Fa.twos(Te.forks(rest)), forks.twos(rest))
    case Con{Ro.Note.ready{_, _}, +rest}: forks.twos(rest)
    case Con{Ro.Note.none{_}, +rest}: forks.twos(rest)
    case Con{Ro.Note.drop{_}, +rest}: forks.twos(rest)

def rest.twos(k: Nat) -> {Te.rest(k, Fa.twos(k)) == Nil{} : List<&2, L.Who>}:
  match k:
    case 0n: {==}
    case 1n+m: rest.twos(m)

def rest.offers(+ns: List<&2, Ro.Note>, is_dead: Bool, yes: Bool) -> {Te.rest(Te.forks(ns), Fa.twos(Offers(ns, is_dead, yes))) == Nil{} : List<&2, L.Who>}:
  match is_dead yes:
    case False{} True{}: rest.twos(Te.forks(ns))
    case False{} False{}: Te.rest.nil(Te.forks(ns))
    case True{} _: Te.rest.nil(Te.forks(ns))

def own(ns: List<&2, Ro.Note>, h: Fa.Notes.are_own(L.Who.one{}, ns)) -> Te.Own(ns):
  match ns:
    case Nil{}: Unit{}
    case Con{Ro.Note.fork{Some{_}, _, _}, _}: h
    case Con{Ro.Note.fork{None{}, _, _}, +rest}: own(rest, h)
    case Con{Ro.Note.ready{_, _}, +rest}: own(rest, h)
    case Con{Ro.Note.none{_}, +rest}: own(rest, h)
    case Con{Ro.Note.drop{_}, +rest}: own(rest, h)

def yes.places(yes: Bool, +ns: List<&2, Ro.Note>) -> {To.Top.places(yes, To.Notes.forks(ns)) == Fa.twos(Offers(ns, False{}, yes)) : List<&2, L.Who>}:
  match yes:
    case True{}: forks.twos(ns)
    case False{}: {==}

def none.places(is_dead: Bool, yes: Bool, +ns: List<&2, Ro.Note>, h: {To.Notes.forks(ns) == Nil{} : List<&2, L.Who>}) -> {Nil{} == Fa.twos(Offers(ns, is_dead, yes)) : List<&2, L.Who>}:
  match is_dead yes:
    case False{} True{}: Equal.trans(List<&2, L.Who>, Nil{}, To.Notes.forks(ns), Fa.twos(Te.forks(ns)), Equal.sym(List<&2, L.Who>, To.Notes.forks(ns), Nil{}, h), forks.twos(ns))
    case False{} False{}: {==}
    case True{} _: {==}

# the run s is r, or r after a decision
def Same(r: Ho.Run, s: Ho.Run) -> Data:
  +r = r
  Si.Alt<{s == r : Ho.Run}, {s == Ho.Run.next(r) : Ho.Run}>

def same.rs(+r: Ho.Run, +s: Ho.Run, h: Same(r, s)) -> {Si.Run.rs(s) == Si.Run.rs(r) : Si.Bytes()}:
  match h:
    case Si.Alt.cut{e}: Equal.cong(Ho.Run, Si.Bytes(), q => Si.Run.rs(q), s, r, e)
    case Si.Alt.live{e}: Equal.trans(Si.Bytes(), Si.Run.rs(s), Si.Run.rs(Ho.Run.next(r)), Si.Run.rs(r), Equal.cong(Ho.Run, Si.Bytes(), q => Si.Run.rs(q), s, Ho.Run.next(r), e), Tu.next.rs(r))

def same.needs(+r: Ho.Run, +s: Ho.Run, +k: Nat, h: Same(r, s), le: Si.NLe(Si.Needs(r, 1n), k)) -> Si.NLe(Si.Needs(s, 1n), k):
  match h:
    case Si.Alt.cut{e}:
      %Equal.sym(Ho.Run, s, r, e) : Si.NLe(Si.Needs(_, 1n), k)
      le
    case Si.Alt.live{e}:
      %Equal.sym(Ho.Run, s, Ho.Run.next(r), e) : Si.NLe(Si.Needs(_, 1n), k)
      Ma.needs.past(r, k, le)

def look.act(+l: L.Link, +ps: List<&2, L.Who>, +x: N.Heap<H.Range>, +rev: Hd.Ps(), +ns: List<&2, Ro.Note>, +e: Ro.Last, +q: Maybe<&2, L.Body>) -> To.Act():
  To.Top.look(L.Link.told(L.Link.with_places(l, ps), L.Who.one{}, rev, ns, e, q), x)

# LEMMA: the host decides once for all calls of the message
def offer(ws: List<&2, L.Who>, is_dead: Bool, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +l: L.Link, +x: N.Heap<H.Range>, +x2: N.Heap<H.Range>, +rev: Hd.Ps(), +ns: List<&2, Ro.Note>, +e: Ro.Last, +q: Maybe<&2, L.Body>, -G: Lo.Fin -> Data, zero: Go.Zero(gg, G, r),
  +ew: {To.Notes.forks(ns) == ws : List<&2, L.Who>},
  go: @+j: Nat -> Go.Le(j, n) -> @+s: Ho.Run -> Same(r, s) -> Go.Goal(gg, uu, j, f, s, t, m, G, a, b, look.act(l, Fa.twos(Offers(ns, is_dead, Ho.Run.yes(r))), x2, rev, ns, e, q))) ->
  Go.Goal(gg, 1n+uu, n, f, r, t, m, G, a, b, To.Top.offer(ws, is_dead, To.Heard{x2, rev, ns, e, q}, l, x)):
  match ws is_dead:
    case Nil{} +dead:
      %Equal.sym(List<&2, L.Who>, Nil{}, Fa.twos(Offers(ns, dead, Ho.Run.yes(r))), none.places(dead, Ho.Run.yes(r), ns, ew)) : Go.Goal(gg, 1n+uu, n, f, r, t, m, G, a, b, look.act(l, _, x2, rev, ns, e, q))
      d => go(n)(K.le.refl(n))(r)(Si.Alt.cut{{==}})(Go.w.less(gg, uu, n, d))
    case Con{+w, +rest} True{}: d => go(n)(K.le.refl(n))(r)(Si.Alt.cut{{==}})(Go.w.less(gg, uu, n, d))
    case Con{+w, +rest} False{}:
      +d => Go.one(n, gg, uu, f, r, t, m, a, b, To.Top{To.At.offers{To.Heard{x2, rev, ns, e, q}}, l, x}, H.Request.decision{0n, H.Decision.choice{}}, Ho.Run.next(r), t, m, a, b, H.Answer.bit{Ho.Run.yes(r)}, G, zero,
        Ho.decision(f, r, t, m, a, b, H.Decision.choice{}), Unit{}, d,
        +j => lt => (%Equal.sym(List<&2, L.Who>, To.Top.places(Ho.Run.yes(r), To.Notes.forks(ns)), Fa.twos(Offers(ns, False{}, Ho.Run.yes(r))), yes.places(Ho.Run.yes(r), ns)) :
            Go.Goal(gg, uu, j, f, Ho.Run.next(r), t, m, G, a, b, look.act(l, _, x2, rev, ns, e, q));
          go(j)(K.lt.weak(j, n, lt))(Ho.Run.next(r))(Si.Alt.live{{==}})))

# The message of main
# -------------------

def Dead(l: L.Link) -> Bool:
  L.Side.is_dead(L.Link.side(L.Link.taken(l, L.Who.one{}), L.Who.two{}))

def MH() -> Data:
  Maybe<&2, To.Heard>

def one.act(+l: L.Link, +x: N.Heap<H.Range>, +head: T.Bytes(), +ps: List<&2, H.Part>, +x2: N.Heap<H.Range>, +rev: Hd.Ps(), +ns: List<&2, Ro.Note>, +e: Ro.Last, +q: Maybe<&2, L.Body>,
  read: {To.Heard.read(head, ps, x) == Some{To.Heard{x2, rev, ns, e, q}} : MH()}) ->
  {To.Top.taken(L.Who.one{}, H.Answer.output{head, ps}, l, x) == To.Top.offer(To.Notes.forks(ns), L.Side.is_dead(L.Link.side(l, L.Who.two{})), To.Heard{x2, rev, ns, e, q}, l, x) : To.Act()}:
  %Equal.sym(MH(), To.Heard.read(head, ps, x), Some{To.Heard{x2, rev, ns, e, q}}, read) :
    {To.Top.heard(_, L.Who.one{}, l, x) == To.Top.offer(To.Notes.forks(ns), L.Side.is_dead(L.Link.side(l, L.Who.two{})), To.Heard{x2, rev, ns, e, q}, l, x) : To.Act()}
  {==}

def takes.same(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +k: Nat, +r: Ho.Run, +s: Ho.Run, +y: Ne.Y, e: Same(r, s), h: Si.Takes(f, v, gg, k, s, y)) -> Si.Takes(f, v, gg, k, r, y):
  match e:
    case Si.Alt.cut{+e}:
      %e : Si.Takes(f, v, gg, k, _, y)
      h
    case Si.Alt.live{+e}: Tu.takes.next(f, v, gg, k, r, y, (%e : Si.Takes(f, v, gg, k, _, y); h))

# the link after the message, from the link before it
def told.link(+l: L.Link, +k: Nat, +rev: Hd.Ps(), +ns: List<&2, Ro.Note>, +e: Ro.Last, +q: Maybe<&2, L.Body>, calm: {asked(l) == Nil{} : L.Us()}) ->
  {L.Link.told(L.Link.with_places(L.Link.taken(l, L.Who.one{}), Fa.twos(k)), L.Who.one{}, rev, ns, Hd.last.of(e), q) == L.Link.told(L.Link.taken(L.Link.next(l, Fa.twos(k)), L.Who.one{}), L.Who.one{}, rev, ns, e, q) : L.Link}:
  +p: L.Link = L.Link.with_places(L.Link.taken(l, L.Who.one{}), Fa.twos(k))
  +n: L.Link = L.Link.taken(L.Link.next(l, Fa.twos(k)), L.Who.one{})
  Equal.trans(L.Link, L.Link.told(p, L.Who.one{}, rev, ns, Hd.last.of(e), q), L.Link.told(p, L.Who.one{}, rev, ns, e, q), L.Link.told(n, L.Who.one{}, rev, ns, e, q),
    Hp.last.same(e, L.Who.one{}, L.Link.notes(ns, L.Who.one{}, L.Link.parts(rev, L.Who.one{}, p)), q),
    Equal.cong(L.Link, L.Link, z => L.Link.told(z, L.Who.one{}, rev, ns, e, q), p, n, Equal.sym(L.Link, n, p, taken.next(l, Fa.twos(k), calm))))

def told.flags(+l: L.Link, +is_dead: Bool, +yes: Bool, +rev: Hd.Ps(), +ns: List<&2, Ro.Note>, +e: Ro.Last, +q: Maybe<&2, L.Body>, calm: {asked(l) == Nil{} : L.Us()}, +places: Te.Ps(l, Nil{}), +flag: {Re.flag(l, L.Who.one{}) == Go.run.flag() : F.Flag}, own: Te.Own(ns)) ->
  Re.P(l, L.Link.told(L.Link.taken(L.Link.next(l, Fa.twos(Offers(ns, is_dead, yes))), L.Who.one{}), L.Who.one{}, rev, ns, e, q), L.Who.one{}, Hp.idle.flag()):
  +zs: List<&2, L.Who> = Fa.twos(Offers(ns, is_dead, yes))
  +k: L.Link = L.Link.taken(l, L.Who.one{})
  +p: L.Link = L.Link.with_places(k, zs)
  +u: L.Link = L.Link.told(p, L.Who.one{}, rev, ns, e, q)
  +a: Re.P(l, k, L.Who.one{}, Hp.idle.flag()) = Hp.taken.flags(l, L.Who.one{}, flag)
  +pk: Te.Ps(k, Nil{}) = Re.p.places(l, k, L.Who.one{}, Hp.idle.flag(), Nil{}, a, places)
  +g: Te.G(k, p, zs) = with_places(k, zs)
  +h: Te.G(k, u, Te.rest(Te.forks(ns), zs)) = Te.g.tr(k, p, u, zs, Te.rest(Te.forks(ns), zs), g, Te.told(p, L.Who.one{}, rev, ns, e, q, zs, Te.ps.of(k, p, zs, g), own))
  +j: Te.G(k, u, Nil{}) = (%rest.offers(ns, is_dead, yes) : Te.G(k, u, _); h)
  %Equal.sym(L.Link, L.Link.taken(L.Link.next(l, zs), L.Who.one{}), p, taken.next(l, zs, calm)) : Re.P(l, L.Link.told(_, L.Who.one{}, rev, ns, e, q), L.Who.one{}, Hp.idle.flag())
  K.trans3(F.Flags, F.flags(u), Te.with_flags(F.flags(k), Nil{}), F.flags(k), Mo.put(F.flags(l), L.Who.one{}, Hp.idle.flag()), j, Equal.sym(F.Flags, F.flags(k), Te.with_flags(F.flags(k), Nil{}), Te.g.same(k, Nil{}, pk)), a)

# the look at the helper, with another list of decisions
def looked(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +s: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +y: Ne.Y, +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(r, 1n), k), +n0: Nat, +lt: {Nat.is_lt(n, n0) == True{} : Bool},
  +l: L.Link, +e: Same(r, s), el: {l == Ne.link(y) : L.Link}, below: Si.Below(~Ctx, ~F, n0), +rel: Re.Rel(y, t, m, x, a, b), keeps: F(c)(Si.Run.rs(r))(Ne.both(y, Nil{}))) ->
  Go.Goal(gg, 3n+uu, n, f, s, t, m, +v => Si.Takes(f, v, gg, k, r, y), a, b, To.Top.look(l, x)):
  %Equal.sym(L.Link, l, Ne.link(y), el) : Go.Goal(gg, 3n+uu, n, f, s, t, m, +v => Si.Takes(f, v, gg, k, r, y), a, b, To.Top.look(_, x))
  d => takes.same(f, Go.run(n, f, s, t, m, a, b, To.Top.look(Ne.link(y), x)), gg, k, r, s, y, e,
    Ma.look(~Ctx, ~F, ~facts, n, gg, uu, f, s, t, m, x, a, b, y, c, k, same.needs(r, s, k, e, le), n0, lt, below, rel, (%Equal.sym(Si.Bytes(), Si.Run.rs(s), Si.Run.rs(r), same.rs(r, s, e)) : F(c)(_)(Ne.both(y, Nil{})); keeps))(d))

def takes.zero(+gg: Nat, +f: Ho.Fix, +k: Nat, +y: Ne.Y, r: Ho.Run) -> Go.Zero(gg, v => Si.Takes(f, v, gg, k, Ho.Run.next(r), y), r):
  match r:
    case Ho.Run{Nil{}, +rs, +seen}: Ma.takes.zero(gg, f, k, y, Ho.Run{Nil{}, rs, seen})
    case Ho.Run{Con{_, +fate}, +rs, +seen}: Ma.takes.zero(gg, f, k, y, Ho.Run{fate, rs, seen})

def one.said(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +b: Ho.Act, +y0: I.X,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +yy: I.X, +w: Ro.Tell, +i: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), i),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, Ho.Act.runs{y0, H.Pulse.reply{yy, Ro.Tell.bytes(w)}}, b), +no: {Ho.Run.yes(r) == False{} : Bool}, +flag: {Re.flag(l, L.Who.one{}) == Go.run.flag() : F.Flag}, +places: Te.Ps(l, Nil{}),
  +calm: {asked(l) == Nil{} : L.Us()}, +own: Te.Own(Hd.Tell.ns(w)),
  keeps: F(c)(Si.Run.rs(Ho.Run.next(r)))(Ne.both(Ne.told.one(Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Offers(Hd.Tell.ns(w), Dead(l), Ho.Run.yes(Ho.Run.next(r)))), yy, w), Nil{})), h: Hd.Told(Ho.rest(f, Ho.Run.next(r)), t, m, w, yy, 0n, x, z)) ->
  Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Si.Takes(f, v, gg, i, Ho.Run.next(r), Ne.told.one(Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Offers(Hd.Tell.ns(w), Dead(l), Ho.Run.yes(Ho.Run.next(r)))), yy, w)),
    Ho.Act.runs{y0, H.Pulse.reply{yy, Ro.Tell.bytes(w)}}, b, To.Top.take(L.Who.one{}, l, x)):
  match h:
    case Tuple{+t2, Tuple{+m2, Tuple{+ps, Tuple{+x2, M.P3{+pub, +read, +same}}}}}:
      +a: Ho.Act = Ho.Act.runs{y0, H.Pulse.reply{yy, Ro.Tell.bytes(w)}}
      +r1: Ho.Run = Ho.Run.next(r)
      +ns: List<&2, Ro.Note> = Hd.Tell.ns(w)
      +e: Ro.Last = Hd.Tell.last(w)
      +rev: Hd.Ps() = Ne.news(w, yy, z)
      +q: Maybe<&2, L.Body> = Ne.quest(w, yy, z)
      +lk: L.Link = L.Link.taken(l, L.Who.one{})
      +k: Nat = Offers(ns, Dead(l), Ho.Run.yes(r1))
      +y2: Ne.Y = Ne.told.one(Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, k), yy, w)
      +k2: L.Link = L.Link.told(L.Link.taken(L.Link.next(l, Fa.twos(k)), L.Who.one{}), L.Who.one{}, rev, ns, e, q)
      +rel2: Re.Rel(y2, t2, m2, x2, Ho.Act.idle{yy}, b) = Re.turn.one(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, k2, False{}, yy, Ne.more(w, yy, z), N.Entries.lend(Hd.Tell.es(w), la), Nil{}, t2, m2, x2, Ho.Act.idle{yy},
        told.flags(l, Dead(l), Ho.Run.yes(r1), rev, ns, e, q, calm, places, flag, own), same, Tuple{{==}, {==}}, rel)
      +d => Go.one(n, gg, 4n+uu, f, r, t, m, a, b, To.Top{To.At.takes{L.Who.one{}}, l, x}, H.Request.collect{0n}, r1, t2, m2, Ho.Act.idle{yy}, b, H.Answer.output{Pa.head(w), ps}, +v => Si.Takes(f, v, gg, i, r1, y2), takes.zero(gg, f, i, y2, r),
        Ho.said.one(f, r, t, m, b, y0, yy, w, t2, m2, ps, no, pub), Unit{}, d,
        +j => +lt => (%Equal.sym(To.Act(), To.Top.taken(L.Who.one{}, H.Answer.output{Pa.head(w), ps}, lk, x), To.Top.offer(To.Notes.forks(ns), Dead(l), To.Heard{x2, rev, ns, Hd.last.of(e), q}, lk, x), one.act(lk, x, Pa.head(w), ps, x2, rev, ns, Hd.last.of(e), q, read)) :
            Go.Goal(gg, 4n+uu, j, f, r1, t2, m2, +v => Si.Takes(f, v, gg, i, r1, y2), Ho.Act.idle{yy}, b, _);
          offer(To.Notes.forks(ns), Dead(l), j, gg, 3n+uu, f, r1, t2, m2, Ho.Act.idle{yy}, b, lk, x, x2, rev, ns, Hd.last.of(e), q, +v => Si.Takes(f, v, gg, i, r1, y2), Ma.takes.zero(gg, f, i, y2, r1), {==},
            +h => +lh => +s => +e1 => looked(~Ctx, ~F, ~facts, h, gg, uu, f, r1, s, t2, m2, x2, Ho.Act.idle{yy}, b, y2, c, i, le, n, K.le.lt.lt(h, j, n, lh, lt), L.Link.told(L.Link.with_places(lk, Fa.twos(k)), L.Who.one{}, rev, ns, Hd.last.of(e), q), e1,
              told.link(l, k, rev, ns, e, q, calm), below, rel2, keeps))))

# Main is lost, or comes to an end
# --------------------------------

# the loop ended with e of main, or its fuel ended before
def Over(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +e: Oc.Outcome, +qs: Si.Bytes()) -> Data:
  Si.Alt<Si.Cut(v, gg, 2n, qs), {v == Si.ended(f, e, qs) : Lo.Fin}>

def over.zero(+gg: Nat, +f: Ho.Fix, +e: Oc.Outcome, r: Ho.Run) -> Go.Zero(gg, v => Over(f, v, gg, e, Si.qs(Ho.Run.next(r))), r):
  match r:
    case Ho.Run{Nil{}, _, +seen}: Si.zero.if(Nat.is_le(gg, Go.Most()), v => Over(f, v, gg, e, List.reverse(&2, T.Bytes(), seen)), Lo.Fin{Oc.Outcome.not_done{}, List.reverse(&2, T.Bytes(), seen)}, e => Si.Alt.cut{Tuple{{==}, Si.room.two(gg, e)}})
    case Ho.Run{Con{_, _}, _, +seen}: Si.zero.if(Nat.is_le(gg, Go.Most()), v => Over(f, v, gg, e, List.reverse(&2, T.Bytes(), seen)), Lo.Fin{Oc.Outcome.not_done{}, List.reverse(&2, T.Bytes(), seen)}, e => Si.Alt.cut{Tuple{{==}, Si.room.two(gg, e)}})

def quits.any(b: Bool, -x: I.X) -> Ou.Quits(b, Ho.Act.ended{x}):
  match b:
    case True{}: Unit{}
    case False{}: Unit{}

# the coordinator goes back to the ordinary program
def one.old(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>, +y0: I.X, +b: Ho.Act, +l: L.Link, +yb: I.X, +run: Re.MX(), two: Re.Agree(Re.flag(l, L.Who.two{}), b, yb, run), same: He.Same(x, z, t, m),
  -G: Lo.Fin -> Data, +zero: Go.Zero(gg, G, r), h: G(Lo.Old(f, r))) ->
  Go.Goal(gg, 3n+uu, n, f, r, t, m, G, Ho.Act.ended{y0}, b, To.Top.replay(L.Link.taken(l, L.Who.one{}), x)):
  +k: L.Link = L.Link.taken(l, L.Who.one{})
  Ou.replay(n, gg, uu, f, r, t, m, x, Ho.Act.ended{y0}, b, k, z, quits.any(L.Side.runs(L.Link.side(k, L.Who.one{})), y0),
    (%Equal.sym(L.Side, L.Link.side(k, L.Who.two{}), L.Link.side(l, L.Who.two{}), side.taken(l)) : Ou.Quits(L.Side.runs(_), b); Ou.quits(l, L.Who.two{}, b, yb, run, two)), same, G, zero, h)

def old.is(f: Ho.Fix, r: Ho.Run) -> {Lo.Old(f, r) == Si.ended(f, Oc.Outcome.no_result{}, Si.qs(r)) : Lo.Fin}:
  match f r:
    case Ho.Fix{_, _, _, _} Ho.Run{_, _, _}: {==}

def one.lost(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>, +y0: I.X, +p: H.Pulse<I.X>, +b: Ho.Act, +l: L.Link, +yb: I.X, +run: Re.MX(), +two: Re.Agree(Re.flag(l, L.Who.two{}), b, yb, run), +same: He.Same(x, z, t, m),
  +yes: {Ho.Run.yes(r) == True{} : Bool}) ->
  Go.Goal(gg, 4n+uu, n, f, r, t, m, +v => Over(f, v, gg, Oc.Outcome.no_result{}, Si.qs(Ho.Run.next(r))), Ho.Act.runs{y0, p}, b, To.Top.take(L.Who.one{}, l, x)):
  +r1: Ho.Run = Ho.Run.next(r)
  +zero: Go.Zero(gg, v => Over(f, v, gg, Oc.Outcome.no_result{}, Si.qs(r1)), r) = over.zero(gg, f, Oc.Outcome.no_result{}, r)
  d => Go.one(n, gg, 3n+uu, f, r, t, m, Ho.Act.runs{y0, p}, b, To.Top{To.At.takes{L.Who.one{}}, l, x}, H.Request.collect{0n}, r1, t, m, Ho.Act.ended{y0}, b, H.Answer.lost{}, +v => Over(f, v, gg, Oc.Outcome.no_result{}, Si.qs(r1)), zero,
    Ho.lost.one(f, r, t, m, b, y0, p, yes), Unit{}, d,
    +j => lt => one.old(j, gg, uu, f, r1, t, m, x, z, y0, b, l, yb, run, two, same, +v => Over(f, v, gg, Oc.Outcome.no_result{}, Si.qs(r1)), Go.zero.next(gg, v => Over(f, v, gg, Oc.Outcome.no_result{}, Si.qs(r1)), r, zero), Si.Alt.live{old.is(f, r1)}))

def halts(f: Ho.Fix, r: Ho.Run, +n: Nat, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +bs: T.Bytes(), -qs: Si.Bytes()) ->
  {Go.run(n, f, r, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs), a, b, H.Action.done{H.Answer.halt{M.Issued.r(He.issued(t, bs))}}) == Si.ended(f, Oc.Outcome.halt{qs, bs}, Si.qs(r)) : Lo.Fin}:
  match f r:
    case Ho.Fix{+roles, +y, +i, +all} Ho.Run{+fate, +rs, +seen}:
      Lo.halted(Ho.rest(Ho.Fix{roles, y, i, all}, Ho.Run{fate, rs, seen}), M.Issued.t(He.issued(t, bs)), M.held(m, t, bs), Ho.ports(a, b), Ho.actors(a, b), M.Issued.r(He.issued(t, bs)), bs, n, M.grown.new(t, m, Ro.size(bs), bs, {==}))

def old.out_of_memory(f: Ho.Fix, r: Ho.Run) -> {Lo.Old(f, r) == Si.ended(f, Oc.Outcome.out_of_memory{}, Si.qs(r)) : Lo.Fin}:
  match f r:
    case Ho.Fix{_, _, _, _} Ho.Run{_, _, _}: {==}

def old.out_of_stack(f: Ho.Fix, r: Ho.Run) -> {Lo.Old(f, r) == Si.ended(f, Oc.Outcome.out_of_stack{}, Si.qs(r)) : Lo.Fin}:
  match f r:
    case Ho.Fix{_, _, _, _} Ho.Run{_, _, _}: {==}

def old.refused(f: Ho.Fix, r: Ho.Run) -> {Lo.Old(f, r) == Si.ended(f, Oc.Outcome.refused{}, Si.qs(r)) : Lo.Fin}:
  match f r:
    case Ho.Fix{_, _, _, _} Ho.Run{_, _, _}: {==}

def old.trap(f: Ho.Fix, r: Ho.Run) -> {Lo.Old(f, r) == Si.ended(f, Oc.Outcome.trap{}, Si.qs(r)) : Lo.Fin}:
  match f r:
    case Ho.Fix{_, _, _, _} Ho.Run{_, _, _}: {==}

def one.over(e: Oc.Outcome, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>, +y0: I.X, +b: Ho.Act, +l: L.Link, +yb: I.X, +run: Re.MX(), two: Re.Agree(Re.flag(l, L.Who.two{}), b, yb, run), same: He.Same(x, z, Ho.Ended.t(t, e), Ho.Ended.m(t, m, e)),
  goes: Lo.Goes(Ho.Ended.a(t, e)), +zero: Go.Zero(gg, v => Over(f, v, gg, e, Si.qs(r)), r)) ->
  Go.Goal(gg, 3n+uu, n, f, r, Ho.Ended.t(t, e), Ho.Ended.m(t, m, e), +v => Over(f, v, gg, e, Si.qs(r)), Ho.Act.ended{y0}, b, To.Top.taken(L.Who.one{}, Ho.Ended.a(t, e), L.Link.taken(l, L.Who.one{}), x)):
  match e:
    case Oc.Outcome.halt{+qs, +bs}: d => Si.Alt.live{halts(f, r, n, t, m, Ho.Act.ended{y0}, b, bs, qs)}
    case Oc.Outcome.yield{+qs}: Empty.absurd(Go.Goal(gg, 3n+uu, n, f, r, t, m, +v => Over(f, v, gg, Oc.Outcome.yield{qs}, Si.qs(r)), Ho.Act.ended{y0}, b, To.Top.taken(L.Who.one{}, H.Answer.unsupported{}, L.Link.taken(l, L.Who.one{}), x)), goes)
    case Oc.Outcome.unsupported{}: Empty.absurd(Go.Goal(gg, 3n+uu, n, f, r, t, m, +v => Over(f, v, gg, Oc.Outcome.unsupported{}, Si.qs(r)), Ho.Act.ended{y0}, b, To.Top.taken(L.Who.one{}, H.Answer.unsupported{}, L.Link.taken(l, L.Who.one{}), x)), goes)
    case Oc.Outcome.not_done{}: Empty.absurd(Go.Goal(gg, 3n+uu, n, f, r, t, m, +v => Over(f, v, gg, Oc.Outcome.not_done{}, Si.qs(r)), Ho.Act.ended{y0}, b, To.Top.taken(L.Who.one{}, H.Answer.not_done{}, L.Link.taken(l, L.Who.one{}), x)), goes)
    case Oc.Outcome.out_of_memory{}: one.old(n, gg, uu, f, r, t, m, x, z, y0, b, l, yb, run, two, same, +v => Over(f, v, gg, Oc.Outcome.out_of_memory{}, Si.qs(r)), zero, Si.Alt.live{old.out_of_memory(f, r)})
    case Oc.Outcome.out_of_stack{}: one.old(n, gg, uu, f, r, t, m, x, z, y0, b, l, yb, run, two, same, +v => Over(f, v, gg, Oc.Outcome.out_of_stack{}, Si.qs(r)), zero, Si.Alt.live{old.out_of_stack(f, r)})
    case Oc.Outcome.refused{}: one.old(n, gg, uu, f, r, t, m, x, z, y0, b, l, yb, run, two, same, +v => Over(f, v, gg, Oc.Outcome.refused{}, Si.qs(r)), zero, Si.Alt.live{old.refused(f, r)})
    case Oc.Outcome.trap{}: one.old(n, gg, uu, f, r, t, m, x, z, y0, b, l, yb, run, two, same, +v => Over(f, v, gg, Oc.Outcome.trap{}, Si.qs(r)), zero, Si.Alt.live{old.trap(f, r)})
    case Oc.Outcome.no_result{}: one.old(n, gg, uu, f, r, t, m, x, z, y0, b, l, yb, run, two, same, +v => Over(f, v, gg, Oc.Outcome.no_result{}, Si.qs(r)), zero, Si.Alt.live{old.is(f, r)})

def one.end(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>, +y0: I.X, +yy: I.X, +e: Oc.Outcome, alt: Si.Alt<Lo.Goes(Ho.Ended.a(t, e)), {e == Oc.Outcome.not_done{} : Oc.Outcome}>, +b: Ho.Act, +l: L.Link, +yb: I.X, +run: Re.MX(), +two: Re.Agree(Re.flag(l, L.Who.two{}), b, yb, run), +same: He.Same(x, z, t, m),
  +no: {Ho.Run.yes(r) == False{} : Bool}) ->
  Go.Goal(gg, 4n+uu, n, f, r, t, m, +v => Over(f, v, gg, e, Si.qs(Ho.Run.next(r))), Ho.Act.runs{y0, H.Pulse.end{yy, e}}, b, To.Top.take(L.Who.one{}, l, x)):
  match alt:
    case Si.Alt.live{+tired}:
      +a: Ho.Act = Ho.Act.runs{y0, H.Pulse.end{yy, e}}
      +r1: Ho.Run = Ho.Run.next(r)
      d => Go.stops(n, gg, 4n+uu, f, r, t, m, a, b, To.Top{To.At.takes{L.Who.one{}}, l, x}, H.Request.collect{0n}, r1, Ho.Ended.t(t, e), Ho.Ended.m(t, m, e), Ho.Act.ended{y0}, b, +v => Over(f, v, gg, e, Si.qs(r1)), over.zero(gg, f, e, r),
        (%Hp.ended.short(t, e, tired) : {Ho.does(Ho.host(f, r, t, m, a, b), H.Request.collect{0n}) == H.Response{Ho.host(f, r1, Ho.Ended.t(t, e), Ho.Ended.m(t, m, e), Ho.Act.ended{y0}, b), _} : Ho.Res()}; Ho.ended.one(f, r, t, m, b, y0, yy, e, no)), d,
        Si.Alt.live{(%Equal.sym(Oc.Outcome, e, Oc.Outcome.not_done{}, tired) : {Lo.Fin{Oc.Outcome.not_done{}, Si.qs(r1)} == Si.ended(f, _, Si.qs(r1)) : Lo.Fin}; Tu.short.ended(f, Si.qs(r1)))})
    case Si.Alt.cut{+goes}:
      +a: Ho.Act = Ho.Act.runs{y0, H.Pulse.end{yy, e}}
      +r1: Ho.Run = Ho.Run.next(r)
      +zero: Go.Zero(gg, v => Over(f, v, gg, e, Si.qs(r1)), r) = over.zero(gg, f, e, r)
      d => Go.one(n, gg, 3n+uu, f, r, t, m, a, b, To.Top{To.At.takes{L.Who.one{}}, l, x}, H.Request.collect{0n}, r1, Ho.Ended.t(t, e), Ho.Ended.m(t, m, e), Ho.Act.ended{y0}, b, Ho.Ended.a(t, e), +v => Over(f, v, gg, e, Si.qs(r1)), zero,
        Ho.ended.one(f, r, t, m, b, y0, yy, e, no), goes, d,
        +j => lt => one.over(e, j, gg, uu, f, r1, t, m, x, z, y0, b, l, yb, run, two, Tu.grown(e, x, z, t, m, same), goes, Go.zero.next(gg, v => Over(f, v, gg, e, Si.qs(r1)), r, zero)))

# Main, whatever it gives
# -----------------------

def Count(yes: Bool, p: H.Pulse<I.X>, is_dead: Bool, more: Bool) -> Nat:
  match yes:
    case True{}: 0n
    case False{}: Pulse.places(p, is_dead, more)

def tell.is(w: Ro.Tell, -is_dead: Bool, -yes: Bool) -> {Tell.places(Some{w}, is_dead, yes) == Offers(Hd.Tell.ns(w), is_dead, yes) : Nat}:
  match w:
    case Ro.Tell{_, _, _}: {==}

def main.next(l: L.Link, -ps: List<&2, L.Who>, h: Ne.Is.main(l)) -> Ne.Is.main(L.Link.next(l, ps)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: h

def rel.main(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  h: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b)) -> Ne.Is.main(l):
  match h:
    case Re.Rels{_, _, _, _, main, _}: main

def next.runs(+l: L.Link, -ps: List<&2, L.Who>, e: {L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool}) -> {L.Side.runs(L.Link.side(L.Link.next(l, ps), L.Who.one{})) == True{} : Bool}:
  %Equal.sym(L.Side, L.Link.side(L.Link.next(l, ps), L.Who.one{}), L.Link.side(l, L.Who.one{}), side.next(l, ps)) : {L.Side.runs(_) == True{} : Bool}
  e

# the pair y takes in main, and then some roles more, and speaks
def Firsts(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +r: Ho.Run, +is_lost: Bool, +y: Ne.Y) -> Data:
  M.Ex(List<&2, N.Take>, ts => K.P2(Si.NoTake(Si.Run.fate(r), ts), Si.Taking(f, v, gg, i, y, Si.Run.rs(r), Si.qs(r), Con{Ne.taker(L.Who.one{}, is_lost), ts})))

def firsts.over(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +r: Ho.Run, +is_lost: Bool, +y: Ne.Y, +y2: Ne.Y, +e: Oc.Outcome, s1: Tu.Stops(L.Who.one{}, is_lost, y, y2, e), s2: Tu.Stops(L.Who.one{}, is_lost, y, y2, e), s3: Tu.Stops(L.Who.one{}, is_lost, y, y2, e),
  h: Over(f, v, gg, e, Si.qs(r))) -> Firsts(f, v, gg, i, r, is_lost, y):
  match h:
    case Si.Alt.cut{c}: Tuple{Nil{}, Tuple{Si.fate.none(Si.Run.fate(r)), Si.Alt.cut{c}}}
    case Si.Alt.live{e1}: Tuple{Nil{}, Tuple{Si.fate.none(Si.Run.fate(r)), Tu.taking.end(f, v, gg, i, L.Who.one{}, is_lost, y, Si.Run.rs(r), Si.qs(r), y2, e, s1, s2, s3, e1)}}

def firsts.step(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +r: Ho.Run, +y: Ne.Y, +y2: Ne.Y, s1: Tu.Step(L.Who.one{}, False{}, y, y2), s2: Tu.Step(L.Who.one{}, False{}, y, y2), s3: Tu.Step(L.Who.one{}, False{}, y, y2),
  h: Si.Takes(f, v, gg, i, r, y2)) -> Firsts(f, v, gg, i, r, False{}, y):
  match h:
    case Tuple{+ts, Tuple{no, more}}: Tuple{ts, Tuple{no, Tu.taking.step(f, v, gg, i, L.Who.one{}, False{}, y, y2, Si.Run.rs(r), Si.qs(r), ts, s1, s2, s3, more)}}

def one.reply(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +b: Ho.Act, +y0: I.X,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +yy: I.X, +bs: T.Bytes(), +w: Ro.Tell, +i: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), i),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, Ho.Act.runs{y0, H.Pulse.reply{yy, bs}}, b), +ey: {Ho.Run.yes(r) == False{} : Bool}, +ep: {Re.ran(L.Who.one{}, ya, ra) == Some{H.Pulse.reply{yy, bs}} : Re.MX()},
  +runs: {L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool}, +places: Te.Ps(l, Nil{}), +flag: {Re.flag(l, L.Who.one{}) == Go.run.flag() : F.Flag}, +calm: {asked(l) == Nil{} : L.Us()},
  fair: {bs == Ro.Tell.bytes(w) : T.Bytes()} & (Fa.Tell.is_there(yy, w) & Fa.Notes.are_own(L.Who.one{}, Hd.Tell.ns(w))),
  keeps: Fa.Took.keeps(F(c)(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Pulse.places(H.Pulse.reply{yy, bs}, Dead(l), Ho.Run.yes(Ho.Run.next(r)))), Nil{}), L.Who.one{}, False{}))) ->
  Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Firsts(f, v, gg, i, Ho.Run.next(r), False{}, Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Pulse.places(H.Pulse.reply{yy, bs}, Dead(l), Ho.Run.yes(Ho.Run.next(r))))),
    Ho.Act.runs{y0, H.Pulse.reply{yy, bs}}, b, To.Top.take(L.Who.one{}, l, x)):
  (+eb, more) = fair
  (there, own1) = more
  +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
  +p: H.Pulse<I.X> = H.Pulse.reply{yy, Ro.Tell.bytes(w)}
  +r1: Ho.Run = Ho.Run.next(r)
  +rs: Si.Bytes() = Si.Run.rs(r1)
  +k: Nat = Offers(Hd.Tell.ns(w), Dead(l), Ho.Run.yes(r1))
  +yq: Ne.Y = Ne.quiet(y, k)
  +y2: Ne.Y = Ne.told.one(yq, yy, w)
  +ek: {Pulse.places(H.Pulse.reply{yy, bs}, Dead(l), Ho.Run.yes(r1)) == k : Nat} =
    (%Equal.sym(T.Bytes(), bs, Ro.Tell.bytes(w), eb) : {Tell.places(Rd.Tell.read(_), Dead(l), Ho.Run.yes(r1)) == k : Nat};
     %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(Ro.Tell.bytes(w)), Some{w}, Me.tell.back(w)) : {Tell.places(_, Dead(l), Ho.Run.yes(r1)) == k : Nat};
     tell.is(w, Dead(l), Ho.Run.yes(r1)))
  +ep2: {Re.ran(L.Who.one{}, ya, ra) == Some{p} : Re.MX()} = (%eb : {Re.ran(L.Who.one{}, ya, ra) == Some{H.Pulse.reply{yy, _}} : Re.MX()}; ep)
  +rel2: Re.Rel(y, t, m, x, Ho.Act.runs{y0, p}, b) = (%eb : Re.Rel(y, t, m, x, Ho.Act.runs{y0, H.Pulse.reply{yy, _}}, b); rel)
  %Equal.sym(Nat, Pulse.places(H.Pulse.reply{yy, bs}, Dead(l), Ho.Run.yes(r1)), k, ek) : Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Firsts(f, v, gg, i, r1, False{}, Ne.quiet(y, _)), Ho.Act.runs{y0, H.Pulse.reply{yy, bs}}, b, To.Top.take(L.Who.one{}, l, x))
  %Equal.sym(T.Bytes(), bs, Ro.Tell.bytes(w), eb) : Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Firsts(f, v, gg, i, r1, False{}, yq), Ho.Act.runs{y0, H.Pulse.reply{yy, _}}, b, To.Top.take(L.Who.one{}, l, x))
  +v: Lo.Fin = Go.run(n, f, r, t, m, Ho.Act.runs{y0, p}, b, To.Top.take(L.Who.one{}, l, x))
  +ru: {L.Side.runs(L.Link.side(L.Link.next(l, Fa.twos(k)), L.Who.one{})) == True{} : Bool} = next.runs(l, Fa.twos(k), runs)
  d => firsts.step(f, v, gg, i, r1, yq, y2, +ts => +cs => next => Ne.run.one(yq, cs, q => Ne.takes(ts, q, next), yy, w, ru, ep2), +ts => +cs => next => Ne.run.one(yq, cs, q => Ne.takes(ts, q, next), yy, w, ru, ep2), +ts => +cs => next => Ne.run.one(yq, cs, q => Ne.takes(ts, q, next), yy, w, ru, ep2),
    one.said(~Ctx, ~F, ~facts, n, gg, uu, f, r, t, m, x, b, y0, ya, yb, l, z, la, ra, lb, rb, c, yy, w, i, le, below, rel2, ey, flag, places, calm, own(Hd.Tell.ns(w), own1),
      Tu.kept(F(c)(rs), L.Who.one{}, False{}, yq, y2, Ne.run.one(yq, Nil{}, Tu.stop(), yy, w, ru, ep2), (%ek : Fa.Took.keeps(F(c)(rs), Fa.take(Ne.both(Ne.quiet(y, _), Nil{}), L.Who.one{}, False{})); keeps)),
      Hd.told(Ho.rest(f, r1), t, m, w, yy, 0n, x, z, Ho.copies(f, r1, L.Who.one{}), there, Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, Ho.Act.runs{y0, p}, b, rel2)))(d))

def own.tell(w: Ro.Tell, h: Fa.Tell.is_own(L.Who.one{}, w)) -> Fa.Notes.are_own(L.Who.one{}, Hd.Tell.ns(w)):
  match w:
    case Ro.Tell{_, _, _}: h

def owned(-A: Type, -B: Type, +w: Ro.Tell, h: A & (B & Fa.Tell.is_own(L.Who.one{}, w))) -> A & (B & Fa.Notes.are_own(L.Who.one{}, Hd.Tell.ns(w))):
  (a, more) = h
  (b, o) = more
  (a, (b, own.tell(w, o)))

# LEMMA
def one.at(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), yes: Bool, p: H.Pulse<I.X>, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +b: Ho.Act, +y0: I.X,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +i: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), i),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, Ho.Act.runs{y0, p}, b), +ey: {Ho.Run.yes(r) == yes : Bool}, +ep: {Re.ran(L.Who.one{}, ya, ra) == Some{p} : Re.MX()},
  +runs: {L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool}, +places: Te.Ps(l, Nil{}), +flag: {Re.flag(l, L.Who.one{}) == Go.run.flag() : F.Flag}, +calm: {asked(l) == Nil{} : L.Us()}, fair: Fa.Pulse.is_fair(L.Who.one{}, Some{p}),
  keeps: Fa.Took.keeps(F(c)(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Count(yes, p, Dead(l), Ho.Run.yes(Ho.Run.next(r)))), Nil{}), L.Who.one{}, yes))) ->
  Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Firsts(f, v, gg, i, Ho.Run.next(r), yes, Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Count(yes, p, Dead(l), Ho.Run.yes(Ho.Run.next(r))))), Ho.Act.runs{y0, p}, b, To.Top.take(L.Who.one{}, l, x)):
  match yes p:
    case True{} +p:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +a: Ho.Act = Ho.Act.runs{y0, p}
      +yq: Ne.Y = Ne.quiet(y, 0n)
      +r1: Ho.Run = Ho.Run.next(r)
      +v: Lo.Fin = Go.run(n, f, r, t, m, a, b, To.Top.take(L.Who.one{}, l, x))
      +main: Ne.Is.main(L.Link.next(l, Nil{})) = main.next(l, Nil{}, rel.main(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel))
      d => firsts.over(f, v, gg, i, r1, True{}, yq, yq, Oc.Outcome.no_result{}, next => Ne.lost.one(yq, Nil{}, next, main), next => Ne.lost.one(yq, Nil{}, next, main), next => Ne.lost.one(yq, Nil{}, next, main),
        one.lost(n, gg, uu, f, r, t, m, x, z, y0, p, b, l, yb, Re.ran(L.Who.two{}, yb, rb), Go.rel.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel), Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel), ey)(Go.w.less(gg, 4n+uu, n, d)))
    case False{} H.Pulse.end{+yy, +e}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +a: Ho.Act = Ho.Act.runs{y0, H.Pulse.end{yy, e}}
      +yq: Ne.Y = Ne.quiet(y, 0n)
      +r1: Ho.Run = Ho.Run.next(r)
      +v: Lo.Fin = Go.run(n, f, r, t, m, a, b, To.Top.take(L.Who.one{}, l, x))
      +main: Ne.Is.main(L.Link.next(l, Nil{})) = main.next(l, Nil{}, rel.main(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel))
      +ru: {L.Side.runs(L.Link.side(L.Link.next(l, Nil{}), L.Who.one{})) == True{} : Bool} = next.runs(l, Nil{}, runs)
      d => firsts.over(f, v, gg, i, r1, False{}, yq, Ne.over.one(yq, yy), e, next => Ne.end.one(yq, Nil{}, next, yy, e, main, ru, ep), next => Ne.end.one(yq, Nil{}, next, yy, e, main, ru, ep), next => Ne.end.one(yq, Nil{}, next, yy, e, main, ru, ep),
        one.end(n, gg, uu, f, r, t, m, x, z, y0, yy, e, Tu.end.alt(t, e, fair), b, l, yb, Re.ran(L.Who.two{}, yb, rb), Go.rel.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel), Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel), ey)(Go.w.less(gg, 4n+uu, n, d)))
    case False{} H.Pulse.reply{+yy, +bs}:
      (+w, more) = fair
      one.reply(~Ctx, ~F, ~facts, n, gg, uu, f, r, t, m, x, b, y0, ya, yb, l, z, la, ra, lb, rb, c, yy, bs, w, i, le, below, rel, ey, ep, runs, places, flag, calm, owned({bs == Ro.Tell.bytes(w) : T.Bytes()}, Fa.Tell.is_there(yy, w), w, more), keeps)

def use.one.at(yes: Bool, p: H.Pulse<I.X>, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +b: Ho.Act, +y0: I.X,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +i: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), i),
  below: Si.Below(~Unit, ~Si.use.F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, Ho.Act.runs{y0, p}, b), +ey: {Ho.Run.yes(r) == yes : Bool}, +ep: {Re.ran(L.Who.one{}, ya, ra) == Some{p} : Re.MX()},
  +runs: {L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool}, +places: Te.Ps(l, Nil{}), +flag: {Re.flag(l, L.Who.one{}) == Go.run.flag() : F.Flag}, +calm: {asked(l) == Nil{} : L.Us()}, fair: Fa.Pulse.is_fair(L.Who.one{}, Some{p}),
  keeps: Fa.Took.keeps(Si.use.F(Unit{})(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Count(yes, p, Dead(l), Ho.Run.yes(Ho.Run.next(r)))), Nil{}), L.Who.one{}, yes))) ->
  Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Firsts(f, v, gg, i, Ho.Run.next(r), yes, Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Count(yes, p, Dead(l), Ho.Run.yes(Ho.Run.next(r))))), Ho.Act.runs{y0, p}, b, To.Top.take(L.Who.one{}, l, x)):
  one.at(~Unit, ~Si.use.F, ~Ma.use.facts, yes, p, n, gg, uu, f, r, t, m, x, b, y0, ya, yb, l, z, la, ra, lb, rb, Unit{}, i, le, below, rel, ey, ep, runs, places, flag, calm, fair, keeps)
