# A machine that does what another one does is as right as that one
# =================================================================
#
# X is the machine of a target, and Y a simpler one. rel says that a state of X stands for a state of Y. When each step of X is that
# of Y (Steps), and X has the bytes that Y has (Reads), then a role that is right on Y is right on X.
# LEMMA goes.map: this. LEMMA goes.quits: a machine that gives up in its first step is right, whatever Y does.
#
# X may give up where Y goes on, and with no bound on the fuel it may come short. Y may be driven with other fuel: fx is the fuel that a step
# of X must have when the role is due, and fy that of Y. Y looks
# at no memory of others, so it is driven with nothing to protect. Both give and take with Never: each side gets copies.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Session/impl.bend as Sn
import ../../target.bend as T
import ../../outcome.bend as Oc
import ../../reach.bend as R
import ../../../Pair/Model/host.bend as H
import ../../../Pair/partner.bend as Pa
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro

# One step
# --------

# an end that is right for any role at any time
def Outcome.gives_up(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.halt{_, _}: False{}
    case Oc.Outcome.yield{_}: False{}
    case Oc.Outcome.out_of_memory{}: True{}
    case Oc.Outcome.out_of_stack{}: True{}
    case Oc.Outcome.refused{}: True{}
    case Oc.Outcome.no_result{}: True{}
    case Oc.Outcome.unsupported{}: False{}
    case Oc.Outcome.trap{}: True{}
    case Oc.Outcome.not_done{}: False{}

# it gives up, or its fuel was too short, which it may be when the role is not due
def Quits(due: Bool, +o: Oc.Outcome) -> Data:
  Gc.Alt({Outcome.gives_up(o) == True{} : Bool}, Gc.And({o == Oc.Outcome.not_done{} : Oc.Outcome}, {due == False{} : Bool}))

# Y comes short although the role is due. A right role never does, so then nothing is asked of X
def Late(due: Bool, o: Oc.Outcome) -> Data:
  Gc.And({due == True{} : Bool}, {o == Oc.Outcome.not_done{} : Oc.Outcome})

# the step of X stands for that of Y. rel: whether two states do
def Pulse.same(-X: Data, -Y: Data, rel: X -> Y -> Data, due: Bool, y: Maybe<&2, H.Pulse<Y>>, x: Maybe<&2, H.Pulse<X>>) -> Data:
  match y x:
    case None{} _: Unit
    case Some{H.Pulse.end{_, o}} Some{H.Pulse.end{_, +e}}: Gc.Alt(Late(due, o), Gc.Alt({e == o : Oc.Outcome}, Quits(due, e)))
    case Some{H.Pulse.end{_, o}} Some{H.Pulse.reply{_, _}}: Late(due, o)
    case Some{H.Pulse.end{_, o}} None{}: Late(due, o)
    case Some{H.Pulse.reply{b, bs}} Some{H.Pulse.reply{a, cs}}: Gc.And({cs == bs : T.Bytes()}, rel(a)(b))
    case Some{H.Pulse.reply{_, _}} Some{H.Pulse.end{_, +e}}: Quits(due, e)
    case Some{H.Pulse.reply{_, _}} None{}: Empty

def Live.none() -> H.Live:
  H.Live{0n, Tr.Tree.none{}, Tr.Tree.none{}}

# long: how many bytes a row has at most when the role is due. rel: whether a state of X stands for a state of Y, for due, fx, fy and long
def Steps(~X: Data, ~Y: Data, ~rel: Bool -> Nat -> Nat -> Nat -> X -> Y -> Data, ~drive_x: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~drive_y: H.Live -> Bool -> Nat -> Y -> T.Bytes() -> Maybe<&2, H.Pulse<Y>>) -> Type:
  @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(due)(fx)(fy)(long)(x)(y) ->
    @+live: H.Live -> @+mapped: Bool -> Ro.Live.is_fair(live, Nil{}) -> {mapped == False{} : Bool} ->
    @+f: Nat -> @+bs: T.Bytes() -> @+most: Nat -> Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(bs)) ->
    Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(bs)) &
      Pulse.same(X, Y, a => b => rel(due)(fx)(fy)(long)(a)(b), due, drive_y(Live.none())(False{})(g)(y)(bs), drive_x(live)(mapped)(f)(x)(bs))>

def Reads(~X: Data, ~Y: Data, ~rel: Bool -> Nat -> Nat -> Nat -> X -> Y -> Data, ~read_x: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_y: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Type:
  @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(due)(fx)(fy)(long)(x)(y) ->
    @+a: Nat -> @+n: Nat -> @+bs: T.Bytes() -> {read_y(y)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} -> {read_x(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>}

# Nothing to protect
# ------------------

def none.safe(n: Nat) -> {(Nat.is_eq(n, 0n) || True{}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def none.fair(+lent: List<&2, Ro.Spot>) -> Ro.Live.is_fair(Live.none(), lent):
  +a => +n => h => none.safe(n)

# What a message says
# -------------------
#
# In all these k takes a talk that is right for Y to one that is right for X.

def ask.map(r: Ro.Run, main: Bool, t: Ro.Talk, bx: Maybe<&2, T.Bytes()>, by: Maybe<&2, T.Bytes()>, e: @+bs: T.Bytes() -> {by == Some{bs} : Maybe<&2, T.Bytes()>} -> {bx == Some{bs} : Maybe<&2, T.Bytes()>},
  -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Told.ask(r, main, t, by, p)) -> Ro.Told.ask(r, main, t, bx, q):
  match r t:
    case Ro.Run{_, +b, +i, +rs} Ro.Talk{+got, +sent, +lent, _, +open, +work, +rest, +asked}:
      (h1, h2) = h
      (+w, h3) = h2
      (+ns, h4) = h3
      (h5, h6) = h4
      (h7, h8) = h6
      (h1, (w, (ns, (e(w)(h5), (h7, k(Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, rest, List.append(&2, T.Bytes(), asked, [w])})(h8))))))

def wait.map(+ts: List<&2, U32>, t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Told.wait(ts, t, p)) -> Ro.Told.wait(ts, t, q):
  match t:
    case Ro.Talk{+got, +sent, +lent, _, +open, +work, +rest, +asked}:
      (h1, h2) = h
      (h1, k(Ro.Talk{got, sent, lent, Ro.Wait.any{Ro.Waits.of(ts, open)}, open, work, rest, asked})(h2))

def fork.map(+r: Ro.Run, main: Bool, +parent: Maybe<&2, U32>, +i: U32, +at: U32, t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Told.fork(r, main, parent, i, at, t, p)) -> Ro.Told.fork(r, main, parent, i, at, t, q):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      (h1, h2) = h
      (h3, h4) = h2
      (+o, h5) = h4
      (h6, h7) = h5
      (h8, h9) = h7
      (h1, (h3, (o, (h6, (h8, k(Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, i, Ro.Open{parent, o}), work, rest, asked})(h9))))))

def ready.map(+r: Ro.Run, +i: U32, +at: U32, t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Told.ready(r, i, at, t, p)) -> Ro.Told.ready(r, i, at, t, q):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      (+o, h1) = h
      (+v, h2) = h1
      (h3, h4) = h2
      (h5, h6) = h4
      (h7, h8) = h6
      (o, (v, (h3, (h5, (h7, k(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, i), Ro.Table.del(~Pa.Offer, work, i), rest, asked})(h8))))))

def none.map(+i: U32, t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Told.none(i, t, p)) -> Ro.Told.none(i, t, q):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      (h1, h2) = h
      (h1, k(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, i), Ro.Table.del(~Pa.Offer, work, i), rest, asked})(h2))

def drop.map(+i: U32, t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Told.drop(i, t, p)) -> Ro.Told.drop(i, t, q):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      (h1, h2) = h
      (h1, k(Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, i), work, rest, asked})(h2))

def note.map(n: Ro.Note, +r: Ro.Run, main: Bool, t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Note.is_right(n, r, main, t, p)) -> Ro.Note.is_right(n, r, main, t, q):
  match n:
    case Ro.Note.fork{+parent, +i, +at}: fork.map(r, main, parent, i, at, t, p, q, k, h)
    case Ro.Note.ready{+i, +at}: ready.map(r, i, at, t, p, q, k, h)
    case Ro.Note.none{+i}: none.map(i, t, p, q, k, h)
    case Ro.Note.drop{+i}: drop.map(i, t, p, q, k, h)

def notes.map(ns: List<&2, Ro.Note>, +r: Ro.Run, +main: Bool, t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Notes.are_right(ns, r, main, t, p)) -> Ro.Notes.are_right(ns, r, main, t, q):
  match ns:
    case Nil{}: k(t)(h)
    case Con{+n, +rest}:
      note.map(n, r, main, t, u => Ro.Notes.are_right(rest, r, main, u, p), u => Ro.Notes.are_right(rest, r, main, u, q), +v => g => notes.map(rest, r, main, v, p, q, k, g), h)

# The entries
# -----------

def add.of(+ns: B.Names, +b: Ro.Blocks(), +k: U32, +kids: List<&2, U32>, vs: Maybe<&2, List<&2, Fl.Val>>, by: Maybe<&2, T.Bytes()>, bx: Maybe<&2, T.Bytes()>, +c: Ro.Blocks(), e: @+bs: T.Bytes() -> {by == Some{bs} : Maybe<&2, T.Bytes()>} -> {bx == Some{bs} : Maybe<&2, T.Bytes()>},
  h: {Maybe.map(&2, B.Item, Ro.Blocks(), x => Ro.Table.put(~B.Item, b, k, x), Maybe.bind(&2, List<&2, Fl.Val>, B.Item, vs, us => Maybe.bind(&2, T.Bytes(), B.Item, by, body => B.Body.is(ns, us, body)))) == Some{c} : Maybe<&2, Ro.Blocks()>}) ->
  {Maybe.map(&2, B.Item, Ro.Blocks(), x => Ro.Table.put(~B.Item, b, k, x), Maybe.bind(&2, List<&2, Fl.Val>, B.Item, vs, us => Maybe.bind(&2, T.Bytes(), B.Item, bx, body => B.Body.is(ns, us, body)))) == Some{c} : Maybe<&2, Ro.Blocks()>}:
  match vs by:
    case None{} _: h
    case Some{+us} None{}: K.none.some(Ro.Blocks(), {Maybe.map(&2, B.Item, Ro.Blocks(), x => Ro.Table.put(~B.Item, b, k, x), Maybe.bind(&2, T.Bytes(), B.Item, bx, body => B.Body.is(ns, us, body))) == Some{c} : Maybe<&2, Ro.Blocks()>}, c, h)
    case Some{+us} Some{+bs}:
      %Equal.sym(Maybe<&2, T.Bytes()>, bx, Some{bs}, e(bs)({==})) : {Maybe.map(&2, B.Item, Ro.Blocks(), x => Ro.Table.put(~B.Item, b, k, x), Maybe.bind(&2, T.Bytes(), B.Item, _, body => B.Body.is(ns, us, body))) == Some{c} : Maybe<&2, Ro.Blocks()>}
      h

def entries.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, es: List<&2, Ro.Entry>, +ns: B.Names, +x: X) -> {Ro.Entries.read(~X, ~read, es, ns, x, None{}) == None{} : Maybe<&2, Ro.Sent>}:
  match es:
    case Nil{}: {==}
    case Con{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _}: {==}
    case Con{Ro.Entry.retire{_}, _}: {==}

# c: what the first entry of the message made for Y
def entry.map(~X: Data, ~Y: Data, ~read_x: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_y: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>, c: Maybe<&2, Ro.Blocks()>, cx: Maybe<&2, Ro.Blocks()>, +lent: List<&2, Ro.Spot>, +rest: List<&2, Ro.Entry>, +ns: B.Names, +x: X, +y: Y, +s: Ro.Sent,
  same: @+d: Ro.Blocks() -> {c == Some{d} : Maybe<&2, Ro.Blocks()>} -> {cx == Some{d} : Maybe<&2, Ro.Blocks()>},
  ih: @+u: Ro.Sent -> {Ro.Entries.read(~Y, ~read_y, rest, ns, y, Some{u}) == Some{s} : Maybe<&2, Ro.Sent>} -> {Ro.Entries.read(~X, ~read_x, rest, ns, x, Some{u}) == Some{s} : Maybe<&2, Ro.Sent>},
  h: {Ro.Entries.read(~Y, ~read_y, rest, ns, y, Ro.Sent.with(lent, c)) == Some{s} : Maybe<&2, Ro.Sent>}) -> {Ro.Entries.read(~X, ~read_x, rest, ns, x, Ro.Sent.with(lent, cx)) == Some{s} : Maybe<&2, Ro.Sent>}:
  match c:
    case None{}:
      K.none.some(Ro.Sent, {Ro.Entries.read(~X, ~read_x, rest, ns, x, Ro.Sent.with(lent, cx)) == Some{s} : Maybe<&2, Ro.Sent>}, s,
        Equal.trans(Maybe<&2, Ro.Sent>, None{}, Ro.Entries.read(~Y, ~read_y, rest, ns, y, None{}), Some{s}, Equal.sym(Maybe<&2, Ro.Sent>, Ro.Entries.read(~Y, ~read_y, rest, ns, y, None{}), None{}, entries.none(~Y, ~read_y, rest, ns, y)), h))
    case Some{+d}:
      %Equal.sym(Maybe<&2, Ro.Blocks()>, cx, Some{d}, same(d)({==})) : {Ro.Entries.read(~X, ~read_x, rest, ns, x, Ro.Sent.with(lent, _)) == Some{s} : Maybe<&2, Ro.Sent>}
      ih(Ro.Sent{d, lent})(h)

def entries.map(~X: Data, ~Y: Data, ~rel: Bool -> Nat -> Nat -> Nat -> X -> Y -> Data, ~read_x: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_y: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~reads: @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(due)(fx)(fy)(long)(x)(y) -> @+a: Nat -> @+n: Nat -> @+bs: T.Bytes() -> {read_y(y)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} -> {read_x(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>},
  +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, es: List<&2, Ro.Entry>, +ns: B.Names, +x: X, +y: Y, +w: rel(due)(fx)(fy)(long)(x)(y), +u: Ro.Sent, +s: Ro.Sent,
  h: {Ro.Entries.read(~Y, ~read_y, es, ns, y, Some{u}) == Some{s} : Maybe<&2, Ro.Sent>}) -> {Ro.Entries.read(~X, ~read_x, es, ns, x, Some{u}) == Some{s} : Maybe<&2, Ro.Sent>}:
  match es u:
    case Nil{} _: h
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} Ro.Sent{+sent, +lent}:
      entry.map(~X, ~Y, ~read_x, ~read_y, Ro.Blocks.add(ns, sent, k, kids, read_y(y)(a)(n)), Ro.Blocks.add(ns, sent, k, kids, read_x(x)(a)(n)), Con{Ro.Spot{a, n}, lent}, rest, ns, x, y, s,
        +d => e => add.of(ns, sent, k, kids, Ro.Blocks.values(sent, kids), read_y(y)(a)(n), read_x(x)(a)(n), d, +bs => g => reads(due)(fx)(fy)(long)(x)(y)(w)(a)(n)(bs)(g), e),
        +v => g => entries.map(~X, ~Y, ~rel, ~read_x, ~read_y, ~reads, due, fx, fy, long, rest, ns, x, y, w, v, s, g), h)
    case Con{Ro.Entry.retire{+k}, +rest} Ro.Sent{+sent, +lent}:
      entries.map(~X, ~Y, ~rel, ~read_x, ~read_y, ~reads, due, fx, fy, long, rest, ns, x, y, w, Ro.Sent{Ro.Table.del(~B.Item, sent, k), lent}, s, h)

def next.map(t: Ro.Talk, s: Ro.Sent, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v), h: Ro.Sent.next(t, s, p)) -> Ro.Sent.next(t, s, q):
  match t s:
    case Ro.Talk{+got, _, _, +wait, +open, +work, +rest, +asked} Ro.Sent{+sent, +lent}: k(Ro.Talk{got, sent, lent, wait, open, work, rest, asked})(h)

def last.map(~X: Data, ~Y: Data, ~rel: Bool -> Nat -> Nat -> Nat -> X -> Y -> Data, ~read_x: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_y: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~reads: @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(due)(fx)(fy)(long)(x)(y) -> @+a: Nat -> @+n: Nat -> @+bs: T.Bytes() -> {read_y(y)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} -> {read_x(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>},
  +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, l: Ro.Last, +r: Ro.Run, +main: Bool, +x: X, +y: Y, +w: rel(due)(fx)(fy)(long)(x)(y), +t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v),
  h: Ro.Last.is_right(~Y, ~read_y, l, r, main, y, t, p)) -> Ro.Last.is_right(~X, ~read_x, l, r, main, x, t, q):
  match l:
    case Ro.Last.go{}: k(t)(h)
    case Ro.Last.ask{Ro.Spot{+a, +n}}: ask.map(r, main, t, read_x(x)(a)(n), read_y(y)(a)(n), +bs => g => reads(due)(fx)(fy)(long)(x)(y)(w)(a)(n)(bs)(g), p, q, k, h)
    case Ro.Last.wait{+ts}: wait.map(ts, t, p, q, k, h)

def tell.map(~X: Data, ~Y: Data, ~rel: Bool -> Nat -> Nat -> Nat -> X -> Y -> Data, ~read_x: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_y: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~reads: @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(due)(fx)(fy)(long)(x)(y) -> @+a: Nat -> @+n: Nat -> @+bs: T.Bytes() -> {read_y(y)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} -> {read_x(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>},
  +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, w: Ro.Tell, +r: Ro.Run, +main: Bool, +ns: B.Names, +x: X, +y: Y, +rl: rel(due)(fx)(fy)(long)(x)(y), +t: Ro.Talk, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> q(v),
  h: Ro.Tell.is_right(~Y, ~read_y, w, r, main, ns, y, t, p)) -> Ro.Tell.is_right(~X, ~read_x, w, r, main, ns, x, t, q):
  match w:
    case Ro.Tell{+es, +notes, +last}:
      (+s, h1) = h
      (h2, h3) = h1
      (s, (entries.map(~X, ~Y, ~rel, ~read_x, ~read_y, ~reads, due, fx, fy, long, es, ns, x, y, rl, Ro.Talk.sent(t), s, h2),
        next.map(t, s, u => Ro.Notes.are_right(notes, r, main, u, v => Ro.Last.is_right(~Y, ~read_y, last, r, main, y, v, p)), u => Ro.Notes.are_right(notes, r, main, u, v => Ro.Last.is_right(~X, ~read_x, last, r, main, x, v, q)),
          +u => g => notes.map(notes, r, main, u, v => Ro.Last.is_right(~Y, ~read_y, last, r, main, y, v, p), v => Ro.Last.is_right(~X, ~read_x, last, r, main, x, v, q),
            +v => j => last.map(~X, ~Y, ~rel, ~read_x, ~read_y, ~reads, due, fx, fy, long, last, r, main, x, y, rl, v, p, q, k, j), g), h3)))

# Ends
# ----

def end.up(o: Oc.Outcome, r: Ro.Run, +main: Bool, +due: Bool, t: Ro.Talk, h: {Outcome.gives_up(o) == True{} : Bool}) -> Ro.End.is_right(o, r, main, due, t):
  match o r t:
    case Oc.Outcome.halt{+a, +b} +r0 +t0: K.ff(Ro.End.is_right(Oc.Outcome.halt{a, b}, r0, main, due, t0), h)
    case Oc.Outcome.yield{+a} +r0 +t0: K.ff(Ro.End.is_right(Oc.Outcome.yield{a}, r0, main, due, t0), h)
    case Oc.Outcome.out_of_memory{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}: Unit{}
    case Oc.Outcome.out_of_stack{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}: Unit{}
    case Oc.Outcome.refused{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}: Unit{}
    case Oc.Outcome.no_result{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}: Unit{}
    case Oc.Outcome.unsupported{} +r0 +t0: K.ff(Ro.End.is_right(Oc.Outcome.unsupported{}, r0, main, due, t0), h)
    case Oc.Outcome.trap{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}: Unit{}
    case Oc.Outcome.not_done{} +r0 +t0: K.ff(Ro.End.is_right(Oc.Outcome.not_done{}, r0, main, due, t0), h)

def end.short(r: Ro.Run, +main: Bool, +due: Bool, t: Ro.Talk, h: {due == False{} : Bool}) -> Ro.End.is_right(Oc.Outcome.not_done{}, r, main, due, t):
  match r t:
    case Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}: h

def short.no(r: Ro.Run, +main: Bool, +due: Bool, t: Ro.Talk, h: Ro.End.is_right(Oc.Outcome.not_done{}, r, main, due, t)) -> {due == False{} : Bool}:
  match r t:
    case Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}: h

def end.quits(+o: Oc.Outcome, +r: Ro.Run, +main: Bool, +due: Bool, +t: Ro.Talk, h: Quits(due, o)) -> Ro.End.is_right(o, r, main, due, t):
  match h:
    case Inl{g}: end.up(o, r, main, due, t, g)
    case Inr{g}:
      (e, d) = g
      %Equal.sym(Oc.Outcome, o, Oc.Outcome.not_done{}, e) : Ro.End.is_right(_, r, main, due, t)
      end.short(r, main, due, t, d)

# a right role on Y is never late
def late.no(-G: Type, +o: Oc.Outcome, +r: Ro.Run, +main: Bool, +due: Bool, +t: Ro.Talk, h: Late(due, o), g: Ro.End.is_right(o, r, main, due, t)) -> G:
  (d, e) = h
  K.ft(G, Equal.trans(Bool, True{}, due, False{}, Equal.sym(Bool, due, True{}, d),
    short.no(r, main, due, t, (%e : Ro.End.is_right(_, r, main, due, t); g : Ro.End.is_right(Oc.Outcome.not_done{}, r, main, due, t)))))

# Steps
# -----

def pulse.map(~X: Data, ~Y: Data, ~rel: Bool -> Nat -> Nat -> Nat -> X -> Y -> Data, ~read_x: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_y: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~reads: @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(due)(fx)(fy)(long)(x)(y) -> @+a: Nat -> @+n: Nat -> @+bs: T.Bytes() -> {read_y(y)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} -> {read_x(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>},
  +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, my: Maybe<&2, H.Pulse<Y>>, mx: Maybe<&2, H.Pulse<X>>, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, -p: Y -> Ro.Talk -> Type, -q: X -> Ro.Talk -> Type,
  k: @+a: X -> @+b: Y -> @+w: rel(due)(fx)(fy)(long)(a)(b) -> @+v: Ro.Talk -> p(b)(v) -> q(a)(v),
  s: Pulse.same(X, Y, a => b => rel(due)(fx)(fy)(long)(a)(b), due, my, mx), h: Ro.Pulse.is_right(~Y, ~read_y, my, r, main, Ro.Due{due, fy, long, most}, ns, t, p)) -> Ro.Pulse.is_right(~X, ~read_x, mx, r, main, Ro.Due{due, fx, long, most}, ns, t, q):
  match my mx:
    case None{} +m0: Empty.absurd(Ro.Pulse.is_right(~X, ~read_x, m0, r, main, Ro.Due{due, fx, long, most}, ns, t, q), h)
    case Some{H.Pulse.end{_, +o}} Some{H.Pulse.end{+a, +e}}:
      match s:
        case Inl{z}: late.no(Ro.Pulse.is_right(~X, ~read_x, Some{H.Pulse.end{a, e}}, r, main, Ro.Due{due, fx, long, most}, ns, t, q), o, r, main, due, t, z, h)
        case Inr{Inl{z}}:
          %Equal.sym(Oc.Outcome, e, o, z) : Ro.End.is_right(_, r, main, due, t)
          h
        case Inr{Inr{z}}: end.quits(e, r, main, due, t, z)
    case Some{H.Pulse.end{_, +o}} Some{H.Pulse.reply{+a, +cs}}: late.no(Ro.Pulse.is_right(~X, ~read_x, Some{H.Pulse.reply{a, cs}}, r, main, Ro.Due{due, fx, long, most}, ns, t, q), o, r, main, due, t, s, h)
    case Some{H.Pulse.end{_, +o}} None{}: late.no(Empty, o, r, main, due, t, s, h)
    case Some{H.Pulse.reply{+b, +bs}} Some{H.Pulse.reply{+a, +cs}}:
      (e, +w) = s
      (+l, h1) = h
      (h2, h3) = h1
      (h4, h5) = h3
      %Equal.sym(T.Bytes(), cs, bs, e) : Ro.Pulse.is_right(~X, ~read_x, Some{H.Pulse.reply{a, _}}, r, main, Ro.Due{due, fx, long, most}, ns, t, q)
      (l, (h2, (h4, tell.map(~X, ~Y, ~rel, ~read_x, ~read_y, ~reads, due, fx, fy, long, l, r, main, ns, a, b, w, t, p(b), q(a), +v => g => k(a)(b)(w)(v)(g), h5))))
    case Some{H.Pulse.reply{_, _}} Some{H.Pulse.end{_, +e}}: end.quits(e, r, main, due, t, s)
    case Some{H.Pulse.reply{_, _}} None{}: s

# z: the step of X, against Y's with the fuel g
def step.map(~X: Data, ~Y: Data, ~rel: Bool -> Nat -> Nat -> Nat -> X -> Y -> Data, ~read_x: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_y: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~reads: @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(due)(fx)(fy)(long)(x)(y) -> @+a: Nat -> @+n: Nat -> @+bs: T.Bytes() -> {read_y(y)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} -> {read_x(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>},
  +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +mx: Maybe<&2, H.Pulse<X>>, my: Nat -> Maybe<&2, H.Pulse<Y>>, -met: Nat -> Type, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, -p: Y -> Ro.Talk -> Type, -q: X -> Ro.Talk -> Type,
  k: @+a: X -> @+b: Y -> @+w: rel(due)(fx)(fy)(long)(a)(b) -> @+v: Ro.Talk -> p(b)(v) -> q(a)(v),
  z: Sigma<Nat, g => met(g) & Pulse.same(X, Y, a => b => rel(due)(fx)(fy)(long)(a)(b), due, my(g), mx)>, h: @+g: Nat -> met(g) -> Ro.Pulse.is_right(~Y, ~read_y, my(g), r, main, Ro.Due{due, fy, long, most}, ns, t, p)) ->
  Ro.Pulse.is_right(~X, ~read_x, mx, r, main, Ro.Due{due, fx, long, most}, ns, t, q):
  (+g, z1) = z
  (z2, z3) = z1
  pulse.map(~X, ~Y, ~rel, ~read_x, ~read_y, ~reads, due, fx, fy, long, most, my(g), mx, r, main, ns, t, p, q, k, z3, h(g)(z2))

# LEMMA
def goes.map(~X: Data, ~Y: Data, ~rel: Bool -> Nat -> Nat -> Nat -> X -> Y -> Data, ~read_x: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_y: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_x: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~drive_y: H.Live -> Bool -> Nat -> Y -> T.Bytes() -> Maybe<&2, H.Pulse<Y>>,
  ~reads: @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(due)(fx)(fy)(long)(x)(y) -> @+a: Nat -> @+n: Nat -> @+bs: T.Bytes() -> {read_y(y)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} -> {read_x(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>}, ~steps: @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(due)(fx)(fy)(long)(x)(y) -> @+live: H.Live -> @+mapped: Bool -> Ro.Live.is_fair(live, Nil{}) -> {mapped == False{} : Bool} -> @+f: Nat -> @+bs: T.Bytes() -> @+most: Nat -> Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(bs)) -> Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(bs)) & Pulse.same(X, Y, a => b => rel(due)(fx)(fy)(long)(a)(b), due, drive_y(Live.none())(False{})(g)(y)(bs), drive_x(live)(mapped)(f)(x)(bs))>,
  n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +ns: B.Names, +x: X, +y: Y, +w: rel(due)(fx)(fy)(long)(x)(y), +t: Ro.Talk,
  h: Ro.Role.goes(~Y, ~read_y, ~drive_y, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fy, long, most}, ns, y, t)) -> Ro.Role.goes(~X, ~read_x, ~drive_x, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fx, long, most}, ns, x, t):
  match n:
    case 0n: h
    case 1n+(+m):
      +f => +live => +mapped => +ss => +u => +cs => +heard => claims => met => fair => far =>
        step.map(~X, ~Y, ~rel, ~read_x, ~read_y, ~reads, due, fx, fy, long, most, drive_x(live)(mapped)(f)(x)(Ro.Says.bytes(ss)), g => drive_y(Live.none())(False{})(g)(y)(Ro.Says.bytes(ss)), g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(Ro.Says.bytes(ss))), r, main, ns, u,
          b => v => Ro.Role.goes(~Y, ~read_y, ~drive_y, ~R.Reach.never{}, ~R.Reach.never{}, m, r, main, Ro.Due{due, fy, long, most}, ns, b, v), a => v => Ro.Role.goes(~X, ~read_x, ~drive_x, ~R.Reach.never{}, ~R.Reach.never{}, m, r, main, Ro.Due{due, fx, long, most}, ns, a, v),
          +a => +b => +w1 => +v => j => goes.map(~X, ~Y, ~rel, ~read_x, ~read_y, ~drive_x, ~drive_y, ~reads, ~steps, m, r, main, due, fx, fy, long, most, ns, a, b, w1, v, j),
          steps(due)(fx)(fy)(long)(x)(y)(w)(live)(mapped)(fair)(far)(f)(Ro.Says.bytes(ss))(most)(met),
          +g => met2 => h(g)(Live.none())(False{})(ss)(u)(cs)(heard)(claims)(met2)(none.fair(Nil{}))({==}))

# A machine that gives up
# -----------------------

def Pulse.ends(-X: Data, m: Maybe<&2, H.Pulse<X>>) -> Data:
  match m:
    case Some{H.Pulse.end{_, o}}: {Outcome.gives_up(o) == True{} : Bool}
    case Some{H.Pulse.reply{_, _}}: Empty
    case None{}: Empty

def Ends(-X: Data, drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +x: X) -> Type:
  @+live: H.Live -> @+mapped: Bool -> @+f: Nat -> @+bs: T.Bytes() -> Pulse.ends(X, drive(live)(mapped)(f)(x)(bs))

def pulse.quits(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Maybe<&2, H.Pulse<X>>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +t: Ro.Talk, -q: X -> Ro.Talk -> Type, h: Pulse.ends(X, m)) -> Ro.Pulse.is_right(~X, ~read, m, r, main, due, ns, t, q):
  match m:
    case None{}: h
    case Some{H.Pulse.reply{+a, +bs}}: Empty.absurd(Ro.Pulse.is_right(~X, ~read, Some{H.Pulse.reply{a, bs}}, r, main, due, ns, t, q), h)
    case Some{H.Pulse.end{_, +o}}: end.up(o, r, main, Ro.Due.is_due(due), t, h)

# LEMMA
def goes.quits(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +m: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +x: X, +t: Ro.Talk,
  q: Ends(X, drive, x)) -> Ro.Role.goes(~X, ~read, ~drive, ~R.Reach.never{}, ~R.Reach.never{}, 1n+m, r, main, due, ns, x, t):
  +f => +live => +mapped => +ss => +u => +cs => heard => claims => met => fair => far =>
    pulse.quits(~X, ~read, drive(live)(mapped)(f)(x)(Ro.Says.bytes(ss)), r, main, due, ns, u, y => v => Ro.Role.goes(~X, ~read, ~drive, ~R.Reach.never{}, ~R.Reach.never{}, m, r, main, due, ns, y, v), q(live)(mapped)(f)(Ro.Says.bytes(ss)))
