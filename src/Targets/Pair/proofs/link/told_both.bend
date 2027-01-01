# The message of a role: the state after it, and the marks
# ========================================================
#
# The marks need a free number for each new call (marks_told.bend). It comes out of the same steps as the state, and a message that is right can be used once. So here both come together,
# the way of told.bend, told_any.bend and told_mid.bend: the first state, the blocks, and then the notes.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./traces.bend as Tc
import ./notes.bend as Nn
import ./tokens.bend as Tk
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_cancel.bend as Rc
import ./line.bend as Ln
import ./grows.bend as Gr
import ./grows_bodies.bend as Gb
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_word.bend as Wo
import ./told_heap.bend as Hp
import ./told_side.bend as Sd
import ./told_last.bend as La
import ./told_run.bend as Ru
import ./told_ends.bend as Te
import ./told_list.bend as Nt
import ./told_first.bend as Fi
import ./told_talk.bend as Fk
import ./told.bend as To
import ./told_any.bend as An
import ./told_mid.bend as Mi
import ./told_seat.bend as Se
import ./told_stand.bend as Sd2
import ./told_small.bend as Sm
import ./marks.bend as Ma
import ./marks_ops.bend as Mo
import ./marks_new.bend as Mn
import ./marks_told.bend as Mt
import ./due_told.bend as Dt
import ./stops.bend as St
import ./row_start.bend as Rw
import ./talks.bend as Ta
import ./says_law.bend as Sl
import ./pair_state.bend as Ps

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Free(+p: R.Fix, +x: Ru.Cur, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes()) -> Data:
  Dt.Frees(ns, R.Fix.w(p), L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x)))

# all notes, then the last word
def noted(+p: R.Fix, +z: Ru.Cur, +ln: List<&2, Ro.Spot>, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, +hp: Ru.Heap(), -next: Nn.Talks(), +eh: {Ru.heap(z) == Ru.after(ps, hp) : Ru.Heap()}, +el: {Ro.Talk.lent(Ru.Cur.t(z)) == ln : List<&2, Ro.Spot>}, +kn: To.Known(p, last, q, e),
  h: Nt.All(p, z, ns, e, v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next))) -> To.Whole(p, ln, ps, last, To.link.end(p, ns, last, e, Ru.Cur.l(z)), hp, next) & Dt.Frees(ns, R.Fix.w(p), Ru.Cur.l(z)):
  match h:
    case Tuple{a, fr}:
      Tuple{To.noted(p, z, ln, ps, last, q, e, hp, next, L.Link.notes(ns, R.Fix.w(p), Ru.Cur.l(z)), eh, el, kn, a), fr}

def ran(+p: R.Fix, +x: Ru.Cur, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +s: Ro.Sent, +kn: To.Known(p, last, q, e), +no: Su.Fa(L.Link.is_full(To.link.end(p, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x))))),
  hn: Ro.Notes.are_right(ns, R.Fix.r(p), R.Fix.main(p), Nn.under(Ru.Cur.t(x), s), v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next)), h: Ru.Run(p, x, ps, s, e)) -> To.Whole(p, Te.Sent.lent(s), ps, last, To.link.end(p, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x))), Ru.heap(x), next) & Free(p, x, ps, ns):
  match h:
    case Tuple{+z, Tuple{Tuple{+a, Tuple{+b, +c}}, g}}:
      +w = {R.Fix.w(p) : L.Who}
      +m = {L.Link.notes(ns, w, Ru.Cur.l(z)) : L.Link}
      +n1 = {(%Equal.sym(L.Link, Ru.Cur.l(z), L.Link.parts(Ru.said(ps, Ru.heap(x)), w, Ru.Cur.l(x)), a) : Su.Fa(L.Link.is_full(To.link.end(p, ns, last, e, _))); no) : Su.Fa(L.Link.is_full(To.link.end(p, ns, last, e, Ru.Cur.l(z))))}
      %a : To.Whole(p, Te.Sent.lent(s), ps, last, To.link.end(p, ns, last, e, _), Ru.heap(x), next) & Dt.Frees(ns, w, _)
      noted(p, z, Te.Sent.lent(s), ps, ns, last, q, e, Ru.heap(x), next, b, (%Equal.sym(Ro.Talk, Ru.Cur.t(z), Nn.under(Ru.Cur.t(x), s), c) : {Ro.Talk.lent(_) == Te.Sent.lent(s) : List<&2, Ro.Spot>}; Te.lent.under(Ru.Cur.t(x), s)), kn, Nt.notes(ns, p, z, e, v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next),
        K.p2.fst(Nt.Still(p), K.P2({L.Side.user(L.Link.side(R.Fix.l0(p), R.Fix.w(p))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, Te.Pending(last, q, e, p)), kn), Gr.not_full(m, To.link.end(p, ns, last, e, Ru.Cur.l(z)), Gr.last(last, w, m, e), n1), g,
        (%Equal.sym(Ro.Talk, Ru.Cur.t(z), Nn.under(Ru.Cur.t(x), s), c) : Ro.Notes.are_right(ns, R.Fix.r(p), R.Fix.main(p), _, v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next)); hn)))

def whole(+p: R.Fix, +x: Ru.Cur, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +kn: To.Known(p, last, q, e), room: Tl.Room(Tl.Now{To.link.end(p, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x))), Ru.after(ps, Ru.heap(x))}),
  g: Ru.Good(p, Ru.at(p, x), e), h: To.Right(ps, ns, last, q, R.Fix.r(p), R.Fix.main(p), R.Fix.ns(p), Ru.Cur.t(x), next)) -> To.Whole(p, Tl.lends(ps, Ro.Talk.lent(Ru.Cur.t(x))), ps, last, To.link.end(p, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x))), Ru.heap(x), next) & Free(p, x, ps, ns):
  match room h:
    case Tuple{+no, +nh} Tuple{+s, Tuple{+rd, hn}}:
      %Te.reads.lent(ps, R.Fix.ns(p), Ro.Talk.sent(Ru.Cur.t(x)), s, Ro.Talk.lent(Ru.Cur.t(x)), Te.sent.lent(Ru.Cur.t(x)), rd) : To.Whole(p, _, ps, last, To.link.end(p, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x))), Ru.heap(x), next) & Free(p, x, ps, ns)
      ran(p, x, ps, ns, last, q, e, next, s, kn, no, To.under.next(Ru.Cur.t(x), s, u => Ro.Notes.are_right(ns, R.Fix.r(p), R.Fix.main(p), u, v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next)), hn), Ru.run(ps, p, x, s, e, nh, rd, g))

# The marks after it
# ------------------

def Marked(+v: L.Who, +x: Tl.Now) -> Data:
  Ma.Marks(v, Sm.Now.link(x))

def marked(+f: R.Fix, +v: L.Who, +x: Ru.Cur, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +e: Maybe<&2, L.Body>, +ex: {Ru.Cur.l(x) == L.Link.taken(R.Fix.l0(f), R.Fix.w(f)) : L.Link}, mk: Ma.Marks(v, R.Fix.l0(f)), h: Free(f, x, ps, ns)) ->
  Ma.Marks(v, To.link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(f), Ru.Cur.l(x)))):
  Mt.told(v, Ru.Cur.l(x), R.Fix.w(f), Ru.said(ps, Ru.heap(x)), ns, last, e, (%Equal.sym(L.Link, Ru.Cur.l(x), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)), ex) : Ma.Marks(v, _); Mn.taken(v, R.Fix.l0(f), R.Fix.w(f), mk)), h)

def both(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +names: L.Supply, +b: L.Dict(T.Bytes()), +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +si: S.Since(f, Ru.at(f, To.first(f, names, b))),
  h: To.Whole(Ru.at(f, To.first(f, names, b)), Tl.lends(ps, Ro.Talk.lent(R.Fix.t(f))), ps, last, To.link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ne.Heap{names, b}), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ne.Heap{names, b}, next) & Free(f, To.first(f, names, b), ps, ns)) ->
  Tl.Told(f, ps, last, Tl.Now{To.link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ne.Heap{names, b}), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ne.Heap{names, b})}, next) & Marked(v, Tl.Now{To.link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ne.Heap{names, b}), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ne.Heap{names, b})}):
  match h:
    case Tuple{a, fr}:
      Tuple{To.finish(f, names, b, ps, last, To.link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ne.Heap{names, b}), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ne.Heap{names, b}, next, si, a), marked(f, v, To.first(f, names, b), ps, ns, last, e, {==}, mk, fr)}

def goes(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +names: L.Supply, +b: L.Dict(T.Bytes()), +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +hs: Nt.Still(f), +hu: {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>},
  +pe: Te.Pending(last, q, e, Ru.at(f, To.first(f, names, b))), room: Tl.Room(Tl.Now{To.link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ne.Heap{names, b}), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ne.Heap{names, b})}),
  h: To.Right(ps, ns, last, q, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next), g: Ru.Good(f, Ru.at(f, To.first(f, names, b)), e)) ->
  Tl.Told(f, ps, last, Tl.Now{To.link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ne.Heap{names, b}), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ne.Heap{names, b})}, next) & Marked(v, Tl.Now{To.link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ne.Heap{names, b}), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ne.Heap{names, b})}):
  match room g:
    case Tuple{+no, +nh} Tuple{tk, Tuple{n, Tuple{+si, hp}}}:
      +x = {To.first(f, names, b) : Ru.Cur}
      +p = {Ru.at(f, x) : R.Fix}
      +kn = {Tuple{Nt.still(f, x, hs, si), Tuple{Equal.trans(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(R.Fix.l0(p), R.Fix.w(f))), L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))), None{}, To.word.same(f, p, si), hu), pe}} : To.Known(p, last, q, e)}
      both(f, v, mk, names, b, ps, ns, last, e, next, si, whole(p, x, ps, ns, last, q, e, next, kn, Tuple{no, nh}, Tuple{tk, Tuple{n, Tuple{To.self(p), hp}}}, h))

def plain(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +q: Tl.Body(), -next: Nn.Talks(), +hm: Rc.Mains(f), +hs: Tl.Stands(f), +hr: Tl.Ran(f), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), pe: Te.Pending(last, q, None{}, Ru.at(f, To.first(f, R.Fix.names(f), R.Fix.b(f)))),
  room: Tl.Room(Tl.now.parts(Tl.parts(ps, Ne.Parts{Tl.heap(f), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, None{})), h: To.Right(ps, ns, last, q, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) ->
  Tl.Told(f, ps, last, Tl.now.parts(Tl.parts(ps, Ne.Parts{Tl.heap(f), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, None{}), next) & Marked(v, Tl.now.parts(Tl.parts(ps, Ne.Parts{Tl.heap(f), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, None{})):
  +k = {To.ran.still(f, hm, hr) : K.P2(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>})}
  +n = {Tl.Now{To.link.end(f, ns, last, None{}, L.Link.parts(Ru.said(ps, Tl.heap(f)), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Tl.heap(f))} : Tl.Now}
  +m = {Tl.now.parts(Tl.parts(ps, Ne.Parts{Tl.heap(f), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, None{}) : Tl.Now}
  +en = {To.named(f, ps, ns, last, None{}, Tl.heap(f)) : {m == n : Tl.Now}}
  %Equal.sym(Tl.Now, m, n, en) : Tl.Told(f, ps, last, _, next) & Marked(v, _)
  goes(f, v, mk, R.Fix.names(f), R.Fix.b(f), ps, ns, last, q, None{}, next, K.p2.fst(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, k), K.p2.snd(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, k), pe,
    (%en : Tl.Room(_); room), h, To.first.good(f, Fi.bare(f), None{}, Tl.heap(f), Fi.plain(f, To.heaped(f, hs), Sd.start(f, hm, hs, hr, tk))))

def asks.at(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +a: Nat, +n: Nat, +bs: T.Bytes(), -next: Nn.Talks(), +k: K.P2(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}), +ha: {L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, +hn: {Ro.size(bs) == n : Nat},
  room: Tl.Room(Tl.Now{To.link.end(f, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}, L.Link.parts(Ru.said(ps, Ru.more(Tl.heap(f), bs)), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ru.more(Tl.heap(f), bs))}),
  h: To.Right(ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{bs}, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next), +he: Tl.Heaped(f), st: Sd.Started(f)) ->
  Tl.Told(f, ps, Ro.Last.ask{Ro.Spot{a, n}}, Tl.Now{To.link.end(f, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}, L.Link.parts(Ru.said(ps, Ru.more(Tl.heap(f), bs)), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ru.more(Tl.heap(f), bs))}, next) & Marked(v, Tl.Now{To.link.end(f, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}, L.Link.parts(Ru.said(ps, Ru.more(Tl.heap(f), bs)), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ru.more(Tl.heap(f), bs))}):
  match room:
    case Tuple{+no, +nh}:
      +i = {L.Supply.next(R.Fix.names(f)) : U32}
      +e = {Some{L.Body{i, n}} : Maybe<&2, L.Body>}
      +nf = {Gb.not_full(T.Bytes(), Tl.heap(f), Ru.after(ps, Ru.more(Tl.heap(f), bs)), Gb.then(T.Bytes(), Tl.heap(f), Ru.more(Tl.heap(f), bs), Ru.after(ps, Ru.more(Tl.heap(f), bs)), Ru.more.on(Tl.heap(f), bs), Ru.after.on(ps, Ru.more(Tl.heap(f), bs))), nh) : Su.Fa(Ne.Heap.is_full(T.Bytes(), Tl.heap(f)))}
      goes(f, v, mk, L.Supply.take(R.Fix.names(f)), Tr.Tree.add(~T.Bytes(), R.Fix.b(f), i, bs), ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{bs}, e, next, K.p2.fst(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, k), K.p2.snd(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, k),
        Tuple{Equal.trans(Maybe<&2, L.Body>, L.Link.ask(L.Link.taken(R.Fix.l0(f), R.Fix.w(f))), L.Link.ask(R.Fix.l0(f)), None{}, To.taken.ask(R.Fix.l0(f), R.Fix.w(f), L.Side.with_runs(L.Link.side(R.Fix.l0(f), R.Fix.w(f)), False{})), ha), Fi.reads(f, bs, n, hn)}, Tuple{no, nh}, h,
        (%hn : Ru.Good(f, Ru.at(f, Fi.filled(f, bs)), Some{L.Body{i, _}}); To.first.good(f, Fi.filled(f, bs), Some{L.Body{i, Ro.size(bs)}}, Ru.more(Tl.heap(f), bs), Fi.with(f, bs, nf, he, st))))

def asks(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +a: Nat, +n: Nat, +bs: T.Bytes(), -next: Nn.Talks(), +hm: Rc.Mains(f), +hs: Tl.Stands(f), +hr: Tl.Ran(f), +ha: {L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, +hn: {Ro.size(bs) == n : Nat}, tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)),
  room: Tl.Room(Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}})), h: To.Right(ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{bs}, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) ->
  Tl.Told(f, ps, Ro.Last.ask{Ro.Spot{a, n}}, Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}), next) & Marked(v, Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}})):
  +last = {Ro.Last.ask{Ro.Spot{a, n}} : Ro.Last}
  +i = {L.Supply.next(R.Fix.names(f)) : U32}
  +e = {Some{L.Body{i, n}} : Maybe<&2, L.Body>}
  +names = {L.Supply.take(R.Fix.names(f)) : L.Supply}
  +b = {Tr.Tree.add(~T.Bytes(), R.Fix.b(f), i, bs) : L.Dict(T.Bytes())}
  +hp = {Ne.Heap{names, b} : Ru.Heap()}
  +k = {To.ran.still(f, hm, hr) : K.P2(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>})}
  +en = {To.named(f, ps, ns, last, e, hp) : {Tl.now.parts(Tl.parts(ps, Ne.Parts{hp, Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, e) == Tl.Now{To.link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, hp), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, hp)} : Tl.Now}}
  %Equal.sym(Tl.Now, Tl.now.parts(Tl.parts(ps, Ne.Parts{hp, Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, e), Tl.Now{To.link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, hp), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, hp)}, en) : Tl.Told(f, ps, last, _, next) & Marked(v, _)
  asks.at(f, v, mk, ps, ns, a, n, bs, next, k, ha, hn, (%en : Tl.Room(_); room), h, To.heaped(f, hs), Sd.start(f, hm, hs, hr, tk))

def asks.if(v: Bool, +f: R.Fix, +y: L.Who, +mk: Ma.Marks(y, R.Fix.l0(f)), +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +a: Nat, +n: Nat, +bs: T.Bytes(), -next: Nn.Talks(), +hv: {Nat.is_eq(Ro.size(bs), n) == v : Bool}, +hm: Rc.Mains(f), +hs: Tl.Stands(f), +hr: Tl.Ran(f), +ha: {L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)),
  room: Tl.Room(Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}})), h: To.Right(ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, Bool.pick(Maybe<&2, T.Bytes()>, v, Some{bs}, None{}), R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) ->
  Tl.Told(f, ps, Ro.Last.ask{Ro.Spot{a, n}}, Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}), next) & Marked(y, Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}})):
  match v:
    case True{}:
      asks(f, y, mk, ps, ns, a, n, bs, next, hm, hs, hr, ha, K.eq.nat(Ro.size(bs), n, hv), tk, room, h)
    case False{}:
      To.lost(f, ps, ns, Ro.Spot{a, n}, next, Tl.Told(f, ps, Ro.Last.ask{Ro.Spot{a, n}}, Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}), next) & Marked(y, Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}})), h)

def told(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), m: Tl.Message, -next: Nn.Talks(), +hm: Rc.Mains(f), +hs: Tl.Stands(f), +hr: Tl.Ran(f), hq: Tl.Quiet(m, R.Fix.l0(f)), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), room: Tl.Room(Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) ->
  Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next) & Marked(v, Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))):
  match m hq:
    case Tl.Message{+ps, +ns, Ro.Last.ask{Ro.Spot{+a, +n}}, Some{+bs}} +ha:
      asks.if(Nat.is_eq(Ro.size(bs), n), f, v, mk, ps, ns, a, n, bs, next, {==}, hm, hs, hr, ha, tk, room, h)
    case Tl.Message{+ps, +ns, Ro.Last.ask{Ro.Spot{+a, +n}}, None{}} _:
      To.lost(f, ps, ns, Ro.Spot{a, n}, next, Tl.Told(f, ps, Ro.Last.ask{Ro.Spot{a, n}}, Tl.now(Tl.Message{ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, None{}}, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next) & Marked(v, Tl.now(Tl.Message{ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, None{}}, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h)
    case Tl.Message{+ps, +ns, Ro.Last.go{}, +q} _:
      plain(f, v, mk, ps, ns, Ro.Last.go{}, q, next, hm, hs, hr, tk, Unit{}, room, h)
    case Tl.Message{+ps, +ns, Ro.Last.wait{+ts}, +q} _:
      plain(f, v, mk, ps, ns, Ro.Last.wait{ts}, q, next, hm, hs, hr, tk, Unit{}, room, h)

# Whatever the role waited for before
# -----------------------------------

def quit.near(s: L.Side) -> {L.Side.near(An.quit(s)) == L.Side.near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def back(+f: R.Fix, +v: L.Who, +ps: List<&2, Tl.Piece>, +last: Ro.Last, +x: Tl.Now, -next: Nn.Talks(), +e: {L.Link.ask(R.Fix.l0(An.fix(f))) == L.Link.ask(R.Fix.l0(f)) : Maybe<&2, L.Body>},
  +bs: Tl.Beside.of(R.Fix.w(f), R.Fix.d(f), R.Fix.l0(f), R.Fix.b(f), R.Fix.d(f), An.link(R.Fix.l0(f), R.Fix.w(f)), R.Fix.b(f)), h: Tl.Told(An.fix(f), ps, last, x, next) & Marked(v, x)) -> Tl.Told(f, ps, last, x, next) & Marked(v, x):
  match h:
    case Tuple{a, b}:
      Tuple{An.of.told(f, ps, last, x, next, e, bs, a), b}

def user.at(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +m: Tl.Message, -next: Nn.Talks(), +hm: Rc.Mains(f), +hz: Tl.Heaped(f), +fl: St.Fine(An.link(R.Fix.l0(f), R.Fix.w(f)), Rw.base(f), Nil{}, 0n, 0n), +hr: An.Ran(f), hq: Tl.Quiet(m, R.Fix.l0(f)), mv: Sd.Moved(f, An.link(R.Fix.l0(f), R.Fix.w(f)), R.Fix.t(f)),
  room: Tl.Room(Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) -> Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next) & Marked(v, Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))):
  match mv:
    case Tuple{tk, Tuple{bl, Tuple{ta, Tuple{+bs, +kp}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {R.Fix.w(f) : L.Who}
      +k = {An.link(l, w) : L.Link}
      +as = {K.p2.fst(Se.Aside(l, k, w), K.P2(W.Sides(v => W.Unless(L.Who.is_same(w, v), Ev.Every(j => Tl.Same.at(R.Fix.d(f), l, R.Fix.d(f), k, v, j)))), K.P2(Ev.Every(j => Tl.Older.at(l, k, w, j)), Ev.Every(n => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n))))), bs) : Se.Aside(l, k, w)}
      +ea = {Equal.cong(S.Own, Maybe<&2, L.Body>, q => S.Own.ask(q), S.own(k, w), S.own(l, w), S.keep.own(l, k, w, kp)) : {L.Link.ask(k) == L.Link.ask(l) : Maybe<&2, L.Body>}}
      +en = {An.now.is(m, l, w, Tl.heap(f)) : {Tl.now(m, k, w, Tl.heap(f)) == Tl.now(m, l, w, Tl.heap(f)) : Tl.Now}}
      %en : Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), _, next) & Marked(v, _)
      back(f, v, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, k, w, Tl.heap(f)), next, ea, bs,
        told(An.fix(f), v, Mn.set(v, l, w, An.quit(L.Link.side(l, w)), mk, quit.near(L.Link.side(l, w))), m, next, (%Equal.sym(Bool, L.Link.main(k), L.Link.main(l), Se.main.eq(l, k, w, as)) : {R.Fix.main(f) == _ && L.Who.is_same(w, L.Who.one{}) : Bool}; hm), Tuple{fl, Tuple{bl, Tuple{hz, ta}}}, An.ran(f, as, kp, hr), An.quiet(m, l, k, ea, hq), tk,
          (%Equal.sym(Tl.Now, Tl.now(m, k, w, Tl.heap(f)), Tl.now(m, l, w, Tl.heap(f)), en) : Tl.Room(_); room), h))

def user(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +m: Tl.Message, -next: Nn.Talks(), +hm: Rc.Mains(f), hs: Tl.Stands(f), +hr: An.Ran(f), hq: Tl.Quiet(m, R.Fix.l0(f)), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), +e: {I.s.waits_user(R.Fix.l0(f), R.Fix.w(f)) == True{} : Bool},
  room: Tl.Room(Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) -> Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next) & Marked(v, Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))):
  match hs:
    case Tuple{+fl, Tuple{+hb, Tuple{+hz, ht}}}:
      +s = {L.Link.side(R.Fix.l0(f), R.Fix.w(f)) : L.Side}
      user.at(f, v, mk, m, next, hm, hz, An.fine(f, K.p2.fst(Tl.Wordless(R.Fix.l0(f), R.Fix.w(f)), K.P2(So(Bool.not(I.s.dead(R.Fix.l0(f), R.Fix.w(f)))), K.P2(So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, So(Bool.not(I.s.dead(R.Fix.l0(f), L.Who.out{})))))), hr), e, fl), hr, hq,
        Sd.moved(f, An.quit(s), R.Fix.t(f), An.quit.same(s), hb, ht, tk, Ev.in(~Sd.Tw, ~Sd.tw.know, ~Sd.tw.goal, ~Sd.tw.each, Sd.Tw{R.Fix.t(f)}, Unit{}), o => o), room, h)

def told.if(b: Bool, +f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +m: Tl.Message, -next: Nn.Talks(), +eb: {I.s.waits_user(R.Fix.l0(f), R.Fix.w(f)) == b : Bool}, +hm: Rc.Mains(f), hs: Tl.Stands(f), +hr: An.Ran(f), hq: Tl.Quiet(m, R.Fix.l0(f)), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)),
  room: Tl.Room(Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) -> Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next) & Marked(v, Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))):
  match b:
    case True{}:
      user(f, v, mk, m, next, hm, hs, hr, hq, tk, eb, room, h)
    case False{}:
      told(f, v, mk, m, next, hm, hs, An.ran.no(f, eb, hr), hq, tk, room, h)

def told.any(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +m: Tl.Message, -next: Nn.Talks(), +hm: Rc.Mains(f), hs: Tl.Stands(f), +hr: An.Ran(f), hq: Tl.Quiet(m, R.Fix.l0(f)), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)),
  room: Tl.Room(Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) -> Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next) & Marked(v, Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))):
  told.if(I.s.waits_user(R.Fix.l0(f), R.Fix.w(f)), f, v, mk, m, next, {==}, hm, hs, hr, hq, tk, room, h)

# In the pair
# -----------

def one.both(+f: R.Fix, +v: L.Who, +a: Ro.Talk, +b: Ro.Talk, +ps: List<&2, Tl.Piece>, +last: Ro.Last, +x: Tl.Now, -next: Nn.Talks(), hb: Mi.Before(f, a, b), e: K.P2({L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, K.P2({W.asked(a) == W.asked(R.Fix.t(f)) : List<&2, I.Bs()>}, {W.rest(a) == W.rest(R.Fix.t(f)) : List<&2, I.Bs()>})),
  h: Tl.Told(Sd2.seen(f, L.Who.one{}, R.Fix.main(f), a), ps, last, x, next) & Marked(v, x)) -> Mi.Got(f, a, b, L.Who.one{}, ps, last, x, next) & Marked(v, x):
  match h:
    case Tuple{a1, b1}:
      Tuple{Mi.after.one(f, a, b, ps, last, x, next, hb, e, a1), b1}

def one.at(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -next: Nn.Talks(), +hr: Sd2.Ran(R.Fix.l0(f), L.Who.one{}), +room: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), a, next),
  tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), +hb: Mi.Before(f, a, b), +st: Sl.Stands(f), +em: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +sa: Sd2.Sat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), +hq: {W.wait(a) == Ro.Wait.none{} : Ro.Wait}, +hu: Tl.Wordless(R.Fix.l0(f), L.Who.one{}),
  o: K.P2({L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, W.Asked(R.Fix.l0(f), a, R.Fix.t(f)))) -> Mi.Got(f, a, b, L.Who.one{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f)), next) & Marked(v, Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f))):
  match o:
    case Tuple{+e0, +as}:
      one.both(f, v, a, b, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f)), next, hb, Tuple{e0, Mi.heard(R.Fix.l0(f), a, R.Fix.t(f), hu, as)},
        told.any(Sd2.seen(f, L.Who.one{}, R.Fix.main(f), a), v, mk, m, next, Mi.mains.one(f, a, em), Sd2.stands(f, L.Who.one{}, R.Fix.main(f), a, st, K.p2.fst(Ta.Talks(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), So(I.is.waiting(I.s.runs(R.Fix.l0(f), L.Who.one{}), L.Side.wait(L.Link.side(R.Fix.l0(f), L.Who.one{})), W.wait(a), W.open(a), R.Fix.l0(f))), sa)), Sd2.ran(f, L.Who.one{}, R.Fix.main(f), a, Unit{}, hr, hu, hq, Sd2.awake.out(f, st)), Mi.ask.none(m, R.Fix.l0(f), e0), tk, room, h))

# LAW: role one spoke
def one(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -next: Nn.Talks(), h0: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Mi.Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), +hr: Sd2.Ran(R.Fix.l0(f), L.Who.one{}), +room: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f))),
  h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), a, next)) -> Mi.Got(f, a, b, L.Who.one{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f)), next) & Marked(v, Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f))):
  match h0:
    case Tuple{tk, Tuple{Tuple{+st, Tuple{+em, Tuple{+nd, Tuple{Tuple{+sa, +sb}, Tuple{+et, Tuple{+ek, +sp}}}}}}, ow}}:
      +s = {Sd2.sat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a, hr, sa) : Sd2.Sat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a)}
      +hq = {Sd2.rests(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a, hr, s) : {W.wait(a) == Ro.Wait.none{} : Ro.Wait}}
      one.at(f, v, mk, a, b, m, next, hr, room, h, tk, Tuple{st, Tuple{em, Tuple{nd, Tuple{Tuple{sa, sb}, Tuple{et, Tuple{ek, sp}}}}}}, st, em, s, hq, Sd2.word.one(L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})), Sl.first(f, a), sp, hq), Sd2.owes.none(L.Link.ask(R.Fix.l0(f)), f, a, hq, ow))

def two.both(+f: R.Fix, +v: L.Who, +a: Ro.Talk, +b: Ro.Talk, +ps: List<&2, Tl.Piece>, +last: Ro.Last, +x: Tl.Now, -next: Nn.Talks(), hb: Mi.Before(f, a, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))),
  h: Tl.Told(Sd2.seen(f, L.Who.two{}, False{}, b), ps, last, x, next) & Marked(v, x)) -> Mi.Got(f, a, b, L.Who.two{}, ps, last, x, next) & Marked(v, x):
  match h:
    case Tuple{a1, b1}:
      Tuple{Mi.after.two(f, a, b, ps, last, x, next, hb, ow, a1), b1}

def two.at(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -next: Nn.Talks(), +hr: Sd2.Ran(R.Fix.l0(f), L.Who.two{}), +room: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))), h: Tl.Quiet(m, R.Fix.l0(f)) & Tl.Right(m, R.Fix.r(f), False{}, R.Fix.ns(f), b, next),
  tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), +hb: Mi.Before(f, a, b), +st: Sl.Stands(f), +sb: Sd2.Sat(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))) -> Mi.Got(f, a, b, L.Who.two{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)), next) & Marked(v, Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))):
  match h:
    case Tuple{qu, h1}:
      two.both(f, v, a, b, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)), next, hb, ow,
        told.any(Sd2.seen(f, L.Who.two{}, False{}, b), v, mk, m, next, Mi.mains.two(f, b), Sd2.stands(f, L.Who.two{}, False{}, b, st, K.p2.fst(Ta.Talks(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b), So(I.is.waiting(I.s.runs(R.Fix.l0(f), L.Who.two{}), L.Side.wait(L.Link.side(R.Fix.l0(f), L.Who.two{})), W.wait(b), W.open(b), R.Fix.l0(f))), sb)), Sd2.ran(f, L.Who.two{}, False{}, b, Unit{}, hr, Sd2.word.two(f, st), Sd2.rests(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b, hr, sb), Sd2.awake.out(f, st)), qu, tk, room, h1))

# LAW: role two spoke
def two(+f: R.Fix, +v: L.Who, +mk: Ma.Marks(v, R.Fix.l0(f)), +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -next: Nn.Talks(), h0: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Mi.Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), +hr: Sd2.Ran(R.Fix.l0(f), L.Who.two{}), +room: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))),
  h: Tl.Right(m, R.Fix.r(f), False{}, R.Fix.ns(f), b, next)) -> Mi.Got(f, a, b, L.Who.two{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)), next) & Marked(v, Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))):
  match h0:
    case Tuple{tk, Tuple{Tuple{+st, Tuple{+em, Tuple{+nd, Tuple{Tuple{+sa, +sb}, Tuple{+et, Tuple{+ek, +sp}}}}}}, ow}}:
      two.at(f, v, mk, a, b, m, next, hr, room, Mi.ask.never(m, f, b, next, h), tk, Tuple{st, Tuple{em, Tuple{nd, Tuple{Tuple{sa, sb}, Tuple{et, Tuple{ek, sp}}}}}}, st, Sd2.sat(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b, hr, sb), ow)
