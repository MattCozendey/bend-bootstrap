# Main runs after its start, or it waits for something that is not there
# ======================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./goes.bend as G
import ./goes_row.bend as R

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Entries that say nothing
# ------------------------

# x: an empty row that does not end the wait. m: what comes of one entry
def Overs(m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{z}:
      So(L.Line.is_over(z))
    case None{}:
      {False{} == True{} : Bool}

def Step(+x: L.Line, -m: Maybe<&2, L.Line>) -> Data:
  G.Alt<Overs(m), {m == Some{x} : Maybe<&2, L.Line>}>

def short(x: L.Line, -f: L.Link -> L.Link, -p: L.Put, h: So(L.Line.is_empty(x))) -> Overs(L.Line.short.if(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, True{}, f, p)):
  match x:
    case L.Line{_, Nil{}, +room, +o}:
      R.or.r(o, True{}, {==})
    case L.Line{+l, Con{+p0, +r}, +room, +o}:
      K.ff(Overs(L.Line.short.if(False{} || Nat.is_le(16n, room), L.Line{l, Con{p0, r}, room, o}, True{}, f, p)), h)

def long(c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -w: L.Who, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: So(b), i: Overs(none(x))) -> Overs(L.Line.long(c, b, x, True{}, w, n, f, p, none)):
  match c b x:
    case Some{L.Cut{_, _, _}} _ L.Line{_, _, _, +o}:
      R.or.r(o, True{}, {==})
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{+l, +r, +room, +o}:
      K.ff({False{} == True{} : Bool}, h)

def answer(b: Bool, a: L.Answer, +x: L.Line, +ends: Bool, +w: L.Who, +c: U32, +t: U32, +e: So(L.Line.is_empty(x)), +h: So(ends)) -> Step(x, L.Line.answer(b, a, x, ends, w, c, t)):
  match b a:
    case False{} _:
      G.Alt.r{{==}}
    case True{} L.Answer.none{}:
      G.Alt.r{{==}}
    case True{} L.Answer.local{}:
      %Equal.sym(Bool, ends, True{}, h) : Step(x, L.Line.short(x, _, l => L.Link.close(l, c), L.Put.local{t}))
      G.Alt.l{short(x, l => L.Link.close(l, c), L.Put.local{t}, e)}
    case True{} L.Answer.value{+n}:
      %Equal.sym(Bool, ends, True{}, h) : Step(x, L.Line.block(x, _, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, _, l => L.Link.close(l, c), L.Put.local{t})))
      G.Alt.l{long(L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), x, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, True{}, l => L.Link.close(l, c), L.Put.local{t}), e, short(x, l => L.Link.close(l, c), L.Put.local{t}, e))}

# The two lists
# -------------

def Went(+x: L.Line, -g: L.Went) -> Data:
  G.Alt<R.Went.over(g), {g == L.Went{x, Nil{}} : L.Went}>

def next.over(m: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: Overs(m), o: @+z: L.Line -> So(L.Line.is_over(z)) -> R.Went.over(more(z))) -> R.Went.over(L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      o(z)(h)
    case None{}:
      K.ff(R.Went.over(L.Went{x, all}), h)

def next(m: Maybe<&2, L.Line>, +x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, a: Step(x, m), o: @+z: L.Line -> So(L.Line.is_over(z)) -> R.Went.over(more(z)), ih: Went(x, more(x))) -> Went(x, L.Went.next(m, x, all, more)):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{next.over(m, x, all, more, h, o)}
    case G.Alt.r{e}:
      %Equal.sym(Maybe<&2, L.Line>, m, Some{x}, e) : Went(x, L.Went.next(_, x, all, more))
      ih

# each entry of cs ends the wait of s
def Ends(cs: L.Us(), +s: L.Side) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{+c, rest}:
      K.P2(So(L.Side.ends(s, c)), Ends(rest, s))

def go.answers(cs: L.Us(), +w: L.Who, +x: L.Line, +e: So(L.Line.is_empty(x)), h: Ends(cs, L.Link.side(L.Line.link(x), w))) -> Went(x, L.Line.go(cs, L.What.answer{}, w, x)):
  match cs h:
    case Nil{} _:
      G.Alt.r{{==}}
    case Con{+c, +rest} Tuple{a, b}:
      +y = {L.Link.call(L.Line.link(x), c) : L.Call}
      next(L.Line.one(L.What.answer{}, w, x, c), x, Con{c, rest}, z => L.Line.go(rest, L.What.answer{}, w, z),
        answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), w, c, L.Call.t(y), e, a), +z => i => R.go.over(rest, L.What.answer{}, w, z, i), go.answers(rest, w, x, e, b))

# nobody gives w a call
def NoNew(-l: L.Link, +w: L.Who) -> Data:
  Ev.Every(c => So(Bool.not(I.c.new(l, c, w))))

def not.new(m: Maybe<&2, L.Call>, +w: L.Who, h: So(Bool.not(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), w))))) -> No(L.Runs.is_new(L.Call.runs(Maybe.default(&2, L.Call, m, L.Call.none())), w)):
  match m:
    case Some{+x}:
      K.not.t(L.Runs.is_new(L.Call.runs(x), w), h)
    case None{}:
      {==}

def go.submits(cs: L.Us(), +w: L.Who, +x: L.Line, +h: NoNew(L.Line.link(x), w)) -> {L.Line.go(cs, L.What.submit{}, w, x) == L.Went{x, Nil{}} : L.Went}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +y = {L.Link.call(L.Line.link(x), c) : L.Call}
      %Equal.sym(Bool, L.Runs.is_new(L.Call.runs(y), w), False{}, not.new(I.call(L.Line.link(x), c), w, Ev.out(j => So(Bool.not(I.c.new(L.Line.link(x), j, w))), h, c))) :
        {L.Went.next(L.Line.submit(_, x, w, c, y), x, Con{c, rest}, z => L.Line.go(rest, L.What.submit{}, w, z)) == L.Went{x, Nil{}} : L.Went}
      go.submits(rest, w, x, h)

# The queues
# ----------

def none() -> L.Queue:
  L.Queue.none()

def queue.submits(q: L.Queue, +w: L.Who, +x: L.Line, +h: NoNew(L.Line.link(x), w)) -> {L.Line.queue(q, x, L.What.submit{}, w) == L.Taken{x, none()} : L.Taken}:
  match q:
    case L.Queue{+todo, +late}:
      %Equal.sym(L.Went, L.Line.go(todo, L.What.submit{}, w, x), L.Went{x, Nil{}}, go.submits(todo, w, x, h)) : {L.Went.late(_, late, L.What.submit{}, w) == L.Taken{x, none()} : L.Taken}
      %Equal.sym(L.Went, L.Line.go(List.reverse(&2, U32, late), L.What.submit{}, w, x), L.Went{x, Nil{}}, go.submits(List.reverse(&2, U32, late), w, x, h)) : {L.Went.done(_) == L.Taken{x, none()} : L.Taken}
      {==}

def ends.any(s: L.Side, -c: U32, h: So(L.Wait.is_any(L.Side.wait(s)))) -> So(L.Side.ends(s, c)):
  match s:
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.none{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(L.Side.ends(L.Side{a1, a2, a3, a4, a5, L.Wait.none{}, a7, a8, a9, b1, b2, b3, b4, b5}, c)), h)
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.user{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(L.Side.ends(L.Side{a1, a2, a3, a4, a5, L.Wait.user{}, a7, a8, a9, b1, b2, b3, b4, b5}, c)), h)
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.named{+u, +v}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(L.Side.ends(L.Side{a1, a2, a3, a4, a5, L.Wait.named{u, v}, a7, a8, a9, b1, b2, b3, b4, b5}, c)), h)

def ends.awaits(s: L.Side, -c: U32, h: So(L.Dict.has(~Unit, L.Side.awaits(s), c))) -> So(L.Side.ends(s, c)):
  match s:
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, _, _}:
      h
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}:
      h
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, _, _}:
      h

def all.any(cs: L.Us(), +s: L.Side, +h: So(L.Wait.is_any(L.Side.wait(s)))) -> Ends(cs, s):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      Tuple{ends.any(s, c, h), all.any(rest, s, h)}

def done(g: L.Went, +x: L.Line, a: Went(x, g)) -> G.Alt<R.Taken.over(L.Went.done(g)), {L.Went.done(g) == L.Taken{x, none()} : L.Taken}>:
  match a:
    case G.Alt.l{h}:
      G.Alt.l{R.done.over(g, h)}
    case G.Alt.r{e}:
      G.Alt.r{Equal.cong(L.Went, L.Taken, z => L.Went.done(z), g, L.Went{x, Nil{}}, e)}

def late(g: L.Went, +q: L.Us(), +w: L.Who, +x: L.Line, a: Went(x, g), b: Went(x, L.Line.go(List.reverse(&2, U32, q), L.What.answer{}, w, x))) -> G.Alt<R.Taken.over(L.Went.late(g, q, L.What.answer{}, w)), {L.Went.late(g, q, L.What.answer{}, w) == L.Taken{x, none()} : L.Taken}>:
  match a:
    case G.Alt.l{h}:
      G.Alt.l{R.late.over(g, q, L.What.answer{}, w, h)}
    case G.Alt.r{e}:
      %Equal.sym(L.Went, g, L.Went{x, Nil{}}, e) : G.Alt<R.Taken.over(L.Went.late(_, q, L.What.answer{}, w)), {L.Went.late(_, q, L.What.answer{}, w) == L.Taken{x, none()} : L.Taken}>
      done(L.Line.go(List.reverse(&2, U32, q), L.What.answer{}, w, x), x, b)

def queue.answers(q: L.Queue, +w: L.Who, +x: L.Line, +e: So(L.Line.is_empty(x)), +h: So(L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))))) ->
  G.Alt<R.Taken.over(L.Line.queue(q, x, L.What.answer{}, w)), {L.Line.queue(q, x, L.What.answer{}, w) == L.Taken{x, none()} : L.Taken}>:
  match q:
    case L.Queue{+todo, +more}:
      late(L.Line.go(todo, L.What.answer{}, w, x), more, w, x, go.answers(todo, w, x, e, all.any(todo, L.Link.side(L.Line.link(x), w), h)),
        go.answers(List.reverse(&2, U32, more), w, x, e, all.any(List.reverse(&2, U32, more), L.Link.side(L.Line.link(x), w), h)))

# The whole row
# -------------

# the row is as it was, and only what cannot end the wait is left. any: whether any answer ends it
def Kept(+x: L.Line, -w: L.Who, any: Bool, +c: L.Queue, -y: L.Line) -> Data:
  Sigma<&2, &2, L.Queue, a => K.P2({y == L.Line.keep(x, w, L.News{a, none(), c}) : L.Line}, So(Tt.so(any, Bool.not(L.Queue.is_some(a)))))>

def Ended(+x: L.Line, -w: L.Who, any: Bool, +c: L.Queue, +y: L.Line) -> Data:
  G.Alt<So(L.Line.is_over(y)), Kept(x, w, any, c, y)>

def cancels(+x: L.Line, +w: L.Who, any: Bool, +a: L.Queue, +c: L.Queue, +o: No(L.Line.is_over(x)), h: So(Tt.so(any, Bool.not(L.Queue.is_some(a))))) -> Ended(x, w, any, c, L.Taken.answers(L.Taken{x, a}, w, none(), c)):
  %Equal.sym(Bool, L.Line.is_over(x), False{}, o) : Ended(x, w, any, c, L.Taken.cancels(L.Line.queue.if(_, c, x, L.What.cancel{}, w), w, a, none()))
  G.Alt.r{Tuple{a, Tuple{{==}, h}}}

def answered(t: L.Taken, +x: L.Line, +w: L.Who, +c: L.Queue, +o: No(L.Line.is_over(x)), a: G.Alt<R.Taken.over(t), {t == L.Taken{x, none()} : L.Taken}>) -> Ended(x, w, True{}, c, L.Taken.answers(t, w, none(), c)):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{R.answers.over(t, w, none(), c, h)}
    case G.Alt.r{e}:
      %Equal.sym(L.Taken, t, L.Taken{x, none()}, e) : Ended(x, w, True{}, c, L.Taken.answers(_, w, none(), c))
      cancels(x, w, True{}, none(), c, o, {==})

def waits.any(+x: L.Line, +w: L.Who) -> Bool:
  L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w)))

def submits.on(any: Bool, +x: L.Line, +w: L.Who, +a: L.Queue, +c: L.Queue, +e: So(L.Line.is_empty(x)), +o: No(L.Line.is_over(x)), +h: {waits.any(x, w) == any : Bool}) ->
  Ended(x, w, any, c, L.Taken.answers(L.Line.queue.if(False{} || waits.any(x, w), a, x, L.What.answer{}, w), w, none(), c)):
  match any:
    case True{}:
      %Equal.sym(Bool, waits.any(x, w), True{}, h) : Ended(x, w, True{}, c, L.Taken.answers(L.Line.queue.if(False{} || _, a, x, L.What.answer{}, w), w, none(), c))
      answered(L.Line.queue(a, x, L.What.answer{}, w), x, w, c, o, queue.answers(a, w, x, e, h))
    case False{}:
      %Equal.sym(Bool, waits.any(x, w), False{}, h) : Ended(x, w, False{}, c, L.Taken.answers(L.Line.queue.if(False{} || _, a, x, L.What.answer{}, w), w, none(), c))
      cancels(x, w, False{}, a, c, o, {==})

def submits(+x: L.Line, +w: L.Who, +a: L.Queue, +c: L.Queue, +e: So(L.Line.is_empty(x)), +o: No(L.Line.is_over(x))) -> Ended(x, w, waits.any(x, w), c, L.Taken.submits(L.Taken{x, none()}, w, a, c)):
  %Equal.sym(Bool, L.Line.is_over(x), False{}, o) : Ended(x, w, waits.any(x, w), c, L.Taken.answers(L.Line.queue.if(_ || waits.any(x, w), a, x, L.What.answer{}, w), w, none(), c))
  submits.on(waits.any(x, w), x, w, a, c, e, o, {==})

def row(g: L.Went, +x: L.Line, +w: L.Who, +a: L.Queue, +s: L.Queue, +c: L.Queue, +e: So(L.Line.is_empty(x)), +o: No(L.Line.is_over(x)), +n: NoNew(L.Line.link(x), w), f: Went(x, g)) ->
  Ended(x, w, waits.any(x, w), c, L.Went.first(g, w, L.News{a, s, c})):
  match f:
    case G.Alt.l{h}:
      G.Alt.l{R.first.over(g, w, L.News{a, s, c}, h)}
    case G.Alt.r{q}:
      +any = {waits.any(x, w) : Bool}
      %Equal.sym(L.Went, g, L.Went{x, Nil{}}, q) : Ended(x, w, any, c, L.Went.first(_, w, L.News{a, s, c}))
      %Equal.sym(L.Taken, L.Line.queue(s, x, L.What.submit{}, w), L.Taken{x, none()}, queue.submits(s, w, x, n)) : Ended(x, w, any, c, L.Taken.submits(_, w, a, c))
      submits(x, w, a, c, e, o)
