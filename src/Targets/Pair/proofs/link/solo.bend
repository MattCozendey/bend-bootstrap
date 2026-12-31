# The row for an outside that nobody but the user is at
# =====================================================
#
# No call is outside, and none came from there. So the message of a main pair has no entry and no note.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def foreign(x: L.Call) -> Bool:
  match x:
    case L.Call{_, w, _, _, _, o, +r, _, _, _}:
      (o && L.Who.is_same(w, L.Who.out{})) || (L.Runs.is_new(r, L.Who.out{}) || L.Runs.is_stop(r, L.Who.out{}))

# at: a call that is with the outside
def far(x: L.Call) -> Bool:
  match x:
    case L.Call{+n, +w, +t, +u, +r, +o, +k, +a, +p, +y}:
      foreign(L.Call{n, w, t, u, r, o, k, a, p, y}) || L.Runs.is_at(k, L.Who.out{})

def Homes(+cs: L.Dict(L.Call)) -> Data:
  Ev.Every(c => So(Bool.not(I.there(L.Call, Tr.Tree.get(~L.Call, cs, c), far))))

# LAW: nobody but the user is outside. It holds in the first link, and a step whose places are all two keeps it
def Solo(+l: L.Link) -> Data:
  K.P2(Homes(L.Link.calls(l)), K.P2({L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, {L.Side.drops(L.Link.side(l, L.Who.out{})) == Nil{} : L.Us()}))

def or.a(a: Bool, -b: Bool, h: No(a || b)) -> No(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.b(a: Bool, -b: Bool, h: No(a || b)) -> No(b):
  match a:
    case True{}:
      K.ft(No(b), h)
    case False{}:
      h

def home(m: Maybe<&2, L.Call>, h: So(Bool.not(I.there(L.Call, m, far)))) -> No(foreign(Maybe.default(&2, L.Call, m, L.Call.none()))):
  match m:
    case Some{L.Call{+n, +w, +t, +u, +r, +o, +k, +a, +p, +y}}:
      or.a(foreign(L.Call{n, w, t, u, r, o, k, a, p, y}), L.Runs.is_at(k, L.Who.out{}), K.not.t(foreign(L.Call{n, w, t, u, r, o, k, a, p, y}) || L.Runs.is_at(k, L.Who.out{}), h))
    case None{}:
      {==}

def of.from(x: L.Call, h: No(foreign(x))) -> No(L.Call.is_open(x) && L.Who.is_same(L.Call.from(x), L.Who.out{})):
  match x:
    case L.Call{_, +w, _, _, _, +o, +r, _, _, _}:
      or.a(o && L.Who.is_same(w, L.Who.out{}), L.Runs.is_new(r, L.Who.out{}) || L.Runs.is_stop(r, L.Who.out{}), h)

def of.new(x: L.Call, h: No(foreign(x))) -> No(L.Runs.is_new(L.Call.runs(x), L.Who.out{})):
  match x:
    case L.Call{_, +w, _, _, _, +o, +r, _, _, _}:
      or.a(L.Runs.is_new(r, L.Who.out{}), L.Runs.is_stop(r, L.Who.out{}), or.b(o && L.Who.is_same(w, L.Who.out{}), L.Runs.is_new(r, L.Who.out{}) || L.Runs.is_stop(r, L.Who.out{}), h))

def of.stop(x: L.Call, h: No(foreign(x))) -> No(L.Runs.is_stop(L.Call.runs(x), L.Who.out{})):
  match x:
    case L.Call{_, +w, _, _, _, +o, +r, _, _, _}:
      or.b(L.Runs.is_new(r, L.Who.out{}), L.Runs.is_stop(r, L.Who.out{}), or.b(o && L.Who.is_same(w, L.Who.out{}), L.Runs.is_new(r, L.Who.out{}) || L.Runs.is_stop(r, L.Who.out{}), h))

# The entries of a queue say nothing
# ----------------------------------

def one.of(d: L.What, +x: L.Line, +c: U32, +y: L.Call, h: No(foreign(y))) -> {L.Line.one.of(d, L.Who.out{}, x, c, y) == Some{x} : Maybe<&2, L.Line>}:
  match d:
    case L.What.submit{}:
      %Equal.sym(Bool, L.Runs.is_new(L.Call.runs(y), L.Who.out{}), False{}, of.new(y, h)) : {L.Line.submit(_, x, L.Who.out{}, c, y) == Some{x} : Maybe<&2, L.Line>}
      {==}
    case L.What.cancel{}:
      %Equal.sym(Bool, L.Runs.is_stop(L.Call.runs(y), L.Who.out{}), False{}, of.stop(y, h)) : {L.Line.cancel(_, x, c) == Some{x} : Maybe<&2, L.Line>}
      {==}
    case L.What.answer{}:
      %Equal.sym(Bool, L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), L.Who.out{}), False{}, of.from(y, h)) : {L.Line.answer(_, L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), L.Who.out{}), c), L.Who.out{}, c, L.Call.t(y)) == Some{x} : Maybe<&2, L.Line>}
      {==}

def one(+d: L.What, +x: L.Line, +c: U32, +h: Homes(L.Link.calls(L.Line.link(x)))) -> {L.Line.one(d, L.Who.out{}, x, c) == Some{x} : Maybe<&2, L.Line>}:
  one.of(d, x, c, L.Link.call(L.Line.link(x), c), home(I.call(L.Line.link(x), c), Ev.out(k => So(Bool.not(I.there(L.Call, Tr.Tree.get(~L.Call, L.Link.calls(L.Line.link(x)), k), far))), h, c)))

def go(cs: L.Us(), +d: L.What, +x: L.Line, +h: Homes(L.Link.calls(L.Line.link(x)))) -> {L.Line.go(cs, d, L.Who.out{}, x) == L.Went{x, Nil{}} : L.Went}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Equal.sym(Maybe<&2, L.Line>, L.Line.one(d, L.Who.out{}, x, c), Some{x}, one(d, x, c, h)) : {L.Went.next(_, x, Con{c, rest}, y => L.Line.go(rest, d, L.Who.out{}, y)) == L.Went{x, Nil{}} : L.Went}
      go(rest, d, x, h)

def queue(q: L.Queue, +d: L.What, +x: L.Line, +h: Homes(L.Link.calls(L.Line.link(x)))) -> {L.Line.queue(q, x, d, L.Who.out{}) == L.Taken{x, L.Queue.none()} : L.Taken}:
  match q:
    case L.Queue{+todo, +more}:
      +rs = {List.reverse(&2, U32, more) : L.Us()}
      %Equal.sym(L.Went, L.Line.go(todo, d, L.Who.out{}, x), L.Went{x, Nil{}}, go(todo, d, x, h)) : {L.Went.late(_, more, d, L.Who.out{}) == L.Taken{x, L.Queue.none()} : L.Taken}
      %Equal.sym(L.Went, L.Line.go(rs, d, L.Who.out{}, x), L.Went{x, Nil{}}, go(rs, d, x, h)) : {L.Went.done(_) == L.Taken{x, L.Queue.none()} : L.Taken}
      {==}

# LAW: a row that can go says nothing
def first(+fs: L.Us(), n: L.News, x: L.Line, +h: Homes(L.Link.calls(L.Line.link(x))), o: So(L.Line.is_over(x))) -> {L.Went.first(L.Line.go(fs, L.What.answer{}, L.Who.out{}, x), L.Who.out{}, n) == L.Line.keep(x, L.Who.out{}, L.News.none()) : L.Line}:
  match n x:
    case L.News{+a, +s, +c} L.Line{+l, +rev, +room, True{}}:
      +z = {L.Line{l, rev, room, True{}} : L.Line}
      %Equal.sym(L.Went, L.Line.go(fs, L.What.answer{}, L.Who.out{}, z), L.Went{z, Nil{}}, go(fs, L.What.answer{}, z, h)) : {L.Went.first(_, L.Who.out{}, L.News{a, s, c}) == L.Line.keep(z, L.Who.out{}, L.News.none()) : L.Line}
      %Equal.sym(L.Taken, L.Line.queue(s, z, L.What.submit{}, L.Who.out{}), L.Taken{z, L.Queue.none()}, queue(s, L.What.submit{}, z, h)) : {L.Taken.submits(_, L.Who.out{}, a, c) == L.Line.keep(z, L.Who.out{}, L.News.none()) : L.Line}
      %Equal.sym(L.Taken, L.Line.queue(a, z, L.What.answer{}, L.Who.out{}), L.Taken{z, L.Queue.none()}, queue(a, L.What.answer{}, z, h)) : {L.Taken.answers(_, L.Who.out{}, L.Queue.none(), c) == L.Line.keep(z, L.Who.out{}, L.News.none()) : L.Line}
      %Equal.sym(L.Taken, L.Line.queue(c, z, L.What.cancel{}, L.Who.out{}), L.Taken{z, L.Queue.none()}, queue(c, L.What.cancel{}, z, h)) : {L.Taken.cancels(_, L.Who.out{}, L.Queue.none(), L.Queue.none()) == L.Line.keep(z, L.Who.out{}, L.News.none()) : L.Line}
      {==}
    case L.News{+a, +s, +c} L.Line{+l, +rev, +room, False{}}:
      K.ff({L.Went.first(L.Line.go(fs, L.What.answer{}, L.Who.out{}, L.Line{l, rev, room, False{}}), L.Who.out{}, L.News{a, s, c}) == L.Line.keep(L.Line{l, rev, room, False{}}, L.Who.out{}, L.News.none()) : L.Line}, o)

# The message
# -----------

# the link when the outside heard all
def heard(l: L.Link) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, L.Side{view, keys, open, work, count, wait, awaits, near, _, _, _, _, runs, is_dead}, places, ask, asked, loose, gone}:
      L.Link{main, cap, slots, names, shapes, calls, one, two, L.Side{view, keys, open, work, count, wait, awaits, near, Nil{}, None{}, Nil{}, L.News.none(), runs, is_dead}, places, ask, asked, loose, gone}

def row(l: L.Link, h: Solo(l)) -> {L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})) == L.Line{heard(l), Nil{}, L.Link.cap(l), True{}} : L.Line}:
  match l h:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, Nil{}, None{}, +b2, +b3, +b4, +b5}, +places, +ask, +asked, +loose, +gone} Tuple{+k, _}:
      first(b2, b3, L.Line{L.Link{main, cap, slots, names, shapes, calls, one, two, L.Side{a1, a2, a3, a4, a5, a6, a7, a8, Nil{}, None{}, Nil{}, L.News.none(), b4, b5}, places, ask, asked, loose, gone}, Nil{}, cap, True{}}, k, {==})
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, Con{+d, +ds}, +b1, +b2, +b3, +b4, +b5}, +places, +ask, +asked, +loose, +gone} Tuple{_, Tuple{_, e}}:
      +z = {L.Link{main, cap, slots, names, shapes, calls, one, two, L.Side{a1, a2, a3, a4, a5, a6, a7, a8, Con{d, ds}, b1, b2, b3, b4, b5}, places, ask, asked, loose, gone} : L.Link}
      K.ft({L.Link.line(L.Who.out{}, L.Line.evict(L.Line{z, Nil{}, cap, True{}}, L.Who.out{})) == L.Line{heard(z), Nil{}, cap, True{}} : L.Line}, Equal.cong(L.Us(), Bool, u => L.Us.are(u), Con{d, ds}, Nil{}, e))
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, Nil{}, Some{+u}, +b2, +b3, +b4, +b5}, +places, +ask, +asked, +loose, +gone} Tuple{_, Tuple{e, _}}:
      +z = {L.Link{main, cap, slots, names, shapes, calls, one, two, L.Side{a1, a2, a3, a4, a5, a6, a7, a8, Nil{}, Some{u}, b2, b3, b4, b5}, places, ask, asked, loose, gone} : L.Link}
      K.ft({L.Link.line(L.Who.out{}, L.Line.evict(L.Line{z, Nil{}, cap, True{}}, L.Who.out{})) == L.Line{heard(z), Nil{}, cap, True{}} : L.Line}, Equal.cong(Maybe<&2, Ro.Say<L.Body>>, Bool, v => Maybe.is_some(&2, Ro.Say<L.Body>, v), Some{u}, None{}, e))

# LAW: the message has no entry and no note, and leaves the roles as they are
def message(+l: L.Link, +i: Bool, h: Solo(l)) -> {L.Link.out_of(l, i) == L.Line.out(L.Line{heard(l), Nil{}, L.Link.cap(l), True{}}, i) : L.Out}:
  Equal.cong(L.Line, L.Out, y => L.Line.out(y, i), L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})), L.Line{heard(l), Nil{}, L.Link.cap(l), True{}}, row(l, h))
