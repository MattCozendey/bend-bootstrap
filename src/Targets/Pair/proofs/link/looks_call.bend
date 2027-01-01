# What a side looks at when a call comes
# ======================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./marks.bend as Ma
import ./marks_call.bend as Mc
import ./looks.bend as Lk
import ./looks_ops.bend as Mo
import ./looks_end.bend as Me
import ./looks_new.bend as Mn

def nears(b: Bool, +v: L.Who, +u: L.Who, +l: L.Link, +c: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.nears(b, l, u, c)):
  match b:
    case True{}:
      +s = {L.Link.side(l, u) : L.Side}
      +t = {L.Marks.add(L.Side.near(s), c) : L.Marks()}
      Mn.set(v, l, u, L.Side.with_near(s, t), h, Mo.mark.near(s, t))
    case False{}:
      h

def send(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +w: L.Who, -other: L.Link -> L.Link, +h: Lk.Looks(v, l), ih: Lk.Looks(v, other(l))) -> Lk.Looks(v, L.Link.send(b, l, c, w, other)):
  match b:
    case True{}:
      +x = L.Link.call(l, c)
      +m = {L.Link.edit(l, c, y => L.Call.with_runs(y, L.Runs.new{w})) : L.Link}
      +s = {L.Side.add_work(L.Link.side(m, w), c) : L.Side}
      +n = {L.Link.set(m, w, s) : L.Link}
      Mo.right(v, n, L.Link.push(n, w, False{}, L.What.submit{}, c), Mo.push(v, n, w, False{}, L.What.submit{}, c, Mn.set(v, m, w, s, Mo.right(v, l, m, Mo.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), v, l, c, L.Call.with_runs(x, L.Runs.new{w}), h)), Mo.work.near(L.Link.side(m, w), c))))
    case False{}:
      ih

def no(+v: L.Who, +l: L.Link, +c: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.no(l, c)):
  Me.answer(v, l, c, L.Answer.local{}, h)

def placed(l: L.Link, v: L.Who, -x: List<&2, L.Who>, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.with_places(l, x)):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      h
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      h
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      h

def offered(+v: L.Who, +u: L.Who, +m: L.Link, +c: U32, +w: L.Who, +b: Bool, +h: Lk.Looks(v, L.Link.nears(L.Link.can(m, w, c), m, u, c))) -> Lk.Looks(v, L.Link.send(b, L.Link.nears(L.Link.can(m, w, c), m, u, c), c, w, k => L.Link.no(k, c))):
  +n = {L.Link.nears(L.Link.can(m, w, c), m, u, c) : L.Link}
  send(b, v, n, c, w, k => L.Link.no(k, c), h, no(v, n, c, h))

def offer(b: Bool, +v: L.Who, +u: L.Who, +l: L.Link, +c: U32, +h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.offer(b, l, c, u)):
  match b:
    case False{}:
      no(v, l, c, h)
    case True{}:
      Mc.takes(l, (+w) => (+m) => L.Link.send(Bool.not(L.Who.is_same(u, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, u, c), c, w, k => L.Link.no(k, c)), m => L.Link.no(m, c), m => Lk.Looks(v, m), m => Lk.Looks(v, m), h,
        +x => i => placed(l, v, x, i),
        +w => +m => i => offered(v, u, m, c, w, Bool.not(L.Who.is_same(u, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), nears(L.Link.can(m, w, c), v, u, m, c, i)),
        i => no(v, l, c, i))

def part(p: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.part(l, p, c)):
  match p:
    case Some{+k}:
      +x = L.Link.call(l, k)
      +y = {L.Call.with_parts(x, L.Marks.add(L.Call.parts(x), c)) : L.Call}
      +b = {L.Dict.has(~L.Call, L.Link.calls(l), k) : Bool}
      Mo.right(v, l, L.Link.edit.if(b, l, k, y), Mo.edit.if(b, v, l, k, y, h))
    case None{}:
      h

def opened(+v: L.Who, +l: L.Link, +w: L.Who, +t: U32, +c: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.open(l, w, t, c)):
  +s = {L.Link.side(l, w) : L.Side}
  +o = {Tr.Tree.add(~U32, L.Side.open(s), t, c) : L.Dict(U32)}
  Mn.set(v, l, w, L.Side.with_open(s, o), h, Mo.open.near(s, o))

def added(l: L.Link, +x: L.Call, v: L.Who, h: Lk.Looks(v, l)) -> Lk.Looks(v, Mc.Named.link(L.Link.add(l, x))):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      h
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      h
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      h

def forked(n: L.Named, +v: L.Who, +w: L.Who, +t: U32, +p: Maybe<&2, U32>, +b: Bool, h: Lk.Looks(v, Mc.Named.link(n))) -> Lk.Looks(v, L.Named.fork(n, w, t, p, b)):
  match n:
    case L.Named{+l, +c}:
      +k = {L.Link.open(l, w, t, c) : L.Link}
      offer(b, v, w, L.Link.part(k, p, c), c, part(p, v, k, c, opened(v, l, w, t, c, h)))

# LAW: an offer of a role
def fork(+v: L.Who, +l: L.Link, +w: L.Who, +p: Maybe<&2, U32>, +t: U32, +at: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.fork(l, w, p, t, at)):
  +n = {L.Link.node(l, w, at) : U32}
  +x = {L.Call{n, w, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  +k = {L.Link.use(l, n) : L.Link}
  forked(L.Link.add(k, x), v, w, t, p, L.Under.is_ok(p, l, w), added(k, x, v, Mn.use(v, l, n, h)))

def serve(+v: L.Who, +l: L.Link, +c: U32, +w: L.Who, +h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.serve(c, w, l)):
  send(L.Link.can(l, w, c), v, l, c, w, (+m) => L.Link.send(L.Link.can(m, L.Who.two{}, c), m, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c))), h,
    send(L.Link.can(l, L.Who.two{}, c), v, l, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c)), h,
      send(L.Link.can(l, L.Who.one{}, c), v, l, c, L.Who.one{}, j => L.Link.no(j, c), h, no(v, l, c, h))))

def served(n: L.Named, +v: L.Who, +t: U32, h: Lk.Looks(v, Mc.Named.link(n))) -> Lk.Looks(v, L.Named.serve(n, t)):
  match n:
    case L.Named{+l, +c}:
      +k = {L.Link.open(l, L.Who.out{}, t, c) : L.Link}
      Mc.takes(k, w => m => L.Link.serve(c, w, m), m => L.Link.serve(c, L.Who.two{}, m), m => Lk.Looks(v, m), m => Lk.Looks(v, m), opened(v, l, L.Who.out{}, t, c, h),
        +x => i => placed(k, v, x, i), +w => +m => i => serve(v, m, c, w, i), i => serve(v, k, c, L.Who.two{}, i))

# LAW
def submit(+v: L.Who, +l: L.Link, +t: U32, +root: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.submit(l, t, root)):
  +n = {L.Link.node(l, L.Who.out{}, root) : U32}
  +x = {L.Call{n, L.Who.out{}, t, None{}, None{}, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  +k = {L.Link.use(l, n) : L.Link}
  served(L.Link.add(k, x), v, t, added(k, x, v, Mn.use(v, l, n, h)))

def note(n: Ro.Note, +v: L.Who, +w: L.Who, +l: L.Link, +h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.note(n, w, l)):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork(v, l, w, p, t, at, h)
    case Ro.Note.ready{+c, +at}:
      Me.ended(v, l, c, L.Answer.value{L.Link.node(l, w, at)}, h)
    case Ro.Note.none{+c}:
      Me.ended(v, l, c, L.Answer.local{}, h)
    case Ro.Note.drop{+t}:
      Mn.drop(L.Link.by_ticket(l, w, t), v, l, h)

def notes(ns: List<&2, Ro.Note>, +v: L.Who, +w: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.notes(ns, w, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      notes(rest, v, w, L.Link.note(n, w, l), note(n, v, w, l, h))

# LAW: all that a role says in a step
def told(+v: L.Who, +l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.told(l, w, ps, ns, x, q)):
  +m = {L.Link.parts(ps, w, l) : L.Link}
  Mn.last(x, v, w, L.Link.notes(ns, w, m), q, notes(ns, v, w, m, Mn.parts(ps, v, w, l, h)))

def say(s: Ro.Say<L.Body>, +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.say(s, l)):
  match s:
    case Ro.Say.begin{+i}:
      Mn.user(v, l, Ro.Say.begin{i}, h)
    case Ro.Say.response{+r}:
      Mn.user(v, l, Ro.Say.response{r}, h)
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}}:
      submit(v, L.Link.blocks(ss, L.Who.out{}, l), t, root, Mn.blocks(ss, v, L.Who.out{}, l, h))
    case Ro.Say.cancel{+t}:
      Mn.drop(L.Link.by_ticket(l, L.Who.out{}, t), v, l, h)
    case Ro.Say.local{+c}:
      Me.ended(v, l, c, L.Answer.local{}, h)
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      +m = {L.Link.blocks(ss, L.Who.out{}, l) : L.Link}
      Me.ended(v, m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}, Mn.blocks(ss, v, L.Who.out{}, l, h))
    case Ro.Say.evict{+cells}:
      Mn.unkeys(cells, v, L.Who.out{}, l, h)
    case Ro.Say.welcome{_}:
      h

# LAW: all that the outside says
def says(ss: List<&2, Ro.Say<L.Body>>, +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.says(ss, l)):
  match ss:
    case Nil{}:
      h
    case Con{+s, +rest}:
      says(rest, v, L.Link.say(s, l), say(s, v, l, h))
