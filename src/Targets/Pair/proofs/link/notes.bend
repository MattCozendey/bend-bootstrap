# The notes of a message
# ======================
#
# The law reads all entries first, and then the notes. Here is a message in the making: with one note more, or with more blocks, it is still right.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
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
import ./traces.bend as Tc

def Talks() -> Type:
  Ro.Talk -> Type

def Notes() -> Data:
  List<&2, Ro.Note>

# One note more
# -------------

def note.map(n: Ro.Note, +r: Ro.Run, main: Bool, t: Ro.Talk, -A: Talks(), -B: Talks(), g: @+u: Ro.Talk -> A(u) -> B(u), h: Ro.Note.is_right(n, r, main, t, A)) -> Ro.Note.is_right(n, r, main, t, B):
  match n t:
    case Ro.Note.fork{p, +k, +at} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      match h:
        case Tuple{a, Tuple{b, Tuple{+o, Tuple{c, Tuple{d, x}}}}}:
          Tuple{a, Tuple{b, Tuple{o, Tuple{c, Tuple{d, g(Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, k, Ro.Open{p, o}), work, rest, asked})(x)}}}}}
    case Ro.Note.ready{+k, +at} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      match h:
        case Tuple{+o, Tuple{+v, Tuple{a, Tuple{b, Tuple{c, x}}}}}:
          Tuple{o, Tuple{v, Tuple{a, Tuple{b, Tuple{c, g(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked})(x)}}}}}
    case Ro.Note.none{+k} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      match h:
        case Tuple{a, x}:
          Tuple{a, g(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked})(x)}
    case Ro.Note.drop{+k} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      match h:
        case Tuple{a, x}:
          Tuple{a, g(Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked})(x)}

def app(ns: Notes(), ms: Notes()) -> Notes():
  List.append(&2, Ro.Note, ns, ms)

# LAW: the notes one after the other
def notes.app(ns: Notes(), +n: Ro.Note, +r: Ro.Run, +main: Bool, +t: Ro.Talk, -N: Talks(), h: Ro.Notes.are_right(ns, r, main, t, v => Ro.Note.is_right(n, r, main, v, N))) -> Ro.Notes.are_right(app(ns, [n]), r, main, t, N):
  match ns:
    case Nil{}:
      h
    case Con{+m, +rest}:
      note.map(m, r, main, t, u => Ro.Notes.are_right(rest, r, main, u, v => Ro.Note.is_right(n, r, main, v, N)), u => Ro.Notes.are_right(app(rest, [n]), r, main, u, N), +u => x => notes.app(rest, n, r, main, u, N, x), h)

# With all blocks of the message
# ------------------------------

def Sent.of(s: Ro.Sent) -> Ro.Blocks():
  match s:
    case Ro.Sent{b, _}:
      b

# the talk u with the blocks s
def under(u: Ro.Talk, s: Ro.Sent) -> Ro.Talk:
  match u s:
    case Ro.Talk{got, _, _, wait, open, work, rest, asked} Ro.Sent{sent, lent}:
      Ro.Talk{got, sent, lent, wait, open, work, rest, asked}

# b has all blocks of a
def Grows(-a: Ro.Blocks(), -b: Ro.Blocks()) -> Data:
  Ev.Every(k => Tc.Few(Bo.Item, Ro.Table.get(~Bo.Item, a, k), Ro.Table.get(~Bo.Item, b, k)))

# what no note changes: the cells of the outside, the wait, the responses and the requests
type Frame is Data:
  Frame{got: Ro.Blocks(), wait: Ro.Wait, rest: List<&2, T.Bytes()>, asked: List<&2, T.Bytes()>}

def frame(t: Ro.Talk) -> Frame:
  match t:
    case Ro.Talk{got, _, _, wait, _, _, rest, asked}:
      Frame{got, wait, rest, asked}

def Kin(-t: Ro.Talk, -u: Ro.Talk) -> Data:
  {frame(u) == frame(t) : Frame}

# the notes ns lead from t to u, whatever blocks come later
def Right(+ns: Notes(), +r: Ro.Run, +main: Bool, +t: Ro.Talk, +u: Ro.Talk) -> Type:
  Kin(t, u) & (@+s: Ro.Sent -> @+g: Grows(W.sent(u), Sent.of(s)) -> @-N: Talks() -> N(under(u, s)) -> Ro.Notes.are_right(ns, r, main, under(t, s), N))

# so does the note n
def Step(+n: Ro.Note, +r: Ro.Run, +main: Bool, +u: Ro.Talk, +v: Ro.Talk) -> Type:
  Kin(u, v) & (@+s: Ro.Sent -> @+g: Grows(W.sent(v), Sent.of(s)) -> @-N: Talks() -> N(under(v, s)) -> Ro.Note.is_right(n, r, main, under(u, s), N))

type Gr is Data:
  Gr{a: Ro.Blocks(), b: Ro.Blocks(), c: Ro.Blocks()}

def grows.know(q: Gr) -> Data:
  match q:
    case Gr{a, b, c}:
      K.P2(Grows(a, b), Grows(b, c))

def grows.goal(q: Gr, +k: U32) -> Data:
  match q:
    case Gr{a, _, c}:
      Tc.Few(Bo.Item, Ro.Table.get(~Bo.Item, a, k), Ro.Table.get(~Bo.Item, c, k))

def grows.each(+q: Gr, +h: grows.know(q), +k: U32) -> grows.goal(q, k):
  match q h:
    case Gr{+a, +b, +c} Tuple{+x, +y}:
      Tc.few.then(Bo.Item, Ro.Table.get(~Bo.Item, a, k), Ro.Table.get(~Bo.Item, b, k), Ro.Table.get(~Bo.Item, c, k), Ev.out(j => Tc.Few(Bo.Item, Ro.Table.get(~Bo.Item, a, j), Ro.Table.get(~Bo.Item, b, j)), x, k), Ev.out(j => Tc.Few(Bo.Item, Ro.Table.get(~Bo.Item, b, j), Ro.Table.get(~Bo.Item, c, j)), y, k))

def grows.then(+a: Ro.Blocks(), +b: Ro.Blocks(), +c: Ro.Blocks(), +x: Grows(a, b), +y: Grows(b, c)) -> Grows(a, c):
  Ev.in(~Gr, ~grows.know, ~grows.goal, ~grows.each, Gr{a, b, c}, Tuple{x, y})

def same.know(q: Gr) -> Data:
  Unit

def same.goal(q: Gr, +k: U32) -> Data:
  match q:
    case Gr{a, _, _}:
      Tc.Few(Bo.Item, Ro.Table.get(~Bo.Item, a, k), Ro.Table.get(~Bo.Item, a, k))

def same.each(+q: Gr, +h: Unit, +k: U32) -> same.goal(q, k):
  match q:
    case Gr{+a, _, _}:
      Tc.few.same(Bo.Item, Ro.Table.get(~Bo.Item, a, k))

def grows.same(+a: Ro.Blocks()) -> Grows(a, a):
  Ev.in(~Gr, ~same.know, ~same.goal, ~same.each, Gr{a, a, a}, Unit{})

# LAW: a message with one note more
def right.note(+ns: Notes(), +n: Ro.Note, +r: Ro.Run, +main: Bool, +t: Ro.Talk, +u: Ro.Talk, +v: Ro.Talk, h: Right(ns, r, main, t, u), +g: Grows(W.sent(u), W.sent(v)), s: Step(n, r, main, u, v)) -> Right(app(ns, [n]), r, main, t, v):
  match h s:
    case Tuple{a, h1} Tuple{b, s1}:
      Tuple{Equal.trans(Frame, frame(v), frame(u), frame(t), b, a), +x => +gv => N => nx => notes.app(ns, n, r, main, under(t, x), N, h1(x)(grows.then(W.sent(u), W.sent(v), Sent.of(x), g, gv))(z => Ro.Note.is_right(n, r, main, z, N))(s1(x)(gv)(N)(nx)))}

def under.kin(u: Ro.Talk, s: Ro.Sent) -> Kin(u, under(u, s)):
  match u s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

def sent.under(u: Ro.Talk, s: Ro.Sent) -> {W.sent(under(u, s)) == Sent.of(s) : Ro.Blocks()}:
  match u s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

def under.twice(u: Ro.Talk, s: Ro.Sent, x: Ro.Sent) -> {under(under(u, s), x) == under(u, x) : Ro.Talk}:
  match u s x:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _} Ro.Sent{_, _}:
      {==}

# LAW: a message with more blocks, and no note
def right.blocks(+ns: Notes(), +r: Ro.Run, +main: Bool, +t: Ro.Talk, +u: Ro.Talk, +s0: Ro.Sent, h: Right(ns, r, main, t, u), +g: Grows(W.sent(u), Sent.of(s0))) -> Right(ns, r, main, t, under(u, s0)):
  match h:
    case Tuple{a, h1}:
      Tuple{Equal.trans(Frame, frame(under(u, s0)), frame(u), frame(t), under.kin(u, s0), a), +x => +gv => N => nx => h1(x)(grows.then(W.sent(u), Sent.of(s0), Sent.of(x), g, (%sent.under(u, s0) : Grows(_, Sent.of(x)); gv)))(N)((%under.twice(u, s0, x) : N(_); nx))}

def right.nil(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +s0: Ro.Sent) -> Right(Nil{}, r, main, t, under(t, s0)):
  Tuple{under.kin(t, s0), +x => +gv => N => nx => (%under.twice(t, s0, x) : N(_); nx)}
