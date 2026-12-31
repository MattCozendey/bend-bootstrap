# After a stop all watched frames are notes
# =========================================
#
# A task of the program has entries, which are offers, and frames that it has only noted. Halt of ../../Machine/group.bend gives up the offers: the frames stay in the list of the lane, and the collection moves them. So the list of a stop
# (N.Halted.watched) is the entries, then the notes, all of them as notes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Words() -> Data:
  List<&2, Nt.Wd>

# the frame of an entry, as a note
def Note(e: S.Entry) -> S.Noted:
  match e:
    case S.Entry.closed{f, fs}:
      S.Noted{f, fs}
    case S.Entry{_, _, S.Phase.self{Nc.Beside{_, _, _, g, _, js}}, fs}:
      S.Noted{g, List.append(&2, Fl.Frame, js, fs)}
    case S.Entry{_, o, _, fs}:
      S.Noted{S.Offer.frame(o), fs}

def Notes(es: List<&2, S.Entry>, xs: List<&2, S.Noted>) -> List<&2, S.Noted>:
  match es:
    case Nil{}:
      xs
    case Con{e, rest}:
      Con{Note(e), Notes(rest, xs)}

def Frames(x: S.Noted) -> S.Frames():
  match x:
    case S.Noted{f, fs}:
      Con{f, fs}

def watch(e: S.Entry) -> {S.Entry.watch(e) == Frames(Note(e)) : S.Frames()}:
  match e:
    case S.Entry.closed{_, _}:
      {==}
    case S.Entry{_, _, S.Phase.self{Nc.Beside{_, _, _, _, _, _}}, _}:
      {==}
    case S.Entry{_, _, S.Phase.open{}, _}:
      {==}
    case S.Entry{_, _, S.Phase.given{}, _}:
      {==}

def joined(x: S.Noted, +f: S.Frames(), +fs: List<&2, S.Frames()>, +xs: List<&2, S.Noted>, +a: {f == Frames(x) : S.Frames()}, +b: {fs == S.Watched.noted(xs) : List<&2, S.Frames()>}) -> {Con{f, fs} == S.Watched.noted(Con{x, xs}) : List<&2, S.Frames()>}:
  match x:
    case S.Noted{+g, +gs}:
      %Equal.sym(S.Frames(), f, Con{g, gs}, a) : {Con{_, fs} == Con{Con{g, gs}, S.Watched.noted(xs)} : List<&2, S.Frames()>}
      %Equal.sym(List<&2, S.Frames()>, fs, S.Watched.noted(xs), b) : {Con{Con{g, gs}, _} == Con{Con{g, gs}, S.Watched.noted(xs)} : List<&2, S.Frames()>}
      {==}

# LEMMA: the same frames
def same(es: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> {S.Watched.entries(es, S.Watched.noted(xs)) == S.Watched.noted(Notes(es, xs)) : List<&2, S.Frames()>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      joined(Note(e), S.Entry.watch(e), S.Watched.entries(rest, S.Watched.noted(xs)), Notes(rest, xs), watch(e), same(rest, xs))

def count(es: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> {Nat.add(List.length(&2, S.Entry, es), List.length(&2, S.Noted, xs)) == List.length(&2, S.Noted, Notes(es, xs)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(List.length(&2, S.Entry, rest), List.length(&2, S.Noted, xs)), List.length(&2, S.Noted, Notes(rest, xs)), count(rest, xs))

# Where they are
# --------------

# the note x is a frame of the call c, above the n frames of the one before it
def Placed(x: S.Noted, +c: Ss.Call, +n: Nat) -> Data:
  match x:
    case S.Noted{+f, +fs}:
      Gc.And(N.On(S.Call.frames(c), Con{f, fs}), Gc.Le(n, List.length(&2, Fl.Frame, fs)))

def on(+js: S.Frames(), +fs: S.Frames(), h: S.On(js, fs)) -> N.On(js, fs):
  match h:
    case Tuple{+us, +e}:
      (us, e)

def longer(js: S.Frames(), +fs: S.Frames()) -> Gc.Le(List.length(&2, Fl.Frame, fs), List.length(&2, Fl.Frame, List.append(&2, Fl.Frame, js, fs))):
  match js:
    case Nil{}:
      K.le.refl(List.length(&2, Fl.Frame, fs))
    case Con{_, +rest}:
      K.le.trans(List.length(&2, Fl.Frame, fs), List.length(&2, Fl.Frame, List.append(&2, Fl.Frame, rest, fs)), 1n+List.length(&2, Fl.Frame, List.append(&2, Fl.Frame, rest, fs)), longer(rest, fs), L.le.up(1n, List.length(&2, Fl.Frame, List.append(&2, Fl.Frame, rest, fs))))

def placed(e: S.Entry, +bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +n: Nat, +le: {Nat.is_le(n, List.length(&2, Fl.Frame, S.Entry.under(e))) == True{} : Bool}, h: S.Entry.fine(bs, s, S.Point.call{c}, e)) -> Placed(Note(e), c, n):
  match e le h:
    case S.Entry.closed{+f, +fs} l o:
      (on(S.Call.frames(c), Con{f, fs}, o), l)
    case S.Entry{_, _, S.Phase.self{Nc.Beside{_, _, _, +g, _, +js}}, +fs} +l Tuple{_, Tuple{_, Tuple{_, Tuple{_, o}}}}:
      (on(S.Call.frames(c), Con{g, List.append(&2, Fl.Frame, js, fs)}, o), K.le.trans(n, List.length(&2, Fl.Frame, fs), List.length(&2, Fl.Frame, List.append(&2, Fl.Frame, js, fs)), l, longer(js, fs)))
    case S.Entry{_, +o1, S.Phase.open{}, +fs} l Tuple{_, o}:
      (on(S.Call.frames(c), Con{S.Offer.frame(o1), fs}, o), l)
    case S.Entry{_, +o1, S.Phase.given{}, +fs} l Tuple{_, o}:
      (on(S.Call.frames(c), Con{S.Offer.frame(o1), fs}, o), l)

# how many frames it waits on
def Deep(x: S.Noted) -> Nat:
  match x:
    case S.Noted{_, fs}:
      1n+List.length(&2, Fl.Frame, fs)

def deep(e: S.Entry) -> {S.Entry.depth(e) == Deep(Note(e)) : Nat}:
  match e:
    case S.Entry.closed{_, _}:
      {==}
    case S.Entry{_, _, S.Phase.self{Nc.Beside{_, _, _, _, _, _}}, _}:
      {==}
    case S.Entry{_, _, S.Phase.open{}, _}:
      {==}
    case S.Entry{_, _, S.Phase.given{}, _}:
      {==}

def cons(x: S.Noted, +c: Ss.Call, +n: Nat, +xs: List<&2, S.Noted>, a: Placed(x, c, n), b: N.Noted.fine(xs, c, Deep(x))) -> N.Noted.fine(Con{x, xs}, c, n):
  match x a b:
    case S.Noted{_, _} a0 b0:
      (a0, b0)

# LEMMA: all of them are frames of the call, from the outer one on
def fine(es: List<&2, S.Entry>, +bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +n: Nat, +xs: List<&2, S.Noted>, h: S.Entries.fine(es, bs, s, S.Point.call{c}, n), g: N.Noted.fine(xs, c, N.Entries.deep(es, n))) -> N.Noted.fine(Notes(es, xs), c, n):
  match es h g:
    case Nil{} _ g0:
      g0
    case Con{+e, +rest} Tuple{le, Tuple{fe, fr}} g0:
      cons(Note(e), c, n, Notes(rest, xs), placed(e, bs, s, c, n, le, fe), (%deep(e) : N.Noted.fine(Notes(rest, xs), c, _); fine(rest, bs, s, c, S.Entry.depth(e), xs, fr, g0)))

# LEMMA: what the task of the program watches is what a stop watches. n: how many there are, as the slice says
def watched(+es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +w: Nt.Wd, +m: Words(), +shown: List<&2, Gc.Spot>, +sp: S.Space, h: S.Entries.fine(es, bs, s, S.Point.call{c}, 0n), +g: N.Noted.fine(xs, c, N.Entries.deep(es, 0n)), +ro: N.Room.now(m, sp, N.Task.count(None{}, es, xs)), +ke: N.Room.keeps(m, sp, 0n),
  +wt: N.Watched.at(S.Watched.entries(es, S.Watched.noted(xs)), m, S.Space.lay(sp), shown, S.Space.watch(sp, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c)))) -> N.Halted.watched(c, w, Notes(es, xs), m, shown, sp):
  (fine(es, bs, s, c, 0n, xs, h, g), (((%count(es, xs) : N.Room.now(m, sp, _); ro), ke), (%same(es, xs) : N.Watched.at(_, m, S.Space.lay(sp), shown, S.Space.watch(sp, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))); wt)))
