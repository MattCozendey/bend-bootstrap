# After a request or a wait there is something to wait for
# ========================================================
#
# A right message whose last word is a request or a wait leaves a talk that waits, and its wait is not over.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../nest.bend as Ne
import ./whole.bend as W
import ./pair_parts.bend as Pp9
import ./pair_talk.bend as Pt9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the last word stops the role
def Last.stops(x: Ro.Last) -> Bool:
  match x:
    case Ro.Last.go{}:
      False{}
    case Ro.Last.ask{_}:
      True{}
    case Ro.Last.wait{_}:
      True{}

def Tell.stops(m: Ro.Tell) -> Bool:
  match m:
    case Ro.Tell{_, _, last}:
      Last.stops(last)

def Waits(b: Bool, +v: Ro.Talk) -> Data:
  So(Tt.so(b, Bool.not(Ro.Wait.is_over(W.wait(v), W.open(v)))))

def And(b: Bool, -N: (Ro.Talk -> Type)) -> Ro.Talk -> Type:
  v => N(v) & Waits(b, v)

# All names of a table are in it
# ------------------------------

def have.more(b: Bool, -x: Ro.Open, m: Maybe<&2, Ro.Open>, h: So(Maybe.is_some(&2, Ro.Open, m))) -> So(Maybe.is_some(&2, Ro.Open, Bool.pick(Maybe<&2, Ro.Open>, b, Some{x}, m))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def all.more(ts: List<&2, U32>, +j: U32, +x: Ro.Open, +os: Ro.Table(Ro.Open), +h: So(Ro.Opens.have_all(ts, os))) -> So(Ro.Opens.have_all(ts, Con{Ro.Row{j, x}, os})):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} +h:
      K.and.i(Ro.Opens.have(Con{Ro.Row{j, x}, os}, t), Ro.Opens.have_all(rest, Con{Ro.Row{j, x}, os}), have.more(U32.is_eq(j, t), x, Ro.Table.get(~Ro.Open, os, t), K.and.l(Ro.Opens.have(os, t), Ro.Opens.have_all(rest, os), h)), all.more(rest, j, x, os, K.and.r(Ro.Opens.have(os, t), Ro.Opens.have_all(rest, os), h)))

def all.names(os: Ro.Table(Ro.Open)) -> So(Ro.Opens.have_all(Ro.Opens.names(os), os)):
  match os:
    case Nil{}:
      {==}
    case Con{Ro.Row{+j, +x}, +rest}:
      K.and.i(Ro.Opens.have(Con{Ro.Row{j, x}, rest}, j), Ro.Opens.have_all(Ro.Opens.names(rest), Con{Ro.Row{j, x}, rest}), (%Equal.sym(Bool, U32.is_eq(j, j), True{}, Q.eq.same(j)) : So(Maybe.is_some(&2, Ro.Open, Bool.pick(Maybe<&2, Ro.Open>, _, Some{x}, Ro.Table.get(~Ro.Open, rest, j)))); {==}),
        all.more(Ro.Opens.names(rest), j, x, rest, all.names(rest)))

def waited(ts: List<&2, U32>, +os: Ro.Table(Ro.Open), h: So(Ro.Opens.have_all(ts, os))) -> So(Ro.Opens.have_all(Ro.Waits.of(ts, os), os)):
  match ts h:
    case Nil{} _:
      all.names(os)
    case Con{_, _} h:
      h

# The last word
# -------------

def ask.waits(r: Ro.Run, -main: Bool, u: Ro.Talk, -bs: Maybe<&2, T.Bytes()>, -N: (Ro.Talk -> Type), h: Ro.Told.ask(r, main, u, bs, N)) -> Ro.Told.ask(r, main, u, bs, And(True{}, N)):
  match r u h:
    case Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Tuple{m, Tuple{q, Tuple{ns, Tuple{e, Tuple{g, n}}}}}:
      Tuple{m, Tuple{q, Tuple{ns, Tuple{e, Tuple{g, Tuple{n, {==}}}}}}}

def wait.waits(+ts: List<&2, U32>, u: Ro.Talk, -N: (Ro.Talk -> Type), h: Ro.Told.wait(ts, u, N)) -> Ro.Told.wait(ts, u, And(True{}, N)):
  match u h:
    case Ro.Talk{_, _, _, _, +os, _, _, _} Tuple{+e, n}:
      Tuple{e, Tuple{n, (%Equal.sym(Bool, Ro.Opens.have_all(Ro.Waits.of(ts, os), os), True{}, waited(ts, os, K.and.r(Ro.List.has_one(Ro.Waits.of(ts, os)), Ro.Opens.have_all(ts, os), e))) : So(Bool.not(Bool.not(_))); {==})}}

def last.waits(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, x: Ro.Last, +r: Ro.Run, +main: Bool, +y: X, +u: Ro.Talk, -N: (Ro.Talk -> Type), h: Ro.Last.is_right(~X, ~read, x, r, main, y, u, N)) -> Ro.Last.is_right(~X, ~read, x, r, main, y, u, And(Last.stops(x), N)):
  match x h:
    case Ro.Last.go{} h:
      Tuple{h, {==}}
    case Ro.Last.ask{Ro.Spot{+a, +n}} h:
      ask.waits(r, main, u, Ro.Bytes.exact(read(y)(a)(n), n), N, h)
    case Ro.Last.wait{+ts} h:
      wait.waits(ts, u, N, h)

def tell.waits(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +y: X, +u: Ro.Talk, -N: (Ro.Talk -> Type), h: Ro.Tell.is_right(~X, ~read, m, r, main, ns, y, u, N)) -> Ro.Tell.is_right(~X, ~read, m, r, main, ns, y, u, And(Tell.stops(m), N)):
  match m h:
    case Ro.Tell{_, +notes, +last} Tuple{+s, Tuple{e, g}}:
      Tuple{s, Tuple{e, Pt9.sent.map(s, u, v => Ro.Notes.are_right(notes, r, main, v, z => Ro.Last.is_right(~X, ~read, last, r, main, y, z, N)), v => Ro.Notes.are_right(notes, r, main, v, z => Ro.Last.is_right(~X, ~read, last, r, main, y, z, And(Last.stops(last), N))),
        +v => a => Pt9.notes.map(notes, r, main, v, z => Ro.Last.is_right(~X, ~read, last, r, main, y, z, N), z => Ro.Last.is_right(~X, ~read, last, r, main, y, z, And(Last.stops(last), N)), +z => b => last.waits(~X, ~read, last, r, main, y, z, N, b), a), g)}}

def lent.out(-N: (Ro.Talk -> Type), -b: Bool, -xs: List<&2, Ro.Spot>, h: Pt9.Next(And(b, N), xs)) -> Sigma<Ro.Talk, v => N(v) & {Ro.Talk.lent(v) == xs : List<&2, Ro.Spot>} & Waits(b, v)>:
  match h:
    case Tuple{v, Tuple{Tuple{n, w}, e}}:
      Tuple{v, Tuple{n, Tuple{e, w}}}

# LAW: Pp.Heard with one fact more
def Heard(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Type:
  @+r: Ro.Run -> @+main: Bool -> @+ns: Bo.Names -> @+m: Ro.Tell -> @+y: X -> @+u: Ro.Talk -> @-N: (Ro.Talk -> Type) -> Ro.Tell.is_right(~X, ~read, m, r, main, ns, y, u, N) ->
    Sigma<Ro.Talk, v => N(v) & {Ro.Talk.lent(v) == Ne.Entries.lend(Pp9.entries(m), Ro.Talk.lent(u)) : List<&2, Ro.Spot>} & Waits(Tell.stops(m), v)>

def heard(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Heard(~X, ~read):
  +r => +main => +ns => +m => +y => +u => N => h => lent.out(N, Tell.stops(m), Ne.Entries.lend(Pp9.entries(m), Ro.Talk.lent(u)), Pt9.message(~X, ~read, r, main, ns, m, y, u, And(Tell.stops(m), N), tell.waits(~X, ~read, m, r, main, ns, y, u, N, h)))

# a use with real types, so that our solver checks the templates above
def real(-u: Unit) -> Heard(~Unit, ~Pt9.nothing):
  heard(~Unit, ~Pt9.nothing)
