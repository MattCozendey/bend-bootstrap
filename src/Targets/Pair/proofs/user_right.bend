# A right main with its user
# ==========================
#
# session runs a machine X that is a main alone with its user: he gives the input and the responses, and no value for a call. LEMMA run: when X is a right main
# (Role.goes of ../role.bend), each request that the user has seen is the next one of the book (Asked), and an end is a trace of the book, or X gave up when each
# request had its response. When X is due, n steps are enough for the end (P5). The use: X is the pair of nest.bend.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../../shared/roles/proofs/goes_slot.bend as Gs
import ../Model/host.bend as H
import ../body.bend as B
import ../role.bend as Ro
import ../read.bend as Rd
import ../nest.bend as N
import ../../Wasm/Model/host.bend as Wh
import ./link/message.bend as Me
import ./right_facts.bend as Rf

def Bs() -> Data:
  List<&2, T.Bytes()>

def MB() -> Data:
  Maybe<&2, T.Bytes()>

def Row() -> Data:
  List<&2, Ro.Say<T.Bytes()>>

def Cat(xs: Bs(), ys: Bs()) -> Bs():
  List.append(&2, T.Bytes(), xs, ys)

# The session
# -----------

# qs: the requests until then
type Run is Data:
  Run.end{qs: Bs(), o: Oc.Outcome}
  # n steps are not enough
  Run.short{qs: Bs()}
  # a message with a note or a wait, one that has no meaning, or a forbidden write
  Run.other{}

def asked(~X: Data, q: MB(), rs: Bs(), qs: Bs(), more: Row() -> Bs() -> Bs() -> Run) -> Run:
  match q rs:
    case Some{q} Con{r, rest}: more([Ro.Say.response{r}])(rest)(Cat(qs, [q]))
    case Some{q} Nil{}: Run.end{Cat(qs, [q]), Oc.Outcome.yield{Nil{}}}
    case None{} _: Run.other{}

def heard(~X: Data, ~read: X -> Nat -> Nat -> MB(), w: Maybe<&2, Ro.Tell>, x: X, rs: Bs(), qs: Bs(), more: Row() -> Bs() -> Bs() -> Run) -> Run:
  match w:
    case Some{Ro.Tell{_, Nil{}, Ro.Last.ask{Ro.Spot{a, n}}}}: asked(~X, read(x)(a)(n), rs, qs, more)
    case Some{Ro.Tell{_, Nil{}, Ro.Last.go{}}}: more(Nil{})(rs)(qs)
    case _: Run.other{}

def pulse(~X: Data, ~read: X -> Nat -> Nat -> MB(), m: Maybe<&2, H.Pulse<X>>, rs: Bs(), qs: Bs(), more: X -> Row() -> Bs() -> Bs() -> Run) -> Run:
  match m:
    case Some{H.Pulse.reply{+x, bs}}: heard(~X, ~read, Rd.Tell.read(bs), x, rs, qs, more(x))
    case Some{H.Pulse.end{_, o}}: Run.end{qs, o}
    case None{}: Run.other{}

def session(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, n: Nat, +f: Nat, x: X, row: Row(), rs: Bs(), qs: Bs()) -> Run:
  match n:
    case 0n: Run.short{qs}
    case 1n+m: pulse(~X, ~read, drive(N.Live.none())(False{})(f)(x)(Ro.Says.bytes(row)), rs, qs, y => row => rs => qs => session(~X, ~read, ~drive, m, f, y, row, rs, qs))

# More steps
# ----------

def is_end(x: Run) -> Bool:
  match x:
    case Run.end{_, _}: True{}
    case _: False{}

def Ends(x: Run) -> Data:
  {is_end(x) == True{} : Bool}

def More(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +n: Nat, +k: Nat, +f: Nat) -> Type:
  @+y: X -> @+row: Row() -> @+rs: Bs() -> @+qs: Bs() -> Ends(session(~X, ~read, ~drive, n, f, y, row, rs, qs)) ->
    {session(~X, ~read, ~drive, Nat.add(n, k), f, y, row, rs, qs) == session(~X, ~read, ~drive, n, f, y, row, rs, qs) : Run}

def Same(-a: Run, -b: Run) -> Type:
  Ends(a) -> {b == a : Run}

def Go(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +n: Nat, +f: Nat, +y: X) -> Row() -> Bs() -> Bs() -> Run:
  row => rs => qs => session(~X, ~read, ~drive, n, f, y, row, rs, qs)

def asked.stays(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +n: Nat, +k: Nat, +f: Nat, +y: X, q: MB(), rs: Bs(), +qs: Bs(), ih: More(~X, ~read, ~drive, n, k, f)) ->
  Same(asked(~X, q, rs, qs, Go(~X, ~read, ~drive, n, f, y)), asked(~X, q, rs, qs, Go(~X, ~read, ~drive, Nat.add(n, k), f, y))):
  match q rs:
    case Some{+r} Con{+x, +rest}: h => ih(y)([Ro.Say.response{x}])(rest)(Cat(qs, [r]))(h)
    case Some{_} Nil{}: h => {==}
    case None{} _: h => {==}

def heard.stays(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +n: Nat, +k: Nat, +f: Nat, w: Maybe<&2, Ro.Tell>, +y: X, +rs: Bs(), +qs: Bs(), ih: More(~X, ~read, ~drive, n, k, f)) ->
  Same(heard(~X, ~read, w, y, rs, qs, Go(~X, ~read, ~drive, n, f, y)), heard(~X, ~read, w, y, rs, qs, Go(~X, ~read, ~drive, Nat.add(n, k), f, y))):
  match w:
    case Some{Ro.Tell{_, Nil{}, Ro.Last.ask{Ro.Spot{+a, +m}}}}: asked.stays(~X, ~read, ~drive, n, k, f, y, read(y)(a)(m), rs, qs, ih)
    case Some{Ro.Tell{_, Nil{}, Ro.Last.go{}}}: h => ih(y)(Nil{})(rs)(qs)(h)
    case Some{Ro.Tell{_, Nil{}, Ro.Last.wait{_}}}: h => {==}
    case Some{Ro.Tell{_, Con{_, _}, _}}: h => {==}
    case None{}: h => {==}

def pulse.stays(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +n: Nat, +k: Nat, +f: Nat, m: Maybe<&2, H.Pulse<X>>, +rs: Bs(), +qs: Bs(), ih: More(~X, ~read, ~drive, n, k, f)) ->
  Same(pulse(~X, ~read, m, rs, qs, y => Go(~X, ~read, ~drive, n, f, y)), pulse(~X, ~read, m, rs, qs, y => Go(~X, ~read, ~drive, Nat.add(n, k), f, y))):
  match m:
    case Some{H.Pulse.reply{+y, +bs}}: heard.stays(~X, ~read, ~drive, n, k, f, Rd.Tell.read(bs), y, rs, qs, ih)
    case Some{H.Pulse.end{_, _}}: h => {==}
    case None{}: h => {==}

# LEMMA: a session that ended does so with more steps
def session.stays(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, n: Nat, +k: Nat, +f: Nat, +x: X, +row: Row(), +rs: Bs(), +qs: Bs(), h: Ends(session(~X, ~read, ~drive, n, f, x, row, rs, qs))) ->
  {session(~X, ~read, ~drive, Nat.add(n, k), f, x, row, rs, qs) == session(~X, ~read, ~drive, n, f, x, row, rs, qs) : Run}:
  match n:
    case 0n: K.ff({session(~X, ~read, ~drive, k, f, x, row, rs, qs) == Run.short{qs} : Run}, h)
    case 1n+(+m): pulse.stays(~X, ~read, ~drive, m, k, f, drive(N.Live.none())(False{})(f)(x)(Ro.Says.bytes(row)), rs, qs, +y => +row => +rs => +qs => g => session.stays(~X, ~read, ~drive, m, k, f, y, row, rs, qs, g))(h)

# What it gives
# -------------

# the end o after the requests qs
def Fate(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +due: Bool, +qs: Bs(), o: Oc.Outcome) -> Data:
  match o:
    case Oc.Outcome.not_done{}: K.P2(Rf.Yes(Nat.is_le(Rf.Len(qs), Rf.Len(rs))), {due == False{} : Bool})
    case Oc.Outcome.halt{_, out}: Rf.Gives(p, i, rs, Sn.Session.Trace.halt{qs, out})
    case Oc.Outcome.yield{_}: Rf.Gives(p, i, rs, Sn.Session.Trace.yield{qs})
    case _: Rf.Yes(Nat.is_le(Rf.Len(qs), Rf.Len(rs)))

def Told(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +due: Bool, x: Run) -> Type:
  match x:
    case Run.end{+qs, o}: Rf.Asked(p, i, rs, qs) & Rf.Yes(Nat.is_le(Rf.Len(qs), 1n+Rf.Len(rs))) & Fate(p, i, rs, due, qs, o)
    case Run.short{+qs}: Rf.Asked(p, i, rs, qs) & Rf.Yes(Nat.is_le(Rf.Len(qs), Rf.Len(rs))) & {due == False{} : Bool}
    case Run.other{}: Unit

# Lists
# -----

def len.cat(xs: Bs(), +ys: Bs()) -> {Rf.Len(Cat(xs, ys)) == Nat.add(Rf.Len(xs), Rf.Len(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(Nat, Nat, n => 1n+n, Rf.Len(Cat(rest, ys)), Nat.add(Rf.Len(rest), Rf.Len(ys)), len.cat(rest, ys))

def len.more(xs: Bs(), +q: T.Bytes()) -> {Rf.Len(Cat(xs, [q])) == 1n+Rf.Len(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(Nat, Nat, n => 1n+n, Rf.Len(Cat(rest, [q])), 1n+Rf.Len(rest), len.more(rest, q))

def cat.nil(xs: Bs()) -> {Cat(xs, Nil{}) == xs : Bs()}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(Bs(), Bs(), l => Con{x, l}, Cat(rest, Nil{}), rest, cat.nil(rest))

def cat.one(xs: Bs(), +r: T.Bytes(), +ys: Bs()) -> {Cat(xs, Con{r, ys}) == Cat(Cat(xs, [r]), ys) : Bs()}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(Bs(), Bs(), l => Con{x, l}, Cat(rest, Con{r, ys}), Cat(Cat(rest, [r]), ys), cat.one(rest, r, ys))

def take.all(xs: Bs(), +ys: Bs()) -> {Rf.Take(Cat(xs, ys), Rf.Len(xs)) == xs : Bs()}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} Con{_, _}: {==}
    case Con{+x, +rest} +zs: Equal.cong(Bs(), Bs(), l => Con{x, l}, Rf.Take(Cat(rest, zs), Rf.Len(rest)), rest, take.all(rest, zs))

# the first k + 1 are those of xs, when k is below its length
def take.old(xs: Bs(), k: Nat, +q: T.Bytes(), h: Rf.Yes(Nat.is_lt(k, Rf.Len(xs)))) -> {Rf.Take(Cat(xs, [q]), 1n+k) == Rf.Take(xs, 1n+k) : Bs()}:
  match xs k:
    case Nil{} +j: K.lt.zero({Rf.Take([q], 1n+j) == Rf.Take(Nil{}, 1n+j) : Bs()}, j, h)
    case Con{+x, Nil{}} 0n: {==}
    case Con{+x, Con{_, _}} 0n: {==}
    case Con{+x, +rest} 1n++j: Equal.cong(Bs(), Bs(), l => Con{x, l}, Rf.Take(Cat(rest, [q]), 1n+j), Rf.Take(rest, 1n+j), take.old(rest, j, q, h))

def take.new(xs: Bs(), +q: T.Bytes()) -> {Rf.Take(Cat(xs, [q]), 1n+Rf.Len(xs)) == Cat(xs, [q]) : Bs()}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(Bs(), Bs(), l => Con{x, l}, Rf.Take(Cat(rest, [q]), 1n+Rf.Len(rest)), Cat(rest, [q]), take.new(rest, q))

def top.is(k: Nat, n: Nat, h: Rf.Yes(Nat.is_lt(k, 1n+n)), g: {Nat.is_lt(k, n) == False{} : Bool}) -> {n == k : Nat}:
  match k n:
    case 0n 0n: {==}
    case 0n 1n++m: K.ft({1n+m == 0n : Nat}, g)
    case 1n++j 0n: K.lt.zero({0n == 1n+j : Nat}, j, h)
    case 1n++j 1n++m: Equal.cong(Nat, Nat, x => 1n+x, m, j, top.is(j, m, h, g))

# One request more
# ----------------

def Next(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +qs: Bs(), +q: T.Bytes()) -> Data:
  Rf.Gives(p, i, Rf.Take(rs, Rf.Len(qs)), Sn.Session.Trace.yield{Cat(qs, [q])})

def asked.at(b: Bool, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +qs: Bs(), +q: T.Bytes(), a: Rf.Asked(p, i, rs, qs), g: Next(p, i, rs, qs, q), +k: Nat, +l: Rf.Yes(Nat.is_lt(k, 1n+Rf.Len(qs))), +e: {Nat.is_lt(k, Rf.Len(qs)) == b : Bool}) ->
  Rf.Gives(p, i, Rf.Take(rs, k), Sn.Session.Trace.yield{Rf.Take(Cat(qs, [q]), 1n+k)}):
  match b:
    case True{}:
      %Equal.sym(Bs(), Rf.Take(Cat(qs, [q]), 1n+k), Rf.Take(qs, 1n+k), take.old(qs, k, q, e)) : Rf.Gives(p, i, Rf.Take(rs, k), Sn.Session.Trace.yield{_})
      a(k)(e)
    case False{}:
      %top.is(k, Rf.Len(qs), l, e) : Rf.Gives(p, i, Rf.Take(rs, _), Sn.Session.Trace.yield{Rf.Take(Cat(qs, [q]), 1n+_)})
      %Equal.sym(Bs(), Rf.Take(Cat(qs, [q]), 1n+Rf.Len(qs)), Cat(qs, [q]), take.new(qs, q)) : Rf.Gives(p, i, Rf.Take(rs, Rf.Len(qs)), Sn.Session.Trace.yield{_})
      g

def asked.more(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +qs: Bs(), +q: T.Bytes(), a: Rf.Asked(p, i, rs, qs), g: Next(p, i, rs, qs, q)) -> Rf.Asked(p, i, rs, Cat(qs, [q])):
  +k => +l => asked.at(Nat.is_lt(k, Rf.Len(qs)), p, i, rs, qs, q, a, g, k, (%len.more(qs, q) : Rf.Yes(Nat.is_lt(k, _)); l), {==})

def asked.none(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs()) -> Rf.Asked(p, i, rs, Nil{}):
  +k => l => K.lt.zero(Rf.Gives(p, i, Rf.Take(rs, k), Sn.Session.Trace.yield{Rf.Take(Nil{}, 1n+k)}), k, l)

# What the user still sends
# -------------------------

def Fits(+f: Nat, +fuel: Nat, +long: Nat, row: Row()) -> Data:
  Rf.Yes(Nat.is_le(fuel, f) && Nat.is_le(Ro.size(Ro.Says.bytes(row)), long))

def All(+f: Nat, +fuel: Nat, +long: Nat, rs: Bs()) -> Data:
  match rs:
    case Nil{}: Unit
    case Con{r, rest}: K.P2(Fits(f, fuel, long, [Ro.Say.response{r}]), All(f, fuel, long, rest))

# the steps to come have fuel enough for a role that is due
def Fed(due: Bool, +f: Nat, +fuel: Nat, +long: Nat, rs: Bs()) -> Data:
  match due:
    case True{}: K.P2(Fits(f, fuel, long, Nil{}), All(f, fuel, long, rs))
    case False{}: Unit

def Met(due: Bool, +f: Nat, +fuel: Nat, +long: Nat, row: Row()) -> Data:
  match due:
    case True{}: Fits(f, fuel, long, row)
    case False{}: Unit

def met.is(due: Bool, +f: Nat, +fuel: Nat, +long: Nat, +most: Nat, +row: Row(), h: Met(due, f, fuel, long, row)) -> Ro.Due.is_met(Ro.Due{due, fuel, long, most}, f, Ro.size(Ro.Says.bytes(row))):
  match due:
    case True{}: h
    case False{}: h

def fed.go(due: Bool, +f: Nat, +fuel: Nat, +long: Nat, +rs: Bs(), h: Fed(due, f, fuel, long, rs)) -> Met(due, f, fuel, long, Nil{}):
  match due:
    case True{}:
      (a, _) = h
      a
    case False{}: Unit{}

def fed.row(due: Bool, +f: Nat, +fuel: Nat, +long: Nat, +r: T.Bytes(), +rs: Bs(), h: Fed(due, f, fuel, long, Con{r, rs})) -> Met(due, f, fuel, long, [Ro.Say.response{r}]):
  match due:
    case True{}:
      (_, h1) = h
      (a, _) = h1
      a
    case False{}: Unit{}

def fed.rest(due: Bool, +f: Nat, +fuel: Nat, +long: Nat, +r: T.Bytes(), +rs: Bs(), h: Fed(due, f, fuel, long, Con{r, rs})) -> Fed(due, f, fuel, long, rs):
  match due:
    case True{}:
      (a, h1) = h
      (_, b) = h1
      (a, b)
    case False{}: Unit{}

# The steps
# ---------

# main after a row, without offers
def U(got: Ro.Blocks(), sent: Ro.Blocks(), lent: List<&2, Ro.Spot>, rest: Bs(), qs: Bs()) -> Ro.Talk:
  Ro.Talk{got, sent, lent, Ro.Wait.none{}, Nil{}, Nil{}, rest, qs}

def Hears(+ns: B.Names, +t: Ro.Talk, +row: Row(), +u: Ro.Talk, +cs: List<&2, Ro.Claim>) -> Data:
  {Ro.Says.hear(row, True{}, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}

# the requests qs had the responses old, and rest are to come
def Split(+all: Bs(), +old: Bs(), +rest: Bs(), +qs: Bs()) -> Data:
  K.P2({all == Cat(old, rest) : Bs()}, {Rf.Len(old) == Rf.Len(qs) : Nat})

def split.le(+all: Bs(), +old: Bs(), +rest: Bs(), +qs: Bs(), h: Split(all, old, rest, qs)) -> Rf.Yes(Nat.is_le(Rf.Len(qs), Rf.Len(all))):
  (e, l) = h
  %l : Rf.Yes(Nat.is_le(_, Rf.Len(all)))
  %Equal.sym(Bs(), all, Cat(old, rest), e) : Rf.Yes(Nat.is_le(Rf.Len(old), Rf.Len(_)))
  %Equal.sym(Nat, Rf.Len(Cat(old, rest)), Nat.add(Rf.Len(old), Rf.Len(rest)), len.cat(old, rest)) : Rf.Yes(Nat.is_le(Rf.Len(old), _))
  K.le.add(Rf.Len(old), Rf.Len(rest))

def split.next(+all: Bs(), +old: Bs(), +r: T.Bytes(), +rest: Bs(), +qs: Bs(), +q: T.Bytes(), h: Split(all, old, Con{r, rest}, qs)) -> Split(all, Cat(old, [r]), rest, Cat(qs, [q])):
  (e, l) = h
  (Equal.trans(Bs(), all, Cat(old, Con{r, rest}), Cat(Cat(old, [r]), rest), e, cat.one(old, r, rest)),
    K.trans3(Nat, Rf.Len(Cat(old, [r])), 1n+Rf.Len(old), 1n+Rf.Len(qs), Rf.Len(Cat(qs, [q])), len.more(old, r), Equal.cong(Nat, Nat, n => 1n+n, Rf.Len(old), Rf.Len(qs), l),
      Equal.sym(Nat, Rf.Len(Cat(qs, [q])), 1n+Rf.Len(qs), len.more(qs, q))))

# the last request had all responses before it
def split.last(+p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +old: Bs(), +qs: Bs(), +q: T.Bytes(), h: Split(all, old, Nil{}, qs), g: Next(p, i, all, qs, q)) -> Rf.Gives(p, i, all, Sn.Session.Trace.yield{Cat(qs, [q])}):
  (+e, +l) = h
  +c = {Equal.trans(Bs(), all, Cat(old, Nil{}), old, e, cat.nil(old)) : {all == old : Bs()}}
  %Equal.trans(Bs(), Rf.Take(all, Rf.Len(qs)), Rf.Take(Cat(old, Nil{}), Rf.Len(old)), all,
      (%l : {Rf.Take(all, _) == Rf.Take(Cat(old, Nil{}), Rf.Len(old)) : Bs()}; %e : {Rf.Take(all, Rf.Len(old)) == Rf.Take(_, Rf.Len(old)) : Bs()}; {==}),
      Equal.trans(Bs(), Rf.Take(Cat(old, Nil{}), Rf.Len(old)), old, all, take.all(old, Nil{}), Equal.sym(Bs(), all, old, c))) :
    Rf.Gives(p, i, _, Sn.Session.Trace.yield{Cat(qs, [q])})
  g

# what is known before a step: the row is right, and all before it was
def Before(+f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, +t: Ro.Talk, +row: Row(), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +rest: Bs(), +qs: Bs(), +old: Bs(), +cs: List<&2, Ro.Claim>) -> Data:
  K.P2(Hears(ns, t, row, U(got, sent, lent, rest, qs), cs), K.P2({Ro.Talk.is_over(t) == False{} : Bool}, K.P2(Met(due, f, fuel, long, row), K.P2(Fed(due, f, fuel, long, rest), Split(all, old, rest, qs)))))

# the claim for m steps
def Claim(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: R.Reach, ~takes: R.Reach, +m: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names) -> Type:
  @+y: X -> @+t: Ro.Talk -> @+row: Row() -> @+got: Ro.Blocks() -> @+sent: Ro.Blocks() -> @+lent: List<&2, Ro.Spot> -> @+rest: Bs() -> @+qs: Bs() -> @+old: Bs() -> @+cs: List<&2, Ro.Claim> ->
    Before(f, q, p, i, all, due, fuel, long, most, ns, t, row, got, sent, lent, rest, qs, old, cs) -> Ro.Claims.hold(Ro.Run{q, p, i, all}, cs) -> Rf.Asked(p, i, all, qs) -> Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, m, Ro.Run{q, p, i, all}, True{}, Ro.Due{due, fuel, long, most}, ns, y, t) ->
    Told(p, i, all, due, session(~X, ~read, ~drive, m, f, y, row, rest, qs))

# a request
def step.ask(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: R.Reach, ~takes: R.Reach, +m: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, +y: X, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, rest: Bs(), +qs: Bs(), +old: Bs(), +r: T.Bytes(),
  +fed: Fed(due, f, fuel, long, rest), +sp: Split(all, old, rest, qs), a: Rf.Asked(p, i, all, qs), +g: Next(p, i, all, qs, r), ih: Claim(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns),
  h: Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, m, Ro.Run{q, p, i, all}, True{}, Ro.Due{due, fuel, long, most}, ns, y, Ro.Talk{got, sent, lent, Ro.Wait.response{}, Nil{}, Nil{}, rest, Cat(qs, [r])})) ->
  Told(p, i, all, due, asked(~X, Some{r}, rest, qs, row => rs => qs => session(~X, ~read, ~drive, m, f, y, row, rs, qs))):
  match rest:
    case Nil{}: (asked.more(p, i, all, qs, r, a, g), ((%Equal.sym(Nat, Rf.Len(Cat(qs, [r])), 1n+Rf.Len(qs), len.more(qs, r)) : Rf.Yes(Nat.is_le(_, 1n+Rf.Len(all))); split.le(all, old, Nil{}, qs, sp)), split.last(p, i, all, old, qs, r, sp, g)))
    case Con{+x, +xs}:
      ih(y)(Ro.Talk{got, sent, lent, Ro.Wait.response{}, Nil{}, Nil{}, Con{x, xs}, Cat(qs, [r])})([Ro.Say.response{x}])(got)(sent)(lent)(xs)(Cat(qs, [r]))(Cat(old, [x]))([Ro.Claim.same{x, x}])(
        ({==}, ({==}, (fed.row(due, f, fuel, long, x, xs, fed), (fed.rest(due, f, fuel, long, x, xs, fed), split.next(all, old, x, xs, qs, r, sp))))))(({==}, Unit{}))(asked.more(p, i, all, qs, r, a, g))(h)

def step.last(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: R.Reach, ~takes: R.Reach, +m: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, last: Ro.Last, +es: List<&2, Ro.Entry>, +y: X, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +rest: Bs(), +qs: Bs(), +old: Bs(),
  +fed: Fed(due, f, fuel, long, rest), +sp: Split(all, old, rest, qs), a: Rf.Asked(p, i, all, qs), ih: Claim(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns),
  h: Ro.Last.is_right(~X, ~read, last, Ro.Run{q, p, i, all}, True{}, y, U(got, sent, lent, rest, qs), v => Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, m, Ro.Run{q, p, i, all}, True{}, Ro.Due{due, fuel, long, most}, ns, y, v))) ->
  Told(p, i, all, due, heard(~X, ~read, Some{Ro.Tell{es, Nil{}, last}}, y, rest, qs, row => rs => qs => session(~X, ~read, ~drive, m, f, y, row, rs, qs))):
  match last:
    case Ro.Last.go{}:
      ih(y)(U(got, sent, lent, rest, qs))(Nil{})(got)(sent)(lent)(rest)(qs)(old)(Nil{})(({==}, ({==}, (fed.go(due, f, fuel, long, rest, fed), (fed, sp)))))(Unit{})(a)(h)
    case Ro.Last.ask{Ro.Spot{+at, +n}}:
      (_, h1) = h
      (+r, h2) = h1
      (+us, h3) = h2
      (+er, h4) = h3
      (+eg, h5) = h4
      %Equal.sym(MB(), read(y)(at)(n), Some{r}, er) : Told(p, i, all, due, asked(~X, _, rest, qs, row => rs => qs => session(~X, ~read, ~drive, m, f, y, row, rs, qs)))
      step.ask(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns, y, got, sent, lent, rest, qs, old, r, fed, sp, a, (us, eg), ih, h5)
    case Ro.Last.wait{_}: Unit{}

def step.sent(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: R.Reach, ~takes: R.Reach, +m: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, s: Ro.Sent, +last: Ro.Last, +es: List<&2, Ro.Entry>, +y: X, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +rest: Bs(), +qs: Bs(), +old: Bs(),
  +fed: Fed(due, f, fuel, long, rest), +sp: Split(all, old, rest, qs), a: Rf.Asked(p, i, all, qs), ih: Claim(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns),
  h: Ro.Sent.next(U(got, sent, lent, rest, qs), s, u => Ro.Last.is_right(~X, ~read, last, Ro.Run{q, p, i, all}, True{}, y, u, v => Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, m, Ro.Run{q, p, i, all}, True{}, Ro.Due{due, fuel, long, most}, ns, y, v)))) ->
  Told(p, i, all, due, heard(~X, ~read, Some{Ro.Tell{es, Nil{}, last}}, y, rest, qs, row => rs => qs => session(~X, ~read, ~drive, m, f, y, row, rs, qs))):
  match s:
    case Ro.Sent{+now, +lent2}: step.last(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns, last, es, y, got, now, lent2, rest, qs, old, fed, sp, a, ih, h)

def step.tell(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: R.Reach, ~takes: R.Reach, +m: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, w: Ro.Tell, +y: X, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +rest: Bs(), +qs: Bs(), +old: Bs(),
  +fed: Fed(due, f, fuel, long, rest), +sp: Split(all, old, rest, qs), a: Rf.Asked(p, i, all, qs), ih: Claim(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns),
  h: Ro.Tell.is_right(~X, ~read, w, Ro.Run{q, p, i, all}, True{}, ns, y, U(got, sent, lent, rest, qs), v => Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, m, Ro.Run{q, p, i, all}, True{}, Ro.Due{due, fuel, long, most}, ns, y, v))) ->
  Told(p, i, all, due, heard(~X, ~read, Some{w}, y, rest, qs, row => rs => qs => session(~X, ~read, ~drive, m, f, y, row, rs, qs))):
  match w:
    case Ro.Tell{+es, Nil{}, +last}:
      (+s, h1) = h
      (_, h2) = h1
      step.sent(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns, s, last, es, y, got, sent, lent, rest, qs, old, fed, sp, a, ih, h2)
    case Ro.Tell{_, Con{_, _}, _}: Unit{}

def fate(o: Oc.Outcome, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +due: Bool, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +rest: Bs(), +qs: Bs(), +l: Rf.Yes(Nat.is_le(Rf.Len(qs), Rf.Len(all))),
  h: Ro.End.is_right(o, Ro.Run{q, p, i, all}, True{}, due, U(got, sent, lent, rest, qs))) -> Fate(p, i, all, due, qs, o):
  match o:
    case Oc.Outcome.halt{_, +out}:
      (_, h1) = h
      (_, h2) = h1
      (+us, +e) = h2
      (us, e)
    case Oc.Outcome.yield{_}: Empty.absurd(Rf.Gives(p, i, all, Sn.Session.Trace.yield{qs}), h)
    case Oc.Outcome.out_of_memory{}: l
    case Oc.Outcome.out_of_stack{}: l
    case Oc.Outcome.refused{}: l
    case Oc.Outcome.no_result{}: l
    case Oc.Outcome.unsupported{}: l
    case Oc.Outcome.trap{}: l
    case Oc.Outcome.not_done{}: (l, h)

def step.pulse(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: R.Reach, ~takes: R.Reach, +m: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, mx: Maybe<&2, H.Pulse<X>>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +rest: Bs(), +qs: Bs(), +old: Bs(),
  +fed: Fed(due, f, fuel, long, rest), +sp: Split(all, old, rest, qs), a: Rf.Asked(p, i, all, qs), ih: Claim(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns),
  h: Ro.Pulse.is_right(~X, ~read, mx, Ro.Run{q, p, i, all}, True{}, Ro.Due{due, fuel, long, most}, ns, U(got, sent, lent, rest, qs), y => v => Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, m, Ro.Run{q, p, i, all}, True{}, Ro.Due{due, fuel, long, most}, ns, y, v))) ->
  Told(p, i, all, due, pulse(~X, ~read, mx, rest, qs, y => row => rs => qs => session(~X, ~read, ~drive, m, f, y, row, rs, qs))):
  match mx:
    case None{}: Unit{}
    case Some{H.Pulse.end{_, +o}}: (a, (K.le.succ(Rf.Len(qs), Rf.Len(all), split.le(all, old, rest, qs, sp)), fate(o, q, p, i, all, due, got, sent, lent, rest, qs, split.le(all, old, rest, qs, sp), h)))
    case Some{H.Pulse.reply{+y, +bs}}:
      (+w, h1) = h
      (+e, h2) = h1
      (_, h3) = h2
      %Equal.sym(T.Bytes(), bs, Ro.Tell.bytes(w), e) : Told(p, i, all, due, heard(~X, ~read, Rd.Tell.read(_), y, rest, qs, row => rs => qs => session(~X, ~read, ~drive, m, f, y, row, rs, qs)))
      %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(Ro.Tell.bytes(w)), Some{w}, Me.tell.back(w)) : Told(p, i, all, due, heard(~X, ~read, _, y, rest, qs, row => rs => qs => session(~X, ~read, ~drive, m, f, y, row, rs, qs)))
      step.tell(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns, w, y, got, sent, lent, rest, qs, old, fed, sp, a, ih, h3)

def mapped.fair(takes: R.Reach) -> Ro.Mapped.is_fair(takes, False{}):
  match takes:
    case R.Reach.never{}: {==}
    case R.Reach.between{}: Unit{}
    case R.Reach.always{}: Unit{}

def late(+t: Ro.Talk, due: Bool, +o: {Ro.Talk.is_over(t) == False{} : Bool}, +fuel: Nat, +long: Nat, +most: Nat, h: {(Bool.not(True{}) || Bool.not(Ro.Due.is_due(Ro.Due{due, fuel, long, most})) || Ro.Talk.is_over(t)) == True{} : Bool}) -> {due == False{} : Bool}:
  match due:
    case False{}: {==}
    case True{}: K.ff({True{} == False{} : Bool}, (%o : {_ == True{} : Bool}; h))

# LEMMA
def run(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: R.Reach, ~takes: R.Reach, n: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, +x: X, +t: Ro.Talk, +row: Row(), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +rest: Bs(), +qs: Bs(), +old: Bs(), +cs: List<&2, Ro.Claim>,
  b: Before(f, q, p, i, all, due, fuel, long, most, ns, t, row, got, sent, lent, rest, qs, old, cs), hc: Ro.Claims.hold(Ro.Run{q, p, i, all}, cs), a: Rf.Asked(p, i, all, qs), h: Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, n, Ro.Run{q, p, i, all}, True{}, Ro.Due{due, fuel, long, most}, ns, x, t)) ->
  Told(p, i, all, due, session(~X, ~read, ~drive, n, f, x, row, rest, qs)):
  match n:
    case 0n:
      (+he, b1) = b
      (+ho, b2) = b1
      (+hm, b3) = b2
      (+hf, +sp) = b3
      (a, (split.le(all, old, rest, qs, sp), late(t, due, ho, fuel, long, most, h)))
    case 1n+(+m):
      (+he, b1) = b
      (+ho, b2) = b1
      (+hm, b3) = b2
      (+hf, +sp) = b3
      step.pulse(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns, drive(N.Live.none())(False{})(f)(x)(Ro.Says.bytes(row)), got, sent, lent, rest, qs, old, hf, sp, a,
        +y => +t => +row => +got => +sent => +lent => +rest => +qs => +old => +cs => b => c => a => g => run(~X, ~read, ~drive, ~gives, ~takes, m, f, q, p, i, all, due, fuel, long, most, ns, y, t, row, got, sent, lent, rest, qs, old, cs, b, c, a, g),
        h(f)(N.Live.none())(False{})(row)(U(got, sent, lent, rest, qs))(cs)(he)(hc)(met.is(due, f, fuel, long, most, row, hm))(Gs.slot.fair(0n, Ro.Lent.by(gives, Ro.Talk.lent(t))))(mapped.fair(takes)))

# FROM THE START
# --------------

def row.first(+i: T.Bytes()) -> Row():
  [Ro.Say.begin{i}]

# LAW: a right main that is not due
def user.safe(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: R.Reach, ~takes: R.Reach, +n: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +ns: B.Names, +x: X,
  h: Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, n, Ro.Run{q, p, i, all}, True{}, Ro.Due{False{}, 0n, 0n, 0n}, ns, x, Ro.Talk.new(True{}, all))) ->
  Told(p, i, all, False{}, session(~X, ~read, ~drive, n, f, x, row.first(i), all, Nil{})):
  run(~X, ~read, ~drive, ~gives, ~takes, n, f, q, p, i, all, False{}, 0n, 0n, 0n, ns, x, Ro.Talk.new(True{}, all), row.first(i), Nil{}, Nil{}, Nil{}, all, Nil{}, Nil{}, [Ro.Claim.input{i}],
    ({==}, ({==}, (Unit{}, (Unit{}, ({==}, {==}))))), ({==}, Unit{}), asked.none(p, i, all), h)

def Sum(rs: Bs()) -> Nat:
  match rs:
    case Nil{}: 0n
    case Con{r, rest}: Nat.add(Ro.size(Ro.Says.bytes([Ro.Say.response{r}])), Sum(rest))

def fits(+f: Nat, +fuel: Nat, +long: Nat, +row: Row(), +l: Rf.Yes(Nat.is_le(fuel, f)), +g: Rf.Yes(Nat.is_le(Ro.size(Ro.Says.bytes(row)), long))) -> Fits(f, fuel, long, row):
  K.and.i(Nat.is_le(fuel, f), Nat.is_le(Ro.size(Ro.Says.bytes(row)), long), l, g)

def all.fit(rs: Bs(), +f: Nat, +fuel: Nat, +long: Nat, +l: Rf.Yes(Nat.is_le(fuel, f)), +g: Rf.Yes(Nat.is_le(Sum(rs), long))) -> All(f, fuel, long, rs):
  match rs:
    case Nil{}: Unit{}
    case Con{+r, +rest}:
      +a = {Ro.size(Ro.Says.bytes([Ro.Say.response{r}])) : Nat}
      (fits(f, fuel, long, [Ro.Say.response{r}], l, K.le.trans(a, Nat.add(a, Sum(rest)), long, K.le.add(a, Sum(rest)), g)), all.fit(rest, f, fuel, long, l, K.le.trans(Sum(rest), Nat.add(a, Sum(rest)), long, K.le.right(a, Sum(rest)), g)))

# bytes enough for each row of the user
def Long(+i: T.Bytes(), +rs: Bs()) -> Nat:
  Nat.add(Ro.size(Ro.Says.bytes(row.first(i))), Nat.add(Ro.size(Ro.Says.bytes(Nil{})), Sum(rs)))

def long.first(+i: T.Bytes(), +rs: Bs()) -> Rf.Yes(Nat.is_le(Ro.size(Ro.Says.bytes(row.first(i))), Long(i, rs))):
  K.le.add(Ro.size(Ro.Says.bytes(row.first(i))), Nat.add(Ro.size(Ro.Says.bytes(Nil{})), Sum(rs)))

def long.tail(+i: T.Bytes(), +rs: Bs()) -> Rf.Yes(Nat.is_le(Nat.add(Ro.size(Ro.Says.bytes(Nil{})), Sum(rs)), Long(i, rs))):
  K.le.right(Ro.size(Ro.Says.bytes(row.first(i))), Nat.add(Ro.size(Ro.Says.bytes(Nil{})), Sum(rs)))

def long.go(+i: T.Bytes(), +rs: Bs()) -> Rf.Yes(Nat.is_le(Ro.size(Ro.Says.bytes(Nil{})), Long(i, rs))):
  +a = {Ro.size(Ro.Says.bytes(Nil{})) : Nat}
  K.le.trans(a, Nat.add(a, Sum(rs)), Long(i, rs), K.le.add(a, Sum(rs)), long.tail(i, rs))

def long.rest(+i: T.Bytes(), +rs: Bs()) -> Rf.Yes(Nat.is_le(Sum(rs), Long(i, rs))):
  +a = {Ro.size(Ro.Says.bytes(Nil{})) : Nat}
  K.le.trans(Sum(rs), Nat.add(a, Sum(rs)), Long(i, rs), K.le.right(a, Sum(rs)), long.tail(i, rs))

# LAW: and one that is due, with a fuel for the rows of the user, comes to an end
def user.ends(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: R.Reach, ~takes: R.Reach, +n: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +fuel: Nat, +most: Nat, +ns: B.Names, +x: X, +l: Rf.Yes(Nat.is_le(fuel, f)),
  h: Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, n, Ro.Run{q, p, i, all}, True{}, Ro.Due{True{}, fuel, Long(i, all), most}, ns, x, Ro.Talk.new(True{}, all))) ->
  Told(p, i, all, True{}, session(~X, ~read, ~drive, n, f, x, row.first(i), all, Nil{})):
  run(~X, ~read, ~drive, ~gives, ~takes, n, f, q, p, i, all, True{}, fuel, Long(i, all), most, ns, x, Ro.Talk.new(True{}, all), row.first(i), Nil{}, Nil{}, Nil{}, all, Nil{}, Nil{}, [Ro.Claim.input{i}],
    ({==}, ({==}, (fits(f, fuel, Long(i, all), row.first(i), l, long.first(i, all)), ((fits(f, fuel, Long(i, all), Nil{}, l, long.go(i, all)), all.fit(all, f, fuel, Long(i, all), l, long.rest(i, all))), ({==}, {==}))))), ({==}, Unit{}), asked.none(p, i, all), h)

# THE USE: the pair of nest.bend with two WASM machines, since a template that nothing uses is not checked
# ----------------------------------------------------------------------------------------------------------

def Two() -> Data:
  N.Both<Wh.Wasm.Resident, Wh.Wasm.Resident>

def two.read(x: Two(), a: Nat, n: Nat) -> MB():
  N.Both.read(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, x, a, n)

def two.drive(live: H.Live, mapped: Bool, f: Nat, x: Two(), bs: T.Bytes()) -> Maybe<&2, H.Pulse<Two()>>:
  N.Both.drive(~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~Wh.Wasm.read, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Wh.Wasm.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, live, mapped, f, x, bs)

def two.safe(+n: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +ns: B.Names, +x: Two(),
  h: Ro.Role.goes(~Two(), ~two.read, ~two.drive, ~R.Reach.never{}, ~R.Reach.always{}, n, Ro.Run{q, p, i, all}, True{}, Ro.Due{False{}, 0n, 0n, 0n}, ns, x, Ro.Talk.new(True{}, all))) ->
  Told(p, i, all, False{}, session(~Two(), ~two.read, ~two.drive, n, f, x, row.first(i), all, Nil{})):
  user.safe(~Two(), ~two.read, ~two.drive, ~R.Reach.never{}, ~R.Reach.always{}, n, f, q, p, i, all, ns, x, h)

def two.ends(+n: Nat, +f: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +all: Bs(), +fuel: Nat, +most: Nat, +ns: B.Names, +x: Two(), +l: Rf.Yes(Nat.is_le(fuel, f)),
  h: Ro.Role.goes(~Two(), ~two.read, ~two.drive, ~R.Reach.never{}, ~R.Reach.always{}, n, Ro.Run{q, p, i, all}, True{}, Ro.Due{True{}, fuel, Long(i, all), most}, ns, x, Ro.Talk.new(True{}, all))) ->
  Told(p, i, all, True{}, session(~Two(), ~two.read, ~two.drive, n, f, x, row.first(i), all, Nil{})):
  user.ends(~Two(), ~two.read, ~two.drive, ~R.Reach.never{}, ~R.Reach.always{}, n, f, q, p, i, all, fuel, most, ns, x, l, h)

def two.stays(+n: Nat, +k: Nat, +f: Nat, +x: Two(), +row: Row(), +rs: Bs(), +qs: Bs(), h: Ends(session(~Two(), ~two.read, ~two.drive, n, f, x, row, rs, qs))) ->
  {session(~Two(), ~two.read, ~two.drive, Nat.add(n, k), f, x, row, rs, qs) == session(~Two(), ~two.read, ~two.drive, n, f, x, row, rs, qs) : Run}:
  session.stays(~Two(), ~two.read, ~two.drive, n, k, f, x, row, rs, qs, h)
