# Whether a pulse is fair is a test
# =================================
#
# FACTS sound, complete: test says whether Pulse.is_fair of top_facts.bend holds. A state of the pair can be used only once in a proof (its roles are functions). So a proof keeps it when
# the pulse is fair, and uses it when the test fails.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Prims/proofs/kit.bend as Pk
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../instances.bend as I
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ./top_facts.bend as Fa
import ./link/message.bend as Me

def MB() -> Data:
  Maybe<&2, T.Bytes()>

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What can be read
# ----------------

def reads(m: MB(), n: Nat) -> Bool:
  match m:
    case Some{bs}: Nat.is_eq(Ro.size(bs), n)
    case None{}: False{}

def Reads(-m: MB(), -n: Nat) -> Type:
  Sigma<T.Bytes(), bs => {m == Some{bs} : MB()} & {Ro.size(bs) == n : Nat}>

def reads.sound(m: MB(), +n: Nat, h: So(reads(m, n))) -> Reads(m, n):
  match m h:
    case Some{+bs} h1: (bs, ({==}, K.eq.nat(Ro.size(bs), n, h1)))
    case None{} no: K.ff(Reads(None{}, n), no)

def reads.complete(+m: MB(), +n: Nat, h: Reads(m, n)) -> So(reads(m, n)):
  match h:
    case Tuple{+bs, Tuple{+e, +en}}:
      %Equal.sym(MB(), m, Some{bs}, e) : So(reads(_, n))
      %en : So(Nat.is_eq(Ro.size(bs), _))
      K.eq.refl(Ro.size(bs))

def entries(es: List<&2, Ro.Entry>, +x: I.X) -> Bool:
  match es:
    case Nil{}: True{}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, _, _}, rest}: Nat.is_lt(0n, n) && (reads(I.read(x, a, n), n) && entries(rest, x))
    case Con{Ro.Entry.retire{_}, rest}: entries(rest, x)

def entries.sound(es: List<&2, Ro.Entry>, +x: I.X, +h: So(entries(es, x))) -> Fa.Entries.are_there(x, es):
  match es h:
    case Nil{} _: Unit{}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, _, _}, +rest} +h1:
      +p = {Nat.is_lt(0n, n) : Bool}
      +q = {reads(I.read(x, a, n), n) : Bool}
      +o = {K.and.r(p, q && entries(rest, x), h1) : So(q && entries(rest, x))}
      ((K.and.l(p, q && entries(rest, x), h1), reads.sound(I.read(x, a, n), n, K.and.l(q, entries(rest, x), o))), entries.sound(rest, x, K.and.r(q, entries(rest, x), o)))
    case Con{Ro.Entry.retire{_}, +rest} +h1: entries.sound(rest, x, h1)

def entries.complete(es: List<&2, Ro.Entry>, +x: I.X, h: Fa.Entries.are_there(x, es)) -> So(entries(es, x)):
  match es h:
    case Nil{} _: {==}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, _, _}, +rest} Tuple{Tuple{lt, r}, h1}:
      K.and.i(Nat.is_lt(0n, n), reads(I.read(x, a, n), n) && entries(rest, x), lt, K.and.i(reads(I.read(x, a, n), n), entries(rest, x), reads.complete(I.read(x, a, n), n, r), entries.complete(rest, x, h1)))
    case Con{Ro.Entry.retire{_}, +rest} h1: entries.complete(rest, x, h1)

def last(l: Ro.Last, x: I.X) -> Bool:
  match l:
    case Ro.Last.ask{Ro.Spot{a, +n}}: reads(I.read(x, a, n), n)
    case Ro.Last.go{}: True{}
    case Ro.Last.wait{_}: True{}

def last.sound(l: Ro.Last, +x: I.X, h: So(last(l, x))) -> Fa.Last.is_there(x, l):
  match l h:
    case Ro.Last.ask{Ro.Spot{+a, +n}} h1: reads.sound(I.read(x, a, n), n, h1)
    case Ro.Last.go{} _: Unit{}
    case Ro.Last.wait{_} _: Unit{}

def last.complete(l: Ro.Last, +x: I.X, h: Fa.Last.is_there(x, l)) -> So(last(l, x)):
  match l h:
    case Ro.Last.ask{Ro.Spot{+a, +n}} h1: reads.complete(I.read(x, a, n), n, h1)
    case Ro.Last.go{} _: {==}
    case Ro.Last.wait{_} _: {==}

# The notes
# ---------

def own.one(ns: List<&2, Ro.Note>) -> Bool:
  match ns:
    case Nil{}: True{}
    case Con{Ro.Note.fork{None{}, _, _}, rest}: own.one(rest)
    case Con{Ro.Note.fork{Some{_}, _, _}, _}: False{}
    case Con{Ro.Note.ready{_, _}, rest}: own.one(rest)
    case Con{Ro.Note.none{_}, rest}: own.one(rest)
    case Con{Ro.Note.drop{_}, rest}: own.one(rest)

def own(w: L.Who, ns: List<&2, Ro.Note>) -> Bool:
  match w:
    case L.Who.one{}: own.one(ns)
    case L.Who.two{}: True{}
    case L.Who.out{}: True{}

def own.one.sound(ns: List<&2, Ro.Note>, h: So(own.one(ns))) -> Fa.Notes.are_own(L.Who.one{}, ns):
  match ns h:
    case Nil{} _: Unit{}
    case Con{Ro.Note.fork{None{}, _, _}, +rest} h1: own.one.sound(rest, h1)
    case Con{Ro.Note.fork{Some{+p}, +k, +at}, +rest} no: K.ff(Fa.Notes.are_own(L.Who.one{}, Con{Ro.Note.fork{Some{p}, k, at}, rest}), no)
    case Con{Ro.Note.ready{_, _}, +rest} h1: own.one.sound(rest, h1)
    case Con{Ro.Note.none{_}, +rest} h1: own.one.sound(rest, h1)
    case Con{Ro.Note.drop{_}, +rest} h1: own.one.sound(rest, h1)

def own.one.complete(ns: List<&2, Ro.Note>, h: Fa.Notes.are_own(L.Who.one{}, ns)) -> So(own.one(ns)):
  match ns h:
    case Nil{} _: {==}
    case Con{Ro.Note.fork{None{}, _, _}, +rest} h1: own.one.complete(rest, h1)
    case Con{Ro.Note.fork{Some{_}, _, _}, _} no: Empty.absurd(So(False{}), no)
    case Con{Ro.Note.ready{_, _}, +rest} h1: own.one.complete(rest, h1)
    case Con{Ro.Note.none{_}, +rest} h1: own.one.complete(rest, h1)
    case Con{Ro.Note.drop{_}, +rest} h1: own.one.complete(rest, h1)

def own.sound(w: L.Who, ns: List<&2, Ro.Note>, h: So(own(w, ns))) -> Fa.Notes.are_own(w, ns):
  match w h:
    case L.Who.one{} h1: own.one.sound(ns, h1)
    case L.Who.two{} _: Unit{}
    case L.Who.out{} _: Unit{}

def own.complete(w: L.Who, ns: List<&2, Ro.Note>, h: Fa.Notes.are_own(w, ns)) -> So(own(w, ns)):
  match w h:
    case L.Who.one{} h1: own.one.complete(ns, h1)
    case L.Who.two{} _: {==}
    case L.Who.out{} _: {==}

# The pulse
# ---------

def tell(w: L.Who, y: I.X, bs: T.Bytes(), t: Maybe<&2, Ro.Tell>) -> Bool:
  match y t:
    case +y Some{Ro.Tell{+es, +ns, +l}}: Sd.Name.is_eq(bs, Ro.Tell.bytes(Ro.Tell{es, ns, l})) && ((entries(es, y) && last(l, y)) && own(w, ns))
    case _ None{}: False{}

def outcome(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.unsupported{}: False{}
    case Oc.Outcome.yield{_}: False{}
    case _: True{}

def test(w: L.Who, m: Maybe<&2, H.Pulse<I.X>>) -> Bool:
  match m:
    case None{}: False{}
    case Some{H.Pulse.reply{y, +bs}}: tell(w, y, bs, Rd.Tell.read(bs))
    case Some{H.Pulse.end{_, o}}: outcome(o)

def Tells(+w: L.Who, +y: I.X, -bs: T.Bytes()) -> Type:
  Sigma<Ro.Tell, t => {bs == Ro.Tell.bytes(t) : T.Bytes()} & Fa.Tell.is_there(y, t) & Fa.Tell.is_own(w, t)>

def tell.sound(+w: L.Who, +y: I.X, +bs: T.Bytes(), t: Maybe<&2, Ro.Tell>, +h: So(tell(w, y, bs, t))) -> Tells(w, y, bs):
  match t h:
    case Some{Ro.Tell{+es, +ns, +l}} +h1:
      +m = {Ro.Tell{es, ns, l} : Ro.Tell}
      +a = {Sd.Name.is_eq(bs, Ro.Tell.bytes(m)) : Bool}
      +r = {entries(es, y) && last(l, y) : Bool}
      +o = {K.and.r(a, r && own(w, ns), h1) : So(r && own(w, ns))}
      +z = {K.and.l(r, own(w, ns), o) : So(r)}
      (m, (Pk.name.eq(bs, Ro.Tell.bytes(m), K.and.l(a, r && own(w, ns), h1)), ((entries.sound(es, y, K.and.l(entries(es, y), last(l, y), z)), last.sound(l, y, K.and.r(entries(es, y), last(l, y), z))), own.sound(w, ns, K.and.r(r, own(w, ns), o)))))
    case None{} +no: K.ff(Tells(w, y, bs), no)

def tell.complete(+w: L.Who, +y: I.X, m: Ro.Tell, h: Fa.Tell.is_there(y, m) & Fa.Tell.is_own(w, m)) -> So(tell(w, y, Ro.Tell.bytes(m), Some{m})):
  match m h:
    case Ro.Tell{+es, +ns, +l} Tuple{Tuple{a, b}, c}:
      +m1 = {Ro.Tell{es, ns, l} : Ro.Tell}
      K.and.i(Sd.Name.is_eq(Ro.Tell.bytes(m1), Ro.Tell.bytes(m1)), (entries(es, y) && last(l, y)) && own(w, ns), Pk.name.refl(Ro.Tell.bytes(m1)),
        K.and.i(entries(es, y) && last(l, y), own(w, ns), K.and.i(entries(es, y), last(l, y), entries.complete(es, y, a), last.complete(l, y, b)), own.complete(w, ns, c)))

def reply.complete(+w: L.Who, +y: I.X, +bs: T.Bytes(), h: Tells(w, y, bs)) -> So(tell(w, y, bs, Rd.Tell.read(bs))):
  match h:
    case Tuple{+m, Tuple{+e, g}}:
      %Equal.sym(T.Bytes(), bs, Ro.Tell.bytes(m), e) : So(tell(w, y, _, Rd.Tell.read(_)))
      %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(Ro.Tell.bytes(m)), Some{m}, Me.tell.back(m)) : So(tell(w, y, Ro.Tell.bytes(m), _))
      tell.complete(w, y, m, g)

def outcome.sound(o: Oc.Outcome, h: So(outcome(o))) -> Fa.Outcome.is_fair(o):
  match o h:
    case Oc.Outcome.unsupported{} no: K.ff(Empty, no)
    case Oc.Outcome.yield{_} no: K.ff(Empty, no)
    case Oc.Outcome.halt{_, _} _: Unit{}
    case Oc.Outcome.not_done{} _: Unit{}
    case Oc.Outcome.out_of_memory{} _: Unit{}
    case Oc.Outcome.out_of_stack{} _: Unit{}
    case Oc.Outcome.refused{} _: Unit{}
    case Oc.Outcome.no_result{} _: Unit{}
    case Oc.Outcome.trap{} _: Unit{}

def outcome.complete(o: Oc.Outcome, h: Fa.Outcome.is_fair(o)) -> So(outcome(o)):
  match o h:
    case Oc.Outcome.unsupported{} no: Empty.absurd(So(False{}), no)
    case Oc.Outcome.yield{_} no: Empty.absurd(So(False{}), no)
    case Oc.Outcome.halt{_, _} _: {==}
    case Oc.Outcome.not_done{} _: {==}
    case Oc.Outcome.out_of_memory{} _: {==}
    case Oc.Outcome.out_of_stack{} _: {==}
    case Oc.Outcome.refused{} _: {==}
    case Oc.Outcome.no_result{} _: {==}
    case Oc.Outcome.trap{} _: {==}

# FACT
def sound(+w: L.Who, m: Maybe<&2, H.Pulse<I.X>>, h: So(test(w, m))) -> Fa.Pulse.is_fair(w, m):
  match m h:
    case None{} no: K.ff(Empty, no)
    case Some{H.Pulse.reply{+y, +bs}} h1: tell.sound(w, y, bs, Rd.Tell.read(bs), h1)
    case Some{H.Pulse.end{_, +o}} h1: outcome.sound(o, h1)

# FACT
def complete(+w: L.Who, m: Maybe<&2, H.Pulse<I.X>>, h: Fa.Pulse.is_fair(w, m)) -> So(test(w, m)):
  match m h:
    case None{} no: Empty.absurd(So(False{}), no)
    case Some{H.Pulse.reply{+y, +bs}} h1: reply.complete(w, y, bs, h1)
    case Some{H.Pulse.end{_, +o}} h1: outcome.complete(o, h1)
