# X2: the session behind an answer of the host
# ============================================
#
# Says.law of ./lanes_x2_ask.bend: the host took a request, or gave an input, or the answer is another one and the session is where it was

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ./lanes_boots.bend as Br
import ./lanes_x2.bend as X
import ../../../../Compiler/Flow/spec.bend as Fs
import ./lanes_loop.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_x2_ask.bend as A
import ./lanes_x2_talk.bend as Ta

# What the host has then
# ----------------------

def Told.xs(t: Maybe<&2, X.Told>, d: X.Bs()) -> X.Bs():
  match t:
    case Some{X.Told{_, xs, _}}:
      xs
    case None{}:
      d

def Told.qs(t: Maybe<&2, X.Told>, d: X.Bs()) -> X.Bs():
  match t:
    case Some{X.Told{_, _, qs}}:
      qs
    case None{}:
      d

def Same(+xs: X.Bs(), +qs: X.Bs(), +xs1: X.Bs(), +qs1: X.Bs()) -> Data:
  Gc.And({xs == xs1 : X.Bs()}, {qs == qs1 : X.Bs()})

def same(+m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +e: {Some{X.Told{m, xs, qs}} == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) -> Same(xs, qs, xs1, qs1):
  (Equal.cong(Maybe<&2, X.Told>, X.Bs(), t => Told.xs(t, xs), Some{X.Told{m, xs, qs}}, Some{X.Told{m1, xs1, qs1}}, e), Equal.cong(Maybe<&2, X.Told>, X.Bs(), t => Told.qs(t, qs), Some{X.Told{m, xs, qs}}, Some{X.Told{m1, xs1, qs1}}, e))

def with(d: Maybe<&2, Mm.Buffers>, +xs: X.Bs(), +qs: X.Bs(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +e: {X.Told.with(d, xs, qs) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) -> Same(xs, qs, xs1, qs1):
  match d e:
    case Some{+m} e0:
      same(m, xs, qs, m1, xs1, qs1, e0)
    case None{} e0:
      K.none.some(X.Told, Same(xs, qs, xs1, qs1), X.Told{m1, xs1, qs1}, e0)

def given(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: T.Bytes(), +xs: X.Bs(), +qs: X.Bs(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +e: {X.Told.input(ok, m, a, n, x, xs, qs) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) -> Same(Bool.pick(X.Bs(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs, xs1, qs1):
  match ok e:
    case True{} e0:
      with(Sv.Spirv.put(m, a, n, x), Bool.pick(X.Bs(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs, m1, xs1, qs1, e0)
    case False{} e0:
      K.none.some(X.Told, Same(Bool.pick(X.Bs(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs, xs1, qs1), X.Told{m1, xs1, qs1}, e0)

def moved(+z: X.Fixed, +c: Maybe<&2, Nat>, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +xs1: X.Bs(), +qs1: X.Bs(), +left: Maybe<&2, Nat>, e: Same(xs, qs, xs1, qs1), h: A.Says.at(z, c, o, s, xs, qs, left)) -> A.Says.at(z, c, o, s, xs1, qs1, left):
  (+ex, +eq) = e
  %ex : A.Says.at(z, c, o, s, _, qs1, left)
  %eq : A.Says.at(z, c, o, s, xs, _, left)
  h

# The numbers
# -----------

def counts.asked(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +s0: Fl.Step, +xs: X.Bs(), +a: T.Bytes(), +f: Fl.Val, +c: Maybe<&2, Nat>, +es: {s == Br.Start.next(Fs.Turn.ask{a, f}, xs, s0) : Fl.Step}, h: X.Counts(left, X.Place.first{Br.Says.gives{Fs.Turn.ask{a, f}}, c}, z, s, xs)) -> X.Counts(left, X.Place.first{Br.Says.wants{}, c}, z, s, xs):
  match left h:
    case None{} _:
      Unit{}
    case Some{+n} Tuple{+i, Tuple{+r, Tuple{+ec, Tuple{+le, +g}}}}:
      (i, (r, (ec, (le, Ta.rest.asked(xs, z, s, s0, a, f, r, es, g)))))

def counts.taken(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +x: T.Bytes(), +xs: X.Bs(), +c: Maybe<&2, Nat>, h: X.Counts(left, X.Place.first{Br.Says.wants{}, c}, z, s, Con{x, xs})) -> X.Counts(left, X.Place.first{Br.Says.has{}, c}, z, s, xs):
  match left h:
    case None{} _:
      Unit{}
    case Some{+n} Tuple{+i, Tuple{+r, Tuple{+ec, Tuple{+le, +g}}}}:
      (i, (r, (ec, (le, g))))

# The request
# -----------

def asked.at(+z: X.Fixed, +c: Maybe<&2, Nat>, +a: T.Bytes(), +f: Fl.Val, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +left: Maybe<&2, Nat>, h: A.Says.at(z, c, Br.Says.gives{Fs.Turn.ask{a, f}}, s, xs, qs, left)) -> A.Says.at(z, c, Br.Says.wants{}, s, xs, Con{a, qs}, left):
  match h:
    case Tuple{Tuple{+t, Tuple{+n, Tuple{+us, Tuple{+asked, Tuple{+k, Tuple{+j, Tuple{+en, Tuple{+es, Tuple{+ex, +eq}}}}}}}}}, +ct}:
      ((t, (n, (us, (asked, (k, (j, Inr{(a, (f, (qs, (en, (es, (ex, ({==}, eq)))))))})))))),
        counts.asked(left, z, s, X.Start(k, j), xs, a, f, c, (%Equal.sym(X.Bs(), xs, us, ex) : {s == Br.Start.next(Fs.Turn.ask{a, f}, _, X.Start(k, j)) : Fl.Step}; es), ct))

def said.of(y: Maybe<&2, T.Bytes()>, +z: X.Fixed, +c: Maybe<&2, Nat>, +a: T.Bytes(), +f: Fl.Val, +s: Fl.Step, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +left: Maybe<&2, Nat>, h: A.Says.at(z, c, Br.Says.gives{Fs.Turn.ask{a, f}}, s, xs, qs, left), +ey: {y == Some{a} : Maybe<&2, T.Bytes()>},
  +e: {X.Told.ask(y, m, xs, qs) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) -> A.Says.at(z, c, Br.Says.wants{}, s, xs1, qs1, left):
  moved(z, c, Br.Says.wants{}, s, xs, Con{a, qs}, xs1, qs1, left, same(m, xs, Con{a, qs}, m1, xs1, qs1, (%ey : {X.Told.ask(_, m, xs, qs) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}; e)), asked.at(z, c, a, f, s, xs, qs, left, h))

def no(-G: Type, e: Empty) -> G:
  match e:

def told(y: Fs.Turn, +z: X.Fixed, +c: Maybe<&2, Nat>, +s: Fl.Step, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +left: Maybe<&2, Nat>, h: A.Says.at(z, c, Br.Says.gives{y}, s, xs, qs, left), +ft: A.Fits(z, X.Asking.said{}, Br.Says.gives{y}, s, m),
  +e: {X.Served(X.Asking.said{}, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) -> A.Says.at(z, c, Br.Says.wants{}, s, xs1, qs1, left):
  match y h ft:
    case Fs.Turn.ask{+a, +f} h0 +ey:
      said.of(Br.Host.said(m), z, c, a, f, s, m, xs, qs, m1, xs1, qs1, left, h0, ey, e)
    case Fs.Turn.halt{_} _ f0:
      no(A.Says.at(z, c, Br.Says.wants{}, s, xs1, qs1, left), f0)
    case Fs.Turn.none{} _ f0:
      no(A.Says.at(z, c, Br.Says.wants{}, s, xs1, qs1, left), f0)
    case Fs.Turn.wrong{} _ f0:
      no(A.Says.at(z, c, Br.Says.wants{}, s, xs1, qs1, left), f0)
    case Fs.Turn.more{} _ f0:
      no(A.Says.at(z, c, Br.Says.wants{}, s, xs1, qs1, left), f0)

def said(o: Br.Says, +z: X.Fixed, +c: Maybe<&2, Nat>, +s: Fl.Step, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +left: Maybe<&2, Nat>, h: A.Says.at(z, c, o, s, xs, qs, left), +ft: A.Fits(z, X.Asking.said{}, o, s, m),
  +e: {X.Served(X.Asking.said{}, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) -> A.Says.at(z, c, Br.Says.wants{}, s, xs1, qs1, left):
  match o h ft:
    case Br.Says.gives{+y} h0 +f0:
      told(y, z, c, s, m, xs, qs, m1, xs1, qs1, left, h0, f0, e)
    case Br.Says.wants{} _ f0:
      no(A.Says.at(z, c, Br.Says.wants{}, s, xs1, qs1, left), f0)
    case Br.Says.has{} _ f0:
      no(A.Says.at(z, c, Br.Says.wants{}, s, xs1, qs1, left), f0)

# The input
# ---------

def taken(b: Bool, +z: X.Fixed, +c: Maybe<&2, Nat>, +s: Fl.Step, +x: T.Bytes(), +xs: X.Bs(), +qs: X.Bs(), +left: Maybe<&2, Nat>, h: A.Says.at(z, c, Br.Says.wants{}, s, Con{x, xs}, qs, left)) -> A.Says.at(z, c, Bool.pick(Br.Says, b, Br.Says.wants{}, Br.Says.has{}), s, Bool.pick(X.Bs(), b, Con{x, xs}, xs), qs, left):
  match b h:
    case True{} h0:
      h0
    case False{} Tuple{Tuple{+t, Tuple{+n, Tuple{+us, Tuple{+asked, Tuple{+k, Tuple{+j, +wh}}}}}}, +ct}:
      (Ta.begins(z, t, n, us, asked, k, j, s, x, xs, qs, wh), counts.taken(left, z, s, x, xs, c, ct))

def input(o: Br.Says, +z: X.Fixed, +c: Maybe<&2, Nat>, +s: Fl.Step, +m: Mm.Buffers, xs: X.Bs(), +qs: X.Bs(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +left: Maybe<&2, Nat>, h: A.Says.at(z, c, o, s, xs, qs, left), +ft: A.Fits(z, X.Asking.input{}, o, s, m),
  +e: {X.Served(X.Asking.input{}, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) -> A.Says.at(z, c, A.After(X.Asking.input{}, o, m, xs), s, xs1, qs1, left):
  match o xs h ft e:
    case Br.Says.wants{} Con{+x, +rest} h0 _ e0:
      +n = Sv.Spirv.control(m, 4)
      +b = Sv.Spirv.is_short(x, n)
      moved(z, c, Br.Wants(x, n), s, Bool.pick(X.Bs(), b, Con{x, rest}, rest), qs, xs1, qs1, left, given(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, Sv.Spirv.control(m, 3), n, x, rest, qs, m1, xs1, qs1, e0), taken(b, z, c, s, x, rest, qs, left, h0))
    case +o0 Nil{} _ _ e0:
      K.none.some(X.Told, A.Says.at(z, c, o0, s, xs1, qs1, left), X.Told{m1, xs1, qs1}, e0)
    case Br.Says.gives{+y} Con{+x, +rest} _ f0 _:
      no(A.Says.at(z, c, Br.Wants(x, Sv.Spirv.control(m, 4)), s, xs1, qs1, left), f0)
    case Br.Says.has{} Con{+x, +rest} _ f0 _:
      no(A.Says.at(z, c, Br.Wants(x, Sv.Spirv.control(m, 4)), s, xs1, qs1, left), f0)

# All of it
# ---------

def says.of(q: X.Asking, +z: X.Fixed, +c: Maybe<&2, Nat>, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +left: Maybe<&2, Nat>, +m: Mm.Buffers, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), h: A.Says.at(z, c, o, s, xs, qs, left), +ft: A.Fits(z, q, o, s, m),
  +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) -> A.Says.at(z, c, A.After(q, o, m, xs), s, xs1, qs1, left):
  match q ft e:
    case X.Asking.none{} _ e0:
      moved(z, c, o, s, xs, qs, xs1, qs1, left, same(m, xs, qs, m1, xs1, qs1, e0), h)
    case X.Asking.input{} f0 e0:
      input(o, z, c, s, m, xs, qs, m1, xs1, qs1, left, h, f0, e0)
    case X.Asking.said{} +f0 e0:
      said(o, z, c, s, m, xs, qs, m1, xs1, qs1, left, h, f0, e0)
    case X.Asking.pages{+x} _ e0:
      moved(z, c, o, s, xs, qs, xs1, qs1, left, with(Md.Granted(m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), x, X.Fixed.most(z)), xs, qs, m1, xs1, qs1, e0), h)

# LAW Says.law
def says() -> A.Says.law():
  +z => +c => +o => +s => +xs => +qs => +left => +q => +m => +m1 => +xs1 => +qs1 => h => +ft => +e => says.of(q, z, c, o, s, xs, qs, left, m, m1, xs1, qs1, h, ft, e)
