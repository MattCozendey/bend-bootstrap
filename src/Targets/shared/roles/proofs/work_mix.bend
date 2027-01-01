# roles: the list for the old talk that keeps the calls of the new one
# ====================================================================
#
# pull of work_pull.bend gives a list us for the calls of the old talk. For a ticket whose call is the same in both talks it can still have another
# call than the list ws of the new talk, as a row can take a call away and send it again. Mix takes the call of ws there. FACT kept: so the call that runs is the
# same in both lists.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/same.bend as Sm
import ../../../../Compiler/Native/proofs/value.bend as Vl
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ./state.bend as Sa
import ./work_real.bend as Re
import ./work_lists.bend as Li

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# Equal calls
# -----------

def Holes.same(xs: Nc.Holes(), ys: Nc.Holes()) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case Con{x, more} Con{y, rest}: Nat.is_eq(x, y) && Holes.same(more, rest)
    case _ _: False{}

def holes.eq(xs: Nc.Holes(), ys: Nc.Holes(), h: T(Holes.same(xs, ys))) -> {xs == ys : Nc.Holes()}:
  match xs ys h:
    case Nil{} Nil{} _: {==}
    case Con{+x, +more} Con{+y, +rest} +h1:
      %K.eq.nat(x, y, K.and.l(Nat.is_eq(x, y), Holes.same(more, rest), h1)) : {Con{x, more} == Con{_, rest} : Nc.Holes()}
      Equal.cong(Nc.Holes(), Nc.Holes(), z => Con{x, z}, more, rest, holes.eq(more, rest, K.and.r(Nat.is_eq(x, y), Holes.same(more, rest), h1)))
    case Nil{} Con{+y, +rest} h1: K.ff({Nil{} == Con{y, rest} : Nc.Holes()}, h1)
    case Con{+x, +more} Nil{} h1: K.ff({Con{x, more} == Nil{} : Nc.Holes()}, h1)

def holes.refl(xs: Nc.Holes()) -> T(Holes.same(xs, xs)):
  match xs:
    case Nil{}: {==}
    case Con{+x, +more}: K.and.i(Nat.is_eq(x, x), Holes.same(more, more), K.eq.refl(x), holes.refl(more))

def Offer.eq(o: Pa.Offer, u: Pa.Offer) -> Bool:
  match o u:
    case Pa.Offer{f, vs, hs} Pa.Offer{g, us, ks}: Nt.Fn.is_eq(f, g) && (Vl.Val.same(vs, us) && Holes.same(hs, ks))

def offer.eq(o: Pa.Offer, u: Pa.Offer, h: T(Offer.eq(o, u))) -> {o == u : Pa.Offer}:
  match o u h:
    case Pa.Offer{+f, +vs, +hs} Pa.Offer{+g, +us, +ks} +h1:
      +h2 = {K.and.r(Nt.Fn.is_eq(f, g), Vl.Val.same(vs, us) && Holes.same(hs, ks), h1) : T(Vl.Val.same(vs, us) && Holes.same(hs, ks))}
      %Sm.fn.eq(f, g, K.and.l(Nt.Fn.is_eq(f, g), Vl.Val.same(vs, us) && Holes.same(hs, ks), h1)) : {Pa.Offer{f, vs, hs} == Pa.Offer{_, us, ks} : Pa.Offer}
      %Vl.val.eq(vs, us, K.and.l(Vl.Val.same(vs, us), Holes.same(hs, ks), h2)) : {Pa.Offer{f, vs, hs} == Pa.Offer{f, _, ks} : Pa.Offer}
      %holes.eq(hs, ks, K.and.r(Vl.Val.same(vs, us), Holes.same(hs, ks), h2)) : {Pa.Offer{f, vs, hs} == Pa.Offer{f, vs, _} : Pa.Offer}
      {==}

def offer.refl(o: Pa.Offer) -> T(Offer.eq(o, o)):
  match o:
    case Pa.Offer{+f, +vs, +hs}: K.and.i(Nt.Fn.is_eq(f, f), Vl.Val.same(vs, vs) && Holes.same(hs, hs), Sm.fn.refl(f), K.and.i(Vl.Val.same(vs, vs), Holes.same(hs, hs), Vl.val.refl(vs), holes.refl(hs)))

# The choice
# ----------

# o: the call of the old talk, m: that of the new one, n: that of the list for the new one, x: that of the list for the old one
def Take(+o: Pa.Offer, m: Maybe<&2, Pa.Offer>, n: Maybe<&2, Pa.Offer>, x: Pa.Offer) -> Pa.Offer:
  match m n:
    case Some{u} Some{y}: Bool.pick(Pa.Offer, Offer.eq(o, u), y, x)
    case _ _: x

def Mix(work: Li.Tab(), us: Li.Tab(), +w2: Li.Tab(), +ws: Li.Tab()) -> Li.Tab():
  match work us:
    case Con{Ro.Row{+k, +o}, rest} Con{Ro.Row{_, x}, more}: Con{Ro.Row{k, Take(o, Li.Get(w2, k), Li.Get(ws, k), x)}, Mix(rest, more, w2, ws)}
    case _ _: Nil{}

# the calls of two lists for one ticket
def Both(m: Maybe<&2, Pa.Offer>, n: Maybe<&2, Pa.Offer>) -> Data:
  match m n:
    case None{} None{}: Unit
    case Some{o} Some{u}: Sa.Offer.same(o, u)
    case _ _: Empty

def both.if(b: Bool, +o: Pa.Offer, +u: Pa.Offer, +m: Maybe<&2, Pa.Offer>, +n: Maybe<&2, Pa.Offer>, a: Sa.Offer.same(o, u), h: Both(m, n)) -> Both(Bool.pick(Maybe<&2, Pa.Offer>, b, Some{o}, m), Bool.pick(Maybe<&2, Pa.Offer>, b, Some{u}, n)):
  match b:
    case True{}: a
    case False{}: h

# FACT: lists that are the same have the same tickets
def same.at(work: Li.Tab(), us: Li.Tab(), +k: U32, h: Sa.Works.same(work, us)) -> Both(Li.Get(work, k), Li.Get(us, k)):
  match work us h:
    case Nil{} Nil{} _: Unit{}
    case Con{Ro.Row{+i, +o}, +rest} Con{Ro.Row{+j, +u}, +more} Tuple{+e, Tuple{a, h1}}:
      %e : Both(Li.Get(Con{Ro.Row{i, o}, rest}, k), Li.Get(Con{Ro.Row{_, u}, more}, k))
      both.if(U32.is_eq(i, k), o, u, Li.Get(rest, k), Li.Get(more, k), a, same.at(rest, more, k, h1))
    case Nil{} Con{+x, +more} h1: Empty.absurd(Both(None{}, Li.Get(Con{x, more}, k)), h1)
    case Con{+x, +rest} Nil{} h1: Empty.absurd(Both(Li.Get(Con{x, rest}, k), None{}), h1)

def take.pick(b: Bool, +o: Pa.Offer, +u: Pa.Offer, +y: Pa.Offer, +x: Pa.Offer, +e: {Offer.eq(o, u) == b : Bool}, a: Sa.Offer.same(o, x), h: Sa.Offer.same(u, y)) -> Sa.Offer.same(o, Bool.pick(Pa.Offer, b, y, x)):
  match b e:
    case True{} e1: (%Equal.sym(Pa.Offer, o, u, offer.eq(o, u, e1)) : Sa.Offer.same(_, y); h)
    case False{} _: a

def take.same(+o: Pa.Offer, m: Maybe<&2, Pa.Offer>, n: Maybe<&2, Pa.Offer>, +x: Pa.Offer, a: Sa.Offer.same(o, x), h: Both(m, n)) -> Sa.Offer.same(o, Take(o, m, n, x)):
  match m n h:
    case None{} _ _: a
    case Some{_} None{} _: a
    case Some{+u} Some{+y} h1: take.pick(Offer.eq(o, u), o, u, y, x, {==}, a, h1)

# FACT: Mix is a list for the old talk
def mix.same(work: Li.Tab(), us: Li.Tab(), +w2: Li.Tab(), +ws: Li.Tab(), h: Sa.Works.same(work, us), +g: Sa.Works.same(w2, ws)) -> Sa.Works.same(work, Mix(work, us, w2, ws)):
  match work us h:
    case Nil{} Nil{} _: Unit{}
    case Con{Ro.Row{+i, +o}, +rest} Con{Ro.Row{+j, +u}, +more} Tuple{_, Tuple{a, h1}}: ({==}, (take.same(o, Li.Get(w2, i), Li.Get(ws, i), u, a, same.at(w2, ws, i, g)), mix.same(rest, more, w2, ws, h1, g)))
    case Nil{} Con{+x, +more} h1: Empty.absurd(Sa.Works.same(Nil{}, Mix(Nil{}, Con{x, more}, w2, ws)), h1)
    case Con{Ro.Row{+i, +o}, +rest} Nil{} h1: Empty.absurd(Sa.Works.same(Con{Ro.Row{i, o}, rest}, Mix(Con{Ro.Row{i, o}, rest}, Nil{}, w2, ws)), h1)

# what Mix has for a ticket
def Mixed(m: Maybe<&2, Pa.Offer>, x: Maybe<&2, Pa.Offer>, +n: Maybe<&2, Pa.Offer>, +y: Maybe<&2, Pa.Offer>) -> Maybe<&2, Pa.Offer>:
  match m x:
    case Some{+o} Some{z}: Some{Take(o, n, y, z)}
    case _ _: None{}

def mixed.if(b: Bool, +o: Pa.Offer, +u: Pa.Offer, +i: U32, +k: U32, +e: {U32.is_eq(i, k) == b : Bool}, +rest: Li.Tab(), +more: Li.Tab(), +w2: Li.Tab(), +ws: Li.Tab(), h: {Li.Get(Mix(rest, more, w2, ws), k) == Mixed(Li.Get(rest, k), Li.Get(more, k), Li.Get(w2, k), Li.Get(ws, k)) : Maybe<&2, Pa.Offer>}) ->
  {Bool.pick(Maybe<&2, Pa.Offer>, b, Some{Take(o, Li.Get(w2, i), Li.Get(ws, i), u)}, Li.Get(Mix(rest, more, w2, ws), k)) == Mixed(Bool.pick(Maybe<&2, Pa.Offer>, b, Some{o}, Li.Get(rest, k)), Bool.pick(Maybe<&2, Pa.Offer>, b, Some{u}, Li.Get(more, k)), Li.Get(w2, k), Li.Get(ws, k)) : Maybe<&2, Pa.Offer>}:
  match b e:
    case True{} +e1: (%Np.eq.of(i, k, e1) : {Some{Take(o, Li.Get(w2, i), Li.Get(ws, i), u)} == Some{Take(o, Li.Get(w2, _), Li.Get(ws, _), u)} : Maybe<&2, Pa.Offer>}; {==})
    case False{} _: h

def mix.at(work: Li.Tab(), us: Li.Tab(), +w2: Li.Tab(), +ws: Li.Tab(), +k: U32, h: Sa.Works.same(work, us)) -> {Li.Get(Mix(work, us, w2, ws), k) == Mixed(Li.Get(work, k), Li.Get(us, k), Li.Get(w2, k), Li.Get(ws, k)) : Maybe<&2, Pa.Offer>}:
  match work us h:
    case Nil{} Nil{} _: {==}
    case Con{Ro.Row{+i, +o}, +rest} Con{Ro.Row{+j, +u}, +more} Tuple{+e, Tuple{_, h1}}:
      %e : {Li.Get(Mix(Con{Ro.Row{i, o}, rest}, Con{Ro.Row{_, u}, more}, w2, ws), k) == Mixed(Li.Get(Con{Ro.Row{i, o}, rest}, k), Li.Get(Con{Ro.Row{_, u}, more}, k), Li.Get(w2, k), Li.Get(ws, k)) : Maybe<&2, Pa.Offer>}
      mixed.if(U32.is_eq(i, k), o, u, i, k, {==}, rest, more, w2, ws, mix.at(rest, more, w2, ws, k, h1))
    case Nil{} Con{+x, +more} h1: Empty.absurd({Li.Get(Mix(Nil{}, Con{x, more}, w2, ws), k) == Mixed(None{}, Li.Get(Con{x, more}, k), Li.Get(w2, k), Li.Get(ws, k)) : Maybe<&2, Pa.Offer>}, h1)
    case Con{Ro.Row{+i, +o}, +rest} Nil{} h1: Empty.absurd({Li.Get(Mix(Con{Ro.Row{i, o}, rest}, Nil{}, w2, ws), k) == Mixed(Li.Get(Con{Ro.Row{i, o}, rest}, k), None{}, Li.Get(w2, k), Li.Get(ws, k)) : Maybe<&2, Pa.Offer>}, h1)

def got.pick(b: Bool, +run: Ro.Run, +x: Pa.Offer, +y: Pa.Offer, h: Li.Got(run, Some{x}, Some{y})) -> Li.Got(run, Some{Bool.pick(Pa.Offer, b, y, x)}, Some{y}):
  match b:
    case True{}: Inl{{==}}
    case False{}: h

def got.mixed(+run: Ro.Run, m: Maybe<&2, Pa.Offer>, x: Maybe<&2, Pa.Offer>, n: Maybe<&2, Pa.Offer>, y: Maybe<&2, Pa.Offer>, h: Li.Got(run, x, y)) -> Li.Got(run, Mixed(m, x, n, y), y):
  match m x n y h:
    case None{} _ _ _ _: Unit{}
    case Some{_} None{} _ _ _: Unit{}
    case Some{_} Some{_} None{} _ h1: h1
    case Some{_} Some{_} Some{_} None{} h1: h1
    case Some{+o} Some{+z} Some{+u} Some{+v} h1: got.pick(Offer.eq(o, u), run, z, v, h1)

def from.mix(rows: Li.Tab(), +run: Ro.Run, +work: Li.Tab(), +us: Li.Tab(), +w2: Li.Tab(), +ws: Li.Tab(), +h: Sa.Works.same(work, us), +f: Li.From(run, us, ws)) -> Li.From.on(rows, run, Mix(work, us, w2, ws), ws):
  match rows:
    case Nil{}: Unit{}
    case Con{Ro.Row{+k, _}, +rest}:
      ((%Equal.sym(Maybe<&2, Pa.Offer>, Li.Get(Mix(work, us, w2, ws), k), Mixed(Li.Get(work, k), Li.Get(us, k), Li.Get(w2, k), Li.Get(ws, k)), mix.at(work, us, w2, ws, k, h)) : Li.Got(run, _, Li.Get(ws, k)); got.mixed(run, Li.Get(work, k), Li.Get(us, k), Li.Get(w2, k), Li.Get(ws, k), Li.from.at(run, us, ws, k, f))),
        from.mix(rest, run, work, us, w2, ws, h, f))

# FACT: its calls are those of ws or of the run
def mix.from(+run: Ro.Run, +work: Li.Tab(), +us: Li.Tab(), +w2: Li.Tab(), +ws: Li.Tab(), +h: Sa.Works.same(work, us), +f: Li.From(run, us, ws)) -> Li.From(run, Mix(work, us, w2, ws), ws):
  from.mix(Mix(work, us, w2, ws), run, work, us, w2, ws, h, f)

def kept.with(+o: Pa.Offer, x: Maybe<&2, Pa.Offer>, y: Maybe<&2, Pa.Offer>, a: Both(Some{o}, x), b: Both(Some{o}, y)) -> {Mixed(Some{o}, x, Some{o}, y) == y : Maybe<&2, Pa.Offer>}:
  match x y a b:
    case None{} +y1 a1 _: Empty.absurd({Mixed(Some{o}, None{}, Some{o}, y1) == y1 : Maybe<&2, Pa.Offer>}, a1)
    case Some{+z} None{} _ b1: Empty.absurd({Mixed(Some{o}, Some{z}, Some{o}, None{}) == None{} : Maybe<&2, Pa.Offer>}, b1)
    case Some{+z} Some{+v} _ _: (%Equal.sym(Bool, Offer.eq(o, o), True{}, offer.refl(o)) : {Some{Bool.pick(Pa.Offer, _, v, z)} == Some{v} : Maybe<&2, Pa.Offer>}; {==})

# FACT: for a call that is in both talks Mix has the call of ws
def kept(+work: Li.Tab(), +us: Li.Tab(), +w2: Li.Tab(), +ws: Li.Tab(), +k: U32, +o: Pa.Offer, +h: Sa.Works.same(work, us), +g: Sa.Works.same(w2, ws), +e1: {Li.Get(work, k) == Some{o} : Maybe<&2, Pa.Offer>}, +e2: {Li.Get(w2, k) == Some{o} : Maybe<&2, Pa.Offer>}) -> {Li.Get(Mix(work, us, w2, ws), k) == Li.Get(ws, k) : Maybe<&2, Pa.Offer>}:
  +a = {(%e1 : Both(_, Li.Get(us, k)); same.at(work, us, k, h)) : Both(Some{o}, Li.Get(us, k))}
  +b = {(%e2 : Both(_, Li.Get(ws, k)); same.at(w2, ws, k, g)) : Both(Some{o}, Li.Get(ws, k))}
  %Equal.sym(Maybe<&2, Pa.Offer>, Li.Get(Mix(work, us, w2, ws), k), Mixed(Li.Get(work, k), Li.Get(us, k), Li.Get(w2, k), Li.Get(ws, k)), mix.at(work, us, w2, ws, k, h)) : {_ == Li.Get(ws, k) : Maybe<&2, Pa.Offer>}
  %Equal.sym(Maybe<&2, Pa.Offer>, Li.Get(work, k), Some{o}, e1) : {Mixed(_, Li.Get(us, k), Li.Get(w2, k), Li.Get(ws, k)) == Li.Get(ws, k) : Maybe<&2, Pa.Offer>}
  %Equal.sym(Maybe<&2, Pa.Offer>, Li.Get(w2, k), Some{o}, e2) : {Mixed(Some{o}, Li.Get(us, k), _, Li.Get(ws, k)) == Li.Get(ws, k) : Maybe<&2, Pa.Offer>}
  kept.with(o, Li.Get(us, k), Li.Get(ws, k), a, b)
