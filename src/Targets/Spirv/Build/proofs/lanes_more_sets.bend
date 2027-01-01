# The variables behind Show
# =========================
#
# Show sets four variables: T and U0 of its words, Again and Ripe. All others are as before it, also when the lane has then forgotten Goes and Again.

import Base
import ./lanes_shows_again.bend as Ag
import ./lanes_clean_code.bend as Ccx
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Lt
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_late.bend as Mla
import ./lanes_record_code.bend as Rcx
import ./lanes_records.bend as Rs
import ./lanes_show_code.bend as Shc
import ./lanes_shows_run.bend as Sr
import ./lanes_steps.bend as T
import ../../Machine/proofs/top_twice.bend as Tw

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Is(+vs: Vs(), +ws: Vs(), +i: U32) -> Data:
  {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}

def Dif(+k: U32, +i: U32) -> Data:
  {U32.is_eq(k, i) == False{} : Bool}

def step(+us: Lt.Sets(), +vs: Vs(), +k: U32, +x: U32, +i: U32, +n: Dif(k, i), h: Is(vs, Lt.Puts(us, vs), i)) -> Is(vs, Lt.Puts(Con{Lt.Known{k, x}, us}, vs), i):
  Equal.trans(Mu(), Me.At(U32, Me.With(U32, Lt.Puts(us, vs), k, 0, x), i, 0), Me.At(U32, Lt.Puts(us, vs), i, 0), Me.At(U32, vs, i, 0), Lt.with.other(Lt.Puts(us, vs), k, i, 0, x, n), h)

def one(e: Rs.One, +ba: U32, +j: U32, +us: Lt.Sets(), +vs: Vs(), +i: U32, +n: Dif(G.U0(), i), h: Is(vs, Lt.Puts(us, vs), i)) -> Is(vs, Lt.Puts(Rs.One.vars(e, ba, j, us), vs), i):
  match e:
    case Rs.One{True{}, _, _, _, _, _, _}:
      step(us, vs, G.U0(), Rcx.Root(ba, j), i, n, h)
    case Rs.One{False{}, _, _, _, _, _, _}:
      h

def all(es: Rs.Ones(), +ba: U32, +j: U32, +us: Lt.Sets(), +vs: Vs(), +i: U32, +n: Dif(G.U0(), i), h: Is(vs, Lt.Puts(us, vs), i)) -> Is(vs, Lt.Puts(Rs.All.vars(es, ba, j, us), vs), i):
  match es:
    case Nil{}:
      h
    case Con{+e, rest}:
      all(rest, ba, U32.inc(j), Rs.One.vars(e, ba, j, us), vs, i, n, one(e, ba, j, us, vs, i, n, h))

def frozen(+o: U32, +us: Lt.Sets(), +vs: Vs(), +i: U32, +n: Dif(G.T(), i), h: Is(vs, Lt.Puts(us, vs), i)) -> Is(vs, Lt.Puts(Ccx.Frozen.vars(o, us), vs), i):
  step(Con{Lt.Known{G.T(), o}, us}, vs, G.T(), U32.add(o, Ccx.Slack8()), i, n, step(us, vs, G.T(), o, i, n, h))

def nexts(q: Bool, +u: U32, +us: Lt.Sets(), +vs: Vs(), +i: U32, +n: Dif(G.T(), i), +n0: Dif(G.U0(), i), h: Is(vs, Lt.Puts(us, vs), i)) -> Is(vs, Lt.Puts(Shc.Nexts.vars(q, u, us), vs), i):
  match q:
    case True{}:
      frozen(u, Con{Lt.Known{G.U0(), u}, us}, vs, i, n, step(us, vs, G.U0(), u, i, n0, h))
    case False{}:
      h

def Us(+es: Rs.Ones(), +b: Bool, +q: Bool, +ba: U32, +p: U32, +tp: U32, +nb: U32, +ripe: U32) -> Lt.Sets():
  Sr.Vars(es, b, q, ba, p, tp, nb, ripe, Nil{})

def words(+es: Rs.Ones(), +b: Bool, +q: Bool, +ba: U32, +p: U32, +tp: U32, +nb: U32, +vs: Vs(), +i: U32, +n: Dif(G.T(), i), +n0: Dif(G.U0(), i)) -> Is(vs, Lt.Puts(Shc.Shown.vars(b, q, p, tp, nb, Rs.All.vars(es, ba, 0, Nil{})), vs), i):
  +o = Shc.Free(b, tp, p)
  +us = {Rs.All.vars(es, ba, 0, Nil{}) : Lt.Sets()}
  nexts(q, U32.add(o, nb), Ccx.Frozen.vars(o, us), vs, i, n, n0, frozen(o, us, vs, i, n, all(es, ba, 0, Nil{}, vs, i, n0, {==})))

# LEMMA
def keeps(+es: Rs.Ones(), +b: Bool, +q: Bool, +ba: U32, +p: U32, +tp: U32, +nb: U32, +ripe: U32, +vs: Vs(), +i: U32, +n: Dif(G.T(), i), +n0: Dif(G.U0(), i), +n1: Dif(G.Again(), i), +n2: Dif(G.Ripe(), i)) -> Is(vs, Lt.Puts(Us(es, b, q, ba, p, tp, nb, ripe), vs), i):
  +us = {Shc.Shown.vars(b, q, p, tp, nb, Rs.All.vars(es, ba, 0, Nil{})) : Lt.Sets()}
  step(Con{Lt.Known{G.Ripe(), ripe}, us}, vs, G.Again(), 1, i, n1, step(us, vs, G.Ripe(), ripe, i, n2, words(es, b, q, ba, p, tp, nb, vs, i, n, n0)))

# LEMMA
def none(+es: Rs.Ones(), +b: Bool, +q: Bool, +ba: U32, +p: U32, +tp: U32, +nb: U32, +ripe: U32, +vs: Vs(), +i: U32, +n: Dif(G.T(), i), +n0: Dif(G.U0(), i), +n1: Dif(G.Again(), i), +n2: Dif(G.Ripe(), i), +n3: Dif(G.Goes(), i)) -> Is(vs, Ag.none(Lt.Puts(Us(es, b, q, ba, p, tp, nb, ripe), vs)), i):
  +xs = {Lt.Puts(Us(es, b, q, ba, p, tp, nb, ripe), vs) : Vs()}
  Equal.trans(Mu(), Me.At(U32, Ag.none(xs), i, 0), Me.At(U32, xs, i, 0), Me.At(U32, vs, i, 0), Mla.none.at(xs, i, n3, n1), keeps(es, b, q, ba, p, tp, nb, ripe, vs, i, n, n0, n1, n2))

# LEMMA
def none.def(+es: Rs.Ones(), +b: Bool, +q: Bool, +ba: U32, +p: U32, +tp: U32, +nb: U32, +ripe: U32, +vs: Vs(), +i: U32, +n: Dif(G.T(), i), +n0: Dif(G.U0(), i), +n1: Dif(G.Again(), i), +n2: Dif(G.Ripe(), i), +n3: Dif(G.Goes(), i)) -> {T.D(Ag.none(Lt.Puts(Us(es, b, q, ba, p, tp, nb, ripe), vs)), i) == T.D(vs, i) : U32}:
  Equal.cong(Mu(), U32, z => Maybe.default(&2, U32, z, 0), Me.At(U32, Ag.none(Lt.Puts(Us(es, b, q, ba, p, tp, nb, ripe), vs)), i, 0), Me.At(U32, vs, i, 0), none(es, b, q, ba, p, tp, nb, ripe, vs, i, n, n0, n1, n2, n3))

def room(us: Lt.Sets(), +vs: Vs(), +r: Lt.Room(vs)) -> Lt.Room(Lt.Puts(us, vs)):
  match us:
    case Nil{}:
      r
    case Con{Lt.Known{+k, +x}, +rest}:
      Tw.room(Lt.Puts(rest, vs), k, x, room(rest, vs, r))

# LEMMA. The lane looks again
def again(+es: Rs.Ones(), +b: Bool, +q: Bool, +ba: U32, +p: U32, +tp: U32, +nb: U32, +ripe: U32, +vs: Vs(), +r: Lt.Room(vs)) -> Tw.Is(Ag.cleared(Lt.Puts(Us(es, b, q, ba, p, tp, nb, ripe), vs)), G.Again(), 1):
  +us = {Con{Lt.Known{G.Ripe(), ripe}, Shc.Shown.vars(b, q, p, tp, nb, Rs.All.vars(es, ba, 0, Nil{}))} : Lt.Sets()}
  Equal.trans(Mu(), Me.At(U32, Ag.cleared(Lt.Puts(Us(es, b, q, ba, p, tp, nb, ripe), vs)), G.Again(), 0), Me.At(U32, Lt.Puts(Us(es, b, q, ba, p, tp, nb, ripe), vs), G.Again(), 0), Some{1}, Lt.with.other(Lt.Puts(Us(es, b, q, ba, p, tp, nb, ripe), vs), G.Goes(), G.Again(), 0, 0, {==}), Lt.with.same(Lt.Puts(us, vs), G.Again(), 0, 1, Lt.there(Lt.Puts(us, vs), G.Again(), room(us, vs, r), {==})))
