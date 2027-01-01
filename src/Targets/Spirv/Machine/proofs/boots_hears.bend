# The first lane hears the host, when there are no pieces
# =======================================================
#
# Owner.start of ../group.bend in the modes new and none. The answer to a question for pages (the word 4) goes to the word that the program asked for (34 for the memory, 38 for the arrays), and to the word 34 when the lane asked
# for itself (At.short is 2): then it has more now, or the host gave none. Five words count, and it writes no other one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./writes.bend as W
import ./cells.bend as C
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./board_text.bend as Bt
import ./owner_start_text.bend as Y
import ./start_text.bend as St
import ./work_start.bend as Ws

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Md(q: Bool) -> U32:
  Bool.pick(U32, q, G.Mode.new(), G.Mode.none())

def Rs(+two: Nat) -> A.Areas():
  St.Areas(two)

def Facts(+q: Bool) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{0}}, V.Fact{G.Mode(), A.Num{Md(q)}}]

# r4: what the host said last. al, tw: the pages of the memory and of the arrays. ak: the buffer that the program asked for. sh: At.short
def Words(+r4: U32, +al: U32, +tw: U32, +ak: U32, +sh: U32) -> V.Cells():
  [V.Cell{0n, 4, A.Num{r4}}, V.Cell{0n, 34, A.Num{al}}, V.Cell{0n, 38, A.Num{tw}}, V.Cell{1n, G.At.asks(), A.Num{ak}}, V.Cell{1n, G.At.short(), A.Num{sh}}]

def All(k: Y.Ask, +r4: U32, +al: U32) -> U32:
  match k:
    case Y.Ask.memory{}:
      r4
    case _:
      al

def Two(k: Y.Ask, +r4: U32, +tw: U32) -> U32:
  match k:
    case Y.Ask.flat{}:
      r4
    case _:
      tw

# The parts of the code
# ---------------------

def Many() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many())), G.Hold(G.K(G.At.used()), G.V(G.T2()), G.Hold(G.K(U32.add(G.At.used(), 1)), G.V(G.U0()), G.Hold(G.K(G.At.free()), G.Bits.count(G.V(G.FL()), G.V(G.FH())),
    G.When(Ma.Ge(G.M(G.K(G.At.many())), G.Width()), G.Hold(G.K(G.At.away.now()), G.K(1), Ma.End()))))))

def Asked() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.asked())), G.Pieces.answer())

def More() -> Sh.Code:
  Ma.Put(0, G.K(G.Pages.all()), Sh.Exp.at{0, G.K(4)}, G.Hold(G.K(G.At.short()), G.K(0), Ma.End()))

def None() -> Sh.Code:
  G.Hold(G.K(G.At.short()), G.K(3), Ma.End())

def Shorts() -> Sh.Code:
  Sh.Code.if{Ma.Lt(G.Reg(G.Pages.all()), Sh.Exp.at{0, G.K(4)}), More(), None(), Ma.End()}

def Short() -> Sh.Code:
  G.When(Ma.Eq(G.M(G.K(G.At.short())), G.K(2)), Shorts())

def parts() -> {G.Owner.start() == G.Seq(Y.Asks(), G.Seq(Many(), G.Seq(Asked(), G.Seq(Short(), Y.Last())))) : Sh.Code}:
  {==}

# The runs
# --------

# the code c runs from vs and bs to the words ps, and sets nothing
def Ran(+c: Sh.Code, +two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ps: V.Cells(), +i: U32, +j: U32) -> Data:
  K.P2({T.Code(c, 0, vs, bs) == Some{Me.St{vs, cs}} : Mst()}, K.P2(V.All(ps, Rs(two), 0, cs), K.P2(R.Miss(ps, Rs(two), 0, i, j), C.Kept(bs, cs, i, j))))

def ran.of(+c: Sh.Code, +two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +ps: V.Cells(), +i: U32, +j: U32, h: R.Ends(R.Run(c, 0, Nil{}, vs, bs, Rs(two)), R.State{Nil{}, ps}, vs, Facts(q), bs, Rs(two), 0, i, j)) -> Sigma<&2, &2, Mm.Buffers, cs => Ran(c, two, q, vs, bs, cs, ps, i, j)>:
  match h:
    case Tuple{+cs, Tuple{+e, Tuple{Tuple{_, Tuple{_, Tuple{_, +al}}}, Tuple{+mi, +k}}}}:
      (cs, (e, (al, (mi, k))))

def sure(+two: Nat, +q: Bool, +vs: Vs(), +ps: V.Cells(), +bs: Mm.Buffers, +ha: L.Has.all(V.Un(Facts(q), Rs(two)), vs), +al: V.All(ps, Rs(two), 0, bs)) -> R.Sure(Nil{}, vs, Facts(q), ps, bs, Rs(two), 0):
  (ha, ({==}, (V.known(Facts(q), vs, G.Base(), A.Num{0}, Rs(two), ha, {==}), al)))

def goes(+c: Sh.Code, +two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +ps: V.Cells(), +p2: V.Cells(), +i: U32, +j: U32, +fi: A.Areas.fine(Rs(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(q), Rs(two)), vs), +al: V.All(ps, Rs(two), 0, bs), +mi: R.Miss(ps, Rs(two), 0, i, j), +h: {R.Go(c, Nil{}, Facts(q), ps, Rs(two)) == Some{R.State{Nil{}, p2}} : Maybe<&2, R.State>}) ->
  Sigma<&2, &2, Mm.Buffers, cs => Ran(c, two, q, vs, bs, cs, p2, i, j)>:
  ran.of(c, two, q, vs, bs, p2, i, j, R.go(c, 0, Nil{}, vs, Facts(q), ps, bs, R.State{Nil{}, p2}, Rs(two), 0, i, j, r, fi, sure(two, q, vs, ps, bs, ha, al), mi, h))

def asks(k: Y.Ask, +two: Nat, +q: Bool, +r4: U32, +al: U32, +tw: U32, +sh: U32) -> {R.Go(Y.Asks(), Nil{}, Facts(q), Words(r4, al, tw, Y.Ask.num(k), sh), Rs(two)) == Some{R.State{Nil{}, Words(r4, All(k, r4, al), Two(k, r4, tw), 0, sh)}} : Maybe<&2, R.State>}:
  match k:
    case Y.Ask.none{}:
      {==}
    case Y.Ask.memory{}:
      {==}
    case Y.Ask.flat{}:
      {==}

# the count al of the pages stays: the lane did not ask for itself, or the answer r4 is no more
def Stays(+sh: U32, +r4: U32, +al: U32) -> Data:
  Either<&2, &2, {U32.is_eq(sh, 2) == False{} : Bool}, {U32.is_lt(al, r4) == False{} : Bool}>

# a2: the count after that
def Pages.now(+sh: U32, +r4: U32, +al: U32, +a2: U32) -> Data:
  Either<&2, &2, K.P2({a2 == al : U32}, Stays(sh, r4, al)), K.P2({U32.is_eq(sh, 2) == True{} : Bool}, {a2 == r4 : U32})>

# no more pages than there are
def less.no(b: Bool, h: {U32.is_ne(Me.Bit(b), 0) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

# after the answer for the program and the one for the lane itself
def Heard(+c: Sh.Code, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, U32, a2 => Sigma<&2, &2, U32, s2 => K.P2({T.Code(c, 0, vs, bs) == Some{Me.St{vs, cs}} : Mst()}, K.P2(V.All(Words(r4, a2, tw, 0, s2), Rs(two), 0, cs), K.P2(K.P2({U32.is_eq(s2, 2) == False{} : Bool}, Pages.now(sh, r4, al, a2)),
    K.P2(R.Miss(Words(r4, a2, tw, 0, s2), Rs(two), 0, i, j), C.Kept(bs, cs, i, j)))))>>>

def shorts.more(+two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +e: {T.Code(Shorts(), 0, vs, bs) == T.Code(More(), 0, vs, bs) : Mst()}, +eh: {U32.is_eq(sh, 2) == True{} : Bool}, h: Sigma<&2, &2, Mm.Buffers, cs => Ran(More(), two, q, vs, bs, cs, Words(r4, r4, tw, 0, 0), i, j)>) -> Heard(Shorts(), two, vs, bs, r4, al, tw, sh, i, j):
  match h:
    case Tuple{+cs, Tuple{+run, Tuple{+a, Tuple{+m, +k}}}}:
      (cs, (r4, (0, (Equal.trans(Mst(), T.Code(Shorts(), 0, vs, bs), T.Code(More(), 0, vs, bs), Some{Me.St{vs, cs}}, e, run), (a, (({==}, Inr{(eh, {==})}), (m, k)))))))

def shorts.none(+two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +e: {T.Code(Shorts(), 0, vs, bs) == T.Code(None(), 0, vs, bs) : Mst()}, +no: {U32.is_lt(al, r4) == False{} : Bool}, h: Sigma<&2, &2, Mm.Buffers, cs => Ran(None(), two, q, vs, bs, cs, Words(r4, al, tw, 0, 3), i, j)>) -> Heard(Shorts(), two, vs, bs, r4, al, tw, sh, i, j):
  match h:
    case Tuple{+cs, Tuple{+run, Tuple{+a, Tuple{+m, +k}}}}:
      (cs, (al, (3, (Equal.trans(Mst(), T.Code(Shorts(), 0, vs, bs), T.Code(None(), 0, vs, bs), Some{Me.St{vs, cs}}, e, run), (a, (({==}, Inl{({==}, Inr{no})}), (m, k)))))))

def shorts.if(l: Bool, +two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Rs(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(q), Rs(two)), vs), +aw: V.All(Words(r4, al, tw, 0, sh), Rs(two), 0, bs), +mi: R.Miss(Words(r4, al, tw, 0, sh), Rs(two), 0, i, j), +eh: {U32.is_eq(sh, 2) == True{} : Bool}, +el: {U32.is_ne(Me.Bit(U32.is_lt(al, r4)), 0) == l : Bool},
  +e: {T.Code(Shorts(), 0, vs, bs) == T.Code(Bool.pick(Sh.Code, U32.is_ne(Me.Bit(U32.is_lt(al, r4)), 0), More(), None()), 0, vs, bs) : Mst()}) -> Heard(Shorts(), two, vs, bs, r4, al, tw, sh, i, j):
  match l:
    case True{}:
      shorts.more(two, q, vs, bs, r4, al, tw, sh, i, j, (%el : {T.Code(Shorts(), 0, vs, bs) == T.Code(Bool.pick(Sh.Code, _, More(), None()), 0, vs, bs) : Mst()}; e), eh, goes(More(), two, q, vs, bs, Words(r4, al, tw, 0, sh), Words(r4, r4, tw, 0, 0), i, j, fi, r, ha, aw, mi, {==}))
    case False{}:
      shorts.none(two, q, vs, bs, r4, al, tw, sh, i, j, (%el : {T.Code(Shorts(), 0, vs, bs) == T.Code(Bool.pick(Sh.Code, _, More(), None()), 0, vs, bs) : Mst()}; e), less.no(U32.is_lt(al, r4), el), goes(None(), two, q, vs, bs, Words(r4, al, tw, 0, sh), Words(r4, al, tw, 0, 3), i, j, fi, r, ha, aw, mi, {==}))

def same(+c: Sh.Code, +d: Sh.Code, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +e: {T.Code(c, 0, vs, bs) == T.Code(d, 0, vs, bs) : Mst()}, h: Heard(d, two, vs, bs, r4, al, tw, sh, i, j)) -> Heard(c, two, vs, bs, r4, al, tw, sh, i, j):
  match h:
    case Tuple{+cs, Tuple{+a2, Tuple{+s2, Tuple{+run, +m}}}}:
      (cs, (a2, (s2, (Equal.trans(Mst(), T.Code(c, 0, vs, bs), T.Code(d, 0, vs, bs), Some{Me.St{vs, cs}}, e, run), m))))

def short.if(z: Bool, +two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Rs(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(q), Rs(two)), vs), +aw: V.All(Words(r4, al, tw, 0, sh), Rs(two), 0, bs), +mi: R.Miss(Words(r4, al, tw, 0, sh), Rs(two), 0, i, j), +ez: {U32.is_eq(sh, 2) == z : Bool},
  +e: {T.Code(Short(), 0, vs, bs) == T.Code(Bool.pick(Sh.Code, U32.is_eq(sh, 2), Shorts(), Ma.End()), 0, vs, bs) : Mst()}) -> Heard(Short(), two, vs, bs, r4, al, tw, sh, i, j):
  match z:
    case True{}:
      same(Short(), Shorts(), two, vs, bs, r4, al, tw, sh, i, j, (%ez : {T.Code(Short(), 0, vs, bs) == T.Code(Bool.pick(Sh.Code, _, Shorts(), Ma.End()), 0, vs, bs) : Mst()}; e),
        shorts.if(U32.is_ne(Me.Bit(U32.is_lt(al, r4)), 0), two, q, vs, bs, r4, al, tw, sh, i, j, fi, r, ha, aw, mi, ez, {==}, T.ask(Ma.Lt(G.Reg(G.Pages.all()), Sh.Exp.at{0, G.K(4)}), More(), None(), 0, Nil{}, vs, Facts(q), Words(r4, al, tw, 0, sh), bs, Rs(two), 0, A.Num{Me.Bit(U32.is_lt(al, r4))}, r, fi, sure(two, q, vs, Words(r4, al, tw, 0, sh), bs, ha, aw), {==})))
    case False{}:
      (bs, (al, (sh, ((%ez : {T.Code(Short(), 0, vs, bs) == T.Code(Bool.pick(Sh.Code, _, Shorts(), Ma.End()), 0, vs, bs) : Mst()}; e), (aw, ((ez, Inl{({==}, Inl{ez})}), (mi, ({==}, {==}))))))))

def short(+two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Rs(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(q), Rs(two)), vs), +aw: V.All(Words(r4, al, tw, 0, sh), Rs(two), 0, bs), +mi: R.Miss(Words(r4, al, tw, 0, sh), Rs(two), 0, i, j)) -> Heard(Short(), two, vs, bs, r4, al, tw, sh, i, j):
  short.if(U32.is_eq(sh, 2), two, q, vs, bs, r4, al, tw, sh, i, j, fi, r, ha, aw, mi, {==}, Ws.when(Ma.Eq(G.M(G.K(G.At.short())), G.K(2)), Shorts(), 0, vs, bs, Me.Bit(U32.is_eq(sh, 2)), U32.is_eq(sh, 2),
    R.value(Ma.Eq(G.M(G.K(G.At.short())), G.K(2)), 0, Nil{}, vs, Facts(q), Words(r4, al, tw, 0, sh), bs, Rs(two), 0, A.Num{Me.Bit(U32.is_eq(sh, 2))}, r, fi, sure(two, q, vs, Words(r4, al, tw, 0, sh), bs, ha, aw), {==}), T.bit(U32.is_eq(sh, 2))))

def mode.no(q: Bool, m: Bool) -> {U32.is_ne(Me.Bit(U32.is_eq(Md(q), Bool.pick(U32, m, G.Mode.many(), G.Mode.asked()))), 0) == False{} : Bool}:
  match q m:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# a question for another mode
def other(+m: Bool, +a: Sh.Code, +two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +fi: A.Areas.fine(Rs(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(q), Rs(two)), vs)) -> {T.Code(G.When(Ma.Eq(G.V(G.Mode()), G.K(Bool.pick(U32, m, G.Mode.many(), G.Mode.asked()))), a), 0, vs, bs) == Some{Me.St{vs, bs}} : Mst()}:
  +t = Ma.Eq(G.V(G.Mode()), G.K(Bool.pick(U32, m, G.Mode.many(), G.Mode.asked())))
  +x = Me.Bit(U32.is_eq(Md(q), Bool.pick(U32, m, G.Mode.many(), G.Mode.asked())))
  Ws.when(t, a, 0, vs, bs, x, False{}, R.value(t, 0, Nil{}, vs, Facts(q), Nil{}, bs, Rs(two), 0, A.Num{x}, r, fi, sure(two, q, vs, Nil{}, bs, ha, Unit{}), {==}), mode.no(q, m))

def last.of(q: Bool, +ws: Vs(), +cs: Mm.Buffers) -> {Me.St.then(Bool.pick(Mst(), U32.is_ne(Me.Bit(U32.is_eq(Md(q), G.Mode.many())), 0), T.Code(G.Wishes(), 0, ws, cs), T.Code(Ma.Let(G.Allowed(), G.K(0), Ma.End()), 0, ws, cs)), us => ds => Some{Me.St{us, ds}}) == Some{Me.St{Me.With(U32, ws, G.Allowed(), 0, 0), cs}} : Mst()}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

# without pieces no call is offered
def last(+q: Bool, +ws: Vs(), +cs: Mm.Buffers, +h: Bt.Vars.has(ws, G.Mode(), Md(q))) -> {T.Code(Y.Last(), 0, ws, cs) == Some{Me.St{Me.With(U32, ws, G.Allowed(), 0, 0), cs}} : Mst()}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Mode(), 0), Some{Md(q)}, h) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, +x => Maybe.bind(&2, U32, U32, Some{G.Mode.many()}, y => Me.Bin.eval(Sh.Bin.eq{}, x, y))), x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), T.Code(G.Wishes(), 0, ws, cs), T.Code(Ma.Let(G.Allowed(), G.K(0), Ma.End()), 0, ws, cs)), us => ds => Some{Me.St{us, ds}})) == Some{Me.St{Me.With(U32, ws, G.Allowed(), 0, 0), cs}} : Mst()}
  last.of(q, ws, cs)

def next(+a: Sh.Code, +b: Sh.Code, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +m: Mst(), +e: {T.Code(a, 0, vs, bs) == Some{Me.St{vs, cs}} : Mst()}, +f: {T.Code(b, 0, vs, cs) == m : Mst()}) -> {T.Code(G.Seq(a, b), 0, vs, bs) == m : Mst()}:
  Equal.trans(Mst(), T.Goes(T.Code(a, 0, vs, bs), b, 0), T.Code(b, 0, vs, cs), m, Equal.cong(Mst(), Mst(), m => T.Goes(m, b, 0), T.Code(a, 0, vs, bs), Some{Me.St{vs, cs}}, e), f)

# WHAT IS IN CONTROL AFTER IT. a2, s2: the pages of the memory, and At.short
def Told(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, U32, a2 => Sigma<&2, &2, U32, s2 => K.P2({T.Code(G.Owner.start(), 0, vs, bs) == Some{Me.St{Me.With(U32, vs, G.Allowed(), 0, 0), cs}} : Mst()}, K.P2(V.All(Words(r4, a2, Two(k, r4, tw), 0, s2), Rs(two), 0, cs), K.P2(K.P2({U32.is_eq(s2, 2) == False{} : Bool}, Pages.now(sh, r4, All(k, r4, al), a2)), C.Kept(bs, cs, i, j))))>>>

def told.of(+two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Rs(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(q), Rs(two)), vs), +e: {T.Code(Y.Asks(), 0, vs, bs) == Some{Me.St{vs, cs}} : Mst()}, +kp: C.Kept(bs, cs, i, j), h: Heard(Short(), two, vs, cs, r4, All(k, r4, al), Two(k, r4, tw), sh, i, j)) -> Told(two, vs, bs, k, r4, al, tw, sh, i, j):
  match kp h:
    case Tuple{+k1, +z1} Tuple{+ds, Tuple{+a2, Tuple{+s2, Tuple{+run, Tuple{+aw, Tuple{+w, Tuple{_, Tuple{+k2, +z2}}}}}}}}:
      +end = {Some{Me.St{Me.With(U32, vs, G.Allowed(), 0, 0), ds}} : Mst()}
      (ds, (a2, (s2, ((%Equal.sym(Sh.Code, G.Owner.start(), G.Seq(Y.Asks(), G.Seq(Many(), G.Seq(Asked(), G.Seq(Short(), Y.Last())))), parts()) : {T.Code(_, 0, vs, bs) == end : Mst()};
          next(Y.Asks(), G.Seq(Many(), G.Seq(Asked(), G.Seq(Short(), Y.Last()))), vs, bs, cs, end, e, next(Many(), G.Seq(Asked(), G.Seq(Short(), Y.Last())), vs, cs, cs, end, other(True{}, Ws.Rest(Many()), two, q, vs, cs, fi, r, ha),
            next(Asked(), G.Seq(Short(), Y.Last()), vs, cs, cs, end, other(False{}, G.Pieces.answer(), two, q, vs, cs, fi, r, ha), next(Short(), Y.Last(), vs, cs, ds, end, run, last(q, vs, ds, V.known(Facts(q), vs, G.Mode(), A.Num{Md(q)}, Rs(two), ha, {==}))))))),
        (aw, (w, (Equal.trans(Maybe<&2, U32>, Me.Read(ds, i, j), Me.Read(cs, i, j), Me.Read(bs, i, j), k2, k1), Equal.trans(Maybe<&2, U32>, W.Size(ds, i), W.Size(cs, i), W.Size(bs, i), z2, z1))))))))

def told.on(+two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Rs(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(q), Rs(two)), vs), h: Sigma<&2, &2, Mm.Buffers, cs => Ran(Y.Asks(), two, q, vs, bs, cs, Words(r4, All(k, r4, al), Two(k, r4, tw), 0, sh), i, j)>) -> Told(two, vs, bs, k, r4, al, tw, sh, i, j):
  match h:
    case Tuple{+cs, Tuple{+e, Tuple{+aw, Tuple{+mi, +kp}}}}:
      told.of(two, q, vs, bs, cs, k, r4, al, tw, sh, i, j, fi, r, ha, e, kp, short(two, q, vs, cs, r4, All(k, r4, al), Two(k, r4, tw), sh, i, j, fi, r, ha, aw, mi))

# LEMMA. i and j: any other word
def told(+two: Nat, +q: Bool, +vs: Vs(), +bs: Mm.Buffers, +k: Y.Ask, +r4: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Rs(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(q), Rs(two)), vs), +aw: V.All(Words(r4, al, tw, Y.Ask.num(k), sh), Rs(two), 0, bs), +mi: R.Miss(Words(r4, al, tw, Y.Ask.num(k), sh), Rs(two), 0, i, j)) -> Told(two, vs, bs, k, r4, al, tw, sh, i, j):
  told.on(two, q, vs, bs, k, r4, al, tw, sh, i, j, fi, r, ha, goes(Y.Asks(), two, q, vs, bs, Words(r4, al, tw, Y.Ask.num(k), sh), Words(r4, All(k, r4, al), Two(k, r4, tw), 0, sh), i, j, fi, r, ha, aw, mi, asks(k, two, q, r4, al, tw, sh)))
