# The first lane away from its place decides: what its variables are
# ==================================================================
#
# From the way `away` of ./lanes_lane.bend: the lane is the first one, and its program is parked. Then from Seen of ./lanes_left_law.bend: the variables, and the state (Parked of ./lanes_away_state.bend) on the buffers us after Kept.code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/gives.bend as Gi
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_away_state.bend as Ap
import ./lanes_away_words.bend as Aw
import ./lanes_boots_act.bend as Bo
import ./lanes_code_says.bend as St
import ./lanes_enter_way.bend as Ew
import ./lanes_first_vars.bend as Fv
import ./lanes_lane.bend as La
import ./lanes_left_given.bend as Lg
import ./lanes_left_law.bend as Ll
import ./lanes_main.bend as M
import ./lanes_make_numbers.bend as Mn
import ./lanes_now.bend as N
import ./lanes_owner_has.bend as Ho
import ./lanes_owner_writes.bend as Lw
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

# The way
# -------

def Gone(w: La.Way) -> Bool:
  match w:
    case La.Way.away{}:
      True{}
    case _:
      False{}

def no.pick(b: Bool, +a: La.Way, +c: La.Way, +ha: {Gone(a) == False{} : Bool}, +hc: {Gone(c) == False{} : Bool}) -> {Gone(La.Way.pick(b, a, c)) == False{} : Bool}:
  match b:
    case True{}:
      ha
    case False{}:
      hc

def first(b: Bool, +a: La.Way, +c: La.Way, +hc: {Gone(c) == False{} : Bool}, e: {Gone(La.Way.pick(b, a, c)) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, Equal.trans(Bool, False{}, Gone(c), True{}, Equal.sym(Bool, Gone(c), False{}, hc), e))

def second(b: Bool, +a: La.Way, +c: La.Way, +ha: {Gone(a) == False{} : Bool}, e: {Gone(La.Way.pick(b, a, c)) == True{} : Bool}) -> K.P2({b == False{} : Bool}, {Gone(c) == True{} : Bool}):
  match b:
    case True{}:
      K.ff(K.P2({True{} == False{} : Bool}, {Gone(c) == True{} : Bool}), Equal.trans(Bool, False{}, Gone(a), True{}, Equal.sym(Bool, Gone(a), False{}, ha), e))
    case False{}:
      ({==}, e)

def lent(+n: U32, +x: Me.St) -> {Gone(La.Way.lent(n, x)) == False{} : Bool}:
  +e = {no.pick(La.Is(La.Unneeded.exp(), n, x), La.Way.ended{}, La.Way.works{}, {==}, {==}) : {Gone(La.Way.pick(La.Is(La.Unneeded.exp(), n, x), La.Way.ended{}, La.Way.works{})) == False{} : Bool}}
  +i = {La.Way.pick(La.Is(La.Doing.exp(1), n, x), La.Way.pick(La.Is(La.Unneeded.exp(), n, x), La.Way.ended{}, La.Way.works{}), La.Way.idle{}) : La.Way}
  +f = {no.pick(La.Is(La.Doing.exp(1), n, x), La.Way.pick(La.Is(La.Unneeded.exp(), n, x), La.Way.ended{}, La.Way.works{}), La.Way.idle{}, e, {==}) : {Gone(i) == False{} : Bool}}
  +r = {La.Way.pick(La.Is(La.Doing.exp(4), n, x), La.Way.leaves{}, i) : La.Way}
  +g = {no.pick(La.Is(La.Doing.exp(4), n, x), La.Way.leaves{}, i, {==}, f) : {Gone(r) == False{} : Bool}}
  no.pick(La.Is(Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)), n, x) && La.Is(La.Given.exp(), n, x), La.Way.enters{}, r, {==}, g)

def Says(+n: U32, +x: Me.St) -> Data:
  K.P2({La.Is(G.V(G.Me()), n, x) == False{} : Bool}, {La.Is(G.V(G.Aside()), n, x) == True{} : Bool})

# LEMMA
def says(+h: La.Here, +x: Me.St, e: {La.Way.of(h, x) == La.Way.away{} : La.Way}) -> Says(La.Here.n(h), x):
  +n = La.Here.n(h)
  +o = {La.Way.pick(La.Is(G.V(G.Aside()), n, x), La.Way.away{}, La.Way.owner{}) : La.Way}
  +q = {second(La.Is(G.V(G.Me()), n, x), La.Way.lent(n, x), o, lent(n, x), Equal.cong(La.Way, Bool, z => Gone(z), La.Way.of(h, x), La.Way.away{}, e)) : K.P2({La.Is(G.V(G.Me()), n, x) == False{} : Bool}, {Gone(o) == True{} : Bool})}
  (K.p2.fst({La.Is(G.V(G.Me()), n, x) == False{} : Bool}, {Gone(o) == True{} : Bool}, q), first(La.Is(G.V(G.Aside()), n, x), La.Way.away{}, La.Way.owner{}, {==}, K.p2.snd({La.Is(G.V(G.Me()), n, x) == False{} : Bool}, {Gone(o) == True{} : Bool}, q)))

def me(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), h: St.Says(La.Fixed.code(), n, vs, bs)) -> Bt.Vars.has(vs, G.Me(), n):
  match h:
    case (a, _):
      Fv.value(G.Me(), Sh.Exp.lane{}, n, Nil{}, vs, bs, n, r, {==}, Unit{}, {==}, a)

# LEMMA: it is the first lane
def zero(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +sl: Se.Small(l), +fx: La.Holds(La.Fixed.code(), Gr.U(l), Me.St{vs, bs}), h: Says(Gr.U(l), Me.St{vs, bs})) -> {l == 0n : Nat}:
  (a, _) = h
  Gi.nz(l, sl, (%Ew.value(G.V(G.Me()), Gr.U(l), vs, bs, Gr.U(l), r, me(Gr.U(l), vs, bs, r, St.says(La.Fixed.code(), Gr.U(l), vs, bs, r, {==}, fx))) : {U32.is_ne(_, 0) == False{} : Bool}; a))

# LEMMA: its program is parked
def parks(+vs: Xs(), +bs: Mm.Buffers, +p: U32, +r: L.Room(vs), +hp: Bt.Vars.has(vs, G.Aside(), p), h: Says(0, Me.St{vs, bs})) -> {U32.is_ne(p, 0) == True{} : Bool}:
  (_, a) = h
  %Ew.value(G.V(G.Aside()), 0, vs, bs, p, r, hp) : {U32.is_ne(_, 0) == True{} : Bool}
  a

# All that is known
# -----------------

# tn: the turns of a dispatch. b: the bank that the lane reads. pk: where the program is parked. cl: the class of the pieces. gr: the checkpoint
def Mine(+two: Nat, +w: Nat, +tn: U32, +b: Bool, +pk: U32, +cl: U32, +gr: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(L.Room(vs), Gc.And(Lg.Given(two, w, bs), {U32.is_ne(pk, 0) == True{} : Bool})), Gc.And(Gc.And(Ho.Words(bs, two, tn, Me.Bit(b), G.Mode.many(), pk, cl, gr), Ho.All(two, tn, Me.Bit(b), G.Mode.many(), pk, cl, gr, vs)),
    Gc.And(Gc.And(Bt.Vars.has(vs, G.Stage(), 9), Gc.And(Bt.Vars.has(vs, Ma.Run(), 1), Bt.Vars.has(vs, G.Vars(), Gr.U(w)))), La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], Me.St{vs, bs}))))

# the bank that the lane reads, as a Bool
def Reads(+r: U32) -> Bool:
  U32.is_eq(N.Other(r), 1)

def bank(+r: U32, h: {U32.is_lt(r, 2) == True{} : Bool}) -> {N.Other(r) == Me.Bit(Reads(r)) : U32}:
  Bo.bit(r, x => {N.Other(x) == Me.Bit(Reads(x)) : U32}, h, {==}, {==})

def Opened(+ix: Maybe<&2, N.Far>, t: N.Turn, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(U32, tn => Hp.Ex(U32, pk => Hp.Ex(U32, cl => Hp.Ex(U32, gr => Gc.And(Mine(N.Prog.two(g), w, tn, Reads(r), pk, cl, gr, vs, bs), Gc.And({N.Other(r) == Me.Bit(Reads(r)) : U32}, Gc.And(Aw.Wrote(N.Prog.two(g), bs, us), Ap.Parked(ix, N.Turn{g, q, s, r, e, w}, w0, a, us))))))))

# The state says the mode, the class and the bank
# -----------------------------------------------

def From(+us: Mm.Buffers, +two: Nat, +r: U32) -> Data:
  Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(S.Link.is(us, two, G.At.mode(), G.Mode.many()), Gc.And(S.Link.is(us, two, G.At.parity(), N.Other(r)), Hp.Ex(U32, c => Gc.And(S.Link.is(us, two, G.At.class(), c), Mn.Class(c))))))

def many(ts: Ap.Ts(), +g: N.Prog, +said: Ap.Ids(), +cs: S.Cells, +us: Mm.Buffers, +m: U32, h: Ap.Heads(ts, g, said, cs, us, m)) -> {m == G.Mode.many() : U32}:
  match h:
    case (_, (_, (_, (_, (_, e))))):
      e

def class(+us: Mm.Buffers, +two: Nat, h: N.Class.now(us, two)) -> Hp.Ex(U32, c => Gc.And(S.Link.is(us, two, G.At.class(), c), Mn.Class(c))):
  match h:
    case (+c, (a, l)):
      (c, (a, Mn.class(c, l)))

def parity(+us: Mm.Buffers, +two: Nat, +r: U32, +w: Nat, h: N.Banks.now(us, two, r, 0n, w)) -> Gc.And(S.Yes(U32.is_lt(r, 2)), S.Link.is(us, two, G.At.parity(), N.Other(r))):
  match h:
    case (a, (b, _)):
      (a, b)

def froms(+us: Mm.Buffers, +two: Nat, +r: U32, +m: U32, +e: {m == G.Mode.many() : U32}, +l: S.Link.is(us, two, G.At.mode(), m), k: N.Root.now(us, two), b: Gc.And(S.Yes(U32.is_lt(r, 2)), S.Link.is(us, two, G.At.parity(), N.Other(r)))) -> From(us, two, r):
  match k b:
    case Tuple{_, Tuple{c, _}} Tuple{b0, b1}:
      (b0, ((%e : S.Link.is(us, two, G.At.mode(), _); l), (b1, class(us, two, c))))

def from(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, h: Ap.Parked(ix, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> From(us, N.Prog.two(g), r):
  match h:
    case (+cs, (+m, (+p, (+k, (+c, (hd, ((_, (_, (_, (_, ((((_, rt), _), (lm, _))))))), (_, bk)))))))):
      froms(us, N.Prog.two(g), r, m, many(N.All.tasks(a), g, S.Said.ids(N.All.said(a)), cs, us, m, hd), lm, rt, parity(us, N.Prog.two(g), r, w, bk))

# All
# ---

def known(+two: Nat, +w: Nat, +bs: Mm.Buffers, +gv: Lg.Given(two, w, bs)) -> Gc.And(Lg.Known(two, bs, G.At.park()), Lg.Known(two, bs, G.At.ground())):
  (Lg.link(two, w, bs, 119n, G.At.park(), {==}, {==}, gv), Lg.link(two, w, bs, 124n, G.At.ground(), {==}, {==}, gv))

def nope(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +pk: U32, +sm: Sw.Small(two), +wr: Aw.Wrote(two, bs, us), +l: S.Link.is(bs, two, G.At.park(), pk), +n: {U32.is_ne(pk, 0) == True{} : Bool}) -> Ap.Place(us, two):
  h => K.ff(Empty, Equal.trans(Bool, False{}, U32.is_ne(pk, 0), True{}, (%Equal.sym(U32, pk, 0, K.some.inj(U32, pk, 0, Equal.trans(Maybe<&2, U32>, Some{pk}, S.Link(bs, two, G.At.park()), Some{0}, Equal.sym(Maybe<&2, U32>, S.Link(bs, two, G.At.park()), Some{pk}, l), Aw.link(two, bs, us, G.At.park(), 0, sm, {==}, wr, h)))) : {False{} == U32.is_ne(_, 0) : Bool}; {==}), n))

def mine(+two: Nat, +w: Nat, +r: U32, +tn: U32, +pk: U32, +gr: U32, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +rm: L.Room(vs), +gv: Lg.Given(two, w, bs), +sm: Sw.Small(two), +n: {U32.is_ne(pk, 0) == True{} : Bool}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +l1: S.Link.is(bs, two, G.At.park(), pk), +l2: S.Link.is(bs, two, G.At.ground(), gr), +wr: Aw.Wrote(two, bs, us),
    +fx: La.Holds(La.Fixed.code(), 0, Me.St{vs, bs}), +wo: La.Stays(La.Words.code(0n), 0, Me.St{vs, bs}), +ea: La.Stays(La.Fresh.code(), 0, Me.St{vs, bs}), +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +vw: Bt.Vars.has(vs, G.Vars(), Gr.U(w)), +z: La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], Me.St{vs, bs}), f: From(us, two, r)) ->
      Hp.Ex(U32, cl => Gc.And(Mine(two, w, tn, Reads(r), pk, cl, gr, vs, bs), {N.Other(r) == Me.Bit(Reads(r)) : U32})):
  match f:
    case (+r2, (+lm, (+lb, (+cl, (+lc, +ck))))):
      +eb = {bank(r, r2) : {N.Other(r) == Me.Bit(Reads(r)) : U32}}
      +ws = {((c4, c2), ((%eb : S.Link.is(bs, two, G.At.parity(), _); Aw.link(two, bs, us, G.At.parity(), N.Other(r), sm, {==}, wr, lb)), (Aw.link(two, bs, us, G.At.mode(), G.Mode.many(), sm, {==}, wr, lm), (l1, (Aw.link(two, bs, us, G.At.class(), cl, sm, {==}, wr, lc), (l2, ck)))))) : Ho.Words(bs, two, tn, Me.Bit(Reads(r)), G.Mode.many(), pk, cl, gr)}
      (cl, (((rm, (gv, n)), ((ws, Ho.all.of(two, tn, Me.Bit(Reads(r)), G.Mode.many(), pk, cl, gr, vs, bs, rm, fx, wo, ea, ws)), ((st, (ru, vw)), z))), eb))

# the lane 0 is there with its bundle
def At(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers) -> La.Here:
  La.Here{t, d, 0n, w0, most, a, j, b0}

def lane0(+two: Nat, +vs: Xs(), h: L.Has.all(Fv.Own(two), vs)) -> Gc.And(Bt.Vars.has(vs, G.Me(), 0), Gc.And(Bt.Vars.has(vs, G.Rel(), Lw.Rel(two)), Bt.Vars.has(vs, G.Base(), 0))):
  match h:
    case (a, (b, (_, (c, _)))):
      (a, (c, b))

def wrote(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +run: {La.Does(La.Kept.code(), 0, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, h: Gc.And(Bt.Vars.has(vs, G.Me(), 0), Gc.And(Bt.Vars.has(vs, G.Rel(), Lw.Rel(two)), Bt.Vars.has(vs, G.Base(), 0)))) -> Aw.Wrote(two, bs, N.Started(two, ds)):
  match h:
    case (a, (b, c)):
      Aw.wrote(two, vs, bs, ws, ds, a, b, c, run)

def aside(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +pk: U32, +r: L.Room(vs), +o: L.Has.all(Fv.Own(two), vs), +l: S.Link.is(bs, two, G.At.park(), pk), h: St.Says(G.Group.slice(La.Words.code(0n)), 0, vs, bs)) -> Bt.Vars.has(vs, G.Aside(), pk):
  match h:
    case (_, (_, (z, _))):
      Fv.linked(G.Aside(), G.At.park(), vs, bs, two, pk, r, o, l, z)

def closed(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +j: N.Far, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +gr: U32, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, us), h: Hp.Ex(U32, cl => Gc.And(Mine(N.Prog.two(g), w, tn, Reads(r), pk, cl, gr, vs, bs), {N.Other(r) == Me.Bit(Reads(r)) : U32}))) ->
    Hp.Ex(Mm.Buffers, vz => Opened(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, vs, bs, vz)):
  match h:
    case (+cl, (+mi, +eb)):
      (us, (tn, (pk, (cl, (gr, (mi, (eb, (wr, pa))))))))

def opened.on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +rm: L.Room(vs), +gv: Lg.Given(N.Prog.two(g), w, bs), +way: {La.Way.of(At(N.Turn{g, q, s, r, e, w}, d, w0, most, a, j, b0), Me.St{vs, bs}) == La.Way.away{} : La.Way},
    +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +ea: La.Stays(La.Fresh.code(), 0, Me.St{vs, bs}), +z: La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], Me.St{vs, bs}), +run: {La.Does(La.Kept.code(), 0, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>},
    +wi: N.Within.far(Some{j}, N.Turn{g, q, s, r, e, w}, 0n, w0, a, N.Started(N.Prog.two(g), ds)), g1: Lg.Given(N.Prog.two(g), w, bs), k: Gc.And(Lg.Known(N.Prog.two(g), bs, G.At.park()), Lg.Known(N.Prog.two(g), bs, G.At.ground())), kn: Ho.Knows(N.Turn{g, q, s, r, e, w}, d, w0, most, a, j, b0, vs, bs)) ->
      Hp.Ex(Mm.Buffers, us => Opened(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, vs, bs, us)):
  match g1 k kn:
    case Tuple{+sm, Tuple{_, Tuple{+c4, Tuple{Tuple{+tn, +c2}, _}}}} Tuple{Tuple{+pk, +l1}, Tuple{+gr, +l2}} Tuple{+fx, Tuple{+wo, Tuple{_, Tuple{+vw, _}}}}:
      +two = N.Prog.two(g)
      +us = {N.Started(two, ds) : Mm.Buffers}
      +own = {Fv.fixed(vs, bs, two, rm, c4, fx) : L.Has.all(Fv.Own(two), vs)}
      +wr = {wrote(two, vs, bs, ws, ds, run, lane0(two, vs, own)) : Aw.Wrote(two, bs, us)}
      +ap = {aside(two, vs, bs, pk, rm, own, l1, St.says(G.Group.slice(La.Words.code(0n)), 0, vs, bs, rm, {==}, wo)) : Bt.Vars.has(vs, G.Aside(), pk)}
      +n = {parks(vs, bs, pk, rm, ap, says(At(N.Turn{g, q, s, r, e, w}, d, w0, most, a, j, b0), Me.St{vs, bs}, way)) : {U32.is_ne(pk, 0) == True{} : Bool}}
      +pa = {Ap.parked(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, us, sm, nope(two, bs, us, pk, sm, wr, l1, n), wi) : Ap.Parked(Some{j}, N.Turn{g, q, s, r, e, w}, w0, a, us)}
      closed(g, q, s, r, e, w, w0, a, j, vs, bs, us, tn, pk, gr, wr, pa, mine(two, w, r, tn, pk, gr, vs, bs, us, rm, gv, sm, n, c4, c2, l1, l2, wr, fx, wo, ea, st, ru, vw, z, from(Some{j}, g, q, s, r, e, w, w0, a, us, pa)))

# LEMMA. us: after Kept.code
def opened(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +way: {La.Way.of(At(t, d, w0, most, a, j, b0), Me.St{vs, bs}) == La.Way.away{} : La.Way}, h: Ll.Seen(At(t, d, w0, most, a, j, b0), Me.St{vs, bs})) -> Hp.Ex(Mm.Buffers, us => Opened(Some{j}, t, w0, a, vs, bs, us)):
  match t way h:
    case N.Turn{+g, +q, +s, +r, +e, +w} +way Tuple{Tuple{Tuple{+st, Tuple{+ru, Tuple{_, Tuple{+ea, +z}}}}, Tuple{+kn, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ft, _}}}}}}}, Tuple{Me.St{+ws, +ds}, Tuple{+run, Tuple{+wi, _}}}}:
      +two = N.Prog.two(g)
      +rm = {Ho.room(N.Turn{g, q, s, r, e, w}, d, w0, most, a, j, b0, vs, bs, kn) : L.Room(vs)}
      +gv = {Lg.given(d, two, w, bs, ft) : Lg.Given(two, w, bs)}
      opened.on(g, q, s, r, e, w, d, w0, most, a, j, b0, vs, bs, ws, ds, rm, gv, way, st, ru, ea, z, run, wi, gv, known(two, w, bs, gv), kn)
