# The lane behind the operation, when its slice is as before
# ==========================================================
# A jump that writes nothing before the end of its turn: behind the operation only the variables js are other ones, and the buffers are the same. js has none of the words of the state (Clean). So LEMMA vars: what the lane knows still holds (Lane.vars and Busy of ./lanes_lane_call.bend), and LEMMA looks: the lane looked at its entries as many passes ago as the clause says.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stays.bend as Ls
import ./lanes_steps.bend as T

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Others() -> Vs():
  [G.Stage(), Ma.Run(), G.Fail(), G.Again(), G.Bank(), G.Vars()]

# the status, as the lane asks for it
def Word0() -> Sh.Exp:
  Ma.Lane.exp(~(b => i => G.Group.index(b, i)), Sh.Exp.at{0, G.K(0)})

def Clean(+js: Vs()) -> Data:
  Gc.And(Le.Yes(Ko.Free(Ko.Codes(), js)), Gc.And(Le.Yes(Ls.Clear(G.Group.slice(L.Phase.code()), js)), Gc.And(Kn.Nos(Kn.Wants.vars(), js), Gc.And(Kn.Nos(Kn.Watch.vars(), js), Gc.And(Kn.Nos(Others(), js), Le.Yes(Ls.Far(Word0(), js)))))))

# The same words
# --------------

def reads(e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Ls.Reads(e, n, vs, bs, bs):
  match e:
    case Sh.Exp.at{+b, +x}:
      (reads(x, n, vs, bs), {==})
    case Sh.Exp.op{_, x, y}:
      (reads(x, n, vs, bs), reads(y, n, vs, bs))
    case Sh.Exp.ones{x}:
      reads(x, n, vs, bs)
    case Sh.Exp.pick{t, x, y}:
      (reads(t, n, vs, bs), (reads(x, n, vs, bs), reads(y, n, vs, bs)))
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}

def all(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Ls.Reads.all(c, n, vs, bs, bs):
  match c:
    case Sh.Code.set{_, +e, d}:
      (reads(e, n, vs, bs), all(d, n, vs, bs))
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.put{_, _, _, _}:
      Unit{}
    case Sh.Code.if{_, _, _, _}:
      Unit{}
    case Sh.Code.switch{_, _, _}:
      Unit{}
    case Sh.Code.case{_, _}:
      Unit{}

def stays(+c: Sh.Code, +n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +ok: Le.Yes(Ls.Once(c)), +f: Le.Yes(Ls.Clear(c, js)), h: {Ls.Run(c, n, vs, bs) == Some{Me.St{vs, bs}} : Ls.Ends()}) -> {Ls.Run(c, n, ws, bs) == Some{Me.St{ws, bs}} : Ls.Ends()}:
  Ls.stays(c, n, vs, bs, ws, bs, js, r, r2, j, ok, f, all(c, n, vs, bs), h)

# What the lane knows
# -------------------

def words0(+js: Vs(), +f: Le.Yes(Ko.Free(Ko.Codes(), js))) -> Le.Yes(Ls.Clear(G.Group.slice(L.Words.code(0n)), js)):
  K.and.l(Ls.Clear(G.Group.slice(L.Words.code(0n)), js), Ko.Free([G.Group.slice(L.Words.code(1n)), G.Group.slice(L.Lo.code(1n))], js), Ko.codes.rest(js, f))

def words1(+js: Vs(), +f: Le.Yes(Ko.Free(Ko.Codes(), js))) -> Le.Yes(Ls.Clear(G.Group.slice(L.Words.code(1n)), js)):
  K.and.l(Ls.Clear(G.Group.slice(L.Words.code(1n)), js), Ko.Free([G.Group.slice(L.Lo.code(1n))], js), Ko.codes.last(js, f))

def words(l: Nat, +n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), h: L.Stays(L.Words.code(l), n, Me.St{vs, bs})) -> L.Stays(L.Words.code(l), n, Me.St{ws, bs}):
  match l h:
    case 0n h:
      stays(G.Group.slice(L.Words.code(0n)), n, vs, ws, bs, js, r, r2, j, {==}, words0(js, fr), h)
    case 1n+_ h:
      stays(G.Group.slice(L.Words.code(1n)), n, vs, ws, bs, js, r, r2, j, {==}, words1(js, fr), h)

def lo(l: Nat, +n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), h: L.Stays(L.Lo.code(l), n, Me.St{vs, bs})) -> L.Stays(L.Lo.code(l), n, Me.St{ws, bs}):
  match l h:
    case 0n _:
      {==}
    case 1n+_ h:
      stays(G.Group.slice(L.Lo.code(1n)), n, vs, ws, bs, js, r, r2, j, {==}, Ko.loose(1n, js, fr), h)

def known(+h: L.Here, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), +nb: {Bt.Numbers.has(js, G.Bank()) == False{} : Bool}, +nv: {Bt.Numbers.has(js, G.Vars()) == False{} : Bool}, k: L.Known(h, Me.St{vs, bs})) -> L.Known(h, Me.St{ws, bs}):
  match k:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}:
      (stays(L.Fixed.code(), L.Here.n(h), vs, ws, bs, js, r, r2, j, {==}, Ko.codes.fixed(js, fr), a), (words(L.Here.l(h), L.Here.n(h), vs, ws, bs, js, r, r2, j, fr, b),
        (T.sets.stay(vs, ws, js, G.Bank(), N.Other(L.Turn.r(L.Here.t(h))), r, nb, j, c), (T.sets.stay(vs, ws, js, G.Vars(), Gr.U(M.Turn.w(L.Here.t(h))), r, nv, j, d),
          Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(L.Here.d(h))), Ko.long(vs, ws, js, j), e)))))

def asks(l: Nat, +tw: Nat, +bs: Mm.Buffers) -> Kn.Asks(l, tw, bs, bs):
  match l:
    case 0n:
      ({==}, {==})
    case 1n+_:
      Unit{}

# the answer to a question about the buffers alone
def put.at(m: Mu(), +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws)) -> {L.Asked(Maybe.bind(&2, U32, Me.St, m, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), bs}})) == L.Asked(Maybe.bind(&2, U32, Me.St, m, z => Some{Me.St{Me.With(U32, vs, G.T(), 0, z), bs}})) : U32}:
  match m:
    case None{}:
      {==}
    case Some{+z}:
      Equal.cong(Mu(), U32, a => Maybe.default(&2, U32, a, 0), Me.At(U32, Me.With(U32, ws, G.T(), 0, z), G.T(), 0), Me.At(U32, Me.With(U32, vs, G.T(), 0, z), G.T(), 0),
        Equal.trans(Mu(), Me.At(U32, Me.With(U32, ws, G.T(), 0, z), G.T(), 0), Some{z}, Me.At(U32, Me.With(U32, vs, G.T(), 0, z), G.T(), 0), Le.with.same(ws, G.T(), 0, z, Le.there(ws, G.T(), r2, {==})), Equal.sym(Mu(), Me.At(U32, Me.With(U32, vs, G.T(), 0, z), G.T(), 0), Some{z}, Le.with.same(vs, G.T(), 0, z, Le.there(vs, G.T(), r, {==})))))

def sound(+n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +f: Le.Yes(Ls.Far(Word0(), js)), h: L.Sound(n, Me.St{vs, bs})) -> L.Sound(n, Me.St{ws, bs}):
  +a = Me.Exp.eval(Word0(), n, vs, bs)
  +b = Me.Exp.eval(Word0(), n, ws, bs)
  Equal.trans(Bool, L.Is(Sh.Exp.at{0, G.K(0)}, n, Me.St{ws, bs}), U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, a, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), bs}})), 0), False{},
    Equal.cong(Mu(), Bool, m => U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, m, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), bs}})), 0), b, a, Ls.same(Word0(), n, vs, bs, ws, bs, js, r, j, f, {==}, reads(Word0(), n, vs, bs))),
    Equal.trans(Bool, U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, a, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), bs}})), 0), L.Is(Sh.Exp.at{0, G.K(0)}, n, Me.St{vs, bs}), False{},
      Equal.cong(U32, Bool, a => U32.is_ne(a, 0), L.Asked(Maybe.bind(&2, U32, Me.St, a, z => Some{Me.St{Me.With(U32, ws, G.T(), 0, z), bs}})), L.Ask(Sh.Exp.at{0, G.K(0)}, n, Me.St{vs, bs}), put.at(a, vs, ws, bs, r, r2)), h))

# LEMMA. vs: before the pass; ws: behind the operation
def vars(+h: L.Here, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), cl: Clean(js), k: L.Knows(h, Me.St{vs, bs}), +st: S.Vars.has(vs, G.Stage(), 0), +rn: S.Vars.has(vs, Ma.Run(), 1), +ta: S.Vars.has(ws, G.Taken(), 0), +le: L.Learns(Me.St{ws, bs})) -> Lc.Lane.vars(h, Me.St{ws, bs}):
  match cl k:
    case Tuple{+fr, Tuple{_, Tuple{+nw, Tuple{_, Tuple{Tuple{+n1, Tuple{+n2, Tuple{+n3, Tuple{_, Tuple{+nb, Tuple{+nv, _}}}}}}, +f0}}}}} Tuple{a, Tuple{b, Tuple{c, Tuple{+fl, Tuple{_, Tuple{_, Tuple{_, Tuple{ep, Tuple{_, Tuple{so, Tuple{sd, al}}}}}}}}}}}:
      ((known(h, vs, ws, bs, js, r, r2, j, fr, nb, nv, a), lo(L.Here.l(h), L.Here.n(h), vs, ws, bs, js, r, r2, j, fr, b)), (Kn.wants(L.Here.l(h), L.Here.two(h), Me.St{vs, bs}, Me.St{ws, bs}, js, r, j, nw, asks(L.Here.l(h), L.Here.two(h), bs), c),
        (T.sets.stay(vs, ws, js, G.Stage(), 0, r, n1, j, st), (T.sets.stay(vs, ws, js, Ma.Run(), 1, r, n2, j, rn), (T.sets.stay(vs, ws, js, G.Fail(), 0, r, n3, j, fl), (ta, (le, (ep, (so, (sound(L.Here.n(h), vs, ws, bs, js, r, r2, j, f0, sd), al))))))))))

def phase(+n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +f: Le.Yes(Ls.Clear(G.Group.slice(L.Phase.code()), js)), h: L.Stays(L.Phase.code(), n, Me.St{vs, bs})) -> L.Stays(L.Phase.code(), n, Me.St{ws, bs}):
  stays(G.Group.slice(L.Phase.code()), n, vs, ws, bs, js, r, r2, j, {==}, f, h)

# LEMMA. rn: the rest c of the pass from the operation is the whole pass
def looks(+c: Sh.Code, +n: U32, +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), cl: Clean(js), ps: L.Stays(L.Phase.code(), n, Me.St{vs, bs}), +ag: S.Vars.has(vs, G.Again(), 0), +rn: S.Vars.has(vs, Ma.Run(), 1), +go: {L.Run(Pa.Pass(), n, Me.St{vs, bs}) == L.Does(c, n, Me.St{ws, bs}) : Maybe<&2, Me.St>}, wa: L.Watches(n, Me.St{vs, bs})) -> Lc.Looks.by(c, n, Me.St{ws, bs}):
  match cl wa:
    case Tuple{_, Tuple{+f, Tuple{_, Tuple{Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+e4, _}}}}, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+n4, _}}}}, _}}}}} Tuple{+i, Tuple{+y, Tuple{pa, Tuple{to, Tuple{a, Tuple{b, Tuple{c1, d}}}}}}}:
      Inr{(T.sets.stay(vs, ws, js, G.Again(), 0, r, n4, j, ag), Inr{((i, (y, (Me.St{vs, bs}, (pa, ((1, (rn, {==})), (go, (to, (Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, bs}, js, G.Ent(), r, j, e1, a), (Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, bs}, js, G.Fc(), r, j, e2, b), (Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, bs}, js, G.Watch(), r, j, e3, c1), Kn.same.var(y, Me.St{vs, bs}, Me.St{ws, bs}, js, G.Phase(), r, j, e4, d))))))))))), phase(n, vs, ws, bs, js, r, r2, j, f, ps))})}
