# The turn in which the first lane begins to look which forks are there
# =====================================================================
#
# From the operation of a jump on, Goes is not 0, and Jumps of ../../Machine/group.bend finds that Learn is to begin (Before.learns.law of ./lanes_jumps.bend). LEMMA begins: then the turn writes no memory, the operation does not
# run, and the jump is the next instruction again, with one turn less.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/group_quits.bend as Qu
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_last_jump.bend as Lj
import ./lanes_before.bend as Be
import ./lanes_joins.bend as Jo

def Vals() -> Data:
  List<&2, U32>

# The end of the turn
# -------------------

# after an operation that is no test and gives no float: its number is a
def tested(+us: Vals(), +v: Mm.Buffers, +nx: U32, +l: U32, +a: U32, +ha: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), us, v, a), +h6: {U32.is_lt(a, 6) == False{} : Bool}, +h71: {U32.is_lt(a, 71) == True{} : Bool}, +hn: R.Is(Ma.V(Ma.Next()), us, v, nx), +hl: R.Is(Ma.V(Ma.Left()), us, v, l), hm: R.Is(Ma.V(Ma.Many.var()), us, v, 0)) ->
  J.Runs(Ma.Tested(Ks.Turn.tail()), us, v, Qu.Tail.vars(us, nx, l), v):
  +ws = Qu.Tail.vars(us, nx, l)
  +more = {Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  Equal.trans(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, us, v), R.Run(Ts.No(), 0, 0, us, v), Some{Me.St{ws, v}}, Ts.tested.no(us, v, a, ha, h6),
    R.if.no(q => {q == Some{Me.St{ws, v}} : R.End()}, Ma.K(0), Ma.End(), more, Ks.Turn.tail(), 0, 0, us, v, 0, {==}, {==},
      R.if.yes(q => {R.Then(q, Ks.Turn.tail(), 0, 0) == Some{Me.St{ws, v}} : R.End()}, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, us, v, Me.Bit(U32.is_lt(a, 71)),
        R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71), us, v, a, 71, Me.Bit(U32.is_lt(a, 71)), ha, {==}, {==}), (%Equal.sym(Bool, U32.is_lt(a, 71), True{}, h71) : {U32.is_ne(Me.Bit(_), 0) == True{} : Bool}; {==}),
          R.then(q => {R.Then(q, Ks.Turn.tail(), 0, 0) == Some{Me.St{ws, v}} : R.End()}, Some{Me.St{us, v}}, Ma.Given(), 0, 0, us, v, {==},
            R.then(q => {q == Some{Me.St{ws, v}} : R.End()}, R.Run(Ma.Given(), 0, 0, us, v), Ks.Turn.tail(), 0, 0, us, v, Qu.given.none(us, v, hm), Qu.tail(us, v, nx, l, hn, hl))))))

# Jumps
# -----

def or.none(g: U32) -> {U32.or(g, 0) == g : U32}:
  match g:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, z => U32{z}, Word.or(Nu.n32(), w, Word.zero(Nu.n32())), w, Wd.or.zero(Nu.n32(), w))

def Quiet(+vs: Vals()) -> Vals():
  Me.With(U32, vs, G.Goes(), 0, 0)

# something was done in place of the operation
def taken(+ws: Vals(), +u: Mm.Buffers, +ht: S.Vars.has(ws, G.Taken(), 1), +hf: S.Vars.has(ws, G.Fail(), 0)) -> J.Runs(Lj.Tail(), ws, u, Quiet(ws), u):
  Lj.pair(G.When(Ma.Eq(G.Changed(), G.K(0)), G.Seq(Lj.Works(), Lj.Stops())), Ma.Let(G.Goes(), G.K(0), Ma.End()), ws, u, ws, u, Quiet(ws), u,
    Lj.when.no(Ma.Eq(G.Changed(), G.K(0)), G.Seq(Lj.Works(), Lj.Stops()), Ma.End(), ws, u, 0, ws, u,
      R.bin(Sh.Bin.eq{}, G.Changed(), G.K(0), ws, u, 1, 0, 0, R.bin(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), ws, u, 1, 0, 1, ht, hf, {==}), {==}, {==}), {==}, {==}), {==})

def jumps(+ys: Vals(), +v: Mm.Buffers, +ws: Vals(), +sp: S.Vars.has(Lj.Start(ys), Ma.Sp(), 1), +bef: J.Runs(G.Before(), Lj.Start(ys), v, ws, v), +ht: S.Vars.has(ws, G.Taken(), 1), +hf: S.Vars.has(ws, G.Fail(), 0)) -> J.Runs(G.Jumps(), ys, v, Quiet(ws), v):
  Lj.pair(G.When(G.Safe(), G.Before()), Lj.Tail(), Lj.Start(ys), v, ws, v, Quiet(ws), v,
    Lj.when.yes(G.Safe(), G.Before(), Ma.End(), Lj.Start(ys), v, 1, ws, v, R.bin(Sh.Bin.eq{}, G.V(Ma.Sp()), G.K(1), Lj.Start(ys), v, 1, 1, 1, sp, {==}, {==}), {==}, bef), taken(ws, v, ht, hf))

def Asks() -> Sh.Code:
  G.When(Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())), G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late()))

def asks(+ys: Vals(), +v: Mm.Buffers, +g: U32, +qs: Vals(), +hg: S.Vars.has(ys, G.Goes(), g), +nz: {U32.is_ne(g, 0) == True{} : Bool}, +ha: S.Vars.has(ys, G.Again(), 0), +hq: S.Vars.has(qs, G.Again(), 0), +run: J.Runs(G.Jumps(), ys, v, qs, v)) -> J.Runs(Asks(), ys, v, qs, v):
  Lj.when.yes(Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())), G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late()), Ma.End(), ys, v, U32.or(g, 0), qs, v, R.bin(Sh.Bin.or{}, Ma.V(G.Goes()), Ma.V(G.Again()), ys, v, g, 0, U32.or(g, 0), hg, ha, {==}), (%Equal.sym(U32, U32.or(g, 0), g, or.none(g)) : {U32.is_ne(_, 0) == True{} : Bool}; nz),
    Lj.pair(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late(), ys, v, qs, v, qs, v, Lj.when.yes(Ma.V(G.Goes()), G.Jumps(), Ma.End(), ys, v, g, qs, v, hg, nz, run),
      Lj.when.no(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Ma.End(), qs, v, 0, qs, v, hq, {==}, {==})))

# The whole
# ---------

# the variables that are set from the operation on
def Begun.vars() -> Vals():
  List.append(&2, U32, List.append(&2, U32, [G.Taken(), G.Goes()], J.Learn.vars()), List.append(&2, U32, [G.Goes()], [Ma.Pc(), Ma.Left()]))

# at the start of the walk with the frame l, h: as J.Learn.begins, and the end of the turn. p: the place of the jump, k: how many turns are left
def Walks(+zs: Vals(), +l: U32, +h: U32, +p: U32, +k: U32) -> Data:
  K.P2(J.Learn.begins(zs, l, h, p), K.P2(S.Vars.has(zs, G.Goes(), 0), K.P2(S.Vars.has(zs, Ma.Pc(), p), S.Vars.has(zs, Ma.Left(), k))))

# what the variables have after the operation. c: the instruction, a: its number, g: Goes
def Jumping(+ys: Vals(), +c: U32, +a: U32, +g: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +k: U32, +p: U32) -> Data:
  K.P2(K.P2(K.P2(S.Vars.has(ys, Ma.Code(), c), {U32.and(c, 127) == a : U32}), K.P2(S.Vars.has(ys, Ma.XL(), xl), K.P2(S.Vars.has(ys, Ma.XHi(), xh), K.P2(S.Vars.has(ys, Ma.YL(), yl), S.Vars.has(ys, Ma.YHi(), yh))))),
    K.P2(K.P2(S.Vars.has(ys, Ma.PD(), d), K.P2(S.Vars.has(ys, G.Late.var(), 2), K.P2(S.Vars.has(ys, Ma.Left(), k), S.Vars.has(ys, Ma.Pc(), p)))), K.P2(K.P2(S.Vars.has(ys, G.Goes(), g), {U32.is_ne(g, 0) == True{} : Bool}), K.P2(S.Vars.has(ys, G.Again(), 0), K.P2(S.Vars.has(ys, Ma.Sp(), 1), S.Vars.has(ys, G.Fail(), 0))))))

# neither the first jump of a collection nor the end of the turn, but one with a frame, and a turn is left
def Learns(+c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +k: U32) -> Data:
  K.P2(K.P2({Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool}, {Bool.and(J.Jump.is_goto(c), U32.is_eq(J.Jump.word(c, xl, yl), G.Bottom.bytes())) == False{} : Bool}),
    K.P2({J.Jump.is_frame(J.Jump.word(c, xh, yh)) == True{} : Bool}, {U32.is_ne(k, 0) == True{} : Bool}))

def start(+ys: Vals()) -> J.Sets(ys, Lj.Start(ys), [G.Taken(), G.Goes()]):
  ([Le.Known{G.Goes(), 0}, Le.Known{G.Taken(), 0}], ({==}, ({==}, {==})))

def quiet(+ws: Vals()) -> J.Sets(ws, Quiet(ws), [G.Goes()]):
  ([Le.Known{G.Goes(), 0}], ({==}, ({==}, {==})))

# the end of the turn, when some are left
def Ended(+qs: Vals(), +p: U32, +k: U32) -> Vals():
  Le.Puts([Le.Known{Ma.Left(), U32.sub(k, 1)}, Le.Known{Ma.Pc(), p}], qs)

def ended(+qs: Vals(), +p: U32, +k: U32, +e: {U32.is_ne(k, 0) == True{} : Bool}) -> {Qu.Tail.vars(qs, p, k) == Ended(qs, p, k) : Vals()}:
  +zs = Me.With(U32, qs, Ma.Pc(), 0, p)
  %Equal.sym(Bool, U32.is_ne(k, 0), True{}, e) : {Bool.pick(Vals(), _, Me.With(U32, zs, Ma.Left(), 0, U32.sub(k, 1)), Me.With(U32, zs, Ma.Run(), 0, 0)) == Ended(qs, p, k) : Vals()}
  {==}

def Begins(+ys: Vals(), +v: Mm.Buffers, +l: U32, +h: U32, +p: U32, +k: U32) -> Data:
  Hp.Ex(Vals(), zs => Gc.And(J.Runs(Gt.Group.tail(), ys, v, zs, v), Gc.And(J.Sets(ys, zs, Begun.vars()), Walks(zs, l, h, p, U32.sub(k, 1)))))

# none of the words that Learn.begins speaks of is one of js
def Free(+js: Vals()) -> Data:
  K.P2({Bt.Numbers.has(js, G.KL()) == False{} : Bool}, K.P2({Bt.Numbers.has(js, G.KH()) == False{} : Bool}, K.P2({Bt.Numbers.has(js, G.CL()) == False{} : Bool}, K.P2({Bt.Numbers.has(js, G.CH()) == False{} : Bool}, K.P2({Bt.Numbers.has(js, G.KF()) == False{} : Bool}, K.P2({Bt.Numbers.has(js, G.J()) == False{} : Bool},
    K.P2({Bt.Numbers.has(js, G.Ent()) == False{} : Bool}, K.P2({Bt.Numbers.has(js, G.Late.var()) == False{} : Bool}, K.P2({Bt.Numbers.has(js, G.Stage()) == False{} : Bool}, K.P2({Bt.Numbers.has(js, Ma.Next()) == False{} : Bool}, K.P2({Bt.Numbers.has(js, Ma.Many.var()) == False{} : Bool}, {Bt.Numbers.has(js, G.Taken()) == False{} : Bool})))))))))))

def free.one() -> Free([G.Goes()]):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))))

def free.two() -> Free(List.append(&2, U32, [G.Goes()], [Ma.Pc(), Ma.Left()])):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))))

def keep.all(+ws: Vals(), +qs: Vals(), +js: Vals(), +l: U32, +h: U32, +p: U32, +r: Le.Room(ws), +s: J.Sets(ws, qs, js), +o: Free(js), b: J.Learn.begins(ws, l, h, p)) -> J.Learn.begins(qs, l, h, p):
  (o1, (o2, (o3, (o4, (o5, (o6, (o7, (o8, (o9, (o10, (o11, o12))))))))))) = o
  (b1, (b2, (b3, (b4, (b5, (b6, (b7, (b8, (b9, (b10, (b11, b12))))))))))) = b
  (T.sets.stay(ws, qs, js, G.KL(), l, r, o1, s, b1), (T.sets.stay(ws, qs, js, G.KH(), h, r, o2, s, b2), (T.sets.stay(ws, qs, js, G.CL(), l, r, o3, s, b3), (T.sets.stay(ws, qs, js, G.CH(), h, r, o4, s, b4), (T.sets.stay(ws, qs, js, G.KF(), 0, r, o5, s, b5), (T.sets.stay(ws, qs, js, G.J(), 0, r, o6, s, b6),
    (T.sets.stay(ws, qs, js, G.Ent(), 0, r, o7, s, b7), (T.sets.stay(ws, qs, js, G.Late.var(), 0, r, o8, s, b8), (T.sets.stay(ws, qs, js, G.Stage(), 12, r, o9, s, b9), (T.sets.stay(ws, qs, js, Ma.Next(), p, r, o10, s, b10), (T.sets.stay(ws, qs, js, Ma.Many.var(), 0, r, o11, s, b11), T.sets.stay(ws, qs, js, G.Taken(), 1, r, o12, s, b12))))))))))))

def nexts(+ws: Vals(), +l: U32, +h: U32, +p: U32, b: J.Learn.begins(ws, l, h, p)) -> S.Vars.has(ws, Ma.Next(), p):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (x, _)))))))))) = b
  x

def manys(+ws: Vals(), +l: U32, +h: U32, +p: U32, b: J.Learn.begins(ws, l, h, p)) -> S.Vars.has(ws, Ma.Many.var(), 0):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (x, _))))))))))) = b
  x

def takens(+ws: Vals(), +l: U32, +h: U32, +p: U32, b: J.Learn.begins(ws, l, h, p)) -> S.Vars.has(ws, G.Taken(), 1):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, x))))))))))) = b
  x

def begins.of(+ys: Vals(), +v: Mm.Buffers, +ws: Vals(), +c: U32, +a: U32, +g: U32, +k: U32, +p: U32, +l: U32, +h: U32, +long: {List.length(&2, U32, ys) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +h6: {U32.is_lt(a, 6) == False{} : Bool}, +h71: {U32.is_lt(a, 71) == True{} : Bool}, +hc: S.Vars.has(ys, Ma.Code(), c), +ea: {U32.and(c, 127) == a : U32}, +hk: S.Vars.has(ys, Ma.Left(), k), +hg: S.Vars.has(ys, G.Goes(), g), +nz: {U32.is_ne(g, 0) == True{} : Bool}, +ha: S.Vars.has(ys, G.Again(), 0), +hs: S.Vars.has(ys, Ma.Sp(), 1), +hf: S.Vars.has(ys, G.Fail(), 0), +ek: {U32.is_ne(k, 0) == True{} : Bool},
  +bef: J.Runs(G.Before(), Lj.Start(ys), v, ws, v), +st: J.Sets(Lj.Start(ys), ws, J.Learn.vars()), +b: J.Learn.begins(ws, l, h, p)) -> Begins(ys, v, l, h, p, k):
  +r = {T.room(ys, long) : Le.Room(ys)}
  +js1 = {[G.Taken(), G.Goes()] : Vals()}
  +js = {List.append(&2, U32, js1, J.Learn.vars()) : Vals()}
  +sw = {T.sets.then(ys, Lj.Start(ys), ws, js1, J.Learn.vars(), start(ys), st) : J.Sets(ys, ws, js)}
  +rw = {Jo.long.sets(ys, ws, js, long, sw) : {List.length(&2, U32, ws) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
  +rm = {T.room(ws, rw) : Le.Room(ws)}
  +qs = {Quiet(ws) : Vals()}
  +rq = {T.room(qs, Jo.long.sets(ws, qs, [G.Goes()], rw, quiet(ws))) : Le.Room(qs)}
  +zs = {Ended(qs, p, k) : Vals()}
  +se = {([Le.Known{Ma.Left(), U32.sub(k, 1)}, Le.Known{Ma.Pc(), p}], ({==}, ({==}, {==}))) : J.Sets(qs, zs, [Ma.Pc(), Ma.Left()])}
  +sz = {T.sets.then(ws, qs, zs, [G.Goes()], [Ma.Pc(), Ma.Left()], quiet(ws), se) : J.Sets(ws, zs, List.append(&2, U32, [G.Goes()], [Ma.Pc(), Ma.Left()]))}
  +bq = {keep.all(ws, qs, [G.Goes()], l, h, p, rm, quiet(ws), free.one(), b) : J.Learn.begins(qs, l, h, p)}
  +run = {jumps(ys, v, ws, T.sets.stay(ys, Lj.Start(ys), js1, Ma.Sp(), 1, r, {==}, start(ys), hs), bef, takens(ws, l, h, p, b), T.sets.stay(ys, ws, js, G.Fail(), 0, r, {==}, sw, hf)) : J.Runs(G.Jumps(), ys, v, qs, v)}
  +jq = List.append(&2, U32, js, [G.Goes()])
  +sq = {T.sets.then(ys, ws, qs, js, [G.Goes()], sw, quiet(ws)) : J.Sets(ys, qs, jq)}
  +hcq = {T.sets.stay(ys, qs, jq, Ma.Code(), c, r, {==}, sq, hc) : S.Vars.has(qs, Ma.Code(), c)}
  +tail = {Lj.pair(Asks(), Ma.Tested(Ks.Turn.tail()), ys, v, qs, v, Qu.Tail.vars(qs, p, k), v, asks(ys, v, g, qs, hg, nz, ha, T.sets.stay(ys, qs, jq, G.Again(), 0, r, {==}, sq, ha), run),
    tested(qs, v, p, k, a, R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), qs, v, c, 127, a, hcq, {==}, (%ea : {Some{U32.and(c, 127)} == Some{_} : Maybe<&2, U32>}; {==})), h6, h71, nexts(qs, l, h, p, bq), T.sets.stay(ys, qs, jq, Ma.Left(), k, r, {==}, sq, hk), manys(qs, l, h, p, bq))) : J.Runs(Gt.Group.tail(), ys, v, Qu.Tail.vars(qs, p, k), v)}
  +ks = {[Le.Known{Ma.Left(), U32.sub(k, 1)}, Le.Known{Ma.Pc(), p}] : Le.Sets()}
  (zs, ((%ended(qs, p, k, ek) : J.Runs(Gt.Group.tail(), ys, v, _, v); tail), (T.sets.then(ys, ws, zs, js, List.append(&2, U32, [G.Goes()], [Ma.Pc(), Ma.Left()]), sw, sz), (keep.all(ws, zs, List.append(&2, U32, [G.Goes()], [Ma.Pc(), Ma.Left()]), l, h, p, rm, sz, free.two(), b),
    (T.sets.stay(qs, zs, [Ma.Pc(), Ma.Left()], G.Goes(), 0, rq, {==}, se, Le.knows([Le.Known{G.Goes(), 0}], ws, G.Goes(), 0, rm, {==}, {==})), (Le.knows(ks, qs, Ma.Pc(), p, rq, {==}, {==}), Le.knows(ks, qs, Ma.Left(), U32.sub(k, 1), rq, {==}, {==})))))))

def begins.in(+ys: Vals(), +v: Mm.Buffers, +c: U32, +a: U32, +g: U32, +k: U32, +p: U32, +l: U32, +h0: U32, +long: {List.length(&2, U32, ys) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +h6: {U32.is_lt(a, 6) == False{} : Bool}, +h71: {U32.is_lt(a, 71) == True{} : Bool}, +hc: S.Vars.has(ys, Ma.Code(), c), +ea: {U32.and(c, 127) == a : U32}, +hk: S.Vars.has(ys, Ma.Left(), k), +hg: S.Vars.has(ys, G.Goes(), g), +nz: {U32.is_ne(g, 0) == True{} : Bool}, +ha: S.Vars.has(ys, G.Again(), 0), +hs: S.Vars.has(ys, Ma.Sp(), 1), +hf: S.Vars.has(ys, G.Fail(), 0), +ek: {U32.is_ne(k, 0) == True{} : Bool},
  h: Sigma<Vals(), ws => J.Runs(G.Before(), Lj.Start(ys), v, ws, v) & J.Sets(Lj.Start(ys), ws, J.Learn.vars()) & J.Learn.begins(ws, l, h0, p)>) -> Begins(ys, v, l, h0, p, k):
  (+ws, (+bef, (+st, +b))) = h
  begins.of(ys, v, ws, c, a, g, k, p, l, h0, long, h6, h71, hc, ea, hk, hg, nz, ha, hs, hf, ek, bef, st, b)

# LEMMA
def begins(+ys: Vals(), +v: Mm.Buffers, +c: U32, +a: U32, +g: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +k: U32, +p: U32, +long: {List.length(&2, U32, ys) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +h6: {U32.is_lt(a, 6) == False{} : Bool}, +h71: {U32.is_lt(a, 71) == True{} : Bool}, j: Jumping(ys, c, a, g, xl, xh, yl, yh, d, k, p), l: Learns(c, xl, xh, yl, yh, k)) ->
  Begins(ys, v, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), p, k):
  (((+hc, +ea), (+h1, (+h2, (+h3, +h4)))), ((+h5, (+hq, (+hk, +hp))), ((+hg, +nz), (+ha, (+hs, +hf))))) = j
  ((+e1, +e2), (+ef, +ek)) = l
  +r = {T.room(ys, long) : Le.Room(ys)}
  +s = {Lj.Start(ys) : Vals()}
  +js = {[G.Taken(), G.Goes()] : Vals()}
  +t = {start(ys) : J.Sets(ys, s, js)}
  begins.in(ys, v, c, a, g, k, p, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), long, h6, h71, hc, ea, hk, hg, nz, ha, hs, hf, ek,
    Be.before.learns.law()(s)(v)(c)(xl)(xh)(yl)(yh)(d)(k)(p)(Jo.long.sets(ys, s, js, long, t))(T.sets.stay(ys, s, js, Ma.Code(), c, r, {==}, t, hc))(T.sets.stay(ys, s, js, Ma.XL(), xl, r, {==}, t, h1))(T.sets.stay(ys, s, js, Ma.XHi(), xh, r, {==}, t, h2))(T.sets.stay(ys, s, js, Ma.YL(), yl, r, {==}, t, h3))(T.sets.stay(ys, s, js, Ma.YHi(), yh, r, {==}, t, h4))(T.sets.stay(ys, s, js, Ma.PD(), d, r, {==}, t, h5))(T.sets.stay(ys, s, js, G.Late.var(), 2, r, {==}, t, hq))(T.sets.stay(ys, s, js, Ma.Left(), k, r, {==}, t, hk))(e1)(e2)(T.sets.stay(ys, s, js, Ma.Pc(), p, r, {==}, t, hp))(ef)(ek))
