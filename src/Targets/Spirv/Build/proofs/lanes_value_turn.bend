# The turn of the kinds pops and joins, from the kind
# ===================================================
#
# x: the lane before its turn, with the variables vs and the buffers bs; v: what it sees of them. LEMMA read: what the kind and the turn of the plain machine say of the instruction, with xs: the variables after the head of the turn.
# LEMMA pops, LEMMA joins: so the whole turn is as ./lanes_pops_turn.bend and ./lanes_joins_turn.bend say it, from what the lane has of its task (J.Tracks) and of its place.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../../shared/word.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_last_jump.bend as Lj
import ./lanes_turn_marked.bend as Tm
import ./lanes_control.bend as Co
import ./lanes_joins.bend as Jo
import ./lanes_pops.bend as Po
import ./lanes_return_run.bend as Rr
import ./lanes_turn_end.bend as Te
import ./lanes_pops_given.bend as Gi
import ./lanes_beside.bend as Bs
import ./lanes_note_run.bend as Nr
import ./lanes_pops_turn.bend as Pt
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/board_text.bend as Bt
import ../../../../Shared/proofs/double.bend as D
import ../../Link/proofs/frames.bend as Fm
import ./lanes_watch.bend as Wa
import ./lanes_popped.bend as P
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/word.bend as Wd
import ./lanes_joins_turn.bend as Jt
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V
import ./lanes_value_deed.bend as Vd
import ./lanes_value_met.bend as Vm
import ./lanes_pops_quiet.bend as Qu
import ./lanes_plain_goto.bend as Pg

# What is given
# -------------

# the lane between two turns. No late value is there. ws0, u0: where the plain machine is after this turn, and it did not stop
def Lane(+vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +ws0: List<&2, U32>, +u0: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Pt.Long(vs), V.Sees(vs, v, bs, start, size)), Gc.And(Gc.And(S.Vars.has(vs, G.Vars(), w), Gc.And(S.Vars.has(vs, G.Fail(), 0), Gc.And(S.Vars.has(vs, G.Late.var(), 0), S.Vars.has(vs, G.Again(), 0)))), Gc.And(J.Runs(Ma.Turn(), vs, v, ws0, u0), S.Control.is(u0, 0, 0))))

def Read(+kd: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), J.Sets(vs, xs, Pt.Head.vars())), Gc.And(Vm.Met(kd, n, vs, v, xs, bs), Pg.Sure(v, T.D(xs, Ma.XL()), T.D(xs, Ma.PD()))))

def met.goto(+kd: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, h: Vm.Met(kd, n, vs, v, xs, bs)) -> S.Vars.has(xs, Ma.Code(), J.Goto()):
  match h:
    case Tuple{Tuple{Tuple{Tuple{a, _}, _}, _}, _}:
      a

def read.of(+kd: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +ws0: List<&2, U32>, +u0: Mm.Buffers, +l: Pt.Long(vs), +hd: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +hm: S.Vars.has(xs, Ma.Many.var(), 0), +sw: J.Runs(Ks.Turn.sw(), xs, v, ws0, u0), +c: S.Control.is(u0, 0, 0), +m: Vm.Met(kd, n, vs, v, xs, bs)) ->
  Hp.Ex(List<&2, U32>, ys => Read(kd, n, vs, v, ys, bs)):
  +r = {T.room(xs, Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx)) : Le.Room(xs)}
  (xs, ((hd, jx), (m, Pg.arity(xs, v, ws0, u0, T.D(xs, Ma.XL()), T.D(xs, Ma.PD()), r, met.goto(kd, n, vs, v, xs, bs, m), T.held(xs, Ma.XL(), r, {==}), T.held(xs, Ma.PD(), r, {==}), hm, sw, c))))

def read.head(+kd: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +ws0: List<&2, U32>, +u0: Mm.Buffers, la: Lane(vs, v, bs, start, size, w, ws0, u0), +dd: Vd.Deeds(kd, n, Me.St{vs, bs}), h: Pg.Headed(vs, v, ws0, u0)) -> Hp.Ex(List<&2, U32>, ys => Read(kd, n, vs, v, ys, bs)):
  match la h:
    case Tuple{Tuple{+l, +s}, Tuple{Tuple{+hw, Tuple{+fl, Tuple{+lt, _}}}, Tuple{_, +c}}} Tuple{+xs, Tuple{Tuple{+hd, +jx}, Tuple{+hm, +sw}}}:
      read.of(kd, n, vs, v, xs, bs, ws0, u0, l, hd, jx, hm, sw, c, Vm.met(kd, n, vs, v, xs, bs, start, size, w, l, hw, fl, lt, s, hd, jx, dd))

def long.of(+vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +ws0: List<&2, U32>, +u0: Mm.Buffers, la: Lane(vs, v, bs, start, size, w, ws0, u0)) -> Pt.Long(vs):
  ((l, _), _) = la
  l

def plain.of(+vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +ws0: List<&2, U32>, +u0: Mm.Buffers, la: Lane(vs, v, bs, start, size, w, ws0, u0)) -> J.Runs(Ma.Turn(), vs, v, ws0, u0):
  (_, (_, (p, _))) = la
  p

# LEMMA
def read(+kd: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +ws0: List<&2, U32>, +u0: Mm.Buffers, +la: Lane(vs, v, bs, start, size, w, ws0, u0), +dd: Vd.Deeds(kd, n, Me.St{vs, bs})) -> Hp.Ex(List<&2, U32>, ys => Read(kd, n, vs, v, ys, bs)):
  read.head(kd, n, vs, v, bs, start, size, w, ws0, u0, la, dd, Pg.head(vs, v, ws0, u0, long.of(vs, v, bs, start, size, w, ws0, u0, la), plain.of(vs, v, bs, start, size, w, ws0, u0, la)))

# The turns
# ---------

# a variable that the head does not set
def kept(+vs: List<&2, U32>, +xs: List<&2, U32>, +i: U32, +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +o: Le.Yes(Le.Ok(i)), +no: {Bt.Numbers.has(Pt.Head.vars(), i) == False{} : Bool}) -> S.Vars.has(vs, i, T.D(xs, i)):
  +r = {T.room(vs, l) : Le.Room(vs)}
  +h = {T.sets.stay(vs, xs, Pt.Head.vars(), i, T.D(vs, i), r, no, jx, T.held(vs, i, r, o)) : S.Vars.has(xs, i, T.D(vs, i))}
  +e = {Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Me.At(U32, xs, i, 0), Some{T.D(vs, i)}, h) : {T.D(xs, i) == T.D(vs, i) : U32}}
  %Equal.sym(U32, T.D(xs, i), T.D(vs, i), e) : S.Vars.has(vs, i, _)
  T.held(vs, i, r, o)

# where the lane is: its slot for the value, in the frame that goes on, is in the slice
def Slot(+v: Mm.Buffers, +two: Nat, +xs: List<&2, U32>) -> Data:
  Pt.Slot(v, two, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()))

def reads(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +g: U32, +r: Le.Room(xs), +hd: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +hm: R.Is(Pt.Mark(), xs, v, g), +gn: {U32.is_eq(g, 0) == False{} : Bool}, +su: Pg.Sure(v, T.D(xs, Ma.XL()), T.D(xs, Ma.PD()))) ->
  Pt.Reads(vs, v, xs, T.D(xs, Ma.XL()), T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), g):
  ((hd, jx), ((hm, gn), (su, (T.held(xs, Ma.PD(), r, {==}), (T.held(xs, Ma.PE(), r, {==}), (T.held(xs, Ma.Alt(), r, {==}), T.held(xs, Ma.Fp(), r, {==})))))))

# The word that says that there is no frame is past the buffer of the cells
def more.fin(t: Cmp, b: Bool, h: {Cmp.is_lt(t) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(True{}, b, t)) == False{} : Bool}:
  match t b:
    case LT{} _:
      h
    case EQ{} True{}:
      {==}
    case EQ{} False{}:
      {==}
    case GT{} _:
      {==}

def most.word(w: Nat, x: Word(w)) -> {Cmp.is_lt(Word.cmp(Nat.add(w, 2n), Sd.Word.pad(w, 2n, Wd.ones(w)), Sd.Word.pad(w, 2n, x))) == False{} : Bool}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      more.fin(Word.cmp(Nat.add(p, 2n), Sd.Word.pad(p, 2n, Wd.ones(p)), Sd.Word.pad(p, 2n, t)), b, most.word(p, t))

# no number of 30 bits is more
def most(+n: Nat, +f: {N.fits(Nu.n30(), n) == True{} : Bool}) -> {U32.is_lt(1073741823, Gr.U(n)) == False{} : Bool}:
  %N.pad(n, Nu.n30(), 2n, f) : {U32.is_lt(1073741823, U32{_}) == False{} : Bool}
  most.word(Nu.n30(), N.from(Nu.n30(), n))

def past(+q: Nat, +v: Mm.Buffers, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), h: W.In(v, 1, 1073741823)) -> {False{} == True{} : Bool}:
  (+z, (+a, +b)) = h
  +n = Q.times2(14n, q)
  +e = {K.some.inj(U32, z, Gr.U(n), Equal.trans(Maybe<&2, U32>, Some{z}, W.Size(v, 1), Some{Gr.U(n)}, Equal.sym(Maybe<&2, U32>, W.Size(v, 1), Some{z}, a), Equal.trans(Maybe<&2, U32>, W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Some{Gr.U(n)}, pg, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(U32.from_nat(q), 16384), Gr.U(n), Fm.u32.mul.page(q, fq))))) : {z == Gr.U(n) : U32}}
  %most(n, D.fits.times2(14n, Nu.n16(), q, fq)) : {_ == True{} : Bool}
  %e : {U32.is_lt(1073741823, _) == True{} : Bool}
  K.and.r(U32.is_lt(1073741823, 1073741824), U32.is_lt(1073741823, z), b)

def none.if(b: Bool, +q: Nat, +v: Mm.Buffers, +l: U32, +x: U32, +e: {U32.is_eq(l, 4294967295) == b : Bool}, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +rd: {Me.Read(v, 1, U32.shrn(l, 2n)) == Some{x} : Maybe<&2, U32>}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, past(q, v, fq, pg, T.in.some(v, 1, 1073741823, (x, (%Q.eq.of(l, 4294967295, e) : {Me.Read(v, 1, U32.shrn(_, 2n)) == Some{x} : Maybe<&2, U32>}; rd)))))
    case False{}:
      {==}

def none(+lane: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +cs: S.Cells, +s: S.Space, +q: U32, +k: U32, st: J.Stands(lane, cs, s, v), re: Jo.Returns(xs, v, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), q, k)) -> P.Ne(T.D(xs, Ma.YL())):
  match st re:
    case Tuple{_, Tuple{_, Tuple{+p, Tuple{+fq, Tuple{+pg, _}}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{+rd, _}}}}:
      none.if(U32.is_eq(T.D(xs, Ma.YL()), 4294967295), p, v, T.D(xs, Ma.YL()), T.D(xs, Ma.XL()), {==}, fq, pg, rd)

# what the lane has of its task and of its place
def Place(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Data:
  Gc.And(J.Tracks(own, es, ns, False{}, False{}, vs, v, n, ms, two, cs, s), Gc.And(Gc.And(J.Room(own, es, ns), Gc.And(J.Stands(lane, cs, s, v), Gc.And(Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, ns)), J.Kept.in(es, cs, v)))),
    Gc.And(Slot(v, two, xs), Gc.And(S.Vars.has(vs, G.Bank(), b), Gc.Alt({b == 0 : U32}, {b == 1 : U32})))))

def Popped(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Pt.Turned(own, es, ns, vs, v, T.D(xs, Ma.XL()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), n, ms, two, cs, s, b)

# LEMMA: a value for the last watched frame, whose offer nobody took: its entry goes away. m: the lane by its number in the dispatch
def pops(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +m: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +ws0: List<&2, U32>, +u0: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32,
  la: Lane(vs, v, bs, start, size, w, ws0, u0), rd: Read(3n, m, vs, v, xs, bs), pl: Place(lane, own, es, ns, vs, v, xs, n, ms, two, cs, s, b)) -> Popped(own, es, ns, vs, v, xs, n, ms, two, cs, s, b):
  match la rd pl:
    case Tuple{Tuple{+l, +se}, Tuple{Tuple{+hw, Tuple{_, Tuple{_, +ag}}}, _}} Tuple{Tuple{+hd, +jx}, Tuple{Tuple{Tuple{+re, +wa}, Tuple{Tuple{+p1, +p3}, Tuple{Tuple{+g, Tuple{Tuple{+hm, +gn}, +mk}}, +q}}}, +su}} Tuple{+t, Tuple{Tuple{+rm, Tuple{+st, Tuple{+nu, +kp}}}, Tuple{+sl, Tuple{+hb, +bb}}}}:
      +r = {T.room(xs, Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx)) : Le.Room(xs)}
      +rs = {reads(vs, v, xs, g, r, hd, jx, hm, gn, su) : Pt.Reads(vs, v, xs, T.D(xs, Ma.XL()), T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), g)}
      +wv = {(%Equal.sym(U32, T.D(xs, Ma.YL()), T.D(xs, G.Watch()), wa) : S.Vars.has(vs, G.Watch(), _); kept(vs, xs, G.Watch(), l, jx, {==}, {==})) : S.Vars.has(vs, G.Watch(), T.D(xs, Ma.YL()))}
      Pt.turn(lane, own, es, ns, vs, v, xs, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), 0, T.D(xs, G.Phase()), T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), T.D(xs, Ma.Left()), g, n, ms, two, cs, s, b, l, t,
        ((rm, (st, (nu, (none(lane, vs, v, xs, cs, s, 0, T.D(xs, Ma.Left()), st, re), kp)))), ((ag, (hb, bb)), ((kept(vs, xs, G.Phase(), l, jx, {==}, {==}), wv), (p1, p3)))), rs, re, sl,
        Qu.turn(m, Po.First.set(), vs, v, xs, bs, start, size, w, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), 0, T.D(xs, Ma.Left()), T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), g, {==}, l, hw, rs, re, mk, se, q))

# for joins less is enough: the lane keeps its entries, and writes no list
def Few(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Data:
  Gc.And(J.Tracks(own, es, ns, False{}, False{}, vs, v, n, ms, two, cs, s), Gc.And(Gc.Le(J.Offered(own, es), 8n), Slot(v, two, xs)))

# LEMMA: a value for the frame that waits for a call beside too. The lane keeps its entries, and goes on in the frame of the last one
def joins(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +m: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +ws0: List<&2, U32>, +u0: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space,
  la: Lane(vs, v, bs, start, size, w, ws0, u0), rd: Read(5n, m, vs, v, xs, bs), pl: Few(own, es, ns, vs, v, xs, n, ms, two, cs, s)) -> Pt.Closed(Jt.Mid(), own, es, ns, True{}, vs, v, Nil{}, T.D(xs, Ma.XL()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), n, ms, two, cs, s):
  match la rd pl:
    case Tuple{Tuple{+l, +se}, Tuple{Tuple{+hw, Tuple{_, Tuple{_, +ag}}}, _}} Tuple{Tuple{+hd, +jx}, Tuple{Tuple{Tuple{+re, +wa}, Tuple{+p1, Tuple{Tuple{+g, Tuple{Tuple{+hm, +gn}, +mk}}, +q}}}, +su}} Tuple{+t, Tuple{+h8, +sl}}:
      +r = {T.room(xs, Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx)) : Le.Room(xs)}
      +rs = {reads(vs, v, xs, g, r, hd, jx, hm, gn, su) : Pt.Reads(vs, v, xs, T.D(xs, Ma.XL()), T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), g)}
      +wv = {(%Equal.sym(U32, T.D(xs, Ma.YL()), T.D(xs, G.Watch()), wa) : S.Vars.has(vs, G.Watch(), _); kept(vs, xs, G.Watch(), l, jx, {==}, {==})) : S.Vars.has(vs, G.Watch(), T.D(xs, Ma.YL()))}
      +ph = {(%Q.eq.of(T.D(xs, G.Phase()), 1, p1) : S.Vars.has(vs, G.Phase(), _); kept(vs, xs, G.Phase(), l, jx, {==}, {==})) : S.Vars.has(vs, G.Phase(), 1)}
      Jt.turn(own, es, ns, vs, v, xs, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), 0, T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), T.D(xs, Ma.Left()), g, n, ms, two, cs, s, l, t, (ph, wv), ag, h8, rs, re, sl,
        Qu.turn(m, Jo.Joined.vars(), vs, v, xs, bs, start, size, w, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), 0, T.D(xs, Ma.Left()), T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), g, {==}, l, hw, rs, re, mk, se, q))
