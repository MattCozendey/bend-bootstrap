# From the call behind a jump to the end of the pass, with the cells
# ==================================================================
#
# The jump makes one step of the cells and brings the lane to the call e of its own task (Front). From there the pass ends, or the lane stops the others, gets ready, or shows its cells (Halts.at, Wants.at, Shows.at of ./lanes_lane_named.bend).
# LEMMA goes: then the whole pass gives Goes of ./lanes_stay_kind.bend, from the cells before the jump

import Base
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/passes.bend as Pa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_count.bend as Bc
import ./lanes_behind_tasked.bend as Tk
import ./lanes_decide_rests.bend as Dr
import ./lanes_inside_law.bend as I
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_ends.bend as En
import ./lanes_grows.bend as Gg
import ./lanes_lane_named.bend as Ln
import ./lanes_lane_quiet.bend as Lq
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Ts() -> Data:
  List<&2, S.Task>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The jump
# --------

def Front(+h: L.Here, +cs: S.Cells, +ds: S.Cells) -> Data:
  Gc.And(Hp.Ex(Re.Recs(), rs => Re.Cells.step(N.Prog.layout(Sk.Prog(h)), L.Here.l(h), rs, Nil{}, cs, ds)), Gc.And(Hp.Ex(S.Space, s => {S.Spaces.of(N.Cells.lanes(ds), L.Here.l(h)) == Some{s} : Maybe<&2, S.Space>}), Gc.And({N.Cells.notes(ds) == N.Cells.notes(cs) : Spots()}, Sk.Grows(h, cs, ds))))

def Is.some(m: Maybe<&2, S.Space>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def none.some(+s: S.Space, h: {Some{s} == None{} : Maybe<&2, S.Space>}) -> Empty:
  K.ft(Empty, Equal.cong(Maybe<&2, S.Space>, Bool, m => Is.some(m), Some{s}, None{}, h))

# the lane has its space, so it has no piece that is gone
def gone.nil(l: Nat, +g: N.Prog, +gone: Spots(), +ds: S.Cells, +u: Mm.Buffers, +s: S.Space, +of: {S.Spaces.of(N.Cells.lanes(ds), l) == Some{s} : Maybe<&2, S.Space>}, h: Re.Gone.right(l, g, gone, ds, u)) -> {gone == Nil{} : Spots()}:
  match l of h:
    case _ _ Inl{e}:
      e
    case 0n _ Inr{k}:
      Empty.absurd({gone == Nil{} : Spots()}, k)
    case 1n+(+i) +of Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{n, _}}}}}}:
      Empty.absurd({gone == Nil{} : Spots()}, none.some(s, (%of : {_ == None{} : Maybe<&2, S.Space>}; n)))

def turned.one(+h: L.Here, +u: Mm.Buffers, +w: Mm.Buffers, +cs: S.Cells, +ds: S.Cells, +es: S.Cells, +rs: Re.Recs(), +st: Re.Cells.step(N.Prog.layout(Sk.Prog(h)), L.Here.l(h), rs, Nil{}, cs, ds), +r2: Re.Recs(), +gone: Spots(), +k: Re.Cells.step(N.Prog.layout(Sk.Prog(h)), L.Here.l(h), r2, gone, ds, es), +n: {gone == Nil{} : Spots()}, +g1: Sk.Grows(h, cs, ds), +g2: Sk.Grows(h, ds, es)) -> Sk.Turned(Some{cs}, Some{es}, h, u):
  Inr{([ds], ((rs, (st, g1)), (r2, ((%n : Re.Cells.step(N.Prog.layout(Sk.Prog(h)), L.Here.l(h), r2, _, ds, es); k), g2))))}

def turned(v: Sk.Cells(), +h: L.Here, +u: Mm.Buffers, +w: Mm.Buffers, +cs: S.Cells, +ds: S.Cells, f: Front(h, cs, ds), t: Sk.Turned(Some{ds}, v, h, w)) -> Sk.Turned(Some{cs}, v, h, u):
  match v f t:
    case None{} _ _:
      Unit{}
    case Some{+es} Tuple{Tuple{+rs, +st}, Tuple{Tuple{+s, +of}, Tuple{_, +g1}}} Inl{Tuple{+r2, Tuple{+gone, Tuple{+k, Tuple{+g, +g2}}}}}:
      turned.one(h, u, w, cs, ds, es, rs, st, r2, gone, k, gone.nil(L.Here.l(h), Sk.Prog(h), gone, ds, w, s, of, g), g1, g2)
    case Some{+es} Tuple{Tuple{+rs, +st}, Tuple{_, Tuple{_, +g1}}} Inr{Tuple{+ms, k}}:
      Inr{(Con{ds, ms}, ((rs, (st, g1)), k))}

# What comes behind it
# --------------------

def With(+xs: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ys: Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck)

def front.notes(+h: L.Here, +cs: S.Cells, +ds: S.Cells, f: Front(h, cs, ds)) -> {N.Cells.notes(ds) == N.Cells.notes(cs) : Spots()}:
  match f:
    case Tuple{_, Tuple{_, Tuple{e, _}}}:
      e

def ends(+h: L.Here, +u: Me.St, +w: Me.St, +y: Me.St, +z2: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Ts(), +ys: Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +b2: S.All, +i2: N.Far, +f: Front(h, cs, ds), +o: S.All.once(With(xs, L.Here.l(h), own, e, es, ys, sd, ck)),
  k: Sk.Ends(h, Some{ds}, With(xs, L.Here.l(h), own, e, es, ys, sd, ck), w, y, z2, b2, i2)) -> Sk.Ends(h, Some{cs}, With(xs, L.Here.l(h), own, c, es, ys, sd, ck), u, y, z2, b2, i2):
  match k:
    case Tuple{+v, Tuple{Tuple{a, t}, Inl{Tuple{n, tk}}}}:
      (v, ((a, turned(v, h, C.St.bs(u), C.St.bs(w), cs, ds, f, t)), Inl{(n, Tk.tasked(xs, ys, L.Here.l(h), own, c, e, es, cs, ds, N.All.tasks(b2), front.notes(h, cs, ds, f), Bc.once.of(xs, L.Here.l(h), own, e, es, ys, sd, ck, o), tk))}))
    case Tuple{+v, Tuple{Tuple{a, t}, Inr{n}}}:
      (v, ((a, turned(v, h, C.St.bs(u), C.St.bs(w), cs, ds, f, t)), Inr{n}))

# the pass from z, as ./lanes_lane_quiet.bend says it with Goes.on
def Goes.on(+h: L.Here, +z: Me.St, +u: Me.St, +cs: S.Cells, +a: S.All) -> Type:
  Sigma<&2, &1, Me.St, y => Sigma<&2, &1, Me.St, z2 => Sigma<&2, &1, S.All, b2 => Sigma<&2, &1, N.Far, i2 => N.Means(L.Here.t(h), b2) & Gc.And(Lc.Rest(h, z, y), Sk.Ends(h, Some{cs}, a, u, y, z2, b2, i2))>>>>

def more(+h: L.Here, +z: Me.St, +u: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Ts(), +ys: Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +f: Front(h, cs, ds), +o: S.All.once(With(xs, L.Here.l(h), own, e, es, ys, sd, ck)),
  g: Ln.After.at(h, z, ds, With(xs, L.Here.l(h), own, e, es, ys, sd, ck), w)) -> Goes.on(h, z, u, cs, With(xs, L.Here.l(h), own, c, es, ys, sd, ck)):
  (+y, (+z2, (+b2, (+i2, (me, (+r, +k)))))) = g
  (y, (z2, (b2, (i2, (me, (r, ends(h, u, w, y, z2, cs, ds, xs, ys, sd, ck, own, c, e, es, b2, i2, f, o, k)))))))

def over.ends(+h: L.Here, +ds: S.Cells, +b: S.All, +w: Me.St, +y: Me.St, +z2: Me.St, +b2: S.All, +i2: N.Far, k: Ln.Over(h, ds, w, y, z2, b2, i2)) -> Sk.Ends(h, Some{ds}, b, w, y, z2, b2, i2):
  match k:
    case Tuple{+v, Tuple{a, n}}:
      (v, (a, Inr{n}))

def over(+h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +w: Me.St, g: Ln.Over.at(h, z, ds, w)) -> Ln.After.at(h, z, ds, b, w):
  (+y, (+z2, (+b2, (+i2, (me, (+r, +k)))))) = g
  (y, (z2, (b2, (i2, (me, (r, over.ends(h, ds, b, w, y, z2, b2, i2, k)))))))

# Nothing comes behind it
# -----------------------

def ready.of(+c: Sh.Code, +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), v: Gc.And(Lc.Lane.vars(h, Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs})), +k: Lc.Looks.by(c, L.Here.n(h), Me.St{vs, bs}), +f: Lc.Few(Me.St{vs, bs}), +ry: {L.Does(c, L.Here.n(h), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Mst()},
  e: Hp.Ex(Nat, b => En.Ended(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs))) -> Lq.Ready(h, Me.St{ws, cs}):
  match e:
    case Tuple{+b, +e}:
      Lq.ready.of(c, h, b, vs, bs, ws, cs, rm, r, e, v, k, f, ry)

def ready.join(+c: Sh.Code, +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +xs: Vs(), +us: Mm.Buffers, +bd: Lc.Bound(h), +ec: {L.Does(c, L.Here.n(h), Me.St{vs, bs}) == L.Does(Lc.Quiet.code(), L.Here.n(h), Me.St{vs, bs}) : Mst()}, +v: Gc.And(Lc.Lane.vars(h, Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs})), +k: Lc.Looks.by(c, L.Here.n(h), Me.St{vs, bs}), sl: Lc.Slot(L.Here.two(h), Me.St{vs, bs}), +f: Lc.Few(Me.St{vs, bs}),
    +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), +rw: Lv.Ran(G.Group.slice(L.Save.code()), L.Here.n(h), ws, cs, xs, us), g: Gc.And(L.Known(h, Me.St{vs, bs}), Gc.And(Le.Room(vs), Lv.Value(Me.At(U32, vs, G.Vars(), 0)))),
    +o: Gc.And({U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(L.Here.t(h)), 64n)), fi: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), us)) -> Lq.Ready(h, Me.St{ws, cs}):
  match g:
    case Tuple{+kn, Tuple{+rm, _}}:
      ready.of(c, h, vs, bs, ws, cs, rm, r, v, k, f, Equal.trans(Mst(), L.Does(c, L.Here.n(h), Me.St{vs, bs}), L.Does(Lc.Quiet.code(), L.Here.n(h), Me.St{vs, bs}), Some{Me.St{ws, cs}}, ec, r),
        Lq.ended.of(h, vs, bs, ws, cs, us, xs, bd, kn, sl, r, rw, o, fi, Lq.bank(L.Turn.r(L.Here.t(h)), K.p2.fst({U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(L.Here.t(h)), 64n), o))))

def Quiet(+h: L.Here, +z: Me.St, +w: Me.St) -> Data:
  Hp.Ex(Me.St, y => Gc.And({L.Does(Lc.Quiet.code(), L.Here.n(h), z) == Some{y} : Mst()}, Gc.And(Lq.Ready(h, y), I.Saves(h, y, w))))

def ready(+c: Sh.Code, +h: L.Here, z: Me.St, w: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +bd: Lc.Bound(h), v: Ln.Called.vars(c, h, z), r: Ln.Called.runs(h, z, w), op: Ln.Called.open(h, z, ds, b, i, w), +ec: {L.Does(c, L.Here.n(h), z) == L.Does(Lc.Quiet.code(), L.Here.n(h), z) : Mst()}) -> Quiet(h, z, w):
  match z w v r op:
    case Me.St{+vs, +bs} Me.St{+xs, +us} Tuple{+v, Tuple{+k, Tuple{sl, f}}} Tuple{Me.St{+ws, +cs}, Tuple{+r, +rw}} Tuple{Tuple{+op, _}, Tuple{fi, _}}:
      (Me.St{ws, cs}, (r, (ready.join(c, h, vs, bs, ws, cs, xs, us, bd, ec, v, k, sl, f, r, rw, Lq.vars.of(h, vs, bs, v), Lq.open.facts(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, us, op), fi), rw)))

def works.on(+h: L.Here, +y: Me.St, +st: L.Var(y, G.Stage(), 0), +run: L.Var(y, Ma.Run(), 1), +k: L.Knows(h, y), +w: Gc.And(L.Watches(L.Here.n(h), y), L.Busy(h, y))) -> I.Works(h, y):
  (st, (run, (k, w)))

def new.on(moved: Bool, +h: L.Here, +z: Me.St, +y: Me.St, +w: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +k: Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)), +sv: I.Saves(h, y, w), op: Ln.Called.open(h, z, ds, b, i, w)) -> I.New(moved, h, y, w, b, i):
  match moved op:
    case True{} Tuple{Tuple{o, _}, Tuple{fi, Tuple{sz, Tuple{nw, wn}}}}:
      (k, (sv, (o, (fi, (sz, (nw, wn))))))
    case False{} Tuple{Tuple{o, _}, Tuple{fi, Tuple{sz, Tuple{Tuple{nr, _}, wn}}}}:
      (k, (sv, (o, (fi, (sz, ((nr, Unit{}), Inl{wn}))))))

def quiet.ends(+h: L.Here, +z: Me.St, +y: Me.St, +w: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, r: Lq.Ready(h, y), +sv: I.Saves(h, y, w), +op: Ln.Called.open(h, z, ds, b, i, w), +t: Sk.Turned(Some{ds}, Some{ds}, h, C.St.bs(w)), +wi: Sk.With(Some{ds}, h, i, b, C.St.bs(w))) -> Sk.Ends(h, Some{ds}, b, w, y, w, b, i):
  match r:
    case Tuple{+st, Tuple{Tuple{+k, Tuple{+lo, +mo}}, Tuple{+wt, Inl{+run}}}}:
      (Some{ds}, ((wi, t), Inl{((works.on(h, y, st, run, (k, (lo, mo)), wt), new.on(False{}, h, z, y, w, ds, b, i, (k, lo), sv, op)), Inl{{==}})}))
    case Tuple{_, Tuple{Tuple{+k, Tuple{+lo, _}}, Tuple{_, Inr{+run}}}}:
      (Some{ds}, ((wi, t), Inr{(run, new.on(True{}, h, z, y, w, ds, b, i, (k, lo), sv, op))}))

def self.step(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), cs: S.Cells, ds: S.Cells, h: Re.Cells.step(y, l, rs, Nil{}, cs, ds)) -> Re.Cells.step(y, l, Nil{}, Nil{}, ds, ds):
  match cs ds h:
    case S.Cells{_, _, _, _} S.Cells{+m, +shown, +notes, +ss} Tuple{Tuple{_, +f}, Tuple{_, Tuple{_, Tuple{Tuple{+o, +k}, _}}}}:
      Dr.cells(y, l, S.Cells{m, shown, notes, ss}, f, o, k)

def self.turned(+h: L.Here, +w: Mm.Buffers, +cs: S.Cells, +ds: S.Cells, f: Front(h, cs, ds)) -> Sk.Turned(Some{ds}, Some{ds}, h, w):
  match f:
    case Tuple{Tuple{+rs, k}, _}:
      Inr{(Nil{}, (Nil{}, (self.step(N.Prog.layout(Sk.Prog(h)), L.Here.l(h), rs, cs, ds, k), Gg.grows.same(h, ds))))}

def open.with(+h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, op: Ln.Called.open(h, z, ds, b, i, w)) -> Sk.With(Some{ds}, h, i, b, C.St.bs(w)):
  match op:
    case Tuple{Tuple{_, Tuple{o, _}}, _}:
      o

def quiet.of(+h: L.Here, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +b: S.All, +i: N.Far, +f: Front(h, cs, ds), +op: Ln.Called.open(h, z, ds, b, i, w), +ec: {L.Does(Lc.After.code(), L.Here.n(h), z) == L.Does(Lc.Quiet.code(), L.Here.n(h), z) : Mst()}, me: N.Means(L.Here.t(h), b), q: Quiet(h, z, w)) -> Ln.After.at(h, z, ds, b, w):
  (+y, (+r, (+k, +sv))) = q
  (y, (w, (b, (i, (me, (Equal.trans(Mst(), L.Does(Lc.After.code(), L.Here.n(h), z), L.Does(Lc.Quiet.code(), L.Here.n(h), z), Some{y}, ec, r), quiet.ends(h, z, y, w, ds, b, i, k, sv, op, self.turned(h, C.St.bs(w), cs, ds, f), open.with(h, z, ds, b, i, w, op))))))))

def rest.same(+h: L.Here, z: Me.St, +due: {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool}, +so: {L.Is(G.Soon(), L.Here.n(h), z) == False{} : Bool}, v: Ln.Called.vars(Lc.After.code(), h, z)) -> {L.Does(Lc.After.code(), L.Here.n(h), z) == L.Does(Lc.Quiet.code(), L.Here.n(h), z) : Mst()}:
  match z v:
    case Me.St{+vs, +bs} Tuple{v, _}:
      Lq.rest.end(h, vs, bs, due, so, Lq.vars.of(h, vs, bs, v))

def quiet(+h: L.Here, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +b: S.All, +i: N.Far, +bd: Lc.Bound(h), +f: Front(h, cs, ds), +due: {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool}, +so: {L.Is(G.Soon(), L.Here.n(h), z) == False{} : Bool}, q: Ln.Called.at(Lc.After.code(), h, z, ds, b, i, w)) -> Ln.After.at(h, z, ds, b, w):
  (me, (_, (+v, (+r, +op)))) = q
  quiet.of(h, z, w, cs, ds, b, i, f, op, rest.same(h, z, due, so, v), me, ready(Lc.After.code(), h, z, w, ds, b, i, bd, v, r, op, rest.same(h, z, due, so, v)))

# The rest of the pass
# --------------------

def soon(p: Bool, q: Bool, +h: L.Here, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +b: S.All, +i: N.Far, +bd: Lc.Bound(h), +f: Front(h, cs, ds), c: Ln.Called.at(Lc.After.code(), h, z, ds, b, i, w), kn: M.Knows(L.Here.t(h)), +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +due: {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool},
  +ep: {L.Is(G.Soon(), L.Here.n(h), z) == p : Bool}, +eq: {L.Is(G.Bare(), L.Here.n(h), z) == q : Bool}, wants: Ln.Wants.at(), shows: Ln.Shows.at()) -> Ln.After.at(h, z, ds, b, w):
  match p q:
    case False{} _:
      quiet(h, z, w, cs, ds, b, i, bd, f, due, ep, c)
    case True{} True{}:
      wants(h)(z)(ds)(b)(i)(w)(bd)(c)(on)(due)((%Equal.sym(Bool, L.Is(G.Soon(), L.Here.n(h), z), True{}, ep) : {_ && L.Is(G.Bare(), L.Here.n(h), z) == True{} : Bool}; eq))
    case True{} False{}:
      shows(h)(z)(ds)(b)(i)(w)(bd)(c)(kn)(on)(due)(ep)(eq)

# LEMMA
def after(p: Bool, +h: L.Here, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +b: S.All, +i: N.Far, +bd: Lc.Bound(h), +f: Front(h, cs, ds), c: Ln.Called.at(Lc.After.code(), h, z, ds, b, i, w), kn: M.Knows(L.Here.t(h)), +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +ep: {L.Is(G.Due(), L.Here.n(h), z) == p : Bool}, halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at()) -> Ln.After.at(h, z, ds, b, w):
  match p:
    case True{}:
      over(h, z, ds, b, w, halts(h)(z)(ds)(b)(i)(w)(bd)(c)(on)(ep))
    case False{}:
      soon(L.Is(G.Soon(), L.Here.n(h), z), L.Is(G.Bare(), L.Here.n(h), z), h, z, w, cs, ds, b, i, bd, f, c, kn, on, ep, {==}, {==}, wants, shows)

def join(+h: L.Here, +x: Me.St, +z: Me.St, +u: Me.St, +cs: S.Cells, +a: S.All, +run: L.Var(x, Ma.Run(), 1), +e: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.After.code(), L.Here.n(h), z) : Mst()}, g: Goes.on(h, z, u, cs, a)) -> Sk.Goes(h, x, u, a, Some{cs}):
  (+y, (+z2, (+b2, (+i2, (me, (+r, +k)))))) = g
  (0n, (y, (z2, (b2, (i2, (me, (Lq.pass.one(L.Here.n(h), x, y, (1, (run, {==})), Equal.trans(Mst(), L.Run(Pa.Pass(), L.Here.n(h), x), L.Does(Lc.After.code(), L.Here.n(h), z), Some{y}, e, r)), k)))))))

# LEMMA. z: the state behind the operation, w: what the lane would save there, u: what it saves before the pass
def goes(+h: L.Here, +x: Me.St, +u: Me.St, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Ts(), +ys: Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +i: N.Far, +bd: Lc.Bound(h), +run: L.Var(x, Ma.Run(), 1), +er: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.After.code(), L.Here.n(h), z) : Mst()},
  +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +f: Front(h, cs, ds), +o: S.All.once(With(xs, L.Here.l(h), own, e, es, ys, sd, ck)), q: Ln.Called.at(Lc.After.code(), h, z, ds, With(xs, L.Here.l(h), own, e, es, ys, sd, ck), i, w), kn: M.Knows(L.Here.t(h)), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at()) ->
  Sk.Goes(h, x, u, With(xs, L.Here.l(h), own, c, es, ys, sd, ck), Some{cs}):
  join(h, x, z, u, cs, With(xs, L.Here.l(h), own, c, es, ys, sd, ck), run, er, more(h, z, u, w, cs, ds, xs, ys, sd, ck, own, c, e, es, f, o,
    after(L.Is(G.Due(), L.Here.n(h), z), h, z, w, cs, ds, With(xs, L.Here.l(h), own, e, es, ys, sd, ck), i, bd, f, q, kn, on, {==}, halts, wants, shows)))
