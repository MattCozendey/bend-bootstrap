# The turn with the cells behind the way
# ======================================
#
# For Tail.law of ./lanes_follow_way.bend. The model is at a mark and chose the turn with the cells: the lane can do it too (Cells), and how many pages the memory has, and the word 34, stay (Stay). LEMMA cells.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Machine/proofs/lane_mark_same.bend as Lm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_run.bend as Fr
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_plain.bend as Fp
import ./lanes_follow_marks.bend as Fm
import ./lanes_follow_cells.bend as Fc
import ./lanes_follow_turn.bend as Fu
import ./lanes_follow_bulk.bend as Bf
import ./lanes_bulk.bend as Lb
import ./lanes_like_rest.bend as Lr
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/group.bend as G
import ../../Machine/proofs/host/low.bend as Lo

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Good(c: Md.Cfg) -> Data:
  Fw.Good(c)

# The word 34
# -----------

def spares.if(a: Bool, z: Bool, w: Bool, +b: U32, +i: U32, +ea: {U32.is_eq(0, b) == a : Bool}, +ez: {U32.is_eq(34, i) == z : Bool}, h: Yes(Bool.not(U32.is_eq(b, 0)) || (U32.is_le(16, i) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], i))))) -> Yes(Bool.or(Bool.not(w), Bool.or(Bool.not(a), Bool.not(z)))):
  match a z w:
    case False{} _ False{}:
      {==}
    case False{} _ True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      K.ff(Yes(False{}), (%Equal.sym(U32, 34, i, Q.eq.of(34, i, ez)) : Yes(Bool.not(U32.is_eq(0, 0)) || (U32.is_le(16, _) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], _)))); (%Equal.sym(U32, 0, b, Q.eq.of(0, b, ea)) : Yes(Bool.not(U32.is_eq(_, 0)) || (U32.is_le(16, i) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], i)))); h)))

def spares.one(t: T.Touch, h: Yes(Mk.Touch.may(t))) -> Yes(Sp.Touch.spares(t, 0, 34)):
  match t:
    case T.Touch{w, +b, +i}:
      spares.if(U32.is_eq(0, b), U32.is_eq(34, i), w, b, i, {==}, {==}, h)

def spares(ts: T.Touches(), +h: Yes(Mk.Touches.may(ts))) -> Yes(Sp.Spares(ts, 0, 34)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Sp.Touch.spares(t, 0, 34), Sp.Spares(rest, 0, 34), spares.one(t, K.and.l(Mk.Touch.may(t), Mk.Touches.may(rest), h)), spares(rest, K.and.r(Mk.Touch.may(t), Mk.Touches.may(rest), h)))

def word(+vs: Tr.Vs(), +m: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +run: Fm.Runs(vs, m, ws, m2), +h: Yes(Mk.Touches.may(Fm.Touches(vs, m)))) -> F.Word.same(m, m2, 34):
  K.p2.fst({Me.Read(m2, 0, 34) == Me.Read(m, 0, 34) : Mu()}, {W.Size(m2, 0) == W.Size(m, 0) : Mu()}, Sp.code(G.Group.turn(), 0, 0, 0, vs, m, Me.St{ws, m2}, 0, 34, run, spares(Fm.Touches(vs, m), h)))

# what stays in the model and in the lane
def Stay(+m: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2(K.P2(F.Word.same(m, m2, 34), F.Word.same(v, u, 34)), K.P2(F.Size.same(m, m2, 1), F.Size.same(v, u, 1)))

# The registers
# -------------

def up.one(+ws: Tr.Vs(), +i: U32, +x: U32, h: S.Vars.has(Lb.Of.machine(ws), i, x)) -> S.Vars.has(ws, i, x):
  (%Lb.join(28n, ws) : S.Vars.has(_, i, x); Gt.at.app(Lb.Of.machine(ws), Lb.Of.lane(ws), i, 0, x, h))

def up(d: S.Cpu, +ws: Tr.Vs(), h: S.Vars.cpu(Lb.Of.machine(ws), d)) -> S.Vars.cpu(ws, d):
  match d h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{e, Tuple{f, g}}}}:
      (up.one(ws, Ma.Pc(), pc, a), (up.one(ws, Ma.Fp(), fp, b), (up.one(ws, Ma.Alt(), alt, e), (up.one(ws, Ma.Sp(), sp, f), up.one(ws, Ma.Acc(), acc, g)))))

# The mark
# --------

def run.of(x: Mu(), +b: Bool, h: Yes(Mk.Run.mark(x, b)), +e: {x == Some{1} : Mu()}) -> Yes(b):
  (%e : Yes(Mk.Run.mark(_, b)); h)

# LEMMA
def mark.of(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +h1: S.Vars.has(us, Ma.Run(), 1), h: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r}))) -> Yes(Mk.Vars.mark(us, m) && Mk.Chosen(us, m, r)):
  run.of(Me.At(U32, us, 0, 0), Mk.Vars.mark(us, m) && Mk.Chosen(us, m, r), h, h1)

def at.back(+us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +pc: U32, +hp: S.Vars.has(us, Ma.Pc(), pc), +e3: {Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, h: Yes(Mk.Vars.mark(us, m))) -> Yes(Mk.At(v, pc)):
  Bf.at.same(v, m, pc, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 3), Mm.Buffers.at(v, 3), e3), (%hp : Yes(Mk.At.of(m, _)); h))

def scan.none(+v: Mm.Buffers, +two: Nat, +h: Yes(Mk.Whole(v, two))) -> N.Scan.none(v, two):
  (Fp.nought(Mk.Link(v, two, 96), K.and.l(Mk.Nought(Mk.Link(v, two, 96)), Mk.Nought(Mk.Link(v, two, 97)), h)), Fp.nought(Mk.Link(v, two, 97), K.and.r(Mk.Nought(Mk.Link(v, two, 96)), Mk.Nought(Mk.Link(v, two, 97)), h)))

def or.true(a: Bool) -> Yes(a || True{}):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a cell of the lane is half moved when one of the model is
def half.if(w: Bool, +g: Bool, +two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +ws: L.Words(two, a, waits, m, v), +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +b: Lo.Big(m), +ew: {Mk.Whole(v, two) == w : Bool}, h: Yes(g || Bool.not(Mk.Whole(m, two)))) -> Yes(g || Bool.not(w)):
  match w:
    case False{}:
      or.true(g)
    case True{}:
      (%Fp.whole(two, a, waits, m, v, ws, es, b, scan.none(v, two, ew)) : Yes(g || Bool.not(_)); h)

# The step
# --------

def Cells(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +r: Md.Rest) -> Data:
  Sigma<&2, &2, S.Cpu, d1 => Sigma<&2, &2, Mm.Buffers, u => K.P2(Fw.Same(q, c, most), K.P2(K.P2(F.Bulk.both(two, most, c, d, v, d1, u), Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{})),
    K.P2(K.P2(Yes(Mk.At(v, F.Cpu.pc(d))), Yes(Mk.Flag(r) || Bool.not(Mk.Whole(v, two)))), Sigma<&2, &2, Tr.Vs(), us2 => Sigma<&2, &2, Mm.Buffers, m2 => K.P2({Mk.Step(c, most) == Md.Cfg.on{us2, m2, 1n, Mk.Taken(r)} : Md.Cfg}, K.P2(Fw.Ready(two, most, n, False{}, hs, us2, m2, d1, u), Stay(m, v, m2, u)))>>)))>>

def moved.ready(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us2: Tr.Vs(), +m2: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +sm: L.Sim(Md.Has.host(most), two, n, False{}, hs, m2, u), +u0: S.Control.is(u, 0, 0), g: Bf.Moved(two, us2, d1)) -> Fw.Ready(two, most, n, False{}, hs, us2, m2, d1, u):
  (f, g1) = g
  (r1, g2) = g1
  (f, (sm, ((u0, r1), g2)))

def done(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +y: Mm.Buffers, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, r}, most), +mk: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, r}, most) == Md.Cfg.on{Mk.Regs(us, ws), m2, 1n, Mk.Taken(r)} : Md.Cfg}, +f: Tr.From(two, us, d), +r1: S.Vars.has(us, Ma.Run(), 1), +l0: S.Vars.has(us, Ma.Left(), 0), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +v0: S.Control.is(v, 0, 0), +tw: {Mk.Two(us) == two : Nat}, +wd: Bf.Words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1))), +at: K.P2(Yes(Mk.At(v, F.Cpu.pc(d))), Yes(Mk.Flag(r) || Bool.not(Mk.Whole(v, two)))),
  +run: Fm.Runs(Bf.Own(us), m, ws, m2), +may: Yes(Mk.Touches.may(Fm.Touches(Bf.Own(us), m))), +ry: Fm.Runs(Bf.Own(us), v, ws, y), +t: {Fm.Touches(Bf.Own(us), v) == Fm.Touches(Bf.Own(us), m) : T.Touches()}, +sm: L.Sim(Md.Has.host(most), two, n, False{}, hs, m2, y), +sz: Lb.Sized(ws), e: Hp.Ex(S.Cpu, d1 => S.Vars.cpu(Lb.Of.machine(ws), d1))) -> Cells(two, most, n, hs, d, v, q, Md.Cfg.on{us, m, 1n, r}, m, r):
  (+d1, +c0) = e
  +c1 = {up(d1, ws, c0) : S.Vars.cpu(ws, d1)}
  +fu = {Fb.full.of(two, us, d, f) : Gt.Full(us)}
  +hp = {Bf.pc.of(us, d, K.p2.fst(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two)), K.p2.snd(Gt.Full(us), K.P2(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two))), f))) : S.Vars.has(us, Ma.Pc(), F.Cpu.pc(d))}
  +mv = {(%Equal.sym(T.Touches(), Fm.Touches(Bf.Own(us), v), Fm.Touches(Bf.Own(us), m), t) : Yes(Mk.Touches.may(_)); may) : Yes(Mk.Touches.may(Fm.Touches(Bf.Own(us), v)))}
  +own = {(%tw : Lb.Own(_, Mk.Owns(Mk.Two(us))); ({==}, ({==}, ({==}, {==})))) : Lb.Own(two, Mk.Owns(Mk.Two(us)))}
  +bk = {Lb.bulk(two, us, Mk.Owns(Mk.Two(us)), v, ws, y, F.Cpu.pc(d), fu, {==}, hp, own, (v0, K.p2.fst({Me.Read(v, 3, F.Cpu.pc(d)) == Some{189} : Mu()}, Sigma<&2, &2, U32, k => K.P2({Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1)) == Some{k} : Mu()}, Lm.Two(k))>, wd)), ry) : N.Bulk(two, us, v, Lb.Of.machine(ws), y)}
  +tr = {((({==}, ({==}, {==})), (us, (Lb.Of.machine(ws), (f, (bk, c0)))))) : Tr.Step(Tr.Act.bulk{d1, y}, two, d, v, d1, y, Nil{})}
  +y0 = {Equal.trans(Mu(), Me.Read(y, 0, 0), Me.Read(v, 0, 0), Some{0}, Fm.stays(Bf.Own(us), v, ws, y, 0, ry, {==}, mv), v0) : S.Control.is(y, 0, 0)}
  (d1, (y, (same, (((us, (m, (1n, (r, (ws, (m2, (({==}, (mk, eq)), ((f, c1), ((run, ry), (tr, t)))))))))), tr), (at, (Mk.Regs(us, ws), (m2, (eq, (moved.ready(two, most, n, hs, Mk.Regs(us, ws), m2, d1, y, sm, y0, Bf.regs(two, us, d, Bool.pick(U32, waits, 0, 1), d1, ws, f, c1, r1, l0, nx)), ((word(Bf.Own(us), m, ws, m2, run, may), word(Bf.Own(us), v, ws, y, ry, mv)), (Pu.sizes(G.Group.turn(), 1, 0, 0, Bf.Own(us), m, ws, m2, run), Pu.sizes(G.Group.turn(), 1, 0, 0, Bf.Own(us), v, ws, y, ry))))))))))))

def gone(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, r}, most), +mk: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, r}, most) == Md.Cfg.on{Mk.Regs(us, ws), m2, 1n, Mk.Taken(r)} : Md.Cfg}, +f: Tr.From(two, us, d), +r1: S.Vars.has(us, Ma.Run(), 1), +l0: S.Vars.has(us, Ma.Left(), 0), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +v0: S.Control.is(v, 0, 0), +tw: {Mk.Two(us) == two : Nat}, +wd: Bf.Words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1))), +at: K.P2(Yes(Mk.At(v, F.Cpu.pc(d))), Yes(Mk.Flag(r) || Bool.not(Mk.Whole(v, two)))),
  +run: Fm.Runs(Bf.Own(us), m, ws, m2), +may: Yes(Mk.Touches.may(Fm.Touches(Bf.Own(us), m))), g: Fm.Goes(Md.Has.host(most), two, n, hs, v, m, Bf.Own(us), ws, m2)) -> Cells(two, most, n, hs, d, v, q, Md.Cfg.on{us, m, 1n, r}, m, r):
  (+y, g1) = g
  (+ry, g2) = g1
  (+t, +sm) = g2
  +sz = {Lb.sized.run(Bf.Own(us), m, ws, m2, Lb.sized.app(us, Mk.Owns(Mk.Two(us)), Fb.full.of(two, us, d, f), {==}), run) : Lb.Sized(ws)}
  done(two, most, n, waits, hs, d, v, q, us, m, r, ws, m2, y, same, mk, eq, f, r1, l0, nx, v0, tw, wd, at, run, may, ry, t, sm, sz, Tr.cpu.there(Lb.Of.machine(ws), v, Lb.full.front(ws, sz)))

def near(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, r}, most), +mk: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, r}, most) == Md.Cfg.on{Mk.Regs(us, ws), m2, 1n, Mk.Taken(r)} : Md.Cfg}, +f: Tr.From(two, us, d), +r1: S.Vars.has(us, Ma.Run(), 1), +l0: S.Vars.has(us, Ma.Left(), 0), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +v0: S.Control.is(v, 0, 0), +tw: {Mk.Two(us) == two : Nat}, +wd: Bf.Words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1))), +at: K.P2(Yes(Mk.At(v, F.Cpu.pc(d))), Yes(Mk.Flag(r) || Bool.not(Mk.Whole(v, two)))),
  +run: Fm.Runs(Bf.Own(us), m, ws, m2), +may: Yes(Mk.Touches.may(Fm.Touches(Bf.Own(us), m))), b: K.P2(Fn.Near(two, n, waits, hs, m, v), F.Pages.like(Md.Has.host(most), m, v))) -> Cells(two, most, n, hs, d, v, q, Md.Cfg.on{us, m, 1n, r}, m, r):
  (+nr, +pg) = b
  gone(two, most, n, waits, hs, d, v, q, us, m, r, ws, m2, same, mk, eq, f, r1, l0, nx, v0, tw, wd, at, run, may, Fm.goes(Md.Has.host(most), two, n, waits, hs, m, v, Bf.Own(us), ws, m2, nr, pg, may, run))

def stepped(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, r}, most), +mk: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})), +f: Tr.From(two, us, d), +r1: S.Vars.has(us, Ma.Run(), 1), +l0: S.Vars.has(us, Ma.Left(), 0), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +v0: S.Control.is(v, 0, 0), +tw: {Mk.Two(us) == two : Nat}, +wd: Bf.Words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1))), +at: K.P2(Yes(Mk.At(v, F.Cpu.pc(d))), Yes(Mk.Flag(r) || Bool.not(Mk.Whole(v, two)))),
  +s: L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), g: Bf.Made(q, us, m, 1n, r)) -> Cells(two, most, n, hs, d, v, q, Md.Cfg.on{us, m, 1n, r}, m, r):
  (+ok, g1) = g
  (+ca, g2) = g1
  (+ws, g3) = g2
  (+m2, +run) = g3
  +e = {Bf.mark.is(us, m, 1n, r, ws, m2, ca, run) : {Mk.Mark(Md.Cfg.on{us, m, 1n, r}) == Md.Cfg.on{Mk.Regs(us, ws), m2, 1n, Mk.Taken(r)} : Md.Cfg}}
  near(two, most, n, waits, hs, d, v, q, us, m, r, ws, m2, same, mk, (%Equal.sym(Bool, Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r}), True{}, mk) : {Bool.pick(Md.Cfg, _, Mk.Mark(Md.Cfg.on{us, m, 1n, r}), Su.Step(Md.Cfg.on{us, m, 1n, r}, most)) == Md.Cfg.on{Mk.Regs(us, ws), m2, 1n, Mk.Taken(r)} : Md.Cfg}; e), f, r1, l0, nx, v0, tw, wd, at, run,
    Bf.touches.of(Qr.Rule.zo(q), us, m, 1n, r, Mk.Mark(Md.Cfg.on{us, m, 1n, r}), Mk.Regs(us, ws), m2, 1n, Mk.Taken(r), e, ok), Fu.near.of(Md.Has.host(most), two, n, waits, hs, m, v, v0, s))

# LEMMA. A step with the cells, for each rest of the host
def cells(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, e: Fw.Env(two, most, n), rd: Fw.Ready(two, most, n, waits, hs, us, m, d, v), +mk: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})), +h: Good(Qr.Step(q, Md.Cfg.on{us, m, 1n, r}, most))) -> Cells(two, most, n, hs, d, v, q, Md.Cfg.on{us, m, 1n, r}, m, r):
  (+fi, _) = e
  (+f, rd1) = rd
  (+s, rd2) = rd1
  (rd3, rd4) = rd2
  (+v0, +h1) = rd3
  (+left, +next) = rd4
  +k = {mark.of(us, m, r, h1, mk) : Yes(Mk.Vars.mark(us, m) && Mk.Chosen(us, m, r))}
  +fx = {Fe.fixed.of(Md.Has.host(most), two, n, waits, hs, m, v, s) : L.Fixed(two, n, m, v)}
  +tw = {Fp.two.is(two, us, fi, Fu.from.two(two, us, d, f)) : {Mk.Two(us) == two : Nat}}
  +a = {at.back(us, m, v, F.Cpu.pc(d), Bf.pc.of(us, d, K.p2.fst(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two)), K.p2.snd(Gt.Full(us), K.P2(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two))), f))), Fu.code.of(two, n, m, v, fx), K.and.l(Mk.Vars.mark(us, m), Mk.Chosen(us, m, r), k)) : Yes(Mk.At(v, F.Cpu.pc(d)))}
  +hf = {half.if(Mk.Whole(v, two), Mk.Flag(r), two, F.Asked(v), waits, m, v, Fu.words.of(Md.Has.host(most), two, n, waits, hs, m, v, s), Lr.fixed.size(two, n, m, v, fx), Lr.fixed.big(two, n, m, v, fx), {==}, (%tw : Yes(Mk.Flag(r) || Bool.not(Mk.Whole(m, _))); K.and.r(Mk.Vars.mark(us, m), Mk.Chosen(us, m, r), k))) : Yes(Mk.Flag(r) || Bool.not(Mk.Whole(v, two)))}
  stepped(two, most, n, waits, hs, d, v, q, us, m, r, Fs.same(q, Md.Cfg.on{us, m, 1n, r}, most, h), mk, f, h1, left, next, v0, tw, Bf.words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1)), a), (a, hf), s, Bf.steps(q, us, m, 1n, r, most, mk, h))
