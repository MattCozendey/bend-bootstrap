# What the first lane away keeps through Leave.end, and how this run ends
# =======================================================================
#
# id: the record that it waited for. The run ends before the last part of Work.start: with a value the link 17 is 1 and the lane is at work; without one it is 4 still, or 0 when the lane is free.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/leave_end_text.bend as Y
import ../../Machine/proofs/park_look_text.bend as Lk
import ../../Machine/proofs/work_away_left.bend as Lf
import ../../Machine/proofs/work_over_text.bend as P
import ../../Machine/proofs/work_start_text.bend as W0
import ../../Machine/proofs/work_whole.bend as Ww
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_homes.bend as Ho
import ./lanes_away_leave_end.bend as Ld
import ./lanes_away_look.bend as Al
import ./lanes_away_middle.bend as Am
import ./lanes_away_rests.bend as Ar
import ./lanes_away_same.bend as Sa
import ./lanes_away_turns.bend as At
import ./lanes_away_wants.bend as Wn
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# What the rest of the pass reads
# -------------------------------

# own: its work, whose record says u in the bank b. rec: the record that the program waits for. sa: the start of the room, gr: the checkpoint
def Stood(+two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Al.Look(two, cs, b, rec, x, idle, solo, p), Ho.Rich(two, cs, gr)), Gc.And(Gc.And(S.Link.is(cs, two, G.At.own(), S.Bytes(own)), S.Note.is(cs, own, U32.add(9, Me.Bit(b)), u)), {Me.Read(cs, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}))

def rich(+two: Nat, +gr: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: C.Kept(bs, cs, 2, 0), go: S.Link.is(bs, two, G.At.ground(), gr) -> S.Link.is(cs, two, G.At.ground(), gr), h: Ho.Rich(two, bs, gr)) -> Ho.Rich(two, cs, gr):
  match h:
    case Tuple{+l, Tuple{+z, +nz}}:
      (go(l), (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 2, 0), Me.Read(bs, 2, 0), Some{0}, Wn.kept.read(bs, cs, 2, 0, k), z), nz))

def same(+bs: Mm.Buffers, +cs: Mm.Buffers, +e: {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, a: C.Kept(bs, cs, 0, 40), c: C.Kept(bs, cs, 0, 54)) -> Sa.Same(bs, cs):
  match a c:
    case Tuple{+ra, +s} Tuple{+rc, _}:
      ((s, e), (ra, rc))

def nine(b: Bool, +links: Nat, +id: Nat, +z: Nat) -> Gc.And({A.Has(Ww.Rs4(links, id, z), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}, {A.Has(Lk.Areas(links, z), 2n, U32.add(9, Me.Bit(b))) == True{} : Bool}):
  match b:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def two.of(b: Bool, +links: Nat, +id: Nat, +z: Nat) -> Gc.And({A.Has(Ww.Rs4(links, id, z), 3n, U32.add(2, Me.Bit(b))) == True{} : Bool}, {A.Has(Lk.Areas(links, z), 2n, U32.add(2, Me.Bit(b))) == True{} : Bool}):
  match b:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def stood.of(+two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +id: Nat, +j: Nat, +h: Y.Heard, +wd: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: V.Facts(), +ps: V.Cells(), +fr: Ld.Fine(two, id, rec), +fo: Ld.Fine(two, id, own), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, 1n+j, b, h, 0, wd, lf, y, t), +d: Ld.Did(two, id, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps), +hr: {A.Has(Ww.Rs4(Ar.Half(two), id, rec), 1n, Ww.At(1n+j)) == True{} : Bool}, +ho: {A.Has(Ww.Rs4(Ar.Half(two), id, own), 1n, Ww.At(1n+j)) == True{} : Bool},
    ln: Lf.Links(1n+j), sp: Ld.Spot.is(j), n9: Gc.And({A.Has(Ww.Rs4(Ar.Half(two), id, own), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}, {A.Has(Lk.Areas(Ar.Half(two), own), 2n, U32.add(9, Me.Bit(b))) == True{} : Bool}), n2: Gc.And({A.Has(Ww.Rs4(Ar.Half(two), id, rec), 3n, U32.add(2, Me.Bit(b))) == True{} : Bool}, {A.Has(Lk.Areas(Ar.Half(two), rec), 2n, U32.add(2, Me.Bit(b))) == True{} : Bool}), h0: Stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, bs)) -> Gc.And(Stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, cs), Sa.Same(bs, cs)):
  match ln sp n9 n2 h0:
    case Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+e4, +e5}}}} Tuple{_, +eg} Tuple{+m9, +g9} Tuple{+m2, +g2} Tuple{Tuple{Tuple{Tuple{+ft, +nx}, Tuple{Tuple{+lw, +li}, Tuple{+ls, +lp}}}, +ri}, Tuple{Tuple{+lo, +nu}, +rg}}:
      +fy = {Ww.fine.y(Ar.Half(two), id, rec, fr) : A.Areas.fine(Y.Areas(Ar.Half(two), id))}
      +k4 = {Ld.reg(two, id, rec, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, 40, fr, a, hr, {==}, {==}, d) : C.Kept(bs, cs, 0, 40)}
      +k5 = {Ld.reg(two, id, rec, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, 54, fr, a, hr, {==}, {==}, d) : C.Kept(bs, cs, 0, 54)}
      +nn = {Ld.note(two, id, rec, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, U32.add(2, Me.Bit(b)), x, fr, a, hr, m2, g2, d, nx) : Gc.And(S.Note.is(cs, rec, U32.add(2, Me.Bit(b)), x), {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>})}
      +no = {Ld.note(two, id, own, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, U32.add(9, Me.Bit(b)), u, fo, a, ho, m9, g9, d, nu) : Gc.And(S.Note.is(cs, own, U32.add(9, Me.Bit(b)), u), {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>})}
      (((((ft, K.p2.fst(S.Note.is(cs, rec, U32.add(2, Me.Bit(b)), x), {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, nn)), ((Ld.link(two, id, rec, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, G.At.wait(), S.Bytes(rec), fr, a, hr, {==}, {==}, {==}, {==}, e1, d, lw), Ld.link(two, id, rec, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, G.At.idle(), idle, fr, a, hr, {==}, {==}, {==}, {==}, e2, d, li)), (Ld.link(two, id, rec, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, G.At.solo(), solo, fr, a, hr, {==}, {==}, {==}, {==}, e3, d, ls), Ld.link(two, id, rec, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, G.At.park(), p, fr, a, hr, {==}, {==}, {==}, {==}, e4, d, lp)))),
        rich(two, gr, bs, cs, Ld.third(two, id, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, fy, a, d), +l => Ld.link(two, id, rec, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, G.At.ground(), gr, fr, a, hr, {==}, {==}, {==}, {==}, eg, d, l), ri)),
        ((Ld.link(two, id, own, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps, G.At.own(), S.Bytes(own), fo, a, ho, {==}, {==}, {==}, {==}, e5, d, lo), K.p2.fst(S.Note.is(cs, own, U32.add(9, Me.Bit(b)), u), {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, no)), Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 40), Me.Read(bs, 0, 40), Some{sa}, Wn.kept.read(bs, cs, 0, 40, k4), rg))),
        same(bs, cs, K.p2.snd(S.Note.is(cs, rec, U32.add(2, Me.Bit(b)), x), {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, nn), k4, k5))

# LEMMA. Leave.end writes none of it
def stood(+two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +id: Nat, +j: Nat, +h: Y.Heard, +wd: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: V.Facts(), +ps: V.Cells(), +h8: Gc.Le(1n+j, 8n), +fr: Ld.Fine(two, id, rec), +fo: Ld.Fine(two, id, own), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, 1n+j, b, h, 0, wd, lf, y, t), +d: Ld.Did(two, id, b, 1n+j, h, wd, y, lf, t, us, bs, cs, fs, ps), +h0: Stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, bs)) -> Gc.And(Stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, cs), Sa.Same(bs, cs)):
  stood.of(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, h, wd, y, lf, t, us, bs, cs, fs, ps, fr, fo, a, d, Lf.entry.of(us, bs, Ar.Half(two), id, rec, 0, 0, 1n+j, b, h, 0, wd, lf, y, t, a), Lf.entry.of(us, bs, Ar.Half(two), id, own, 0, 0, 1n+j, b, h, 0, wd, lf, y, t, a), Lf.links.no(1n+j, Ld.one(j), h8), Ld.spot.is(j, h8), nine(b, Ar.Half(two), id, own), two.of(b, Ar.Half(two), id, rec), h0)

# The run
# -------

# v: the word 17 then, and g: whether the lane is free. Of its words only the first one is asked
def Some.ran(+two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +id: Nat, +j: Nat, +us: Xs(), +bs: Mm.Buffers, +g: Bool, +v: U32) -> Data:
  Hp.Ex(Mm.Buffers, cs => Gc.And(Gc.And({T.Code(W0.Second(), 0, us, bs) == T.Code(P.Part(), 0, Lf.After(us, g, Ar.Half(two), id), cs) : End()}, S.Link.is(cs, two, 17, v)), Gc.And(Stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, cs), Sa.Same(bs, cs))))

def first(+two: Nat, +id: Nat, +n: Nat, +b: Bool, +v: U32, +z: U32, +y: U32, +l: U32, +t: U32, +cs: Mm.Buffers, h: V.All(Y.Words(n, b, v, z, y, l, t), Y.Areas(Ar.Half(two), id), 0, cs)) -> S.Link.is(cs, two, 17, v):
  match h:
    case Tuple{+a, _}:
      Wn.back(cs, two, id, 17, v, {==}, a)

def aside(+two: Nat, +b: Bool, +p: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +us: Xs(), h: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> Gc.And(Bt.Vars.has(us, G.Me(), 0), Bt.Vars.has(us, G.Aside(), p)):
  match h:
    case Tuple{_, Tuple{Tuple{+me, Tuple{_, Tuple{_, Tuple{_, Tuple{+sd, _}}}}}, _}}:
      (me, sd)

def ran.of(+two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +id: Nat, +j: Nat, +h: Y.Heard, +wd: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +g: Bool, +v: U32, +z2: U32, +y2: U32, +l2: U32, +t2: U32, +h8: Gc.Le(1n+j, 8n), +fr: Ld.Fine(two, id, rec), +fo: Ld.Fine(two, id, own), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, 1n+j, b, h, 0, wd, lf, y, t), +h0: Stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, bs), +e: {Y.After(1n+j, b, h, 0, wd, lf, 4, y, t) == R.State{Lf.Us(g), Y.Words(1n+j, b, v, z2, y2, l2, t2)} : R.State}, +pz: {U32.is_ne(p, 0) == True{} : Bool},
    m: Gc.And(Bt.Vars.has(us, G.Me(), 0), Bt.Vars.has(us, G.Aside(), p)), h1: R.Ends(T.Code(G.Leave.end(), 0, us, bs), R.State{Lf.Us(g), Y.Words(1n+j, b, v, z2, y2, l2, t2)}, us, Y.Facts(0, b, 1n+j, 0), bs, Y.Areas(Ar.Half(two), id), 0, 2, 0)) -> Some.ran(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, us, bs, g, v):
  match m h1:
    case Tuple{+me, +sd} Tuple{+c2, Tuple{+run, Tuple{Tuple{_, Tuple{_, Tuple{_, +ap}}}, _}}}:
      (c2, ((Lf.up(us, bs, c2, Ar.Half(two), id, 0, 0, p, g, me, sd, Ar.lent(p, pz), Lf.four(us, bs, Ar.Half(two), id, 0, 0, 1n+j, b, h, 0, wd, lf, y, t, Ww.fine.y(Ar.Half(two), id, rec, fr), a), run), first(two, id, 1n+j, b, v, z2, y2, l2, t2, c2, ap)),
        stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, h, wd, y, lf, t, us, bs, c2, Lf.Us(g), Y.Words(1n+j, b, v, z2, y2, l2, t2), h8, fr, fo, a, (e, run), h0)))

def run(+two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +id: Nat, +j: Nat, +h: Y.Heard, +wd: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +g: Bool, +v: U32, +z2: U32, +y2: U32, +l2: U32, +t2: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +h8: Gc.Le(1n+j, 8n), +fr4: Ld.Fine(two, id, rec), +fo: Ld.Fine(two, id, own), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, 1n+j, b, h, 0, wd, lf, y, t), +h0: Stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, bs), +e: {Y.After(1n+j, b, h, 0, wd, lf, 4, y, t) == R.State{Lf.Us(g), Y.Words(1n+j, b, v, z2, y2, l2, t2)} : R.State}, +pz: {U32.is_ne(p, 0) == True{} : Bool},
    +rd: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> Some.ran(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, us, bs, g, v):
  +fy = {Ww.fine.y(Ar.Half(two), id, rec, fr4) : A.Areas.fine(Y.Areas(Ar.Half(two), id))}
  ran.of(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, h, wd, y, lf, t, us, bs, g, v, z2, y2, l2, t2, h8, fr4, fo, a, h0, e, pz, aside(two, b, p, k, ea, rv, q, fr, pc, us, rd),
    Lf.runs(us, bs, Ar.Half(two), id, 0, 0, 1n+j, b, h, 0, wd, lf, y, t, Lf.Us(g), Y.Words(1n+j, b, v, z2, y2, l2, t2), 2, 0, e, fy, a, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

# LEMMA. No value yet
def none(+two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +id: Nat, +j: Nat, +wd: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +h8: Gc.Le(1n+j, 8n), +fr4: Ld.Fine(two, id, rec), +fo: Ld.Fine(two, id, own), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, 1n+j, b, Y.Heard.none{}, 0, wd, lf, y, t), +h0: Stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, bs), +pz: {U32.is_ne(p, 0) == True{} : Bool},
    +rd: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> Some.ran(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, us, bs, Lf.Free(0, wd, lf), Lf.Does(Lf.Free(0, wd, lf))):
  run(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, Y.Heard.none{}, wd, y, lf, t, us, bs, Lf.Free(0, wd, lf), Lf.Does(Lf.Free(0, wd, lf)), 0, y, Me.Bit(lf), Bool.pick(U32, Lf.Free(0, wd, lf), 1, t), k, ea, rv, q, fr, pc, h8, fr4, fo, a, h0, {==}, pz, rd)

# LEMMA. A value, or there never will be one
def some(+two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +id: Nat, +j: Nat, +h: Y.Heard, +wd: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +hh: {Lf.Told(h) == True{} : Bool}, +h8: Gc.Le(1n+j, 8n), +fr4: Ld.Fine(two, id, rec), +fo: Ld.Fine(two, id, own), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, 1n+j, b, h, 0, wd, lf, y, t), +h0: Stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, bs), +pz: {U32.is_ne(p, 0) == True{} : Bool},
    +rd: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> Some.ran(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, us, bs, False{}, 1):
  run(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, h, wd, y, lf, t, us, bs, False{}, 1, Y.Heard.word(h), y, Me.Bit(lf), t, k, ea, rv, q, fr, pc, h8, fr4, fo, a, h0, Lf.told(h, 1n+j, b, 0, wd, lf, y, t, hh), pz, rd)
