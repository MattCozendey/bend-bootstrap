# What Top reads of the first lane, when it works for an offer
# ============================================================
#
# As ./lanes_left_watch.bend, for the lane 0 and any number of entries up to 24. Where its room starts and where its watched frames are follows from Room.law of ./lanes_room.bend, which is a premise here, as it is for the way `ended`.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_left_watch.bend as Wa
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_noted_left.bend as Nd
import ./lanes_now.bend as N
import ./lanes_quits_goes.bend as Qg
import ./lanes_room.bend as Ro2
import ./lanes_room_rest.bend as Rr2
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk
import ./lanes_away_task.bend as At

# THE TWO WORDS. sa: the start of the room, ba: the end of the watched frames
def Two.words(+v: Mm.Buffers, s: S.Space) -> Data:
  match s:
    case S.Space{+start, _, +base, _, _, _}:
      Gc.And({Me.Read(v, 0, 40) == Some{S.Bytes(start)} : Maybe<&2, U32>}, {Me.Read(v, 0, 54) == Some{S.Bytes(base)} : Maybe<&2, U32>})

def low(+v: Mm.Buffers, +i: U32, +a: Nat, h: W.Holds(v, 0, i, Cd.Low8(a), 0)) -> {Me.Read(v, 0, i) == Some{S.Bytes(a)} : Maybe<&2, U32>}:
  %Mp.low8(a) : {Me.Read(v, 0, i) == Some{_} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(v, 0, i) == Some{Cd.Low8(a)} : Maybe<&2, U32>}, {Me.Read(v, 0, U32.add(i, 1)) == Some{0} : Maybe<&2, U32>}, h)

def words.of(+n: Lr.Nums, +v: Mm.Buffers, s: S.Space, +e: Nat, +nx: Nt.Wd, h: N.Space.idle(n, v, Ro2.Grown(s, e, nx))) -> Two.words(v, s):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, _, _}, _} Tuple{Tuple{+a, Tuple{_, Tuple{+b, _}}}, _}:
      (low(v, 40, start, a), low(v, 54, base, b))

def seen(+two: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +j: U32, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(cs, 0n, two, v), +h: {Me.Read(v, 0, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, 0, U32.add(0, j)) == Some{x} : Maybe<&2, U32>}:
  Sc.read.zero(v, cs, Ln.Start(0n, two), Sl.Slice.size(two), j, x, Ln.fits(two, sm), vw, h)

def words.out(+two: Nat, +us: Mm.Buffers, +v: Mm.Buffers, s: S.Space, +sm: Sw.Small(two), +vw: S.View.of(us, 0n, two, v), h: Two.words(v, s)) -> Two.words(us, s):
  match s h:
    case S.Space{+start, _, +base, _, _, _} Tuple{+a, +b}:
      (seen(two, us, v, 40, S.Bytes(start), sm, vw, a), seen(two, us, v, 54, S.Bytes(base), sm, vw, b))

def base.at(+two: Nat, +a: Nat, +b: Nat, +cs: Mm.Buffers, +e: {Nat.add(960n, a) == b : Nat}, h: {Me.Read(cs, 0, 54) == Some{S.Bytes(b)} : Maybe<&2, U32>}) -> V.Holds(0n, G.Reg.base(), A.Real(A.Ptr{2n, 1920}, To.Areas(Y.Halves(two), a)), To.Areas(Y.Halves(two), a), 0, cs):
  ((%Equal.sym(U32, U32.add(S.Bytes(a), S.Bytes(960n)), S.Bytes(Nat.add(960n, a)), Mn.bytes.add(a, 960n)) : {Me.Read(cs, 0, 54) == Some{_} : Maybe<&2, U32>}; %Equal.sym(Nat, Nat.add(960n, a), b, e) : {Me.Read(cs, 0, 54) == Some{S.Bytes(_)} : Maybe<&2, U32>}; h), {==})

# Found in the state
# ------------------

def Found(+us: Mm.Buffers, +q: Nat) -> Data:
  Hp.Ex(S.Space, s => Gc.And(Two.words(us, s), Wa.Placed(q, s)))

def found.at(+g: N.Prog, +cs: S.Cells, +us: Mm.Buffers, +ep: U32, +q: Nat, +sm: Sw.Small(N.Prog.two(g)), +z: Nd.Sized(us, q), +re: N.Cells.real(N.Prog.layout(g), us, cs), h: Qg.Got(g, 0n, cs, us, ep)) -> Found(us, q):
  match h:
    case Tuple{+v, Tuple{+s, Tuple{+e, Tuple{+nx, Tuple{Tuple{+of, _}, Tuple{Tuple{+id, _}, Tuple{+vw, _}}}}}}}:
      (s, (words.out(N.Prog.two(g), us, v, s, sm, vw, words.of(N.Prog.nums(g), v, s, e, nx, id)), Wa.placed(N.Prog.layout(g), cs, us, 0n, s, q, z, re, of)))

def real(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +us: Mm.Buffers, +m: U32, h: Rr2.Has(g, q, a, cs, us, m)) -> N.Cells.real(N.Prog.layout(g), us, cs):
  match h:
    case Tuple{_, Tuple{+re, _}}:
      re

# LEMMA. z: the task of the first lane
def found(room: Ro2.Room.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +ep: U32, +said: At.Ids(), +a: S.All, +cs: S.Cells, +us: Mm.Buffers, +m: U32, +z: S.Task, +p: Nat, +sm: Sw.Small(N.Prog.two(g)), +sz: Nd.Sized(us, p), +st: Rr2.Has(g, q, a, cs, us, m), h: At.Works(i, g, ep, said, cs, us, z)) -> Found(us, p):
  match h:
    case Tuple{+o, Tuple{+c, Tuple{+es, Tuple{_, +go}}}}:
      found.at(g, cs, us, ep, p, sm, sz, real(g, q, a, cs, us, m, st), Qg.got(room, i, g, q, ep, 0n, o, c, es, said, a, cs, us, m, st, go))

# The words of Top
# ----------------

def Last.words(+two: Nat, +a: Nat, +k: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(A.Val, wa => Hp.Ex(U32, ph => V.All(To.Lasts(k, wa, A.Num{ph}), To.Areas(Y.Halves(two), a), 0, bs)))

def last(+two: Nat, +a: Nat, k: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), h8: Gc.Le(k, 24n), h: Nd.Has.word(bs, a, Nat.double(k))) -> Last.words(two, a, k, bs):
  match k h8 h:
    case 0n _ _:
      (A.Num{0}, (0, Unit{}))
    case 1n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 65), (Wa.hold(a, two, 0, 2, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 65n, 65, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 2n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 67), (Wa.hold(a, two, 0, 4, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 67n, 67, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 3n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 69), (Wa.hold(a, two, 0, 6, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 69n, 69, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 4n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 71), (Wa.hold(a, two, 0, 8, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 71n, 71, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 5n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 73), (Wa.hold(a, two, 0, 10, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 73n, 73, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 6n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 75), (Wa.hold(a, two, 0, 12, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 75n, 75, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 7n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 77), (Wa.hold(a, two, 0, 14, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 77n, 77, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 8n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 79), (Wa.hold(a, two, 0, 16, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 79n, 79, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 9n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 81), (Wa.hold(a, two, 0, 18, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 81n, 81, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 10n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 83), (Wa.hold(a, two, 0, 20, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 83n, 83, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 11n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 85), (Wa.hold(a, two, 0, 22, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 85n, 85, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 12n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 87), (Wa.hold(a, two, 0, 24, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 87n, 87, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 13n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 89), (Wa.hold(a, two, 0, 26, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 89n, 89, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 14n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 91), (Wa.hold(a, two, 0, 28, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 91n, 91, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 15n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 93), (Wa.hold(a, two, 0, 30, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 93n, 93, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 16n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 95), (Wa.hold(a, two, 0, 32, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 95n, 95, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 17n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 97), (Wa.hold(a, two, 0, 34, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 97n, 97, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 18n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 99), (Wa.hold(a, two, 0, 36, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 99n, 99, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 19n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 101), (Wa.hold(a, two, 0, 38, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 101n, 101, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 20n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 103), (Wa.hold(a, two, 0, 40, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 103n, 103, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 21n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 105), (Wa.hold(a, two, 0, 42, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 105n, 105, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 22n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 107), (Wa.hold(a, two, 0, 44, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 107n, 107, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 23n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 109), (Wa.hold(a, two, 0, 46, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 109n, 109, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 24n _ Tuple{+x, +e}:
      (A.Num{x}, (Tk.Val(v, two, 111), (Wa.hold(a, two, 0, 48, x, bs, e, {==}), (Tk.read(bs, two, 0n, v, 111n, 111, sm, vw, {==}, {==}, {==}), Unit{}))))
    case 25n+(+i) h8 _:
      K.ff(Last.words(two, a, 25n+i, bs), h8)

# sa: the start of the room
def Reads(+k: Nat, +two: Nat, +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, sa => Hp.Ex(Nat, a => Hp.Ex(U32, o0 => Hp.Ex(U32, o1 => Hp.Ex(A.Val, wt => Hp.Ex(U32, ph => Gc.And(S.Control.is(cs, G.Reg.start(), sa), Gc.And({U32.is_ne(sa, 0) == True{} : Bool}, Gc.And(A.Areas.fine(To.Areas(Y.Halves(two), a)), V.All(To.Words(k, o0, o1, wt, A.Num{ph}), To.Areas(Y.Halves(two), a), 0, cs))))))))))

def all(+k: Nat, +two: Nat, +a: Nat, +cs: Mm.Buffers, +sa: U32, +hs: S.Control.is(cs, G.Reg.start(), sa), +nz: {U32.is_ne(sa, 0) == True{} : Bool}, +ft: A.Areas.fine(To.Areas(Y.Halves(two), a)), +hb: V.Holds(0n, G.Reg.base(), A.Real(A.Ptr{2n, 1920}, To.Areas(Y.Halves(two), a)), To.Areas(Y.Halves(two), a), 0, cs),
    h0: Nd.Has.word(cs, a, 0n), h1: Nd.Has.word(cs, a, 1918n), hl: Last.words(two, a, k, cs)) -> Reads(k, two, cs):
  match h0 h1 hl:
    case Tuple{+o0, +e0} Tuple{+o1, +e1} Tuple{+wa, Tuple{+ph, +la}}:
      (sa, (a, (o0, (o1, (wa, (ph, (hs, (nz, (ft, (hb, (Wa.hold(a, two, 0, 0, o0, cs, e0, {==}), (Wa.hold(a, two, 0, 1918, o1, cs, e1, {==}), la))))))))))))

def even(+k: Nat, +h8: Gc.Le(k, 24n)) -> Gc.Le(1n+Nat.double(k), 1920n):
  Li.le([k], [Li.Two{Li.E.v{0n}, Li.E.k{24n}}, Li.Two{Li.E.v{0n}, Li.E.k{24n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{1920n}, (h8, (h8, Unit{})), {==})

# LEMMA. v: the slice of the lane
def reads(s: S.Space, +k: Nat, +two: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +z: Nd.Sized(cs, q), +lt: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +sm: Sw.Small(two), +vw: S.View.of(cs, 0n, two, v), +h8: Gc.Le(k, 24n), p: Wa.Placed(q, s), r: Two.words(cs, s)) -> Reads(k, two, cs):
  match s p r:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Tuple{Tuple{+a4, +le}, Tuple{+s4, +sl}} Tuple{+hs, +hb}:
      +a = Nat.sub(base, 960n)
      all(k, two, a, cs, S.Bytes(start), hs, Wa.far(start, q, lt, s4, sl), Wa.three(two, a, Ln.fine(two, sm), Wa.fits(a, q, lt, a4, le)), base.at(two, a, base, cs, Wa.back(base, a4), hb),
        Wa.word(cs, a, 0n, q, le, {==}, z), Wa.word(cs, a, 1918n, q, le, {==}, z), last(two, a, k, v, cs, sm, vw, h8, Wa.word(cs, a, Nat.double(k), q, le, even(k, h8), z)))
