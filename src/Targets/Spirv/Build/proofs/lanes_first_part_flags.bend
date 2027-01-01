# The flags of a frame, at an instruction that gives no frame
# ============================================================
#
# LEMMA flagged: a turn that runs an instruction with the operation n says Flagged of ./lanes_done_parts.bend, when n is no jump with a frame: then no frame is asked for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_done_parts.bend as Dp
import ./lanes_flagged.bend as Fg
import ./lanes_inside_head.bend as He
import ./lanes_now.bend as N
import ./lanes_over_run.bend as Ov
import ./lanes_part_turn.bend as Pt
import ./lanes_sprung.bend as Sp
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_track.bend as Tr

def Mu() -> Data:
  Maybe<&2, U32>

def Three(a: Bool, b: Bool, c: Bool) -> Bool:
  Bool.or(a, Bool.or(b, c))

# a jump with a frame
def Framed(+k: U32) -> Bool:
  Three(U32.is_eq(k, 63), U32.is_eq(k, 64), U32.is_eq(k, 66))

def none.of(a: Bool, b: Bool, c: Bool, -x: Data, -y: Data, -z: Data, h: {Three(a, b, c) == False{} : Bool}) -> Gc.And(Gt.Only(a, x), Gc.And(Gt.Only(b, y), Gt.Only(c, z))):
  match a b c h:
    case False{} False{} False{} _:
      (Unit{}, (Unit{}, Unit{}))
    case True{} +b1 +c1 h0:
      K.ff(Gc.And(x, Gc.And(Gt.Only(b1, y), Gt.Only(c1, z))), Equal.sym(Bool, True{}, False{}, h0))
    case False{} True{} +c1 h0:
      K.ff(Gc.And(Unit, Gc.And(y, Gt.Only(c1, z))), Equal.sym(Bool, True{}, False{}, h0))
    case False{} False{} True{} h0:
      K.ff(Gc.And(Unit, Gc.And(Unit, z)), Equal.sym(Bool, True{}, False{}, h0))

def frames(+k: U32, +xs: Tr.Vs(), +v: Mm.Buffers, h: {Framed(k) == False{} : Bool}) -> Fg.Frames(k, xs, v):
  none.of(U32.is_eq(k, 63), U32.is_eq(k, 64), U32.is_eq(k, 66), Fg.Framed(Ma.XL(), Ma.XHi(), xs, v), Fg.Framed(Ma.YL(), Ma.YHi(), xs, v), Fg.Framed(Ma.YL(), Ma.YHi(), xs, v), h)

def coded(+xs: Tr.Vs(), +v: Mm.Buffers, +pc: U32, +n: U32, +h: {Framed(U32.and(n, 127)) == False{} : Bool}, o: Pt.Op(v, pc, n), hd: Sp.Headed(v, pc, xs)) -> Fg.Frames(U32.and(T.D(xs, Ma.Code()), 127), xs, v):
  match o hd:
    case Tuple{+c, Tuple{+r, +e}} Tuple{+k, Tuple{+s, +a}}:
      frames(U32.and(T.D(xs, Ma.Code()), 127), xs, v,
        (%Equal.sym(Mu(), Me.At(U32, xs, Ma.Code(), 0), Some{U32.and(k, 255)}, a) : {Framed(U32.and(Maybe.default(&2, U32, _, 0), 127)) == False{} : Bool};
          (%Equal.sym(U32, U32.and(k, 255), n, Pt.byte(c, k, n, Me.Read(v, 3, pc), r, s, e)) : {Framed(U32.and(_, 127)) == False{} : Bool}; h)))

def flagged.at(+two: Nat, +d: S.Cpu, +pc: U32, +v: Mm.Buffers, +n: U32, +h: {Framed(U32.and(n, 127)) == False{} : Bool}, +o: Pt.Op(v, pc, n), +vs: Tr.Vs(), +ws: Tr.Vs(), +u: Mm.Buffers, +fr: Tr.From(two, vs, d), +full: Gt.Full(vs), +hp: S.Vars.has(vs, Ma.Pc(), pc), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Dp.Flagged(two, d, v):
  C.ran(Dp.Flagged(two, d, v), R.Run(Ks.Turn.head(), 0, 0, vs, v), xs => ds => R.Run(Ks.Turn.sw(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run),
    +xs => +y => +q => _ => (vs, (xs, (fr, ((%He.still(vs, v, xs, y, q) : Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, _); q), coded(xs, v, pc, n, h, o, Sp.headed(vs, v, pc, xs, y, Ov.fits.full(vs, full), hp, q)))))))

# LEMMA
def flagged(+two: Nat, +waits: Bool, +n: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +h: {Framed(U32.and(n, 127)) == False{} : Bool}, +o: Pt.Op(v, pc, n), s: Pt.Sure(two, waits, S.Cpu{pc, fp, alt, sp, acc}, v, d1, u)) -> Dp.Flagged(two, S.Cpu{pc, fp, alt, sp, acc}, v):
  match s:
    case Tuple{Tuple{+vs, Tuple{+ws, Tuple{Tuple{+f, Tuple{Tuple{+p, +c}, +t}}, Tuple{Tuple{_, +run}, _}}}}, _}:
      flagged.at(two, S.Cpu{pc, fp, alt, sp, acc}, pc, v, n, h, o, vs, ws, u, (f, ((p, c), t)), f, p, run)
