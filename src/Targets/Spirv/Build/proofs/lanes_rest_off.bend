# The state "off" when a lane from 1 on has made its turn
# =======================================================
#
# The first lane has begun a new epoch in this dispatch (L.Open.off.far of ./lanes_lane.bend), and the lane 1 + j still works in the old one. As ./lanes_rest_all.bend for the state "on".
#
#   Off.law    all that is not of the lane stays, also the place where the program goes on. Proven here from ./lanes_rest_off_but.bend and ./lanes_rest_off_back.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_root.bend as Ro
import ./lanes_fewer_state.bend as Fs
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_rest_off_back.bend as Ba
import ./lanes_rest_off_but.bend as Bu

# LAW
def Off.law() -> Type:
  @+nr: Maybe<&2, N.Far> -> @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+j: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers ->
    @+a: S.All -> @+w0: Nat -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Gc.Le(wd, 64n) -> Gc.Le(w0, 64n) -> S.Yes(U32.is_lt(r, 2)) ->
      Re.Step(g, 1n+j, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) -> Re.Echo.right(g, 1n+j, ls, S.Tasks.owns(N.All.tasks(a)), u, w) -> Al.Recs.right(rs, 1n+j, a, u, N.Turn{g, q, s, r, e, wd}, w) -> Al.Ids.noted(a, cs) -> Al.Ids.noted(a, cs2) -> Al.Told.new(g, rs, cs, cs2, w) -> Bu.Grew(j, g, q, gone, cs, cs2) -> Ro.Alone.right(1n+j, g, r, gone, cs, cs2, u) -> Bu.Took(gone, k) -> S.All.once(a) ->
        Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs, u, p, k, c) -> Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs2, w, p, k, c)

# The proof
# ---------

def spans(+g: N.Prog, +q: Ss.Fix, +j: Nat, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, h: Bu.Grew(j, g, q, gone, cs, cs2)) -> P.Cover(Re.Own.spans(N.Cells.lanes(cs2), 1n+j, N.Prog.layout(g)), Ap.app(Re.Own.spans(N.Cells.lanes(cs), 1n+j, N.Prog.layout(g)), gone)):
  match h:
    case Tuple{_, Tuple{_, Tuple{c, _}}}:
      c

def real(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, h: Fs.Cells.but(g, cs, u)) -> N.Cells.real(N.Prog.layout(g), u, cs):
  match h:
    case Tuple{Tuple{_, Tuple{re, _}}, _}:
      re

def join(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +w0: Nat, +p: U32, +k: U32, +c: U32, +cs: S.Cells, +w: Mm.Buffers, x: Bu.Buts(q, s, r, e, wd, g, l, w0, a, cs, w, p, k, c), z: N.Root.stood.far(nr, g, q, r, e, a, cs, w)) -> Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, w, p, k, c):
  match x:
    case Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, x5}}}}:
      (x1, (x2, (x3, (x4, (x5, z)))))

def go(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +w0: Nat, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +st: Re.Step(g, 1n+j, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls),
  +c1: P.Cover(Re.Own.spans(N.Cells.lanes(cs2), 1n+j, N.Prog.layout(g)), Ap.app(Re.Own.spans(N.Cells.lanes(cs), 1n+j, N.Prog.layout(g)), gone)), gi: Bu.Given(q, g, j, rs, ls, gone, cs, cs2, u, w, r, a, k, N.Turn{g, q, s, r, e, wd}), h: Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs, u, p, k, c)) -> Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs2, w, p, k, c):
  match h:
    case Tuple{+x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, z}}}}}:
      join(nr, g, q, s, r, e, wd, 1n+j, a, w0, p, k, c, cs2, w, Bu.buts(q, s, r, e, wd, g, j, rs, ls, gone, cs, cs2, u, w, w0, a, p, k, c, hw, h0, hr, gi, (x1, (x2, (x3, (x4, x5))))), Ba.program(nr, g, 1n+j, rs, ls, gone, cs, cs2, u, w, q, r, e, a, hr, {==}, {==}, st, mi, c1, real(g, cs, u, x1), z))

def off() -> Off.law():
  +nr => +g => +q => +s => +r => +e => +wd => +j => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +a => +w0 => +p => +k => +c => +hw => +h0 => +hr => +st => +mi => over => rr => n1 => n2 => tn => +gl => ar => tk => on => h =>
    go(nr, g, q, s, r, e, wd, j, rs, ls, gone, cs, cs2, u, w, a, w0, p, k, c, hw, h0, hr, st, mi, spans(g, q, j, gone, cs, cs2, gl), ((st, mi), (over, (rr, ((n1, n2), (tn, ((gl, ar), (tk, on))))))), h)
