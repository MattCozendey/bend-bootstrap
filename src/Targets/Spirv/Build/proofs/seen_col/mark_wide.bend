# A call of a function with a mark, with more registers
# =====================================================
#
# LEMMA wide: a mark looks at three of the first eight registers and changes one of them (the end of the old space), so what a run does at a mark (Call.run of ../../../../../Compiler/Native/proofs/checked.bend) is the same when there are more
# registers after them (Wide of lane_regs.bend).

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Native/proofs/same_res.bend as Sm
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../../Compiler/Runtime/proofs/bulk_pages.bend as Bp
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as Lr
import ../../../../../Compiler/Runtime/proofs/scan_steps.bend as S

def Ws() -> Data:
  List<&2, Nt.Wd>

# The entry
# ---------

# the entry e2 is e with more registers, and the mark writes the same places. A mark without an entry has none with more registers
def Grow(e: Maybe<&2, Bm.Entry>, +e2: Maybe<&2, Bm.Entry>, +ps: List<&2, Sp.Spot>, +ps2: List<&2, Sp.Spot>, +xs: Ws()) -> Data:
  match e:
    case Some{Bm.Entry{+ws, +t}}:
      Sp.And({e2 == Some{Bm.Entry{ws, Lr.State.wide(t, xs)}} : Maybe<&2, Bm.Entry>}, Sp.And({ps2 == ps : List<&2, Sp.Spot>}, Lr.Eight(t)))
    case None{}:
      {e2 == None{} : Maybe<&2, Bm.Entry>}

def done.grow(e: S.Pass, +ps: List<&2, Sp.Spot>, +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Grow(Some{Bm.Scan.done(e, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks})}, Some{Bm.Scan.done(e, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks})}, ps, ps, xs):
  match e:
    case S.Pass{_, _, _, _}:
      ({==}, ({==}, {==}))

def scan.if(b: Bool, +e: S.Pass, +ps: List<&2, Sp.Spot>, +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) ->
  Grow(Bool.pick(Maybe<&2, Bm.Entry>, b, Some{Bm.Scan.done(e, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks})}, None{}), Bool.pick(Maybe<&2, Bm.Entry>, b, Some{Bm.Scan.done(e, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks})}, None{}), ps, ps, xs):
  match b:
    case True{}:
      done.grow(e, ps, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)
    case False{}:
      {==}

def slide.if(b: Bool, +vs: Ws(), +m2: Ws(), +ps: List<&2, Sp.Spot>, +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) ->
  Grow(Bool.pick(Maybe<&2, Bm.Entry>, b, Some{Bm.Entry{vs, Nt.State{m2, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}}}, None{}), Bool.pick(Maybe<&2, Bm.Entry>, b, Some{Bm.Entry{vs, Nt.State{m2, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}}}, None{}), ps, ps, xs):
  match b:
    case True{}:
      ({==}, ({==}, {==}))
    case False{}:
      {==}

def scan.one(w: Nt.Wd, +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Grow(Bm.Scan.entry([w], Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Scan.entry([w], Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(11n, [w], Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(11n, [w], Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match w:
    case Nt.Wd.adr{+a}:
      scan.if(Bm.Scan.right(m, Bm.Adr(g2), Bm.Adr(g3), a, Bm.Adr(g4), Nat.mul(pg, Nt.Page.words())), S.Pass.steps(Bm.Many(Nat.mul(pg, Nt.Page.words())), S.Pass{m, Bm.Adr(g4), a, False{}}, Bm.Adr(g2), Bm.Adr(g3)), [Sp.Spot{Bm.Adr(g2), Nat.sub(Bm.Adr(g3), Bm.Adr(g2))}, Sp.Spot{a, Nat.sub(Bm.Pass.top(S.Pass.steps(Bm.Many(Nat.mul(pg, Nt.Page.words())), S.Pass{m, Bm.Adr(g4), a, False{}}, Bm.Adr(g2), Bm.Adr(g3))), a)}], m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def scan.long(w: Nt.Wd, +v: Nt.Wd, +r: Ws(), +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Grow(Bm.Scan.entry(Con{w, Con{v, r}}, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Scan.entry(Con{w, Con{v, r}}, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(11n, Con{w, Con{v, r}}, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(11n, Con{w, Con{v, r}}, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match w:
    case Nt.Wd.adr{+a}:
      {==}
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def scan(ws: Ws(), +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Grow(Bm.Scan.entry(ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Scan.entry(ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(11n, ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(11n, ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match ws:
    case Nil{}:
      {==}
    case [+w]:
      scan.one(w, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)
    case Con{+w, Con{+v, +r}}:
      scan.long(w, v, r, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)

def slide.one(w: Nt.Wd, +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Grow(Bm.Slide.entry([w], Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Slide.entry([w], Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(12n, [w], Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(12n, [w], Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match w:
    case Nt.Wd.adr{+a}:
      {==}
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def slide.to(w: Nt.Wd, +i: Nat, +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Grow(Bm.Slide.entry([Nt.Wd.adr{i}, w], Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Slide.entry([Nt.Wd.adr{i}, w], Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(12n, [Nt.Wd.adr{i}, w], Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(12n, [Nt.Wd.adr{i}, w], Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match w:
    case Nt.Wd.adr{+a}:
      slide.if(Bm.Slide.right(m, i, a, Bm.Adr(g3), Bm.Adr(g4), Nat.mul(pg, Nt.Page.words())), [Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(g4), i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(g4), i), a)}], Bm.Down(Nat.sub(Bm.Adr(g4), i), Nat.sub(i, a), Bm.Adr(g3), Bm.Adr(g4), m, i, a), [Sp.Spot{a, Nat.sub(Bm.Adr(g4), a)}], m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def slide.two(v: Nt.Wd, +w: Nt.Wd, +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Grow(Bm.Slide.entry([v, w], Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Slide.entry([v, w], Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(12n, [v, w], Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(12n, [v, w], Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match v:
    case Nt.Wd.adr{+a}:
      slide.to(w, a, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def slide.long2(w: Nt.Wd, +i: Nat, +v: Nt.Wd, +r: Ws(), +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Grow(Bm.Slide.entry(Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Slide.entry(Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(12n, Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(12n, Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match w:
    case Nt.Wd.adr{+a}:
      {==}
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def slide.long(u: Nt.Wd, +w: Nt.Wd, +v: Nt.Wd, +r: Ws(), +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Grow(Bm.Slide.entry(Con{u, Con{w, Con{v, r}}}, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Slide.entry(Con{u, Con{w, Con{v, r}}}, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(12n, Con{u, Con{w, Con{v, r}}}, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(12n, Con{u, Con{w, Con{v, r}}}, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match u:
    case Nt.Wd.adr{+a}:
      slide.long2(w, a, v, r, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def slide(ws: Ws(), +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Grow(Bm.Slide.entry(ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Slide.entry(ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(12n, ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(12n, ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match ws:
    case Nil{}:
      {==}
    case [+w]:
      slide.one(w, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)
    case [+v, +w]:
      slide.two(v, w, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)
    case Con{+u, Con{+w, Con{+v, +r}}}:
      slide.long(u, w, v, r, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)

def At(+f: Nt.Fn, +ws: Ws(), +m: Ws(), +gs: Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws()) -> Data:
  Grow(Bm.Fn.entry(f, ws, Nt.State{m, gs, pg, max, oks}), Bm.Fn.entry(f, ws, Nt.State{m, List.append(&2, Nt.Wd, gs, xs), pg, max, oks}), Bm.Fn.writes(f, ws, Nt.State{m, gs, pg, max, oks}), Bm.Fn.writes(f, ws, Nt.State{m, List.append(&2, Nt.Wd, gs, xs), pg, max, oks}), xs)

def by.slide(b: Bool, +u: Nat, +ws: Ws(), +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws(), +e: {Nat.is_eq(u, 12n) == b : Bool}, h: {b == True{} : Bool}) -> Grow(Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Slide.entry(ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Some{Bm.Entry{ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}}}), Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Slide.entry(ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Some{Bm.Entry{ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}}}), Bm.Rt.writes(u, ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(u, ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match b:
    case True{}:
      %Equal.sym(Nat, u, 12n, K.eq.nat(u, 12n, e)) : Grow(Bm.Slide.entry(ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Slide.entry(ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(_, ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(_, ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs)
      slide(ws, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)
    case False{}:
      K.ff(Grow(Some{Bm.Entry{ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}}}, Some{Bm.Entry{ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}}}, Bm.Rt.writes(u, ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(u, ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs), h)

def by.scan(b: Bool, +u: Nat, +ws: Ws(), +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws(), +e: {Nat.is_eq(u, 11n) == b : Bool}, h: {(b || Nat.is_eq(u, 12n)) == True{} : Bool}) -> Grow(Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Scan.entry(ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bool.pick(Maybe<&2, Bm.Entry>, Nat.is_eq(u, 12n), Bm.Slide.entry(ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Some{Bm.Entry{ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}}})), Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Scan.entry(ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bool.pick(Maybe<&2, Bm.Entry>, Nat.is_eq(u, 12n), Bm.Slide.entry(ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Some{Bm.Entry{ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}}})), Bm.Rt.writes(u, ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(u, ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs):
  match b:
    case True{}:
      %Equal.sym(Nat, u, 11n, K.eq.nat(u, 11n, e)) : Grow(Bm.Scan.entry(ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Scan.entry(ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), Bm.Rt.writes(_, ws, Nt.State{m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks}), Bm.Rt.writes(_, ws, Nt.State{m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, xs}}}}}}}}, pg, max, oks}), xs)
      scan(ws, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs)
    case False{}:
      by.slide(Nat.is_eq(u, 12n), u, ws, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs, {==}, h)

def by.fn(f: Nt.Fn, +ws: Ws(), +m: Ws(), +g0: Nt.Wd, +g1: Nt.Wd, +g2: Nt.Wd, +g3: Nt.Wd, +g4: Nt.Wd, +g5: Nt.Wd, +g6: Nt.Wd, +g7: Nt.Wd, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws(), h: {Ck.Is.bulk(f) == True{} : Bool}) -> At(f, ws, m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks, xs):
  match f:
    case Nt.Fn.rt{+u}:
      by.scan(Nat.is_eq(u, 11n), u, ws, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs, {==}, h)
    case Nt.Fn.def{+a, +b, +c}:
      K.ff(At(Nt.Fn.def{a, b, c}, ws, m, [g0, g1, g2, g3, g4, g5, g6, g7], pg, max, oks, xs), h)

# a list of n words
def Row(n: Nat, +gs: Ws()) -> Data:
  match n:
    case 0n:
      {gs == Nil{} : Ws()}
    case 1n+p:
      Hp.Ex(Nt.Wd, w => Hp.Ex(Ws(), r => Sp.And({gs == Con{w, r} : Ws()}, Row(p, r))))

def row(n: Nat, gs: Ws(), h: {Nv.Wds.length(gs) == n : Nat}) -> Row(n, gs):
  match n gs:
    case 0n Nil{}:
      {==}
    case 0n Con{+w, +r}:
      K.ff({Con{w, r} == Nil{} : Ws()}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+Nv.Wds.length(r), 0n, h))
    case 1n+(+p) Nil{}:
      K.ff(Row(1n+p, Nil{}), Equal.cong(Nat, Bool, x => Bool.not(Nat.is_eq(x, 0n)), 0n, 1n+p, h))
    case 1n+(+p) Con{+w, +r}:
      (w, (r, ({==}, row(p, r, Equal.cong(Nat, Nat, x => S.Before(x), 1n+Nv.Wds.length(r), 1n+p, h)))))

def grow.row(+f: Nt.Fn, +ws: Ws(), +m: Ws(), +gs: Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: Ws(), +h: {Ck.Is.bulk(f) == True{} : Bool}, r: Row(8n, gs)) -> At(f, ws, m, gs, pg, max, oks, xs):
  (+g0, (+r0, (+e0, (+g1, (+r1, (+e1, (+g2, (+r2, (+e2, (+g3, (+r3, (+e3, (+g4, (+r4, (+e4, (+g5, (+r5, (+e5, (+g6, (+r6, (+e6, (+g7, (+r7, (+e7, +e8)))))))))))))))))))))))) = r
  %Equal.sym(Ws(), gs, Con{g0, r0}, e0) : At(f, ws, m, _, pg, max, oks, xs)
  %Equal.sym(Ws(), r0, Con{g1, r1}, e1) : At(f, ws, m, Con{g0, _}, pg, max, oks, xs)
  %Equal.sym(Ws(), r1, Con{g2, r2}, e2) : At(f, ws, m, Con{g0, Con{g1, _}}, pg, max, oks, xs)
  %Equal.sym(Ws(), r2, Con{g3, r3}, e3) : At(f, ws, m, Con{g0, Con{g1, Con{g2, _}}}, pg, max, oks, xs)
  %Equal.sym(Ws(), r3, Con{g4, r4}, e4) : At(f, ws, m, Con{g0, Con{g1, Con{g2, Con{g3, _}}}}, pg, max, oks, xs)
  %Equal.sym(Ws(), r4, Con{g5, r5}, e5) : At(f, ws, m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, _}}}}}, pg, max, oks, xs)
  %Equal.sym(Ws(), r5, Con{g6, r6}, e6) : At(f, ws, m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, _}}}}}}, pg, max, oks, xs)
  %Equal.sym(Ws(), r6, Con{g7, r7}, e7) : At(f, ws, m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, _}}}}}}}, pg, max, oks, xs)
  %Equal.sym(Ws(), r7, Nil{}, e8) : At(f, ws, m, Con{g0, Con{g1, Con{g2, Con{g3, Con{g4, Con{g5, Con{g6, Con{g7, _}}}}}}}}, pg, max, oks, xs)
  by.fn(f, ws, m, g0, g1, g2, g3, g4, g5, g6, g7, pg, max, oks, xs, h)

def grow(+f: Nt.Fn, +ws: Ws(), s: Nt.State, +xs: Ws(), +len: Lr.Eight(s), +h: {Ck.Is.bulk(f) == True{} : Bool}) -> Grow(Bm.Fn.entry(f, ws, s), Bm.Fn.entry(f, ws, Lr.State.wide(s, xs)), Bm.Fn.writes(f, ws, s), Bm.Fn.writes(f, ws, Lr.State.wide(s, xs)), xs):
  match s:
    case Nt.State{+m, +gs, +pg, +max, +oks}:
      grow.row(f, ws, m, gs, pg, max, oks, xs, h, row(8n, gs, len))

# The one result of two runs
# --------------------------

def Fit(r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{_, t}:
      Lr.Eight(t)
    case _:
      Unit

def fit(-a: Nt.Res, r: Nt.Res, -xs: Ws(), h: Lr.Wide(a, r, xs)) -> Fit(r):
  match r h:
    case Nt.Res.ret{_, _} Tuple{_, l}:
      l
    case Nt.Res.trap{} _:
      Unit{}
    case Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} _:
      Unit{}

def self(r: Nt.Res, +xs: Ws(), h: Fit(r)) -> Lr.Wide(Lr.Res.wide(r, xs), r, xs):
  match r:
    case Nt.Res.ret{_, _}:
      ({==}, h)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def Take(n: Nat, ws: Ws()) -> Ws():
  match n ws:
    case 1n+p Con{w, r}:
      Con{w, Take(p, r)}
    case _ _:
      Nil{}

def take.is(n: Nat, gs: Ws(), +xs: Ws(), h: {Nv.Wds.length(gs) == n : Nat}) -> {Take(n, List.append(&2, Nt.Wd, gs, xs)) == gs : Ws()}:
  match n gs:
    case 0n Nil{}:
      {==}
    case 0n Con{+w, +r}:
      K.ff({Nil{} == Con{w, r} : Ws()}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+Nv.Wds.length(r), 0n, h))
    case 1n+(+p) Nil{}:
      K.ff({Take(1n+p, xs) == Nil{} : Ws()}, Equal.cong(Nat, Bool, x => Bool.not(Nat.is_eq(x, 0n)), 0n, 1n+p, h))
    case 1n+(+p) Con{+w, +r}:
      Equal.cong(Ws(), Ws(), z => Con{w, z}, Take(p, List.append(&2, Nt.Wd, r, xs)), r, take.is(p, r, xs, Equal.cong(Nat, Nat, x => S.Before(x), 1n+Nv.Wds.length(r), 1n+p, h)))

# the first eight registers
def Res.cut(r: Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, Nt.State{m, gs, pg, max, oks}}:
      Nt.Res.ret{w, Nt.State{m, Take(8n, gs), pg, max, oks}}
    case +r0:
      r0

def cut.wide(r: Nt.Res, +xs: Ws(), h: Fit(r)) -> {Res.cut(Lr.Res.wide(r, xs)) == r : Nt.Res}:
  match r h:
    case Nt.Res.ret{+w, Nt.State{+m, +gs, +pg, +max, +oks}} h0:
      Equal.cong(Ws(), Nt.Res, z => Nt.Res.ret{w, Nt.State{m, z, pg, max, oks}}, Take(8n, List.append(&2, Nt.Wd, gs, xs)), gs, take.is(8n, gs, xs, h0))
    case Nt.Res.trap{} _:
      {==}
    case Nt.Res.wrong{} _:
      {==}
    case Nt.Res.more{} _:
      {==}

def more.wide(r: Nt.Res, -xs: Ws()) -> {Ck.Is.more(Lr.Res.wide(r, xs)) == Ck.Is.more(r) : Bool}:
  match r:
    case Nt.Res.ret{_, _}:
      {==}
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def same.refl(r: Nt.Res, no: {Ck.Is.more(r) == False{} : Bool}) -> {Sm.Same(r, r) == True{} : Bool}:
  match r:
    case Nt.Res.ret{+w, +t}:
      Sm.same.ret(w, t)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      K.ft({Sm.Same(Nt.Res.more{}, Nt.Res.more{}) == True{} : Bool}, no)

def bool.same(a: Bool, b: Bool, f: {b == True{} : Bool} -> {a == True{} : Bool}, g: {a == True{} : Bool} -> {b == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, g({==}))
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, f({==}))

def same.wide(+a: Nt.Res, +r: Nt.Res, +xs: Ws(), +ha: Fit(a), +hr: Fit(r), +no: {Ck.Is.more(r) == False{} : Bool}) -> {Sm.Same(Lr.Res.wide(a, xs), Lr.Res.wide(r, xs)) == Sm.Same(a, r) : Bool}:
  +a2 = Lr.Res.wide(a, xs)
  +r2 = Lr.Res.wide(r, xs)
  bool.same(Sm.Same(a2, r2), Sm.Same(a, r),
    +e => (%Equal.sym(Nt.Res, a, r, Sm.same.eq(a, r, e)) : {Sm.Same(Lr.Res.wide(_, xs), r2) == True{} : Bool}; same.refl(r2, Equal.trans(Bool, Ck.Is.more(r2), Ck.Is.more(r), False{}, more.wide(r, xs), no))),
    +e => (%Equal.sym(Nt.Res, a, r, Equal.trans(Nt.Res, a, Res.cut(a2), r, Equal.sym(Nt.Res, Res.cut(a2), a, cut.wide(a, xs, ha)), Equal.trans(Nt.Res, Res.cut(a2), Res.cut(r2), r, Equal.cong(Nt.Res, Nt.Res, z => Res.cut(z), a2, r2, Sm.same.eq(a2, r2, e)), cut.wide(r, xs, hr)))) : {Sm.Same(_, r) == True{} : Bool};
      same.refl(r, no)))

def or.no(a: Bool, +b: Bool, h: {(a || b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def meet.same(c: Bool, +r: Nt.Res, +xs: Ws(), h: Fit(r)) -> Lr.Wide(Bool.pick(Nt.Res, c, Lr.Res.wide(r, xs), Nt.Res.wrong{}), Bool.pick(Nt.Res, c, r, Nt.Res.wrong{}), xs):
  match c:
    case True{}:
      self(r, xs, h)
    case False{}:
      {==}

def meet.if(b: Bool, +a: Nt.Res, +r: Nt.Res, +xs: Ws(), +ha: Fit(a), +hr: Fit(r), e: {(Ck.Is.more(a) || Ck.Is.more(r)) == b : Bool}) ->
  Lr.Wide(Bool.pick(Nt.Res, b, Nt.Res.more{}, Bool.pick(Nt.Res, Sm.Same(Lr.Res.wide(a, xs), Lr.Res.wide(r, xs)), Lr.Res.wide(r, xs), Nt.Res.wrong{})), Bool.pick(Nt.Res, b, Nt.Res.more{}, Bool.pick(Nt.Res, Sm.Same(a, r), r, Nt.Res.wrong{})), xs):
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, Sm.Same(Lr.Res.wide(a, xs), Lr.Res.wide(r, xs)), Sm.Same(a, r), same.wide(a, r, xs, ha, hr, or.no(Ck.Is.more(a), Ck.Is.more(r), e))) : Lr.Wide(Bool.pick(Nt.Res, _, Lr.Res.wide(r, xs), Nt.Res.wrong{}), Bool.pick(Nt.Res, Sm.Same(a, r), r, Nt.Res.wrong{}), xs)
      meet.same(Sm.Same(a, r), r, xs, hr)

def meet(+a: Nt.Res, +r: Nt.Res, +a2: Nt.Res, +r2: Nt.Res, +xs: Ws(), +h1: Lr.Wide(a2, a, xs), +h2: Lr.Wide(r2, r, xs)) -> Lr.Wide(Ck.Meet(a2, r2), Ck.Meet(a, r), xs):
  %Equal.sym(Nt.Res, a2, Lr.Res.wide(a, xs), Lr.wide.eq(a2, a, xs, h1)) : Lr.Wide(Ck.Meet(_, r2), Ck.Meet(a, r), xs)
  %Equal.sym(Nt.Res, r2, Lr.Res.wide(r, xs), Lr.wide.eq(r2, r, xs, h2)) : Lr.Wide(Ck.Meet(Lr.Res.wide(a, xs), _), Ck.Meet(a, r), xs)
  +b2 = {Bool.pick(Nt.Res, Sm.Same(Lr.Res.wide(a, xs), Lr.Res.wide(r, xs)), Lr.Res.wide(r, xs), Nt.Res.wrong{}) : Nt.Res}
  %Equal.sym(Bool, Ck.Is.more(Lr.Res.wide(a, xs)), Ck.Is.more(a), more.wide(a, xs)) : Lr.Wide(Bool.pick(Nt.Res, _ || Ck.Is.more(Lr.Res.wide(r, xs)), Nt.Res.more{}, b2), Ck.Meet(a, r), xs)
  %Equal.sym(Bool, Ck.Is.more(Lr.Res.wide(r, xs)), Ck.Is.more(r), more.wide(r, xs)) : Lr.Wide(Bool.pick(Nt.Res, Ck.Is.more(a) || _, Nt.Res.more{}, b2), Ck.Meet(a, r), xs)
  meet.if(Ck.Is.more(a) || Ck.Is.more(r), a, r, xs, fit(a2, a, xs, h1), fit(r2, r, xs, h2), {==})

def mark.ok(b: Bool, -x: Nt.Res, -y: Nt.Res, +xs: Ws(), h: Lr.Wide(x, y, xs)) -> Lr.Wide(Bool.pick(Nt.Res, b, x, Nt.Res.wrong{}), Bool.pick(Nt.Res, b, y, Nt.Res.wrong{}), xs):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def mark.run(e: Maybe<&2, Bm.Entry>, -e2: Maybe<&2, Bm.Entry>, +ps: List<&2, Sp.Spot>, -ps2: List<&2, Sp.Spot>, +o: Ck.Rule, +all: Nt.Res, +all2: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +xs: Ws(), g: Grow(e, e2, ps, ps2, xs),
  h1: Lr.Wide(all2, all, xs), h2: @+ws: List<&2, Nt.Wd> -> @+t: Nt.State -> @+l: Lr.Eight(t) -> Lr.Wide(go2(ws)(Lr.State.wide(t, xs)), go(ws)(t), xs)) -> Lr.Wide(Ck.Mark.run(e2, Ck.Spots.ok(o, ps2), all2, go2), Ck.Mark.run(e, Ck.Spots.ok(o, ps), all, go), xs):
  match e g:
    case Some{Bm.Entry{+ws, +t}} Tuple{e1, Tuple{e3, +l}}:
      %Equal.sym(Maybe<&2, Bm.Entry>, e2, Some{Bm.Entry{ws, Lr.State.wide(t, xs)}}, e1) : Lr.Wide(Ck.Mark.run(_, Ck.Spots.ok(o, ps2), all2, go2), Ck.Mark.run(Some{Bm.Entry{ws, t}}, Ck.Spots.ok(o, ps), all, go), xs)
      %Equal.sym(List<&2, Sp.Spot>, ps2, ps, e3) : Lr.Wide(Ck.Mark.run(Some{Bm.Entry{ws, Lr.State.wide(t, xs)}}, Ck.Spots.ok(o, _), all2, go2), Ck.Mark.run(Some{Bm.Entry{ws, t}}, Ck.Spots.ok(o, ps), all, go), xs)
      mark.ok(Ck.Spots.ok(o, ps), Ck.Meet(all2, go2(ws)(Lr.State.wide(t, xs))), Ck.Meet(all, go(ws)(t)), xs, meet(all, go(ws)(t), all2, go2(ws)(Lr.State.wide(t, xs)), xs, h1, h2(ws)(t)(l)))
    case None{} e1:
      %Equal.sym(Maybe<&2, Bm.Entry>, e2, None{}, e1) : Lr.Wide(Ck.Mark.run(_, Ck.Spots.ok(o, ps2), all2, go2), Nt.Res.wrong{}, xs)
      {==}

def wide.if(b: Bool, +o: Ck.Rule, +f: Nt.Fn, +e: {Ck.Marked(o, f) == b : Bool}, +ws: Ws(), +s: Nt.State, +all: Nt.Res, +all2: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +xs: Ws(), +l: Lr.Eight(s),
  h1: Lr.Wide(all2, all, xs), h2: @+ws: List<&2, Nt.Wd> -> @+t: Nt.State -> @+l: Lr.Eight(t) -> Lr.Wide(go2(ws)(Lr.State.wide(t, xs)), go(ws)(t), xs)) -> Lr.Wide(Ck.Call.if(b, o, f, ws, Lr.State.wide(s, xs), all2, go2), Ck.Call.if(b, o, f, ws, s, all, go), xs):
  match b:
    case True{}:
      mark.run(Bm.Fn.entry(f, ws, s), Bm.Fn.entry(f, ws, Lr.State.wide(s, xs)), Bm.Fn.writes(f, ws, s), Bm.Fn.writes(f, ws, Lr.State.wide(s, xs)), o, all, all2, go, go2, xs, grow(f, ws, s, xs, l, Bp.bulk.of(o, f, e)), h1, h2)
    case False{}:
      h2(ws)(s)(l)

# LEMMA
def wide(+o: Ck.Rule, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +all: Nt.Res, +all2: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +xs: Ws(), +l: Lr.Eight(s),
  h1: Lr.Wide(all2, all, xs), h2: @+ws: List<&2, Nt.Wd> -> @+t: Nt.State -> @+l: Lr.Eight(t) -> Lr.Wide(go2(ws)(Lr.State.wide(t, xs)), go(ws)(t), xs)) -> Lr.Wide(Ck.Call.run(o, f, ws, Lr.State.wide(s, xs), all2, go2), Ck.Call.run(o, f, ws, s, all, go), xs):
  wide.if(Ck.Marked(o, f), o, f, {==}, ws, s, all, all2, go, go2, xs, l, h1, h2)
