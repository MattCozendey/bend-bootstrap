# A mark leaves alone each word that it may not write
# ===================================================
#
# FACT kept: a word that is in none of the places Fn.writes of ./bulk_mark.bend is after the mark what it was.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_mem.bend as M
import ./gc_copy.bend as Cp
import ./gc_move.bend as Mv
import ./scan_steps.bend as S
import ./scan_code.bend as Sc
import ./lane_slide.bend as Ls
import ./bulk_mark.bend as Bm
import ../../Native/proofs/checked.bend as Ck
import ./bulk_mark_is.bend as Bi

# y is not one of the places from a to b
def Off(+y: Nat, +a: Nat, +b: Nat) -> Data:
  Sp.Alt(Sp.Le(1n+y, a), Sp.Le(b, y))

def ne(+a: Nat, +y: Nat, +lo: Nat, +hi: Nat, l: Sp.Le(lo, a), h: Sp.Le(1n+a, hi), o: Off(y, lo, hi)) -> {Nat.is_eq(a, y) == False{} : Bool}:
  match o:
    case Inl{e}:
      M.ne.gt(a, y, K.le.trans(1n+y, lo, a, e, l))
    case Inr{e}:
      M.ne.lt(a, y, K.le.trans(1n+a, hi, y, h, e))

def first(-x: Nt.Wd, -y: Nt.Wd, h: {[x] == [y] : S.Ws()}) -> {x == y : Nt.Wd}:
  Equal.cong(S.Ws(), Nt.Wd, w => Nt.Mem.get(w, 0n), [x], [y], h)

def len.words(k: Nat, +m: S.Ws(), +a: Nat) -> {M.len(Hp.Mem.words(k, m, a)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, M.len(Hp.Mem.words(p, m, 1n+a)), p, len.words(p, m, 1n+a))

def copied(+k: Nat, +m: S.Ws(), +b: Nat, +top: Nat, +y: Nat, o: Off(y, top, Nat.add(k, top))) -> {Nt.Mem.get(Cp.Copied(k, m, b, top), y) == Nt.Mem.get(m, y) : Nt.Wd}:
  match o:
    case Inl{e}:
      M.get.low(Hp.Mem.words(k, m, b), m, top, y, e)
    case Inr{e}:
      first(Nt.Mem.get(Cp.Copied(k, m, b, top), y), Nt.Mem.get(m, y), M.put.high(Hp.Mem.words(k, m, b), 1n, m, top, y, (%Equal.sym(Nat, M.len(Hp.Mem.words(k, m, b)), k, len.words(k, m, b)) : Sp.Le(Nat.add(_, top), y); e)))

def moved(+k: Nat, +m: S.Ws(), +b: Nat, +top: Nat, +y: Nat, n: {Nat.is_eq(b, y) == False{} : Bool}, o: Off(y, top, Nat.add(k, top))) -> {Nt.Mem.get(Mv.Mem.moved(k, m, b, top), y) == Nt.Mem.get(m, y) : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(Mv.Mem.moved(k, m, b, top), y), Nt.Mem.get(Cp.Copied(k, m, b, top), y), Nt.Mem.get(m, y), M.get.other(Cp.Copied(k, m, b, top), b, y, Nt.Wd.fwd{top}, n), copied(k, m, b, top, y, o))

# Rt.scan
# -------

def within(+t: Nt.Cell, +b: Nat, +ws: S.Ws(), +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, h: S.Cell(t, b, ws, top, lo, hi, end)) -> Sp.And(Sp.Le(lo, b), Sp.Le(1n+b, hi)):
  (a, _) = h
  a

def cell.top(+t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, h: S.Cell(t, b, ws, top, lo, hi, end)) ->
  Sp.Le(top, Bm.Pass.top(S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1))):
  match h:
    case Tuple{Tuple{+lb, +hb}, Inl{Tuple{+c, Tuple{+e, _}}}}:
      %Equal.sym(Nt.Wd, Nt.Mem.get(ws, b), Nt.Wd.fwd{c}, e) : Sp.Le(top, Bm.Pass.top(S.Moved(_, t, d, o, b, ws, a, top, x1)))
      K.le.refl(top)
    case Tuple{Tuple{+lb, +hb}, Inr{Tuple{+k, Tuple{Tuple{+n, +z}, Tuple{+k1, Tuple{_, Tuple{_, +room}}}}}}}:
      %Equal.sym(S.Pass, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1), S.Grown(Nt.Op.size.of(t, Nt.Mem.get(ws, b)), t, d, o, b, ws, a, top, x1), Sc.moved.new(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1, n)) : Sp.Le(top, Bm.Pass.top(_))
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(ws, b)), Some{Nt.Wd.num{k}}, z) : Sp.Le(top, Bm.Pass.top(S.Grown(_, t, d, o, b, ws, a, top, x1)))
      K.le.right(k, top)

def at.top(+w: Nt.Wd, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, h: S.Word.fine(w, ws, top, lo, hi, end)) -> Sp.Le(top, Bm.Pass.top(S.Pass.at(w, ws, a, top, x1, lo, hi))):
  match h:
    case Inl{e}:
      %Equal.sym(S.Pass, S.Pass.at(w, ws, a, top, x1, lo, hi), S.Pass{ws, top, x1, False{}}, Sc.at.plain(w, ws, a, top, x1, lo, hi, e)) : Sp.Le(top, Bm.Pass.top(_))
      K.le.refl(top)
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, Inl{Tuple{_, +f}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, e) : Sp.Le(top, Bm.Pass.top(S.Pass.at(_, ws, a, top, x1, lo, hi)))
      %Equal.sym(S.Pass, S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x1, lo, hi), S.Pass{ws, top, x1, False{}}, Sc.at.past(t, d, b, o, ws, a, top, x1, lo, hi, f)) : Sp.Le(top, Bm.Pass.top(_))
      K.le.refl(top)
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, Inr{+c}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, e) : Sp.Le(top, Bm.Pass.top(S.Pass.at(_, ws, a, top, x1, lo, hi)))
      +l = K.p2.fst(Sp.Le(lo, b), Sp.Le(1n+b, hi), within(t, b, ws, top, lo, hi, end, c))
      +g = K.p2.snd(Sp.Le(lo, b), Sp.Le(1n+b, hi), within(t, b, ws, top, lo, hi, end, c))
      %Equal.sym(S.Pass, S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x1, lo, hi), S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1), Sc.at.in(t, d, b, o, ws, a, top, x1, lo, hi, l, g)) : Sp.Le(top, Bm.Pass.top(_))
      cell.top(t, d, b, o, ws, a, top, x1, lo, hi, end, c)

def step.top(s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, f: S.Pass.fine(s, lo, hi, end)) -> Sp.Le(Bm.Pass.top(s), Bm.Pass.top(S.Pass.step(s, lo, hi))):
  match s:
    case S.Pass{+ws, +top, +x, True{}}:
      at.top(Nt.Mem.get(ws, S.Before(top)), ws, S.Before(top), top, x, lo, hi, end, f)
    case S.Pass{+ws, +top, +x, False{}}:
      at.top(Nt.Mem.get(ws, x), ws, x, top, 1n+x, lo, hi, end, f)

def steps.top.if(b: Bool, +n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, f: S.If(b, Sp.And(S.Pass.fine(s, lo, hi, end), S.Fine(n, S.Pass.step(s, lo, hi), lo, hi, end))),
  ih: S.Fine(n, S.Pass.step(s, lo, hi), lo, hi, end) -> Sp.Le(Bm.Pass.top(S.Pass.step(s, lo, hi)), Bm.Pass.top(S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi)))) -> Sp.Le(Bm.Pass.top(s), Bm.Pass.top(Bool.pick(S.Pass, b, S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi), s))):
  match b f:
    case True{} Tuple{+f1, +f2}:
      K.le.trans(Bm.Pass.top(s), Bm.Pass.top(S.Pass.step(s, lo, hi)), Bm.Pass.top(S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi)), step.top(s, lo, hi, end, f1), ih(f2))
    case False{} _:
      K.le.refl(Bm.Pass.top(s))

# LEMMA: the old space does not get shorter
def steps.top(n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, f: S.Fine(n, s, lo, hi, end)) -> Sp.Le(Bm.Pass.top(s), Bm.Pass.top(S.Pass.steps(n, s, lo, hi))):
  match n:
    case 0n:
      K.le.refl(Bm.Pass.top(s))
    case 1n+(+p):
      steps.top.if(S.Pass.more(s), p, s, lo, hi, end, f, g => steps.top(p, S.Pass.step(s, lo, hi), lo, hi, end, g))

def cell.low(+t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +te: Sp.Le(top, end), h: S.Cell(t, b, ws, top, lo, hi, end)) ->
  Sp.Le(Bm.Pass.top(S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1)), end):
  match h:
    case Tuple{Tuple{+lb, +hb}, Inl{Tuple{+c, Tuple{+e, _}}}}:
      %Equal.sym(Nt.Wd, Nt.Mem.get(ws, b), Nt.Wd.fwd{c}, e) : Sp.Le(Bm.Pass.top(S.Moved(_, t, d, o, b, ws, a, top, x1)), end)
      te
    case Tuple{Tuple{+lb, +hb}, Inr{Tuple{+k, Tuple{Tuple{+n, +z}, Tuple{+k1, Tuple{_, Tuple{_, +room}}}}}}}:
      %Equal.sym(S.Pass, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1), S.Grown(Nt.Op.size.of(t, Nt.Mem.get(ws, b)), t, d, o, b, ws, a, top, x1), Sc.moved.new(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1, n)) : Sp.Le(Bm.Pass.top(_), end)
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(ws, b)), Some{Nt.Wd.num{k}}, z) : Sp.Le(Bm.Pass.top(S.Grown(_, t, d, o, b, ws, a, top, x1)), end)
      room

def at.low(+w: Nt.Wd, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +te: Sp.Le(top, end), h: S.Word.fine(w, ws, top, lo, hi, end)) -> Sp.Le(Bm.Pass.top(S.Pass.at(w, ws, a, top, x1, lo, hi)), end):
  match h:
    case Inl{e}:
      %Equal.sym(S.Pass, S.Pass.at(w, ws, a, top, x1, lo, hi), S.Pass{ws, top, x1, False{}}, Sc.at.plain(w, ws, a, top, x1, lo, hi, e)) : Sp.Le(Bm.Pass.top(_), end)
      te
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, Inl{Tuple{_, +f}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, e) : Sp.Le(Bm.Pass.top(S.Pass.at(_, ws, a, top, x1, lo, hi)), end)
      %Equal.sym(S.Pass, S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x1, lo, hi), S.Pass{ws, top, x1, False{}}, Sc.at.past(t, d, b, o, ws, a, top, x1, lo, hi, f)) : Sp.Le(Bm.Pass.top(_), end)
      te
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, Inr{+c}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, e) : Sp.Le(Bm.Pass.top(S.Pass.at(_, ws, a, top, x1, lo, hi)), end)
      +l = K.p2.fst(Sp.Le(lo, b), Sp.Le(1n+b, hi), within(t, b, ws, top, lo, hi, end, c))
      +g = K.p2.snd(Sp.Le(lo, b), Sp.Le(1n+b, hi), within(t, b, ws, top, lo, hi, end, c))
      %Equal.sym(S.Pass, S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x1, lo, hi), S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1), Sc.at.in(t, d, b, o, ws, a, top, x1, lo, hi, l, g)) : Sp.Le(Bm.Pass.top(_), end)
      cell.low(t, d, b, o, ws, a, top, x1, lo, hi, end, te, c)

def step.low(s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, te: Sp.Le(Bm.Pass.top(s), end), f: S.Pass.fine(s, lo, hi, end)) -> Sp.Le(Bm.Pass.top(S.Pass.step(s, lo, hi)), end):
  match s te:
    case S.Pass{+ws, +top, +x, True{}} t0:
      at.low(Nt.Mem.get(ws, S.Before(top)), ws, S.Before(top), top, x, lo, hi, end, t0, f)
    case S.Pass{+ws, +top, +x, False{}} t0:
      at.low(Nt.Mem.get(ws, x), ws, x, top, 1n+x, lo, hi, end, t0, f)

def steps.low.if(b: Bool, +n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, te: Sp.Le(Bm.Pass.top(s), end), f: S.If(b, Sp.And(S.Pass.fine(s, lo, hi, end), S.Fine(n, S.Pass.step(s, lo, hi), lo, hi, end))),
  ih: Sp.Le(Bm.Pass.top(S.Pass.step(s, lo, hi)), end) -> S.Fine(n, S.Pass.step(s, lo, hi), lo, hi, end) -> Sp.Le(Bm.Pass.top(S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi)), end)) -> Sp.Le(Bm.Pass.top(Bool.pick(S.Pass, b, S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi), s)), end):
  match b te f:
    case True{} t0 Tuple{f1, f2}:
      ih(step.low(s, lo, hi, end, t0, f1))(f2)
    case False{} t0 _:
      t0

# LEMMA: the old space ends in the memory
def steps.low(n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, te: Sp.Le(Bm.Pass.top(s), end), f: S.Fine(n, s, lo, hi, end)) -> Sp.Le(Bm.Pass.top(S.Pass.steps(n, s, lo, hi)), end):
  match n:
    case 0n:
      te
    case 1n+(+p):
      steps.low.if(S.Pass.more(s), p, s, lo, hi, end, te, f, t => g => steps.low(p, S.Pass.step(s, lo, hi), lo, hi, end, t, g))

def cell.cap(+t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +cap: Nat, h: S.Cell(t, b, ws, top, lo, hi, end), g: Sp.Le(Bm.Pass.top(S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1)), cap)) -> S.Cell(t, b, ws, top, lo, hi, cap):
  match h g:
    case Tuple{+u, Inl{+c}} _:
      (u, Inl{c})
    case Tuple{+u, Inr{Tuple{+k, Tuple{Tuple{+n, +z}, Tuple{+k1, Tuple{+k2, Tuple{+k3, _}}}}}}} +g0:
      +m1 = {(%Sc.moved.new(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1, n) : Sp.Le(Bm.Pass.top(_), cap); g0) : Sp.Le(Bm.Pass.top(S.Grown(Nt.Op.size.of(t, Nt.Mem.get(ws, b)), t, d, o, b, ws, a, top, x1)), cap)}
      (u, Inr{(k, ((n, z), (k1, (k2, (k3, (%z : Sp.Le(Bm.Pass.top(S.Grown(_, t, d, o, b, ws, a, top, x1)), cap); m1))))))})

def at.cap(+w: Nt.Wd, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +end: Nat, +cap: Nat, h: S.Word.fine(w, ws, top, lo, hi, end), g: Sp.Le(Bm.Pass.top(S.Pass.at(w, ws, a, top, x1, lo, hi)), cap)) -> S.Word.fine(w, ws, top, lo, hi, cap):
  match h g:
    case Inl{+e} _:
      Inl{e}
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, Inl{+f}}}}}}} _:
      Inr{(t, (d, (b, (o, (e, Inl{f})))))}
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, Inr{+c}}}}}}} +g0:
      +l = K.p2.fst(Sp.Le(lo, b), Sp.Le(1n+b, hi), within(t, b, ws, top, lo, hi, end, c))
      +r = K.p2.snd(Sp.Le(lo, b), Sp.Le(1n+b, hi), within(t, b, ws, top, lo, hi, end, c))
      +g1 = {(%e : Sp.Le(Bm.Pass.top(S.Pass.at(_, ws, a, top, x1, lo, hi)), cap); g0) : Sp.Le(Bm.Pass.top(S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x1, lo, hi)), cap)}
      Inr{(t, (d, (b, (o, (e, Inr{cell.cap(t, d, b, o, ws, a, top, x1, lo, hi, end, cap, c, (%Sc.at.in(t, d, b, o, ws, a, top, x1, lo, hi, l, r) : Sp.Le(Bm.Pass.top(_), cap); g1))})))))}

def step.cap(s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +cap: Nat, f: S.Pass.fine(s, lo, hi, end), g: Sp.Le(Bm.Pass.top(S.Pass.step(s, lo, hi)), cap)) -> S.Pass.fine(s, lo, hi, cap):
  match s f g:
    case S.Pass{+ws, +top, +x, True{}} f0 g0:
      at.cap(Nt.Mem.get(ws, S.Before(top)), ws, S.Before(top), top, x, lo, hi, end, cap, f0, g0)
    case S.Pass{+ws, +top, +x, False{}} f0 g0:
      at.cap(Nt.Mem.get(ws, x), ws, x, top, 1n+x, lo, hi, end, cap, f0, g0)

def steps.cap.if(b: Bool, +n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +cap: Nat, f: S.If(b, Sp.And(S.Pass.fine(s, lo, hi, end), S.Fine(n, S.Pass.step(s, lo, hi), lo, hi, end))), g: Sp.Le(Bm.Pass.top(Bool.pick(S.Pass, b, S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi), s)), cap),
  ih: S.Fine(n, S.Pass.step(s, lo, hi), lo, hi, end) -> Sp.Le(Bm.Pass.top(S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi)), cap) -> S.Fine(n, S.Pass.step(s, lo, hi), lo, hi, cap)) -> S.If(b, Sp.And(S.Pass.fine(s, lo, hi, cap), S.Fine(n, S.Pass.step(s, lo, hi), lo, hi, cap))):
  match b f g:
    case True{} Tuple{+f1, +f2} +g0:
      +u = S.Pass.step(s, lo, hi)
      (step.cap(s, lo, hi, end, cap, f1, K.le.trans(Bm.Pass.top(u), Bm.Pass.top(S.Pass.steps(n, u, lo, hi)), cap, steps.top(n, u, lo, hi, end, f2), g0)), ih(f2)(g0))
    case False{} _ _:
      Unit{}

# LEMMA: a scan asks for no more room than the old space that it leaves
def steps.cap(n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +cap: Nat, f: S.Fine(n, s, lo, hi, end), g: Sp.Le(Bm.Pass.top(S.Pass.steps(n, s, lo, hi)), cap)) -> S.Fine(n, s, lo, hi, cap):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      steps.cap.if(S.Pass.more(s), p, s, lo, hi, end, cap, f, g, f1 => g1 => steps.cap(p, S.Pass.step(s, lo, hi), lo, hi, end, cap, f1, g1))

def Last(b: Bool, +x0: Nat, +top: Nat) -> Data:
  S.If(b, Sp.Le(1n+x0, top))

# where a scan from x0 is, in a memory of end words
def At(s: S.Pass, +x0: Nat, +end: Nat) -> Data:
  match s:
    case S.Pass{_, +top, +x, +last}:
      Sp.And(Sp.And(Sp.Le(x0, x), Sp.Le(x0, top)), Sp.And(Sp.Le(top, end), Last(last, x0, top)))

def Good(+s: S.Pass, +ws: S.Ws(), +x0: Nat, +end: Nat, +y: Nat) -> Data:
  Sp.And(At(s, x0, end), {Nt.Mem.get(S.Pass.words(s), y) == Nt.Mem.get(ws, y) : Nt.Wd})

# the same, when the old space stays below end
def Give(+s: S.Pass, +ws: S.Ws(), +x0: Nat, +end: Nat, +y: Nat) -> Type:
  @+room: Sp.Le(Bm.Pass.top(s), end) -> Good(s, ws, x0, end, y)

# a step at the word a
def Place(+a: Nat, +top: Nat, +x1: Nat, +x0: Nat, +end: Nat) -> Data:
  Sp.And(Sp.And(Sp.Le(x0, a), Sp.Le(1n+a, end)), Sp.And(Sp.Le(x0, x1), Sp.And(Sp.Le(x0, top), Sp.Le(top, end))))

def Outs(+y: Nat, +lo: Nat, +hi: Nat, +x0: Nat, +end: Nat) -> Data:
  Sp.And(Off(y, lo, hi), Off(y, x0, end))

def off.in(+y: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, l: Sp.Le(a, c), h: Sp.Le(d, b), o: Off(y, a, b)) -> Off(y, c, d):
  match o:
    case Inl{e}:
      Inl{K.le.trans(1n+y, a, c, e, l)}
    case Inr{e}:
      Inr{K.le.trans(d, b, y, h, e)}

def more(k: Nat, +n: Nat, h: Sp.Le(1n, k)) -> Sp.Le(1n+n, Nat.add(k, n)):
  match k:
    case 0n:
      K.ff({Nat.is_le(1n+n, n) == True{} : Bool}, h)
    case 1n+(+p):
      K.le.right(p, n)

def set.a(+ws: S.Ws(), +a: Nat, +w: Nt.Wd, +y: Nat, +x0: Nat, +end: Nat, l: Sp.Le(x0, a), h: Sp.Le(1n+a, end), o: Off(y, x0, end)) -> {Nt.Mem.get(Nt.Wds.set(ws, a, w), y) == Nt.Mem.get(ws, y) : Nt.Wd}:
  M.get.other(ws, a, y, w, ne(a, y, x0, end, l, h, o))

def grown(+k: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +x0: Nat, +end: Nat, +y: Nat, p: Place(a, top, x1, x0, end), out: Outs(y, lo, hi, x0, end),
  +lb: Sp.Le(lo, b), +hb: Sp.Le(1n+b, hi), +k1: Sp.Le(1n, k)) -> Give(S.Grown(Some{Nt.Wd.num{k}}, t, d, o, b, ws, a, top, x1), ws, x0, end, y):
  ((+la, +ha), (+lx, (+lt, +ht))) = p
  (+o1, +o2) = out
  +m = Mv.Mem.moved(k, ws, b, top)
  +room => (((lx, K.le.trans(x0, top, Nat.add(k, top), lt, K.le.right(k, top))), (room, K.le.trans(1n+x0, 1n+top, Nat.add(k, top), lt, more(k, top, k1)))),
    Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, a, Nt.Wd.ptr{t, d, top, o}), y), Nt.Mem.get(m, y), Nt.Mem.get(ws, y), set.a(m, a, Nt.Wd.ptr{t, d, top, o}, y, x0, end, la, ha, o2), moved(k, ws, b, top, y, ne(b, y, lo, hi, lb, hb, o1), off.in(y, x0, end, top, Nat.add(k, top), lt, room, o2))))

def stay(+ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +x0: Nat, +end: Nat, +y: Nat, p: Place(a, top, x1, x0, end)) -> Give(S.Pass{ws, top, x1, False{}}, ws, x0, end, y):
  (_, (+lx, (+lt, +ht))) = p
  _ => (((lx, lt), (ht, Unit{})), {==})

def forward(+ws: S.Ws(), +a: Nat, +w: Nt.Wd, +top: Nat, +x1: Nat, +x0: Nat, +end: Nat, +y: Nat, p: Place(a, top, x1, x0, end), o: Off(y, x0, end)) -> Give(S.Pass{Nt.Wds.set(ws, a, w), top, x1, False{}}, ws, x0, end, y):
  ((+la, +ha), (+lx, (+lt, +ht))) = p
  _ => (((lx, lt), (ht, Unit{})), set.a(ws, a, w, y, x0, end, la, ha, o))

def cell(+t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +x0: Nat, +end: Nat, +y: Nat, +p: Place(a, top, x1, x0, end), +out: Outs(y, lo, hi, x0, end), +cap: Nat, h: S.Cell(t, b, ws, top, lo, hi, cap)) ->
  Give(S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1), ws, x0, end, y):
  match h:
    case Tuple{Tuple{+lb, +hb}, Inl{Tuple{+c, Tuple{+e, _}}}}:
      %Equal.sym(Nt.Wd, Nt.Mem.get(ws, b), Nt.Wd.fwd{c}, e) : Give(S.Moved(_, t, d, o, b, ws, a, top, x1), ws, x0, end, y)
      forward(ws, a, Nt.Wd.ptr{t, d, c, o}, top, x1, x0, end, y, p, K.p2.snd(Off(y, lo, hi), Off(y, x0, end), out))
    case Tuple{Tuple{+lb, +hb}, Inr{Tuple{+k, Tuple{Tuple{+n, +z}, Tuple{+k1, Tuple{_, Tuple{_, +room}}}}}}}:
      %Equal.sym(S.Pass, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1), S.Grown(Nt.Op.size.of(t, Nt.Mem.get(ws, b)), t, d, o, b, ws, a, top, x1), Sc.moved.new(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1, n)) : Give(_, ws, x0, end, y)
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(ws, b)), Some{Nt.Wd.num{k}}, z) : Give(S.Grown(_, t, d, o, b, ws, a, top, x1), ws, x0, end, y)
      grown(k, t, d, o, b, ws, a, top, x1, lo, hi, x0, end, y, p, out, lb, hb, k1)

def at(+w: Nt.Wd, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lo: Nat, +hi: Nat, +x0: Nat, +end: Nat, +y: Nat, +p: Place(a, top, x1, x0, end), +out: Outs(y, lo, hi, x0, end), +cap: Nat, h: S.Word.fine(w, ws, top, lo, hi, cap)) -> Give(S.Pass.at(w, ws, a, top, x1, lo, hi), ws, x0, end, y):
  match h:
    case Inl{e}:
      %Equal.sym(S.Pass, S.Pass.at(w, ws, a, top, x1, lo, hi), S.Pass{ws, top, x1, False{}}, Sc.at.plain(w, ws, a, top, x1, lo, hi, e)) : Give(_, ws, x0, end, y)
      stay(ws, a, top, x1, x0, end, y, p)
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, Inl{Tuple{_, +f}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, e) : Give(S.Pass.at(_, ws, a, top, x1, lo, hi), ws, x0, end, y)
      %Equal.sym(S.Pass, S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x1, lo, hi), S.Pass{ws, top, x1, False{}}, Sc.at.past(t, d, b, o, ws, a, top, x1, lo, hi, f)) : Give(_, ws, x0, end, y)
      stay(ws, a, top, x1, x0, end, y, p)
    case Inr{Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{+e, Inr{+c}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, e) : Give(S.Pass.at(_, ws, a, top, x1, lo, hi), ws, x0, end, y)
      +l = K.p2.fst(Sp.Le(lo, b), Sp.Le(1n+b, hi), within(t, b, ws, top, lo, hi, cap, c))
      +g = K.p2.snd(Sp.Le(lo, b), Sp.Le(1n+b, hi), within(t, b, ws, top, lo, hi, cap, c))
      %Equal.sym(S.Pass, S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x1, lo, hi), S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x1), Sc.at.in(t, d, b, o, ws, a, top, x1, lo, hi, l, g)) : Give(_, ws, x0, end, y)
      cell(t, d, b, o, ws, a, top, x1, lo, hi, x0, end, y, p, out, cap, c)

# the last word of the old space
def before(top: Nat, +x0: Nat, +end: Nat, h: Sp.Le(1n+x0, top), g: Sp.Le(top, end)) -> Sp.And(Sp.Le(x0, S.Before(top)), Sp.Le(1n+S.Before(top), end)):
  match top:
    case 0n:
      K.ff(Sp.And(Sp.Le(x0, 0n), Sp.Le(1n, end)), h)
    case 1n+_:
      (h, g)

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def step(s: S.Pass, +lo: Nat, +hi: Nat, +x0: Nat, +end: Nat, +y: Nat, +out: Outs(y, lo, hi, x0, end), a: At(s, x0, end), m: Yes(S.Pass.more(s)), +cap: Nat, f: S.Pass.fine(s, lo, hi, cap)) -> Give(S.Pass.step(s, lo, hi), S.Pass.words(s), x0, end, y):
  match s a:
    case S.Pass{+ws, +top, +x, True{}} Tuple{Tuple{+lx, +lt}, Tuple{+ht, +l}}:
      at(Nt.Mem.get(ws, S.Before(top)), ws, S.Before(top), top, x, lo, hi, x0, end, y, (before(top, x0, end, l, ht), (lx, (lt, ht))), out, cap, f)
    case S.Pass{+ws, +top, +x, False{}} Tuple{Tuple{+lx, +lt}, Tuple{+ht, _}}:
      at(Nt.Mem.get(ws, x), ws, x, top, 1n+x, lo, hi, x0, end, y, ((lx, K.le.trans(1n+x, top, end, M.lt.to(x, top, m), ht)), (K.le.succ(x0, x, lx), (lt, ht))), out, cap, f)

def steps.if(b: Bool, +n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +x0: Nat, +end: Nat, +y: Nat, +out: Outs(y, lo, hi, x0, end), +a: At(s, x0, end), +m: {S.Pass.more(s) == b : Bool}, +cap: Nat, f: S.If(b, Sp.And(S.Pass.fine(s, lo, hi, cap), S.Fine(n, S.Pass.step(s, lo, hi), lo, hi, cap))), l: Sp.Le(Bm.Pass.top(Bool.pick(S.Pass, b, S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi), s)), end),
  ih: @+c: At(S.Pass.step(s, lo, hi), x0, end) -> S.Fine(n, S.Pass.step(s, lo, hi), lo, hi, cap) -> Sp.Le(Bm.Pass.top(S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi)), end) -> {Nt.Mem.get(S.Pass.words(S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi)), y) == Nt.Mem.get(S.Pass.words(S.Pass.step(s, lo, hi)), y) : Nt.Wd}) ->
  {Nt.Mem.get(S.Pass.words(Bool.pick(S.Pass, b, S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi), s)), y) == Nt.Mem.get(S.Pass.words(s), y) : Nt.Wd}:
  match b f l:
    case True{} Tuple{+f1, +f2} +l0:
      +u = S.Pass.step(s, lo, hi)
      +g = step(s, lo, hi, x0, end, y, out, a, m, cap, f1)(K.le.trans(Bm.Pass.top(u), Bm.Pass.top(S.Pass.steps(n, u, lo, hi)), end, steps.top(n, u, lo, hi, cap, f2), l0))
      +t = S.Pass.step(s, lo, hi)
      +e = K.p2.snd(At(t, x0, end), {Nt.Mem.get(S.Pass.words(t), y) == Nt.Mem.get(S.Pass.words(s), y) : Nt.Wd}, g)
      Equal.trans(Nt.Wd, Nt.Mem.get(S.Pass.words(S.Pass.steps(n, t, lo, hi)), y), Nt.Mem.get(S.Pass.words(t), y), Nt.Mem.get(S.Pass.words(s), y), ih(K.p2.fst(At(t, x0, end), {Nt.Mem.get(S.Pass.words(t), y) == Nt.Mem.get(S.Pass.words(s), y) : Nt.Wd}, g))(f2)(l0), e)
    case False{} _ _:
      {==}

# LEMMA: the steps of a scan leave the word y alone
def steps(n: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +x0: Nat, +end: Nat, +y: Nat, +out: Outs(y, lo, hi, x0, end), +a: At(s, x0, end), +cap: Nat, f: S.Fine(n, s, lo, hi, cap), l: Sp.Le(Bm.Pass.top(S.Pass.steps(n, s, lo, hi)), end)) -> {Nt.Mem.get(S.Pass.words(S.Pass.steps(n, s, lo, hi)), y) == Nt.Mem.get(S.Pass.words(s), y) : Nt.Wd}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      steps.if(S.Pass.more(s), p, s, lo, hi, x0, end, y, out, a, {==}, cap, f, l, +c => g => l2 => steps(p, S.Pass.step(s, lo, hi), lo, hi, x0, end, y, out, c, cap, g, l2))

# Rt.slide
# --------

def down(n: Nat, +x: Nat, +to: Nat, +top: Nat, +ws: S.Ws(), +i: Nat, +j: Nat, +y: Nat, +o: Off(y, j, Nat.add(n, j))) -> {Nt.Mem.get(Bm.Down(n, x, to, top, ws, i, j), y) == Nt.Mem.get(ws, y) : Nt.Wd}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +w = Ls.Shift.word(x, to, top, Nt.Mem.get(ws, i))
      +m = Nt.Wds.set(ws, j, w)
      +e = K.add.succ(p, j)
      Equal.trans(Nt.Wd, Nt.Mem.get(Bm.Down(p, x, to, top, m, 1n+i, 1n+j), y), Nt.Mem.get(m, y), Nt.Mem.get(ws, y),
        down(p, x, to, top, m, 1n+i, 1n+j, y, off.in(y, j, 1n+Nat.add(p, j), 1n+j, Nat.add(p, 1n+j), K.le.succ(j, j, K.le.refl(j)), (%Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), e) : Sp.Le(_, 1n+Nat.add(p, j)); K.le.refl(1n+Nat.add(p, j))), o)),
        M.get.other(ws, j, y, w, ne(j, y, j, 1n+Nat.add(p, j), K.le.refl(j), K.le.right(p, j), o)))

# The two functions
# -----------------

# y is in none of the places
def Out(ps: List<&2, Sp.Spot>, +y: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +n}, r}:
      Sp.And(Off(y, a, Nat.add(n, a)), Out(r, y))

# in the state where the code goes on, the word y is v
def Kept(e: Maybe<&2, Bm.Entry>, +y: Nat, +v: Nt.Wd) -> Data:
  match e:
    case Some{Bm.Entry{_, +u}}:
      {Nt.State.get(u, y) == v : Nt.Wd}
    case None{}:
      Unit

def end.of(+a: Nat, +b: Nat, h: Sp.Le(a, b)) -> {Nat.add(Nat.sub(b, a), a) == b : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(b, a), a), Nat.add(a, Nat.sub(b, a)), b, K.add.comm(Nat.sub(b, a), a), K.le.sub(a, b, h))

def off.end(+y: Nat, +a: Nat, +b: Nat, h: Sp.Le(a, b), o: Off(y, a, Nat.add(Nat.sub(b, a), a))) -> Off(y, a, b):
  (%end.of(a, b, h) : Off(y, a, _); o)

def done(e: S.Pass, +y: Nat, +v: Nt.Wd, +m: S.Ws(), +gs: S.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, h: {Nt.Mem.get(S.Pass.words(e), y) == v : Nt.Wd}) -> Kept(Some{Bm.Scan.done(e, Nt.State{m, gs, pg, max, oks})}, y, v):
  match e:
    case S.Pass{_, _, _, _}:
      h

def scan.if(b: Bool, +m: S.Ws(), +gs: S.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +lo: Nat, +hi: Nat, +x: Nat, +top: Nat, +end: Nat, +y: Nat, +e: {Bm.Scan.right(m, lo, hi, x, top, end) == b : Bool}, o: Out([Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(Bm.Scan.top(m, lo, hi, x, top, end), x)}], y)) ->
  Kept(Bool.pick(Maybe<&2, Bm.Entry>, b, Some{Bm.Scan.done(S.Pass.steps(Bm.Many(end), S.Pass{m, top, x, False{}}, lo, hi), Nt.State{m, gs, pg, max, oks})}, None{}), y, Nt.Mem.get(m, y)):
  match b o:
    case True{} Tuple{+o1, Tuple{+o2, _}}:
      +a1 = Nat.is_le(2n, lo) && Nat.is_le(lo, hi)
      +b1 = Nat.is_le(hi, x) && Nat.is_le(x, top)
      +c1 = Bm.Steps.ok(Bm.Many(end), S.Pass{m, top, x, False{}}, lo, hi, end)
      +r = K.and.r(a1, b1 && (Nat.is_le(top, end) && c1), e)
      +lh = K.and.r(Nat.is_le(2n, lo), Nat.is_le(lo, hi), K.and.l(a1, b1 && (Nat.is_le(top, end) && c1), e))
      +xt = K.and.r(Nat.is_le(hi, x), Nat.is_le(x, top), K.and.l(b1, Nat.is_le(top, end) && c1, r))
      +q = K.and.r(b1, Nat.is_le(top, end) && c1, r)
      +te = K.and.l(Nat.is_le(top, end), c1, q)
      +s = {S.Pass{m, top, x, False{}} : S.Pass}
      +fine = K.p2.snd(Bi.No(S.Pass.more(S.Pass.steps(Bm.Many(end), s, lo, hi))), S.Fine(Bm.Many(end), s, lo, hi, end), Bi.steps.to(Bm.Many(end), s, lo, hi, end, K.and.r(Nat.is_le(top, end), c1, q)))
      +t2 = Bm.Scan.top(m, lo, hi, x, top, end)
      +up = steps.top(Bm.Many(end), s, lo, hi, end, fine)
      done(S.Pass.steps(Bm.Many(end), s, lo, hi), y, Nt.Mem.get(m, y), m, gs, pg, max, oks, steps(Bm.Many(end), s, lo, hi, x, t2, y, (off.end(y, lo, hi, lh, o1), off.end(y, x, t2, K.le.trans(x, top, t2, xt, up), o2)), ((K.le.refl(x), xt), (up, Unit{})), end, fine, K.le.refl(t2)))
    case False{} _:
      Unit{}

def slide.if(b: Bool, +m: S.Ws(), +gs: S.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +end: Nat, +y: Nat, +e: {Bm.Slide.right(m, i, j, to, top, end) == b : Bool}, +o: Out([Sp.Spot{j, Nat.sub(top, j)}], y)) ->
  Kept(Bool.pick(Maybe<&2, Bm.Entry>, b, Some{Bm.Entry{[Nt.Wd.adr{Nat.add(Nat.sub(top, i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(top, i), j)}], Nt.State{Bm.Down(Nat.sub(top, i), Nat.sub(i, j), to, top, m, i, j), gs, pg, max, oks}}}, None{}), y, Nt.Mem.get(m, y)):
  match b:
    case True{}:
      +a1 = Nat.is_le(2n, j) && Nat.is_le(j, i)
      +b1 = Nat.is_le(i, top) && Nat.is_le(top, end)
      +c1 = ((Nat.is_le(1n, to) && Nat.is_le(Nat.sub(i, j), to)) && Nat.is_le(to, top)) && Bm.Asks.ok(Nat.sub(top, i), m, i)
      +ji = K.and.r(Nat.is_le(2n, j), Nat.is_le(j, i), K.and.l(a1, b1 && c1, e))
      +it = K.and.l(Nat.is_le(i, top), Nat.is_le(top, end), K.and.l(b1, c1, K.and.r(a1, b1 && c1, e)))
      +c = Nat.sub(top, i)
      down(c, Nat.sub(i, j), to, top, m, i, j, y, off.in(y, j, top, j, Nat.add(c, j), K.le.refl(j), (%end.of(i, top, it) : Sp.Le(Nat.add(c, j), _); K.le.mono(c, j, i, ji)), off.end(y, j, top, K.le.trans(j, i, top, ji, it), K.p2.fst(Off(y, j, Nat.add(Nat.sub(top, j), j)), Unit, o))))
    case False{}:
      Unit{}

def scan.at(w: Nt.Wd, s: Nt.State, +y: Nat, o: Out(Bm.Rt.writes(11n, [w], s), y)) -> Kept(Bm.Scan.entry([w], s), y, Nt.State.get(s, y)):
  match w s o:
    case Nt.Wd.adr{+x} Nt.State{+m, +gs, +pg, +max, +oks} o0:
      scan.if(Bm.Scan.right(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), m, gs, pg, max, oks, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()), y, {==}, o0)
    case Nt.Wd.ptr{_, _, _, _} _ _:
      Unit{}
    case Nt.Wd.ctor{_} _ _:
      Unit{}
    case Nt.Wd.odd{_} _ _:
      Unit{}
    case Nt.Wd.lab{_} _ _:
      Unit{}
    case Nt.Wd.rfl{} _ _:
      Unit{}
    case Nt.Wd.opq{} _ _:
      Unit{}
    case Nt.Wd.nil{} _ _:
      Unit{}
    case Nt.Wd.nat{_} _ _:
      Unit{}
    case Nt.Wd.word{_, _} _ _:
      Unit{}
    case Nt.Wd.u32{_} _ _:
      Unit{}
    case Nt.Wd.fun{_} _ _:
      Unit{}
    case Nt.Wd.exp{_} _ _:
      Unit{}
    case Nt.Wd.none{} _ _:
      Unit{}
    case Nt.Wd.hdr{_, _} _ _:
      Unit{}
    case Nt.Wd.fwd{_} _ _:
      Unit{}
    case Nt.Wd.num{_} _ _:
      Unit{}
    case Nt.Wd.arr{_, _, _, _} _ _:
      Unit{}
    case Nt.Wd.flat{_, _} _ _:
      Unit{}
    case Nt.Wd.slot{_, _} _ _:
      Unit{}
    case Nt.Wd.raw{_} _ _:
      Unit{}

def scan.long(w: Nt.Wd, +v: Nt.Wd, +r: S.Ws(), +s: Nt.State, +y: Nat) -> Kept(Bm.Scan.entry(Con{w, Con{v, r}}, s), y, Nt.State.get(s, y)):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def scan(ws: S.Ws(), +s: Nt.State, +y: Nat, o: Out(Bm.Rt.writes(11n, ws, s), y)) -> Kept(Bm.Scan.entry(ws, s), y, Nt.State.get(s, y)):
  match ws o:
    case Nil{} _:
      Unit{}
    case [+w] o0:
      scan.at(w, s, y, o0)
    case Con{+w, Con{+v, +r}} _:
      scan.long(w, v, r, s, y)

def slide.to(w: Nt.Wd, +i: Nat, s: Nt.State, +y: Nat, o: Out(Bm.Rt.writes(12n, [Nt.Wd.adr{i}, w], s), y)) -> Kept(Bm.Slide.entry([Nt.Wd.adr{i}, w], s), y, Nt.State.get(s, y)):
  match w s o:
    case Nt.Wd.adr{+j} Nt.State{+m, +gs, +pg, +max, +oks} o0:
      slide.if(Bm.Slide.right(m, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), m, gs, pg, max, oks, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()), y, {==}, o0)
    case Nt.Wd.ptr{_, _, _, _} _ _:
      Unit{}
    case Nt.Wd.ctor{_} _ _:
      Unit{}
    case Nt.Wd.odd{_} _ _:
      Unit{}
    case Nt.Wd.lab{_} _ _:
      Unit{}
    case Nt.Wd.rfl{} _ _:
      Unit{}
    case Nt.Wd.opq{} _ _:
      Unit{}
    case Nt.Wd.nil{} _ _:
      Unit{}
    case Nt.Wd.nat{_} _ _:
      Unit{}
    case Nt.Wd.word{_, _} _ _:
      Unit{}
    case Nt.Wd.u32{_} _ _:
      Unit{}
    case Nt.Wd.fun{_} _ _:
      Unit{}
    case Nt.Wd.exp{_} _ _:
      Unit{}
    case Nt.Wd.none{} _ _:
      Unit{}
    case Nt.Wd.hdr{_, _} _ _:
      Unit{}
    case Nt.Wd.fwd{_} _ _:
      Unit{}
    case Nt.Wd.num{_} _ _:
      Unit{}
    case Nt.Wd.arr{_, _, _, _} _ _:
      Unit{}
    case Nt.Wd.flat{_, _} _ _:
      Unit{}
    case Nt.Wd.slot{_, _} _ _:
      Unit{}
    case Nt.Wd.raw{_} _ _:
      Unit{}

def slide.at(v: Nt.Wd, +w: Nt.Wd, +s: Nt.State, +y: Nat, o: Out(Bm.Rt.writes(12n, [v, w], s), y)) -> Kept(Bm.Slide.entry([v, w], s), y, Nt.State.get(s, y)):
  match v o:
    case Nt.Wd.adr{+i} o0:
      slide.to(w, i, s, y, o0)
    case Nt.Wd.ptr{_, _, _, _} _:
      Unit{}
    case Nt.Wd.ctor{_} _:
      Unit{}
    case Nt.Wd.odd{_} _:
      Unit{}
    case Nt.Wd.lab{_} _:
      Unit{}
    case Nt.Wd.rfl{} _:
      Unit{}
    case Nt.Wd.opq{} _:
      Unit{}
    case Nt.Wd.nil{} _:
      Unit{}
    case Nt.Wd.nat{_} _:
      Unit{}
    case Nt.Wd.word{_, _} _:
      Unit{}
    case Nt.Wd.u32{_} _:
      Unit{}
    case Nt.Wd.fun{_} _:
      Unit{}
    case Nt.Wd.exp{_} _:
      Unit{}
    case Nt.Wd.none{} _:
      Unit{}
    case Nt.Wd.hdr{_, _} _:
      Unit{}
    case Nt.Wd.fwd{_} _:
      Unit{}
    case Nt.Wd.num{_} _:
      Unit{}
    case Nt.Wd.arr{_, _, _, _} _:
      Unit{}
    case Nt.Wd.flat{_, _} _:
      Unit{}
    case Nt.Wd.slot{_, _} _:
      Unit{}
    case Nt.Wd.raw{_} _:
      Unit{}

def slide.one(w: Nt.Wd, +s: Nt.State, +y: Nat) -> Kept(Bm.Slide.entry([w], s), y, Nt.State.get(s, y)):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def slide.long2(w: Nt.Wd, +i: Nat, +v: Nt.Wd, +r: S.Ws(), +s: Nt.State, +y: Nat) -> Kept(Bm.Slide.entry(Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, s), y, Nt.State.get(s, y)):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def slide.long(u: Nt.Wd, +w: Nt.Wd, +v: Nt.Wd, +r: S.Ws(), +s: Nt.State, +y: Nat) -> Kept(Bm.Slide.entry(Con{u, Con{w, Con{v, r}}}, s), y, Nt.State.get(s, y)):
  match u:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{+i}:
      slide.long2(w, i, v, r, s, y)
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def slide(ws: S.Ws(), +s: Nt.State, +y: Nat, o: Out(Bm.Rt.writes(12n, ws, s), y)) -> Kept(Bm.Slide.entry(ws, s), y, Nt.State.get(s, y)):
  match ws o:
    case Nil{} _:
      Unit{}
    case [+w] _:
      slide.one(w, s, y)
    case [+v, +w] o0:
      slide.at(v, w, s, y, o0)
    case Con{+u, Con{+w, Con{+v, +r}}} _:
      slide.long(u, w, v, r, s, y)

def by.slide(b: Bool, +u: Nat, +ws: S.Ws(), +s: Nt.State, +y: Nat, +e: {Nat.is_eq(u, 12n) == b : Bool}, o: Out(Bm.Rt.writes(u, ws, s), y)) -> Kept(Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Slide.entry(ws, s), Some{Bm.Entry{ws, s}}), y, Nt.State.get(s, y)):
  match b:
    case True{}:
      slide(ws, s, y, (%K.eq.nat(u, 12n, e) : Out(Bm.Rt.writes(_, ws, s), y); o))
    case False{}:
      {==}

def by.scan(b: Bool, +u: Nat, +ws: S.Ws(), +s: Nt.State, +y: Nat, +e: {Nat.is_eq(u, 11n) == b : Bool}, o: Out(Bm.Rt.writes(u, ws, s), y)) ->
  Kept(Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Scan.entry(ws, s), Bool.pick(Maybe<&2, Bm.Entry>, Nat.is_eq(u, 12n), Bm.Slide.entry(ws, s), Some{Bm.Entry{ws, s}})), y, Nt.State.get(s, y)):
  match b:
    case True{}:
      scan(ws, s, y, (%K.eq.nat(u, 11n, e) : Out(Bm.Rt.writes(_, ws, s), y); o))
    case False{}:
      by.slide(Nat.is_eq(u, 12n), u, ws, s, y, {==}, o)

# FACT
def kept(f: Nt.Fn, +ws: S.Ws(), +s: Nt.State, +y: Nat, o: Out(Bm.Fn.writes(f, ws, s), y)) -> Kept(Bm.Fn.entry(f, ws, s), y, Nt.State.get(s, y)):
  match f:
    case Nt.Fn.rt{+u}:
      by.scan(Nat.is_eq(u, 11n), u, ws, s, y, {==}, o)
    case Nt.Fn.def{_, _, _}:
      {==}

# The places of a mark are in the memory
# --------------------------------------

def Inside(ps: List<&2, Sp.Spot>, +end: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +n}, r}:
      Sp.And(Sp.Le(Nat.add(n, a), end), Inside(r, end))

# the sizes of the memory
def Sizes(s: Nt.State) -> Nat & (Nat & List<&2, Bool>):
  match s:
    case Nt.State{_, _, pg, max, oks}:
      (pg, (max, oks))

# in the state where the code goes on the memory is as large as in s, and the places ps are in it
def Sized(e: Maybe<&2, Bm.Entry>, +s: Nt.State, +ps: List<&2, Sp.Spot>) -> Data:
  match e:
    case Some{Bm.Entry{_, +u}}:
      Sp.And({Sizes(u) == Sizes(s) : Nat & (Nat & List<&2, Bool>)}, Inside(ps, Bm.State.end(s)))
    case None{}:
      Unit

def ends(+a: Nat, +b: Nat, +end: Nat, h: Sp.Le(a, b), g: Sp.Le(b, end)) -> Sp.Le(Nat.add(Nat.sub(b, a), a), end):
  (%Equal.sym(Nat, Nat.add(Nat.sub(b, a), a), b, end.of(a, b, h)) : Sp.Le(_, end); g)

def done.size(e: S.Pass, +m: S.Ws(), +gs: S.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +ps: List<&2, Sp.Spot>, h: Inside(ps, Nat.mul(pg, Nt.Page.words()))) -> Sized(Some{Bm.Scan.done(e, Nt.State{m, gs, pg, max, oks})}, Nt.State{m, gs, pg, max, oks}, ps):
  match e:
    case S.Pass{_, _, _, _}:
      ({==}, h)

def scan.size.if(b: Bool, +m: S.Ws(), +gs: S.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +lo: Nat, +hi: Nat, +x: Nat, +top: Nat, +e: {Bm.Scan.right(m, lo, hi, x, top, Nat.mul(pg, Nt.Page.words())) == b : Bool}) ->
  Sized(Bool.pick(Maybe<&2, Bm.Entry>, b, Some{Bm.Scan.done(S.Pass.steps(Bm.Many(Nat.mul(pg, Nt.Page.words())), S.Pass{m, top, x, False{}}, lo, hi), Nt.State{m, gs, pg, max, oks})}, None{}), Nt.State{m, gs, pg, max, oks}, [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(Bm.Scan.top(m, lo, hi, x, top, Nat.mul(pg, Nt.Page.words())), x)}]):
  match b:
    case True{}:
      +end = Nat.mul(pg, Nt.Page.words())
      +a1 = Nat.is_le(2n, lo) && Nat.is_le(lo, hi)
      +b1 = Nat.is_le(hi, x) && Nat.is_le(x, top)
      +c1 = Bm.Steps.ok(Bm.Many(end), S.Pass{m, top, x, False{}}, lo, hi, end)
      +r = K.and.r(a1, b1 && (Nat.is_le(top, end) && c1), e)
      +lh = K.and.r(Nat.is_le(2n, lo), Nat.is_le(lo, hi), K.and.l(a1, b1 && (Nat.is_le(top, end) && c1), e))
      +hx = K.and.l(Nat.is_le(hi, x), Nat.is_le(x, top), K.and.l(b1, Nat.is_le(top, end) && c1, r))
      +xt = K.and.r(Nat.is_le(hi, x), Nat.is_le(x, top), K.and.l(b1, Nat.is_le(top, end) && c1, r))
      +te = K.and.l(Nat.is_le(top, end), c1, K.and.r(b1, Nat.is_le(top, end) && c1, r))
      +xe = K.le.trans(x, top, end, xt, te)
      +s = {S.Pass{m, top, x, False{}} : S.Pass}
      +fine = K.p2.snd(Bi.No(S.Pass.more(S.Pass.steps(Bm.Many(end), s, lo, hi))), S.Fine(Bm.Many(end), s, lo, hi, end), Bi.steps.to(Bm.Many(end), s, lo, hi, end, K.and.r(Nat.is_le(top, end), c1, K.and.r(b1, Nat.is_le(top, end) && c1, r))))
      +t2 = Bm.Scan.top(m, lo, hi, x, top, end)
      done.size(S.Pass.steps(Bm.Many(end), s, lo, hi), m, gs, pg, max, oks, [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(t2, x)}], (ends(lo, hi, end, lh, K.le.trans(hi, x, end, hx, xe)), (ends(x, t2, end, K.le.trans(x, top, t2, xt, steps.top(Bm.Many(end), s, lo, hi, end, fine)), steps.low(Bm.Many(end), s, lo, hi, end, te, fine)), Unit{})))
    case False{}:
      Unit{}

def slide.size.if(b: Bool, +m: S.Ws(), +gs: S.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +e: {Bm.Slide.right(m, i, j, to, top, Nat.mul(pg, Nt.Page.words())) == b : Bool}) ->
  Sized(Bool.pick(Maybe<&2, Bm.Entry>, b, Some{Bm.Entry{[Nt.Wd.adr{Nat.add(Nat.sub(top, i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(top, i), j)}], Nt.State{Bm.Down(Nat.sub(top, i), Nat.sub(i, j), to, top, m, i, j), gs, pg, max, oks}}}, None{}), Nt.State{m, gs, pg, max, oks}, [Sp.Spot{j, Nat.sub(top, j)}]):
  match b:
    case True{}:
      +end = Nat.mul(pg, Nt.Page.words())
      +a1 = Nat.is_le(2n, j) && Nat.is_le(j, i)
      +b1 = Nat.is_le(i, top) && Nat.is_le(top, end)
      +c1 = ((Nat.is_le(1n, to) && Nat.is_le(Nat.sub(i, j), to)) && Nat.is_le(to, top)) && Bm.Asks.ok(Nat.sub(top, i), m, i)
      +ji = K.and.r(Nat.is_le(2n, j), Nat.is_le(j, i), K.and.l(a1, b1 && c1, e))
      +t = K.and.l(b1, c1, K.and.r(a1, b1 && c1, e))
      ({==}, (ends(j, top, end, K.le.trans(j, i, top, ji, K.and.l(Nat.is_le(i, top), Nat.is_le(top, end), t)), K.and.r(Nat.is_le(i, top), Nat.is_le(top, end), t)), Unit{}))
    case False{}:
      Unit{}

def scan.size.at(w: Nt.Wd, s: Nt.State) -> Sized(Bm.Scan.entry([w], s), s, Bm.Rt.writes(11n, [w], s)):
  match w s:
    case Nt.Wd.adr{+x} Nt.State{+m, +gs, +pg, +max, +oks}:
      scan.size.if(Bm.Scan.right(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), m, gs, pg, max, oks, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), {==})
    case Nt.Wd.ptr{_, _, _, _} _:
      Unit{}
    case Nt.Wd.ctor{_} _:
      Unit{}
    case Nt.Wd.odd{_} _:
      Unit{}
    case Nt.Wd.lab{_} _:
      Unit{}
    case Nt.Wd.rfl{} _:
      Unit{}
    case Nt.Wd.opq{} _:
      Unit{}
    case Nt.Wd.nil{} _:
      Unit{}
    case Nt.Wd.nat{_} _:
      Unit{}
    case Nt.Wd.word{_, _} _:
      Unit{}
    case Nt.Wd.u32{_} _:
      Unit{}
    case Nt.Wd.fun{_} _:
      Unit{}
    case Nt.Wd.exp{_} _:
      Unit{}
    case Nt.Wd.none{} _:
      Unit{}
    case Nt.Wd.hdr{_, _} _:
      Unit{}
    case Nt.Wd.fwd{_} _:
      Unit{}
    case Nt.Wd.num{_} _:
      Unit{}
    case Nt.Wd.arr{_, _, _, _} _:
      Unit{}
    case Nt.Wd.flat{_, _} _:
      Unit{}
    case Nt.Wd.slot{_, _} _:
      Unit{}
    case Nt.Wd.raw{_} _:
      Unit{}

def scan.size.long(w: Nt.Wd, +v: Nt.Wd, +r: S.Ws(), +s: Nt.State) -> Sized(Bm.Scan.entry(Con{w, Con{v, r}}, s), s, Bm.Rt.writes(11n, Con{w, Con{v, r}}, s)):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def scan.size(ws: S.Ws(), +s: Nt.State) -> Sized(Bm.Scan.entry(ws, s), s, Bm.Rt.writes(11n, ws, s)):
  match ws:
    case Nil{}:
      Unit{}
    case [+w]:
      scan.size.at(w, s)
    case Con{+w, Con{+v, +r}}:
      scan.size.long(w, v, r, s)

def slide.size.to(w: Nt.Wd, +i: Nat, s: Nt.State) -> Sized(Bm.Slide.entry([Nt.Wd.adr{i}, w], s), s, Bm.Rt.writes(12n, [Nt.Wd.adr{i}, w], s)):
  match w s:
    case Nt.Wd.adr{+j} Nt.State{+m, +gs, +pg, +max, +oks}:
      slide.size.if(Bm.Slide.right(m, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), m, gs, pg, max, oks, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), {==})
    case Nt.Wd.ptr{_, _, _, _} _:
      Unit{}
    case Nt.Wd.ctor{_} _:
      Unit{}
    case Nt.Wd.odd{_} _:
      Unit{}
    case Nt.Wd.lab{_} _:
      Unit{}
    case Nt.Wd.rfl{} _:
      Unit{}
    case Nt.Wd.opq{} _:
      Unit{}
    case Nt.Wd.nil{} _:
      Unit{}
    case Nt.Wd.nat{_} _:
      Unit{}
    case Nt.Wd.word{_, _} _:
      Unit{}
    case Nt.Wd.u32{_} _:
      Unit{}
    case Nt.Wd.fun{_} _:
      Unit{}
    case Nt.Wd.exp{_} _:
      Unit{}
    case Nt.Wd.none{} _:
      Unit{}
    case Nt.Wd.hdr{_, _} _:
      Unit{}
    case Nt.Wd.fwd{_} _:
      Unit{}
    case Nt.Wd.num{_} _:
      Unit{}
    case Nt.Wd.arr{_, _, _, _} _:
      Unit{}
    case Nt.Wd.flat{_, _} _:
      Unit{}
    case Nt.Wd.slot{_, _} _:
      Unit{}
    case Nt.Wd.raw{_} _:
      Unit{}

def slide.size.at(v: Nt.Wd, +w: Nt.Wd, +s: Nt.State) -> Sized(Bm.Slide.entry([v, w], s), s, Bm.Rt.writes(12n, [v, w], s)):
  match v:
    case Nt.Wd.adr{+i}:
      slide.size.to(w, i, s)
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def slide.size.one(w: Nt.Wd, +s: Nt.State) -> Sized(Bm.Slide.entry([w], s), s, Bm.Rt.writes(12n, [w], s)):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def slide.size.long2(w: Nt.Wd, +i: Nat, +v: Nt.Wd, +r: S.Ws(), +s: Nt.State) -> Sized(Bm.Slide.entry(Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, s), s, Bm.Rt.writes(12n, Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, s)):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def slide.size.long(u: Nt.Wd, +w: Nt.Wd, +v: Nt.Wd, +r: S.Ws(), +s: Nt.State) -> Sized(Bm.Slide.entry(Con{u, Con{w, Con{v, r}}}, s), s, Bm.Rt.writes(12n, Con{u, Con{w, Con{v, r}}}, s)):
  match u:
    case Nt.Wd.adr{+i}:
      slide.size.long2(w, i, v, r, s)
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def slide.size(ws: S.Ws(), +s: Nt.State) -> Sized(Bm.Slide.entry(ws, s), s, Bm.Rt.writes(12n, ws, s)):
  match ws:
    case Nil{}:
      Unit{}
    case [+w]:
      slide.size.one(w, s)
    case [+v, +w]:
      slide.size.at(v, w, s)
    case Con{+u, Con{+w, Con{+v, +r}}}:
      slide.size.long(u, w, v, r, s)

def size.slide(b: Bool, +u: Nat, +ws: S.Ws(), +s: Nt.State, +e: {Nat.is_eq(u, 12n) == b : Bool}, h: {b == True{} : Bool}) -> Sized(Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Slide.entry(ws, s), Some{Bm.Entry{ws, s}}), s, Bm.Rt.writes(u, ws, s)):
  match b:
    case True{}:
      %Equal.sym(Nat, u, 12n, K.eq.nat(u, 12n, e)) : Sized(Bm.Slide.entry(ws, s), s, Bm.Rt.writes(_, ws, s))
      slide.size(ws, s)
    case False{}:
      K.ff(Sized(Some{Bm.Entry{ws, s}}, s, Bm.Rt.writes(u, ws, s)), h)

def size.scan(b: Bool, +u: Nat, +ws: S.Ws(), +s: Nt.State, +e: {Nat.is_eq(u, 11n) == b : Bool}, h: {(b || Nat.is_eq(u, 12n)) == True{} : Bool}) ->
  Sized(Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Scan.entry(ws, s), Bool.pick(Maybe<&2, Bm.Entry>, Nat.is_eq(u, 12n), Bm.Slide.entry(ws, s), Some{Bm.Entry{ws, s}})), s, Bm.Rt.writes(u, ws, s)):
  match b:
    case True{}:
      %Equal.sym(Nat, u, 11n, K.eq.nat(u, 11n, e)) : Sized(Bm.Scan.entry(ws, s), s, Bm.Rt.writes(_, ws, s))
      scan.size(ws, s)
    case False{}:
      size.slide(Nat.is_eq(u, 12n), u, ws, s, {==}, h)

# FACT: the function f with a mark
def sized(f: Nt.Fn, +ws: S.Ws(), +s: Nt.State, h: {Ck.Is.bulk(f) == True{} : Bool}) -> Sized(Bm.Fn.entry(f, ws, s), s, Bm.Fn.writes(f, ws, s)):
  match f:
    case Nt.Fn.rt{+u}:
      size.scan(Nat.is_eq(u, 11n), u, ws, s, {==}, h)
    case Nt.Fn.def{+a, +b, +c}:
      K.ff(Sized(Bm.Fn.entry(Nt.Fn.def{a, b, c}, ws, s), s, Bm.Fn.writes(Nt.Fn.def{a, b, c}, ws, s)), h)
