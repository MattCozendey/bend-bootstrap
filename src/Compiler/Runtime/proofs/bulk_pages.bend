# Generated. The mark of a function in a memory of more pages
# ============================================================
#
# LEMMA grow: a function with a mark that has an entry on p pages has the same entry on q pages, p <= q, and it writes the same places.
# LEMMA paged: so the run from the mark is the same on q pages, when the run of the code from the entry is.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ../../Native/proofs/same_res.bend as Sm
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_mem.bend as M
import ./scan_steps.bend as S
import ./scan_code.bend as Sc
import ./bulk_mark.bend as Bm
import ./bulk_mark_is.bend as Bi
import ./bulk_kept.bend as Bk
import ./lane_pages.bend as Lp

def Grow(e: Maybe<&2, Bm.Entry>, +e2: Maybe<&2, Bm.Entry>, +ps: List<&2, Sp.Spot>, +ps2: List<&2, Sp.Spot>, +p: Nat, +q: Nat) -> Data:
  match e:
    case Some{Bm.Entry{+ws, +t}}:
      Sp.And({e2 == Some{Bm.Entry{ws, Lp.State.paged(t, q)}} : Maybe<&2, Bm.Entry>}, Sp.And({ps2 == ps : List<&2, Sp.Spot>}, Lp.Full(t, p)))
    case None{}:
      Unit

def le.mul(p: Nat, q: Nat, +w: Nat, le: Sp.Le(p, q)) -> Sp.Le(Nat.mul(p, w), Nat.mul(q, w)):
  match p q le:
    case 0n +q0 _:
      K.le.of_zero(Nat.mul(q0, w))
    case 1n+(+p0) 1n+(+q0) +h:
      K.le.mono(w, Nat.mul(p0, w), Nat.mul(q0, w), le.mul(p0, q0, w, h))
    case 1n+(+p0) 0n h:
      K.ff(Sp.Le(Nat.mul(1n+p0, w), 0n), h)

# more steps
def more.no(k: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +z: {S.Pass.more(s) == False{} : Bool}) -> Sp.And({S.Pass.steps(k, s, lo, hi) == s : S.Pass}, {Bm.Steps.ok(k, s, lo, hi, end) == True{} : Bool}):
  match k:
    case 0n:
      ({==}, Bi.not.of(S.Pass.more(s), z))
    case 1n+(+j):
      ((%Equal.sym(Bool, S.Pass.more(s), False{}, z) : {Bool.pick(S.Pass, _, S.Pass.steps(j, S.Pass.step(s, lo, hi), lo, hi), s) == s : S.Pass}; {==}),
        (%Equal.sym(Bool, S.Pass.more(s), False{}, z) : {Bool.pick(Bool, _, Bm.Pass.ok(s, lo, hi, end) && Bm.Steps.ok(j, S.Pass.step(s, lo, hi), lo, hi, end), True{}) == True{} : Bool}; {==}))

def More(+n: Nat, +k: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat) -> Data:
  Sp.And({S.Pass.steps(Nat.add(n, k), s, lo, hi) == S.Pass.steps(n, s, lo, hi) : S.Pass}, {Bm.Steps.ok(Nat.add(n, k), s, lo, hi, end) == True{} : Bool})

def more.if(b: Bool, +n: Nat, +k: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +e: {S.Pass.more(s) == b : Bool}, +h: {Bool.pick(Bool, b, Bm.Pass.ok(s, lo, hi, end) && Bm.Steps.ok(n, S.Pass.step(s, lo, hi), lo, hi, end), True{}) == True{} : Bool},
  ih: {Bm.Steps.ok(n, S.Pass.step(s, lo, hi), lo, hi, end) == True{} : Bool} -> More(n, k, S.Pass.step(s, lo, hi), lo, hi, end)) ->
  Sp.And({Bool.pick(S.Pass, b, S.Pass.steps(Nat.add(n, k), S.Pass.step(s, lo, hi), lo, hi), s) == Bool.pick(S.Pass, b, S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi), s) : S.Pass},
    {Bool.pick(Bool, b, Bm.Pass.ok(s, lo, hi, end) && Bm.Steps.ok(Nat.add(n, k), S.Pass.step(s, lo, hi), lo, hi, end), True{}) == True{} : Bool}):
  match b:
    case True{}:
      +ac = ih(K.and.r(Bm.Pass.ok(s, lo, hi, end), Bm.Steps.ok(n, S.Pass.step(s, lo, hi), lo, hi, end), h))
      (K.p2.fst({S.Pass.steps(Nat.add(n, k), S.Pass.step(s, lo, hi), lo, hi) == S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi) : S.Pass}, {Bm.Steps.ok(Nat.add(n, k), S.Pass.step(s, lo, hi), lo, hi, end) == True{} : Bool}, ac), K.and.i(Bm.Pass.ok(s, lo, hi, end), Bm.Steps.ok(Nat.add(n, k), S.Pass.step(s, lo, hi), lo, hi, end), K.and.l(Bm.Pass.ok(s, lo, hi, end), Bm.Steps.ok(n, S.Pass.step(s, lo, hi), lo, hi, end), h), K.p2.snd({S.Pass.steps(Nat.add(n, k), S.Pass.step(s, lo, hi), lo, hi) == S.Pass.steps(n, S.Pass.step(s, lo, hi), lo, hi) : S.Pass}, {Bm.Steps.ok(Nat.add(n, k), S.Pass.step(s, lo, hi), lo, hi, end) == True{} : Bool}, ac)))
    case False{}:
      ({==}, {==})

def more(n: Nat, +k: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +h: {Bm.Steps.ok(n, s, lo, hi, end) == True{} : Bool}) -> More(n, k, s, lo, hi, end):
  match n:
    case 0n:
      more.no(k, s, lo, hi, end, Bi.not.to(S.Pass.more(s), h))
    case 1n+(+m):
      more.if(S.Pass.more(s), m, k, s, lo, hi, end, {==}, h, g => more(m, k, S.Pass.step(s, lo, hi), lo, hi, end, g))

# the scan that passes the test in the memory up to end passes it up to cap, and comes to the same words
def steps.up.of(+s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +cap: Nat, +te: Sp.Le(Bm.Pass.top(s), end), +ec: Sp.Le(end, cap), +h: {Bm.Steps.ok(Bm.Many(end), s, lo, hi, end) == True{} : Bool}, c: Bi.Ends(Bm.Many(end), s, lo, hi, end)) ->
  Sp.And({S.Pass.steps(Bm.Many(cap), s, lo, hi) == S.Pass.steps(Bm.Many(end), s, lo, hi) : S.Pass}, {Bm.Steps.ok(Bm.Many(cap), s, lo, hi, cap) == True{} : Bool}):
  (+z, +f) = c
  +n = Bm.Many(end)
  +f2 = Bk.steps.cap(n, s, lo, hi, end, cap, f, K.le.trans(Bm.Pass.top(S.Pass.steps(n, s, lo, hi)), end, cap, Bk.steps.low(n, s, lo, hi, end, te, f), ec))
  +nn = K.le.trans(n, Nat.add(end, cap), Bm.Many(cap), K.le.mono(end, end, cap, ec), Sc.add.le(end, cap, cap, ec))
  +j = Nat.sub(Bm.Many(cap), n)
  %K.le.sub(n, Bm.Many(cap), nn) : Sp.And({S.Pass.steps(_, s, lo, hi) == S.Pass.steps(Bm.Many(end), s, lo, hi) : S.Pass}, {Bm.Steps.ok(_, s, lo, hi, cap) == True{} : Bool})
  more(n, j, s, lo, hi, cap, Bi.steps.of(n, s, lo, hi, cap, f2, z))

def steps.up(+s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +cap: Nat, +te: Sp.Le(Bm.Pass.top(s), end), +ec: Sp.Le(end, cap), +h: {Bm.Steps.ok(Bm.Many(end), s, lo, hi, end) == True{} : Bool}) ->
  Sp.And({S.Pass.steps(Bm.Many(cap), s, lo, hi) == S.Pass.steps(Bm.Many(end), s, lo, hi) : S.Pass}, {Bm.Steps.ok(Bm.Many(cap), s, lo, hi, cap) == True{} : Bool}):
  steps.up.of(s, lo, hi, end, cap, te, ec, h, Bi.steps.to(Bm.Many(end), s, lo, hi, end, h))

def done.grow(e: S.Pass, +m: S.Ws(), +gs: S.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +ps: List<&2, Sp.Spot>, +p: Nat, +q: Nat, +l1: {pg == p : Nat}, +l2: {max == p : Nat}) ->
  Grow(Some{Bm.Scan.done(e, Nt.State{m, gs, pg, max, oks})}, Some{Bm.Scan.done(e, Nt.State{m, gs, q, max, oks})}, ps, ps, p, q):
  match e:
    case S.Pass{+m2, +top2, +x2, _}:
      ({==}, ({==}, (l1, l2)))

def scan.grow.if(b: Bool, +m: S.Ws(), +gs: S.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +lo: Nat, +hi: Nat, +x: Nat, +top: Nat, +e: {Bm.Scan.right(m, lo, hi, x, top, Nat.mul(pg, Nt.Page.words())) == b : Bool}, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l1: {pg == p : Nat}, +l2: {max == p : Nat}) ->
  Grow(Bool.pick(Maybe<&2, Bm.Entry>, b, Some{Bm.Scan.done(S.Pass.steps(Bm.Many(Nat.mul(pg, Nt.Page.words())), S.Pass{m, top, x, False{}}, lo, hi), Nt.State{m, gs, pg, max, oks})}, None{}),
    Bool.pick(Maybe<&2, Bm.Entry>, Bm.Scan.right(m, lo, hi, x, top, Nat.mul(q, Nt.Page.words())), Some{Bm.Scan.done(S.Pass.steps(Bm.Many(Nat.mul(q, Nt.Page.words())), S.Pass{m, top, x, False{}}, lo, hi), Nt.State{m, gs, q, max, oks})}, None{}),
    [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(Bm.Scan.top(m, lo, hi, x, top, Nat.mul(pg, Nt.Page.words())), x)}],
    [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(Bm.Scan.top(m, lo, hi, x, top, Nat.mul(q, Nt.Page.words())), x)}], p, q):
  match b:
    case True{}:
      +end = Nat.mul(pg, Nt.Page.words())
      +cap = Nat.mul(q, Nt.Page.words())
      +ec = {(%Equal.sym(Nat, pg, p, l1) : Sp.Le(Nat.mul(_, Nt.Page.words()), cap); le.mul(p, q, Nt.Page.words(), le)) : Sp.Le(end, cap)}
      +a1 = Nat.is_le(2n, lo) && Nat.is_le(lo, hi)
      +b1 = Nat.is_le(hi, x) && Nat.is_le(x, top)
      +s = {S.Pass{m, top, x, False{}} : S.Pass}
      +c1 = Bm.Steps.ok(Bm.Many(end), s, lo, hi, end)
      +r = K.and.r(a1, b1 && (Nat.is_le(top, end) && c1), e)
      +te = K.and.l(Nat.is_le(top, end), c1, K.and.r(b1, Nat.is_le(top, end) && c1, r))
      +eo = steps.up(s, lo, hi, end, cap, te, ec, K.and.r(Nat.is_le(top, end), c1, K.and.r(b1, Nat.is_le(top, end) && c1, r)))
      +es = K.p2.fst({S.Pass.steps(Bm.Many(cap), s, lo, hi) == S.Pass.steps(Bm.Many(end), s, lo, hi) : S.Pass}, {Bm.Steps.ok(Bm.Many(cap), s, lo, hi, cap) == True{} : Bool}, eo)
      +ok = K.p2.snd({S.Pass.steps(Bm.Many(cap), s, lo, hi) == S.Pass.steps(Bm.Many(end), s, lo, hi) : S.Pass}, {Bm.Steps.ok(Bm.Many(cap), s, lo, hi, cap) == True{} : Bool}, eo)
      +c2 = Bm.Steps.ok(Bm.Many(cap), s, lo, hi, cap)
      +e2 = {K.and.i(a1, b1 && (Nat.is_le(top, cap) && c2), K.and.l(a1, b1 && (Nat.is_le(top, end) && c1), e), K.and.i(b1, Nat.is_le(top, cap) && c2, K.and.l(b1, Nat.is_le(top, end) && c1, r), K.and.i(Nat.is_le(top, cap), c2, K.le.trans(top, end, cap, te, ec), ok))) : {Bm.Scan.right(m, lo, hi, x, top, cap) == True{} : Bool}}
      %Equal.sym(Bool, Bm.Scan.right(m, lo, hi, x, top, cap), True{}, e2) : Grow(Some{Bm.Scan.done(S.Pass.steps(Bm.Many(end), s, lo, hi), Nt.State{m, gs, pg, max, oks})}, Bool.pick(Maybe<&2, Bm.Entry>, _, Some{Bm.Scan.done(S.Pass.steps(Bm.Many(cap), s, lo, hi), Nt.State{m, gs, q, max, oks})}, None{}), [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(Bm.Pass.top(S.Pass.steps(Bm.Many(end), s, lo, hi)), x)}], [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(Bm.Pass.top(S.Pass.steps(Bm.Many(cap), s, lo, hi)), x)}], p, q)
      %Equal.sym(S.Pass, S.Pass.steps(Bm.Many(cap), s, lo, hi), S.Pass.steps(Bm.Many(end), s, lo, hi), es) : Grow(Some{Bm.Scan.done(S.Pass.steps(Bm.Many(end), s, lo, hi), Nt.State{m, gs, pg, max, oks})}, Some{Bm.Scan.done(_, Nt.State{m, gs, q, max, oks})}, [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(Bm.Pass.top(S.Pass.steps(Bm.Many(end), s, lo, hi)), x)}], [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(Bm.Pass.top(_), x)}], p, q)
      done.grow(S.Pass.steps(Bm.Many(end), s, lo, hi), m, gs, pg, max, oks, [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{x, Nat.sub(Bm.Pass.top(S.Pass.steps(Bm.Many(end), s, lo, hi)), x)}], p, q, l1, l2)
    case False{}:
      Unit{}

def slide.grow.if(b: Bool, +m: S.Ws(), +gs: S.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +e: {Bm.Slide.right(m, i, j, to, top, Nat.mul(pg, Nt.Page.words())) == b : Bool}, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l1: {pg == p : Nat}, +l2: {max == p : Nat}) ->
  Grow(Bool.pick(Maybe<&2, Bm.Entry>, b, Some{Bm.Entry{[Nt.Wd.adr{Nat.add(Nat.sub(top, i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(top, i), j)}], Nt.State{Bm.Down(Nat.sub(top, i), Nat.sub(i, j), to, top, m, i, j), gs, pg, max, oks}}}, None{}),
    Bool.pick(Maybe<&2, Bm.Entry>, Bm.Slide.right(m, i, j, to, top, Nat.mul(q, Nt.Page.words())), Some{Bm.Entry{[Nt.Wd.adr{Nat.add(Nat.sub(top, i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(top, i), j)}], Nt.State{Bm.Down(Nat.sub(top, i), Nat.sub(i, j), to, top, m, i, j), gs, q, max, oks}}}, None{}),
    [Sp.Spot{j, Nat.sub(top, j)}], [Sp.Spot{j, Nat.sub(top, j)}], p, q):
  match b:
    case True{}:
      +end = Nat.mul(pg, Nt.Page.words())
      +cap = Nat.mul(q, Nt.Page.words())
      +ec = {(%Equal.sym(Nat, pg, p, l1) : Sp.Le(Nat.mul(_, Nt.Page.words()), cap); le.mul(p, q, Nt.Page.words(), le)) : Sp.Le(end, cap)}
      +a1 = Nat.is_le(2n, j) && Nat.is_le(j, i)
      +b1 = Nat.is_le(i, top)
      +c1 = ((Nat.is_le(1n, to) && Nat.is_le(Nat.sub(i, j), to)) && Nat.is_le(to, top)) && Bm.Asks.ok(Nat.sub(top, i), m, i)
      +r = K.and.r(a1, (b1 && Nat.is_le(top, end)) && c1, e)
      +bt = K.and.l(b1 && Nat.is_le(top, end), c1, r)
      +e2 = {K.and.i(a1, (b1 && Nat.is_le(top, cap)) && c1, K.and.l(a1, (b1 && Nat.is_le(top, end)) && c1, e), K.and.i(b1 && Nat.is_le(top, cap), c1, K.and.i(b1, Nat.is_le(top, cap), K.and.l(b1, Nat.is_le(top, end), bt), K.le.trans(top, end, cap, K.and.r(b1, Nat.is_le(top, end), bt), ec)), K.and.r(b1 && Nat.is_le(top, end), c1, r))) : {Bm.Slide.right(m, i, j, to, top, cap) == True{} : Bool}}
      +d = Bm.Down(Nat.sub(top, i), Nat.sub(i, j), to, top, m, i, j)
      +ws = {[Nt.Wd.adr{Nat.add(Nat.sub(top, i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(top, i), j)}] : List<&2, Nt.Wd>}
      %Equal.sym(Bool, Bm.Slide.right(m, i, j, to, top, cap), True{}, e2) : Grow(Some{Bm.Entry{ws, Nt.State{d, gs, pg, max, oks}}}, Bool.pick(Maybe<&2, Bm.Entry>, _, Some{Bm.Entry{ws, Nt.State{d, gs, q, max, oks}}}, None{}), [Sp.Spot{j, Nat.sub(top, j)}], [Sp.Spot{j, Nat.sub(top, j)}], p, q)
      ({==}, ({==}, (l1, l2)))
    case False{}:
      Unit{}

def scan.size.at(w: Nt.Wd, s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bm.Scan.entry([w], s), Bm.Scan.entry([w], Lp.State.paged(s, q)), Bm.Rt.writes(11n, [w], s), Bm.Rt.writes(11n, [w], Lp.State.paged(s, q)), p, q):
  match w s l:
    case Nt.Wd.adr{+x} Nt.State{+m, +gs, +pg, +max, +oks} Tuple{+l1, +l2}:
      scan.grow.if(Bm.Scan.right(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), m, gs, pg, max, oks, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), {==}, p, q, le, l1, l2)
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

def scan.size.long(w: Nt.Wd, +v: Nt.Wd, +r: S.Ws(), +s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bm.Scan.entry(Con{w, Con{v, r}}, s), Bm.Scan.entry(Con{w, Con{v, r}}, Lp.State.paged(s, q)), Bm.Rt.writes(11n, Con{w, Con{v, r}}, s), Bm.Rt.writes(11n, Con{w, Con{v, r}}, Lp.State.paged(s, q)), p, q):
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

def scan.size(ws: S.Ws(), +s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bm.Scan.entry(ws, s), Bm.Scan.entry(ws, Lp.State.paged(s, q)), Bm.Rt.writes(11n, ws, s), Bm.Rt.writes(11n, ws, Lp.State.paged(s, q)), p, q):
  match ws:
    case Nil{}:
      Unit{}
    case [+w]:
      scan.size.at(w, s, p, q, le, l)
    case Con{+w, Con{+v, +r}}:
      scan.size.long(w, v, r, s, p, q, le, l)

def slide.size.to(w: Nt.Wd, +i: Nat, s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bm.Slide.entry([Nt.Wd.adr{i}, w], s), Bm.Slide.entry([Nt.Wd.adr{i}, w], Lp.State.paged(s, q)), Bm.Rt.writes(12n, [Nt.Wd.adr{i}, w], s), Bm.Rt.writes(12n, [Nt.Wd.adr{i}, w], Lp.State.paged(s, q)), p, q):
  match w s l:
    case Nt.Wd.adr{+j} Nt.State{+m, +gs, +pg, +max, +oks} Tuple{+l1, +l2}:
      slide.grow.if(Bm.Slide.right(m, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), m, gs, pg, max, oks, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), {==}, p, q, le, l1, l2)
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

def slide.size.at(v: Nt.Wd, +w: Nt.Wd, +s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bm.Slide.entry([v, w], s), Bm.Slide.entry([v, w], Lp.State.paged(s, q)), Bm.Rt.writes(12n, [v, w], s), Bm.Rt.writes(12n, [v, w], Lp.State.paged(s, q)), p, q):
  match v:
    case Nt.Wd.adr{+i}:
      slide.size.to(w, i, s, p, q, le, l)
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

def slide.size.one(w: Nt.Wd, +s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bm.Slide.entry([w], s), Bm.Slide.entry([w], Lp.State.paged(s, q)), Bm.Rt.writes(12n, [w], s), Bm.Rt.writes(12n, [w], Lp.State.paged(s, q)), p, q):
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

def slide.size.long2(w: Nt.Wd, +i: Nat, +v: Nt.Wd, +r: S.Ws(), +s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bm.Slide.entry(Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, s), Bm.Slide.entry(Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, Lp.State.paged(s, q)), Bm.Rt.writes(12n, Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, s), Bm.Rt.writes(12n, Con{Nt.Wd.adr{i}, Con{w, Con{v, r}}}, Lp.State.paged(s, q)), p, q):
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

def slide.size.long(u: Nt.Wd, +w: Nt.Wd, +v: Nt.Wd, +r: S.Ws(), +s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bm.Slide.entry(Con{u, Con{w, Con{v, r}}}, s), Bm.Slide.entry(Con{u, Con{w, Con{v, r}}}, Lp.State.paged(s, q)), Bm.Rt.writes(12n, Con{u, Con{w, Con{v, r}}}, s), Bm.Rt.writes(12n, Con{u, Con{w, Con{v, r}}}, Lp.State.paged(s, q)), p, q):
  match u:
    case Nt.Wd.adr{+i}:
      slide.size.long2(w, i, v, r, s, p, q, le, l)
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

def slide.size(ws: S.Ws(), +s: Nt.State, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bm.Slide.entry(ws, s), Bm.Slide.entry(ws, Lp.State.paged(s, q)), Bm.Rt.writes(12n, ws, s), Bm.Rt.writes(12n, ws, Lp.State.paged(s, q)), p, q):
  match ws:
    case Nil{}:
      Unit{}
    case [+w]:
      slide.size.one(w, s, p, q, le, l)
    case [+v, +w]:
      slide.size.at(v, w, s, p, q, le, l)
    case Con{+u, Con{+w, Con{+v, +r}}}:
      slide.size.long(u, w, v, r, s, p, q, le, l)

def size.slide(b: Bool, +u: Nat, +ws: S.Ws(), +s: Nt.State, +e: {Nat.is_eq(u, 12n) == b : Bool}, h: {b == True{} : Bool}, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Slide.entry(ws, s), Some{Bm.Entry{ws, s}}), Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Slide.entry(ws, Lp.State.paged(s, q)), Some{Bm.Entry{ws, Lp.State.paged(s, q)}}), Bm.Rt.writes(u, ws, s), Bm.Rt.writes(u, ws, Lp.State.paged(s, q)), p, q):
  match b:
    case True{}:
      %Equal.sym(Nat, u, 12n, K.eq.nat(u, 12n, e)) : Grow(Bm.Slide.entry(ws, s), Bm.Slide.entry(ws, Lp.State.paged(s, q)), Bm.Rt.writes(_, ws, s), Bm.Rt.writes(_, ws, Lp.State.paged(s, q)), p, q)
      slide.size(ws, s, p, q, le, l)
    case False{}:
      K.ff(Grow(Some{Bm.Entry{ws, s}}, Some{Bm.Entry{ws, Lp.State.paged(s, q)}}, Bm.Rt.writes(u, ws, s), Bm.Rt.writes(u, ws, Lp.State.paged(s, q)), p, q), h)

def size.scan(b: Bool, +u: Nat, +ws: S.Ws(), +s: Nt.State, +e: {Nat.is_eq(u, 11n) == b : Bool}, h: {(b || Nat.is_eq(u, 12n)) == True{} : Bool}, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) ->
  Grow(Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Scan.entry(ws, s), Bool.pick(Maybe<&2, Bm.Entry>, Nat.is_eq(u, 12n), Bm.Slide.entry(ws, s), Some{Bm.Entry{ws, s}})), Bool.pick(Maybe<&2, Bm.Entry>, b, Bm.Scan.entry(ws, Lp.State.paged(s, q)), Bool.pick(Maybe<&2, Bm.Entry>, Nat.is_eq(u, 12n), Bm.Slide.entry(ws, Lp.State.paged(s, q)), Some{Bm.Entry{ws, Lp.State.paged(s, q)}})), Bm.Rt.writes(u, ws, s), Bm.Rt.writes(u, ws, Lp.State.paged(s, q)), p, q):
  match b:
    case True{}:
      %Equal.sym(Nat, u, 11n, K.eq.nat(u, 11n, e)) : Grow(Bm.Scan.entry(ws, s), Bm.Scan.entry(ws, Lp.State.paged(s, q)), Bm.Rt.writes(_, ws, s), Bm.Rt.writes(_, ws, Lp.State.paged(s, q)), p, q)
      scan.size(ws, s, p, q, le, l)
    case False{}:
      size.slide(Nat.is_eq(u, 12n), u, ws, s, {==}, h, p, q, le, l)

# LEMMA
def grow(f: Nt.Fn, +ws: S.Ws(), +s: Nt.State, h: {Ck.Is.bulk(f) == True{} : Bool}, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p)) -> Grow(Bm.Fn.entry(f, ws, s), Bm.Fn.entry(f, ws, Lp.State.paged(s, q)), Bm.Fn.writes(f, ws, s), Bm.Fn.writes(f, ws, Lp.State.paged(s, q)), p, q):
  match f:
    case Nt.Fn.rt{+u}:
      size.scan(Nat.is_eq(u, 11n), u, ws, s, {==}, h, p, q, le, l)
    case Nt.Fn.def{+a, +b, +c}:
      K.ff(Grow(Bm.Fn.entry(Nt.Fn.def{a, b, c}, ws, s), Bm.Fn.entry(Nt.Fn.def{a, b, c}, ws, Lp.State.paged(s, q)), Bm.Fn.writes(Nt.Fn.def{a, b, c}, ws, s), Bm.Fn.writes(Nt.Fn.def{a, b, c}, ws, Lp.State.paged(s, q)), p, q), h)

# The one result of two runs
# --------------------------

def meet.same(r: Nt.Res, -aq: Nt.Res, -rq: Nt.Res, +q: Nat, +p: Nat, h1: Lp.Wide(aq, r, q, p), h2: Lp.Wide(rq, r, q, p)) -> Lp.Wide(Ck.Meet(aq, rq), r, q, p):
  match r h1 h2:
    case Nt.Res.ret{+w, +t} Tuple{e1, l} Tuple{e2, _}:
      %Equal.sym(Nt.Res, aq, Nt.Res.ret{w, Lp.State.paged(t, q)}, e1) : Lp.Wide(Ck.Meet(_, rq), Nt.Res.ret{w, t}, q, p)
      %Equal.sym(Nt.Res, rq, Nt.Res.ret{w, Lp.State.paged(t, q)}, e2) : Lp.Wide(Ck.Meet(Nt.Res.ret{w, Lp.State.paged(t, q)}, _), Nt.Res.ret{w, t}, q, p)
      (Equal.cong(Bool, Nt.Res, b => Bool.pick(Nt.Res, b, Nt.Res.ret{w, Lp.State.paged(t, q)}, Nt.Res.wrong{}), Sm.Same(Nt.Res.ret{w, Lp.State.paged(t, q)}, Nt.Res.ret{w, Lp.State.paged(t, q)}), True{}, Sm.same.ret(w, Lp.State.paged(t, q))), l)
    case Nt.Res.trap{} e1 e2:
      %Equal.sym(Nt.Res, aq, Nt.Res.trap{}, e1) : {Ck.Meet(_, rq) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Nt.Res, rq, Nt.Res.trap{}, e2) : {Ck.Meet(Nt.Res.trap{}, _) == Nt.Res.trap{} : Nt.Res}
      {==}
    case Nt.Res.wrong{} _ _:
      Unit{}
    case Nt.Res.more{} e1 e2:
      %Equal.sym(Nt.Res, aq, Nt.Res.more{}, e1) : {Ck.Meet(_, rq) == Nt.Res.more{} : Nt.Res}
      {==}

def meet.end(b: Bool, +all: Nt.Res, +r: Nt.Res, -aq: Nt.Res, -rq: Nt.Res, +q: Nat, +p: Nat, e: {Sm.Same(all, r) == b : Bool}, h1: Lp.Wide(aq, all, q, p), h2: Lp.Wide(rq, r, q, p)) -> Lp.Wide(Ck.Meet(aq, rq), Bool.pick(Nt.Res, b, r, Nt.Res.wrong{}), q, p):
  match b:
    case True{}:
      meet.same(r, aq, rq, q, p, (%Sm.same.eq(all, r, e) : Lp.Wide(aq, _, q, p); h1), h2)
    case False{}:
      Unit{}

def meet.more(b: Bool, -x: Nt.Res) -> {Bool.pick(Nt.Res, b || True{}, Nt.Res.more{}, x) == Nt.Res.more{} : Nt.Res}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def meet(all: Nt.Res, r: Nt.Res, +aq: Nt.Res, +rq: Nt.Res, +q: Nat, +p: Nat, h1: Lp.Wide(aq, all, q, p), h2: Lp.Wide(rq, r, q, p)) -> Lp.Wide(Ck.Meet(aq, rq), Ck.Meet(all, r), q, p):
  match all r h1 h2:
    case Nt.Res.more{} +r0 e _:
      %Equal.sym(Nt.Res, aq, Nt.Res.more{}, e) : {Ck.Meet(_, rq) == Nt.Res.more{} : Nt.Res}
      {==}
    case Nt.Res.ret{+w, +t} Nt.Res.more{} _ e:
      %Equal.sym(Nt.Res, rq, Nt.Res.more{}, e) : {Ck.Meet(aq, _) == Nt.Res.more{} : Nt.Res}
      meet.more(Ck.Is.more(aq), Bool.pick(Nt.Res, Sm.Same(aq, Nt.Res.more{}), Nt.Res.more{}, Nt.Res.wrong{}))
    case Nt.Res.ret{+w, +t} Nt.Res.ret{+v, +u} g1 g2:
      meet.end(Sm.Same(Nt.Res.ret{w, t}, Nt.Res.ret{v, u}), Nt.Res.ret{w, t}, Nt.Res.ret{v, u}, aq, rq, q, p, {==}, g1, g2)
    case Nt.Res.ret{+w, +t} Nt.Res.trap{} g1 g2:
      meet.end(Sm.Same(Nt.Res.ret{w, t}, Nt.Res.trap{}), Nt.Res.ret{w, t}, Nt.Res.trap{}, aq, rq, q, p, {==}, g1, g2)
    case Nt.Res.ret{+w, +t} Nt.Res.wrong{} g1 g2:
      meet.end(Sm.Same(Nt.Res.ret{w, t}, Nt.Res.wrong{}), Nt.Res.ret{w, t}, Nt.Res.wrong{}, aq, rq, q, p, {==}, g1, g2)
    case Nt.Res.trap{} Nt.Res.more{} _ e:
      %Equal.sym(Nt.Res, rq, Nt.Res.more{}, e) : {Ck.Meet(aq, _) == Nt.Res.more{} : Nt.Res}
      meet.more(Ck.Is.more(aq), Bool.pick(Nt.Res, Sm.Same(aq, Nt.Res.more{}), Nt.Res.more{}, Nt.Res.wrong{}))
    case Nt.Res.trap{} Nt.Res.ret{+v, +u} g1 g2:
      meet.end(Sm.Same(Nt.Res.trap{}, Nt.Res.ret{v, u}), Nt.Res.trap{}, Nt.Res.ret{v, u}, aq, rq, q, p, {==}, g1, g2)
    case Nt.Res.trap{} Nt.Res.trap{} g1 g2:
      meet.end(Sm.Same(Nt.Res.trap{}, Nt.Res.trap{}), Nt.Res.trap{}, Nt.Res.trap{}, aq, rq, q, p, {==}, g1, g2)
    case Nt.Res.trap{} Nt.Res.wrong{} g1 g2:
      meet.end(Sm.Same(Nt.Res.trap{}, Nt.Res.wrong{}), Nt.Res.trap{}, Nt.Res.wrong{}, aq, rq, q, p, {==}, g1, g2)
    case Nt.Res.wrong{} Nt.Res.more{} _ e:
      %Equal.sym(Nt.Res, rq, Nt.Res.more{}, e) : {Ck.Meet(aq, _) == Nt.Res.more{} : Nt.Res}
      meet.more(Ck.Is.more(aq), Bool.pick(Nt.Res, Sm.Same(aq, Nt.Res.more{}), Nt.Res.more{}, Nt.Res.wrong{}))
    case Nt.Res.wrong{} Nt.Res.ret{+v, +u} g1 g2:
      meet.end(Sm.Same(Nt.Res.wrong{}, Nt.Res.ret{v, u}), Nt.Res.wrong{}, Nt.Res.ret{v, u}, aq, rq, q, p, {==}, g1, g2)
    case Nt.Res.wrong{} Nt.Res.trap{} g1 g2:
      meet.end(Sm.Same(Nt.Res.wrong{}, Nt.Res.trap{}), Nt.Res.wrong{}, Nt.Res.trap{}, aq, rq, q, p, {==}, g1, g2)
    case Nt.Res.wrong{} Nt.Res.wrong{} g1 g2:
      meet.end(Sm.Same(Nt.Res.wrong{}, Nt.Res.wrong{}), Nt.Res.wrong{}, Nt.Res.wrong{}, aq, rq, q, p, {==}, g1, g2)

def mark.ok(b: Bool, -x: Nt.Res, -y: Nt.Res, +q: Nat, +p: Nat, h: Lp.Wide(x, y, q, p)) -> Lp.Wide(Bool.pick(Nt.Res, b, x, Nt.Res.wrong{}), Bool.pick(Nt.Res, b, y, Nt.Res.wrong{}), q, p):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def mark.run(e: Maybe<&2, Bm.Entry>, -e2: Maybe<&2, Bm.Entry>, +ps: List<&2, Sp.Spot>, -ps2: List<&2, Sp.Spot>, +o: Ck.Rule, +all: Nt.Res, +aq: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, gq: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +p: Nat, +q: Nat, g: Grow(e, e2, ps, ps2, p, q),
  h1: Lp.Wide(aq, all, q, p), h2: @+ws: List<&2, Nt.Wd> -> @+t: Nt.State -> @+l: Lp.Full(t, p) -> Lp.Wide(gq(ws)(Lp.State.paged(t, q)), go(ws)(t), q, p)) -> Lp.Wide(Ck.Mark.run(e2, Ck.Spots.ok(o, ps2), aq, gq), Ck.Mark.run(e, Ck.Spots.ok(o, ps), all, go), q, p):
  match e g:
    case Some{Bm.Entry{+ws, +t}} Tuple{e1, Tuple{e3, +l}}:
      %Equal.sym(Maybe<&2, Bm.Entry>, e2, Some{Bm.Entry{ws, Lp.State.paged(t, q)}}, e1) : Lp.Wide(Ck.Mark.run(_, Ck.Spots.ok(o, ps2), aq, gq), Ck.Mark.run(Some{Bm.Entry{ws, t}}, Ck.Spots.ok(o, ps), all, go), q, p)
      %Equal.sym(List<&2, Sp.Spot>, ps2, ps, e3) : Lp.Wide(Ck.Mark.run(Some{Bm.Entry{ws, Lp.State.paged(t, q)}}, Ck.Spots.ok(o, _), aq, gq), Ck.Mark.run(Some{Bm.Entry{ws, t}}, Ck.Spots.ok(o, ps), all, go), q, p)
      mark.ok(Ck.Spots.ok(o, ps), Ck.Meet(aq, gq(ws)(Lp.State.paged(t, q))), Ck.Meet(all, go(ws)(t)), q, p, meet(all, go(ws)(t), aq, gq(ws)(Lp.State.paged(t, q)), q, p, h1, h2(ws)(t)(l)))
    case None{} _:
      Unit{}

def bulk.of(o: Ck.Rule, +f: Nt.Fn, h: {Ck.Marked(o, f) == True{} : Bool}) -> {Ck.Is.bulk(f) == True{} : Bool}:
  match o:
    case Ck.Rule{_, _, _, _, _, +m}:
      K.and.r(m, Ck.Is.bulk(f), h)

def paged.if(b: Bool, +o: Ck.Rule, +f: Nt.Fn, +e: {Ck.Marked(o, f) == b : Bool}, +ws: S.Ws(), +s: Nt.State, +all: Nt.Res, +aq: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, gq: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p),
  h1: Lp.Wide(aq, all, q, p), h2: @+ws: List<&2, Nt.Wd> -> @+t: Nt.State -> @+l: Lp.Full(t, p) -> Lp.Wide(gq(ws)(Lp.State.paged(t, q)), go(ws)(t), q, p)) -> Lp.Wide(Ck.Call.if(b, o, f, ws, Lp.State.paged(s, q), aq, gq), Ck.Call.if(b, o, f, ws, s, all, go), q, p):
  match b:
    case True{}:
      mark.run(Bm.Fn.entry(f, ws, s), Bm.Fn.entry(f, ws, Lp.State.paged(s, q)), Bm.Fn.writes(f, ws, s), Bm.Fn.writes(f, ws, Lp.State.paged(s, q)), o, all, aq, go, gq, p, q, grow(f, ws, s, bulk.of(o, f, e), p, q, le, l), h1, h2)
    case False{}:
      h2(ws)(s)(l)

# LEMMA
def paged(+o: Ck.Rule, +f: Nt.Fn, +ws: S.Ws(), +s: Nt.State, +all: Nt.Res, +aq: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, gq: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +l: Lp.Full(s, p),
  h1: Lp.Wide(aq, all, q, p), h2: @+ws: List<&2, Nt.Wd> -> @+t: Nt.State -> @+l: Lp.Full(t, p) -> Lp.Wide(gq(ws)(Lp.State.paged(t, q)), go(ws)(t), q, p)) -> Lp.Wide(Ck.Call.run(o, f, ws, Lp.State.paged(s, q), aq, gq), Ck.Call.run(o, f, ws, s, all, go), q, p):
  paged.if(Ck.Marked(o, f), o, f, {==}, ws, s, all, aq, go, gq, p, q, le, l, h1, h2)

# the functions without a mark
def found.if(b: Bool, -m: Maybe<&2, Nt.Fun>, h: Lp.Found(m)) -> Lp.Found(Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, m)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h

def found(+o: Ck.Rule, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, h: Lp.All(fs)) -> Lp.Found(Ck.Plain.find(o, fs, f)):
  found.if(Ck.Marked(o, f), Nt.Fun.find(fs, f), Lp.find(fs, f, h))

def named(+o: Ck.Rule, +fs: List<&2, Nt.Fun>, m: Maybe<&2, Nt.Fn>, h: Lp.All(fs)) -> Lp.Found(Ck.Plain.named(o, fs, m)):
  match m:
    case Some{+g}:
      found(o, fs, g, h)
    case None{}:
      Unit{}
