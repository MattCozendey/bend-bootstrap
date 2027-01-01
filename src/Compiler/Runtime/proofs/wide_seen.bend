# The runs of a lane that collects, in the whole memory
# =====================================================
#
# As low_seen.bend, for a lane whose piece ends before the memory does. The rule here also forbids each word behind the piece (the n9 words from the end of its pg9 pages on), but a load may see the places seen9, also a shut one, and the word 0 may be stored (Off) but not loaded. FACT lift: a run that
# keeps the rule of low_seen.bend in a memory of no more than pg9 pages keeps this one. Made by handover/inside/wide_seen.py from low_seen.bend

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ../../Native/proofs/checked_same.bend as Cs
import ../../Native/proofs/checked_more.bend as Cm
import ../../Native/proofs/checked_passes.bend as Pc
import ../../Native/proofs/passes.bend as P
import ./checked_high.bend as Ch
import ./low_seen.bend as Lw
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_locals.bend as Ll
import ./own_heap.bend as Ow
import ./own_seen.bend as Os
import ./gc_sim.bend as Sm
import ./gc_lin.bend as L
import ./gc_ensure.bend as Ne
import ../lanes.bend as Rl
import ./lane_shown.bend as Sh
import ./gc_room.bend as Rm
import ./gc_reach.bend as Re
import ./lane_room.bend as Lm
import ../../Native/proofs/view.bend as Nv
import ../../Select/impl.bend as Sl

def Words() -> Data:
  List<&2, Nt.Wd>

# low9: the rule in the piece. seen9: places that a load may see all the same. pg9: the pages of the piece. n9: how many words behind it are forbidden
type Wide is Data:
  Wide{low9: Lw.Low, seen9: Ck.Spans(), pg9: Nat, n9: Nat}

def low(o: Wide) -> Lw.Low:
  match o:
    case Wide{l, _, _, _}:
      l

def Wide.shut(o: Wide) -> List<&2, Sp.Spot>:
  match o:
    case Wide{l, _, _, _}:
      Lw.Low.shut(l)

def Wide.seen(o: Wide) -> Ck.Spans():
  match o:
    case Wide{_, s, _, _}:
      s

# what a load sees in any case: seen9, and the word cap9 of low_seen.bend
def Wide.looks(o: Wide) -> Ck.Spans():
  match o:
    case Wide{l, s, _, _}:
      Con{Ck.Span{Lw.Low.cap(l), 1n}, s}

def Wide.pg(o: Wide) -> Nat:
  match o:
    case Wide{_, _, p, _}:
      p

def Wide.n9(o: Wide) -> Nat:
  match o:
    case Wide{_, _, _, n}:
      n

def Lo(+own9: Wide) -> Nat:
  Lw.Lo(low(own9))

# the end of the piece
def Hi(+own9: Wide) -> Nat:
  Nat.mul(Wide.pg(own9), Nt.Page.words())

# the words that a lane touches in no way, but for those of seen9: from the word 1 to its first one, those behind its piece, and the shut ones. The word 0 is the result of a turn: an end with no memory stores it
def Off(+own9: Wide) -> Ck.Spans():
  Con{Ck.Span{1n, 3n+Lw.Low.first(low(own9))}, Con{Ck.Span{Hi(own9), Wide.n9(own9)}, Os.Spans.of(Lw.Low.shut(low(own9)))}}

def rule(+own9: Wide) -> Ck.Rule:
  Ck.Rule{0n, Wide.looks(own9), Off(own9), Nil{}, None{}, True{}}

# the n words from a on are in the piece, and none is shut
def Free(+own9: Wide, +a: Nat, +n: Nat) -> Data:
  Sp.And(Lw.Free(low(own9), a, n), Sp.Le(Nat.add(n, a), Hi(own9)))

# the watched frames from w on, as in low_seen.bend, in the piece
def Watched(+own9: Wide, +w: Nat) -> Data:
  Sp.And(Lw.Watched(low(own9), w), Sp.Le(Nat.add(Rl.Watch.back(), w), Hi(own9)))

# the lane: what is shut is some of the places ks or between its watched frames, its nursery and its old space (Kin of low_seen.bend), and its piece has the most pages of g
def Side(+own9: Wide, +ks: List<&2, Sp.Spot>, +g: Hp.Eng, +c: Nat, +sn: Nat, +e: Nat, +o: Nat) -> Data:
  Sp.And(Lw.Side(low(own9), ks, c, sn, e, o), {Wide.pg(own9) == Hp.Eng.max(g) : Nat})

def State.next(+s: Nt.State) -> Nat:
  Ck.State.next(s)

def State.exp(+own9: Wide, s: Nt.State, e: Nt.Exp, ls: Words()) -> Maybe<&2, Nt.Wd>:
  Ck.State.exp(rule(own9), s, e, ls)

def State.exps(+own9: Wide, s: Nt.State, es: List<&2, Nt.Exp>, ls: Words()) -> Maybe<&2, Words()>:
  Ck.State.exps(rule(own9), s, es, ls)

def State.test(+own9: Wide, +s: Nt.State, o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +ls: Words()) -> Maybe<&2, Bool>:
  Ck.State.test(rule(own9), s, o, x, y, ls)

def Exp.run(+own9: Wide, e: Nt.Exp, +ls: Words(), +m: Words(), +gs: Words(), +pages: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.run(rule(own9), e, ls, m, gs, pages)

def Exp.runs(+own9: Wide, es: List<&2, Nt.Exp>, +ls: Words(), +m: Words(), +gs: Words(), +pages: Nat) -> Maybe<&2, Words()>:
  Ck.Exp.runs(rule(own9), es, ls, m, gs, pages)

def Exp.load.run(+own9: Wide, m: Words(), pages: Nat, w: Maybe<&2, Nt.Wd>, i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.load.run(rule(own9), m, pages, w, i)

def Exp.field.run(+own9: Wide, m: Words(), pages: Nat, k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.field.run(rule(own9), m, pages, k, w, i)

def Exp.field.if(+own9: Wide, ok: Bool, m: Words(), pages: Nat, w: Nt.Wd, i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.field.if(rule(own9), ok, m, pages, w, i)

def Exp.byte.run(+own9: Wide, m: Words(), pages: Nat, a: Maybe<&2, Nt.Wd>, x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.byte.run(rule(own9), m, pages, a, x)

def Mem.load(+own9: Wide, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Mem.load(rule(own9), m, pages, w, i)

def Mem.byte(+own9: Wide, m: Words(), pages: Nat, p: Nt.Place) -> Maybe<&2, Nt.Wd>:
  Ck.Mem.byte(rule(own9), m, pages, p)

def Ins.run(+own9: Wide, n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ck.Ins.run(rule(own9), n, c, ls, s, fs)

def Go(+own9: Wide, +p: Nat, +f: Nt.Fn, +b: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ck.Call.run(rule(own9), f, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(rule(own9), p, b, ws2, s0, fs))

def State.store(+own9: Wide, +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.State>:
  Ck.State.store(rule(own9), s, a, w)

def State.put(+own9: Wide, +s: Nt.State, p: Nt.Place, b: Word(8n)) -> Maybe<&2, Nt.State>:
  Ck.State.put(rule(own9), s, p, b)

def State.put.of(+own9: Wide, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> Maybe<&2, Nt.State>:
  Ck.State.put.of(rule(own9), w, s, a)

def State.cell(+own9: Wide, +s: Nt.State, +t: Nt.Cell, +ws: Words()) -> Nt.Made:
  Ck.State.cell(rule(own9), s, t, ws)

def Leg.run(+own9: Wide, n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Cs.Run(rule(own9), n, c, ls, s, fs)

# ../../Native/proofs/checked_passes.bend
def Pass.run(+own9: Wide, +p: Nat, f: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Pc.Fn.run(rule(own9), p, f, ws, s, fs)

def Passes(+own9: Wide, n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +g: P.Stop) -> Data:
  Pc.Passes(rule(own9), n, c, ls, s, fs, g)

# The checks
# ----------

def past.hi(+own9: Wide, +x: Nat, +h: Sp.Le(1n+x, Hi(own9)), +e: {Ck.In(Os.Spans.of(Lw.Low.shut(low(own9))), x) == False{} : Bool}) -> {Ck.In(Con{Ck.Span{Hi(own9), Wide.n9(own9)}, Os.Spans.of(Lw.Low.shut(low(own9)))}, x) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(Hi(own9), x), False{}, Ch.le.no(x, Hi(own9), h)) : {((_ && Nat.is_lt(x, Nat.add(Wide.n9(own9), Hi(own9)))) || Ck.In(Os.Spans.of(Lw.Low.shut(low(own9))), x)) == False{} : Bool}
  e

def lt.no(x: Nat, b: Nat, h: Sp.Le(b, x)) -> {Nat.is_lt(x, b) == False{} : Bool}:
  match x b h:
    case _ 0n _:
      {==}
    case 0n 1n+_ h0:
      K.ff({Nat.is_lt(0n, 1n) == False{} : Bool}, h0)
    case 1n+q 1n+c h0:
      lt.no(q, c, h0)

def past.lo(+w: Nat, +x: Nat, +rest: Bool, +h: Sp.Le(4n+w, x), +e: {rest == False{} : Bool}) -> {((Nat.is_le(1n, x) && Nat.is_lt(x, Nat.add(3n+w, 1n))) || rest) == False{} : Bool}:
  Lw.or.none(Nat.is_le(1n, x) && Nat.is_lt(x, Nat.add(3n+w, 1n)), rest, Lw.in.past(Nat.is_le(1n, x), Nat.is_lt(x, Nat.add(3n+w, 1n)), (%K.add.comm(1n, 3n+w) : {Nat.is_lt(x, _) == False{} : Bool}; lt.no(x, 4n+w, h))), e)

def past(+own9: Wide, +x: Nat, +l: Sp.Le(Lo(own9), x), nk: Free(own9, x, 1n)) -> {Ck.In(Off(own9), x) == False{} : Bool}:
  (+f, +h) = nk
  past.lo(Lw.Low.first(low(own9)), x, Ck.In(Con{Ck.Span{Hi(own9), Wide.n9(own9)}, Os.Spans.of(Lw.Low.shut(low(own9)))}, x), l, past.hi(own9, x, h, Lw.out.of(Lw.Low.shut(low(own9)), x, f)))

def may(+own9: Wide, +x: Nat, +h: Sp.Le(Lo(own9), x), +nk: Free(own9, x, 1n)) -> {Ck.Ok(rule(own9), x) == True{} : Bool}:
  +a = Bool.not(Ck.In(Off(own9), x))
  Cm.or.left(Nat.is_le(0n, x) && (Nat.is_le(1n, x) && a), Ck.In(Wide.looks(own9), x), Lw.and.two(Nat.is_le(0n, x), Nat.is_le(1n, x) && a, K.le.of_zero(x), Lw.and.two(Nat.is_le(1n, x), a, K.le.trans(1n, Lo(own9), x, K.le.of_zero(3n+Lw.Low.first(low(own9))), h), Lw.not.of(Ck.In(Off(own9), x), past(own9, x, h, nk)))))

def put.of(+own9: Wide, +x: Nat, +h: Sp.Le(Lo(own9), x), +nk: Free(own9, x, 1n), +f: Lw.Free(low(own9), x, 1n)) -> {Ck.Put.ok(rule(own9), x) == True{} : Bool}:
  +a = Ck.In(Off(own9), x)
  Lw.and.two(Nat.is_le(0n, x), Bool.not(a) && True{}, K.le.of_zero(x), Lw.and.two(Bool.not(a), True{}, Lw.not.of(a, past(own9, x, h, nk)), {==}))

def put(+own9: Wide, +x: Nat, +h: Sp.Le(Lo(own9), x), +nk: Free(own9, x, 1n)) -> {Ck.Put.ok(rule(own9), x) == True{} : Bool}:
  put.of(own9, x, h, nk, L.fst(Lw.Free(low(own9), x, 1n), Sp.Le(1n+x, Hi(own9)), nk))

def cut(+own9: Wide, +b: Nat, +n: Nat, +i: Nat, +p: Nat, +le: Sp.Le(Nat.add(i, p), n), h: Free(own9, b, n)) -> Free(own9, Nat.add(i, b), p):
  (+f, +hi) = h
  (Lw.cut(low(own9), b, n, i, p, le, f), L.lin([i, p, n, b, Hi(own9)], L.P{L.V{1n}, L.P{L.V{0n}, L.V{3n}}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}], (le, (hi, Unit{})), {==}))

def two(+own9: Wide, +x: Nat, +h: Sp.Le(Lo(own9), x)) -> Sp.Le(2n, x):
  K.le.trans(2n, Lo(own9), x, K.le.of_zero(2n+Lw.Low.first(low(own9))), h)

def four(+own9: Wide, +x: Nat, +h: Sp.Le(Lo(own9), x)) -> Sp.Le(4n, x):
  K.le.trans(4n, Lo(own9), x, K.le.of_zero(Lw.Low.first(low(own9))), h)

# The lane
# --------

def side.low(+own9: Wide, +ks: List<&2, Sp.Spot>, +g: Hp.Eng, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, h: Side(own9, ks, g, c, sn, e, o)) -> Lw.Side(low(own9), ks, c, sn, e, o):
  (s, _) = h
  s

def side.pages(+own9: Wide, +ks: List<&2, Sp.Spot>, +g: Hp.Eng, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, h: Side(own9, ks, g, c, sn, e, o)) -> {Wide.pg(own9) == Hp.Eng.max(g) : Nat}:
  (_, p) = h
  p

def side.later(+own9: Wide, +ks: List<&2, Sp.Spot>, +g: Hp.Eng, +h: Hp.Eng, +gr: Ne.Grown(g, h), +c: Nat, +sn: Nat, +e: Nat, +o: Nat, s: Side(own9, ks, g, c, sn, e, o)) -> Side(own9, ks, h, c, sn, e, o):
  (+a, +p) = s
  (a, Equal.trans(Nat, Wide.pg(own9), Hp.Eng.max(g), Hp.Eng.max(h), p, Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr))))

def side.end(+own9: Wide, +ks: List<&2, Sp.Spot>, +g: Hp.Eng, +end: Nat, +ok: Ne.Engine(g), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, s: Side(own9, ks, g, c, sn, e, o)) -> Sp.Le(end, Hi(own9)):
  (_, +p) = s
  %Equal.sym(Nat, Wide.pg(own9), Hp.Eng.max(g), p) : Sp.Le(end, Nat.mul(_, Nt.Page.words()))
  Rm.end.most(g, end, ok, pg)

def lane.count(+own9: Wide, +ks: List<&2, Sp.Spot>, +w: Nat, +g: Hp.Eng, +sn: Nat, +e: Nat, +o: Nat, +ak: Hp.Spots.apart(ks, w, Rl.Watch.back()), +sk9: Side(own9, ks, g, Nat.add(Rl.Watch.back(), w), sn, e, o), +hb: Sp.Le(Nat.add(Rl.Watch.back(), w), Hi(own9))) -> Free(own9, w, 1n):
  (Lw.lane.count(low(own9), ks, w, sn, e, o, ak, side.low(own9, ks, g, Nat.add(Rl.Watch.back(), w), sn, e, o, sk9)), K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), Hi(own9), L.le.right(1n, Rl.Watch.back(), w, {==}), hb))

def watched.first(+own9: Wide, +w: Nat, h: Watched(own9, w)) -> Free(own9, w, 1n):
  (a, +b) = h
  (Lw.watched.first(low(own9), w, a), K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), Hi(own9), L.le.right(1n, Rl.Watch.back(), w, {==}), b))

def seen.looks(own9: Wide, +x: Nat, +h: {Ck.In(Lw.Low.seen(low(own9)), x) == True{} : Bool}) -> {Ck.In(Wide.looks(own9), x) == True{} : Bool}:
  match own9 h:
    case Wide{+l, +s, _, _} +h:
      +a = {Nat.is_le(Lw.Low.cap(l), x) && Nat.is_lt(x, 1n+Lw.Low.cap(l)) : Bool}
      Cm.or.left(a, Ck.In(s, x), Equal.trans(Bool, a, Bool.or(a, False{}), True{}, Equal.sym(Bool, Bool.or(a, False{}), a, K.or.f(a)), h))

def watched.cap(+own9: Wide, +w: Nat, h: Watched(own9, w)) -> {Ck.In(Wide.looks(own9), Nat.add(959n, w)) == True{} : Bool}:
  (a, _) = h
  seen.looks(own9, Nat.add(959n, w), Lw.watched.cap(low(own9), w, a))

def seen(+own9: Wide, +x: Nat, +h: {Ck.In(Wide.looks(own9), x) == True{} : Bool}) -> {Ck.Ok(rule(own9), x) == True{} : Bool}:
  Cm.or.right(Nat.is_le(0n, x) && (Nat.is_le(1n, x) && Bool.not(Ck.In(Off(own9), x))), Ck.In(Wide.looks(own9), x), h)

# LEMMAS: a load and a store there are those of ../../Native/impl.bend
def load.of(+own9: Wide, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat, +r: Maybe<&2, Nt.Wd>, +h: Sp.Le(Lo(own9), Ck.Adr(w, i)), +nk: Free(own9, Ck.Adr(w, i), 1n), e: {Nt.Mem.load(m, pages, w, i) == r : Maybe<&2, Nt.Wd>}) -> {Mem.load(own9, m, pages, w, i) == r : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Ck.Ok(rule(own9), Ck.Adr(w, i)), True{}, may(own9, Ck.Adr(w, i), h, nk)) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pages, w, i), None{}) == r : Maybe<&2, Nt.Wd>}
  e

def store.of(+own9: Wide, +s: Nt.State, +a: Nat, +w: Nt.Wd, +r: Maybe<&2, Nt.State>, +h: Sp.Le(Lo(own9), a), +nk: Free(own9, a, 1n), e: {Nt.State.store(s, a, w) == r : Maybe<&2, Nt.State>}) -> {State.store(own9, s, a, w) == r : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Ck.Put.ok(rule(own9), a), True{}, put(own9, a, h, nk)) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(s, a, w), None{}) == r : Maybe<&2, Nt.State>}
  e

# LEMMA: own_heap.bend, locs.run
def locs.run(+own9: Wide, +o: Ow.Own, vs: Words(), +i: Nat, +es: List<&2, Nt.Exp>, +vs2: Words(), +ls: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, h: Ll.Gets(ls, i, vs), +e: {State.exps(own9, Ow.state(o, m, r, g), es, ls) == Some{vs2} : Maybe<&2, Words()>}) ->
  {State.exps(own9, Ow.state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(vs), i, es), ls) == Some{Ll.app(vs, vs2)} : Maybe<&2, Words()>}:
  match vs h:
    case Nil{} _:
      e
    case Con{+w, +rest} Tuple{a, t}:
      Ll.cons.to(Nt.Wds.get(ls, i), State.exps(own9, Ow.state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(rest), 1n+i, es), ls), w, Ll.app(rest, vs2), a, locs.run(own9, o, rest, 1n+i, es, vs2, ls, m, r, g, t, e))

# From the piece to the memory
# ----------------------------

def more.seen(own9: Wide) -> Cm.Within(Lw.Low.seen(low(own9)), Wide.looks(own9)):
  match own9:
    case Wide{+l, _, _, _}:
      (Inl{({==}, {==})}, Unit{})

def more(+own9: Wide) -> Cm.More(Ch.High(Lo(own9), Lw.Low.seen(low(own9)), Os.Spans.of(Lw.Low.shut(low(own9))), Os.Spans.of(Lw.Low.shut(low(own9))), None{}, True{}, Wide.pg(own9), Wide.n9(own9)), rule(own9)):
  (K.le.of_zero(Lo(own9)), (more.seen(own9), ((Inl{(%Equal.sym(Nat, Nat.add(3n+Lw.Low.first(low(own9)), 1n), 4n+Lw.Low.first(low(own9)), K.add.comm(3n+Lw.Low.first(low(own9)), 1n)) : Sp.Le(_, Lo(own9)); K.le.refl(Lo(own9)))}, (Inr{Inl{(K.le.refl(Hi(own9)), K.le.refl(Nat.add(Wide.n9(own9), Hi(own9))))}}, Cm.cover.of(Os.Spans.of(Lw.Low.shut(low(own9))), Con{Ck.Span{Hi(own9), Wide.n9(own9)}, Os.Spans.of(Lw.Low.shut(low(own9)))}, Lo(own9), Cm.within.more(Os.Spans.of(Lw.Low.shut(low(own9))), Os.Spans.of(Lw.Low.shut(low(own9))), Ck.Span{Hi(own9), Wide.n9(own9)}, Cm.within.refl(Os.Spans.of(Lw.Low.shut(low(own9)))))))), (Unit{}, ({==}, {==})))))

def ret.sub(+a: Nt.Res, +b: Nt.Res, +w: Nt.Wd, +t: Nt.State, +e: {a == Nt.Res.ret{w, t} : Nt.Res}, h: Cm.Sub(a, b)) -> {b == Nt.Res.ret{w, t} : Nt.Res}:
  match h:
    case Inl{+z}:
      K.ff({b == Nt.Res.ret{w, t} : Nt.Res}, (%e : {Cm.Bad(_) == True{} : Bool}; z))
    case Inr{+z}:
      Equal.trans(Nt.Res, b, a, Nt.Res.ret{w, t}, Equal.sym(Nt.Res, a, b, z), e)

def fit(+own9: Wide, +ks: List<&2, Sp.Spot>, +m: Words(), r: Sp.Regs, +g: Hp.Eng, +us: Words(), +ok: Ne.Engine(g), +c: Nat, +sn: Nat, +e: Nat, +o: Nat, +s: Side(own9, ks, g, c, sn, e, o)) -> Ch.Fit(Wide.pg(own9), Lm.St(m, r, g, us)):
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      %Equal.sym(Nat, Wide.pg(own9), Hp.Eng.max(g), side.pages(own9, ks, g, c, sn, e, o, s)) : Sp.And(Sp.Le(Hp.Eng.pages(g), _), Sp.Le(Hp.Eng.max(g), _))
      (Re.engine.le(g, ok), K.le.refl(Hp.Eng.max(g)))

# FACT
def lift(+own9: Wide, +n: Nat, d: Maybe<&2, Nt.Ins>, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +fit: Ch.Fit(Wide.pg(own9), s), +e: {Nt.Res.code(d, c => Lw.Ins.run(low(own9), n, c, ls, s, fs)) == Nt.Res.ret{w, t} : Nt.Res}) -> {Nt.Res.code(d, c => Ins.run(own9, n, c, ls, s, fs)) == Nt.Res.ret{w, t} : Nt.Res}:
  match d:
    case None{}:
      e
    case Some{+c}:
      +a = Lw.Ins.run(low(own9), n, c, ls, s, fs)
      +b = Ck.Ins.run(Ch.High(Lo(own9), Lw.Low.seen(low(own9)), Os.Spans.of(Lw.Low.shut(low(own9))), Os.Spans.of(Lw.Low.shut(low(own9))), None{}, True{}, Wide.pg(own9), Wide.n9(own9)), n, c, ls, s, fs)
      +h = L.fst({a == b : Nt.Res}, Ch.Fitted(Wide.pg(own9), a), Ch.ins(Lo(own9), Lw.Low.seen(low(own9)), Os.Spans.of(Lw.Low.shut(low(own9))), Os.Spans.of(Lw.Low.shut(low(own9))), None{}, True{}, Wide.pg(own9), Wide.n9(own9), n, c, ls, s, fs, fit))
      ret.sub(b, Ins.run(own9, n, c, ls, s, fs), w, t, Equal.trans(Nt.Res, b, a, Nt.Res.ret{w, t}, Equal.sym(Nt.Res, a, b, h), e), Cm.ins(Ch.High(Lo(own9), Lw.Low.seen(low(own9)), Os.Spans.of(Lw.Low.shut(low(own9))), Os.Spans.of(Lw.Low.shut(low(own9))), None{}, True{}, Wide.pg(own9), Wide.n9(own9)), rule(own9), more(own9), n, c, ls, s, fs))
