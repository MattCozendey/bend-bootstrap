# A run in words from a place on
# ==============================
#
# The runs of ../../Native/proofs/checked.bend with the rule that no word before 4n+w9 is loaded, stored or made, and none of the places ks9 is loaded or stored. A collection of a lane is such a run, from the list of watched frames on (../../../Targets/Spirv/Build/proofs/seen_col).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ../../Native/proofs/checked_same.bend as Cs
import ../../Native/proofs/checked_more.bend as Cm
import ../../Native/proofs/leg.bend as Lg
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_locals.bend as Ll
import ./own_heap.bend as Ow
import ./own_seen.bend as Os
import ./gc_ensure.bend as Ne
import ./gc_ops.bend as Oo
import ./gc_inv.bend as In
import ./gc_sim.bend as Sm
import ./gc_marks.bend as Mk
import ./gc_lin.bend as L
import ../lanes.bend as Rl
import ./lane_shown.bend as Sh
import ./lane_scan.bend as Ln
import ./lane_whole.bend as W
import ./lane_rooted.bend as Ro
import ./lane_gather.bend as G
import ./gc_room.bend as Rm
import ./lane_collected.bend as Lcd
import ../../Native/proofs/view.bend as Nv
import ../../Select/impl.bend as Sl
import ./gc_keep.bend as Kp

def Words() -> Data:
  List<&2, Nt.Wd>

# cap9: a word that it loads but does not store, though it is in one of ks9: the last one of the watched frames, which says how many of them a collection keeps. w9: the first word that it may touch is 4n+w9. ks9: the places that it neither loads nor stores, though they are behind this word: the shown cells, and the words between its nursery and its old space, where the pieces of other lanes are
type Low is Data:
  Low{w9: Nat, ks9: List<&2, Sp.Spot>, cap9: Nat}

def Low.first(o: Low) -> Nat:
  match o:
    case Low{w, _, _}:
      w

def Low.shut(o: Low) -> List<&2, Sp.Spot>:
  match o:
    case Low{_, ks, _}:
      ks

def Low.cap(o: Low) -> Nat:
  match o:
    case Low{_, _, c}:
      c

def Low.seen(+o: Low) -> Ck.Spans():
  Con{Ck.Span{Low.cap(o), 1n}, Nil{}}

def Lo(+own9: Low) -> Nat:
  4n+Low.first(own9)

def rule(+own9: Low) -> Ck.Rule:
  Ck.Rule{Lo(own9), Low.seen(own9), Os.Spans.of(Low.shut(own9)), Os.Spans.of(Low.shut(own9)), None{}, True{}}

# the n words from w on are free but for the last one, which is the word cap9
def Watched(+own9: Low, +w: Nat) -> Data:
  Sp.And(Hp.Spots.apart(Low.shut(own9), w, 959n), {1n+Low.cap(own9) == Nat.add(Rl.Watch.back(), w) : Nat})

# none of the n words from a on is shut
def Free(+own9: Low, +a: Nat, +n: Nat) -> Data:
  Hp.Spots.apart(Low.shut(own9), a, n)

# nor one that a scan of the zone z touches
def Far(+own9: Low, z: In.Zone) -> Data:
  match z:
    case In.Zone{+lo, +hi, +at, _, +ens, _, _, _, _, _}:
      Sm.Spots.far(Low.shut(own9), lo, hi, at, ens)

def State.next(+s: Nt.State) -> Nat:
  Ck.State.next(s)

# The runs of the rule
# --------------------

def State.exp(+own9: Low, s: Nt.State, e: Nt.Exp, ls: Words()) -> Maybe<&2, Nt.Wd>:
  Ck.State.exp(rule(own9), s, e, ls)

def State.exps(+own9: Low, s: Nt.State, es: List<&2, Nt.Exp>, ls: Words()) -> Maybe<&2, Words()>:
  Ck.State.exps(rule(own9), s, es, ls)

def State.test(+own9: Low, +s: Nt.State, o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +ls: Words()) -> Maybe<&2, Bool>:
  Ck.State.test(rule(own9), s, o, x, y, ls)

def Exp.run(+own9: Low, e: Nt.Exp, +ls: Words(), +m: Words(), +gs: Words(), +pages: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.run(rule(own9), e, ls, m, gs, pages)

def Exp.runs(+own9: Low, es: List<&2, Nt.Exp>, +ls: Words(), +m: Words(), +gs: Words(), +pages: Nat) -> Maybe<&2, Words()>:
  Ck.Exp.runs(rule(own9), es, ls, m, gs, pages)

def Exp.load.run(+own9: Low, m: Words(), pages: Nat, w: Maybe<&2, Nt.Wd>, i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.load.run(rule(own9), m, pages, w, i)

def Exp.field.run(+own9: Low, m: Words(), pages: Nat, k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.field.run(rule(own9), m, pages, k, w, i)

def Exp.field.if(+own9: Low, ok: Bool, m: Words(), pages: Nat, w: Nt.Wd, i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.field.if(rule(own9), ok, m, pages, w, i)

def Exp.byte.run(+own9: Low, m: Words(), pages: Nat, a: Maybe<&2, Nt.Wd>, x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.byte.run(rule(own9), m, pages, a, x)

def Mem.load(+own9: Low, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Mem.load(rule(own9), m, pages, w, i)

def Mem.byte(+own9: Low, m: Words(), pages: Nat, p: Nt.Place) -> Maybe<&2, Nt.Wd>:
  Ck.Mem.byte(rule(own9), m, pages, p)

def Ins.run(+own9: Low, n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ck.Ins.run(rule(own9), n, c, ls, s, fs)

# a call of f, of the code b, also one that comes to a mark
def Go(+own9: Low, +p: Nat, +f: Nt.Fn, +b: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ck.Call.run(rule(own9), f, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(rule(own9), p, b, ws2, s0, fs))

def State.store(+own9: Low, +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.State>:
  Ck.State.store(rule(own9), s, a, w)

def State.put(+own9: Low, +s: Nt.State, p: Nt.Place, b: Word(8n)) -> Maybe<&2, Nt.State>:
  Ck.State.put(rule(own9), s, p, b)

def State.put.of(+own9: Low, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> Maybe<&2, Nt.State>:
  Ck.State.put.of(rule(own9), w, s, a)

def State.cell(+own9: Low, +s: Nt.State, +t: Nt.Cell, +ws: Words()) -> Nt.Made:
  Ck.State.cell(rule(own9), s, t, ws)

# leg.bend, run
def Leg.run(+own9: Low, n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Cs.Run(rule(own9), n, c, ls, s, fs)

# FACT: a run in the places of the lane that is not wrong is the run
def leg.same(+own9: Low, +n: Nat, +c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Cs.Sub(Leg.run(own9, n, c, ls, s, fs), Lg.run(n, c, ls, s, fs)):
  Cs.leg(rule(own9), n, c, ls, s, fs)

# arr_row.bend, State.at
def State.at(+own9: Low, s: Nt.State, +a: Nat) -> Maybe<&2, Nt.Wd>:
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n)

# The checks
# ----------

def and.two(a: Bool, +b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  match a:
    case True{}:
      g
    case False{}:
      K.ff({(False{} && b) == True{} : Bool}, h)

def or.one(a: Bool, h: {a == True{} : Bool}) -> {(a || False{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def in.not(a: Bool, +b: Bool, h: {a == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({(True{} && b) == False{} : Bool}, h)
    case False{}:
      {==}

def in.past(a: Bool, +b: Bool, h: {b == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.none(a: Bool, +b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({(True{} || b) == False{} : Bool}, h)
    case False{}:
      g

def out.one(+b: Nat, +k: Nat, +x: Nat, h: Sp.Alt(Sp.Le(1n+x, b), Sp.Le(Nat.add(k, b), x))) -> {(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(k, b))) == False{} : Bool}:
  match h:
    case Inl{+l}:
      in.not(Nat.is_le(b, x), Nat.is_lt(x, Nat.add(k, b)), Ne.not.le(b, x, l))
    case Inr{+l}:
      in.past(Nat.is_le(b, x), Nat.is_lt(x, Nat.add(k, b)), Oo.not.lt(x, Nat.add(k, b), l))

def out.of(ps: List<&2, Sp.Spot>, +x: Nat, h: Hp.Spots.apart(ps, x, 1n)) -> {Ck.In(Os.Spans.of(ps), x) == False{} : Bool}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{a, r}:
      or.none(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(k, b)), Ck.In(Os.Spans.of(rest), x), out.one(b, k, x, a), out.of(rest, x, r))

def not.of(a: Bool, h: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case True{}:
      K.ft({Bool.not(True{}) == True{} : Bool}, h)
    case False{}:
      {==}

def outside(+own9: Low, +x: Nat, +nk: Free(own9, x, 1n)) -> {Bool.not(Ck.In(Os.Spans.of(Low.shut(own9)), x)) == True{} : Bool}:
  not.of(Ck.In(Os.Spans.of(Low.shut(own9)), x), out.of(Low.shut(own9), x, nk))

# a free word from there on may be loaded, and stored
def may(+own9: Low, +x: Nat, +h: Sp.Le(Lo(own9), x), +nk: Free(own9, x, 1n)) -> {Ck.Ok(rule(own9), x) == True{} : Bool}:
  +a = Bool.not(Ck.In(Os.Spans.of(Low.shut(own9)), x))
  Cm.or.left(Nat.is_le(Lo(own9), x) && (Nat.is_le(1n, x) && a), Ck.In(Low.seen(own9), x), and.two(Nat.is_le(Lo(own9), x), Nat.is_le(1n, x) && a, h, and.two(Nat.is_le(1n, x), a, K.le.trans(1n, Lo(own9), x, K.le.of_zero(3n+Low.first(own9)), h), outside(own9, x, nk))))

def put(+own9: Low, +x: Nat, +h: Sp.Le(Lo(own9), x), +nk: Free(own9, x, 1n)) -> {Ck.Put.ok(rule(own9), x) == True{} : Bool}:
  +a = Bool.not(Ck.In(Os.Spans.of(Low.shut(own9)), x))
  and.two(Nat.is_le(Lo(own9), x), a && a, h, and.two(a, a, outside(own9, x, nk), outside(own9, x, nk)))

# a part of free words is free
def cut.of(ps: List<&2, Sp.Spot>, +b: Nat, +n: Nat, +i: Nat, +p: Nat, +le: Sp.Le(Nat.add(i, p), n), h: Hp.Spots.apart(ps, b, n)) -> Hp.Spots.apart(ps, Nat.add(i, b), p):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{Inl{+l}, r}:
      (Inl{L.lin([i, p, n, b, a], L.P{L.V{1n}, L.P{L.V{0n}, L.V{3n}}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}], (le, (l, Unit{})), {==})}, cut.of(rest, b, n, i, p, le, r))
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{Inr{+l}, r}:
      (Inr{K.le.trans(Nat.add(k, a), b, Nat.add(i, b), l, L.le.up(i, b))}, cut.of(rest, b, n, i, p, le, r))

def cut(+own9: Low, +b: Nat, +n: Nat, +i: Nat, +p: Nat, +le: Sp.Le(Nat.add(i, p), n), +h: Free(own9, b, n)) -> Free(own9, Nat.add(i, b), p):
  cut.of(Low.shut(own9), b, n, i, p, le, h)

# none of the words from a up to y is shut
def Till.of(ps: List<&2, Sp.Spot>, +a: Nat, +y: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+b, +k}, rest}:
      Sp.And(Sp.Alt(Sp.Le(y, b), Sp.Le(Nat.add(k, b), a)), Till.of(rest, a, y))

def Till(+own9: Low, +a: Nat, +y: Nat) -> Data:
  Till.of(Low.shut(own9), a, y)

def till.up.of(ps: List<&2, Sp.Spot>, +a: Nat, +y: Nat, +i: Nat, h: Till.of(ps, a, y)) -> Till.of(ps, Nat.add(i, a), y):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inl{+l}, r}:
      (Inl{l}, till.up.of(rest, a, y, i, r))
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inr{+l}, r}:
      (Inr{K.le.trans(Nat.add(k, b), a, Nat.add(i, a), l, L.le.up(i, a))}, till.up.of(rest, a, y, i, r))

def till.up(+own9: Low, +a: Nat, +y: Nat, +i: Nat, +h: Till(own9, a, y)) -> Till(own9, Nat.add(i, a), y):
  till.up.of(Low.shut(own9), a, y, i, h)

def till.free.of(ps: List<&2, Sp.Spot>, +a: Nat, +y: Nat, +n: Nat, +le: Sp.Le(Nat.add(n, a), y), h: Till.of(ps, a, y)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inl{+l}, r}:
      (Inl{K.le.trans(Nat.add(n, a), y, b, le, l)}, till.free.of(rest, a, y, n, le, r))
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inr{+l}, r}:
      (Inr{l}, till.free.of(rest, a, y, n, le, r))

def till.free(+own9: Low, +a: Nat, +y: Nat, +n: Nat, +le: Sp.Le(Nat.add(n, a), y), +h: Till(own9, a, y)) -> Free(own9, a, n):
  till.free.of(Low.shut(own9), a, y, n, le, h)

# words that a scan touches: a cell between lo and hi, and what is from at on
def far.cell(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +a: Nat, +l: Sp.Le(lo, a), +h: Sp.Le(1n+a, hi), f: Sm.Spots.far(ps, lo, hi, at, ens)) -> Hp.Spots.apart(ps, a, 1n):
  match ps f:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inl{+e}, Tuple{_, r}}:
      (Inr{K.le.trans(Nat.add(k, b), lo, a, e, l)}, far.cell(rest, lo, hi, at, ens, a, l, h, r))
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inr{+e}, Tuple{_, r}}:
      (Inl{K.le.trans(1n+a, hi, b, h, e)}, far.cell(rest, lo, hi, at, ens, a, l, h, r))

def far.high(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +a: Nat, +n: Nat, +l: Sp.Le(at, a), +h: Sp.Le(Nat.add(n, a), ens), f: Sm.Spots.far(ps, lo, hi, at, ens)) -> Hp.Spots.apart(ps, a, n):
  match ps f:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{_, Tuple{Inl{+e}, r}}:
      (Inr{K.le.trans(Nat.add(k, b), at, a, e, l)}, far.high(rest, lo, hi, at, ens, a, n, l, h, r))
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{_, Tuple{Inr{Tuple{_, Tuple{+e, _}}}, r}}:
      (Inl{K.le.trans(Nat.add(n, a), ens, b, h, e)}, far.high(rest, lo, hi, at, ens, a, n, l, h, r))

def zone.cell(+own9: Low, z: In.Zone, +a: Nat, f: Far(own9, z), r: In.Zone.in(z, a)) -> Free(own9, a, 1n):
  match z f r:
    case In.Zone{+lo, +hi, +at, _, +ens, _, _, _, _, _} f0 Tuple{+l, +h}:
      far.cell(Low.shut(own9), lo, hi, at, ens, a, l, h, f0)

def zone.slot(+own9: Low, z: In.Zone, +h: Words(), +m: Words(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +b: Nat, +n: Nat, f: Far(own9, z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +ib: Sp.Le(i, b), +le: Sp.Le(Nat.add(n, b), top)) -> Free(own9, b, n):
  match z f inv:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} f0 Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+te, Tuple{+ij, _}}}}}}}:
      +ai = {(%ij : Sp.Le(at, _); L.le.up(j, at)) : Sp.Le(at, i)}
      far.high(Low.shut(own9), lo, hi, at, ens, b, n, K.le.trans(at, i, b, ai, ib), K.le.trans(Nat.add(n, b), top, ens, le, K.le.trans(top, Nat.add(Mk.Left(new, m), top), ens, L.le.up(Mk.Left(new, m), top), te)), f0)

def two(+own9: Low, +x: Nat, +h: Sp.Le(Lo(own9), x)) -> Sp.Le(2n, x):
  K.le.trans(2n, Lo(own9), x, K.le.of_zero(2n+Low.first(own9)), h)

def four(+own9: Low, +x: Nat, +h: Sp.Le(Lo(own9), x)) -> Sp.Le(4n, x):
  K.le.trans(4n, Lo(own9), x, K.le.of_zero(Low.first(own9)), h)

# The shut places at the lane
# ---------------------------
#
# ks: the places where a lane never writes

# the n words from b on are after c or start with the word before it, end at o, and do not meet the words from sn to e
def Mid(+c: Nat, +sn: Nat, +e: Nat, +o: Nat, +b: Nat, +n: Nat) -> Data:
  Sp.And(Sp.Le(c, 1n+b), Sp.And(Sp.Le(Nat.add(n, b), o), Sp.Alt(Sp.Le(Nat.add(n, b), sn), Sp.Le(e, b))))

# each of js is one of ks, or it is between the watched frames and the nursery, or between the nursery and the old space. c: where the watched frames end. sn: where the nursery starts. e: where it ends. o: where the old space starts
def Kin(js: List<&2, Sp.Spot>, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+b, +n}, rest}:
      Sp.And(Sp.Alt(Sp.Spots.has(ks, b, n), Mid(c, sn, e, o, b, n)), Kin(rest, ks, c, sn, e, o))

def side.less(+sn: Nat, +e: Nat, +e2: Nat, +b: Nat, +n: Nat, +he: Sp.Le(e2, e), h: Sp.Alt(Sp.Le(Nat.add(n, b), sn), Sp.Le(e, b))) -> Sp.Alt(Sp.Le(Nat.add(n, b), sn), Sp.Le(e2, b)):
  match h:
    case Inl{g}:
      Inl{g}
    case Inr{g}:
      Inr{K.le.trans(e2, e, b, he, g)}

def mid.less(+c: Nat, +sn: Nat, +e: Nat, +o: Nat, +c2: Nat, +e2: Nat, +o2: Nat, +b: Nat, +n: Nat, +hc: Sp.Le(c2, c), +he: Sp.Le(e2, e), +ho: Sp.Le(o, o2), h: Mid(c, sn, e, o, b, n)) -> Mid(c2, sn, e2, o2, b, n):
  (+x, (+z, y)) = h
  (K.le.trans(c2, c, 1n+b, hc, x), (K.le.trans(Nat.add(n, b), o, o2, z, ho), side.less(sn, e, e2, b, n, he, y)))

def kin.less(js: List<&2, Sp.Spot>, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, +c2: Nat, +e2: Nat, +o2: Nat, +hc: Sp.Le(c2, c), +he: Sp.Le(e2, e), +ho: Sp.Le(o, o2), h: Kin(js, ks, c, sn, e, o)) -> Kin(js, ks, c2, sn, e2, o2):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{Inl{+g}, t}:
      (Inl{g}, kin.less(rest, ks, c, sn, e, o, c2, e2, o2, hc, he, ho, t))
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{Inr{g}, t}:
      (Inr{mid.less(c, sn, e, o, c2, e2, o2, b, n, hc, he, ho, g)}, kin.less(rest, ks, c, sn, e, o, c2, e2, o2, hc, he, ho, t))

# where nothing but the old space counts
def kin.old(js: List<&2, Sp.Spot>, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, h: Kin(js, ks, c, sn, e, o)) -> Kin(js, ks, 0n, 0n, 0n, o):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{Inl{+g}, t}:
      (Inl{g}, kin.old(rest, ks, c, sn, e, o, t))
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{Inr{Tuple{_, Tuple{z, _}}}, t}:
      (Inr{(K.le.of_zero(1n+b), (z, Inr{K.le.of_zero(b)}))}, kin.old(rest, ks, c, sn, e, o, t))

def kin.sub(js: List<&2, Sp.Spot>, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, h: Sh.Sub(js, ks)) -> Kin(js, ks, c, sn, e, o):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{g, t}:
      (Inl{g}, kin.sub(rest, ks, c, sn, e, o, t))

def has.right(ps: List<&2, Sp.Spot>, +ks: List<&2, Sp.Spot>, +b: Nat, +n: Nat, g: Sp.Spots.has(ks, b, n)) -> Sp.Spots.has(Kp.app(ps, ks), b, n):
  match ps:
    case Nil{}:
      g
    case Con{Sp.Spot{_, _}, rest}:
      Inr{has.right(rest, ks, b, n, g)}

def kin.right(js: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, h: Kin(js, ks, c, sn, e, o)) -> Kin(js, Kp.app(ps, ks), c, sn, e, o):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{Inl{g}, t}:
      (Inl{has.right(ps, ks, b, n, g)}, kin.right(rest, ps, ks, c, sn, e, o, t))
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{Inr{g}, t}:
      (Inr{g}, kin.right(rest, ps, ks, c, sn, e, o, t))

def apart.one(+a: Nat, +n: Nat, ks: List<&2, Sp.Spot>, +b: Nat, +k: Nat, h: Hp.Spots.apart(ks, a, n), g: Sp.Spots.has(ks, b, k)) -> Sp.Alt(Sp.Le(Nat.add(n, a), b), Sp.Le(Nat.add(k, b), a)):
  match ks h g:
    case Nil{} _ z:
      Empty.absurd(Sp.Alt(Sp.Le(Nat.add(n, a), b), Sp.Le(Nat.add(k, b), a)), z)
    case Con{Sp.Spot{+c, +j}, _} Tuple{e, _} Inl{Tuple{+p, +q}}:
      %p : Sp.Alt(Sp.Le(Nat.add(n, a), _), Sp.Le(Nat.add(k, _), a))
      %q : Sp.Alt(Sp.Le(Nat.add(n, a), c), Sp.Le(Nat.add(_, c), a))
      e
    case Con{_, rest} Tuple{_, r} Inr{z}:
      apart.one(a, n, rest, b, k, r, z)

def apart.kin(js: List<&2, Sp.Spot>, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, +a: Nat, +n: Nat, +h: Hp.Spots.apart(ks, a, n), +ac: Sp.Le(1n+Nat.add(n, a), c), s: Kin(js, ks, c, sn, e, o)) -> Hp.Spots.apart(js, a, n):
  match js s:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inl{g}, t}:
      (apart.one(a, n, ks, b, k, h, g), apart.kin(rest, ks, c, sn, e, o, a, n, h, ac, t))
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inr{Tuple{+g, _}}, t}:
      (Inl{K.le.trans(1n+Nat.add(n, a), c, 1n+b, ac, g)}, apart.kin(rest, ks, c, sn, e, o, a, n, h, ac, t))

def far.one(+lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, ks: List<&2, Sp.Spot>, +b: Nat, +k: Nat, h: Sm.Spots.far(ks, lo, hi, at, ens), g: Sp.Spots.has(ks, b, k)) -> Sm.Spots.far(Con{Sp.Spot{b, k}, Nil{}}, lo, hi, at, ens):
  match ks h g:
    case Nil{} _ z:
      Empty.absurd(Sm.Spots.far(Con{Sp.Spot{b, k}, Nil{}}, lo, hi, at, ens), z)
    case Con{Sp.Spot{+c, +j}, _} Tuple{x, Tuple{y, _}} Inl{Tuple{+p, +q}}:
      %p : Sm.Spots.far(Con{Sp.Spot{_, k}, Nil{}}, lo, hi, at, ens)
      %q : Sm.Spots.far(Con{Sp.Spot{c, _}, Nil{}}, lo, hi, at, ens)
      (x, (y, Unit{}))
    case Con{_, rest} Tuple{_, Tuple{_, r}} Inr{z}:
      far.one(lo, hi, at, ens, rest, b, k, r, z)

def far.join(+b: Nat, +k: Nat, +rest: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, h: Sm.Spots.far(Con{Sp.Spot{b, k}, Nil{}}, lo, hi, at, ens), g: Sm.Spots.far(rest, lo, hi, at, ens)) -> Sm.Spots.far(Con{Sp.Spot{b, k}, rest}, lo, hi, at, ens):
  (x, (y, _)) = h
  (x, (y, g))

# a scan of a nursery that ends before the words between, and of an old space behind them
def far.kin(js: List<&2, Sp.Spot>, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +hs: Sp.Le(sn, lo), +he: Sp.Le(hi, e), +ho: Sp.Le(o, at), +h: Sm.Spots.far(ks, lo, hi, at, ens), s: Kin(js, ks, c, sn, e, o)) -> Sm.Spots.far(js, lo, hi, at, ens):
  match js s:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inl{g}, t}:
      far.join(b, k, rest, lo, hi, at, ens, far.one(lo, hi, at, ens, ks, b, k, h, g), far.kin(rest, ks, c, sn, e, o, lo, hi, at, ens, hs, he, ho, h, t))
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inr{Tuple{_, Tuple{+l, Inl{+g}}}}, t}:
      far.join(b, k, rest, lo, hi, at, ens, (Inl{K.le.trans(Nat.add(k, b), sn, lo, g, hs)}, (Inl{K.le.trans(Nat.add(k, b), o, at, l, ho)}, Unit{})), far.kin(rest, ks, c, sn, e, o, lo, hi, at, ens, hs, he, ho, h, t))
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inr{Tuple{_, Tuple{+l, Inr{+g}}}}, t}:
      far.join(b, k, rest, lo, hi, at, ens, (Inr{K.le.trans(hi, e, b, he, g)}, (Inl{K.le.trans(Nat.add(k, b), o, at, l, ho)}, Unit{})), far.kin(rest, ks, c, sn, e, o, lo, hi, at, ens, hs, he, ho, h, t))

def outside.kin(js: List<&2, Sp.Spot>, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, +lo: Nat, +hi: Nat, +ho: Sp.Le(o, lo), +h: W.Outside(ks, lo, hi), s: Kin(js, ks, c, sn, e, o)) -> W.Outside(js, lo, hi):
  match js s:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inl{g}, t}:
      (W.outside.has(ks, lo, hi, b, k, h, g), outside.kin(rest, ks, c, sn, e, o, lo, hi, ho, h, t))
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inr{Tuple{_, Tuple{+l, _}}}, t}:
      (Inl{K.le.trans(Nat.add(k, b), o, lo, l, ho)}, outside.kin(rest, ks, c, sn, e, o, lo, hi, ho, h, t))

# what the rule knows of the lane with its watched frames before c
def Side(+own9: Low, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat) -> Data:
  Sp.And(Kin(Low.shut(own9), ks, c, sn, e, o), {1n+Low.cap(own9) == c : Nat})

def side.kin(+own9: Low, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, h: Side(own9, ks, c, sn, e, o)) -> Kin(Low.shut(own9), ks, c, sn, e, o):
  (a, _) = h
  a

def side.cap(+own9: Low, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, h: Side(own9, ks, c, sn, e, o)) -> {1n+Low.cap(own9) == c : Nat}:
  (_, e9) = h
  e9

def lane.watch(+own9: Low, +ks: List<&2, Sp.Spot>, +w: Nat, +sn: Nat, +e: Nat, +o: Nat, +a: Nat, +n: Nat, +ak: Hp.Spots.apart(ks, w, Rl.Watch.back()), +sk9: Side(own9, ks, Nat.add(Rl.Watch.back(), w), sn, e, o), +wa: Sp.Le(w, a), +le: Sp.Le(Nat.add(n, a), Nat.add(959n, w))) -> Free(own9, a, n):
  apart.kin(Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), sn, e, o, a, n, Ro.apart.part(ks, w, Rl.Watch.back(), a, n, ak, wa, K.le.trans(Nat.add(n, a), Nat.add(959n, w), Nat.add(Rl.Watch.back(), w), le, L.le.up(1n, Nat.add(959n, w)))), le, side.kin(own9, ks, Nat.add(Rl.Watch.back(), w), sn, e, o, sk9))

def lane.watched(+own9: Low, +ks: List<&2, Sp.Spot>, +w: Nat, +sn: Nat, +e: Nat, +o: Nat, +ak: Hp.Spots.apart(ks, w, Rl.Watch.back()), +sk9: Side(own9, ks, Nat.add(Rl.Watch.back(), w), sn, e, o)) -> Watched(own9, w):
  (lane.watch(own9, ks, w, sn, e, o, w, 959n, ak, sk9, K.le.refl(w), K.le.refl(Nat.add(959n, w))), side.cap(own9, ks, Nat.add(Rl.Watch.back(), w), sn, e, o, sk9))

def lane.count(+own9: Low, +ks: List<&2, Sp.Spot>, +w: Nat, +sn: Nat, +e: Nat, +o: Nat, +ak: Hp.Spots.apart(ks, w, Rl.Watch.back()), +sk9: Side(own9, ks, Nat.add(Rl.Watch.back(), w), sn, e, o)) -> Free(own9, w, 1n):
  lane.watch(own9, ks, w, sn, e, o, w, 1n, ak, sk9, K.le.refl(w), L.le.right(1n, 959n, w, {==}))

def lane.back(+own9: Low, +ks: List<&2, Sp.Spot>, +w: Nat, +sn: Nat, +e: Nat, +o: Nat, +j: Nat, +st: Nat, +js: Sp.Le(j, 64n), +base: Sp.Le(Nat.add(Rl.Watch.back(), w), st), +ak: Hp.Spots.apart(ks, w, Rl.Watch.back()), +sk9: Side(own9, ks, Nat.add(Rl.Watch.back(), w), sn, e, o)) -> Free(own9, 1n+w, j):
  lane.watch(own9, ks, w, sn, e, o, 1n+w, j, ak, sk9, L.le.up(1n, w), Ro.watch.end(w, j, st, js, base))

# the first of the watched frames is free, and the last word may be loaded
def watched.first(+own9: Low, +w: Nat, h: Watched(own9, w)) -> Free(own9, w, 1n):
  (a, _) = h
  cut(own9, w, 959n, 0n, 1n, {==}, a)

def one.in(+c: Nat) -> {Ck.In(Con{Ck.Span{c, 1n}, Nil{}}, c) == True{} : Bool}:
  or.one(Nat.is_le(c, c) && Nat.is_lt(c, 1n+c), and.two(Nat.is_le(c, c), Nat.is_lt(c, 1n+c), K.le.refl(c), K.le.lt(c, 1n+c, K.le.refl(1n+c))))

def watched.cap(+own9: Low, +w: Nat, h: Watched(own9, w)) -> {Ck.In(Low.seen(own9), Nat.add(959n, w)) == True{} : Bool}:
  (_, +e) = h
  %K.succ.inj(Low.cap(own9), Nat.add(959n, w), e) : {Ck.In(Con{Ck.Span{Low.cap(own9), 1n}, Nil{}}, _) == True{} : Bool}
  one.in(Low.cap(own9))

def seen(+own9: Low, +x: Nat, +h: {Ck.In(Low.seen(own9), x) == True{} : Bool}) -> {Ck.Ok(rule(own9), x) == True{} : Bool}:
  Cm.or.right(Nat.is_le(Lo(own9), x) && (Nat.is_le(1n, x) && Bool.not(Ck.In(Os.Spans.of(Low.shut(own9)), x))), Ck.In(Low.seen(own9), x), h)

def lane.most(+g: Hp.Eng, +h: Hp.Eng, +end: Nat, +gr: Ne.Grown(g, h), +ok: Ne.Engine(h), +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}) -> Sp.Le(end, G.Most(g)):
  %Lcd.most.eq(g, h, gr) : Sp.Le(end, _)
  Rm.end.most(h, end, ok, pg)

def lane.out(+own9: Low, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, +hi: Nat, +a: Nat, +n: Nat, +out: W.Outside(ks, o, hi), +sk9: Kin(Low.shut(own9), ks, c, sn, e, o), +oa: Sp.Le(o, a), +le: Sp.Le(Nat.add(n, a), hi)) -> Free(own9, a, n):
  +t = Nat.add(n, a)
  far.high(Low.shut(own9), a, t, a, t, a, n, K.le.refl(a), K.le.refl(t), W.outside.far(Low.shut(own9), o, hi, a, t, a, t, outside.kin(Low.shut(own9), ks, c, sn, e, o, o, hi, K.le.refl(o), out, sk9), oa, oa, le, le))

def high.out(ks: List<&2, Sp.Spot>, +st: Nat, +e: Nat, +o: Nat, +most: Nat, h: Sm.Spots.far(ks, st, e, o, most)) -> W.Outside(ks, o, most):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{_, Tuple{y, r}}:
      (y, high.out(rest, st, e, o, most, r))

def lane.high(+own9: Low, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +st: Nat, +o: Nat, +most: Nat, +a: Nat, +n: Nat, far: Hp.Ex(Nat, e => Sm.Spots.far(ks, st, e, o, most)), +sk9: Side(own9, ks, c, sn, e, o), +oa: Sp.Le(o, a), +le: Sp.Le(Nat.add(n, a), most)) -> Free(own9, a, n):
  match far:
    case Tuple{+t, +f}:
      lane.out(own9, ks, c, sn, e, o, most, a, n, high.out(ks, st, t, o, most, f), side.kin(own9, ks, c, sn, e, o, sk9), oa, le)

def till.out(ps: List<&2, Sp.Spot>, +o: Nat, +hi: Nat, h: W.Outside(ps, o, hi)) -> Till.of(ps, o, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inl{+l}, r}:
      (Inr{l}, till.out(rest, o, hi, r))
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inr{Tuple{_, Tuple{+l, _}}}, r}:
      (Inl{l}, till.out(rest, o, hi, r))

def lane.till(+own9: Low, +ks: List<&2, Sp.Spot>, +c: Nat, +sn: Nat, +e: Nat, +o: Nat, +hi: Nat, +out: W.Outside(ks, o, hi), +sk9: Kin(Low.shut(own9), ks, c, sn, e, o)) -> Till(own9, o, hi):
  till.out(Low.shut(own9), o, hi, outside.kin(Low.shut(own9), ks, c, sn, e, o, o, hi, K.le.refl(o), out, sk9))

# LEMMAS: a load and a store there are those of ../../Native/impl.bend
def load.of(+own9: Low, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat, +r: Maybe<&2, Nt.Wd>, +h: Sp.Le(Lo(own9), Ck.Adr(w, i)), +nk: Free(own9, Ck.Adr(w, i), 1n), e: {Nt.Mem.load(m, pages, w, i) == r : Maybe<&2, Nt.Wd>}) -> {Mem.load(own9, m, pages, w, i) == r : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Ck.Ok(rule(own9), Ck.Adr(w, i)), True{}, may(own9, Ck.Adr(w, i), h, nk)) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pages, w, i), None{}) == r : Maybe<&2, Nt.Wd>}
  e

def store.of(+own9: Low, +s: Nt.State, +a: Nat, +w: Nt.Wd, +r: Maybe<&2, Nt.State>, +h: Sp.Le(Lo(own9), a), +nk: Free(own9, a, 1n), e: {Nt.State.store(s, a, w) == r : Maybe<&2, Nt.State>}) -> {State.store(own9, s, a, w) == r : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Ck.Put.ok(rule(own9), a), True{}, put(own9, a, h, nk)) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(s, a, w), None{}) == r : Maybe<&2, Nt.State>}
  e

# LEMMA: own_heap.bend, locs.run
def locs.run(+own9: Low, +o: Ow.Own, vs: Words(), +i: Nat, +es: List<&2, Nt.Exp>, +vs2: Words(), +ls: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, h: Ll.Gets(ls, i, vs), +e: {State.exps(own9, Ow.state(o, m, r, g), es, ls) == Some{vs2} : Maybe<&2, Words()>}) ->
  {State.exps(own9, Ow.state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(vs), i, es), ls) == Some{Ll.app(vs, vs2)} : Maybe<&2, Words()>}:
  match vs h:
    case Nil{} _:
      e
    case Con{+w, +rest} Tuple{a, t}:
      Ll.cons.to(Nt.Wds.get(ls, i), State.exps(own9, Ow.state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(rest), 1n+i, es), ls), w, Ll.app(rest, vs2), a, locs.run(own9, o, rest, 1n+i, es, vs2, ls, m, r, g, t, e))
