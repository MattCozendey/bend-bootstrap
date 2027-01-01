# makes src/Compiler/Runtime/proofs/wide_seen.bend from low_seen.bend. Run it from the root of the repo: python3 handover/inside/wide_seen.py
import re
s=open('src/Compiler/Runtime/proofs/low_seen.bend').read()
def take(n):
    m=re.search(r'(?m)^def '+re.escape(n)+r'\(',s); return s[m.start():s.index('\n\n',m.start())]+'\n\n' if s.find('\n\n',m.start())>0 else s[m.start():].rstrip()+'\n\n'
w=lambda t:re.sub(r'(own9: )Low\b',r'\1Wide',t)
RUNS=[m[1] for m in re.finditer(r'(?m)^def ((?:State|Exp|Mem|Ins|Leg)\.[\w.]+|Go)\(',s)]
o='''# The runs of a lane that collects, in the whole memory
# =====================================================
#
# As low_seen.bend, for a lane whose piece ends before the memory does. The rule here also forbids each word behind the piece (the n9 words from the end of its pg9 pages on), but a load may see the places seen9, and the word 0 is free (Off). FACT lift: a run that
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
import ./gc_engine_IMPORT
import ../lanes.bend as Rl
import ./lane_shown.bend as Sh
import ./gc_room.bend as Rm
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

# the words that a lane touches in no way, but for those of seen9: from the word 1 to its first one, and those behind its piece. The word 0 is the result of a turn: an end with no memory stores it
def Off(+own9: Wide) -> Ck.Spans():
  Con{Ck.Span{1n, 3n+Lw.Low.first(low(own9))}, Con{Ck.Span{Hi(own9), Wide.n9(own9)}, Nil{}}}

def rule(+own9: Wide) -> Ck.Rule:
  Ck.Rule{0n, Wide.seen(own9), Off(own9), Os.Spans.of(Lw.Low.shut(low(own9))), None{}}

# the n words from a on are in the piece, and none is shut
def Free(+own9: Wide, +a: Nat, +n: Nat) -> Data:
  Sp.And(Lw.Free(low(own9), a, n), Sp.Le(Nat.add(n, a), Hi(own9)))

# the lane: what is shut is some of the places ks, and its piece has the most pages of g
def Side(+own9: Wide, +ks: List<&2, Sp.Spot>, +g: Hp.Eng) -> Data:
  Sp.And(Sh.Sub(Lw.Low.shut(low(own9)), ks), {Wide.pg(own9) == Hp.Eng.max(g) : Nat})

'''.replace('import ./gc_engine_IMPORT\n','import ./gc_ensure.bend as Ne\n')
o+=''.join(w(take(n)) for n in RUNS if n not in('State.at',)) 
o+='''# ../../Native/proofs/checked_passes.bend
def Pass.run(+own9: Wide, +p: Nat, f: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Pc.Fn.run(rule(own9), p, f, ws, s, fs)

def Passes(+own9: Wide, n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +g: P.Stop) -> Data:
  Pc.Passes(rule(own9), n, c, ls, s, fs, g)

'''
o+='''# The checks
# ----------

def past.hi(+own9: Wide, +x: Nat, +h: Sp.Le(1n+x, Hi(own9))) -> {Ck.In(Con{Ck.Span{Hi(own9), Wide.n9(own9)}, Nil{}}, x) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(Hi(own9), x), False{}, Ch.le.no(x, Hi(own9), h)) : {((_ && Nat.is_lt(x, Nat.add(Wide.n9(own9), Hi(own9)))) || False{}) == False{} : Bool}
  {==}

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

def past(+own9: Wide, +x: Nat, +l: Sp.Le(Lo(own9), x), +h: Sp.Le(1n+x, Hi(own9))) -> {Ck.In(Off(own9), x) == False{} : Bool}:
  past.lo(Lw.Low.first(low(own9)), x, Ck.In(Con{Ck.Span{Hi(own9), Wide.n9(own9)}, Nil{}}, x), l, past.hi(own9, x, h))

def may(+own9: Wide, +x: Nat, +h: Sp.Le(Lo(own9), x), +hi: Sp.Le(1n+x, Hi(own9))) -> {Ck.Ok(rule(own9), x) == True{} : Bool}:
  Cm.or.left(Nat.is_le(0n, x) && Bool.not(Ck.In(Off(own9), x)), Ck.In(Wide.seen(own9), x), Lw.and.two(Nat.is_le(0n, x), Bool.not(Ck.In(Off(own9), x)), K.le.of_zero(x), Lw.not.of(Ck.In(Off(own9), x), past(own9, x, h, hi))))

def put(+own9: Wide, +x: Nat, +h: Sp.Le(Lo(own9), x), nk: Free(own9, x, 1n)) -> {Ck.Put.ok(rule(own9), x) == True{} : Bool}:
  (+f, +hi) = nk
  +a = Ck.In(Off(own9), x)
  +b = Ck.In(Os.Spans.of(Lw.Low.shut(low(own9))), x)
  Lw.and.two(Nat.is_le(0n, x), Bool.not(a) && Bool.not(b), K.le.of_zero(x), Lw.and.two(Bool.not(a), Bool.not(b), Lw.not.of(a, past(own9, x, h, hi)), Lw.not.of(b, Lw.out.of(Lw.Low.shut(low(own9)), x, f))))

def cut(+own9: Wide, +b: Nat, +n: Nat, +i: Nat, +p: Nat, +le: Sp.Le(Nat.add(i, p), n), h: Free(own9, b, n)) -> Free(own9, Nat.add(i, b), p):
  (+f, +hi) = h
  (Lw.cut(low(own9), b, n, i, p, le, f), L.lin([i, p, n, b, Hi(own9)], L.P{L.V{1n}, L.P{L.V{0n}, L.V{3n}}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}], (le, (hi, Unit{})), {==}))

'''
o+=w(take('two')).replace('Low.first(own9)','Lw.Low.first(low(own9))')+w(take('four')).replace('Low.first(own9)','Lw.Low.first(low(own9))')
o+='''# The lane
# --------

def side.low(+own9: Wide, +ks: List<&2, Sp.Spot>, +g: Hp.Eng, h: Side(own9, ks, g)) -> Sh.Sub(Lw.Low.shut(low(own9)), ks):
  (s, _) = h
  s

def side.pages(+own9: Wide, +ks: List<&2, Sp.Spot>, +g: Hp.Eng, h: Side(own9, ks, g)) -> {Wide.pg(own9) == Hp.Eng.max(g) : Nat}:
  (_, e) = h
  e

def side.later(+own9: Wide, +ks: List<&2, Sp.Spot>, +g: Hp.Eng, +h: Hp.Eng, +gr: Ne.Grown(g, h), s: Side(own9, ks, g)) -> Side(own9, ks, h):
  (+a, +e) = s
  (a, Equal.trans(Nat, Wide.pg(own9), Hp.Eng.max(g), Hp.Eng.max(h), e, Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr))))

def side.end(+own9: Wide, +ks: List<&2, Sp.Spot>, +g: Hp.Eng, +end: Nat, +ok: Ne.Engine(g), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, s: Side(own9, ks, g)) -> Sp.Le(end, Hi(own9)):
  (_, +e) = s
  %Equal.sym(Nat, Wide.pg(own9), Hp.Eng.max(g), e) : Sp.Le(end, Nat.mul(_, Nt.Page.words()))
  Rm.end.most(g, end, ok, pg)

def lane.count(+own9: Wide, +ks: List<&2, Sp.Spot>, +w: Nat, +g: Hp.Eng, +ak: Hp.Spots.apart(ks, w, Rl.Watch.back()), +sk9: Side(own9, ks, g), +hb: Sp.Le(Nat.add(Rl.Watch.back(), w), Hi(own9))) -> Free(own9, w, 1n):
  (Lw.lane.count(low(own9), ks, w, ak, side.low(own9, ks, g, sk9)), K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), Hi(own9), L.le.right(1n, Rl.Watch.back(), w, {==}), hb))

# LEMMAS: a load and a store there are those of ../../Native/impl.bend
def load.of(+own9: Wide, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat, +r: Maybe<&2, Nt.Wd>, +h: Sp.Le(Lo(own9), Ck.Adr(w, i)), +hi: Sp.Le(1n+Ck.Adr(w, i), Hi(own9)), e: {Nt.Mem.load(m, pages, w, i) == r : Maybe<&2, Nt.Wd>}) -> {Mem.load(own9, m, pages, w, i) == r : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Ck.Ok(rule(own9), Ck.Adr(w, i)), True{}, may(own9, Ck.Adr(w, i), h, hi)) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pages, w, i), None{}) == r : Maybe<&2, Nt.Wd>}
  e

'''+w(take('store.of'))+'# LEMMA: own_heap.bend, locs.run\n'+w(take('locs.run'))
o+='''# From the piece to the memory
# ----------------------------

def more(+own9: Wide) -> Cm.More(Ch.High(Lo(own9), Nil{}, Nil{}, Os.Spans.of(Lw.Low.shut(low(own9))), None{}, Wide.pg(own9), Wide.n9(own9)), rule(own9)):
  (K.le.of_zero(Lo(own9)), (Unit{}, ((Inl{(%Equal.sym(Nat, Nat.add(3n+Lw.Low.first(low(own9)), 1n), 4n+Lw.Low.first(low(own9)), K.add.comm(3n+Lw.Low.first(low(own9)), 1n)) : Sp.Le(_, Lo(own9)); K.le.refl(Lo(own9)))}, (Inr{Inl{(K.le.refl(Hi(own9)), K.le.refl(Nat.add(Wide.n9(own9), Hi(own9))))}}, Unit{})), (Cm.within.refl(Os.Spans.of(Lw.Low.shut(low(own9)))), {==}))))

def is_ret(r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{_, _}:
      Unit
    case _:
      Empty

def ret.sub(+a: Nt.Res, +b: Nt.Res, +w: Nt.Wd, +t: Nt.State, +e: {a == Nt.Res.ret{w, t} : Nt.Res}, h: Cm.Sub(a, b)) -> {b == Nt.Res.ret{w, t} : Nt.Res}:
  match h:
    case Inl{+z}:
      Empty.absurd({b == Nt.Res.ret{w, t} : Nt.Res}, (%Equal.trans(Nt.Res, Nt.Res.ret{w, t}, a, Nt.Res.wrong{}, Equal.sym(Nt.Res, a, Nt.Res.ret{w, t}, e), z) : is_ret(_); Unit{} : Empty))
    case Inr{+z}:
      Equal.trans(Nt.Res, b, a, Nt.Res.ret{w, t}, Equal.sym(Nt.Res, a, b, z), e)

def fit(+own9: Wide, +ks: List<&2, Sp.Spot>, +m: Words(), r: Sp.Regs, +g: Hp.Eng, +us: Words(), +ok: Ne.Engine(g), +s: Side(own9, ks, g)) -> Ch.Fit(Wide.pg(own9), Lm.St(m, r, g, us)):
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      %Equal.sym(Nat, Wide.pg(own9), Hp.Eng.max(g), side.pages(own9, ks, g, s)) : Sp.And(Sp.Le(Hp.Eng.pages(g), _), Sp.Le(Hp.Eng.max(g), _))
      (Re.engine.le(g, ok), K.le.refl(Hp.Eng.max(g)))

# FACT
def lift(+own9: Wide, +n: Nat, d: Maybe<&2, Nt.Ins>, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +fit: Ch.Fit(Wide.pg(own9), s), +e: {Nt.Res.code(d, c => Lw.Ins.run(low(own9), n, c, ls, s, fs)) == Nt.Res.ret{w, t} : Nt.Res}) -> {Nt.Res.code(d, c => Ins.run(own9, n, c, ls, s, fs)) == Nt.Res.ret{w, t} : Nt.Res}:
  match d:
    case None{}:
      e
    case Some{+c}:
      +a = Lw.Ins.run(low(own9), n, c, ls, s, fs)
      +b = Ck.Ins.run(Ch.High(Lo(own9), Nil{}, Nil{}, Os.Spans.of(Lw.Low.shut(low(own9))), None{}, Wide.pg(own9), Wide.n9(own9)), n, c, ls, s, fs)
      +h = L.fst({a == b : Nt.Res}, Ch.Fitted(Wide.pg(own9), a), Ch.ins(Lo(own9), Nil{}, Nil{}, Os.Spans.of(Lw.Low.shut(low(own9))), None{}, Wide.pg(own9), Wide.n9(own9), n, c, ls, s, fs, fit))
      ret.sub(b, Ins.run(own9, n, c, ls, s, fs), w, t, Equal.trans(Nt.Res, b, a, Nt.Res.ret{w, t}, Equal.sym(Nt.Res, a, b, h), e), Cm.ins(Ch.High(Lo(own9), Nil{}, Nil{}, Os.Spans.of(Lw.Low.shut(low(own9))), None{}, Wide.pg(own9), Wide.n9(own9)), rule(own9), more(own9), n, c, ls, s, fs))
'''
o=o.replace('import ./gc_room.bend as Rm\n','import ./gc_room.bend as Rm\nimport ./REP as Re\nimport ./lane_room.bend as Lm\n')
t=open('src/Compiler/Runtime/proofs/lane_collected.bend').read(); o=o.replace('./REP',re.search(r'import (\S+) as Re\n',t)[1])
open('src/Compiler/Runtime/proofs/wide_seen.bend','w').write(o)
