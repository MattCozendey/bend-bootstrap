# writes Build/proofs/lanes_owner_last.bend; from the repo root
P='src/Targets/Spirv/Build/proofs/lanes_owner_last.bend'
imps=open('src/Targets/Spirv/Build/proofs/lanes_owner_work.bend').read().split('\n\n')[0]
out=imps+'''
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/ones.bend as On
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides.bend as Dp
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/top.bend as Tp
import ../../Machine/proofs/owner_marks.bend as Mk
import ../../Machine/proofs/owner_rest.bend as Or
import ./lanes_starts.bend as Lt
import ./lanes_owner_work.bend as Ow

# The first lane decides at its place: the last entry, and the end of the pass
# ============================================================================
#
# De.Last of ../../Machine/proofs/decides_text.bend after Work.start, in the first lane. When it asks the host again, nothing more happens. Else Top finds the last entry, and writes two words behind the watched frames.

def Rs(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# a: where the watched frames are, in words of 64 bits
def Ts(+two: Nat, +a: Nat) -> Ar.Areas():
  To.Areas(Ln.Halves(two), a)

# the words that Top writes
def Top.words() -> V.Cells():
  [V.Cell{2n, 0, Ar.Num{0}}, V.Cell{2n, 1918, Ar.Num{0}}]

# The words that it reads, after the marks
# ----------------------------------------

def Same(+bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +j: U32) -> Data:
  {Me.Read(cs, c, j) == Me.Read(bs, c, j) : Maybe<&2, U32>}

# the word ph of the phase is there, and the others stayed
def Lasts(+k: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +two: Nat, +a: Nat, +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, ph => V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), Ts(two, a), 0, cs))

def low(+q: U32, h: {U32.is_lt(q, 128) == True{} : Bool}) -> Li.Le(1n+U32.to_nat(q), 128n):
  Fa.less(q, h)

# a link is there
def link(+two: Nat, +a: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +q: U32, +h: {Ar.Has(Ts(two, a), 1n, q) == True{} : Bool}, +sm: Sw.Small(two), +vw: Sw.View.of(cs, 0n, two, v)) -> Hp.Ex(U32, x => {Me.Read(cs, 0, Ar.Addr(Ts(two, a), 0, 1n, q)) == Some{x} : Maybe<&2, U32>}):
  %Ar.as.nat(q) : Hp.Ex(U32, x => {Me.Read(cs, 0, U32.add(0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), _))) == Some{x} : Maybe<&2, U32>})
  %Fa.link.at(two, U32.to_nat(q)) : Hp.Ex(U32, x => {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>})
  Og.there(cs, two, U32.to_nat(q), v, low(q, h), sm, vw)

def lasts.one(+p: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +two: Nat, +a: Nat, +cs: Mm.Buffers, +c0: V.Holds(0n, G.Reg.base(), Ar.Real(Ar.Ptr{2n, 1920}, Ts(two, a)), Ts(two, a), 0, cs), +c1: V.Holds(2n, 0, o0, Ts(two, a), 0, cs), +c2: V.Holds(2n, 1918, o1, Ts(two, a), 0, cs), +c3: V.Holds(2n, U32.add(2, U32.shln(U32.from_nat(p), 1n)), Ar.Real(wt, Ts(two, a)), Ts(two, a), 0, cs), +g: {Ar.Has(Ts(two, a), 1n, U32.add(65, U32.shln(U32.from_nat(p), 1n))) == True{} : Bool},
    x: Hp.Ex(U32, x => {Me.Read(cs, 0, Ar.Addr(Ts(two, a), 0, 1n, U32.add(65, U32.shln(U32.from_nat(p), 1n)))) == Some{x} : Maybe<&2, U32>})) -> Lasts(1n+p, o0, o1, wt, two, a, cs):
  match x:
    case (+ph, +e):
      (ph, (c0, (c1, (c2, (c3, ((e, g), Unit{}))))))

def moved(+r: Nat, +q: U32, +x: U32, +two: Nat, +a: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: Same(bs, cs, Ar.Buf(Ts(two, a), r), Ar.Addr(Ts(two, a), 0, r, q)), h: V.Holds(r, q, x, Ts(two, a), 0, bs)) -> V.Holds(r, q, x, Ts(two, a), 0, cs):
  match h:
    case (d, g):
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, Ar.Buf(Ts(two, a), r), Ar.Addr(Ts(two, a), 0, r, q)), Me.Read(bs, Ar.Buf(Ts(two, a), r), Ar.Addr(Ts(two, a), 0, r, q)), Some{x}, e, d), g)

# e: any word of the memory stays, as often as one asks: given as the two runs that lead there
def Path(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +e: Lo.End, +kk: Nat, +g: Nat, +f: Nat) -> Data:
  K.P2(Sw.Small(two), K.P2(Nr.Near(kk, Rs(two), 0, Lo.End.words(e), bs, ds), K.P2(Li.Le(Nat.add(f, g), 31n), {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>})))

def buf.zero(r: Nat, +q: U32, +two: Nat, h: {Ar.Has(Rs(two), r, q) == True{} : Bool}) -> {Ar.Buf(Rs(two), r) == 0 : U32}:
  match r:
    case 0n:
      {==}
    case 1n+(0n):
      {==}
    case 1n+(1n+(+m)):
      K.lt.zero({Ar.Buf(Rs(two), 1n+(1n+m)) == 0 : U32}, m, K.and.l(Nat.is_lt(1n+(1n+m), List.length(&2, Ar.Area, Rs(two))), U32.is_lt(q, Ar.Area.n(Ar.Nth(Rs(two), 1n+(1n+m)))), h))

def miss(ws: V.Cells(), +two: Nat, +c: U32, +j: U32, +e: {U32.is_eq(c, 0) == False{} : Bool}, +h: {Fa.Firsts(ws, Rs(two)) == True{} : Bool}) -> R.Miss(ws, Rs(two), 0, c, j):
  match ws:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest}:
      ((%Equal.sym(U32, Ar.Buf(Rs(two), r), 0, buf.zero(r, q, two, K.and.l(Ar.Has(Rs(two), r, q), Fa.Firsts(rest, Rs(two)), h))) : {W.Apart(_, Ar.Addr(Rs(two), 0, r, q), c, j) == True{} : Bool}; Mk.buffer(U32.is_eq(c, 0), c, Ar.Addr(Rs(two), 0, r, q), j, {==}, e)),
        miss(rest, two, c, j, e, K.and.r(Ar.Has(Rs(two), r, q), Fa.Firsts(rest, Rs(two)), h)))

def firsts(+e: Lo.End, +two: Nat) -> {Fa.Firsts(Lo.End.words(e), Rs(two)) == True{} : Bool}:
  K.p2.fst({Fa.Firsts(Lo.End.words(e), Rs(two)) == True{} : Bool}, K.P2({Mw.Free(Lo.End.words(e), 1n, Gr.U(Bt.Place(True{}, 0n)), Rs(two)) == True{} : Bool}, {Mw.Free(Lo.End.words(e), 1n, 47, Rs(two)) == True{} : Bool}), Ow.clear(e, two, True{}))

# any word of another buffer than control
def memory(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +e: Lo.End, +kk: Nat, +g: Nat, +f: Nat, +c: U32, +j: U32, +ne: {U32.is_eq(c, 0) == False{} : Bool}, p: Path(two, bs, ds, cs, e, kk, g, f)) -> Same(bs, cs, c, j):
  match p:
    case (+sm, (+n, (+h, +mk))):
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, c, j), Me.Read(ds, c, j), Me.Read(bs, c, j), K.p2.fst({Me.Read(cs, c, j) == Me.Read(ds, c, j) : Maybe<&2, U32>}, {W.Size(cs, c) == W.Size(ds, c) : Maybe<&2, U32>}, Mk.marked(g, f, ds, cs, two, c, j, sm, Inl{ne}, h, mk)),
        K.p2.fst({Me.Read(ds, c, j) == Me.Read(bs, c, j) : Maybe<&2, U32>}, {W.Size(ds, c) == W.Size(bs, c) : Maybe<&2, U32>}, Nr.kept(kk, Rs(two), 0, Lo.End.words(e), bs, ds, Ln.fine(two, sm), c, j, miss(Lo.End.words(e), two, c, j, ne, firsts(e, two)), n)))

# whether the word q of the machine is none that Owner.start writes
def Control.free(+e: Lo.End, +two: Nat, +q: U32) -> Data:
  {Mw.Free(Lo.End.words(e), 0n, q, Rs(two)) == True{} : Bool}

def frees(e: Lo.End, +two: Nat) -> K.P2(Control.free(e, two, G.Reg.base()), Control.free(e, two, G.Reg.start())):
  match e:
    case Lo.End.plain{}:
      ({==}, {==})
    case Lo.End.many{_, _, _, _, _, _}:
      ({==}, {==})
    case Lo.End.asked{_, _}:
      ({==}, {==})

def before(+two: Nat, +i: Nat, h: Li.Le(1n+i, 65n)) -> Li.Le(1n+i, Nat.add(Sl.Slice.links(two), 65n)):
  K.le.trans(1n+i, 65n, Nat.add(Sl.Slice.links(two), 65n), h, K.le.right(Sl.Slice.links(two), 65n))

# a word of the machine: its address is q
def control(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +e: Lo.End, +kk: Nat, +g: Nat, +f: Nat, +q: U32, +hq: Li.Le(1n+U32.to_nat(q), 65n), +has: {Ar.Has(Rs(two), 0n, q) == True{} : Bool}, +fr: Control.free(e, two, q), p: Path(two, bs, ds, cs, e, kk, g, f)) -> Same(bs, cs, 0, Ar.Addr(Rs(two), 0, 0n, q)):
  match p:
    case (+sm, (+n, (+h, +mk))):
      +j = Ar.Addr(Rs(two), 0, 0n, q)
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(ds, 0, j), Me.Read(bs, 0, j), K.p2.fst({Me.Read(cs, 0, j) == Me.Read(ds, 0, j) : Maybe<&2, U32>}, {W.Size(cs, 0) == W.Size(ds, 0) : Maybe<&2, U32>}, Mk.marked(g, f, ds, cs, two, 0, j, sm, Inr{(U32.to_nat(q), (Equal.sym(U32, Gr.U(U32.to_nat(q)), j, Fa.first.at(q)), before(two, U32.to_nat(q), hq)))}, h, mk)),
        K.p2.fst({Me.Read(ds, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Nr.kept(kk, Rs(two), 0, Lo.End.words(e), bs, ds, Ln.fine(two, sm), 0, j, Mw.misses(Lo.End.words(e), 0n, q, Rs(two), Ln.fine(two, sm), has, {==}, fr), n)))

def lasts(k: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +two: Nat, +a: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +e: Lo.End, +kk: Nat, +g: Nat, +f: Nat, +p: Path(two, bs, ds, cs, e, kk, g, f), +sm: Sw.Small(two), +vw: Sw.View.of(cs, 0n, two, v), h: V.All(To.Words(k, o0, o1, wt, po), Ts(two, a), 0, bs)) -> Lasts(k, o0, o1, wt, two, a, cs):
  match k h:
    case 0n Tuple{c0, (c1, (c2, _))}:
      (0, (moved(0n, G.Reg.base(), Ar.Real(Ar.Ptr{2n, 1920}, Ts(two, a)), two, a, bs, cs, control(two, bs, ds, cs, e, kk, g, f, G.Reg.base(), {==}, {==}, K.p2.fst(Control.free(e, two, G.Reg.base()), Control.free(e, two, G.Reg.start()), frees(e, two)), p), c0),
        (moved(2n, 0, o0, two, a, bs, cs, memory(two, bs, ds, cs, e, kk, g, f, 1, Ar.Addr(Ts(two, a), 0, 2n, 0), {==}, p), c1), (moved(2n, 1918, o1, two, a, bs, cs, memory(two, bs, ds, cs, e, kk, g, f, 1, Ar.Addr(Ts(two, a), 0, 2n, 1918), {==}, p), c2), Unit{}))))
    case 1n+(+i) Tuple{c0, (c1, (c2, (c3, ((_, +g4), _))))}:
      +y = U32.add(2, U32.shln(U32.from_nat(i), 1n))
      lasts.one(i, o0, o1, wt, two, a, cs, moved(0n, G.Reg.base(), Ar.Real(Ar.Ptr{2n, 1920}, Ts(two, a)), two, a, bs, cs, control(two, bs, ds, cs, e, kk, g, f, G.Reg.base(), {==}, {==}, K.p2.fst(Control.free(e, two, G.Reg.base()), Control.free(e, two, G.Reg.start()), frees(e, two)), p), c0),
        moved(2n, 0, o0, two, a, bs, cs, memory(two, bs, ds, cs, e, kk, g, f, 1, Ar.Addr(Ts(two, a), 0, 2n, 0), {==}, p), c1), moved(2n, 1918, o1, two, a, bs, cs, memory(two, bs, ds, cs, e, kk, g, f, 1, Ar.Addr(Ts(two, a), 0, 2n, 1918), {==}, p), c2),
        moved(2n, y, Ar.Real(wt, Ts(two, a)), two, a, bs, cs, memory(two, bs, ds, cs, e, kk, g, f, 1, Ar.Addr(Ts(two, a), 0, 2n, y), {==}, p), c3), g4, link(two, a, cs, v, U32.add(65, U32.shln(U32.from_nat(i), 1n)), g4, sm, vw))

'''
rs=[f"{a}{i}" for i in range(8) for a in("r","p")]
rp=", ".join(f"+{x}: U32" for x in rs); ra=", ".join(rs)
SEEN="["+", ".join(f"D.Seen{{r{i}, p{i}, 0}}" for i in range(8))+"]"
WO=f"D.Words({ra})"
vp="+k: Nat, +md: U32, +ru: Bool, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool"; va="k, md, ru, fc, rv, lt, rp, sp, fl, b"
EN="U32.from_nat(k)"
LT=f"D.Lates(8n, 0n, {SEEN}, fc, rv, Bool.pick(U32, U32.is_eq(md, G.Mode.new()), 2, lt))"
KN=f"De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1)"
TF=f"To.Facts(0, k, 0, md, {EN}, fc, rp, sp, rv)"
TP=f"To.Topped(k, 0, md, {EN}, fc, rp, sp, rv, wt, Ar.Num{{ph}})"
out+=f'''# The variables before it
# -----------------------

# md: the mode. ru: whether the lane runs. fc: the entries that are offered now. rv: a bit for each entry with a result. lt, fl, rp, sp: the other variables that the lane keeps. All as ../../Machine/proofs/decides_text.bend has them
def Vars(+two: Nat, {vp}) -> L.Sets():
  [L.Known{{G.Stage(), 0}}, L.Known{{Ma.Run(), Me.Bit(ru)}}, L.Known{{G.Me(), 0}}, L.Known{{G.Flat(), fl}}, L.Known{{G.Mode(), md}}, L.Known{{G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)}}, L.Known{{G.Base(), 0}}, L.Known{{G.Bank(), Me.Bit(b)}}, L.Known{{G.Fc(), fc}}, L.Known{{G.Ready(), rv}}, L.Known{{G.Late.var(), lt}},
    L.Known{{G.Ent(), {EN}}}, L.Known{{G.Aged(), {EN}}}, L.Known{{G.Ripe(), rp}}, L.Known{{G.Spec(), sp}}]

# STATEMENT. The last part of the pass ends in ws2 and es. x: the first word of the flat arrays
def Quits(+ws: List<&2, U32>, +cs: Mm.Buffers, +ws2: List<&2, U32>, +es: Mm.Buffers) -> Data:
  K.P2({{ws2 == ws : List<&2, U32>}}, {{es == cs : Mm.Buffers}})

# lt1: whether the frame of an entry with a result is on top, or the lane has to look for the forks. ph: the phase of the last entry
def Tops(+ws: List<&2, U32>, +cs: Mm.Buffers, +ws2: List<&2, U32>, +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, {vp}) -> Data:
  Hp.Ex(U32, ph => Hp.Ex(U32, lt1 => Hp.Ex(List<&2, D.Seen>, xs => Gc.And({{lt1 == D.Lates(8n, 0n, xs, fc, rv, Bool.pick(U32, U32.is_eq(md, G.Mode.new()), 2, lt)) : U32}}, Gc.And({{T.Code(G.Top(), 0, {KN}, cs) == Some{{Me.St{{ws2, es}}}} : Maybe<&2, Me.St>}}, Gc.And({{ws2 == L.Puts(V.Un(R.State.us({TP}), Ts(two, a)), {KN}) : List<&2, U32>}},
    Gc.And(V.All(To.Words(k, o0, o1, wt, Ar.Num{{ph}}), Ts(two, a), 0, cs), Gc.And(V.All(R.State.ps({TP}), Ts(two, a), 0, es), Nr.One(Ts(two, a), 0, Top.words(), cs, es)))))))))

def Ended(+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, {vp}) -> Data:
  Hp.Ex(List<&2, U32>, ws2 => Hp.Ex(Mm.Buffers, es => Gc.And({{T.Code(De.Last(), 0, ws, cs) == Some{{Me.St{{ws2, es}}}} : Maybe<&2, Me.St>}},
    Gc.Alt(Gc.And({{ru == False{{}} : Bool}}, Quits(ws, cs, ws2, es)), Gc.And({{ru == True{{}} : Bool}}, Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, {va}))))))

# Its proof
# ---------

def top.same(k: Nat, +o0: U32, +o1: U32, +w: Ar.Val, +ph: Ar.Val, +n0: U32, +n1: U32) -> On.Same.but(To.Words(k, o0, o1, w, ph), To.Words(k, n0, n1, w, ph), Top.words()):
  match k:
    case 0n:
      (Inl{{{{==}}}}, (Inr{{{{==}}}}, (Inr{{{{==}}}}, Unit{{}})))
    case 1n+(+p):
      (Inl{{{{==}}}}, (Inr{{{{==}}}}, (Inr{{{{==}}}}, (Inl{{{{==}}}}, (Inl{{{{==}}}}, Unit{{}})))))

def top.runs(+w2: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +k: Nat, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rv: U32, +o0: U32, +o1: U32, +wt: Ar.Val, +ph: U32, +hk: {{Nat.is_lt(k, 9n) == True{{}} : Bool}}, +r: L.Room(w2), +gi: Ar.Areas.fine(Ts(two, a)), +ha: L.Has.all(V.Un(To.Facts(0, k, 0, md, ag, fc, rp, sp, rv), Ts(two, a)), w2), +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{{ph}}), Ts(two, a), 0, cs)) ->
    Nr.Runs(G.Top(), Ma.End(), 0, R.State.us(To.Topped(k, 0, md, ag, fc, rp, sp, rv, wt, Ar.Num{{ph}})), w2, R.State.ps(To.Topped(k, 0, md, ag, fc, rp, sp, rv, wt, Ar.Num{{ph}})), Ts(two, a), 0, Top.words(), cs):
  +fs = To.Facts(0, k, 0, md, ag, fc, rp, sp, rv)
  Nr.runs(G.Top(), Ma.End(), 0, R.State.us(To.Topped(k, 0, md, ag, fc, rp, sp, rv, wt, Ar.Num{{ph}})), w2, fs, To.Words(k, o0, o1, wt, Ar.Num{{ph}}), R.State.ps(To.Topped(k, 0, md, ag, fc, rp, sp, rv, wt, Ar.Num{{ph}})), Ts(two, a), 0, Top.words(), cs, r, gi, (ha, ({{==}}, (V.known(fs, w2, G.Base(), Ar.Num{{0}}, Ts(two, a), ha, {{==}}), al))), {{==}}, {{==}},
    top.same(k, o0, o1, wt, Ar.Num{{ph}}, {EN}, To.Keeps(0, md)), Tp.goes(k, Ln.Halves(two), a, 0, 0, md, ag, fc, rp, sp, rv, o0, o1, wt, Ar.Num{{ph}}, hk))

'''
sub_turn=f"[V.Fact{{G.Stage(), Ar.Num{{0}}}}]"
HT=f"Con{{V.Fact{{G.Stage(), Ar.Num{{0}}}}, Con{{V.Fact{{Ma.Run(), Ar.Num{{Me.Bit(True{{}})}}}}, Con{{V.Fact{{G.Me(), Ar.Num{{0}}}}, Con{{V.Fact{{G.Flat(), Ar.Num{{fl}}}}, Con{{V.Fact{{G.Mode(), Ar.Num{{md}}}}, D.Facts(0, b, fc, rv, lt)}}}}}}}}}}"
names=["st","rn","me","ff","mo","rl","ba","bk","fo","rd","la","en","ag","ri","se"]
pat="Unit"; pat="_"
for n in reversed(names): pat=f"(+h{n}, {pat})"
def tup(l): 
    o="Unit{}"
    for n in reversed(l): o=f"(h{n}, {o})"
    return o
vaT=va.replace("ru","True{}"); 
USK=f"[L.Known{{G.Late.var(), lt1}}, L.Known{{G.Flat(), Me.Bit(U32.is_ne(x, 0))}}]"
allp=f"+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, "+vp.replace("+ru: Bool, ","")
alla=f"ws, cs, two, a, o0, o1, wt, x, "+va.replace("ru, ","")
out+=f'''def end.of({allp}, +ph: U32, +lt1: U32, +xs: List<&2, D.Seen>, +el: {{lt1 == D.Lates(8n, 0n, xs, fc, rv, Bool.pick(U32, U32.is_eq(md, G.Mode.new()), 2, lt)) : U32}}, +et: {{T.Code(De.Last(), 0, ws, cs) == T.Code(G.Top(), 0, {KN}, cs) : Maybe<&2, Me.St>}}, +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{{ph}}), Ts(two, a), 0, cs), h: Nr.Runs(G.Top(), Ma.End(), 0, R.State.us({TP}), {KN}, R.State.ps({TP}), Ts(two, a), 0, Top.words(), cs)) -> Ended({alla.replace("k, md, ","k, md, True{}, ")}):
  match h:
    case (+es, (+o, (+run, (_, +al1)))):
      +ws2 = L.Puts(V.Un(R.State.us({TP}), Ts(two, a)), {KN})
      (ws2, (es, (Equal.trans(Maybe<&2, Me.St>, T.Code(De.Last(), 0, ws, cs), T.Code(G.Top(), 0, {KN}, cs), Some{{Me.St{{ws2, es}}}}, et, run), Inr{{({{==}}, (ph, (lt1, (xs, (el, (run, ({{==}}, (al, (al1, o)))))))))}})))

def top.of({allp}, +ph: U32, {rp}, +sa: U32, +hs: {{U32.is_ne(sa, 0) == True{{}} : Bool}}, +hk: {{Nat.is_lt(k, 9n) == True{{}} : Bool}}, +hx: {{Me.Read(cs, 2, 0) == Some{{x}} : Maybe<&2, U32>}}, +sm: Sw.Small(two), +r: L.Room(ws), +gi: Ar.Areas.fine(Ts(two, a)), +ps: V.All(Con{{V.Cell{{0n, G.Reg.start(), Ar.Num{{sa}}}}, {WO}}}, Rs(two), 0, cs), +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{{ph}}), Ts(two, a), 0, cs), h: L.Has.all(Vars(two, {vaT}), ws)) -> Ended({alla.replace("k, md, ","k, md, True{}, ")}):
  match h:
    case {pat}:
      +lt1 = {LT}
      +us = {{{USK} : L.Sets()}}
      +rm = {{L.room.puts(us, ws, r) : L.Room(L.Puts(us, ws))}}
      end.of({alla}, ph, lt1, {SEEN}, {{==}},
        Dp.turn()(ws)(cs)(Ln.Halves(two))(0)(0)(b)(fc)(rv)(lt){"".join(f"({q})" for q in rs)}(0)(0)(0)(0)(0)(0)(0)(0)(0)(True{{}})(0)(sa)(fl)(x)(md)(hs)(Inr{{hx}})(Ln.fine(two, sm))(r)({tup(["st","rn","me","ff","mo","rl","ba","bk","fo","rd","la"])})(ps),
        al, top.runs(L.Puts(us, ws), cs, two, a, k, md, {EN}, fc, rp, sp, rv, o0, o1, wt, ph, hk, rm, gi, L.keep(V.Un({TF}, Ts(two, a)), us, [G.Late.var(), G.Flat()], ws, r, {{==}}, {{==}}, {tup(["rl","ba","en","me","mo","ag","fo","ri","se","rd"])}, {"({==}, "*10+"Unit{}"+")"*10}), al))

'''
xs16=", ".join(f"y{i}: Sigma<&2, &2, U32, x => S.Link.is(cs, two, Gr.U({64+i}n), x)>" for i in range(16))
cells="Unit{}"
for i in reversed(range(16)): cells=f"(Le.root(cs, two, Ln.Halves(two), {64+i}, {rs[i]}, Ln.halves(two), {{==}}, g{i}), {cells})"
cells=f"((hst, {{==}}), {cells})"
rest=f"+ph: U32, +sa: U32, +hst: S.Control.is(cs, G.Reg.start(), sa), +hs: {{U32.is_ne(sa, 0) == True{{}} : Bool}}, +hk: {{Nat.is_lt(k, 9n) == True{{}} : Bool}}, +hx: {{Me.Read(cs, 2, 0) == Some{{x}} : Maybe<&2, U32>}}, +sm: Sw.Small(two), +r: L.Room(ws), +gi: Ar.Areas.fine(Ts(two, a))"
out+=f'''# the entries are there, whatever their words are
def top.read({allp}, {rest}, +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{{ph}}), Ts(two, a), 0, cs), +h: L.Has.all(Vars(two, {vaT}), ws), {xs16}) -> Ended({alla.replace("k, md, ","k, md, True{}, ")}):
  match {" ".join(f"y{i}" for i in range(16))}:
    case {" ".join("Tuple{+%s, +g%d}"%(rs[i],i) for i in range(16))}:
      top.of({alla}, ph, {ra}, sa, hs, hk, hx, sm, r, gi, {cells}, al, h)

def quits(+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, {vp.replace("+ru: Bool, ","")}, +sa: U32, +hst: S.Control.is(cs, G.Reg.start(), sa), +sm: Sw.Small(two), +r: L.Room(ws), h: L.Has.all(Vars(two, {va.replace("ru","False{}")}), ws)) -> Ended({alla.replace("k, md, ","k, md, False{}, ")}):
  match h:
    case {pat}:
      (ws, (cs, (Or.waits()(ws)(cs)(0)(0)(hst2)(hrn)((sa, start(ws, cs, two, sa, sm, r, hrl, hba, hst))), Inl{{({{==}}, ({{==}}, {{==}}))}})))

def ended(ru: Bool, {allp}, {rest}, +v: Mm.Buffers, +vw: S.View.of(cs, 0n, two, v), +al: V.All(To.Words(k, o0, o1, wt, Ar.Num{{ph}}), Ts(two, a), 0, cs), +h: L.Has.all(Vars(two, {va}), ws)) -> Ended({alla.replace("k, md, ","k, md, ru, ")}):
  match ru:
    case False{{}}:
      quits({alla}, sa, hst, sm, r, h)
    case True{{}}:
      top.read({alla}, ph, sa, hst, hs, hk, hx, sm, r, gi, al, h, {", ".join(f"Lt.link(cs, two, v, {64+i}n, {{==}}, sm, vw)" for i in range(16))})
'''
out=out.replace("def quits(",'''# the word that says whether the lane has its memory, as the shader reads it
def start(+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +sa: U32, +sm: Sw.Small(two), +r: L.Room(ws), +hr: Bt.Vars.has(ws, G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)), +hb: Bt.Vars.has(ws, G.Base(), 0), +h: S.Control.is(cs, G.Reg.start(), sa)) -> {V.Num(G.Reg(G.Reg.start()), 0, ws, cs) == Some{sa} : Maybe<&2, U32>}:
  +fs = {[V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{0}}] : V.Facts()}
  R.value(G.Reg(G.Reg.start()), 0, Nil{}, ws, fs, [V.Cell{0n, G.Reg.start(), Ar.Num{sa}}], cs, Rs(two), 0, Ar.Num{sa}, r, Ln.fine(two, sm), ((hr, (hb, Unit{})), ({==}, (hb, ((h, {==}), Unit{})))), {==})

def quits(''',1).replace("(hst2)(hrn)","(hst0)(hrn)")
i=out.index("def quits("); j=out.index("def ended(")
q=out[i:j].replace("(+hst, (+hrn","(+hst0, (+hrn"); out=out[:i]+q+out[j:]
i=out.index("def top.of("); j=out.index("# the entries are there")
out=out.replace("import ./lanes_starts.bend as Lt\n","import ./lanes_starts.bend as Lt\nimport ./lanes_epoch.bend as Le\n")
open(P,'w').write(out)
