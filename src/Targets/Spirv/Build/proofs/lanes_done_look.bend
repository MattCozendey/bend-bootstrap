import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_follow.bend as Fo
import ./lanes_follow_grant.bend as Fr
import ./lanes_solo.bend as So
import ./lanes_x2.bend as X
import ./lanes_done_parts.bend as Dp
import ./lanes_done_near.bend as Ne
import ./lanes_done_give.bend as Gi
import ./lanes_done_grow.bend as Gw
import ./lanes_done_begin.bend as Bg
import ./lanes_done_state.bend as Ds
import ./lanes_done_answer.bend as An
import ./lanes_done_whole.bend as Wh
import ./lanes_done_way.bend as Wa
import ./lanes_done_stand.bend as St
import ./lanes_done_closed.bend as Cl

# What comes next
# ===============
#
# For Done.law. The first lane is in the part p of the way, and a dispatch began with the buffers u. LEMMA look: the part ends there (End), or the way says what comes next (Go)

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Places(+z: X.Fixed) -> Bl.Spots():
  Dp.Two(N.Prog.layout(X.Fixed.g(z)))

# the way at the end of the part, and how the real lane belongs to it
def Beside(+z: X.Fixed, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And(Gc.And(Ds.Ground(m), Ds.Stage(keep, last, m)), Bg.Begun(St.Two(z), Ds.Base(), keep, last, m, u)), St.Dead(keep, last, m, u))

def Closes(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +last: Bool, +m: Mm.Buffers) -> Data:
  Gc.And(Gc.And(St.Came(p, z, s, o, xs, as, last, zc, m), St.Few(p, z, xs, keep, last, Wy.Turns(as), n)), Beside(z, keep, last, m, u))

def End(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Type:
  Sigma<Tr.Acts(), as => Sigma<Bool, last => Sigma<Mm.Buffers, m => Closes(p, z, s, n, keep, o, xs, zc, u, as, last, m) & St.Goal(p, z, zc, m)>>>

def Ahead(+p: St.Seg, +z: X.Fixed, +group: Bool, +as: Tr.Acts(), +last: Bool, +zc: S.Cpu, +m: Mm.Buffers) -> Data:
  Wa.Ahead(St.Part(p, z), group, St.Most(p, X.Fixed.x(z)), as, Places(z), last, zc, m)

def Go(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), as => Hp.Ex(Bool, last => Hp.Ex(Mm.Buffers, m => Gc.And(St.Here(p, z, s, n, keep, last, o, xs, as, zc, m, u), Ahead(p, z, group, as, last, zc, m)))))

def Looks(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Type:
  Either<End(p, z, s, n, keep, o, xs, zc, u), Go(p, z, s, n, group, keep, o, xs, zc, u)>

# What the way says
# -----------------

def Next(+p: St.Seg, +z: X.Fixed, +group: Bool, +as: Tr.Acts(), +last: Bool, +zc: S.Cpu, +m: Mm.Buffers) -> Type:
  Either<St.Goal(p, z, zc, m), Ahead(p, z, group, as, last, zc, m)>

# LEMMA
def next(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +group: Bool, +o: B.Says, +xs: X.Bs(), +as: Tr.Acts(), +last: Bool, +zc: S.Cpu, +m: Mm.Buffers, c: St.Came(p, z, s, o, xs, as, last, zc, m), ls: St.Laws()) -> Next(p, z, group, as, last, zc, m):
  ((+d, (+v, (+st, +ma))), (+sg, _)) = c
  Wa.next(e => u => St.Goal(p, z, e, u), St.Call(p), St.Waits(p), z, St.Most(p, X.Fixed.x(z)), group, as, last, d, v, zc, m, St.way(p, z, s, o, xs, d, v, st, ls), ma, sg, Cl.gate(p, z, s, o, xs, d, v, st), Cl.closed(p, z))

def ahead.open(+p: St.Seg, +z: X.Fixed, +group: Bool, +as: Tr.Acts(), +last: Bool, +zc: S.Cpu, +m: Mm.Buffers, h: Ahead(p, z, group, as, last, zc, m)) -> Wa.Opens(St.Part(p, z), zc, m):
  (_, (_, (_, (_, (_, (_, ((_, o), _))))))) = h
  o

# A dead lane
# -----------

def dead.no(+p: St.Seg, +z: X.Fixed, +m: Mm.Buffers, +zc: S.Cpu, st: S.Control.is(m, 0, 6), o: Wa.Opens(St.Part(p, z), zc, m)) -> Empty:
  (+s, _) = o
  Cl.shut(m, 6, st, {==}, {==}, {==}, s)

def near.zero(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +x: U32, +e: S.Control.is(v, 0, x), n: So.Near(keep, two, v, u)) -> S.Control.is(u, 0, x):
  ((+w, _), _) = n
  Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{x}, Equal.sym(Mu(), Me.Read(v, 0, 0), Me.Read(u, 0, 0), w), e)

def dead.six(+keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, d: St.Dead(keep, last, m, u)) -> S.Control.is(m, 0, 6):
  (_, (t, _)) = d
  t

def dead(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +last: Bool, +m: Mm.Buffers, +c: Gc.And(St.Came(p, z, s, o, xs, as, last, zc, m), St.Few(p, z, xs, keep, last, Wy.Turns(as), n)), +d: St.Dead(keep, last, m, u), x: Next(p, z, group, as, last, zc, m)) -> Looks(p, z, s, n, group, keep, o, xs, zc, u):
  match x:
    case Inl{g}:
      Inl{Tuple{as, Tuple{last, Tuple{m, Tuple{(c, Inr{d}), g}}}}}
    case Inr{a}:
      Empty.absurd(Looks(p, z, s, n, group, keep, o, xs, zc, u), dead.no(p, z, m, zc, dead.six(keep, last, m, u, d), ahead.open(p, z, group, as, last, zc, m, a)))

# The memory got longer
# ---------------------

def grow.both(+m: Mm.Buffers, +y: U32, +d: Mm.Buffer, +bm: Lo.Big(m), +ly: Yes(U32.is_lt(y, 65536)), c: Dp.Both(m)) -> Dp.Both(Gw.Way(m, y, d)):
  (_, (+p, (+e, (+lp, +sp)))) = c
  +g = Fr.Given(m, 1, y, d)
  +w = Gw.Way(m, y, d)
  +eg = {Fr.given.other(d, m, 1, y, 0, {==}) : {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : Maybe<&2, Mm.Buffer>}}
  +bg = {Gi.big(0n, m, g, eg, bm) : Lo.Big(g)}
  ((y, (U32.mul(y, 16384), (Gi.word(Gw.Ps(y), g, 34, y, bg, {==}, {==}), (Gi.new.size(Gw.Ps(y), m, 1, y, d, {==}), (ly, {==}))))),
    (p, (Equal.trans(Mu(), Me.Read(w, 0, 38), Me.Read(m, 0, 38), Some{p}, Equal.sym(Mu(), Me.Read(m, 0, 38), Me.Read(w, 0, 38), Gi.still(Gw.Ps(y), g, m, 38, eg, {==})), e),
      (lp, Equal.trans(Mu(), W.Size(w, 2), W.Size(m, 2), Some{U32.mul(p, 16384)}, Gi.size.cong(w, m, 2, Gi.at.same(Gw.Ps(y), m, 1, y, d, 2, {==}, {==})), sp)))))

def pages.one(+w: Mm.Buffers, c: Dp.Both(w)) -> Hp.Ex(U32, p => N.Pages.are(w, 1, p)):
  ((+p, (+n, (_, (+s, (+l, +e))))), _) = c
  (p, (l, (%e : {W.Size(w, 1) == Some{_} : Mu()}; s)))

def pages.two(+w: Mm.Buffers, c: Dp.Both(w)) -> Hp.Ex(U32, p => N.Pages.are(w, 2, p)):
  (_, (+p, (_, +a))) = c
  (p, a)

def more.fills(b: Bool, +most: U32, +m: Mm.Buffers, +w: Mm.Buffers, +st: S.Control.is(m, 0, 0)) -> Wa.If(b, Wy.Fills(most, m, w)):
  match b:
    case True{}:
      Inl{st}
    case False{}:
      Unit{}

def more.step(+p: St.Seg, +z: X.Fixed, +zc: S.Cpu, +m: Mm.Buffers, +w: Mm.Buffers, +st: S.Control.is(m, 0, 0), h: Gi.Host(St.Two(z), Bg.Most(), m, w), +nx: N.Break.next(False{}, m, w, False{})) -> Wa.Steps(Tr.Act.host{w}, St.Part(p, z), False{}, False{}, zc, m, zc, w):
  ((+pt, +lw), +an) = h
  ((Nil{}, ((({==}, ({==}, {==})), pt))), (nx, ((an, lw), more.fills(Dp.Free(z), X.Fixed.most(z), m, w, st))))

def more.came(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +as: Tr.Acts(), +zc: S.Cpu, +m: Mm.Buffers, +w: Mm.Buffers, +h: Gi.Host(St.Two(z), Bg.Most(), m, w), +st: S.Control.is(m, 0, 0), +nx: N.Break.next(False{}, m, w, False{}), +op: Wa.Opens(St.Part(p, z), zc, m), +e: {Wa.Hosts.last(as, False{}) == False{} : Bool}, c: St.Came(p, z, s, o, xs, as, False{}, zc, m)) ->
  St.Came(p, z, s, o, xs, Tr.Join(as, [Tr.Act.host{w}]), False{}, zc, w):
  ((+d, (+v, (+sa, +ma))), (+sg, (+pl, +wh))) = c
  ((d, (v, (sa, Wa.snoc(as, Tr.Act.host{w}, St.Part(p, z), St.Waits(p), False{}, False{}, d, v, zc, m, zc, w, more.step(p, z, zc, m, w, st, h, nx), op, ma)))), (Wa.single(as, Tr.Act.host{w}, Inr{e}, sg), (pl, Wh.host(St.Two(z), m, w, K.p2.fst(N.Break.puts(m, w, St.Two(z)), N.Served.low(m, w), K.p2.fst(Gc.And(N.Break.puts(m, w, St.Two(z)), N.Served.low(m, w)), Fo.Answers(True{}, Bg.Most(), m, w), h)), wh))))

def more.few(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +as: Tr.Acts(), +w: Mm.Buffers, +n: Nat, h: St.Few(p, z, xs, False{}, False{}, Wy.Turns(as), n)) -> St.Few(p, z, xs, False{}, False{}, Wy.Turns(Tr.Join(as, [Tr.Act.host{w}])), n):
  %Equal.sym(Nat, Wy.Turns(Tr.Join(as, [Tr.Act.host{w}])), Wy.Turns(as), Wa.turns.snoc(as, Tr.Act.host{w})) : St.Few(p, z, xs, False{}, False{}, _, n)
  h

def more.near(+z: X.Fixed, +as: Tr.Acts(), +m: Mm.Buffers, +u: Mm.Buffers, +y: U32, +d: Mm.Buffer, +ly: Yes(U32.is_lt(y, 65536)), +g: Ds.Ground(m), +h: Gi.Host(St.Two(z), Bg.Most(), m, Gw.Way(m, y, d)), +bd: Ne.Bond(St.Two(z), Ds.Base(), False{}, False{}, Gw.Way(m, y, d), u), s: Ds.Stage(False{}, False{}, m)) -> St.Near(z, False{}, False{}, as, Gw.Way(m, y, d), u):
  (+bo, +st) = s
  +w = Gw.Way(m, y, d)
  +two = St.Two(z)
  +pt = {K.p2.fst(N.Break.puts(m, w, two), N.Served.low(m, w), K.p2.fst(Gc.And(N.Break.puts(m, w, two), N.Served.low(m, w)), Fo.Answers(True{}, Bg.Most(), m, w), h)) : N.Break.puts(m, w, two)}
  +b2 = {grow.both(m, y, d, Ds.ground.big(m, g), ly, bo) : Dp.Both(w)}
  ((((An.ground.host(two, m, w, pt, pages.one(w, b2), pages.two(w, b2), g), (b2, An.zero.host(two, m, w, pt)))), bd), Inl{{==}})

# LEMMA look
# ----------

# the lane goes on at m, and the dispatch left the memory as it was
def same(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +keep: Bool, +last: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +m: Mm.Buffers, +c: Gc.And(St.Came(p, z, s, o, xs, as, last, zc, m), St.Few(p, z, xs, keep, last, Wy.Turns(as), n)), +g: Gc.And(Ds.Ground(m), Ds.Stage(keep, last, m)),
  +e: Gc.Alt({last == True{} : Bool}, {Wa.Hosts.last(as, False{}) == False{} : Bool}), +b: Ne.Bond(St.Two(z), Ds.Base(), keep, last, m, u), +a: Ahead(p, z, group, as, last, zc, m)) -> Go(p, z, s, n, group, keep, o, xs, zc, u):
  (as, (last, (m, ((c, ((g, b), Inr{e})), a))))

# it may be longer now. Then the way has one answer more, and says anew what comes next
def longer.to(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +w: Mm.Buffers, +c: Gc.And(St.Came(p, z, s, o, xs, as, False{}, zc, w), St.Few(p, z, xs, False{}, False{}, Wy.Turns(as), n)), +h: St.Near(z, False{}, False{}, as, w, u), x: Next(p, z, group, as, False{}, zc, w)) -> Looks(p, z, s, n, group, False{}, o, xs, zc, u):
  match x:
    case Inl{g}:
      Inl{Tuple{as, Tuple{False{}, Tuple{w, Tuple{(c, Inl{(K.p2.fst(Gc.And(Ds.Ground(w), Ds.Stage(False{}, False{}, w)), Ne.Bond(St.Two(z), Ds.Base(), False{}, False{}, w, u), K.p2.fst(Ds.Inv(St.Two(z), Ds.Base(), False{}, False{}, w, u), Gc.Alt({False{} == False{} : Bool}, Gc.Alt({False{} == True{} : Bool}, {Wa.Hosts.last(as, False{}) == False{} : Bool})), h)),
        Inl{K.p2.snd(Gc.And(Ds.Ground(w), Ds.Stage(False{}, False{}, w)), Ne.Bond(St.Two(z), Ds.Base(), False{}, False{}, w, u), K.p2.fst(Ds.Inv(St.Two(z), Ds.Base(), False{}, False{}, w, u), Gc.Alt({False{} == False{} : Bool}, Gc.Alt({False{} == True{} : Bool}, {Wa.Hosts.last(as, False{}) == False{} : Bool})), h))})}), g}}}}}
    case Inr{+a}:
      Inr{(as, (False{}, (w, ((c, h), a))))}

def no.hosts(+as: Tr.Acts(), e: Gc.Alt({False{} == True{} : Bool}, {Wa.Hosts.last(as, False{}) == False{} : Bool})) -> {Wa.Hosts.last(as, False{}) == False{} : Bool}:
  match e:
    case Inl{x}:
      K.ff({Wa.Hosts.last(as, False{}) == False{} : Bool}, x)
    case Inr{x}:
      x

def more.at(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +m: Mm.Buffers, +y: U32, +d: Mm.Buffer, c: Gc.And(St.Came(p, z, s, o, xs, as, False{}, zc, m), St.Few(p, z, xs, False{}, False{}, Wy.Turns(as), n)), +g: Ds.Ground(m), +st: Ds.Stage(False{}, False{}, m), +e: {Wa.Hosts.last(as, False{}) == False{} : Bool}, +op: Wa.Opens(St.Part(p, z), zc, m), b: Bg.More(St.Two(z), Ds.Base(), m, u, y, d), ls: St.Laws()) -> Looks(p, z, s, n, group, False{}, o, xs, zc, u):
  match c b:
    case Tuple{+ca, +fe} Tuple{+ly, Tuple{+bd, Tuple{+ho, +nx}}}:
      +w = Gw.Way(m, y, d)
      +a = {Tr.Act.host{w} : Tr.Act}
      +as2 = {Tr.Join(as, [a]) : Tr.Acts()}
      +c2 = {more.came(p, z, s, o, xs, as, zc, m, w, ho, K.p2.snd(Dp.Both(m), S.Control.is(m, 0, 0), st), nx, op, e, ca) : St.Came(p, z, s, o, xs, as2, False{}, zc, w)}
      longer.to(p, z, s, n, group, o, xs, zc, u, as2, w, (c2, more.few(p, z, xs, as, w, n, fe)), more.near(z, as2, m, u, y, d, ly, g, ho, bd, st), next(p, z, s, group, o, xs, as2, False{}, zc, w, c2, ls))

def alive(keep: Bool, last: Bool, +p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +m: Mm.Buffers, +c: Gc.And(St.Came(p, z, s, o, xs, as, last, zc, m), St.Few(p, z, xs, keep, last, Wy.Turns(as), n)), +g: Gc.And(Ds.Ground(m), Ds.Stage(keep, last, m)), +e: Gc.Alt({last == True{} : Bool}, {Wa.Hosts.last(as, False{}) == False{} : Bool}),
  b: Bg.Begun(St.Two(z), Ds.Base(), keep, last, m, u), a: Ahead(p, z, group, as, last, zc, m), ls: St.Laws()) -> Looks(p, z, s, n, group, keep, o, xs, zc, u):
  match keep last b:
    case +k +l Inl{+bd}:
      Inr{same(p, z, s, n, group, k, l, o, xs, zc, u, as, m, c, g, e, bd, a)}
    case False{} False{} Inr{Tuple{_, Tuple{+y, Tuple{+d, +mo}}}}:
      +op = {ahead.open(p, z, group, as, False{}, zc, m, a) : Wa.Opens(St.Part(p, z), zc, m)}
      more.at(p, z, s, n, group, o, xs, zc, u, as, m, y, d, c, K.p2.fst(Ds.Ground(m), Ds.Stage(False{}, False{}, m), g), K.p2.snd(Ds.Ground(m), Ds.Stage(False{}, False{}, m), g), no.hosts(as, e), op, mo, ls)
    case True{} +l Inr{Tuple{Tuple{x, _}, _}}:
      K.ft(Looks(p, z, s, n, group, True{}, o, xs, zc, u), x)
    case False{} True{} Inr{Tuple{Tuple{_, x}, _}}:
      K.ft(Looks(p, z, s, n, group, False{}, o, xs, zc, u), x)

def live.to(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +keep: Bool, +last: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +m: Mm.Buffers, +c: Gc.And(St.Came(p, z, s, o, xs, as, last, zc, m), St.Few(p, z, xs, keep, last, Wy.Turns(as), n)), +g: Gc.And(Ds.Ground(m), Ds.Stage(keep, last, m)), +e: Gc.Alt({last == True{} : Bool}, {Wa.Hosts.last(as, False{}) == False{} : Bool}),
  +b: Bg.Begun(St.Two(z), Ds.Base(), keep, last, m, u), ls: St.Laws(), x: Next(p, z, group, as, last, zc, m)) -> Looks(p, z, s, n, group, keep, o, xs, zc, u):
  match x:
    case Inl{h}:
      Inl{Tuple{as, Tuple{last, Tuple{m, Tuple{(c, Inl{(g, b)}), h}}}}}
    case Inr{+a}:
      alive(keep, last, p, z, s, n, group, o, xs, zc, u, as, m, c, g, e, b, a, ls)

def live(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +keep: Bool, +last: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +as: Tr.Acts(), +m: Mm.Buffers, +f: Ac.Fits(St.Two(z)), +c: Gc.And(St.Came(p, z, s, o, xs, as, last, zc, m), St.Few(p, z, xs, keep, last, Wy.Turns(as), n)), h: St.Live(z, keep, last, as, m, v), +nr: So.Near(keep, St.Two(z), v, u), x: Next(p, z, group, as, last, zc, m), ls: St.Laws()) -> Looks(p, z, s, n, group, keep, o, xs, zc, u):
  ((+g, +bd), +e) = h
  (+gr, +st) = g
  live.to(p, z, s, n, group, keep, last, o, xs, zc, u, as, m, c, g, e, St.begun(St.Two(z), keep, last, m, v, u, f, St.front.of(St.Two(z), m, gr), St.calm.of(keep, last, m, st), bd, nr), ls, x)

def dead.on(+keep: Bool, +last: Bool, +two: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, h: St.Dead(keep, last, m, v), +nr: So.Near(keep, two, v, u)) -> St.Dead(keep, last, m, u):
  (a, (b, +c)) = h
  (a, (b, near.zero(keep, two, v, u, 6, c, nr)))

def by(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +keep: Bool, +last: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +as: Tr.Acts(), +m: Mm.Buffers, +f: Ac.Fits(St.Two(z)), +c: Gc.And(St.Came(p, z, s, o, xs, as, last, zc, m), St.Few(p, z, xs, keep, last, Wy.Turns(as), n)), h: Gc.Alt(St.Live(z, keep, last, as, m, v), St.Dead(keep, last, m, v)), +nr: So.Near(keep, St.Two(z), v, u), x: Next(p, z, group, as, last, zc, m), ls: St.Laws()) -> Looks(p, z, s, n, group, keep, o, xs, zc, u):
  match h:
    case Inl{+a}:
      live(p, z, s, n, group, keep, last, o, xs, zc, v, u, as, m, f, c, a, nr, x, ls)
    case Inr{+d}:
      dead(p, z, s, n, group, keep, o, xs, zc, u, as, last, m, c, dead.on(keep, last, St.Two(z), m, v, u, d, nr), x)

# LEMMA
def look(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +f: Ac.Fits(St.Two(z)), h: St.Stand(p, z, s, n, keep, o, xs, zc, v), +nr: So.Near(keep, St.Two(z), v, u), l1: St.Laws(), l2: St.Laws()) -> Looks(p, z, s, n, group, keep, o, xs, zc, u):
  (+as, (+last, (+m, (+c, +a)))) = h
  by(p, z, s, n, group, keep, last, o, xs, zc, v, u, as, m, f, c, a, nr, next(p, z, s, group, o, xs, as, last, zc, m, K.p2.fst(St.Came(p, z, s, o, xs, as, last, zc, m), St.Few(p, z, xs, keep, last, Wy.Turns(as), n), c), l1), l2)
