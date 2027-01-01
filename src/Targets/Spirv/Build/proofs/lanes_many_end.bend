import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/host/low.bend as Lo
import ../../tuning.bend as Tun
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_follow.bend as Fo
import ./lanes_solo.bend as So
import ./lanes_x2.bend as X
import ./lanes_done_parts.bend as Dp
import ./lanes_done_near.bend as Ne
import ./lanes_done_give.bend as Gi
import ./lanes_done_begin.bend as Bg
import ./lanes_done_state.bend as Ds
import ./lanes_done_turn.bend as Du
import ./lanes_done_answer.bend as An
import ./lanes_many_whole.bend as Wh
import ./lanes_done_way.bend as Wa
import ./lanes_many_stand.bend as St
import ./lanes_many_closed.bend as Cl
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_done_turned.bend as Td
import ./lanes_x2_word.bend as Xw
import ./lanes_many_look.bend as Lk
import ./lanes_many_go.bend as Go
import ../../Model/impl.bend as Sv
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Flow/spec.bend as Fs
import ./lanes_solo_goes.bend as Ge
import ./lanes_done_put.bend as Pt
import ./lanes_done_served.bend as Se
import ./lanes_done_input.bend as In
import ./lanes_done_said.bend as Sa
import ./lanes_done_next.bend as Dx
import ./lanes_done_steps.bend as Dn
import ./lane_done_way.bend as Dw
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/ins.bend as I
import ../../../../Compiler/Native/impl.bend as Nt

# The end of a part
# =================
#
# For Done.law. The way is at the end of a part, and a dispatch began with the buffers u. The status is not 0, or the program comes to its first call. LEMMA end: what the lane does there is what a road asks (At), and the next part begins behind it. P: as in Road.at of ./lanes_boots.bend. C: the program arrives, T: the lane takes a turn, G: it asks for pages

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def At(-P: B.Later(), C: Type, T: (B.Says -> Type), G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, q: Nat, o: B.Says) -> Type:
  match q o:
    case 0n B.Says.has{}:
      Either<C, T(B.Says.has{})>
    case 0n +o0:
      T(o0)
    case 1n B.Says.wants{}:
      B.Road.input(P, xs, zc, u)
    case 2n B.Says.gives{Fs.Turn.halt{+out}}:
      B.Saying(u, out)
    case 3n B.Says.gives{Fs.Turn.ask{+req, _}}:
      B.Saying(u, req) & P(False{}, B.Says.wants{}, xs, zc, B.Served(u))
    case 4n +o0:
      G(o0)
    case 5n _:
      {Dp.Free(z) == False{} : Bool}
    case 6n B.Says.gives{Fs.Turn.none{}}:
      Unit
    case 6n B.Says.has{}:
      N.Stuck(X.Fixed.g(z), s)
    case _ _:
      Empty

# how the road goes on from a place beside the way
def Goes(-P: B.Later(), +z: X.Fixed, +s: Fl.Step, +k: Nat) -> Type:
  @+p: St.Seg -> @+keep: Bool -> @+o: B.Says -> @+xs: X.Bs() -> @+zc: S.Cpu -> @+v: Mm.Buffers -> St.Stand(p, z, s, k, keep, o, xs, zc, v) -> P(keep)(o)(xs)(zc)(v)

# The host comes next
# -------------------

# a question of the way is one of the real lane, or the lane gave up
def Side(+two: Nat, +q: U32, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And({keep == True{} : Bool}, {last == False{} : Bool}), Gc.And(S.Control.is(u, 0, q), Gc.Alt({6 == q : U32}, Ds.Inv(two, Ds.Base(), True{}, False{}, m, u))))

def side.dead(+two: Nat, +q: U32, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +e: S.Control.is(m, 0, q), d: St.Dead(keep, last, m, u)) -> Side(two, q, keep, last, m, u):
  (kl, (+a, +b)) = d
  +q6 = {Cl.one(m, 0, 6, q, a, e) : {6 == q : U32}}
  (kl, ((%q6 : S.Control.is(u, 0, _); b), Inl{q6}))

def side(keep: Bool, last: Bool, +z: X.Fixed, +q: U32, +m: Mm.Buffers, +u: Mm.Buffers, +e: S.Control.is(m, 0, q), +ne: {U32.is_eq(0, q) == False{} : Bool}, b: Lk.Beside(z, keep, last, m, u)) -> Side(St.Two(z), q, keep, last, m, u):
  match keep last b:
    case +k +l Inr{d}:
      side.dead(St.Two(z), q, k, l, m, u, e, d)
    case True{} False{} Inl{Tuple{+gs, Inl{+bd}}}:
      (({==}, {==}), (Ds.status.same(St.Two(z), True{}, False{}, Ds.Base(), m, u, q, e, bd), Inr{(gs, bd)}))
    case True{} True{} Inl{Tuple{Tuple{_, +z0}, _}}:
      Empty.absurd(Side(St.Two(z), q, True{}, True{}, m, u), Cl.ne(0, q, Cl.one(m, 0, 0, q, z0, e), ne, {==}))
    case False{} False{} Inl{Tuple{Tuple{_, Tuple{_, +z0}}, _}}:
      Empty.absurd(Side(St.Two(z), q, False{}, False{}, m, u), Cl.ne(0, q, Cl.one(m, 0, 0, q, z0, e), ne, {==}))
    case False{} True{} Inl{Tuple{Tuple{_, no}, _}}:
      Empty.absurd(Side(St.Two(z), q, False{}, True{}, m, u), no)
    case True{} False{} Inl{Tuple{_, Inr{Tuple{Tuple{x, _}, _}}}}:
      K.ft(Side(St.Two(z), q, True{}, False{}, m, u), x)

# no one gave up
def live(+two: Nat, +q: U32, +m: Mm.Buffers, +u: Mm.Buffers, +ne: {U32.is_eq(6, q) == False{} : Bool}, a: Gc.Alt({6 == q : U32}, Ds.Inv(two, Ds.Base(), True{}, False{}, m, u))) -> Ds.Inv(two, Ds.Base(), True{}, False{}, m, u):
  match a:
    case Inl{e}:
      Empty.absurd(Ds.Inv(two, Ds.Base(), True{}, False{}, m, u), Cl.ne(6, q, e, ne, {==}))
    case Inr{i}:
      i

# the question of the way is that of the real lane
def asked.by(+m: Mm.Buffers, +u: Mm.Buffers, +a: U32, +n: U32, w: S.Words.both(2n, m, 0, 3n, u, 0, 3n), h: B.Asked(m, a, n)) -> B.Asked(u, a, n):
  (+e4, (+e3, _)) = w
  (+m3, +m4) = h
  (Equal.trans(Mu(), Me.Read(u, 0, 3), Me.Read(m, 0, 3), Some{a}, Equal.sym(Mu(), Me.Read(m, 0, 3), Me.Read(u, 0, 3), e3), m3), Equal.trans(Mu(), Me.Read(u, 0, 4), Me.Read(m, 0, 4), Some{n}, Equal.sym(Mu(), Me.Read(m, 0, 4), Me.Read(u, 0, 4), e4), m4))

def asked(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +a: U32, +n: U32, i: Ds.Inv(two, Ds.Base(), True{}, False{}, m, u), h: B.Asked(m, a, n)) -> B.Asked(u, a, n):
  (_, (_, (_, (+ak, _)))) = i
  asked.by(m, u, a, n, An.asked.of(m, u, ak), h)

def says.of(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +x: Dp.Bytes(), +i: Ds.Inv(two, Ds.Base(), True{}, False{}, m, u), c: Ds.Inv(two, Ds.Base(), True{}, False{}, m, u), h: Dp.Says(m, x)) -> B.Saying(u, x):
  (((_, ((+y, (+ly, +sy)), _)), _), (_, (((+lo, _), +sz), _))) = c
  (+a, (+n, ((+ak, _), +e))) = h
  (a, (n, (asked(two, m, u, a, n, i, ak), Sa.said(a, n, x, m, u, y, ly, sy, lo, sz, e))))

# LEMMA: the real lane says the same bytes
def saying(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +x: Dp.Bytes(), +i: Ds.Inv(two, Ds.Base(), True{}, False{}, m, u), h: Dp.Says(m, x)) -> B.Saying(u, x):
  says.of(two, m, u, x, i, i, h)

# The next part
# -------------

def begin(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers, +st: St.Start(p, z, s, o, xs, zc, m), +pl: S.Placed(zc), +wh: Wh.Whole(m, St.Two(z)), +i: Ds.Inv(St.Two(z), Ds.Base(), keep, St.Waits(p), m, v),
  +le: Gc.Le(Nat.add(St.Pend(keep, St.Waits(p)), Nat.add(Nat.double(St.Most(p, X.Fixed.x(z))), St.Rest(p, X.Fixed.x(z), xs))), k)) -> St.Stand(p, z, s, k, keep, o, xs, zc, v):
  (Nil{}, (St.Waits(p), (m, (((((zc, (m, (st, ({==}, ({==}, {==}))))), (Unit{}, (pl, wh)))), (St.Most(p, X.Fixed.x(z)), ({==}, le))), Inl{(i, Inr{{==}})}))))

# what is left behind the part
def left(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +t: Nat, +k: Nat, h: St.Few(p, z, xs, True{}, False{}, t, 1n+k)) -> Gc.Le(St.Rest(p, X.Fixed.x(z), xs), k):
  (+r, (_, +l)) = h
  +c = St.Rest(p, X.Fixed.x(z), xs)
  K.le.trans(c, Nat.add(Nat.double(r), c), k, (%K.add.comm(c, Nat.double(r)) : Gc.Le(c, _); K.le.add(c, Nat.double(r))), l)

def left.side(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +two: Nat, +q: U32, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +t: Nat, +k: Nat, d: Side(two, q, keep, last, m, u), h: St.Few(p, z, xs, keep, last, t, 1n+k)) -> Gc.Le(St.Rest(p, X.Fixed.x(z), xs), k):
  ((+a, +b), _) = d
  left(p, z, xs, t, k, (%a : St.Few(p, z, xs, _, False{}, t, 1n+k); (%b : St.Few(p, z, xs, keep, _, t, 1n+k); h)))

# the lane stands in Turn.out, with no high half of an answer and no scan
def Calm(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(v, 5, 0), N.Scan.none(v, two))

def calm.code(+ev: I.Env, +i: Nat, +ws: Dp.Words(), +st: I.St, +d: S.Cpu, +v: Mm.Buffers, h: Dp.Code.at(ev, i, ws, st, d, v)) -> S.Control.is(v, 5, 0):
  (_, (_, (_, (((_, ((_, (_, (+r5, _))), _)), _), _)))) = h
  r5

def calm.of(+z: X.Fixed, +ev: I.Env, +i: Nat, +ws: Dp.Words(), +us: Dp.Words(), +m: Dp.Words(), +r: Gc.Regs, +pg: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Dp.Calm(z, ev, i, ws, us, m, r, pg, d, v)) -> Calm(St.Two(z), v):
  (c, (sc, _)) = h
  (calm.code(ev, i, ws, I.St{m, Dw.Regs(r, us), pg}, d, v, c), sc)

def calm.rests(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +i: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Dp.Rests(z, f, i, d, v)) -> Calm(St.Two(z), v):
  (_, (+ds, (_, (_, (+us, (+m, (+r, (+pg, (_, (_, (+c, _))))))))))) = h
  calm.of(z, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), i, Nil{}, us, m, r, pg, d, v, c)

def calm.wants(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, h: Dp.Wants(z, f, d, v)) -> Calm(St.Two(z), v):
  match h:
    case Inl{r}:
      calm.rests(z, f, 0n, d, v, r)
    case Inr{Inl{r}}:
      calm.rests(z, f, Dp.Again(), d, v, r)
    case Inr{Inr{r}}:
      calm.rests(z, f, Dp.Enter(), d, v, r)

def calm.has(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +d: S.Cpu, +v: Mm.Buffers, h: Dp.Has(z, f, x, d, v)) -> Calm(St.Two(z), v):
  (_, (+ds, (_, (_, (+us, (+m, (+r, (+pg, (_, (_, (+a, (+c, _)))))))))))) = h
  calm.of(z, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), Dp.Runs(), [Nt.Wd.num{Dp.Len(x)}, Nt.Wd.adr{a}], us, m, r, pg, d, v, c)

# The request
# -----------

def both.of(+m: Mm.Buffers, h: Dp.Both(m), sz: Du.Sizes(m, B.Served(m))) -> Dp.Both(B.Served(m)):
  ((+p, (+n, (+w34, (+s1, +r1)))), (+q, (+w38, (+l2, +s2)))) = h
  (_, (+z1, +z2)) = sz
  +ps = {Se.Zero() : Pt.Puts()}
  ((p, (n, (Equal.trans(Mu(), Me.Read(B.Served(m), 0, 34), Me.Read(m, 0, 34), Some{p}, Pt.do.out(ps, m, 34, {==}), w34), (Equal.trans(Mu(), W.Size(B.Served(m), 1), W.Size(m, 1), Some{n}, z1, s1), r1)))),
    (q, (Equal.trans(Mu(), Me.Read(B.Served(m), 0, 38), Me.Read(m, 0, 38), Some{q}, Pt.do.out(ps, m, 38, {==}), w38), (l2, Equal.trans(Mu(), W.Size(B.Served(m), 2), W.Size(m, 2), Some{U32.mul(q, 16384)}, z2, s2)))))

def both.served(+m: Mm.Buffers, h: Dp.Both(m)) -> Dp.Both(B.Served(m)):
  both.of(m, h, Se.sizes(Se.Zero(), m, m, Se.still(m)))

# LEMMA: the host took the request
def served(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +f: Ac.Fits(two), h: Ds.Inv(two, Ds.Base(), True{}, False{}, m, u)) -> Ds.Inv(two, Ds.Base(), False{}, False{}, B.Served(m), B.Served(u)):
  ((+g, (+bo, _)), +bd) = h
  +b = {Ds.ground.big(m, g) : Lo.Big(m)}
  ((Se.ground.do(Se.Zero(), m, m, Se.still(m), {==}, g), (both.served(m, bo), Gi.word(Se.Zero(), m, 0, 0, b, {==}, {==}))), Se.served(two, m, u, f, b, bd))

# Said
# ----

# what the next step is, when the status is q
def To(-P: B.Later(), C: Type, T: (B.Says -> Type), G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +o: B.Says) -> Type:
  At(P, C, T, G, z, s, xs, zc, u, B.Status(u), o)

def to.at(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +o: B.Says, +q: U32, +e: S.Control.is(u, 0, q), x: At(P, C, T, G, z, s, xs, zc, u, U32.to_nat(q), o)) -> To(P, C, T, G, z, s, xs, zc, u, o):
  %Equal.sym(Nat, B.Status(u), U32.to_nat(q), Ge.status(u, q, e)) : At(P, C, T, G, z, s, xs, zc, u, _, o)
  x

def sum(a: Nat, +b: Nat) -> {Nat.add(Nat.double(a), 1n+Nat.double(b)) == 1n+Nat.double(Nat.add(a, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 2n+x, Nat.add(Nat.double(p), 1n+Nat.double(b)), 1n+Nat.double(Nat.add(p, b)), sum(p, b))

def said.halt(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +keep: Bool, +last: Bool, +out: Dp.Bytes(), +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +y: Dp.Says(m, out), h: Side(St.Two(z), 2, keep, last, m, u)) -> To(P, C, T, G, z, s, xs, zc, u, B.Says.gives{Fs.Turn.halt{out}}):
  (_, (+e, +a)) = h
  to.at(P, C, T, G, z, s, xs, zc, u, B.Says.gives{Fs.Turn.halt{out}}, 2, e, saying(St.Two(z), m, u, out, live(St.Two(z), 2, m, u, {==}, a), y))

def said.none(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +keep: Bool, +last: Bool, +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, h: Side(St.Two(z), 6, keep, last, m, u)) -> To(P, C, T, G, z, s, xs, zc, u, B.Says.gives{Fs.Turn.none{}}):
  (_, (+e, _)) = h
  to.at(P, C, T, G, z, s, xs, zc, u, B.Says.gives{Fs.Turn.none{}}, 6, e, Unit{})

# the steps of the question and of all that comes behind it
def ask.left(+z: X.Fixed, +r: Fl.Val, +f: Maybe<&2, Fl.Val>, +xs: X.Bs(), +k: Nat, le: Gc.Le(St.Rest(St.Seg.said{r}, X.Fixed.x(z), xs), k)) -> Gc.Le(Nat.add(Nat.double(St.Most(St.Seg.asks{f}, X.Fixed.x(z))), St.Rest(St.Seg.asks{f}, X.Fixed.x(z), xs)), k):
  %Equal.sym(Nat, Nat.add(Nat.double(Dn.Asks.turns(X.Fixed.x(z))), 1n+Nat.double(Nat.double(Dn.Takes.turns(X.Fixed.x(z), Dn.First(xs))))), 1n+Nat.double(Nat.add(Dn.Asks.turns(X.Fixed.x(z)), Nat.double(Dn.Takes.turns(X.Fixed.x(z), Dn.First(xs))))), sum(Dn.Asks.turns(X.Fixed.x(z)), Nat.double(Dn.Takes.turns(X.Fixed.x(z), Dn.First(xs))))) : Gc.Le(_, k)
  le

def ask.stand(+z: X.Fixed, +s: Fl.Step, +k: Nat, +r: Fl.Val, +f: Fl.Val, +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +le: Gc.Le(St.Rest(St.Seg.said{r}, X.Fixed.x(z), xs), k), +co: Dx.Comes(z, s, Some{f}, xs), +w: Dp.Wants(z, Some{f}, zc, B.Served(m)), +i: Ds.Inv(St.Two(z), Ds.Base(), True{}, False{}, m, u)) ->
  St.Stand(St.Seg.asks{Some{f}}, z, s, k, False{}, B.Says.wants{}, xs, zc, B.Served(u)):
  begin(St.Seg.asks{Some{f}}, z, s, k, False{}, B.Says.wants{}, xs, zc, B.Served(m), B.Served(u), ({==}, (co, (fi, w))), pl, Wh.none(B.Served(m), St.Two(z), K.p2.snd(S.Control.is(B.Served(m), 5, 0), N.Scan.none(B.Served(m), St.Two(z)), calm.wants(z, Some{f}, zc, B.Served(m), w))),
    served(St.Two(z), m, u, Xw.fits(z, fi), i), ask.left(z, r, Some{f}, xs, k, le))

def said.ask(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +last: Bool, +r: Fl.Val, +req: Dp.Bytes(), +f: Fl.Val, +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +le: Gc.Le(St.Rest(St.Seg.said{r}, X.Fixed.x(z), xs), k), +co: Dx.Comes(z, s, Some{f}, xs),
  +y: Dp.Says(m, req), +w: Dp.Wants(z, Some{f}, zc, B.Served(m)), h: Side(St.Two(z), 3, keep, last, m, u), go: Goes(P, z, s, k)) -> To(P, C, T, G, z, s, xs, zc, u, B.Says.gives{Fs.Turn.ask{req, f}}):
  (_, (+e, +a)) = h
  +i = {live(St.Two(z), 3, m, u, {==}, a) : Ds.Inv(St.Two(z), Ds.Base(), True{}, False{}, m, u)}
  to.at(P, C, T, G, z, s, xs, zc, u, B.Says.gives{Fs.Turn.ask{req, f}}, 3, e, (saying(St.Two(z), m, u, req, i, y), go(St.Seg.asks{Some{f}})(False{})(B.Says.wants{})(xs)(zc)(B.Served(u))(ask.stand(z, s, k, r, f, xs, zc, m, u, fi, pl, le, co, w, i))))

def said.turn(t: Fs.Turn, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +last: Bool, +r: Fl.Val, +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +t0: Nat, +fe: St.Few(St.Seg.said{r}, z, xs, keep, last, t0, 1n+k),
  +af: Dx.After(z, s, t, xs), +b: Lk.Beside(z, keep, last, m, u), h: Dp.Said.turn(t, z, zc, m), go: Goes(P, z, s, k)) -> To(P, C, T, G, z, s, xs, zc, u, B.Says.gives{t}):
  match t af h:
    case Fs.Turn.halt{+out} _ Tuple{+e, +y}:
      said.halt(P, C, T, G, z, s, keep, last, out, xs, zc, m, u, y, side(keep, last, z, 2, m, u, e, {==}, b))
    case Fs.Turn.ask{+req, +f} +co Tuple{+e, Tuple{+y, +w}}:
      said.ask(P, C, T, G, z, s, k, keep, last, r, req, f, xs, zc, m, u, fi, pl, left.side(St.Seg.said{r}, z, xs, St.Two(z), 3, keep, last, m, u, t0, k, side(keep, last, z, 3, m, u, e, {==}, b), fe), co, y, w, side(keep, last, z, 3, m, u, e, {==}, b), go)
    case Fs.Turn.none{} _ +e:
      said.none(P, C, T, G, z, s, keep, last, xs, zc, m, u, side(keep, last, z, 6, m, u, e, {==}, b))
    case Fs.Turn.wrong{} _ no:
      Empty.absurd(To(P, C, T, G, z, s, xs, zc, u, B.Says.gives{Fs.Turn.wrong{}}), no)
    case Fs.Turn.more{} _ no:
      Empty.absurd(To(P, C, T, G, z, s, xs, zc, u, B.Says.gives{Fs.Turn.more{}}), no)

# the run ends for want of memory
def short(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +keep: Bool, +last: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fr: {Dp.Free(z) == False{} : Bool}, d: Side(St.Two(z), 5, keep, last, m, u)) -> To(P, C, T, G, z, s, xs, zc, u, o):
  (_, (+e, _)) = d
  to.at(P, C, T, G, z, s, xs, zc, u, o, 5, e, fr)

# LEMMA
def said.end(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +last: Bool, +r: Fl.Val, +xs: X.Bs(), +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +pl: S.Placed(zc), +t0: Nat, +fe: St.Few(St.Seg.said{r}, z, xs, keep, last, t0, 1n+k),
  +af: Dx.After(z, s, Fs.Val.turn(r), xs), +b: Lk.Beside(z, keep, last, m, u), h: Dp.Said.goal(z, r, zc, m), go: Goes(P, z, s, k)) -> To(P, C, T, G, z, s, xs, zc, u, B.Says.gives{Fs.Val.turn(r)}):
  match h:
    case Inl{Tuple{+e, +fr}}:
      short(P, C, T, G, z, s, keep, last, B.Says.gives{Fs.Val.turn(r)}, xs, zc, m, u, fr, side(keep, last, z, 5, m, u, e, {==}, b))
    case Inr{t}:
      said.turn(Fs.Val.turn(r), P, C, T, G, z, s, k, keep, last, r, xs, zc, m, u, fi, pl, t0, fe, af, b, t, go)
