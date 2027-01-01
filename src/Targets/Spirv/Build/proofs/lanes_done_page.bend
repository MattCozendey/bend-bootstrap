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
import ./lanes_done_whole.bend as Wh
import ./lanes_done_way.bend as Wa
import ./lanes_done_stand.bend as St
import ./lanes_done_closed.bend as Cl
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_done_turned.bend as Td
import ./lanes_x2_word.bend as Xw
import ./lanes_done_look.bend as Lk
import ./lanes_done_go.bend as Go
import ../../Model/impl.bend as Sv

# The host gives pages
# ====================
#
# For Done.law. The real lane asks for pages, and so does the way. LEMMA pages: the host answers, the way takes the same answer, and the real lane stands beside it again

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Pages(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +x: Maybe<&2, Nat>) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, n => Hp.Ex(Mm.Buffers, w => Gc.And(Gc.And(Gc.And(Yes(U32.is_lt(a, 3)), Yes(U32.is_lt(0, a))), Gc.And(Hp.Ex(U32, p => N.Pages.are(u, a, p)), B.Asked(u, a, n))),
    Gc.And(Gc.And({Sv.Spirv.grow(u, a, n, x, X.Fixed.most(z)) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w)), St.Stand(p, z, s, k, True{}, o, xs, zc, B.Served(w)))))))

# the acts of the way with the answer w more
def As(+as: Tr.Acts(), +w: Mm.Buffers) -> Tr.Acts():
  Tr.Join(as, [Tr.Act.host{w}])

def came(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +as: Tr.Acts(), +zc: S.Cpu, +m: Mm.Buffers, +w: Mm.Buffers, h: Gi.Host(St.Two(z), Bg.Most(), m, w), +fl: Wa.If(Dp.Free(z), Wy.Fills(X.Fixed.most(z), m, w)), +st: S.Control.is(m, 0, 4), +op: Wa.Opens(St.Part(p, z), zc, m), +e: {Wa.Hosts.last(as, False{}) == False{} : Bool}, c: St.Came(p, z, s, o, xs, as, False{}, zc, m)) ->
  St.Came(p, z, s, o, xs, As(as, w), True{}, zc, w):
  match h c:
    case Tuple{Tuple{+pt, +lw}, +an} Tuple{Tuple{+d, Tuple{+v, Tuple{+sa, +ma}}}, Tuple{+sg, Tuple{+pl, +wh}}}:
      ((d, (v, (sa, Wa.snoc(as, Tr.Act.host{w}, St.Part(p, z), St.Waits(p), False{}, True{}, d, v, zc, m, zc, w, ((Nil{}, (({==}, ({==}, {==})), pt)), (Inl{(st, {==})}, ((an, lw), fl))), op, ma)))), (Wa.single(as, Tr.Act.host{w}, Inr{e}, sg), (pl, Wh.host(St.Two(z), m, w, pt, wh))))

def few(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +as: Tr.Acts(), +w: Mm.Buffers, +k: Nat, h: St.Few(p, z, xs, True{}, False{}, Wy.Turns(as), 1n+k)) -> St.Few(p, z, xs, True{}, True{}, Wy.Turns(As(as, w)), k):
  %Equal.sym(Nat, Wy.Turns(As(as, w)), Wy.Turns(as), Wa.turns.snoc(as, Tr.Act.host{w})) : St.Few(p, z, xs, True{}, True{}, _, k)
  Go.few.host(p, z, xs, Wy.Turns(as), k, h)

def pages.of(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +x: Maybe<&2, Nat>, +as: Tr.Acts(), +m: Mm.Buffers, +c: St.Came(p, z, s, o, xs, as, False{}, zc, m), +fe: St.Few(p, z, xs, True{}, False{}, Wy.Turns(as), 1n+k), +op: Wa.Opens(St.Part(p, z), zc, m), +e: {Wa.Hosts.last(as, False{}) == False{} : Bool}, +st: S.Control.is(m, 0, 4),
  h: An.Answered(St.Two(z), Dp.Free(z), X.Fixed.most(z), x, m, u)) -> Pages(p, z, s, k, o, xs, zc, u, x):
  (+a, (+n, (+w, (+m2, ((+l, +q), ((+g, +cz), ((+ho, +fl), +iv))))))) = h
  (a, (n, (w, ((l, q), ((g, cz), (As(as, m2), (True{}, (m2, ((came(p, z, s, o, xs, as, zc, m, m2, ho, fl, st, op, e, c), few(p, z, xs, as, m2, k, fe)), Inl{(iv, Inl{{==}})})))))))))

# Only behind a turn does a lane ask
# ----------------------------------

def no.zero(+m: Mm.Buffers, +a: S.Control.is(m, 0, 4), +b: S.Control.is(m, 0, 0), -X: Type) -> X:
  Empty.absurd(X, Cl.ne(4, 0, Go.one.eq(m, 0, 4, 0, a, b), {==}, {==}))

def hosts.of(+as: Tr.Acts(), a: Gc.Alt({True{} == False{} : Bool}, Gc.Alt({False{} == True{} : Bool}, {Wa.Hosts.last(as, False{}) == False{} : Bool}))) -> {Wa.Hosts.last(as, False{}) == False{} : Bool}:
  match a:
    case Inl{x}:
      K.ft({Wa.Hosts.last(as, False{}) == False{} : Bool}, x)
    case Inr{Inl{x}}:
      K.ff({Wa.Hosts.last(as, False{}) == False{} : Bool}, x)
    case Inr{Inr{x}}:
      x

def five.of(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, n: So.Near(True{}, two, v, u)) -> S.Control.is(u, 5, 0):
  match n:
    case Tuple{_, Tuple{Inl{x}, _}}:
      K.ft(S.Control.is(u, 5, 0), x)
    case Tuple{_, Tuple{Inr{Tuple{_, Tuple{x, _}}}, _}}:
      x

def most.of(+z: X.Fixed, h: X.Fixed.fine(z)) -> Yes(U32.is_lt(X.Fixed.most(z), 65536)):
  (_, (l, _)) = h
  l

def pages.at(keep: Bool, last: Bool, +p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +x: Maybe<&2, Nat>, +as: Tr.Acts(), +m: Mm.Buffers, +fi: X.Fixed.fine(z), +gv: Gc.Alt({Dp.Free(z) == False{} : Bool}, Yes(Maybe.is_some(&2, Nat, x))), +st: S.Control.is(m, 0, 4), +op: Wa.Opens(St.Part(p, z), zc, m),
  nr: So.Near(keep, St.Two(z), v, u), c: Gc.And(St.Came(p, z, s, o, xs, as, last, zc, m), St.Few(p, z, xs, keep, last, Wy.Turns(as), 1n+k)), n: St.Near(z, keep, last, as, m, u)) -> Pages(p, z, s, k, o, xs, zc, u, x):
  match keep last nr c n:
    case True{} False{} nr0 Tuple{+ca, +fe} Tuple{+iv, +al}:
      pages.of(p, z, s, k, o, xs, zc, u, x, as, m, ca, fe, op, hosts.of(as, al), st, An.answer(St.Two(z), Dp.Free(z), X.Fixed.most(z), x, m, u, Xw.fits(z, fi), most.of(z, fi), gv, st, five.of(St.Two(z), v, u, nr0), iv))
    case True{} True{} _ _ Tuple{Tuple{Tuple{_, +y}, _}, _}:
      no.zero(m, st, y, Pages(p, z, s, k, o, xs, zc, u, x))
    case False{} True{} _ _ Tuple{Tuple{Tuple{_, y}, _}, _}:
      Empty.absurd(Pages(p, z, s, k, o, xs, zc, u, x), y)
    case False{} False{} _ _ Tuple{Tuple{Tuple{_, Tuple{_, +y}}, _}, _}:
      no.zero(m, st, y, Pages(p, z, s, k, o, xs, zc, u, x))

# LEMMA. The real lane asks for pages (e), x is the answer of the host
def pages(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +x: Maybe<&2, Nat>, +fi: X.Fixed.fine(z), +gv: Gc.Alt({Dp.Free(z) == False{} : Bool}, Yes(Maybe.is_some(&2, Nat, x))), +e: S.Control.is(u, 0, 4), +nr: So.Near(keep, St.Two(z), v, u), g: Lk.Go(p, z, s, 1n+k, False{}, keep, o, xs, zc, u)) -> Pages(p, z, s, k, o, xs, zc, u, x):
  (+as, (+last, (+m, ((+c, +n), (_, (_, (_, (_, (_, (_, ((_, +op), _))))))))))) = g
  pages.at(keep, last, p, z, s, k, o, xs, zc, v, u, x, as, m, fi, gv, Go.way.zero(z, keep, last, as, m, u, 4, e, n), op, nr, c, n)
