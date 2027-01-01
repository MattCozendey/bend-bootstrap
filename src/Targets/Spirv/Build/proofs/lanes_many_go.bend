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
import ../../Machine/proofs/may_first.bend as Fi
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

# The way goes on
# ===============
#
# For Done.law. The way says what comes next, and the real lane is beside it at the start of a dispatch. LEMMA turn: a turn of the real lane is the turn of the way, and it stands again. LEMMA pages: so it is with an answer of the host

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The steps that are left
# -----------------------

def pend.one(keep: Bool, last: Bool, +k: Nat) -> Gc.Le(Nat.add(St.Pend(keep, last), k), 1n+k):
  match keep last:
    case True{} False{}:
      K.le.refl(1n+k)
    case True{} True{}:
      K.le.succ(k, k, K.le.refl(k))
    case False{} True{}:
      K.le.succ(k, k, K.le.refl(k))
    case False{} False{}:
      K.le.succ(k, k, K.le.refl(k))

def two.up(a: Nat, +r: Nat, +c: Nat, +k: Nat, h: Gc.Le(Nat.add(a, Nat.add(Nat.double(1n+r), c)), 1n+k)) -> Gc.Le(1n+Nat.add(Nat.double(r), c), k):
  match a:
    case 0n:
      h
    case 1n++b:
      two.up(b, r, c, k, K.le.trans(Nat.add(b, Nat.add(Nat.double(1n+r), c)), Nat.add(1n+b, Nat.add(Nat.double(1n+r), c)), 1n+k, K.le.succ(Nat.add(b, Nat.add(Nat.double(1n+r), c)), Nat.add(b, Nat.add(Nat.double(1n+r), c)), K.le.refl(Nat.add(b, Nat.add(Nat.double(1n+r), c)))), h))

def lt.self(t: Nat) -> {Nat.is_lt(t, t) == False{} : Bool}:
  match t:
    case 0n:
      {==}
    case 1n+a:
      lt.self(a)

def left.of(+t: Nat, r: Nat, +m: Nat, +e: {Nat.add(t, r) == m : Nat}, h: Gc.Le(1n+t, m)) -> Hp.Ex(Nat, s => {r == 1n+s : Nat}):
  match r:
    case 0n:
      K.ft(Hp.Ex(Nat, s => {0n == 1n+s : Nat}), Equal.trans(Bool, True{}, Nat.is_lt(t, t), False{}, Equal.sym(Bool, Nat.is_lt(t, t), True{}, K.le.lt(t, t, (%Equal.trans(Nat, m, Nat.add(t, 0n), t, Equal.sym(Nat, Nat.add(t, 0n), m, e), K.add.zero(t)) : Gc.Le(1n+t, _); h))), lt.self(t)))
    case 1n++s:
      (s, {==})

def few.turn.at(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +keep: Bool, +last: Bool, +k2: Bool, +t: Nat, +k: Nat, +s: Nat, +e: {Nat.add(t, 1n+s) == St.Most(p, X.Fixed.x(z)) : Nat}, +f: Gc.Le(Nat.add(St.Pend(keep, last), Nat.add(Nat.double(1n+s), St.Rest(p, X.Fixed.x(z), xs))), 1n+k)) -> St.Few(p, z, xs, k2, False{}, 1n+t, k):
  +c = St.Rest(p, X.Fixed.x(z), xs)
  (s, (Equal.trans(Nat, Nat.add(1n+t, s), Nat.add(t, 1n+s), St.Most(p, X.Fixed.x(z)), Equal.sym(Nat, Nat.add(t, 1n+s), Nat.add(1n+t, s), K.add.succ(t, s)), e),
    K.le.trans(Nat.add(St.Pend(k2, False{}), Nat.add(Nat.double(s), c)), 1n+Nat.add(Nat.double(s), c), k, pend.one(k2, False{}, Nat.add(Nat.double(s), c)), two.up(St.Pend(keep, last), s, c, k, f))))

def few.turn.of(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +keep: Bool, +last: Bool, +k2: Bool, +t: Nat, +k: Nat, +r: Nat, s: Hp.Ex(Nat, s => {r == 1n+s : Nat}), +e: {Nat.add(t, r) == St.Most(p, X.Fixed.x(z)) : Nat}, +f: Gc.Le(Nat.add(St.Pend(keep, last), Nat.add(Nat.double(r), St.Rest(p, X.Fixed.x(z), xs))), 1n+k)) -> St.Few(p, z, xs, k2, False{}, 1n+t, k):
  (+s0, +q) = s
  few.turn.at(p, z, xs, keep, last, k2, t, k, s0, (%q : {Nat.add(t, _) == St.Most(p, X.Fixed.x(z)) : Nat}; e), (%q : Gc.Le(Nat.add(St.Pend(keep, last), Nat.add(Nat.double(_), St.Rest(p, X.Fixed.x(z), xs))), 1n+k); f))

# a turn costs one step, and keeps one for an answer
def few.turn(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +keep: Bool, +last: Bool, +k2: Bool, +t: Nat, +k: Nat, +le: Gc.Le(1n+t, St.Most(p, X.Fixed.x(z))), h: St.Few(p, z, xs, keep, last, t, 1n+k)) -> St.Few(p, z, xs, k2, False{}, 1n+t, k):
  (+r, (+e, +f)) = h
  few.turn.of(p, z, xs, keep, last, k2, t, k, r, left.of(t, r, St.Most(p, X.Fixed.x(z)), e, le), e, f)

# and the answer costs that one
def few.host(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +t: Nat, +k: Nat, h: St.Few(p, z, xs, True{}, False{}, t, 1n+k)) -> St.Few(p, z, xs, True{}, True{}, t, k):
  h

# A turn of the real lane
# -----------------------

def NZ(+q: U32) -> Bool:
  Bool.not(U32.is_eq(q, 0))

def one.eq(+u: Mm.Buffers, +i: U32, +a: U32, +b: U32, x: S.Control.is(u, i, a), y: S.Control.is(u, i, b)) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Mu(), Some{a}, Me.Read(u, 0, i), Some{b}, Equal.sym(Mu(), Me.Read(u, 0, i), Some{a}, x), y))

# what the real lane did with the variables vs, and where it stands then
def Turn(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +u: Mm.Buffers, +i: U32, +vs: B.Vars()) -> Data:
  Hp.Ex(B.Vars(), ws => Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w => Hp.Ex(U32, q =>
    Gc.And(Gc.And(Td.Runs(vs, u, ws, w), Yes(Fi.Touches.may(Gr.U(St.Two(z)), Td.T0(vs, u)))), Gc.And(Gc.And(B.Ran(ws, St.Two(z), y, i, q), S.Placed(y)), Gc.And(Gc.And(So.Five(u, w), S.Control.is(w, 0, q)), Gc.And(B.Count.zero(w), St.Stand(p, z, s, k, NZ(q), o, xs, y, w)))))))))

# as the way stands behind a turn with the status q. a: q is 0
def Stood(+z: X.Fixed, +a: Bool, +as: Tr.Acts(), +m: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt(St.Live(z, Bool.not(a), False{}, as, m, w), St.Dead(Bool.not(a), False{}, m, w))

# what ./lanes_done_state.bend gives. b: q is 6
def Back(+z: X.Fixed, +a: Bool, +b: Bool, +q: U32, +as: Tr.Acts(), +m: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ds.Ground(m), Gc.And(Dp.Both(m), Ds.Grows(q, m))), Gc.And(Gc.And(S.Control.is(m, 0, q), S.Control.is(w, 0, q)), Gc.And(Ne.Bond(St.Two(z), Ds.Base(), Bool.not(a) && Bool.not(b), False{}, m, w), {Wa.Hosts.last(as, False{}) == False{} : Bool})))

def stood(a: Bool, b: Bool, +z: X.Fixed, +q: U32, +as: Tr.Acts(), +m: Mm.Buffers, +w: Mm.Buffers, +ea: {U32.is_eq(q, 0) == a : Bool}, +eb: {U32.is_eq(q, 6) == b : Bool}, h: Back(z, a, b, q, as, m, w)) -> Stood(z, a, as, m, w):
  match a b ea eb h:
    case True{} _ +ea0 _ Tuple{Tuple{+g, Tuple{+bo, _}}, Tuple{Tuple{+s, _}, Tuple{+bd, +l}}}:
      Inl{(((g, (bo, (%Q.eq.of(q, 0, ea0) : S.Control.is(m, 0, _); s))), bd), Inr{l})}
    case False{} True{} _ +eb0 Tuple{_, Tuple{Tuple{+s, +t}, _}}:
      Inr{(({==}, {==}), ((%Q.eq.of(q, 6, eb0) : S.Control.is(m, 0, _); s), (%Q.eq.of(q, 6, eb0) : S.Control.is(w, 0, _); t)))}
    case False{} False{} _ _ Tuple{Tuple{+g, Tuple{+bo, +gr}}, Tuple{Tuple{+s, _}, Tuple{+bd, +l}}}:
      Inl{(((g, (bo, (q, (s, gr)))), bd), Inr{l})}

# the acts of the way with one turn more
def As(+as: Tr.Acts()) -> Tr.Acts():
  Tr.Join(as, [Tr.Act.turn{}])

def turn.came(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +as: Tr.Acts(), +last: Bool, +zc: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +gs: N.Halfs(), +st: Tr.Step(Tr.Act.turn{}, St.Two(z), zc, m, d1, m2, gs), +op: Wa.Opens(St.Part(p, z), zc, m), +pl: S.Placed(d1), +wh: Wh.Whole(m2, St.Two(z)), c: St.Came(p, z, s, o, xs, as, last, zc, m)) -> St.Came(p, z, s, o, xs, As(as), False{}, d1, m2):
  ((+d, (+v, (+sa, +ma))), (+sg, _)) = c
  ((d, (v, (sa, Wa.snoc(as, Tr.Act.turn{}, St.Part(p, z), St.Waits(p), last, False{}, d, v, zc, m, d1, m2, ((gs, st), ({==}, Unit{})), op, ma)))), (Wa.single(as, Tr.Act.turn{}, Inl{{==}}, sg), (pl, wh)))

def turn.few(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +keep: Bool, +last: Bool, +k2: Bool, +as: Tr.Acts(), +k: Nat, +le: Gc.Le(Wy.Turns(As(as)), St.Most(p, X.Fixed.x(z))), h: St.Few(p, z, xs, keep, last, Wy.Turns(as), 1n+k)) -> St.Few(p, z, xs, k2, False{}, Wy.Turns(As(as)), k):
  +e = {Wa.turns.snoc(as, Tr.Act.turn{}) : {Wy.Turns(As(as)) == 1n+Wy.Turns(as) : Nat}}
  %Equal.sym(Nat, Wy.Turns(As(as)), 1n+Wy.Turns(as), e) : St.Few(p, z, xs, k2, False{}, _, k)
  few.turn(p, z, xs, keep, last, k2, Wy.Turns(as), k, (%e : Gc.Le(_, St.Most(p, X.Fixed.x(z))); le), h)

def turn.of(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +last: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), +as: Tr.Acts(), +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +gs: N.Halfs(), +st: Tr.Step(Tr.Act.turn{}, St.Two(z), zc, m, d1, m2, gs), +op: Wa.Opens(St.Part(p, z), zc, m), +le: Gc.Le(Wy.Turns(As(as)), St.Most(p, X.Fixed.x(z))), +wh: Wh.Whole(m2, St.Two(z)),
  +c: St.Came(p, z, s, o, xs, as, last, zc, m), +fe: St.Few(p, z, xs, keep, last, Wy.Turns(as), 1n+k), h: Hp.Ex(U32, q => Ds.Turned(St.Two(z), i, q, vs, d1, u, m2))) -> Turn(p, z, s, k, o, xs, u, i, vs):
  (+q, (+ws, (+w, ((+ra, +ma), ((+rn, +pl), ((+g, ((+bo, +gr), +sq)), ((+fv, +sw), (+cz, +bd)))))))) = h
  +l = {Wa.last.snoc(as, Tr.Act.turn{}, False{}) : {Wa.Hosts.last(As(as), False{}) == False{} : Bool}}
  +as2 = {As(as) : Tr.Acts()}
  +t = {stood(U32.is_eq(q, 0), U32.is_eq(q, 6), z, q, as2, m2, w, {==}, {==}, ((g, (bo, gr)), ((sq, sw), (bd, l)))) : Stood(z, U32.is_eq(q, 0), as2, m2, w)}
  +ca = {turn.came(p, z, s, o, xs, as, last, zc, m, d1, m2, gs, st, op, pl, wh, c) : St.Came(p, z, s, o, xs, as2, False{}, d1, m2)}
  (ws, (d1, (w, (q, ((ra, ma), ((rn, pl), ((fv, sw), (cz, (as2, (False{}, (m2, ((ca, turn.few(p, z, xs, keep, last, NZ(q), as, k, le, fe)), t))))))))))))

def both.of(b: Bool, +m: Mm.Buffers, e: {b == False{} : Bool}, h: Wa.If(Bool.not(b), Dp.Both(m))) -> Dp.Both(m):
  match b e h:
    case True{} e0 _:
      K.ft(Dp.Both(m), e0)
    case False{} _ h0:
      h0

# the host does not answer a lane that runs
def no.host(+m: Mm.Buffers, +e: S.Control.is(m, 0, 0), h: Sy.Asks(m)) -> Empty:
  (+x, (+a, +b)) = h
  K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(x, 0), False{}, (%one.eq(m, 0, 0, x, e, a) : {True{} == U32.is_eq(_, 0) : Bool}; {==}), b))

# the status of the way is that of the real lane
def way.zero(+z: X.Fixed, +keep: Bool, +last: Bool, +as: Tr.Acts(), +m: Mm.Buffers, +u: Mm.Buffers, +q: U32, +e: S.Control.is(u, 0, q), h: St.Near(z, keep, last, as, m, u)) -> S.Control.is(m, 0, q):
  ((_, +bd), _) = h
  Equal.trans(Mu(), Me.Read(m, 0, 0), Me.Read(u, 0, 0), Some{q}, Ds.zero.same(St.Two(z), keep, last, Ds.Base(), m, u, bd), e)

# the layout of the program is that of the tuning
def laid(+z: X.Fixed, h: X.Fixed.fine(z)) -> {N.Prog.layout(X.Fixed.g(z)) == Tun.layout() : Rt.Layout}:
  ((_, (_, (_, (_, (_, (_, (ly, _))))))), _) = h
  ly

def came.placed(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +as: Tr.Acts(), +last: Bool, +zc: S.Cpu, +m: Mm.Buffers, c: St.Came(p, z, s, o, xs, as, last, zc, m)) -> S.Placed(zc):
  (_, (_, (pl, _))) = c
  pl

def came.whole(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +o: B.Says, +xs: X.Bs(), +as: Tr.Acts(), +last: Bool, +zc: S.Cpu, +m: Mm.Buffers, c: St.Came(p, z, s, o, xs, as, last, zc, m)) -> Wh.Whole(m, St.Two(z)):
  (_, (_, (_, wh))) = c
  wh

def near.inv(+z: X.Fixed, +keep: Bool, +last: Bool, +as: Tr.Acts(), +m: Mm.Buffers, +u: Mm.Buffers, n: St.Near(z, keep, last, as, m, u)) -> Ds.Inv(St.Two(z), Ds.Base(), keep, last, m, u):
  (iv, _) = n
  iv

# the next step of the way is a, to d1 and m2
def At(a: Tr.Act, +p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +last: Bool, +m: Mm.Buffers, +more: Bool, +q: Ck.Rule, +b: Bool, +d1: S.Cpu, +m2: Mm.Buffers) -> Data:
  Gc.And(St.Here(p, z, s, n, keep, last, o, xs, as, zc, m, u), Gc.And(Gc.And(Wa.Said(a, False{}, more, St.Part(p, z), q, Lk.Places(z), last, b, zc, m, d1, m2), Wa.Opens(St.Part(p, z), zc, m)), Gc.And(Wy.Cells.at(a, True{}, St.Two(z), zc, m), Gc.Le(Wy.Turns(Tr.Join(as, [a])), St.Most(p, X.Fixed.x(z))))))

# THE NEXT STEP IS A TURN, and no turn in bulk
def Turns(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), as => Hp.Ex(Bool, last => Hp.Ex(Mm.Buffers, m => Hp.Ex(Bool, more => Hp.Ex(Ck.Rule, q => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, m2 => At(Tr.Act.turn{}, p, z, s, n, keep, o, xs, zc, u, as, last, m, more, q, b, d1, m2)))))))))

# THE NEXT STEP IS A TURN IN BULK, to d3 and y
def Bulks(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, d3 => Hp.Ex(Mm.Buffers, y => Hp.Ex(Tr.Acts(), as => Hp.Ex(Bool, last => Hp.Ex(Mm.Buffers, m => Hp.Ex(Bool, more => Hp.Ex(Ck.Rule, q => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, m2 =>
    At(Tr.Act.bulk{d3, y}, p, z, s, n, keep, o, xs, zc, u, as, last, m, more, q, b, d1, m2)))))))))))

def split.at(a: Tr.Act, +p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +last: Bool, +m: Mm.Buffers, +more: Bool, +q: Ck.Rule, +b: Bool, +d1: S.Cpu, +m2: Mm.Buffers, +mz: S.Control.is(m, 0, 0), h: At(a, p, z, s, n, keep, o, xs, zc, u, as, last, m, more, q, b, d1, m2)) ->
  Gc.Alt(Turns(p, z, s, n, keep, o, xs, zc, u), Bulks(p, z, s, n, keep, o, xs, zc, u)):
  match a h:
    case Tr.Act.turn{} h0:
      Inl{(as, (last, (m, (more, (q, (b, (d1, (m2, h0))))))))}
    case Tr.Act.bulk{+d3, +y} h0:
      Inr{(d3, (y, (as, (last, (m, (more, (q, (b, (d1, (m2, h0))))))))))}
    case Tr.Act.host{_} Tuple{_, Tuple{Tuple{Tuple{_, Tuple{Tuple{+says, _}, _}}, _}, _}}:
      Empty.absurd(Gc.Alt(Turns(p, z, s, n, keep, o, xs, zc, u), Bulks(p, z, s, n, keep, o, xs, zc, u)), no.host(m, mz, says))

# LEMMA. The real lane runs (e): the way has a turn next, or a turn in bulk
def split(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +e: S.Control.is(u, 0, 0), g: Lk.Go(p, z, s, n, True{}, keep, o, xs, zc, u)) -> Gc.Alt(Turns(p, z, s, n, keep, o, xs, zc, u), Bulks(p, z, s, n, keep, o, xs, zc, u)):
  (+as, (+last, (+m, ((+c, +n0), (+a, (+more, (+q, (+b, (+d1, (+m2, +r)))))))))) = g
  split.at(a, p, z, s, n, keep, o, xs, zc, u, as, last, m, more, q, b, d1, m2, way.zero(z, keep, last, as, m, u, 0, e, n0), ((c, n0), r))

def turn.at(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), +as: Tr.Acts(), +last: Bool, +m: Mm.Buffers, +more: Bool, +q: Ck.Rule, +b: Bool, +d1: S.Cpu, +m2: Mm.Buffers, +fi: X.Fixed.fine(z), +rn: B.Runs(vs, St.Two(z), zc, i), +c: St.Came(p, z, s, o, xs, as, last, zc, m), +fe: St.Few(p, z, xs, keep, last, Wy.Turns(as), 1n+k), +n0: St.Near(z, keep, last, as, m, u),
  +op: Wa.Opens(St.Part(p, z), zc, m), +le: Gc.Le(Wy.Turns(Tr.Join(as, [Tr.Act.turn{}])), St.Most(p, X.Fixed.x(z))), h: Wa.Said(Tr.Act.turn{}, False{}, more, St.Part(p, z), q, Lk.Places(z), last, b, zc, m, d1, m2)) -> Turn(p, z, s, k, o, xs, u, i, vs):
  ((+gs, +st), ((+says, +pt), (+wa, ((+lk, _), +cn)))) = h
  +pl = {came.placed(p, z, s, o, xs, as, last, zc, m, c) : S.Placed(zc)}
  turn.of(p, z, s, k, keep, last, o, xs, zc, u, i, vs, as, m, d1, m2, gs, st, op, le, Unit{}, c, fe,
    Ds.turned(St.Two(z), keep, last, more, q, i, vs, zc, m, d1, m2, gs, u, Xw.fits(z, fi), rn, pl, st, says, (%laid(z, fi) : Sy.Places.same(Dp.Two(_), m, m2); pt), lk, both.of(b, m2, wa, cn), near.inv(z, keep, last, as, m, u, n0)))

# LEMMA. The real lane runs, and the way has a turn next: then the plain turn of the real lane is that one
def turn(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), +fi: X.Fixed.fine(z), +rn: B.Runs(vs, St.Two(z), zc, i), g: Turns(p, z, s, 1n+k, keep, o, xs, zc, u)) -> Turn(p, z, s, k, o, xs, u, i, vs):
  (+as, (+last, (+m, (+more, (+q, (+b, (+d1, (+m2, (((+c, +fe), +n0), ((+h, +op), (_, +le))))))))))) = g
  turn.at(p, z, s, k, keep, o, xs, zc, u, i, vs, as, last, m, more, q, b, d1, m2, fi, rn, c, fe, n0, op, le, h)
