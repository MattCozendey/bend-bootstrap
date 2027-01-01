# The walk of the state, and the answer that waits at its end
# ==========================================================
#
# LEMMA of.since: as of.since of ./lanes_hosted.bend, with Flag of ./lanes_next_turn.bend: whether an answer of the host waits where the walk ends.
import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/u32.bend as Ue
import ../../../shared/proofs/word.bend as Wo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_follow.bend as Fo
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_next_turn.bend as Nx

def Vs() -> Data:
  List<&2, U32>

def In(+as: Tr.Acts(), +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Gc.And(Tr.In(as, g, d, v, d2, w, hs), Gc.And(Sy.Hosted(as, a, l, N.Prog.two(g), d, v), Nx.Flag(as, a, la, N.Prog.two(g), d, v)))

def On(+as: Tr.Acts(), +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Gc.And(Tr.On(as, g, d, v, d2, w, hs), Gc.And(Sy.Hosted(as, a, l, N.Prog.two(g), d, v), Nx.Flag(as, a, la, N.Prog.two(g), d, v)))

def waits(a: Tr.Act, +wt: Bool, +b: Bool, +l: Nat, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, n: Ho.Next(a, wt, b, l, two, d, v, d1, u)) -> Sy.Waits(a, wt, v, u, b):
  match a n:
    case Tr.Act.turn{} Tuple{e, _}:
      e
    case Tr.Act.bulk{_, _} Tuple{e, _}:
      e
    case Tr.Act.host{_} Tuple{_, Tuple{k, _}}:
      k

def in.con(+la: Bool, +a: Tr.Act, +wt: Bool, +b: Bool, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +ks: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +s: Tr.Step(a, N.Prog.two(g), d, v, d1, u, gs), o: Tr.Out(a, g, d1, u), e: {hs == Tr.Cat(gs, ks) : N.Halfs()}, +n: Ho.Next(a, wt, b, l, N.Prog.two(g), d, v, d1, u),
  r: Hp.Ex(Tr.Acts(), as => In(as, b, la, l, g, d1, u, d2, w, ks))) -> Hp.Ex(Tr.Acts(), as => In(as, wt, la, l, g, d, v, d2, w, hs)):
  match r:
    case Tuple{+as, Tuple{h, Tuple{k, f}}}:
      (Con{a, as}, ((d1, (u, (gs, (ks, ((s, o), (e, h)))))), (Ho.con(a, as, wt, b, l, N.Prog.two(g), d, v, d1, u, n, k), (d1, (u, (gs, (b, (s, (waits(a, wt, b, l, N.Prog.two(g), d, v, d1, u, n), f)))))))))

def on.con(+la: Bool, +a: Tr.Act, +wt: Bool, +b: Bool, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +s: Tr.Step(a, N.Prog.two(g), d, v, d1, u, Nil{}), k: Tr.Calm(a, g, d, v, d1, u), +n: Ho.Next(a, wt, b, l, N.Prog.two(g), d, v, d1, u),
  r: Hp.Ex(Tr.Acts(), as => On(as, b, la, l, g, d1, u, d2, w, hs))) -> Hp.Ex(Tr.Acts(), as => On(as, wt, la, l, g, d, v, d2, w, hs)):
  match r:
    case Tuple{+as, Tuple{h, Tuple{q, f}}}:
      (Con{a, as}, (Inr{(d1, (u, ((s, k), h)))}, (Ho.con(a, as, wt, b, l, N.Prog.two(g), d, v, d1, u, n, q), (d1, (u, (Nil{}, (b, (s, (waits(a, wt, b, l, N.Prog.two(g), d, v, d1, u, n), f)))))))))

def on.of.in(+wt: Bool, +la: Bool, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), r: Hp.Ex(Tr.Acts(), as => In(as, wt, la, l, g, d, v, d2, w, hs))) -> Hp.Ex(Tr.Acts(), as => On(as, wt, la, l, g, d, v, d2, w, hs)):
  match r:
    case Tuple{+as, Tuple{h, k}}:
      (as, (Tr.in.on(as, g, d, v, d2, w, hs, h), k))

def within(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: Vs(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: Tr.From(N.Prog.two(g), vs, d), h: N.Within.go(j, a, la, l, g, vs, v, d2, w, hs)) -> Hp.Ex(Tr.Acts(), as => In(as, a, la, l, g, d, v, d2, w, hs)):
  match j h:
    case 0n Tuple{e, Tuple{e2, Tuple{c, k}}}:
      (Nil{}, (Tr.zero(g, vs, d, v, d2, w, hs, Tr.from.cpu(N.Prog.two(g), vs, d, f), e, e2, c), (Unit{}, k)))
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{Tuple{+y, +r}, Tuple{po, Tuple{+d1, Tuple{+c, o}}}}, Tuple{+e, rest}}}}}}:
      in.con(la, Tr.Act.turn{}, a, False{}, l, g, d, v, d1, u, N.Turn.half(ws, u), gs, d2, w, hs, (vs, (ws, (f, ((y, r), (c, {==}))))), o, e, ({==}, (N.Turn.half(ws, u), ((vs, (ws, (f, ((y, r), (c, {==}))))), Tr.poor.of(l, N.Prog.two(g), vs, v, ws, u, d, f, (y, r), po)))), within(k, False{}, la, l, g, ws, d1, u, d2, w, gs, Tr.from.turn(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, r), rest))
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, +sy}, rest}}}}}:
      Tr.there(Hp.Ex(Tr.Acts(), as => In(as, a, la, l, g, d, v, d2, w, hs)), ws, u, Tr.bulk.full(N.Prog.two(g), vs, v, ws, u, d, f, b), +d1 => +c =>
        in.con(la, Tr.Act.bulk{d1, u}, a, False{}, l, g, d, v, d1, u, Nil{}, hs, d2, w, hs, (({==}, ({==}, {==})), (vs, (ws, (f, (b, c))))), Unit{}, {==}, ({==}, (({==}, {==}), Ho.stays(vs, v, ws, d, d1, Tr.from.cpu(N.Prog.two(g), vs, d, f), c, sy))), within(k, False{}, la, l, g, ws, d1, u, d2, w, hs, Tr.from.bulk(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, b), rest)))
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{Tuple{b, n}, rest}}}}}:
      in.con(la, Tr.Act.host{u}, a, a2, l, g, d, v, d, u, Nil{}, hs, d2, w, hs, (({==}, ({==}, {==})), b), Unit{}, {==}, (({==}, {==}), n), within(k, a2, la, l, g, vs, d, u, d2, w, hs, f, rest))

def since.go(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: Vs(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: Tr.From(N.Prog.two(g), vs, d), h: N.Since.go(j, a, la, l, g, vs, v, d2, w, hs)) -> Hp.Ex(Tr.Acts(), as => On(as, a, la, l, g, d, v, d2, w, hs)):
  match j h:
    case 0n h:
      on.of.in(a, la, l, g, d, v, d2, w, hs, within(0n, a, la, l, g, vs, d, v, d2, w, hs, f, h))
    case 1n+(+k) Inl{h}:
      on.of.in(a, la, l, g, d, v, d2, w, hs, within(1n+k, a, la, l, g, vs, d, v, d2, w, hs, f, h))
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{Tuple{+y, +r}, Tuple{+e, +q}}, rest}}}}}:
      Tr.there(Hp.Ex(Tr.Acts(), as => On(as, a, la, l, g, d, v, d2, w, hs)), ws, u, Tr.turn.full(N.Prog.two(g), vs, v, ws, u, d, f, r), +d1 => +c =>
        on.con(la, Tr.Act.turn{}, a, False{}, l, g, d, v, d1, u, d2, w, hs, (vs, (ws, (f, ((y, r), (c, Equal.sym(N.Halfs(), N.Turn.half(ws, u), Nil{}, e)))))), Tr.calm.of(l, g, vs, v, ws, u, d, d1, c, f, (y, r), q), ({==}, (N.Turn.half(ws, u), ((vs, (ws, (f, ((y, r), (c, {==}))))), Tr.poor.of(l, N.Prog.two(g), vs, v, ws, u, d, f, (y, r), Tr.poor.free(l, g, ws, u, q))))), since.go(k, False{}, la, l, g, ws, d1, u, d2, w, hs, Tr.from.turn(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, r), rest)))
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, +sy}, rest}}}}}}:
      Tr.there(Hp.Ex(Tr.Acts(), as => On(as, a, la, l, g, d, v, d2, w, hs)), ws, u, Tr.bulk.full(N.Prog.two(g), vs, v, ws, u, d, f, b), +d1 => +c =>
        on.con(la, Tr.Act.bulk{d1, u}, a, False{}, l, g, d, v, d1, u, d2, w, hs, (({==}, ({==}, {==})), (vs, (ws, (f, (b, c))))), Unit{}, ({==}, (({==}, {==}), Ho.stays(vs, v, ws, d, d1, Tr.from.cpu(N.Prog.two(g), vs, d, f), c, sy))), since.go(k, False{}, la, l, g, ws, d1, u, d2, w, hs, Tr.from.bulk(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, b), rest)))
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{Tuple{b, n}, rest}}}}}}:
      on.con(la, Tr.Act.host{u}, a, a2, l, g, d, v, d, u, d2, w, hs, (({==}, ({==}, {==})), b), Unit{}, (({==}, {==}), n), since.go(k, a2, la, l, g, vs, d, u, d2, w, hs, f, rest))

# LEMMA
def of.since(+j: Nat, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +la: Bool, +hs: N.Halfs(), h: N.Since(j, l, g, d, v, d2, w, la, hs)) -> Hp.Ex(Tr.Acts(), as => On(as, False{}, la, l, g, d, v, d2, w, hs)):
  since.go(j, False{}, la, l, g, S.Cpu.vars(d, Gr.U(N.Prog.two(g))), d, v, d2, w, hs, Tr.from.start(N.Prog.two(g), d), h)
