# X2: the host after a dispatch between two turns
# ===============================================
#
# LAW host: Boots.host.law of ./lanes_x2_laws.bend. That the state stays is Host.law of ./lanes_boots.bend, proven in ./lanes_boots_host.bend; what stays in the whole run is in ./lanes_boots_kept.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/proofs/up.bend as Up
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_boots_act.bend as A
import ./lanes_boots_kept.bend as Bk
import ./lanes_boots_question.bend as Bq
import ./lanes_boots_host.bend as Bh
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

# What stays
# ----------

def Code(+z: X.Fixed) -> Maybe<&2, Mm.Buffer>:
  Mm.Buffers.at(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3)

def pages.to(+b: U32, +most: U32, +u: Mm.Buffers, +n: U32, +s: {W.Size(u, b) == Some{n} : Maybe<&2, U32>}, +l: Gc.Le(U32.to_nat(U32.div(n, 16384)), U32.to_nat(most)), h: M.Whole(u, b)) -> Bk.Pages(u, b, most):
  match h:
    case Tuple{+m, Tuple{+t, +p}}:
      +e = {K.some.inj(U32, m, n, (%t : {_ == Some{n} : Maybe<&2, U32>}; s)) : {m == n : U32}}
      Tuple{n, Tuple{s, Tuple{(%e : Up.Paged(_); p), l}}}

def both.to(+most: U32, +u: Mm.Buffers, +w1: M.Whole(u, 1), +w2: M.Whole(u, 2), h: Br.Pages.most(u, most)) -> Gc.And(Bk.Pages(u, 1, most), Bk.Pages(u, 2, most)):
  match h:
    case Tuple{+n, Tuple{+m, Tuple{Tuple{+a, +b}, Tuple{+c, +d}}}}:
      Tuple{pages.to(1, most, u, n, a, c, w1), pages.to(2, most, u, m, b, d, w2)}

def most.of(+most: U32, +u: Mm.Buffers, a: Bk.Pages(u, 1, most), b: Bk.Pages(u, 2, most)) -> Br.Pages.most(u, most):
  match a b:
    case Tuple{+n, Tuple{+s, Tuple{_, +l}}} Tuple{+m, Tuple{+t, Tuple{_, +k}}}:
      Tuple{n, Tuple{m, Tuple{Tuple{s, t}, Tuple{l, k}}}}

def whole.of(+b: U32, +most: U32, +u: Mm.Buffers, h: Bk.Pages(u, b, most)) -> M.Whole(u, b):
  match h:
    case Tuple{+n, Tuple{+s, Tuple{+p, _}}}:
      Tuple{n, Tuple{s, p}}

# control is as long as it was, and that is enough for all lanes
def Long(+z: X.Fixed, +n: U32) -> Data:
  Gc.And({Nu.fits(Nm.n30(), U32.to_nat(n)) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(X.Fixed.two(z))), N.Lanes.most()), U32.to_nat(n)))

def big(+z: X.Fixed, +n: U32, h: Long(z, n)) -> Bk.Big(n):
  match h:
    case Tuple{_, +le}:
      +a = Nat.mul(N.Lanes.most(), Sl.Slice.size(X.Fixed.two(z)))
      K.le.trans(5n, N.Lanes.most(), U32.to_nat(n), {==}, K.le.trans(N.Lanes.most(), Nat.add(a, N.Lanes.most()), U32.to_nat(n), K.le.right(a, N.Lanes.most()), le))

# the program in buffer 3 is that of z, so its word 4 is
def Four(+z: X.Fixed) -> Data:
  {W.Read.at(Code(z), 4) == Some{Gr.U(X.Fixed.two(z))} : Maybe<&2, U32>}

def To(+z: X.Fixed, +u: Mm.Buffers) -> Data:
  Gc.And(Four(z), Hp.Ex(U32, n => Gc.And(Long(z, n), Bk.Kept(n, 1, Code(z), X.Fixed.most(z), u))))

def four.of(+z: X.Fixed, +u: Mm.Buffers, +c: X.Coded(z, u), h: {Me.Read(u, 3, 4) == Some{Gr.U(X.Fixed.two(z))} : Maybe<&2, U32>}) -> Four(z):
  Equal.trans(Maybe<&2, U32>, W.Read.at(Code(z), 4), W.Read.at(Mm.Buffers.at(u, 3), 4), Some{Gr.U(X.Fixed.two(z))}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Read.at(m, 4), Code(z), Mm.Buffers.at(u, 3), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 3), Code(z), c)), h)

def four.to(+z: X.Fixed, +u: Mm.Buffers, +c: X.Coded(z, u), h: Four(z)) -> {Me.Read(u, 3, 4) == Some{Gr.U(X.Fixed.two(z))} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, W.Read.at(Mm.Buffers.at(u, 3), 4), W.Read.at(Code(z), 4), Some{Gr.U(X.Fixed.two(z))}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Read.at(m, 4), Mm.Buffers.at(u, 3), Code(z), c), h)

def to(+z: X.Fixed, +u: Mm.Buffers, h: L.Kept(z, u)) -> To(z, u):
  match h:
    case Tuple{Tuple{Tuple{+n, Tuple{+s, +l}}, Tuple{+f, Tuple{Tuple{+w1, +w2}, Tuple{+p, +c}}}}, +k}:
      Tuple{four.of(z, u, c, f), Tuple{n, Tuple{l, Tuple{Tuple{s, k}, Tuple{c, both.to(X.Fixed.most(z), u, w1, w2, p)}}}}}

def of(+z: X.Fixed, +u: Mm.Buffers, +n: U32, +f: Four(z), +l: Long(z, n), h: Bk.Kept(n, 1, Code(z), X.Fixed.most(z), u)) -> L.Kept(z, u):
  match h:
    case Tuple{Tuple{+s, +k}, Tuple{+c, Tuple{+p1, +p2}}}:
      Tuple{Tuple{Tuple{n, Tuple{s, l}}, Tuple{four.to(z, u, c, f), Tuple{Tuple{whole.of(1, X.Fixed.most(z), u, p1), whole.of(2, X.Fixed.most(z), u, p2)}, Tuple{most.of(X.Fixed.most(z), u, p1, p2), c}}}}, k}

# The answer
# ----------

def both(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +n: U32, +f: Four(z), +l: Long(z, n), h: Br.Served.to, a: Br.Host.keeps(h, k, X.Fixed.driver(z), X.Turn.of(z, s, r, e, w)), b: Bk.After(h, n, 1, Code(z), X.Fixed.most(z))) -> L.Boots.keeps(h, z, X.Turn.of(z, s, r, e, w), k):
  match h a b:
    case Br.Served.on{+o, +xs, +bs} Tuple{+j, Tuple{+le, bo}} kp:
      Tuple{j, Tuple{le, Tuple{bo, of(z, Mm.Buffers.settle(bs), n, f, l, kp)}}}
    case Br.Served.end{} _ _:
      Unit{}
    case Br.Served.bad{} a _:
      a

def boots(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, h: Br.Boots(False{}, k, X.Fixed.driver(z), o, X.Turn.of(z, s, r, e, w), xs, Mm.Buffers.settle(bs))) -> Br.Boots(False{}, k, X.Fixed.driver(z), o, X.Turn.of(z, s, r, e, w), xs, bs):
  %Se.twice(bs) : Br.Root(False{}, k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, e, o, xs, _) & Gc.And(Br.Others(N.Turn{X.Fixed.g(z), X.Fixed.x(z), s, r, e, w}, X.Fixed.g(z), r, e, w, _), Gc.And(N.Firsts(_, N.Prog.two(X.Fixed.g(z)), r, e, w, 0, 0, 0, 0), N.Banks.now(_, N.Prog.two(X.Fixed.g(z)), r, w, w)))
  h

def after(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +x: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers, +hm: S.Yes(U32.is_lt(X.Fixed.most(z), 65536)), +a: Bk.Asks(Br.Status(bs), Sv.Spirv.control(Mm.Buffers.settle(bs), 3)), +kp: To(z, Mm.Buffers.settle(bs)),
  h: Br.Host.told(X.Turn.of(z, s, r, e, w), Br.Status(bs), o, X.Fixed.driver(z), Br.Host.said(bs)) & Br.Host.keeps(Br.Host.does(Br.Status(bs), bs, o, xs, x, X.Fixed.most(z), n), k, X.Fixed.driver(z), X.Turn.of(z, s, r, e, w))) -> L.Boots.host.after(Br.Status(bs), z, s, r, e, w, k, o, xs, x, n, bs):
  match kp h:
    case Tuple{+f, Tuple{+m, Tuple{+l, +b}}} Tuple{+t, hk}:
      Tuple{t, both(z, s, r, e, w, k, m, f, l, Br.Host.does(Br.Status(bs), bs, o, xs, x, X.Fixed.most(z), n), hk, Bk.host(Br.Status(bs), bs, o, xs, x, n, m, 1, Code(z), X.Fixed.most(z), hm, big(z, m, l), a, b))}

def most(+z: X.Fixed, h: X.Fixed.fine(z)) -> S.Yes(U32.is_lt(X.Fixed.most(z), 65536)):
  match h:
    case Tuple{_, Tuple{+m, _}}:
      m

def Plain(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers) -> Type:
  Br.Root(False{}, k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, e, o, xs, Mm.Buffers.settle(bs)) & A.Told(X.Turn.of(z, s, r, e, w), X.Fixed.g(z), r, e, w, Mm.Buffers.settle(bs))

def fits(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, h: A.Rest(g, r, e, w, bs)) -> A.Fits(N.Prog.two(g)):
  match h:
    case Tuple{Tuple{Tuple{+f, _}, _}, _}:
      f

# who asks, and the state stays for more use
def known.at(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +t: A.Told(X.Turn.of(z, s, r, e, w), X.Fixed.g(z), r, e, w, Mm.Buffers.settle(bs)),
  h: N.Question.words(Mm.Buffers.settle(bs), X.Fixed.two(z)) & Br.Root(False{}, k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, e, o, xs, Mm.Buffers.settle(bs))) -> Bk.Asks(Br.Status(bs), Sv.Spirv.control(Mm.Buffers.settle(bs), 3)) & Plain(z, s, r, e, w, k, o, xs, bs):
  match h:
    case Tuple{q, root}:
      (Bk.question(bs, X.Fixed.two(z), q), (root, t))

def known(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, h: Plain(z, s, r, e, w, k, o, xs, bs)) -> Bk.Asks(Br.Status(bs), Sv.Spirv.control(Mm.Buffers.settle(bs), 3)) & Plain(z, s, r, e, w, k, o, xs, bs):
  match h:
    case Tuple{root, +t}:
      known.at(z, s, r, e, w, k, o, xs, bs, t, Bq.question(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, e, o, xs, Mm.Buffers.settle(bs), fits(X.Fixed.g(z), r, e, w, Mm.Buffers.settle(bs), A.rest.of(X.Turn.of(z, s, r, e, w), X.Fixed.g(z), r, e, w, Mm.Buffers.settle(bs), t)), root))

def host.of(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +x: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers, +hm: S.Yes(U32.is_lt(X.Fixed.most(z), 65536)), +gv: Br.Driver.gives(X.Fixed.driver(z), x), +kp: To(z, Mm.Buffers.settle(bs)),
  h: Bk.Asks(Br.Status(bs), Sv.Spirv.control(Mm.Buffers.settle(bs), 3)) & Plain(z, s, r, e, w, k, o, xs, bs)) -> L.Boots.host.after(Br.Status(bs), z, s, r, e, w, k, o, xs, x, n, bs):
  match h:
    case Tuple{+a, b}:
      after(z, s, r, e, w, k, o, xs, x, n, bs, hm, a, kp, Bh.host()(X.Turn.of(z, s, r, e, w))(k)(X.Fixed.driver(z))(o)(xs)(bs)(x)(n)(hm)(gv)(b))

# LAW: Boots.host.law of ./lanes_x2_laws.bend
def host() -> L.Boots.host.law():
  +z => +s => +r => +e => +w => +k => +o => +xs => +x => +n => +bs => +fi => +gv => bo => +kp =>
    host.of(z, s, r, e, w, k, o, xs, x, n, bs, most(z, fi), gv, to(z, Mm.Buffers.settle(bs), kp), known(z, s, r, e, w, k, o, xs, bs, boots(z, s, r, e, w, k, o, xs, bs, bo)))
