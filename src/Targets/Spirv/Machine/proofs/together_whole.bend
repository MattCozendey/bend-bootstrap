import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/shader.bend as S
import ../../Shader/proofs/whole.bend as W
import ./together.bend as T
import ./together_order.bend as Or
import ./together_exp.bend as Xt
import ./together_shader.bend as Ss

# A lane of a shader, from its first step to its end
# ==================================================

def plain.after(s: Maybe<&2, Ln.Stepped>, -f: Ln.Lane -> Mm.Buffers -> Data, -g: Ln.Lane -> Mm.Buffers -> Data, -t: Mm.Buffers, h: L.After(s, f, t),
  k: @+l: Ln.Lane -> @+bs: Mm.Buffers -> @x: f(l)(bs) -> g(l)(bs)) -> L.After(s, g, t):
  match s:
    case None{}:
      h
    case Some{Ln.Stepped{None{}, _}}:
      h
    case Some{Ln.Stepped{Some{+l}, +ds}}:
      k(l)(ds)(h)

# a lane whose steps touch no more than ts ends
def plain(k: Nat, +c: Ln.Code, +me: Mm.Self, +ts: T.Touches(), +t: Mm.Buffers, +l: Ln.Lane, +bs: Mm.Buffers, h: Or.Goes(k, c, me, ts, t, l, bs)) -> L.Goes(k, c, t, l, bs):
  match k h:
    case 0n z:
      z
    case 1n++p Tuple{_, a}:
      plain.after(Ln.Lane.step(l, c, bs), m => ds => Or.Goes(p, c, me, ts, t, m, ds), m => ds => L.Goes(p, c, t, m, ds), t, a, m => ds => x => plain(p, c, me, ts, t, m, ds, x))

# LAW: as whole of ../../Shader/proofs/whole.bend, and no step touches a word that is not in ts
def whole(+ts: T.Touches(), +vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +n: Nat, +f: F.Fix, +l: U32, +id: U32, +zero: U32, +nx: U32, +vt: F.Vals(), +k: Nat, +m: Mm.Buffers, +s: Me.St, +left: Nat,
  +bs: Mm.Buffers, +ok: W.Yes(S.Shader.ok(a, t, b, c, f, l)), +placed: C.Placed(S.Shader.rest(a, t, b, c, F.Fix.ids(f), l), f),
  +ss: {S.Made.ss(n, nx) == F.Fix.ss(f) : List<&2, U32>}, +next: {S.Made.nx(n, nx) == F.Fix.nx(f) : U32},
  +globals: F.Globals(f, W.Vals(n, id, nx)), +seen: X.Seen(f, S.Zeros(U32.to_nat(vars)), W.Clear(n, nx, vt)),
  +ready: S.Ready(S.Made.ss(n, nx), id, f, W.Vals(n, id, nx), S.Made.vt(n, nx, vt)), +z: F.Has(f, W.Vals(n, id, nx), zero, Sp.Lit(0)),
  h: {S.Shader.run(Sh.Shader{vars, a, t, b, c}, k, F.Fix.lane(f), m) == Some{s} : Maybe<&2, Me.St>}, +e: {C.St.bs(s) == F.Fix.t(f) : Mm.Buffers}, +mem: E.Mem(F.Fix.a(f), bs, m),
  +le: L.Le(S.Shader.cost(a, t, b, c, k), left),
  +tc: Xt.Subs(Ss.Touched(a, t, b, c, k, F.Fix.lane(f), S.Zeros(U32.to_nat(vars)), m), ts)) ->
  Or.Goes(Nat.add(n, Nat.add(n, S.Shader.cost(a, t, b, c, k))), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), W.Start(f, n, S.Shader.first(a, F.Fix.ids(f), l), l, id, zero, nx, vt, Nat.add(n, Nat.add(n, left))), bs):
  +first = S.Shader.first(a, F.Fix.ids(f), l)
  +code = Tt.Tail.code(first)
  +end = Tt.Tail.end(first)
  +vals = W.Vals(n, id, nx)
  +vt1 = S.Made.vt(n, nx, vt)
  +r = S.Shader.cost(a, t, b, c, k)
  Ss.make(ts, n, F.Fix.me(f), F.Fix.c(f), F.Fix.t(f), id, nx, Tr.Tree.none{}, vt, l, Tt.Vars.clear(n, id, zero, code), end, Nat.add(n, r), Nat.add(n, left), bs,
    (%Equal.sym(U32, S.Made.nx(n, nx), F.Fix.nx(f), next) :
      Or.Goes(Nat.add(n, r), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), Ln.Lane{F.Fix.me(f), vals, Ln.Vars{vt1, _}, Nil{}, l, Tt.Vars.clear(n, id, zero, code), end, None{}, Nat.add(n, left)}, bs);
      (%W.count(n, nx) :
        Or.Goes(Nat.add(_, r), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, vals, vt1, l, Tt.Vars.clear(_, id, zero, code), end, Nat.add(_, left)), bs);
        Ss.clear(ts, S.Made.ss(n, nx), f, id, zero, vals, vt1, l, code, end, r, left, bs, z, ready,
          Ss.body(ts, f, a, t, b, c, l, k, S.Zeros(U32.to_nat(vars)), m, s, ok, placed, h, e, tc)(W.Clear(n, nx, vt))(l)(vals)(bs)(left)(((((globals, Unit{}), seen), mem)))(le)))))
