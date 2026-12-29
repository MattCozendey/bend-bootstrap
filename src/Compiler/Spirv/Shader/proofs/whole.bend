import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./lane.bend as L
import ./steps.bend as Sp
import ./facts.bend as F
import ./env.bend as E
import ./exp.bend as X
import ./code.bend as C
import ./shader.bend as S

# A lane runs a shader alone, from its first step to its end
# ==========================================================
#
# For any shader: so a use of it does not unfold the shader.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the first variable has the id `id` and the number nx, and vt is what is there before the first step
def Vals(n: Nat, +id: U32, +nx: U32) -> F.Vals():
  S.Made.vals(n, id, nx, Tr.Tree.none{})

def Clear(+n: Nat, +nx: U32, vt: F.Vals()) -> F.Vals():
  S.Cleared(S.Made.ss(n, nx), S.Made.vt(n, nx, vt))

# before the first step; l, the label of the first block
def Start(+f: F.Fix, +n: Nat, +first: Tt.Tail, +l: U32, +id: U32, zero: U32, nx: U32, vt: F.Vals(), turns: Nat) -> Ln.Lane:
  Ln.Lane{F.Fix.me(f), Tr.Tree.none{}, Ln.Vars{vt, nx}, Nil{}, l, Tt.Vars.make(n, id, Tt.Vars.clear(n, id, zero, Tt.Tail.code(first))), Tt.Tail.end(first), None{}, turns}

def count(n: Nat, +nx: U32) -> {S.Count(S.Made.ss(n, nx)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, S.Count(S.Made.ss(p, U32.inc(nx))), p, count(p, U32.inc(nx)))

# LAW: it ends, and leaves the buffers that the shader's meaning gives
def whole(+vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +n: Nat, +f: F.Fix, +l: U32, +id: U32, +zero: U32, +nx: U32, +vt: F.Vals(), +k: Nat, +m: Mm.Buffers, +s: Me.St, +left: Nat,
  +bs: Mm.Buffers, +ok: Yes(S.Shader.ok(a, t, b, c, f, l)), +placed: C.Placed(S.Shader.rest(a, t, b, c, F.Fix.ids(f), l), f),
  +ss: {S.Made.ss(n, nx) == F.Fix.ss(f) : List<&2, U32>}, +next: {S.Made.nx(n, nx) == F.Fix.nx(f) : U32},
  +globals: F.Globals(f, Vals(n, id, nx)), +seen: X.Seen(f, S.Zeros(U32.to_nat(vars)), Clear(n, nx, vt)),
  +ready: S.Ready(S.Made.ss(n, nx), id, f, Vals(n, id, nx), S.Made.vt(n, nx, vt)), +z: F.Has(f, Vals(n, id, nx), zero, Sp.Lit(0)),
  h: {S.Shader.run(Sh.Shader{vars, a, t, b, c}, k, F.Fix.lane(f), m) == Some{s} : Maybe<&2, Me.St>}, +e: {C.St.bs(s) == F.Fix.t(f) : Mm.Buffers}, +mem: E.Mem(F.Fix.a(f), bs, m),
  +le: L.Le(S.Shader.cost(a, t, b, c, k), left)) ->
  L.Goes(Nat.add(n, Nat.add(n, S.Shader.cost(a, t, b, c, k))), F.Fix.c(f), F.Fix.t(f), Start(f, n, S.Shader.first(a, F.Fix.ids(f), l), l, id, zero, nx, vt, Nat.add(n, Nat.add(n, left))), bs):
  +first = S.Shader.first(a, F.Fix.ids(f), l)
  +code = Tt.Tail.code(first)
  +end = Tt.Tail.end(first)
  +vals = Vals(n, id, nx)
  +vt1 = S.Made.vt(n, nx, vt)
  +r = S.Shader.cost(a, t, b, c, k)
  S.make(n, F.Fix.me(f), F.Fix.c(f), F.Fix.t(f), id, nx, Tr.Tree.none{}, vt, l, Tt.Vars.clear(n, id, zero, code), end, Nat.add(n, r), Nat.add(n, left), bs,
    (%Equal.sym(U32, S.Made.nx(n, nx), F.Fix.nx(f), next) :
      L.Goes(Nat.add(n, r), F.Fix.c(f), F.Fix.t(f), Ln.Lane{F.Fix.me(f), vals, Ln.Vars{vt1, _}, Nil{}, l, Tt.Vars.clear(n, id, zero, code), end, None{}, Nat.add(n, left)}, bs);
      (%count(n, nx) :
        L.Goes(Nat.add(_, r), F.Fix.c(f), F.Fix.t(f), F.Lane.at(f, vals, vt1, l, Tt.Vars.clear(_, id, zero, code), end, Nat.add(_, left)), bs);
        S.clear(S.Made.ss(n, nx), f, id, zero, vals, vt1, l, code, end, r, left, bs, z, ready,
          S.body(f, a, t, b, c, l, k, S.Zeros(U32.to_nat(vars)), m, s, ok, placed, h, e)(Clear(n, nx, vt))(l)(vals)(bs)(left)(((((globals, Unit{}), seen), mem)))(le)))))
