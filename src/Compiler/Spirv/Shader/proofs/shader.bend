import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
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
import ./jump.bend as J
import ./code.bend as C
import ./loop.bend as Lo

# A lane that runs a shader alone does what the shader means
# ==========================================================


# What it means
# -------------

def Zeros(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{0, Zeros(p)}

# the buffers after a shader whose loop ends in k turns at most, on the lane n
def Shader.run(s: Sh.Shader, +k: Nat, +n: U32, +m: Mm.Buffers) -> Maybe<&2, Me.St>:
  match s:
    case Sh.Shader{vars, a, +t, +b, +c}:
      Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, Zeros(U32.to_nat(vars)), m), vs => bs => Lo.Loop.run(k, t, b, n, vs, bs)), vs => bs => Me.Code.run(c, n, 0, 0, vs, bs))

# The variables are made
# ----------------------

def Made.vals(n: Nat, +id: U32, +nx: U32, vals: F.Vals()) -> F.Vals():
  match n:
    case 0n:
      vals
    case 1n+p:
      Made.vals(p, U32.inc(id), U32.inc(nx), Tr.Tree.set(Sx.Val, vals, id, Sp.Var(nx, Tt.Ty.word())))

def Made.vt(n: Nat, +nx: U32, vt: F.Vals()) -> F.Vals():
  match n:
    case 0n:
      vt
    case 1n+p:
      Made.vt(p, U32.inc(nx), Tr.Tree.set(Sx.Val, vt, nx, Ln.Ty.blank(Tt.Ty.to_var())))

def Made.nx(n: Nat, nx: U32) -> U32:
  match n:
    case 0n:
      nx
    case 1n+p:
      Made.nx(p, U32.inc(nx))

# the numbers of n variables
def Made.ss(n: Nat, +nx: U32) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{nx, Made.ss(p, U32.inc(nx))}

def make(n: Nat, +me: Mm.Self, +c: Ln.Code, +t: Mm.Buffers, +id: U32, +nx: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +r: Nat, +p: Nat, +bs: Mm.Buffers,
  next: L.Goes(r, c, t, Ln.Lane{me, Made.vals(n, id, nx, vals), Ln.Vars{Made.vt(n, nx, vt), Made.nx(n, nx)}, Nil{}, b, rest, end, None{}, p}, bs)) ->
  L.Goes(Nat.add(n, r), c, t, Ln.Lane{me, vals, Ln.Vars{vt, nx}, Nil{}, b, Tt.Vars.make(n, id, rest), end, None{}, Nat.add(n, p)}, bs):
  match n:
    case 0n:
      next
    case 1n+q:
      make(q, me, c, t, U32.inc(id), U32.inc(nx), Tr.Tree.set(Sx.Val, vals, id, Sp.Var(nx, Tt.Ty.word())), Tr.Tree.set(Sx.Val, vt, nx, Ln.Ty.blank(Tt.Ty.to_var())), b, rest, end, r, p, bs, next)

# The variables are cleared
# -------------------------

# the ids from id on point to the variables ss, which are there
def Ready(ss: List<&2, U32>, +id: U32, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{+s, rest}:
      K.P2(F.Has(f, vals, id, Sp.Var(s, Tt.Ty.word())), K.P2({Tr.Tree.get(Sx.Val, vt, s) == Some{Ln.Ty.blank(Tt.Ty.to_var())} : Maybe<&2, Sx.Val>},
        Ready(rest, U32.inc(id), f, vals, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0)))))

def Cleared(ss: List<&2, U32>, vt: F.Vals()) -> F.Vals():
  match ss:
    case Nil{}:
      vt
    case Con{s, rest}:
      Cleared(rest, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0)))

def Count(ss: List<&2, U32>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Count(rest)

def clear(ss: List<&2, U32>, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +r: Nat, +p: Nat, +bs: Mm.Buffers,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: Ready(ss, id, f, vals, vt), next: L.Goes(r, F.Fix.c(f), F.Fix.t(f), F.Lane.at(f, vals, Cleared(ss, vt), b, rest, end, p), bs)) ->
  L.Goes(Nat.add(Count(ss), r), F.Fix.c(f), F.Fix.t(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(Count(ss), id, zero, rest), end, Nat.add(Count(ss), p)), bs):
  match ss h:
    case Nil{} _:
      next
    case Con{+s, +more} Tuple{+a, (+o, h2)}:
      +vt2 = Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0))
      +code = Tt.Vars.clear(Count(more), U32.inc(id), zero, rest)
      +left = Nat.add(Count(more), p)
      L.goes.step(Nat.add(Count(more), r), F.Fix.c(f), F.Fix.t(f), F.Lane.at(f, vals, vt, b, Con{Sx.Ins.store{id, zero, False{}}, code}, end, 1n+left), bs,
        F.Lane.at(f, vals, vt2, b, code, end, left), bs,
        Sp.store.var(id, zero, s, Tt.Ty.word(), Ln.Ty.blank(Tt.Ty.to_var()), Sp.Lit(0), F.Lane.at(f, vals, vt, b, code, end, left), F.Fix.c(f), bs, a, z, o),
        clear(more, f, U32.inc(id), zero, vals, vt2, b, rest, end, r, p, bs, z, h2, next))

# The whole shader
# ----------------

def Shader.cost(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat) -> Nat:
  C.Code.cost(a, 1n+Lo.Loop.cost(k, t, b, C.Code.cost(c, 1n)))

def Shader.ok(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +f: F.Fix, +l: U32) -> Bool:
  +na = U32.inc(l)
  +h = Tt.Code.next(a, na)
  +nb = U32.inc(Tt.Exp.next(t, U32.add(h, 4)))
  C.Vars.ok(f) && (C.Code.ok(a, False{}, f, na) && (Lo.Loop.ok(t, b, f, h) && C.Code.ok(c, False{}, f, Tt.Code.next(b, nb))))

# the blocks after the first one
def Shader.rest(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +l: U32) -> List<&2, Sx.Block>:
  +na = U32.inc(l)
  +h = Tt.Code.next(a, na)
  +nc = Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(h, 4))))
  Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), Lo.Loop.blocks(t, b, ids, h, Con{Tt.Tail.block(U32.add(h, 3), Tt.Code.body(c, ids, nc, Tt.Tail.leave())),
    Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})}))

def Shader.first(+a: Sh.Code, +ids: Sh.Ids, +l: U32) -> Tt.Tail:
  Tt.Code.body(a, ids, U32.inc(l), Tt.Tail.goto(Tt.Code.next(a, U32.inc(l))))

# from the first instruction of the code a on
def body(+f: F.Fix, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +l: U32, +k: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +ok: K.Yes(Shader.ok(a, t, b, c, f, l)),
  +bs: C.Placed(Shader.rest(a, t, b, c, F.Fix.ids(f), l), f),
  h: {Me.St.then(Me.St.then(Me.Code.run(a, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, F.Fix.lane(f), ws, ds)), ws => ds => Me.Code.run(c, F.Fix.lane(f), 0, 0, ws, ds))
    == Some{s} : Maybe<&2, Me.St>}, +e: {C.St.bs(s) == F.Fix.t(f) : Mm.Buffers}) -> J.Then(f, Shader.first(a, F.Fix.ids(f), l), vs, m, Shader.cost(a, t, b, c, k)):
  +ids = F.Fix.ids(f)
  -t1 = J.Then(f, Shader.first(a, ids, l), vs, m, Shader.cost(a, t, b, c, k))
  +n = F.Fix.lane(f)
  +na = U32.inc(l)
  +h0 = Tt.Code.next(a, na)
  +t3 = Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0))
  +t2 = Tt.Tail.goto(U32.add(h0, 2))
  +nb = U32.inc(Tt.Exp.next(t, U32.add(h0, 4)))
  +nc = Tt.Code.next(b, nb)
  +tc = Tt.Code.body(c, ids, nc, Tt.Tail.leave())
  +r5 = Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})
  +r4 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 3), tc), r5}
  +r3 : List<&2, Sx.Block> = Con{t3, r4}
  +tb = Tt.Code.body(b, ids, nb, t2)
  +r2 = Tt.Code.blocks(b, ids, nb, 0, 0, t2, r3)
  +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 1), tb), r2}
  +b1 = C.placed.rest(a, f, na, 0, 0, Tt.Tail.goto(h0), Lo.Loop.blocks(t, b, ids, h0, r4), bs)
  +b3 = C.placed.rest(b, f, nb, 0, 0, t2, r3,
    C.placed.next(f, Tt.Tail.block(U32.add(h0, 1), tb), r2, C.placed.next(f, Tt.Tail.block(h0, Lo.Head(t, ids, h0)), r1, b1)))
  +b4 = C.placed.next(f, t3, r4, b3)
  +c1 = C.Vars.ok(f)
  +c2 = C.Code.ok(a, False{}, f, na)
  +c3 = Lo.Loop.ok(t, b, f, h0)
  +c4 = C.Code.ok(c, False{}, f, nc)
  +vo = K.and.l(c1, c2 && (c3 && c4), ok)
  +k2 = K.and.r(c1, c2 && (c3 && c4), ok)
  +k3 = K.and.r(c2, c3 && c4, k2)
  +zc = C.Code.cost(c, 1n)
  C.ran(t1, Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, n, ws, ds)),
    ws => ds => Me.Code.run(c, n, 0, 0, ws, ds), s, h,
    ws => ds => p => q => C.ran(t1, Me.Code.run(a, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, n, ws, ds), Me.St{ws, ds}, p,
      us => cs => p2 => q2 => C.code(a, False{}, f, na, 0, 0, 0, 0, Tt.Tail.goto(h0), Lo.Loop.blocks(t, b, ids, h0, r4), vs, m, Me.St{us, cs}, 1n+Lo.Loop.cost(k, t, b, zc), vo,
        K.and.l(c2, c3 && c4, k2), p2, bs,
        J.goto(f, h0, us, cs, Lo.Loop.cost(k, t, b, zc), Lo.loop(k, f, t, b, h0, r4, us, cs, Me.St{ws, ds}, zc, vo, K.and.l(c3, c4, k3), q2, b1,
          J.jump(f, U32.add(h0, 3), tc, ws, ds, zc, C.placed.head(f, U32.add(h0, 3), tc, r5, b4),
            C.code(c, False{}, f, nc, 0, 0, 0, 0, Tt.Tail.leave(), Nil{}, ws, ds, s, 1n, vo, K.and.r(c3, c4, k3), q, C.placed.next(f, Tt.Tail.block(U32.add(h0, 3), tc), r5, b4),
              vt => b => vals => bs => left => env => le => Lo.leave.go(left, X.Here{f, b, Sx.Term.leave{}, C.St.vs(s), vt, C.St.bs(s)}, vals, bs, le, {==}, (%e : {Mm.Buffers.settle(bs) == _ : Mm.Buffers}; {\{Tuple: _ => s2 => s2; \{}} : @h2: E.Mem(F.Fix.a(f), bs, C.St.bs(s)) -> {Mm.Buffers.settle(bs) == C.St.bs(s) : Mm.Buffers}}(X.env.mem(X.Here{f, b, Sx.Term.leave{}, C.St.vs(s), vt, C.St.bs(s)}, Nil{}, Nil{}, vals, bs, env)))))))))))
