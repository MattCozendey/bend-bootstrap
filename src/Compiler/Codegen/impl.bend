import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc

# Codegen
# =======
#
# Hybrid Cir codegen on top of the VM (Machine/impl.bend). Eligible Bend defs
# (arity 1..4, bounded size, agreeing case-tree signatures) compile directly to
# Cir.Func helpers over the existing 16-byte cell heap, with self-tail-recursion
# lowered to native WASM loops and bounded-depth direct calls (depth <= 10) to
# earlier compiled defs. Every compiled function returns (status, res):
#   0 = OOM, 1 = value, 2 = term to evaluate in VM, 3 = stuck, 4 = bailout to VM.

# Types
# -----

type Cg.Result is Data:
  Cg.Result{funcs: List<&2, Cr.Cir.Func>, cells: List<&2, Cr.Cir.Cell>}

type Cg.SigRes is Data:
  Cg.SigRes.bad{}
  Cg.SigRes.any{}
  Cg.SigRes.ok{arity: Nat, qmask: U32}

type Cg.Arg is Data:
  Cg.Arg{q: Bk.Quan, t: Bk.Term}

type Cg.Spine is Data:
  Cg.Spine{head: Bk.Term, args: List<&2, Cg.Arg>}

type Cg.Scrut is Data:
  Cg.Scrut.cell{reg: Nat}
  Cg.Scrut.nat_rem{reg: Nat, sub: U32}
  Cg.Scrut.unit{}
  Cg.Scrut.con_tail{reg: Nat}
  Cg.Scrut.con_pair{h: Nat, t: Nat}
  Cg.Scrut.word_tail{reg: Nat, sh: U32}
  Cg.Scrut.word_val{reg: Nat, sh: U32}

type Cg.MatArm is Data:
  Cg.MatArm{id: U32, body: Bk.Term}

type Cg.Mats is Data:
  Cg.Mats{arms: List<&2, Cg.MatArm>, miss: Bk.Term}

type Cg.NatMatch is Data:
  Cg.NatMatch{arms: List<&2, Bk.Term>, rest: Bk.Term, count: U32}

type Cg.ConParts is Data:
  Cg.ConParts{h: Bk.Term, t: Bk.Term}

type Cg.RefScan is Data:
  Cg.RefScan{at: U32, trie: Mc.Img.Trie}

type Cg.Ctx is Data:
  Cg.Ctx{
    self_k: List<&2, Word(8n)>,
    self_at: U32,
    self_meta: U32,
    arity: Nat,
    qmask: U32,
    ids: Mc.Img.Trie,
    refs: Mc.Img.Trie,
    ref_cells: Mc.Img.Trie,
    meta: Mc.Img.Trie,
    consts: Mc.Img.Trie,
    cg: Mc.Img.Trie,
    body: Bk.Term
  }

type Cg.Out is Data:
  Cg.Out{stmt: Cr.Cir.Stmt, max_reg: Nat, depth: U32, can_fail: Bool, uses_eval: Bool, uses_loop: Bool, has_nt: Bool}

type Cg.ArgsOut is Data:
  Cg.ArgsOut{stmt: Cr.Cir.Stmt, regs: List<&2, Nat>, next_reg: Nat, max_reg: Nat, depth: U32, can_fail: Bool, has_nt: Bool}

type Cg.ArmsOut is Data:
  Cg.ArmsOut{stmts: List<&2, Cr.Cir.Stmt>, max_reg: Nat, depth: U32, can_fail: Bool, uses_eval: Bool, uses_loop: Bool, has_nt: Bool}

type Cg.Compiled is Data:
  Cg.Compiled{fn: Cr.Cir.Func, arity: Nat}

type Cg.LoopAcc is Data:
  Cg.LoopAcc{
    cg_id: U32,
    budget: U32,
    seen: Mc.Img.Trie,
    cg: Mc.Img.Trie,
    meta: Mc.Img.Trie,
    funcs: List<&2, Cg.Compiled>
  }

# Register layout inside a compiled Cir.Func of arity k (k + 1 params):
#   0..k-1: owned params p0..p_{k-1}
#   k:      the native depth (PROTOTYPE)
#   k+1:    status (0=OOM, 1=VAL, 2=EVAL, 3=STUCK, 4=BAILOUT)
#   k+2:    res
#   k+3:    cont (1=loop again, 0=exit)
#   k+4:    looped (0=iter 0, 1=after >=1 self-tail-call)
#   k+5..7: scratch ta, tb, tc
#   k+8..10: hole, root, bad (PROTOTYPE, tail modulo cons)
#   k+11..: allocated locals

def Cg.r.depth(k: Nat) -> Nat:
  k

def Cg.r.st(k: Nat) -> Nat:
  1n+k

def Cg.r.res(k: Nat) -> Nat:
  2n+k

def Cg.r.cont(k: Nat) -> Nat:
  3n+k

def Cg.r.loop(k: Nat) -> Nat:
  4n+k

def Cg.r.ta(k: Nat) -> Nat:
  5n+k

def Cg.r.tb(k: Nat) -> Nat:
  6n+k

def Cg.r.tc(k: Nat) -> Nat:
  7n+k

# PROTOTYPE (tail modulo cons): the Con cell whose tail field is still to
# fill (0 for none), and the first cell of that chain, which the function gives
def Cg.r.hole(k: Nat) -> Nat:
  8n+k

def Cg.r.root(k: Nat) -> Nat:
  9n+k

# the last cell of the chain whose DATA flag must be 0 up to the root (0 for none)
def Cg.r.bad(k: Nat) -> Nat:
  10n+k

def Cg.r.first(k: Nat) -> Nat:
  11n+k

def Cg.ctx.arity(ctx: Cg.Ctx) -> Nat:
  match ctx:
    case Cg.Ctx{_, _, _, ar, _, _, _, _, _, _, _, _}:
      ar

def Cg.ctx.ids(ctx: Cg.Ctx) -> Mc.Img.Trie:
  match ctx:
    case Cg.Ctx{_, _, _, _, _, id_t, _, _, _, _, _, _}:
      id_t

def Cg.ctx.refs(ctx: Cg.Ctx) -> Mc.Img.Trie:
  match ctx:
    case Cg.Ctx{_, _, _, _, _, _, refs, _, _, _, _, _}:
      refs

def Cg.ctx.ref_cells(ctx: Cg.Ctx) -> Mc.Img.Trie:
  match ctx:
    case Cg.Ctx{_, _, _, _, _, _, _, rc, _, _, _, _}:
      rc

def Cg.ctx.meta(ctx: Cg.Ctx) -> Mc.Img.Trie:
  match ctx:
    case Cg.Ctx{_, _, _, _, _, _, _, _, meta, _, _, _}:
      meta

def Cg.ctx.consts(ctx: Cg.Ctx) -> Mc.Img.Trie:
  match ctx:
    case Cg.Ctx{_, _, _, _, _, _, _, _, _, consts, _, _}:
      consts

# Packing/unpacking Cg.Entry inside Mc.Img.Trie:
#   bits 0..12:  cg_id (1..8191)
#   bits 13..15: arity (1..4)
#   bits 16..21: qmask (0..63)
#   bits 22..25: depth (0..15)
#   bit  26:     pure_val (1 = never returns status 2)
#   bit  27:     has_nt (1 = makes a non-tail direct call or tail-calls one that does)

def Cg.pack_info(+id: U32, +arity: Nat, +qmask: U32, +depth: U32, pure_val: Bool, has_nt: Bool) -> U32:
  +pv = Bool.pick(U32, pure_val, 67108864, 0)
  +nt = Bool.pick(U32, has_nt, 134217728, 0)
  U32.or(id, U32.or(U32.shln(U32.from_nat(arity), 13n),
    U32.or(U32.shln(qmask, 16n), U32.or(U32.shln(depth, 22n), U32.or(pv, nt)))))

def Cg.info.id(v: U32) -> U32:
  U32.and(v, 8191)

def Cg.info.arity(v: U32) -> Nat:
  U32.to_nat(U32.and(U32.shrn(v, 13n), 7))

def Cg.info.qmask(v: U32) -> U32:
  U32.and(U32.shrn(v, 16n), 63)

def Cg.info.depth(v: U32) -> U32:
  U32.and(U32.shrn(v, 22n), 15)

def Cg.info.pure(v: U32) -> Bool:
  U32.is_ne(U32.and(v, 67108864), 0)

def Cg.info.has_nt(v: U32) -> Bool:
  U32.is_ne(U32.and(v, 134217728), 0)

def Cg.pack_meta(+id: U32, +arity: Nat, +qmask: U32) -> U32:
  U32.or(U32.shln(id, 8n), U32.or(U32.shln(U32.from_nat(arity), 21n), U32.shln(qmask, 24n)))

# Static helpers
# --------------

def Cg.takes_term(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lam{_, _}:
      True{}
    case Bk.Term.Prj{_}:
      True{}
    case Bk.Term.Mat{_, _, _}:
      True{}
    case Bk.Term.Efq{}:
      True{}
    case _:
      False{}

def Cg.app_takes(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.App{_, f, _}:
      Cg.app_takes(f)
    case other:
      Cg.takes_term(other)

def Cg.is_var(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case _:
      False{}

def Cg.is_closed_val(+t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Enu{_}:
      True{}
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      False{}
    case Bk.Term.Tup{_, a, b}:
      Cg.is_closed_val(a) && Cg.is_closed_val(b)
    case _:
      False{}

def Cg.consts.go(ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>, +t: Mc.Img.Trie) -> Mc.Img.Trie:
  match ds es:
    case Con{Bk.Def{+k, _, +v, _}, rds} Con{Mc.Img.Def{_, +at, _}, res}:
      +val = Bool.pick(U32, Cg.is_closed_val(v), at, Bool.pick(U32, Cg.takes_term(v), 1, 0))
      Cg.consts.go(rds, res, Mc.Img.trie.add(t, k, val))
    case _ _:
      t

def Cg.ref_scan.at(r: Cg.RefScan) -> U32:
  match r:
    case Cg.RefScan{a, _}:
      a

def Cg.ref_scan.trie(r: Cg.RefScan) -> Mc.Img.Trie:
  match r:
    case Cg.RefScan{_, t}:
      t

def Cg.ref_scan.tup(m: Maybe<&2, Cr.Cir.Cell>, +upto: U32, +acc: Mc.Img.Trie, more: Unit -> Cg.RefScan) -> Cg.RefScan:
  match m:
    case Some{_}:
      Cg.RefScan{U32.sub(upto, 1), acc}
    case None{}:
      more(Unit{})

# Scan a term in the exact same backward order as Mc.Img.go to record a static
# image cell address (<= image) for each Bk.Term.Ref occurring in the book.
def Cg.ref_scan.term(+t: Bk.Term, +upto: U32, +acc: Mc.Img.Trie) -> Cg.RefScan:
  match t:
    case Bk.Term.Var{_}:
      Cg.RefScan{U32.sub(upto, 1), acc}
    case Bk.Term.Ref{+k}:
      +at = U32.sub(upto, 1)
      Cg.RefScan{at, Mc.Img.trie.add(acc, k, at)}
    case Bk.Term.Ann{x, y}:
      +ry = Cg.ref_scan.term(y, upto, acc)
      +rx = Cg.ref_scan.term(x, Cg.ref_scan.at(ry), Cg.ref_scan.trie(ry))
      Cg.RefScan{U32.sub(Cg.ref_scan.at(rx), 1), Cg.ref_scan.trie(rx)}
    case Bk.Term.Let{_, v, f}:
      +rf = Cg.ref_scan.term(f, upto, acc)
      +rv = Cg.ref_scan.term(v, Cg.ref_scan.at(rf), Cg.ref_scan.trie(rf))
      Cg.RefScan{U32.sub(Cg.ref_scan.at(rv), 1), Cg.ref_scan.trie(rv)}
    case Bk.Term.Typ{x}:
      +rx = Cg.ref_scan.term(x, upto, acc)
      Cg.RefScan{U32.sub(Cg.ref_scan.at(rx), 1), Cg.ref_scan.trie(rx)}
    case Bk.Term.Min{x, y}:
      +ry = Cg.ref_scan.term(y, upto, acc)
      +rx = Cg.ref_scan.term(x, Cg.ref_scan.at(ry), Cg.ref_scan.trie(ry))
      Cg.RefScan{U32.sub(Cg.ref_scan.at(rx), 1), Cg.ref_scan.trie(rx)}
    case Bk.Term.All{_, x, y}:
      +ry = Cg.ref_scan.term(y, upto, acc)
      +rx = Cg.ref_scan.term(x, Cg.ref_scan.at(ry), Cg.ref_scan.trie(ry))
      Cg.RefScan{U32.sub(Cg.ref_scan.at(rx), 1), Cg.ref_scan.trie(rx)}
    case Bk.Term.Lam{_, f}:
      +rf = Cg.ref_scan.term(f, upto, acc)
      Cg.RefScan{U32.sub(Cg.ref_scan.at(rf), 1), Cg.ref_scan.trie(rf)}
    case Bk.Term.App{_, f, x}:
      +rx = Cg.ref_scan.term(x, upto, acc)
      +rf = Cg.ref_scan.term(f, Cg.ref_scan.at(rx), Cg.ref_scan.trie(rx))
      Cg.RefScan{U32.sub(Cg.ref_scan.at(rf), 1), Cg.ref_scan.trie(rf)}
    case Bk.Term.Sig{_, x, y}:
      +ry = Cg.ref_scan.term(y, upto, acc)
      +rx = Cg.ref_scan.term(x, Cg.ref_scan.at(ry), Cg.ref_scan.trie(ry))
      Cg.RefScan{U32.sub(Cg.ref_scan.at(rx), 1), Cg.ref_scan.trie(rx)}
    case Bk.Term.Tup{_, x, y}:
      Cg.ref_scan.tup(Mc.Img.fold(t), upto, acc, _ =>
        +ry = Cg.ref_scan.term(y, upto, acc)
        +rx = Cg.ref_scan.term(x, Cg.ref_scan.at(ry), Cg.ref_scan.trie(ry))
        Cg.RefScan{U32.sub(Cg.ref_scan.at(rx), 1), Cg.ref_scan.trie(rx)})
    case Bk.Term.Prj{h}:
      +rh = Cg.ref_scan.term(h, upto, acc)
      Cg.RefScan{U32.sub(Cg.ref_scan.at(rh), 1), Cg.ref_scan.trie(rh)}
    case Bk.Term.Enu{_}:
      Cg.RefScan{U32.sub(upto, 1), acc}
    case Bk.Term.Lab{_}:
      Cg.RefScan{U32.sub(upto, 1), acc}
    case Bk.Term.Mat{_, h, m}:
      +rm = Cg.ref_scan.term(m, upto, acc)
      +rh = Cg.ref_scan.term(h, Cg.ref_scan.at(rm), Cg.ref_scan.trie(rm))
      Cg.RefScan{U32.sub(U32.sub(Cg.ref_scan.at(rh), 1), 1), Cg.ref_scan.trie(rh)}
    case Bk.Term.Efq{}:
      Cg.RefScan{U32.sub(upto, 1), acc}
    case Bk.Term.Eql{x, y, z}:
      +rz = Cg.ref_scan.term(z, upto, acc)
      +ry = Cg.ref_scan.term(y, Cg.ref_scan.at(rz), Cg.ref_scan.trie(rz))
      +rx = Cg.ref_scan.term(x, U32.sub(Cg.ref_scan.at(ry), 1), Cg.ref_scan.trie(ry))
      Cg.RefScan{U32.sub(Cg.ref_scan.at(rx), 1), Cg.ref_scan.trie(rx)}
    case Bk.Term.Rfl{}:
      Cg.RefScan{U32.sub(upto, 1), acc}
    case Bk.Term.Rwt{e, p, f}:
      +rf = Cg.ref_scan.term(f, upto, acc)
      +rp = Cg.ref_scan.term(p, Cg.ref_scan.at(rf), Cg.ref_scan.trie(rf))
      +re = Cg.ref_scan.term(e, U32.sub(Cg.ref_scan.at(rp), 1), Cg.ref_scan.trie(rp))
      Cg.RefScan{U32.sub(Cg.ref_scan.at(re), 1), Cg.ref_scan.trie(re)}

def Cg.ref_scan.defs(ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>, +acc: Mc.Img.Trie) -> Mc.Img.Trie:
  match ds es:
    case Con{Bk.Def{_, _, v, _}, rds} Con{Mc.Img.Def{_, _, +upto}, res}:
      Cg.ref_scan.defs(rds, res, Cg.ref_scan.trie(Cg.ref_scan.term(v, upto, acc)))
    case _ _:
      acc

def Cg.free_in(t: Bk.Term, +d: Nat) -> Bool:
  match t:
    case Bk.Term.Var{i}:
      Nat.is_eq(i, d)
    case Bk.Term.Ann{x, _}:
      Cg.free_in(x, d)
    case Bk.Term.Let{Bk.Quan.Q0{}, _, f}:
      Cg.free_in(f, 1n+d)
    case Bk.Term.Let{_, v, f}:
      Cg.free_in(v, d) || Cg.free_in(f, 1n+d)
    case Bk.Term.Min{a, b}:
      Cg.free_in(a, d) || Cg.free_in(b, d)
    case Bk.Term.Lam{_, f}:
      Cg.free_in(f, 1n+d)
    case Bk.Term.App{Bk.Quan.Q0{}, f, _}:
      Cg.free_in(f, d)
    case Bk.Term.App{_, f, x}:
      Cg.free_in(f, d) || Cg.free_in(x, d)
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, b}:
      Cg.free_in(b, d)
    case Bk.Term.Tup{_, a, b}:
      Cg.free_in(a, d) || Cg.free_in(b, d)
    case Bk.Term.Prj{h}:
      Cg.free_in(h, d)
    case Bk.Term.Mat{_, h, m}:
      Cg.free_in(h, d) || Cg.free_in(m, d)
    case Bk.Term.Rwt{e, _, f}:
      Cg.free_in(e, d) || Cg.free_in(f, d)
    case _:
      False{}

def Cg.args_all_live(args: List<&2, Cg.Arg>) -> Bool:
  match args:
    case Nil{}:
      True{}
    case Con{Cg.Arg{q, _}, rest}:
      El.Quan.live(q) && Cg.args_all_live(rest)

def Cg.spine.go(t: Bk.Term, acc: List<&2, Cg.Arg>) -> Cg.Spine:
  match t:
    case Bk.Term.App{q, f, x}:
      Cg.spine.go(f, Con{Cg.Arg{q, x}, acc})
    case other:
      Cg.Spine{other, acc}

def Cg.spine(t: Bk.Term) -> Cg.Spine:
  Cg.spine.go(t, Nil{})

def Cg.args_qmask(args: List<&2, Cg.Arg>, +i: Nat, +acc: U32) -> U32:
  match args:
    case Nil{}:
      acc
    case Con{Cg.Arg{q, _}, rest}:
      +bit = Bool.pick(U32, El.Quan.live(q), U32.shln(1, i), 0)
      Cg.args_qmask(rest, 1n+i, U32.or(acc, bit))

# bit i is set iff arg i's quantity is Q2
def Cg.args_q2mask(args: List<&2, Cg.Arg>, +i: Nat, +acc: U32) -> U32:
  match args:
    case Nil{}:
      acc
    case Con{Cg.Arg{q, _}, rest}:
      +bit = Bool.pick(U32, U32.is_eq(Mc.Img.quan(q), 2), U32.shln(1, i), 0)
      Cg.args_q2mask(rest, 1n+i, U32.or(acc, bit))

def Cg.nat_max(+a: Nat, +b: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_ge(a, b), a, b)

def Cg.env.get(env: List<&2, Nat>, i: Nat) -> Maybe<&2, Nat>:
  match env i:
    case Nil{} _:
      None{}
    case Con{r, _} 0n:
      Some{r}
    case Con{_, rest} 1n+p:
      Cg.env.get(rest, p)

# Signature inference
# -------------------

def Cg.sig.join(a: Cg.SigRes, b: Cg.SigRes) -> Cg.SigRes:
  match a b:
    case Cg.SigRes.bad{} _:
      Cg.SigRes.bad{}
    case _ Cg.SigRes.bad{}:
      Cg.SigRes.bad{}
    case Cg.SigRes.any{} y:
      y
    case x Cg.SigRes.any{}:
      x
    case Cg.SigRes.ok{+a1, +q1} Cg.SigRes.ok{+a2, +q2}:
      Bool.pick(Cg.SigRes, Nat.is_eq(a1, a2) && U32.is_eq(q1, q2), Cg.SigRes.ok{a1, q1}, Cg.SigRes.bad{})

# a param taken at stack 0 must lead to an ok leaf: a sub-tree whose every path
# ends in an Efq (any) may not take one, so the machine's walk on the def's
# arity of args never waits
def Cg.sig.nany(r: Cg.SigRes) -> Cg.SigRes:
  match r:
    case Cg.SigRes.any{}:
      Cg.SigRes.bad{}
    case Cg.SigRes.bad{}:
      Cg.SigRes.bad{}
    case Cg.SigRes.ok{+a, +q}:
      Cg.SigRes.ok{a, q}

def Cg.sig.leaf(+stack: Nat, +next_p: Nat, +qmask: U32) -> Cg.SigRes:
  Bool.pick(Cg.SigRes, Nat.is_eq(stack, 0n) && Nat.is_ge(next_p, 1n) && Nat.is_ge(4n, next_p),
    Cg.SigRes.ok{next_p, qmask}, Cg.SigRes.bad{})

def Cg.sig.go(t: Bk.Term, +stack: Nat, +next_p: Nat, +qmask: U32) -> Cg.SigRes:
  match t stack:
    case Bk.Term.Lam{+q, +body} 0n:
      +live = El.Quan.live(q)
      +bit = Bool.pick(U32, live, U32.shln(1, next_p), 0)
      Bool.pick(Cg.SigRes, Bool.not(live) && Cg.free_in(body, 0n), Cg.SigRes.bad{},
        Cg.sig.nany(Cg.sig.go(body, 0n, 1n+next_p, U32.or(qmask, bit))))
    case Bk.Term.Lam{+q, +body} 1n+s:
      Bool.pick(Cg.SigRes, El.Quan.live(q),
        Cg.sig.go(body, s, next_p, qmask),
        Cg.SigRes.bad{})
    case Bk.Term.Prj{body} 0n:
      Cg.sig.nany(Cg.sig.go(body, 2n, 1n+next_p, U32.or(qmask, U32.shln(1, next_p))))
    case Bk.Term.Prj{body} 1n+s:
      Cg.sig.go(body, 2n+s, next_p, qmask)
    case Bk.Term.Mat{_, _, _} 0n:
      Cg.SigRes.bad{}
    case Bk.Term.Mat{_, h, m} 1n+s:
      Cg.sig.join(Cg.sig.go(h, s, next_p, qmask), Cg.sig.go(m, 1n+s, next_p, qmask))
    case Bk.Term.Efq{} 0n:
      Cg.SigRes.bad{}
    case Bk.Term.Efq{} 1n+_:
      Cg.SigRes.any{}
    case Bk.Term.App{aq, +f, Bk.Term.Var{_}} _:
      Bool.pick(Cg.SigRes, Cg.app_takes(f),
        Bool.pick(Cg.SigRes, El.Quan.live(aq),
          Cg.sig.go(f, 1n+stack, next_p, qmask),
          Cg.SigRes.bad{}),
        Cg.sig.leaf(stack, next_p, qmask))
    case _ _:
      Cg.sig.leaf(stack, next_p, qmask)

# Statement helpers (cleanup, stuck, bailout)
# -------------------------------------------

def Cg.dec_list(rs: List<&2, Nat>) -> Cr.Cir.Stmt:
  match rs:
    case Nil{}:
      Mc.M.nop()
    case Con{r, rest}:
      Cr.Cir.Stmt.seq{Mc.M.dec(r), Cg.dec_list(rest)}

def Cg.dec_params(k: Nat) -> Cr.Cir.Stmt:
  match k:
    case 0n:
      Mc.M.nop()
    case 1n+p:
      +q = p
      Cr.Cir.Stmt.seq{Mc.M.dec(q), Cg.dec_params(q)}

def Cg.stuck(+k: Nat, owned: List<&2, Nat>) -> Cr.Cir.Stmt:
  Mc.M.do([
    Cg.dec_list(owned),
    Cg.dec_params(k),
    Mc.M.set(Cg.r.st(k), Mc.M.c(3)),
    Mc.M.set(Cg.r.cont(k), Mc.M.c(0))])

def Cg.build_self_apps(+k: Nat, +qmask: U32, i: Nat, +ta: Nat) -> Cr.Cir.Stmt:
  match i:
    case 0n:
      Mc.M.nop()
    case 1n+p:
      +ip = p
      +qi = U32.and(U32.shrn(qmask, ip), 1)
      +lp = Cg.r.loop(k)
      Cr.Cir.Stmt.seq{
        Cg.build_self_apps(k, qmask, ip, ta),
        Cr.Cir.Stmt.seq{
          Mc.M.set(lp, Mc.M.shr(Mc.M.g(lp), Mc.M.c(1))),
          Mc.M.if(Mc.M.and(Mc.M.g(lp), Mc.M.c(1)),
            Mc.M.make(ta, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(2, 6n))),
              Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ta)), Mc.M.fv(Mc.M.g(ip))), Mc.M.c(13))), Mc.M.g(ta), Mc.M.g(ip)),
            Mc.M.make(ta, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(qi, 6n))),
              Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ta)), Mc.M.fv(Mc.M.g(ip))), Mc.M.c(13))), Mc.M.g(ta), Mc.M.g(ip)))}}

def Cg.expr_list(rs: List<&2, Nat>) -> List<&2, Cr.Cir.Expr>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{r, rest}:
      Con{Mc.M.g(r), Cg.expr_list(rest)}

# PROTOTYPE: the native depth of a nested call
def Cg.depth.next(+k: Nat) -> Cr.Cir.Expr:
  Mc.M.add(Mc.M.g(Cg.r.depth(k)), Mc.M.c(1))

# PROTOTYPE: the args of a compiled call: the arg registers, then the depth
def Cg.args.with_depth(+k: Nat, rs: List<&2, Nat>, depth: Cr.Cir.Expr) -> List<&2, Cr.Cir.Expr>:
  List.append(&2, Cr.Cir.Expr, Cg.expr_list(rs), [depth])

# PROTOTYPE: the function gives the value in register r: into the pending
# hole, if any, and then the chain's root
def Cg.give_val(+k: Nat, +r: Nat) -> Cr.Cir.Stmt:
  +tc = Cg.r.tc(k)
  +bad = Cg.r.bad(k)
  Mc.M.do([
    Mc.M.set(Cg.r.res(k), Mc.M.g(r)),
    Mc.M.when(Mc.M.ne(Mc.M.g(Cg.r.hole(k)), Mc.M.c(0)), Mc.M.do([
      Mc.M.st(3n, Mc.M.g(Cg.r.hole(k)), Mc.M.g(r)),
      Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.data())), Mc.M.set(bad, Mc.M.g(Cg.r.hole(k)))),
      Mc.M.when(Mc.M.ne(Mc.M.g(bad), Mc.M.c(0)), Mc.M.do([
        Mc.M.set(tc, Mc.M.g(Cg.r.root(k))),
        Mc.M.while(Mc.M.ne(Mc.M.g(tc), Mc.M.c(0)), Mc.M.do([
          Mc.M.st(0n, Mc.M.g(tc), Mc.M.and(Mc.M.f(0n, Mc.M.g(tc)), Mc.M.c(U32.sub(4294967295, Mc.F.data())))),
          Mc.M.if(Mc.M.eq(Mc.M.g(tc), Mc.M.g(bad)), Mc.M.set(tc, Mc.M.c(0)), Mc.M.set(tc, Mc.M.f(3n, Mc.M.g(tc))))]))])),
      Mc.M.set(Cg.r.res(k), Mc.M.g(Cg.r.root(k)))])),
    Mc.M.set(Cg.r.st(k), Mc.M.c(1)),
    Mc.M.set(Cg.r.cont(k), Mc.M.c(0))])

# PROTOTYPE: the function gives the term in register r: to evaluate by the
# machine (2) when no hole is pending; else the callable machine evaluates it
# here, and its value fills the hole
def Cg.give_term(+k: Nat, +r: Nat) -> Cr.Cir.Stmt:
  +ta = Cg.r.ta(k)
  Mc.M.if(Mc.M.eq(Mc.M.g(Cg.r.hole(k)), Mc.M.c(0)),
    Mc.M.do([
      Mc.M.set(Cg.r.res(k), Mc.M.g(r)),
      Mc.M.set(Cg.r.st(k), Mc.M.c(2)),
      Mc.M.set(Cg.r.cont(k), Mc.M.c(0))]),
    Mc.M.do([
      Mc.M.fn_call(Mc.FN.eval(), [Mc.M.g(r), Cg.depth.next(k)], [ta, r], True{}),
      Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(1)), Cg.give_val(k, r),
        Mc.M.do([Mc.M.set(Cg.r.st(k), Mc.M.c(3)), Mc.M.set(Cg.r.cont(k), Mc.M.c(0))]))]))

def Cg.bail(ctx: Cg.Ctx, owned: List<&2, Nat>) -> Cr.Cir.Stmt:
  match ctx:
    case Cg.Ctx{+sk, _, _, +k, +qmask, _, _, +rc, _, _, _, _}:
      +ta = Cg.r.ta(k)
      +srat = Mc.Img.trie.find(rc, sk)
      Mc.M.do([
        Cg.dec_list(owned),
        Mc.M.if(Mc.M.eq(Mc.M.g(Cg.r.loop(k)), Mc.M.c(0)),
          Mc.M.do([
            Mc.M.set(Cg.r.st(k), Mc.M.c(4)),
            Mc.M.set(Cg.r.cont(k), Mc.M.c(0))]),
          Mc.M.do([
            Mc.M.set(ta, Mc.M.c(srat)),
            Cg.build_self_apps(k, qmask, k, ta),
            Cg.give_term(k, ta)]))])

def Cg.ret_val(+k: Nat, owned: List<&2, Nat>, +rval: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([
    Cg.dec_list(owned),
    Cg.dec_params(k),
    Cg.give_val(k, rval)])

def Cg.ret_eval(+k: Nat, owned: List<&2, Nat>, +reval: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([
    Cg.dec_list(owned),
    Cg.dec_params(k),
    Cg.give_term(k, reval)])

# Singleton and constructor shape detectors
# -----------------------------------------

def Cg.static_singleton(t: Bk.Term) -> Maybe<&2, U32>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, u}:
      Mc.Img.maybe_if(U32, Mc.Img.is_unit(u),
        _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Pg.Program.name.nil()), _ => Some{Mc.I.nil()},
        _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Pg.Program.name.true()), _ => Some{Mc.I.true()},
        _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Pg.Program.name.false()), _ => Some{Mc.I.false()},
        _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.lt()), _ => Some{Mc.I.lt()},
        _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.eq()), _ => Some{Mc.I.eq()},
        _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.gt()), _ => Some{Mc.I.gt()},
        _ => None{})))))),
        _ => None{})
    case _:
      None{}

def Cg.as_con(t: Bk.Term) -> Maybe<&2, Cg.ConParts>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k},
      Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, u}}}:
      Mc.Img.maybe_if(Cg.ConParts, Sd.Name.is_eq(k, Pg.Program.name.con()) && Mc.Img.is_unit(u),
        _ => Some{Cg.ConParts{h, tl}}, _ => None{})
    case _:
      None{}

def Cg.as_succ(t: Bk.Term) -> Maybe<&2, Bk.Term>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, Bk.Term.Tup{Bk.Quan.Q1{}, n, u}}:
      Mc.Img.maybe_if(Bk.Term, Sd.Name.is_eq(k, Mc.Img.name.succ()) && Mc.Img.is_unit(u),
        _ => Some{n}, _ => None{})
    case _:
      None{}

# Inline primitive emitters
# -------------------------

def Cg.emit_prim1.u32(+r0: Nat, +ta: Nat, bail: Cr.Cir.Stmt, body: Cr.Cir.Stmt) -> Maybe<&2, Cr.Cir.Stmt>:
  Some{Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())),
    Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), body, Mc.M.dec(r0)]), bail)}

def Cg.emit_prim1.go(n: Nat, +r0: Nat, +dst: Nat, +ta: Nat, bail: Cr.Cir.Stmt) -> Maybe<&2, Cr.Cir.Stmt>:
  match n:
    case 1n:
      Cg.emit_prim1.u32(r0, ta, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(ta), Mc.M.c(1)), Mc.M.c(0)))
    case 2n:
      Cg.emit_prim1.u32(r0, ta, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shl(Mc.M.g(ta), Mc.M.c(1)), Mc.M.c(0)))
    case 3n:
      Cg.emit_prim1.u32(r0, ta, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shr(Mc.M.g(ta), Mc.M.c(1)), Mc.M.c(0)))
    case 4n:
      Cg.emit_prim1.u32(r0, ta, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.c(4294967295), Mc.M.g(ta)), Mc.M.c(0)))
    case 5n:
      Cg.emit_prim1.u32(r0, ta, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))))
    case 6n:
      Some{Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())),
        Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail)}
    case 7n:
      Cg.emit_prim1.u32(r0, ta, bail, Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)),
        Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
        Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))))
    case 8n:
      Cg.emit_prim1.u32(r0, ta, bail, Mc.M.set(dst, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(ta), Mc.M.c(255)))))
    case 9n:
      Some{Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8))),
        Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail)}
    case 10n:
      Some{Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(2147483648))),
        Mc.M.do([
          Mc.M.set(ta, Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1))),
          Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
            Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))),
          Mc.M.dec(r0)]), bail)}
    case 11n:
      Some{Mc.M.do([
        Mc.M.read_bool(r0, ta),
        Mc.M.if(Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)),
          Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(ta), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]),
          bail)])}
    case _:
      None{}

def Cg.emit_prim1(+ctx: Cg.Ctx, +owned: List<&2, Nat>, +pid: U32, +r0: Nat, +dst: Nat) -> Maybe<&2, Cr.Cir.Stmt>:
  +k = Cg.ctx.arity(ctx)
  Cg.emit_prim1.go(U32.to_nat(pid), r0, dst, Cg.r.ta(k), Mc.M.do([Mc.M.dec(r0), Cg.bail(ctx, owned)]))

def Cg.emit_prim2.u32(+r0: Nat, +r1: Nat, +ta: Nat, +tb: Nat, bail: Cr.Cir.Stmt, body: Cr.Cir.Stmt) -> Maybe<&2, Cr.Cir.Stmt>:
  Some{Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.u32()))),
    Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), body, Mc.M.dec(r0), Mc.M.dec(r1)]),
    bail)}

def Cg.emit_prim2.u32_nat(+r0: Nat, +r1: Nat, +ta: Nat, +tb: Nat, bail: Cr.Cir.Stmt, body: Cr.Cir.Stmt) -> Maybe<&2, Cr.Cir.Stmt>:
  Some{Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.nat()))),
    Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), body, Mc.M.dec(r0), Mc.M.dec(r1)]),
    bail)}

def Cg.emit_prim2.nat(+r0: Nat, +r1: Nat, +ta: Nat, +tb: Nat, bail: Cr.Cir.Stmt, body: Cr.Cir.Stmt) -> Maybe<&2, Cr.Cir.Stmt>:
  Some{Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.nat()))),
    Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), body, Mc.M.dec(r0), Mc.M.dec(r1)]),
    bail)}

def Cg.emit_prim2.hi(n: Nat, +r0: Nat, +r1: Nat, +dst: Nat, +ta: Nat, +tb: Nat, +tc: Nat, +bail: Cr.Cir.Stmt) -> Maybe<&2, Cr.Cir.Stmt>:
  match n:
    case 0n: # 24: u32_is_gt
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.gt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))))
    case 1n: # 25: u32_is_ge
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.ge(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))))
    case 2n: # 26: byte_is_eq
      Some{Mc.M.if(Mc.M.and(
        Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8))),
        Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r1)), Mc.M.c(8)))),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.f(3n, Mc.M.g(r0)), Mc.M.f(3n, Mc.M.g(r1))), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
          Mc.M.dec(r0), Mc.M.dec(r1)]),
        bail)}
    case 3n: # 27: nat_add
      Some{Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.nat()))),
        Mc.M.do([
          Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))),
          Mc.M.set(tb, Mc.M.add(Mc.M.g(ta), Mc.M.f(2n, Mc.M.g(r1)))),
          Mc.M.if(Mc.M.ge(Mc.M.g(tb), Mc.M.g(ta)),
            Mc.M.do([
              Mc.M.if(Mc.M.eq(Mc.M.g(tb), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tb), Mc.M.c(0))),
              Mc.M.dec(r0), Mc.M.dec(r1)]),
            bail)]),
        bail)}
    case 4n: # 28: nat_sub
      Cg.emit_prim2.nat(r0, r1, ta, tb, bail,
        Mc.M.if(Mc.M.le(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.sub(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0))))
    case 5n: # 29: nat_is_eq
      Cg.emit_prim2.nat(r0, r1, ta, tb, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))))
    case 6n: # 30: nat_is_lt
      Cg.emit_prim2.nat(r0, r1, ta, tb, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))))
    case 7n: # 31: nat_is_ge
      Cg.emit_prim2.nat(r0, r1, ta, tb, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.ge(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))))
    case 8n: # 32: nat_max
      Cg.emit_prim2.nat(r0, r1, ta, tb, bail, Mc.M.do([
        Mc.M.set(tc, Mc.M.max(Mc.M.g(ta), Mc.M.g(tb))),
        Mc.M.if(Mc.M.eq(Mc.M.g(tc), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tc), Mc.M.c(0)))]))
    case 9n: # 33: word_to_nat
      Some{Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())),
        Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r1)), Mc.M.f(2n, Mc.M.g(r0))))),
        Mc.M.do([
          Mc.M.set(ta, Mc.M.f(3n, Mc.M.g(r1))),
          Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
            Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))),
          Mc.M.dec(r0), Mc.M.dec(r1)]),
        bail)}
    case 10n: # 34: name_is_eq
      Some{Mc.M.do([
        Mc.M.set(ta, Mc.M.g(r0)),
        Mc.M.set(tb, Mc.M.g(r1)),
        Mc.M.set(tc, Mc.M.c(1)),
        Mc.M.while(Mc.M.or(Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), Mc.M.eq(Mc.M.g(tc), Mc.M.c(4))),
          Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))),
            Mc.M.if(Mc.M.and(
              Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(8))),
              Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(8)))),
              Mc.M.do([
                Mc.M.when(Mc.M.ne(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(tb)))),
                  Mc.M.set(tc, Mc.M.c(4))),
                Mc.M.set(ta, Mc.M.f(3n, Mc.M.g(ta))), Mc.M.set(tb, Mc.M.f(3n, Mc.M.g(tb)))]),
              Mc.M.set(tc, Mc.M.c(0))),
          Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil()))),
            Mc.M.set(tc, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2))),
          Mc.M.if(Mc.M.or(
            Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))),
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil())))),
            Mc.M.set(tc, Mc.M.c(2)),
            Mc.M.set(tc, Mc.M.c(0)))))),
        Mc.M.if(Mc.M.ge(Mc.M.g(tc), Mc.M.c(2)),
          Mc.M.do([
            Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(3)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
            Mc.M.dec(r0), Mc.M.dec(r1)]),
          bail)])}
    case 11n: # 35: bool_and
      Some{Mc.M.do([
        Mc.M.read_bool(r0, ta),
        Mc.M.read_bool(r1, tb),
        Mc.M.if(Mc.M.and(Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)), Mc.M.lt(Mc.M.g(tb), Mc.M.c(2))),
          Mc.M.do([
            Mc.M.set(dst, Mc.M.pick(Mc.M.and(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
            Mc.M.dec(r0), Mc.M.dec(r1)]),
          bail)])}
    case 12n: # 36: bool_or
      Some{Mc.M.do([
        Mc.M.read_bool(r0, ta),
        Mc.M.read_bool(r1, tb),
        Mc.M.if(Mc.M.and(Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)), Mc.M.lt(Mc.M.g(tb), Mc.M.c(2))),
          Mc.M.do([
            Mc.M.set(dst, Mc.M.pick(Mc.M.or(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
            Mc.M.dec(r0), Mc.M.dec(r1)]),
          bail)])}
    case _:
      None{}

def Cg.emit_prim2.go(n: Nat, +r0: Nat, +r1: Nat, +dst: Nat, +ta: Nat, +tb: Nat, +tc: Nat, +bail: Cr.Cir.Stmt) -> Maybe<&2, Cr.Cir.Stmt>:
  match n:
    case 0n: # 12: u32_add
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)))
    case 1n: # 13: u32_sub
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)))
    case 2n: # 14: u32_and
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.and(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)))
    case 3n: # 15: u32_or
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.or(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)))
    case 4n: # 16: u32_max
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.max(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)))
    case 5n: # 17: u32_shln
      Cg.emit_prim2.u32_nat(r0, r1, ta, tb, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.pick(Mc.M.ge(Mc.M.g(tb), Mc.M.c(32)), Mc.M.c(0), Mc.M.shl(Mc.M.g(ta), Mc.M.g(tb))), Mc.M.c(0)))
    case 6n: # 18: u32_shrn
      Cg.emit_prim2.u32_nat(r0, r1, ta, tb, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.pick(Mc.M.ge(Mc.M.g(tb), Mc.M.c(32)), Mc.M.c(0), Mc.M.shr(Mc.M.g(ta), Mc.M.g(tb))), Mc.M.c(0)))
    case 7n: # 19: u32_cmp
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.lt()),
          Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt())))))
    case 8n: # 20: u32_is_eq
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))))
    case 9n: # 21: u32_is_ne
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.ne(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))))
    case 10n: # 22: u32_is_lt
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))))
    case 11n: # 23: u32_is_le
      Cg.emit_prim2.u32(r0, r1, ta, tb, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.le(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))))
    case 12n+p:
      Cg.emit_prim2.hi(p, r0, r1, dst, ta, tb, tc, bail)

def Cg.emit_prim2(+ctx: Cg.Ctx, +owned: List<&2, Nat>, +pid: U32, +r0: Nat, +r1: Nat, +dst: Nat) -> Maybe<&2, Cr.Cir.Stmt>:
  +k = Cg.ctx.arity(ctx)
  Cg.emit_prim2.go(U32.to_nat(U32.sub(pid, 12)), r0, r1, dst, Cg.r.ta(k), Cg.r.tb(k), Cg.r.tc(k),
    Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.bail(ctx, owned)]))

# Expression compiler helpers
# ---------------------------

def Cg.seq_if(can_fail: Bool, +k: Nat, s1: Cr.Cir.Stmt, s2: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match can_fail:
    case False{}:
      Cr.Cir.Stmt.seq{s1, s2}
    case True{}:
      Cr.Cir.Stmt.seq{s1, Mc.M.when(Mc.M.eq(Mc.M.g(Cg.r.st(k)), Mc.M.c(0)), s2)}

def Cg.bind_out(m: Maybe<&2, Cg.Out>, f: Cg.Out -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match m:
    case None{}:
      None{}
    case Some{o}:
      f(o)

def Cg.bind_args(m: Maybe<&2, Cg.ArgsOut>, f: Cg.ArgsOut -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match m:
    case None{}:
      None{}
    case Some{o}:
      f(o)

def Cg.bind_stmt(m: Maybe<&2, Cr.Cir.Stmt>, f: Cr.Cir.Stmt -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match m:
    case None{}:
      None{}
    case Some{s}:
      f(s)

def Cg.finish_val(tail: Bool, +k: Nat, owned: List<&2, Nat>, +dst: Nat, o: Cg.Out) -> Maybe<&2, Cg.Out>:
  match tail o:
    case False{} Cg.Out{s, mr, dp, cf, ue, ul, hnt}:
      Some{Cg.Out{s, mr, dp, cf, ue, ul, hnt}}
    case True{} Cg.Out{s, mr, dp, +cf, ue, ul, hnt}:
      Some{Cg.Out{Cg.seq_if(cf, k, s, Cg.ret_val(k, owned, dst)), mr, dp, cf, ue, ul, hnt}}

def Cg.expr_fold(tail: Bool, +k: Nat, owned: List<&2, Nat>, +dst: Nat, +nr: Nat, cell: Cr.Cir.Cell) -> Maybe<&2, Cg.Out>:
  match cell:
    case Cr.Cir.Cell{+f0, _, +f2, +f3}:
      +s = Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0),
        Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8),
            Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
            Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3)))))
      Cg.finish_val(tail, k, owned, dst, Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})

def Cg.assign_params(rs: List<&2, Nat>, +i: Nat) -> Cr.Cir.Stmt:
  match rs:
    case Nil{}:
      Mc.M.nop()
    case Con{r, rest}:
      Cr.Cir.Stmt.seq{Mc.M.set(i, Mc.M.g(r)), Cg.assign_params(rest, 1n+i)}

def Cg.build_apps_regs(args: List<&2, Cg.Arg>, rs: List<&2, Nat>, +dst: Nat) -> Cr.Cir.Stmt:
  match args rs:
    case Con{Cg.Arg{q, _}, rargs} Con{+r, rrs}:
      +qv = Mc.Img.quan(q)
      Cr.Cir.Stmt.seq{
        Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(qv, 6n))),
          Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(r))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(r)),
        Cg.build_apps_regs(rargs, rrs, dst)}
    case _ _:
      Mc.M.nop()

def Cg.ref_call.direct(
  tail: Bool, +ctx: Cg.Ctx, +owned: List<&2, Nat>, +rat: U32,
  +args: List<&2, Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat,
  +cid: U32, +cdp: U32, +cpure: Bool, +chnt: Bool
) -> Maybe<&2, Cg.Out>:
  match tail:
    case True{}:
      +k = Cg.ctx.arity(ctx)
      +ta = Cg.r.ta(k)
      +call_s = Mc.M.fn_call(U32.add(8, cid), Cg.args.with_depth(k, rs, Mc.M.g(Cg.r.depth(k))), [ta, dst], True{})
      +s = Mc.M.do([
        Cg.dec_list(owned),
        Cg.dec_params(k),
        call_s,
        Mc.M.switch(Mc.M.sub(Mc.M.g(ta), Mc.M.c(1)), [
          Cg.give_val(k, dst),
          Cg.give_term(k, dst),
          Mc.M.do([Mc.M.set(Cg.r.st(k), Mc.M.c(3)), Mc.M.set(Cg.r.cont(k), Mc.M.c(0))]),
          Mc.M.do([
            Mc.M.set(dst, Mc.M.c(rat)),
            Cg.build_apps_regs(args, rs, dst),
            Cg.give_term(k, dst)])],
          Mc.M.set(Cg.r.cont(k), Mc.M.c(0)))])
      Some{Cg.Out{s, Cg.nat_max(nr, 1n+dst), U32.inc(cdp), False{}, Bool.not(cpure), False{}, chnt}}
    case False{}:
      +k = Cg.ctx.arity(ctx)
      +ta = Cg.r.ta(k)
      +call_s = Mc.M.fn_call(U32.add(8, cid), Cg.args.with_depth(k, rs, Mc.M.g(Cg.r.depth(k))), [ta, dst], True{})
      +s = Mc.M.do([
        call_s,
        Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(1)), Mc.M.nop(),
          Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(Cg.r.cont(k), Mc.M.c(0)),
            Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(3)), Cg.stuck(k, owned),
              Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(2)), Mc.M.do([Mc.M.dec(dst), Cg.bail(ctx, owned)]),
                Mc.M.do([Cg.dec_list(rs), Cg.bail(ctx, owned)])))))])
      Some{Cg.Out{s, Cg.nat_max(nr, 1n+dst), U32.inc(cdp), True{}, False{}, False{}, True{}}}

# PROTOTYPE: dst holds an owned term; the callable machine (Mc.FN.eval) puts
# its value in dst, or the function is stuck
def Cg.eval_into(+k: Nat, +owned: List<&2, Nat>, +dst: Nat) -> Cr.Cir.Stmt:
  +ta = Cg.r.ta(k)
  Mc.M.do([
    Mc.M.fn_call(Mc.FN.eval(), [Mc.M.g(dst), Cg.depth.next(k)], [ta, dst], True{}),
    Mc.M.when(Mc.M.ne(Mc.M.g(ta), Mc.M.c(1)), Cg.stuck(k, owned))])

# PROTOTYPE: the call term of the Ref cell rat on the arg registers rs, in dst
def Cg.call_term(+rat: U32, +args: List<&2, Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), Cg.build_apps_regs(args, rs, dst)])

# PROTOTYPE: a non-tail call of the compiled function fid on rs, its value in dst;
# a term (2) or a bailout (4) of the callee is evaluated by the callable machine
def Cg.call_nontail(+k: Nat, +owned: List<&2, Nat>, +fid: U32, +rat: U32,
  +args: List<&2, Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, depth: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  +ta = Cg.r.ta(k)
  Mc.M.do([
    Mc.M.fn_call(fid, Cg.args.with_depth(k, rs, depth), [ta, dst], True{}),
    Mc.M.switch(Mc.M.sub(Mc.M.g(ta), Mc.M.c(1)), [
      Mc.M.nop(),
      Cg.eval_into(k, owned, dst),
      Cg.stuck(k, owned),
      Mc.M.do([Cg.call_term(rat, args, rs, dst), Cg.eval_into(k, owned, dst)])],
      Mc.M.nop())])

def Cg.ref_call.fallback(
  tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rat: U32, +cat: U32,
  +args: List<&2, Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat
) -> Maybe<&2, Cg.Out>:
  match tail:
    case True{}:
      Mc.Img.maybe_if(Cg.Out, U32.is_ne(rat, 0),
        _ =>
          +s = Mc.M.do([
            Mc.M.set(dst, Mc.M.c(rat)),
            Cg.build_apps_regs(args, rs, dst),
            Cg.ret_eval(k, owned, dst)])
          Some{Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, False{}, True{}, False{}, False{}}},
        _ => None{})
    case False{}:
      Mc.Img.maybe_if(Cg.Out, U32.is_ne(rat, 0),
        _ =>
          +s = Mc.M.do([Cg.call_term(rat, args, rs, dst), Cg.eval_into(k, owned, dst)])
          Some{Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, True{}}},
        _ => None{})

def Cg.ref_call.other(
  can_direct: Bool, +tail: Bool, +ctx: Cg.Ctx, +owned: List<&2, Nat>, +rat: U32, +cat: U32,
  +args: List<&2, Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat,
  +cid: U32, +cdp: U32, +cpure: Bool, +chnt: Bool
) -> Maybe<&2, Cg.Out>:
  match can_direct:
    case True{}:
      Cg.ref_call.direct(tail, ctx, owned, rat, args, rs, dst, nr, cid, cdp, cpure, chnt)
    case False{}:
      Cg.ref_call.fallback(tail, Cg.ctx.arity(ctx), owned, rat, cat, args, rs, dst, nr)

def Cg.ref_call.prim(
  is_p1: Bool, is_p2: Bool, rs: List<&2, Nat>, +tail: Bool, +ctx: Cg.Ctx, +owned: List<&2, Nat>,
  +hk: List<&2, Word(8n)>, +pid: U32, +nargs: Nat, +aqm: U32,
  +args: List<&2, Cg.Arg>, +dst: Nat, +nr: Nat
) -> Maybe<&2, Cg.Out>:
  match is_p1 is_p2 rs:
    case True{} _ Con{+r0, _}:
      Cg.bind_stmt(Cg.emit_prim1(ctx, owned, pid, r0, dst), s =>
        Cg.finish_val(tail, Cg.ctx.arity(ctx), owned, dst, Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}))
    case False{} True{} Con{+r0, Con{+r1, _}}:
      Cg.bind_stmt(Cg.emit_prim2(ctx, owned, pid, r0, r1, dst), s =>
        Cg.finish_val(tail, Cg.ctx.arity(ctx), owned, dst, Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}))
    case _ _ +rs_all:
      match ctx:
        case Cg.Ctx{+sk, _, +smeta, +sar, +sqm, _, _, +rc, _, +consts, +cg, _}:
          +is_self = Sd.Name.is_eq(hk, sk) && Nat.is_eq(nargs, sar) && U32.is_eq(aqm, sqm)
          +cinfo = Mc.Img.trie.find(cg, hk)
          +cid = Cg.info.id(cinfo)
          +car = Cg.info.arity(cinfo)
          +cqm = Cg.info.qmask(cinfo)
          +cdp = Cg.info.depth(cinfo)
          +cpure = Cg.info.pure(cinfo)
          +chnt = Cg.info.has_nt(cinfo)
          +rat = Mc.Img.trie.find(rc, hk)
          +cat = Mc.Img.trie.find(consts, hk)
          +can_direct = U32.is_ne(cid, 0) && Nat.is_eq(nargs, car) && U32.is_eq(aqm, cqm) &&
            U32.is_lt(cdp, 10) && U32.is_ne(rat, 0)
          +k = Cg.ctx.arity(ctx)
          Mc.Img.maybe_if(Cg.Out, tail,
            _ => Cg.ref_call.other(can_direct, True{}, ctx, owned, rat, cat,
              args, rs_all, dst, nr, cid, cdp, cpure, chnt),
            _ => Mc.Img.maybe_if(Cg.Out, is_self && U32.is_ne(rat, 0),
                _ =>
                  +self_fid = U32.add(8, U32.and(U32.shrn(smeta, 8n), 8191))
                  +s = Mc.M.if(Mc.M.lt(Mc.M.g(Cg.r.depth(k)), Mc.M.c(Mc.Mach.depth.max())),
                    Cg.call_nontail(k, owned, self_fid, rat, args, rs_all, dst, Cg.depth.next(k)),
                    Mc.M.do([Cg.call_term(rat, args, rs_all, dst), Cg.eval_into(k, owned, dst)]))
                  Some{Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, True{}}},
                _ => Mc.Img.maybe_if(Cg.Out, can_direct,
                  _ =>
                    +s = Cg.call_nontail(k, owned, U32.add(8, cid), rat, args, rs_all, dst, Mc.M.g(Cg.r.depth(k)))
                    Some{Cg.Out{s, Cg.nat_max(nr, 1n+dst), U32.inc(cdp), True{}, False{}, False{}, True{}}},
                  _ => Cg.ref_call.fallback(False{}, k, owned, rat, cat, args, rs_all, dst, nr))))

def Cg.ref_call.self(
  is_self: Bool, +tail: Bool, +ctx: Cg.Ctx, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>,
  +nargs: Nat, +aqm: U32, +args: List<&2, Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat
) -> Maybe<&2, Cg.Out>:
  match is_self:
    case True{}:
      +k = Cg.ctx.arity(ctx)
      +s = Mc.M.do([
        Cg.dec_list(owned),
        Cg.dec_params(k),
        Cg.assign_params(rs, 0n),
        Mc.M.set(Cg.r.loop(k), Mc.M.c(U32.or(1, U32.shln(Cg.args_q2mask(args, 0n, 0), 1n)))),
        Mc.M.set(Cg.r.cont(k), Mc.M.c(1))])
      Some{Cg.Out{s, nr, 0, False{}, False{}, True{}, False{}}}
    case False{}:
      +mval = Mc.Img.trie.find(Cg.ctx.meta(ctx), hk)
      +pid = U32.and(mval, 255)
      +is_p1 = U32.is_ne(pid, 0) && U32.is_le(pid, 11) && Nat.is_eq(nargs, 1n) && U32.is_eq(aqm, 1)
      +is_p2 = U32.is_ge(pid, 12) && Nat.is_eq(nargs, 2n) && U32.is_eq(aqm, 3)
      Cg.ref_call.prim(is_p1, is_p2, rs, tail, ctx, owned, hk, pid, nargs, aqm, args, dst, nr)

def Cg.expr.ref_call(
  +tail: Bool, +ctx: Cg.Ctx, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>,
  +args: List<&2, Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat
) -> Maybe<&2, Cg.Out>:
  match ctx:
    case Cg.Ctx{+sk, _, _, +k, +sqmask, _, _, +rc, _, _, _, _}:
      +nargs = List.length(&2, Cg.Arg, args)
      +aqm = Cg.args_qmask(args, 0n, 0)
      +is_self = tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(nargs, k) && U32.is_eq(aqm, sqmask) &&
        U32.is_ne(Mc.Img.trie.find(rc, sk), 0)
      Cg.ref_call.self(is_self, tail, ctx, owned, hk, nargs, aqm, args, rs, dst, nr)

def Cg.expr.var(m: Maybe<&2, Nat>, tail: Bool, +k: Nat, owned: List<&2, Nat>, +dst: Nat, +nr: Nat) -> Maybe<&2, Cg.Out>:
  match m:
    case None{}:
      None{}
    case Some{+r}:
      +s = Mc.M.do([Mc.M.set(dst, Mc.M.g(r)), Mc.M.inc(dst)])
      Cg.finish_val(tail, k, owned, dst, Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})

def Cg.expr.ref.tail(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rat: U32, +dst: Nat, +nr: Nat) -> Maybe<&2, Cg.Out>:
  match tail:
    case True{}:
      Mc.Img.maybe_if(Cg.Out, U32.is_ne(rat, 0),
        _ =>
          +s = Mc.M.do([
            Mc.M.set(dst, Mc.M.c(rat)),
            Cg.ret_eval(k, owned, dst)])
          Some{Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, False{}, True{}, False{}, False{}}},
        _ => None{})
    case False{}:
      Mc.Img.maybe_if(Cg.Out, U32.is_ne(rat, 0),
        _ =>
          +s = Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), Cg.eval_into(k, owned, dst)])
          Some{Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, True{}}},
        _ => None{})

def Cg.expr.ref.const(is_c: Bool, is_t: Bool, +cat: U32, tail: Bool, +ctx: Cg.Ctx, owned: List<&2, Nat>, +rk: List<&2, Word(8n)>, +dst: Nat, +nr: Nat) -> Maybe<&2, Cg.Out>:
  match is_c is_t:
    case True{} _:
      Cg.finish_val(tail, Cg.ctx.arity(ctx), owned, dst,
        Cg.Out{Mc.M.set(dst, Mc.M.c(cat)), Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})
    case False{} True{}:
      +rat = Mc.Img.trie.find(Cg.ctx.ref_cells(ctx), rk)
      Mc.Img.maybe_if(Cg.Out, U32.is_ne(rat, 0),
        _ => Cg.finish_val(tail, Cg.ctx.arity(ctx), owned, dst,
          Cg.Out{Mc.M.set(dst, Mc.M.c(rat)), Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
        _ => None{})
    case False{} False{}:
      Cg.expr.ref.tail(tail, Cg.ctx.arity(ctx), owned, Mc.Img.trie.find(Cg.ctx.ref_cells(ctx), rk), dst, nr)

def Cg.out.join_let(
  +tail: Bool, +k: Nat, +q: Bk.Quan, +rv: Nat, owned: List<&2, Nat>,
  ov: Cg.Out, ob: Cg.Out
) -> Maybe<&2, Cg.Out>:
  match ov ob:
    case Cg.Out{sv, +mrv, +dpv, +cfv, _, _, hntv} Cg.Out{sb, mrb, dpb, +cfb, ueb, ulb, hntb}:
      Mc.Img.maybe_if(Cg.Out, Bool.not(hntv),
        _ =>
          +need_d = U32.is_eq(Mc.Img.quan(q), 2)
          +chk = Bool.pick(Cr.Cir.Stmt, need_d,
            Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data())), Cg.stuck(k, Con{rv, owned})),
            Mc.M.nop())
          +cf1 = cfv || need_d
          +s1 = Cg.seq_if(cfv, k, sv, chk)
          +s2 = Cg.seq_if(cf1, k, s1, sb)
          +s3 = Bool.pick(Cr.Cir.Stmt, tail, s2, Cg.seq_if(cf1 || cfb, k, s2, Mc.M.dec(rv)))
          Some{Cg.Out{s3, Cg.nat_max(mrv, mrb), U32.max(dpv, dpb), cf1 || cfb, ueb, ulb, hntb}},
        _ => None{})

def Cg.out.join_con(
  tail: Bool, +k: Nat, owned: List<&2, Nat>, +rh: Nat, +rt: Nat, +dst: Nat,
  oh: Cg.Out, ot: Cg.Out
) -> Maybe<&2, Cg.Out>:
  match oh ot:
    case Cg.Out{sh, +mrh, +dph, +cfh, _, _, hnth} Cg.Out{st, mrt, dpt, +cft, _, _, hntt}:
      +mk = Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
        Mc.M.data.of(Mc.M.g(rh), Mc.M.g(rt), Mc.M.c(1))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(rh)), Mc.M.fv(Mc.M.g(rt))), Mc.M.c(13))),
        Mc.M.g(rh), Mc.M.g(rt))
      +s1 = Cg.seq_if(cfh, k, sh, st)
      +s2 = Cg.seq_if(cfh || cft, k, s1, mk)
      Cg.finish_val(tail, k, owned, dst,
        Cg.Out{s2, Cg.nat_max(Cg.nat_max(mrh, mrt), 1n+dst), U32.max(dph, dpt), cfh || cft, False{}, False{}, hnth || hntt})

# PROTOTYPE (tail modulo cons): the args of a full self call in the tail of a
# Con in tail position, when the def's own Ref has a cell (for a bailout)
def Cg.trmc.sp(sp: Cg.Spine, +ctx: Cg.Ctx) -> Maybe<&2, List<&2, Cg.Arg>>:
  match sp ctx:
    case Cg.Spine{Bk.Term.Ref{+hk}, +args} Cg.Ctx{+sk, _, _, +ar, +qm, _, _, +rc, _, _, _, _}:
      Mc.Img.maybe_if(List<&2, Cg.Arg>,
        Sd.Name.is_eq(hk, sk) && Nat.is_eq(List.length(&2, Cg.Arg, args), ar) &&
          U32.is_eq(Cg.args_qmask(args, 0n, 0), qm) && U32.is_ne(Mc.Img.trie.find(rc, sk), 0),
        _ => Some{args}, _ => None{})
    case _ _:
      None{}

def Cg.trmc.args(tail: Bool, +ctx: Cg.Ctx, t: Bk.Term) -> Maybe<&2, List<&2, Cg.Arg>>:
  match tail:
    case True{}:
      Cg.trmc.sp(Cg.spine(t), ctx)
    case False{}:
      None{}

# PROTOTYPE (tail modulo cons): make the Con of the head in rh with a placeholder
# tail, link it into the pending hole (or make it the root), and loop on the
# self call's args, whose value fills the new hole
def Cg.out.trmc(+k: Nat, +owned: List<&2, Nat>, +rh: Nat, +dst: Nat, +args: List<&2, Cg.Arg>,
  oh: Cg.Out, ao: Cg.ArgsOut) -> Maybe<&2, Cg.Out>:
  match oh ao:
    case Cg.Out{sh, +mrh, +dph, +cfh, _, _, hnth} Cg.ArgsOut{sa, +rs, _, +mra, +dpa, +cfa, hnta}:
      +hole = Cg.r.hole(k)
      +mk = Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
        Mc.M.data.of(Mc.M.g(rh), Mc.M.c(Mc.I.nil()), Mc.M.c(1))),
        Mc.M.shl(Mc.M.fv(Mc.M.g(rh)), Mc.M.c(13))),
        Mc.M.g(rh), Mc.M.c(Mc.I.nil()))
      +step = Mc.M.do([
        mk,
        Mc.M.if(Mc.M.eq(Mc.M.g(hole), Mc.M.c(0)),
          Mc.M.set(Cg.r.root(k), Mc.M.g(dst)),
          Mc.M.st(3n, Mc.M.g(hole), Mc.M.g(dst))),
        Mc.M.set(hole, Mc.M.g(dst)),
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(rh), Mc.F.data())), Mc.M.set(Cg.r.bad(k), Mc.M.g(dst))),
        Cg.dec_list(owned),
        Cg.dec_params(k),
        Cg.assign_params(rs, 0n),
        Mc.M.set(Cg.r.loop(k), Mc.M.c(U32.or(1, U32.shln(Cg.args_q2mask(args, 0n, 0), 1n)))),
        Mc.M.set(Cg.r.cont(k), Mc.M.c(1))])
      +s = Cg.seq_if(cfh, k, sh, Cg.seq_if(cfa, k, sa, step))
      Some{Cg.Out{s, Cg.nat_max(Cg.nat_max(mrh, mra), 1n+dst), U32.max(dph, dpa), cfh || cfa, False{}, True{}, hnth || hnta}}

def Cg.out.join_succ(tail: Bool, +k: Nat, owned: List<&2, Nat>, +rn: Nat, +dst: Nat, on: Cg.Out) -> Maybe<&2, Cg.Out>:
  match on:
    case Cg.Out{ss, mrn, dpn, +cfn, _, _, hntn}:
      +ta = Cg.r.ta(k)
      +mk = Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())),
        Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295))),
        Mc.M.do([
          Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)),
          Mc.M.dec(rn)]),
        Mc.M.do([
          Mc.M.make(ta, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
            Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
            Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
          Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
            Mc.M.and(Mc.M.f(0n, Mc.M.g(ta)), Mc.M.c(Mc.F.data()))),
            Mc.M.shl(Mc.M.fv(Mc.M.g(ta)), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(ta))]))
      Cg.finish_val(tail, k, owned, dst,
        Cg.Out{Cg.seq_if(cfn, k, ss, mk), Cg.nat_max(mrn, 1n+dst), dpn, cfn, False{}, False{}, hntn})

def Cg.out.join_tup(
  tail: Bool, +k: Nat, +qv: U32, owned: List<&2, Nat>, +ra: Nat, +rb: Nat, +dst: Nat,
  oa: Cg.Out, ob: Cg.Out
) -> Maybe<&2, Cg.Out>:
  match oa ob:
    case Cg.Out{sa, +mra, +dpa, +cfa, _, _, hnta} Cg.Out{sb, mrb, dpb, +cfb, _, _, hntb}:
      +mk = Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(qv), Mc.M.c(Mc.F.value())),
        Mc.M.data.of(Mc.M.g(ra), Mc.M.g(rb), Mc.M.c(qv))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ra)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))),
        Mc.M.g(ra), Mc.M.g(rb))
      +s1 = Cg.seq_if(cfa, k, sa, sb)
      +s2 = Cg.seq_if(cfa || cfb, k, s1, mk)
      Cg.finish_val(tail, k, owned, dst,
        Cg.Out{s2, Cg.nat_max(Cg.nat_max(mra, mrb), 1n+dst), U32.max(dpa, dpb), cfa || cfb, False{}, False{}, hnta || hntb})

def Cg.args_out.cons(+k: Nat, +r: Nat, o1: Cg.Out, m2: Maybe<&2, Cg.ArgsOut>) -> Maybe<&2, Cg.ArgsOut>:
  match o1 m2:
    case Cg.Out{s1, +mr1, +dp1, +cf1, _, _, hnt1} Some{Cg.ArgsOut{s2, rs, nr2, mr2, dp2, cf2, hnt2}}:
      Some{Cg.ArgsOut{Cg.seq_if(cf1, k, s1, s2), Con{r, rs}, nr2, Cg.nat_max(mr1, mr2), U32.max(dp1, dp2), cf1 || cf2, hnt1 || hnt2}}
    case _ None{}:
      None{}

def Cg.args_out.then(+k: Nat, ao: Cg.ArgsOut, mo: Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match ao mo:
    case Cg.ArgsOut{sa, _, _, mra, dpa, +cfa, hnta} Some{Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}}:
      Some{Cg.Out{Cg.seq_if(cfa, k, sa, sb), Cg.nat_max(mra, mrb), U32.max(dpa, dpb), cfa || cfb, ueb, ulb, hnta || hntb}}
    case _ None{}:
      None{}

def Cg.out.seq_pair(+k: Nat, oh: Cg.Out, oa: Cg.Out) -> Maybe<&2, Cg.Out>:
  match oh oa:
    case Cg.Out{sh, mrh, dph, +cfh, _, _, hnth} Cg.Out{sa, mra, dpa, cfa, uea, ula, hnta}:
      Some{Cg.Out{Cg.seq_if(cfh, k, sh, sa), Cg.nat_max(mrh, mra), U32.max(dph, dpa), cfh || cfa, uea, ula, hnth || hnta}}

def Cg.out.seq_bounded(+k: Nat, oa: Cg.Out, ob: Cg.Out) -> Maybe<&2, Cg.Out>:
  match oa ob:
    case Cg.Out{sa, mra, dpa, +cfa, _, _, hnta} Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}:
      Mc.Img.maybe_if(Cg.Out, Bool.not(hnta),
        _ => Some{Cg.Out{Cg.seq_if(cfa, k, sa, sb), Cg.nat_max(mra, mrb), U32.max(dpa, dpb), cfa || cfb, ueb, ulb, hntb}},
        _ => None{})

# Unified fuel-decreasing expression & args compiler
# --------------------------------------------------

type Cg.ERes is Data:
  Cg.ERes.one{o: Maybe<&2, Cg.Out>}
  Cg.ERes.args{a: Maybe<&2, Cg.ArgsOut>}

def Cg.eres.out(r: Cg.ERes) -> Maybe<&2, Cg.Out>:
  match r:
    case Cg.ERes.one{o}:
      o
    case Cg.ERes.args{_}:
      None{}

def Cg.eres.args(r: Cg.ERes) -> Maybe<&2, Cg.ArgsOut>:
  match r:
    case Cg.ERes.args{a}:
      a
    case Cg.ERes.one{_}:
      None{}

type Cg.ETask is Data:
  Cg.ETask.expr{tail: Bool, e: Bk.Term, dst: Nat}
  Cg.ETask.args{args: List<&2, Cg.Arg>}

def Cg.ebr.live(live: Bool, on_t: Unit -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match live:
    case True{}:
      on_t(Unit{})
    case False{}:
      None{}

def Cg.ebr.maybe(-A: Data, m: Maybe<&2, A>, on_s: A -> Maybe<&2, Cg.Out>, on_n: Unit -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match m:
    case Some{x}:
      on_s(x)
    case None{}:
      on_n(Unit{})

def Cg.ebr.spine(
  sp: Cg.Spine, tail: Bool,
  on_ref: List<&2, Word(8n)> -> List<&2, Cg.Arg> -> Maybe<&2, Cg.Out>,
  on_gen: Bk.Term -> List<&2, Cg.Arg> -> Maybe<&2, Cg.Out>
) -> Maybe<&2, Cg.Out>:
  match sp tail:
    case Cg.Spine{Bk.Term.Ref{hk}, args} _:
      on_ref(hk, args)
    case Cg.Spine{head, args} _:
      on_gen(head, args)

def Cg.ebr.args_one(m1: Maybe<&2, Cg.Out>, on_s: Cg.Out -> Maybe<&2, Cg.ArgsOut>) -> Maybe<&2, Cg.ArgsOut>:
  match m1:
    case None{}:
      None{}
    case Some{o}:
      on_s(o)

def Cg.ebr.ref_args(
  +tail: Bool, +ctx: Cg.Ctx, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>,
  +args: List<&2, Cg.Arg>, +dst: Nat, ao: Cg.ArgsOut
) -> Maybe<&2, Cg.Out>:
  match ao:
    case Cg.ArgsOut{sa, +rs, +nr2, mra, dpa, +cfa, hnta}:
      Cg.args_out.then(Cg.ctx.arity(ctx), Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
        Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2))

def Cg.ebr.gen_args(
  tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rh: Nat, +args: List<&2, Cg.Arg>, +dst: Nat, ao: Cg.ArgsOut
) -> Maybe<&2, Cg.Out>:
  match tail ao:
    case True{} Cg.ArgsOut{sa, +rs, +nr2, mra, dpa, +cfa, hnta}:
      +s = Mc.M.do([
        Mc.M.set(dst, Mc.M.g(rh)),
        Cg.build_apps_regs(args, rs, dst),
        Cg.ret_eval(k, owned, dst)])
      Cg.args_out.then(k, Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
        Some{Cg.Out{s, Cg.nat_max(nr2, 1n+dst), 0, False{}, True{}, False{}, False{}}})
    case False{} Cg.ArgsOut{sa, +rs, +nr2, mra, dpa, +cfa, hnta}:
      +s = Mc.M.do([
        Mc.M.set(dst, Mc.M.g(rh)),
        Cg.build_apps_regs(args, rs, dst),
        Cg.eval_into(k, owned, dst)])
      Cg.args_out.then(k, Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
        Some{Cg.Out{s, Cg.nat_max(nr2, 1n+dst), 0, True{}, False{}, False{}, True{}}})

def Cg.tbr.con_parts(cp: Cg.ConParts, f: Bk.Term -> Bk.Term -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match cp:
    case Cg.ConParts{h, t}:
      f(h, t)

# PROTOTYPE: where a closed subterm's cells are in the image
# -----------------------------------------------------------
#
# The image cells of a term depend only on the term (Img.go), so the cells of
# any occurrence of an equal closed subterm in the def's body are its cells.

def Cg.ctx.body(ctx: Cg.Ctx) -> Bk.Term:
  match ctx:
    case Cg.Ctx{_, _, _, _, _, _, _, _, _, _, _, b}:
      b

def Cg.ctx.at(ctx: Cg.Ctx) -> U32:
  match ctx:
    case Cg.Ctx{_, at, _, _, _, _, _, _, _, _, _, _}:
      at

# a and more(), more only when a holds
def Cg.band(a: Bool, more: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      more(Unit{})
    case False{}:
      False{}

def Cg.qeq(a: Bk.Quan, b: Bk.Quan) -> Bool:
  match a b:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      True{}
    case _ _:
      False{}

def Cg.names_eq(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      Cg.band(Sd.Name.is_eq(x, y), _ => Cg.names_eq(xs, ys))
    case _ _:
      False{}

# a Bool equality of terms that stops at the first difference
def Cg.teq(a: Bk.Term, b: Bk.Term) -> Bool:
  match a b:
    case Bk.Term.Var{i} Bk.Term.Var{j}:
      Nat.is_eq(i, j)
    case Bk.Term.Ref{x} Bk.Term.Ref{y}:
      Sd.Name.is_eq(x, y)
    case Bk.Term.Ann{x1, y1} Bk.Term.Ann{x2, y2}:
      Cg.band(Cg.teq(x1, x2), _ => Cg.teq(y1, y2))
    case Bk.Term.Let{q1, v1, f1} Bk.Term.Let{q2, v2, f2}:
      Cg.band(Cg.qeq(q1, q2), _ => Cg.band(Cg.teq(v1, v2), _ => Cg.teq(f1, f2)))
    case Bk.Term.Typ{x1} Bk.Term.Typ{x2}:
      Cg.teq(x1, x2)
    case Bk.Term.Min{x1, y1} Bk.Term.Min{x2, y2}:
      Cg.band(Cg.teq(x1, x2), _ => Cg.teq(y1, y2))
    case Bk.Term.All{q1, x1, y1} Bk.Term.All{q2, x2, y2}:
      Cg.band(Cg.qeq(q1, q2), _ => Cg.band(Cg.teq(x1, x2), _ => Cg.teq(y1, y2)))
    case Bk.Term.Lam{q1, f1} Bk.Term.Lam{q2, f2}:
      Cg.band(Cg.qeq(q1, q2), _ => Cg.teq(f1, f2))
    case Bk.Term.App{q1, f1, x1} Bk.Term.App{q2, f2, x2}:
      Cg.band(Cg.qeq(q1, q2), _ => Cg.band(Cg.teq(f1, f2), _ => Cg.teq(x1, x2)))
    case Bk.Term.Sig{q1, x1, y1} Bk.Term.Sig{q2, x2, y2}:
      Cg.band(Cg.qeq(q1, q2), _ => Cg.band(Cg.teq(x1, x2), _ => Cg.teq(y1, y2)))
    case Bk.Term.Tup{q1, x1, y1} Bk.Term.Tup{q2, x2, y2}:
      Cg.band(Cg.qeq(q1, q2), _ => Cg.band(Cg.teq(x1, x2), _ => Cg.teq(y1, y2)))
    case Bk.Term.Prj{h1} Bk.Term.Prj{h2}:
      Cg.teq(h1, h2)
    case Bk.Term.Enu{k1} Bk.Term.Enu{k2}:
      Cg.names_eq(k1, k2)
    case Bk.Term.Lab{x} Bk.Term.Lab{y}:
      Sd.Name.is_eq(x, y)
    case Bk.Term.Mat{k1, h1, m1} Bk.Term.Mat{k2, h2, m2}:
      Cg.band(Sd.Name.is_eq(k1, k2), _ => Cg.band(Cg.teq(h1, h2), _ => Cg.teq(m1, m2)))
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      True{}
    case Bk.Term.Eql{x1, y1, z1} Bk.Term.Eql{x2, y2, z2}:
      Cg.band(Cg.teq(x1, x2), _ => Cg.band(Cg.teq(y1, y2), _ => Cg.teq(z1, z2)))
    case Bk.Term.Rfl{} Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Rwt{x1, y1, z1} Bk.Term.Rwt{x2, y2, z2}:
      Cg.band(Cg.teq(x1, x2), _ => Cg.band(Cg.teq(y1, y2), _ => Cg.teq(z1, z2)))
    case _ _:
      False{}

# whether t has no free variable at or above d
def Cg.closed(t: Bk.Term, +d: Nat) -> Bool:
  match t:
    case Bk.Term.Var{i}:
      Nat.is_lt(i, d)
    case Bk.Term.Ref{_}:
      True{}
    case Bk.Term.Ann{x, y}:
      Cg.band(Cg.closed(x, d), _ => Cg.closed(y, d))
    case Bk.Term.Let{_, v, f}:
      Cg.band(Cg.closed(v, d), _ => Cg.closed(f, 1n+d))
    case Bk.Term.Typ{x}:
      Cg.closed(x, d)
    case Bk.Term.Min{x, y}:
      Cg.band(Cg.closed(x, d), _ => Cg.closed(y, d))
    case Bk.Term.All{_, x, y}:
      Cg.band(Cg.closed(x, d), _ => Cg.closed(y, 1n+d))
    case Bk.Term.Lam{_, f}:
      Cg.closed(f, 1n+d)
    case Bk.Term.App{_, f, x}:
      Cg.band(Cg.closed(f, d), _ => Cg.closed(x, d))
    case Bk.Term.Sig{_, x, y}:
      Cg.band(Cg.closed(x, d), _ => Cg.closed(y, 1n+d))
    case Bk.Term.Tup{_, x, y}:
      Cg.band(Cg.closed(x, d), _ => Cg.closed(y, d))
    case Bk.Term.Prj{h}:
      Cg.closed(h, d)
    case Bk.Term.Mat{_, h, m}:
      Cg.band(Cg.closed(h, d), _ => Cg.closed(m, d))
    case Bk.Term.Eql{x, y, z}:
      Cg.band(Cg.closed(x, d), _ => Cg.band(Cg.closed(y, d), _ => Cg.closed(z, d)))
    case Bk.Term.Rwt{x, y, z}:
      Cg.band(Cg.closed(x, d), _ => Cg.band(Cg.closed(y, 2n+d), _ => Cg.closed(z, d)))
    case _:
      True{}

# a search's outcome: the found cell (0 for none), else the cells it passed
type Cg.IF is Data:
  Cg.IF{found: U32, size: U32}

def Cg.isz.fold(m: Maybe<&2, Cr.Cir.Cell>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

# a folded Tup is one cell; else more
def Cg.ifind.tup(folded: Bool, +p: U32, more: Unit -> Cg.IF) -> Cg.IF:
  match folded:
    case True{}:
      Cg.IF{0, 1}
    case False{}:
      more(Unit{})

def Cg.ifind.after.of(found: Bool, +f: U32, +sz: U32, more: U32 -> Cg.IF) -> Cg.IF:
  match found:
    case True{}:
      Cg.IF{f, sz}
    case False{}:
      more(sz)

def Cg.ifind.after(r: Cg.IF, more: U32 -> Cg.IF) -> Cg.IF:
  match r:
    case Cg.IF{+f, +sz}:
      Cg.ifind.after.of(U32.is_ne(f, 0), f, sz, more)

def Cg.ifind.hit(eq: Bool, +p: U32, more: Unit -> Cg.IF) -> Cg.IF:
  match eq:
    case True{}:
      Cg.IF{p, 0}
    case False{}:
      more(Unit{})

# the cells of g in the term t whose first cell is p: a node, then its parts;
# a Mat, Eql or Rwt has a pair cell after its node (Mat) or its first part
def Cg.ifind(+g: Bk.Term, +t: Bk.Term, +p: U32) -> Cg.IF:
  match t:
    case Bk.Term.Ann{+x, +y}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), +sa =>
        Cg.ifind.after(Cg.ifind(g, y, U32.add(U32.add(p, 1), sa)), sb => Cg.IF{0, U32.add(U32.add(1, sa), sb)})))
    case Bk.Term.Let{_, +x, +y}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), +sa =>
        Cg.ifind.after(Cg.ifind(g, y, U32.add(U32.add(p, 1), sa)), sb => Cg.IF{0, U32.add(U32.add(1, sa), sb)})))
    case Bk.Term.Typ{+x}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), sa => Cg.IF{0, U32.add(1, sa)}))
    case Bk.Term.Min{+x, +y}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), +sa =>
        Cg.ifind.after(Cg.ifind(g, y, U32.add(U32.add(p, 1), sa)), sb => Cg.IF{0, U32.add(U32.add(1, sa), sb)})))
    case Bk.Term.All{_, +x, +y}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), +sa =>
        Cg.ifind.after(Cg.ifind(g, y, U32.add(U32.add(p, 1), sa)), sb => Cg.IF{0, U32.add(U32.add(1, sa), sb)})))
    case Bk.Term.Lam{_, +x}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), sa => Cg.IF{0, U32.add(1, sa)}))
    case Bk.Term.App{_, +x, +y}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), +sa =>
        Cg.ifind.after(Cg.ifind(g, y, U32.add(U32.add(p, 1), sa)), sb => Cg.IF{0, U32.add(U32.add(1, sa), sb)})))
    case Bk.Term.Sig{_, +x, +y}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), +sa =>
        Cg.ifind.after(Cg.ifind(g, y, U32.add(U32.add(p, 1), sa)), sb => Cg.IF{0, U32.add(U32.add(1, sa), sb)})))
    case Bk.Term.Tup{_, +x, +y}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ =>
        Cg.ifind.tup(Cg.isz.fold(Mc.Img.fold(t)), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), +sa =>
          Cg.ifind.after(Cg.ifind(g, y, U32.add(U32.add(p, 1), sa)), sb => Cg.IF{0, U32.add(U32.add(1, sa), sb)}))))
    case Bk.Term.Prj{+x}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), sa => Cg.IF{0, U32.add(1, sa)}))
    case Bk.Term.Mat{_, +x, +y}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 2)), +sa =>
        Cg.ifind.after(Cg.ifind(g, y, U32.add(U32.add(p, 2), sa)), sb => Cg.IF{0, U32.add(U32.add(2, sa), sb)})))
    case Bk.Term.Eql{+x, +y, +z}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), +sa =>
        Cg.ifind.after(Cg.ifind(g, y, U32.add(U32.add(p, 2), sa)), +sb =>
          Cg.ifind.after(Cg.ifind(g, z, U32.add(U32.add(U32.add(p, 2), sa), sb)), sc =>
            Cg.IF{0, U32.add(U32.add(U32.add(2, sa), sb), sc)}))))
    case Bk.Term.Rwt{+x, +y, +z}:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.ifind.after(Cg.ifind(g, x, U32.add(p, 1)), +sa =>
        Cg.ifind.after(Cg.ifind(g, y, U32.add(U32.add(p, 2), sa)), +sb =>
          Cg.ifind.after(Cg.ifind(g, z, U32.add(U32.add(U32.add(p, 2), sa), sb)), sc =>
            Cg.IF{0, U32.add(U32.add(U32.add(2, sa), sb), sc)}))))
    case _:
      Cg.ifind.hit(Cg.teq(g, t), p, _ => Cg.IF{0, 1})

def Cg.IF.found(r: Cg.IF) -> U32:
  match r:
    case Cg.IF{f, _}:
      f

def Cg.img.cell.if(closed: Bool, +ctx: Cg.Ctx, +t: Bk.Term) -> U32:
  match closed:
    case True{}:
      Cg.IF.found(Cg.ifind(t, Cg.ctx.body(ctx), Cg.ctx.at(ctx)))
    case False{}:
      0

def Cg.img.cell(+ctx: Cg.Ctx, +t: Bk.Term) -> U32:
  Cg.img.cell.if(Cg.closed(t, 0n), ctx, t)

def Cg.expr.q0_arg(
  t: Bk.Term, +ctx: Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +r: Nat, +nr1: Nat
) -> Maybe<&2, Cg.Out>:
  match t:
    case Bk.Term.Var{i}:
      Cg.expr.var(Cg.env.get(env, i), False{}, Cg.ctx.arity(ctx), owned, r, nr1)
    case Bk.Term.Ref{+rk}:
      +rat = Mc.Img.trie.find(Cg.ctx.ref_cells(ctx), rk)
      Mc.Img.maybe_if(Cg.Out, U32.is_ne(rat, 0),
        _ => Some{Cg.Out{Mc.M.set(r, Mc.M.c(rat)), Cg.nat_max(nr1, 1n+r), 0, False{}, False{}, False{}, False{}}},
        _ => None{})
    case other:
      +pos = Cg.img.cell(ctx, other)
      Mc.Img.maybe_if(Cg.Out, U32.is_ne(pos, 0),
        _ => Some{Cg.Out{Mc.M.set(r, Mc.M.c(pos)), Cg.nat_max(nr1, 1n+r), 0, False{}, False{}, False{}, False{}}},
        _ => None{})

def Cg.expr(
  +fuel: Nat, +ctx: Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +task: Cg.ETask
) -> Cg.ERes:
  match fuel task:
    case 0n Cg.ETask.expr{_, _, _}:
      Cg.ERes.one{None{}}
    case 0n Cg.ETask.args{_}:
      Cg.ERes.args{None{}}
    case 1n+f Cg.ETask.args{Nil{}}:
      Cg.ERes.args{Some{Cg.ArgsOut{Mc.M.nop(), Nil{}, nr, nr, 0, False{}, False{}}}}
    case 1n+f Cg.ETask.args{Con{Cg.Arg{Bk.Quan.Q0{}, t}, rest}}:
      +r = nr
      Cg.ERes.args{Cg.ebr.args_one(
        Cg.expr.q0_arg(t, ctx, env, owned, r, 1n+nr),
        o1 => Cg.args_out.cons(Cg.ctx.arity(ctx), r, o1,
          Cg.eres.args(Cg.expr(f, ctx, env, Con{r, owned}, 1n+nr, Cg.ETask.args{rest}))))}
    case 1n+f Cg.ETask.args{Con{Cg.Arg{_, t}, rest}}:
      +r = nr
      Cg.ERes.args{Cg.ebr.args_one(
        Cg.eres.out(Cg.expr(f, ctx, env, owned, 1n+nr, Cg.ETask.expr{False{}, t, r})),
        o1 => Cg.args_out.cons(Cg.ctx.arity(ctx), r, o1,
          Cg.eres.args(Cg.expr(f, ctx, env, Con{r, owned}, 1n+nr, Cg.ETask.args{rest}))))}
    case 1n+f Cg.ETask.expr{+tail, Bk.Term.Var{i}, +dst}:
      Cg.ERes.one{Cg.expr.var(Cg.env.get(env, i), tail, Cg.ctx.arity(ctx), owned, dst, nr)}
    case 1n+f Cg.ETask.expr{+tail, Bk.Term.Lab{+lk}, +dst}:
      +lid = Mc.Img.trie.find(Cg.ctx.ids(ctx), lk)
      +s = Bool.pick(Cr.Cir.Stmt, U32.is_le(lid, 16),
        Mc.M.set(dst, Mc.M.c(Mc.I.lab(lid))),
        Mc.M.make(dst, Mc.M.c(525), Mc.M.c(lid), Mc.M.c(0)))
      Cg.ERes.one{Cg.finish_val(tail, Cg.ctx.arity(ctx), owned, dst,
        Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})}
    case 1n+f Cg.ETask.expr{+tail, Bk.Term.Ref{+rk}, +dst}:
      +cat = Mc.Img.trie.find(Cg.ctx.consts(ctx), rk)
      Cg.ERes.one{Cg.expr.ref.const(U32.is_ge(cat, 2), U32.is_eq(cat, 1), cat, tail, ctx, owned, rk, dst, nr)}
    case 1n+f Cg.ETask.expr{+tail, Bk.Term.Rfl{}, +dst}:
      +s = Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0))
      Cg.ERes.one{Cg.finish_val(tail, Cg.ctx.arity(ctx), owned, dst,
        Cg.Out{s, Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})}
    case 1n+f Cg.ETask.expr{+tail, Bk.Term.Ann{x, _}, +dst}:
      Cg.expr(f, ctx, env, owned, nr, Cg.ETask.expr{tail, x, dst})
    case 1n+f Cg.ETask.expr{+tail, Bk.Term.Let{+q, +v, +body}, +dst}:
      +rv = nr
      Cg.ERes.one{Cg.ebr.live(El.Quan.live(q), _ =>
        Cg.bind_out(Cg.eres.out(Cg.expr(f, ctx, env, owned, 1n+nr, Cg.ETask.expr{False{}, v, rv})), ov =>
          Cg.bind_out(Cg.eres.out(Cg.expr(f, ctx, Con{rv, env}, Con{rv, owned}, 1n+nr, Cg.ETask.expr{tail, body, dst})), ob =>
            Cg.out.join_let(tail, Cg.ctx.arity(ctx), q, rv, owned, ov, ob))))}
    case 1n+f Cg.ETask.expr{+tail, Bk.Term.Tup{+q, +a, +b}, +dst}:
      +k = Cg.ctx.arity(ctx)
      +e : Bk.Term = Bk.Term.Tup{q, a, b}
      Cg.ERes.one{Cg.ebr.maybe(Cr.Cir.Cell, Mc.Img.fold(e),
        cell => Cg.expr_fold(tail, k, owned, dst, nr, cell),
        _ => Cg.ebr.maybe(U32, Cg.static_singleton(e),
          sc => Cg.finish_val(tail, k, owned, dst,
            Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
          _ => Cg.ebr.maybe(Cg.ConParts, Cg.as_con(e),
            cp => Cg.tbr.con_parts(cp, +ch => +ct =>
              +rh = nr
              +rt : Nat = 1n+nr
              Cg.ebr.maybe(List<&2, Cg.Arg>, Cg.trmc.args(tail, ctx, ct),
                +targs =>
                  Cg.bind_out(Cg.eres.out(Cg.expr(f, ctx, env, owned, 1n+nr, Cg.ETask.expr{False{}, ch, rh})), oh =>
                    Cg.bind_args(Cg.eres.args(Cg.expr(f, ctx, env, Con{rh, owned}, 1n+nr, Cg.ETask.args{targs})), ao =>
                      Cg.out.trmc(k, owned, rh, dst, targs, oh, ao))),
                _ =>
                  Cg.bind_out(Cg.eres.out(Cg.expr(f, ctx, env, owned, 2n+nr, Cg.ETask.expr{False{}, ch, rh})), oh =>
                    Cg.bind_out(Cg.eres.out(Cg.expr(f, ctx, env, Con{rh, owned}, 2n+nr, Cg.ETask.expr{False{}, ct, rt})), ot =>
                      Cg.out.join_con(tail, k, owned, rh, rt, dst, oh, ot))))),
            _ => Cg.ebr.maybe(Bk.Term, Cg.as_succ(e),
              sn =>
                +rn = nr
                Cg.bind_out(Cg.eres.out(Cg.expr(f, ctx, env, owned, 1n+nr, Cg.ETask.expr{False{}, sn, rn})), on =>
                  Cg.out.join_succ(tail, k, owned, rn, dst, on)),
              _ => Cg.ebr.live(El.Quan.live(q), _ =>
                +ra = nr
                +rb : Nat = 1n+nr
                Cg.bind_out(Cg.eres.out(Cg.expr(f, ctx, env, owned, 2n+nr, Cg.ETask.expr{False{}, a, ra})), oa =>
                  Cg.bind_out(Cg.eres.out(Cg.expr(f, ctx, env, Con{ra, owned}, 2n+nr, Cg.ETask.expr{False{}, b, rb})), ob =>
                    Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, ra, rb, dst, oa, ob))))))))}
    case 1n+f Cg.ETask.expr{+tail, Bk.Term.App{aq, af, ax}, +dst}:
      +k = Cg.ctx.arity(ctx)
      Cg.ERes.one{Cg.ebr.spine(Cg.spine(Bk.Term.App{aq, af, ax}), tail,
        hk => +args =>
          Cg.bind_args(Cg.eres.args(Cg.expr(f, ctx, env, owned, nr, Cg.ETask.args{args})),
            ao => Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao)),
        head => +args =>
          +rh = nr
          Cg.bind_out(Cg.eres.out(Cg.expr(f, ctx, env, owned, 1n+nr, Cg.ETask.expr{False{}, head, rh})), oh =>
            Cg.bind_out(Cg.bind_args(Cg.eres.args(Cg.expr(f, ctx, env, Con{rh, owned}, 1n+nr, Cg.ETask.args{args})),
              ao => Cg.ebr.gen_args(tail, k, owned, rh, args, dst, ao)), oa =>
              Cg.out.seq_pair(k, oh, oa))))}
    case 1n+f Cg.ETask.expr{_, _, _}:
      Cg.ERes.one{None{}}

# Case-tree pattern-match helpers
# -------------------------------

def Cg.strip_units(n: Nat, t: Bk.Term) -> Maybe<&2, Bk.Term>:
  match n:
    case 0n:
      Some{t}
    case 1n+p:
      match t:
        case Bk.Term.Mat{k, h, Bk.Term.Efq{}}:
          Mc.Img.maybe_if(Bk.Term, Sd.Name.is_eq(k, Pg.Program.name.unit()), _ => Cg.strip_units(p, h), _ => None{})
        case _:
          None{}

def Cg.nat_find_mat(t: Bk.Term, +name: List<&2, Word(8n)>) -> Maybe<&2, Bk.Term>:
  match t:
    case Bk.Term.Mat{k, h, m}:
      Mc.Img.maybe_if(Bk.Term, Sd.Name.is_eq(k, name), _ => Some{h}, _ => Cg.nat_find_mat(m, name))
    case _:
      None{}

def Cg.nat_is_only(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Mat{+k, _, m}:
      (Sd.Name.is_eq(k, Mc.Img.name.zero()) || Sd.Name.is_eq(k, Mc.Img.name.succ())) && Cg.nat_is_only(m)
    case Bk.Term.Efq{}:
      True{}
    case _:
      False{}

def Cg.peel_nat.done(depth: Nat, acc: List<&2, Bk.Term>, t: Bk.Term) -> Maybe<&2, Cg.NatMatch>:
  match depth:
    case 0n:
      None{}
    case 1n+p:
      Some{Cg.NatMatch{List.reverse(&2, Bk.Term, acc), t, U32.from_nat(1n+p)}}

def Cg.peel_nat.step(
  ok: Bool, +body: Bk.Term, +depth: Nat, acc: List<&2, Bk.Term>,
  mz: Maybe<&2, Bk.Term>, ms: Maybe<&2, Bk.Term>,
  cont: Bk.Term -> Nat -> List<&2, Bk.Term> -> Maybe<&2, Cg.NatMatch>
) -> Maybe<&2, Cg.NatMatch>:
  match ok mz ms:
    case False{} _ _:
      Cg.peel_nat.done(depth, acc, Bk.Term.Prj{body})
    case True{} Some{hz} Some{Bk.Term.Prj{next}}:
      Maybe.bind(&2, Bk.Term, Cg.NatMatch, Cg.strip_units(1n+depth, hz),
        arm => cont(next, 1n+depth, Con{arm, acc}))
    case _ _ _:
      None{}

def Cg.peel_nat(lim: Nat, t: Bk.Term, +depth: Nat, acc: List<&2, Bk.Term>) -> Maybe<&2, Cg.NatMatch>:
  match lim t:
    case 0n _:
      Some{Cg.NatMatch{List.reverse(&2, Bk.Term, acc), t, U32.from_nat(depth)}}
    case 1n+p Bk.Term.Prj{+body}:
      Cg.peel_nat.step(Cg.nat_is_only(body), body, depth, acc,
        Cg.nat_find_mat(body, Mc.Img.name.zero()), Cg.nat_find_mat(body, Mc.Img.name.succ()),
        nx => dp => ac => Cg.peel_nat(p, nx, dp, ac))
    case _ other:
      Cg.peel_nat.done(depth, acc, other)

def Cg.push_units(n: Nat, xs: List<&2, Cg.Scrut>) -> List<&2, Cg.Scrut>:
  match n:
    case 0n:
      xs
    case 1n+p:
      Con{Cg.Scrut.unit{}, Cg.push_units(p, xs)}

def Cg.mats.cons(id: U32, h: Bk.Term, r: Cg.Mats) -> Cg.Mats:
  match r:
    case Cg.Mats{arms, miss}:
      Cg.Mats{Con{Cg.MatArm{id, h}, arms}, miss}

def Cg.collect_mats(t: Bk.Term, +ids: Mc.Img.Trie) -> Cg.Mats:
  match t:
    case Bk.Term.Mat{k, h, m}:
      Cg.mats.cons(Mc.Img.trie.find(ids, k), h, Cg.collect_mats(m, ids))
    case other:
      Cg.Mats{Nil{}, other}

def Cg.find_arm(arms: List<&2, Cg.MatArm>, +id: U32) -> Maybe<&2, Bk.Term>:
  match arms:
    case Nil{}:
      None{}
    case Con{Cg.MatArm{ai, body}, rest}:
      Mc.Img.maybe_if(Bk.Term, U32.is_eq(ai, id), _ => Some{body}, _ => Cg.find_arm(rest, id))

# Unified fuel-decreasing case-tree compiler
# ------------------------------------------

type Cg.TRes is Data:
  Cg.TRes.one{o: Maybe<&2, Cg.Out>}
  Cg.TRes.arms{a: Maybe<&2, Cg.ArmsOut>}

def Cg.tres.out(r: Cg.TRes) -> Maybe<&2, Cg.Out>:
  match r:
    case Cg.TRes.one{o}:
      o
    case Cg.TRes.arms{_}:
      None{}

def Cg.tres.arms(r: Cg.TRes) -> Maybe<&2, Cg.ArmsOut>:
  match r:
    case Cg.TRes.arms{a}:
      a
    case Cg.TRes.one{_}:
      None{}

type Cg.TTask is Data:
  Cg.TTask.tree{t: Bk.Term}
  Cg.TTask.nat_arms{arms: List<&2, Bk.Term>}
  Cg.TTask.mat_chain{rlab: Nat, rpay: Nat, rlid: Nat, skip: U32, arms: List<&2, Cg.MatArm>, miss: Bk.Term}
  Cg.TTask.bind{q: Bk.Quan, s: Cg.Scrut, body: Bk.Term}
  Cg.TTask.prj{s: Cg.Scrut, body: Bk.Term}

def Cg.arms_out.cons(m1: Maybe<&2, Cg.Out>, m2: Maybe<&2, Cg.ArmsOut>) -> Maybe<&2, Cg.ArmsOut>:
  match m1 m2:
    case Some{Cg.Out{s1, mr1, dp1, cf1, ue1, ul1, hnt1}} Some{Cg.ArmsOut{ss, mr2, dp2, cf2, ue2, ul2, hnt2}}:
      Some{Cg.ArmsOut{Con{s1, ss}, Cg.nat_max(mr1, mr2), U32.max(dp1, dp2), cf1 || cf2, ue1 || ue2, ul1 || ul2, hnt1 || hnt2}}
    case _ _:
      None{}

def Cg.bind_arms(m: Maybe<&2, Cg.ArmsOut>, f: Cg.ArmsOut -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match m:
    case None{}:
      None{}
    case Some{a}:
      f(a)

def Cg.out.if_eq(+rlid: Nat, +aid: U32, oh: Cg.Out, om: Cg.Out) -> Maybe<&2, Cg.Out>:
  match oh om:
    case Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth} Cg.Out{sm, mrm, dpm, cfm, uem, ulm, hntm}:
      Some{Cg.Out{Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm),
        Cg.nat_max(mrh, mrm), U32.max(dph, dpm), cfh || cfm, ueh || uem, ulh || ulm, hnth || hntm}}

def Cg.out.if_tag(+r: Nat, +tg: U32, o1: Cg.Out, o2: Cg.Out) -> Maybe<&2, Cg.Out>:
  match o1 o2:
    case Cg.Out{s1, mr1, dp1, _, ue1, ul1, hnt1} Cg.Out{s2, mr2, dp2, _, ue2, ul2, hnt2}:
      Some{Cg.Out{Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), s1, s2),
        Cg.nat_max(mr1, mr2), U32.max(dp1, dp2), True{}, ue1 || ue2, ul1 || ul2, hnt1 || hnt2}}

def Cg.out.nat_sw(+ctx: Cg.Ctx, owned: List<&2, Nat>, +r: Nat, ao: Cg.ArmsOut, or: Cg.Out) -> Maybe<&2, Cg.Out>:
  match ao or:
    case Cg.ArmsOut{arm_ss, mra, dpa, _, uea, ula, hnta} Cg.Out{sr, mrr, dpr, _, uer, ulr, hntr}:
      +sw = Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.nat())),
        Mc.M.switch(Mc.M.f(2n, Mc.M.g(r)), arm_ss, sr),
        Cg.bail(ctx, owned))
      Some{Cg.Out{sw, Cg.nat_max(mra, mrr), U32.max(dpa, dpr), True{}, uea || uer, ula || ulr, hnta || hntr}}

def Cg.out.tup_mat(+ctx: Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +rlab: Nat, +rpay: Nat, +rlid: Nat, +nr: Nat, otup: Cg.Out) -> Cg.Out:
  match otup:
    case Cg.Out{stup, mrt, dpt, _, uet, ult, hntt}:
      +b = Cg.bail(ctx, owned)
      +s_tup = Mc.M.if(Mc.M.pair(r),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())),
          Mc.M.do([
            Mc.M.set(rlab, Mc.M.f(2n, Mc.M.g(r))),
            Mc.M.set(rpay, Mc.M.f(3n, Mc.M.g(r))),
            Mc.M.set(rlid, Mc.M.f(2n, Mc.M.g(rlab))),
            stup]),
          b),
        b)
      Cg.Out{s_tup, Cg.nat_max(mrt, 3n+nr), dpt, True{}, uet, ult, hntt}

def Cg.out.con_wrap(+r: Nat, +rh: Nat, +rt: Nat, +nr: Nat, o: Cg.Out) -> Cg.Out:
  match o:
    case Cg.Out{s, mr, dp, cf, ue, ul, hnt}:
      Cg.Out{Mc.M.do([Mc.M.set(rh, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(rt, Mc.M.f(3n, Mc.M.g(r))), s]),
        Cg.nat_max(mr, 2n+nr), dp, cf, ue, ul, hnt}

def Cg.out.word_wrap(+r: Nat, +rbit: Nat, +nr: Nat, on: Cg.Out, oc: Cg.Out) -> Maybe<&2, Cg.Out>:
  match on oc:
    case Cg.Out{sn, mrn, dpn, cfn, uen, uln, hntn} Cg.Out{sc, mrc, dpc, cfc, uec, ulc, hntc}:
      +sb = Mc.M.do([
        Mc.M.set(rbit, Mc.M.pick(Mc.M.and(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        sc])
      Some{Cg.Out{Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(0)), sn, sb),
        Cg.nat_max(mrn, Cg.nat_max(mrc, 1n+nr)), U32.max(dpn, dpc), cfn || cfc, uen || uec, uln || ulc, hntn || hntc}}

def Cg.out.plain_prj(+ctx: Cg.Ctx, owned: List<&2, Nat>, +r: Nat, +ra: Nat, +rb: Nat, +nr: Nat, ob: Cg.Out) -> Maybe<&2, Cg.Out>:
  match ob:
    case Cg.Out{sb, mrb, dpb, _, ueb, ulb, hntb}:
      +s = Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.tup())), Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0))),
        Mc.M.do([Mc.M.set(ra, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(rb, Mc.M.f(3n, Mc.M.g(r))), sb]),
        Cg.bail(ctx, owned))
      Some{Cg.Out{s, Cg.nat_max(mrb, 2n+nr), dpb, True{}, ueb, ulb, hntb}}

def Cg.out.bind_cell(+k: Nat, +q: Bk.Quan, +r: Nat, owned: List<&2, Nat>, o: Cg.Out) -> Maybe<&2, Cg.Out>:
  match o:
    case Cg.Out{+sb, mrb, dpb, cfb, ueb, ulb, hntb}:
      +need_d = U32.is_eq(Mc.Img.quan(q), 2)
      +st = Bool.pick(Cr.Cir.Stmt, need_d,
        Mc.M.if(Mc.M.flag(Mc.M.g(r), Mc.F.data()), sb, Cg.stuck(k, owned)),
        sb)
      Some{Cg.Out{st, mrb, dpb, cfb || need_d, ueb, ulb, hntb}}

def Cg.out.bind_nat(+k: Nat, +r: Nat, +sub: U32, +rn: Nat, +nr: Nat, o: Cg.Out) -> Maybe<&2, Cg.Out>:
  match o:
    case Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}:
      +ta = Cg.r.ta(k)
      +mk = Mc.M.do([
        Mc.M.set(ta, Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sub))),
        Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)),
          Mc.M.set(rn, Mc.M.c(Mc.I.zero())),
          Mc.M.make(rn, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))),
        sb])
      Some{Cg.Out{mk, Cg.nat_max(mrb, 1n+nr), dpb, cfb, ueb, ulb, hntb}}

def Cg.out.bind_unit(+ru: Nat, +nr: Nat, o: Cg.Out) -> Maybe<&2, Cg.Out>:
  match o:
    case Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}:
      Some{Cg.Out{Cr.Cir.Stmt.seq{Mc.M.set(ru, Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb},
        Cg.nat_max(mrb, 1n+nr), dpb, cfb, ueb, ulb, hntb}}

def Cg.out.bind_con_tail(+k: Nat, +q: Bk.Quan, owned: List<&2, Nat>, +rt: Nat, +rn: Nat, +nr: Nat, o: Cg.Out) -> Maybe<&2, Cg.Out>:
  match o:
    case Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}:
      +need_d = U32.is_eq(Mc.Img.quan(q), 2)
      +mk = Mc.M.do([
        Mc.M.inc(rt),
        Mc.M.make(rn, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(rt)), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(rt)), Mc.M.c(13))), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
        sb])
      +st = Bool.pick(Cr.Cir.Stmt, need_d,
        Mc.M.if(Mc.M.flag(Mc.M.g(rt), Mc.F.data()), mk, Cg.stuck(k, owned)),
        mk)
      Some{Cg.Out{st, Cg.nat_max(mrb, 1n+nr), dpb, cfb || need_d, ueb, ulb, hntb}}

def Cg.out.bind_word(+k: Nat, +r: Nat, +sh: U32, +rn: Nat, +nr: Nat, o: Cg.Out) -> Maybe<&2, Cg.Out>:
  match o:
    case Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}:
      +ta = Cg.r.ta(k)
      +tb = Cg.r.tb(k)
      +mk = Mc.M.do([
        Mc.M.set(ta, Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sh))),
        Mc.M.set(tb, Mc.M.shr(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(sh))),
        Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(rn, Mc.M.c(Mc.I.wnil())),
          Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(8)), Mc.M.set(rn, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb))),
            Mc.M.make(rn, Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb)))),
        sb])
      Some{Cg.Out{mk, Cg.nat_max(mrb, 1n+nr), dpb, cfb, ueb, ulb, hntb}}

def Cg.out.mat_cell(+ctx: Cg.Ctx, owned: List<&2, Nat>, +r: Nat, +mid: U32, oh: Cg.Out, om: Cg.Out) -> Maybe<&2, Cg.Out>:
  match oh om:
    case Cg.Out{sh, mrh, dph, _, ueh, ulh, hnth} Cg.Out{sm, mrm, dpm, _, uem, ulm, hntm}:
      +s = Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.lab())),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(mid)), sh, sm),
        Cg.bail(ctx, owned))
      Some{Cg.Out{s, Cg.nat_max(mrh, mrm), U32.max(dph, dpm), True{}, ueh || uem, ulh || ulm, hnth || hntm}}

def Cg.tbr.bool(b: Bool, on_t: Unit -> Maybe<&2, Cg.Out>, on_f: Unit -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match b:
    case True{}:
      on_t(Unit{})
    case False{}:
      on_f(Unit{})

def Cg.tbr.nat(m: Maybe<&2, Cg.NatMatch>, on_s: Cg.NatMatch -> Maybe<&2, Cg.Out>, on_n: Unit -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match m:
    case Some{nm}:
      on_s(nm)
    case None{}:
      on_n(Unit{})

def Cg.tbr.is_mat(t: Bk.Term, on_m: Unit -> Maybe<&2, Cg.Out>, on_o: Unit -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match t:
    case Bk.Term.Mat{_, _, _}:
      on_m(Unit{})
    case _:
      on_o(Unit{})

def Cg.tbr.mats(ms: Cg.Mats, f: List<&2, Cg.MatArm> -> Bk.Term -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match ms:
    case Cg.Mats{arms, miss}:
      f(arms, miss)

def Cg.tbr.con_word(
  mc: Maybe<&2, Bk.Term>, mwn: Maybe<&2, Bk.Term>, mwc: Maybe<&2, Bk.Term>,
  on_con: Bk.Term -> Maybe<&2, Cg.Out>,
  on_word: Bk.Term -> Bk.Term -> Maybe<&2, Cg.Out>,
  on_none: Unit -> Maybe<&2, Cg.Out>
) -> Maybe<&2, Cg.Out>:
  match mc mwn mwc:
    case Some{bc} _ _:
      on_con(bc)
    case None{} Some{bnil} Some{Bk.Term.Prj{bcon2}}:
      on_word(bnil, bcon2)
    case _ _ _:
      on_none(Unit{})

def Cg.tbr.nat_match(nm: Cg.NatMatch, f: List<&2, Bk.Term> -> Bk.Term -> U32 -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match nm:
    case Cg.NatMatch{arms, rest, cnt}:
      f(arms, rest, cnt)

def Cg.tbr.env_var(m: Maybe<&2, Nat>, f: Nat -> Maybe<&2, Cg.Out>) -> Maybe<&2, Cg.Out>:
  match m:
    case None{}:
      None{}
    case Some{r}:
      f(r)

def Cg.tbr.scruts(
  scruts: List<&2, Cg.Scrut>,
  on_nil: Unit -> Cg.TRes,
  on_con: Cg.Scrut -> List<&2, Cg.Scrut> -> Cg.TRes
) -> Cg.TRes:
  match scruts:
    case Nil{}:
      on_nil(Unit{})
    case Con{s, rest}:
      on_con(s, rest)

def Cg.tbr.mat_scruts(
  scruts: List<&2, Cg.Scrut>,
  on_nil: Unit -> Cg.TRes,
  on_unit: List<&2, Cg.Scrut> -> Cg.TRes,
  on_cell: Nat -> List<&2, Cg.Scrut> -> Cg.TRes,
  on_other: Unit -> Cg.TRes
) -> Cg.TRes:
  match scruts:
    case Nil{}:
      on_nil(Unit{})
    case Con{Cg.Scrut.unit{}, rest}:
      on_unit(rest)
    case Con{Cg.Scrut.cell{r}, rest}:
      on_cell(r, rest)
    case _:
      on_other(Unit{})

def Cg.tree(
  +fuel: Nat, +ctx: Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, Cg.Scrut>, +owned: List<&2, Nat>,
  +next_p: Nat, +nr: Nat, +task: Cg.TTask
) -> Cg.TRes:
  match fuel task:
    case 0n Cg.TTask.nat_arms{_}:
      Cg.TRes.arms{None{}}
    case 0n _:
      Cg.TRes.one{None{}}
    case 1n+f Cg.TTask.nat_arms{Nil{}}:
      Cg.TRes.arms{Some{Cg.ArmsOut{Nil{}, nr, 0, False{}, False{}, False{}, False{}}}}
    case 1n+f Cg.TTask.nat_arms{Con{arm, rest}}:
      Cg.TRes.arms{Cg.arms_out.cons(
        Cg.tres.out(Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.TTask.tree{arm})),
        Cg.tres.arms(Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.TTask.nat_arms{rest})))}
    case 1n+f Cg.TTask.mat_chain{rlab, rpay, _, _, Nil{}, miss}:
      Cg.tree(f, ctx, env, Con{Cg.Scrut.cell{rlab}, Con{Cg.Scrut.cell{rpay}, scruts}}, owned, next_p, nr, Cg.TTask.tree{miss})
    case 1n+f Cg.TTask.mat_chain{+rlab, +rpay, +rlid, +sm, Con{Cg.MatArm{+aid, body}, rest}, miss}:
      +is_skip = (U32.is_eq(sm, 1) && U32.is_eq(aid, Mc.N.con())) ||
        (U32.is_eq(sm, 2) && (U32.is_eq(aid, Mc.N.wnil()) || U32.is_eq(aid, Mc.N.wcon())))
      Cg.TRes.one{Cg.bind_out(
        Cg.tbr.bool(is_skip,
          _ => Some{Cg.Out{Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}},
          _ => Cg.tres.out(Cg.tree(f, ctx, env, Con{Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, Cg.TTask.tree{body}))),
        oh =>
          Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss})), om =>
            Cg.out.if_eq(rlid, aid, oh, om)))}
    case 1n+f Cg.TTask.bind{+q, Cg.Scrut.cell{+r}, body}:
      Cg.TRes.one{Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.TTask.tree{body})),
        o => Cg.out.bind_cell(Cg.ctx.arity(ctx), q, r, owned, o))}
    case 1n+f Cg.TTask.bind{_, Cg.Scrut.nat_rem{+r, +sub}, +body}:
      Cg.TRes.one{Cg.tbr.bool(U32.is_zero(sub),
        _ => Cg.tres.out(Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.TTask.tree{body})),
        _ =>
          +rn = nr
          Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, Con{rn, env}, scruts, Con{rn, owned}, next_p, 1n+nr, Cg.TTask.tree{body})),
            o => Cg.out.bind_nat(Cg.ctx.arity(ctx), r, sub, rn, nr, o)))}
    case 1n+f Cg.TTask.bind{_, Cg.Scrut.unit{}, body}:
      +ru = nr
      Cg.TRes.one{Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, Con{ru, env}, scruts, owned, next_p, 1n+nr, Cg.TTask.tree{body})),
        o => Cg.out.bind_unit(ru, nr, o))}
    case 1n+f Cg.TTask.bind{+q, Cg.Scrut.con_tail{+rt}, body}:
      +rn = nr
      Cg.TRes.one{Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, Con{rn, env}, scruts, Con{rn, owned}, next_p, 1n+nr, Cg.TTask.tree{body})),
        o => Cg.out.bind_con_tail(Cg.ctx.arity(ctx), q, owned, rt, rn, nr, o))}
    case 1n+f Cg.TTask.bind{_, Cg.Scrut.word_val{+r, +sh}, body}:
      +rn = nr
      Cg.TRes.one{Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, Con{rn, env}, scruts, Con{rn, owned}, next_p, 1n+nr, Cg.TTask.tree{body})),
        o => Cg.out.bind_word(Cg.ctx.arity(ctx), r, sh, rn, nr, o))}
    case 1n+f Cg.TTask.bind{_, Cg.Scrut.word_tail{_, _}, _}:
      Cg.TRes.one{Some{Cg.Out{Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}}}
    case 1n+f Cg.TTask.bind{_, Cg.Scrut.con_pair{_, _}, _}:
      Cg.TRes.one{Some{Cg.Out{Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}}}
    case 1n+f Cg.TTask.prj{Cg.Scrut.con_pair{rh, rt}, body}:
      Cg.tree(f, ctx, env, Con{Cg.Scrut.cell{rh}, Con{Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, Cg.TTask.tree{body})
    case 1n+f Cg.TTask.prj{Cg.Scrut.con_tail{rt}, body}:
      Cg.tree(f, ctx, env, Con{Cg.Scrut.cell{rt}, Con{Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, Cg.TTask.tree{body})
    case 1n+f Cg.TTask.prj{Cg.Scrut.word_tail{r, sh}, body}:
      Cg.tree(f, ctx, env, Con{Cg.Scrut.word_val{r, sh}, Con{Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, Cg.TTask.tree{body})
    case 1n+f Cg.TTask.prj{Cg.Scrut.cell{+r}, +body}:
      Cg.TRes.one{Cg.tbr.nat(Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{}),
        nm => Cg.tbr.nat_match(nm, arms => rest => +cnt =>
          Cg.bind_arms(Cg.tres.arms(Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.TTask.nat_arms{arms})), ao =>
            Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, Con{Cg.Scrut.nat_rem{r, cnt}, Cg.push_units(U32.to_nat(cnt), scruts)},
              owned, next_p, nr, Cg.TTask.tree{rest})), or =>
              Cg.out.nat_sw(ctx, owned, r, ao, or)))),
        _ => Cg.tbr.is_mat(body,
          _ => Cg.tbr.mats(Cg.collect_mats(body, Cg.ctx.ids(ctx)), +arms => +miss =>
            +rlab = nr
            +rpay : Nat = 1n+nr
            +rlid : Nat = 2n+nr
            Cg.tbr.con_word(Cg.find_arm(arms, Mc.N.con()), Cg.find_arm(arms, Mc.N.wnil()), Cg.find_arm(arms, Mc.N.wcon()),
              bcon =>
                +rh = nr
                +rt : Nat = 1n+nr
                Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                  Cg.TTask.mat_chain{rlab, rpay, rlid, 1, arms, miss})), otup =>
                  +ot = Cg.out.tup_mat(ctx, owned, r, rlab, rpay, rlid, nr, otup)
                  Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, Con{Cg.Scrut.con_pair{rh, rt}, scruts}, owned, next_p, 2n+nr, Cg.TTask.tree{bcon})),
                    oc => Cg.out.if_tag(r, Mc.T.con(), Cg.out.con_wrap(r, rh, rt, nr, oc), ot))),
              bnil => bcon2 =>
                +rbit = nr
                Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                  Cg.TTask.mat_chain{rlab, rpay, rlid, 2, arms, miss})), otup =>
                  +ot = Cg.out.tup_mat(ctx, owned, r, rlab, rpay, rlid, nr, otup)
                  Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, Con{Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.TTask.tree{bnil})), on =>
                    Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, Con{Cg.Scrut.cell{rbit}, Con{Cg.Scrut.word_tail{r, 1}, scruts}},
                      owned, next_p, 1n+nr, Cg.TTask.tree{bcon2})), oc =>
                      Cg.bind_out(Cg.out.word_wrap(r, rbit, nr, on, oc), ow =>
                        Cg.out.if_tag(r, Mc.T.word(), ow, ot))))),
              _ =>
                Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                  Cg.TTask.mat_chain{rlab, rpay, rlid, 0, arms, miss})), otup =>
                  Some{Cg.out.tup_mat(ctx, owned, r, rlab, rpay, rlid, nr, otup)}))),
          _ =>
            +ra = nr
            +rb : Nat = 1n+nr
            Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, Con{Cg.Scrut.cell{ra}, Con{Cg.Scrut.cell{rb}, scruts}},
              owned, next_p, 2n+nr, Cg.TTask.tree{body})), ob =>
              Cg.out.plain_prj(ctx, owned, r, ra, rb, nr, ob))))}
    case 1n+f Cg.TTask.prj{_, _}:
      Cg.TRes.one{Some{Cg.Out{Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}}}
    case 1n+f Cg.TTask.tree{Bk.Term.Lam{+q, +body}}:
      Cg.tbr.scruts(scruts,
        _ => Cg.TRes.one{Cg.tbr.bool(Nat.is_lt(next_p, Cg.ctx.arity(ctx)),
          _ => Cg.tres.out(Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.TTask.bind{q, Cg.Scrut.cell{next_p}, body})),
          _ => None{})},
        s => rest => Cg.TRes.one{Cg.tbr.bool(El.Quan.live(q),
          _ => Cg.tres.out(Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.TTask.bind{q, s, body})),
          _ => None{})})
    case 1n+f Cg.TTask.tree{Bk.Term.Prj{+body}}:
      Cg.tbr.scruts(scruts,
        _ => Cg.TRes.one{Cg.tbr.bool(Nat.is_lt(next_p, Cg.ctx.arity(ctx)),
          _ => Cg.tres.out(Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.TTask.prj{Cg.Scrut.cell{next_p}, body})),
          _ => None{})},
        s => rest => Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.TTask.prj{s, body}))
    case 1n+f Cg.TTask.tree{Bk.Term.Mat{+mk, +h, +m}}:
      Cg.tbr.mat_scruts(scruts,
        _ => Cg.TRes.one{None{}},
        +rest =>
          +mid = Mc.Img.trie.find(Cg.ctx.ids(ctx), mk)
          Cg.TRes.one{Cg.tbr.bool(U32.is_eq(mid, Mc.N.unit()),
            _ => Cg.tres.out(Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.TTask.tree{h})),
            _ => Cg.tres.out(Cg.tree(f, ctx, env, Con{Cg.Scrut.unit{}, rest}, owned, next_p, nr, Cg.TTask.tree{m})))},
        +r => +rest =>
          +mid = Mc.Img.trie.find(Cg.ctx.ids(ctx), mk)
          Cg.TRes.one{Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.TTask.tree{h})), oh =>
            Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, Con{Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Cg.TTask.tree{m})), om =>
              Cg.out.mat_cell(ctx, owned, r, mid, oh, om)))},
        _ => Cg.TRes.one{Some{Cg.Out{Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}}})
    case 1n+f Cg.TTask.tree{Bk.Term.Efq{}}:
      Cg.TRes.one{Cg.tbr.bool(Bool.not(List.is_empty(&2, Cg.Scrut, scruts)) || Nat.is_lt(next_p, Cg.ctx.arity(ctx)),
        _ => Some{Cg.Out{Cg.stuck(Cg.ctx.arity(ctx), owned), nr, 0, True{}, False{}, False{}, False{}}},
        _ => None{})}
    case 1n+f Cg.TTask.tree{Bk.Term.Ann{x, _}}:
      Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.TTask.tree{x})
    case 1n+f Cg.TTask.tree{Bk.Term.Let{+q, +v, +body}}:
      +rv = nr
      Cg.TRes.one{Cg.ebr.live(El.Quan.live(q), _ =>
        Cg.bind_out(Cg.eres.out(Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.ETask.expr{False{}, v, rv})), ov =>
          Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, Con{rv, env}, scruts, Con{rv, owned}, next_p, 1n+nr, Cg.TTask.tree{body})), ob =>
            Cg.out.join_let(True{}, Cg.ctx.arity(ctx), q, rv, owned, ov, ob))))}
    case 1n+f Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Var{+vi}}}:
      Cg.TRes.one{Cg.tbr.bool(Cg.app_takes(fn),
        _ => Cg.tbr.bool(El.Quan.live(aq),
          _ => Cg.tbr.env_var(Cg.env.get(env, vi),
            rv => Cg.tres.out(Cg.tree(f, ctx, env, Con{Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.TTask.tree{fn}))),
          _ => None{}),
        _ => Cg.tbr.bool(List.is_empty(&2, Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.ctx.arity(ctx)),
          _ => Cg.eres.out(Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, nr})),
          _ => None{}))}
    case 1n+f Cg.TTask.tree{Bk.Term.App{+aq, +fn, +arg}}:
      Cg.TRes.one{Cg.tbr.bool(List.is_empty(&2, Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.ctx.arity(ctx)),
        _ => Cg.tbr.bool(El.Quan.live(aq) && Cg.takes_term(fn),
          _ =>
            +r = nr
            Cg.bind_out(Cg.eres.out(Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.ETask.expr{False{}, arg, r})), oa =>
              Cg.bind_out(Cg.tres.out(Cg.tree(f, ctx, env, Con{Cg.Scrut.cell{r}, Nil{}}, Con{r, owned}, next_p, 1n+nr, Cg.TTask.tree{fn})), ob =>
                Cg.out.seq_bounded(Cg.ctx.arity(ctx), oa, ob))),
          _ => Cg.eres.out(Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}))),
        _ => None{})}
    case 1n+f Cg.TTask.tree{leaf}:
      Cg.TRes.one{Cg.tbr.bool(List.is_empty(&2, Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.ctx.arity(ctx)),
        _ => Cg.eres.out(Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.ETask.expr{True{}, leaf, nr})),
        _ => None{})}

# Compiling a book of defs
# ------------------------

def Cg.wrap_body(+k: Nat, uses_loop: Bool, body: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match uses_loop:
    case False{}:
      Mc.M.do([
        Mc.M.set(Cg.r.st(k), Mc.M.c(0)),
        Mc.M.set(Cg.r.loop(k), Mc.M.c(0)),
        Mc.M.set(Cg.r.hole(k), Mc.M.c(0)),
        Mc.M.set(Cg.r.bad(k), Mc.M.c(0)),
        body])
    case True{}:
      Mc.M.do([
        Mc.M.set(Cg.r.cont(k), Mc.M.c(1)),
        Mc.M.set(Cg.r.loop(k), Mc.M.c(0)),
        Mc.M.set(Cg.r.hole(k), Mc.M.c(0)),
        Mc.M.set(Cg.r.bad(k), Mc.M.c(0)),
        Mc.M.while(Mc.M.ne(Mc.M.g(Cg.r.cont(k)), Mc.M.c(0)), Mc.M.do([
          Mc.M.set(Cg.r.st(k), Mc.M.c(0)),
          body]))])

# Compile-time code-size budget tracker (matches Cir/simulation_code_size.bend)

def Cg.spend1(+rem: U32) -> U32:
  Bool.pick(U32, U32.is_zero(rem), 0, U32.sub(rem, 1))

def Cg.spend.nat(n: Nat, rem: U32) -> U32:
  match n:
    case 0n:
      rem
    case 1n+p:
      Cg.spend.nat(p, Cg.spend1(rem))

def Cg.spend.expr(e: Cr.Cir.Expr, rem: U32) -> U32:
  match e:
    case Cr.Cir.Expr.const{_}:
      Cg.spend1(rem)
    case Cr.Cir.Expr.get{_}:
      Cg.spend1(rem)
    case Cr.Cir.Expr.op{_, a, b}:
      Cg.spend1(Cg.spend.expr(b, Cg.spend.expr(a, rem)))
    case Cr.Cir.Expr.eqz{a}:
      Cg.spend1(Cg.spend.expr(a, rem))
    case Cr.Cir.Expr.field{_, c}:
      Cg.spend1(Cg.spend.expr(c, rem))
    case Cr.Cir.Expr.byte{i}:
      Cg.spend1(Cg.spend.expr(i, rem))
    case Cr.Cir.Expr.size{}:
      Cg.spend1(rem)

def Cg.spend.exprs(es: List<&2, Cr.Cir.Expr>, rem: U32) -> U32:
  match es:
    case Nil{}:
      rem
    case Con{e, rest}:
      Cg.spend.exprs(rest, Cg.spend.expr(e, rem))

def Cg.spend.regs(rs: List<&2, Nat>, rem: U32) -> U32:
  match rs:
    case Nil{}:
      rem
    case Con{_, rest}:
      Cg.spend.regs(rest, Cg.spend1(rem))

def Cg.spend.stmt(s: Cr.Cir.Stmt, rem: U32) -> U32:
  match s:
    case Cr.Cir.Stmt.nop{}:
      rem
    case Cr.Cir.Stmt.set{_, e}:
      Cg.spend1(Cg.spend.expr(e, rem))
    case Cr.Cir.Stmt.store{_, c, v}:
      Cg.spend1(Cg.spend.expr(v, Cg.spend1(Cg.spend.expr(c, rem))))
    case Cr.Cir.Stmt.alloc{_}:
      Cg.spend1(rem)
    case Cr.Cir.Stmt.make{_, f0, f1, f2, f3}:
      Cg.spend1(Cg.spend.expr(f3, Cg.spend.expr(f2, Cg.spend.expr(f1, Cg.spend.expr(f0, rem)))))
    case Cr.Cir.Stmt.release{c}:
      Cg.spend1(Cg.spend.expr(c, rem))
    case Cr.Cir.Stmt.emit{v}:
      Cg.spend1(Cg.spend.expr(v, Cg.spend1(rem)))
    case Cr.Cir.Stmt.seq{a, b}:
      Cg.spend.stmt(b, Cg.spend.stmt(a, rem))
    case Cr.Cir.Stmt.if{c, t, e}:
      Cg.spend1(Cg.spend.stmt(e, Cg.spend1(Cg.spend.stmt(t, Cg.spend1(Cg.spend.expr(c, rem))))))
    case Cr.Cir.Stmt.br_table{e, n}:
      Cg.spend1(Cg.spend.nat(n, Cg.spend.expr(e, rem)))
    case Cr.Cir.Stmt.arm{inner, body, _}:
      Cg.spend1(Cg.spend.stmt(body, Cg.spend.stmt(inner, rem)))
    case Cr.Cir.Stmt.switch_end{inner, other}:
      Cg.spend1(Cg.spend.stmt(other, Cg.spend.stmt(inner, rem)))
    case Cr.Cir.Stmt.while{c, body}:
      Cg.spend1(Cg.spend1(Cg.spend.stmt(body, Cg.spend1(Cg.spend.expr(c, rem)))))
    case Cr.Cir.Stmt.call{_, args, dsts, _}:
      Cg.spend1(Cg.spend.regs(dsts, Cg.spend1(Cg.spend.exprs(args, rem))))
    case Cr.Cir.Stmt.halt{_}:
      Cg.spend1(rem)

def Cg.compile_def.commit(
  ok: Bool, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, funcs: List<&2, Cg.Compiled>,
  +k: List<&2, Word(8n)>, +info: U32, +smeta: U32, fn: Cr.Cir.Func, +ar: Nat
) -> Cg.LoopAcc:
  match ok:
    case False{}:
      Cg.LoopAcc{cid, bud0, seen, cg, meta, funcs}
    case True{}:
      Cg.LoopAcc{
        U32.inc(cid),
        bud1,
        seen,
        Mc.Img.trie.add(cg, k, info),
        Mc.Img.trie.add(meta, k, smeta),
        Con{Cg.Compiled{fn, ar}, funcs}}

def Cg.compile_def.built(
  res: Maybe<&2, Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +smeta: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, funcs: List<&2, Cg.Compiled>
) -> Cg.LoopAcc:
  match res:
    case None{}:
      Cg.LoopAcc{cid, bud, seen, cg, meta, funcs}
    case Some{Cg.Out{body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.spend.stmt(wrapped, Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{1n+ar, Cg.nat_max(mr, Cg.r.first(ar)),
        wrapped,
        [Mc.M.g(Cg.r.st(ar)), Mc.M.g(Cg.r.res(ar))], [0, 0]}
      +info = Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      Cg.compile_def.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.nat_max(mr, Cg.r.first(ar)), 200n), cid, bud, bud1, seen, cg, meta, funcs, k, info, smeta, fn, ar)

def Cg.compile_def.sig(
  sr: Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, funcs: List<&2, Cg.Compiled>
) -> Cg.LoopAcc:
  match sr:
    case Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Ctx = Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg, v}
      Cg.compile_def.built(
        Cg.tres.out(Cg.tree(512n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.r.first(ar), Cg.TTask.tree{v})),
        k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs)
    case _:
      Cg.LoopAcc{cid, bud, seen, cg, meta, funcs}

def Cg.compile_def.if(
  ok: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, funcs: List<&2, Cg.Compiled>
) -> Cg.LoopAcc:
  match ok:
    case False{}:
      Cg.LoopAcc{cid, bud, seen, cg, meta, funcs}
    case True{}:
      Cg.compile_def.sig(Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs)

def Cg.compile_def(
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.LoopAcc
) -> Cg.LoopAcc:
  match acc:
    case Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, funcs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +ok_size = U32.is_le(sz, 4000) && U32.is_lt(cid, 8000)
      Cg.compile_def.if(Bool.not(is_dup) && Bool.not(is_prim) && ok_size && Cg.takes_term(v),
        k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs)

def Cg.compile_defs(
  ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.LoopAcc
) -> Cg.LoopAcc:
  match ds es:
    case Con{Bk.Def{k, _, v, _}, rds} Con{Mc.Img.Def{_, +at, +upto}, res}:
      +acc1 = Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      Cg.compile_defs(rds, res, ids, refs, rc, consts, acc1)
    case _ _:
      acc

def Cg.dispatch_args(ar: Nat) -> List<&2, Cr.Cir.Expr>:
  match ar:
    case 1n:
      [Mc.M.g(1n)]
    case 2n:
      [Mc.M.g(1n), Mc.M.g(2n)]
    case 3n:
      [Mc.M.g(1n), Mc.M.g(2n), Mc.M.g(3n)]
    case _:
      [Mc.M.g(1n), Mc.M.g(2n), Mc.M.g(3n), Mc.M.g(4n)]

def Cg.dispatch_cases(fs: List<&2, Cg.Compiled>, +fn_idx: U32) -> List<&2, Cr.Cir.Stmt>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Cg.Compiled{_, ar}, rest}:
      Con{Mc.M.fn_call(fn_idx, List.append(&2, Cr.Cir.Expr, Cg.dispatch_args(ar), [Mc.M.g(5n)]), [6n, 7n], True{}),
        Cg.dispatch_cases(rest, U32.inc(fn_idx))}

def Cg.extract_funcs(fs: List<&2, Cg.Compiled>) -> List<&2, Cr.Cir.Func>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Cg.Compiled{f, _}, rest}:
      Con{f, Cg.extract_funcs(rest)}

def Cg.make_dispatch(fs: List<&2, Cg.Compiled>) -> Cr.Cir.Func:
  match fs:
    case Nil{}:
      Mc.Fn.cg_dispatch.empty()
    case _:
      Cr.Cir.Func{6n, 8n,
        Mc.M.switch(Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), Cg.dispatch_cases(fs, 9), Mc.M.set(6n, Mc.M.c(4))),
        [Mc.M.g(6n), Mc.M.g(7n)], [0, 0]}

def Cg.compile.done(
  ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, res: Cg.LoopAcc
) -> Cg.Result:
  match res:
    case Cg.LoopAcc{_, _, _, _, +meta, rev_fs}:
      +fs = List.reverse(&2, Cg.Compiled, rev_fs)
      +all_funcs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(),
        Con{Cg.make_dispatch(fs), Cg.extract_funcs(fs)})
      +cells = Mc.Img.prefix(Mc.Img.trie.find(refs, Pg.Program.name.main()), Mc.Img.bodies(ds, es, ids, refs, meta))
      Cg.Result{all_funcs, cells}

# Main entry point: compile book ds into (VM + compiled Cir.Funcs, image cells)
def Cg.compile(+ds: List<&2, Bk.Def>) -> Cg.Result:
  +es = Mc.Img.defs(ds, Mc.I.book())
  +ids = Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})
  +refs = Mc.Img.refs(es, Mc.Img.Trie.none{})
  +rc = Cg.ref_scan.defs(ds, es, Mc.Img.Trie.none{})
  +prims = Mc.Img.prims(ds, refs)
  +consts = Cg.consts.go(ds, es, Mc.Img.Trie.none{})
  Cg.compile.done(ds, es, ids, refs,
    Cg.compile_defs(ds, es, ids, refs, rc, consts, Cg.LoopAcc{1, 4194304, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}}))
