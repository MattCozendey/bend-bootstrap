# roles: the slices of a handle
# =============================
#
# The run of Fun.handle on the bytes that the pair writes, for main and for a helper. After it the slots stand for the blocks that
# the law has then (Slices.read of Pair/role.bend). A role may give none, and a slot may be free, in any case.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../names.bend as Nm
import ../codec.bend as Cd
import ../block.bend as Bl
import ../slots.bend as Ss
import ../commands.bend as Cm
import ./names_spec.bend as Ns
import ./field_spec.bend as S
import ./row_bytes.bend as Rb
import ./says_row.bend as Sr
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_number.bend as Nu
import ./commands_kids.bend as Kd
import ./talk_held.bend as H
import ./commands_held.bend as C
import ./commands_state.bend as V
import ./commands_read.bend as Rd

# What it says
# ------------

# the program fs of a role. b, cd, bl, sl: the numbers of the functions of the commands, the codec, the blocks and the slots. ns, us: the names
# of the program and its functions. t: the reader
type Kit is Data:
  Kit{fs: R.Funs(), b: Nat, cd: Nat, bl: Nat, sl: Nat, ns: Nm.Names, us: List<&2, B.Func>, t: Rd.Taker}

def J.fs(k: Kit) -> R.Funs():
  match k:
    case Kit{fs, _, _, _, _, _, _, _}: fs

def J.b(k: Kit) -> Nat:
  match k:
    case Kit{_, b, _, _, _, _, _, _}: b

def J.cd(k: Kit) -> Nat:
  match k:
    case Kit{_, _, cd, _, _, _, _, _}: cd

def J.bl(k: Kit) -> Nat:
  match k:
    case Kit{_, _, _, bl, _, _, _, _}: bl

def J.sl(k: Kit) -> Nat:
  match k:
    case Kit{_, _, _, _, sl, _, _, _}: sl

def J.ns(k: Kit) -> Nm.Names:
  match k:
    case Kit{_, _, _, _, _, ns, _, _}: ns

def J.us(k: Kit) -> List<&2, B.Func>:
  match k:
    case Kit{_, _, _, _, _, _, us, _}: us

def J.t(k: Kit) -> Rd.Taker:
  match k:
    case Kit{_, _, _, _, _, _, _, t}: t

def Ways(+k: Kit, +v: V.Env) -> Cm.Ways:
  Cm.Ways{J.b(k), J.cd(k), J.bl(k), J.sl(k), Ss.Slots{V.E.a(v), V.E.c(v)}}

# what the program must have
def Linked(+k: Kit, +v: V.Env) -> Data:
  Gc.And(Gc.And(Gc.Funs.in(Cm.Commands.funs(Ways(k, v)), J.fs(k)), Gc.And(Gc.Funs.in(Cd.Codec.funs(J.cd(k)), J.fs(k)), Gc.Funs.in(Ss.Slots.funs(J.sl(k), Ss.Slots{V.E.a(v), V.E.c(v)}), J.fs(k)))),
    Gc.And(Ns.Names.fine(J.ns(k)), Rd.Taker.in(J.t(k), J.bl(k), J.ns(k), J.us(k), V.E.cs(v), J.fs(k))))

# the most words of memory that it takes, and enough steps, for c slots
def Need(ss: Sr.Slices()) -> Nat:
  match ss:
    case Nil{}: 0n
    case Con{Pr.Slice{_, kids, body}, rest}: Nat.add(Nat.add(List.length(&2, U32, kids), Nat.mul(2n, Rd.Count(body))), Need(rest))

def Steps(ss: Sr.Slices(), +c: Nat) -> Nat:
  match ss:
    case Nil{}: Nat.add(40n, c)
    case Con{Pr.Slice{_, kids, body}, rest}: 1n+Nat.add(Nat.add(List.length(&2, U32, kids), Nat.mul(16n, Rd.Count(body))), Steps(rest, c))

def At(+v: V.Env, +h: Nat, +m: T.Mem()) -> Nt.State:
  R.St(m, V.E.at(v, h), V.E.g(v))

def Args(+e: Nat, +x: Nat, +root: U32, +n: Nat) -> T.Mem():
  [Nt.Wd.adr{e}, Nt.Wd.num{x}, S.Wd.u32(root), Nt.Wd.num{n}]

def Run(+k: Kit, +v: V.Env, +q: Nat, +ws: T.Mem(), +h: Nat, +m: T.Mem()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Cm.Code.handle(J.b(k))}, ws, At(v, h, m), J.fs(k))

# the word 24 says where the bytes cs of the row start
def Placed(+v: V.Env, +cs: S.Bytes(), +m: T.Mem()) -> Data:
  Hp.Ex(S.Bytes(), ds => Gc.And({S.Plus(ds, cs) == V.E.all(v) : S.Bytes()}, {Nt.Mem.get(m, Cd.Place.at()) == Nt.Wd.num{By.len(ds)} : Nt.Wd}))

# w is none, or the value in the slot of the cell root
def Rooted(+root: U32, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +w: Nt.Wd) -> Data:
  Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Hp.Ex(Fl.Val, u => Gc.And({H.Seens.at(ss, Nu.Cell(root)) == Some{H.Seen{2n, u}} : Maybe<&2, H.Seen>}, Gc.And({Re.Val.is_good(u, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(u), m, new, old, w)))))

# the run z ends with the cells got, and hp from h to top
def Done(+v: V.Env, +got: Pr.Blocks(), +root: U32, +cs: S.Bytes(), +h: Nat, +top: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(T.Mem(), m => Hp.Ex(Nat, i => Hp.Ex(C.Spots(), new => Hp.Ex(C.Spots(), old => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs =>
    Gc.And({z == Nt.Res.ret{w, At(v, i, m)} : Nt.Res}, Gc.And(Gc.And(Gc.Le(h, i), Gc.Le(i, top)), Gc.And(V.Held(v, got, i, m, new, old, ss, xs), Gc.And(Placed(v, cs, m), Rooted(root, m, new, old, ss, w))))))))))))

# the slices ss are in the row between bs and cs
def Handle.is_right() -> Type:
  @+ss: Sr.Slices() -> @+q: Nat -> @+k: Kit -> @+v: V.Env -> @+ok: V.Ok(v) -> @+linked: Linked(k, v) -> @+root: U32 -> @+bs: S.Bytes() -> @+cs: S.Bytes() -> @+got: Pr.Blocks() -> @+got2: Pr.Blocks() ->
    @+h: Nat -> @+m: T.Mem() -> @+new: C.Spots() -> @+old: C.Spots() -> @+ts: H.Seens() -> @+xs: T.Slots() -> @+held: V.Held(v, got, h, m, new, old, ts, xs) -> @+row: {S.Plus(bs, Sr.Slices.row(ss, cs)) == V.E.all(v) : S.Bytes()} ->
    @+means: {Pr.Slices.read(ss, Ns.Names.of(J.ns(k), J.us(k)), Some{got}) == Some{got2} : Maybe<&2, Pr.Blocks()>} -> @+room: Gc.Le(Nat.add(Need(ss), h), V.E.most(v)) -> @+steps: Gc.Le(Steps(ss, V.E.c(v)), q) ->
    Done(v, got2, root, cs, h, Nat.add(Need(ss), h), Run(k, v, q, Args(V.E.e(v), By.len(bs), root, List.length(&2, Pr.Slice<S.Bytes()>, ss)), h, m))
