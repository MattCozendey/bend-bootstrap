# roles: a message whose fields are known
# =======================================
#
# The run of Tell.put of ../message.bend, in the middle of any code: the expressions of the fields become the bytes that the law says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../codec.bend as Cd
import ../message.bend as Ms
import ./field_spec.bend as S
import ./field_write.bend as Fw
import ./field_size.bend as Fz
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf

def Then() -> Type:
  Nt.Exp -> Nat -> Nt.Ins

# the locals after the fields vs, the expression for their end, and how many locals there are
def Locs(vs: Rb.Us(), +bs: S.Bytes(), ls: T.Mem()) -> T.Mem():
  match vs:
    case Nil{}:
      ls
    case Con{+v, rest}:
      Locs(rest, S.Plus(bs, S.Field(v)), Nt.Wds.snoc(ls, Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))}))

def Place(vs: Rb.Us(), x: Nt.Exp, +n: Nat) -> Nt.Exp:
  match vs:
    case Nil{}:
      x
    case Con{_, rest}:
      Place(rest, Rt.L(n), 1n+n)

def Count(vs: Rb.Us(), n: Nat) -> Nat:
  match vs:
    case Nil{}:
      n
    case Con{_, rest}:
      Count(rest, 1n+n)

# the expressions es give the numbers vs, each one after those before it are put
def Gives(es: List<&2, Nt.Exp>, vs: Rb.Us(), +p: Nt.Exp, +x: Nt.Exp, +n: Nat, +bs: S.Bytes(), +ls: T.Mem(), +m: T.Mem(), +a: Nat, +r: Gc.Regs, +g: Hp.Eng) -> Data:
  match es vs:
    case Nil{} Nil{}:
      Unit
    case Nil{} Con{_, _}:
      Empty
    case Con{_, _} Nil{}:
      Empty
    case Con{e, rest} Con{+v, us}:
      Gc.And({Nt.State.exps(R.St(S.Mem.with(bs, m, a), r, g), [p, x, e], ls) == Some{[Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(v)]} : Maybe<&2, T.Mem()>},
        Gives(rest, us, p, Rt.L(n), 1n+n, S.Plus(bs, S.Field(v)), Nt.Wds.snoc(ls, Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))}), m, a, r, g))

# FACT: the fields of es go after the bytes bs, and the code c goes on with the place after them
def put.does(es: List<&2, Nt.Exp>, vs: Rb.Us(), +c: Nat, +p: Nt.Exp, +x: Nt.Exp, +n: Nat, -d: Then(), +bs: S.Bytes(), +ls: T.Mem(), +m: T.Mem(), +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +q: Nat, +fs: R.Funs(), +z: Nt.Res, +fw: Mf.Writes(c, fs),
  h: Gives(es, vs, p, x, n, bs, ls, m, a, r, g), +room: S.Room(Rb.End(vs, bs), a, end, g), +steps: Gc.Le(5n, q), next: Do.Does(d(Place(vs, x, n))(Count(vs, n)), q, Locs(vs, bs, ls), R.St(S.Mem.with(Rb.End(vs, bs), m, a), r, g), fs, z)) ->
  Do.Does(Cd.Fields.put(es, c, p, x, n, d), q, ls, R.St(S.Mem.with(bs, m, a), r, g), fs, z):
  match es vs h:
    case Nil{} Nil{} _:
      next
    case Nil{} Con{+v, +us} h:
      Empty.absurd(Do.Does(Cd.Fields.put(Nil{}, c, p, x, n, d), q, ls, R.St(S.Mem.with(bs, m, a), r, g), fs, z), h)
    case Con{+e, +rest} Nil{} h:
      Empty.absurd(Do.Does(Cd.Fields.put(Con{e, rest}, c, p, x, n, d), q, ls, R.St(S.Mem.with(bs, m, a), r, g), fs, z), h)
    case Con{+e, +rest} Con{+v, +us} Tuple{+hx, h}:
      +ys = S.Plus(bs, S.Field(v))
      +w = {Nt.Wd.num{By.len(ys)} : Nt.Wd}
      ([Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(v)], (w, (R.St(S.Mem.with(ys, m, a), r, g), (hx,
        (S.field.write(fs, c, fw, m, r, g, a, end, bs, v, Mf.room.less(ys, Rb.End(us, ys), a, end, g, Rb.end.more(us, ys), room), q, steps),
          put.does(rest, us, c, p, Rt.L(n), 1n+n, d, ys, Nt.Wds.snoc(ls, w), m, a, r, g, end, q, fs, z, fw, h, room, steps, next))))))

# How long a head is
# ------------------

# the expressions es give the numbers vs in this state
def Nums(es: List<&2, Nt.Exp>, vs: Rb.Us(), +s: Nt.State, +ls: T.Mem()) -> Data:
  match es vs:
    case Nil{} Nil{}:
      Unit
    case Nil{} Con{_, _}:
      Empty
    case Con{_, _} Nil{}:
      Empty
    case Con{e, rest} Con{v, us}:
      Gc.And({Nt.State.exp(s, e, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}, Nums(rest, us, s, ls))

# the length of all of them, from the last one on
def Long(vs: Rb.Us()) -> Nat:
  match vs:
    case Nil{}:
      0n
    case Con{v, rest}:
      Nat.add(By.len(S.Field(v)), Long(rest))

def long.total(vs: Rb.Us(), +k: Nat) -> {Rb.Total(vs, k) == Nat.add(k, Long(vs)) : Nat}:
  match vs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k))
    case Con{+v, +rest}:
      +n = By.len(S.Field(v))
      Equal.trans(Nat, Rb.Total(rest, Nat.add(k, n)), Nat.add(Nat.add(k, n), Long(rest)), Nat.add(k, Nat.add(n, Long(rest))), long.total(rest, Nat.add(k, n)), K.add.assoc(k, n, Long(rest)))

def imm.exp(s: Nt.State, +ls: T.Mem()) -> {Nt.State.exp(s, Cd.Exp.u32(0), ls) == Some{S.Wd.u32(0)} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

# FACT: Fields.size gives the length that Told puts first
def size.exp(es: List<&2, Nt.Exp>, vs: Rb.Us(), +s: Nt.State, +ls: T.Mem(), h: Nums(es, vs, s, ls)) -> {Nt.State.exp(s, Cd.Fields.size(es), ls) == Some{S.Wd.u32(U32.from_nat(Long(vs)))} : Maybe<&2, Nt.Wd>}:
  match es vs h:
    case Nil{} Nil{} _:
      imm.exp(s, ls)
    case Nil{} Con{+v, +us} h:
      Empty.absurd({Nt.State.exp(s, Cd.Fields.size(Nil{}), ls) == Some{S.Wd.u32(U32.from_nat(Long(Con{v, us})))} : Maybe<&2, Nt.Wd>}, h)
    case Con{+e, +rest} Nil{} h:
      Empty.absurd({Nt.State.exp(s, Cd.Fields.size(Con{e, rest}), ls) == Some{S.Wd.u32(U32.from_nat(Long(Nil{})))} : Maybe<&2, Nt.Wd>}, h)
    case Con{+e, Nil{}} Con{+v, Nil{}} Tuple{+hv, _}:
      %Equal.sym(Nat, Nat.add(By.len(S.Field(v)), 0n), By.len(S.Field(v)), K.add.zero(By.len(S.Field(v)))) : {Nt.State.exp(s, Cd.Field.size(e), ls) == Some{S.Wd.u32(U32.from_nat(_))} : Maybe<&2, Nt.Wd>}
      S.field.size(s, ls, e, v, hv)
    case Con{+e, Nil{}} Con{+v, Con{+w, +us}} Tuple{_, h}:
      Empty.absurd({Nt.State.exp(s, Cd.Fields.size(Con{e, Nil{}}), ls) == Some{S.Wd.u32(U32.from_nat(Long(Con{v, Con{w, us}})))} : Maybe<&2, Nt.Wd>}, h)
    case Con{+e, Con{+f, +rest}} Con{+v, +us} Tuple{+hv, h}:
      +n = By.len(S.Field(v))
      +k = Long(us)
      %Su.add(n, k) : {Nt.State.exp(s, Cd.Exp.add(Cd.Field.size(e), Cd.Fields.size(Con{f, rest})), ls) == Some{S.Wd.u32(_)} : Maybe<&2, Nt.Wd>}
      Mf.add.exp(s, ls, Cd.Field.size(e), Cd.Fields.size(Con{f, rest}), U32.from_nat(n), U32.from_nat(k), S.field.size(s, ls, e, v, hv), size.exp(Con{f, rest}, us, s, ls, h))
