# roles: the fields of an offer
# =============================
#
# The numbers of the message of an offer are known, or they come from the ticket or from a local. None of them changes while the bytes
# before it are put.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../codec.bend as Cd
import ../main.bend as Ma
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_put.bend as Mp
import ./said_put.bend as Sp
import ./said_ask.bend as Sa

# Locals
# ------

def Is(+ls: T.Mem(), +i: Nat, +w: Nt.Wd) -> Data:
  {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}

def snoc.old(ls: T.Mem(), i: Nat, +w: Nt.Wd, +v: Nt.Wd, h: Is(ls, i, w)) -> Is(Nt.Wds.snoc(ls, v), i, w):
  match ls i h:
    case Nil{} +i0 e:
      K.none.some(Nt.Wd, Is([v], i0, w), w, e)
    case Con{_, _} 0n h:
      h
    case Con{_, +rest} 1n+(+p) h:
      snoc.old(rest, p, w, v, h)

def snoc.new(ls: T.Mem(), +v: Nt.Wd) -> Is(Nt.Wds.snoc(ls, v), Nv.Wds.length(ls), v):
  match ls:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      snoc.new(rest, v)

def snoc.len(ls: T.Mem(), +v: Nt.Wd) -> {Nv.Wds.length(Nt.Wds.snoc(ls, v)) == 1n+Nv.Wds.length(ls) : Nat}:
  match ls:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(Nt.Wds.snoc(rest, v)), 1n+Nv.Wds.length(rest), snoc.len(rest, v))

# Fields
# ------

def Ticket() -> Nt.Exp:
  Rt.Op1(Nt.Op.u32_of_num{}, Ma.Low.get(Ma.Ticket.at()))

def Fits(+n: Nat) -> Data:
  {Nt.Nat.fits(n) == True{} : Bool}

# the expression e gives v in each state whose memory is m before the message, and with more locals
def Field(+e: Nt.Exp, +v: U32, +ls: T.Mem(), +m: T.Mem()) -> Data:
  Gc.Alt({e == Cd.Exp.u32(v) : Nt.Exp}, Gc.Alt(Hp.Ex(Nat, t => Gc.And(Gc.And({e == Ticket() : Nt.Exp}, {v == U32.from_nat(t) : U32}), Gc.And({Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, Fits(t)))),
    Gc.Alt(Hp.Ex(Nat, i => Hp.Ex(Nat, q => Gc.And(Gc.And({e == Ma.Exp.address(Rt.L(i)) : Nt.Exp}, {v == U32.from_nat(Nat.mul(8n, q)) : U32}), Gc.And(Is(ls, i, Nt.Wd.adr{q}), Gc.And(Fits(q), Fits(Nat.mul(8n, q))))))),
      Gc.Alt(Hp.Ex(Nat, i => Hp.Ex(Nat, n => Gc.And(Gc.And({e == Ma.Exp.length(Rt.L(i)) : Nt.Exp}, {v == U32.from_nat(n) : U32}), Gc.And(Is(ls, i, Nt.Wd.num{n}), Fits(n))))),
        Gc.And({e == Cd.Fields.size([Cd.Exp.u32(0), Cd.Exp.u32(0)]) : Nt.Exp}, {v == 2 : U32})))))

def u32.imm(v: U32, s: Nt.State, -ls: T.Mem()) -> {Nt.State.exp(s, Cd.Exp.u32(v), ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}:
  match v s:
    case U32{_} Nt.State{_, _, _, _, _}:
      {==}

def field.exp(+e: Nt.Exp, +v: U32, +ls: T.Mem(), +m: T.Mem(), +n: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(27n, end), +same: {Nt.Mem.get(n, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}, h: Field(e, v, ls, m)) ->
  {Nt.State.exp(R.St(n, r, g), e, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}:
  match h:
    case Inl{+ee}:
      %Equal.sym(Nt.Exp, e, Cd.Exp.u32(v), ee) : {Nt.State.exp(R.St(n, r, g), _, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}
      u32.imm(v, R.St(n, r, g), ls)
    case Inr{Inl{Tuple{+t, Tuple{Tuple{+ee, +ev}, Tuple{+w, +f}}}}}:
      %Equal.sym(Nt.Exp, e, Ticket(), ee) : {Nt.State.exp(R.St(n, r, g), _, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}
      %Equal.sym(U32, v, U32.from_nat(t), ev) : {Nt.State.exp(R.St(n, r, g), Ticket(), ls) == Some{S.Wd.u32(_)} : Maybe<&2, Nt.Wd>}
      Sp.u32.exp(n, r, g, ls, Ma.Low.get(26n), t, Sp.low.exp(n, r, g, end, pg, ls, 26n, t, le, Equal.trans(Nt.Wd, Nt.Mem.get(n, 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{t}, same, w)), f)
    case Inr{Inr{Inl{Tuple{+i, Tuple{+q, Tuple{Tuple{+ee, +ev}, Tuple{+l, Tuple{+f, +f8}}}}}}}}:
      %Equal.sym(Nt.Exp, e, Ma.Exp.address(Rt.L(i)), ee) : {Nt.State.exp(R.St(n, r, g), _, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}
      %Equal.sym(U32, v, U32.from_nat(Nat.mul(8n, q)), ev) : {Nt.State.exp(R.St(n, r, g), Ma.Exp.address(Rt.L(i)), ls) == Some{S.Wd.u32(_)} : Maybe<&2, Nt.Wd>}
      Sa.address.exp(n, r, g, ls, Rt.L(i), q, l, f, f8)
    case Inr{Inr{Inr{Inl{Tuple{+i, Tuple{+k, Tuple{Tuple{+ee, +ev}, Tuple{+l, +f}}}}}}}}:
      %Equal.sym(Nt.Exp, e, Ma.Exp.length(Rt.L(i)), ee) : {Nt.State.exp(R.St(n, r, g), _, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}
      %Equal.sym(U32, v, U32.from_nat(k), ev) : {Nt.State.exp(R.St(n, r, g), Ma.Exp.length(Rt.L(i)), ls) == Some{S.Wd.u32(_)} : Maybe<&2, Nt.Wd>}
      Sp.u32.exp(n, r, g, ls, Rt.L(i), k, l, f)
    case Inr{Inr{Inr{Inr{Tuple{+ee, +ev}}}}}:
      %Equal.sym(Nt.Exp, e, Cd.Fields.size([Cd.Exp.u32(0), Cd.Exp.u32(0)]), ee) : {Nt.State.exp(R.St(n, r, g), _, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}
      %Equal.sym(U32, v, 2, ev) : {Nt.State.exp(R.St(n, r, g), Cd.Fields.size([Cd.Exp.u32(0), Cd.Exp.u32(0)]), ls) == Some{S.Wd.u32(_)} : Maybe<&2, Nt.Wd>}
      {==}

def field.snoc(+e: Nt.Exp, +v: U32, +ls: T.Mem(), +m: T.Mem(), +w: Nt.Wd, h: Field(e, v, ls, m)) -> Field(e, v, Nt.Wds.snoc(ls, w), m):
  match h:
    case Inl{ee}:
      Inl{ee}
    case Inr{Inl{h}}:
      Inr{Inl{h}}
    case Inr{Inr{Inl{Tuple{+i, Tuple{+q, Tuple{ee, Tuple{l, f}}}}}}}:
      Inr{Inr{Inl{(i, (q, (ee, (snoc.old(ls, i, Nt.Wd.adr{q}, w, l), f))))}}}
    case Inr{Inr{Inr{Inl{Tuple{+i, Tuple{+k, Tuple{ee, Tuple{l, f}}}}}}}}:
      Inr{Inr{Inr{Inl{(i, (k, (ee, (snoc.old(ls, i, Nt.Wd.num{k}, w, l), f))))}}}}
    case Inr{Inr{Inr{Inr{h}}}}:
      Inr{Inr{Inr{Inr{h}}}}

def Fields(es: List<&2, Nt.Exp>, vs: Rb.Us(), +ls: T.Mem(), +m: T.Mem()) -> Data:
  match es vs:
    case Nil{} Nil{}:
      Unit
    case Con{+e, rest} Con{+v, us}:
      Gc.And(Field(e, v, ls, m), Fields(rest, us, ls, m))
    case _ _:
      Empty

def fields.snoc(es: List<&2, Nt.Exp>, vs: Rb.Us(), +ls: T.Mem(), +m: T.Mem(), +w: Nt.Wd, h: Fields(es, vs, ls, m)) -> Fields(es, vs, Nt.Wds.snoc(ls, w), m):
  match es vs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+e, +rest} Con{+v, +us} Tuple{h, g}:
      (field.snoc(e, v, ls, m, w, h), fields.snoc(rest, us, ls, m, w, g))
    case Nil{} Con{+v, +us} h:
      Empty.absurd(Fields(Nil{}, Con{v, us}, Nt.Wds.snoc(ls, w), m), h)
    case Con{+e, +rest} Nil{} h:
      Empty.absurd(Fields(Con{e, rest}, Nil{}, Nt.Wds.snoc(ls, w), m), h)

# LEMMA: they give the length of the head
def fields.nums(es: List<&2, Nt.Exp>, vs: Rb.Us(), +ls: T.Mem(), +m: T.Mem(), +n: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(27n, end), +same: {Nt.Mem.get(n, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}, h: Fields(es, vs, ls, m)) ->
  Mp.Nums(es, vs, R.St(n, r, g), ls):
  match es vs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+e, +rest} Con{+v, +us} Tuple{h, t}:
      (field.exp(e, v, ls, m, n, r, g, end, pg, le, same, h), fields.nums(rest, us, ls, m, n, r, g, end, pg, le, same, t))
    case Nil{} Con{+v, +us} h:
      Empty.absurd(Mp.Nums(Nil{}, Con{v, us}, R.St(n, r, g), ls), h)
    case Con{+e, +rest} Nil{} h:
      Empty.absurd(Mp.Nums(Con{e, rest}, Nil{}, R.St(n, r, g), ls), h)

# LEMMA: and Tell.put puts them. j: where the address of the message is, n: how many locals there are
def fields.give(es: List<&2, Nt.Exp>, vs: Rb.Us(), +j: Nat, +x: Nt.Exp, +n: Nat, +bs: S.Bytes(), +ls: T.Mem(), +m: T.Mem(), +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(27n, end), +low: Gc.Le(27n, a),
  +hp: Is(ls, j, Nt.Wd.adr{a}), +hx: {Nt.State.exp(R.St(S.Mem.with(bs, m, a), r, g), x, ls) == Some{Nt.Wd.num{By.len(bs)}} : Maybe<&2, Nt.Wd>}, +hn: {Nv.Wds.length(ls) == n : Nat}, h: Fields(es, vs, ls, m)) -> Mp.Gives(es, vs, Rt.L(j), x, n, bs, ls, m, a, r, g):
  match es vs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+e, +rest} Con{+v, +us} Tuple{h, t}:
      +mm = {S.Mem.with(bs, m, a) : T.Mem()}
      +ys = S.Plus(bs, S.Field(v))
      +w = {Nt.Wd.num{By.len(ys)} : Nt.Wd}
      +ls2 = Nt.Wds.snoc(ls, w)
      (Mf.three.exp(R.St(mm, r, g), ls, Rt.L(j), x, e, Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(v), hp, hx, field.exp(e, v, ls, m, mm, r, g, end, pg, le, Sp.with.low(bs, m, a, 26n, Nt.Mem.get(m, 26n), low, {==}), h)),
        fields.give(rest, us, j, Rt.L(n), 1n+n, ys, ls2, m, a, r, g, end, pg, le, low, snoc.old(ls, j, Nt.Wd.adr{a}, w, hp), (%hn : Is(ls2, _, w); snoc.new(ls, w)),
          Equal.trans(Nat, Nv.Wds.length(ls2), 1n+Nv.Wds.length(ls), 1n+n, snoc.len(ls, w), Equal.cong(Nat, Nat, k => 1n+k, Nv.Wds.length(ls), n, hn)), fields.snoc(rest, us, ls, m, w, t)))
    case Nil{} Con{+v, +us} h:
      Empty.absurd(Mp.Gives(Nil{}, Con{v, us}, Rt.L(j), x, n, bs, ls, m, a, r, g), h)
    case Con{+e, +rest} Nil{} h:
      Empty.absurd(Mp.Gives(Con{e, rest}, Nil{}, Rt.L(j), x, n, bs, ls, m, a, r, g), h)

# the locals before the message are still there after it
def locs.old(vs: Rb.Us(), +bs: S.Bytes(), +ls: T.Mem(), +i: Nat, +w: Nt.Wd, +h: Is(ls, i, w)) -> Is(Mp.Locs(vs, bs, ls), i, w):
  match vs:
    case Nil{}:
      h
    case Con{+v, +rest}:
      +x = {Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))} : Nt.Wd}
      locs.old(rest, S.Plus(bs, S.Field(v)), Nt.Wds.snoc(ls, x), i, w, snoc.old(ls, i, w, x, h))

# and the last one has the place after the message
def locs.new(vs: Rb.Us(), +v: U32, +bs: S.Bytes(), +ls: T.Mem(), +n: Nat, +hn: {Nv.Wds.length(ls) == n : Nat}, +x: Nt.Exp) -> Hp.Ex(Nat, i => Gc.And({Mp.Place(Con{v, vs}, x, n) == Rt.L(i) : Nt.Exp}, Is(Mp.Locs(Con{v, vs}, bs, ls), i, Nt.Wd.num{By.len(Rb.End(Con{v, vs}, bs))}))):
  match vs:
    case Nil{}:
      (n, ({==}, (%hn : Is(Nt.Wds.snoc(ls, Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))}), _, Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))}); snoc.new(ls, Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))}))))
    case Con{+u, +rest}:
      +w = {Nt.Wd.num{By.len(S.Plus(bs, S.Field(v)))} : Nt.Wd}
      locs.new(rest, u, S.Plus(bs, S.Field(v)), Nt.Wds.snoc(ls, w), 1n+n, Equal.trans(Nat, Nv.Wds.length(Nt.Wds.snoc(ls, w)), 1n+Nv.Wds.length(ls), 1n+n, snoc.len(ls, w), Equal.cong(Nat, Nat, k => 1n+k, Nv.Wds.length(ls), n, hn)), Rt.L(n))
