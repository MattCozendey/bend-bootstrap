# A main ends a step with a request
# =================================
#
# At the end of the list a main looks at the status. A request ends the step with a message: the byte address and the length of the bytes.
# LEMMA tell.goes: the pair reads this message, and finds the bytes there. The cells, Reg.next and the words l stay.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_put.bend as P
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../Pair/role.bend as Ro
import ../codec.bend as Cd
import ../message.bend as Me
import ../main.bend as Ma
import ./field_spec.bend as S
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_put.bend as Mp
import ./closed.bend as Cl
import ./main_run.bend as Mr
import ./main_look.bend as Ml

# The code
# --------

def Says(+x: Nt.Exp) -> Nt.Ins:
  Ma.Ret.message(Rt.L(5n), x)

def Tell(+b: Nat) -> Nt.Ins:
  Me.Tell.put(Me.Last.ask(), Me.Entry.request(Ma.Exp.address(Rt.L(1n)), Ma.Exp.length(Rt.L(2n))), Ma.Code.codec(b), Rt.L(5n), Rt.N(0n), 7n, x => _ => Says(x))

def Room(+b: Nat) -> Nt.Ins:
  Ma.Ins.ensure(Rt.L(5n), 8n, 6n, Tell(b))

def Ask(+b: Nat) -> Nt.Ins:
  Nt.Ins.let{Rt.Plus(Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Rt.N(1n)), Room(b)}

# Memory
# ------

# how many words the bytes take
def words.count(xs: S.Bytes()) -> {Nv.Wds.length(Nt.Bytes.words(xs)) == Nt.Byte.words(By.len(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +rest}}}}}}}}:
      Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(Nt.Bytes.words(rest)), Nt.Byte.words(By.len(rest)), words.count(rest))

# the message es at the address c, and the slot sw
def Told(+es: S.Bytes(), +m: List<&2, Nt.Wd>, +c: Nat, +sw: Nt.Wd) -> List<&2, Nt.Wd>:
  Nt.Wds.set(S.Mem.with(es, m, c), 0n, sw)

def told.words(+es: S.Bytes(), +m: List<&2, Nt.Wd>, +c: Nat, +sw: Nt.Wd, +low: Gc.Le(1n, c)) -> By.words(es, Told(es, m, c, sw), c):
  +k = Nt.Byte.words(By.len(es))
  +m2 = S.Mem.with(es, m, c)
  Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Told(es, m, c, sw), c), Hp.Mem.words(k, m2, c), Nt.Bytes.words(es), M.words.high(k, m2, 0n, sw, c, low),
    (%words.count(es) : {Hp.Mem.words(_, m2, c) == Nt.Bytes.words(es) : List<&2, Nt.Wd>}; Hp.put.words(Nt.Bytes.words(es), m, c)))

# words below the message, and not at the address 0
def told.other(+k: Nat, +b: Nat, +es: S.Bytes(), +m: List<&2, Nt.Wd>, +c: Nat, +sw: Nt.Wd, +low: Gc.Le(1n, b), +le: Gc.Le(Nat.add(k, b), c)) -> {Hp.Mem.words(k, Told(es, m, c, sw), b) == Hp.Mem.words(k, m, b) : List<&2, Nt.Wd>}:
  +m2 = S.Mem.with(es, m, c)
  Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Told(es, m, c, sw), b), Hp.Mem.words(k, m2, b), Hp.Mem.words(k, m, b), M.words.high(k, m2, 0n, sw, b, low), M.put.low(Nt.Bytes.words(es), k, m, c, b, le))

def told.stay(l: Mr.Lw, +es: S.Bytes(), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +r2: Gc.Regs, +g2: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +c: Nat, +sw: Nt.Wd, low: Gc.Le(1n, Mr.Lw.at(l)), un: Mr.Under(l, c)) -> Mr.Stay(Ss.Here{m, r, g, new, old}, Ss.Here{Told(es, m, c, sw), r2, g2, new, old}, l):
  match l:
    case Mr.Lw{+b, +k}:
      told.other(k, b, es, m, c, sw, low, un)

def told.keeps(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +es: S.Bytes(), +m: List<&2, Nt.Wd>, +c: Nat, +sw: Nt.Wd, +from: Gc.Le(Hp.Regs.free(y, r), c)) -> Ah.Keeps(m, new, old, Told(es, m, c, sw), new, old):
  +vs = Nt.Bytes.words(es)
  +n = Nv.Wds.length(vs)
  +m2 = S.Mem.with(es, m, c)
  +ap = Hp.apart.free(y, fine, r, new, old, fit, c, n, from)
  +c4 = {L.fst(Gc.Le(4n, c), Gc.And(Hp.Spots.apart(new, c, n), Hp.Spots.apart(old, c, n)), ap) : Gc.Le(4n, c)}
  +ab = L.snd(Gc.Le(4n, c), Gc.And(Hp.Spots.apart(new, c, n), Hp.Spots.apart(old, c, n)), ap)
  Ah.keeps.trans(m, new, old, m2, new, old, Told(es, m, c, sw), new, old, Ah.put(m, new, old, vs, c, c4, L.fst(Hp.Spots.apart(new, c, n), Hp.Spots.apart(old, c, n), ab), L.snd(Hp.Spots.apart(new, c, n), Hp.Spots.apart(old, c, n), ab)), Dz.zero.keeps(y, fine, r, new, old, fit, m2, sw))

def told.flats(+es: S.Bytes(), +m: List<&2, Nt.Wd>, +c: Nat, +sw: Nt.Wd, +max: Nat, +low: Gc.Le(4n, c), +flats: Ah.Flats(m, max)) -> Ah.Flats(Told(es, m, c, sw), max):
  +m2 = S.Mem.with(es, m, c)
  Ah.flats.move(m2, Told(es, m, c, sw), max, Dz.two.same(m2, sw), Ah.flats.put(Nt.Bytes.words(es), m, c, max, low, flats))

# Expressions
# -----------

def sub.zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def num.exp(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +i: Nat, +a: Nat, +g: {Nt.Wds.get(ls, i) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +fit: {Nt.Nat.fits(a) == True{} : Bool}) -> {Nt.State.exp(Ss.Here.state(h), Rt.Num(Rt.L(i)), ls) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}:
  Rk.exp.op(h, Nt.Op.span{}, Rt.L(i), Rt.A(0n), ls, Nt.Wd.adr{a}, Nt.Wd.adr{0n}, Some{Nt.Wd.num{a}}, Rk.exp.loc(h, i, ls, Nt.Wd.adr{a}, g), Rk.exp.imm(h, Nt.Wd.adr{0n}, ls),
    (%sub.zero(a) : {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{a}, Nt.Wd.adr{0n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; O.span(a, 0n, K.le.of_zero(a), (%Equal.sym(Nat, Nat.sub(a, 0n), a, sub.zero(a)) : {Nt.Nat.fits(_) == True{} : Bool}; fit))))

def u32.of(u: U32) -> {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.u32.of(True{}, u), w => Nt.Wd.fit(w)) == Some{S.Wd.u32(u)} : Maybe<&2, Nt.Wd>}:
  match u:
    case U32{_}:
      {==}

def u32.op(+n: Nat, +fit: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.u32_of_num{}, Nt.Wd.num{n}, Nt.Wd.none{}) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Nat.fits(n), True{}, fit) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.u32.of(_, U32.from_nat(n)), w => Nt.Wd.fit(w)) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}
  u32.of(U32.from_nat(n))

def address.exp(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +a: Nat, +g: {Nt.Wds.get(ls, 1n) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +fit: {Nt.Nat.fits(a) == True{} : Bool}, +f8: {Nt.Nat.fits(Db.eight(a)) == True{} : Bool}) -> {Nt.State.exp(Ss.Here.state(h), Ma.Exp.address(Rt.L(1n)), ls) == Some{S.Wd.u32(U32.from_nat(Db.eight(a)))} : Maybe<&2, Nt.Wd>}:
  +n = Nat.mul(8n, a)
  +fm = {(%Ml.eight.mul(a) : {Nt.Nat.fits(_) == True{} : Bool}; f8) : {Nt.Nat.fits(n) == True{} : Bool}}
  %Equal.sym(Nat, Db.eight(a), n, Ml.eight.mul(a)) : {Nt.State.exp(Ss.Here.state(h), Ma.Exp.address(Rt.L(1n)), ls) == Some{S.Wd.u32(U32.from_nat(_))} : Maybe<&2, Nt.Wd>}
  Rk.exp.op(h, Nt.Op.u32_of_num{}, Nt.Exp.op{Nt.Op.mul{}, Rt.Num(Rt.L(1n)), Rt.N(8n)}, Sl.Exp.any(), ls, Nt.Wd.num{n}, Nt.Wd.none{}, Some{S.Wd.u32(U32.from_nat(n))},
    Rk.exp.op(h, Nt.Op.mul{}, Rt.Num(Rt.L(1n)), Rt.N(8n), ls, Nt.Wd.num{a}, Nt.Wd.num{8n}, Some{Nt.Wd.num{n}}, num.exp(h, ls, 1n, a, g, fit), Rk.exp.imm(h, Nt.Wd.num{8n}, ls), O.fit.yes(Nt.Wd.num{n}, Nt.Nat.fits(n), fm)), Rk.exp.imm(h, Nt.Wd.none{}, ls),
    u32.op(n, fm))

def length.exp(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +n: Nat, +g: {Nt.Wds.get(ls, 2n) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, +fit: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.State.exp(Ss.Here.state(h), Ma.Exp.length(Rt.L(2n)), ls) == Some{S.Wd.u32(U32.from_nat(n))} : Maybe<&2, Nt.Wd>}:
  Rk.exp.op(h, Nt.Op.u32_of_num{}, Rt.L(2n), Sl.Exp.any(), ls, Nt.Wd.num{n}, Nt.Wd.none{}, Some{S.Wd.u32(U32.from_nat(n))}, Rk.exp.loc(h, 2n, ls, Nt.Wd.num{n}, g), Rk.exp.imm(h, Nt.Wd.none{}, ls), u32.op(n, fit))

def three(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +x: Nt.Exp, +e: Nt.Exp, +c: Nat, +n: Nat, +w: Nt.Wd, +g: {Nt.Wds.get(ls, 5n) == Some{Nt.Wd.adr{c}} : Maybe<&2, Nt.Wd>}, ex: {Nt.State.exp(Ss.Here.state(h), x, ls) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, ee: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(Ss.Here.state(h), [Rt.L(5n), x, e], ls) == Some{[Nt.Wd.adr{c}, Nt.Wd.num{n}, w]} : Maybe<&2, List<&2, Nt.Wd>>}:
  Rk.exps.con(h, Rt.L(5n), [x, e], ls, Nt.Wd.adr{c}, [Nt.Wd.num{n}, w], Rk.exp.loc(h, 5n, ls, Nt.Wd.adr{c}, g), Rk.exps.con(h, x, [e], ls, Nt.Wd.num{n}, [w], ex, Rk.exps.con(h, e, Nil{}, ls, w, Nil{}, ee, Rk.exps.nil(h, ls))))

# The message
# -----------

def Locals(+w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +c: Nat) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.adr{a}, Nt.Wd.num{n}, st1, w4, Nt.Wd.adr{c}]

def Fields() -> List<&2, Nt.Exp>:
  Con{Cd.Fields.size(Me.Last.ask()), List.append(&2, Nt.Exp, Me.Last.ask(), Me.Entry.request(Ma.Exp.address(Rt.L(1n)), Ma.Exp.length(Rt.L(2n))))}

# the bytes after the first fields
def B1() -> S.Bytes():
  S.Plus(Nil{}, S.Field(1))

def B2() -> S.Bytes():
  S.Plus(B1(), S.Field(0))

def B3(+b: Nat) -> S.Bytes():
  S.Plus(B2(), S.Field(U32.from_nat(b)))

def B4(+b: Nat, +n: Nat) -> S.Bytes():
  S.Plus(B3(b), S.Field(U32.from_nat(n)))

def B5(+b: Nat, +n: Nat) -> S.Bytes():
  S.Plus(B4(b, n), S.Field(0))

def Len(+bs: S.Bytes()) -> Nt.Wd:
  Nt.Wd.num{By.len(bs)}

# the fields give the numbers of the message
def gives(+w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +f8: {Nt.Nat.fits(Db.eight(a)) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}) ->
  Mp.Gives(Fields(), Ml.Ask.nums(Db.eight(a), n), Rt.L(5n), Rt.N(0n), 7n, Nil{}, List.append(&2, Nt.Wd, Locals(w, a, n, st1, w4, c), [Nt.Wd.num{0n}]), m, c, r, g):
  +b = Db.eight(a)
  +l0 = List.append(&2, Nt.Wd, Locals(w, a, n, st1, w4, c), [Nt.Wd.num{0n}])
  +l1 = List.append(&2, Nt.Wd, Locals(w, a, n, st1, w4, c), [Nt.Wd.num{0n}, Len(B1())])
  +l2 = List.append(&2, Nt.Wd, Locals(w, a, n, st1, w4, c), [Nt.Wd.num{0n}, Len(B1()), Len(B2())])
  +l3 = List.append(&2, Nt.Wd, Locals(w, a, n, st1, w4, c), [Nt.Wd.num{0n}, Len(B1()), Len(B2()), Len(B3(b))])
  +l4 = List.append(&2, Nt.Wd, Locals(w, a, n, st1, w4, c), [Nt.Wd.num{0n}, Len(B1()), Len(B2()), Len(B3(b)), Len(B4(b, n))])
  +h0 = {Ss.Here{S.Mem.with(Nil{}, m, c), r, g, new, old} : Ss.Here}
  +h1 = {Ss.Here{S.Mem.with(B1(), m, c), r, g, new, old} : Ss.Here}
  +h2 = {Ss.Here{S.Mem.with(B2(), m, c), r, g, new, old} : Ss.Here}
  +h3 = {Ss.Here{S.Mem.with(B3(b), m, c), r, g, new, old} : Ss.Here}
  +h4 = {Ss.Here{S.Mem.with(B4(b, n), m, c), r, g, new, old} : Ss.Here}
  (three(h0, l0, Rt.N(0n), Cd.Fields.size(Me.Last.ask()), c, 0n, S.Wd.u32(1), {==}, Rk.exp.imm(h0, Nt.Wd.num{0n}, l0), {==}),
    (three(h1, l1, Rt.L(7n), Cd.Exp.u32(0), c, By.len(B1()), S.Wd.u32(0), {==}, Rk.exp.loc(h1, 7n, l1, Len(B1()), {==}), Rk.exp.imm(h1, S.Wd.u32(0), l1)),
      (three(h2, l2, Rt.L(8n), Ma.Exp.address(Rt.L(1n)), c, By.len(B2()), S.Wd.u32(U32.from_nat(b)), {==}, Rk.exp.loc(h2, 8n, l2, Len(B2()), {==}), address.exp(h2, l2, a, {==}, fa, f8)),
        (three(h3, l3, Rt.L(9n), Ma.Exp.length(Rt.L(2n)), c, By.len(B3(b)), S.Wd.u32(U32.from_nat(n)), {==}, Rk.exp.loc(h3, 9n, l3, Len(B3(b)), {==}), length.exp(h3, l3, n, {==}, fn)),
          (three(h4, l4, Rt.L(10n), Cd.Exp.u32(0), c, By.len(B4(b, n)), S.Wd.u32(0), {==}, Rk.exp.loc(h4, 10n, l4, Len(B4(b, n)), {==}), Rk.exp.imm(h4, S.Wd.u32(0), l4)), Unit{})))))

# the message is put, then the slot
def tell.does(+b: Nat, +gs: Cl.Funs(), +fw: Mf.Writes(Ma.Code.codec(b), gs), +p: Nat, +steps: Gc.Le(5n, p), +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +f8: {Nt.Nat.fits(Db.eight(a)) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool},
  +end: Nat, +room: S.Room(Rb.End(Ml.Ask.nums(Db.eight(a), n), Nil{}), c, end, g), +c8: {Nt.Nat.fits8(c) == True{} : Bool}, +fl: {Nt.Nat.fits(By.len(Rb.End(Ml.Ask.nums(Db.eight(a), n), Nil{}))) == True{} : Bool},
  +put: {Nt.State.store(Hp.State.of(S.Mem.with(Rb.End(Ml.Ask.nums(Db.eight(a), n), Nil{}), m, c), r, g), 0n, Nt.Wd.slot{c, By.len(Rb.End(Ml.Ask.nums(Db.eight(a), n), Nil{}))}) == Some{Hp.State.of(Told(Rb.End(Ml.Ask.nums(Db.eight(a), n), Nil{}), m, c, Nt.Wd.slot{c, By.len(Rb.End(Ml.Ask.nums(Db.eight(a), n), Nil{}))}), r, g)} : Maybe<&2, Nt.State>}) ->
  Do.Does(Tell(b), p, List.append(&2, Nt.Wd, Locals(w, a, n, st1, w4, c), [Nt.Wd.num{0n}]), Hp.State.of(m, r, g), gs, Nt.Res.ret{Nt.Status.more(), Hp.State.of(Told(Rb.End(Ml.Ask.nums(Db.eight(a), n), Nil{}), m, c, Nt.Wd.slot{c, By.len(Rb.End(Ml.Ask.nums(Db.eight(a), n), Nil{}))}), r, g)}):
  +b0 = Db.eight(a)
  +vs = Ml.Ask.nums(b0, n)
  +es = Rb.End(vs, Nil{})
  +sw = {Nt.Wd.slot{c, By.len(es)} : Nt.Wd}
  +t = Hp.State.of(Told(es, m, c, sw), r, g)
  +l0 = List.append(&2, Nt.Wd, Locals(w, a, n, st1, w4, c), [Nt.Wd.num{0n}])
  +l5 = List.append(&2, Nt.Wd, Locals(w, a, n, st1, w4, c), [Nt.Wd.num{0n}, Len(B1()), Len(B2()), Len(B3(b0)), Len(B4(b0, n)), Len(B5(b0, n))])
  +h = {Ss.Here{S.Mem.with(es, m, c), r, g, new, old} : Ss.Here}
  Mp.put.does(Fields(), vs, Ma.Code.codec(b), Rt.L(5n), Rt.N(0n), 7n, x => _ => Says(x), Nil{}, l0, m, c, r, g, end, p, gs, Nt.Res.ret{Nt.Status.more(), t}, fw, gives(w, a, n, st1, w4, c, m, r, g, new, old, fa, f8, fn), room, steps,
    (0n, (sw, (t, ({==}, (Rk.exp.op(h, Nt.Op.slot{}, Rt.L(5n), Rt.L(11n), l5, Nt.Wd.adr{c}, Len(es), Some{sw}, Rk.exp.loc(h, 5n, l5, Nt.Wd.adr{c}, {==}), Rk.exp.loc(h, 11n, l5, Len(es), {==}), Dz.slot.op(c, By.len(es), c8, fl)), (put, (Nt.Status.more(), ({==}, {==})))))))))
