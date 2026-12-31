# roles: one command of a main
# ============================
#
# The code of Fun.commands for each command that brings no input: it comes to the next command, with the slots, the cells and the offers that
# Pair/role.bend says. The commands with an input are in main_row_input.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../pays.bend as Py
import ../main.bend as Ma
import ./names_spec.bend as Ns
import ./field_spec.bend as S
import ./row_bytes.bend as Rb
import ./says_row.bend as Sr
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./commands_evict.bend as Ev
import ./read_words.bend as Rw
import ./read_held.bend as Rh
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as C
import ./commands_state.bend as V
import ./commands_read.bend as Rd
import ./commands_handle_spec.bend as Hs
import ./commands_handle.bend as Ha
import ./main_row_spec.bend as Ms
import ./main_talk.bend as Mt
import ./main_row_state.bend as St

# The program
# -----------

# the program fs of the role, with the numbers from b on. ns, us: the names of the program and its functions
type Prog is Data:
  Prog{b: Nat, pays: Py.Pays, fs: R.Funs(), ns: Nm.Names, us: List<&2, B.Func>}

def P.b(p: Prog) -> Nat:
  match p:
    case Prog{b, _, _, _, _}: b

def P.pays(p: Prog) -> Py.Pays:
  match p:
    case Prog{_, pays, _, _, _}: pays

def P.fs(p: Prog) -> R.Funs():
  match p:
    case Prog{_, _, fs, _, _}: fs

def P.ns(p: Prog) -> Nm.Names:
  match p:
    case Prog{_, _, _, ns, _}: ns

def P.us(p: Prog) -> List<&2, B.Func>:
  match p:
    case Prog{_, _, _, _, us}: us

def Ki(+p: Prog) -> Hs.Kit:
  +b = P.b(p)
  Hs.Kit{P.fs(p), Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), P.ns(p), P.us(p), Rd.Taker.none{}}

def Linked(+p: Prog, +v: V.Env) -> Data:
  Gc.And(Gc.And({Nt.Fun.find(P.fs(p), Nt.Fn.rt{Ma.Code.commands(P.b(p))}) == Some{Ma.Fun.commands(P.b(p), P.pays(p))} : Maybe<&2, Nt.Fun>}, {Nt.Fun.find(P.fs(p), Nt.Fn.rt{Ma.Code.input(P.b(p))}) == Some{Ma.Fun.input(P.b(p))} : Maybe<&2, Nt.Fun>}),
    Hs.Linked(Ki(p), v))

def linked.commands(+p: Prog, +v: V.Env, fd: Linked(p, v)) -> {Nt.Fun.find(P.fs(p), Nt.Fn.rt{Ma.Code.commands(P.b(p))}) == Some{Ma.Fun.commands(P.b(p), P.pays(p))} : Maybe<&2, Nt.Fun>}:
  ((x, _), _) = fd
  x

def linked.input(+p: Prog, +v: V.Env, fd: Linked(p, v)) -> {Nt.Fun.find(P.fs(p), Nt.Fn.rt{Ma.Code.input(P.b(p))}) == Some{Ma.Fun.input(P.b(p))} : Maybe<&2, Nt.Fun>}:
  ((_, x), _) = fd
  x

def linked.kit(+p: Prog, +v: V.Env, fd: Linked(p, v)) -> Hs.Linked(Ki(p), v):
  (_, x) = fd
  x

# The code
# --------

def Next(+b: Nat) -> Nt.Ins:
  Ma.Go.commands(b, Ma.Exp.next())

def Bytes(+b: Nat) -> Nt.Ins:
  Cd.Field.get(Ma.Code.codec(b), Rt.L(0n), Rt.L(3n), Nt.Ins.let{Ma.Exp.next(), Nt.Ins.let{Nt.Exp.op{Nt.Op.add{}, Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(4n))},
    Nt.Ins.call{Ma.Code.input(b), [Rt.L(0n), Rt.L(5n), Rt.L(6n), Rt.W(Nt.Wd.ctor{Pg.Program.name.nil()})], Ma.Low.put(Ma.Word.at(), Rt.L(7n), Ma.Go.commands(b, Rt.L(6n)))}}})

def Begin(+b: Nat, +pays: Py.Pays) -> Nt.Ins:
  Ma.Low.put(Ma.Dist.at(), Rt.N(Py.Pays.work(pays)), Ma.Low.put(Ma.Most.at(), Rt.N(Py.Pays.least(pays)), Ma.Low.put(Ma.Ticket.at(), Rt.N(1n), Ma.Low.put(Ma.Rest.at(), Rt.N(0n), Nt.Ins.store{Rt.A(Rt.Bottom.frame()), 0n, Rt.W(Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}),
    Nt.Ins.store{Rt.A(Rt.Bottom.frame()), 1n, Rt.W(Nt.Wd.none{}), Bytes(b)}}))))

def Local(+b: Nat) -> Nt.Ins:
  Cd.Field.get(Ma.Code.codec(b), Rt.L(0n), Rt.L(3n), Ss.Slot.put(Ma.Code.slots(b), Ss.Slot.ticket(Rt.L(4n)), Ss.State.local{}, Rt.W(Nt.Wd.nil{}), Next(b)))

def Got(+b: Nat) -> Nt.Ins:
  Ss.Slot.put(Ma.Code.slots(b), Ss.Slot.ticket(Rt.L(4n)), Ss.State.value{}, Rt.L(7n), Next(b))

def Handle(+b: Nat) -> Nt.Ins:
  Nt.Ins.call{Cm.Code.handle(Ma.Code.reads(b)), [Rt.L(0n), Ma.Exp.next(), Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(6n))], Rt.If1(Nt.Test.none{}, Rt.L(7n), Ma.Ret.none(), Got(b))}

def Value(+b: Nat) -> Nt.Ins:
  +c = Ma.Code.codec(b)
  Cd.Field.get(c, Rt.L(0n), Rt.L(3n), Cd.Field.get(c, Rt.L(0n), Ma.Exp.next(), Cd.Field.get(c, Rt.L(0n), Ma.Exp.next(), Handle(b))))

def Evict(+b: Nat) -> Nt.Ins:
  Cd.Field.get(Ma.Code.codec(b), Rt.L(0n), Rt.L(3n), Nt.Ins.call{Cm.Code.evict(Ma.Code.reads(b)), [Rt.L(0n), Ma.Exp.next(), Rt.Op1(Nt.Op.num{}, Rt.L(4n))], Ma.Go.commands(b, Rt.L(5n))})

def Hint(+b: Nat) -> Nt.Ins:
  Ma.Go.commands(b, Rt.L(3n))

def Tests(+b: Nat, +pays: Py.Pays) -> Nt.Ins:
  Ma.Tag.if(0, Rt.Go(Ma.Code.act(b), []), Ma.Tag.if(6, Local(b), Ma.Tag.if(7, Value(b), Ma.Tag.if(9, Evict(b), Ma.Tag.if(11, Hint(b), Ma.Tag.if(12, Hint(b), Ma.Tag.if(2, Bytes(b), Ma.Tag.if(1, Begin(b, pays), Ma.Ret.none()))))))))

# A command
# ---------

# the commands from the place x on
def Run(+p: Prog, +v: V.Env, +q: Nat, +x: Nat, +h: Nat, +m: T.Mem()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Ma.Code.commands(P.b(p))}, [Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{x}], Hs.At(v, h, m), P.fs(p))

# the locals after the tag w
def Tagged(+v: V.Env, +bs: S.Bytes(), +w: U32) -> T.Mem():
  [Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(w), Nt.Wd.num{By.len(S.Plus(bs, S.Field(w)))}]

def next.is(+v: V.Env, +ok: V.Ok(v), +h: Nat, +f: Ha.Fits(v, h), +bs: S.Bytes(), +w: U32, +m: T.Mem(), +ls: T.Mem()) -> {Nt.State.exp(Hs.At(v, h, Ev.Read.mem(w, bs, m)), Cm.Exp.next(), ls) == Some{Nt.Wd.num{By.len(S.Plus(bs, S.Field(w)))}} : Maybe<&2, Nt.Wd>}:
  +w2 = {Nt.Wd.num{By.len(S.Plus(bs, S.Field(w)))} : Nt.Wd}
  Ev.next.exp(Ev.Read.mem(w, bs, m), V.E.at(v, h), V.E.g(v), V.E.end(v), Ha.ok.end(v, ok), Ha.ok.low(v, ok, h, f), w2, ls, Me.get.same(m, 24n, w2))

# FACT: a command starts with its tag
def tag.run(+p: Prog, +v: V.Env, +ok: V.Ok(v), +fd: Linked(p, v), +u: Nat, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: V.Held(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +w: U32, +cs: S.Bytes(), +e: Ha.Cuts(v, bs, Rb.Name(w, cs)), +steps: Gc.Le(5n, u), +z: Nt.Res,
  d: Do.Does(Tests(P.b(p), P.pays(p)), u, Tagged(v, bs, w), Hs.At(v, h, Ev.Read.mem(w, bs, m)), P.fs(p), z)) -> {Run(p, v, 1n+u, By.len(bs), h, m) == z : Nt.Res}:
  +ls = {[Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{By.len(bs)}] : T.Mem()}
  Do.fun.run(Ma.Fun.commands(P.b(p), P.pays(p)), u, ls, Hs.At(v, h, m), P.fs(p), z, linked.commands(p, v, fd), {==},
    Ha.after.field(Ki(p), v, ok, linked.kit(p, v, fd), u, Rt.L(1n), Nt.Ins.let{Ma.Exp.next(), Tests(P.b(p), P.pays(p))}, ls, got, h, m, new, old, ss, xs, f, t, bs, w, cs, e, steps, {==}, z,
      (Nt.Wd.num{By.len(S.Plus(bs, S.Field(w)))}, (next.is(v, ok, h, f, bs, w, m, Nt.Wds.snoc(ls, S.Wd.u32(w))), d))))

# What stays
# ----------

# from one command to the next one, but for the input
def Near(+m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots()) -> Data:
  Gc.And(St.Moves(m, new, old, n, new2, old2), {Nt.Mem.get(n, 27n) == Nt.Mem.get(m, 27n) : Nt.Wd})

def near.held(+v: V.Env, +lo: Gc.Le(39n, V.E.a(v)), +n: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +ss0: H.Seens(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: V.Held(St.En(v, n, m0, new0, old0, ss0), got, h, m, new, old, ss, xs)) ->
  Near(m0, new0, old0, m, new, old):
  (St.held.moves(v, lo, n, m0, new0, old0, ss0, got, h, m, new, old, ss, xs, t), St.held.low.at(v, n, m0, new0, old0, ss0, got, h, m, new, old, ss, xs, 27n, K.le.trans(28n, 39n, V.E.a(v), {==}, lo), {==}, t))

def moves.trans(+m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +o: T.Mem(), +new3: C.Spots(), +old3: C.Spots(), a: St.Moves(m, new, old, n, new2, old2), b: St.Moves(n, new2, old2, o, new3, old3)) -> St.Moves(m, new, old, o, new3, old3):
  match a b:
    case Tuple{ka, sa} Tuple{kb, sb}: (Ah.keeps.trans(m, new, old, n, new2, old2, o, new3, old3, ka, kb), St.same.trans(m, n, o, sa, sb))

def near.trans(+m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +o: T.Mem(), +new3: C.Spots(), +old3: C.Spots(), a: Near(m, new, old, n, new2, old2), b: Near(n, new2, old2, o, new3, old3)) -> Near(m, new, old, o, new3, old3):
  match a b:
    case Tuple{ma, ea} Tuple{mb, eb}: (moves.trans(m, new, old, n, new2, old2, o, new3, old3, ma, mb), Equal.trans(Nt.Wd, Nt.Mem.get(o, 27n), Nt.Mem.get(n, 27n), Nt.Mem.get(m, 27n), eb, ea))

# the run z is that of the commands cs, with the cells got and the offers ms, of which open are open
def Comes(+p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +z: Nt.Res) -> Data:
  Hp.Ex(S.Bytes(), bs => Hp.Ex(Nat, i => Hp.Ex(T.Mem(), n => Hp.Ex(C.Spots(), new2 => Hp.Ex(C.Spots(), old2 => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs =>
    Gc.And({z == Run(p, v, u, By.len(bs), i, n) : Nt.Res}, Gc.And(Gc.And(Gc.And(Gc.Le(h, i), Gc.Le(i, top)), Ha.Cuts(v, bs, cs)), Gc.And(St.Core(v, got, i, n, new2, old2, ss, xs), Gc.And(Near(m, new, old, n, new2, old2), H.Mines.seen(ms, open, ss))))))))))))

# the tickets keep their slots
def evens.same(n: Nat, +ss: H.Seens(), +tt: H.Seens(), h: C.Evens(n, ss, tt)) -> Mt.Same(n, ss, tt):
  match n h:
    case 0n _: Unit{}
    case 1n+(+p) Tuple{e, r}: (e, evens.same(p, ss, tt, r))

# what a run that touches no ticket gives
def comes.held(+p: Prog, +v: V.Env, +lo: Gc.Le(39n, V.E.a(v)), +u: Nat, +ms: Mt.Mines(), +open: Mt.Opens(), +got: Pr.Blocks(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +bs: S.Bytes(), +i: Nat, +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +tt: H.Seens(), +ys: T.Slots(), +hi: Gc.And(Gc.Le(h, i), Gc.Le(i, top)), +e: Ha.Cuts(v, bs, cs),
  +t: V.Held(St.En(v, 1n+Mt.Len(ms), m, new, old, ss), got, i, n, new2, old2, tt, ys), g: H.Mines.seen(ms, open, ss)) -> Comes(p, v, u, got, ms, open, cs, h, top, m, new, old, Run(p, v, u, By.len(bs), i, n)):
  +k = {1n+Mt.Len(ms) : Nat}
  (bs, (i, (n, (new2, (old2, (tt, (ys, ({==}, ((hi, e), (St.core.of(v, k, m, new, old, ss, got, i, n, new2, old2, tt, ys, t), (near.held(v, lo, k, m, new, old, ss, got, i, n, new2, old2, tt, ys, t),
    Mt.seen.keep(ms, open, ss, tt, evens.same(k, ss, tt, St.held.evens(v, k, m, new, old, ss, got, i, n, new2, old2, tt, ys, t)), g))))))))))))

def comes.eq(+p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +y: Nt.Res, +z: Nt.Res, +e: {y == z : Nt.Res}, g: Comes(p, v, u, got, ms, open, cs, h, top, m, new, old, z)) -> Comes(p, v, u, got, ms, open, cs, h, top, m, new, old, y):
  %Equal.sym(Nt.Res, y, z, e) : Comes(p, v, u, got, ms, open, cs, h, top, m, new, old, _)
  g

# A hint
# ------

def Hint.args(+v: V.Env, +bs: S.Bytes()) -> T.Mem():
  [Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{By.len(bs)}]

def hint.does(yes: Bool, +p: Prog, +v: V.Env, +u: Nat, +bs: S.Bytes(), +h: Nat, +m: T.Mem()) ->
  Do.Does(Tests(P.b(p), P.pays(p)), u, Tagged(v, bs, Bool.pick(U32, yes, 11, 12)), Hs.At(v, h, m), P.fs(p), Run(p, v, u, By.len(S.Plus(bs, S.Field(Bool.pick(U32, yes, 11, 12)))), h, m)):
  match yes:
    case True{}: Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, (Hint.args(v, S.Plus(bs, S.Field(11))), ({==}, {==})))})})})})}
    case False{}: Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, (Hint.args(v, S.Plus(bs, S.Field(12))), ({==}, {==})))})})})})})}

# FACT: a hint changes nothing
def hint.run(+yes: Bool, +p: Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Linked(p, v), +u: Nat, +ms: Mt.Mines(), +open: Mt.Opens(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: St.Core(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +cs: S.Bytes(),
  +e: Ha.Cuts(v, bs, Rb.Name(Bool.pick(U32, yes, 11, 12), cs)), +steps: Gc.Le(5n, u), g: H.Mines.seen(ms, open, ss)) -> Comes(p, v, u, got, ms, open, cs, h, h, m, new, old, Run(p, v, 1n+u, By.len(bs), h, m)):
  +w = Bool.pick(U32, yes, 11, 12)
  +bs1 = S.Plus(bs, S.Field(w))
  +k = {1n+Mt.Len(ms) : Nat}
  +v1 = {St.En(v, k, m, new, old, ss) : V.Env}
  +t1 = {St.core.to(v, k, got, h, m, new, old, ss, xs, t) : V.Held(v1, got, h, m, new, old, ss, xs)}
  +n = {Ev.Read.mem(w, bs, m) : T.Mem()}
  comes.eq(p, v, u, got, ms, open, cs, h, h, m, new, old, Run(p, v, 1n+u, By.len(bs), h, m), Run(p, v, u, By.len(bs1), h, n), tag.run(p, v1, ok, fd, u, got, h, m, new, old, ss, xs, f, t1, bs, w, cs, e, steps, Run(p, v, u, By.len(bs1), h, n), hint.does(yes, p, v, u, bs, h, n)),
    comes.held(p, v, lo, u, ms, open, got, cs, h, h, m, new, old, ss, bs1, h, n, new, old, ss, xs, (K.le.refl(h), K.le.refl(h)), Ha.cuts.name(v, bs, w, cs, e), Ha.held.field(v1, ok, got, h, m, new, old, ss, xs, t1, bs, w), g))

# Cells that go
# -------------

def Gone.seen(ns: List<&2, U32>, +ss: H.Seens(), +xs: T.Slots()) -> H.Seens():
  match ns:
    case Nil{}: ss
    case Con{+k, rest}:
      +b = Nat.is_lt(Nu.Cell(k), T.Len(xs))
      Gone.seen(rest, Ts.Free(b, ss, Nu.Cell(k)), Fe.Free(b, xs, Nu.Cell(k)))

def Gone.slots(ns: List<&2, U32>, +xs: T.Slots()) -> T.Slots():
  match ns:
    case Nil{}: xs
    case Con{+k, rest}: Gone.slots(rest, Fe.Free(Nat.is_lt(Nu.Cell(k), T.Len(xs)), xs, Nu.Cell(k)))

def held.gone(ns: List<&2, U32>, +v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +bs: S.Bytes(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: V.Held(v, got, h, m, new, old, ss, xs)) ->
  V.Held(v, got, h, Ev.Evict.mem(ns, bs, xs, m, V.E.a(v), V.E.c(v)), new, old, Gone.seen(ns, ss, xs), Gone.slots(ns, xs)):
  match ns:
    case Nil{}: t
    case Con{+k, +rest}:
      +b = Nat.is_lt(Nu.Cell(k), T.Len(xs))
      +t1 = {Ha.held.field(v, ok, got, h, m, new, old, ss, xs, t, bs, k) : V.Held(v, got, h, Ev.Read.mem(k, bs, m), new, old, ss, xs)}
      held.gone(rest, v, ok, got, h, S.Plus(bs, S.Field(k)), Ev.Step.mem(k, bs, xs, m, V.E.a(v), V.E.c(v)), new, old, Ts.Free(b, ss, Nu.Cell(k)), Fe.Free(b, xs, Nu.Cell(k)),
        St.held.free(v, ok, got, h, Ev.Read.mem(k, bs, m), new, old, ss, xs, k, b, {==}, V.held.quiet(v, ok, got, h, Ev.Read.mem(k, bs, m), new, old, ss, xs, t1), t1))

# the cells of a talk that has fewer of them
def held.cut(ns: List<&2, U32>, +v: V.Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: V.Held(v, got, h, m, new, old, ss, xs)) -> V.Held(v, Pr.Table.cut(~B.Item, ns, got), h, m, new, old, ss, xs):
  match t:
    case Tuple{live, Tuple{keeps, Tuple{table, Tuple{seen, Tuple{evens, Tuple{lows, Tuple{words, up}}}}}}}: (live, (keeps, (table, (Ts.got.cut(ns, got, V.E.cs(v), ss, seen), (evens, (lows, (words, up)))))))

def fun.evict(+p: Prog, +v: V.Env, fd: Hs.Linked(Ki(p), v)) -> {Nt.Fun.find(P.fs(p), Nt.Fn.rt{Cm.Code.evict(Ma.Code.reads(P.b(p)))}) == Some{Cm.Fun.evict(Hs.Ways(Ki(p), v))} : Maybe<&2, Nt.Fun>}:
  (((_, (_, (x, _))), _), _) = fd
  x

def found.evict(+p: Prog, +v: V.Env, +fd: Linked(p, v)) -> Ev.Found(Ma.Code.reads(P.b(p)), Ma.Code.codec(P.b(p)), Ma.Code.block(P.b(p)), Ma.Code.slots(P.b(p)), V.E.a(v), V.E.c(v), P.fs(p)):
  +k = {linked.kit(p, v, fd) : Hs.Linked(Ki(p), v)}
  (fun.evict(p, v, k), (L.snd({Nt.Fun.find(P.fs(p), Nt.Fn.rt{Cm.Code.kids(Ma.Code.reads(P.b(p)))}) == Some{Cm.Fun.kids(Hs.Ways(Ki(p), v))} : Maybe<&2, Nt.Fun>}, {Nt.Fun.find(P.fs(p), Nt.Fn.rt{Cd.Code.field.read(Ma.Code.codec(P.b(p)))}) == Some{Cd.Fun.field.read(Ma.Code.codec(P.b(p)))} : Maybe<&2, Nt.Fun>}, Ha.fun.kids(Ki(p), v, k)), (Ha.fun.free(Ki(p), v, k), Ha.fun.trim(Ki(p), v, k))))

def evict.args(+v: V.Env, +ok: V.Ok(v), +h: Nat, +f: Ha.Fits(v, h), +bs: S.Bytes(), +w: U32, +m: T.Mem(), +n: Nat, +x: U32, +ex: {U32.to_nat(x) == n : Nat}) ->
  {Nt.State.exps(Hs.At(v, h, Ev.Read.mem(x, S.Plus(bs, S.Field(w)), m)), [Rt.L(0n), Ma.Exp.next(), Rt.Op1(Nt.Op.num{}, Rt.L(4n))], Nt.Wds.snoc(Tagged(v, bs, w), S.Wd.u32(x))) == Some{Ev.Evict.args(V.E.e(v), S.Plus(S.Plus(bs, S.Field(w)), S.Field(x)), n)} : Maybe<&2, T.Mem()>}:
  +bs1 = S.Plus(bs, S.Field(w))
  +m1 = {Ev.Read.mem(x, bs1, m) : T.Mem()}
  +ls = {Nt.Wds.snoc(Tagged(v, bs, w), S.Wd.u32(x)) : T.Mem()}
  +y = {Nt.Wd.num{By.len(S.Plus(bs1, S.Field(x)))} : Nt.Wd}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hs.At(v, h, m1), Cm.Exp.next(), ls), Some{y}, next.is(v, ok, h, f, bs1, x, m, ls)) :
    {Nt.Wds.cons(Some{Nt.Wd.adr{V.E.e(v)}}, Nt.Wds.cons(_, Nt.Wds.cons(Nt.State.exp(Hs.At(v, h, m1), Rt.Op1(Nt.Op.num{}, Rt.L(4n)), ls), Some{Nil{}}))) == Some{Ev.Evict.args(V.E.e(v), S.Plus(bs1, S.Field(x)), n)} : Maybe<&2, T.Mem()>}
  %ex : {Nt.Wds.cons(Some{Nt.Wd.adr{V.E.e(v)}}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(Nt.State.exp(Hs.At(v, h, m1), Rt.Op1(Nt.Op.num{}, Rt.L(4n)), ls), Some{Nil{}}))) == Some{Ev.Evict.args(V.E.e(v), S.Plus(bs1, S.Field(x)), _)} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hs.At(v, h, m1), Rt.Op1(Nt.Op.num{}, Rt.L(4n)), ls), Some{Nt.Wd.num{U32.to_nat(x)}}, Nu.num.exp(m1, V.E.at(v, h), V.E.g(v), ls, Rt.L(4n), x, {==})) :
    {Nt.Wds.cons(Some{Nt.Wd.adr{V.E.e(v)}}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(_, Some{Nil{}}))) == Some{Ev.Evict.args(V.E.e(v), S.Plus(bs1, S.Field(x)), U32.to_nat(x))} : Maybe<&2, T.Mem()>}
  {==}

# the field of the tag is read. w: the tag, x: the next field
def field.next(+p: Prog, +v: V.Env, +ok: V.Ok(v), +fd: Linked(p, v), +u: Nat, +c: Nt.Ins, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: V.Held(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +w: U32, +x: U32, +cs: S.Bytes(), +e: Ha.Cuts(v, S.Plus(bs, S.Field(w)), Rb.Name(x, cs)), +steps: Gc.Le(5n, u), +z: Nt.Res,
  d: Do.Does(c, u, Nt.Wds.snoc(Tagged(v, bs, w), S.Wd.u32(x)), Hs.At(v, h, Ev.Read.mem(x, S.Plus(bs, S.Field(w)), m)), P.fs(p), z)) -> Do.Does(Cd.Field.get(Ma.Code.codec(P.b(p)), Rt.L(0n), Rt.L(3n), c), u, Tagged(v, bs, w), Hs.At(v, h, m), P.fs(p), z):
  Ha.after.field(Ki(p), v, ok, linked.kit(p, v, fd), u, Rt.L(3n), c, Tagged(v, bs, w), got, h, m, new, old, ss, xs, f, t, S.Plus(bs, S.Field(w)), x, cs, e, steps, {==}, z, d)

def evict.jump(+p: Prog, +v: V.Env, +u: Nat, +bs: S.Bytes(), +w: U32, +x: U32, +cells: List<&2, U32>, +h: Nat, +m: T.Mem()) ->
  Do.Does(Ma.Go.commands(P.b(p), Rt.L(5n)), u, Nt.Wds.snoc(Nt.Wds.snoc(Tagged(v, bs, w), S.Wd.u32(x)), Nt.Wd.num{By.len(Rb.End(cells, S.Plus(S.Plus(bs, S.Field(w)), S.Field(x))))}), Hs.At(v, h, m), P.fs(p), Run(p, v, u, By.len(Rb.End(cells, S.Plus(S.Plus(bs, S.Field(w)), S.Field(x)))), h, m)):
  (Hint.args(v, Rb.End(cells, S.Plus(S.Plus(bs, S.Field(w)), S.Field(x)))), ({==}, {==}))

# FACT: the slots of the cells are free, and the talk has the cells no more
def evict.run(+p: Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Linked(p, v), +u: Nat, +ms: Mt.Mines(), +open: Mt.Opens(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: St.Core(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +cells: List<&2, U32>, +cs: S.Bytes(),
  +e: Ha.Cuts(v, bs, Rb.Name(9, Sr.List.row(cells, cs))), +fits: Gc.Le(1n+List.length(&2, U32, cells), V.E.end(v)), +steps: Gc.Le(Nat.add(List.length(&2, U32, cells), 8n+V.E.c(v)), u), g: H.Mines.seen(ms, open, ss)) ->
  Comes(p, v, u, Pr.Table.cut(~B.Item, cells, got), ms, open, cs, h, h, m, new, old, Run(p, v, 1n+u, By.len(bs), h, m)):
  +n = List.length(&2, U32, cells)
  +x = Sr.Count(n)
  +bs1 = S.Plus(bs, S.Field(9))
  +bs2 = S.Plus(bs1, S.Field(x))
  +bs3 = Rb.End(cells, bs2)
  +k = {1n+Mt.Len(ms) : Nat}
  +v1 = {St.En(v, k, m, new, old, ss) : V.Env}
  +a = V.E.a(v)
  +c = V.E.c(v)
  +m1 = {Ev.Read.mem(9, bs, m) : T.Mem()}
  +m2 = {Ev.Read.mem(x, bs1, m1) : T.Mem()}
  +o = {Ev.Evict.mem(cells, bs2, xs, m2, a, c) : T.Mem()}
  +got2 = {Pr.Table.cut(~B.Item, cells, got) : Pr.Blocks()}
  +t0 = {St.core.to(v, k, got, h, m, new, old, ss, xs, t) : V.Held(v1, got, h, m, new, old, ss, xs)}
  +t1 = {Ha.held.field(v1, ok, got, h, m, new, old, ss, xs, t0, bs, 9) : V.Held(v1, got, h, m1, new, old, ss, xs)}
  +t2 = {Ha.held.field(v1, ok, got, h, m1, new, old, ss, xs, t1, bs1, x) : V.Held(v1, got, h, m2, new, old, ss, xs)}
  +t3 = {held.cut(cells, v1, got, h, o, new, old, Gone.seen(cells, ss, xs), Gone.slots(cells, xs), held.gone(cells, v1, ok, got, h, bs2, m2, new, old, ss, xs, t2)) : V.Held(v1, got2, h, o, new, old, Gone.seen(cells, ss, xs), Gone.slots(cells, xs))}
  +e1 = {Ha.cuts.name(v, bs, 9, Sr.List.row(cells, cs), e) : Ha.Cuts(v, bs1, Sr.List.row(cells, cs))}
  +e2 = {Ha.cuts.name(v, bs1, x, Rb.Names(cells, cs), e1) : Ha.Cuts(v, bs2, Rb.Names(cells, cs))}
  +e3 = {Ha.cuts.names(v, bs2, cells, cs, e2) : Ha.Cuts(v, bs3, cs)}
  +ex = {Ha.count.is(v, ok, h, f, n, bs2, Rb.Names(cells, cs), e2, K.le.trans(n, Nat.add(n, By.len(cs)), By.len(Rb.Names(cells, cs)), K.le.add(n, By.len(cs)), Sr.names.le(cells, cs))) : {U32.to_nat(x) == n : Nat}}
  +s5 = {K.le.trans(5n, 8n+c, u, K.le.of_zero(3n+c), K.le.trans(8n+c, Nat.add(n, 8n+c), u, L.le.up(n, 8n+c), steps)) : Gc.Le(5n, u)}
  +z = {Run(p, v, u, By.len(bs3), h, o) : Nt.Res}
  comes.eq(p, v, u, got2, ms, open, cs, h, h, m, new, old, Run(p, v, 1n+u, By.len(bs), h, m), z,
    tag.run(p, v1, ok, fd, u, got, h, m, new, old, ss, xs, f, t0, bs, 9, Sr.List.row(cells, cs), e, s5, z, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==},
      field.next(p, v1, ok, fd, u, Nt.Ins.call{Cm.Code.evict(Ma.Code.reads(P.b(p))), [Rt.L(0n), Ma.Exp.next(), Rt.Op1(Nt.Op.num{}, Rt.L(4n))], Ma.Go.commands(P.b(p), Rt.L(5n))}, got, h, m1, new, old, ss, xs, f, t1, bs, 9, x, Rb.Names(cells, cs), e1, s5, z,
        (Ev.Evict.args(V.E.e(v), bs2, n), (Nt.Wd.num{By.len(bs3)}, (Hs.At(v, h, o), (evict.args(v, ok, h, f, bs, 9, m1, n, x, ex), (
          Ev.evict.run(cells, u, bs2, cs, xs, m2, V.E.at(v, h), V.E.g(v), V.E.e(v), a, c, V.E.end(v), V.ok.place(v, ok), Ma.Code.reads(P.b(p)), Ma.Code.codec(P.b(p)), Ma.Code.block(P.b(p)), Ma.Code.slots(P.b(p)), P.fs(p), found.evict(p, v, fd),
            Ha.held.row(v1, ok, got, h, m2, new, old, ss, xs, f, t2, bs2, Rb.Names(cells, cs), e2), Ha.table.of(ss, xs, m2, new, old, a, c, V.held.table(v1, got, h, m2, new, old, ss, xs, t2)), fits, steps),
          evict.jump(p, v, u, bs, 9, x, cells, h, o)))))))
      )})})})}),
    comes.held(p, v, lo, u, ms, open, got2, cs, h, h, m, new, old, ss, bs3, h, o, new, old, Gone.seen(cells, ss, xs), Gone.slots(cells, xs), (K.le.refl(h), K.le.refl(h)), e3, t3, g))

# An answer
# ---------

def Full(+s: Nat, +w: Nt.Wd) -> T.Slot():
  Some{T.Full{s, w}}

def ticket.is(+k: U32, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room())) -> {Nu.Ticket(k) == Nat.mul(2n, U32.to_nat(k)) : Nat}:
  Equal.cong(Nat, Nat, j => Nat.mul(2n, j), Nu.Low(k), U32.to_nat(k), Ts.low.is(Nat.is_lt(U32.to_nat(k), Nu.Room()), U32.to_nat(k), {==}, lt))

# the slot of the ticket k gets x, whose slot has the state s and the word w. bs: the bytes that are read
def Put.done(+p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +bs: S.Bytes(), +cs: S.Bytes(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +i: Nat, +y: T.Slot()) -> Data:
  Hp.Ex(T.Mem(), o => Gc.And({Gc.Fn.run(u, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(P.b(p)))}, R.Put.args(i, y), Hs.At(v, h, m), P.fs(p)) == Nt.Res.ret{Nt.Wd.num{0n}, Hs.At(v, h, o)} : Nt.Res},
    Gc.And({Nt.Mem.get(o, 24n) == Nt.Wd.num{By.len(bs)} : Nt.Wd}, Comes(p, v, u, got, ms, open, cs, h, h, m, new, old, Run(p, v, u, By.len(bs), h, o)))))

def seen.put(+ms: Mt.Mines(), +open: Mt.Opens(), +ss: H.Seens(), +k: U32, +x: H.Now, +s: Nat, +f: Fl.Val, +ex: {H.Now.seen(x) == H.Seen{s, f} : H.Seen}, +end: Ms.Now.ended(x), +few: Gc.Le(Mt.Len(ms), Ma.Open.most()), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), g: H.Mines.seen(ms, open, ss)) ->
  H.Mines.seen(Mt.Mines.now(ms, U32.to_nat(k), x), Mt.Del(open, k), Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{s, f}})):
  %ex : H.Mines.seen(Mt.Mines.now(ms, U32.to_nat(k), x), Mt.Del(open, k), Ts.Put(ss, Nu.Ticket(k), Some{_}))
  %Equal.sym(Nat, Nu.Ticket(k), Nat.mul(2n, U32.to_nat(k)), ticket.is(k, lt)) : H.Mines.seen(Mt.Mines.now(ms, U32.to_nat(k), x), Mt.Del(open, k), Ts.Put(ss, _, Some{H.Now.seen(x)}))
  Mt.seen.now(ms, open, ss, k, x, end, few, g)

def ticket.put(+p: Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Linked(p, v), +u: Nat, +ms: Mt.Mines(), +open: Mt.Opens(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: St.Core(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +cs: S.Bytes(), +e: Ha.Cuts(v, bs, cs), +hm: {Nt.Mem.get(m, 24n) == Nt.Wd.num{By.len(bs)} : Nt.Wd},
  +k: U32, +x: H.Now, +s: Nat, +f: Fl.Val, +w: Nt.Wd, +ex: {H.Now.seen(x) == H.Seen{s, f} : H.Seen}, +end: Ms.Now.ended(x), +good: {Re.Val.is_good(f, Re.Place.value{}) == True{} : Bool}, +hw: Ah.Holds(Re.Tree.of(f), m, new, old, w), +few: Gc.Le(Mt.Len(ms), Ma.Open.most()), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +steps: Gc.Le(2n+V.E.c(v), u), +g: H.Mines.seen(ms, open, ss), j: Ha.Fars(T.Len(xs), Nu.Ticket(k))) ->
  Put.done(p, v, u, got, Mt.Mines.now(ms, U32.to_nat(k), x), Mt.Del(open, k), bs, cs, h, m, new, old, Nu.Ticket(k), Full(s, w)):
  match j:
    case Tuple{+j, Tuple{+far, +jl}}:
      +a = V.E.a(v)
      +c = V.E.c(v)
      +l = T.Len(xs)
      +i = Nu.Ticket(k)
      +o = {R.Put.mem(j, m, a, c, l, i, Full(s, w)) : T.Mem()}
      +tt = {Ts.Put(ss, i, Some{H.Seen{s, f}}) : H.Seens()}
      +ys = {T.Put(xs, i, Full(s, w)) : T.Slots()}
      +pc = {St.ticket.in(v, ok, k, lt) : Gc.Le(1n+i, c)}
      +tb = {Ha.table.of(ss, xs, m, new, old, a, c, V.held.table(St.En(v, 0n, m, new, old, ss), got, h, m, new, old, ss, xs, t)) : T.Table(xs, m, a, c)}
      +t2 = {St.core.ticket(v, ok, got, h, m, new, old, ss, xs, k, j, s, f, w, lt, far, good, hw, St.core.quiet(v, ok, got, h, m, new, old, ss, xs, t), t) : V.Held(St.En(v, 0n, m, new, old, ss), got, h, o, new, old, tt, ys)}
      (o, (R.put.run(j, u, Ma.Code.slots(P.b(p)), m, V.E.at(v, h), V.E.g(v), a, c, V.E.end(v), V.ok.place(v, ok), P.fs(p), Ha.fun.put(Ki(p), v, linked.kit(p, v, fd)), l, i, Full(s, w), Ha.table.used(xs, m, a, c, tb), pc, far,
          K.le.trans(1n+j, 2n+c, u, K.le.trans(1n+j, 1n+c, 2n+c, K.le.trans(j, 1n+i, c, jl, pc), L.le.up(1n, 1n+c)), steps)),
        (Equal.trans(Nt.Wd, Nt.Mem.get(o, 24n), Nt.Mem.get(m, 24n), Nt.Wd.num{By.len(bs)}, Fe.put.same(j, m, a, c, l, i, Full(s, w), 24n, pc, far, Ev.out.low(24n, a, c, V.ok.lo(v, ok), {==})), hm),
          (bs, (h, (o, (new, (old, (tt, (ys, ({==}, (((K.le.refl(h), K.le.refl(h)), e), (St.core.of(v, 0n, m, new, old, ss, got, h, o, new, old, tt, ys, t2), (near.held(v, lo, 0n, m, new, old, ss, got, h, o, new, old, tt, ys, t2),
            seen.put(ms, open, ss, k, x, s, f, ex, end, few, lt, g)))))))))))))))

# a ticket that is open is small
def open.room(+open: Mt.Opens(), +k: U32, +n: Nat, +o: Pr.Open, +hit: {Mt.Get(open, k) == Some{o} : Maybe<&2, Pr.Open>}, +few: Gc.Le(n, Ma.Open.most()), h: H.Opens.below(open, n)) -> Gc.Le(1n+U32.to_nat(k), Nu.Room()):
  K.le.trans(1n+U32.to_nat(k), 1n+Ma.Open.most(), Nu.Room(), K.le.trans(U32.to_nat(k), n, Ma.Open.most(), L.snd(Gc.Le(1n, U32.to_nat(k)), Gc.Le(U32.to_nat(k), n), Mt.below.get(open, k, n, o, hit, h)), few), K.lt.le(Ma.Open.most(), Nu.Room(), Ma.open.fits()))

# the end of a command that gives an answer
def next.does(+p: Prog, +v: V.Env, +ok: V.Ok(v), +u: Nat, +h: Nat, +f: Ha.Fits(v, h), +m: T.Mem(), +bs: S.Bytes(), +ls: T.Mem(), +hm: {Nt.Mem.get(m, 24n) == Nt.Wd.num{By.len(bs)} : Nt.Wd}) -> Do.Does(Next(P.b(p)), u, Con{Nt.Wd.adr{V.E.e(v)}, ls}, Hs.At(v, h, m), P.fs(p), Run(p, v, u, By.len(bs), h, m)):
  +w = {Nt.Wd.num{By.len(bs)} : Nt.Wd}
  +l0 = {Con{Nt.Wd.adr{V.E.e(v)}, ls} : T.Mem()}
  (Hint.args(v, bs), ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hs.At(v, h, m), Cm.Exp.next(), l0), Some{w}, Ev.next.exp(m, V.E.at(v, h), V.E.g(v), V.E.end(v), Ha.ok.end(v, ok), Ha.ok.low(v, ok, h, f), w, l0, hm)) :
    {Nt.Wds.cons(Some{Nt.Wd.adr{V.E.e(v)}}, Nt.Wds.cons(_, Some{Nil{}})) == Some{Hint.args(v, bs)} : Maybe<&2, T.Mem()>}; {==}), {==}))

# the code c comes to the next command, or the step ends with no result
def Goes(+p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +z: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, t => {z == Nt.Res.ret{Nt.Status.none(), t} : Nt.Res}), Comes(p, v, u, got, ms, open, cs, h, top, m, new, old, z))

def Part(+c: Nt.Ins, +ls: T.Mem(), +i: Nat, +n: T.Mem(), +p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots()) -> Data:
  Hp.Ex(Nt.Res, z => Gc.And(Do.Does(c, u, ls, Hs.At(v, i, n), P.fs(p), z), Goes(p, v, u, got, ms, open, cs, h, top, m, new, old, z)))

def put.part(+c: Nt.Ins, +i: Nt.Exp, +a: Ss.State, +y: Nt.Exp, +ls: T.Mem(), +p: Prog, +v: V.Env, +ok: V.Ok(v), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +bs: S.Bytes(), +cs: S.Bytes(), +h: Nat, +f: Ha.Fits(v, h), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: Nat, +s: T.Slot(),
  +he: {Nt.State.exps(Hs.At(v, h, m), [i, Rt.N(Ss.State.number(a)), y], Con{Nt.Wd.adr{V.E.e(v)}, ls}) == Some{R.Put.args(n, s)} : Maybe<&2, T.Mem()>}, d: Put.done(p, v, u, got, ms, open, bs, cs, h, m, new, old, n, s)) ->
  Part(Ss.Slot.put(Ma.Code.slots(P.b(p)), i, a, y, Next(P.b(p))), Con{Nt.Wd.adr{V.E.e(v)}, ls}, h, m, p, v, u, got, ms, open, cs, h, h, m, new, old):
  match d:
    case Tuple{+o, Tuple{+run, Tuple{+hm, comes}}}:
      (Run(p, v, u, By.len(bs), h, o), ((R.Put.args(n, s), (Nt.Wd.num{0n}, (Hs.At(v, h, o), (he, (run, next.does(p, v, ok, u, h, f, o, bs, Nt.Wds.snoc(ls, Nt.Wd.num{0n}), hm)))))), Inr{comes}))

def ticket.args(+v: V.Env, +h: Nat, +m: T.Mem(), +ls: T.Mem(), +k: U32, +a: Ss.State, +y: Nt.Exp, +w: Nt.Wd, +s: Nat, +ea: {Ss.State.number(a) == 1n+s : Nat}, +hk: {Nt.State.exp(Hs.At(v, h, m), Rt.L(4n), ls) == Some{S.Wd.u32(k)} : Maybe<&2, Nt.Wd>}, +hy: {Nt.State.exp(Hs.At(v, h, m), y, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(Hs.At(v, h, m), [Ss.Slot.ticket(Rt.L(4n)), Rt.N(Ss.State.number(a)), y], ls) == Some{R.Put.args(Nu.Ticket(k), Full(s, w))} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Nat, Ss.State.number(a), 1n+s, ea) : {Nt.State.exps(Hs.At(v, h, m), [Ss.Slot.ticket(Rt.L(4n)), Rt.N(_), y], ls) == Some{R.Put.args(Nu.Ticket(k), Full(s, w))} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hs.At(v, h, m), Ss.Slot.ticket(Rt.L(4n)), ls), Some{Nt.Wd.num{Nu.Ticket(k)}}, Nu.ticket.exp(m, V.E.at(v, h), V.E.g(v), ls, Rt.L(4n), k, hk)) :
    {Nt.Wds.cons(_, Nt.Wds.cons(Some{Nt.Wd.num{1n+s}}, Nt.Wds.cons(Nt.State.exp(Hs.At(v, h, m), y, ls), Some{Nil{}}))) == Some{R.Put.args(Nu.Ticket(k), Full(s, w))} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hs.At(v, h, m), y, ls), Some{w}, hy) : {Nt.Wds.cons(Some{Nt.Wd.num{Nu.Ticket(k)}}, Nt.Wds.cons(Some{Nt.Wd.num{1n+s}}, Nt.Wds.cons(_, Some{Nil{}}))) == Some{R.Put.args(Nu.Ticket(k), Full(s, w))} : Maybe<&2, T.Mem()>}
  {==}

# from an earlier memory on
def comes.from(+p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +i: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +z: Nt.Res, +lo: Gc.Le(h, i), +hi: Gc.Le(i, top), +near: Near(m, new, old, n, new2, old2), g: Comes(p, v, u, got, ms, open, cs, i, i, n, new2, old2, z)) ->
  Comes(p, v, u, got, ms, open, cs, h, top, m, new, old, z):
  match g:
    case Tuple{+bs, Tuple{+j, Tuple{+o, Tuple{+new3, Tuple{+old3, Tuple{+ss, Tuple{+xs, Tuple{ez, Tuple{Tuple{Tuple{+a, +b}, e}, Tuple{core, Tuple{near2, seen}}}}}}}}}}}:
      (bs, (j, (o, (new3, (old3, (ss, (xs, (ez, (((K.le.trans(h, i, j, lo, a), K.le.trans(j, i, top, b, hi)), e), (core, (near.trans(m, new, old, n, new2, old2, o, new3, old3, near, near2), seen)))))))))))

def goes.from(+p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +i: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +z: Nt.Res, +lo: Gc.Le(h, i), +hi: Gc.Le(i, top), +near: Near(m, new, old, n, new2, old2), g: Goes(p, v, u, got, ms, open, cs, i, i, n, new2, old2, z)) ->
  Goes(p, v, u, got, ms, open, cs, h, top, m, new, old, z):
  match g:
    case Inl{x}: Inl{x}
    case Inr{x}: Inr{comes.from(p, v, u, got, ms, open, cs, h, i, top, m, new, old, n, new2, old2, z, lo, hi, near, x)}

def part.from(+c: Nt.Ins, +ls: T.Mem(), +p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +i: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +lo: Gc.Le(h, i), +hi: Gc.Le(i, top), +near: Near(m, new, old, n, new2, old2), g: Part(c, ls, i, n, p, v, u, got, ms, open, cs, i, i, n, new2, old2)) ->
  Part(c, ls, i, n, p, v, u, got, ms, open, cs, h, top, m, new, old):
  match g:
    case Tuple{+z, Tuple{d, x}}: (z, (d, goes.from(p, v, u, got, ms, open, cs, h, i, top, m, new, old, n, new2, old2, z, lo, hi, near, x)))

def goes.eq(+p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +y: Nt.Res, +z: Nt.Res, +e: {y == z : Nt.Res}, g: Goes(p, v, u, got, ms, open, cs, h, top, m, new, old, z)) -> Goes(p, v, u, got, ms, open, cs, h, top, m, new, old, y):
  %Equal.sym(Nt.Res, y, z, e) : Goes(p, v, u, got, ms, open, cs, h, top, m, new, old, _)
  g

# the code of the tag w
def tag.part(+p: Prog, +v: V.Env, +ok: V.Ok(v), +fd: Linked(p, v), +u: Nat, +got: Pr.Blocks(), +got2: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: St.Core(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +w: U32, +ds: S.Bytes(), +cs: S.Bytes(), +e: Ha.Cuts(v, bs, Rb.Name(w, ds)), +steps: Gc.Le(5n, u),
  g: Part(Tests(P.b(p), P.pays(p)), Tagged(v, bs, w), h, Ev.Read.mem(w, bs, m), p, v, u, got2, ms, open, cs, h, top, m, new, old)) -> Goes(p, v, u, got2, ms, open, cs, h, top, m, new, old, Run(p, v, 1n+u, By.len(bs), h, m)):
  match g:
    case Tuple{+z, Tuple{+d, x}}: goes.eq(p, v, u, got2, ms, open, cs, h, top, m, new, old, Run(p, v, 1n+u, By.len(bs), h, m), z, tag.run(p, St.En(v, 0n, m, new, old, ss), ok, fd, u, got, h, m, new, old, ss, xs, f, t, bs, w, ds, e, steps, z, d), x)

# A call that main runs itself
# ----------------------------

def Local.put(+b: Nat) -> Nt.Ins:
  Ss.Slot.put(Ma.Code.slots(b), Ss.Slot.ticket(Rt.L(4n)), Ss.State.local{}, Rt.W(Nt.Wd.nil{}), Next(b))

def local.does(+p: Prog, +v: V.Env, +ok: V.Ok(v), +fd: Linked(p, v), +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: V.Held(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +k: U32, +e: Ha.Cuts(v, S.Plus(bs, S.Field(6)), Rb.Name(k, cs)), +steps: Gc.Le(5n, u),
  g: Part(Local.put(P.b(p)), Nt.Wds.snoc(Tagged(v, bs, 6), S.Wd.u32(k)), h, Ev.Read.mem(k, S.Plus(bs, S.Field(6)), m), p, v, u, got, ms, open, cs, h, h, m0, new0, old0)) -> Part(Tests(P.b(p), P.pays(p)), Tagged(v, bs, 6), h, m, p, v, u, got, ms, open, cs, h, h, m0, new0, old0):
  match g:
    case Tuple{+z, Tuple{+d, x}}: (z, (Inr{({==}, Inl{({==}, field.next(p, v, ok, fd, u, Local.put(P.b(p)), got, h, m, new, old, ss, xs, f, t, bs, 6, k, cs, e, steps, z, d))})}, x))

# FACT: the slot of the ticket says so
def local.run(+p: Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Linked(p, v), +u: Nat, +ms: Mt.Mines(), +open: Mt.Opens(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: St.Core(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +k: U32, +cs: S.Bytes(),
  +e: Ha.Cuts(v, bs, Rb.Name(6, Rb.Name(k, cs))), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +few: Gc.Le(Mt.Len(ms), Ma.Open.most()), +steps: Gc.Le(8n+V.E.c(v), u), +g: H.Mines.seen(ms, open, ss)) ->
  Goes(p, v, u, got, Mt.Mines.now(ms, U32.to_nat(k), H.Now.local{}), Mt.Del(open, k), cs, h, h, m, new, old, Run(p, v, 1n+u, By.len(bs), h, m)):
  +ms2 = {Mt.Mines.now(ms, U32.to_nat(k), H.Now.local{}) : Mt.Mines()}
  +open2 = {Mt.Del(open, k) : Mt.Opens()}
  +c = V.E.c(v)
  +bs1 = S.Plus(bs, S.Field(6))
  +bs2 = S.Plus(bs1, S.Field(k))
  +v1 = {St.En(v, 0n, m, new, old, ss) : V.Env}
  +m1 = {Ev.Read.mem(6, bs, m) : T.Mem()}
  +m2 = {Ev.Read.mem(k, bs1, m1) : T.Mem()}
  +e1 = {Ha.cuts.name(v, bs, 6, Rb.Name(k, cs), e) : Ha.Cuts(v, bs1, Rb.Name(k, cs))}
  +e2 = {Ha.cuts.name(v, bs1, k, cs, e1) : Ha.Cuts(v, bs2, cs)}
  +t1 = {Ha.held.field(v1, ok, got, h, m, new, old, ss, xs, t, bs, 6) : V.Held(v1, got, h, m1, new, old, ss, xs)}
  +t2 = {Ha.held.field(v1, ok, got, h, m1, new, old, ss, xs, t1, bs1, k) : V.Held(v1, got, h, m2, new, old, ss, xs)}
  +s5 = {K.le.trans(5n, 8n+c, u, K.le.of_zero(3n+c), steps) : Gc.Le(5n, u)}
  +ls = {[Nt.Wd.num{By.len(bs)}, S.Wd.u32(6), Nt.Wd.num{By.len(bs1)}, S.Wd.u32(k)] : T.Mem()}
  tag.part(p, v, ok, fd, u, got, got, ms2, open2, h, h, m, new, old, ss, xs, f, t, bs, 6, Rb.Name(k, cs), cs, e, s5,
    local.does(p, v1, ok, fd, u, got, ms2, open2, cs, h, m, new, old, m1, new, old, ss, xs, f, t1, bs, k, e1, s5,
      part.from(Local.put(P.b(p)), Con{Nt.Wd.adr{V.E.e(v)}, ls}, p, v, u, got, ms2, open2, cs, h, h, h, m, new, old, m2, new, old, K.le.refl(h), K.le.refl(h), near.held(v, lo, 0n, m, new, old, ss, got, h, m2, new, old, ss, xs, t2),
        put.part(Next(P.b(p)), Ss.Slot.ticket(Rt.L(4n)), Ss.State.local{}, Rt.W(Nt.Wd.nil{}), ls, p, v, ok, u, got, ms2, open2, bs2, cs, h, f, m2, new, old, Nu.Ticket(k), Full(1n, Nt.Wd.nil{}),
          ticket.args(v, h, m2, Con{Nt.Wd.adr{V.E.e(v)}, ls}, k, Ss.State.local{}, Rt.W(Nt.Wd.nil{}), Nt.Wd.nil{}, 1n, {==}, {==}, {==}),
          ticket.put(p, v, ok, lo, fd, u, ms, open, got, h, m2, new, old, ss, xs, St.core.of(v, 0n, m, new, old, ss, got, h, m2, new, old, ss, xs, t2), bs2, cs, e2, Me.get.same(m1, 24n, Nt.Wd.num{By.len(bs2)}), k, H.Now.local{}, 1n, Fl.Val.nil{}, Nt.Wd.nil{}, {==}, Unit{}, {==}, Inl{({==}, {==})}, few, lt,
            K.le.trans(2n+c, 8n+c, u, L.le.up(6n, c), steps), g, Ha.fars(Nat.is_lt(Nu.Ticket(k), T.Len(xs)), T.Len(xs), Nu.Ticket(k), {==}))))))

# A value
# -------

def value.none(+p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +i: Nat, +n: T.Mem(), +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +w: Nt.Wd, +e: {w == Nt.Wd.none{} : Nt.Wd}) ->
  Part(Rt.If1(Nt.Test.none{}, Rt.L(7n), Ma.Ret.none(), Got(P.b(p))), [w0, w1, w2, w3, w4, w5, w6, w], i, n, p, v, u, got, ms, open, cs, h, top, m0, new0, old0):
  +z = {Nt.Res.ret{Nt.Status.none(), Hs.At(v, i, n)} : Nt.Res}
  (z, (Inl{((%Equal.sym(Nt.Wd, w, Nt.Wd.none{}, e) : {Nt.Test.run(Nt.Test.none{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), (Nt.Status.none(), ({==}, {==})))}, Inl{(Hs.At(v, i, n), {==})}))

def value.some(+p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +i: Nat, +n: T.Mem(), +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +w: Nt.Wd, +some: Ha.Some.word(w),
  g: Part(Got(P.b(p)), [w0, w1, w2, w3, w4, w5, w6, w], i, n, p, v, u, got, ms, open, cs, h, top, m0, new0, old0)) -> Part(Rt.If1(Nt.Test.none{}, Rt.L(7n), Ma.Ret.none(), Got(P.b(p))), [w0, w1, w2, w3, w4, w5, w6, w], i, n, p, v, u, got, ms, open, cs, h, top, m0, new0, old0):
  match g:
    case Tuple{+z, Tuple{d, x}}: (z, (Inr{(some, d)}, x))

# the slot of the root has the value of the talk
def root.is(+got: Pr.Blocks(), +cs: C.Cuts(), +ss: H.Seens(), +root: U32, +f: Fl.Val, +x: Fl.Val, +hit: {Pr.Table.get(~B.Item, got, root) == Some{B.Item.val{f}} : Maybe<&2, B.Item>}, +e: {H.Seens.at(ss, Nu.Cell(root)) == Some{H.Seen{2n, x}} : Maybe<&2, H.Seen>}, h: H.Got.seen(got, cs, ss)) -> {x == f : Fl.Val}:
  L.snd({2n == 2n : Nat}, {x == f : Fl.Val}, (%e : H.Cell.seen(_, B.Item.val{f}, cs); Ts.got.at(got, cs, ss, root, B.Item.val{f}, hit, h)))

def Words(+v: V.Env, +bs: S.Bytes(), +k: U32, +root: U32, +c: U32) -> T.Mem():
  Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(Tagged(v, bs, 7), S.Wd.u32(k)), S.Wd.u32(root)), S.Wd.u32(c))

def Bs2(+bs: S.Bytes(), +k: U32) -> S.Bytes():
  S.Plus(S.Plus(bs, S.Field(7)), S.Field(k))

def Bs4(+bs: S.Bytes(), +k: U32, +root: U32, +c: U32) -> S.Bytes():
  S.Plus(S.Plus(Bs2(bs, k), S.Field(root)), S.Field(c))

def value.put(+p: Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Linked(p, v), +u: Nat, +ms: Mt.Mines(), +open: Mt.Opens(), +got: Pr.Blocks(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +i: Nat, +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, i), +t: St.Core(v, got, i, n, new2, old2, ss, xs), +lo2: Gc.Le(h, i), +hi2: Gc.Le(i, top), +near: Near(m, new, old, n, new2, old2),
  +bs: S.Bytes(), +ds: S.Bytes(), +cs: S.Bytes(), +e: Ha.Cuts(v, ds, cs), +hm: {Nt.Mem.get(n, 24n) == Nt.Wd.num{By.len(ds)} : Nt.Wd}, +k: U32, +root: U32, +c: U32, +w: Nt.Wd, +y: Fl.Val, +good: {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}, +hw: Ah.Holds(Re.Tree.of(y), n, new2, old2, w), +few: Gc.Le(Mt.Len(ms), Ma.Open.most()), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +steps: Gc.Le(2n+V.E.c(v), u), +g: H.Mines.seen(ms, open, ss)) ->
  Part(Rt.If1(Nt.Test.none{}, Rt.L(7n), Ma.Ret.none(), Got(P.b(p))), Nt.Wds.snoc(Words(v, bs, k, root, c), w), i, n, p, v, u, got, Mt.Mines.now(ms, U32.to_nat(k), H.Now.value{y}), Mt.Del(open, k), cs, h, top, m, new, old):
  +ms2 = {Mt.Mines.now(ms, U32.to_nat(k), H.Now.value{y}) : Mt.Mines()}
  +open2 = {Mt.Del(open, k) : Mt.Opens()}
  +ls = {[Nt.Wd.num{By.len(bs)}, S.Wd.u32(7), Nt.Wd.num{By.len(S.Plus(bs, S.Field(7)))}, S.Wd.u32(k), S.Wd.u32(root), S.Wd.u32(c), w] : T.Mem()}
  +sh = {Rh.shares(Re.Tree.of(y), n, new2, old2, w, Rw.share(y, V.E.y(v), V.ok.fine(v, ok), V.E.q(v), V.E.max(v), n, V.E.at(v, i), V.E.g(v), new2, old2, V.held.live(St.En(v, 0n, n, new2, old2, ss), got, i, n, new2, old2, ss, xs, t), w, good, hw)) : Rw.Shares(w)}
  value.some(p, v, u, got, ms2, open2, cs, h, top, m, new, old, i, n, Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(7), Nt.Wd.num{By.len(S.Plus(bs, S.Field(7)))}, S.Wd.u32(k), S.Wd.u32(root), S.Wd.u32(c), w, Ha.some.word(w, sh),
    part.from(Got(P.b(p)), Con{Nt.Wd.adr{V.E.e(v)}, ls}, p, v, u, got, ms2, open2, cs, h, i, top, m, new, old, n, new2, old2, lo2, hi2, near,
      put.part(Next(P.b(p)), Ss.Slot.ticket(Rt.L(4n)), Ss.State.value{}, Rt.L(7n), ls, p, v, ok, u, got, ms2, open2, ds, cs, i, f, n, new2, old2, Nu.Ticket(k), Full(2n, w),
        ticket.args(v, i, n, Con{Nt.Wd.adr{V.E.e(v)}, ls}, k, Ss.State.value{}, Rt.L(7n), w, 2n, {==}, {==}, {==}),
        ticket.put(p, v, ok, lo, fd, u, ms, open, got, i, n, new2, old2, ss, xs, t, ds, cs, e, hm, k, H.Now.value{y}, 2n, y, w, {==}, Unit{}, good, hw, few, lt, steps, g, Ha.fars(Nat.is_lt(Nu.Ticket(k), T.Len(xs)), T.Len(xs), Nu.Ticket(k), {==})))))

# the run of the handle gave the word w
def value.by(+p: Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Linked(p, v), +u: Nat, +ms: Mt.Mines(), +open: Mt.Opens(), +got: Pr.Blocks(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +i: Nat, +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, i), +t: St.Core(v, got, i, n, new2, old2, ss, xs), +lo2: Gc.Le(h, i), +hi2: Gc.Le(i, top), +near: Near(m, new, old, n, new2, old2),
  +bs: S.Bytes(), +ds: S.Bytes(), +cs: S.Bytes(), +e: Ha.Cuts(v, ds, cs), +hm: {Nt.Mem.get(n, 24n) == Nt.Wd.num{By.len(ds)} : Nt.Wd}, +k: U32, +root: U32, +c: U32, +w: Nt.Wd, +y: Fl.Val, +hit: {Pr.Table.get(~B.Item, got, root) == Some{B.Item.val{y}} : Maybe<&2, B.Item>}, +few: Gc.Le(Mt.Len(ms), Ma.Open.most()), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +steps: Gc.Le(2n+V.E.c(v), u), +g: H.Mines.seen(ms, open, ss), r: Hs.Rooted(root, n, new2, old2, ss, w)) ->
  Part(Rt.If1(Nt.Test.none{}, Rt.L(7n), Ma.Ret.none(), Got(P.b(p))), Nt.Wds.snoc(Words(v, bs, k, root, c), w), i, n, p, v, u, got, Mt.Mines.now(ms, U32.to_nat(k), H.Now.value{y}), Mt.Del(open, k), cs, h, top, m, new, old):
  match r:
    case Inl{+none}: value.none(p, v, u, got, Mt.Mines.now(ms, U32.to_nat(k), H.Now.value{y}), Mt.Del(open, k), cs, h, top, m, new, old, i, n, Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(7), Nt.Wd.num{By.len(S.Plus(bs, S.Field(7)))}, S.Wd.u32(k), S.Wd.u32(root), S.Wd.u32(c), w, none)
    case Inr{Tuple{+x, Tuple{+at, Tuple{+good, +hw}}}}:
      +xy = {root.is(got, V.E.cs(v), ss, root, y, x, hit, at, V.held.got(St.En(v, 0n, n, new2, old2, ss), got, i, n, new2, old2, ss, xs, t)) : {x == y : Fl.Val}}
      value.put(p, v, ok, lo, fd, u, ms, open, got, h, top, m, new, old, i, n, new2, old2, ss, xs, f, t, lo2, hi2, near, bs, ds, cs, e, hm, k, root, c, w, y, (%xy : {Re.Val.is_good(_, Re.Place.value{}) == True{} : Bool}; good), (%xy : Ah.Holds(Re.Tree.of(_), n, new2, old2, w); hw), few, lt, steps, g)

def Tail(+b: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(7n), Ma.Ret.none(), Got(b))

def handle.part(+p: Prog, +v: V.Env, +u: Nat, +got: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +ls: T.Mem(), +m: T.Mem(), +i: Nat, +n: T.Mem(), +w: Nt.Wd, +as: T.Mem(), +he: {Nt.State.exps(Hs.At(v, h, m), [Rt.L(0n), Ma.Exp.next(), Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(6n))], ls) == Some{as} : Maybe<&2, T.Mem()>},
  +run: {Gc.Fn.run(u, Nt.Fn.rt{Cm.Code.handle(Ma.Code.reads(P.b(p)))}, as, Hs.At(v, h, m), P.fs(p)) == Nt.Res.ret{w, Hs.At(v, i, n)} : Nt.Res}, g: Part(Tail(P.b(p)), Nt.Wds.snoc(ls, w), i, n, p, v, u, got, ms, open, cs, h, top, m0, new0, old0)) ->
  Part(Handle(P.b(p)), ls, h, m, p, v, u, got, ms, open, cs, h, top, m0, new0, old0):
  match g:
    case Tuple{+z, Tuple{d, x}}: (z, ((as, (w, (Hs.At(v, i, n), (he, (run, d))))), x))

def value.done(+p: Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Linked(p, v), +u: Nat, +ms: Mt.Mines(), +open: Mt.Opens(), +got: Pr.Blocks(), +h: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +m4: T.Mem(), +ss: H.Seens(), +past: Gc.Le(V.E.last(v), h), +most: Gc.Le(top, V.E.most(v)), +bs: S.Bytes(), +cs: S.Bytes(), +k: U32, +root: U32, +c: U32, +y: Fl.Val, +hit: {Pr.Table.get(~B.Item, got, root) == Some{B.Item.val{y}} : Maybe<&2, B.Item>}, +few: Gc.Le(Mt.Len(ms), Ma.Open.most()), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +steps: Gc.Le(2n+V.E.c(v), u), +g: H.Mines.seen(ms, open, ss),
  +as: T.Mem(), +he: {Nt.State.exps(Hs.At(v, h, m4), [Rt.L(0n), Ma.Exp.next(), Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(6n))], Words(v, bs, k, root, c)) == Some{as} : Maybe<&2, T.Mem()>}, d: Hs.Done(St.En(v, 1n+Mt.Len(ms), m, new, old, ss), got, root, cs, h, top, Gc.Fn.run(u, Nt.Fn.rt{Cm.Code.handle(Ma.Code.reads(P.b(p)))}, as, Hs.At(v, h, m4), P.fs(p)))) ->
  Part(Handle(P.b(p)), Words(v, bs, k, root, c), h, m4, p, v, u, got, Mt.Mines.now(ms, U32.to_nat(k), H.Now.value{y}), Mt.Del(open, k), cs, h, top, m, new, old):
  match d:
    case Tuple{+w, Tuple{+n, Tuple{+i, Tuple{+new2, Tuple{+old2, Tuple{+tt, Tuple{+ys, Tuple{+run, Tuple{Tuple{+a, +b}, Tuple{+t, Tuple{Tuple{+ds, Tuple{+e, +hm}}, r}}}}}}}}}}}:
      +j = {1n+Mt.Len(ms) : Nat}
      handle.part(p, v, u, got, Mt.Mines.now(ms, U32.to_nat(k), H.Now.value{y}), Mt.Del(open, k), cs, h, top, m, new, old, Words(v, bs, k, root, c), m4, i, n, w, as, he, run,
        value.by(p, v, ok, lo, fd, u, ms, open, got, h, top, m, new, old, i, n, new2, old2, tt, ys, (K.le.trans(V.E.last(v), h, i, past, a), K.le.trans(i, top, V.E.most(v), b, most)), St.core.of(v, j, m, new, old, ss, got, i, n, new2, old2, tt, ys, t), a, b, near.held(v, lo, j, m, new, old, ss, got, i, n, new2, old2, tt, ys, t), bs, ds, cs, e, hm, k, root, c, w, y, hit, few, lt, steps,
          Mt.seen.keep(ms, open, ss, tt, evens.same(j, ss, tt, St.held.evens(v, j, m, new, old, ss, got, i, n, new2, old2, tt, ys, t)), g), r))

def value.does(+p: Prog, +v: V.Env, +ok: V.Ok(v), +fd: Linked(p, v), +u: Nat, +got: Pr.Blocks(), +got2: Pr.Blocks(), +ms: Mt.Mines(), +open: Mt.Opens(), +cs: S.Bytes(), +h: Nat, +top: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: V.Held(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +k: U32, +root: U32, +c: U32, +ds: S.Bytes(), +e: Ha.Cuts(v, S.Plus(bs, S.Field(7)), Rb.Name(k, Rb.Name(root, Rb.Name(c, ds)))), +steps: Gc.Le(5n, u),
  g: Part(Handle(P.b(p)), Words(v, bs, k, root, c), h, Ev.Read.mem(c, S.Plus(Bs2(bs, k), S.Field(root)), Ev.Read.mem(root, Bs2(bs, k), Ev.Read.mem(k, S.Plus(bs, S.Field(7)), m))), p, v, u, got2, ms, open, cs, h, top, m0, new0, old0)) -> Part(Tests(P.b(p), P.pays(p)), Tagged(v, bs, 7), h, m, p, v, u, got2, ms, open, cs, h, top, m0, new0, old0):
  match g:
    case Tuple{+z, Tuple{+d, x}}:
      +cd = Ma.Code.codec(P.b(p))
      +bs1 = S.Plus(bs, S.Field(7))
      +bs2 = Bs2(bs, k)
      +bs3 = S.Plus(bs2, S.Field(root))
      +m1 = {Ev.Read.mem(k, bs1, m) : T.Mem()}
      +m2 = {Ev.Read.mem(root, bs2, m1) : T.Mem()}
      +t1 = {Ha.held.field(v, ok, got, h, m, new, old, ss, xs, t, bs1, k) : V.Held(v, got, h, m1, new, old, ss, xs)}
      +t2 = {Ha.held.field(v, ok, got, h, m1, new, old, ss, xs, t1, bs2, root) : V.Held(v, got, h, m2, new, old, ss, xs)}
      +e1 = {Ha.cuts.name(v, bs1, k, Rb.Name(root, Rb.Name(c, ds)), e) : Ha.Cuts(v, bs2, Rb.Name(root, Rb.Name(c, ds)))}
      +e2 = {Ha.cuts.name(v, bs2, root, Rb.Name(c, ds), e1) : Ha.Cuts(v, bs3, Rb.Name(c, ds))}
      +kt = {linked.kit(p, v, fd) : Hs.Linked(Ki(p), v)}
      +low = {Ha.ok.low(v, ok, h, f) : Gc.Le(32n, V.E.end(v))}
      +r = {V.E.at(v, h) : Gc.Regs}
      +gg = {V.E.g(v) : Hp.Eng}
      +l4 = {[Nt.Wd.num{By.len(bs)}, S.Wd.u32(7), Nt.Wd.num{By.len(bs1)}, S.Wd.u32(k)] : T.Mem()}
      +l5 = {[Nt.Wd.num{By.len(bs)}, S.Wd.u32(7), Nt.Wd.num{By.len(bs1)}, S.Wd.u32(k), S.Wd.u32(root)] : T.Mem()}
      +c6 = {Handle(P.b(p)) : Nt.Ins}
      +c5 = {Cd.Field.get(cd, Rt.L(0n), Ma.Exp.next(), c6) : Nt.Ins}
      +c4 = {Cd.Field.get(cd, Rt.L(0n), Ma.Exp.next(), c5) : Nt.Ins}
      (z, (Inr{({==}, Inr{({==}, Inl{({==}, field.next(p, v, ok, fd, u, c4, got, h, m, new, old, ss, xs, f, t, bs, 7, k, Rb.Name(root, Rb.Name(c, ds)), e, steps, z,
        Ha.after.field(Ki(p), v, ok, kt, u, Ma.Exp.next(), c5, Con{Nt.Wd.adr{V.E.e(v)}, l4}, got, h, m1, new, old, ss, xs, f, t1, bs2, root, Rb.Name(c, ds), e1, steps, Ha.field.args(m1, r, gg, V.E.end(v), Ha.ok.end(v, ok), low, V.E.e(v), By.len(bs2), l4, Me.get.same(m, 24n, Nt.Wd.num{By.len(bs2)})), z,
          Ha.after.field(Ki(p), v, ok, kt, u, Ma.Exp.next(), c6, Con{Nt.Wd.adr{V.E.e(v)}, l5}, got, h, m2, new, old, ss, xs, f, t2, bs3, c, ds, e2, steps, Ha.field.args(m2, r, gg, V.E.end(v), Ha.ok.end(v, ok), low, V.E.e(v), By.len(bs3), l5, Me.get.same(m1, 24n, Nt.Wd.num{By.len(bs3)})), z, d)))
      )})})}, x))

def handle.args(+v: V.Env, +ok: V.Ok(v), +h: Nat, +f: Ha.Fits(v, h), +bs: S.Bytes(), +k: U32, +root: U32, +c: U32, +m: T.Mem(), +n: Nat, +ec: {U32.to_nat(c) == n : Nat}) ->
  {Nt.State.exps(Hs.At(v, h, Ev.Read.mem(c, S.Plus(Bs2(bs, k), S.Field(root)), m)), [Rt.L(0n), Ma.Exp.next(), Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(6n))], Words(v, bs, k, root, c)) == Some{Hs.Args(V.E.e(v), By.len(Bs4(bs, k, root, c)), root, n)} : Maybe<&2, T.Mem()>}:
  +bs3 = S.Plus(Bs2(bs, k), S.Field(root))
  +m1 = {Ev.Read.mem(c, bs3, m) : T.Mem()}
  +ls = {Words(v, bs, k, root, c) : T.Mem()}
  +y = {Nt.Wd.num{By.len(Bs4(bs, k, root, c))} : Nt.Wd}
  %ec : {Nt.State.exps(Hs.At(v, h, m1), [Rt.L(0n), Ma.Exp.next(), Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(6n))], ls) == Some{Hs.Args(V.E.e(v), By.len(Bs4(bs, k, root, c)), root, _)} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hs.At(v, h, m1), Cm.Exp.next(), ls), Some{y}, next.is(v, ok, h, f, bs3, c, m, ls)) :
    {Nt.Wds.cons(Some{Nt.Wd.adr{V.E.e(v)}}, Nt.Wds.cons(_, Nt.Wds.cons(Some{S.Wd.u32(root)}, Nt.Wds.cons(Nt.State.exp(Hs.At(v, h, m1), Rt.Op1(Nt.Op.num{}, Rt.L(6n)), ls), Some{Nil{}})))) == Some{Hs.Args(V.E.e(v), By.len(Bs4(bs, k, root, c)), root, U32.to_nat(c))} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hs.At(v, h, m1), Rt.Op1(Nt.Op.num{}, Rt.L(6n)), ls), Some{Nt.Wd.num{U32.to_nat(c)}}, Nu.num.exp(m1, V.E.at(v, h), V.E.g(v), ls, Rt.L(6n), c, {==})) :
    {Nt.Wds.cons(Some{Nt.Wd.adr{V.E.e(v)}}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(Some{S.Wd.u32(root)}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{Hs.Args(V.E.e(v), By.len(Bs4(bs, k, root, c)), root, U32.to_nat(c))} : Maybe<&2, T.Mem()>}
  {==}

# FACT: the slot of the ticket gets the value, or there is no result. sl: the slices
def value.run(+p: Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +fd: Linked(p, v), +u: Nat, +ms: Mt.Mines(), +open: Mt.Opens(), +got: Pr.Blocks(), +got2: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Ha.Fits(v, h), +t: St.Core(v, got, h, m, new, old, ss, xs), +bs: S.Bytes(), +k: U32, +root: U32, +sl: Sr.Slices(), +cs: S.Bytes(),
  +e: Ha.Cuts(v, bs, Rb.Name(7, Rb.Name(k, Sr.Handle.row(Pr.Handle{root, sl}, cs)))), +means: {Pr.Slices.read(sl, Ns.Names.of(P.ns(p), P.us(p)), Some{got}) == Some{got2} : Maybe<&2, Pr.Blocks()>}, +y: Fl.Val, +hit: {Pr.Table.get(~B.Item, got2, root) == Some{B.Item.val{y}} : Maybe<&2, B.Item>},
  +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +few: Gc.Le(Mt.Len(ms), Ma.Open.most()), +room: Gc.Le(Nat.add(Hs.Need(sl), h), V.E.most(v)), +steps: Gc.Le(Hs.Steps(sl, V.E.c(v)), u), +s8: Gc.Le(8n+V.E.c(v), u), +g: H.Mines.seen(ms, open, ss)) ->
  Goes(p, v, u, got2, Mt.Mines.now(ms, U32.to_nat(k), H.Now.value{y}), Mt.Del(open, k), cs, h, Nat.add(Hs.Need(sl), h), m, new, old, Run(p, v, 1n+u, By.len(bs), h, m)):
  +ms2 = {Mt.Mines.now(ms, U32.to_nat(k), H.Now.value{y}) : Mt.Mines()}
  +open2 = {Mt.Del(open, k) : Mt.Opens()}
  +n = List.length(&2, Pr.Slice<S.Bytes()>, sl)
  +c = Sr.Count(n)
  +top = Nat.add(Hs.Need(sl), h)
  +ds = Sr.Slices.row(sl, cs)
  +bs1 = S.Plus(bs, S.Field(7))
  +bs2 = Bs2(bs, k)
  +bs3 = S.Plus(bs2, S.Field(root))
  +bs4 = Bs4(bs, k, root, c)
  +j = {1n+Mt.Len(ms) : Nat}
  +v1 = {St.En(v, j, m, new, old, ss) : V.Env}
  +m1 = {Ev.Read.mem(7, bs, m) : T.Mem()}
  +m2 = {Ev.Read.mem(k, bs1, m1) : T.Mem()}
  +m3 = {Ev.Read.mem(root, bs2, m2) : T.Mem()}
  +m4 = {Ev.Read.mem(c, bs3, m3) : T.Mem()}
  +e1 = {Ha.cuts.name(v, bs, 7, Rb.Name(k, Rb.Name(root, Rb.Name(c, ds))), e) : Ha.Cuts(v, bs1, Rb.Name(k, Rb.Name(root, Rb.Name(c, ds))))}
  +e2 = {Ha.cuts.name(v, bs1, k, Rb.Name(root, Rb.Name(c, ds)), e1) : Ha.Cuts(v, bs2, Rb.Name(root, Rb.Name(c, ds)))}
  +e3 = {Ha.cuts.name(v, bs2, root, Rb.Name(c, ds), e2) : Ha.Cuts(v, bs3, Rb.Name(c, ds))}
  +e4 = {Ha.cuts.name(v, bs3, c, ds, e3) : Ha.Cuts(v, bs4, ds)}
  +t0 = {St.core.to(v, j, got, h, m, new, old, ss, xs, t) : V.Held(v1, got, h, m, new, old, ss, xs)}
  +t1 = {Ha.held.field(v1, ok, got, h, m, new, old, ss, xs, t0, bs, 7) : V.Held(v1, got, h, m1, new, old, ss, xs)}
  +t2 = {Ha.held.field(v1, ok, got, h, m1, new, old, ss, xs, t1, bs1, k) : V.Held(v1, got, h, m2, new, old, ss, xs)}
  +t3 = {Ha.held.field(v1, ok, got, h, m2, new, old, ss, xs, t2, bs2, root) : V.Held(v1, got, h, m3, new, old, ss, xs)}
  +t4 = {Ha.held.field(v1, ok, got, h, m3, new, old, ss, xs, t3, bs3, c) : V.Held(v1, got, h, m4, new, old, ss, xs)}
  +cc = V.E.c(v)
  +s5 = {K.le.trans(5n, 8n+cc, u, K.le.of_zero(3n+cc), s8) : Gc.Le(5n, u)}
  +ec = {Ha.count.is(v, ok, h, f, n, bs4, ds, e4, K.le.trans(n, Nat.add(n, By.len(cs)), By.len(ds), K.le.add(n, By.len(cs)), Sr.slices.le(sl, cs))) : {U32.to_nat(c) == n : Nat}}
  tag.part(p, v, ok, fd, u, got, got2, ms2, open2, h, top, m, new, old, ss, xs, f, t, bs, 7, Rb.Name(k, Rb.Name(root, Rb.Name(c, ds))), cs, e, s5,
    value.does(p, v1, ok, fd, u, got, got2, ms2, open2, cs, h, top, m, new, old, m1, new, old, ss, xs, f, t1, bs, k, root, c, ds, e1, s5,
      value.done(p, v, ok, lo, fd, u, ms, open, got2, h, top, m, new, old, m4, ss, L.fst(Gc.Le(V.E.last(v), h), Gc.Le(h, V.E.most(v)), f), room, bs, cs, k, root, c, y, hit, few, lt, K.le.trans(2n+cc, 8n+cc, u, L.le.up(6n, cc), s8), g, Hs.Args(V.E.e(v), By.len(bs4), root, n), handle.args(v, ok, h, f, bs, k, root, c, m3, n, ec),
        Ha.handle.is_right()(sl)(u)(Ki(p))(v1)(ok)(linked.kit(p, v, fd))(root)(bs4)(cs)(got)(got2)(h)(m4)(new)(old)(ss)(xs)(t4)(e4)(means)(room)(steps))))
