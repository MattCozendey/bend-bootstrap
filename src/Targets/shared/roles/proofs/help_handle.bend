# roles: a value or a call that comes as slices, in the row of a helper
# =====================================================================
#
# How the row of a helper is read, field by field, and the run of Fun.handle in the words of help_state.bend. The run itself is that of
# commands_handle.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../codec.bend as Cd
import ../commands.bend as Cm
import ../slots.bend as Ss
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_number.bend as Nu
import ./row_bytes.bend as Rb
import ./says_row.bend as Sr
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as Hd
import ./commands_evict.bend as Ev
import ./commands_kids.bend as Kd
import ./help_state.bend as Cs
import ./help_read.bend as Rd
import ./help_slot.bend as Sl2
import ./help_block.bend as Bk
import ./read_state.bend as Rs
import ./commands_state.bend as V
import ./commands_read.bend as Cr
import ./commands_handle_spec.bend as Hn
import ./commands_handle.bend as Hc

# A field
# -------

# the row is bs, the field of v and ys
def At(+x: Cs.Env, +bs: Fs.Bytes(), +v: U32, +ys: Fs.Bytes()) -> Data:
  {Cs.E.all(x) == Fs.Plus(bs, Rb.Name(v, ys)) : Fs.Bytes()}

def at.next(+x: Cs.Env, +bs: Fs.Bytes(), +v: U32, +ys: Fs.Bytes(), h: At(x, bs, v, ys)) -> {Cs.E.all(x) == Fs.Plus(Fs.Plus(bs, Fs.Field(v)), ys) : Fs.Bytes()}:
  Equal.trans(Fs.Bytes(), Cs.E.all(x), Fs.Plus(bs, Rb.Name(v, ys)), Fs.Plus(Fs.Plus(bs, Fs.Field(v)), ys), h, Kd.bytes.next(v, bs, ys))

def ends.pages(+x: Cs.Env, +fine: Cs.Env.fine(x)) -> {Cs.E.end(x) == Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()) : Nat}:
  Bk.room.pages(Cs.E.all(x), Cs.E.e(x), Cs.E.end(x), Cs.E.g(x), Cs.fine.room(x, fine))

def ends.low(+x: Cs.Env, +fine: Cs.Env.fine(x)) -> Gc.Le(32n, Cs.E.end(x)):
  R.low.end(Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.fine.low(x, fine), Bk.place.end(Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.E.g(x), Cs.fine.place(x, fine)))

def row.of(+x: Cs.Env, +fine: Cs.Env.fine(x), +m: T.Mem(), +all: Fs.Bytes(), +e: {Cs.E.all(x) == all : Fs.Bytes()}, +row: By.words(Cs.E.all(x), m, Cs.E.e(x))) -> Ev.Row(all, m, Cs.E.e(x), Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.E.g(x)):
  %e : Ev.Row(_, m, Cs.E.e(x), Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), Cs.E.g(x))
  (Cs.fine.room(x, fine), (row, Cs.fine.past(x, fine)))

def get.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +a: Nt.Wd, +b: Nt.Wd, +e0: {Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls) == Some{a} : Maybe<&2, Nt.Wd>}, +e1: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{b} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), e, Cd.Exp.u32(0), Cd.Exp.u32(1)], ls) == Some{[a, b, Fs.Wd.u32(0), Fs.Wd.u32(1)]} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls), Some{a}, e0) : {Nt.Wds.cons(_, Nt.Wds.cons(Nt.State.exp(R.St(m, r, g), e, ls), Nt.Wds.cons(Some{Fs.Wd.u32(0)}, Nt.Wds.cons(Some{Fs.Wd.u32(1)}, Some{Nil{}})))) == Some{[a, b, Fs.Wd.u32(0), Fs.Wd.u32(1)]} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{b}, e1) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(_, Nt.Wds.cons(Some{Fs.Wd.u32(0)}, Nt.Wds.cons(Some{Fs.Wd.u32(1)}, Some{Nil{}})))) == Some{[a, b, Fs.Wd.u32(0), Fs.Wd.u32(1)]} : Maybe<&2, T.Mem()>}
  {==}

def Reader(+x: Cs.Env) -> Data:
  {Nt.Fun.find(Cs.E.fs(x), Nt.Fn.rt{Cd.Code.field.read(Cs.E.cd(x))}) == Some{Cd.Fun.field.read(Cs.E.cd(x))} : Maybe<&2, Nt.Fun>}

# FACT: the code reads the field of v at the place that the expression e gives
def get.does(+x: Cs.Env, +fine: Cs.Env.fine(x), +fr: Reader(x), +h: Nat, +m: T.Mem(), +row: By.words(Cs.E.all(x), m, Cs.E.e(x)), +bs: Fs.Bytes(), +v: U32, +ys: Fs.Bytes(), +at: At(x, bs, v, ys), +d: Nt.Ins, +e: Nt.Exp, +q: Nat, +steps: Gc.Le(5n, q), +ls: T.Mem(),
  +e0: {Nt.State.exp(Sl2.St(x, h, m), Rt.L(0n), ls) == Some{Nt.Wd.adr{Cs.E.e(x)}} : Maybe<&2, Nt.Wd>}, +e1: {Nt.State.exp(Sl2.St(x, h, m), e, ls) == Some{Nt.Wd.num{By.len(bs)}} : Maybe<&2, Nt.Wd>}, +z: Nt.Res,
  k: Do.Does(d, q, Nt.Wds.snoc(ls, Fs.Wd.u32(v)), Sl2.St(x, h, Ev.Read.mem(v, bs, m)), Cs.E.fs(x), z)) -> Do.Does(Cd.Field.get(Cs.E.cd(x), Rt.L(0n), e, d), q, ls, Sl2.St(x, h, m), Cs.E.fs(x), z):
  +r = {Hp.Regs.at(Cs.E.r(x), h) : Gc.Regs}
  +a = {Nt.Wd.adr{Cs.E.e(x)} : Nt.Wd}
  +b = {Nt.Wd.num{By.len(bs)} : Nt.Wd}
  ([a, b, Fs.Wd.u32(0), Fs.Wd.u32(1)], (Fs.Wd.u32(v), (Sl2.St(x, h, Ev.Read.mem(v, bs, m)), (get.args(m, r, Cs.E.g(x), ls, e, a, b, e0, e1),
    (Kd.read.run(Cs.E.fs(x), Cs.E.cd(x), fr, m, r, Cs.E.g(x), Cs.E.e(x), Cs.E.a(x), Cs.E.c(x), Cs.E.end(x), bs, v, ys, row.of(x, fine, m, Fs.Plus(bs, Rb.Name(v, ys)), at, row), ends.low(x, fine), q, steps), k)))))

def next.does(+x: Cs.Env, +fine: Cs.Env.fine(x), +h: Nat, +m: T.Mem(), +w: Nt.Wd, +ls: T.Mem(), +at: {Nt.Mem.get(m, 24n) == w : Nt.Wd}) -> {Nt.State.exp(Sl2.St(x, h, m), Cm.Exp.next(), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  Ev.next.exp(m, Hp.Regs.at(Cs.E.r(x), h), Cs.E.g(x), Cs.E.end(x), ends.pages(x, fine), ends.low(x, fine), w, ls, at)

# What the law reads
# ------------------

def read.none(ss: Sr.Slices(), +ns: B.Names, +g: Pr.Blocks(), -d: Data, h: {Pr.Slices.read(ss, ns, None{}) == Some{g} : Maybe<&2, Pr.Blocks()>}) -> d:
  match ss h:
    case Nil{} e: K.none.some(Pr.Blocks(), d, g, e)
    case Con{Pr.Slice{_, _, _}, _} e: K.none.some(Pr.Blocks(), d, g, e)

# the values vs of the children, and the item i of the block
def Reads(+ns: B.Names, +got: Pr.Blocks(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks()) -> Data:
  Hp.Ex(B.Vals(), vs => Hp.Ex(B.Item, i => Gc.And({Pr.Blocks.values(got, kids) == Some{vs} : Maybe<&2, B.Vals()>}, Gc.And({B.Body.is(ns, vs, body) == Some{i} : Maybe<&2, B.Item>},
    {Pr.Slices.read(rest, ns, Some{Pr.Table.put(~B.Item, got, cell, i)}) == Some{got2} : Maybe<&2, Pr.Blocks()>}))))

def reads.item(o: Maybe<&2, B.Item>, +ns: B.Names, +got: Pr.Blocks(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks(), +vs: B.Vals(), +ev: {Pr.Blocks.values(got, kids) == Some{vs} : Maybe<&2, B.Vals()>}, +eo: {B.Body.is(ns, vs, body) == o : Maybe<&2, B.Item>},
  h: {Pr.Slices.read(rest, ns, Maybe.map(&2, B.Item, Pr.Blocks(), x => Pr.Table.put(~B.Item, got, cell, x), o)) == Some{got2} : Maybe<&2, Pr.Blocks()>}) -> Reads(ns, got, cell, kids, body, rest, got2):
  match o eo h:
    case None{} _ e: read.none(rest, ns, got2, Reads(ns, got, cell, kids, body, rest, got2), e)
    case Some{+i} eo e: (vs, (i, (ev, (eo, e))))

def reads.vals(v: Maybe<&2, B.Vals()>, +ns: B.Names, +got: Pr.Blocks(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks(), +ev: {Pr.Blocks.values(got, kids) == v : Maybe<&2, B.Vals()>},
  h: {Pr.Slices.read(rest, ns, Maybe.map(&2, B.Item, Pr.Blocks(), x => Pr.Table.put(~B.Item, got, cell, x), Maybe.bind(&2, B.Vals(), B.Item, v, vs => Maybe.bind(&2, Fs.Bytes(), B.Item, Some{body}, b => B.Body.is(ns, vs, b))))) == Some{got2} : Maybe<&2, Pr.Blocks()>}) -> Reads(ns, got, cell, kids, body, rest, got2):
  match v ev h:
    case None{} _ e: read.none(rest, ns, got2, Reads(ns, got, cell, kids, body, rest, got2), e)
    case Some{+vs} +ev e: reads.item(B.Body.is(ns, vs, body), ns, got, cell, kids, body, rest, got2, vs, ev, {==}, e)

def reads(+ns: B.Names, +got: Pr.Blocks(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks(), h: {Pr.Slices.read(Con{Pr.Slice{cell, kids, body}, rest}, ns, Some{got}) == Some{got2} : Maybe<&2, Pr.Blocks()>}) -> Reads(ns, got, cell, kids, body, rest, got2):
  reads.vals(Pr.Blocks.values(got, kids), ns, got, cell, kids, body, rest, got2, {==}, h)

# How long
# --------

# all: the row; it is pre and then so many bytes
def rest.le(+x: Cs.Env, +pre: Fs.Bytes(), +ys: Fs.Bytes(), +e: {Cs.E.all(x) == Fs.Plus(pre, ys) : Fs.Bytes()}) -> Gc.Le(By.len(ys), By.len(Cs.E.all(x))):
  %Equal.sym(Fs.Bytes(), Cs.E.all(x), Fs.Plus(pre, ys), e) : Gc.Le(By.len(ys), By.len(_))
  %Equal.sym(Nat, By.len(Fs.Plus(pre, ys)), Nat.add(By.len(pre), By.len(ys)), K.len.app(Word(8n), pre, ys)) : Gc.Le(By.len(ys), _)
  L.le.up(By.len(pre), By.len(ys))

def count.is(+x: Cs.Env, +fine: Cs.Env.fine(x), +n: Nat, +le: Gc.Le(n, By.len(Cs.E.all(x)))) -> {U32.to_nat(Sr.Count(n)) == n : Nat}:
  U.to.from(n, Sr.short.le(n, Cs.E.all(x), le, Sr.room.short(Cs.E.all(x), Cs.E.e(x), Cs.E.end(x), Cs.E.g(x), Cs.fine.room(x, fine))))

def Row3(+body: Fs.Bytes(), +zs: Fs.Bytes()) -> Fs.Bytes():
  Rb.Name(Sr.Count(By.len(body)), Fs.Plus(body, zs))

def Row1(+kids: List<&2, U32>, +body: Fs.Bytes(), +zs: Fs.Bytes()) -> Fs.Bytes():
  Rb.Name(Sr.Count(Ev.len(kids)), Rb.Names(kids, Row3(body, zs)))

# a slice has more bytes than it has children and words
def slice.long(+cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +zs: Fs.Bytes()) -> Gc.Le(1n+Nat.add(Ev.len(kids), Nat.add(By.len(body), By.len(zs))), By.len(Rb.Name(cell, Row1(kids, body, zs)))):
  +y3 = Row3(body, zs)
  +y1 = Row1(kids, body, zs)
  +j = Ev.len(kids)
  +l = Nat.add(By.len(body), By.len(zs))
  +a = {(%K.len.app(Word(8n), body, zs) : Gc.Le(_, By.len(y3)); Sr.put.le(U32.to_nat(Sr.Count(By.len(body))), Fs.Plus(body, zs))) : Gc.Le(l, By.len(y3))}
  +b = {K.le.trans(Nat.add(j, By.len(y3)), By.len(Rb.Names(kids, y3)), By.len(y1), Sr.names.le(kids, y3), Sr.put.le(U32.to_nat(Sr.Count(j)), Rb.Names(kids, y3))) : Gc.Le(Nat.add(j, By.len(y3)), By.len(y1))}
  K.le.trans(1n+Nat.add(j, l), 1n+By.len(y1), By.len(Rb.Name(cell, y1)), K.le.trans(Nat.add(j, l), Nat.add(j, By.len(y3)), By.len(y1), L.le.both(j, j, l, By.len(y3), K.le.refl(j), a), b), Sr.put.some(U32.to_nat(cell), y1))

# Where a slice ends
# ------------------

def Pre2(+pre: Fs.Bytes(), +cell: U32, +kids: List<&2, U32>) -> Fs.Bytes():
  Fs.Plus(Fs.Plus(pre, Fs.Field(cell)), Fs.Field(Sr.Count(Ev.len(kids))))

def Pre4(+pre: Fs.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes()) -> Fs.Bytes():
  Fs.Plus(Rb.End(kids, Pre2(pre, cell, kids)), Fs.Field(Sr.Count(By.len(body))))

# the bytes up to the end of the slice
def Pre(+pre: Fs.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes()) -> Fs.Bytes():
  Fs.Plus(Pre4(pre, cell, kids, body), body)

def at.names(+x: Cs.Env, +pre: Fs.Bytes(), +kids: List<&2, U32>, +ys: Fs.Bytes(), +e: {Cs.E.all(x) == Fs.Plus(pre, Rb.Names(kids, ys)) : Fs.Bytes()}) -> {Cs.E.all(x) == Fs.Plus(Rb.End(kids, pre), ys) : Fs.Bytes()}:
  Equal.trans(Fs.Bytes(), Cs.E.all(x), Fs.Plus(pre, Rb.Names(kids, ys)), Fs.Plus(Rb.End(kids, pre), ys), e, Equal.sym(Fs.Bytes(), Fs.Plus(Rb.End(kids, pre), ys), Fs.Plus(pre, Rb.Names(kids, ys)), Rb.end.is(kids, pre, ys)))

def at.slice(+x: Cs.Env, +pre: Fs.Bytes(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +zs: Fs.Bytes(), +at: At(x, pre, cell, Row1(kids, body, zs))) -> {Cs.E.all(x) == Fs.Plus(Pre(pre, cell, kids, body), zs) : Fs.Bytes()}:
  +c = Sr.Count(Ev.len(kids))
  +lb = Sr.Count(By.len(body))
  +pre2 = Pre2(pre, cell, kids)
  +at2 = {at.next(x, Fs.Plus(pre, Fs.Field(cell)), c, Rb.Names(kids, Row3(body, zs)), at.next(x, pre, cell, Row1(kids, body, zs), at)) : {Cs.E.all(x) == Fs.Plus(pre2, Rb.Names(kids, Row3(body, zs))) : Fs.Bytes()}}
  +at4 = {at.next(x, Rb.End(kids, pre2), lb, Fs.Plus(body, zs), at.names(x, pre2, kids, Row3(body, zs), at2)) : {Cs.E.all(x) == Fs.Plus(Pre4(pre, cell, kids, body), Fs.Plus(body, zs)) : Fs.Bytes()}}
  Equal.trans(Fs.Bytes(), Cs.E.all(x), Fs.Plus(Pre4(pre, cell, kids, body), Fs.Plus(body, zs)), Fs.Plus(Pre(pre, cell, kids, body), zs), at4, Equal.sym(Fs.Bytes(), Fs.Plus(Pre(pre, cell, kids, body), zs), Fs.Plus(Pre4(pre, cell, kids, body), Fs.Plus(body, zs)), Rb.plus.plus(Pre4(pre, cell, kids, body), body, zs)))

# the bytes up to the end of the slices
def Pres(ss: Sr.Slices(), +pre: Fs.Bytes()) -> Fs.Bytes():
  match ss:
    case Nil{}: pre
    case Con{Pr.Slice{cell, +kids, +body}, rest}: Pres(rest, Pre(pre, cell, kids, body))

def Count(ss: Sr.Slices()) -> Nat:
  List.length(&2, Pr.Slice<Fs.Bytes()>, ss)

def mem.at(+x: Cs.Env, +fine: Cs.Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(Cs.E.r(x)), h), +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +live: Cs.Live(x, h, new, old), +v: U32, +bs: Fs.Bytes(), +ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> Cs.Mem.ok(x, Ev.Read.mem(v, bs, m), new, old, ss, xs):
  Cs.mem.one(x, fine, h, up, m, new, old, ss, xs, live, 24n, Nt.Wd.num{By.len(Fs.Plus(bs, Fs.Field(v)))}, Cs.low.free(x, h, 24n, {==}, {==}, {==}), ok)

# there is a word past the limit of the cells
def past.end(+x: Cs.Env, +fine: Cs.Env.fine(x), +t: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +live: Cs.Live(x, t, new, old), +h: Nat, +le: Gc.Le(h, Bk.Lim(x))) -> Gc.Le(1n+h, Cs.E.end(x)):
  +e = {Equal.trans(Nat, Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), t)), Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()), Cs.E.end(x), Bk.live.pages(x, Cs.E.g(x), t, new, old, live), Equal.sym(Nat, Cs.E.end(x), Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()), ends.pages(x, fine))) : {Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), t)) == Cs.E.end(x) : Nat}}
  +most = Hp.Regs.most(Cs.E.y(x), Cs.E.r(x))
  +me = {(%e : Gc.Le(most, _); Rd.ends(x, fine, t, new, old, live)) : Gc.Le(most, Cs.E.end(x))}
  K.le.trans(1n+h, most, Cs.E.end(x), L.le.both(1n, Rt.Layout.spare(Cs.E.y(x)), h, Bk.Lim(x), Wr.fine.some(Cs.E.y(x), Cs.fine.layout(x, fine)), le), me)

# The end
# -------

# the word w is what the slot of the root has: none, or a value of ss
def Rooted(+x: Cs.Env, +root: U32, +o: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +w: Nt.Wd) -> Data:
  Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Hp.Ex(Fl.Val, v => Gc.And({H.Seens.at(ss, Nu.Cell(root)) == Some{H.Seen{2n, v}} : Ts.X()}, Gc.And({Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(v), o, new, old, w)))))

# the run r ends after the slices, at the place p, with left bytes of the row
def Handled(+x: Cs.Env, +got: Pr.Blocks(), +root: U32, +p: Nat, +left: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, h => Hp.Ex(T.Mem(), o => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Hp.Ex(Cs.Spots(), new => Hp.Ex(Cs.Spots(), old => Hp.Ex(Nt.Wd, w => Gc.And({r == Nt.Res.ret{w, Sl2.St(x, h, o)} : Nt.Res},
    Gc.And(Cs.Inv(x, Cs.Now{h, o, new, old, ss, xs}), Gc.And(H.Got.seen(got, Cs.E.cs(x), ss), Gc.And(Gc.Le(Nat.add(left, h), Bk.Lim(x)), Gc.And({Nt.Mem.get(o, 24n) == Nt.Wd.num{p} : Nt.Wd}, Rooted(x, root, o, new, old, ss, w)))))))))))))

# The run
# -------

# this helper as commands_handle.bend sees it
def Kit(+x: Cs.Env) -> Hn.Kit:
  Hn.Kit{Cs.E.fs(x), Cs.E.v(x), Cs.E.cd(x), Cs.E.bl(x), Cs.E.sl(x), Cs.E.ns(x), Cs.E.us(x), Cr.Taker.frame{Cs.E.d(x)}}

def View(+x: Cs.Env) -> V.Env:
  V.Env{Cs.E.y(x), Cs.E.l(x), Cs.E.max(x), Cs.E.r(x), Cs.E.g(x), Cs.E.cs(x), Cs.E.a(x), Cs.E.c(x), Cs.E.e(x), Cs.E.all(x), Cs.E.m0(x), Cs.E.new0(x), Cs.E.old0(x), Cs.E.ss0(x), Cs.E.k(x)}

# the functions that a row uses, and those of a handle
def Linked(+x: Cs.Env) -> Data:
  Gc.And(Reader(x), Hn.Linked(Kit(x), View(x)))

def linked.field(+x: Cs.Env, h: Linked(x)) -> Reader(x): (a, _) = h; a
def linked.kit(+x: Cs.Env, h: Linked(x)) -> Hn.Linked(Kit(x), View(x)): (_, a) = h; a

def end.is(+x: Cs.Env, +fine: Cs.Env.fine(x), +t: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +live: Cs.Live(x, t, new, old)) -> {Gc.Regs.end(Cs.E.r(x)) == Cs.E.end(x) : Nat}:
  +p = {Nat.mul(Hp.Eng.pages(Cs.E.g(x)), Nt.Page.words()) : Nat}
  Equal.trans(Nat, Gc.Regs.end(Cs.E.r(x)), Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), t)), Cs.E.end(x), Equal.sym(Nat, Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), t)), Gc.Regs.end(Cs.E.r(x)), Rs.at.end(Cs.E.r(x), t)),
    Equal.trans(Nat, Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), t)), p, Cs.E.end(x), Bk.live.pages(x, Cs.E.g(x), t, new, old, live), Equal.sym(Nat, Cs.E.end(x), p, ends.pages(x, fine))))

def view.ok(+x: Cs.Env, +fine: Cs.Env.fine(x), +t: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +live: Cs.Live(x, t, new, old)) -> V.Ok(View(x)):
  +e = {Equal.sym(Nat, Gc.Regs.end(Cs.E.r(x)), Cs.E.end(x), end.is(x, fine, t, new, old, live)) : {Cs.E.end(x) == Gc.Regs.end(Cs.E.r(x)) : Nat}}
  ((Cs.fine.layout(x, fine), ((%e : R.Place(Cs.E.a(x), Cs.E.c(x), _, Cs.E.g(x)); Cs.fine.place(x, fine)), Equal.trans(Nat, Cs.E.c(x), U32.to_nat(Ss.Slots.count()), Nat.mul(2n, Nu.Room()), Cs.fine.count(x, fine), {==}))),
    ((Cs.fine.start(x, fine), Cs.fine.old(x, fine)), (Cs.fine.past(x, fine), (Cs.fine.row(x, fine), (%Rs.at.end(Cs.E.r(x), t) : Gc.Le(Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)), _); Rd.ends(x, fine, t, new, old, live))))))

def view.held(+x: Cs.Env, +t: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), inv: Cs.Inv(x, Cs.Now{t, m, new, old, ss, xs})) -> V.Held(View(x), got, t, m, new, old, ss, xs):
  match inv:
    case Tuple{Tuple{+up, +live}, Tuple{+ev, Tuple{+fl, Tuple{+tb, Tuple{+row, Tuple{+kp, +lo}}}}}}: (live, (kp, (tb, (seen, (ev, (lo, (row, up)))))))

# the word of the flat arrays is none of those that a command changes, so it is there after the handle too
def view.inv(+x: Cs.Env, +fine: Cs.Env.fine(x), +m: T.Mem(), +flats: Ah.Flats(m, Cs.E.max(x)), +lows: Hd.Lows(Cs.E.a(x), Cs.E.m0(x), m), +got: Pr.Blocks(), +h: Nat, +n: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), held: V.Held(View(x), got, h, n, new, old, ss, xs)) ->
  Gc.And(Cs.Inv(x, Cs.Now{h, n, new, old, ss, xs}), H.Got.seen(got, Cs.E.cs(x), ss)):
  match held:
    case Tuple{+live, Tuple{+kp, Tuple{+tb, Tuple{+seen, Tuple{+ev, Tuple{+lo, Tuple{+row, +up}}}}}}}:
      +lt = {K.le.trans(2n, 32n, Cs.E.a(x), {==}, Cs.fine.low(x, fine)) : Gc.Le(2n, Cs.E.a(x))}
      +e = {Equal.trans(Nt.Wd, Nt.Mem.get(n, 1n), Nt.Mem.get(Cs.E.m0(x), 1n), Nt.Mem.get(m, 1n), Hd.lows.at(Cs.E.a(x), Cs.E.m0(x), n, 1n, lt, {==}, lo), Equal.sym(Nt.Wd, Nt.Mem.get(m, 1n), Nt.Mem.get(Cs.E.m0(x), 1n), Hd.lows.at(Cs.E.a(x), Cs.E.m0(x), m, 1n, lt, {==}, lows))) : {Nt.Mem.get(n, 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}}
      (((up, live), (ev, (Ah.flats.move(m, n, Cs.E.max(x), e, flats), (tb, (row, (kp, lo)))))), seen)

# How much
# --------

# what the slices take, and their steps, from the bytes that they have. c: the slots
def Sizes(+ss: Sr.Slices(), +tail: Fs.Bytes(), +c: Nat) -> Data:
  +l = By.len(Sr.Slices.row(ss, tail))
  Gc.And(Gc.Le(Nat.add(Hn.Need(ss), By.len(tail)), l), Gc.Le(Hn.Steps(ss, c), Nat.add(Count(ss), Nat.add(Nat.mul(2n, l), Nat.add(40n, c)))))

# j: the children, n: the words of the body, b: its bytes, z: those of the rest, l: all of them
def sizes.next(+j: Nat, +n: Nat, +b: Nat, +z: Nat, +l: Nat, +t: Nat, +need: Nat, +steps: Nat, +k: Nat, +c: Nat, +e: {b == Nat.mul(8n, n) : Nat}, +long: Gc.Le(1n+Nat.add(j, Nat.add(b, z)), l), +h: Gc.Le(Nat.add(need, t), z), +g: Gc.Le(steps, Nat.add(k, Nat.add(Nat.mul(2n, z), Nat.add(40n, c))))) ->
  Gc.And(Gc.Le(Nat.add(Nat.add(Nat.add(j, Nat.mul(2n, n)), need), t), l), Gc.Le(1n+Nat.add(Nat.add(j, Nat.mul(16n, n)), steps), Nat.add(1n+k, Nat.add(Nat.mul(2n, l), Nat.add(40n, c))))):
  +long2 = {(%e : Gc.Le(1n+Nat.add(j, Nat.add(_, z)), l); long) : Gc.Le(1n+Nat.add(j, Nat.add(Nat.mul(8n, n), z)), l)}
  (L.lin([j, n, z, l, t, need], L.P{L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, L.V{5n}}, L.V{4n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}}}, L.V{2n}}}}, L.V{3n}}, L.F{L.P{L.V{5n}, L.V{4n}}, L.V{2n}}], (long2, (h, Unit{})), {==}),
    L.lin([j, n, z, l, steps, k, c], L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}}}}}}}}}}}}, L.V{4n}}}, L.P{L.P{L.C{1n}, L.V{5n}}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}, L.P{L.C{40n}, L.V{6n}}}},
      [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}}}, L.V{2n}}}}, L.V{3n}}, L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}}}, L.V{2n}}}}, L.V{3n}}, L.F{L.V{4n}, L.P{L.V{5n}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}, L.P{L.C{40n}, L.V{6n}}}}}], (long2, (long2, (g, Unit{}))), {==}))

def sizes.join(+cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +tail: Fs.Bytes(), +c: Nat, +e: {By.len(body) == Nat.mul(8n, Cr.Count(body)) : Nat}, h: Sizes(rest, tail, c)) -> Sizes(Con{Pr.Slice{cell, kids, body}, rest}, tail, c):
  (+need, +steps) = h
  +row = Sr.Slices.row(rest, tail)
  sizes.next(Ev.len(kids), Cr.Count(body), By.len(body), By.len(row), By.len(Rb.Name(cell, Row1(kids, body, row))), By.len(tail), Hn.Need(rest), Hn.Steps(rest, c), Count(rest), c, e, slice.long(cell, kids, body, row), need, steps)

def sizes.con(+ns: B.Names, +got: Pr.Blocks(), +cell: U32, +kids: List<&2, U32>, +body: Fs.Bytes(), +rest: Sr.Slices(), +got2: Pr.Blocks(), +tail: Fs.Bytes(), +c: Nat, r: Reads(ns, got, cell, kids, body, rest, got2),
  ih: @+g: Pr.Blocks() -> {Pr.Slices.read(rest, ns, Some{g}) == Some{got2} : Maybe<&2, Pr.Blocks()>} -> Sizes(rest, tail, c)) -> Sizes(Con{Pr.Slice{cell, kids, body}, rest}, tail, c):
  (+vs, (+i, (_, (+means, more)))) = r
  +z = By.len(Sr.Slices.row(rest, tail))
  sizes.join(cell, kids, body, rest, tail, c, L.snd({B.Item.is_good(i) == True{} : Bool}, {By.len(body) == Nat.mul(8n, Cr.Count(body)) : Nat}, Cr.means.good(ns, vs, body, i, means)), ih(Pr.Table.put(~B.Item, got, cell, i))(more))

def sizes(ss: Sr.Slices(), +ns: B.Names, +got: Pr.Blocks(), +got2: Pr.Blocks(), +tail: Fs.Bytes(), +c: Nat, h: {Pr.Slices.read(ss, ns, Some{got}) == Some{got2} : Maybe<&2, Pr.Blocks()>}) -> Sizes(ss, tail, c):
  match ss h:
    case Nil{} _: (K.le.refl(By.len(tail)), L.le.up(Nat.mul(2n, By.len(tail)), Nat.add(40n, c)))
    case Con{Pr.Slice{+cell, +kids, +body}, +rest} e: sizes.con(ns, got, cell, kids, body, rest, got2, tail, c, reads(ns, got, cell, kids, body, rest, got2, e), +g => i => sizes(rest, ns, g, got2, tail, c, i))

def ok.flat(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> Ah.Flats(m, Cs.E.max(x)): (f, _) = ok; f
def ok.low(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> Hd.Lows(Cs.E.a(x), Cs.E.m0(x), m): (_, (_, (_, (_, l)))) = ok; l

# the bytes before the end of the slices
def pres.at(ss: Sr.Slices(), +x: Cs.Env, +pre: Fs.Bytes(), +tail: Fs.Bytes(), +at: {Cs.E.all(x) == Fs.Plus(pre, Sr.Slices.row(ss, tail)) : Fs.Bytes()}) -> {Cs.E.all(x) == Fs.Plus(Pres(ss, pre), tail) : Fs.Bytes()}:
  match ss at:
    case Nil{} at: at
    case Con{Pr.Slice{+cell, +kids, +body}, +rest} +at: pres.at(rest, x, Pre(pre, cell, kids, body), tail, at.slice(x, pre, cell, kids, body, Sr.Slices.row(rest, tail), at))

# two starts of the same row before the same end
def starts.same(+a: Fs.Bytes(), +b: Fs.Bytes(), +tail: Fs.Bytes(), +all: Fs.Bytes(), +ha: {Fs.Plus(a, tail) == all : Fs.Bytes()}, +hb: {all == Fs.Plus(b, tail) : Fs.Bytes()}) -> {By.len(a) == By.len(b) : Nat}:
  +e = {Equal.trans(Fs.Bytes(), Fs.Plus(a, tail), all, Fs.Plus(b, tail), ha, hb) : {Fs.Plus(a, tail) == Fs.Plus(b, tail) : Fs.Bytes()}}
  +f = {Equal.cong(Fs.Bytes(), Nat, z => By.len(z), Fs.Plus(a, tail), Fs.Plus(b, tail), e) : {By.len(Fs.Plus(a, tail)) == By.len(Fs.Plus(b, tail)) : Nat}}
  +g = {(%K.len.app(Word(8n), a, tail) : {_ == Nat.add(By.len(b), By.len(tail)) : Nat}; (%K.len.app(Word(8n), b, tail) : {By.len(Fs.Plus(a, tail)) == _ : Nat}; f)) : {Nat.add(By.len(a), By.len(tail)) == Nat.add(By.len(b), By.len(tail)) : Nat}}
  +l1 = {L.lin([By.len(a), By.len(b), By.len(tail)], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{2n}}}], (L.le.eq(Nat.add(By.len(a), By.len(tail)), Nat.add(By.len(b), By.len(tail)), g), Unit{}), {==}) : Gc.Le(By.len(a), By.len(b))}
  +l2 = {L.lin([By.len(a), By.len(b), By.len(tail)], L.V{1n}, L.V{0n}, [L.F{L.P{L.V{1n}, L.V{2n}}, L.P{L.V{0n}, L.V{2n}}}], (L.le.eq(Nat.add(By.len(b), By.len(tail)), Nat.add(By.len(a), By.len(tail)), Equal.sym(Nat, Nat.add(By.len(a), By.len(tail)), Nat.add(By.len(b), By.len(tail)), g)), Unit{}), {==}) : Gc.Le(By.len(b), By.len(a))}
  L.le.anti(By.len(a), By.len(b), l1, l2)

def done.handled(+x: Cs.Env, +fine: Cs.Env.fine(x), +m: T.Mem(), +flats: Ah.Flats(m, Cs.E.max(x)), +lows: Hd.Lows(Cs.E.a(x), Cs.E.m0(x), m), +ss: Sr.Slices(), +got: Pr.Blocks(), +root: U32, +pre: Fs.Bytes(), +tail: Fs.Bytes(), +at: {Cs.E.all(x) == Fs.Plus(pre, Sr.Slices.row(ss, tail)) : Fs.Bytes()}, +t: Nat, +left: Gc.Le(Nat.add(By.len(tail), Nat.add(Hn.Need(ss), t)), Bk.Lim(x)), +z: Nt.Res,
  d: Hn.Done(View(x), got, root, tail, t, Nat.add(Hn.Need(ss), t), z)) -> Handled(x, got, root, By.len(Pres(ss, pre)), By.len(tail), z):
  match d:
    case Tuple{+w, Tuple{+o, Tuple{+i, Tuple{+new, Tuple{+old, Tuple{+sn, Tuple{+xs, Tuple{+ran, Tuple{Tuple{_, +hi}, Tuple{+held, Tuple{Tuple{+ds, Tuple{+row, +word}}, +rooted}}}}}}}}}}}:
      +both = {view.inv(x, fine, m, flats, lows, got, i, o, new, old, sn, xs, held) : Gc.And(Cs.Inv(x, Cs.Now{i, o, new, old, sn, xs}), H.Got.seen(got, Cs.E.cs(x), sn))}
      (i, (o, (sn, (xs, (new, (old, (w, (ran, (L.fst(Cs.Inv(x, Cs.Now{i, o, new, old, sn, xs}), H.Got.seen(got, Cs.E.cs(x), sn), both), (L.snd(Cs.Inv(x, Cs.Now{i, o, new, old, sn, xs}), H.Got.seen(got, Cs.E.cs(x), sn), both),
        (K.le.trans(Nat.add(By.len(tail), i), Nat.add(By.len(tail), Nat.add(Hn.Need(ss), t)), Bk.Lim(x), L.le.both(By.len(tail), By.len(tail), i, Nat.add(Hn.Need(ss), t), K.le.refl(By.len(tail)), hi), left),
          ((%starts.same(ds, Pres(ss, pre), tail, Cs.E.all(x), row, pres.at(ss, x, pre, tail, at)) : {Nt.Mem.get(o, 24n) == Nt.Wd.num{_} : Nt.Wd}; word), rooted))))))))))))

# FACT: a handle reads its slices as the law does, and gives what the slot of the root has. tail: the bytes of the row after them. After it the row
# has as many steps left as the slices need, less one for each
def handle.run(+ss: Sr.Slices(), +x: Cs.Env, +fine: Cs.Env.fine(x), +lk: Linked(x), +t: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +sn: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{t, m, new, old, sn, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), sn), +got2: Pr.Blocks(), +says: {Pr.Slices.read(ss, Rd.Names(x), Some{got}) == Some{got2} : Maybe<&2, Pr.Blocks()>},
  +pre: Fs.Bytes(), +tail: Fs.Bytes(), +at: {Cs.E.all(x) == Fs.Plus(pre, Sr.Slices.row(ss, tail)) : Fs.Bytes()}, +room: Gc.Le(Nat.add(By.len(Sr.Slices.row(ss, tail)), t), Bk.Lim(x)), +root: U32, +u: Nat, +steps: Bk.Enough(x, u)) ->
  Handled(x, got2, root, By.len(Pres(ss, pre)), By.len(tail), Sl2.Run(x, 1n+Nat.add(Count(ss), u), By.len(pre), root, Count(ss), t, m)):
  +live = Sl2.inv.live(x, t, m, new, old, sn, xs, inv)
  +ok = Sl2.inv.mem(x, t, m, new, old, sn, xs, inv)
  +l = By.len(Sr.Slices.row(ss, tail))
  +c = Cs.E.c(x)
  +n = Count(ss)
  +q = {1n+Nat.add(n, u) : Nat}
  +sz = {sizes(ss, Rd.Names(x), got, got2, tail, c, says) : Sizes(ss, tail, c)}
  +nd = {L.fst(Gc.Le(Nat.add(Hn.Need(ss), By.len(tail)), l), Gc.Le(Hn.Steps(ss, c), Nat.add(n, Nat.add(Nat.mul(2n, l), Nat.add(40n, c)))), sz) : Gc.Le(Nat.add(Hn.Need(ss), By.len(tail)), l)}
  +st = {L.snd(Gc.Le(Nat.add(Hn.Need(ss), By.len(tail)), l), Gc.Le(Hn.Steps(ss, c), Nat.add(n, Nat.add(Nat.mul(2n, l), Nat.add(40n, c)))), sz) : Gc.Le(Hn.Steps(ss, c), Nat.add(n, Nat.add(Nat.mul(2n, l), Nat.add(40n, c))))}
  +all = By.len(Cs.E.all(x))
  +left = {L.lin([Hn.Need(ss), By.len(tail), l, t, Bk.Lim(x)], L.P{L.V{1n}, L.P{L.V{0n}, L.V{3n}}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}], (nd, (room, Unit{})), {==}) : Gc.Le(Nat.add(By.len(tail), Nat.add(Hn.Need(ss), t)), Bk.Lim(x))}
  +most = {K.le.trans(Nat.add(Hn.Need(ss), t), Bk.Lim(x), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)), K.le.trans(Nat.add(Hn.Need(ss), t), Nat.add(By.len(tail), Nat.add(Hn.Need(ss), t)), Bk.Lim(x), L.le.up(By.len(tail), Nat.add(Hn.Need(ss), t)), left), Bk.lim.most(Cs.E.y(x), Cs.E.r(x))) : Gc.Le(Nat.add(Hn.Need(ss), t), Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)))}
  +fuel = {L.lin([Hn.Steps(ss, c), n, l, c, all, u], L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{5n}}},
    [L.F{L.V{0n}, L.P{L.V{1n}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}, L.P{L.C{40n}, L.V{3n}}}}}, L.F{L.V{2n}, L.V{4n}}, L.F{L.V{2n}, L.V{4n}}, L.F{L.P{L.P{L.V{4n}, L.P{L.V{4n}, L.C{0n}}}, L.P{L.C{40n}, L.V{3n}}}, L.V{5n}}], (st, (rest.le(x, pre, Sr.Slices.row(ss, tail), at), (rest.le(x, pre, Sr.Slices.row(ss, tail), at), (steps, Unit{})))), {==}) : Gc.Le(Hn.Steps(ss, c), q)}
  done.handled(x, fine, m, ok.flat(x, m, new, old, sn, xs, ok), ok.low(x, m, new, old, sn, xs, ok), ss, got2, root, pre, tail, at, t, left, Sl2.Run(x, q, By.len(pre), root, n, t, m),
    Hc.handle.run(ss, q, Kit(x), View(x), view.ok(x, fine, t, new, old, live), linked.kit(x, lk), root, pre, tail, got, got2, t, m, new, old, sn, xs, view.held(x, t, m, new, old, sn, xs, got, seen, inv), Equal.sym(Fs.Bytes(), Cs.E.all(x), Fs.Plus(pre, Sr.Slices.row(ss, tail)), at), says, most, fuel))
