# roles: a message of any number of fields
# ========================================
#
# The runs of Fun.size, Fun.fields and Fun.tell: the words of the fields, each a U32, become the bytes that the law says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../codec.bend as Cd
import ../message.bend as Ms
import ./field_spec.bend as S
import ./field_write.bend as Fw
import ./field_size.bend as Fz
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./commands_evict.bend as Ev

# the words from d on are the numbers vs
def Words(vs: Rb.Us(), +m: T.Mem(), +d: Nat) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{v, rest}:
      Gc.And({Nt.Mem.get(m, d) == S.Wd.u32(v) : Nt.Wd}, Words(rest, m, 1n+d))

def room.less(+xs: S.Bytes(), +ys: S.Bytes(), +a: Nat, +end: Nat, +g: Hp.Eng, +le: Gc.Le(By.len(xs), By.len(ys)), h: S.Room(ys, a, end, g)) -> S.Room(xs, a, end, g):
  match h:
    case Tuple{e, Tuple{c, Tuple{two, +all}}}:
      +j = Nt.Byte.words(By.len(xs))
      +k = Nt.Byte.words(By.len(ys))
      (e, (c, (two, L.lin([j, k, a, end], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (Gb.words.mono(By.len(xs), By.len(ys), le), (all, Unit{})), {==}))))

# Expressions
# -----------

def add.exp(s: Nt.State, +ls: T.Mem(), +e: Nt.Exp, +f: Nt.Exp, x: U32, y: U32, he: {Nt.State.exp(s, e, ls) == Some{S.Wd.u32(x)} : Maybe<&2, Nt.Wd>}, hf: {Nt.State.exp(s, f, ls) == Some{S.Wd.u32(y)} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(s, Cd.Exp.add(e, f), ls) == Some{S.Wd.u32(U32.add(x, y))} : Maybe<&2, Nt.Wd>}:
  match s x y he hf:
    case Nt.State{+m, +gs, +pages, +max, +oks} U32{+a} U32{+b} +he +hf:
      +t = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +o = {Nt.Op.prim{Nt.Prim.u32_add{}} : Nt.Op}
      +z = {Some{S.Wd.u32(U32.add(U32{a}, U32{b}))} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(t, e, ls), Some{Nt.Wd.u32{a}}, he) : {Nt.Exp.op.run(o, _, Nt.State.exp(t, f, ls)) == z : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(t, f, ls), Some{Nt.Wd.u32{b}}, hf) : {Nt.Exp.op.run(o, Some{Nt.Wd.u32{a}}, _) == z : Maybe<&2, Nt.Wd>}
      {==}

# the length so far with the one of the field that f gives
def sum.exp(+s: Nt.State, +ls: T.Mem(), +e: Nt.Exp, +f: Nt.Exp, +k: Nat, +v: U32, +he: {Nt.State.exp(s, e, ls) == Some{S.Wd.u32(U32.from_nat(k))} : Maybe<&2, Nt.Wd>}, +hf: {Nt.State.exp(s, f, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(s, Cd.Exp.add(e, Cd.Field.size(f)), ls) == Some{S.Wd.u32(U32.from_nat(Nat.add(k, By.len(S.Field(v)))))} : Maybe<&2, Nt.Wd>}:
  +n = By.len(S.Field(v))
  %Su.add(k, n) : {Nt.State.exp(s, Cd.Exp.add(e, Cd.Field.size(f)), ls) == Some{S.Wd.u32(_)} : Maybe<&2, Nt.Wd>}
  add.exp(s, ls, e, Cd.Field.size(f), U32.from_nat(k), U32.from_nat(n), he, S.field.size(s, ls, f, v, hf))

# the word at the address that e gives
def word.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +eq: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ls: T.Mem(), +e: Nt.Exp, +d: Nat, +w: Nt.Wd, +le: Gc.Le(1n+d, end),
  +he: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{Nt.Wd.adr{d}} : Maybe<&2, Nt.Wd>}, +h: {Nt.Mem.get(m, d) == w : Nt.Wd}) -> {Nt.State.exp(R.St(m, r, g), Nt.Exp.load{e, 0n}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.adr{d}}, he) : {Nt.Exp.load.run(m, Hp.Eng.pages(g), _, 0n) == Some{w} : Maybe<&2, Nt.Wd>}
  %h : {Nt.Exp.load.run(m, Hp.Eng.pages(g), Some{Nt.Wd.adr{d}}, 0n) == Some{_} : Maybe<&2, Nt.Wd>}
  O.load(m, Hp.Eng.pages(g), end, d, 0n, eq, le)

def three.exp(s: Nt.State, +ls: T.Mem(), +e: Nt.Exp, +f: Nt.Exp, +o: Nt.Exp, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, he: {Nt.State.exp(s, e, ls) == Some{x} : Maybe<&2, Nt.Wd>}, hf: {Nt.State.exp(s, f, ls) == Some{y} : Maybe<&2, Nt.Wd>}, ho: {Nt.State.exp(s, o, ls) == Some{z} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(s, [e, f, o], ls) == Some{[x, y, z]} : Maybe<&2, T.Mem()>}:
  match s he hf ho:
    case Nt.State{+m, +gs, +pages, _, _} +he +hf +ho:
      +r = {Some{[x, y, z]} : Maybe<&2, T.Mem()>}
      +we = {Nt.Exp.run(e, ls, m, gs, pages) : Maybe<&2, Nt.Wd>}
      +wf = {Nt.Exp.run(f, ls, m, gs, pages) : Maybe<&2, Nt.Wd>}
      +wo = {Nt.Exp.run(o, ls, m, gs, pages) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, we, Some{x}, he) : {Nt.Wds.cons(_, Nt.Wds.cons(wf, Nt.Wds.cons(wo, Some{Nil{}}))) == r : Maybe<&2, T.Mem()>}
      %Equal.sym(Maybe<&2, Nt.Wd>, wf, Some{y}, hf) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(_, Nt.Wds.cons(wo, Some{Nil{}}))) == r : Maybe<&2, T.Mem()>}
      %Equal.sym(Maybe<&2, Nt.Wd>, wo, Some{z}, ho) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(_, Some{Nil{}}))) == r : Maybe<&2, T.Mem()>}
      {==}

# Size
# ----

def len(vs: Rb.Us()) -> Nat:
  List.length(&2, U32, vs)

def size.args(+d: Nat, +n: Nat, +x: Nt.Wd, +fd: {Nt.Nat.fits(1n+d) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +w: Maybe<&2, Nt.Wd>, +hw: {w == Some{x} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{d}, Nt.Wd.num{1n}), Nt.Wds.cons(Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}), Nt.Wds.cons(w, Some{Nil{}}))) == Some{[Nt.Wd.adr{1n+d}, Nt.Wd.num{n}, x]} : Maybe<&2, T.Mem()>}:
  +z = {Some{[Nt.Wd.adr{1n+d}, Nt.Wd.num{n}, x]} : Maybe<&2, T.Mem()>}
  +dn = {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}) : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{d}, Nt.Wd.num{1n}), Some{Nt.Wd.adr{1n+d}}, O.plus(d, 1n, fd)) : {Nt.Wds.cons(_, Nt.Wds.cons(dn, Nt.Wds.cons(w, Some{Nil{}}))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, dn, Some{Nt.Wd.num{n}}, Ev.less.one(n, fn)) : {Nt.Wds.cons(Some{Nt.Wd.adr{1n+d}}, Nt.Wds.cons(_, Nt.Wds.cons(w, Some{Nil{}}))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{x}, hw) : {Nt.Wds.cons(Some{Nt.Wd.adr{1n+d}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(_, Some{Nil{}}))) == z : Maybe<&2, T.Mem()>}
  {==}

def Pages(+end: Nat, +g: Hp.Eng) -> Data:
  Gc.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), end))

# FACT: size gives the length of the fields vs, and what it got
def size.run(vs: Rb.Us(), q: Nat, +k: Nat, +d: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +p: Pages(end, g), +b: Nat, +fs: R.Funs(), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(b)}) == Some{Ms.Fun.size(b)} : Maybe<&2, Nt.Fun>},
  h: Words(vs, m, d), +le: Gc.Le(1n+Nat.add(len(vs), d), end), +steps: Gc.Le(1n+len(vs), q)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Ms.Code.size(b)}, [Nt.Wd.adr{d}, Nt.Wd.num{len(vs)}, S.Wd.u32(U32.from_nat(k))], R.St(m, r, g), fs) == Nt.Res.ret{S.Wd.u32(U32.from_nat(Rb.Total(vs, k))), R.St(m, r, g)} : Nt.Res}:
  match vs q p h:
    case vs 0n _ _:
      K.ff({Gc.Fn.run(0n, Nt.Fn.rt{Ms.Code.size(b)}, [Nt.Wd.adr{d}, Nt.Wd.num{len(vs)}, S.Wd.u32(U32.from_nat(k))], R.St(m, r, g), fs) == Nt.Res.ret{S.Wd.u32(U32.from_nat(Rb.Total(vs, k))), R.St(m, r, g)} : Nt.Res}, steps)
    case Nil{} 1n+(+u) _ _:
      +x = {S.Wd.u32(U32.from_nat(k)) : Nt.Wd}
      Do.fun.run(Ms.Fun.size(b), u, [Nt.Wd.adr{d}, Nt.Wd.num{0n}, x], R.St(m, r, g), fs, Nt.Res.ret{x, R.St(m, r, g)}, found, {==}, Inl{({==}, (x, ({==}, {==})))})
    case Con{+v, +rest} 1n+(+u) Tuple{+eq, +cap} Tuple{+hv, h}:
      +n = len(rest)
      +x = {S.Wd.u32(U32.from_nat(k)) : Nt.Wd}
      +ls = {[Nt.Wd.adr{d}, Nt.Wd.num{1n+n}, x] : T.Mem()}
      +ls2 = {[Nt.Wd.adr{d}, Nt.Wd.num{1n+n}, x, S.Wd.u32(v)] : T.Mem()}
      +s = {R.St(m, r, g) : Nt.State}
      +k2 = Nat.add(k, By.len(S.Field(v)))
      +y = {S.Wd.u32(U32.from_nat(k2)) : Nt.Wd}
      +e = {Cd.Exp.add(Rt.L(2n), Cd.Field.size(Rt.L(3n))) : Nt.Exp}
      +dl = {K.le.trans(2n+d, 2n+Nat.add(n, d), end, L.le.up(n, d), le) : Gc.Le(2n+d, end)}
      +nl = {K.le.trans(1n+n, 2n+Nat.add(n, d), end, L.lin([n, d], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), le) : Gc.Le(1n+n, end)}
      Do.fun.run(Ms.Fun.size(b), u, ls, s, fs, Nt.Res.ret{S.Wd.u32(U32.from_nat(Rb.Total(rest, k2))), s}, found, {==},
        Inr{({==}, (S.Wd.u32(v), (word.exp(m, r, g, end, eq, ls, Rt.L(0n), d, S.Wd.u32(v), K.le.trans(1n+d, 2n+d, end, L.le.up(1n, 1n+d), dl), {==}, hv),
          ([Nt.Wd.adr{1n+d}, Nt.Wd.num{n}, y], (size.args(d, n, y, R.fits(1n+d, end, cap, dl), R.fits(n, end, cap, nl), Nt.State.exp(s, e, ls2), sum.exp(s, ls2, Rt.L(2n), Rt.L(3n), k, v, {==}, {==})),
            size.run(rest, u, k2, 1n+d, m, r, g, end, (eq, cap), b, fs, found, h, (%Equal.sym(Nat, Nat.add(n, 1n+d), 1n+Nat.add(n, d), K.add.succ(n, d)) : Gc.Le(1n+_, end); le), steps))))))})

# Fields
# ------

def fields.args(+p: Nt.Wd, +x: Nt.Wd, +d: Nat, +n: Nat, +fd: {Nt.Nat.fits(1n+d) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}) ->
  {Nt.Wds.cons(Some{p}, Nt.Wds.cons(Some{x}, Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{d}, Nt.Wd.num{1n}), Nt.Wds.cons(Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}), Some{Nil{}})))) == Some{[p, x, Nt.Wd.adr{1n+d}, Nt.Wd.num{n}]} : Maybe<&2, T.Mem()>}:
  +z = {Some{[p, x, Nt.Wd.adr{1n+d}, Nt.Wd.num{n}]} : Maybe<&2, T.Mem()>}
  +dn = {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}) : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{d}, Nt.Wd.num{1n}), Some{Nt.Wd.adr{1n+d}}, O.plus(d, 1n, fd)) : {Nt.Wds.cons(Some{p}, Nt.Wds.cons(Some{x}, Nt.Wds.cons(_, Nt.Wds.cons(dn, Some{Nil{}})))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, dn, Some{Nt.Wd.num{n}}, Ev.less.one(n, fn)) : {Nt.Wds.cons(Some{p}, Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{Nt.Wd.adr{1n+d}}, Nt.Wds.cons(_, Some{Nil{}})))) == z : Maybe<&2, T.Mem()>}
  {==}

def Put.args(+a: Nat, +bs: S.Bytes(), +d: Nat, +n: Nat) -> T.Mem():
  [Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, Nt.Wd.adr{d}, Nt.Wd.num{n}]

def Writes(+c: Nat, +fs: R.Funs()) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Cd.Code.field.write(c)}) == Some{Cd.Fun.field.write(c)} : Maybe<&2, Nt.Fun>}

# FACT: fields puts the fields vs after the bytes bs. Their words are before the bytes
def fields.run(vs: Rb.Us(), q: Nat, +bs: S.Bytes(), +a: Nat, +d: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +b: Nat, +c: Nat, +fs: R.Funs(), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(b)}) == Some{Ms.Fun.fields(b, c)} : Maybe<&2, Nt.Fun>}, +fw: Writes(c, fs),
  h: Words(vs, m, d), +le: Gc.Le(Nat.add(len(vs), d), a), +ae: Gc.Le(1n+a, end), +room: S.Room(Rb.End(vs, bs), a, end, g), +steps: Gc.Le(Nat.add(len(vs), 6n), q)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Ms.Code.fields(b)}, Put.args(a, bs, d, len(vs)), R.St(S.Mem.with(bs, m, a), r, g), fs) == Nt.Res.ret{Nt.Wd.num{By.len(Rb.End(vs, bs))}, R.St(S.Mem.with(Rb.End(vs, bs), m, a), r, g)} : Nt.Res}:
  match vs q h room:
    case vs 0n _ _:
      K.ff({Gc.Fn.run(0n, Nt.Fn.rt{Ms.Code.fields(b)}, Put.args(a, bs, d, len(vs)), R.St(S.Mem.with(bs, m, a), r, g), fs) == Nt.Res.ret{Nt.Wd.num{By.len(Rb.End(vs, bs))}, R.St(S.Mem.with(Rb.End(vs, bs), m, a), r, g)} : Nt.Res},
        K.le.trans(1n, Nat.add(len(vs), 6n), 0n, Ev.some.steps(len(vs), 5n), steps))
    case Nil{} 1n+(+u) _ _:
      +x = {Nt.Wd.num{By.len(bs)} : Nt.Wd}
      +s = {R.St(S.Mem.with(bs, m, a), r, g) : Nt.State}
      Do.fun.run(Ms.Fun.fields(b, c), u, Put.args(a, bs, d, 0n), s, fs, Nt.Res.ret{x, s}, found, {==}, Inl{({==}, (x, ({==}, {==})))})
    case Con{+v, +rest} 1n+(+u) Tuple{+hv, h} Tuple{+eq, Tuple{+cap, Tuple{+two, +all}}}:
      +n = len(rest)
      +ls = Put.args(a, bs, d, 1n+n)
      +ys = S.Plus(bs, S.Field(v))
      +zs = Rb.End(rest, ys)
      +x = {Nt.Wd.num{By.len(ys)} : Nt.Wd}
      +m1 = {S.Mem.with(bs, m, a) : T.Mem()}
      +da = {K.le.trans(1n+d, 1n+Nat.add(n, d), a, L.le.up(n, d), le) : Gc.Le(1n+d, a)}
      +de = {K.le.trans(1n+d, a, end, da, K.le.trans(a, 1n+a, end, L.le.up(1n, a), ae)) : Gc.Le(1n+d, end)}
      +nl = {K.le.trans(1n+n, 1n+Nat.add(n, d), end, K.le.add(n, d), K.le.trans(1n+Nat.add(n, d), a, end, le, K.le.trans(a, 1n+a, end, L.le.up(1n, a), ae))) : Gc.Le(1n+n, end)}
      +su = {steps : Gc.Le(Nat.add(n, 6n), u)}
      +rm = {(eq, (cap, (two, all))) : S.Room(zs, a, end, g)}
      Do.fun.run(Ms.Fun.fields(b, c), u, ls, R.St(m1, r, g), fs, Nt.Res.ret{Nt.Wd.num{By.len(zs)}, R.St(S.Mem.with(zs, m, a), r, g)}, found, {==},
        Inr{({==}, ([Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(v)], (x, (R.St(S.Mem.with(ys, m, a), r, g), (
          three.exp(R.St(m1, r, g), ls, Rt.L(0n), Rt.L(1n), Nt.Exp.load{Rt.L(2n), 0n}, Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, S.Wd.u32(v), {==}, {==}, word.exp(m1, r, g, end, eq, ls, Rt.L(2n), d, S.Wd.u32(v), de, {==},
            Equal.trans(Nt.Wd, Nt.Mem.get(m1, d), Nt.Mem.get(m, d), S.Wd.u32(v), Me.get.low(Nt.Bytes.words(bs), m, a, d, da), hv))),
          (S.field.write(fs, c, fw, m, r, g, a, end, bs, v, room.less(ys, zs, a, end, g, Rb.end.more(rest, ys), rm), u, K.le.trans(5n, Nat.add(n, 6n), u, K.le.trans(5n, 6n, Nat.add(n, 6n), {==}, L.le.up(n, 6n)), su)),
            (Put.args(a, ys, 1n+d, n), (fields.args(Nt.Wd.adr{a}, x, d, n, R.fits(1n+d, end, cap, K.le.trans(2n+d, 1n+a, end, da, ae)), R.fits(n, end, cap, nl)),
              fields.run(rest, u, ys, a, 1n+d, m, r, g, end, b, c, fs, found, fw, h, (%Equal.sym(Nat, Nat.add(n, 1n+d), 1n+Nat.add(n, d), K.add.succ(n, d)) : Gc.Le(_, a); le), ae, rm, su)))))))))})

def words.first(hs: Rb.Us(), +es: Rb.Us(), +m: T.Mem(), +d: Nat, h: Words(List.append(&2, U32, hs, es), m, d)) -> Words(hs, m, d):
  match hs h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{h, g}:
      (h, words.first(rest, es, m, 1n+d, g))

def tell.args(+p: Nt.Wd, +x: Nt.Wd, +d: Nt.Wd, +i: Nat, +j: Nat, +n: Nat, +f: {Nt.Nat.fits(Nat.add(j, i)) == True{} : Bool}, +e: {Nat.add(j, i) == n : Nat}) ->
  {Nt.Wds.cons(Some{p}, Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{d}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{j}), Some{Nil{}})))) == Some{[p, x, d, Nt.Wd.num{n}]} : Maybe<&2, T.Mem()>}:
  %e : {Nt.Wds.cons(Some{p}, Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{d}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{j}), Some{Nil{}})))) == Some{[p, x, d, Nt.Wd.num{_}]} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{j}), Some{Nt.Wd.num{Nat.add(j, i)}}, O.add(i, j, f)) : {Nt.Wds.cons(Some{p}, Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{d}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{[p, x, d, Nt.Wd.num{Nat.add(j, i)}]} : Maybe<&2, T.Mem()>}
  {==}

# FACT: tell puts the length of the head, the head and the entries
def tell.run(q: Nat, +hs: Rb.Us(), +es: Rb.Us(), +a: Nat, +d: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +b: Nat, +c: Nat, +fs: R.Funs(), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(b)}) == Some{Ms.Fun.tell(b, c)} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(b)}) == Some{Ms.Fun.size(b)} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(b)}) == Some{Ms.Fun.fields(b, c)} : Maybe<&2, Nt.Fun>}, +fw: Writes(c, fs),
  +h: Words(List.append(&2, U32, hs, es), m, d), +le: Gc.Le(Nat.add(Nat.add(len(hs), len(es)), d), a), +ae: Gc.Le(1n+a, end), room: S.Room(Rb.Told(hs, es), a, end, g), +steps: Gc.Le(Nat.add(Nat.add(len(hs), len(es)), 7n), q)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Ms.Code.tell(b)}, [Nt.Wd.adr{a}, Nt.Wd.adr{d}, Nt.Wd.num{len(hs)}, Nt.Wd.num{len(es)}], R.St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.num{By.len(Rb.Told(hs, es))}, R.St(S.Mem.with(Rb.Told(hs, es), m, a), r, g)} : Nt.Res}:
  match q room:
    case 0n _:
      K.ff({Gc.Fn.run(0n, Nt.Fn.rt{Ms.Code.tell(b)}, [Nt.Wd.adr{a}, Nt.Wd.adr{d}, Nt.Wd.num{len(hs)}, Nt.Wd.num{len(es)}], R.St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.num{By.len(Rb.Told(hs, es))}, R.St(S.Mem.with(Rb.Told(hs, es), m, a), r, g)} : Nt.Res},
        K.le.trans(1n, Nat.add(Nat.add(len(hs), len(es)), 7n), 0n, Ev.some.steps(Nat.add(len(hs), len(es)), 6n), steps))
    case 1n+(+u) Tuple{+eq, Tuple{+cap, Tuple{+two, +all}}}:
      +i = len(hs)
      +j = len(es)
      +ns = {List.append(&2, U32, hs, es) : Rb.Us()}
      +el = {K.len.app(U32, hs, es) : {len(ns) == Nat.add(i, j) : Nat}}
      +t = {U32.from_nat(Rb.Total(hs, 0n)) : U32}
      +ys = S.Field(t)
      +rm = {(eq, (cap, (two, all))) : S.Room(Rb.Told(hs, es), a, end, g)}
      +ls = {[Nt.Wd.adr{a}, Nt.Wd.adr{d}, Nt.Wd.num{i}, Nt.Wd.num{j}] : T.Mem()}
      +s = {R.St(m, r, g) : Nt.State}
      +ij = Nat.add(i, j)
      +su = {(%K.add.succ(ij, 6n) : Gc.Le(_, 1n+u); steps) : Gc.Le(Nat.add(ij, 6n), u)}
      +ie = {K.le.trans(1n+Nat.add(i, d), 1n+a, end, L.lin([i, j, d, a], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], (le, Unit{}), {==}), ae) : Gc.Le(1n+Nat.add(i, d), end)}
      +sf = {K.le.trans(1n+ij, 1n+a, end, L.lin([ij, d, a], L.V{0n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==}), ae) : Gc.Le(1n+ij, end)}
      +sj = {(%K.add.comm(i, j) : {Nt.Nat.fits(_) == True{} : Bool}; R.fits(ij, end, cap, sf)) : {Nt.Nat.fits(Nat.add(j, i)) == True{} : Bool}}
      Do.fun.run(Ms.Fun.tell(b, c), u, ls, s, fs, Nt.Res.ret{Nt.Wd.num{By.len(Rb.Told(hs, es))}, R.St(S.Mem.with(Rb.Told(hs, es), m, a), r, g)}, ft, {==},
        ([Nt.Wd.adr{d}, Nt.Wd.num{i}, S.Wd.u32(0)], (S.Wd.u32(t), (s, ({==}, (size.run(hs, u, 0n, d, m, r, g, end, (eq, cap), b, fs, fz, words.first(hs, es, m, d, h), ie,
            K.le.trans(1n+i, Nat.add(ij, 6n), u, L.lin([i, j], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.V{0n}, L.V{1n}}, L.C{6n}}, [], Unit{}, {==}), su)),
          ([Nt.Wd.adr{a}, Nt.Wd.num{0n}, S.Wd.u32(t)], (Nt.Wd.num{By.len(ys)}, (R.St(S.Mem.with(ys, m, a), r, g), ({==},
            (S.field.write(fs, c, fw, m, r, g, a, end, Nil{}, t, room.less(ys, Rb.Told(hs, es), a, end, g, Rb.end.more(ns, ys), rm), u, K.le.trans(5n, Nat.add(ij, 6n), u, K.le.trans(5n, 6n, Nat.add(ij, 6n), {==}, L.le.up(ij, 6n)), su)),
              (Put.args(a, ys, d, len(ns)), (tell.args(Nt.Wd.adr{a}, Nt.Wd.num{By.len(ys)}, Nt.Wd.adr{d}, i, j, len(ns), sj, Equal.trans(Nat, Nat.add(j, i), ij, len(ns), K.add.comm(j, i), Equal.sym(Nat, len(ns), ij, el))),
                fields.run(ns, u, ys, a, d, m, r, g, end, b, c, fs, ff, fw, h, (%Equal.sym(Nat, len(ns), ij, el) : Gc.Le(Nat.add(_, d), a); le), ae, rm, (%Equal.sym(Nat, len(ns), ij, el) : Gc.Le(Nat.add(_, 6n), u); su)))))))))))))))
