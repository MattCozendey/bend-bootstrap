# roles: main says a request
# ==========================
#
# At the end of a request Fun.output has its bytes past all cells. It says where they are, and they stay there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_put.bend as Dp
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../Pair/role.bend as Ro
import ../codec.bend as Cd
import ../message.bend as Me2
import ../main.bend as Ma
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_put.bend as Mp
import ./message_bytes.bend as Mb
import ./said_base.bend as Sb
import ./said_put.bend as Sp
import ./said_wait.bend as Sw

def Tell(+a: Nat, +n: Nat) -> Ro.Tell:
  Ro.Tell{Nil{}, Nil{}, Ro.Last.ask{Ro.Spot{Nat.mul(8n, a), n}}}

# where the message is: past the word that a byte after the n bytes from a on is in
def Place(+n: Nat, +a: Nat) -> Nat:
  1n+Dp.To(n, a)

# the state that main goes on from: the request is where it was
# the n bytes from the byte 8 a on are in a memory of end words, also when there are none (state.bend, Cell.read)
def In(+a: Nat, +n: Nat, +end: Nat) -> Data:
  Gc.Le(Nt.Byte.words(Nat.add(Nat.mul(8n, a), n)), end)

def Then(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +xs: S.Bytes(), +a: Nat, +m: T.Mem(), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +s: Nt.State) -> Data:
  +n = {Sb.Sent(Ro.Tell.bytes(Tell(a, By.len(xs))), m, Place(By.len(xs), a)) : T.Mem()}
  Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Gc.And({s == R.St(n, Hp.Regs.ended(r, end), h) : Nt.State}, Gc.And(Hp.Live(y, l, max, Hp.Regs.ended(r, end), h, new, old), Gc.And(By.words(xs, n, a), In(a, By.len(xs), end))))))

# Numbers
# -------

def double.sum(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {2n+Nat.double(p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, k => 2n+k, Nat.double(p), Nat.add(p, p), double.sum(p))

def eight.is(+a: Nat) -> {Db.eight(a) == Nat.mul(8n, a) : Nat}:
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), double.sum(a)) : {Nat.double(Nat.double(_)) == Nat.mul(8n, a) : Nat}
  %Equal.sym(Nat, Nat.double(Nat.add(a, a)), Nat.add(Nat.add(a, a), Nat.add(a, a)), double.sum(Nat.add(a, a))) : {Nat.double(_) == Nat.mul(8n, a) : Nat}
  %Equal.sym(Nat, Nat.double(Nat.add(Nat.add(a, a), Nat.add(a, a))), Nat.add(Nat.add(Nat.add(a, a), Nat.add(a, a)), Nat.add(Nat.add(a, a), Nat.add(a, a))), double.sum(Nat.add(Nat.add(a, a), Nat.add(a, a)))) : {_ == Nat.mul(8n, a) : Nat}
  L.ring([a], L.P{L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}},
    L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}}}, {==}, {==})

# the address of a word in bytes is a number of the machine when the word is in the memory
def words.at(a: Nat, +n: Nat) -> {Nt.Byte.words(Nat.add(Db.eight(a), n)) == Nat.add(a, Nt.Byte.words(n)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nt.Byte.words(Nat.add(Db.eight(p), n)), Nat.add(p, Nt.Byte.words(n)), words.at(p, n))

# FACT: words that end before the end hold bytes of the memory
def in.of(+a: Nat, +n: Nat, +end: Nat, +le: Gc.Le(Nat.add(Nt.Byte.words(n), a), end)) -> In(a, n, end):
  %eight.is(a) : Gc.Le(Nt.Byte.words(Nat.add(_, n)), end)
  %Equal.sym(Nat, Nt.Byte.words(Nat.add(Db.eight(a), n)), Nat.add(a, Nt.Byte.words(n)), words.at(a, n)) : Gc.Le(_, end)
  %K.add.comm(Nt.Byte.words(n), a) : Gc.Le(_, end)
  le

def eight.fits(+a: Nat, h: {Nt.Nat.fits8(a) == True{} : Bool}) -> {Nt.Nat.fits(Nat.mul(8n, a)) == True{} : Bool}:
  %eight.is(a) : {Nt.Nat.fits(_) == True{} : Bool}
  h

def address.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +p: Nt.Exp, +a: Nat, +hp: {Nt.State.exp(R.St(m, r, g), p, ls) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +f: {Nt.Nat.fits(Nat.mul(8n, a)) == True{} : Bool}) ->
  {Nt.State.exp(R.St(m, r, g), Ma.Exp.address(p), ls) == Some{S.Wd.u32(U32.from_nat(Nat.mul(8n, a)))} : Maybe<&2, Nt.Wd>}:
  Sp.u32.exp(m, r, g, ls, Nt.Exp.op{Nt.Op.mul{}, Rt.Num(p), Rt.N(8n)}, Nat.mul(8n, a),
    (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), p, ls), Some{Nt.Wd.adr{a}}, hp) : {Nt.Exp.op.run(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.span{}, _, Some{Nt.Wd.adr{0n}}), Some{Nt.Wd.num{8n}}) == Some{Nt.Wd.num{Nat.mul(8n, a)}} : Maybe<&2, Nt.Wd>};
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{a}, Nt.Wd.adr{0n}), Some{Nt.Wd.num{a}}, Ao.num.adr(a, fa)) : {Nt.Exp.op.run(Nt.Op.mul{}, _, Some{Nt.Wd.num{8n}}) == Some{Nt.Wd.num{Nat.mul(8n, a)}} : Maybe<&2, Nt.Wd>};
      Ao.mul(a, 8n, f)), f)

def fits(+a: Nat, +n: Nat, +fa: {Nt.Nat.fits(Nat.mul(8n, a)) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}) -> Mb.Tell.fits(Tell(a, n)):
  ({==}, ((Sp.fits.of(Nat.mul(8n, a), fa), (Sp.fits.of(n, fn), {==})), Unit{}))

# The message
# -----------

def Ls(+w: Nt.Wd, +a: Nat, +n: Nat, +st: Nt.Wd, +w4: Nt.Wd, +p: Nat) -> T.Mem():
  [w, Nt.Wd.adr{a}, Nt.Wd.num{n}, st, w4, Nt.Wd.adr{p}, Nt.Wd.num{0n}]

def Rests() -> List<&2, Nt.Exp>:
  Me2.Entry.request(Ma.Exp.address(Rt.L(1n)), Ma.Exp.length(Rt.L(2n)))

def Code(+b: Nat) -> Nt.Ins:
  Me2.Tell.put(Me2.Last.ask(), Rests(), Ma.Code.codec(b), Rt.L(5n), Rt.N(0n), 7n, x => _ => Ma.Ret.message(Rt.L(5n), x))

def put.does(+b: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st: Nt.Wd, +w4: Nt.Wd, +p: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +q: Nat, +fs: R.Funs(),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +fa: {Nt.Nat.fits(a) == True{} : Bool}, +f: {Nt.Nat.fits(Nat.mul(8n, a)) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +two: Gc.Le(2n, p), +le: Gc.Le(Nat.add(8n, p), end), +f8: {Nt.Nat.fits8(p) == True{} : Bool}, +steps: Gc.Le(5n, q)) ->
  Do.Does(Code(b), q, Ls(w, a, n, st, w4, p), R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(Rb.End(Sp.Nums(Tell(a, n)), Nil{}), m, p), r, g)}):
  +vs = {Sp.Nums(Tell(a, n)) : Rb.Us()}
  +ls = Ls(w, a, n, st, w4, p)
  +b1 = S.Field(1)
  +b2 = S.Plus(b1, S.Field(0))
  +b3 = S.Plus(b2, S.Field(U32.from_nat(Nat.mul(8n, a))))
  +ls2 = Nt.Wds.snoc(Nt.Wds.snoc(ls, Nt.Wd.num{By.len(b1)}), Nt.Wd.num{By.len(b2)})
  +ls3 = Nt.Wds.snoc(ls2, Nt.Wd.num{By.len(b3)})
  +room = {Sp.few.room(vs, p, end, g, e, cap, two, 8n, le, {==}) : S.Room(Rb.End(vs, Nil{}), p, end, g)}
  Mp.put.does(Con{Cd.Fields.size(Me2.Last.ask()), Con{Cd.Exp.u32(0), Rests()}}, vs, Ma.Code.codec(b), Rt.L(5n), Rt.N(0n), 7n, x => _ => Ma.Ret.message(Rt.L(5n), x), Nil{}, ls, m, p, r, g, end, q, fs, Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(Rb.End(vs, Nil{}), m, p), r, g)}, fw,
    ({==}, ({==}, (Mf.three.exp(R.St(S.Mem.with(b2, m, p), r, g), ls2, Rt.L(5n), Rt.L(8n), Ma.Exp.address(Rt.L(1n)), Nt.Wd.adr{p}, Nt.Wd.num{By.len(b2)}, S.Wd.u32(U32.from_nat(Nat.mul(8n, a))), {==}, {==}, address.exp(S.Mem.with(b2, m, p), r, g, ls2, Rt.L(1n), a, {==}, fa, f)),
      (Mf.three.exp(R.St(S.Mem.with(b3, m, p), r, g), ls3, Rt.L(5n), Rt.L(9n), Ma.Exp.length(Rt.L(2n)), Nt.Wd.adr{p}, Nt.Wd.num{By.len(b3)}, S.Wd.u32(U32.from_nat(n)), {==}, {==}, Sp.u32.exp(S.Mem.with(b3, m, p), r, g, ls3, Rt.L(2n), n, {==}, fn)), ({==}, Unit{}))))),
    room, steps,
    Sb.message.does(Rb.End(vs, Nil{}), m, p, r, g, end, room, f8, Sp.fits.few(By.len(Rb.End(vs, Nil{})), 25n, Sb.end.five(vs, Nil{}), ({==}, {==})), Rt.L(5n), Rt.L(11n), Mp.Locs(vs, Nil{}, ls), q, fs, {==}, {==}))

# Its run
# -------

def Nil.word() -> Nt.Wd:
  Nt.Wd.ctor{Pg.Program.name.nil()}

def past.sum(+to: Nat, +w: Nat, +end: Nat, +cap: Nat, +ask: Nat, +h: Gc.Le(to, w), +near: Gc.Le(w, Nat.add(end, end)), +c: Gc.Le(end, cap), +nine: Gc.Le(9n, ask)) -> Gc.Le(9n+to, Nat.add(ask, Nat.add(cap, cap))):
  L.lin([to, w, end, cap, ask], L.P{L.C{9n}, L.V{0n}}, L.P{L.V{4n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.P{L.V{2n}, L.V{2n}}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.C{9n}, L.V{4n}}], (h, (near, (c, (c, (nine, Unit{}))))), {==})

# the bytes are before the address of the message
def before.place(+n: Nat, +a: Nat) -> Gc.Le(Nat.add(Nt.Byte.words(n), a), Place(n, a)):
  %Equal.sym(Nat, Place(n, a), Nat.add(Nt.Byte.words(1n+n), a), Db.place.next(n, a)) : Gc.Le(Nat.add(Nt.Byte.words(n), a), _)
  L.le.right(Nt.Byte.words(n), Nt.Byte.words(1n+n), a, Gb.words.mono(n, 1n+n, L.le.up(1n, n)))

def Next(+b: Nat) -> Nt.Ins:
  Ma.Ins.ensure(Rt.L(5n), 8n, 6n, Code(b))

def place.exp(+a: Nat, +n: Nat, +f0: {Nt.Nat.fits(Dp.To(n, a)) == True{} : Bool}, +f1: {Nt.Nat.fits(Place(n, a)) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.at{}, Nt.Wd.adr{a}, Nt.Wd.num{n}), Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.adr{Place(n, a)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.at{}, Nt.Wd.adr{a}, Nt.Wd.num{n}), Some{Nt.Wd.adr{Dp.To(n, a)}}, Dg.at.op(a, n, f0)) : {Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.adr{Place(n, a)}} : Maybe<&2, Nt.Wd>}
  O.plus(Dp.To(n, a), 1n, f1)

def pre(+b: Nat, +y: Rt.Layout, +a: Nat, +n: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +q: Nat, +fs: R.Funs(), +z: Nt.Res, +fo: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.output()}) == Some{Ma.Fun.output(b, y)} : Maybe<&2, Nt.Fun>},
  +f0: {Nt.Nat.fits(Dp.To(n, a)) == True{} : Bool}, +f1: {Nt.Nat.fits(Place(n, a)) == True{} : Bool},
  next: Do.Does(Next(b), q, [Nil.word(), Nt.Wd.adr{a}, Nt.Wd.num{n}, Nt.Status.more(), Nil.word(), Nt.Wd.adr{Place(n, a)}], R.St(m, r, g), fs, z)) ->
  {Gc.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.output()}, [Nil.word(), Nt.Wd.adr{a}, Nt.Wd.num{n}, Nt.Status.more()], R.St(m, r, g), fs) == z : Nt.Res}:
  Do.fun.run(Ma.Fun.output(b, y), q, [Nil.word(), Nt.Wd.adr{a}, Nt.Wd.num{n}, Nt.Status.more()], R.St(m, r, g), fs, z, fo, {==},
    Inl{(Nil.word(), ({==}, ({==}, Inr{({==}, Inl{({==}, Inl{({==}, (Nt.Wd.adr{Place(n, a)}, (place.exp(a, n, f0, f1), next)))})})})))})

def words.kept(+xs: S.Bytes(), +bs: S.Bytes(), +m: T.Mem(), +a: Nat, +p: Nat, +one: Gc.Le(1n, a), +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(xs)), a), p), +h: By.words(xs, m, a)) -> By.words(xs, Sb.Sent(bs, m, p), a):
  +k = Nt.Byte.words(By.len(xs))
  +n = {S.Mem.with(bs, m, p) : T.Mem()}
  Equal.trans(T.Mem(), Hp.Mem.words(k, Sb.Sent(bs, m, p), a), Hp.Mem.words(k, n, a), Nt.Bytes.words(xs), Me.words.high(k, n, 0n, Sb.Slot(bs, p), a, one),
    Equal.trans(T.Mem(), Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), Nt.Bytes.words(xs), Me.put.low(Nt.Bytes.words(bs), k, m, p, a, le), h))

def rest.of(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +b: Nat, +a: Nat, +xs: S.Bytes(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +q: Nat, +fs: R.Funs(), +run: Nt.Res,
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +low: Gc.Le(4n, a), +ws: By.words(xs, m, a), +fn: {Nt.Nat.fits(By.len(xs)) == True{} : Bool}, +fp: {Nt.Nat.fits(Nat.add(8n, Place(By.len(xs), a))) == True{} : Bool}, +steps: Gc.Le(5n, q),
  go: @+z: Nt.Res -> Do.Does(Next(b), q, [Nil.word(), Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Status.more(), Nil.word(), Nt.Wd.adr{Place(By.len(xs), a)}], R.St(m, r, g), fs, z) -> {run == z : Nt.Res},
  grew: Sb.Grew(y, l, max, q, Nat.add(8n, Place(By.len(xs), a)), m, r, g, new, old, fs)) -> Sb.Ends(l, run, Tell(a, By.len(xs)), s => Then(y, l, max, xs, a, m, r, new, old, s)):
  match grew:
    case Tuple{+i, Tuple{+end, Tuple{+live, Tuple{_, Inl{Tuple{+le, +e}}}}}}:
      +n = By.len(xs)
      +p = Place(n, a)
      +w = {Tell(a, n) : Ro.Tell}
      +r2 = Hp.Regs.ended(r, end)
      +pg = {Equal.trans(Nat, end, Gc.Regs.end(r2), Nat.mul(Hp.Eng.pages(i), Nt.Page.words()), Equal.sym(Nat, Gc.Regs.end(r2), end, En.ended.end(r, end)), Gr.live.pages(y, l, max, r2, i, new, old, live)) : {end == Nat.mul(Hp.Eng.pages(i), Nt.Page.words()) : Nat}}
      +cap = {En.cap.of(i, end, Gr.live.engine(y, l, max, r2, i, new, old, live), pg) : Ft.Cap(Gc.Pages.most(), end)}
      +xb = Rb.End(Sp.Nums(w), Nil{})
      +pe = {K.le.trans(1n+p, Nat.add(8n, p), end, L.le.right(1n, 8n, p, {==}), le) : Gc.Le(1n+p, end)}
      +ap = {K.le.trans(a, Nat.add(Nt.Byte.words(n), a), p, L.le.up(Nt.Byte.words(n), a), before.place(n, a)) : Gc.Le(a, p)}
      +ae = {K.le.trans(1n+a, 1n+p, end, ap, pe) : Gc.Le(1n+a, end)}
      +f8 = {Ft.eight(p, end, cap, pe) : {Nt.Nat.fits8(p) == True{} : Bool}}
      +fa8 = {eight.fits(a, Ft.eight(a, end, cap, ae)) : {Nt.Nat.fits(Nat.mul(8n, a)) == True{} : Bool}}
      +fa = {Ft.below(a, end, cap, K.le.trans(a, 1n+a, end, L.le.up(1n, a), ae)) : {Nt.Nat.fits(a) == True{} : Bool}}
      +two = {K.le.trans(2n, 4n, p, {==}, K.le.trans(4n, a, p, low, ap)) : Gc.Le(2n, p)}
      Sp.ends.at(l, run, w, s => Then(y, l, max, xs, a, m, r, new, old, s), xb, m, p, r2, i, end, Sp.few.room(Sp.Nums(w), p, end, i, pg, cap, two, 8n, le, {==}), f8, Sp.nums.are(w, fits(a, n, fa8, fn)),
        go(Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(xb, m, p), r2, i)}, ([Nt.Wd.adr{Nat.add(8n, p)}], (Nt.Wd.num{0n}, (R.St(m, r2, i), (Sw.plus.exp(p, 8n, fp), (e,
          Inr{({==}, put.does(b, Nil.word(), a, n, Nt.Status.more(), Nil.word(), p, m, r2, i, end, pg, cap, q, fs, fw, fa, fa8, fn, two, le, f8, steps))})))))),
        (i, (end, ({==}, (live, (words.kept(xs, Ro.Tell.bytes(w), m, a, p, K.le.trans(1n, 4n, a, {==}, low), before.place(n, a), ws), in.of(a, n, end, K.le.trans(Nat.add(Nt.Byte.words(n), a), p, end, before.place(n, a), K.le.trans(p, 1n+p, end, L.le.up(1n, p), pe)))))))))
    case Tuple{+i, Tuple{+end, Tuple{+live, Tuple{_, Inr{Tuple{+no, +e}}}}}}:
      +p = Place(By.len(xs), a)
      +r2 = Hp.Regs.ended(r, end)
      Inl{(no, (R.St(m, r2, i), go(Nt.Res.ret{Nt.Status.memory(), R.St(m, r2, i)}, ([Nt.Wd.adr{Nat.add(8n, p)}], (Nt.Wd.none{}, (R.St(m, r2, i), (Sw.plus.exp(p, 8n, fp), (e, Inl{({==}, (Nt.Status.memory(), ({==}, {==})))}))))))))}

# FACT: at the end of a request, main says where its bytes xs are. They end before twice the end of the memory: an empty request can be at an
# address that the memory does not have yet
def ask.run(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +a: Nat, +xs: S.Bytes(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, l, max, r, g, new, old), +q: Nat, +fs: R.Funs(),
  +fo: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.output()}) == Some{Ma.Fun.output(b, y)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +fw: Mf.Writes(Ma.Code.codec(b), fs), +low: Gc.Le(4n, a), +ws: By.words(xs, m, a),
  +near: Gc.Le(Nat.add(Nt.Byte.words(By.len(xs)), a), Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))), +fn: {Nt.Nat.fits(By.len(xs)) == True{} : Bool}, +space: Sb.Space(y, l, max, Nat.add(8n, Place(By.len(xs), a))), +steps: Gc.Le(5n+max, q)) ->
  Sb.Ends(l, Gc.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.output()}, [Nil.word(), Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Status.more()], R.St(m, r, g), fs), Tell(a, By.len(xs)), s => Then(y, l, max, xs, a, m, r, new, old, s)):
  +n = By.len(xs)
  +to = Dp.To(n, a)
  +fp = {Fr.near.live(y, l, max, r, g, new, old, live, 9n+to, past.sum(to, Nat.add(Nt.Byte.words(n), a), Gc.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), U32.to_nat(Gc.Ask.most()), Dp.to.most(n, a), near, Fr.end.cap(y, l, max, r, g, new, old, live), Ft.upto.le(9n, Gc.Ask.most(), ({==}, {==})))) :
    {Nt.Nat.fits(9n+to) == True{} : Bool}}
  rest.of(y, l, max, b, a, xs, m, r, g, new, old, q, fs, Gc.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.output()}, [Nil.word(), Nt.Wd.adr{a}, Nt.Wd.num{n}, Nt.Status.more()], R.St(m, r, g), fs), fw, low, ws, fn, fp, K.le.trans(5n, 5n+max, q, K.le.add(5n, max), steps),
    +z => next => pre(b, y, a, n, m, r, g, q, fs, z, fo, Sg.fits.less(to, 9n+to, L.le.up(9n, to), fp), Sg.fits.less(1n+to, 9n+to, L.le.up(8n, 1n+to), fp), next),
    Sb.ensured(y, fine, l, max, q, Nat.add(8n, Place(n, a)), m, r, g, new, old, fs, fe, live, space, K.le.trans(2n+max, 5n+max, q, L.le.up(3n, 2n+max), steps)))
