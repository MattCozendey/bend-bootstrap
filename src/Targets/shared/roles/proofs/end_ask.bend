# The end of a list with a request
# ================================
#
# Rt.output of a main has put the bytes of the request past the cells. Then it makes room for the message, puts it past them, and ends the step.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/gc_input.bend as Gi
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/proofs/sim_rstart.bend as Rs
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_put.bend as P
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../Compiler/Select/proofs/done_goal.bend as Dn
import ../../../Pair/role.bend as Ro
import ../main.bend as Ma
import ./field_spec.bend as S
import ./slots_run.bend as R
import ./message_fields.bend as Mf
import ./message_bytes.bend as Mb
import ./closed.bend as Cl
import ./main_end_spec.bend as Es
import ./end_funs.bend as Fd
import ./end_text.bend as Et
import ./end_tell.bend as Te
import ./end_loop.bend as El

# What the host finds
# -------------------

# n bytes from the byte address a on
def Text(s: Nt.State, +a: Nat, +n: Nat) -> Maybe<&2, S.Bytes()>:
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      Nt.State.read.if(Nat.is_le(Nt.Byte.words(Nat.add(a, n)), Nat.mul(pages, Nt.Page.words())), Nt.Mem.bytes(n, a, 0n, m, pages))

# the step ends with a message, whose spot has the bytes bs. The cells of the heap h are there, and Reg.next holds z
def Told(+x: Ss.Fix, +h: Ss.Here, +z: Maybe<&2, Gc.Tree>, +bs: S.Bytes(), +r0: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => Hp.Ex(Nat, a => Gc.And({r0 == Nt.Res.ret{Nt.Status.more(), Ss.Here.state(k)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k)) == Some{Ro.Tell.bytes(Es.Tell.ask(Db.eight(a), By.len(bs)))} : Maybe<&2, S.Bytes()>},
    Gc.And({Text(Ss.Here.state(k), Db.eight(a), By.len(bs)) == Some{bs} : Maybe<&2, S.Bytes()>}, Gc.And(Ss.Here.live(x, k), Gc.And(Dl.Here.next(k, z), El.Still(h, k))))))))

# the word after the last byte
def To(+n: Nat, +a: Nat) -> Nat:
  1n+P.To(n, a)

def past(n: Nat, +a: Nat) -> Gc.Le(Nat.add(Nt.Byte.words(n), a), To(n, a)):
  match n:
    case 0n:
      K.le.succ(a, a, K.le.refl(a))
    case 1n:
      K.le.refl(a)
    case 2n:
      K.le.refl(a)
    case 3n:
      K.le.refl(a)
    case 4n:
      K.le.refl(a)
    case 5n:
      K.le.refl(a)
    case 6n:
      K.le.refl(a)
    case 7n:
      K.le.refl(a)
    case 8n+(+p):
      %K.add.succ(Nt.Byte.words(p), a) : Gc.Le(_, To(p, 1n+a))
      past(p, 1n+a)

# the bytes bs are there still
def words.stay(+bs: S.Bytes(), +ws: S.Bytes(), +m: List<&2, Nt.Wd>, +a: Nat, +p: Nat, +one: Gc.Le(1n, a), +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), p), +h: By.words(bs, m, a)) -> By.words(bs, Te.Mem.told(ws, m, p), a):
  +k = Nt.Byte.words(By.len(bs))
  +m2 = S.Mem.with(ws, m, p)
  Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Te.Mem.told(ws, m, p), a), Hp.Mem.words(k, m2, a), Nt.Bytes.words(bs), M.words.high(k, m2, 0n, Nt.Wd.slot{p, By.len(ws)}, a, one),
    Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, m2, a), Hp.Mem.words(k, m, a), Nt.Bytes.words(bs), M.put.low(Nt.Bytes.words(ws), k, m, p, a, le), h))

def words.told(+ws: S.Bytes(), +m: List<&2, Nt.Wd>, +p: Nat, +one: Gc.Le(1n, p)) -> By.words(ws, Te.Mem.told(ws, m, p), p):
  +k = Nt.Byte.words(By.len(ws))
  +m2 = S.Mem.with(ws, m, p)
  Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Te.Mem.told(ws, m, p), p), Hp.Mem.words(k, m2, p), Nt.Bytes.words(ws), M.words.high(k, m2, 0n, Nt.Wd.slot{p, By.len(ws)}, p, one), Gi.bytes.at(m, p, ws))

def fits.of(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> Mb.Fits(n):
  K.eq.nat(U32.to_nat(U32.from_nat(n)), n, h)

def bytes.are(+a: Nat, +n: Nat, +f8: {Nt.Nat.fits8(a) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}) -> {Et.Bytes(Db.eight(a), n) == Ro.Tell.bytes(Es.Tell.ask(Db.eight(a), n)) : S.Bytes()}:
  Et.bytes.are(Db.eight(a), n, fits.of(Db.eight(a), f8), fits.of(n, fn))

def words.flat(k: Nat, +n: Nat) -> {Nt.Byte.words(Nat.add(Db.eight(k), n)) == Nat.add(k, Nt.Byte.words(n)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nt.Byte.words(Nat.add(Db.eight(p), n)), Nat.add(p, Nt.Byte.words(n)), words.flat(p, n))

# the memory has all of these bytes
def text.of(+a: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +bs: S.Bytes(), +pg: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Gc.Le(Nat.add(Nt.Byte.words(n), a), end), e: {Nt.Mem.bytes(n, Db.eight(a), 0n, m, pages) == Some{bs} : Maybe<&2, S.Bytes()>}) ->
  {Nt.State.read.if(Nat.is_le(Nt.Byte.words(Nat.add(Db.eight(a), n)), Nat.mul(pages, Nt.Page.words())), Nt.Mem.bytes(n, Db.eight(a), 0n, m, pages)) == Some{bs} : Maybe<&2, S.Bytes()>}:
  +w = Nt.Byte.words(n)
  +ok = {(%pg : Gc.Le(Nt.Byte.words(Nat.add(Db.eight(a), n)), _); (%Equal.sym(Nat, Nt.Byte.words(Nat.add(Db.eight(a), n)), Nat.add(a, w), words.flat(a, n)) : Gc.Le(_, end); (%K.add.comm(w, a) : Gc.Le(_, end); le))) : Gc.Le(Nt.Byte.words(Nat.add(Db.eight(a), n)), Nat.mul(pages, Nt.Page.words()))}
  %Equal.sym(Bool, Nat.is_le(Nt.Byte.words(Nat.add(Db.eight(a), n)), Nat.mul(pages, Nt.Page.words())), True{}, ok) : {Nt.State.read.if(_, Nt.Mem.bytes(n, Db.eight(a), 0n, m, pages)) == Some{bs} : Maybe<&2, S.Bytes()>}
  e

# LEMMA: what is there after the code of Te.tail.run
def told(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: S.Bytes(), +ws: By.words(bs, m, a), +z: Maybe<&2, Gc.Tree>, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, z),
  +room: Gc.Le(Nat.add(8n, To(By.len(bs), a)), Gc.Regs.end(r)), +low: Gc.Le(4n, a), +f8: {Nt.Nat.fits8(a) == True{} : Bool}, +fn: {Nt.Nat.fits(By.len(bs)) == True{} : Bool}, +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Nt.Status.more(), Hp.State.of(Te.Mem.told(Et.Bytes(Db.eight(a), By.len(bs)), m, To(By.len(bs), a)), r, g)} : Nt.Res}) ->
  Told(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, z, bs, r0):
  +n = By.len(bs)
  +p = To(n, a)
  +end = Gc.Regs.end(r)
  +t = Et.Bytes(Db.eight(a), n)
  +vs = Nt.Bytes.words(t)
  +sw = {Nt.Wd.slot{p, By.len(t)} : Nt.Wd}
  +m2 = S.Mem.with(t, m, p)
  +m3 = Te.Mem.told(t, m, p)
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +pg = Gr.live.pages(y, q, max, r, g, new, old, live)
  +le = past(n, a)
  +ap = {K.le.trans(a, Nat.add(Nt.Byte.words(n), a), p, L.le.up(Nt.Byte.words(n), a), le) : Gc.Le(a, p)}
  +pe = {K.le.trans(p, Nat.add(8n, p), end, L.le.up(8n, p), room) : Gc.Le(p, end)}
  +one = {K.le.trans(1n, 4n, a, {==}, low) : Gc.Le(1n, a)}
  +lp = {K.le.trans(4n, a, p, low, ap) : Gc.Le(4n, p)}
  +two = Hp.apart.free(y, fine, r, new, old, fit, p, Nv.Wds.length(vs), (%Equal.sym(Nat, Hp.Regs.free(y, r), a, free) : Gc.Le(_, p); ap))
  +both = L.snd(Gc.Le(Nat.add(2n, Rt.Bottom.frame()), p), Gc.And(Hp.Spots.apart(new, p, Nv.Wds.length(vs)), Hp.Spots.apart(old, p, Nv.Wds.length(vs))), two)
  +keep = {Ah.keeps.trans(m, new, old, m2, new, old, m3, new, old, Ah.put(m, new, old, vs, p, lp, L.fst(Hp.Spots.apart(new, p, Nv.Wds.length(vs)), Hp.Spots.apart(old, p, Nv.Wds.length(vs)), both), L.snd(Hp.Spots.apart(new, p, Nv.Wds.length(vs)), Hp.Spots.apart(old, p, Nv.Wds.length(vs)), both)),
    Dz.zero.keeps(y, fine, r, new, old, fit, m2, sw)) : Ah.Keeps(m, new, old, m3, new, old)}
  +wt = {K.le.trans(Nat.add(Nt.Byte.words(By.len(t)), p), Nat.add(8n, p), end, L.le.right(Nt.Byte.words(By.len(t)), 8n, p, Et.words.le(Db.eight(a), n)), room) : Gc.Le(Nat.add(Nt.Byte.words(By.len(t)), p), end)}
  +p1 = {K.le.trans(1n+p, Nat.add(8n, p), end, L.le.right(1n, 8n, p, {==}), room) : Gc.Le(1n+p, end)}
  (Ss.Here{m3, r, g, new, old}, (a, (e, (
    (%bytes.are(a, n, f8, fn) : {Nt.State.read(Hp.State.of(m3, r, g)) == Some{_} : Maybe<&2, S.Bytes()>};
      Db.read.all(m3, Hp.Eng.pages(g), end, p, t, pg, M.get.same(m2, 0n, sw), P.to.eight(y, q, max, r, g, new, old, live, p, p1), wt, words.told(t, m, p, K.le.trans(1n, 4n, p, {==}, lp)))),
    (text.of(a, n, m3, Hp.Eng.pages(g), end, bs, pg, K.le.trans(Nat.add(Nt.Byte.words(n), a), p, end, le, pe), Equal.trans(Maybe<&2, S.Bytes()>, Nt.Mem.bytes(n, Db.eight(a), 0n, m3, Hp.Eng.pages(g)), Nt.Mem.bytes(n, 0n, a, m3, Hp.Eng.pages(g)), Some{bs}, Et.bytes.flat(n, a, m3, Hp.Eng.pages(g)),
        Db.bytes.all(bs, Nil{}, m3, Hp.Eng.pages(g), end, a, pg, K.le.trans(Nat.add(Nt.Byte.words(n), a), p, end, le, pe), words.stay(bs, t, m, a, p, one, le, ws)))),
      (Sh.live.in(y, q, max, st, ps, m3, r, g, new, old, live, Ah.flats.move(m2, m3, max, Dz.two.same(m2, sw), Ah.flats.put(vs, m, p, max, lp, flats))), (Dz.next.zero(z, m, r, g, new, old, m3, keep, next), (keep, {==}))))))))

# The run
# -------

def Room.code(+b: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(6n), Ma.Ret.memory(), Te.Tail.code(b))

def Grow.code(+b: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.L(5n), Rt.N(8n))], Room.code(b)}

def Ask.code(+b: Nat) -> Nt.Ins:
  Nt.Ins.let{Rt.Plus(Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Rt.N(1n)), Grow.code(b)}

def Steps(+x: Ss.Fix) -> Nat:
  Nat.add(9n, Gc.Steps(Ss.Fix.max(x)))

# the run r0 of n steps
def Goal(+x: Ss.Fix, +h: Ss.Here, +z: Maybe<&2, Gc.Tree>, +bs: S.Bytes(), +n: Nat, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Steps(x), n, r0), Gc.Alt(Ds.Ends.full(x, r0), Told(x, h, z, bs, r0)))

# a run that ended early does what one with more steps does
def tail.few(+x: Ss.Fix, +h: Ss.Here, +z: Maybe<&2, Gc.Tree>, +bs: S.Bytes(), +n: Nat, +few: Gc.Le(1n+n, 6n), +r1: Nt.Res, +r2: Nt.Res, told: Told(x, h, z, bs, r2), m: Gc.Alt({r1 == Nt.Res.more{} : Nt.Res}, {r2 == r1 : Nt.Res})) -> Goal(x, h, z, bs, n, r1):
  match m:
    case Inl{e}:
      Inl{(e, M.lt.of(n, Steps(x), K.le.trans(1n+n, 6n, Steps(x), few, K.le.add(6n, Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))))))}
    case Inr{e}:
      Inr{Inr{(%e : Told(x, h, z, bs, _); told)}}

# the last code, with any steps
def tail.any(+x: Ss.Fix, +h: Ss.Here, +z: Maybe<&2, Gc.Tree>, +bs: S.Bytes(), +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +gs: Cl.Funs(), goes: (@+j: Nat -> Told(x, h, z, bs, Nt.Ins.run(6n+j, c, ls, s, gs))), o: Gc.Alt(Gc.Le(6n, n), Gc.Le(1n+n, 6n))) -> Goal(x, h, z, bs, n, Nt.Ins.run(n, c, ls, s, gs)):
  match o:
    case Inl{+le}:
      Inr{Inr{(%K.le.sub(6n, n, le) : Told(x, h, z, bs, Nt.Ins.run(_, c, ls, s, gs)); goes(Nat.sub(n, 6n)))}}
    case Inr{+few}:
      tail.few(x, h, z, bs, n, few, Nt.Ins.run(n, c, ls, s, gs), Nt.Ins.run(6n+n, c, ls, s, gs), goes(n), Hp.more(n, 6n, c, ls, s, gs))

# the code after Rt.ensure, which had p steps and gave r1
def Then(+gs: Cl.Funs(), +b: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, r1: Nt.Res) -> Nt.Res:
  Nt.Res.then(r1, v => s2 => Nt.Ins.run(n, Room.code(b), Nt.Wds.snoc(ls, v), s2, gs))

def Ls(+w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.adr{a}, Nt.Wd.num{n}, st1, w4, Nt.Wd.adr{To(n, a)}]

def then.yes(+gs: Cl.Funs(), +b: Nat, +n: Nat, +w: Nt.Wd, +a: Nat, +i: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {Then(gs, b, n, Ls(w, a, i, st1, w4), Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, r, g)}) == Nt.Ins.run(n, Te.Tail.code(b), Te.Tail.ls(w, a, i, st1, w4, To(i, a), Nt.Wd.num{0n}), Hp.State.of(m, r, g), gs) : Nt.Res}:
  Sr.run.if(n, False{}, Nt.Test.none{}, Rt.L(6n), Sl.Exp.any(), Ma.Ret.memory(), Te.Tail.code(b), Te.Tail.ls(w, a, i, st1, w4, To(i, a), Nt.Wd.num{0n}), Hp.State.of(m, r, g), gs, {==})

def then.no(+gs: Cl.Funs(), +b: Nat, +n: Nat, +w: Nt.Wd, +a: Nat, +i: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {Then(gs, b, n, Ls(w, a, i, st1, w4), Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)}) == Nt.Res.ret{Nt.Status.memory(), Hp.State.of(m, r, g)} : Nt.Res}:
  +ls = Te.Tail.ls(w, a, i, st1, w4, To(i, a), Nt.Wd.none{})
  Equal.trans(Nt.Res, Nt.Ins.run(n, Room.code(b), ls, Hp.State.of(m, r, g), gs), Nt.Ins.run(n, Ma.Ret.memory(), ls, Hp.State.of(m, r, g), gs), Nt.Res.ret{Nt.Status.memory(), Hp.State.of(m, r, g)},
    Sr.run.if(n, True{}, Nt.Test.none{}, Rt.L(6n), Sl.Exp.any(), Ma.Ret.memory(), Te.Tail.code(b), ls, Hp.State.of(m, r, g), gs, {==}), Sr.run.ret(n, Rt.W(Nt.Status.memory()), ls, Hp.State.of(m, r, g), gs, Nt.Status.memory(), {==}))

def goal.later(-x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, -z: Maybe<&2, Gc.Tree>, +bs: S.Bytes(), -n: Nat, -r0: Nt.Res, +still: El.Still(h, i), g: Goal(x, i, z, bs, n, r0)) -> Goal(x, h, z, bs, n, r0):
  match g:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{e}}
    case Inr{Inr{Tuple{+k, Tuple{+a, Tuple{e, Tuple{rd, Tuple{tx, Tuple{live, Tuple{nx, two}}}}}}}}}:
      Inr{Inr{(k, (a, (e, (rd, (tx, (live, (nx, El.still.trans(h, i, k, still, two))))))))}}

# the heap reaches the message
def yes.goal(+gs: Cl.Funs(), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), +n0: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: S.Bytes(), +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +z: Maybe<&2, Gc.Tree>, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, z),
  +room: Gc.Le(Nat.add(8n, To(By.len(bs), a)), Gc.Regs.end(r)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Goal(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, z, bs, n0, Nt.Ins.run(n0, Te.Tail.code(b), Te.Tail.ls(w, a, By.len(bs), st1, w4, To(By.len(bs), a), Nt.Wd.num{0n}), Hp.State.of(m, r, g), gs)):
  +n = By.len(bs)
  +p = To(n, a)
  +end = Gc.Regs.end(r)
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +low = {L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), Hp.apart.free(y, fine, r, new, old, fit, a, 1n, (%Equal.sym(Nat, Hp.Regs.free(y, r), a, free) : Gc.Le(_, a); K.le.refl(a)))) : Gc.Le(4n, a)}
  +ap = {K.le.trans(a, Nat.add(Nt.Byte.words(n), a), p, L.le.up(Nt.Byte.words(n), a), past(n, a)) : Gc.Le(a, p)}
  +ae = {K.le.trans(1n+a, Nat.add(8n, p), end, L.lin([a, p], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{8n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (ap, Unit{}), {==}), room) : Gc.Le(1n+a, end)}
  +f8 = P.to.eight(y, q, max, r, g, new, old, live, a, ae)
  +fa = R.fits(a, end, Te.Cap.of(y, q, max, r, g, new, old, live), ae)
  +fn = Dz.len.fits(bs, y, q, max, r, g, new, old, live, a, K.le.trans(1n, 4n, a, {==}, low), bound)
  tail.any(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, z, bs, n0, Te.Tail.code(b), Te.Tail.ls(w, a, n, st1, w4, p, Nt.Wd.num{0n}), Hp.State.of(m, r, g), gs,
    +j => told(y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, z, next, room, low, f8, fn, Nt.Ins.run(6n+j, Te.Tail.code(b), Te.Tail.ls(w, a, n, st1, w4, p, Nt.Wd.num{0n}), Hp.State.of(m, r, g), gs),
      Te.tail.run(j, gs, b, fw, y, q, max, m, r, g, new, old, live, a, n, p, K.le.trans(2n, a, p, K.le.trans(2n, 4n, a, {==}, low), ap), room, fa, f8, fn, w, st1, w4, Nt.Wd.num{0n})), M.le.or(6n, n0))

def bound.of(bs: S.Bytes(), +a: Nat, +end: Nat, le: Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end)) -> Dl.Bound(bs, a, end):
  match bs:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      le

# ok: Rt.ensure found the words
def grown.goal(ok: Bool, +gs: Cl.Funs(), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), +n0: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: S.Bytes(), +ws: By.words(bs, m, a), +z: Maybe<&2, Gc.Tree>, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, z), +end: Nat, +i: Hp.Eng,
  +live: Hp.Live(y, q, max, Hp.Regs.ended(r, end), i, new, old), alt: Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(Nat.add(8n, To(By.len(bs), a)), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool})), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Goal(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, z, bs, n0, Then(gs, b, n0, Ls(w, a, By.len(bs), st1, w4), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})):
  match ok alt:
    case True{} Inl{Tuple{_, +le}}:
      +x = {Ss.Fix{y, q, max, st, ps} : Ss.Fix}
      +h = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +r2 = Hp.Regs.ended(r, end)
      +n = By.len(bs)
      +l0 = Ls(w, a, n, st1, w4)
      +t = Nt.Ins.run(n0, Te.Tail.code(b), Te.Tail.ls(w, a, n, st1, w4, To(n, a), Nt.Wd.num{0n}), Hp.State.of(m, r2, i), gs)
      +room = {(%Equal.sym(Nat, Gc.Regs.end(r2), end, Dl.ended.end(r, end)) : Gc.Le(Nat.add(8n, To(n, a)), _); le) : Gc.Le(Nat.add(8n, To(n, a)), Gc.Regs.end(r2))}
      %Equal.sym(Nt.Res, Then(gs, b, n0, l0, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, r2, i)}), t, then.yes(gs, b, n0, w, a, n, st1, w4, m, r2, i)) : Goal(x, h, z, bs, n0, _)
      goal.later(x, h, Ss.Here{m, r2, i, new, old}, z, bs, n0, t, (Ah.keeps.refl(m, new, old), El.old.ended(r, end)),
        yes.goal(gs, b, fw, n0, y, fine, q, max, st, ps, m, r2, i, new, old, live, flats, a, Equal.trans(Nat, Hp.Regs.free(y, r2), Hp.Regs.free(y, r), a, Dl.ended.free(y, r, end), free), bs, ws,
          bound.of(bs, a, Gc.Regs.end(r2), K.le.trans(Nat.add(Nt.Byte.words(n), a), To(n, a), Gc.Regs.end(r2), past(n, a), K.le.trans(To(n, a), Nat.add(8n, To(n, a)), Gc.Regs.end(r2), L.le.up(8n, To(n, a)), room))),
          z, Dl.next.keep(z, m, r, g, new, old, m, end, i, Ah.keeps.refl(m, new, old), next), room, w, st1, w4))
    case True{} Inr{Tuple{e, _}}:
      +x = {Ss.Fix{y, q, max, st, ps} : Ss.Fix}
      +h = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +r2 = Hp.Regs.ended(r, end)
      +n = By.len(bs)
      +l0 = Ls(w, a, n, st1, w4)
      K.ft(Goal(x, h, z, bs, n0, Then(gs, b, n0, l0, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, r2, i)})), e)
    case False{} Inl{Tuple{e, _}}:
      +x = {Ss.Fix{y, q, max, st, ps} : Ss.Fix}
      +h = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +r2 = Hp.Regs.ended(r, end)
      +n = By.len(bs)
      +l0 = Ls(w, a, n, st1, w4)
      K.ff(Goal(x, h, z, bs, n0, Then(gs, b, n0, l0, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r2, i)})), e)
    case False{} Inr{Tuple{_, none}}:
      +x = {Ss.Fix{y, q, max, st, ps} : Ss.Fix}
      +h = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +r2 = Hp.Regs.ended(r, end)
      +n = By.len(bs)
      +l0 = Ls(w, a, n, st1, w4)
      Inr{Inl{((Hp.State.of(m, r2, i), then.no(gs, b, n0, w, a, n, st1, w4, m, r2, i)), none)}}

def grow.few(+p: Nat, +s: Nat, lt: Gc.Lt(p, 1n+s)) -> Gc.Lt(1n+p, Nat.add(9n, s)):
  M.lt.of(1n+p, Nat.add(9n, s), L.lin([p, s], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{9n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}], (K.lt.le(p, 1n+s, lt), Unit{}), {==}))

# r1: the run of Rt.ensure with p steps
def grow.end(+ok: Bool, +gs: Cl.Funs(), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: S.Bytes(), +ws: By.words(bs, m, a), +z: Maybe<&2, Gc.Tree>, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, z), +end: Nat, +i: Hp.Eng,
  facts: Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), i, new, old), Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(Nat.add(8n, To(By.len(bs), a)), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool}))), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd,
  +r1: Nt.Res, any: Dg.Grown(max, p, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})) -> Goal(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, z, bs, 1n+p, Then(gs, b, 1n+p, Ls(w, a, By.len(bs), st1, w4), r1)):
  match facts any:
    case Tuple{+live, alt} Inl{e}:
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)}, e) : Goal(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, z, bs, 1n+p, Then(gs, b, 1n+p, Ls(w, a, By.len(bs), st1, w4), _))
      grown.goal(ok, gs, b, fw, 1n+p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, z, next, end, i, live, alt, w, st1, w4)
    case Tuple{_, _} Inr{Tuple{e, +lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Goal(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, z, bs, 1n+p, Then(gs, b, 1n+p, Ls(w, a, By.len(bs), st1, w4), _))
      Inl{({==}, grow.few(p, Gc.Steps(max), lt))}

def grow.call(+gs: Cl.Funs(), +b: Nat, +x: Ss.Fix, +ag: Fd.Same(x, gs), +p: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fits: {Nt.Nat.fits(Nat.add(8n, To(n, a))) == True{} : Bool}) ->
  {Nt.Ins.run(1n+p, Grow.code(b), Ls(w, a, n, st1, w4), Hp.State.of(m, r, g), gs) == Then(gs, b, 1n+p, Ls(w, a, n, st1, w4), En.Ensure(p, Nat.add(8n, To(n, a)), m, r, g, Ss.Fix.fs(x))) : Nt.Res}:
  +ls = Ls(w, a, n, st1, w4)
  +e = Nat.add(8n, To(n, a))
  +h = {Ss.Here{m, r, g, Nil{}, Nil{}} : Ss.Here}
  Sr.run.call(p, Rt.Rt.ensure(), [Rt.Plus(Rt.L(5n), Rt.N(8n))], Room.code(b), ls, Hp.State.of(m, r, g), gs, [Nt.Wd.adr{e}], En.Ensure(p, e, m, r, g, Ss.Fix.fs(x)),
    Rk.exps.con(h, Rt.Plus(Rt.L(5n), Rt.N(8n)), Nil{}, ls, Nt.Wd.adr{e}, Nil{}, O.plus(To(n, a), 8n, fits), Rk.exps.nil(h, ls)), Fd.same(gs, x, ag, p, Rt.Rt.ensure(), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), {==}))

def grow.split(+gs: Cl.Funs(), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: S.Bytes(), +ws: By.words(bs, m, a), +z: Maybe<&2, Gc.Tree>, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, z), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd,
  s: Dg.Grows(y, q, max, m, r, g, new, old, Nat.add(8n, To(By.len(bs), a)), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))) -> Goal(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, z, bs, 1n+p, Then(gs, b, 1n+p, Ls(w, a, By.len(bs), st1, w4), En.Ensure(p, Nat.add(8n, To(By.len(bs), a)), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))):
  match s:
    case Tuple{+i, Tuple{+ok, Tuple{+end, Tuple{facts, runs}}}}:
      +e = Nat.add(8n, To(By.len(bs), a))
      +fs = Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})
      grow.end(ok, gs, b, fw, p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, z, next, end, i, facts, w, st1, w4, En.Ensure(p, e, m, r, g, fs),
        Dg.ensure.any(p, y, fs, Rs.linked(y, q, max, st, ps), max, e, m, r, g, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)}, runs))

def grow.goal(n0: Nat, +gs: Cl.Funs(), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +none: {Hp.Lim.is_none(q) == True{} : Bool}, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ag: Fd.Same(Ss.Fix{y, q, max, st, ps}, gs), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: S.Bytes(), +ws: By.words(bs, m, a), +z: Maybe<&2, Gc.Tree>, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, z),
  +fits: {Nt.Nat.fits(Nat.add(8n, To(By.len(bs), a))) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) -> Goal(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, z, bs, n0, Nt.Ins.run(n0, Grow.code(b), Ls(w, a, By.len(bs), st1, w4), Hp.State.of(m, r, g), gs)):
  match n0:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+p):
      +x = {Ss.Fix{y, q, max, st, ps} : Ss.Fix}
      +e = Nat.add(8n, To(By.len(bs), a))
      +ls = Ls(w, a, By.len(bs), st1, w4)
      %Equal.sym(Nt.Res, Nt.Ins.run(1n+p, Grow.code(b), ls, Hp.State.of(m, r, g), gs), Then(gs, b, 1n+p, ls, En.Ensure(p, e, m, r, g, Ss.Fix.fs(x))), grow.call(gs, b, x, ag, p, w, a, By.len(bs), st1, w4, m, r, g, fits)) : Goal(x, Ss.Here{m, r, g, new, old}, z, bs, 1n+p, _)
      grow.split(gs, b, fw, p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, z, next, w, st1, w4,
        Dg.ensure.grows(y, fine, Ss.Fix.fs(x), Rs.linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, e, Inl{none}))

def nine.sum(+p: Nat, +end: Nat, +cap: Nat, +ask: Nat, two: Gc.Le(p, Nat.add(end, end)), +ce: Gc.Le(end, cap), nine: Gc.Le(9n, ask)) -> Gc.Le(9n+p, Nat.add(ask, Nat.add(cap, cap))):
  L.lin([p, end, cap, ask], L.P{L.C{9n}, L.V{0n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.C{9n}, L.V{3n}}], (two, (ce, (ce, (nine, Unit{})))), {==})

def nine.fits(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +p: Nat, +two: Gc.Le(p, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r)))) -> {Nt.Nat.fits(9n+p) == True{} : Bool}:
  Fr.near.live(y, q, max, r, g, new, old, live, 9n+p, nine.sum(p, Gc.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), U32.to_nat(Gc.Ask.most()), two, Fr.end.cap(y, q, max, r, g, new, old, live), Nu.lit.le(9, Gc.Ask.most(), {==})))

# LEMMA: what Rt.output of a main does at the end of a request
def ask.goal(+n0: Nat, +gs: Cl.Funs(), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), x: Ss.Fix, +ag: Fd.Same(x, gs), fine: Ss.Fix.fine(x), +none: {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}, h: Ss.Here, +a: Nat, +bs: S.Bytes(), +z: Maybe<&2, Gc.Tree>, ready: Dn.Ready(x, h, a, z, bs), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Goal(x, h, z, bs, n0, Fd.Runs(gs, x, n0, Ask.code(b), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  match x fine h ready:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+live, Tuple{Tuple{_, Tuple{_, Tuple{+free, +next}}}, Tuple{+ws, +bound}}}:
      +n = By.len(bs)
      +h = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +ls = Dz.Args(w, a, n, st1, w4)
      +lv = Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)
      +two = P.to.near(bs, a, Gc.Regs.end(r), (%free : Gc.Le(_, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))); P.free.two(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, lv))), bound)
      +fits = nine.fits(y, q, max, r, g, new, old, lv, P.To(n, a), two)
      +one = {Sg.fits.less(To(n, a), Nat.add(8n, To(n, a)), L.le.up(8n, To(n, a)), fits) : {Nt.Nat.fits(To(n, a)) == True{} : Bool}}
      +zero = {Sg.fits.less(P.To(n, a), To(n, a), Sg.le.one(P.To(n, a)), one) : {Nt.Nat.fits(P.To(n, a)) == True{} : Bool}}
      +t = Nt.Ins.run(n0, Grow.code(b), Ls(w, a, n, st1, w4), Hp.State.of(m, r, g), gs)
      %Equal.sym(Nt.Res, Nt.Ins.run(n0, Ask.code(b), ls, Hp.State.of(m, r, g), gs), t,
        Sr.run.let(n0, Rt.Plus(Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Rt.N(1n)), Grow.code(b), ls, Hp.State.of(m, r, g), gs, Nt.Wd.adr{To(n, a)},
          Rk.exp.op(h, Nt.Op.plus{}, Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Rt.N(1n), ls, Nt.Wd.adr{P.To(n, a)}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{To(n, a)}},
            Rk.exp.op(h, Nt.Op.at{}, Rt.L(1n), Rt.L(2n), ls, Nt.Wd.adr{a}, Nt.Wd.num{n}, Some{Nt.Wd.adr{P.To(n, a)}}, {==}, {==}, Dg.at.op(a, n, zero)), {==}, O.plus(P.To(n, a), 1n, one)))) : Goal(Ss.Fix{y, q, max, st, ps}, h, z, bs, n0, _)
      grow.goal(n0, gs, b, fw, y, layout, q, none, max, st, ps, ag, m, r, g, new, old, lv, Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), a, free, bs, ws, z, next, fits, w, st1, w4)
