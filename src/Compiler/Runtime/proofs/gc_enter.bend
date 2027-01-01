# collector: the law enter
# ========================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_write.bend as Wr
import ./gc_cells.bend as Ce
import ./gc_new.bend as Nw
import ./gc_fits.bend as Ft
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_ensure.bend as En
import ./gc_room.bend as Rm
import ./gc_steps.bend as St
import ./gc_locals.bend as Lo
import ./gc_code.bend as Co
import ./gc_collect.bend as Cl
import ./arr_spec.bend as A
import ./gc_kept.bend as Ke
import ./gc_olds.bend as Gw
import ./gc_grow.bend as Gr

# Runs with any number of steps
# -----------------------------

def if.no(p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, e: {Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(p, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Nt.Ins.run(p, m, ls, s, fs) : Nt.Res}:
  match p:
    case 0n:
      D.if.to(Nt.State.test(s, o, x, y, ls), False{}, u => Nt.Ins.run(0n, h, ls, s, fs), u => Nt.Ins.run(0n, m, ls, s, fs), Nt.Ins.run(0n, m, ls, s, fs), e, {==})
    case 1n+(+q):
      St.if.no(q, o, x, y, h, m, ls, s, fs, e)

def if.yes(p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, e: {Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(p, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Nt.Ins.run(p, h, ls, s, fs) : Nt.Res}:
  match p:
    case 0n:
      D.if.to(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(0n, h, ls, s, fs), u => Nt.Ins.run(0n, m, ls, s, fs), Nt.Ins.run(0n, h, ls, s, fs), e, {==})
    case 1n+(+q):
      St.if.yes(q, o, x, y, h, m, ls, s, fs, e)

def named.of(e: Nt.Fun, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, len: {Nat.is_eq(D.Fun.takes(e), List.length(&2, Nt.Wd, ws)) == True{} : Bool}) ->
  {Nt.Res.goto(Some{e}, List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(p, c, ws, s, fs)) == Nt.Ins.run(p, D.Fun.body(e), ws, s, fs) : Nt.Res}:
  match e:
    case Nt.Fun{_, +n, +c}:
      %Equal.sym(Bool, Nat.is_eq(n, List.length(&2, Nt.Wd, ws)), True{}, len) : {Nt.Res.goto.if(_, c, c => Nt.Ins.run(p, c, ws, s, fs)) == Nt.Ins.run(p, c, ws, s, fs) : Nt.Res}
      {==}

# the function f that a word names
def named.goto(d: Maybe<&2, Nt.Fun>, +e: Nt.Fun, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: {d == Some{e} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(D.Fun.takes(e), List.length(&2, Nt.Wd, ws)) == True{} : Bool}) ->
  {Nt.Res.goto(d, List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(p, c, ws, s, fs)) == Nt.Ins.run(p, D.Fun.body(e), ws, s, fs) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Fun>, d, Some{e}, h) : {Nt.Res.goto(_, List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(p, c, ws, s, fs)) == Nt.Ins.run(p, D.Fun.body(e), ws, s, fs) : Nt.Res}
  named.of(e, p, ws, s, fs, len)

# Asking for room
# ---------------

# the locals, then the words that Rt.collect takes besides
def gets.refl(ws: List<&2, Nt.Wd>) -> Lo.Gets(ws, 0n, ws):
  match ws:
    case Nil{}:
      Unit{}
    case Con{+w, +rest}:
      ({==}, Lo.gets.cons(rest, w, rest, 0n, gets.refl(rest)))

def locs.run(vs: List<&2, Nt.Wd>, +i: Nat, +es: List<&2, Nt.Exp>, +us: List<&2, Nt.Wd>, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, h: Lo.Gets(ls, i, vs), +e: {Nt.State.exps(Hp.State.of(m, r, g), es, ls) == Some{us} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Nt.State.exps(Hp.State.of(m, r, g), Sl.Exp.locs(List.length(&2, Nt.Wd, vs), i, es), ls) == Some{Lo.app(vs, us)} : Maybe<&2, List<&2, Nt.Wd>>}:
  match vs h:
    case Nil{} _:
      e
    case Con{+w, +rest} Tuple{a, t}:
      Lo.cons.to(Nt.Wds.get(ls, i), Nt.State.exps(Hp.State.of(m, r, g), Sl.Exp.locs(List.length(&2, Nt.Wd, rest), 1n+i, es), ls), w, Lo.app(rest, us), a, locs.run(rest, 1n+i, es, us, ls, m, r, g, t, e))

def Code.ask(+n: Nat, +a: Nat, +f: Nt.Fn) -> Nt.Ins:
  Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}

# whether there is the room
def room.test(+m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +a: Nat, +ws: List<&2, Nt.Wd>, +b: Bool, fits: {Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r))) == True{} : Bool}, h: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Sp.Regs.hp(r))) == b : Bool}) ->
  {Nt.State.test(Hp.State.of(m, r, g), Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, ws) == Some{b} : Maybe<&2, Bool>}:
  match r:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{hp}, Nt.Wd.num{1n+a}), Some{Nt.Wd.adr{Nat.add(1n+a, hp)}}, O.plus(hp, 1n+a, fits)) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{lim}}, _) == Some{b} : Maybe<&2, Bool>}
      O.some(Bool, Nat.is_lt(lim, Nat.add(1n+a, hp)), b, h)

# The function with its room, and without it
# ------------------------------------------

def Asks.fun(+a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins) -> Nt.Fun:
  Sl.Fun.of(1n+a, f, n, c)

def room.of(r: Sp.Regs, +a: Nat, h: Sp.Le(Nat.add(a, Sp.Regs.hp(r)), Hp.Regs.lim(r))) -> Sp.Regs.room(r, a):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} g:
      g

def room.to(r: Sp.Regs, +a: Nat, h: Sp.Regs.room(r, a)) -> Sp.Le(Nat.add(a, Sp.Regs.hp(r)), Hp.Regs.lim(r)):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} g:
      g

def len.is(+n: Nat, +ws: List<&2, Nt.Wd>, all: {List.length(&2, Nt.Wd, ws) == n : Nat}) -> {Nat.is_eq(n, List.length(&2, Nt.Wd, ws)) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, Nt.Wd, ws), n, all) : {Nat.is_eq(n, _) == True{} : Bool}
  K.eq.refl(n)

# the sum that the code compares
def ask.fits(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +small: Sp.Le(1n+a, U32.to_nat(Sp.Ask.most()))) ->
  {Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r))) == True{} : Bool}:
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +end = Sp.Regs.end(r)
  Ft.near(Nat.add(1n+a, Sp.Regs.hp(r)), end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live), Gr.live.pages(y, q, max, r, g, new, old, live)), Rm.room.two(1n+a, Sp.Regs.hp(r), end, U32.to_nat(Sp.Ask.most()), small,
    K.le.trans(Sp.Regs.hp(r), Hp.Regs.most(y, r), end, Nw.hp.most(y, fine, r, new, old, fit), K.p2.snd(Sp.Le(4n, end), Sp.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, fine, r, new, old, fit)))))

def body.room(+p: Nat, +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r))) == True{} : Bool}, +room: Sp.Le(Nat.add(1n+a, Sp.Regs.hp(r)), Hp.Regs.lim(r))) ->
  {Nt.Ins.run(p, D.Fun.body(Asks.fun(a, f, n, c)), ws, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, c, ws, Hp.State.of(m, r, g), fs) : Nt.Res}:
  if.no(p, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Code.ask(n, a, f), c, ws, Hp.State.of(m, r, g), fs,
    room.test(m, r, g, a, ws, False{}, fits, O.not.lt(Hp.Regs.lim(r), Nat.add(1n+a, Sp.Regs.hp(r)), room)))

def fun.room(+p: Nat, +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, f) == Some{Asks.fun(a, f, n, c)} : Maybe<&2, Nt.Fun>},
  +fits: {Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r))) == True{} : Bool}, +room: Sp.Le(Nat.add(1n+a, Sp.Regs.hp(r)), Hp.Regs.lim(r))) -> {Sp.Fn.run(p, f, ws, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, c, ws, Hp.State.of(m, r, g), fs) : Nt.Res}:
  Equal.trans(Nt.Res, Sp.Fn.run(p, f, ws, Hp.State.of(m, r, g), fs), Nt.Ins.run(p, D.Fun.body(Asks.fun(a, f, n, c)), ws, Hp.State.of(m, r, g), fs), Nt.Ins.run(p, c, ws, Hp.State.of(m, r, g), fs),
    St.fun.code(Asks.fun(a, f, n, c), p, ws, Hp.State.of(m, r, g), fs, found, len.is(n, ws, all)), body.room(p, a, f, n, c, ws, m, r, g, fs, fits, room))

def wd.room(+p: Nat, +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, f) == Some{Asks.fun(a, f, n, c)} : Maybe<&2, Nt.Fun>},
  +fits: {Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r))) == True{} : Bool}, +room: Sp.Le(Nat.add(1n+a, Sp.Regs.hp(r)), Hp.Regs.lim(r))) -> {Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, ws, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, c, ws, Hp.State.of(m, r, g), fs) : Nt.Res}:
  Equal.trans(Nt.Res, Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, ws, Hp.State.of(m, r, g), fs), Nt.Ins.run(p, D.Fun.body(Asks.fun(a, f, n, c)), ws, Hp.State.of(m, r, g), fs), Nt.Ins.run(p, c, ws, Hp.State.of(m, r, g), fs),
    named.goto(Nt.Fun.find(fs, f), Asks.fun(a, f, n, c), p, ws, Hp.State.of(m, r, g), fs, found, len.is(n, ws, all)), body.room(p, a, f, n, c, ws, m, r, g, fs, fits, room))

def body.ask(+p: Nat, +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, f) == Some{Asks.fun(a, f, n, c)} : Maybe<&2, Nt.Fun>},
  +fits: {Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r))) == True{} : Bool}, +lt: Sp.Le(1n+Hp.Regs.lim(r), Nat.add(1n+a, Sp.Regs.hp(r)))) ->
  {Sp.Fn.run(p, f, ws, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, Code.ask(n, a, f), ws, Hp.State.of(m, r, g), fs) : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  Equal.trans(Nt.Res, Sp.Fn.run(p, f, ws, s, fs), Nt.Ins.run(p, D.Fun.body(Asks.fun(a, f, n, c)), ws, s, fs), Nt.Ins.run(p, Code.ask(n, a, f), ws, s, fs), St.fun.code(Asks.fun(a, f, n, c), p, ws, s, fs, found, len.is(n, ws, all)),
    if.yes(p, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Code.ask(n, a, f), c, ws, s, fs,
      room.test(m, r, g, a, ws, True{}, fits, K.le.lt(Hp.Regs.lim(r), Nat.add(1n+a, Sp.Regs.hp(r)), lt))))

def fun.ask(+p: Nat, +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, f) == Some{Asks.fun(a, f, n, c)} : Maybe<&2, Nt.Fun>},
  +fits: {Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r))) == True{} : Bool}, +lt: Sp.Le(1n+Hp.Regs.lim(r), Nat.add(1n+a, Sp.Regs.hp(r)))) ->
  {Sp.Fn.run(1n+p, f, ws, Hp.State.of(m, r, g), fs) == Co.Collect(p, n, ws, 1n+a, f, Hp.State.of(m, r, g), fs) : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  +us = {[Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}] : List<&2, Nt.Wd>}
  +res = Co.Collect(p, n, ws, 1n+a, f, s, fs)
  Equal.trans(Nt.Res, Sp.Fn.run(1n+p, f, ws, s, fs), Nt.Ins.run(1n+p, Code.ask(n, a, f), ws, s, fs), res, body.ask(1n+p, a, f, n, c, ws, all, m, r, g, fs, found, fits, lt),
    D.does.ok(Code.ask(n, a, f), p, ws, s, fs, res, (Lo.app(ws, us), ((%all : {Nt.State.exps(s, Sl.Exp.locs(_, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lo.app(ws, us)} : Maybe<&2, List<&2, Nt.Wd>>};
        locs.run(ws, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}], us, ws, m, r, g, gets.refl(ws), {==})
        : {Nt.State.exps(s, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lo.app(ws, us)} : Maybe<&2, List<&2, Nt.Wd>>}), {==}))))

# The law
# -------

def Enters(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +f: Nt.Fn, +n: Nat, +a: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Hp.Turned, e => Sigma<&1, &1, Nat, k => Sigma<&1, &1, Ke.Turned.is(y, q, max, ds, xs, n, 1n+a, e), u => Sigma<&1, &1, Sp.Le(k, 2n), l =>
    Sigma<&1, &1, (@+p: Nat -> Sp.Runs(p, max, Sp.Fn.run(Nat.add(k, p), f, ws, Hp.State.of(m, r, g), fs), Hp.Turned.code(e, p, c, fs))), v =>
      (@+p: Nat -> Sp.Lt(p, k) -> {Sp.Fn.run(p, f, ws, Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res})>>>>>

# the same run under other names
def runs.eq(+p: Nat, +max: Nat, +r1: Nt.Res, +r2: Nt.Res, +e1: Nt.Res, +e2: Nt.Res, +er: {r1 == r2 : Nt.Res}, +ee: {e2 == e1 : Nt.Res}, h: Sp.Runs(p, max, r2, e2)) -> Sp.Runs(p, max, r1, e1):
  %Equal.sym(Nt.Res, r1, r2, er) : Sp.Runs(p, max, _, e1)
  %ee : Sp.Runs(p, max, r2, _)
  h

# with no steps left, or one, a function that has to collect needs more
def few.steps(p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +a: Nat, +f: Nt.Fn, +n: Nat, +few: Sp.Le(n, 40n), +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  +found: {Nt.Fun.find(fs, f) == Some{Asks.fun(a, f, n, c)} : Maybe<&2, Nt.Fun>}, +fits: {Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r))) == True{} : Bool}, +lt: Sp.Le(1n+Hp.Regs.lim(r), Nat.add(1n+a, Sp.Regs.hp(r))), h: Sp.Lt(p, 2n)) ->
  {Sp.Fn.run(p, f, ws, Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  match p:
    case 0n:
      body.ask(0n, a, f, n, c, ws, all, m, r, g, fs, found, fits, lt)
    case 1n:
      +s = Hp.State.of(m, r, g)
      Equal.trans(Nt.Res, Sp.Fn.run(1n, f, ws, s, fs), Co.Collect(0n, n, ws, 1n+a, f, s, fs), Nt.Res.more{}, fun.ask(0n, a, f, n, c, ws, all, m, r, g, fs, found, fits, lt), Co.collect.code(0n, y, fs, linked, n, few, ws, all, 1n+a, f, s))
    case 2n+(+j):
      K.lt.zero({Sp.Fn.run(2n+j, f, ws, Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}, j, h)

def passed.none(+y: Rt.Layout, q: Sp.Lim, s: Nt.State, t: Nt.State, h: Sp.Lim.passed(y, q, s, t)) -> {Hp.Lim.is_none(q) == True{} : Bool}:
  match q s t h:
    case Sp.Lim.none{} _ _ _:
      {==}
    case Sp.Lim.most{_, _} Nt.State{_, _, _, _, _} Nt.State{_, _, _, _, _} e:
      match e:

# at once
def enter.now(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +f: Nt.Fn, +n: Nat, +a: Nat, +c: Nt.Ins,
  +found: {Nt.Fun.find(fs, f) == Some{Asks.fun(a, f, n, c)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +xs: Sp.Tree, +holds: Sp.Holds.all(xs, m, new, old, ws), +valid: Ke.Valid(xs, ds),
  +fits: {Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r))) == True{} : Bool}, +room: Sp.Le(Nat.add(1n+a, Sp.Regs.hp(r)), Hp.Regs.lim(r))) -> Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, xs, ds):
  (Hp.Turned.goes{ws, m, r, g, new, old}, (0n, ((xs, (live, (holds, (all, ((ds, (flat, Gw.sims.refl(xs, ds, valid))), room.of(r, 1n+a, room)))))), ({==},
    (+p => Inl{fun.room(p, a, f, n, c, ws, all, m, r, g, fs, found, fits, room)}, +p => h => K.lt.zero({Sp.Fn.run(p, f, ws, Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}, p, h))))))

# after a collection that ends in the state t, with the parts m2, r2 and g2
def Goes(+p: Nat, +a: Nat, +f: Nt.Fn, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +t: Nt.State, +m2: List<&2, Nt.Wd>, +r2: Sp.Regs, +g2: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Data:
  {Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, ws, t, fs) == Nt.Ins.run(p, c, ws, Hp.State.of(m2, r2, g2), fs) : Nt.Res}

def goes.of(+p: Nat, +a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +t: Nt.State, +m2: List<&2, Nt.Wd>, +r2: Sp.Regs, +g2: Hp.Eng, +fs: List<&2, Nt.Fun>, +et: {t == Hp.State.of(m2, r2, g2) : Nt.State},
  +found: {Nt.Fun.find(fs, f) == Some{Asks.fun(a, f, n, c)} : Maybe<&2, Nt.Fun>}, +fits: {Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r2))) == True{} : Bool}, +room: Sp.Le(Nat.add(1n+a, Sp.Regs.hp(r2)), Hp.Regs.lim(r2))) -> Goes(p, a, f, c, ws, t, m2, r2, g2, fs):
  %Equal.sym(Nt.State, t, Hp.State.of(m2, r2, g2), et) : Goes(p, a, f, c, ws, _, m2, r2, g2, fs)
  wd.room(p, a, f, n, c, ws, all, m2, r2, g2, fs, found, fits, room)

# what a function that has to collect knows
def Needs(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +r: Sp.Regs, +f: Nt.Fn, +n: Nat, +a: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree) -> Data:
  Sp.And(Sp.Layout.fine(y), Sp.And(Sp.Funs.in(Rt.Runtime.funs.of(y), fs), Sp.And(Sp.Le(n, 40n), Sp.And(Sp.Le(1n+a, U32.to_nat(Sp.Ask.most())), Sp.And({Nt.Fun.find(fs, f) == Some{Asks.fun(a, f, n, c)} : Maybe<&2, Nt.Fun>},
    Sp.And({List.length(&2, Nt.Wd, ws) == n : Nat}, Sp.And({n == Sp.Tree.count(xs) : Nat}, Sp.And({Nt.Nat.fits(Nat.add(1n+a, Sp.Regs.hp(r))) == True{} : Bool}, Sp.Le(1n+Hp.Regs.lim(r), Nat.add(1n+a, Sp.Regs.hp(r)))))))))))

def Collects(+fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +f: Nt.Fn, +n: Nat, +a: Nat, +ws: List<&2, Nt.Wd>, +e: Sp.End) -> Type:
  @+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Co.Collect(1n+p, n, ws, 1n+a, f, Hp.State.of(m, r, g), fs), Sp.End.collected(e, p, f, fs))

def enter.parts(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +f: Nt.Fn, +n: Nat, +a: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +ds: List<&2, A.Blk>, +needs: Needs(y, fs, r, f, n, a, c, ws, xs),
  +ws2: List<&2, Nt.Wd>, +t: Nt.State, +r2: Sp.Regs, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, +ys: Sp.Tree, +hold2: Sp.Holds.all(ys, Sp.State.mem(t), new2, old2, ws2), +room2: Sp.Regs.room(r2, 1n+a), +mt: {Sp.State.max(t) == Hp.Eng.max(g) : Nat}, +mf: Ke.Flat.kept(Nt.Mem.get(Sp.State.mem(t), Nt.Flat.at()), Hp.Eng.max(g), ds, xs, ys),
  +g2: Hp.Eng, +parts: Sp.And({t == Hp.State.of(Sp.State.mem(t), r2, g2) : Nt.State}, Hp.Live(y, q, Sp.State.max(t), r2, g2, new2, old2)), runs: Collects(fs, m, r, g, f, n, a, ws, Sp.End.goes{ws2, t, r2, new2, old2})) ->
  Enters(y, fs, q, Hp.Eng.max(g), m, r, g, f, n, a, c, ws, xs, ds):
  (fine, (linked, (few, (small, (found, (all, (ec, (fits, lt)))))))) = needs
  (et, live0) = parts
  +m2 = Sp.State.mem(t)
  +max = Hp.Eng.max(g)
  +live2 = {(%mt : Hp.Live(y, q, _, r2, g2, new2, old2); live0) : Hp.Live(y, q, max, r2, g2, new2, old2)}
  +all2 = Equal.trans(Nat, List.length(&2, Nt.Wd, ws2), Sp.Tree.count(ys), n, Hp.holds.count(ys, m2, new2, old2, ws2, hold2), Equal.trans(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), n, Cl.kept.count(Nt.Mem.get(m2, Nt.Flat.at()), max, ds, xs, ys, mf), Equal.sym(Nat, n, Sp.Tree.count(xs), ec)))
  +fits2 = ask.fits(y, fine, q, max, r2, g2, new2, old2, live2, a, small)
  (Hp.Turned.goes{ws2, m2, r2, g2, new2, old2}, (2n, ((ys, (live2, (hold2, (all2, (mf, room2))))), ({==},
    (+p => runs.eq(p, max, Sp.Fn.run(2n+p, f, ws, Hp.State.of(m, r, g), fs), Co.Collect(1n+p, n, ws, 1n+a, f, Hp.State.of(m, r, g), fs), Nt.Ins.run(p, c, ws2, Hp.State.of(m2, r2, g2), fs), Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, ws2, t, fs),
        fun.ask(1n+p, a, f, n, c, ws, all, m, r, g, fs, found, fits, lt), goes.of(p, a, f, n, c, ws2, all2, t, m2, r2, g2, fs, et, found, fits2, room.to(r2, 1n+a, room2)), runs(p)),
      +p => h => few.steps(p, y, fs, linked, a, f, n, few, c, ws, all, m, r, g, found, fits, lt, h))))))

def enter.goes(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +f: Nt.Fn, +n: Nat, +a: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +ds: List<&2, A.Blk>, +needs: Needs(y, fs, r, f, n, a, c, ws, xs),
  +ws2: List<&2, Nt.Wd>, +t: Nt.State, +r2: Sp.Regs, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, +ys: Sp.Tree, +hold2: Sp.Holds.all(ys, Sp.State.mem(t), new2, old2, ws2), +room2: Sp.Regs.room(r2, 1n+a), +mt: {Sp.State.max(t) == Hp.Eng.max(g) : Nat}, +mf: Ke.Flat.kept(Nt.Mem.get(Sp.State.mem(t), Nt.Flat.at()), Hp.Eng.max(g), ds, xs, ys),
  st: &g2: Hp.Eng -> Sp.And({t == Hp.State.of(Sp.State.mem(t), r2, g2) : Nt.State}, Hp.Live(y, q, Sp.State.max(t), r2, g2, new2, old2)), runs: Collects(fs, m, r, g, f, n, a, ws, Sp.End.goes{ws2, t, r2, new2, old2})) ->
  Enters(y, fs, q, Hp.Eng.max(g), m, r, g, f, n, a, c, ws, xs, ds):
  (+g2, parts) = st
  enter.parts(y, fs, q, m, r, g, f, n, a, c, ws, xs, ds, needs, ws2, t, r2, new2, old2, ys, hold2, room2, mt, mf, g2, parts, runs)

def enter.end(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +f: Nt.Fn, +n: Nat, +a: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +ds: List<&2, A.Blk>, +needs: Needs(y, fs, r, f, n, a, c, ws, xs), e: Sp.End,
  +ends: Ke.End.is(y, e, xs, 1n+a, q, Hp.State.of(m, r, g), ds), runs: Collects(fs, m, r, g, f, n, a, ws, e)) -> Enters(y, fs, q, Hp.Eng.max(g), m, r, g, f, n, a, c, ws, xs, ds):
  match needs e ends:
    case +ne Sp.End.goes{+ws2, +t, +r2, +new2, +old2} Tuple{+ys, Tuple{heap2, Tuple{hold2, Tuple{room2, Tuple{mt, Tuple{mf, fits2}}}}}}:
      enter.goes(y, fs, q, m, r, g, f, n, a, c, ws, xs, ds, ne, ws2, t, r2, new2, old2, ys, hold2, room2, mt, mf, Hp.state(y, q, t, r2, new2, old2, heap2, fits2), runs)
    case Tuple{_, Tuple{linked, Tuple{few, Tuple{_, Tuple{found, Tuple{all, Tuple{_, Tuple{fits, lt}}}}}}}} Sp.End.full{+t} no:
      (Hp.Turned.full{t}, (2n, (passed.none(y, q, Hp.State.of(m, r, g), t, no), ({==},
        (+p => runs.eq(p, Hp.Eng.max(g), Sp.Fn.run(2n+p, f, ws, Hp.State.of(m, r, g), fs), Co.Collect(1n+p, n, ws, 1n+a, f, Hp.State.of(m, r, g), fs), Nt.Res.ret{Nt.Status.memory(), t}, Nt.Res.ret{Nt.Status.memory(), t},
            fun.ask(1n+p, a, f, n, c, ws, all, m, r, g, fs, found, fits, lt), {==}, runs(p)),
          +p => h => few.steps(p, y, fs, linked, a, f, n, few, c, ws, all, m, r, g, found, fits, lt, h))))))

def enter.after(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +f: Nt.Fn, +n: Nat, +a: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +ds: List<&2, A.Blk>, +needs: Needs(y, fs, r, f, n, a, c, ws, xs),
  h: Sigma<&1, &1, Sp.End, e => Sigma<&1, &1, Ke.End.is(y, e, xs, 1n+a, q, Hp.State.of(m, r, g), ds), u => Collects(fs, m, r, g, f, n, a, ws, e)>>) -> Enters(y, fs, q, Hp.Eng.max(g), m, r, g, f, n, a, c, ws, xs, ds):
  (+e, (ends, runs)) = h
  enter.end(y, fs, q, m, r, g, f, n, a, c, ws, xs, ds, needs, e, ends, runs)

# the invariant does not speak of the memory
def live.heap(+y: Rt.Layout, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Hp.Live(y, q, Hp.Eng.max(g), r, g, new, old)) -> Sp.Heap(y, Hp.State.of(m, r, g), r, new, old):
  ((words, (fit, (end, (le, most)))), _) = live
  (words, (fit, (end, (le, most))))

def live.lim(+y: Rt.Layout, +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Hp.Live(y, q, Hp.Eng.max(g), r, g, new, old)) -> Sp.Lim.fits(y, q, Hp.State.of(m, r, g), r):
  (_, (f, _)) = live
  f

def enter.or(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, Hp.Eng.max(g), r, g, new, old), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)),
  +f: Nt.Fn, +n: Nat, +few: Sp.Le(n, Sp.Roots.most()), +a: Nat, +small: Sp.Le(1n+a, U32.to_nat(Sp.Ask.most())), +c: Nt.Ins, +found: {Nt.Fun.find(fs, f) == Some{Asks.fun(a, f, n, c)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat},
  +xs: Sp.Tree, +holds: Sp.Holds.all(xs, m, new, old, ws), +valid: Ke.Valid(xs, ds), +asks: Sp.Lim.asks(q, xs, 1n+a), o: Sp.Alt(Sp.Le(Nat.add(1n+a, Sp.Regs.hp(r)), Hp.Regs.lim(r)), Sp.Le(1n+Hp.Regs.lim(r), Nat.add(1n+a, Sp.Regs.hp(r))))) ->
  Enters(y, fs, q, Hp.Eng.max(g), m, r, g, f, n, a, c, ws, xs, ds):
  match o:
    case Inl{+room}:
      enter.now(y, fine, fs, q, Hp.Eng.max(g), m, r, g, new, old, live, ds, flat, f, n, a, c, found, ws, all, xs, holds, valid, ask.fits(y, fine, q, Hp.Eng.max(g), r, g, new, old, live, a, small), room)
    case Inr{+lt}:
      enter.after(y, fs, q, m, r, g, f, n, a, c, ws, xs, ds, (fine, (linked, (few, (small, (found, (all, (Equal.trans(Nat, n, List.length(&2, Nt.Wd, ws), Sp.Tree.count(xs), Equal.sym(Nat, List.length(&2, Nt.Wd, ws), n, all), Hp.holds.count(xs, m, new, old, ws, holds)),
          (ask.fits(y, fine, q, Hp.Eng.max(g), r, g, new, old, live, a, small), lt)))))))),
        Ke.collect(y, fine, fs, linked, Hp.State.of(m, r, g), r, new, old, live.heap(y, q, m, r, g, new, old, live), ds, flat, n, few, ws, all, xs, holds, valid, 1n+a, small, f, q, live.lim(y, q, m, r, g, new, old, live), asks))

def Ke.enter(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, flat, f, n, few, a, small, c, found, ws, all, xs, holds, valid, asks):
  +em = Gr.live.max(y, q, max, r, g, new, old, live)
  %em : Enters(y, fs, q, _, m, r, g, f, n, a, c, ws, xs, ds)
  enter.or(y, fine, fs, linked, q, m, r, g, new, old, (%Equal.sym(Nat, Hp.Eng.max(g), max, em) : Hp.Live(y, q, _, r, g, new, old); live : Hp.Live(y, q, Hp.Eng.max(g), r, g, new, old)), ds, (%Equal.sym(Nat, Hp.Eng.max(g), max, em) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), f, n, few, a, small, c, found, ws, all, xs, holds, valid, asks,
    M.le.or(Nat.add(1n+a, Sp.Regs.hp(r)), Hp.Regs.lim(r)))
