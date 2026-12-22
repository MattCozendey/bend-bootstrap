# collector: the law enter
# ========================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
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
    K.le.trans(Sp.Regs.hp(r), Hp.Regs.most(y, r), end, Nw.hp.most(y, fine, r, new, old, fit), L.snd(Sp.Le(4n, end), Sp.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, fine, r, new, old, fit)))))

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
