# The mark of a main
# ==================
#
# While the program of a main runs, Reg.next is an address that is not past Reg.lim. So the first code of a function with a
# site needs no other test: with room up to the mark there is room.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../main.bend as Ma

def Regs.next(r: Gc.Regs) -> Nt.Wd:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, next}:
      next

# the mark is the address k
def Mark.at(+r: Gc.Regs, +k: Nat) -> Data:
  Gc.And({Regs.next(r) == Nt.Wd.adr{k} : Nt.Wd}, Gc.Le(k, Hp.Regs.lim(r)))

def Marked(+r: Gc.Regs) -> Data:
  Hp.Ex(Nat, k => Mark.at(r, k))

def Here.marked(h: Ss.Here) -> Data:
  match h:
    case Ss.Here{_, +r, _, _, _}:
      Marked(r)

# new cells leave the mark
def marked.at(r: Gc.Regs, +a: Nat, h: Marked(r)) -> Marked(Hp.Regs.at(r, a)):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      h

def marked.eq(+r: Gc.Regs, +s: Gc.Regs, +a: Nat, e: {s == Hp.Regs.at(r, a) : Gc.Regs}, h: Marked(r)) -> Marked(s):
  %Equal.sym(Gc.Regs, s, Hp.Regs.at(r, a), e) : Marked(_)
  marked.at(r, a, h)

# FACT: a block leaves the mark
def after(+a: Nat, h: Ss.Here, k: Ss.Here, g: Ss.Here.after(a, h, k), m: Here.marked(h)) -> Here.marked(k):
  match h k g:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, +s, _, _, _} Tuple{_, Tuple{_, Tuple{+b, Tuple{e, _}}}}:
      marked.eq(r, s, b, e, m)

# The first code
# --------------

def Exp.need(+a: Nat) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}

# the first code of the function f, which asks for 1 + a words and has n locals. k: its second code
def First(+a: Nat, +f: Nt.Fn, +n: Nat, +k: Nt.Fn, +c: Nt.Ins) -> Nt.Ins:
  Rt.Lt(Rt.Reg(Nt.Reg.next()), Exp.need(a), Rt.Lt(Rt.Reg(Nt.Reg.lim()), Exp.need(a), En.Code.ask(n, a, f), Nt.Ins.jump{k, Sl.Exp.locs(n, 0n, Nil{})}), c)

# FACT: this is what Fun.site makes of the function of Select
def is_first(+a: Nat, +f: Nt.Fn, +n: Nat, +k: Nt.Fn, +c: Nt.Ins, +b: Nat, +bs: Nat, +ws: List<&2, Ma.Waiter>, h: {Ma.Site.has(c, ws, n, Nil{}) == True{} : Bool}) ->
  {Ma.Fun.site(Sl.Fun.of(1n+a, f, n, c), k, b, bs, ws) == Ma.Sited{[Nt.Fun{f, n, First(a, f, n, k, c)}], [Nt.Fun{k, n, Ma.Site.ins(c, b, bs, ws, n, Nil{})}]} : Ma.Sited}:
  %Equal.sym(Bool, Ma.Site.has(c, ws, n, Nil{}), True{}, h) : {Ma.Fun.site.if(_, f, n, Exp.need(a), En.Code.ask(n, a, f), c, k, b, bs, ws) == Ma.Sited{[Nt.Fun{f, n, First(a, f, n, k, c)}], [Nt.Fun{k, n, Ma.Site.ins(c, b, bs, ws, n, Nil{})}]} : Ma.Sited}
  {==}

def is_plain(+a: Nat, +f: Nt.Fn, +n: Nat, +k: Nt.Fn, +c: Nt.Ins, +b: Nat, +bs: Nat, +ws: List<&2, Ma.Waiter>, h: {Ma.Site.has(c, ws, n, Nil{}) == False{} : Bool}) ->
  {Ma.Fun.site(Sl.Fun.of(1n+a, f, n, c), k, b, bs, ws) == Ma.Sited{[Sl.Fun.of(1n+a, f, n, c)], Nil{}} : Ma.Sited}:
  %Equal.sym(Bool, Ma.Site.has(c, ws, n, Nil{}), False{}, h) : {Ma.Fun.site.if(_, f, n, Exp.need(a), En.Code.ask(n, a, f), c, k, b, bs, ws) == Ma.Sited{[Sl.Fun.of(1n+a, f, n, c)], Nil{}} : Ma.Sited}
  {==}

def next.of(+hp: Nat, +lim: Nat, +w1: Nt.Wd, +w2: Nt.Wd, +tp: Nat, +fu: Nat, +en: Nat, +nx: Nt.Wd, +m: List<&2, Nt.Wd>, +g: Hp.Eng, +a: Nat, +k: Nat, +ws: List<&2, Nt.Wd>, +b: Bool, e: {nx == Nt.Wd.adr{k} : Nt.Wd}, fits: {Nt.Nat.fits(Nat.add(1n+a, hp)) == True{} : Bool},
  h: {Nat.is_lt(k, Nat.add(1n+a, hp)) == b : Bool}) -> {Nt.State.test(Hp.State.of(m, Gc.Regs{hp, lim, w1, w2, tp, fu, en, nx}, g), Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.next()}, Exp.need(a), ws) == Some{b} : Maybe<&2, Bool>}:
  %Equal.sym(Nt.Wd, nx, Nt.Wd.adr{k}, e) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{_}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{hp}, Nt.Wd.num{1n+a})) == Some{b} : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{hp}, Nt.Wd.num{1n+a}), Some{Nt.Wd.adr{Nat.add(1n+a, hp)}}, O.plus(hp, 1n+a, fits)) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{k}}, _) == Some{b} : Maybe<&2, Bool>}
  O.some(Bool, Nat.is_lt(k, Nat.add(1n+a, hp)), b, h)

# whether the mark is far enough
def next.test(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +a: Nat, +k: Nat, +ws: List<&2, Nt.Wd>, +b: Bool, e: {Regs.next(r) == Nt.Wd.adr{k} : Nt.Wd}, fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, h: {Nat.is_lt(k, Nat.add(1n+a, Gc.Regs.hp(r))) == b : Bool}) ->
  {Nt.State.test(Hp.State.of(m, r, g), Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.next()}, Exp.need(a), ws) == Some{b} : Maybe<&2, Bool>}:
  match r:
    case Gc.Regs{+hp, +lim, +w1, +w2, +tp, +fu, +en, +nx}:
      next.of(hp, lim, w1, w2, tp, fu, en, nx, m, g, a, k, ws, b, e, fits, h)

# Its runs
# --------

def Room(+a: Nat, +r: Gc.Regs, +k: Nat) -> Data:
  Gc.Le(Nat.add(1n+a, Gc.Regs.hp(r)), k)

def No.room(+a: Nat, +r: Gc.Regs, +k: Nat) -> Data:
  Gc.Le(1n+k, Nat.add(1n+a, Gc.Regs.hp(r)))

# FACT: before the mark, it is the code of the ordinary function, with its room
def run.free(+p: Nat, +a: Nat, +f: Nt.Fn, +n: Nat, +k: Nt.Fn, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +at: Nat, +mark: Mark.at(r, at), +room: Room(a, r, at)) ->
  K.P2({Nt.Ins.run(p, First(a, f, n, k, c), ws, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, c, ws, Hp.State.of(m, r, g), fs) : Nt.Res}, Gc.Regs.room(r, 1n+a)):
  (e, le) = mark
  (En.if.no(p, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.next()}, Exp.need(a), Rt.Lt(Rt.Reg(Nt.Reg.lim()), Exp.need(a), En.Code.ask(n, a, f), Nt.Ins.jump{k, Sl.Exp.locs(n, 0n, Nil{})}), c, ws, Hp.State.of(m, r, g), fs,
      next.test(m, r, g, a, at, ws, False{}, e, fits, O.not.lt(at, Nat.add(1n+a, Gc.Regs.hp(r)), room))),
    En.room.of(r, 1n+a, K.le.trans(Nat.add(1n+a, Gc.Regs.hp(r)), at, Hp.Regs.lim(r), room, le)))

# past the mark, it looks at the limit
def run.past(+p: Nat, +a: Nat, +f: Nt.Fn, +n: Nat, +k: Nt.Fn, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +at: Nat, +e: {Regs.next(r) == Nt.Wd.adr{at} : Nt.Wd}, +no: No.room(a, r, at)) ->
  {Nt.Ins.run(p, First(a, f, n, k, c), ws, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, Rt.Lt(Rt.Reg(Nt.Reg.lim()), Exp.need(a), En.Code.ask(n, a, f), Nt.Ins.jump{k, Sl.Exp.locs(n, 0n, Nil{})}), ws, Hp.State.of(m, r, g), fs) : Nt.Res}:
  En.if.yes(p, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.next()}, Exp.need(a), Rt.Lt(Rt.Reg(Nt.Reg.lim()), Exp.need(a), En.Code.ask(n, a, f), Nt.Ins.jump{k, Sl.Exp.locs(n, 0n, Nil{})}), c, ws, Hp.State.of(m, r, g), fs,
    next.test(m, r, g, a, at, ws, True{}, e, fits, K.le.lt(at, Nat.add(1n+a, Gc.Regs.hp(r)), no)))

# FACT: with room and past the mark, the second code runs on the same words
def run.second(+p: Nat, +a: Nat, +f: Nt.Fn, +n: Nat, +k: Nt.Fn, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +all: {Nv.Wds.length(ws) == n : Nat}, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +at: Nat,
  +e: {Regs.next(r) == Nt.Wd.adr{at} : Nt.Wd}, +no: No.room(a, r, at), +room: Gc.Regs.room(r, 1n+a)) -> {Nt.Ins.run(1n+p, First(a, f, n, k, c), ws, Hp.State.of(m, r, g), fs) == Gc.Fn.run(p, k, Lo.app(ws, Nil{}), Hp.State.of(m, r, g), fs) : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  +go = {Nt.Ins.jump{k, Sl.Exp.locs(n, 0n, Nil{})} : Nt.Ins}
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, First(a, f, n, k, c), ws, s, fs), Nt.Ins.run(1n+p, Rt.Lt(Rt.Reg(Nt.Reg.lim()), Exp.need(a), En.Code.ask(n, a, f), go), ws, s, fs), Gc.Fn.run(p, k, Lo.app(ws, Nil{}), s, fs),
    run.past(1n+p, a, f, n, k, c, ws, m, r, g, fs, fits, at, e, no),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Rt.Lt(Rt.Reg(Nt.Reg.lim()), Exp.need(a), En.Code.ask(n, a, f), go), ws, s, fs), Nt.Ins.run(1n+p, go, ws, s, fs), Gc.Fn.run(p, k, Lo.app(ws, Nil{}), s, fs),
      En.if.no(1n+p, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Exp.need(a), En.Code.ask(n, a, f), go, ws, s, fs, En.room.test(m, r, g, a, ws, False{}, fits, O.not.lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), En.room.to(r, 1n+a, room)))),
      D.does.ok(go, p, ws, s, fs, Gc.Fn.run(p, k, Lo.app(ws, Nil{}), s, fs), (Lo.app(ws, Nil{}), ((%all : {Nt.State.exps(s, Sl.Exp.locs(_, 0n, Nil{}), ws) == Some{Lo.app(ws, Nil{})} : Maybe<&2, List<&2, Nt.Wd>>};
        En.locs.run(ws, 0n, Nil{}, Nil{}, ws, m, r, g, En.gets.refl(ws), {==})), {==})))))

# FACT: with no room, it asks for a collection as the ordinary function does
def run.full(+p: Nat, +a: Nat, +f: Nt.Fn, +n: Nat, +k: Nt.Fn, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +at: Nat, +mark: Mark.at(r, at), +lt: No.room(a, r, Hp.Regs.lim(r))) ->
  {Nt.Ins.run(p, First(a, f, n, k, c), ws, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, En.Code.ask(n, a, f), ws, Hp.State.of(m, r, g), fs) : Nt.Res}:
  (e, le) = mark
  +s = Hp.State.of(m, r, g)
  +go = {Nt.Ins.jump{k, Sl.Exp.locs(n, 0n, Nil{})} : Nt.Ins}
  Equal.trans(Nt.Res, Nt.Ins.run(p, First(a, f, n, k, c), ws, s, fs), Nt.Ins.run(p, Rt.Lt(Rt.Reg(Nt.Reg.lim()), Exp.need(a), En.Code.ask(n, a, f), go), ws, s, fs), Nt.Ins.run(p, En.Code.ask(n, a, f), ws, s, fs),
    run.past(p, a, f, n, k, c, ws, m, r, g, fs, fits, at, e, K.le.trans(1n+at, 1n+Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), le, lt)),
    En.if.yes(p, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Exp.need(a), En.Code.ask(n, a, f), go, ws, s, fs, En.room.test(m, r, g, a, ws, True{}, fits, K.le.lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), lt))))
