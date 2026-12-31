# collector of a lane: Rt.reserve
# ===============================
#
# As gc_reserve.bend, with the start and the end of the nursery in registers of the lane. It names no shown cell, and changes no word of the memory.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_write.bend as Wr
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_pass.bend as Ps
import ./gc_slide.bend as Sl
import ./gc_funs.bend as Fu
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_major.bend as Mj
import ./gc_gather.bend as Ga
import ./gc_reserve.bend as Rs
import ./lane_regs.bend as R
import ./lane_base.bend as Lb
import ./lane_room.bend as Lm
import ./lane_whole.bend as W

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def May() -> Data:
  Maybe<&2, Nt.Wd>

# Code
# ----

def From.code() -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.top()), Nt.Ins.let{Rt.Plus(Rt.L(1n), Rt.L(0n)),
    Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.L(2n), Rt.Span(Nt.Exp.reg{Rl.Reg.start()}, Rt.Reg(Nt.Reg.hp())))],
      Rt.If1(Nt.Test.none{}, Rt.L(3n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.set{Nt.Reg.top(), Rt.L(2n), Nt.Ins.ret{Rt.L(1n)}})}}}

def From.fun() -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.reserve.from()}, 1n, From.code()}

def Go.from() -> Nt.Ins:
  Rt.Go(Rt.Rt.reserve.from(), [Rt.L(0n)])

def Reserve.code() -> Nt.Ins:
  Rt.Eq(Rt.Reg(Nt.Reg.lim()), Nt.Exp.reg{Rl.Reg.lim()}, Go.from(),
    Nt.Ins.set{Nt.Reg.top(), Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Nt.Exp.reg{Rl.Reg.start()}, Nt.Ins.set{Nt.Reg.lim(), Nt.Exp.reg{Rl.Reg.lim()}, Go.from()}}})

def Reserve.fun() -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.reserve()}, 1n, Reserve.code()}

# the nursery of the layout has room for cells: so its start and its end are two places
def Wide(+y: Rt.Layout) -> Data:
  Sp.Le(1n+Rt.Layout.start(y), Rt.Layout.lim(y))

def pick.start(b: Bool, c: Bool, d: Bool, +a: Nat, e: {b == True{} : Bool}) -> {Rl.Place.if(b, c, d, a) == Nt.Exp.reg{Rl.Reg.start()} : Nt.Exp}:
  match b c d:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} +c0 +d0:
      K.ff({Rl.Place.if(False{}, c0, d0, a) == Nt.Exp.reg{Rl.Reg.start()} : Nt.Exp}, e)

def pick.lim(b: Bool, c: Bool, d: Bool, +a: Nat, e: {b == False{} : Bool}, f: {c == True{} : Bool}) -> {Rl.Place.if(b, c, d, a) == Nt.Exp.reg{Rl.Reg.lim()} : Nt.Exp}:
  match b c d:
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} +d0:
      K.ff({Rl.Place.if(False{}, False{}, d0, a) == Nt.Exp.reg{Rl.Reg.lim()} : Nt.Exp}, f)
    case True{} +c0 +d0:
      K.ft({Rl.Place.if(True{}, c0, d0, a) == Nt.Exp.reg{Rl.Reg.lim()} : Nt.Exp}, e)

def place.start(+y: Rt.Layout) -> {Rl.Place.of(y, Rt.Layout.start(y)) == Nt.Exp.reg{Rl.Reg.start()} : Nt.Exp}:
  +a = Rt.Layout.start(y)
  pick.start(Nat.is_eq(a, Rt.Layout.start(y)), Nat.is_eq(a, Rt.Layout.lim(y)), Nat.is_eq(a, Rt.Layout.old(y)), a, K.eq.refl(a))

def place.lim(+y: Rt.Layout, wide: Wide(y)) -> {Rl.Place.of(y, Rt.Layout.lim(y)) == Nt.Exp.reg{Rl.Reg.lim()} : Nt.Exp}:
  +a = Rt.Layout.lim(y)
  pick.lim(Nat.is_eq(a, Rt.Layout.start(y)), Nat.is_eq(a, Rt.Layout.lim(y)), Nat.is_eq(a, Rt.Layout.old(y)), a, Lm.ne.up(a, Rt.Layout.start(y), wide), K.eq.refl(a))

def from.fun(+y: Rt.Layout) -> {Rl.Fun.of(Rt.Fun.reserve.from(y), y) == From.fun() : Nt.Fun}:
  Equal.cong(Nt.Exp, Nt.Fun, x => Nt.Fun{Nt.Fn.rt{Rt.Rt.reserve.from()}, 1n, Nt.Ins.let{Rt.Reg(Nt.Reg.top()), Nt.Ins.let{Rt.Plus(Rt.L(1n), Rt.L(0n)),
    Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.L(2n), Rt.Span(x, Rt.Reg(Nt.Reg.hp())))],
      Rt.If1(Nt.Test.none{}, Rt.L(3n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.set{Nt.Reg.top(), Rt.L(2n), Nt.Ins.ret{Rt.L(1n)}})}}}}, Rl.Place.of(y, Rt.Layout.start(y)), Nt.Exp.reg{Rl.Reg.start()}, place.start(y))

def reserve.fun(+y: Rt.Layout, wide: Wide(y)) -> {Rl.Fun.of(Rt.Fun.reserve(y), y) == Reserve.fun() : Nt.Fun}:
  K.cong2(Nt.Exp, Nt.Exp, Nt.Fun, x => +z => Nt.Fun{Nt.Fn.rt{Rt.Rt.reserve()}, 1n, Rt.Eq(Rt.Reg(Nt.Reg.lim()), z, Go.from(),
    Nt.Ins.set{Nt.Reg.top(), Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), x, Nt.Ins.set{Nt.Reg.lim(), z, Go.from()}}})}, Rl.Place.of(y, Rt.Layout.start(y)), Nt.Exp.reg{Rl.Reg.start()}, Rl.Place.of(y, Rt.Layout.lim(y)), Nt.Exp.reg{Rl.Reg.lim()}, place.start(y), place.lim(y, wide))

def found.from(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +new: Sp.Funs.in(W.Funs(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve.from()}) == Some{From.fun()} : Maybe<&2, Nt.Fun>}:
  %from.fun(y) : {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve.from()}) == Some{_} : Maybe<&2, Nt.Fun>}
  Fu.find(W.Funs(y), 14n, Rl.Fun.of(Rt.Fun.reserve.from(y), y), fs, new, {==})

def found.reserve(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +new: Sp.Funs.in(W.Funs(y), fs), +wide: Wide(y)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Reserve.fun()} : Maybe<&2, Nt.Fun>}:
  %reserve.fun(y, wide) : {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{_} : Maybe<&2, Nt.Fun>}
  Fu.find(W.Funs(y), 13n, Rl.Fun.of(Rt.Fun.reserve(y), y), fs, new, {==})

# The registers before a collection
# ---------------------------------

# as if new cells went to the nursery of the lane: a room is a part of the old space
def Pre.is(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +new: Spots(), +old: Spots(), +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, p: Rs.Pre) -> Data:
  match p:
    case Rs.Pre{+hp, +top}:
      Sp.And(Sp.Spots.fit(new, Lm.Start(q), hp), Sp.And(Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), Sp.And(Sp.Regs.aged(from, to, old, Lm.Old(q), top), Sp.And(Sp.Le(top, end), Ga.Rooted(y, lq, Nat.sub(hp, Lm.Start(q)), top, full, end)))))

def Pre.regs(+q: R.Places, p: Rs.Pre, r: Sp.Regs) -> Sp.Regs:
  match p r:
    case Rs.Pre{hp, top} Sp.Regs{_, _, from, to, _, full, end, next}:
      Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}

def From(+k: Nat, +n: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.reserve.from()}, [Nt.Wd.num{n}], Lm.St(m, rg, g, us), fs)

def Reserve(+k: Nat, +n: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{n}], Lm.St(m, rg, g, us), fs)

# where memory is counted, the nursery is that of the layout, and no more of it is used than there is
def used.le(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +hp: Nat, +e: {q == R.Places.of(y) : R.Places}, +st: Sp.Le(Lm.Start(q), hp), +ho: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)))) -> Sp.Le(Nat.sub(hp, Lm.Start(q)), Rt.Layout.nursery(y)):
  +es = {Equal.cong(R.Places, Nat, p => Lm.Start(p), q, R.Places.of(y), e) : {Lm.Start(q) == Rt.Layout.start(y) : Nat}}
  +el = {Equal.cong(R.Places, Nat, p => Lm.Lim(p), q, R.Places.of(y), e) : {Lm.Lim(q) == Rt.Layout.lim(y) : Nat}}
  %Equal.sym(Nat, Lm.Start(q), Rt.Layout.start(y), es) : Sp.Le(Nat.sub(hp, _), Rt.Layout.nursery(y))
  Ga.used.le(y, hp, (%Wr.lim.eq(y, fine) : Sp.Le(hp, _); %el : Sp.Le(hp, Nat.add(Rt.Layout.spare(y), _)); ho), (%es : Sp.Le(_, hp); st))

def rooted.nursery(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, lq: Sp.Lim, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, al: Lm.Alone(lq, y, q), b: Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end, next}),
  +st: Sp.Le(Lm.Start(q), hp), +ho: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)))) -> Ga.Rooted(y, lq, Nat.sub(hp, Lm.Start(q)), top, full, end):
  match lq al b:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} e b0:
      Rs.rooted.nursery(y, Sp.Lim.most{l, a0}, Nat.sub(hp, Lm.Start(q)), hp, lim, from, to, top, full, end, next, b0, used.le(y, fine, q, hp, e, st, ho))

def rooted.room(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, lq: Sp.Lim, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, al: Lm.Alone(lq, y, q), b: Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end, next}),
  +hs: Sp.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), +le: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), lim))) -> Ga.Rooted(y, lq, Nat.sub(Lm.Start(q), Lm.Start(q)), hp, full, end):
  match lq al b:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} e b0:
      Rs.rooted.room(y, Sp.Lim.most{l, a0}, Nat.sub(Lm.Start(q), Lm.Start(q)), hp, lim, from, to, top, full, end, next, b0, used.le(y, fine, q, Lm.Start(q), e, K.le.refl(Lm.Start(q)), hs), le)

def test.lim(+m: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Words(), +q: R.Places, +n: Nat, +b: Bool, el: {Nt.Wds.get(us, 9n) == Some{Nt.Wd.adr{Lm.Lim(q)}} : May()}, e: {Nat.is_eq(l, Lm.Lim(q)) == b : Bool}) ->
  {Nt.State.test(Lm.St(m, Sp.Regs{hp, l, from, to, top, full, end, next}, g, us), Nt.Test.eq{}, Rt.Reg(Nt.Reg.lim()), Nt.Exp.reg{Rl.Reg.lim()}, [Nt.Wd.num{n}]) == Some{b} : Maybe<&2, Bool>}:
  %Equal.sym(May(), Nt.Wds.get(us, 9n), Some{Nt.Wd.adr{Lm.Lim(q)}}, el) : {Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{l}}, _) == Some{b} : Maybe<&2, Bool>}
  O.some(Bool, Nat.is_eq(l, Lm.Lim(q)), b, e)

def get.start(+us: Words(), q: R.Places, h: R.Placed(us, q)) -> {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : May()}:
  match q h:
    case R.Places{_, _, _} Tuple{e, _}:
      e

def get.lim(+us: Words(), q: R.Places, h: R.Placed(us, q)) -> {Nt.Wds.get(us, 9n) == Some{Nt.Wd.adr{Lm.Lim(q)}} : May()}:
  match q h:
    case R.Places{_, _, _} Tuple{_, Tuple{e, _}}:
      e

# the run up to Rt.reserve.from, when new cells go to the nursery
def run.nursery(+k: Nat, +us: Words(), +q: R.Places, +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Words(),
  +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +e: {lim == Lm.Lim(q) : Nat}) ->
  {Reserve(1n+k, n, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, us, fs) == From(k, n, m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us, fs) : Nt.Res}:
  +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
  +res = From(k, n, m, rg, g, us, fs)
  %e : {Reserve(1n+k, n, m, rg, g, us, fs) == From(k, n, m, Sp.Regs{hp, _, from, to, top, full, end, next}, g, us, fs) : Nt.Res}
  D.fun.run(Reserve.fun(), k, [Nt.Wd.num{n}], Lm.St(m, rg, g, us), fs, res, found, {==}, Inl{(test.lim(m, hp, lim, from, to, top, full, end, next, g, us, q, n, True{}, get.lim(us, q, placed), (%Equal.sym(Nat, lim, Lm.Lim(q), e) : {Nat.is_eq(_, Lm.Lim(q)) == True{} : Bool}; K.eq.refl(Lm.Lim(q)))),
    ([Nt.Wd.num{n}], ({==}, {==})))})

# and when they go to a room
def run.room(+k: Nat, +us: Words(), +q: R.Places, +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Words(),
  +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +ne: {Nat.is_eq(lim, Lm.Lim(q)) == False{} : Bool}) ->
  {Reserve(1n+k, n, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, us, fs) == From(k, n, m, Sp.Regs{Lm.Start(q), Lm.Lim(q), from, to, hp, full, end, next}, g, us, fs) : Nt.Res}:
  +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
  +st = Lm.Start(q)
  D.fun.run(Reserve.fun(), k, [Nt.Wd.num{n}], Lm.St(m, rg, g, us), fs, From(k, n, m, Sp.Regs{st, Lm.Lim(q), from, to, hp, full, end, next}, g, us, fs), found, {==}, Inr{(test.lim(m, hp, lim, from, to, top, full, end, next, g, us, q, n, False{}, get.lim(us, q, placed), ne),
      (Nt.Wd.adr{hp}, ({==}, (Nt.Wd.adr{st}, (get.start(us, q, placed), (Nt.Wd.adr{Lm.Lim(q)}, (get.lim(us, q, placed), ([Nt.Wd.num{n}], ({==}, {==})))))))))})

def pre.nursery(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Words(),
  +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(), +e: {lim == Lm.Lim(q) : Nat}, +fn: Sp.Spots.fit(new, Lm.Start(q), hp), +ho: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), +fo: Sp.Regs.aged(from, to, old, Lm.Old(q), top), +te: Sp.Le(top, end),
  +b: Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end, next})) ->
  Hp.Ex(Rs.Pre, p => Sp.And(Pre.is(y, q, lq, new, old, from, to, full, end, p), {Reserve(1n+k, n, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, us, fs) == From(k, n, m, Pre.regs(q, p, Sp.Regs{hp, lim, from, to, top, full, end, next}), g, us, fs) : Nt.Res})):
  +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
  (Rs.Pre{hp, top}, ((fn, (ho, (fo, (te, rooted.nursery(y, fine, q, lq, hp, lim, from, to, top, full, end, next, al, b, Wr.fit.le(new, Lm.Start(q), hp, fn), ho))))), run.nursery(k, us, q, placed, fs, found, n, m, hp, lim, from, to, top, full, end, next, g, e)))

def pre.room(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Words(),
  +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ne: {Nat.is_eq(lim, Lm.Lim(q)) == False{} : Bool}, +hs: Sp.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), +en: {new == Nil{} : Spots()}, +fo: Sp.Regs.aged(from, to, old, Lm.Old(q), hp),
  +x: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), lim)), +te: Sp.Le(Nat.add(Rt.Layout.spare(y), lim), end), +b: Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end, next})) ->
  Hp.Ex(Rs.Pre, p => Sp.And(Pre.is(y, q, lq, new, old, from, to, full, end, p), {Reserve(1n+k, n, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, us, fs) == From(k, n, m, Pre.regs(q, p, Sp.Regs{hp, lim, from, to, top, full, end, next}), g, us, fs) : Nt.Res})):
  +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
  +st = Lm.Start(q)
  (Rs.Pre{st, hp}, (((%Equal.sym(Spots(), new, Nil{}, en) : Sp.Spots.fit(_, st, st); K.le.refl(st)), (hs, (fo, (K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), end, x, te), rooted.room(y, fine, q, lq, hp, lim, from, to, top, full, end, next, al, b, hs, x))))),
    run.room(k, us, q, placed, fs, found, n, m, hp, lim, from, to, top, full, end, next, g, ne)))

# outside of a stop, the old space of a lane lies behind its nursery
def pre.of(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Words(),
  r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), fit: Lm.Fit(y, q, r, new, old), +so: Sp.Le(Lm.Start(q), Rm.Top(r)), +b: Sp.Lim.bounds(y, lq, r)) ->
  Hp.Ex(Rs.Pre, p => Sp.And(Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), {Reserve(1n+k, n, m, r, g, us, fs) == From(k, n, m, Pre.regs(q, p, r), g, us, fs) : Nt.Res})):
  match r fit so:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{Tuple{e, Tuple{fn, Tuple{ho, Tuple{fo, te}}}}} _:
      pre.nursery(k, y, fine, q, lq, al, us, placed, fs, found, n, m, hp, lim, from, to, top, full, end, next, g, new, old, e, fn, ho, fo, te, b)
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{Tuple{Inl{Tuple{ne, hs}}, Tuple{_, Tuple{en, Tuple{fo, Tuple{x, te}}}}}} _:
      pre.room(k, y, fine, q, lq, al, us, placed, fs, found, n, m, hp, lim, from, to, top, full, end, next, g, new, old, ne, hs, en, fo, x, te, b)
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{Tuple{Inr{+lt}, _}} +so0:
      +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      K.ff(Hp.Ex(Rs.Pre, p => Sp.And(Pre.is(y, q, lq, new, old, from, to, full, end, p), {Reserve(1n+k, n, m, rg, g, us, fs) == From(k, n, m, Pre.regs(q, p, rg), g, us, fs) : Nt.Res})),
        L.lin([top], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{0n}}], (K.le.trans(1n+top, Lm.Start(q), top, lt, so0), Unit{}), {==}))

# The memory for the roots and for a copy of the nursery
# ------------------------------------------------------

# the address that it asks for
def Arg(+st: Nat, +hp: Nat, +n: Nat, +r: Nat) -> Nat:
  Nat.add(Nat.sub(hp, st), Nat.add(n, r))

# n words more at the end of the old space
def Regs.kept(+q: R.Places, p: Rs.Pre, +n: Nat, r: Sp.Regs, +end: Nat) -> Sp.Regs:
  match p r:
    case Rs.Pre{hp, top} Sp.Regs{_, _, from, to, _, full, _, next}:
      Sp.Regs{hp, Lm.Lim(q), from, to, Nat.add(n, top), full, end, next}

# how it ends: with the address of the n words; or with no more memory
def Kept(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +p: Rs.Pre, +n: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +res: Nt.Res) -> Data:
  Sp.Alt(
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({res == Nt.Res.ret{Nt.Wd.adr{Rs.Pre.top(p)}, Lm.St(m, Regs.kept(q, p, n, r, end), h, us)} : Nt.Res},
      Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end), Sp.Le(Arg(Lm.Start(q), Rs.Pre.hp(p), n, Rs.Pre.top(p)), end))))))),
    Hp.Ex(Hp.Eng, h => Hp.Ex(Sp.Regs, rg => Sp.And({res == Nt.Res.ret{Nt.Wd.none{}, Lm.St(m, rg, h, us)} : Nt.Res}, Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h)))))))

def roomy(+y: Rt.Layout, +q: R.Places, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +hp: Nat, +full: Nat, +end: Nat, al: Lm.Alone(lq, y, q), few: Lm.Few(lq, n), pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, b: Re.Bound(y, lq, g, full), k: Ga.Rooted(y, lq, Nat.sub(hp, Lm.Start(q)), r, full, end),
  +fine: Sp.Layout.fine(y), +st: Sp.Le(Lm.Start(q), hp), +ho: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), +or: Sp.Le(Lm.Old(q), r)) -> Re.Roomy(y, lq, g, Arg(Lm.Start(q), hp, n, r)):
  match lq al few pg b k:
    case Sp.Lim.none{} _ _ _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} +e +few0 +pg0 +b0 +k0:
      +es = {Equal.cong(R.Places, Nat, p => Lm.Start(p), q, R.Places.of(y), e) : {Lm.Start(q) == Rt.Layout.start(y) : Nat}}
      %Equal.sym(Nat, Lm.Start(q), Rt.Layout.start(y), es) : Re.Roomy(y, Sp.Lim.most{l, a0}, g, Arg(_, hp, n, r))
      Rs.roomy.reserve(y, Sp.Lim.most{l, a0}, g, n, r, hp, full, end, pg0, b0, (%es : Ga.Rooted(y, Sp.Lim.most{l, a0}, Nat.sub(hp, _), r, full, end); k0), few0,
        (%es : Sp.Le(Nat.sub(hp, _), Rt.Layout.nursery(y)); used.le(y, fine, q, hp, e, st, ho)), (%Lm.places.of(y, q, e) : Sp.Le(_, r); or))

def sum.fit(+n: Nat, +t: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +te: Sp.Le(t, end)) -> {Nt.Nat.fits(Nat.add(n, t)) == True{} : Bool}:
  Ft.near(Nat.add(n, t), end, c, Rm.room.two(n, t, end, U32.to_nat(Sp.Ask.most()), few, te))

def from.exp(+us: Words(), +st: Nat, +hp: Nat, +n: Nat, +top: Nat, +end: Nat, es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{st}} : May()}, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +te: Sp.Le(top, end), +sh: Sp.Le(st, hp), +he: Sp.Le(hp, end)) ->
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(n, top)}}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{hp}}, Nt.Wds.get(us, 4n))), Some{Nil{}}) == Some{[Nt.Wd.adr{Arg(st, hp, n, top)}]} : Maybe<&2, Words()>}:
  +d = Nat.sub(hp, st)
  +de = K.le.trans(d, hp, end, Sl.sub.le(hp, st, sh), he)
  +p2 = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{hp}, Nt.Wd.adr{st})
  %Equal.sym(May(), Nt.Wds.get(us, 4n), Some{Nt.Wd.adr{st}}, es) : {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(n, top)}}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{hp}}, _)), Some{Nil{}}) == Some{[Nt.Wd.adr{Arg(st, hp, n, top)}]} : Maybe<&2, Words()>}
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(n, top)}}, p2), Nt.Wd.adr{Arg(st, hp, n, top)}, Sl.both(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(n, top)}}, p2, Nt.Wd.adr{Nat.add(n, top)}, Nt.Wd.num{d}, Some{Nt.Wd.adr{Arg(st, hp, n, top)}},
    {==}, O.span(hp, st, sh, Ft.below(d, end, c, de)), O.plus(Nat.add(n, top), d, Ft.near(Nat.add(d, Nat.add(n, top)), end, c, Rm.room.sum(d, n, top, end, U32.to_nat(Sp.Ask.most()), de, few, te)))))

def from.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +us: Words(), +es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : May()}, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve.from()}) == Some{From.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Words(),
  +hp: Nat, +hp0: Nat, +lim0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +top0: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +te: Sp.Le(top, end), +sh: Sp.Le(Lm.Start(q), hp), +he: Sp.Le(hp, end),
  re: Lm.Reach(y, lq, k, Arg(Lm.Start(q), hp, n, top), m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us, fs)) ->
  Kept(y, q, lq, Rs.Pre{hp, top}, n, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, us, From(1n+k, n, m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us, fs)):
  match re:
    case Inl{(+h, (+end1, (+run, (pg1, (gr, (up, le))))))}:
      Inl{(h, (end1, (D.fun.run(From.fun(), k, [Nt.Wd.num{n}], Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us), fs, Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, Nat.add(n, top), full, end1, next}, h, us)}, found, {==},
          (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(n, top)}, (O.plus(top, n, sum.fit(n, top, end, c, few, te)), ([Nt.Wd.adr{Arg(Lm.Start(q), hp, n, top)}], (Nt.Wd.num{0n}, (Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, h, us), (from.exp(us, Lm.Start(q), hp, n, top, end, es, c, few, te, sh, he), (run,
            Inr{({==}, (Nt.Wd.adr{Nat.add(n, top)}, ({==}, (Nt.Wd.adr{top}, ({==}, {==})))))})))))))))), (pg1, (gr, (up, le))))))}
    case Inr{(+h, (+end1, (+run, (_, why))))}:
      Inr{(h, (Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, (D.fun.run(From.fun(), k, [Nt.Wd.num{n}], Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us), fs, Nt.Res.ret{Nt.Wd.none{}, Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, h, us)}, found, {==},
          (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(n, top)}, (O.plus(top, n, sum.fit(n, top, end, c, few, te)), ([Nt.Wd.adr{Arg(Lm.Start(q), hp, n, top)}], (Nt.Wd.none{}, (Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, h, us), (from.exp(us, Lm.Start(q), hp, n, top, end, es, c, few, te, sh, he), (run,
            Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))})))))))))), why)))}

# the nursery with its spare words lies before the old space
def Before(+y: Rt.Layout, +q: R.Places) -> Data:
  Sp.Le(Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))

def from.run(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Words(), +placed: R.Placed(us, q), +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: W.Linked(y, f0, fs), +n: Nat, +few: Lm.Few(lq, n), +m: Words(), p: Rs.Pre, r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, k), +b: Re.Bound(y, lq, g, Rs.Regs.full(r)), +pre: Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), +hi: Sp.Le(Rs.Pre.hp(p), Sp.Regs.end(r))) ->
  Kept(y, q, lq, p, n, m, r, g, us, From(1n+k, n, m, Pre.regs(q, p, r), g, us, fs)):
  (+lold, +lnew) = linked
  match p r pg b pre hi:
    case Rs.Pre{+hp, +top} Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} +pg0 +b0 Tuple{+fn, Tuple{+ho, Tuple{+fo, Tuple{+te, +rt}}}} +he:
      +c = En.cap.of(g, end, ok, pg0)
      +sh = Wr.fit.le(new, Lm.Start(q), hp, fn)
      +ot = Wr.old.le(from, to, old, Lm.Old(q), top, fo)
      from.of(k, y, q, lq, us, get.start(us, q, placed), fs, found.from(y, fs, lnew), n, m, hp, hp0, lim0, from, to, top, top0, full, end, next, g, c, Lm.few.ask(lq, n, few), te, sh, he,
        Lm.ensures.of(y, lq, k, us, f0, fs, Fu.ensure(y, f0, lold), Mj.fine.grow(y, fine), +e => +mm => +rr => +gg => W.lane.run(8n, k, [Nt.Wd.adr{e}], mm, rr, gg, us, q, placed, y, f0, fs, (lold, lnew), {==}),
          Arg(Lm.Start(q), hp, n, top), m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, pg0, ok, Mj.steps.max(g, k, enough), roomy(y, q, lq, g, n, top, hp, full, end, al, few, pg0, b0, rt, fine, sh, ho, ot)))

# outside of a stop, the nursery is before the old space
def nursery.end(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +new: Spots(), +old: Spots(), +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, p: Rs.Pre, +bo: Before(y, q), pre: Pre.is(y, q, lq, new, old, from, to, full, end, p)) -> Sp.Le(Rs.Pre.hp(p), end):
  match p pre:
    case Rs.Pre{+hp, +top} Tuple{_, Tuple{+ho, Tuple{+fo, Tuple{+te, _}}}}:
      K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), end, ho, K.le.trans(Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), end, bo, K.le.trans(Lm.Old(q), top, end, Wr.old.le(from, to, old, Lm.Old(q), top, fo), te)))

# LEMMA RESERVE, from a state between two functions, outside of a stop
def Reserved(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +k: Nat, +n: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +new: Spots(), +old: Spots(), +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rs.Pre, p => Sp.And(Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), Kept(y, q, lq, p, n, m, r, g, us, Reserve(k, n, m, r, g, us, fs))))

def reserved(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Words(), +placed: R.Placed(us, q), +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: W.Linked(y, f0, fs), +n: Nat, +few: Lm.Few(lq, n), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, k), +b: Re.Bound(y, lq, g, Rs.Regs.full(r)), +bo: Before(y, q),
  h: Hp.Ex(Rs.Pre, p => Sp.And(Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), {Reserve(2n+k, n, m, r, g, us, fs) == From(1n+k, n, m, Pre.regs(q, p, r), g, us, fs) : Nt.Res}))) -> Reserved(y, q, lq, 2n+k, n, m, r, g, us, new, old, fs):
  (+p, (+pre, run)) = h
  (p, (pre, (%Equal.sym(Nt.Res, Reserve(2n+k, n, m, r, g, us, fs), From(1n+k, n, m, Pre.regs(q, p, r), g, us, fs), run) : Kept(y, q, lq, p, n, m, r, g, us, _);
    from.run(k, y, fine, q, lq, al, us, placed, f0, fs, linked, n, few, m, p, r, g, new, old, pg, ok, enough, b, pre, nursery.end(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p, bo, pre)))))

def reserve.run(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +wide: Wide(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Words(), +placed: R.Placed(us, q), +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: W.Linked(y, f0, fs), +n: Nat, +few: Lm.Few(lq, n), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, k), +b: Re.Bound(y, lq, g, Rs.Regs.full(r)), +bs: Sp.Lim.bounds(y, lq, r), +bo: Before(y, q), +fit: Lm.Fit(y, q, r, new, old), +so: Sp.Le(Lm.Start(q), Rm.Top(r))) -> Reserved(y, q, lq, 2n+k, n, m, r, g, us, new, old, fs):
  (+lold, +lnew) = linked
  reserved(k, y, fine, q, lq, al, us, placed, f0, fs, (lold, lnew), n, few, m, r, g, new, old, pg, ok, enough, b, bo, pre.of(1n+k, y, fine, q, lq, al, us, placed, fs, found.reserve(y, fs, lnew, wide), n, m, r, g, new, old, fit, so, bs))
