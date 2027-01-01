# After a turn the linker has the new program
# ===========================================
#
# FACT: when the linker has the program of some turns, the next step fits exactly when the fresh program does, and then the
# linker has the program with this turn.

import Base
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cache_homes.bend as Ch
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./fit_order.bend as Fo
import ./fun_edits.bend as Fe
import ./fun_runs.bend as Ru
import ./fun_steps.bend as Fu
import ./made_real.bend as Mr
import ./order.bend as Od
import ./pieces.bend as P
import ./run_count.bend as Rc
import ./stand.bend as St
import ./stand_fine.bend as Sn
import ./stand_pack.bend as Sk
import ./stand_plain.bend as Sl
import ./stand_run.bend as Sr
import ./stand_step.bend as Se
import ./store_ops.bend as So
import ./store_steps.bend as Sp

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

# Orders
# ------

def asks.order(+xs: Fs(), +ys: Fs(), +most: U32, +o: Od.Ord(xs, ys)) -> {Ff.Asks(xs, most) == Ff.Asks(ys, most) : Bool}:
  K.trans3(Bool, Ff.Asks(xs, most), Ff.Fresh(xs, most), Ff.Fresh(ys, most), Ff.Asks(ys, most), Equal.sym(Bool, Ff.Fresh(xs, most), Ff.Asks(xs, most), Ff.fresh.is(xs, most)), Fo.fresh.order(xs, ys, most, o), Ff.fresh.is(ys, most))

def whole.order(+xs: Fs(), +ys: Fs(), +o: Od.Ord(xs, ys)) -> Od.Ord(Ff.Whole(xs), Ff.Whole(ys)):
  %Fo.boot.order(xs, ys, o) : Od.Ord(Ff.Whole(xs), Con{_, Fl.Tail(ys)})
  Od.cons(Fl.Boot(xs), Fl.Tail(xs), Fl.Tail(ys), Fo.tail.order(xs, ys, o))

# the program of the same functions in another order
def stand.order(-l: Ed.Linked, -z: Bool, +start: Fs(), +hs: Rl.Objects(), +xs: Fs(), +ys: Fs(), h: St.Stand<l, z, start, hs, xs>, +o: Od.Ord(xs, ys)) -> St.Stand<l, z, start, hs, ys>:
  match h:
    case St.Stand{+cs, +names, +cl, +count, +os, small, fit, row, tr, reals, thin, head, agree, ord, room, under, e}:
      St.Stand{cs, names, cl, count, os, small, fit, row, tr, reals, thin, head, agree, Od.then(Sa.Funs(cs), Ff.Whole(xs), Ff.Whole(ys), ord, whole.order(xs, ys, o)), room, under,
        (%Fo.top.order(xs, ys, o, 8n) : {Ed.Linked{Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), _, Rl.Plan{start, hs, Rl.Store{names, cl, Sp.Tab(cs), count}}, True{}, Lk.Box{}} == l : Ed.Linked}; e)}

# The program of a pack
# ---------------------

def PackStep(+u: Rl.Update, +ps: Pl.Places, +ls: Lb.Labels, +t: Ed.Bodies.Tree(), +ot: Nat, +empty: Bool, +most: U32) -> St.Out():
  Ed.Step.install(u, ps, ls, t, ot, empty, Lk.Box{}, most)

# a pack that fits has pieces that 32 bits count
def good.if(b: Bool, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +start: Fs(), +hs: Rl.Objects(), +ps: Pl.Places, +ls: Lb.Labels, +bs: Ed.Bodies.Tree(), +ot: Nat, +empty: Bool, +most: U32,
  h: {Ff.Fit(PackStep(Ct.If(~Rl.Update, b, u => Rl.Update{Rl.Plan{start, hs, Rl.Store{names, cl, t, count}}, True{}, Rl.Changes.list(0n, count, js)}, u => Rl.Update.duplicate{}), ps, ls, bs, ot, empty, most)) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def good.fit(d: Dn(), +start: Fs(), +hs: Rl.Objects(), +ps: Pl.Places, +ls: Lb.Labels, +bs: Ed.Bodies.Tree(), +ot: Nat, +empty: Bool, +most: U32, h: {Ff.Fit(PackStep(Rl.Update.of(d, start, hs, True{}, 0n), ps, ls, bs, ot, empty, most)) == True{} : Bool}) ->
  K.P2(Ru.Good(d, Rc.Cnt(d)), {Nt.Nat.fits(Rc.Cnt(d)) == True{} : Bool}):
  match d:
    case Rl.Relocation.duplicate{}:
      K.ff(K.P2(Ru.Good(Rl.Relocation.duplicate{}, 0n), {Nt.Nat.fits(0n) == True{} : Bool}), h)
    case Rl.Relocation{Rl.Store{+names, +cl, +t, +count}, +js}:
      (K.le.refl(count), good.if(Nt.Nat.fits(count), names, cl, t, count, js, start, hs, ps, ls, bs, ot, empty, most, h))

def pack.has(-d: Dn(), +z: Bool, +start: Fs(), +hs: Rl.Objects(), +bs: Fs(), +ps: Pl.Places, +ls: Lb.Labels, +t: Ed.Bodies.Tree(), +ot: Nat, +empty: Bool, +most: U32, h: Fu.Has<d, z, Nil{}, Nm.Trie.empty{}, Ff.Whole(bs)>, +fit: {Nt.Nat.fits(Rc.Cnt(d)) == True{} : Bool}, +named: Sk.Named(d, St.Key(), 0n)) ->
  St.Made<PackStep(Rl.Update.of(d, start, hs, True{}, 0n), ps, ls, t, ot, empty, most), z, start, hs, bs, most, False{}>:
  match h:
    case Fu.Has{+ds, So.St{+names, +cl, +n, +js, +small, +at, +row, +tr, +wj, +pj, +reals, +marks}, +thin, +grow, +ord}:
      +d0 = Fi.Store.at(names, cl, Sp.Tab(ds), n, js)
      +back = Equal.sym(Dn(), d0, d, at)
      +fit0 : {Nt.Nat.fits(n) == True{} : Bool} = (%back : {Nt.Nat.fits(Rc.Cnt(_)) == True{} : Bool}; fit)
      +head : St.First(names) = (%back : Sk.Named(_, St.Key(), 0n); named)
      %at : St.Made<PackStep(Rl.Update.of(_, start, hs, True{}, 0n), ps, ls, t, ot, empty, most), z, start, hs, bs, most, False{}>
      %Equal.sym(Bool, Nt.Nat.fits(n), True{}, fit0) : St.Made<PackStep(Ct.If(~Rl.Update, _, u => Rl.Update{Rl.Plan{start, hs, Rl.Store{names, cl, Sp.Tab(ds), n}}, True{}, Rl.Changes.list(0n, n, js)}, u => Rl.Update.duplicate{}), ps, ls, t, ot, empty, most), z, start, hs, bs, most, False{}>
      St.made.of(True{}, Nil{}, Nm.Trie.empty{}, 0n, Nil{}, Unit{}, {==}, (Unit{}, Unit{}), start, hs, bs, ot, Ed.Places.count(ps), Lb.Labels.others(ls), empty, z, ds, names, cl, n, js, small, row, tr, wj, pj, reals, marks, thin, grow, ord, fit0, head, False{}, Unit{}, most)

# FACT: a pack that fits makes the program of its functions
def pack.stands(+bs: Fs(), +start: Fs(), +hs: Rl.Objects(), +ps: Pl.Places, +ls: Lb.Labels, +t: Ed.Bodies.Tree(), +ot: Nat, +empty: Bool, +most: U32, +fine: Sn.Fine(bs), +h: {Ff.Fit(PackStep(Sk.Update(bs, start, hs), ps, ls, t, ot, empty, most)) == True{} : Bool}) ->
  St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, PackStep(Sk.Update(bs, start, hs), ps, ls, t, ot, empty, most)), True{}, start, hs, bs>:
  +d = Sk.Packed(bs)
  +n = Rc.Cnt(d)
  +real = Sn.fine.real(bs, fine)
  +asks : {Ff.Asks(bs, most) == True{} : Bool} = (%Sk.pack.fits(bs, start, hs, ps, ls, t, ot, empty, most, Mr.real.sized(bs, real), Mr.real.full(bs, real)) : {_ == True{} : Bool}; h)
  +ok = Sn.fits.oks(bs, fine, most, asks)
  +two = good.fit(d, start, hs, ps, ls, t, ot, empty, most, h)
  +good = K.p2.fst(Ru.Good(d, n), {Nt.Nat.fits(n) == True{} : Bool}, two)
  +fit = K.p2.snd(Ru.Good(d, n), {Nt.Nat.fits(n) == True{} : Bool}, two)
  +boot = Fl.Boot(bs)
  St.made.stands(PackStep(Sk.Update(bs, start, hs), ps, ls, t, ot, empty, most), True{}, start, hs, bs, most, False{},
    pack.has(d, True{}, start, hs, bs, ps, ls, t, ot, empty, most, Sk.pack.has(True{}, bs, n, Fl.fits.small(n, fit), Sn.oks.boot(True{}, bs, ok), Sn.oks.tail(True{}, bs, ok), good), fit,
      Sk.news.named(Fl.Tail(bs), Sk.Alone(bs), St.Key(), 0n, Sk.alone.named(bs))), h)

# The step of the linker
# ----------------------

def booted.dup(+top: Nat) -> {Sr.Booted(Rl.Relocation.duplicate{}, top) == Rl.Relocation.duplicate{} : Dn()}:
  +dup : Dn() = Rl.Relocation.duplicate{}
  +xs : Fs() = [Rl.Boot.body(Lk.Box{}, top)]
  +ys : Fs() = [Rl.Boot.body(Lk.Box{}, 8n)]
  %Equal.sym(Dn(), Rl.Relocation.replace(xs, ys, dup), dup, Ru.replace.dup(xs, ys)) : {Ct.If(~Dn(), Nat.is_eq(8n, top), u => dup, u => _) == dup : Dn()}
  Ru.if.dup(Nat.is_eq(8n, top))

def boot.fin(d: Dn(), +start: Fs(), +hs: Rl.Objects(), +count: Nat, +rt: Fs(), +top: Nat) -> {Rl.Update.boot(d, Lk.Box{}, start, hs, count, rt, top) == Rl.Update.finish(Sr.Booted(d, top), Lk.Box{}, start, hs, count, rt) : Rl.Update}:
  match d:
    case Rl.Relocation.duplicate{}:
      %Equal.sym(Dn(), Sr.Booted(Rl.Relocation.duplicate{}, top), Rl.Relocation.duplicate{}, booted.dup(top)) : {Rl.Update.duplicate{} == Rl.Update.finish(_, Lk.Box{}, start, hs, count, rt) : Rl.Update}
      {==}
    case Rl.Relocation{Rl.Store{_, _, _, _}, _}:
      {==}

def step.next(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +os: Lc.Ops(), +st0: Fs(), +hs: Rl.Objects(), +bs0: Fs(), +r: Ed.Runtime, +es: Fe.Es(), +most: U32) ->
  {Ed.Linked.step(St.Linked(cs, names, cl, count, os, st0, hs, bs0), r, es, most) ==
    Sl.Next(Se.End(cs, names, cl, count, Lk.Bodies.top(bs0, 8n), st0, Ed.Runtime.start(r), es), cs, count, os, Lk.Bodies.top(bs0, 8n), Ed.Runtime.start(r), Rl.Objects.edit(es, hs), Ed.Runtime.rt(r), most) : St.Out()}:
  +top = Lk.Bodies.top(bs0, 8n)
  +st1 = Ed.Runtime.start(r)
  +rt = Ed.Runtime.rt(r)
  Equal.cong(Rl.Update, St.Out(), u => Ed.Step.install(u, Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, Lk.Box{}, most),
    Rl.Update.boot(Sr.AfterEdits(es, cs, names, cl, count, st0, st1), Lk.Box{}, st1, Rl.Objects.edit(es, hs), count, rt, top), Rl.Update.finish(Se.End(cs, names, cl, count, top, st0, st1, es), Lk.Box{}, st1, Rl.Objects.edit(es, hs), count, rt),
    boot.fin(Sr.AfterEdits(es, cs, names, cl, count, st0, st1), st1, Rl.Objects.edit(es, hs), count, rt, top))

def not.true(b: Bool, h: {b == True{} : Bool} -> {True{} == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      h({==})
    case False{}:
      {==}

def has.store(-d: Dn(), -z: Bool, -xs: P.Fs(), -m0: R.Names(), -f: Fs(), h: Fu.Has<d, z, xs, m0, f>) -> {Se.Is.dup(d) == False{} : Bool}:
  match h:
    case Fu.Has{+cs, So.St{+names, +cl, +count, +js, _, at, _, _, _, _, _, _}, _, _, _}:
      %at : {Se.Is.dup(_) == False{} : Bool}
      {==}

# the functions of a pack are those of the new program
def pack.order(+hs: Rl.Objects(), +lst: Ch.Reg(), +count: Nat, +rt: Fs(), +st: Fs(), +c: Ch.Cached<hs, lst>) -> Od.Ord(Rl.Objects.pack(hs, count, List.append(&2, Cd.Body, rt, st)), Sr.Prog(lst, rt, st)):
  Ch.pack.flat(hs, lst, count, Od.Cat(rt, st), c)

def if.true(+p: Rl.Update, +q: Rl.Update) -> {Ct.If(~Rl.Update, True{}, u => p, u => q) == p : Rl.Update}:
  {==}

def install.is(+u: Rl.Update, +ps: Pl.Places, +ls: Lb.Labels, +t: Ed.Bodies.Tree(), +ot: Nat, +empty: Bool, +most: U32) -> {Ed.Step.install(u, ps, ls, t, ot, empty, Lk.Box{}, most) == PackStep(u, ps, ls, t, ot, empty, most) : St.Out()}:
  {==}

# FACT: the step of a pack, where q is what the turn makes without one
def packed.step(+xs: Fs(), +start: Fs(), +hs: Rl.Objects(), +q: Rl.Update, +ps: Pl.Places, +ls: Lb.Labels, +t: Ed.Bodies.Tree(), +ot: Nat, +empty: Bool, +most: U32) ->
  {Ed.Step.install(Ct.If(~Rl.Update, True{}, u => Rl.Update.pack(Lk.Box{}, start, hs, xs), u => q), ps, ls, t, ot, empty, Lk.Box{}, most) == PackStep(Sk.Update(xs, start, hs), ps, ls, t, ot, empty, most) : St.Out()}:
  +p = Rl.Update.pack(Lk.Box{}, start, hs, xs)
  %install.is(Sk.Update(xs, start, hs), ps, ls, t, ot, empty, most) : {Ed.Step.install(Ct.If(~Rl.Update, True{}, u => Rl.Update.pack(Lk.Box{}, start, hs, xs), u => q), ps, ls, t, ot, empty, Lk.Box{}, most) == _ : St.Out()}
  Equal.cong(Rl.Update, St.Out(), v => Ed.Step.install(v, ps, ls, t, ot, empty, Lk.Box{}, most), Ct.If(~Rl.Update, True{}, u => Rl.Update.pack(Lk.Box{}, start, hs, xs), u => q), Sk.Update(xs, start, hs),
    Equal.trans(Rl.Update, Ct.If(~Rl.Update, True{}, u => Rl.Update.pack(Lk.Box{}, start, hs, xs), u => q), Rl.Update.pack(Lk.Box{}, start, hs, xs), Sk.Update(xs, start, hs), if.true(Rl.Update.pack(Lk.Box{}, start, hs, xs), q), Sk.update.is(xs, start, hs)))

def fits.case(d: Dn(), c: Bool, +ec: {Sl.Packs(d) == c : Bool}, +cs: R.Cells(), +count: Nat, +os: Lc.Ops(), +top: Nat, +st: Fs(), +hs: Rl.Objects(), +rt: Fs(), +most: U32, +lst: Ch.Reg(), +cached: Ch.Cached<hs, lst>, +fine: Sn.Fine(Sr.Prog(lst, rt, st)),
  plain: {c == False{} : Bool} -> {Ff.Fit(Sl.Next(d, cs, count, os, top, st, hs, rt, most)) == Ff.Asks(Sr.Prog(lst, rt, st), most) : Bool}, stop: {Se.Is.dup(d) == True{} : Bool} -> {Ff.Asks(Sr.Prog(lst, rt, st), most) == False{} : Bool}) ->
  {Ff.Fit(Sl.Next(d, cs, count, os, top, st, hs, rt, most)) == Ff.Asks(Sr.Prog(lst, rt, st), most) : Bool}:
  match d c:
    case Rl.Relocation.duplicate{} True{}:
      Equal.sym(Bool, Ff.Asks(Sr.Prog(lst, rt, st), most), False{}, stop({==}))
    case Rl.Relocation.duplicate{} False{}:
      plain({==})
    case Rl.Relocation{Rl.Store{+names, +cl, +t, +n}, +js} False{}:
      plain({==})
    case Rl.Relocation{Rl.Store{+names, +cl, +t, +n}, +js} True{}:
      +xs = Rl.Objects.pack(hs, n, List.append(&2, Cd.Body, rt, st))
      +o = pack.order(hs, lst, n, rt, st, cached)
      +real = Sn.fine.real(xs, Sn.fine.order(Sr.Prog(lst, rt, st), xs, Od.sym(xs, Sr.Prog(lst, rt, st), o), fine))
      %Equal.sym(Bool, Sl.Packs(Rl.Relocation{Rl.Store{names, cl, t, n}, js}), True{}, ec) :
        {Ff.Fit(Ed.Step.install(Ct.If(~Rl.Update, _, u => Rl.Update.pack(Lk.Box{}, st, hs, xs), u => Rl.Update.of(Rl.Relocation{Rl.Store{names, cl, t, n}, js}, st, hs, False{}, count)), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, Lk.Box{}, most)) == Ff.Asks(Sr.Prog(lst, rt, st), most) : Bool}
      %Equal.sym(St.Out(), Ed.Step.install(Ct.If(~Rl.Update, True{}, u => Rl.Update.pack(Lk.Box{}, st, hs, xs), u => Rl.Update.of(Rl.Relocation{Rl.Store{names, cl, t, n}, js}, st, hs, False{}, count)), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, Lk.Box{}, most), PackStep(Sk.Update(xs, st, hs), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, most), packed.step(xs, st, hs, Rl.Update.of(Rl.Relocation{Rl.Store{names, cl, t, n}, js}, st, hs, False{}, count), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, most)) : {Ff.Fit(_) == Ff.Asks(Sr.Prog(lst, rt, st), most) : Bool}
      Equal.trans(Bool, Ff.Fit(PackStep(Sk.Update(xs, st, hs), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, most)), Ff.Asks(xs, most), Ff.Asks(Sr.Prog(lst, rt, st), most),
        Sk.pack.fits(xs, st, hs, Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, most, Mr.real.sized(xs, real), Mr.real.full(xs, real)), asks.order(xs, Sr.Prog(lst, rt, st), most, o))

def stands.case(d: Dn(), c: Bool, +ec: {Sl.Packs(d) == c : Bool}, +cs: R.Cells(), +count: Nat, +os: Lc.Ops(), +top: Nat, +st: Fs(), +hs: Rl.Objects(), +rt: Fs(), +most: U32, +lst: Ch.Reg(), +cached: Ch.Cached<hs, lst>, +fine: Sn.Fine(Sr.Prog(lst, rt, st)),
  plain: {c == False{} : Bool} -> St.Made<Sl.Next(d, cs, count, os, top, st, hs, rt, most), True{}, st, hs, Sr.Prog(lst, rt, st), most, True{}>, +h: {Ff.Fit(Sl.Next(d, cs, count, os, top, st, hs, rt, most)) == True{} : Bool}) ->
  St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, Sl.Next(d, cs, count, os, top, st, hs, rt, most)), True{}, st, hs, Sr.Prog(lst, rt, st)>:
  match d c:
    case Rl.Relocation.duplicate{} _:
      K.ff(St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, Sl.Next(Rl.Relocation.duplicate{}, cs, count, os, top, st, hs, rt, most)), True{}, st, hs, Sr.Prog(lst, rt, st)>, h)
    case Rl.Relocation{Rl.Store{+names, +cl, +t, +n}, +js} False{}:
      St.made.stands(Sl.Next(Rl.Relocation{Rl.Store{names, cl, t, n}, js}, cs, count, os, top, st, hs, rt, most), True{}, st, hs, Sr.Prog(lst, rt, st), most, True{}, plain({==}), h)
    case Rl.Relocation{Rl.Store{+names, +cl, +t, +n}, +js} True{}:
      +xs = Rl.Objects.pack(hs, n, List.append(&2, Cd.Body, rt, st))
      +o = pack.order(hs, lst, n, rt, st, cached)
      +d0 : Dn() = Rl.Relocation{Rl.Store{names, cl, t, n}, js}
      +back = Equal.sym(Bool, Sl.Packs(d0), True{}, ec)
      +g : {Ff.Fit(PackStep(Sk.Update(xs, st, hs), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, most)) == True{} : Bool} =
        (%packed.step(xs, st, hs, Rl.Update.of(Rl.Relocation{Rl.Store{names, cl, t, n}, js}, st, hs, False{}, count), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, most) : {Ff.Fit(_) == True{} : Bool};
         %ec : {Ff.Fit(Ed.Step.install(Ct.If(~Rl.Update, _, u => Rl.Update.pack(Lk.Box{}, st, hs, xs), u => Rl.Update.of(Rl.Relocation{Rl.Store{names, cl, t, n}, js}, st, hs, False{}, count)), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, Lk.Box{}, most)) == True{} : Bool}; h)
      %back : St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, Ed.Step.install(Ct.If(~Rl.Update, _, u => Rl.Update.pack(Lk.Box{}, st, hs, xs), u => Rl.Update.of(Rl.Relocation{Rl.Store{names, cl, t, n}, js}, st, hs, False{}, count)), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, Lk.Box{}, most)),
        True{}, st, hs, Sr.Prog(lst, rt, st)>
      %Equal.sym(St.Out(), Ed.Step.install(Ct.If(~Rl.Update, True{}, u => Rl.Update.pack(Lk.Box{}, st, hs, xs), u => Rl.Update.of(Rl.Relocation{Rl.Store{names, cl, t, n}, js}, st, hs, False{}, count)), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, Lk.Box{}, most), PackStep(Sk.Update(xs, st, hs), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, most), packed.step(xs, st, hs, Rl.Update.of(Rl.Relocation{Rl.Store{names, cl, t, n}, js}, st, hs, False{}, count), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, most)) : St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, _), True{}, st, hs, Sr.Prog(lst, rt, st)>
      stand.order(Tu.Out.linked(Ed.Linked, Ed.Patch, PackStep(Sk.Update(xs, st, hs), Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, most)), True{}, st, hs, xs, Sr.Prog(lst, rt, st),
        pack.stands(xs, st, hs, Sa.Slots.places(cs), Lc.Run(os), M.Slots(cs), top, False{}, most, Sn.fine.order(Sr.Prog(lst, rt, st), xs, Od.sym(xs, Sr.Prog(lst, rt, st), o), fine), g), o)

def prog.is(+es: Fe.Es(), +g: Ch.Reg(), +rt: Fs(), +st: Fs()) -> {Sr.Prog(G.Reg.edits(Fs(), es, g), rt, st) == Se.New(es, g, rt, st) : Fs()}:
  {==}

# FACT: the next step fits exactly when the fresh program does
def step.fits(-l: Ed.Linked, +r: Ed.Runtime, +es: Fe.Es(), +most: U32, +g: Ch.Reg(), +st0: Fs(), +hs: Rl.Objects(), +cached: Ch.Cached<Rl.Objects.edit(es, hs), G.Reg.edits(Fs(), es, g)>, +given: Se.Given<es, g, Ed.Runtime.rt(r), Ed.Runtime.start(r)>,
  s: St.Stand<l, True{}, st0, hs, Sr.Prog(g, Ed.Runtime.rt(r), st0)>) -> {Ff.Fit(Ed.Linked.step(l, r, es, most)) == Ff.Asks(Se.New(es, g, Ed.Runtime.rt(r), Ed.Runtime.start(r)), most) : Bool}:
  match s:
    case St.Stand{+cs, +names, +cl, +count, +os, +small, _, +row, +tr, +reals, +thin, _, +agree, +ord, +room, _, e}:
      +rt = Ed.Runtime.rt(r)
      +st1 = Ed.Runtime.start(r)
      +bs0 = Sr.Prog(g, rt, st0)
      +top = Lk.Bodies.top(bs0, 8n)
      +bs = Se.New(es, g, rt, st1)
      +lst = G.Reg.edits(Fs(), es, g)
      +hs1 = Rl.Objects.edit(es, hs)
      +d = Se.End(cs, names, cl, count, top, st0, st1, es)
      +fine = Se.ready.fine(es, g, rt, st1, given)
      %e : {Ff.Fit(Ed.Linked.step(_, r, es, most)) == Ff.Asks(bs, most) : Bool}
      %Equal.sym(St.Out(), Ed.Linked.step(St.Linked(cs, names, cl, count, os, st0, hs, bs0), r, es, most), Sl.Next(d, cs, count, os, top, st1, hs1, rt, most), step.next(cs, names, cl, count, os, st0, hs, bs0, r, es, most)) : {Ff.Fit(_) == Ff.Asks(bs, most) : Bool}
      %prog.is(es, g, rt, st1) : {Ff.Fit(Sl.Next(d, cs, count, os, top, st1, hs1, rt, most)) == Ff.Asks(_, most) : Bool}
      fits.case(d, Sl.Packs(d), {==}, cs, count, os, top, st1, hs1, rt, most, lst, cached, fine,
        c => (%Equal.sym(Fs(), Sr.Prog(lst, rt, st1), bs, prog.is(es, g, rt, st1)) : {Ff.Fit(Sl.Next(d, cs, count, os, top, st1, hs1, rt, most)) == Ff.Asks(_, most) : Bool}; St.made.fits(Sl.Next(d, cs, count, os, top, st1, hs1, rt, most), False{}, st1, hs1, bs, most, Se.plain(False{}, cs, names, cl, count, small, row, tr, reals, thin, top, g, rt, st0, st1, es, ord, room, given, os, agree, hs1, most, Sn.free.oks(bs, fine), c))),
        a => (%Equal.sym(Fs(), Sr.Prog(lst, rt, st1), bs, prog.is(es, g, rt, st1)) : {Ff.Asks(_, most) == False{} : Bool}; not.true(Ff.Asks(bs, most), b => K.sym_trans(Bool, Se.Is.dup(d), True{}, False{}, a, has.store(d, False{}, R.Frags(cs), Sa.Names.of(cs), Ff.Whole(bs), Se.fits.has(cs, names, cl, count, small, row, tr, reals, thin, top, g, rt, st0, st1, es, ord, room, given, most, b))))))

def stands.if(-l: Ed.Linked, +r: Ed.Runtime, +es: Fe.Es(), +most: U32, +g: Ch.Reg(), +st0: Fs(), +hs: Rl.Objects(), +cached: Ch.Cached<Rl.Objects.edit(es, hs), G.Reg.edits(Fs(), es, g)>, +given: Se.Given<es, g, Ed.Runtime.rt(r), Ed.Runtime.start(r)>,
  s: St.Stand<l, True{}, st0, hs, Sr.Prog(g, Ed.Runtime.rt(r), st0)>, +h: {Ff.Fit(Ed.Linked.step(l, r, es, most)) == True{} : Bool}, +asks: {Ff.Asks(Se.New(es, g, Ed.Runtime.rt(r), Ed.Runtime.start(r)), most) == True{} : Bool}) ->
  St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, Ed.Linked.step(l, r, es, most)), True{}, Ed.Runtime.start(r), Rl.Objects.edit(es, hs), Se.New(es, g, Ed.Runtime.rt(r), Ed.Runtime.start(r))>:
  match s:
    case St.Stand{+cs, +names, +cl, +count, +os, +small, _, +row, +tr, +reals, +thin, _, +agree, +ord, +room, _, +e}:
      +rt = Ed.Runtime.rt(r)
      +st1 = Ed.Runtime.start(r)
      +bs0 = Sr.Prog(g, rt, st0)
      +top = Lk.Bodies.top(bs0, 8n)
      +bs = Se.New(es, g, rt, st1)
      +lst = G.Reg.edits(Fs(), es, g)
      +hs1 = Rl.Objects.edit(es, hs)
      +d = Se.End(cs, names, cl, count, top, st0, st1, es)
      +fine = Se.ready.fine(es, g, rt, st1, given)
      +l0 = St.Linked(cs, names, cl, count, os, st0, hs, bs0)
      +ei = step.next(cs, names, cl, count, os, st0, hs, bs0, r, es, most)
      %e : St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, Ed.Linked.step(_, r, es, most)), True{}, st1, hs1, bs>
      %Equal.sym(St.Out(), Ed.Linked.step(l0, r, es, most), Sl.Next(d, cs, count, os, top, st1, hs1, rt, most), ei) : St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, _), True{}, st1, hs1, bs>
      stands.case(d, Sl.Packs(d), {==}, cs, count, os, top, st1, hs1, rt, most, lst, cached, fine,
        c => Se.plain(True{}, cs, names, cl, count, small, row, tr, reals, thin, top, g, rt, st0, st1, es, ord, room, given, os, agree, hs1, most, Sn.fits.oks(bs, fine, most, asks), c),
        (%ei : {Ff.Fit(_) == True{} : Bool}; (%Equal.sym(Ed.Linked, l0, l, e) : {Ff.Fit(Ed.Linked.step(_, r, es, most)) == True{} : Bool}; h)))

# FACT: and when it fits, the linker has the new program
def step.stands(-l: Ed.Linked, +r: Ed.Runtime, +es: Fe.Es(), +most: U32, +g: Ch.Reg(), +st0: Fs(), +hs: Rl.Objects(), +cached: Ch.Cached<Rl.Objects.edit(es, hs), G.Reg.edits(Fs(), es, g)>, +given: Se.Given<es, g, Ed.Runtime.rt(r), Ed.Runtime.start(r)>,
  +s: St.Stand<l, True{}, st0, hs, Sr.Prog(g, Ed.Runtime.rt(r), st0)>, +h: {Ff.Fit(Ed.Linked.step(l, r, es, most)) == True{} : Bool}) ->
  St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, Ed.Linked.step(l, r, es, most)), True{}, Ed.Runtime.start(r), Rl.Objects.edit(es, hs), Se.New(es, g, Ed.Runtime.rt(r), Ed.Runtime.start(r))>:
  stands.if(l, r, es, most, g, st0, hs, cached, given, s, h, (%step.fits(l, r, es, most, g, st0, hs, cached, given, s) : {_ == True{} : Bool}; h))
