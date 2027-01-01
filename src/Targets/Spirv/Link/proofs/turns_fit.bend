# LAW: a step fits exactly when the fresh program does (S6)
# =========================================================
#
# It holds after any turns that all fit. The edits of a fresh walk may come in any order.

import Base
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/spec.bend as Sp
import ../../../../Incremental/Engine/spirv.bend as Es
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Build/impl.bend as C
import ../../tuning.bend as Tune
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./border.bend as Bo
import ./cache_homes.bend as Ch
import ./first_fits.bend as Ff
import ./first_order.bend as Fd
import ./fun_edits.bend as Fe
import ./fun_homes.bend as Fh
import ./made_real.bend as Mr
import ./made_short.bend as Ms
import ./order.bend as Od
import ./run_ahead.bend as Ra
import ./stand.bend as St
import ./stand_fine.bend as Sn
import ./stand_pack.bend as Sk
import ./stand_run.bend as Sr
import ./stand_step.bend as Se
import ./stand_turn.bend as Sv
import ./first_row.bend as Fi
import ./cells_row.bend as R
import ./body_size.bend as B
import ./first_link.bend as Fl

def Fs() -> Data:
  Od.Fns()

# What a turn says
# ----------------

def RunOf(+t: Bo.Turn()) -> Ed.Runtime:
  Tu.Turn.runtime(Ed.Runtime, Fs(), t)

def EditsOf(+t: Bo.Turn()) -> Fe.Es():
  Tu.Turn.edits(Ed.Runtime, Fs(), t)

def Homes(us: Bo.Turns()) -> Ch.Reg():
  Tu.Turns.homes(Ed.Runtime, Fs(), us)

# the runtime of all turns
def Rt(+o: Bd.Own) -> Fs():
  C.Obj.of(Bd.Own.funs(~Tune.layout(), o))

def makes.homed(es: Fe.Es(), m: Tu.Makes(~Fs(), ~C.Obj.of, es)) -> Ra.EsHomed(es):
  match es m:
    case Nil{} _:
      Unit{}
    case Con{Be.Edit{+i, _, +p}, +rest} Tuple{a, more}:
      (Fh.may.in(p, i, a), makes.homed(rest, more))

def edits.homed(es: Fe.Es(), +g: Ch.Reg(), -old: Ch.Reg(), f: Tu.Fair(Fs(), es, old), m: Ra.EsHomed(es), h: Fh.Homed(g)) -> Fh.Homed(G.Reg.edits(Fs(), es, g)):
  match es f m:
    case Nil{} _ _:
      h
    case Con{Be.Edit{+i, _, +p}, +rest} Tuple{d, Tuple{_, Tuple{_, more}}} Tuple{a, others}:
      edits.homed(rest, G.Reg.put(Fs(), g, i, p), old, more, others, Fh.put.homed(p, g, i, d, a, h))

# what holds of the homes of turns that were asked
def Known(+g: Ch.Reg()) -> Data:
  K.P2(G.Is(Fs(), g), K.P2(Fh.Homed(g), Sn.Fine(Ch.Flat(g))))

def known.next(+es: Fe.Es(), +g: Ch.Reg(), +fair: Tu.Fair(Fs(), es, g), +m: Tu.Makes(~Fs(), ~C.Obj.of, es), k: Known(g)) -> Known(G.Reg.edits(Fs(), es, g)):
  match k:
    case Tuple{ig, Tuple{h, f}}:
      (G.edits.is(Fs(), es, g, ig), (edits.homed(es, g, g, fair, makes.homed(es, m), h), Sn.edits.fine(es, g, Sn.makes.fine(es, m), f)))

# the runtime r has the start of its turn
def Owns(+o: Bd.Own, +r: Ed.Runtime) -> Data:
  Sigma<&2, &2, List<&2, Nt.Fun>, fs => Sigma<&2, &2, {r == Ed.Runtime.with(Bo.Own(o), fs) : Ed.Runtime}, _ => {Nt.Fun.are_of(fs, Nt.Home.rt{}, Sp.Prog.start()) == True{} : Bool}>>

def owns.with(+o: Bd.Own, +r: Ed.Runtime, h: Owns(o, r)) -> Ms.Owned(r, o):
  match h:
    case Tuple{+fs, Tuple{e, _}}:
      (fs, e)

def start.in(+o: Bd.Own, +r: Ed.Runtime, h: Owns(o, r)) -> Fh.In(Nt.Home.rt{}, Ed.Runtime.start(r)):
  match h:
    case Tuple{+fs, Tuple{e, a}}:
      %Equal.sym(Ed.Runtime, r, Ed.Runtime.with(Bo.Own(o), fs), e) : Fh.In(Nt.Home.rt{}, Ed.Runtime.start(_))
      Fh.funs.in(fs, Nt.Home.rt{}, Sp.Prog.start(), a)

def ground.fine(+o: Bd.Own, +r: Ed.Runtime, +h: Owns(o, r)) -> Sn.Fine(Od.Cat(Ed.Runtime.rt(r), Ed.Runtime.start(r))):
  +w = owns.with(o, r, h)
  Sn.fine.cat(Ed.Runtime.rt(r), Ed.Runtime.start(r),
    (%Equal.sym(Fs(), Ed.Runtime.rt(r), Rt(o), Ms.rt.of(o, r, w)) : Sn.Fine(_); Sn.fine.of(Rt(o), Mr.funs.real(Bd.Own.funs(~Tune.layout(), o), Nil{}, Unit{}), Ms.rt.short(o))),
    Sn.fine.of(Ed.Runtime.start(r), Ms.start.real(o, r, w), Ms.start.short(o, r, w)))

def given.at(+o: Bd.Own, +r: Ed.Runtime, +es: Fe.Es(), +g: Ch.Reg(), a: K.P2(Tu.Fair(Fs(), es, g), K.P2(Tu.Makes(~Fs(), ~C.Obj.of, es), Owns(o, r))), k: Known(g)) -> Se.Given<es, g, Ed.Runtime.rt(r), Ed.Runtime.start(r)>:
  match a k:
    case Tuple{fair, Tuple{+m, +w}} Tuple{ig, Tuple{homed, fine}}:
      Se.Given{ig, fair, homed, makes.homed(es, m), start.in(o, r, w), Sn.makes.fine(es, m), fine, ground.fine(o, r, w)}

# all that a turn promises, in the words of the step
def given.of(+o: Bd.Own, t: Bo.Turn(), +us: Bo.Turns(), a: Bo.Asked(t, us, Bo.Own(o)), k: Known(Homes(us))) -> Se.Given<EditsOf(t), Homes(us), Ed.Runtime.rt(RunOf(t)), Ed.Runtime.start(RunOf(t))>:
  match t:
    case Tu.Turn{+r, +es, _, _}:
      given.at(o, r, es, Homes(us), a, k)

def rt.is(+o: Bd.Own, t: Bo.Turn(), +us: Bo.Turns(), a: Bo.Asked(t, us, Bo.Own(o))) -> {Ed.Runtime.rt(RunOf(t)) == Rt(o) : Fs()}:
  match t a:
    case Tu.Turn{+r, +es, _, _} Tuple{_, Tuple{_, w}}:
      Ms.rt.of(o, r, owns.with(o, r, w))

def known.turn(+t: Bo.Turn(), +us: Bo.Turns(), +o: Bd.Own, a: Bo.Asked(t, us, Bo.Own(o)), k: Known(Homes(us))) -> Known(Homes(Con{t, us})):
  match a:
    case Tuple{fair, Tuple{m, _}}:
      known.next(EditsOf(t), Homes(us), fair, m, k)

def known.all(us: Bo.Turns(), +o: Bd.Own, h: Bo.Right(us, Bo.Own(o))) -> Known(Homes(us)):
  match us h:
    case Nil{} _:
      (Unit{}, (Unit{}, Unit{}))
    case Con{+t, +rest} Tuple{a, Tuple{_, more}}:
      known.turn(t, rest, o, a, known.all(rest, o, more))

# The program after some turns
# ----------------------------

def Was(us: Bo.Turns(), +o: Bd.Own) -> Ed.Linked:
  Tu.Turns.linked(~Ed.Runtime, ~Fs(), ~Ed.Linked, ~Ed.Patch, ~Bo.Link.none, ~Es.Link.step, us, Bo.Own(o))

def Last(us: Bo.Turns(), +start: Fs()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+t, _}:
      {start == Ed.Runtime.start(RunOf(t)) : Fs()}

# the linker has the program of the turns us, with the start of the last one
type Past<-us: Bo.Turns(), -o: Bd.Own> is Data:
  Past{start: Fs(), hs: Rl.Objects(), cached: Ch.Cached<hs, Homes(us)>, last: Last(us, start), stand: St.Stand<Was(us, o), True{}, start, hs, Sr.Prog(Homes(us), Rt(o), start)>}

def step.is(t: Bo.Turn(), +us: Bo.Turns(), +o: Bd.Own) -> {Bo.Out(t, us, Bo.Own(o)) == Ed.Linked.step(Was(us, o), RunOf(t), EditsOf(t), C.Locals.few()) : St.Out()}:
  match t:
    case Tu.Turn{_, _, _, _}:
      {==}

def fair.of(+t: Bo.Turn(), +us: Bo.Turns(), +o: Bd.Own, a: Bo.Asked(t, us, Bo.Own(o))) -> Tu.Fair(Fs(), EditsOf(t), Homes(us)):
  match a:
    case Tuple{fair, _}:
      fair

# the program of the turn t after us
def NewOf(+t: Bo.Turn(), +us: Bo.Turns()) -> Fs():
  Sr.Prog(Homes(Con{t, us}), Ed.Runtime.rt(RunOf(t)), Ed.Runtime.start(RunOf(t)))

# The first turn
# --------------

def First(+r: Ed.Runtime, +es: Fe.Es()) -> Fs():
  Rl.Objects.first(es, List.append(&2, Cd.Body, Ed.Runtime.rt(r), Ed.Runtime.start(r)))

def Hs1(+es: Fe.Es()) -> Rl.Objects():
  Rl.Objects.edit(es, Hm.Homes.none(Fs()))

def first.packs(+u: Rl.Update, +most: U32) -> {Fl.First(u, most) == Sv.PackStep(u, Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, 8n, True{}, most) : St.Out()}:
  {==}

def first.is(+r: Ed.Runtime, +es: Fe.Es(), +most: U32) ->
  {Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, most) == Sv.PackStep(Sk.Update(First(r, es), Ed.Runtime.start(r), Hs1(es)), Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, 8n, True{}, most) : St.Out()}:
  +xs = First(r, es)
  +u0 = Rl.Update.of(Rl.Relocation.news(Fl.Tail(xs), Fi.Boot.write(Fl.Boot(xs), Bool.pick(Nat, Nat.is_le(Rl.Bodies.width(Fl.Tail(xs), Nat.add(5n, B.Boot.most())), U32.to_nat(Lk.Box.limit(Lk.Box{}))), B.Boot.most(), R.Size(Fl.Boot(xs))))), Ed.Runtime.start(r), Hs1(es), True{}, 0n)
  +u1 = Sk.Update(xs, Ed.Runtime.start(r), Hs1(es))
  K.trans3(St.Out(), Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, most), Fl.First(u0, most), Fl.First(u1, most), Sv.PackStep(u1, Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, 8n, True{}, most),
    Fl.first.step(r, es, most, xs, Hs1(es), {==}, {==}), Equal.cong(Rl.Update, St.Out(), u => Fl.First(u, most), u0, u1, Sk.update.open(xs, Ed.Runtime.start(r), Hs1(es))), first.packs(u1, most))

def first.order(+r: Ed.Runtime, +es: Fe.Es(), +fair: Tu.Fair(Fs(), es, Nil{})) -> Od.Ord(First(r, es), Sr.Prog(G.Reg.edits(Fs(), es, Nil{}), Ed.Runtime.rt(r), Ed.Runtime.start(r))):
  Fd.first.flat(es, Nil{}, Od.Cat(Ed.Runtime.rt(r), Ed.Runtime.start(r)), Nil{}, Unit{}, fair, Fd.new.none(es))

def first.stands(+r: Ed.Runtime, +es: Fe.Es(), +most: U32, +fair: Tu.Fair(Fs(), es, Nil{}), +fine: Sn.Fine(Sr.Prog(G.Reg.edits(Fs(), es, Nil{}), Ed.Runtime.rt(r), Ed.Runtime.start(r))), +h: {Ff.Fit(Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, most)) == True{} : Bool}) ->
  St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, most)), True{}, Ed.Runtime.start(r), Hs1(es), Sr.Prog(G.Reg.edits(Fs(), es, Nil{}), Ed.Runtime.rt(r), Ed.Runtime.start(r))>:
  +xs = First(r, es)
  +ys = Sr.Prog(G.Reg.edits(Fs(), es, Nil{}), Ed.Runtime.rt(r), Ed.Runtime.start(r))
  +o = first.order(r, es, fair)
  +out = Sv.PackStep(Sk.Update(xs, Ed.Runtime.start(r), Hs1(es)), Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, 8n, True{}, most)
  +e = first.is(r, es, most)
  %Equal.sym(St.Out(), Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, most), out, e) : St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, _), True{}, Ed.Runtime.start(r), Hs1(es), ys>
  Sv.stand.order(Tu.Out.linked(Ed.Linked, Ed.Patch, out), True{}, Ed.Runtime.start(r), Hs1(es), xs, ys,
    Sv.pack.stands(xs, Ed.Runtime.start(r), Hs1(es), Pl.Places.none(), Lb.Labels.none(), Bt.MonTree.none{}, 8n, True{}, most, Sn.fine.order(ys, xs, Od.sym(xs, ys, o), fine), (%e : {Ff.Fit(_) == True{} : Bool}; h)), o)

# All turns
# ---------

def was.none(+o: Bd.Own) -> {Was(Nil{}, o) == Ed.Linked.empty(Lk.Box{}) : Ed.Linked}:
  {==}

def past.first(+t: Bo.Turn(), +o: Bd.Own, +a: Bo.Asked(t, Nil{}, Bo.Own(o)), +h: {Ff.Fit(Bo.Out(t, Nil{}, Bo.Own(o))) == True{} : Bool}) -> Past<[t], o>:
  +r = RunOf(t)
  +es = EditsOf(t)
  +given = given.of(o, t, Nil{}, a, (Unit{}, (Unit{}, Unit{})))
  +fair = fair.of(t, Nil{}, o, a)
  +s0 = Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, C.Locals.few())
  +e : {Bo.Out(t, Nil{}, Bo.Own(o)) == Ed.Linked.step(Ed.Linked.empty(Lk.Box{}), r, es, C.Locals.few()) : St.Out()} =
    (%was.none(o) : {Bo.Out(t, Nil{}, Bo.Own(o)) == Ed.Linked.step(_, r, es, C.Locals.few()) : St.Out()}; step.is(t, Nil{}, o))
  Past{Ed.Runtime.start(r), Hs1(es), Ch.cached.edits(es, Hm.Homes.none(Fs()), Nil{}, Nil{}, Ch.Cached.none{{==}, {==}}, fair), {==},
    (%Equal.sym(St.Out(), Bo.Out(t, Nil{}, Bo.Own(o)), s0, e) : St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, _), True{}, Ed.Runtime.start(r), Hs1(es), Sr.Prog(Homes([t]), Rt(o), Ed.Runtime.start(r))>;
      %rt.is(o, t, Nil{}, a) : St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, s0), True{}, Ed.Runtime.start(r), Hs1(es), Sr.Prog(Homes([t]), _, Ed.Runtime.start(r))>;
      first.stands(r, es, C.Locals.few(), fair, Se.ready.fine(es, Nil{}, Ed.Runtime.rt(r), Ed.Runtime.start(r), given), (%e : {Ff.Fit(_) == True{} : Bool}; h)))}

def past.stand(+us: Bo.Turns(), +o: Bd.Own, +st0: Fs(), +hs: Rl.Objects(), +rt: Fs(), +er: {rt == Rt(o) : Fs()}, s: St.Stand<Was(us, o), True{}, st0, hs, Sr.Prog(Homes(us), Rt(o), st0)>) -> St.Stand<Was(us, o), True{}, st0, hs, Sr.Prog(Homes(us), rt, st0)>:
  %Equal.sym(Fs(), rt, Rt(o), er) : St.Stand<Was(us, o), True{}, st0, hs, Sr.Prog(Homes(us), _, st0)>
  s

def past.next(+t: Bo.Turn(), +us: Bo.Turns(), +o: Bd.Own, +a: Bo.Asked(t, us, Bo.Own(o)), +k: Known(Homes(us)), p: Past<us, o>, +h: {Ff.Fit(Bo.Out(t, us, Bo.Own(o))) == True{} : Bool}) -> Past<Con{t, us}, o>:
  match p:
    case Past{+st0, +hs, +cached, _, +stand}:
      +r = RunOf(t)
      +es = EditsOf(t)
      +er = rt.is(o, t, us, a)
      +e = step.is(t, us, o)
      +s0 = Ed.Linked.step(Was(us, o), r, es, C.Locals.few())
      +new = Ch.cached.edits(es, hs, Homes(us), Homes(us), cached, fair.of(t, us, o, a))
      Past{Ed.Runtime.start(r), Rl.Objects.edit(es, hs), new, {==},
        (%Equal.sym(St.Out(), Bo.Out(t, us, Bo.Own(o)), s0, e) : St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, _), True{}, Ed.Runtime.start(r), Rl.Objects.edit(es, hs), Sr.Prog(Homes(Con{t, us}), Rt(o), Ed.Runtime.start(r))>;
          %er : St.Stand<Tu.Out.linked(Ed.Linked, Ed.Patch, s0), True{}, Ed.Runtime.start(r), Rl.Objects.edit(es, hs), Sr.Prog(Homes(Con{t, us}), _, Ed.Runtime.start(r))>;
          Sv.step.stands(Was(us, o), r, es, C.Locals.few(), Homes(us), st0, hs, new, given.of(o, t, us, a, k), past.stand(us, o, st0, hs, Ed.Runtime.rt(r), er, stand), (%e : {Ff.Fit(_) == True{} : Bool}; h)))}

# FACT: after turns that are right the linker has their program
def past.all(us: Bo.Turns(), +t: Bo.Turn(), +o: Bd.Own, h: Bo.Right(Con{t, us}, Bo.Own(o))) -> Past<Con{t, us}, o>:
  match us h:
    case Nil{} Tuple{a, Tuple{f, _}}:
      past.first(t, o, a, f)
    case Con{+u, +rest} Tuple{a, Tuple{f, +more}}:
      past.next(t, Con{u, rest}, o, a, known.all(Con{u, rest}, o, more), past.all(rest, u, o, more), f)

# the fresh program has the functions of the turns
def fresh.order(+t: Bo.Turn(), +us: Bo.Turns(), +fe: Fe.Es(), f: Bo.Fresh(fe, Con{t, us})) -> Od.Ord(Bo.Bodies(fe, RunOf(t)), NewOf(t, us)):
  match f:
    case Tuple{+fair, e}:
      %e : Od.Ord(Bo.Bodies(fe, RunOf(t)), Od.Cat(Ch.Flat(_), Od.Cat(Ed.Runtime.rt(RunOf(t)), Ed.Runtime.start(RunOf(t)))))
      first.order(RunOf(t), fe, fair)

def new.is(+t: Bo.Turn(), +us: Bo.Turns()) -> {Se.New(EditsOf(t), Homes(us), Ed.Runtime.rt(RunOf(t)), Ed.Runtime.start(RunOf(t))) == NewOf(t, us) : Fs()}:
  {==}

def next.fits(+t: Bo.Turn(), +us: Bo.Turns(), +o: Bd.Own, +a: Bo.Asked(t, us, Bo.Own(o)), +k: Known(Homes(us)), p: Past<us, o>, +bs: Fs(), +ord: Od.Ord(bs, NewOf(t, us))) -> {Ff.Fit(Bo.Out(t, us, Bo.Own(o))) == Ff.Fresh(bs, C.Locals.few()) : Bool}:
  match p:
    case Past{+st0, +hs, +cached, _, +stand}:
      +r = RunOf(t)
      +es = EditsOf(t)
      +most = C.Locals.few()
      +er = rt.is(o, t, us, a)
      +s0 = Ed.Linked.step(Was(us, o), r, es, most)
      %Equal.sym(St.Out(), Bo.Out(t, us, Bo.Own(o)), s0, step.is(t, us, o)) : {Ff.Fit(_) == Ff.Fresh(bs, most) : Bool}
      %Equal.sym(Bool, Ff.Fresh(bs, most), Ff.Asks(bs, most), Ff.fresh.is(bs, most)) : {Ff.Fit(s0) == _ : Bool}
      Equal.trans(Bool, Ff.Fit(s0), Ff.Asks(NewOf(t, us), most), Ff.Asks(bs, most),
        (%new.is(t, us) : {Ff.Fit(s0) == Ff.Asks(_, most) : Bool}; Sv.step.fits(Was(us, o), r, es, most, Homes(us), st0, hs, Ch.cached.edits(es, hs, Homes(us), Homes(us), cached, fair.of(t, us, o, a)), given.of(o, t, us, a, k), past.stand(us, o, st0, hs, Ed.Runtime.rt(r), er, stand))),
        Sv.asks.order(NewOf(t, us), bs, most, Od.sym(bs, NewOf(t, us), ord)))

# LAW: S6. A step fits exactly when the fresh program does
def turns.fit(+o: Bd.Own, +t: Bo.Turn(), us: Bo.Turns(), +fe: Fe.Es(), +h: Bo.Right(us, Bo.Own(o)), +a: Bo.Asked(t, us, Bo.Own(o)), +f: Bo.Fresh(fe, Con{t, us})) ->
  {Tu.Out.fits(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))) ==
    Maybe.is_some(&2, List<&2, Word(8n)>, C.Bodies.bytes.of(Lk.Box{}, Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, Fs(), t)), C.Locals.few())) : Bool}:
  match us:
    case Nil{}:
      Fd.one.fits(o, t, fe, a, f)
    case Con{+u, +rest}:
      +us0 : Bo.Turns() = Con{u, rest}
      next.fits(t, us0, o, a, known.all(us0, o, h), past.all(rest, u, o, h), Bo.Bodies(fe, RunOf(t)), fresh.order(t, us0, fe, f))
