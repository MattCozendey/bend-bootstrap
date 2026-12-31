# LAW: after turns that all fit, a host has the relocated fresh program (S7)
# ==========================================================================
#
# It holds whatever the host had before the first turn.

import Base
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/backend.bend as Be
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/turns.bend as Tu
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../host.bend as Ho
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ../relocation.bend as Re
import ../spec.bend as Spc
import ./border.bend as Bo
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./clean.bend as Cn
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./fun_edits.bend as Fe
import ./label_listed.bend as La
import ./order.bend as Od
import ./patches.bend as Pa
import ./stand.bend as St
import ./stand_fit.bend as Sf
import ./stand_moved.bend as Sm
import ./stand_run.bend as Sr
import ./stand_turn.bend as Sv
import ./trail.bend as Tr
import ./turns_fit.bend as Tf

def Fs() -> Data:
  Od.Fns()

# Labels and calls of a program
# -----------------------------

def Acc(l: Ed.Linked) -> Data:
  match l:
    case Ed.Linked{+q, +r, +u, _, _, _, _}:
      Cn.Accounted(Ed.Places.count(q), 0n, u, r)

def res.go(n: Nat, +i: Nat, +cs: R.Cells(), +count: Nat, +g: Sa.Good(cs, count)) -> Cn.Resolved(n, i, M.Slots(cs), Sa.Slots.places(cs)):
  match n:
    case 0n:
      Unit{}
    case 1n+m:
      (Sf.slot.lack(cs, count, g, i), res.go(m, 1n+i, cs, count, g))

def Res(l: Ed.Linked) -> Data:
  match l:
    case Ed.Linked{+q, _, +u, _, _, _, _}:
      Cn.Resolved(Ed.Places.count(q), 0n, u, q)

def stand.res(-l: Ed.Linked, -z: Bool, -start: Fs(), -hs: Rl.Objects(), +bs: Fs(), s: St.Stand<l, z, start, hs, bs>) -> Res(l):
  match s:
    case St.Stand{+cs, +names, +cl, +count, _, +small, _, +row, +tr, +reals, _, +head, _, +ord, _, _, e}:
      %e : Res(_)
      res.go(Ed.Places.count(Sa.Slots.places(cs)), 0n, cs, count, St.good.of(cs, names, cl, count, small, row, tr, reals, head, bs, ord))

def stand.acc(-l: Ed.Linked, -z: Bool, -start: Fs(), -hs: Rl.Objects(), +bs: Fs(), s: St.Stand<l, z, start, hs, bs>) -> Acc(l):
  match s:
    case St.Stand{+cs, +names, +cl, +count, +os, +small, _, +row, +tr, +reals, _, +head, +agree, +ord, _, _, e}:
      +g = St.good.of(cs, names, cl, count, small, row, tr, reals, head, bs, ord)
      %e : Acc(_)
      %Equal.sym(Nat, Ed.Places.count(Sa.Slots.places(cs)), R.Len(R.Frags(cs)), M.slots.count(cs)) : Cn.Accounted(_, 0n, M.Slots(cs), Lc.Run(os))
      La.accounted(R.Frags(cs), Sa.Names.of(cs), os, count, small, M.good.fit(cs, count, g), agree)

# The host
# --------

# the host h has the program l
def Synced(+h: Ho.Host, l: Ed.Linked) -> Data:
  match l:
    case Ed.Linked{+q, +r, +u, +top, _, _, +b}:
      Pa.Applied(h, b, top, q, u, r)

def out.synced(-h: Ho.Host, out: St.Out(), o: Pa.Outcome(h, out), fit: {Ff.Fit(out) == True{} : Bool}, a: Acc(Tu.Out.linked(Ed.Linked, Ed.Patch, out))) -> Synced(Ho.Host.applies(Tu.Out.patches(Ed.Linked, Ed.Patch, out), h), Tu.Out.linked(Ed.Linked, Ed.Patch, out)):
  match out:
    case Be.LinkOut{+ps, Ed.Linked{+q, +r, +u, +top, _, _, +b}, _, True{}}:
      o(a)
    case Be.LinkOut{+ps, Ed.Linked{+q, +r, +u, +top, +plan, +on, +b}, +odd, False{}}:
      K.ff(Synced(Ho.Host.applies(ps, h), Ed.Linked{q, r, u, top, plan, on, b}), fit)

def Active(l: Ed.Linked) -> Data:
  match l:
    case Ed.Linked{_, _, _, _, _, on, _}:
      {on == True{} : Bool}

def stand.active(-l: Ed.Linked, -z: Bool, -start: Fs(), -hs: Rl.Objects(), -bs: Fs(), s: St.Stand<l, z, start, hs, bs>) -> Active(l):
  match s:
    case St.Stand{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e}:
      %e : Active(_)
      {==}

def before.of(-h: Ho.Host, l: Ed.Linked, s: Synced(h, l), on: Active(l), a: Acc(l), r: Res(l)) -> Pa.Before(h, l):
  match l s:
    case Ed.Linked{+q, +ls, +u, +top, _, +c, +b} Tuple{idx, Tuple{y, _}}:
      %Equal.sym(Bool, c, True{}, on) : K.P2(Tr.Indexed(q), Pa.Ready(Bool.not(_), h, b, top, q, u, ls))
      (idx, (y, (r, a)))

# FACT: after turns that are right the host has the program of the linker
def next.synced(+t: Bo.Turn(), +us: Bo.Turns(), +o: Bd.Own, +h: Ho.Host, b: Pa.Before(h, Tf.Was(us, o)), p: Tf.Past<Con{t, us}, o>, fit: {Ff.Fit(Bo.Out(t, us, Bo.Own(o))) == True{} : Bool}) ->
  Synced(Ho.Host.applies(Tu.Out.patches(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))), h), Tf.Was(Con{t, us}, o)):
  match p:
    case Tf.Past{+start, +hs, _, _, stand}:
      out.synced(h, Bo.Out(t, us, Bo.Own(o)), (%Equal.sym(St.Out(), Bo.Out(t, us, Bo.Own(o)), Ed.Linked.step(Tf.Was(us, o), Tf.RunOf(t), Tf.EditsOf(t), C.Locals.few()), Tf.step.is(t, us, o)) : Pa.Outcome(h, _);
          Pa.step(h, Tf.Was(us, o), Tf.RunOf(t), Tf.EditsOf(t), C.Locals.few(), b)), fit,
        stand.acc(Tf.Was(Con{t, us}, o), True{}, start, hs, Sr.Prog(Tf.Homes(Con{t, us}), Tf.Rt(o), start), stand))

def past.before(+us: Bo.Turns(), +o: Bd.Own, +h: Ho.Host, s: Synced(h, Tf.Was(us, o)), p: Tf.Past<us, o>) -> Pa.Before(h, Tf.Was(us, o)):
  match p:
    case Tf.Past{+start, +hs, _, _, +stand}:
      +bs = Sr.Prog(Tf.Homes(us), Tf.Rt(o), start)
      +l = Tf.Was(us, o)
      before.of(h, l, s, stand.active(l, True{}, start, hs, bs, stand), stand.acc(l, True{}, start, hs, bs, stand), stand.res(l, True{}, start, hs, bs, stand))

def all.synced(us: Bo.Turns(), +t: Bo.Turn(), +o: Bd.Own, +h: Ho.Host, +r: Bo.Right(Con{t, us}, Bo.Own(o))) -> Synced(Bo.Host(Con{t, us}, Bo.Own(o), h), Tf.Was(Con{t, us}, o)):
  match us r:
    case Nil{} Tuple{_, Tuple{+f, _}}:
      next.synced(t, Nil{}, o, h, (Tr.indexed.none(), Unit{}), Tf.past.all(Nil{}, t, o, r), f)
    case Con{+u, +rest} Tuple{_, Tuple{+f, +more}}:
      +us0 : Bo.Turns() = Con{u, rest}
      next.synced(t, us0, o, Bo.Host(us0, Bo.Own(o), h), past.before(us0, o, Bo.Host(us0, Bo.Own(o), h), all.synced(rest, u, o, h, more), Tf.past.all(rest, u, o, more)), Tf.past.all(us0, t, o, r), f)

def BytesAre(+h: Ho.Host, l: Ed.Linked) -> Data:
  match l:
    case Ed.Linked{+q, +r, +u, +top, _, _, +b}:
      {Ho.Host.bytes(h) == Spc.Code.bytes.box(b, Pa.Code(top, q, u, r)) : Re.Bytes()}

# FACT: then its bytes are those of the moved program
def bytes.of(-h: Ho.Host, l: Ed.Linked, s: Synced(h, l)) -> BytesAre(h, l):
  match l s:
    case Ed.Linked{+q, +r, +u, +top, _, _, +b} Tuple{_, Tuple{_, Tuple{_, e}}}:
      e

def stand.moved(-l: Ed.Linked, -z: Bool, -start: Fs(), -hs: Rl.Objects(), +bs: Fs(), +h: Ho.Host, s: St.Stand<l, z, start, hs, bs>, b: BytesAre(h, l)) -> Re.Moved(Fl.Top(bs), Fl.Tail(bs), Ho.Host.bytes(h)):
  match s:
    case St.Stand{+cs, +names, +cl, +count, +os, +small, _, +row, +tr, +reals, _, +head, +agree, +ord, _, +under, +e}:
      Sm.row.moved(cs, count, St.good.of(cs, names, cl, count, small, row, tr, reals, head, bs, ord), os, agree, bs, ord, St.front.of(cs, names, cl, count, row, tr, head, bs, ord), under, Ho.Host.bytes(h),
        (%Equal.sym(Ed.Linked, St.Linked(cs, names, cl, count, os, start, hs, bs), l, e) : BytesAre(h, _); b))

def prog.is(+t: Bo.Turn(), +us: Bo.Turns(), +o: Bd.Own, +a: Bo.Asked(t, us, Bo.Own(o)), +start: Fs(), +last: {start == Ed.Runtime.start(Tf.RunOf(t)) : Fs()}) -> {Sr.Prog(Tf.Homes(Con{t, us}), Tf.Rt(o), start) == Tf.NewOf(t, us) : Fs()}:
  %last : {Sr.Prog(Tf.Homes(Con{t, us}), Tf.Rt(o), start) == Sr.Prog(Tf.Homes(Con{t, us}), Ed.Runtime.rt(Tf.RunOf(t)), _) : Fs()}
  %Equal.sym(Fs(), Ed.Runtime.rt(Tf.RunOf(t)), Tf.Rt(o), Tf.rt.is(o, t, us, a)) : {Sr.Prog(Tf.Homes(Con{t, us}), Tf.Rt(o), start) == Sr.Prog(Tf.Homes(Con{t, us}), _, start) : Fs()}
  {==}

def past.moved(+t: Bo.Turn(), +us: Bo.Turns(), +o: Bd.Own, +a: Bo.Asked(t, us, Bo.Own(o)), +h: Ho.Host, +bs: Fs(), +ord: Od.Ord(bs, Tf.NewOf(t, us)), s: Synced(h, Tf.Was(Con{t, us}, o)), p: Tf.Past<Con{t, us}, o>) -> Re.Moved(Fl.Top(bs), Fl.Tail(bs), Ho.Host.bytes(h)):
  match p:
    case Tf.Past{+start, +hs, _, +last, stand}:
      +l = Tf.Was(Con{t, us}, o)
      +xs = Sr.Prog(Tf.Homes(Con{t, us}), Tf.Rt(o), start)
      +back : Od.Ord(xs, bs) = Od.sym(bs, xs, (%Equal.sym(Fs(), xs, Tf.NewOf(t, us), prog.is(t, us, o, a, start, last)) : Od.Ord(bs, _); ord))
      stand.moved(l, True{}, start, hs, bs, h, Sv.stand.order(l, True{}, start, hs, xs, bs, stand, back), bytes.of(h, l, s))

def asked.of(+t: Bo.Turn(), +us: Bo.Turns(), +o: Bd.Own, r: Bo.Right(Con{t, us}, Bo.Own(o))) -> Bo.Asked(t, us, Bo.Own(o)):
  match r:
    case Tuple{a, _}:
      a

# LAW: S7. A host has the relocated fresh program after turns that all fit
def turns.moved(+o: Bd.Own, +t: Bo.Turn(), +us: Bo.Turns(), +fe: Fe.Es(), +h: Ho.Host, +r: Bo.Right(Con{t, us}, Bo.Own(o)), +f: Bo.Fresh(fe, Con{t, us})) ->
  Re.Moved(U32.from_nat(Lk.Bodies.top(Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, Fs(), t)), 8n)), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, Fs(), t))},
    Ho.Host.bytes(Bo.Host(Con{t, us}, Bo.Own(o), h))):
  past.moved(t, us, o, asked.of(t, us, o, r), Bo.Host(Con{t, us}, Bo.Own(o), h), Bo.Bodies(fe, Tf.RunOf(t)), Tf.fresh.order(t, us, fe, f), all.synced(us, t, o, h, r), Tf.past.all(us, t, o, r))
