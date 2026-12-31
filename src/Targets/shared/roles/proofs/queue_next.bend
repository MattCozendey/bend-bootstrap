# roles: the next call of a helper starts
# =======================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Shared/proofs/u32.bend as Ub
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_more.bend as Mo
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ../slots.bend as Ss
import ../worker.bend as Wk
import ./slots_table.bend as T
import ./slots_number.bend as Nu
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./queue_facts.bend as Qf
import ./queue_links.bend as Ql
import ./queue_run.bend as Qr
import ./queue_spec.bend as Q
import ./queue_stays.bend as Sy
import ./commands_evict.bend as Ev
import ./queue_submit.bend as Qs
import ../main.bend as Ma
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./field_spec.bend as S
import ./queue_cancel.bend as Qc
import ./block_one.bend as On
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Native/proofs/view.bend as Nv

# The queue without its first call
# --------------------------------

def seen.same(qs: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Qf.Works(), +ss: H.Seens(), +tt: H.Seens(), s: Qf.Same(qs, ss, tt), h: H.Nexts.seen(qs, cs, work, ss)) -> H.Nexts.seen(qs, cs, work, tt):
  match qs s h:
    case Nil{} _ _: Unit{}
    case Con{H.Next{+t, +o}, +rest} Tuple{+e, more} Tuple{w, Tuple{Tuple{+v, Tuple{+a, +md}}, after}}:
      (w, ((v, (Equal.trans(Ts.X(), H.Seens.at(tt, Nu.Ticket(t)), H.Seens.at(ss, Nu.Ticket(t)), Some{H.Seen{H.Nexts.first(rest), v}}, e, a), md)), seen.same(rest, cs, work, ss, tt, more, after)))

def sole.less(s: Ts.X(), +e: Bool, +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +i: Nat, +ne: {Nat.is_eq(Nu.Ticket(t), i) == False{} : Bool}, h: Qf.Sole(s, e, H.Nexts.have(Con{H.Next{t, o}, rest}, i))) -> Qf.Sole(s, e, H.Nexts.have(rest, i)):
  match s h:
    case None{} _: Unit{}
    case Some{_} h1: (%ne : {Bool.not(e) || (_ || H.Nexts.have(rest, i)) == True{} : Bool}; h1)

# the slots past the one of t
def only.past(ss: H.Seens(), +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +i: Nat, +e: Bool, +lt: Gc.Le(1n+Nu.Ticket(t), i), h: H.Nexts.only(ss, Con{H.Next{t, o}, rest}, i, e)) -> H.Nexts.only(ss, rest, i, e):
  match ss h:
    case Nil{} _: Unit{}
    case Con{+x, +more} +h1:
      +qs = {Con{H.Next{t, o}, rest} : H.Nexts()}
      +y = Qf.only.of(x, more, qs, i, e, h1)
      Qf.only.con(x, more, rest, i, e, sole.less(x, e, t, o, rest, i, Me.ne.lt(Nu.Ticket(t), i, lt), K.p2.fst(Qf.Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(more, qs, 1n+i, Bool.not(e)), y)),
        only.past(more, t, o, rest, 1n+i, Bool.not(e), K.le.trans(1n+Nu.Ticket(t), i, 1n+i, lt, L.le.up(1n, i)), K.p2.snd(Qf.Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(more, qs, 1n+i, Bool.not(e)), y)))

# the slot of t is free now. p: how far it is
def only.out(ss: H.Seens(), p: Nat, +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +i: Nat, +e: Bool, +at: {Nat.add(p, i) == Nu.Ticket(t) : Nat}, h: H.Nexts.only(ss, Con{H.Next{t, o}, rest}, i, e)) -> H.Nexts.only(Ts.Put(ss, p, None{}), rest, i, e):
  match ss p at h:
    case Nil{} 0n _ _: Unit{}
    case Nil{} 1n+(+q) +a1 _: only.out(Nil{}, q, t, o, rest, 1n+i, Bool.not(e), (%Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), K.add.succ(q, i)) : {_ == Nu.Ticket(t) : Nat}; a1), Unit{})
    case Con{+x, +more} 0n +a1 +h1:
      +qs = {Con{H.Next{t, o}, rest} : H.Nexts()}
      only.past(more, t, o, rest, 1n+i, Bool.not(e), (%a1 : Gc.Le(1n+_, 1n+i); K.le.refl(1n+i)), K.p2.snd(Qf.Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(more, qs, 1n+i, Bool.not(e)), Qf.only.of(x, more, qs, i, e, h1)))
    case Con{+x, +more} 1n+(+q) +a1 +h1:
      +qs = {Con{H.Next{t, o}, rest} : H.Nexts()}
      +y = Qf.only.of(x, more, qs, i, e, h1)
      Qf.only.con(x, Ts.Put(more, q, None{}), rest, i, e, sole.less(x, e, t, o, rest, i, Me.ne.gt(Nu.Ticket(t), i, (%a1 : Gc.Le(1n+i, _); L.lin([q, i], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}))), K.p2.fst(Qf.Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(more, qs, 1n+i, Bool.not(e)), y)),
        only.out(more, q, t, o, rest, 1n+i, Bool.not(e), (%Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), K.add.succ(q, i)) : {_ == Nu.Ticket(t) : Nat}; a1), K.p2.snd(Qf.Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(more, qs, 1n+i, Bool.not(e)), y)))

def only.take(n: Nat, ss: H.Seens(), +qs: H.Nexts(), +i: Nat, +e: Bool, h: H.Nexts.only(ss, qs, i, e)) -> H.Nexts.only(Ts.Take(n, ss), qs, i, e):
  match n ss h:
    case 0n _ _: Unit{}
    case 1n+_ Nil{} _: Unit{}
    case 1n+(+p) Con{+x, +more} +h1:
      +y = Qf.only.of(x, more, qs, i, e, h1)
      Qf.only.con(x, Ts.Take(p, more), qs, i, e, K.p2.fst(Qf.Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(more, qs, 1n+i, Bool.not(e)), y), only.take(p, more, qs, 1n+i, Bool.not(e), K.p2.snd(Qf.Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(more, qs, 1n+i, Bool.not(e)), y)))

def only.or(x: Ts.X(), +a: H.Seens(), +b: H.Seens(), +qs: H.Nexts(), +i: Nat, +e: Bool, ha: H.Nexts.only(a, qs, i, e), hb: H.Nexts.only(b, qs, i, e)) -> H.Nexts.only(Ts.Cut.or(x, a, b), qs, i, e):
  match x:
    case None{}: ha
    case Some{_}: hb

def only.cut(n: Nat, +ss: H.Seens(), +qs: H.Nexts(), +i: Nat, +e: Bool, +h: H.Nexts.only(ss, qs, i, e)) -> H.Nexts.only(Ts.Cut(n, ss), qs, i, e):
  match n:
    case 0n: Unit{}
    case 1n+(+p): only.or(H.Seens.at(ss, p), Ts.Cut(p, ss), Ts.Take(1n+p, ss), qs, i, e, only.cut(p, ss, qs, i, e, h), only.take(1n+p, ss, qs, i, e, h))

# FACT: no other ticket has a slot, after the first call left
def only.free(+ss: H.Seens(), +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +h: H.Nexts.only(ss, Con{H.Next{t, o}, rest}, 0n, True{})) -> H.Nexts.only(Ts.Free(True{}, ss, Nu.Ticket(t)), rest, 0n, True{}):
  only.cut(Ts.Len(ss), Ts.Put(ss, Nu.Ticket(t), None{}), rest, 0n, True{}, only.out(ss, Nu.Ticket(t), t, o, rest, 0n, True{}, K.add.zero(Nu.Ticket(t)), h))

def last.rest(rest: H.Nexts(), +t: U32, +o: Qf.Item(), +m: T.Mem(), h: H.Last.has(Con{H.Next{t, o}, rest}, m)) -> H.Last.has(rest, m):
  match rest h:
    case Nil{} _: Unit{}
    case Con{H.Next{+u, +p}, +more} h1: h1

# The word of a call that somebody needs
# --------------------------------------

def Nil.test(+w: Nt.Wd, +t: Bool) -> Data:
  {Nt.Exp.test.run(Nt.Test.nil{}, Some{w}, Some{Nt.Wd.none{}}) == Some{t} : Maybe<&2, Bool>}

def leaf.nil(+k: Nt.Wd, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +w: Nt.Wd, +b: Bool, h: Ah.Holds(Gc.Tree.leaf{k}, m, new, old, w), t: Nil.test(k, b)) -> Nil.test(w, b):
  %Equal.sym(Nt.Wd, w, k, On.leaf.is(k, m, new, old, w, h)) : Nil.test(_, b)
  t

def ptr.nil(+t: Nt.Cell, +d: Bool, +w: Nt.Wd, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> Nil.test(w, False{}):
  (+a, (+u, +e)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, e) : Nil.test(_, False{})
  {==}

def cell.nil(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +w: Nt.Wd, h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, w), Ah.Cell(t, d, xs, m, new, old, w))) -> Nil.test(w, False{}):
  match h:
    case Inl{Tuple{_, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+e, _}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Nil.test(_, False{})
      {==}
    case Inr{+k}: ptr.nil(t, d, w, Ah.pointer(t, d, xs, m, new, old, w, k))

def fun.nil(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +w: Nt.Wd, h: Ah.Holds(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), m, new, old, w)) -> Nil.test(w, False{}):
  match n h:
    case 0n h1: leaf.nil(Nt.Wd.fun{f}, m, new, old, w, False{}, h1, {==})
    case 1n+(+p) h1: cell.nil(Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}, m, new, old, w, Ah.open(Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}, m, new, old, w, h1))

def made.nil(o: Pa.Offer, +cs: List<&2, Cu.Cut>, +v: Fl.Val, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +w: Nt.Wd, md: H.Offer.made(o, cs, v), h: Ah.Holds(Re.Tree.of(v), m, new, old, w)) -> Nil.test(w, False{}):
  match o md h:
    case Pa.Offer{+f, +vs, _} Tuple{+k, Tuple{_, +e}} h1: fun.nil(Fl.Val.length(vs), k, Re.Val.tree(vs, True{}), m, new, old, w, (%e : Ah.Holds(Re.Tree.of(_), m, new, old, w); h1))

# FACT: it is not nil
def next.nil(+o: Pa.Offer, +cs: List<&2, Cu.Cut>, +v: Fl.Val, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +w: Nt.Wd, md: H.Next.made(Some{o}, cs, v), h: Ah.Holds(Re.Tree.of(v), m, new, old, w)) -> Nil.test(w, False{}):
  match md:
    case Inl{+e}: leaf.nil(Nt.Wd.opq{}, m, new, old, w, False{}, (%e : Ah.Holds(Re.Tree.of(_), m, new, old, w); h), {==})
    case Inr{md1}: made.nil(o, cs, v, m, new, old, w, md1, h)

def none.nil(+v: Fl.Val, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +w: Nt.Wd, +e: {v == Fl.Val.nil{} : Fl.Val}, h: Ah.Holds(Re.Tree.of(v), m, new, old, w)) -> Nil.test(w, True{}):
  leaf.nil(Nt.Wd.nil{}, m, new, old, w, True{}, (%e : Ah.Holds(Re.Tree.of(_), m, new, old, w); h), {==})

# One step of a run
# -----------------
#
# gc_does.bend says what a run gives in the end. Here a run becomes another one.

def fun.go(d: Nt.Fun, +q: Nat, +ws: T.Mem(), +s: Nt.State, +fs: R.Funs(), +z: Nt.Res, find: {Nt.Fun.find(fs, Do.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(Do.Fun.takes(d), Nv.Wds.length(ws)) == True{} : Bool}, h: {Nt.Ins.run(1n+q, Do.Fun.body(d), ws, s, fs) == z : Nt.Res}) ->
  {Gc.Fn.run(1n+q, Do.Fun.name(d), ws, s, fs) == z : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c => Nt.Ins.run(1n+q, c, ws, s, fs)) == z : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, Nv.Wds.length(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Nt.Ins.run(1n+q, c, ws, s, fs)) == z : Nt.Res}
      h

def let.go(+e: Nt.Exp, +d: Nt.Ins, +q: Nat, +ls: T.Mem(), +s: Nt.State, +fs: R.Funs(), +z: Nt.Res, +w: Nt.Wd, g: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, h: {Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs) == z : Nt.Res}) -> {Nt.Ins.run(1n+q, Nt.Ins.let{e, d}, ls, s, fs) == z : Nt.Res}:
  Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs), z, g, h)

def if.go(b: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +d1: Nt.Ins, +d2: Nt.Ins, +q: Nat, +ls: T.Mem(), +s: Nt.State, +fs: R.Funs(), +z: Nt.Res, g: {Nt.State.test(s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}, h: {Nt.Ins.run(1n+q, Bool.pick(Nt.Ins, b, d1, d2), ls, s, fs) == z : Nt.Res}) ->
  {Nt.Ins.run(1n+q, Nt.Ins.if{o, x, y, d1, d2}, ls, s, fs) == z : Nt.Res}:
  match b:
    case True{}: Do.if.to(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(1n+q, d1, ls, s, fs), u => Nt.Ins.run(1n+q, d2, ls, s, fs), z, g, h)
    case False{}: Do.if.to(Nt.State.test(s, o, x, y, ls), False{}, u => Nt.Ins.run(1n+q, d1, ls, s, fs), u => Nt.Ins.run(1n+q, d2, ls, s, fs), z, g, h)

def store.go(+x: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +q: Nat, +ls: T.Mem(), +s: Nt.State, +fs: R.Funs(), +z: Nt.Res, +b: Nat, +w: Nt.Wd, +t: Nt.State, g1: {Nt.Wd.plus(Nt.State.exp(s, x, ls), i) == Some{b} : Maybe<&2, Nat>}, g2: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g3: {Nt.State.store(s, b, w) == Some{t} : Maybe<&2, Nt.State>},
  h: {Nt.Ins.run(1n+q, d, ls, t, fs) == z : Nt.Res}) -> {Nt.Ins.run(1n+q, Nt.Ins.store{x, i, e, d}, ls, s, fs) == z : Nt.Res}:
  Do.adr.to(Nt.Wd.plus(Nt.State.exp(s, x, ls), i), b, b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs))), z, g1,
    Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs)), z, g2,
      Do.state.to(Nt.State.store(s, b, w), t, s2 => Nt.Ins.run(1n+q, d, ls, s2, fs), z, g3, h)))

def call.go(+u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +q: Nat, +ls: T.Mem(), +s: Nt.State, +fs: R.Funs(), +z: Nt.Res, +ws: T.Mem(), +w: Nt.Wd, +t: Nt.State, g1: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g2: {Gc.Fn.run(q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res},
  h: {Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), t, fs) == z : Nt.Res}) -> {Nt.Ins.run(1n+q, Nt.Ins.call{u, es, d}, ls, s, fs) == z : Nt.Res}:
  Do.words.to(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.then(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), z, g1,
    Do.code.then(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Ins.run(q, b, ws, s, fs), w, t, w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), z, g2, h))

# The run
# -------

def Next(+b: Nat, +a: Nat, +c: Nat) -> Nt.Fun:
  Wk.Fun.next(b, Ss.Slots{a, c})

def Run(+b: Nat, +q: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.next(b)}, Nil{}, R.St(m, r, g), fs)

# the function asks for two words; there are so many, in the memory
def Free(+r: Gc.Regs, +end: Nat) -> Data:
  Gc.And(Gc.Regs.room(r, 2n), Gc.Le(Hp.Regs.lim(r), end))

def free.test(r: Gc.Regs, +m: T.Mem(), +g: Hp.Eng, +end: Nat, +cap: Ft.Cap(Gc.Pages.most(), end), fr: Free(r, end)) ->
  {Nt.State.test(R.St(m, r, g), Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{2n}}}, Nil{}) == Some{False{}} : Maybe<&2, Bool>}:
  match r fr:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +e1, +nx} Tuple{+ro, +le}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{hp}, Nt.Wd.num{2n}), Some{Nt.Wd.adr{2n+hp}}, O.plus(hp, 2n, Ft.below(2n+hp, end, cap, K.le.trans(2n+hp, lim, end, ro, le)))) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{lim}}, _) == Some{False{}} : Maybe<&2, Bool>}
      O.lt.no(lim, 2n+hp, ro)

def cap.is(+a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, p: R.Place(a, c, end, g)) -> Ft.Cap(Gc.Pages.most(), end):
  (_, (x, _)) = p
  x

def first.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +ls: T.Mem(), +n: Nat, +e: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{n} : Nt.Wd}) -> R.Num(m, r, g, ls, Ma.Low.get(Wk.First.at()), n):
  %e : {Nt.State.exp(R.St(m, r, g), Ma.Low.get(Wk.First.at()), ls) == Some{_} : Maybe<&2, Nt.Wd>}
  Qr.low.load(m, r, g, a, c, end, p, la, ls, Wk.First.at(), ({==}, ({==}, {==})))

def first.test(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +ls: T.Mem(), +n: Nat, +e: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{n} : Nt.Wd}) -> {Nt.State.test(R.St(m, r, g), Nt.Test.eq{}, Ma.Low.get(Wk.First.at()), Rt.N(0n), ls) == Some{Nat.is_eq(n, 0n)} : Maybe<&2, Bool>}:
  R.test.of(m, r, g, ls, Nt.Test.eq{}, Ma.Low.get(Wk.First.at()), Rt.N(0n), n, 0n, Nat.is_eq(n, 0n), first.exp(m, r, g, a, c, end, p, la, ls, n, e), {==}, {==})

# the ticket of the first call, from the word for it
def name.of(t: U32) -> {Nt.Exp.op.run(Nt.Op.u32_of_num{}, Some{Nt.Wd.num{U32.to_nat(t)}}, Some{Nt.Wd.none{}}) == Some{S.Wd.u32(t)} : Maybe<&2, Nt.Wd>}:
  match t:
    case U32{+w}:
      +k = U32.to_nat(U32{w})
      %Equal.sym(U32, U32.from_nat(k), U32{w}, Ub.back(U32{w})) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.u32.of(Nat.is_eq(U32.to_nat(_), k), _), y => Nt.Wd.fit(y)) == Some{Nt.Wd.u32{w}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Bool, Nat.is_eq(k, k), True{}, K.eq.refl(k)) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.u32.of(_, U32{w}), y => Nt.Wd.fit(y)) == Some{Nt.Wd.u32{w}} : Maybe<&2, Nt.Wd>}
      {==}

def name.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +ls: T.Mem(), +t: U32, +e: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +f: {Nt.Nat.fits(U32.to_nat(t)) == True{} : Bool}) ->
  {Nt.State.exp(R.St(m, r, g), Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Ma.Low.get(Wk.First.at()), Rt.N(1n))), ls) == Some{S.Wd.u32(t)} : Maybe<&2, Nt.Wd>}:
  +n = {1n+U32.to_nat(t) : Nat}
  +s = {(%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Ma.Low.get(Wk.First.at()), ls), Some{Nt.Wd.num{n}}, first.exp(m, r, g, a, c, end, p, la, ls, n, e)) : {Nt.Exp.op.run(Nt.Op.sub{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{U32.to_nat(t)}} : Maybe<&2, Nt.Wd>}; Qr.sub.one(U32.to_nat(t), f)) :
    {Nt.State.exp(R.St(m, r, g), Rt.Sub(Ma.Low.get(Wk.First.at()), Rt.N(1n)), ls) == Some{Nt.Wd.num{U32.to_nat(t)}} : Maybe<&2, Nt.Wd>}}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.Sub(Ma.Low.get(Wk.First.at()), Rt.N(1n)), ls), Some{Nt.Wd.num{U32.to_nat(t)}}, s) : {Nt.Exp.op.run(Nt.Op.u32_of_num{}, _, Some{Nt.Wd.none{}}) == Some{S.Wd.u32(t)} : Maybe<&2, Nt.Wd>}
  name.of(t)

# the state of a slot, less 1
def After() -> Nt.Exp:
  Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(1n), Rt.N(0n), Rt.Sub(Rt.L(2n), Rt.N(1n))}

def after.exp(n: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +w0: Nt.Wd, +w1: Nt.Wd, +w3: Nt.Wd, +f: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.State.exp(R.St(m, r, g), After(), [w0, w1, Nt.Wd.num{1n+n}, w3]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  match n f:
    case 0n _: {==}
    case 1n+(+p) +f1:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{2n+p}, Nt.Wd.num{1n}), Some{Nt.Wd.num{1n+p}}, Qr.sub.one(1n+p, f1)) : {Nt.Exp.if.run(Some{False{}}, Some{Nt.Wd.num{0n}}, _) == Some{Nt.Wd.num{1n+p}} : Maybe<&2, Nt.Wd>}
      {==}

# what comes after the slot is free
def Tail(+b: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.L(3n), Rt.Go(Wk.Code.next(b), []), Ma.Low.put(Wk.Ticket.at(), Rt.L(0n), Wk.Ins.start(Rt.L(3n), 5n)))

def Locs(+t: U32, +n: Nat, +w: Nt.Wd) -> T.Mem():
  [S.Wd.u32(t), Nt.Wd.num{Nu.Ticket(t)}, Nt.Wd.num{1n+n}, w, Nt.Wd.num{0n}]

# the memory then
def Left(+xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +t: U32, +n: Nat) -> T.Mem():
  Fe.Free.mem(True{}, xs, Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), a, c, Nu.Ticket(t))

# FACT: no call waits: the step ends
def run.done(+b: Nat, +q: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +here: Qr.Found(Next(b, a, c), fs), +fr: Free(r, end), +e: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(b, 1n+q, m, r, g, fs) == Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.finish(b)}, [Nt.Wd.nil{}], R.St(m, r, g), fs) : Nt.Res}:
  Do.fun.run(Next(b, a, c), q, Nil{}, R.St(m, r, g), fs, Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.finish(b)}, [Nt.Wd.nil{}], R.St(m, r, g), fs), here, {==},
    Inr{(free.test(r, m, g, end, cap.is(a, c, end, g, p), fr), Inl{(first.test(m, r, g, a, c, end, p, la, Nil{}, 0n, e), ([Nt.Wd.nil{}], ({==}, {==})))})})

# the function that frees the slot of t, in the memory where First.at has the next one
def Free.res(+b: Nat, +q: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs(), +t: U32, +n: Nat) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Ss.Code.free(Wk.Code.slots(b))}, [Nt.Wd.num{Nu.Ticket(t)}], R.St(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), r, g), fs)

# it comes to its end with q steps
def Freed(+b: Nat, +q: Nat, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +fs: R.Funs(), +t: U32, +n: Nat) -> Data:
  {Free.res(b, q, m, r, g, fs, t, n) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(Left(xs, m, a, c, t, n), r, g)} : Nt.Res}

# the run up to that function
def run.chain(+b: Nat, +q: Nat, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +here: Qr.Found(Next(b, a, c), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, c}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, c}), fs), +fr: Free(r, end),
  +t: U32, +n: Nat, +tb: T.Table(xs, m, a, c), +tb1: T.Table(xs, Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), a, c), +w: Nt.Wd, +e: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +ex: {T.At(xs, Nu.Ticket(t)) == Ql.Full(n, w) : T.Slot()}, +lt: {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool},
  +ft: {Nt.Nat.fits(U32.to_nat(t)) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +z: Nt.Res, h: {Nt.Ins.run(1n+q, Ss.Slot.free(Wk.Code.slots(b), Rt.L(1n), Tail(b)), [S.Wd.u32(t), Nt.Wd.num{Nu.Ticket(t)}, Nt.Wd.num{1n+n}, w], R.St(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), r, g), fs) == z : Nt.Res}) -> {Run(b, 1n+q, m, r, g, fs) == z : Nt.Res}:
  +i = Nu.Ticket(t)
  +sl = {Ss.Slots{a, c} : Ss.Slots}
  +s = R.St(m, r, g)
  +m1 = {Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}) : T.Mem()}
  +own = {({==}, ({==}, {==})) : Qr.Own(Wk.First.at())}
  +l1 = {[S.Wd.u32(t)] : T.Mem()}
  +l2 = {[S.Wd.u32(t), Nt.Wd.num{i}] : T.Mem()}
  +l3 = {[S.Wd.u32(t), Nt.Wd.num{i}, Nt.Wd.num{1n+n}] : T.Mem()}
  +l4 = {[S.Wd.u32(t), Nt.Wd.num{i}, Nt.Wd.num{1n+n}, w] : T.Mem()}
  +d5 = Ss.Slot.free(Wk.Code.slots(b), Rt.L(1n), Tail(b))
  +d4 = Ma.Low.put(Wk.First.at(), After(), d5)
  +d3 = {Nt.Ins.let{Ss.Slot.value(sl, Rt.L(1n)), d4} : Nt.Ins}
  +d2 = {Nt.Ins.let{Ss.Slot.state(sl, Rt.L(1n)), d3} : Nt.Ins}
  +d1 = {Nt.Ins.let{Ss.Slot.ticket(Rt.L(0n)), d2} : Nt.Ins}
  +d0 = {Nt.Ins.let{Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Ma.Low.get(Wk.First.at()), Rt.N(1n))), d1} : Nt.Ins}
  +y0 = Rt.Go(Wk.Code.finish(b), [Rt.W(Nt.Wd.nil{})])
  +col = {Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(0n)}, Sl.Exp.locs(0n, 0n, [Nt.Exp.imm{Nt.Wd.num{2n}}, Nt.Exp.imm{Nt.Wd.hdr{0n, Nt.Fn.rt{Wk.Code.next(b)}}}])} : Nt.Ins}
  fun.go(Next(b, a, c), q, Nil{}, s, fs, z, here, {==},
    if.go(False{}, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{2n}}}, col, Rt.Eq(Ma.Low.get(Wk.First.at()), Rt.N(0n), y0, d0), q, Nil{}, s, fs, z, free.test(r, m, g, end, cap.is(a, c, end, g, p), fr),
      if.go(False{}, Nt.Test.eq{}, Ma.Low.get(Wk.First.at()), Rt.N(0n), y0, d0, q, Nil{}, s, fs, z, first.test(m, r, g, a, c, end, p, la, Nil{}, 1n+U32.to_nat(t), e),
        let.go(Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Ma.Low.get(Wk.First.at()), Rt.N(1n))), d1, q, Nil{}, s, fs, z, S.Wd.u32(t), name.exp(m, r, g, a, c, end, p, la, Nil{}, t, e, ft),
          let.go(Ss.Slot.ticket(Rt.L(0n)), d2, q, l1, s, fs, z, Nt.Wd.num{i}, Nu.ticket.exp(m, r, g, l1, Rt.L(0n), t, {==}),
            let.go(Ss.Slot.state(sl, Rt.L(1n)), d3, q, l2, s, fs, z, Nt.Wd.num{1n+n}, Qr.state.is(xs, m, r, g, a, c, end, p, l2, Rt.L(1n), i, Ql.Full(n, w), tb, {==}, ex),
              let.go(Ss.Slot.value(sl, Rt.L(1n)), d4, q, l3, s, fs, z, w, R.value.exp(xs, m, r, g, a, c, end, p, l3, Rt.L(1n), i, tb, {==}, n, w, ex),
                store.go(Rt.A(Wk.First.at()), 0n, After(), d5, q, l4, s, fs, z, Wk.First.at(), Nt.Wd.num{n}, R.St(m1, r, g), {==}, after.exp(n, m, r, g, S.Wd.u32(t), Nt.Wd.num{i}, w, fn), Qr.low.store(m, r, g, a, c, end, p, la, Wk.First.at(), Nt.Wd.num{n}, own),
                  h))))))))

# FACT: the first call leaves the queue
def run.first(+b: Nat, +q: Nat, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +here: Qr.Found(Next(b, a, c), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, c}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, c}), fs), +fr: Free(r, end),
  +t: U32, +n: Nat, +tb: T.Table(xs, m, a, c), +tb1: T.Table(xs, Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), a, c), +w: Nt.Wd, +e: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +ex: {T.At(xs, Nu.Ticket(t)) == Ql.Full(n, w) : T.Slot()}, +lt: {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool},
  +ft: {Nt.Nat.fits(U32.to_nat(t)) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +steps: Freed(b, q, xs, m, r, g, a, c, fs, t, n), +z: Nt.Res, h: {Nt.Ins.run(1n+q, Tail(b), Locs(t, n, w), R.St(Left(xs, m, a, c, t, n), r, g), fs) == z : Nt.Res}) -> {Run(b, 1n+q, m, r, g, fs) == z : Nt.Res}:
  run.chain(b, q, xs, m, r, g, a, c, end, p, la, fs, here, free, trim, fr, t, n, tb, tb1, w, e, ex, lt, ft, fn, z, call.go(Ss.Code.free(Wk.Code.slots(b)), [Rt.L(1n)], Tail(b), q, [S.Wd.u32(t), Nt.Wd.num{Nu.Ticket(t)}, Nt.Wd.num{1n+n}, w], R.St(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), r, g), fs, z, [Nt.Wd.num{Nu.Ticket(t)}], Nt.Wd.num{0n}, R.St(Left(xs, m, a, c, t, n), r, g), {==}, steps, h))

def code.more(c: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -k: Nt.Wd -> Nt.State -> Nt.Res, e: {Nt.Res.code(c, f) == Nt.Res.more{} : Nt.Res}) -> {Nt.Res.code(c, x => Nt.Res.then(f(x), k)) == Nt.Res.more{} : Nt.Res}:
  match c e:
    case None{} e1: e1
    case Some{+x} +e1:
      %Equal.sym(Nt.Res, f(x), Nt.Res.more{}, e1) : {Nt.Res.then(_, k) == Nt.Res.more{} : Nt.Res}
      {==}

def call.more(+u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +q: Nat, +ls: T.Mem(), +s: Nt.State, +fs: R.Funs(), +ws: T.Mem(), g1: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g2: {Gc.Fn.run(q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.more{} : Nt.Res}) -> {Nt.Ins.run(1n+q, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.more{} : Nt.Res}:
  Do.words.to(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.then(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), Nt.Res.more{}, g1,
    code.more(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), g2))

# The same with no step
# ---------------------

def fun.zero(d: Nt.Fun, +ws: T.Mem(), +s: Nt.State, +fs: R.Funs(), +z: Nt.Res, find: {Nt.Fun.find(fs, Do.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(Do.Fun.takes(d), Nv.Wds.length(ws)) == True{} : Bool}, h: {Nt.Ins.run(0n, Do.Fun.body(d), ws, s, fs) == z : Nt.Res}) ->
  {Gc.Fn.run(0n, Do.Fun.name(d), ws, s, fs) == z : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c => Nt.Ins.run(0n, c, ws, s, fs)) == z : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, Nv.Wds.length(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Nt.Ins.run(0n, c, ws, s, fs)) == z : Nt.Res}
      h

def let.zero(+e: Nt.Exp, +d: Nt.Ins, +ls: T.Mem(), +s: Nt.State, +fs: R.Funs(), +z: Nt.Res, +w: Nt.Wd, g: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, h: {Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs) == z : Nt.Res}) -> {Nt.Ins.run(0n, Nt.Ins.let{e, d}, ls, s, fs) == z : Nt.Res}:
  Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), z, g, h)

def if.zero(b: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +d1: Nt.Ins, +d2: Nt.Ins, +ls: T.Mem(), +s: Nt.State, +fs: R.Funs(), +z: Nt.Res, g: {Nt.State.test(s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}, h: {Nt.Ins.run(0n, Bool.pick(Nt.Ins, b, d1, d2), ls, s, fs) == z : Nt.Res}) ->
  {Nt.Ins.run(0n, Nt.Ins.if{o, x, y, d1, d2}, ls, s, fs) == z : Nt.Res}:
  match b:
    case True{}: Do.if.to(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(0n, d1, ls, s, fs), u => Nt.Ins.run(0n, d2, ls, s, fs), z, g, h)
    case False{}: Do.if.to(Nt.State.test(s, o, x, y, ls), False{}, u => Nt.Ins.run(0n, d1, ls, s, fs), u => Nt.Ins.run(0n, d2, ls, s, fs), z, g, h)

def store.zero(+x: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: T.Mem(), +s: Nt.State, +fs: R.Funs(), +z: Nt.Res, +b: Nat, +w: Nt.Wd, +t: Nt.State, g1: {Nt.Wd.plus(Nt.State.exp(s, x, ls), i) == Some{b} : Maybe<&2, Nat>}, g2: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g3: {Nt.State.store(s, b, w) == Some{t} : Maybe<&2, Nt.State>},
  h: {Nt.Ins.run(0n, d, ls, t, fs) == z : Nt.Res}) -> {Nt.Ins.run(0n, Nt.Ins.store{x, i, e, d}, ls, s, fs) == z : Nt.Res}:
  Do.adr.to(Nt.Wd.plus(Nt.State.exp(s, x, ls), i), b, b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs))), z, g1,
    Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs)), z, g2,
      Do.state.to(Nt.State.store(s, b, w), t, s2 => Nt.Ins.run(0n, d, ls, s2, fs), z, g3, h)))

def chain.zero(+b: Nat, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +here: Qr.Found(Next(b, a, c), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, c}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, c}), fs), +fr: Free(r, end),
  +t: U32, +n: Nat, +tb: T.Table(xs, m, a, c), +tb1: T.Table(xs, Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), a, c), +w: Nt.Wd, +e: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +ex: {T.At(xs, Nu.Ticket(t)) == Ql.Full(n, w) : T.Slot()}, +lt: {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool},
  +ft: {Nt.Nat.fits(U32.to_nat(t)) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +z: Nt.Res, h: {Nt.Ins.run(0n, Ss.Slot.free(Wk.Code.slots(b), Rt.L(1n), Tail(b)), [S.Wd.u32(t), Nt.Wd.num{Nu.Ticket(t)}, Nt.Wd.num{1n+n}, w], R.St(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), r, g), fs) == z : Nt.Res}) -> {Run(b, 0n, m, r, g, fs) == z : Nt.Res}:
  +i = Nu.Ticket(t)
  +sl = {Ss.Slots{a, c} : Ss.Slots}
  +s = R.St(m, r, g)
  +m1 = {Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}) : T.Mem()}
  +own = {({==}, ({==}, {==})) : Qr.Own(Wk.First.at())}
  +l1 = {[S.Wd.u32(t)] : T.Mem()}
  +l2 = {[S.Wd.u32(t), Nt.Wd.num{i}] : T.Mem()}
  +l3 = {[S.Wd.u32(t), Nt.Wd.num{i}, Nt.Wd.num{1n+n}] : T.Mem()}
  +l4 = {[S.Wd.u32(t), Nt.Wd.num{i}, Nt.Wd.num{1n+n}, w] : T.Mem()}
  +d5 = Ss.Slot.free(Wk.Code.slots(b), Rt.L(1n), Tail(b))
  +d4 = Ma.Low.put(Wk.First.at(), After(), d5)
  +d3 = {Nt.Ins.let{Ss.Slot.value(sl, Rt.L(1n)), d4} : Nt.Ins}
  +d2 = {Nt.Ins.let{Ss.Slot.state(sl, Rt.L(1n)), d3} : Nt.Ins}
  +d1 = {Nt.Ins.let{Ss.Slot.ticket(Rt.L(0n)), d2} : Nt.Ins}
  +d0 = {Nt.Ins.let{Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Ma.Low.get(Wk.First.at()), Rt.N(1n))), d1} : Nt.Ins}
  +y0 = Rt.Go(Wk.Code.finish(b), [Rt.W(Nt.Wd.nil{})])
  +col = {Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(0n)}, Sl.Exp.locs(0n, 0n, [Nt.Exp.imm{Nt.Wd.num{2n}}, Nt.Exp.imm{Nt.Wd.hdr{0n, Nt.Fn.rt{Wk.Code.next(b)}}}])} : Nt.Ins}
  fun.zero(Next(b, a, c), Nil{}, s, fs, z, here, {==},
    if.zero(False{}, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{2n}}}, col, Rt.Eq(Ma.Low.get(Wk.First.at()), Rt.N(0n), y0, d0), Nil{}, s, fs, z, free.test(r, m, g, end, cap.is(a, c, end, g, p), fr),
      if.zero(False{}, Nt.Test.eq{}, Ma.Low.get(Wk.First.at()), Rt.N(0n), y0, d0, Nil{}, s, fs, z, first.test(m, r, g, a, c, end, p, la, Nil{}, 1n+U32.to_nat(t), e),
        let.zero(Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Ma.Low.get(Wk.First.at()), Rt.N(1n))), d1, Nil{}, s, fs, z, S.Wd.u32(t), name.exp(m, r, g, a, c, end, p, la, Nil{}, t, e, ft),
          let.zero(Ss.Slot.ticket(Rt.L(0n)), d2, l1, s, fs, z, Nt.Wd.num{i}, Nu.ticket.exp(m, r, g, l1, Rt.L(0n), t, {==}),
            let.zero(Ss.Slot.state(sl, Rt.L(1n)), d3, l2, s, fs, z, Nt.Wd.num{1n+n}, Qr.state.is(xs, m, r, g, a, c, end, p, l2, Rt.L(1n), i, Ql.Full(n, w), tb, {==}, ex),
              let.zero(Ss.Slot.value(sl, Rt.L(1n)), d4, l3, s, fs, z, w, R.value.exp(xs, m, r, g, a, c, end, p, l3, Rt.L(1n), i, tb, {==}, n, w, ex),
                store.zero(Rt.A(Wk.First.at()), 0n, After(), d5, l4, s, fs, z, Wk.First.at(), Nt.Wd.num{n}, R.St(m1, r, g), {==}, after.exp(n, m, r, g, S.Wd.u32(t), Nt.Wd.num{i}, w, fn), Qr.low.store(m, r, g, a, c, end, p, la, Wk.First.at(), Nt.Wd.num{n}, own),
                  h))))))))

# FACT: or there are too few steps for that function
def run.few(+b: Nat, +q: Nat, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +here: Qr.Found(Next(b, a, c), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, c}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, c}), fs), +fr: Free(r, end),
  +t: U32, +n: Nat, +tb: T.Table(xs, m, a, c), +tb1: T.Table(xs, Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), a, c), +w: Nt.Wd, +e: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +ex: {T.At(xs, Nu.Ticket(t)) == Ql.Full(n, w) : T.Slot()}, +lt: {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool},
  +ft: {Nt.Nat.fits(U32.to_nat(t)) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}, +few: {Free.res(b, q, m, r, g, fs, t, n) == Nt.Res.more{} : Nt.Res}) -> {Run(b, 1n+q, m, r, g, fs) == Nt.Res.more{} : Nt.Res}:
  run.chain(b, q, xs, m, r, g, a, c, end, p, la, fs, here, free, trim, fr, t, n, tb, tb1, w, e, ex, lt, ft, fn, Nt.Res.more{}, call.more(Ss.Code.free(Wk.Code.slots(b)), [Rt.L(1n)], Tail(b), q, [S.Wd.u32(t), Nt.Wd.num{Nu.Ticket(t)}, Nt.Wd.num{1n+n}, w], R.St(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), r, g), fs, [Nt.Wd.num{Nu.Ticket(t)}], {==}, few))

def word.test(+w: Nt.Wd, +t: U32, +n: Nat, +b: Bool, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, h: Nil.test(w, b)) -> {Nt.State.test(R.St(m, r, g), Nt.Test.nil{}, Rt.L(3n), Sl.Exp.any(), Locs(t, n, w)) == Some{b} : Maybe<&2, Bool>}:
  h

# FACT: nobody needs it: the next one
def tail.skip(+b: Nat, +q: Nat, +t: U32, +n: Nat, +w: Nt.Wd, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs(), +z: Nt.Res, +nl: Nil.test(w, True{}), h: {Run(b, q, m, r, g, fs) == z : Nt.Res}) -> {Nt.Ins.run(1n+q, Tail(b), Locs(t, n, w), R.St(m, r, g), fs) == z : Nt.Res}:
  +d2 = Ma.Low.put(Wk.Ticket.at(), Rt.L(0n), Wk.Ins.start(Rt.L(3n), 5n))
  if.go(True{}, Nt.Test.nil{}, Rt.L(3n), Sl.Exp.any(), Rt.Go(Wk.Code.next(b), []), d2, q, Locs(t, n, w), R.St(m, r, g), fs, z, word.test(w, t, n, True{}, m, r, g, nl),
    Do.does.ok(Rt.Go(Wk.Code.next(b), []), q, Locs(t, n, w), R.St(m, r, g), fs, z, (Nil{}, ({==}, h))))

# FACT: or it starts
def tail.start(+b: Nat, +q: Nat, +t: U32, +n: Nat, +w: Nt.Wd, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +nl: Nil.test(w, False{})) ->
  {Nt.Ins.run(1n+q, Tail(b), Locs(t, n, w), R.St(m, r, g), fs) == Nt.Ins.run(1n+q, Wk.Ins.start(Rt.L(3n), 5n), Locs(t, n, w), R.St(Nt.Wds.set(m, Wk.Ticket.at(), S.Wd.u32(t)), r, g), fs) : Nt.Res}:
  +d3 = Wk.Ins.start(Rt.L(3n), 5n)
  +z = Nt.Ins.run(1n+q, d3, Locs(t, n, w), R.St(Nt.Wds.set(m, Wk.Ticket.at(), S.Wd.u32(t)), r, g), fs)
  if.go(False{}, Nt.Test.nil{}, Rt.L(3n), Sl.Exp.any(), Rt.Go(Wk.Code.next(b), []), Ma.Low.put(Wk.Ticket.at(), Rt.L(0n), d3), q, Locs(t, n, w), R.St(m, r, g), fs, z, word.test(w, t, n, False{}, m, r, g, nl),
    store.go(Rt.A(Wk.Ticket.at()), 0n, Rt.L(0n), d3, q, Locs(t, n, w), R.St(m, r, g), fs, z, Wk.Ticket.at(), S.Wd.u32(t), R.St(Nt.Wds.set(m, Wk.Ticket.at(), S.Wd.u32(t)), r, g), {==}, {==}, Qr.low.store(m, r, g, a, c, end, p, la, Wk.Ticket.at(), S.Wd.u32(t), ({==}, ({==}, {==}))), {==}))

# What the helper knows after it
# ------------------------------

def slot.open(x: T.Slot(), +n: Nat, +v: Fl.Val, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), h: H.Seen.held(Some{H.Seen{n, v}}, x, m, new, old)) ->
  Hp.Ex(Nt.Wd, w => Gc.And({x == Ql.Full(n, w) : T.Slot()}, Gc.And({Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(v), m, new, old, w)))):
  match x h:
    case Some{T.Full{+u, +w}} Tuple{e, more}: (w, (Equal.cong(Nat, T.Slot(), z => Ql.Full(z, w), u, n, e), more))
    case None{} e: Empty.absurd(Hp.Ex(Nt.Wd, w => Gc.And({None{} == Ql.Full(n, w) : T.Slot()}, Gc.And({Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(v), m, new, old, w)))), e)

def lt.xs(+xs: T.Slots(), +i: Nat, +n: Nat, +w: Nt.Wd, +ex: {T.At(xs, i) == Ql.Full(n, w) : T.Slot()}) -> {Nat.is_lt(i, T.Len(xs)) == True{} : Bool}:
  K.le.lt(i, T.Len(xs), R.full.in(xs, i, T.Full{n, w}, ex))

# a word of the helper then, but the first one
def left.low(+a: Nat, +la: Gc.Le(40n, a), +xs: T.Slots(), +m: T.Mem(), +t: U32, +n: Nat, +lt: {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool}, +hc: Gc.Le(T.Len(xs), Qs.Count()), +b: Nat, +o: Qr.Own(b), +ne: {Nat.is_eq(Wk.First.at(), b) == False{} : Bool}) -> {Nt.Mem.get(Left(xs, m, a, Qs.Count(), t, n), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  +m1 = {Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Left(xs, m, a, Qs.Count(), t, n), b), Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Fe.free.same(True{}, xs, m1, a, Qs.Count(), Nu.Ticket(t), b, lt, hc, Qr.low.out(b, a, Qs.Count(), la, o)), Me.get.other(m, Wk.First.at(), b, Nt.Wd.num{n}, ne))

def left.first(+a: Nat, +la: Gc.Le(40n, a), +xs: T.Slots(), +m: T.Mem(), +t: U32, +n: Nat, +lt: {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool}, +hc: Gc.Le(T.Len(xs), Qs.Count())) -> {Nt.Mem.get(Left(xs, m, a, Qs.Count(), t, n), Wk.First.at()) == Nt.Wd.num{n} : Nt.Wd}:
  +m1 = {Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Left(xs, m, a, Qs.Count(), t, n), Wk.First.at()), Nt.Mem.get(m1, Wk.First.at()), Nt.Wd.num{n}, Fe.free.same(True{}, xs, m1, a, Qs.Count(), Nu.Ticket(t), Wk.First.at(), lt, hc, Qr.low.out(Wk.First.at(), a, Qs.Count(), la, ({==}, ({==}, {==})))), Me.get.same(m, Wk.First.at(), Nt.Wd.num{n}))

def tail.of(+t: U32, +o: Qf.Item(), +rest: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Qf.Works(), +ss: H.Seens(), h: H.Nexts.seen(Con{H.Next{t, o}, rest}, cs, work, ss)) -> H.Nexts.seen(rest, cs, work, ss):
  (_, (_, x)) = h
  x

def lt.ss(+m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +ss: H.Seens(), +xs: T.Slots(), +i: Nat, +hh: H.Seens.held(ss, xs, m, new, old), +lt: {Nat.is_lt(i, T.Len(xs)) == True{} : Bool}) -> {Nat.is_lt(i, Ts.Len(ss)) == True{} : Bool}:
  %Ts.held.len(ss, xs, m, new, old, hh) : {Nat.is_lt(i, _) == True{} : Bool}
  lt

# the parts that do not look at the memory
def rest.seen(+cs: List<&2, Cu.Cut>, +ss: H.Seens(), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +hd: Qf.Differ(Con{H.Next{t, o}, rest}), +hs: H.Nexts.seen(Con{H.Next{t, o}, rest}, cs, work, ss), +ls: {Nat.is_lt(Nu.Ticket(t), Ts.Len(ss)) == True{} : Bool}) -> H.Nexts.seen(rest, cs, work, Ts.Free(True{}, ss, Nu.Ticket(t))):
  +ns = H.Nexts.names(rest)
  +h1 = {tail.of(t, o, rest, cs, work, ss, hs) : H.Nexts.seen(rest, cs, work, ss)}
  seen.same(rest, cs, work, ss, Ts.Free(True{}, ss, Nu.Ticket(t)), Qf.same.free(rest, True{}, ss, t, ls, Qf.fits.of(rest, cs, work, ss, h1), K.and.l(H.Names.miss(ns, t), H.Names.differ(ns), hd)), h1)

def rest.table(+m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +t: U32, +n: Nat, +lt: {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool}, +tb: H.Table(ss, xs, m, new, old, a, Qs.Count())) -> H.Table(Ts.Free(True{}, ss, Nu.Ticket(t)), Fe.Free(True{}, xs, Nu.Ticket(t)), Left(xs, m, a, Qs.Count(), t, n), new, old, a, Qs.Count()):
  Ts.table.free(True{}, ss, xs, Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), new, old, a, Qs.Count(), Nu.Ticket(t), Qs.lo.of(a, la), lt, low, Qr.low.table(ss, xs, m, new, old, a, Qs.Count(), la, low, Wk.First.at(), Nt.Wd.num{n}, ({==}, ({==}, {==})), tb))

def left.keeps(+m: T.Mem(), +xs: T.Slots(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +t: U32, +n: Nat, +hc: Gc.Le(T.Len(xs), Qs.Count()), +lt: {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool}) -> Ah.Keeps(m, new, old, Left(xs, m, a, Qs.Count(), t, n), new, old):
  +m1 = {Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}) : T.Mem()}
  Ah.keeps.trans(m, new, old, m1, new, old, Left(xs, m, a, Qs.Count(), t, n), new, old, Qr.low.quiet(m, new, old, a, Qs.Count(), la, low, Wk.First.at(), Nt.Wd.num{n}, ({==}, ({==}, {==}))), Ts.quiet.free(True{}, xs, m1, new, old, a, Qs.Count(), Nu.Ticket(t), Qs.lo.of(a, la), hc, lt, low))

# the words below 31
def left.words(k: Nat, +a: Nat, +la: Gc.Le(40n, a), +xs: T.Slots(), +m: T.Mem(), +t: U32, +n: Nat, +lt: {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool}, +hc: Gc.Le(T.Len(xs), Qs.Count()), +z: Nat, +le: Gc.Le(Nat.add(k, z), 31n)) ->
  {Hp.Mem.words(k, Left(xs, m, a, Qs.Count(), t, n), z) == Hp.Mem.words(k, m, z) : T.Mem()}:
  match k le:
    case 0n _: {==}
    case 1n+(+p) +le1:
      +m1 = {Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}) : T.Mem()}
      +o = {Left(xs, m, a, Qs.Count(), t, n) : T.Mem()}
      +hz = {K.le.trans(1n+z, 1n+Nat.add(p, z), 31n, L.le.up(p, z), le1) : Gc.Le(1n+z, 31n)}
      +e = {Equal.trans(Nt.Wd, Nt.Mem.get(o, z), Nt.Mem.get(m1, z), Nt.Mem.get(m, z), Fe.free.same(True{}, xs, m1, a, Qs.Count(), Nu.Ticket(t), z, lt, hc, Ev.out.low(z, a, Qs.Count(), K.le.trans(32n, 40n, a, {==}, la), hz)), Me.get.other(m, Wk.First.at(), z, Nt.Wd.num{n}, Me.ne.gt(Wk.First.at(), z, K.le.trans(1n+z, 31n, 36n, hz, {==})))) :
        {Nt.Mem.get(o, z) == Nt.Mem.get(m, z) : Nt.Wd}}
      %Equal.sym(Nt.Wd, Nt.Mem.get(o, z), Nt.Mem.get(m, z), e) : {Con{_, Hp.Mem.words(p, o, 1n+z)} == Con{Nt.Mem.get(m, z), Hp.Mem.words(p, m, 1n+z)} : T.Mem()}
      Equal.cong(T.Mem(), T.Mem(), l => Con{Nt.Mem.get(m, z), l}, Hp.Mem.words(p, o, 1n+z), Hp.Mem.words(p, m, 1n+z), left.words(p, a, la, xs, m, t, n, lt, hc, 1n+z, (%Equal.sym(Nat, Nat.add(p, 1n+z), 1n+Nat.add(p, z), K.add.succ(p, z)) : Gc.Le(_, 31n); le1)))

def three(+m: T.Mem(), +o: T.Mem(), +z: Nat, +e0: {Nt.Mem.get(o, z) == Nt.Mem.get(m, z) : Nt.Wd}, +e1: {Nt.Mem.get(o, 1n+z) == Nt.Mem.get(m, 1n+z) : Nt.Wd}, +e2: {Nt.Mem.get(o, 2n+z) == Nt.Mem.get(m, 2n+z) : Nt.Wd}) -> {Hp.Mem.words(3n, o, z) == Hp.Mem.words(3n, m, z) : T.Mem()}:
  %Equal.sym(Nt.Wd, Nt.Mem.get(o, z), Nt.Mem.get(m, z), e0) : {[_, Nt.Mem.get(o, 1n+z), Nt.Mem.get(o, 2n+z)] == [Nt.Mem.get(m, z), Nt.Mem.get(m, 1n+z), Nt.Mem.get(m, 2n+z)] : T.Mem()}
  %Equal.sym(Nt.Wd, Nt.Mem.get(o, 1n+z), Nt.Mem.get(m, 1n+z), e1) : {[Nt.Mem.get(m, z), _, Nt.Mem.get(o, 2n+z)] == [Nt.Mem.get(m, z), Nt.Mem.get(m, 1n+z), Nt.Mem.get(m, 2n+z)] : T.Mem()}
  %Equal.sym(Nt.Wd, Nt.Mem.get(o, 2n+z), Nt.Mem.get(m, 2n+z), e2) : {[Nt.Mem.get(m, z), Nt.Mem.get(m, 1n+z), _] == [Nt.Mem.get(m, z), Nt.Mem.get(m, 1n+z), Nt.Mem.get(m, 2n+z)] : T.Mem()}
  {==}

# FACT: all that Q.Left says
def left.stays(+m: T.Mem(), +xs: T.Slots(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +t: U32, +n: Nat, +hc: Gc.Le(T.Len(xs), Qs.Count()), +lt: {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool}) -> Q.Left(m, new, old, Left(xs, m, a, Qs.Count(), t, n)):
  +o = {Left(xs, m, a, Qs.Count(), t, n) : T.Mem()}
  (left.keeps(m, xs, new, old, a, la, low, t, n, hc, lt), (left.words(31n, a, la, xs, m, t, n, lt, hc, 0n, {==}),
    (three(m, o, 33n, left.low(a, la, xs, m, t, n, lt, hc, 33n, ({==}, ({==}, {==})), {==}), left.low(a, la, xs, m, t, n, lt, hc, 34n, ({==}, ({==}, {==})), {==}), left.low(a, la, xs, m, t, n, lt, hc, 35n, ({==}, ({==}, {==})), {==})),
      three(m, o, 37n, left.low(a, la, xs, m, t, n, lt, hc, 37n, ({==}, ({==}, {==})), {==}), left.low(a, la, xs, m, t, n, lt, hc, 38n, ({==}, ({==}, {==})), {==}), left.low(a, la, xs, m, t, n, lt, hc, 39n, ({==}, ({==}, {==})), {==})))))

# How it ends
# -----------

# no call is left: the step ends. l: the steps that are left
def Over(+b: Nat, +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +work: Qf.Works(), +m: T.Mem(), +l: Nat, +top: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(T.Mem(), n => Hp.Ex(Nat, k => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Gc.And({z == Gc.Fn.run(k, Nt.Fn.rt{Wk.Code.finish(b)}, [Nt.Wd.nil{}], R.St(n, r, g), fs) : Nt.Res}, Gc.And(Gc.And(Gc.Le(l, k), Gc.Le(1n+k, top)),
    Gc.And(H.Table(ss, xs, n, new, old, a, Qs.Count()), Gc.And(Qs.Has(got, work, cs, Nil{}, Nil{}, ss, n), Q.Left(m, new, old, n)))))))))

def Busied(+n: T.Mem()) -> T.Mem():
  Nt.Wds.set(n, Wk.Busy.at(), Nt.Wd.num{1n})

# or the call o starts, with the ticket t; those of qs wait
def Starts(+b: Nat, +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Pa.Offer, +qs: H.Nexts(), +m: T.Mem(), +l: Nat, +top: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(T.Mem(), n => Hp.Ex(Nat, k => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, st => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Gc.And({z == Nt.Ins.run(k, Wk.Ins.start(Rt.L(3n), 5n), Locs(t, st, w), R.St(n, r, g), fs) : Nt.Res}, Gc.And(Gc.And(Gc.Le(l, k), Gc.And(Gc.Le(k, top), Gc.Le(1n, k))),
    Gc.And(Hp.Ex(Fl.Val, v => Gc.And(H.Next.made(Some{o}, cs, v), Gc.And({Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(v), n, new, old, w)))),
      Gc.And(Gc.And(H.Table(ss, xs, n, new, old, a, Qs.Count()), H.Table(ss, xs, Busied(n), new, old, a, Qs.Count())), Gc.And(Qs.Has(got, work, cs, [H.Call{t, o}], qs, ss, Busied(n)), Gc.And({Nt.Mem.get(n, Wk.Ticket.at()) == S.Wd.u32(t) : Nt.Wd}, Q.Left(m, new, old, n)))))))))))))

def Went(qs: H.Nexts(), +b: Nat, +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +work: Qf.Works(), +m: T.Mem(), +l: Nat, +top: Nat, +z: Nt.Res) -> Data:
  match qs:
    case Nil{}: Over(b, a, r, g, new, old, cs, fs, got, work, m, l, top, z)
    case Con{H.Next{+t, Some{+o}}, +rest}: Starts(b, a, r, g, new, old, cs, fs, got, work, t, o, rest, m, l, top, z)
    case Con{H.Next{_, None{}}, +rest}: Went(rest, b, a, r, g, new, old, cs, fs, got, work, m, l, top, z)

def went.move(qs: H.Nexts(), +b: Nat, +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +work: Qf.Works(), +m: T.Mem(), +m2: T.Mem(), +l: Nat, +top: Nat, +z: Nt.Res, +z2: Nt.Res, +e: {z == z2 : Nt.Res}, +kp: Q.Left(m, new, old, m2),
  h: Went(qs, b, a, r, g, new, old, cs, fs, got, work, m2, l, top, z2)) -> Went(qs, b, a, r, g, new, old, cs, fs, got, work, m, l, top, z):
  match qs h:
    case Nil{} Tuple{+n, Tuple{+k, Tuple{+ss, Tuple{+xs, Tuple{+e1, Tuple{le, Tuple{tb, Tuple{hs, k2}}}}}}}}:
      (n, (k, (ss, (xs, (Equal.trans(Nt.Res, z, z2, Gc.Fn.run(k, Nt.Fn.rt{Wk.Code.finish(b)}, [Nt.Wd.nil{}], R.St(n, r, g), fs), e, e1), (le, (tb, (hs, Sy.left.trans(m, m2, n, new, old, kp, k2)))))))))
    case Con{H.Next{+t, Some{+o}}, +rest} Tuple{+n, Tuple{+k, Tuple{+w, Tuple{+st, Tuple{+ss, Tuple{+xs, Tuple{+e1, Tuple{le, Tuple{hv, Tuple{tb, Tuple{hs, Tuple{et, k2}}}}}}}}}}}}:
      (n, (k, (w, (st, (ss, (xs, (Equal.trans(Nt.Res, z, z2, Nt.Ins.run(k, Wk.Ins.start(Rt.L(3n), 5n), Locs(t, st, w), R.St(n, r, g), fs), e, e1), (le, (hv, (tb, (hs, (et, Sy.left.trans(m, m2, n, new, old, kp, k2)))))))))))))
    case Con{H.Next{_, None{}}, +rest} h1: went.move(rest, b, a, r, g, new, old, cs, fs, got, work, m, m2, l, top, z, z2, e, kp, h1)

# The first call
# --------------

def first.fits(rest: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Qf.Works(), +ss: H.Seens(), +a: Nat, +end: Nat, +g: Hp.Eng, +p: R.Place(a, Qs.Count(), end, g), +la: Gc.Le(40n, a), h: H.Nexts.seen(rest, cs, work, ss)) -> {Nt.Nat.fits(H.Nexts.first(rest)) == True{} : Bool}:
  match rest h:
    case Nil{} _: {==}
    case Con{H.Next{+u, _}, _} Tuple{Tuple{+lt, _}, _}: Qs.fits.one(u, a, end, g, p, la, lt)

def room.of(+t: U32, +o: Qf.Item(), +rest: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Qf.Works(), +ss: H.Seens(), h: H.Nexts.seen(Con{H.Next{t, o}, rest}, cs, work, ss)) -> Gc.Le(1n+U32.to_nat(t), Nu.Room()):
  ((x, _), _) = h
  x

def work.of(+t: U32, +o: Qf.Item(), +rest: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Qf.Works(), +ss: H.Seens(), h: H.Nexts.seen(Con{H.Next{t, o}, rest}, cs, work, ss)) -> {Pr.Table.get(~Pa.Offer, work, t) == o : Qf.Item()}:
  ((_, x), _) = h
  x

def busy.now(t: U32, +o: Pa.Offer, +m: T.Mem(), +e1: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{1n} : Nt.Wd}, e2: {Nt.Mem.get(m, Wk.Ticket.at()) == S.Wd.u32(t) : Nt.Wd}) -> H.Busy.has([H.Call{t, o}], m):
  match t e2:
    case U32{_} e: (e1, e)

# FACT: nobody needs it
def first.skip(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +fr: Free(r, end), +here: Qr.Found(Next(b, a, Qs.Count()), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: Qf.Differ(Con{H.Next{t, o}, rest}), +hb: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t, o}, rest}, m), +hs: H.Nexts.seen(Con{H.Next{t, o}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t, o}, rest}, 0n, True{}), +v: Fl.Val, +w: Nt.Wd, +ex: {T.At(xs, Nu.Ticket(t)) == Ql.Full(H.Nexts.first(rest), w) : T.Slot()}, +md: H.Next.made(o, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +q: Nat, +more: Freed(b, q, xs, m, r, g, a, Qs.Count(), fs, t, H.Nexts.first(rest)), +no: {o == None{} : Qf.Item()}) -> {Run(b, 1n+q, m, r, g, fs) == Run(b, q, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), r, g, fs) : Nt.Res}:
  +n = H.Nexts.first(rest)
  +lr = {room.of(t, o, rest, cs, work, ss, hs) : Gc.Le(1n+U32.to_nat(t), Nu.Room())}
  +lt = {lt.xs(xs, Nu.Ticket(t), n, w, ex) : {Nat.is_lt(Nu.Ticket(t), T.Len(xs)) == True{} : Bool}}
  +z = Run(b, q, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), r, g, fs)
  run.first(b, q, xs, m, r, g, a, Qs.Count(), end, p, la, fs, here, free, trim, fr, t, n, Qs.tb.table(m, ss, xs, new, old, a, tb), Qs.tb.table(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), ss, xs, new, old, a, Qr.low.table(ss, xs, m, new, old, a, Qs.Count(), la, low, Wk.First.at(), Nt.Wd.num{n}, ({==}, ({==}, {==})), tb)), w, hf, ex, lt, Qs.fits.own(t, a, end, g, p, la, lr), first.fits(rest, cs, work, ss, a, end, g, p, la, tail.of(t, o, rest, cs, work, ss, hs)), more, z, tail.skip(b, q, t, n, w, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), r, g, fs, z, none.nil(v, m, new, old, w, (%no : H.Next.made(_, cs, v); md), hv), {==}))

# FACT: somebody needs it
def first.start(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +fr: Free(r, end), +here: Qr.Found(Next(b, a, Qs.Count()), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Pa.Offer, +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: Qf.Differ(Con{H.Next{t, Some{o}}, rest}), +hb: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t, Some{o}}, rest}, m), +hs: H.Nexts.seen(Con{H.Next{t, Some{o}}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t, Some{o}}, rest}, 0n, True{}), +v: Fl.Val, +w: Nt.Wd, +ex: {T.At(xs, Nu.Ticket(t)) == Ql.Full(H.Nexts.first(rest), w) : T.Slot()}, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +q: Nat, +l: Nat, +top: Nat, +more: Freed(b, q, xs, m, r, g, a, Qs.Count(), fs, t, H.Nexts.first(rest)), +lq: Gc.Le(l, 1n+q), +uq: Gc.Le(1n+q, top)) -> Starts(b, a, r, g, new, old, cs, fs, got, work, t, o, rest, m, l, top, Run(b, 1n+q, m, r, g, fs)):
  +n = H.Nexts.first(rest)
  +i = Nu.Ticket(t)
  +hc = {Qs.tb.len(m, ss, xs, new, old, a, tb) : Gc.Le(T.Len(xs), Qs.Count())}
  +lr = {room.of(t, Some{o}, rest, cs, work, ss, hs) : Gc.Le(1n+U32.to_nat(t), Nu.Room())}
  +lt = {lt.xs(xs, i, n, w, ex) : {Nat.is_lt(i, T.Len(xs)) == True{} : Bool}}
  +ls = {lt.ss(m, new, old, ss, xs, i, Qs.tb.held(m, ss, xs, new, old, a, tb), lt) : {Nat.is_lt(i, Ts.Len(ss)) == True{} : Bool}}
  +m2 = {Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)) : T.Mem()}
  +ut = {S.Wd.u32(t) : Nt.Wd}
  +u1 = {Nt.Wd.num{1n} : Nt.Wd}
  +m3 = {Nt.Wds.set(m2, Wk.Ticket.at(), ut) : T.Mem()}
  +m4 = {Busied(m3) : T.Mem()}
  +ot = {({==}, ({==}, {==})) : Qr.Own(Wk.Ticket.at())}
  +ob = {({==}, ({==}, {==})) : Qr.Own(Wk.Busy.at())}
  +z = Nt.Ins.run(1n+q, Wk.Ins.start(Rt.L(3n), 5n), Locs(t, n, w), R.St(m3, r, g), fs)
  +kp = {Ah.keeps.trans(m, new, old, m2, new, old, m3, new, old, left.keeps(m, xs, new, old, a, la, low, t, n, hc, lt), Qr.low.quiet(m2, new, old, a, Qs.Count(), la, low, Wk.Ticket.at(), ut, ot)) : Ah.Keeps(m, new, old, m3, new, old)}
  +t2 = {rest.table(m, ss, xs, new, old, a, la, low, t, n, lt, tb) : H.Table(Ts.Free(True{}, ss, Nu.Ticket(t)), Fe.Free(True{}, xs, Nu.Ticket(t)), m2, new, old, a, Qs.Count())}
  +t3 = {Qr.low.table(Ts.Free(True{}, ss, Nu.Ticket(t)), Fe.Free(True{}, xs, Nu.Ticket(t)), m2, new, old, a, Qs.Count(), la, low, Wk.Ticket.at(), ut, ot, t2) : H.Table(Ts.Free(True{}, ss, Nu.Ticket(t)), Fe.Free(True{}, xs, Nu.Ticket(t)), m3, new, old, a, Qs.Count())}
  +e32 = {Me.get.same(m2, Wk.Ticket.at(), ut) : {Nt.Mem.get(m3, Wk.Ticket.at()) == ut : Nt.Wd}}
  +e36 = {Equal.trans(Nt.Wd, Nt.Mem.get(m4, Wk.First.at()), Nt.Mem.get(m3, Wk.First.at()), Nt.Wd.num{n}, Me.get.other(m3, Wk.Busy.at(), Wk.First.at(), u1, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(m3, Wk.First.at()), Nt.Mem.get(m2, Wk.First.at()), Nt.Wd.num{n}, Me.get.other(m2, Wk.Ticket.at(), Wk.First.at(), ut, {==}), left.first(a, la, xs, m, t, n, lt, hc))) : {Nt.Mem.get(m4, Wk.First.at()) == Nt.Wd.num{n} : Nt.Wd}}
  +e37 = {Equal.trans(Nt.Wd, Nt.Mem.get(m4, Wk.Last.at()), Nt.Mem.get(m3, Wk.Last.at()), Nt.Mem.get(m, Wk.Last.at()), Me.get.other(m3, Wk.Busy.at(), Wk.Last.at(), u1, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(m3, Wk.Last.at()), Nt.Mem.get(m2, Wk.Last.at()), Nt.Mem.get(m, Wk.Last.at()), Me.get.other(m2, Wk.Ticket.at(), Wk.Last.at(), ut, {==}), left.low(a, la, xs, m, t, n, lt, hc, Wk.Last.at(), ({==}, ({==}, {==})), {==}))) : {Nt.Mem.get(m4, Wk.Last.at()) == Nt.Mem.get(m, Wk.Last.at()) : Nt.Wd}}
  (m3, (1n+q, (w, (n, (Ts.Free(True{}, ss, Nu.Ticket(t)), (Fe.Free(True{}, xs, Nu.Ticket(t)), (run.first(b, q, xs, m, r, g, a, Qs.Count(), end, p, la, fs, here, free, trim, fr, t, n, Qs.tb.table(m, ss, xs, new, old, a, tb), Qs.tb.table(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), ss, xs, new, old, a, Qr.low.table(ss, xs, m, new, old, a, Qs.Count(), la, low, Wk.First.at(), Nt.Wd.num{n}, ({==}, ({==}, {==})), tb)), w, hf, ex, lt, Qs.fits.own(t, a, end, g, p, la, lr), first.fits(rest, cs, work, ss, a, end, g, p, la, tail.of(t, Some{o}, rest, cs, work, ss, hs)), more, z, tail.start(b, q, t, n, w, m2, r, g, a, Qs.Count(), end, p, la, fs, next.nil(o, cs, v, m, new, old, w, md, hv))),
    ((lq, (uq, K.le.of_zero(q))), ((v, (md, (gv, Ah.keep(Re.Tree.of(v), m, new, old, m3, new, old, kp, w, hv)))), ((t3, Qr.low.table(Ts.Free(True{}, ss, Nu.Ticket(t)), Fe.Free(True{}, xs, Nu.Ticket(t)), m3, new, old, a, Qs.Count(), la, low, Wk.Busy.at(), u1, ob, t3)),
      ((Ts.got.free(got, cs, True{}, ss, i, ls, hg), (({==}, hd), ((busy.now(t, o, m4, Me.get.same(m3, Wk.Busy.at(), u1), Equal.trans(Nt.Wd, Nt.Mem.get(m4, Wk.Ticket.at()), Nt.Mem.get(m3, Wk.Ticket.at()), ut, Me.get.other(m3, Wk.Busy.at(), Wk.Ticket.at(), u1, {==}), e32)), (e36, Qc.last.keep(rest, m, m4, e37, last.rest(rest, t, Some{o}, m, hl)))),
          (((work.of(t, Some{o}, rest, cs, work, ss, hs), Unit{}), Unit{}), (rest.seen(cs, ss, got, work, t, Some{o}, rest, hd, hs, ls), only.free(ss, t, Some{o}, rest, hn)))))),
        (e32, (kp, Sy.rests.trans(m, m2, m3, K.p2.snd(Ah.Keeps(m, new, old, m2, new, old), Q.Rests(m, m2), left.stays(m, xs, new, old, a, la, low, t, n, hc, lt)), Sy.rests.ticket(m2, ut)))))))))))))))

# The loop
# --------

def fuel(+n: Nat, +c: Nat, +x: Nat, +l: Nat, +q: Nat, +hc: Gc.Le(x, c), +h: Gc.Le(Nat.add(n, 3n+Nat.add(c, l)), q)) -> Gc.And(Gc.Le(2n+x, q), Gc.Le(l, 1n+q)):
  (L.lin([n, c, x, l, q], L.P{L.C{2n}, L.V{2n}}, L.V{4n}, [L.F{L.V{2n}, L.V{1n}}, L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{3n}}}}, L.V{4n}}], (hc, (h, Unit{})), {==}),
    L.lin([n, c, x, l, q], L.V{3n}, L.P{L.C{1n}, L.V{4n}}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{3n}}}}, L.V{4n}}], (h, Unit{}), {==}))

def fuel.end(+c: Nat, +l: Nat, +q: Nat, +h: Gc.Le(3n+Nat.add(c, l), 1n+q)) -> Gc.Le(l, q):
  L.lin([c, l, q], L.V{1n}, L.V{2n}, [L.F{L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}}], (h, Unit{}), {==})

def Slot.open(+t: U32, +o: Qf.Item(), +rest: H.Nexts(), +cs: List<&2, Cu.Cut>, +xs: T.Slots(), +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots()) -> Data:
  Hp.Ex(Fl.Val, v => Hp.Ex(Nt.Wd, w => Gc.And({T.At(xs, Nu.Ticket(t)) == Ql.Full(H.Nexts.first(rest), w) : T.Slot()}, Gc.And(H.Next.made(o, cs, v), Gc.And({Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(v), m, new, old, w))))))

def open.of(+t: U32, +o: Qf.Item(), +rest: H.Nexts(), +cs: List<&2, Cu.Cut>, +xs: T.Slots(), +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +v: Fl.Val, +md: H.Next.made(o, cs, v),
  h: Hp.Ex(Nt.Wd, w => Gc.And({T.At(xs, Nu.Ticket(t)) == Ql.Full(H.Nexts.first(rest), w) : T.Slot()}, Gc.And({Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(v), m, new, old, w))))) -> Slot.open(t, o, rest, cs, xs, m, new, old):
  (+w, (ex, more)) = h
  (v, (w, (ex, (md, more))))

# the slot of the first call
def opened(+t: U32, +o: Qf.Item(), +rest: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Qf.Works(), +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +hh: H.Seens.held(ss, xs, m, new, old), h: H.Nexts.seen(Con{H.Next{t, o}, rest}, cs, work, ss)) -> Slot.open(t, o, rest, cs, xs, m, new, old):
  match h:
    case Tuple{_, Tuple{Tuple{+v, Tuple{+e, +md}}, _}}:
      +i = Nu.Ticket(t)
      open.of(t, o, rest, cs, xs, m, new, old, v, md, slot.open(T.At(xs, i), H.Nexts.first(rest), v, m, new, old, (%e : H.Seen.held(_, T.At(xs, i), m, new, old); Ts.held.at(ss, xs, i, m, new, old, hh))))

def start.of(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +fr: Free(r, end), +here: Qr.Found(Next(b, a, Qs.Count()), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Pa.Offer, +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: Qf.Differ(Con{H.Next{t, Some{o}}, rest}), +hb: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t, Some{o}}, rest}, m), +hs: H.Nexts.seen(Con{H.Next{t, Some{o}}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t, Some{o}}, rest}, 0n, True{}), +q: Nat, +l: Nat, +top: Nat, +more: Freed(b, q, xs, m, r, g, a, Qs.Count(), fs, t, H.Nexts.first(rest)), +lq: Gc.Le(l, 1n+q), +uq: Gc.Le(1n+q, top), h: Slot.open(t, Some{o}, rest, cs, xs, m, new, old)) -> Starts(b, a, r, g, new, old, cs, fs, got, work, t, o, rest, m, l, top, Run(b, 1n+q, m, r, g, fs)):
  (+v, (+w, (+ex, (+md, (+gv, +hv))))) = h
  first.start(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, o, rest, hg, hd, hb, hf, hl, hs, hn, v, w, ex, md, gv, hv, q, l, top, more, lq, uq)

# what is needed for the next round, after a call that nobody needs
def Skipped(+b: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +got: Pr.Blocks(), +t: U32, +rest: H.Nexts(), +q: Nat) -> Data:
  +m2 = {Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)) : T.Mem()}
  Gc.And({Run(b, 1n+q, m, r, g, fs) == Run(b, q, m2, r, g, fs) : Nt.Res}, Gc.And(Q.Left(m, new, old, m2), Gc.And({Nt.Mem.get(m2, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, Gc.And({Nt.Mem.get(m2, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(rest)} : Nt.Wd}, Gc.And(H.Last.has(rest, m2),
    Gc.And(H.Table(Ts.Free(True{}, ss, Nu.Ticket(t)), Fe.Free(True{}, xs, Nu.Ticket(t)), m2, new, old, a, Qs.Count()), {Nat.is_lt(Nu.Ticket(t), Ts.Len(ss)) == True{} : Bool}))))))

def skip.of(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +fr: Free(r, end), +here: Qr.Found(Next(b, a, Qs.Count()), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: Qf.Differ(Con{H.Next{t, o}, rest}), +hb: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t, o}, rest}, m), +hs: H.Nexts.seen(Con{H.Next{t, o}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t, o}, rest}, 0n, True{}), +q: Nat, +more: Freed(b, q, xs, m, r, g, a, Qs.Count(), fs, t, H.Nexts.first(rest)), +no: {o == None{} : Qf.Item()}, h: Slot.open(t, o, rest, cs, xs, m, new, old)) -> Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q):
  match h:
    case Tuple{+v, Tuple{+w, Tuple{+ex, Tuple{+md, Tuple{+gv, +hv}}}}}:
      +n = H.Nexts.first(rest)
      +i = Nu.Ticket(t)
      +hc = {Qs.tb.len(m, ss, xs, new, old, a, tb) : Gc.Le(T.Len(xs), Qs.Count())}
      +lt = {lt.xs(xs, i, n, w, ex) : {Nat.is_lt(i, T.Len(xs)) == True{} : Bool}}
      +m2 = {Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)) : T.Mem()}
      (first.skip(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, o, rest, hg, hd, hb, hf, hl, hs, hn, v, w, ex, md, gv, hv, q, more, no), (left.stays(m, xs, new, old, a, la, low, t, n, hc, lt),
        (Equal.trans(Nt.Wd, Nt.Mem.get(m2, Wk.Busy.at()), Nt.Mem.get(m, Wk.Busy.at()), Nt.Wd.num{0n}, left.low(a, la, xs, m, t, n, lt, hc, Wk.Busy.at(), ({==}, ({==}, {==})), {==}), hb), (left.first(a, la, xs, m, t, n, lt, hc),
          (Qc.last.keep(rest, m, m2, left.low(a, la, xs, m, t, n, lt, hc, Wk.Last.at(), ({==}, ({==}, {==})), {==}), last.rest(rest, t, o, m, hl)), (rest.table(m, ss, xs, new, old, a, la, low, t, n, lt, tb), lt.ss(m, new, old, ss, xs, i, Qs.tb.held(m, ss, xs, new, old, a, tb), lt)))))))

def part.eq(+b: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +got: Pr.Blocks(), +t: U32, +rest: H.Nexts(), +q: Nat, h: Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q)) -> {Run(b, 1n+q, m, r, g, fs) == Run(b, q, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), r, g, fs) : Nt.Res}:
  (x, _) = h
  x

def part.keeps(+b: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +got: Pr.Blocks(), +t: U32, +rest: H.Nexts(), +q: Nat, h: Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q)) -> Q.Left(m, new, old, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest))):
  (_, (x, _)) = h
  x

def part.busy(+b: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +got: Pr.Blocks(), +t: U32, +rest: H.Nexts(), +q: Nat, h: Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q)) -> {Nt.Mem.get(Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}:
  (_, (_, (x, _))) = h
  x

def part.first(+b: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +got: Pr.Blocks(), +t: U32, +rest: H.Nexts(), +q: Nat, h: Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q)) -> {Nt.Mem.get(Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), Wk.First.at()) == Nt.Wd.num{H.Nexts.first(rest)} : Nt.Wd}:
  (_, (_, (_, (x, _)))) = h
  x

def part.last(+b: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +got: Pr.Blocks(), +t: U32, +rest: H.Nexts(), +q: Nat, h: Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q)) -> H.Last.has(rest, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest))):
  (_, (_, (_, (_, (x, _))))) = h
  x

def part.table(+b: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +got: Pr.Blocks(), +t: U32, +rest: H.Nexts(), +q: Nat, h: Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q)) -> H.Table(Ts.Free(True{}, ss, Nu.Ticket(t)), Fe.Free(True{}, xs, Nu.Ticket(t)), Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), new, old, a, Qs.Count()):
  (_, (_, (_, (_, (_, (x, _)))))) = h
  x

def part.ls(+b: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +got: Pr.Blocks(), +t: U32, +rest: H.Nexts(), +q: Nat, h: Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q)) -> {Nat.is_lt(Nu.Ticket(t), Ts.Len(ss)) == True{} : Bool}:
  (_, (_, (_, (_, (_, (_, x)))))) = h
  x

# The slot gets free
# ------------------

# FACT: with enough steps
def freed.le(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +q: Nat, +le: Gc.Le(2n+T.Len(xs), q), h: Slot.open(t, o, rest, cs, xs, m, new, old)) -> Freed(b, q, xs, m, r, g, a, Qs.Count(), fs, t, H.Nexts.first(rest)):
  match h:
    case Tuple{+v, Tuple{+w, Tuple{+ex, _}}}:
      +n = H.Nexts.first(rest)
      Fe.free.run(True{}, q, Wk.Code.slots(b), xs, Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), r, g, a, Qs.Count(), end, p, fs, free, trim, Nu.Ticket(t), lt.xs(xs, Nu.Ticket(t), n, w, ex),
        Qs.tb.table(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), ss, xs, new, old, a, Qr.low.table(ss, xs, m, new, old, a, Qs.Count(), la, low, Wk.First.at(), Nt.Wd.num{n}, ({==}, ({==}, {==})), tb)), le)

# more steps do not change how a function ends
def fn.more(+n: Nat, +k: Nat, +f: Nt.Fn, +ws: T.Mem(), +s: Nt.State, +fs: R.Funs()) -> Mo.Same(Gc.Fn.run(n, f, ws, s, fs), Gc.Fn.run(Nat.add(n, k), f, ws, s, fs)):
  Mo.same.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(n, c, ws, s, fs), c => Nt.Ins.run(Nat.add(n, k), c, ws, s, fs), +c => Mo.more.go(n, c, k, ws, s, fs))

# too few steps, or it does so
def Frees(+b: Nat, +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs(), +m: T.Mem(), +xs: T.Slots(), +t: U32, +rest: H.Nexts(), +q: Nat) -> Data:
  Gc.Alt(Gc.And({Free.res(b, q, m, r, g, fs, t, H.Nexts.first(rest)) == Nt.Res.more{} : Nt.Res}, Gc.Lt(q, 2n+T.Len(xs))), Freed(b, q, xs, m, r, g, a, Qs.Count(), fs, t, H.Nexts.first(rest)))

def frees.of(+b: Nat, +q: Nat, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +fs: R.Funs(), +t: U32, +rest: H.Nexts(), +lt: Gc.Lt(q, 2n+T.Len(xs)), +k: Nat, +f: Freed(b, Nat.add(q, k), xs, m, r, g, a, Qs.Count(), fs, t, H.Nexts.first(rest)), h: Mo.Same(Free.res(b, q, m, r, g, fs, t, H.Nexts.first(rest)), Free.res(b, Nat.add(q, k), m, r, g, fs, t, H.Nexts.first(rest)))) -> Frees(b, a, r, g, fs, m, xs, t, rest, q):
  match h:
    case Inl{+e}: Inl{(e, lt)}
    case Inr{+e}: Inr{Equal.trans(Nt.Res, Free.res(b, q, m, r, g, fs, t, H.Nexts.first(rest)), Free.res(b, Nat.add(q, k), m, r, g, fs, t, H.Nexts.first(rest)), Nt.Res.ret{Nt.Wd.num{0n}, R.St(Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), r, g)}, Equal.sym(Nt.Res, Free.res(b, Nat.add(q, k), m, r, g, fs, t, H.Nexts.first(rest)), Free.res(b, q, m, r, g, fs, t, H.Nexts.first(rest)), e), f)}

def freed.if(ok: Bool, +b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +q: Nat, +e: {Nat.is_lt(q, 2n+T.Len(xs)) == ok : Bool}, +h: Slot.open(t, o, rest, cs, xs, m, new, old)) -> Frees(b, a, r, g, fs, m, xs, t, rest, q):
  match ok e:
    case False{} +e1: Inr{freed.le(b, a, end, r, g, new, old, cs, fs, la, low, p, free, trim, m, ss, xs, tb, t, o, rest, q, K.lt.not(q, 2n+T.Len(xs), e1), h)}
    case True{} +e1:
      +k = {2n+T.Len(xs) : Nat}
      frees.of(b, q, xs, m, r, g, a, fs, t, rest, e1, k, freed.le(b, a, end, r, g, new, old, cs, fs, la, low, p, free, trim, m, ss, xs, tb, t, o, rest, Nat.add(q, k), L.le.up(q, k), h), fn.more(q, k, Nt.Fn.rt{Ss.Code.free(Wk.Code.slots(b))}, [Nt.Wd.num{Nu.Ticket(t)}], R.St(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{H.Nexts.first(rest)}), r, g), fs))

# FACT: with any number of steps
def freed(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +q: Nat, +h: Slot.open(t, o, rest, cs, xs, m, new, old)) -> Frees(b, a, r, g, fs, m, xs, t, rest, q):
  freed.if(Nat.is_lt(q, 2n+T.Len(xs)), b, a, end, r, g, new, old, cs, fs, la, low, p, free, trim, m, ss, xs, tb, t, o, rest, q, {==}, h)

# FACT: next, for a talk whose parts are known
def next.at(qs: H.Nexts(), q: Nat, +b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +fr: Free(r, end), +here: Qr.Found(Next(b, a, Qs.Count()), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +hg: H.Got.seen(got, cs, ss), +hd: Qf.Differ(qs), +hb: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +l: Nat, +top: Nat, +hu: Gc.Le(q, top), +fu: Gc.Le(Nat.add(List.length(&2, H.Next, qs), 3n+Nat.add(Qs.Count(), l)), q)) -> Went(qs, b, a, r, g, new, old, cs, fs, got, work, m, l, top, Run(b, q, m, r, g, fs)):
  match qs q hd hf hl hs hn hu fu:
    case Nil{} 0n _ _ _ _ _ _ fu1: K.ff(Over(b, a, r, g, new, old, cs, fs, got, work, m, l, top, Run(b, 0n, m, r, g, fs)), fu1)
    case Nil{} 1n+(+q1) _ +hf1 _ _ +hn1 +hu1 +fu1:
      (m, (q1, (ss, (xs, (run.done(b, q1, m, r, g, a, Qs.Count(), end, p, la, fs, here, fr, hf1), ((fuel.end(Qs.Count(), l, q1, fu1), hu1), (tb, ((hg, (({==}, {==}), ((hb, (hf1, Unit{})), ((Unit{}, Unit{}), (Unit{}, hn1))))), Sy.left.refl(m, new, old)))))))))
    case Con{H.Next{+t, Some{+o}}, +rest} 0n _ _ _ _ _ _ fu1: K.ff(Starts(b, a, r, g, new, old, cs, fs, got, work, t, o, rest, m, l, top, Run(b, 0n, m, r, g, fs)), fu1)
    case Con{H.Next{+t, Some{+o}}, +rest} 1n+(+q1) +hd1 +hf1 +hl1 +hs1 +hn1 +hu1 +fu1:
      +hc = {Qs.tb.len(m, ss, xs, new, old, a, tb) : Gc.Le(T.Len(xs), Qs.Count())}
      +y = fuel(List.length(&2, H.Next, rest), Qs.Count(), T.Len(xs), l, q1, hc, fu1)
      start.of(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, o, rest, hg, hd1, hb, hf1, hl1, hs1, hn1, q1, l, top, freed.le(b, a, end, r, g, new, old, cs, fs, la, low, p, free, trim, m, ss, xs, tb, t, Some{o}, rest, q1, K.p2.fst(Gc.Le(2n+T.Len(xs), q1), Gc.Le(l, 1n+q1), y), opened(t, Some{o}, rest, cs, work, ss, xs, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb), hs1)), K.p2.snd(Gc.Le(2n+T.Len(xs), q1), Gc.Le(l, 1n+q1), y), hu1,
        opened(t, Some{o}, rest, cs, work, ss, xs, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb), hs1))
    case Con{H.Next{+t, None{}}, +rest} 0n _ _ _ _ _ _ fu1: K.ff(Went(rest, b, a, r, g, new, old, cs, fs, got, work, m, l, top, Run(b, 0n, m, r, g, fs)), fu1)
    case Con{H.Next{+t, None{}}, +rest} 1n+(+q1) +hd1 +hf1 +hl1 +hs1 +hn1 +hu1 +fu1:
      +hc = {Qs.tb.len(m, ss, xs, new, old, a, tb) : Gc.Le(T.Len(xs), Qs.Count())}
      +y = fuel(List.length(&2, H.Next, rest), Qs.Count(), T.Len(xs), l, q1, hc, fu1)
      +ns = H.Nexts.names(rest)
      +m2 = {Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)) : T.Mem()}
      +ss2 = {Ts.Free(True{}, ss, Nu.Ticket(t)) : H.Seens()}
      +xs2 = {Fe.Free(True{}, xs, Nu.Ticket(t)) : T.Slots()}
      +z1 = Run(b, 1n+q1, m, r, g, fs)
      +z2 = Run(b, q1, m2, r, g, fs)
      +k = {skip.of(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, None{}, rest, hg, hd1, hb, hf1, hl1, hs1, hn1, q1, freed.le(b, a, end, r, g, new, old, cs, fs, la, low, p, free, trim, m, ss, xs, tb, t, None{}, rest, q1, K.p2.fst(Gc.Le(2n+T.Len(xs), q1), Gc.Le(l, 1n+q1), y), opened(t, None{}, rest, cs, work, ss, xs, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb), hs1)), {==}, opened(t, None{}, rest, cs, work, ss, xs, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb), hs1)) : Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1)}
      +ls = {part.ls(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k) : {Nat.is_lt(Nu.Ticket(t), Ts.Len(ss)) == True{} : Bool}}
      went.move(rest, b, a, r, g, new, old, cs, fs, got, work, m, m2, l, top, z1, z2, part.eq(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k), part.keeps(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k),
        next.at(rest, q1, b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m2, ss2, xs2, part.table(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k), got, work, Ts.got.free(got, cs, True{}, ss, Nu.Ticket(t), ls, hg), K.and.r(H.Names.miss(ns, t), H.Names.differ(ns), hd1), part.busy(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k), part.first(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k), part.last(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k),
          rest.seen(cs, ss, got, work, t, None{}, rest, hd1, hs1, ls), only.free(ss, t, None{}, rest, hn1), l, top, K.le.trans(q1, 1n+q1, top, L.le.up(1n, q1), hu1), fu1))

# with any number of steps: too few, or as before
def Any(+qs: H.Nexts(), +q: Nat, +b: Nat, +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +work: Qf.Works(), +m: T.Mem(), +l: Nat, +top: Nat, +z: Nt.Res) -> Data:
  Gc.Alt(Gc.And({z == Nt.Res.more{} : Nt.Res}, Gc.Lt(q, Nat.add(List.length(&2, H.Next, qs), 3n+Qs.Count()))), Went(qs, b, a, r, g, new, old, cs, fs, got, work, m, l, top, z))

def Other(+b: Nat, +a: Nat, +c: Nat) -> Nt.Ins:
  +sl = {Ss.Slots{a, c} : Ss.Slots}
  +d5 = Ss.Slot.free(Wk.Code.slots(b), Rt.L(1n), Tail(b))
  +d4 = Ma.Low.put(Wk.First.at(), After(), d5)
  +d3 = {Nt.Ins.let{Ss.Slot.value(sl, Rt.L(1n)), d4} : Nt.Ins}
  +d2 = {Nt.Ins.let{Ss.Slot.state(sl, Rt.L(1n)), d3} : Nt.Ins}
  +d1 = {Nt.Ins.let{Ss.Slot.ticket(Rt.L(0n)), d2} : Nt.Ins}
  Nt.Ins.let{Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Ma.Low.get(Wk.First.at()), Rt.N(1n))), d1}

def More(+b: Nat, +a: Nat, +c: Nat) -> Nt.Ins:
  Rt.Eq(Ma.Low.get(Wk.First.at()), Rt.N(0n), Rt.Go(Wk.Code.finish(b), [Rt.W(Nt.Wd.nil{})]), Other(b, a, c))

def nil.zero(+b: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +here: Qr.Found(Next(b, a, c), fs), +fr: Free(r, end), +e: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{0n} : Nt.Wd}) -> {Run(b, 0n, m, r, g, fs) == Nt.Res.more{} : Nt.Res}:
  +y0 = Rt.Go(Wk.Code.finish(b), [Rt.W(Nt.Wd.nil{})])
  +col = {Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(0n)}, Sl.Exp.locs(0n, 0n, [Nt.Exp.imm{Nt.Wd.num{2n}}, Nt.Exp.imm{Nt.Wd.hdr{0n, Nt.Fn.rt{Wk.Code.next(b)}}}])} : Nt.Ins}
  +s = R.St(m, r, g)
  fun.zero(Next(b, a, c), Nil{}, s, fs, Nt.Res.more{}, here, {==},
    if.zero(False{}, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{2n}}}, col, More(b, a, c), Nil{}, s, fs, Nt.Res.more{}, free.test(r, m, g, end, cap.is(a, c, end, g, p), fr),
      if.zero(True{}, Nt.Test.eq{}, Ma.Low.get(Wk.First.at()), Rt.N(0n), y0, Other(b, a, c), Nil{}, s, fs, Nt.Res.more{}, first.test(m, r, g, a, c, end, p, la, Nil{}, 0n, e), {==})))

# the bound for one round
def few.up(+n: Nat, +c: Nat, +x: Nat, +q: Nat, +hx: Gc.Le(x, c), +lt: Gc.Lt(q, 2n+x)) -> Gc.Lt(1n+q, 1n+Nat.add(n, 3n+c)):
  K.le.lt(1n+q, 1n+Nat.add(n, 3n+c), L.lin([n, c, x, q], L.P{L.C{2n}, L.V{3n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}}, [L.F{L.V{2n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.P{L.C{2n}, L.V{2n}}}], (hx, (K.lt.le(q, 2n+x, lt), Unit{})), {==}))

def few.zero(+n: Nat, +c: Nat) -> Gc.Lt(0n, 1n+Nat.add(n, 3n+c)):
  {==}

# FACT: too few steps for the slot of the first call
def first.few(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +fr: Free(r, end), +here: Qr.Found(Next(b, a, Qs.Count()), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: Qf.Differ(Con{H.Next{t, o}, rest}), +hb: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t, o}, rest}, m), +hs: H.Nexts.seen(Con{H.Next{t, o}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t, o}, rest}, 0n, True{}), +q: Nat, +few: {Free.res(b, q, m, r, g, fs, t, H.Nexts.first(rest)) == Nt.Res.more{} : Nt.Res}, h: Slot.open(t, o, rest, cs, xs, m, new, old)) -> {Run(b, 1n+q, m, r, g, fs) == Nt.Res.more{} : Nt.Res}:
  match h:
    case Tuple{+v, Tuple{+w, Tuple{+ex, _}}}:
      +n = H.Nexts.first(rest)
      +lr = {room.of(t, o, rest, cs, work, ss, hs) : Gc.Le(1n+U32.to_nat(t), Nu.Room())}
      run.few(b, q, xs, m, r, g, a, Qs.Count(), end, p, la, fs, here, free, trim, fr, t, n, Qs.tb.table(m, ss, xs, new, old, a, tb), Qs.tb.table(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), ss, xs, new, old, a, Qr.low.table(ss, xs, m, new, old, a, Qs.Count(), la, low, Wk.First.at(), Nt.Wd.num{n}, ({==}, ({==}, {==})), tb)), w, hf, ex, lt.xs(xs, Nu.Ticket(t), n, w, ex), Qs.fits.own(t, a, end, g, p, la, lr), first.fits(rest, cs, work, ss, a, end, g, p, la, tail.of(t, o, rest, cs, work, ss, hs)), few)

def first.zero(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +fr: Free(r, end), +here: Qr.Found(Next(b, a, Qs.Count()), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Qf.Item(), +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: Qf.Differ(Con{H.Next{t, o}, rest}), +hb: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t, o}, rest}, m), +hs: H.Nexts.seen(Con{H.Next{t, o}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t, o}, rest}, 0n, True{}), h: Slot.open(t, o, rest, cs, xs, m, new, old)) -> {Run(b, 0n, m, r, g, fs) == Nt.Res.more{} : Nt.Res}:
  match h:
    case Tuple{+v, Tuple{+w, Tuple{+ex, _}}}:
      +n = H.Nexts.first(rest)
      +lr = {room.of(t, o, rest, cs, work, ss, hs) : Gc.Le(1n+U32.to_nat(t), Nu.Room())}
      chain.zero(b, xs, m, r, g, a, Qs.Count(), end, p, la, fs, here, free, trim, fr, t, n, Qs.tb.table(m, ss, xs, new, old, a, tb), Qs.tb.table(Nt.Wds.set(m, Wk.First.at(), Nt.Wd.num{n}), ss, xs, new, old, a, Qr.low.table(ss, xs, m, new, old, a, Qs.Count(), la, low, Wk.First.at(), Nt.Wd.num{n}, ({==}, ({==}, {==})), tb)), w, hf, ex, lt.xs(xs, Nu.Ticket(t), n, w, ex), Qs.fits.own(t, a, end, g, p, la, lr), first.fits(rest, cs, work, ss, a, end, g, p, la, tail.of(t, o, rest, cs, work, ss, hs)), Nt.Res.more{}, {==})

# a round with a call that somebody needs
def any.start(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +fr: Free(r, end), +here: Qr.Found(Next(b, a, Qs.Count()), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Pa.Offer, +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: Qf.Differ(Con{H.Next{t, Some{o}}, rest}), +hb: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t, Some{o}}, rest}, m), +hs: H.Nexts.seen(Con{H.Next{t, Some{o}}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t, Some{o}}, rest}, 0n, True{}), +q: Nat, +l: Nat, +top: Nat, +lq: Gc.Le(l, 1n+q), +uq: Gc.Le(1n+q, top), +op: Slot.open(t, Some{o}, rest, cs, xs, m, new, old), h: Frees(b, a, r, g, fs, m, xs, t, rest, q)) -> Any(Con{H.Next{t, Some{o}}, rest}, 1n+q, b, a, r, g, new, old, cs, fs, got, work, m, l, top, Run(b, 1n+q, m, r, g, fs)):
  match h:
    case Inl{Tuple{+f, +lt}}: Inl{(first.few(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, Some{o}, rest, hg, hd, hb, hf, hl, hs, hn, q, f, op), few.up(List.length(&2, H.Next, rest), Qs.Count(), T.Len(xs), q, Qs.tb.len(m, ss, xs, new, old, a, tb), lt))}
    case Inr{+f}: Inr{start.of(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, o, rest, hg, hd, hb, hf, hl, hs, hn, q, l, top, f, lq, uq, op)}

def any.move(+rest: H.Nexts(), +t: U32, +q: Nat, +b: Nat, +a: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +work: Qf.Works(), +m: T.Mem(), +m2: T.Mem(), +l: Nat, +top: Nat, +z: Nt.Res, +z2: Nt.Res, +e: {z == z2 : Nt.Res}, +kp: Q.Left(m, new, old, m2), h: Any(rest, q, b, a, r, g, new, old, cs, fs, got, work, m2, l, top, z2)) -> Any(Con{H.Next{t, None{}}, rest}, 1n+q, b, a, r, g, new, old, cs, fs, got, work, m, l, top, z):
  match h:
    case Inl{Tuple{+e2, +lt}}: Inl{(Equal.trans(Nt.Res, z, z2, Nt.Res.more{}, e, e2), lt)}
    case Inr{w}: Inr{went.move(rest, b, a, r, g, new, old, cs, fs, got, work, m, m2, l, top, z, z2, e, kp, w)}

# a round with one that nobody needs
def any.skip(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +fr: Free(r, end), +here: Qr.Found(Next(b, a, Qs.Count()), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: Qf.Differ(Con{H.Next{t, None{}}, rest}), +hb: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t)} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t, None{}}, rest}, m), +hs: H.Nexts.seen(Con{H.Next{t, None{}}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t, None{}}, rest}, 0n, True{}), +q: Nat, +l: Nat, +top: Nat, +op: Slot.open(t, None{}, rest, cs, xs, m, new, old), h: Frees(b, a, r, g, fs, m, xs, t, rest, q),
  next: @+k: Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q) -> Any(rest, q, b, a, r, g, new, old, cs, fs, got, work, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), l, top, Run(b, q, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), r, g, fs))) -> Any(Con{H.Next{t, None{}}, rest}, 1n+q, b, a, r, g, new, old, cs, fs, got, work, m, l, top, Run(b, 1n+q, m, r, g, fs)):
  match h:
    case Inl{Tuple{+f, +lt}}: Inl{(first.few(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, None{}, rest, hg, hd, hb, hf, hl, hs, hn, q, f, op), few.up(List.length(&2, H.Next, rest), Qs.Count(), T.Len(xs), q, Qs.tb.len(m, ss, xs, new, old, a, tb), lt))}
    case Inr{+f}:
      +k = {skip.of(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, None{}, rest, hg, hd, hb, hf, hl, hs, hn, q, f, {==}, op) : Skipped(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q)}
      any.move(rest, t, q, b, a, r, g, new, old, cs, fs, got, work, m, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), l, top, Run(b, 1n+q, m, r, g, fs), Run(b, q, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), r, g, fs), part.eq(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q, k), part.keeps(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q, k), next(k))

# FACT: the same with any number of steps. l: at least so many are left
def next.any(qs: H.Nexts(), q: Nat, +b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +fr: Free(r, end), +here: Qr.Found(Next(b, a, Qs.Count()), fs), +free: Qr.Found(Ss.Fun.free(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +trim: Qr.Found(Ss.Fun.trim(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +hg: H.Got.seen(got, cs, ss), +hd: Qf.Differ(qs), +hb: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +l: Nat, +top: Nat, +hu: Gc.Le(q, top), +fu: Gc.Le(l, Nat.sub(q, 1n+List.length(&2, H.Next, qs)))) -> Any(qs, q, b, a, r, g, new, old, cs, fs, got, work, m, l, top, Run(b, q, m, r, g, fs)):
  match qs q hd hf hl hs hn hu fu:
    case Nil{} 0n _ +hf1 _ _ _ _ _: Inl{(nil.zero(b, m, r, g, a, Qs.Count(), end, p, la, fs, here, fr, hf1), {==})}
    case Nil{} 1n+(+q1) _ +hf1 _ _ +hn1 +hu1 +fu1:
      Inr{(m, (q1, (ss, (xs, (run.done(b, q1, m, r, g, a, Qs.Count(), end, p, la, fs, here, fr, hf1), (((%K.sub.zero(q1) : Gc.Le(l, _); fu1), hu1), (tb, ((hg, (({==}, {==}), ((hb, (hf1, Unit{})), ((Unit{}, Unit{}), (Unit{}, hn1))))), Sy.left.refl(m, new, old)))))))))}
    case Con{H.Next{+t, Some{+o}}, +rest} 0n +hd1 +hf1 +hl1 +hs1 +hn1 _ _: Inl{(first.zero(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, Some{o}, rest, hg, hd1, hb, hf1, hl1, hs1, hn1, opened(t, Some{o}, rest, cs, work, ss, xs, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb), hs1)), {==})}
    case Con{H.Next{+t, Some{+o}}, +rest} 1n+(+q1) +hd1 +hf1 +hl1 +hs1 +hn1 +hu1 +fu1:
      any.start(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, o, rest, hg, hd1, hb, hf1, hl1, hs1, hn1, q1, l, top, K.le.trans(l, Nat.sub(1n+q1, 2n+List.length(&2, H.Next, rest)), 1n+q1, fu1, K.sub.le(1n+q1, 2n+List.length(&2, H.Next, rest))), hu1, opened(t, Some{o}, rest, cs, work, ss, xs, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb), hs1), freed(b, a, end, r, g, new, old, cs, fs, la, low, p, free, trim, m, ss, xs, tb, t, Some{o}, rest, q1, opened(t, Some{o}, rest, cs, work, ss, xs, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb), hs1)))
    case Con{H.Next{+t, None{}}, +rest} 0n +hd1 +hf1 +hl1 +hs1 +hn1 _ _: Inl{(first.zero(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, None{}, rest, hg, hd1, hb, hf1, hl1, hs1, hn1, opened(t, None{}, rest, cs, work, ss, xs, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb), hs1)), {==})}
    case Con{H.Next{+t, None{}}, +rest} 1n+(+q1) +hd1 +hf1 +hl1 +hs1 +hn1 +hu1 +fu1:
      any.skip(b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, m, ss, xs, tb, got, work, t, rest, hg, hd1, hb, hf1, hl1, hs1, hn1, q1, l, top, opened(t, None{}, rest, cs, work, ss, xs, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb), hs1), freed(b, a, end, r, g, new, old, cs, fs, la, low, p, free, trim, m, ss, xs, tb, t, None{}, rest, q1, opened(t, None{}, rest, cs, work, ss, xs, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb), hs1)), +k => next.any(rest, q1, b, a, end, r, g, new, old, cs, fs, la, low, p, fr, here, free, trim, Left(xs, m, a, Qs.Count(), t, H.Nexts.first(rest)), Ts.Free(True{}, ss, Nu.Ticket(t)), Fe.Free(True{}, xs, Nu.Ticket(t)), part.table(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k), got, work, Ts.got.free(got, cs, True{}, ss, Nu.Ticket(t), part.ls(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k), hg), K.and.r(H.Names.miss(H.Nexts.names(rest), t), H.Names.differ(H.Nexts.names(rest)), hd1), part.busy(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k), part.first(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k), part.last(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k), rest.seen(cs, ss, got, work, t, None{}, rest, hd1, hs1, part.ls(b, r, g, new, old, a, cs, fs, m, ss, xs, got, t, rest, q1, k)), only.free(ss, t, None{}, rest, hn1), l, top, K.le.trans(q1, 1n+q1, top, L.le.up(1n, q1), hu1), fu1))
