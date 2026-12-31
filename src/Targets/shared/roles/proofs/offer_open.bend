# roles: main starts an offer
# ===========================
#
# The first part of Fun.offer: the call A that waits goes to a cell with the cut of its frame, and main finds the free memory and the
# number of the values of the frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../block.bend as Bl
import ../message.bend as Me2
import ../slots.bend as Ss
import ../codec.bend as Cd
import ../main.bend as Ma
import ../pays.bend as Py
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./tail_run.bend as Tr
import ./said_put.bend as Sp
import ./offer_count.bend as Oc
import ./offer_fields.bend as Of

# The code
# --------

def Args(+n: Nat) -> List<&2, Nt.Exp>:
  Sl.Exp.locs(n, 0n, Nil{})

def Off(+pays: Py.Pays, +n: Nat) -> Nt.Ins:
  Ma.Dist.bad(pays, Nt.Ins.goto{Rt.L(n), Args(n)})

def P(+n: Nat) -> Nt.Exp:
  Rt.L(5n+n)

def End(+n: Nat) -> Nt.Exp:
  Rt.L(9n+n)

def Frame(+n: Nat) -> Nt.Exp:
  Rt.L(Nat.sub(n, 1n))

# how far the stack of the writer is from the free memory
def Far() -> Nat:
  Nat.add(40n, Ma.Offer.words())

def Z(+n: Nat) -> Nt.Exp:
  Rt.Plus(P(n), Rt.N(Far()))

def Want() -> Nat:
  Nat.add(256n, Nat.mul(3n, Ma.Offer.words()))

# the ticket is out, and the step ends
def Sent(+n: Nat, +x: Nt.Exp) -> Nt.Ins:
  Ma.Low.put(Ma.Ticket.at(), Nt.Exp.op{Nt.Op.add{}, Ma.Low.get(Ma.Ticket.at()), Rt.N(1n)}, Ma.Low.put(Ma.Rest.at(), Rt.N(1n),
    Nt.Ins.set{Nt.Reg.next(), Rt.L(4n+n), Ma.Ret.message(Nt.Exp.op{Nt.Op.at{}, P(n), End(n)}, Rt.Sub(x, End(n)))}))

def Head() -> List<&2, Nt.Exp>:
  List.append(&2, Nt.Exp, Me2.Last.go(), Me2.Note.fork(Of.Ticket(), Cd.Exp.u32(0)))

def Entry(+n: Nat) -> List<&2, Nt.Exp>:
  Me2.Entry.block(Ma.Exp.address(P(n)), Ma.Exp.length(End(n)), Cd.Exp.u32(0), Nil{})

def Tell(+b: Nat, +n: Nat) -> Nt.Ins:
  Me2.Tell.put(Head(), Entry(n), Ma.Code.codec(b), P(n), End(n), 11n+n, x => _ => Sent(n, x))

def Say(+b: Nat, +n: Nat) -> Nt.Ins:
  Ss.Slot.put(Ma.Code.slots(b), Ss.Slot.ticket(Of.Ticket()), Ss.State.open{}, Rt.W(Nt.Wd.nil{}), Tell(b, n))

# after the writer
def After(+b: Nat, +pays: Py.Pays, +n: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, End(n), Off(pays, n), Say(b, n))

# after there is memory
def Write(+b: Nat, +pays: Py.Pays, +n: Nat) -> Nt.Ins:
  Nt.Ins.store{Z(n), 0n, Rt.L(1n+n), Nt.Ins.store{Z(n), 1n, Bl.Entry.offer(Rt.L(6n+n)),
    Nt.Ins.call{Ma.Code.levels(b), [P(n), Rt.Plus(Z(n), Rt.N(2n)), Frame(n), Rt.L(6n+n), Rt.L(2n+n)],
      Nt.Ins.call{Bl.Code.next(Ma.Code.block(b)), [P(n), Rt.N(0n), Rt.L(8n+n), Z(n), Ma.Low.get(Ma.Most.at())], After(b, pays, n)}}}}

def Ask(+b: Nat, +pays: Py.Pays, +n: Nat) -> Nt.Ins:
  Ma.Ins.ensure(P(n), Want(), 7n+n, Write(b, pays, n))

# The words
# ---------

# the locals ls start with the n words ws of the call, the frame k last; the function f of the call, and the name, the mask and the
# cut h of the frame are after them
type Call is Data:
  Call{ws: T.Mem(), k: Nt.Wd, f: Nt.Fn, name: Nt.Wd, mask: Nt.Wd, h: Nt.Fn}

def Call.has(c: Call, +n: Nat, +ls: T.Mem()) -> Data:
  match c:
    case Call{+ws, +k, +f, +name, +mask, +h}:
      Gc.And({Nv.Wds.length(ws) == n : Nat}, Gc.And(Gl.Gets(ls, 0n, ws), Gc.And(Of.Is(ls, Nat.sub(n, 1n), k), Gc.And(Of.Is(ls, n, Nt.Wd.hdr{2n+n, f}), Gc.And(Of.Is(ls, 1n+n, name), Gc.And(Of.Is(ls, 2n+n, mask), Of.Is(ls, 3n+n, Nt.Wd.fun{h})))))))

def gets.snoc(ws: T.Mem(), +i: Nat, +ls: T.Mem(), +w: Nt.Wd, h: Gl.Gets(ls, i, ws)) -> Gl.Gets(Nt.Wds.snoc(ls, w), i, ws):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{e, h}:
      (Of.snoc.old(ls, i, v, w, e), gets.snoc(rest, 1n+i, ls, w, h))

def call.snoc(c: Call, +n: Nat, +ls: T.Mem(), +w: Nt.Wd, h: Call.has(c, n, ls)) -> Call.has(c, n, Nt.Wds.snoc(ls, w)):
  match c h:
    case Call{+ws, +k, +f, +name, +mask, +h0} Tuple{e, Tuple{g, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}}}}:
      (e, (gets.snoc(ws, 0n, ls, w, g), (Of.snoc.old(ls, Nat.sub(n, 1n), k, w, a1), (Of.snoc.old(ls, n, Nt.Wd.hdr{2n+n, f}, w, a2), (Of.snoc.old(ls, 1n+n, name, w, a3), (Of.snoc.old(ls, 2n+n, mask, w, a4), Of.snoc.old(ls, 3n+n, Nt.Wd.fun{h0}, w, a5)))))))

def args.of(ws: T.Mem(), +i: Nat, s: Nt.State, +ls: T.Mem(), h: Gl.Gets(ls, i, ws)) -> {Nt.State.exps(s, Sl.Exp.locs(Nv.Wds.length(ws), i, Nil{}), ls) == Some{ws} : Maybe<&2, T.Mem()>}:
  match ws s h:
    case Nil{} Nt.State{_, _, _, _, _} _:
      {==}
    case Con{+w, +rest} Nt.State{+m, +gs, +pages, +top, +oks} Tuple{e, h}:
      +s = {Nt.State{m, gs, pages, top, oks} : Nt.State}
      Gl.cons.to(Nt.Wds.get(ls, i), Nt.State.exps(s, Sl.Exp.locs(Nv.Wds.length(rest), 1n+i, Nil{}), ls), w, rest, e, args.of(rest, 1n+i, s, ls, h))

# LEMMA: the words of the call as arguments
def args.exp(+ws: T.Mem(), +n: Nat, +s: Nt.State, +ls: T.Mem(), +e: {Nv.Wds.length(ws) == n : Nat}, h: Gl.Gets(ls, 0n, ws)) -> {Nt.State.exps(s, Args(n), ls) == Some{ws} : Maybe<&2, T.Mem()>}:
  %e : {Nt.State.exps(s, Args(_), ls) == Some{ws} : Maybe<&2, T.Mem()>}
  args.of(ws, 0n, s, ls, h)

# The cell
# --------

def Cell(+n: Nat, +f: Nt.Fn, +h: Nt.Fn, +ws: T.Mem()) -> T.Mem():
  Con{Nt.Wd.hdr{2n+n, f}, Con{Nt.Wd.fun{h}, ws}}

def Ptr(+a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, True{}}

def Mem(+n: Nat, +f: Nt.Fn, +h: Nt.Fn, +ws: T.Mem(), +m: T.Mem(), +r: Gc.Regs) -> T.Mem():
  Nt.Mem.put(Cell(n, f, h, ws), m, Gc.Regs.hp(r))

def Regs(+n: Nat, +r: Gc.Regs) -> Gc.Regs:
  Hp.Regs.at(r, Nat.add(2n+n, Gc.Regs.hp(r)))

# the locals when there is memory to ask for
def Locs(+ls: T.Mem(), +a: Nat, +p: Nat, +k: Nat) -> T.Mem():
  Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(ls, Ptr(a)), Nt.Wd.adr{p}), Nt.Wd.num{k})

def limit.more() -> Gc.Le(33n, Nt.Cell.limit()):
  {==}

def few.of(+k: Nat, +h: Gc.Le(k, 31n)) -> Oc.Few(2n+k):
  (K.le.of_zero(k), K.le.trans(2n+k, 33n, Nt.Cell.limit(), h, limit.more()))

def count.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ls: T.Mem(), +i: Nat, +a: Nat, +u: Bool, +k: Nat, +f: Nt.Fn, +few: Gc.Le(k, 31n), +le: Gc.Le(1n+a, end),
  +loc: Of.Is(ls, i, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}), +hd: {Nt.Mem.get(m, a) == Nt.Wd.hdr{2n+k, f} : Nt.Wd}) -> R.Num(m, r, g, ls, Oc.Size(Rt.L(i)), k):
  +w = {Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{w}, loc) :
    {Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.size{}, Nt.Exp.load.run(m, Hp.Eng.pages(g), _, 0n), _), Some{Nt.Wd.num{2n}}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}
  %K.sub.zero(k) : {Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.size{}, Nt.Exp.load.run(m, Hp.Eng.pages(g), Some{w}, 0n), Some{w}), Some{Nt.Wd.num{2n}}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  Oc.size.is(2n+k, f, False{}, a, u, few.of(k, few), Nt.Exp.load.run(m, Hp.Eng.pages(g), Some{w}, 0n),
    (%hd : {Nt.Exp.load.run(m, Hp.Eng.pages(g), Some{w}, 0n) == Some{_} : Maybe<&2, Nt.Wd>}; O.load.ptr(m, Hp.Eng.pages(g), end, Nt.Cell.frame{}, False{}, a, u, 0n, pg, le)))

# LEMMA: the code up to where main asks for memory
def open.does(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +bs: Nat, +pays: Py.Pays, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +ls: T.Mem(), has: Call.has(Call{ws, k, f, name, mask, h}, n, ls), +len: {Nv.Wds.length(ls) == 4n+n : Nat},
  +t: Nat, +few: Gc.Le(t, Ma.Open.most()), +m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ee: {Gc.Regs.end(r) == end : Nat}, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd},
  +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +le: Gc.Le(Hp.Regs.lim(r), end), +made: {Nt.State.cell(R.St(m, r, g), Nt.Cell.frame{}, Cell(n, f, h, ws)) == Nt.Made{Ptr(Gc.Regs.hp(r)), R.St(Mem(n, f, h, ws, m, r), Regs(n, r), g)} : Nt.Made},
  +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, +live: Hp.Live(y, l, max, Regs(n, r), g, new2, old2), +a: Nat, +u: Bool, +vs: Nat, +fk: Nt.Fn, +ek: {k == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}, +hd: {Nt.Mem.get(Mem(n, f, h, ws, m, r), a) == Nt.Wd.hdr{2n+vs, fk} : Nt.Wd}, +fv: Gc.Le(vs, 31n), +ae: Gc.Le(1n+a, end),
  +q: Nat, +fs: R.Funs(), +z: Nt.Res, next: Do.Does(Ask(b, pays, n), q, Locs(ls, Gc.Regs.hp(r), Hp.Regs.free(y, Regs(n, r)), vs), R.St(Mem(n, f, h, ws, m, r), Regs(n, r), g), fs, z)) ->
  Do.Does(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, z):
  match has r ee room le made live hd next:
    case Tuple{+ew, Tuple{+gs, Tuple{+ik, Tuple{+ia, Tuple{_, Tuple{_, +ih}}}}}} Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end2, +nx} +ee +room +le +made +live +hd next:
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end2, nx} : Gc.Regs}
      +x = {Nat.add(2n+n, hp) : Nat}
      +r2 = Regs(n, rs)
      +m2 = Mem(n, f, h, ws, m, rs)
      +p = Hp.Regs.free(y, r2)
      +ls1 = {Nt.Wds.snoc(ls, Ptr(hp)) : T.Mem()}
      +ls2 = {Nt.Wds.snoc(ls1, Nt.Wd.adr{p}) : T.Mem()}
      Inr{(Ao.test.at(Nt.Test.lt{}, Nt.State.exp(R.St(m, rs, g), Rt.Reg(1n), ls), Nt.State.exp(R.St(m, rs, g), Rt.Plus(Rt.Reg(0n), Rt.N(2n+n)), ls), Nt.Wd.adr{lim}, Nt.Wd.adr{x}, Some{False{}}, {==}, O.plus(hp, 2n+n, Ft.below(x, end, cap, K.le.trans(x, lim, end, room, le))), O.lt.no(lim, x, room)),
        Inr{(R.test.of(m, rs, g, ls, Nt.Test.lt{}, Rt.N(Ma.Open.most()), Ma.Low.get(26n), Ma.Open.most(), t, False{}, {==}, Sp.low.exp(m, rs, g, end, pg, ls, 26n, t, K.le.trans(27n, 39n, end, {==}, low), ht), O.less.no(Ma.Open.most(), t, few)),
          (Cell(n, f, h, ws), (Ptr(hp), (R.St(m2, r2, g), (Gl.cons.to(Nt.Wds.get(ls, n), Nt.State.exps(R.St(m, rs, g), Con{Rt.L(3n+n), Args(n)}, ls), Nt.Wd.hdr{2n+n, f}, Con{Nt.Wd.fun{h}, ws}, ia, Gl.cons.to(Nt.Wds.get(ls, 3n+n), Nt.State.exps(R.St(m, rs, g), Args(n), ls), Nt.Wd.fun{h}, ws, ih, args.exp(ws, n, R.St(m, rs, g), ls, ew, gs))),
            (made, (Nt.Wd.adr{p}, (Hp.free(y, fine, l, max, m2, r2, g, new2, old2, live, ls1),
              (Nt.Wd.num{vs}, (count.exp(m2, r2, g, end, pg, ls2, Nat.sub(n, 1n), a, u, vs, fk, fv, ae, (%ek : Of.Is(ls2, Nat.sub(n, 1n), _); Of.snoc.old(ls1, Nat.sub(n, 1n), k, Nt.Wd.adr{p}, Of.snoc.old(ls, Nat.sub(n, 1n), k, Ptr(hp), ik))), hd), next))))))))))})}

# the way ends as that of the rest does
def open.ends(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +bs: Nat, +pays: Py.Pays, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +ls: T.Mem(), has: Call.has(Call{ws, k, f, name, mask, h}, n, ls), +len: {Nv.Wds.length(ls) == 4n+n : Nat}, +t: Nat, +few: Gc.Le(t, Ma.Open.most()), +m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ee: {Gc.Regs.end(r) == end : Nat}, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +le: Gc.Le(Hp.Regs.lim(r), end), +made: {Nt.State.cell(R.St(m, r, g), Nt.Cell.frame{}, Cell(n, f, h, ws)) == Nt.Made{Ptr(Gc.Regs.hp(r)), R.St(Mem(n, f, h, ws, m, r), Regs(n, r), g)} : Nt.Made}, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, +live: Hp.Live(y, l, max, Regs(n, r), g, new2, old2), +a: Nat, +u: Bool, +vs: Nat, +fk: Nt.Fn, +ek: {k == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}, +hd: {Nt.Mem.get(Mem(n, f, h, ws, m, r), a) == Nt.Wd.hdr{2n+vs, fk} : Nt.Wd}, +fv: Gc.Le(vs, 31n), +ae: Gc.Le(1n+a, end), +q: Nat, +fs: R.Funs(), +z: Nt.Res, +next: Do.Does(Ask(b, pays, n), q, Locs(ls, Gc.Regs.hp(r), Hp.Regs.free(y, Regs(n, r)), vs), R.St(Mem(n, f, h, ws, m, r), Regs(n, r), g), fs, z), +x9: Nt.Wd, +us9: T.Mem(), +t9: Nt.State, h9: Tr.Ends(Ask(b, pays, n), q, Locs(ls, Gc.Regs.hp(r), Hp.Regs.free(y, Regs(n, r)), vs), R.St(Mem(n, f, h, ws, m, r), Regs(n, r), g), fs, z, next, x9, us9, t9)) ->
  Tr.Ends(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, z, open.does(y, fine, l, max, b, bs, pays, n, ws, k, f, name, mask, h, ls, has, len, t, few, m, r, g, end, ee, pg, cap, low, ht, room, le, made, new2, old2, live, a, u, vs, fk, ek, hd, fv, ae, q, fs, z, next), x9, us9, t9):
  match has r ee room le made live hd next h9:
    case Tuple{+ew, Tuple{+gs, Tuple{+ik, Tuple{+ia, Tuple{_, Tuple{_, +ih}}}}}} Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end2, +nx} +ee +room +le +made +live +hd next h9:
      h9
