# roles: main says that it waits
# ==============================
#
# The value v came to the frame of a join, and the offer has no answer yet. Fun.join keeps both in a cell of Reg.next and says
# that the next row must bring the end of this offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Ro
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../message.bend as Me2
import ../main.bend as Ma
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_put.bend as Mp
import ./message_bytes.bend as Mb
import ./said_base.bend as Sb
import ./said_put.bend as Sp

# What it says
# ------------

def Tell(+t: Nat) -> Ro.Tell:
  Ro.Tell{Nil{}, Nil{}, Ro.Last.wait{[U32.from_nat(t)]}}

# the cell of the frame j and the value v, at the address a, and the memory with it
def Cell(+b: Nat, +v: Nt.Wd, +j: Nt.Wd) -> T.Mem():
  [Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, j, v]

def Ptr(+a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, True{}}

def Mem(+b: Nat, +v: Nt.Wd, +j: Nt.Wd, +m: T.Mem(), +a: Nat) -> T.Mem():
  Nt.Wds.set(Nt.Mem.put(Cell(b, v, j), m, a), Ma.Rest.at(), Nt.Wd.num{2n})

def Regs(+r: Gc.Regs) -> Gc.Regs:
  Hp.Regs.keep(Hp.Regs.at(r, 3n+Gc.Regs.hp(r)), Ptr(Gc.Regs.hp(r)))

# the state that main goes on from: it has one cell more, and the bytes of the message past all cells
def Then(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +b: Nat, +t: Nat, +v: Nt.Wd, +j: Nt.Wd, +m: T.Mem(), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +s: Nt.State) -> Data:
  +a = Gc.Regs.hp(r)
  +small = Hp.Regs.is_small(y, r)
  Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Gc.And({s == R.St(Sb.Sent(Ro.Tell.bytes(Tell(t)), Mem(b, v, j, m, a), Hp.Regs.free(y, Regs(r))), Hp.Regs.ended(Regs(r), end), h) : Nt.State},
    Gc.And(Hp.Live(y, l, max, Hp.Regs.ended(Regs(r), end), h, Hp.New.add(small, Gc.Spot{a, 3n}, new), Hp.Old.add(small, Gc.Spot{a, 3n}, old)), Gc.Le(Gc.Regs.end(Regs(r)), end)))))

# Its bytes
# ---------

def fits(+t: Nat) -> Mb.Tell.fits(Tell(t)):
  (Sp.names.fit(Mb.Tell.head(Tell(t)), ({==}, {==})), ({==}, Unit{}))

# the locals when the message is put, at the address p
def Ls(+v: Nt.Wd, +j: Nt.Wd, +a: Nat, +p: Nat) -> T.Mem():
  [v, j, Ptr(a), Nt.Wd.adr{p}, Nt.Wd.num{0n}]

def Ticket() -> Nt.Exp:
  Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Ma.Low.get(Ma.Ticket.at()), Rt.N(1n)))

def ticket.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ls: T.Mem(), +t: Nat, +le: Gc.Le(27n, end), +ft: {Nt.Nat.fits(t) == True{} : Bool}, +h: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+t} : Nt.Wd}) ->
  {Nt.State.exp(R.St(m, r, g), Ticket(), ls) == Some{S.Wd.u32(U32.from_nat(t))} : Maybe<&2, Nt.Wd>}:
  Sp.u32.exp(m, r, g, ls, Rt.Sub(Ma.Low.get(26n), Rt.N(1n)), t, Sp.sub.exp(m, r, g, ls, Ma.Low.get(26n), t, Sp.low.exp(m, r, g, end, e, ls, 26n, 1n+t, le, h), ft), ft)

def Head() -> List<&2, Nt.Exp>:
  Me2.Last.wait([Ticket()])

def Code(+b: Nat) -> Nt.Ins:
  Me2.Tell.put(Head(), Nil{}, Ma.Code.codec(b), Rt.L(3n), Rt.N(0n), 5n, x => _ => Ma.Ret.message(Rt.L(3n), x))

# LEMMA: Tell.put puts this message at p, and the step ends
def put.does(+b: Nat, +t: Nat, +v: Nt.Wd, +j: Nt.Wd, +a: Nat, +p: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +q: Nat, +fs: R.Funs(),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ft: {Nt.Nat.fits(t) == True{} : Bool}, +h: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+t} : Nt.Wd}, +low: Gc.Le(27n, p), +le: Gc.Le(Nat.add(8n, p), end), +f8: {Nt.Nat.fits8(p) == True{} : Bool}, +steps: Gc.Le(5n, q)) ->
  Do.Does(Code(b), q, Ls(v, j, a, p), R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(Rb.End(Sp.Nums(Tell(t)), Nil{}), m, p), r, g)}):
  +vs = {Sp.Nums(Tell(t)) : Rb.Us()}
  +hs = {[3, 1, U32.from_nat(t)] : Rb.Us()}
  +n = {U32.from_nat(Mp.Long(hs)) : U32}
  +ls = Ls(v, j, a, p)
  +b1 = S.Field(n)
  +b2 = S.Plus(b1, S.Field(3))
  +b3 = S.Plus(b2, S.Field(1))
  +pe = {K.le.trans(27n, p, end, low, K.le.trans(p, Nat.add(8n, p), end, L.le.up(8n, p), le)) : Gc.Le(27n, end)}
  +room = {Sp.few.room(vs, p, end, g, e, cap, K.le.trans(2n, 27n, p, {==}, low), 8n, le, {==}) : S.Room(Rb.End(vs, Nil{}), p, end, g)}
  Mp.put.does(Con{Cd.Fields.size(Head()), Head()}, vs, Ma.Code.codec(b), Rt.L(3n), Rt.N(0n), 5n, x => _ => Ma.Ret.message(Rt.L(3n), x), Nil{}, ls, m, p, r, g, end, q, fs, Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(Rb.End(vs, Nil{}), m, p), r, g)}, fw,
    (Mf.three.exp(R.St(m, r, g), ls, Rt.L(3n), Rt.N(0n), Cd.Fields.size(Head()), Nt.Wd.adr{p}, Nt.Wd.num{0n}, S.Wd.u32(n), {==}, {==}, Mp.size.exp(Head(), hs, R.St(m, r, g), ls, ({==}, ({==}, (ticket.exp(m, r, g, end, e, ls, t, pe, ft, h), Unit{}))))),
      ({==}, ({==}, (Mf.three.exp(R.St(S.Mem.with(b3, m, p), r, g), Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(ls, Nt.Wd.num{By.len(b1)}), Nt.Wd.num{By.len(b2)}), Nt.Wd.num{By.len(b3)}), Rt.L(3n), Rt.L(7n), Ticket(), Nt.Wd.adr{p}, Nt.Wd.num{By.len(b3)}, S.Wd.u32(U32.from_nat(t)), {==}, {==},
        ticket.exp(S.Mem.with(b3, m, p), r, g, end, e, Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(ls, Nt.Wd.num{By.len(b1)}), Nt.Wd.num{By.len(b2)}), Nt.Wd.num{By.len(b3)}), t, pe, ft, Sp.with.low(b3, m, p, 26n, Nt.Wd.num{1n+t}, low, h))), Unit{})))),
    room, steps,
    Sb.message.does(Rb.End(vs, Nil{}), m, p, r, g, end, room, f8, Sp.fits.few(By.len(Rb.End(vs, Nil{})), 20n, Sb.end.five(vs, Nil{}), ({==}, {==})), Rt.L(3n), Rt.L(8n), Mp.Locs(vs, Nil{}, ls), q, fs, {==}, {==}))

# Its run
# -------

# the slot that Fun.join looks at
def last.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ls: T.Mem(), +t: Nat, +le: Gc.Le(27n, end), +ft: {Nt.Nat.fits(t) == True{} : Bool}, +f2: {Nt.Nat.fits(Nat.mul(2n, t)) == True{} : Bool}, +h: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+t} : Nt.Wd}) ->
  R.Num(m, r, g, ls, Ma.Exp.last(), Nat.mul(2n, t)):
  Sp.twice.exp(m, r, g, ls, Rt.Sub(Ma.Low.get(26n), Rt.N(1n)), t, Sp.sub.exp(m, r, g, ls, Ma.Low.get(26n), t, Sp.low.exp(m, r, g, end, e, ls, 26n, 1n+t, le, h), ft), f2)

def plus.exp(+a: Nat, +k: Nat, h: {Nt.Nat.fits(Nat.add(k, a)) == True{} : Bool}) -> {Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{k}), Some{Nil{}}) == Some{[Nt.Wd.adr{Nat.add(k, a)}]} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{k}), Some{Nt.Wd.adr{Nat.add(k, a)}}, O.plus(a, k, h)) : {Nt.Wds.cons(_, Some{Nil{}}) == Some{[Nt.Wd.adr{Nat.add(k, a)}]} : Maybe<&2, T.Mem()>}
  {==}

# the code after the address of the message is known
def Rest(+b: Nat) -> Nt.Ins:
  Ma.Ins.ensure(Rt.L(3n), 8n, 4n, Code(b))

# LEMMA: the code up to there, for any end z
def join.pre(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat, +v: Nt.Wd, +j: Nt.Wd, +w: Nt.Wd, +m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, +q: Nat, +fs: R.Funs(), +z: Nt.Res,
  +place: R.Place(a, c, Gc.Regs.end(r), g), +tab: T.Table(xs, m, a, c), +open: {T.At(xs, Nat.mul(2n, t)) == Some{T.Full{0n, w}} : T.Slot()}, +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+t} : Nt.Wd}, +ft: {Nt.Nat.fits(t) == True{} : Bool}, +f2: {Nt.Nat.fits(Nat.mul(2n, t)) == True{} : Bool},
  +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +le: Gc.Le(Hp.Regs.lim(r), Gc.Regs.end(r)),
  +made: {Nt.State.cell(R.St(m, r, g), Nt.Cell.frame{}, Cell(b, v, j)) == Nt.Made{Ptr(Gc.Regs.hp(r)), R.St(Nt.Mem.put(Cell(b, v, j), m, Gc.Regs.hp(r)), Hp.Regs.at(r, 3n+Gc.Regs.hp(r)), g)} : Nt.Made},
  +live: Hp.Live(y, l, max, Regs(r), g, new2, old2),
  next: Do.Does(Rest(b), q, [v, j, Ptr(Gc.Regs.hp(r)), Nt.Wd.adr{Hp.Regs.free(y, Regs(r))}], R.St(Mem(b, v, j, m, Gc.Regs.hp(r)), Regs(r), g), fs, z)) ->
  Do.Does(Do.Fun.body(Ma.Fun.join(b, y, Ss.Slots{a, c})), q, [v, j], R.St(m, r, g), fs, z):
  match r place room le made live next:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +nx} Tuple{+e, Tuple{+cap, Tuple{+lo, +hi}}} +room +le +made +live next:
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end, nx} : Gc.Regs}
      +ls = {[v, j] : T.Mem()}
      +s = {R.St(m, rs, g) : Nt.State}
      +a1 = {Nt.Mem.put(Cell(b, v, j), m, hp) : T.Mem()}
      +low = {R.low.end(a, c, end, lo, hi) : Gc.Le(32n, end)}
      Inr{(Ao.test.at(Nt.Test.lt{}, Nt.State.exp(s, Rt.Reg(1n), ls), Nt.State.exp(s, Rt.Plus(Rt.Reg(0n), Rt.N(3n)), ls), Nt.Wd.adr{lim}, Nt.Wd.adr{3n+hp}, Some{False{}}, {==}, O.plus(hp, 3n, Ft.below(3n+hp, end, cap, K.le.trans(3n+hp, lim, end, room, le))), O.lt.no(lim, 3n+hp, room)),
        Inl{(Ao.test.at(Nt.Test.eq{}, Nt.State.exp(s, Ss.Slot.state(Ss.Slots{a, c}, Ma.Exp.last()), ls), Some{Nt.Wd.num{1n}}, Nt.Wd.num{1n}, Nt.Wd.num{1n}, Some{True{}},
            (%open : {Nt.State.exp(s, Ss.Slot.state(Ss.Slots{a, c}, Ma.Exp.last()), ls) == Some{Nt.Wd.num{T.Slot.state(_)}} : Maybe<&2, Nt.Wd>};
              R.state.exp(xs, m, rs, g, a, c, end, (e, (cap, (lo, hi))), ls, Ma.Exp.last(), Nat.mul(2n, t), tab, last.exp(m, rs, g, end, e, ls, t, K.le.trans(27n, 32n, end, {==}, low), ft, f2, ht))), {==}, {==}),
          (Cell(b, v, j), (Ptr(hp), (R.St(a1, Hp.Regs.at(rs, 3n+hp), g), ({==}, (made,
            (Ptr(hp), ({==},
              (30n, (Nt.Wd.num{2n}, (R.St(Mem(b, v, j, m, hp), Regs(rs), g), ({==}, ({==}, (O.store(a1, Regs(rs), g, end, 30n, Nt.Wd.num{2n}, e, K.le.trans(31n, 32n, end, {==}, low), {==}),
                (Nt.Wd.adr{Hp.Regs.free(y, Regs(rs))}, (Hp.free(y, fine, l, max, Mem(b, v, j, m, hp), Regs(rs), g, new2, old2, live, [v, j, Ptr(hp)]), next))))))))))))))))})}

# LEMMA: the rest, by how Rt.ensure ends
def rest.of(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +b: Nat, +t: Nat, +v: Nt.Wd, +j: Nt.Wd, +m: T.Mem(), +r: Gc.Regs, +rs: Gc.Regs, +g: Hp.Eng, +a: Nat, +p: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +q: Nat, +fs: R.Funs(), +run: Nt.Res, -P: Nt.State -> Data,
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ft: {Nt.Nat.fits(t) == True{} : Bool}, +h: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+t} : Nt.Wd}, +low: Gc.Le(27n, p), +fp: {Nt.Nat.fits(Nat.add(8n, p)) == True{} : Bool}, +steps: Gc.Le(5n, q),
  pre: @+z: Nt.Res -> Do.Does(Rest(b), q, [v, j, Ptr(a), Nt.Wd.adr{p}], R.St(m, rs, g), fs, z) -> {run == z : Nt.Res},
  post: @+end: Nat -> @+i: Hp.Eng -> Hp.Live(y, l, max, Hp.Regs.ended(rs, end), i, new, old) -> Gc.Le(Gc.Regs.end(rs), end) -> P(R.St(Sb.Sent(Ro.Tell.bytes(Tell(t)), m, p), Hp.Regs.ended(rs, end), i)),
  grew: Sb.Grew(y, l, max, q, Nat.add(8n, p), m, rs, g, new, old, fs)) -> Sb.Ends(l, run, Tell(t), P):
  match grew:
    case Tuple{+i, Tuple{+end, Tuple{+live, Tuple{+up, Inl{Tuple{+le, +e}}}}}}:
      +ls = {[v, j, Ptr(a), Nt.Wd.adr{p}] : T.Mem()}
      +r2 = Hp.Regs.ended(rs, end)
      +pg = {Equal.trans(Nat, end, Gc.Regs.end(r2), Nat.mul(Hp.Eng.pages(i), Nt.Page.words()), Equal.sym(Nat, Gc.Regs.end(r2), end, En.ended.end(rs, end)), Gr.live.pages(y, l, max, r2, i, new, old, live)) : {end == Nat.mul(Hp.Eng.pages(i), Nt.Page.words()) : Nat}}
      +cap = {En.cap.of(i, end, Gr.live.engine(y, l, max, r2, i, new, old, live), pg) : Ft.Cap(Gc.Pages.most(), end)}
      +xs = Rb.End(Sp.Nums(Tell(t)), Nil{})
      +f8 = {Ft.eight(p, end, cap, K.le.trans(1n+p, Nat.add(8n, p), end, L.le.right(1n, 8n, p, {==}), le)) : {Nt.Nat.fits8(p) == True{} : Bool}}
      Sp.ends.at(l, run, Tell(t), P, xs, m, p, r2, i, end, Sp.few.room(Sp.Nums(Tell(t)), p, end, i, pg, cap, K.le.trans(2n, 27n, p, {==}, low), 8n, le, {==}), f8, Sp.nums.are(Tell(t), fits(t)),
        pre(Nt.Res.ret{Nt.Status.more(), R.St(Sb.Sent(xs, m, p), r2, i)}, ([Nt.Wd.adr{Nat.add(8n, p)}], (Nt.Wd.num{0n}, (R.St(m, r2, i), (plus.exp(p, 8n, fp), (e,
          Inr{({==}, put.does(b, t, v, j, a, p, m, r2, i, end, pg, cap, q, fs, fw, ft, h, low, le, f8, steps))})))))), post(end, i, live, up))
    case Tuple{+i, Tuple{+end, Tuple{+live, Tuple{_, Inr{Tuple{+no, +e}}}}}}:
      +r2 = Hp.Regs.ended(rs, end)
      Inl{(no, (R.St(m, r2, i), pre(Nt.Res.ret{Nt.Status.memory(), R.St(m, r2, i)}, ([Nt.Wd.adr{Nat.add(8n, p)}], (Nt.Wd.none{}, (R.St(m, r2, i), (plus.exp(p, 8n, fp), (e, Inl{({==}, (Nt.Status.memory(), ({==}, {==})))}))))))))}

# the ticket is still in its word
def kept.low(+b: Nat, +v: Nt.Wd, +j: Nt.Wd, +m: T.Mem(), +a: Nat, +w: Nt.Wd, +low: Gc.Le(27n, a), +h: {Nt.Mem.get(m, 26n) == w : Nt.Wd}) -> {Nt.Mem.get(Mem(b, v, j, m, a), 26n) == w : Nt.Wd}:
  +a1 = {Nt.Mem.put(Cell(b, v, j), m, a) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Mem(b, v, j, m, a), 26n), Nt.Mem.get(a1, 26n), w, Me.get.other(a1, 30n, 26n, Nt.Wd.num{2n}, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(a1, 26n), Nt.Mem.get(m, 26n), w, Me.get.low(Cell(b, v, j), m, a, 26n, low), h))

def lim.end(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(Hp.Regs.lim(r), Gc.Regs.end(r)):
  K.le.trans(Hp.Regs.lim(r), Hp.Regs.most(y, r), Gc.Regs.end(r), L.le.up(Rt.Layout.spare(y), Hp.Regs.lim(r)), L.snd(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), Ce.end.of(y, fine, r, new, old, fit)))

def keep.hp(r: Gc.Regs, -w: Nt.Wd, -a: Nat) -> {Gc.Regs.hp(Hp.Regs.keep(Hp.Regs.at(r, a), w)) == a : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def join.with(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +b: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat, +v: Nt.Wd, +j: Nt.Wd, +w: Nt.Wd, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng,
  +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +tree: Gc.Tree, +live: Hp.Live(y, l, max, r, g, new, old), +q: Nat, +fs: R.Funs(),
  +fj: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.join(b)}) == Some{Ma.Fun.join(b, y, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +fw: Mf.Writes(Ma.Code.codec(b), fs),
  +place: R.Place(a, c, Gc.Regs.end(r), g), +tab: T.Table(xs, m, a, c), +open: {T.At(xs, Nat.mul(2n, t)) == Some{T.Full{0n, w}} : T.Slot()}, +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+t} : Nt.Wd}, +ft: {Nt.Nat.fits(t) == True{} : Bool}, +f2: {Nt.Nat.fits(Nat.mul(2n, t)) == True{} : Bool},
  +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +space: Sb.Space(y, l, max, Nat.add(8n, Hp.Regs.free(y, Regs(r)))), +steps: Gc.Le(5n+max, q),
  made: Ah.Cell.made(y, l, max, m, r, g, new, old, Nt.Cell.frame{}, Cell(b, v, j), tree)) ->
  Sb.Ends(l, Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.join(b)}, [v, j], R.St(m, r, g), fs), Tell(t), s => Then(y, l, max, b, t, v, j, m, r, new, old, s)):
  match made:
    case Tuple{+em, Tuple{+l1, _}}:
      +hp = Gc.Regs.hp(r)
      +small = Hp.Regs.is_small(y, r)
      +new2 = {Hp.New.add(small, Gc.Spot{hp, 3n}, new) : List<&2, Gc.Spot>}
      +old2 = {Hp.Old.add(small, Gc.Spot{hp, 3n}, old) : List<&2, Gc.Spot>}
      +rs = Regs(r)
      +p = Hp.Regs.free(y, rs)
      +m2 = Mem(b, v, j, m, hp)
      +fit = Wr.live.fit(y, l, max, r, g, new, old, live)
      +l2 = {Hp.next(y, l, max, Hp.Regs.at(r, 3n+hp), g, new2, old2, l1, Ptr(hp)) : Hp.Live(y, l, max, rs, g, new2, old2)}
      +h27 = {K.le.trans(27n, Rt.Layout.start(y), hp, K.le.trans(27n, 40n, Rt.Layout.start(y), {==}, after), Sb.hp.start(y, r, new, old, fit)) : Gc.Le(27n, hp)}
      +p27 = {K.le.trans(27n, Rt.Layout.start(y), p, K.le.trans(27n, 40n, Rt.Layout.start(y), {==}, after), Sb.free.start(y, fine, rs, new2, old2, Wr.live.fit(y, l, max, rs, g, new2, old2, l2))) : Gc.Le(27n, p)}
      +run = {Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.join(b)}, [v, j], R.St(m, r, g), fs) : Nt.Res}
      rest.of(y, l, max, b, t, v, j, m2, r, rs, g, hp, p, new2, old2, q, fs, run, s => Then(y, l, max, b, t, v, j, m, r, new, old, s), fw, ft, kept.low(b, v, j, m, hp, Nt.Wd.num{1n+t}, h27, ht), p27,
        Sb.free.fits(y, fine, l, max, rs, g, new2, old2, l2, 8n, ({==}, {==})), K.le.trans(5n, 5n+max, q, K.le.add(5n, max), steps),
        +z => next => Do.fun.run(Ma.Fun.join(b, y, Ss.Slots{a, c}), q, [v, j], R.St(m, r, g), fs, z, fj, {==}, join.pre(y, fine, l, max, b, a, c, xs, t, v, j, w, m, r, g, new, old, new2, old2, q, fs, z, place, tab, open, ht, ft, f2, room, lim.end(y, fine, r, new, old, fit), em, l2, next)),
        +end => +i => +l3 => +up => (i, (end, ({==}, (l3, up)))),
        Sb.ensured(y, fine, l, max, q, Nat.add(8n, p), m2, rs, g, new2, old2, fs, fe, l2, space, K.le.trans(2n+max, 5n+max, q, L.le.up(3n, 2n+max), steps)))

# FACT: without an answer yet, main says that it waits for the ticket of its last offer. tree: what the words of the cell hold
def join.wait(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +b: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat, +v: Nt.Wd, +j: Nt.Wd, +w: Nt.Wd, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng,
  +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +tree: Gc.Tree, +live: Hp.Live(y, l, max, r, g, new, old), +holds: Ah.Holds.all(tree, m, new, old, Cell(b, v, j)), +q: Nat, +fs: R.Funs(),
  +fj: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.join(b)}) == Some{Ma.Fun.join(b, y, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +fw: Mf.Writes(Ma.Code.codec(b), fs),
  +place: R.Place(a, c, Gc.Regs.end(r), g), +tab: T.Table(xs, m, a, c), +open: {T.At(xs, Nat.mul(2n, t)) == Some{T.Full{0n, w}} : T.Slot()}, +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+t} : Nt.Wd}, +ft: {Nt.Nat.fits(t) == True{} : Bool}, +f2: {Nt.Nat.fits(Nat.mul(2n, t)) == True{} : Bool},
  +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +space: Sb.Space(y, l, max, Nat.add(8n, Hp.Regs.free(y, Regs(r)))), +steps: Gc.Le(5n+max, q)) ->
  Sb.Ends(l, Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.join(b)}, [v, j], R.St(m, r, g), fs), Tell(t), s => Then(y, l, max, b, t, v, j, m, r, new, old, s)):
  join.with(y, fine, after, l, max, b, a, c, xs, t, v, j, w, m, r, g, new, old, tree, live, q, fs, fj, fe, fw, place, tab, open, ht, ft, f2, room, space, steps,
    Ah.cell(y, fine, l, max, m, r, g, new, old, live, Nt.Cell.frame{}, Cell(b, v, j), tree, holds, ({==}, ({==}, {==})), K.le.trans(3n+Gc.Regs.hp(r), Hp.Regs.lim(r), Hp.Regs.most(y, r), room, L.le.up(Rt.Layout.spare(y), Hp.Regs.lim(r)))))
