# roles: the submit of a row, in a helper
# =======================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Sm
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tn
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../worker.bend as Wk
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_number.bend as Nu
import ./row_bytes.bend as Rb
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./mark.bend as Mk
import ./state.bend as Sa
import ./work_row_spec.bend as W
import ./commands_held.bend as Hd
import ./commands_evict.bend as Ev
import ./help_state.bend as Cs
import ./help_slot.bend as Sl2
import ./help_block.bend as Bk
import ./help_handle.bend as Hh
import ./help_known.bend as Kn
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../Pair/partner.bend as Pa
import ./slots_free.bend as Fe
import ./says_row.bend as Sr
import ./queue_spec.bend as Q
import ./queue_laws.bend as Ql
import ./commands_kids.bend as Kd
import ./help_read.bend as Rd
import ./help_loop.bend as Lo
import ./help_commands.bend as Co
import ./help_evict.bend as Et
import ./help_queue.bend as Hq
import ./names_spec.bend as Ns
import ./read_words.bend as Rw

# What both sides hear
# --------------------

# the root of the handle is the call o
def Call.new(+t: Pr.Talk, +got: Pr.Blocks(), +k: U32, +root: U32, +u: Pr.Talk, +cl: List<&2, Pr.Claim>) -> Data:
  Hp.Ex(Pa.Offer, o => Gc.And({Pr.Table.get(~B.Item, got, root) == Some{B.Item.call{o}} : Maybe<&2, B.Item>},
    {Pr.Talk.submit(Kn.Cells(t, got), k, Some{Pr.Landed{Pr.Talk.got(Kn.Cells(t, got)), Some{B.Item.call{o}}}}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}))

def new.of(there: Maybe<&2, Pa.Offer>, x: Maybe<&2, B.Item>, -f: Pa.Offer -> Pr.Heard, +y: Pr.Heard, h: {Maybe.map(&2, Pa.Offer, Pr.Heard, f, Pr.Work.new(there, x)) == Some{y} : Maybe<&2, Pr.Heard>}) -> Hp.Ex(Pa.Offer, o => {x == Some{B.Item.call{o}} : Maybe<&2, B.Item>}):
  match there x h:
    case Some{_} x h: K.none.some(Pr.Heard, Hp.Ex(Pa.Offer, o => {x == Some{B.Item.call{o}} : Maybe<&2, B.Item>}), y, h)
    case None{} None{} h: K.none.some(Pr.Heard, Hp.Ex(Pa.Offer, o => {None{} == Some{B.Item.call{o}} : Maybe<&2, B.Item>}), y, h)
    case None{} Some{B.Item.val{+v}} h: K.none.some(Pr.Heard, Hp.Ex(Pa.Offer, o => {Some{B.Item.val{v}} == Some{B.Item.call{o}} : Maybe<&2, B.Item>}), y, h)
    case None{} Some{B.Item.hole{}} h: K.none.some(Pr.Heard, Hp.Ex(Pa.Offer, o => {Some{B.Item.hole{}} == Some{B.Item.call{o}} : Maybe<&2, B.Item>}), y, h)
    case None{} Some{B.Item.call{+o}} _: (o, {==})

def call.with(+got: Pr.Blocks(), +k: U32, +root: U32, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Pr.Table(Pa.Offer), +rest: List<&2, Fs.Bytes()>, +asked: List<&2, Fs.Bytes()>,
  +h: {Pr.Talk.submit(Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, k, Some{Pr.Landed{got, Pr.Table.get(~B.Item, got, root)}}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}, d: Hp.Ex(Pa.Offer, o => {Pr.Table.get(~B.Item, got, root) == Some{B.Item.call{o}} : Maybe<&2, B.Item>})) ->
  Call.new(Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, got, k, root, u, cl):
  (+o, +e) = d
  (o, (e, (%e : {Pr.Talk.submit(Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, k, Some{Pr.Landed{got, _}}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}; h)))

def call.new(t: Pr.Talk, +got: Pr.Blocks(), +k: U32, +root: U32, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +h: {Pr.Talk.submit(t, k, Some{Pr.Landed.of(got, root)}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> Call.new(t, got, k, root, u, cl):
  match t h:
    case Pr.Talk{_, +sent, +lent, +wait, +open, +work, +rest, +asked} +h:
      call.with(got, k, root, u, cl, sent, lent, wait, open, work, rest, asked, h,
        new.of(Pr.Table.get(~Pa.Offer, work, k), Pr.Table.get(~B.Item, got, root), (+o) => Pr.Heard{Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, Pr.Table.put(~Pa.Offer, work, k, o), rest, asked}, [Pr.Claim.real{o}]}, Pr.Heard{u, cl}, h))

# all slices are read, and the root is a call
def Reads(+t: Pr.Talk, +hs: Sr.Slices(), +ns: B.Names, +k: U32, +root: U32, +u: Pr.Talk, +cl: List<&2, Pr.Claim>) -> Data:
  Hp.Ex(Pr.Blocks(), got => Gc.And({Pr.Slices.read(hs, ns, Some{Pr.Talk.got(t)}) == Some{got} : Maybe<&2, Pr.Blocks()>}, Call.new(t, got, k, root, u, cl)))

def submit.none(t: Pr.Talk, +k: U32, +y: Pr.Heard, -d: Data, h: {Pr.Talk.submit(t, k, None{}) == Some{y} : Maybe<&2, Pr.Heard>}) -> d:
  match t h:
    case Pr.Talk{_, _, _, _, _, _, _, _} h: K.none.some(Pr.Heard, d, y, h)

def reads.of(b: Maybe<&2, Pr.Blocks()>, +t: Pr.Talk, +hs: Sr.Slices(), +ns: B.Names, +k: U32, +root: U32, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +e: {Pr.Slices.read(hs, ns, Some{Pr.Talk.got(t)}) == b : Maybe<&2, Pr.Blocks()>},
  +h: {Pr.Talk.submit(t, k, Maybe.map(&2, Pr.Blocks(), Pr.Landed, now => Pr.Landed.of(now, root), b)) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> Reads(t, hs, ns, k, root, u, cl):
  match b e h:
    case None{} _ h: submit.none(t, k, Pr.Heard{u, cl}, Reads(t, hs, ns, k, root, u, cl), h)
    case Some{+got} +e +h: (got, (e, call.new(t, got, k, root, u, cl, h)))

def talk.new(there: Maybe<&2, Pa.Offer>, +o: Pa.Offer, +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +open: Pr.Table(Pr.Open), +work: Pr.Table(Pa.Offer), +rest: List<&2, Fs.Bytes()>, +asked: List<&2, Fs.Bytes()>, +k: U32, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +ha: {asked == Nil{} : List<&2, Fs.Bytes()>},
  e: {Maybe.map(&2, Pa.Offer, Pr.Heard, (+o) => Pr.Heard{Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, Pr.Table.put(~Pa.Offer, work, k, o), rest, asked}, [Pr.Claim.real{o}]}, Pr.Work.new(there, Some{B.Item.call{o}})) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> Sa.Work.talk(u):
  match there e:
    case Some{_} e: K.none.some(Pr.Heard, Sa.Work.talk(u), Pr.Heard{u, cl}, e)
    case None{} +e:
      %Hq.heard.talk(Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, Pr.Table.put(~Pa.Offer, work, k, o), rest, asked}, u, [Pr.Claim.real{o}], cl, e) : Sa.Work.talk(_)
      (ha, {==})

def talk.submit(t: Pr.Talk, +k: U32, +got: Pr.Blocks(), +o: Pa.Offer, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, h: Sa.Work.talk(t), +e: {Pr.Talk.submit(t, k, Some{Pr.Landed{got, Some{B.Item.call{o}}}}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> Sa.Work.talk(u):
  match t h e:
    case Pr.Talk{_, +sent, +lent, _, +open, +work, +rest, +asked} Tuple{+ha, _} +e: talk.new(Pr.Table.get(~Pa.Offer, work, k), o, got, sent, lent, open, work, rest, asked, k, u, cl, ha, e)

# The call of Fun.submit
# ----------------------

# the locals then
def Ls8(+s: Lo.Sta, +b1: Nt.Wd, +b2: Nt.Wd, +b3: Nt.Wd, +k: U32, +b5: Nt.Wd, +b6: Nt.Wd, +w: Nt.Wd) -> T.Mem():
  [Nt.Wd.adr{Lo.S.e(s)}, b1, b2, b3, Fs.Wd.u32(k), b5, b6, w]

def Sure(+s: Lo.Sta) -> Nt.Ins:
  Wk.Go.sure(8n, Lo.S.b(s), Cm.Exp.next())

def Subs(+s: Lo.Sta, +pl: Q.Place, +k: U32, +w: Nt.Wd, +m: T.Mem(), +q: Nat) -> Nt.Res:
  Q.Place.run(pl, q, y => Wk.Code.submit(y), [Fs.Wd.u32(k), w], m)

# what comes of the row, from what Fun.submit gives. w2: the word that it gets
def submitted(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +n2: Nat, +left: Nat, +room: Gc.Le(Nat.add(left, h), Hp.Regs.lim(r)), +at: {Nt.Mem.get(m, 24n) == Nt.Wd.num{n2} : Nt.Wd}, +q: Nat, +e: Nt.Res, +u: Pr.Talk, +talk: Sa.Work.talk(u), +v: Nt.Res, +b1: Nt.Wd, +b2: Nt.Wd, +b3: Nt.Wd, +k: U32, +b5: Nt.Wd, +b6: Nt.Wd, +w: Nt.Wd,
  j: @+w3: Nt.Wd -> @+st: Nt.State -> @+z: Nt.Res -> @+ran: {v == Nt.Res.ret{w3, st} : Nt.Res} -> @d: Do.Does(Sure(s), q, Nt.Wds.snoc(Ls8(s, b1, b2, b3, k, b5, b6, w), w3), st, Lo.S.gs(s), z) -> {e == z : Nt.Res},
  d: W.Submitted(Hq.Pl(s, r, h, new, old), u, run, m, Lo.S.e(s), Hq.J(s), v)) -> Co.Step(s, p, u, n2, left, q, e):
  match d:
    case Inl{+ran}:
      +st = {R.St(m, Hp.Regs.at(r, h), Lo.S.g(s)) : Nt.State}
      Inl{(st, j(Nt.Wd.none{}, st, Nt.Res.ret{Nt.Status.none(), st}, ran, Inl{({==}, (Nt.Status.none(), ({==}, {==})))}))}
    case Inr{Tuple{+n, Tuple{+qs2, Tuple{+ran, Tuple{+knows, Tuple{+keeps, +sy}}}}}}:
      +live = {Sl2.inv.live(Lo.Env(s, r, m, new, old, ss), h, m, new, old, ss, xs, Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Cs.Live(Lo.Env(s, r, m, new, old, ss), h, new, old)}
      +up = {Sl2.inv.up(Lo.Env(s, r, m, new, old, ss), h, m, new, old, ss, xs, Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Gc.Le(Gc.Regs.hp(r), h)}
      Hq.done(s, p, u, left, q, n2, r, h, n, new, old, run, c, qs2, e, room, Equal.trans(Nt.Wd, Nt.Mem.get(n, 24n), Nt.Mem.get(m, 24n), Nt.Wd.num{n2}, Hq.stays.low(m, n, Lo.S.e(s), Hq.J(s), 24n, {==}, sy), at),
        Hq.again(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, r, Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), up, live, n, u, talk, run, c, qs2, Co.loop.kept(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), Hq.roots.next(Lo.S.b(s), c, r, m, new, old, Co.loop.roots(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), knows, keeps, sy),
        +z => i => j(Nt.Wd.num{0n}, R.St(n, Hp.Regs.at(r, h), Lo.S.g(s)), z, ran, Inr{({==}, i([b1, b2, b3, Fs.Wd.u32(k), b5, b6, w, Nt.Wd.num{0n}]))}))

# the word that Fun.submit gets: the function of the call, or opq when it could not be read
def Given.is(+s: Lo.Sta, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +o: Pa.Offer, +b1: Nt.Wd, +b2: Nt.Wd, +b3: Nt.Wd, +k: U32, +b5: Nt.Wd, +b6: Nt.Wd, +w: Nt.Wd) -> Data:
  Hp.Ex(Nt.Wd, w2 => Gc.And({Nt.State.exps(R.St(m, Hp.Regs.at(r, h), Lo.S.g(s)), [Rt.L(4n), Co.Given()], Ls8(s, b1, b2, b3, k, b5, b6, w)) == Some{[Fs.Wd.u32(k), w2]} : Maybe<&2, T.Mem()>}, Q.Call.held(Hq.Pl(s, r, h, new, old), o, m, w2)))

def made.at(+cs: Cs.Cuts(), +ss: H.Seens(), +root: U32, +o: Pa.Offer, +v: Fl.Val, +e: {H.Seens.at(ss, Nu.Cell(root)) == Some{H.Seen{2n, v}} : Ts.X()}, h: H.Cell.seen(H.Seens.at(ss, Nu.Cell(root)), B.Item.call{o}, cs)) -> H.Offer.made(o, cs, v):
  L.snd({2n == 2n : Nat}, H.Offer.made(o, cs, v), (%e : H.Cell.seen(_, B.Item.call{o}, cs); h))

def given(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs), +root: U32, +o: Pa.Offer, +hit: {Pr.Table.get(~B.Item, Pr.Talk.got(t), root) == Some{B.Item.call{o}} : Maybe<&2, B.Item>},
  +b1: Nt.Wd, +b2: Nt.Wd, +b3: Nt.Wd, +k: U32, +b5: Nt.Wd, +b6: Nt.Wd, +w: Nt.Wd, d: Hh.Rooted(Lo.Env(s, r, m, new, old, ss), root, m, new, old, ss, w)) -> Given.is(s, r, h, m, new, old, o, b1, b2, b3, k, b5, b6, w):
  match d:
    case Inl{+e}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.none{}, e) : Given.is(s, r, h, m, new, old, o, b1, b2, b3, k, b5, b6, _)
      (Nt.Wd.opq{}, ({==}, (Fl.Val.opq{}, (Inl{{==}}, ({==}, Inl{({==}, {==})})))))
    case Inr{Tuple{+v, Tuple{+hat, Tuple{+good, +hold}}}}:
      +x = {Lo.Env(s, r, m, new, old, ss) : Cs.Env}
      +fine = {Lo.fine.env(s, r, m, new, old, ss, Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Cs.Env.fine(x)}
      +sh = {Rw.share(v, Lo.S.y(s), Cs.fine.layout(x, fine), Lo.S.l(s), Lo.S.max(s), m, Hp.Regs.at(r, h), Lo.S.g(s), new, old, Sl2.inv.live(x, h, m, new, old, ss, xs, Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), w, good, hold) : Rw.Shared(Re.Tree.of(v), m, new, old, w)}
      +some = {Sl2.something(w, L.fst(Rw.Shares(w), Ah.Holds(Re.Tree.of(v), m, new, old, Nt.Wd.with_u(w, False{})), sh)) : {Nt.Test.run(Nt.Test.none{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}}
      (w, ((%Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.none{}, w, Nt.Wd.none{}), Some{False{}}, some) : {Nt.Wds.cons(Some{Fs.Wd.u32(k)}, Nt.Wds.cons(Nt.Exp.if.run(_, Some{Nt.Wd.opq{}}, Some{w}), Some{Nil{}})) == Some{[Fs.Wd.u32(k), w]} : Maybe<&2, T.Mem()>}; {==}),
        (v, (Inr{made.at(Lo.S.cs(s), ss, root, o, v, hat, Ts.got.at(Pr.Talk.got(t), Lo.S.cs(s), ss, root, B.Item.call{o}, hit, Co.has.got(t, Lo.S.cs(s), run, qs, ss, m, Co.loop.has(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l))))}, (good, hold)))))

# L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}CT: after the handle, whose word is w
def called(+s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs), +root: U32, +o: Pa.Offer, +hit: {Pr.Table.get(~B.Item, Pr.Talk.got(t), root) == Some{B.Item.call{o}} : Maybe<&2, B.Item>},
  +n2: Nat, +left: Nat, +room: Gc.Le(Nat.add(left, h), Hp.Regs.lim(r)), +at: {Nt.Mem.get(m, 24n) == Nt.Wd.num{n2} : Nt.Wd}, +q: Nat, +f: Co.Fuel(s, q), +e: Nt.Res, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +talk: Sa.Work.talk(u), +b1: Nt.Wd, +b2: Nt.Wd, +b3: Nt.Wd, +k: U32, +b5: Nt.Wd, +b6: Nt.Wd, +w: Nt.Wd,
  +said: {Pr.Talk.submit(t, k, Some{Pr.Landed{Pr.Talk.got(t), Some{B.Item.call{o}}}}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}, law_: W.Submits(),
  j: @+z: Nt.Res -> @d: Do.Does(Nt.Ins.call{Wk.Code.submit(Lo.S.b(s)), [Rt.L(4n), Co.Given()], Sure(s)}, q, Ls8(s, b1, b2, b3, k, b5, b6, w), R.St(m, Hp.Regs.at(r, h), Lo.S.g(s)), Lo.S.gs(s), z) -> {e == z : Nt.Res},
  g: Given.is(s, r, h, m, new, old, o, b1, b2, b3, k, b5, b6, w)) -> Co.Step(s, p, u, n2, left, q, e):
  match g:
    case Tuple{+w2, Tuple{+ex, +held}}:
      +pl = {Hq.Pl(s, r, h, new, old) : Q.Place}
      +ec = {Cs.fine.count(Lo.Env(s, r, m, new, old, ss), Lo.fine.env(s, r, m, new, old, ss, Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l))) : {Lo.S.c(s) == Hq.N() : Nat}}
      submitted(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, n2, left, room, at, q, e, u, talk, Subs(s, pl, k, w2, m, q), b1, b2, b3, k, b5, b6, w,
        +w3 => +st => +z => +ran => d => j(z, ([Fs.Wd.u32(k), w2], (w3, (st, (ex, (ran, d)))))),
        law_(pl, Hq.place.fine(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), t, run, qs, m, Hq.knows.of(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), k, o, u, cl, said, w2, held, Lo.S.e(s), Hq.J(s), Hq.past.of(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), q, Hq.steps.of(s, ec, q, f)))

# The handle
# ----------

def four.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +a: Nt.Wd, +b: Nt.Wd, +d: Nt.Wd, +n: Nat, +e0: {Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls) == Some{a} : Maybe<&2, Nt.Wd>}, +e1: {Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls) == Some{b} : Maybe<&2, Nt.Wd>},
  +e2: {Nt.State.exp(R.St(m, r, g), Rt.L(5n), ls) == Some{d} : Maybe<&2, Nt.Wd>}, +e3: R.Num(m, r, g, ls, Rt.Op1(Nt.Op.num{}, Rt.L(6n)), n)) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), Cm.Exp.next(), Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(6n))], ls) == Some{[a, b, d, Nt.Wd.num{n}]} : Maybe<&2, T.Mem()>}:
  +z = {Some{[a, b, d, Nt.Wd.num{n}]} : Maybe<&2, T.Mem()>}
  +x1 = {Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls) : Maybe<&2, Nt.Wd>}
  +x2 = {Nt.State.exp(R.St(m, r, g), Rt.L(5n), ls) : Maybe<&2, Nt.Wd>}
  +x3 = {Nt.State.exp(R.St(m, r, g), Rt.Op1(Nt.Op.num{}, Rt.L(6n)), ls) : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls), Some{a}, e0) : {Nt.Wds.cons(_, Nt.Wds.cons(x1, Nt.Wds.cons(x2, Nt.Wds.cons(x3, Some{Nil{}})))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, x1, Some{b}, e1) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(_, Nt.Wds.cons(x2, Nt.Wds.cons(x3, Some{Nil{}})))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, x2, Some{d}, e2) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(Some{b}, Nt.Wds.cons(_, Nt.Wds.cons(x3, Some{Nil{}})))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, x3, Some{Nt.Wd.num{n}}, e3) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(Some{b}, Nt.Wds.cons(Some{d}, Nt.Wds.cons(_, Some{Nil{}})))) == z : Maybe<&2, T.Mem()>}
  {==}

def cells.got(t: Pr.Talk, +got: Pr.Blocks()) -> {Pr.Talk.got(Kn.Cells(t, got)) == got : Pr.Blocks()}:
  match t:
    case Pr.Talk{_, _, _, _, _, _, _, _}: {==}

# what comes of the row when v is the run of the handle. got: the cells after it
def handled(+s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs), +got: Pr.Blocks(), +root: U32, +n2: Nat, +left: Nat, +v: Nt.Res, +q: Nat, +f: Co.Fuel(s, q), +e: Nt.Res, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +b1: Nt.Wd, +b2: Nt.Wd, +b3: Nt.Wd, +k: U32, +b5: Nt.Wd, +b6: Nt.Wd, law_: W.Submits(), i: Call.new(t, got, k, root, u, cl),
  j: @+w: Nt.Wd -> @+st: Nt.State -> @+z: Nt.Res -> @+ran: {v == Nt.Res.ret{w, st} : Nt.Res} -> @d: Do.Does(Nt.Ins.call{Wk.Code.submit(Lo.S.b(s)), [Rt.L(4n), Co.Given()], Sure(s)}, q, Ls8(s, b1, b2, b3, k, b5, b6, w), st, Lo.S.gs(s), z) -> {e == z : Nt.Res},
  d: Hh.Handled(Lo.Env(s, r, m, new, old, ss), got, root, n2, left, v)) -> Co.Step(s, p, u, n2, left, q, e):
  match i d:
    case Tuple{+o, Tuple{+hit, +said}} Tuple{+h2, Tuple{+m2, Tuple{+ss2, Tuple{+xs2, Tuple{+new2, Tuple{+old2, Tuple{+w, Tuple{+ran, Tuple{+inv2, Tuple{+seen2, Tuple{+room, Tuple{+at, +rooted}}}}}}}}}}}}:
      +t2 = {Kn.Cells(t, got) : Pr.Talk}
      +l2 = {Lo.settle(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, h2, m2, new2, old2, ss2, xs2, inv2, got, seen2) : Lo.Loop(s, p, Lo.D{r, h2, m2, new2, old2, ss2, xs2}, t2, run, c, qs)}
      +hit2 = {(%Equal.sym(Pr.Blocks(), Pr.Talk.got(t2), got, cells.got(t, got)) : {Pr.Table.get(~B.Item, _, root) == Some{B.Item.call{o}} : Maybe<&2, B.Item>}; hit) : {Pr.Table.get(~B.Item, Pr.Talk.got(t2), root) == Some{B.Item.call{o}} : Maybe<&2, B.Item>}}
      +talk = {talk.submit(t2, k, Pr.Talk.got(t2), o, u, cl, Co.loop.talk(s, p, r, h2, m2, new2, old2, ss2, xs2, t2, run, c, qs, l2), said) : Sa.Work.talk(u)}
      called(s, lk, p, r, h2, m2, new2, old2, ss2, xs2, t2, run, c, qs, l2, root, o, hit2, n2, left, room, at, q, f, e, u, cl, talk, b1, b2, b3, k, b5, b6, w, said, law_, +z => d2 => j(w, R.St(m2, Hp.Regs.at(r, h2), Lo.S.g(s)), z, ran, d2),
        given(s, p, r, h2, m2, new2, old2, ss2, xs2, t2, run, c, qs, l2, root, o, hit2, b1, b2, b3, k, b5, b6, w, rooted))

# the steps that the handle has after its slices
def left.of(+s: Lo.Sta, +n: Nat, +le: Gc.Le(n, By.len(Lo.S.all(s))), +q: Nat, +f: Co.Fuel(s, q)) -> Gc.Le(1n+n, q):
  L.lin([n, By.len(Lo.S.all(s)), Lo.S.c(s), q], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}, L.P{L.C{60n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{3n}}], (le, (f, Unit{})), {==})

def enough.of(+n: Nat, +a: Nat, +c: Nat, +u: Nat, +q: Nat, +le: Gc.Le(n, a), +e: {Nat.add(1n+n, u) == q : Nat}, +f: Gc.Le(Nat.add(Nat.mul(4n, a), Nat.add(60n, Nat.mul(4n, c))), q)) -> Gc.Le(Nat.add(Nat.mul(2n, a), Nat.add(40n, c)), u):
  +f2 = {(%Equal.sym(Nat, Nat.add(1n+n, u), q, e) : Gc.Le(Nat.add(Nat.mul(4n, a), Nat.add(60n, Nat.mul(4n, c))), _); f) : Gc.Le(Nat.add(Nat.mul(4n, a), Nat.add(60n, Nat.mul(4n, c))), Nat.add(1n+n, u))}
  L.lin([n, a, c, u], L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{40n}, L.V{2n}}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}, L.P{L.C{60n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}}], (le, (f2, Unit{})), {==})

def NamesOf(+s: Lo.Sta) -> B.Names:
  Ns.Names.of(Lo.S.ns(s), Lo.S.us(s))

# where the slices start
def Pre4(+pre: Fs.Bytes(), +k: U32, +root: U32, +hs: Sr.Slices()) -> Fs.Bytes():
  Fs.Plus(Fs.Plus(Hq.Pre2(pre, 3, k), Fs.Field(root)), Fs.Field(Sr.Count(Hh.Count(hs))))

def Tail(+k: U32, +root: U32, +hs: Sr.Slices(), +zs: Fs.Bytes()) -> Fs.Bytes():
  Rb.Name(k, Sr.Handle.row(Pr.Handle{root, hs}, zs))

# L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}CT: a new call waits; or the step gives up
def submit.step(+s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +k: U32, +root: U32, +hs: Sr.Slices(), +zs: Fs.Bytes(), +at: Co.At(s, pre, 3, Tail(k, root, hs, zs)), +room: Gc.Le(Nat.add(By.len(Rb.Name(3, Tail(k, root, hs, zs))), h), Hp.Regs.lim(r)), +q: Nat, +f: Co.Fuel(s, q),
  +u: Pr.Talk, +cl: List<&2, Pr.Claim>, law_: W.Submits(), d: Reads(t, hs, NamesOf(s), k, root, u, cl)) ->
  Co.Step(s, p, u, By.len(Hh.Pres(hs, Pre4(pre, k, root, hs))), By.len(zs), q, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})):
  match d:
    case Tuple{+got, Tuple{+says, i}}:
      +n = Hh.Count(hs)
      +v = Sr.Count(n)
      +y3 = Sr.Slices.row(hs, zs)
      +y2 = Rb.Name(v, y3)
      +y1 = Rb.Name(root, y2)
      +p1 = Fs.Plus(pre, Fs.Field(3))
      +p2 = Fs.Plus(p1, Fs.Field(k))
      +p3 = Fs.Plus(p2, Fs.Field(root))
      +p4 = Fs.Plus(p3, Fs.Field(v))
      +m1 = {Ev.Read.mem(3, pre, m) : T.Mem()}
      +m2 = {Ev.Read.mem(k, p1, m1) : T.Mem()}
      +m3 = {Ev.Read.mem(root, p2, m2) : T.Mem()}
      +m4 = {Ev.Read.mem(v, p3, m3) : T.Mem()}
      +l1 = {Co.loop.read(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, 3, pre) : Lo.Loop(s, p, Lo.D{r, h, m1, new, old, ss, xs}, t, run, c, qs)}
      +l2 = {Co.loop.read(s, p, r, h, m1, new, old, ss, xs, t, run, c, qs, l1, k, p1) : Lo.Loop(s, p, Lo.D{r, h, m2, new, old, ss, xs}, t, run, c, qs)}
      +l3 = {Co.loop.read(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2, root, p2) : Lo.Loop(s, p, Lo.D{r, h, m3, new, old, ss, xs}, t, run, c, qs)}
      +l4 = {Co.loop.read(s, p, r, h, m3, new, old, ss, xs, t, run, c, qs, l3, v, p3) : Lo.Loop(s, p, Lo.D{r, h, m4, new, old, ss, xs}, t, run, c, qs)}
      +at1 = {Et.at.next(s, pre, 3, Tail(k, root, hs, zs), at) : Co.At(s, p1, k, y1)}
      +at2 = {Et.at.next(s, p1, k, y1, at1) : Co.At(s, p2, root, y2)}
      +at3 = {Et.at.next(s, p2, root, y2, at2) : Co.At(s, p3, v, y3)}
      +at4 = {Et.at.next(s, p3, v, y3, at3) : {Lo.S.all(s) == Fs.Plus(p4, y3) : Fs.Bytes()}}
      +room4 = {Et.room.next(r, h, v, y3, Et.room.next(r, h, root, y2, Et.room.next(r, h, k, y1, Et.room.next(r, h, 3, Tail(k, root, hs, zs), room)))) : Gc.Le(Nat.add(By.len(y3), h), Hp.Regs.lim(r))}
      +x = {Lo.Env(s, r, m4, new, old, ss) : Cs.Env}
      +fine = {Lo.fine.env(s, r, m4, new, old, ss, Co.loop.fine(s, p, r, h, m4, new, old, ss, xs, t, run, c, qs, l4)) : Cs.Env.fine(x)}
      +le = {K.le.trans(n, By.len(y3), By.len(Lo.S.all(s)), K.le.trans(n, Nat.add(n, By.len(zs)), By.len(y3), K.le.add(n, By.len(zs)), Sr.slices.le(hs, zs)), Hh.rest.le(x, p4, y3, at4)) : Gc.Le(n, By.len(Lo.S.all(s)))}
      +w = Nat.sub(q, 1n+n)
      +eq = {K.le.sub(1n+n, q, left.of(s, n, le, q, f)) : {Nat.add(1n+n, w) == q : Nat}}
      +g = Lo.S.g(s)
      +rh = {Hp.Regs.at(r, h) : Gc.Regs}
      +ls6 = {[Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{By.len(pre)}, Fs.Wd.u32(3), Nt.Wd.num{By.len(p1)}, Fs.Wd.u32(k), Fs.Wd.u32(root), Fs.Wd.u32(v)] : T.Mem()}
      +a4 = {Nt.Wd.num{By.len(p4)} : Nt.Wd}
      +more = {Nt.Ins.call{Wk.Code.submit(Lo.S.b(s)), [Rt.L(4n), Co.Given()], Sure(s)} : Nt.Ins}
      +hand = {Nt.Ins.call{Cm.Code.handle(Wk.Code.values(Lo.S.b(s))), [Rt.L(0n), Cm.Exp.next(), Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(6n))], more} : Nt.Ins}
      +cd = Wk.Code.codec(Lo.S.b(s))
      handled(s, lk, p, r, h, m4, new, old, ss, xs, t, run, c, qs, l4, got, root, By.len(Hh.Pres(hs, p4)), By.len(zs), Sl2.Run(x, 1n+Nat.add(n, w), By.len(p4), root, n, h, m4), q, f, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs}), u, cl,
        Nt.Wd.num{By.len(pre)}, Fs.Wd.u32(3), Nt.Wd.num{By.len(p1)}, k, Fs.Wd.u32(root), Fs.Wd.u32(v), law_, i,
        +w7 => +st => +z => +ran => d2 => Co.command.run(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, 3, Tail(k, root, hs, zs), at, q, f, z, Inr{({==}, Inl{({==},
          Co.field(s, lk, p, r, h, m1, new, old, ss, xs, t, run, c, qs, l1, p1, k, y1, at1, Cd.Field.get(cd, Rt.L(0n), Cm.Exp.next(), Cd.Field.get(cd, Rt.L(0n), Cm.Exp.next(), hand)), Rt.L(3n), q, f, Co.Ls4(s, pre, 3), {==}, {==}, z,
            Co.field(s, lk, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2, p2, root, y2, at2, Cd.Field.get(cd, Rt.L(0n), Cm.Exp.next(), hand), Cm.Exp.next(), q, f, Nt.Wds.snoc(Co.Ls4(s, pre, 3), Fs.Wd.u32(k)), {==}, Co.next.at(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2, Nt.Wd.num{By.len(p2)}, Nt.Wds.snoc(Co.Ls4(s, pre, 3), Fs.Wd.u32(k)), Me.get.same(m1, 24n, Nt.Wd.num{By.len(p2)})), z,
              Co.field(s, lk, p, r, h, m3, new, old, ss, xs, t, run, c, qs, l3, p3, v, y3, at3, hand, Cm.Exp.next(), q, f, Nt.Wds.snoc(Nt.Wds.snoc(Co.Ls4(s, pre, 3), Fs.Wd.u32(k)), Fs.Wd.u32(root)), {==}, Co.next.at(s, p, r, h, m3, new, old, ss, xs, t, run, c, qs, l3, Nt.Wd.num{By.len(p3)}, Nt.Wds.snoc(Nt.Wds.snoc(Co.Ls4(s, pre, 3), Fs.Wd.u32(k)), Fs.Wd.u32(root)), Me.get.same(m2, 24n, Nt.Wd.num{By.len(p3)})), z,
                (Sl2.Args(x, By.len(p4), root, n), (w7, (st, (four.args(m4, rh, g, ls6, Nt.Wd.adr{Lo.S.e(s)}, a4, Fs.Wd.u32(root), n, {==}, Co.next.at(s, p, r, h, m4, new, old, ss, xs, t, run, c, qs, l4, a4, ls6, Me.get.same(m3, 24n, a4)), {==}, Bk.count.exp(m4, rh, g, ls6, Rt.L(6n), v, n, Hh.count.is(x, fine, n, le), {==})),
                  ((%eq : {Sl2.Run(x, _, By.len(p4), root, n, h, m4) == Nt.Res.ret{w7, st} : Nt.Res}; ran), d2)))))))))})}),
        Hh.handle.run(hs, x, fine, Lo.linked.handle(s, r, m4, new, old, ss, lk), h, m4, new, old, ss, xs, Co.loop.inv(s, p, r, h, m4, new, old, ss, xs, t, run, c, qs, l4), Pr.Talk.got(t), Co.has.got(t, Lo.S.cs(s), run, qs, ss, m4, Co.loop.has(s, p, r, h, m4, new, old, ss, xs, t, run, c, qs, l4)), got, says, p4, zs, at4, room4, root, w,
          enough.of(n, By.len(Lo.S.all(s)), Lo.S.c(s), w, q, le, eq, f)))
