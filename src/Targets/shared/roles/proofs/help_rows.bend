# roles: all commands of a row, in a helper
# ==========================================
#
# By induction on the row: Loop holds after each command, for what both sides know then.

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
import ../main.bend as Ma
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
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ./help_submit.bend as Hs
import ./help_end.bend as He

# What both sides hear
# --------------------

def Some.heard(+h: Maybe<&2, Pr.Heard>, +u: Pr.Talk) -> Data:
  Hp.Ex(List<&2, Pr.Claim>, cl => {h == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>})

def also.of(h: Maybe<&2, Pr.Heard>, +cs: List<&2, Pr.Claim>, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, e: {Pr.Heard.also(cs, h) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> Some.heard(h, u):
  match h e:
    case None{} e: K.none.some(Pr.Heard, Some.heard(None{}, u), Pr.Heard{u, cl}, e)
    case Some{Pr.Heard{+t, +ds}} +e:
      %Hq.heard.talk(t, u, List.append(&2, Pr.Claim, cs, ds), cl, e) : Some.heard(Some{Pr.Heard{t, ds}}, _)
      (ds, {==})

# the first command gives t1, and the others u
def Both(+h: Maybe<&2, Pr.Heard>, +rest: List<&2, Pr.Say<Fs.Bytes()>>, +ns: B.Names, +u: Pr.Talk) -> Data:
  Hp.Ex(Pr.Talk, t1 => Gc.And(Some.heard(h, t1), Some.heard(Pr.Says.hear(rest, False{}, ns, t1), u)))

def both.of(h: Maybe<&2, Pr.Heard>, +rest: List<&2, Pr.Say<Fs.Bytes()>>, +ns: B.Names, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, e: {Pr.Heard.next(h, x => Pr.Says.hear(rest, False{}, ns, x)) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> Both(h, rest, ns, u):
  match h e:
    case None{} e: K.none.some(Pr.Heard, Both(None{}, rest, ns, u), Pr.Heard{u, cl}, e)
    case Some{Pr.Heard{+t, +cs}} e: (t, ((cs, {==}), also.of(Pr.Says.hear(rest, False{}, ns, t), cs, u, cl, e)))

def ready.is(t: Pr.Talk, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, h: Sa.Work.talk(t), e: {Pr.Talk.ready(t) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> {t == u : Pr.Talk}:
  match t h e:
    case Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{_, +ew} +e:
      +n = {Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, work, rest, asked} : Pr.Talk}
      %Equal.sym(Pr.Wait, wait, Pr.Wait.none{}, ew) : {Pr.Talk{got, sent, lent, _, open, work, rest, asked} == u : Pr.Talk}
      Hq.heard.talk(n, u, Nil{}, cl, (%ew : {Bool.pick(Maybe<&2, Pr.Heard>, Pr.Wait.is_over(_, open), Some{Pr.Heard{n, Nil{}}}, None{}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}; e))

def evict.is(t: Pr.Talk, +ns: List<&2, U32>, +bs: B.Names, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, e: {Pr.Say.hear(Pr.Say.evict{ns}, False{}, bs, t) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> {Kn.Cells(t, Pr.Table.cut(~B.Item, ns, Pr.Talk.got(t))) == u : Pr.Talk}:
  match t e:
    case Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} e: Hq.heard.talk(Pr.Talk{Pr.Table.cut(~B.Item, ns, got), sent, lent, wait, open, work, rest, asked}, u, Nil{}, cl, e)

# a helper has no offers
def open.nil(t: Pr.Talk) -> Data:
  match t:
    case Pr.Talk{_, _, _, _, open, _, _, _}: {open == Nil{} : Pr.Table(Pr.Open)}

def has.open(t: Pr.Talk, +cs: Cs.Cuts(), +run: List<&2, H.Call>, +qs: H.Nexts(), +ss: H.Seens(), +m: T.Mem(), h: H.Worker.has(t, cs, run, Nil{}, qs, ss, m)) -> open.nil(t):
  match t h:
    case Pr.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{Tuple{e, _}, _}}: e

def local.no(t: Pr.Talk, +k: U32, +y: Pr.Heard, -d: Data, o: open.nil(t), e: {Pr.Talk.local(t, k) == Some{y} : Maybe<&2, Pr.Heard>}) -> d:
  match t o e:
    case Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +o e:
      K.none.some(Pr.Heard, d, y, (%o : {Maybe.map(&2, Pr.Open, Pr.Heard, _ => Pr.Heard{Pr.Talk{got, sent, lent, wait, Pr.Table.del(~Pr.Open, _, k), work, rest, asked}, Nil{}}, Pr.Table.get(~Pr.Open, _, k)) == Some{y} : Maybe<&2, Pr.Heard>}; e))

def value.no(t: Pr.Talk, l: Maybe<&2, Pr.Landed>, +k: U32, +y: Pr.Heard, -d: Data, o: open.nil(t), e: {Pr.Talk.value(t, k, l) == Some{y} : Maybe<&2, Pr.Heard>}) -> d:
  match t l o e:
    case Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} None{} _ e: K.none.some(Pr.Heard, d, y, e)
    case Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Some{Pr.Landed{+g2, +x}} +o e:
      K.none.some(Pr.Heard, d, y, (%o : {Pr.Talk.value(Pr.Talk{got, sent, lent, wait, _, work, rest, asked}, k, Some{Pr.Landed{g2, x}}) == Some{y} : Maybe<&2, Pr.Heard>}; e))

# One command
# -----------

# e: the run at a command. zs: the bytes after it; t1: what both sides know then
def Went(+s: Lo.Sta, +p: Lo.Par, +zs: Fs.Bytes(), +q: Nat, +t1: Pr.Talk, +e: Nt.Res) -> Data:
  Hp.Ex(Fs.Bytes(), pre => Gc.And({Lo.S.all(s) == Fs.Plus(pre, zs) : Fs.Bytes()}, Co.Step(s, p, t1, By.len(pre), By.len(zs), q, e)))

def pres.at(hs: Sr.Slices(), +x: Cs.Env, +pre: Fs.Bytes(), +tail: Fs.Bytes(), +at: {Cs.E.all(x) == Fs.Plus(pre, Sr.Slices.row(hs, tail)) : Fs.Bytes()}) -> {Cs.E.all(x) == Fs.Plus(Hh.Pres(hs, pre), tail) : Fs.Bytes()}:
  match hs at:
    case Nil{} at: at
    case Con{Pr.Slice{+cell, +kids, +body}, +rest} +at: pres.at(rest, x, Hh.Pre(pre, cell, kids, body), tail, Hh.at.slice(x, pre, cell, kids, body, Sr.Slices.row(rest, tail), at))

def submit.at(+s: Lo.Sta, +x: Cs.Env, +ex: {Cs.E.all(x) == Lo.S.all(s) : Fs.Bytes()}, +pre: Fs.Bytes(), +k: U32, +root: U32, +hs: Sr.Slices(), +zs: Fs.Bytes(), +at: Co.At(s, pre, 3, Hs.Tail(k, root, hs, zs))) -> {Lo.S.all(s) == Fs.Plus(Hh.Pres(hs, Hs.Pre4(pre, k, root, hs)), zs) : Fs.Bytes()}:
  +y3 = Sr.Slices.row(hs, zs)
  +y2 = Rb.Name(Sr.Count(Hh.Count(hs)), y3)
  +p2 = Hq.Pre2(pre, 3, k)
  +a4 = {Et.at.next(s, Fs.Plus(p2, Fs.Field(root)), Sr.Count(Hh.Count(hs)), y3, Et.at.next(s, p2, root, y2, Et.at.next(s, Fs.Plus(pre, Fs.Field(3)), k, Rb.Name(root, y2), Et.at.next(s, pre, 3, Hs.Tail(k, root, hs, zs), at)))) : {Lo.S.all(s) == Fs.Plus(Hs.Pre4(pre, k, root, hs), y3) : Fs.Bytes()}}
  %ex : {_ == Fs.Plus(Hh.Pres(hs, Hs.Pre4(pre, k, root, hs)), zs) : Fs.Bytes()}
  pres.at(hs, x, Hs.Pre4(pre, k, root, hs), zs, Equal.trans(Fs.Bytes(), Cs.E.all(x), Lo.S.all(s), Fs.Plus(Hs.Pre4(pre, k, root, hs), y3), ex, a4))

def with.talk(+s: Lo.Sta, +p: Lo.Par, +zs: Fs.Bytes(), +q: Nat, +t1: Pr.Talk, +t2: Pr.Talk, +e: Nt.Res, +et: {t1 == t2 : Pr.Talk}, h: Went(s, p, zs, q, t1, e)) -> Went(s, p, zs, q, t2, e):
  %et : Went(s, p, zs, q, _, e)
  h

# FACT: any command that a helper gets
def say.step(y: Pr.Say<Fs.Bytes()>, +s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +zs: Fs.Bytes(), +at: {Lo.S.all(s) == Fs.Plus(pre, Sr.Say.row(y, zs)) : Fs.Bytes()}, +room: Gc.Le(Nat.add(By.len(Sr.Say.row(y, zs)), h), Hp.Regs.lim(r)), +q: Nat, +f: Co.Fuel(s, q),
  +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +said: {Pr.Say.hear(y, False{}, Hs.NamesOf(s), t) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}, laws: W.Submits() & W.Cancels()) -> Went(s, p, zs, q, u, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})):
  match y at room said laws:
    case Pr.Say.begin{_} _ _ e _: K.none.some(Pr.Heard, Went(s, p, zs, q, u, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})), Pr.Heard{u, cl}, e)
    case Pr.Say.response{_} _ _ e _: K.none.some(Pr.Heard, Went(s, p, zs, q, u, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})), Pr.Heard{u, cl}, e)
    case Pr.Say.local{+k} _ _ e _: local.no(t, k, Pr.Heard{u, cl}, Went(s, p, zs, q, u, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})), has.open(t, Lo.S.cs(s), run, qs, ss, m, Co.loop.has(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), e)
    case Pr.Say.value{+k, +hd} _ _ e _: value.no(t, Pr.Handle.read(Hs.NamesOf(s), Pr.Talk.got(t), hd), k, Pr.Heard{u, cl}, Went(s, p, zs, q, u, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})), has.open(t, Lo.S.cs(s), run, qs, ss, m, Co.loop.has(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), e)
    case Pr.Say.submit{+k, Pr.Handle{+root, +hs}} +at +room +e Tuple{law_, _}:
      (Hh.Pres(hs, Hs.Pre4(pre, k, root, hs)), (submit.at(s, Lo.Env(s, r, m, new, old, ss), {==}, pre, k, root, hs, zs, at),
        Hs.submit.step(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, k, root, hs, zs, at, room, q, f, u, cl, law_, Hs.reads.of(Pr.Slices.read(hs, Hs.NamesOf(s), Some{Pr.Talk.got(t)}), t, hs, Hs.NamesOf(s), k, root, u, cl, {==}, e))))
    case Pr.Say.cancel{+k} +at +room +e Tuple{_, law_}:
      (Hq.Pre2(pre, 4, k), (Et.at.next(s, Fs.Plus(pre, Fs.Field(4)), k, zs, Et.at.next(s, pre, 4, Rb.Name(k, zs), at)), Hq.cancel.step(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, k, zs, at, room, q, f, u, cl, e, law_)))
    case Pr.Say.evict{+ns} +at +room +e _:
      +v = Sr.Count(Ev.len(ns))
      +p1 = Fs.Plus(pre, Fs.Field(9))
      with.talk(s, p, zs, q, Kn.Cells(t, Pr.Table.cut(~B.Item, ns, Pr.Talk.got(t))), u, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs}), evict.is(t, ns, Hs.NamesOf(s), u, cl, e),
        (Rb.End(ns, Fs.Plus(p1, Fs.Field(v))), (Hh.at.names(Lo.Env(s, r, m, new, old, ss), Fs.Plus(p1, Fs.Field(v)), ns, zs, Et.at.next(s, p1, v, Rb.Names(ns, zs), Et.at.next(s, pre, 9, Sr.List.row(ns, zs), at))), Et.evict.step(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, ns, zs, at, room, q, f))))
    case Pr.Say.welcome{True{}} +at +room +e _:
      with.talk(s, p, zs, q, t, u, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs}), Hq.heard.talk(t, u, Nil{}, cl, e), (Fs.Plus(pre, Fs.Field(11)), (Et.at.next(s, pre, 11, zs, at), Et.hint.step(True{}, s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, zs, at, room, q, f))))
    case Pr.Say.welcome{False{}} +at +room +e _:
      with.talk(s, p, zs, q, t, u, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs}), Hq.heard.talk(t, u, Nil{}, cl, e), (Fs.Plus(pre, Fs.Field(12)), (Et.at.next(s, pre, 12, zs, at), Et.hint.step(False{}, s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, zs, at, room, q, f))))

# The row
# -------

# the laws of the queue, once for each command
def Laws(ss: List<&2, Pr.Say<Fs.Bytes()>>) -> Type:
  match ss:
    case Nil{}: Unit
    case Con{_, rest}: (W.Submits() & W.Cancels()) & Laws(rest)

def Par.c(p: Lo.Par) -> Maybe<&2, Sm.Call>:
  match p:
    case Lo.P{_, _, c}: c

# the call that is there now is the one from before, or there is none
def resumes(+s: Lo.Sta, p: Lo.Par, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +m: T.Mem(), +fr: He.Resumes(s, Par.c(p)), h: Lo.Kept(p, run, c, m)) -> He.Resumes(s, c):
  match p fr h:
    case Lo.P{_, _, +c0} +fr Tuple{_, Inl{Tuple{_, +e}}}: (%Equal.sym(Maybe<&2, Sm.Call>, c, c0, e) : He.Resumes(s, _); fr)
    case Lo.P{_, _, +c0} _ Tuple{_, Inr{Tuple{_, +e}}}: (%Equal.sym(Maybe<&2, Sm.Call>, c, None{}, e) : He.Resumes(s, _); Unit{})

def fuel.up(+s: Lo.Sta, +n: Nat, +f: Nat, +h: Co.Fuel(s, f)) -> Co.Fuel(s, Nat.add(n, f)):
  K.le.trans(Nat.add(Nat.mul(4n, By.len(Lo.S.all(s))), Nat.add(60n, Nat.mul(4n, Lo.S.c(s)))), f, Nat.add(n, f), h, L.le.up(n, f))

def Count(ss: List<&2, Pr.Say<Fs.Bytes()>>) -> Nat:
  List.length(&2, Pr.Say<Fs.Bytes()>, ss)

def went.next(+s: Lo.Sta, +p: Lo.Par, +zs: Fs.Bytes(), +t1: Pr.Talk, +u: Pr.Talk, +e: Nt.Res, +n: Nat, +f: Nat,
  more: @+pre: Fs.Bytes() -> @+at: {Lo.S.all(s) == Fs.Plus(pre, zs) : Fs.Bytes()} -> @+r: Gc.Regs -> @+h: Nat -> @+m: T.Mem() -> @+new: Cs.Spots() -> @+old: Cs.Spots() -> @+ss: H.Seens() -> @+xs: T.Slots() -> @+run: List<&2, H.Call> -> @+c: Maybe<&2, Sm.Call> -> @+qs: H.Nexts() ->
    @+l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t1, run, c, qs) -> @+room: Gc.Le(Nat.add(By.len(zs), h), Hp.Regs.lim(r)) -> He.End(s, p, u, f, Lo.Run(s, 1n+Nat.add(n, f), By.len(pre), Lo.D{r, h, m, new, old, ss, xs})),
  w: Went(s, p, zs, 1n+Nat.add(n, f), t1, e)) -> He.End(s, p, u, f, e):
  match w:
    case Tuple{+pre, Tuple{+at, Inl{Tuple{+st, +ran}}}}: Inl{(st, ran)}
    case Tuple{+pre, Tuple{+at, Inr{Tuple{Lo.D{+r, +h, +m, +new, +old, +ss, +xs}, Tuple{+run, Tuple{+c, Tuple{+qs, Tuple{+l, Tuple{+room, +ran}}}}}}}}}:
      %Equal.sym(Nt.Res, e, Lo.Run(s, 1n+Nat.add(n, f), By.len(pre), Lo.D{r, h, m, new, old, ss, xs}), ran) : He.End(s, p, u, f, _)
      more(pre, at, r, h, m, new, old, ss, xs, run, c, qs, l, room)

def rows.both(+y: Pr.Say<Fs.Bytes()>, +rest: List<&2, Pr.Say<Fs.Bytes()>>, +s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +at: {Lo.S.all(s) == Fs.Plus(pre, Sr.Say.row(y, Sr.Says.row(rest))) : Fs.Bytes()}, +room: Gc.Le(Nat.add(By.len(Sr.Say.row(y, Sr.Says.row(rest))), h), Hp.Regs.lim(r)), +f: Nat, +fuel: Co.Fuel(s, f), +u: Pr.Talk, law_: W.Submits() & W.Cancels(),
  d: Both(Pr.Say.hear(y, False{}, Hs.NamesOf(s), t), rest, Hs.NamesOf(s), u),
  more: @+t1: Pr.Talk -> @+d1: Some.heard(Pr.Says.hear(rest, False{}, Hs.NamesOf(s), t1), u) -> @+pre1: Fs.Bytes() -> @+at1: {Lo.S.all(s) == Fs.Plus(pre1, Sr.Says.row(rest)) : Fs.Bytes()} -> @+r1: Gc.Regs -> @+h1: Nat -> @+m1: T.Mem() -> @+new1: Cs.Spots() -> @+old1: Cs.Spots() -> @+ss1: H.Seens() -> @+xs1: T.Slots() -> @+run1: List<&2, H.Call> -> @+c1: Maybe<&2, Sm.Call> -> @+qs1: H.Nexts() ->
    @+l1: Lo.Loop(s, p, Lo.D{r1, h1, m1, new1, old1, ss1, xs1}, t1, run1, c1, qs1) -> @+room1: Gc.Le(Nat.add(By.len(Sr.Says.row(rest)), h1), Hp.Regs.lim(r1)) -> He.End(s, p, u, f, Lo.Run(s, 1n+Nat.add(Count(rest), f), By.len(pre1), Lo.D{r1, h1, m1, new1, old1, ss1, xs1}))) ->
  He.End(s, p, u, f, Lo.Run(s, 2n+Nat.add(Count(rest), f), By.len(pre), Lo.D{r, h, m, new, old, ss, xs})):
  match d:
    case Tuple{+t1, Tuple{Tuple{+cl1, +e1}, +d1}}:
      +zs = Sr.Says.row(rest)
      went.next(s, p, zs, t1, u, Lo.Run(s, 2n+Nat.add(Count(rest), f), By.len(pre), Lo.D{r, h, m, new, old, ss, xs}), Count(rest), f,
        +pre1 => +at1 => +r1 => +h1 => +m1 => +new1 => +old1 => +ss1 => +xs1 => +run1 => +c1 => +qs1 => +l1 => +room1 => more(t1, d1, pre1, at1, r1, h1, m1, new1, old1, ss1, xs1, run1, c1, qs1, l1, room1),
        say.step(y, s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, zs, at, room, 1n+Nat.add(Count(rest), f), fuel.up(s, 1n+Count(rest), f, fuel), t1, cl1, e1, law_))

# FACT: the row from any place on
def rows(ys: List<&2, Pr.Say<Fs.Bytes()>>, +s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +at: {Lo.S.all(s) == Fs.Plus(pre, Sr.Says.row(ys)) : Fs.Bytes()}, +room: Gc.Le(Nat.add(By.len(Sr.Says.row(ys)), h), Hp.Regs.lim(r)), +f: Nat, +fuel: Co.Fuel(s, f), +fr: He.Resumes(s, Par.c(p)),
  +u: Pr.Talk, d: Some.heard(Pr.Says.hear(ys, False{}, Hs.NamesOf(s), t), u), laws: Laws(ys)) -> He.End(s, p, u, f, Lo.Run(s, 1n+Nat.add(Count(ys), f), By.len(pre), Lo.D{r, h, m, new, old, ss, xs})):
  match ys at room d laws:
    case Nil{} +at +room Tuple{+cl, +e} _:
      %ready.is(t, u, cl, Co.loop.talk(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), e) : He.End(s, p, _, f, Lo.Run(s, 1n+f, By.len(pre), Lo.D{r, h, m, new, old, ss, xs}))
      He.end.step(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, Nil{}, at, room, f, fuel, resumes(s, p, run, c, m, fr, Co.loop.kept(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)))
    case Con{+y, +rest} +at +room Tuple{+cl, +e} Tuple{law_, more}:
      rows.both(y, rest, s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, at, room, f, fuel, u, law_, both.of(Pr.Say.hear(y, False{}, Hs.NamesOf(s), t), rest, Hs.NamesOf(s), u, cl, e),
        +t1 => +d1 => +pre1 => +at1 => +r1 => +h1 => +m1 => +new1 => +old1 => +ss1 => +xs1 => +run1 => +c1 => +qs1 => +l1 => +room1 => rows(rest, s, lk, p, r1, h1, m1, new1, old1, ss1, xs1, t1, run1, c1, qs1, l1, pre1, at1, room1, f, fuel, fr, u, d1, more))
