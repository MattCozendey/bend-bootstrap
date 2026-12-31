# roles: the functions of a helper, and how long a row is
# ========================================================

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
import ../block.bend as Bl
import ../message.bend as Msg
import ../collect.bend as Col
import ./call_spec.bend as C
import ./help_rows.bend as Hr

# The functions
# -------------

def Fs2() -> Data:
  List<&2, Nt.Fun>

def funs.left(xs: Fs2(), +ys: Fs2(), +fs: Fs2(), h: Gc.Funs.in(List.append(&2, Nt.Fun, xs, ys), fs)) -> Gc.Funs.in(xs, fs):
  match xs h:
    case Nil{} _: Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest} Tuple{e, g}: (e, funs.left(rest, ys, fs, g))

def funs.right(xs: Fs2(), +ys: Fs2(), +fs: Fs2(), h: Gc.Funs.in(List.append(&2, Nt.Fun, xs, ys), fs)) -> Gc.Funs.in(ys, fs):
  match xs h:
    case Nil{} h: h
    case Con{Nt.Fun{+f, +n, +c}, +rest} Tuple{_, g}: funs.right(rest, ys, fs, g)

# the lists of Wk.Role.funs
def F1(+b: Nat, +y: Rt.Layout, ps: List<&2, Wk.Part>) -> Fs2():
  +s = Ss.Slots.of(y)
  [Rt.Def(Wk.Code.part(b), 2n, Wk.Parts.tests(24n, 1, ps)), Wk.Fun.next(b, s), Wk.Fun.finish(b, Ss.Layout.role(y)), Wk.Fun.commands(b), Wk.Fun.submit(b, s), Wk.Fun.cancel(b, s), Wk.Fun.pack(b)]
def F7(+b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> Fs2():
  List.append(&2, Nt.Fun, Msg.Message.funs(Wk.Code.tell(b), Wk.Code.codec(b)), List.append(&2, Nt.Fun, Col.Collect.funs(Wk.Code.alloc(b), y), Bl.Block.funs(Wk.Code.block(b), ns, Wk.Read.call(b))))
def F5(+b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> Fs2():
  List.append(&2, Nt.Fun, Ss.Slots.funs(Wk.Code.slots(b), Ss.Slots.of(y)), F7(b, y, ns))
def F4(+b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> Fs2():
  List.append(&2, Nt.Fun, Cm.Commands.funs(Cm.Ways{Wk.Code.values(b), Wk.Code.codec(b), Wk.Code.block(b), Wk.Code.slots(b), Ss.Slots.of(y)}), F5(b, y, ns))
def F3(+b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> Fs2():
  List.append(&2, Nt.Fun, Cd.Codec.funs(Wk.Code.codec(b)), F4(b, y, ns))
def F2(+b: Nat, +y: Rt.Layout, +ns: Nm.Names) -> Fs2():
  List.append(&2, Nt.Fun, Wk.Funs.resume(Wk.Words.most(), b, 0n), F3(b, y, ns))

# all of them, list by list
def Each(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +ps: List<&2, Wk.Part>, +fs: Fs2()) -> Data:
  Gc.And(Gc.Funs.in(F1(b, y, ps), fs), Gc.And(Gc.Funs.in(Wk.Funs.resume(Wk.Words.most(), b, 0n), fs), Gc.And(Gc.Funs.in(Cd.Codec.funs(Wk.Code.codec(b)), fs),
    Gc.And(Gc.Funs.in(Cm.Commands.funs(Cm.Ways{Wk.Code.values(b), Wk.Code.codec(b), Wk.Code.block(b), Wk.Code.slots(b), Ss.Slots.of(y)}), fs), Gc.And(Gc.Funs.in(Ss.Slots.funs(Wk.Code.slots(b), Ss.Slots.of(y)), fs), Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), ns, Wk.Read.call(b)), fs))))))

def each.of(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +ps: List<&2, Wk.Part>, +fs: Fs2(), +h: Gc.Funs.in(Wk.Role.funs(b, y, ns, ps), fs)) -> Each(b, y, ns, ps, fs):
  +h2 = {funs.right(F1(b, y, ps), F2(b, y, ns), fs, h) : Gc.Funs.in(F2(b, y, ns), fs)}
  +h3 = {funs.right(Wk.Funs.resume(Wk.Words.most(), b, 0n), F3(b, y, ns), fs, h2) : Gc.Funs.in(F3(b, y, ns), fs)}
  +h4 = {funs.right(Cd.Codec.funs(Wk.Code.codec(b)), F4(b, y, ns), fs, h3) : Gc.Funs.in(F4(b, y, ns), fs)}
  +w = {Cm.Commands.funs(Cm.Ways{Wk.Code.values(b), Wk.Code.codec(b), Wk.Code.block(b), Wk.Code.slots(b), Ss.Slots.of(y)}) : Fs2()}
  +h5 = {funs.right(w, F5(b, y, ns), fs, h4) : Gc.Funs.in(F5(b, y, ns), fs)}
  +h7 = {funs.right(Ss.Slots.funs(Wk.Code.slots(b), Ss.Slots.of(y)), F7(b, y, ns), fs, h5) : Gc.Funs.in(F7(b, y, ns), fs)}
  +m = {Msg.Message.funs(Wk.Code.tell(b), Wk.Code.codec(b)) : Fs2()}
  +c = {Col.Collect.funs(Wk.Code.alloc(b), y) : Fs2()}
  +bl = {Bl.Block.funs(Wk.Code.block(b), ns, Wk.Read.call(b)) : Fs2()}
  (funs.left(F1(b, y, ps), F2(b, y, ns), fs, h), (funs.left(Wk.Funs.resume(Wk.Words.most(), b, 0n), F3(b, y, ns), fs, h2), (funs.left(Cd.Codec.funs(Wk.Code.codec(b)), F4(b, y, ns), fs, h3),
    (funs.left(w, F5(b, y, ns), fs, h4), (funs.left(Ss.Slots.funs(Wk.Code.slots(b), Ss.Slots.of(y)), F7(b, y, ns), fs, h5), funs.right(c, bl, fs, funs.right(m, List.append(&2, Nt.Fun, c, bl), fs, h7)))))))

# those that go on with a call
def resume.at(n: Nat, j: Nat, +b: Nat, +i: Nat, +gs: Fs2(), +lt: Gc.Le(1n+j, n), h: Gc.Funs.in(Wk.Funs.resume(n, b, i), gs)) -> {Nt.Fun.find(gs, Nt.Fn.rt{Wk.Code.resume(b, Nat.add(j, i))}) == Some{Wk.Fun.resume(b, Nat.add(j, i))} : Maybe<&2, Nt.Fun>}:
  match n j lt h:
    case 0n j lt _: K.ff({Nt.Fun.find(gs, Nt.Fn.rt{Wk.Code.resume(b, Nat.add(j, i))}) == Some{Wk.Fun.resume(b, Nat.add(j, i))} : Maybe<&2, Nt.Fun>}, lt)
    case 1n+(+m) 0n _ Tuple{e, _}: e
    case 1n+(+m) 1n+(+k) lt Tuple{_, g}:
      %K.add.succ(k, i) : {Nt.Fun.find(gs, Nt.Fn.rt{Wk.Code.resume(b, _)}) == Some{Wk.Fun.resume(b, _)} : Maybe<&2, Nt.Fun>}
      resume.at(m, k, b, 1n+i, gs, lt, g)

def linked.with(+s: Lo.Sta, +fine: Ns.Names.fine(Lo.S.ns(s)), +cuts: C.Cuts.named(Lo.S.cs(s), Lo.S.ns(s), Lo.S.us(s)), +hpart: {Nt.Fun.find(Lo.S.gs(s), Nt.Fn.rt{Wk.Code.part(Lo.S.b(s))}) == Some{C.Part.fun(Lo.S.b(s), Lo.S.cs(s), Lo.S.ns(s))} : Maybe<&2, Nt.Fun>},
  +hcom: {Nt.Fun.find(Lo.S.gs(s), Nt.Fn.rt{Wk.Code.commands(Lo.S.b(s))}) == Some{Wk.Fun.commands(Lo.S.b(s))} : Maybe<&2, Nt.Fun>}, +hq: Gc.Funs.in(Con{Wk.Fun.next(Lo.S.b(s), Ss.Slots{Lo.S.a(s), Lo.S.c(s)}), Con{Wk.Fun.submit(Lo.S.b(s), Ss.Slots{Lo.S.a(s), Lo.S.c(s)}), Con{Wk.Fun.cancel(Lo.S.b(s), Ss.Slots{Lo.S.a(s), Lo.S.c(s)}), Ss.Slots.funs(Wk.Code.slots(Lo.S.b(s)), Ss.Slots{Lo.S.a(s), Lo.S.c(s)})}}}, Lo.S.gs(s)),
  +hbl: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(Lo.S.b(s)), Lo.S.ns(s), Wk.Read.call(Lo.S.b(s))), Lo.S.gs(s)), hcod: Gc.Funs.in(Cd.Codec.funs(Wk.Code.codec(Lo.S.b(s))), Lo.S.gs(s)),
  ws: Gc.Funs.in(Cm.Commands.funs(Cm.Ways{Wk.Code.values(Lo.S.b(s)), Wk.Code.codec(Lo.S.b(s)), Wk.Code.block(Lo.S.b(s)), Wk.Code.slots(Lo.S.b(s)), Ss.Slots{Lo.S.a(s), Lo.S.c(s)}}), Lo.S.gs(s)), ss: Gc.Funs.in(Ss.Slots.funs(Wk.Code.slots(Lo.S.b(s)), Ss.Slots{Lo.S.a(s), Lo.S.c(s)}), Lo.S.gs(s))) -> Lo.Linked(s):
  match hcod ws ss:
    case Tuple{+read, _} Tuple{+wha, Tuple{+wki, Tuple{+wev, _}}} Tuple{+sput, Tuple{+sfree, Tuple{+strim, _}}}:
      ((hcom, hq), ((wev, (read, (sfree, strim))), (wha, ((wki, read), ((sput, (sfree, strim)), (hbl, (fine, Inr{({==}, (hpart, cuts))})))))))

# FACT: a row uses functions that a helper has
def linked.of(+s: Lo.Sta, +y: Rt.Layout, +ea: {Ss.Slots{Lo.S.a(s), Lo.S.c(s)} == Ss.Slots.of(y) : Ss.Slots}, +fine: Ns.Names.fine(Lo.S.ns(s)), +cuts: C.Cuts.named(Lo.S.cs(s), Lo.S.ns(s), Lo.S.us(s)), e: Each(Lo.S.b(s), y, Lo.S.ns(s), Wk.Cuts.parts(Lo.S.cs(s), Lo.S.ns(s)), Lo.S.gs(s))) -> Lo.Linked(s):
  match e:
    case Tuple{Tuple{+hpart, Tuple{+hnext, Tuple{_, Tuple{+hcom, Tuple{+hsub, Tuple{+hcan, _}}}}}}, Tuple{_, Tuple{+hcod, Tuple{+hways, Tuple{+hsl, +hbl}}}}}:
      +b = Lo.S.b(s)
      +gs = Lo.S.gs(s)
      +sl = {Ss.Slots{Lo.S.a(s), Lo.S.c(s)} : Ss.Slots}
      +ee = {Equal.sym(Ss.Slots, sl, Ss.Slots.of(y), ea) : {Ss.Slots.of(y) == sl : Ss.Slots}}
      linked.with(s, fine, cuts, hpart, hcom, (%ee : Gc.Funs.in(Con{Wk.Fun.next(b, _), Con{Wk.Fun.submit(b, _), Con{Wk.Fun.cancel(b, _), Ss.Slots.funs(Wk.Code.slots(b), _)}}}, gs); (hnext, (hsub, (hcan, hsl)))), hbl, hcod,
        (%ee : Gc.Funs.in(Cm.Commands.funs(Cm.Ways{Wk.Code.values(b), Wk.Code.codec(b), Wk.Code.block(b), Wk.Code.slots(b), _}), gs); hways), (%ee : Gc.Funs.in(Ss.Slots.funs(Wk.Code.slots(b), _), gs); hsl))

# How long a row is
# -----------------

def tag.long(+v: U32, +a: Fs.Bytes(), +zs: Fs.Bytes(), +h: Gc.Le(By.len(zs), By.len(a))) -> Gc.Le(1n+By.len(zs), By.len(Rb.Name(v, a))):
  K.le.trans(1n+By.len(zs), 1n+By.len(a), By.len(Rb.Name(v, a)), h, Sr.put.some(U32.to_nat(v), a))

def bytes.long(+i: Fs.Bytes(), +zs: Fs.Bytes()) -> Gc.Le(By.len(zs), By.len(Sr.Bytes.row(i, zs))):
  K.le.trans(By.len(zs), By.len(Fs.Plus(i, zs)), By.len(Sr.Bytes.row(i, zs)), (%Equal.sym(Nat, By.len(Fs.Plus(i, zs)), Nat.add(By.len(i), By.len(zs)), K.len.app(Word(8n), i, zs)) : Gc.Le(By.len(zs), _); L.le.up(By.len(i), By.len(zs))),
    Sr.put.le(U32.to_nat(Sr.Count(By.len(i))), Fs.Plus(i, zs)))

def handle.long(+k: U32, +root: U32, +hs: Sr.Slices(), +zs: Fs.Bytes()) -> Gc.Le(By.len(zs), By.len(Rb.Name(k, Sr.Handle.row(Pr.Handle{root, hs}, zs)))):
  +y3 = Sr.Slices.row(hs, zs)
  +v = Sr.Count(Hh.Count(hs))
  +y2 = Rb.Name(v, y3)
  +y1 = Rb.Name(root, y2)
  K.le.trans(By.len(zs), By.len(y3), By.len(Rb.Name(k, y1)), K.le.trans(By.len(zs), Nat.add(Hh.Count(hs), By.len(zs)), By.len(y3), L.le.up(Hh.Count(hs), By.len(zs)), Sr.slices.le(hs, zs)),
    K.le.trans(By.len(y3), By.len(y2), By.len(Rb.Name(k, y1)), Sr.put.le(U32.to_nat(v), y3), K.le.trans(By.len(y2), By.len(y1), By.len(Rb.Name(k, y1)), Sr.put.le(U32.to_nat(root), y2), Sr.put.le(U32.to_nat(k), y1))))

def say.long(y: Pr.Say<Fs.Bytes()>, +zs: Fs.Bytes()) -> Gc.Le(1n+By.len(zs), By.len(Sr.Say.row(y, zs))):
  match y:
    case Pr.Say.begin{+i}: tag.long(1, Sr.Bytes.row(i, zs), zs, bytes.long(i, zs))
    case Pr.Say.response{+i}: tag.long(2, Sr.Bytes.row(i, zs), zs, bytes.long(i, zs))
    case Pr.Say.submit{+k, Pr.Handle{+root, +hs}}: tag.long(3, Rb.Name(k, Sr.Handle.row(Pr.Handle{root, hs}, zs)), zs, handle.long(k, root, hs, zs))
    case Pr.Say.cancel{+k}: tag.long(4, Rb.Name(k, zs), zs, Sr.put.le(U32.to_nat(k), zs))
    case Pr.Say.local{+k}: tag.long(6, Rb.Name(k, zs), zs, Sr.put.le(U32.to_nat(k), zs))
    case Pr.Say.value{+k, Pr.Handle{+root, +hs}}: tag.long(7, Rb.Name(k, Sr.Handle.row(Pr.Handle{root, hs}, zs)), zs, handle.long(k, root, hs, zs))
    case Pr.Say.evict{+ns}: tag.long(9, Sr.List.row(ns, zs), zs, K.le.trans(By.len(zs), By.len(Rb.Names(ns, zs)), By.len(Sr.List.row(ns, zs)), K.le.trans(By.len(zs), Nat.add(Ev.len(ns), By.len(zs)), By.len(Rb.Names(ns, zs)), L.le.up(Ev.len(ns), By.len(zs)), Sr.names.le(ns, zs)), Sr.put.le(U32.to_nat(Sr.Count(Ev.len(ns))), Rb.Names(ns, zs))))
    case Pr.Say.welcome{True{}}: tag.long(11, zs, zs, K.le.refl(By.len(zs)))
    case Pr.Say.welcome{False{}}: tag.long(12, zs, zs, K.le.refl(By.len(zs)))

# FACT: there are fewer commands than bytes
def says.long(ys: List<&2, Pr.Say<Fs.Bytes()>>) -> Gc.Le(1n+Hr.Count(ys), By.len(Sr.Says.row(ys))):
  match ys:
    case Nil{}: Sr.put.some(0n, Nil{})
    case Con{+y, +rest}: K.le.trans(2n+Hr.Count(rest), 1n+By.len(Sr.Says.row(rest)), By.len(Sr.Say.row(y, Sr.Says.row(rest))), says.long(rest), say.long(y, Sr.Says.row(rest)))
