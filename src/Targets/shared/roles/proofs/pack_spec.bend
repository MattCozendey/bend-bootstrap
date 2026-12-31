# roles: what a helper says of the calls that are done
# ====================================================
#
# Fun.pack of worker.bend goes over the calls that are done, the last one first. A call whose value has a block gets a note that it is
# ready and an entry; each other one gets a note that there is no value. The notes grow to the front, so the first call that was
# done is the first one in the message.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Ro
import ../../../Pair/body.bend as B
import ../worker.bend as Wk
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./block_spec.bend as S
import ./offer_sums.bend as Om
import ./fits_spec.bend as Fi
import ./said_base.bend as Sb
import ./said_ask.bend as Sa
import ./offer_levels.bend as Lv
import ./offer_slot.bend as Ot

# The calls that are done
# -----------------------

# the ticket, the value, and how many words its work pays for
type Call is Data:
  Call{t: U32, x: Fl.Val, k: Nat}

def Calls() -> Data:
  List<&2, Call>

# the word v of the frame of a call that is done says that the value may have k words. This is the only place that knows how
def Worth(+v: Nt.Wd, +k: Nat) -> Data:
  Gc.And({v == Fs.Wd.u32(U32.from_nat(k)) : Nt.Wd}, Gc.Le(k, Wk.Value.words()))

# the words from a on are the frame of the call with the ticket t and the value x
def Frame(+t: U32, +x: Fl.Val, +k: Nat, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +a: Nat) -> Data:
  Gc.And({Nt.Mem.get(m, 2n+a) == Fs.Wd.u32(t) : Nt.Wd}, Gc.And(Gc.And({Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, 3n+a))), Worth(Nt.Mem.get(m, 4n+a), k)))

# the word w is the list ds, whose frames end before the address q
def Done(ds: Calls(), +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +q: Nat, +w: Nt.Wd) -> Data:
  match ds:
    case Nil{}:
      {w == Nt.Wd.nil{} : Nt.Wd}
    case Con{Call{+t, +x, +k}, +rest}:
      Hp.Ex(Nat, a => Hp.Ex(Bool, u => Gc.And({w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}, Gc.And(Gc.Le(5n+a, q), Gc.And(Frame(t, x, k, m, new, old, a), Done(rest, m, new, old, q, Nt.Mem.get(m, 1n+a)))))))

def frame.keep(+t: U32, +x: Fl.Val, +k: Nat, +m: T.Mem(), +n: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +a: Nat, +q: Nat, +le: Gc.Le(5n+a, q), +same: S.Same.below(q, m, n), +keeps: Ah.Keeps(m, new, old, n, new, old), h: Frame(t, x, k, m, new, old, a)) -> Frame(t, x, k, n, new, old, a):
  (e2, ((good, +e3), e4)) = h
  +g3 = {Ot.below.get(q, m, n, 3n+a, K.le.trans(4n+a, 5n+a, q, L.le.up(1n, 4n+a), le), same) : {Nt.Mem.get(n, 3n+a) == Nt.Mem.get(m, 3n+a) : Nt.Wd}}
  (Equal.trans(Nt.Wd, Nt.Mem.get(n, 2n+a), Nt.Mem.get(m, 2n+a), Fs.Wd.u32(t), Ot.below.get(q, m, n, 2n+a, K.le.trans(3n+a, 5n+a, q, L.le.up(2n, 3n+a), le), same), e2),
    ((good, (%Equal.sym(Nt.Wd, Nt.Mem.get(n, 3n+a), Nt.Mem.get(m, 3n+a), g3) : Ah.Holds(Re.Tree.of(x), n, new, old, _); Ah.keep(Re.Tree.of(x), m, new, old, n, new, old, keeps, Nt.Mem.get(m, 3n+a), e3))),
      (%Equal.sym(Nt.Wd, Nt.Mem.get(n, 4n+a), Nt.Mem.get(m, 4n+a), Ot.below.get(q, m, n, 4n+a, le, same)) : Worth(_, k); e4)))

# LEMMA: the list stays when nothing changes before q and no cell changes
def done.keep(ds: Calls(), +m: T.Mem(), +n: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +q: Nat, +w: Nt.Wd, +same: S.Same.below(q, m, n), +keeps: Ah.Keeps(m, new, old, n, new, old), h: Done(ds, m, new, old, q, w)) -> Done(ds, n, new, old, q, w):
  match ds h:
    case Nil{} h:
      h
    case Con{Call{+t, +x, +k}, +rest} Tuple{+a, Tuple{+u, Tuple{e, Tuple{+le, Tuple{f, g}}}}}:
      (a, (u, (e, (le, (frame.keep(t, x, k, m, n, new, old, a, q, le, same, keeps, f),
        (%Equal.sym(Nt.Wd, Nt.Mem.get(n, 1n+a), Nt.Mem.get(m, 1n+a), Ot.below.get(q, m, n, 1n+a, K.le.trans(2n+a, 5n+a, q, L.le.up(3n, 2n+a), le), same)) : Done(rest, n, new, old, q, _); done.keep(rest, m, n, new, old, q, Nt.Mem.get(m, 1n+a), same, keeps, g)))))))

# What became of them
# -------------------

# where the block of a value is, and its bytes
type Block is Data:
  Block{p: Nat, bs: Fs.Bytes()}

def Outs() -> Data:
  List<&2, Maybe<&2, Block>>

def Entry(+p: Nat, +bs: Fs.Bytes(), +k: Nat) -> Ro.Entry:
  Ro.Entry.block{Ro.Spot{Nat.mul(8n, p), By.len(bs)}, U32.from_nat(k), Nil{}}

# the notes, before those of ns, and the entries, after those of es. k: the key of the next block
def Notes(ds: Calls(), os: Outs(), +k: Nat, ns: List<&2, Ro.Note>) -> List<&2, Ro.Note>:
  match ds os:
    case Con{Call{t, _, _}, rest} Con{Some{_}, more}:
      Notes(rest, more, 1n+k, Con{Ro.Note.ready{t, U32.from_nat(k)}, ns})
    case Con{Call{t, _, _}, rest} Con{None{}, more}:
      Notes(rest, more, k, Con{Ro.Note.none{t}, ns})
    case _ _:
      ns

def Entries(ds: Calls(), os: Outs(), +k: Nat, es: List<&2, Ro.Entry>) -> List<&2, Ro.Entry>:
  match ds os:
    case Con{_, rest} Con{Some{Block{+p, +bs}}, more}:
      Entries(rest, more, 1n+k, List.append(&2, Ro.Entry, es, [Entry(p, bs, k)]))
    case Con{_, rest} Con{None{}, more}:
      Entries(rest, more, k, es)
    case _ _:
      es

# each block is in the memory m of end words, and the law reads its value from it. A value with a function gets no block
def Blocks(ds: Calls(), os: Outs(), +m: T.Mem(), +bn: B.Names, +end: Nat) -> Data:
  match ds os:
    case Nil{} Nil{}:
      Unit
    case Con{Call{_, +x, _}, rest} Con{Some{Block{+p, +bs}}, more}:
      Gc.And(Gc.And(Gc.And(By.words(bs, m, p), Sa.In(p, By.len(bs), end)), Gc.And({B.Body.is(bn, Nil{}, bs) == Some{B.Item.val{S.Val.sent(x)}} : Maybe<&2, B.Item>}, {Fi.Val.is_own(x) == True{} : Bool})), Blocks(rest, more, m, bn, end))
    case Con{_, rest} Con{None{}, more}:
      Blocks(rest, more, m, bn, end)
    case _ _:
      Empty

def Tell(+ds: Calls(), +os: Outs(), +k: Nat, +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>) -> Ro.Tell:
  Ro.Tell{Entries(ds, os, k, es), Notes(ds, os, k, ns), Ro.Last.go{}}

# the n words from b on are the same
def Kept(+j: Nat, +b: Nat, +m: T.Mem(), +n: T.Mem()) -> Data:
  {Hp.Mem.words(j, n, b) == Hp.Mem.words(j, m, b) : T.Mem()}

# all cells are the same, and all words before q
def Stays(+q: Nat, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +n: T.Mem()) -> Data:
  Gc.And(Ah.Keeps(m, new, old, n, new, old), S.Same.below(q, m, n))

def stays.trans(+q: Nat, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +n: T.Mem(), +o: T.Mem(), h: Stays(q, m, new, old, n), g: Stays(q, n, new, old, o)) -> Stays(q, m, new, old, o):
  (+a, +b) = h
  (+c, +d) = g
  (Ah.keeps.trans(m, new, old, n, new, old, o, new, old, a, c), Om.below.trans(q, m, n, o, b, d))

# the run r ends the step with the message for ds, after the notes ns and the entries es whose blocks are the j words from b on. The
# message is at the address z in the memory n, and the word 0 says so
def Packs(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +bn: B.Names, +ds: Calls(), +k: Nat, +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +j: Nat, +b: Nat, +m: T.Mem(), +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +run: Nt.Res) -> Data:
  Gc.Alt(Gc.And({Hp.Lim.is_none(l) == True{} : Bool}, Hp.Ex(Nt.State, s => {run == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res})),
    Hp.Ex(Outs(), os => Hp.Ex(Hp.Eng, i => Hp.Ex(Nat, end => Hp.Ex(T.Mem(), n => Hp.Ex(Nat, z => Gc.And({run == Nt.Res.ret{Nt.Status.more(), R.St(Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Tell(ds, os, k, ns, es)), z)), Hp.Regs.ended(r, end), i)} : Nt.Res},
      Gc.And(Sb.Says(Tell(ds, os, k, ns, es), R.St(Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Tell(ds, os, k, ns, es)), z)), Hp.Regs.ended(r, end), i)), Gc.And(Hp.Live(y, l, max, Hp.Regs.ended(r, end), i, new, old),
        Gc.And(Blocks(ds, os, Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Tell(ds, os, k, ns, es)), z)), bn, end), Gc.And(Gc.And(Gc.Le(Nat.add(j, b), end), Gc.Le(Gc.Regs.end(r), end)), Gc.And(Kept(j, b, m, n), Stays(Hp.Regs.free(y, r), m, new, old, n)))))))))))))
