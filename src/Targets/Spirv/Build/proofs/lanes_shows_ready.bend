# lanes: no new entry has its value yet
# =====================================
#
# The word 103 of a lane says which offers of its task have their value: N.Ready.now. A turn that shows makes new entries behind the old ones, and the word has no bit there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/words_board.bend as Wb
import ../../Machine/proofs/columns.bend as Co
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_records_links.bend as Rl
import ./lanes_shows_task.bend as Ta

def bit.shr(+j: Nat, x: U32) -> {As.Bit(j, U32.shr(x)) == As.Bit(1n+j, x) : Bool}:
  match x:
    case U32{w}:
      Wb.bit.shr(32n, j, w)

def bit.shrn(k: Nat, +j: Nat, +x: U32) -> {As.Bit(j, U32.shrn(x, k)) == As.Bit(Nat.add(k, j), x) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Bool, As.Bit(j, U32.shr(U32.shrn(x, p))), As.Bit(1n+j, U32.shrn(x, p)), As.Bit(1n+Nat.add(p, j), x), bit.shr(j, U32.shrn(x, p)),
        (%K.add.succ(p, j) : {As.Bit(1n+j, U32.shrn(x, p)) == As.Bit(_, x) : Bool}; bit.shrn(p, 1n+j, x)))

def none(+k: Nat, +x: U32, +e: {U32.shrn(x, k) == 0 : U32}) -> {As.Bit(k, x) == False{} : Bool}:
  %K.add.zero(k) : {As.Bit(_, x) == False{} : Bool}
  %bit.shrn(k, 0n, x) : {_ == False{} : Bool}
  %Equal.sym(U32, U32.shrn(x, k), 0, e) : {As.Bit(0n, _) == False{} : Bool}
  {==}

def new(xs: Rl.News(), +a: Nat, +i: Nat, +rs: U32, +said: List<&2, Nat>, +e: {U32.shrn(rs, i) == 0 : U32}) -> N.Ready.bits(Rl.Entries(xs, a), i, rs, said):
  match xs:
    case Nil{}:
      e
    case Con{Rl.New.offer{+o, +fs, +m, +c, +fl, +fh, +fw}, +rest}:
      (Inl{none(i, rs, e)}, new(rest, Nat.add(6n, a), 1n+i, rs, said, Equal.cong(U32, U32, x => U32.shr(x), U32.shrn(rs, i), 0, e)))
    case Con{Rl.New.closed{+f, +fs, +m, +c, +fl, +fh, +fw}, +rest}:
      (none(i, rs, e), new(rest, a, 1n+i, rs, said, Equal.cong(U32, U32, x => U32.shr(x), U32.shrn(rs, i), 0, e)))

def bits(es: Ta.Entries(), +xs: Rl.News(), +a: Nat, +i: Nat, +rs: U32, +said: List<&2, Nat>, h: N.Ready.bits(es, i, rs, said)) -> N.Ready.bits(Ta.Es(es, xs, a), i, rs, said):
  match es h:
    case Nil{} e:
      new(xs, a, i, rs, said, e)
    case Con{S.Entry.closed{_, _}, rest} Tuple{x, t}:
      (x, bits(rest, xs, a, 1n+i, rs, said, t))
    case Con{S.Entry{_, _, _, _}, rest} Tuple{x, t}:
      (x, bits(rest, xs, a, 1n+i, rs, said, t))

# LAW
def ready(+rs: U32, +o: Nat, +es: Ta.Entries(), +xs: Rl.News(), +a: Nat, +said: List<&2, Nat>, h: N.Ready.now(rs, o, es, said)) -> N.Ready.now(rs, o, Ta.Es(es, xs, a), said):
  (x, y) = h
  (x, bits(es, xs, a, o, rs, said, y))
