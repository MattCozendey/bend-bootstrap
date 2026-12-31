# lanes: the eight records of a turn that shows
# =============================================
#
# The code runs G.Record for all eight entries, and an entry that is not new or not there makes no record. So the writes, the memory, the free memory after them and the notes are those of the new entries alone, from the number of the first new one on.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/stores.bend as St
import ./lanes_holds.bend as H
import ./lanes_steps_known.bend as Kn
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ./lanes_records_kept.bend as Rk

# entries that make no record
def Quiet(ps: Rs.Ones()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Rs.One{True{}, _, _, _, _, _, _}, _}:
      Empty
    case Con{Rs.One{False{}, _, _, _, _, _, _}, rest}:
      Quiet(rest)

# the number i, after the entries ps
def Up(ps: Rs.Ones(), +i: Nat) -> Nat:
  match ps:
    case Nil{}:
      i
    case Con{_, rest}:
      Up(rest, 1n+i)

# ps: the entries before the new ones ys; qs: those behind them
def Pads(+ps: Rs.Ones(), +ys: Rs.Ones(), +qs: Rs.Ones()) -> Rs.Ones():
  List.append(&2, Rs.One, ps, List.append(&2, Rs.One, ys, qs))

def up.is(ps: Rs.Ones(), +i: Nat) -> {Up(ps, i) == Nat.add(List.length(&2, Rs.One, ps), i) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.trans(Nat, Up(rest, 1n+i), Nat.add(List.length(&2, Rs.One, rest), 1n+i), 1n+Nat.add(List.length(&2, Rs.One, rest), i), up.is(rest, 1n+i), K.add.succ(List.length(&2, Rs.One, rest), i))

# The writes
# ----------

def recs.before(ps: Rs.Ones(), +ys: Rs.Ones(), +rel: U32, +i: Nat, +a: Nat, +cs: St.Stores(), h: Quiet(ps)) -> {Rs.All(List.append(&2, Rs.One, ps, ys), rel, Gr.U(i), a, cs) == Rs.All(ys, rel, Gr.U(Up(ps, i)), a, cs) : St.Stores()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Rs.One{True{}, _, _, _, _, _, _}, _} e:
      match e:
    case Con{Rs.One{False{}, _, _, _, _, _, _}, rest} t:
      recs.before(rest, ys, rel, 1n+i, a, cs, t)

def recs.none(qs: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), h: Quiet(qs)) -> {Rs.All(qs, rel, i, a, cs) == cs : St.Stores()}:
  match qs h:
    case Nil{} _:
      {==}
    case Con{Rs.One{True{}, _, _, _, _, _, _}, _} e:
      match e:
    case Con{Rs.One{False{}, _, _, _, _, _, _}, rest} t:
      recs.none(rest, rel, U32.inc(i), a, cs, t)

def recs.behind(ys: Rs.Ones(), +qs: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +h: Quiet(qs)) -> {Rs.All(List.append(&2, Rs.One, ys, qs), rel, i, a, cs) == Rs.All(ys, rel, i, a, cs) : St.Stores()}:
  match ys:
    case Nil{}:
      recs.none(qs, rel, i, a, cs, h)
    case Con{+e, rest}:
      recs.behind(rest, qs, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(Rs.One.recs(e, rel, i, a), cs), h)

# LAW
def recs(+ps: Rs.Ones(), +ys: Rs.Ones(), +qs: Rs.Ones(), +rel: U32, +a: Nat, +cs: St.Stores(), +h: Quiet(ps), +g: Quiet(qs)) -> {Rs.All(Pads(ps, ys, qs), rel, 0, a, cs) == Rs.All(ys, rel, Gr.U(Up(ps, 0n)), a, cs) : St.Stores()}:
  +zs = List.append(&2, Rs.One, ys, qs)
  +u = Gr.U(Up(ps, 0n))
  Equal.trans(St.Stores(), Rs.All(Pads(ps, ys, qs), rel, 0, a, cs), Rs.All(zs, rel, u, a, cs), Rs.All(ys, rel, u, a, cs), recs.before(ps, zs, rel, 0n, a, cs, h), recs.behind(ys, qs, rel, u, a, cs, g))

# The free memory
# ---------------

def end.before(ps: Rs.Ones(), +ys: Rs.Ones(), +a: Nat, h: Quiet(ps)) -> {Rs.All.end(List.append(&2, Rs.One, ps, ys), a) == Rs.All.end(ys, a) : Nat}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Rs.One{True{}, _, _, _, _, _, _}, _} e:
      match e:
    case Con{Rs.One{False{}, _, _, _, _, _, _}, rest} t:
      end.before(rest, ys, a, t)

def end.none(qs: Rs.Ones(), +a: Nat, h: Quiet(qs)) -> {Rs.All.end(qs, a) == a : Nat}:
  match qs h:
    case Nil{} _:
      {==}
    case Con{Rs.One{True{}, _, _, _, _, _, _}, _} e:
      match e:
    case Con{Rs.One{False{}, _, _, _, _, _, _}, rest} t:
      end.none(rest, a, t)

def end.behind(ys: Rs.Ones(), +qs: Rs.Ones(), +a: Nat, +h: Quiet(qs)) -> {Rs.All.end(List.append(&2, Rs.One, ys, qs), a) == Rs.All.end(ys, a) : Nat}:
  match ys:
    case Nil{}:
      end.none(qs, a, h)
    case Con{+e, rest}:
      end.behind(rest, qs, Rs.Next(e, a), h)

# LAW
def end(+ps: Rs.Ones(), +ys: Rs.Ones(), +qs: Rs.Ones(), +a: Nat, +h: Quiet(ps), +g: Quiet(qs)) -> {Rs.All.end(Pads(ps, ys, qs), a) == Rs.All.end(ys, a) : Nat}:
  +zs = List.append(&2, Rs.One, ys, qs)
  Equal.trans(Nat, Rs.All.end(Pads(ps, ys, qs), a), Rs.All.end(zs, a), Rs.All.end(ys, a), end.before(ps, zs, a, h), end.behind(ys, qs, a, g))

# The memory
# ----------

def mem.before(ps: Rs.Ones(), +ys: Rs.Ones(), +a: Nat, +b: Nat, +m0: H.Mem(), +m: H.Mem(), h: Quiet(ps)) -> {Ra.All.mem(List.append(&2, Rs.One, ps, ys), a, b, m0, m) == Ra.All.mem(ys, a, Up(ps, b), m0, m) : H.Mem()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Rs.One{True{}, _, _, _, _, _, _}, _} e:
      match e:
    case Con{Rs.One{False{}, _, _, _, _, _, _}, rest} t:
      mem.before(rest, ys, a, 1n+b, m0, m, t)

def mem.none(qs: Rs.Ones(), +a: Nat, +b: Nat, +m0: H.Mem(), +m: H.Mem(), h: Quiet(qs)) -> {Ra.All.mem(qs, a, b, m0, m) == m : H.Mem()}:
  match qs h:
    case Nil{} _:
      {==}
    case Con{Rs.One{True{}, _, _, _, _, _, _}, _} e:
      match e:
    case Con{Rs.One{False{}, _, _, _, _, _, _}, rest} t:
      mem.none(rest, a, 1n+b, m0, m, t)

def mem.behind(ys: Rs.Ones(), +qs: Rs.Ones(), +a: Nat, +b: Nat, +m0: H.Mem(), +m: H.Mem(), +h: Quiet(qs)) -> {Ra.All.mem(List.append(&2, Rs.One, ys, qs), a, b, m0, m) == Ra.All.mem(ys, a, b, m0, m) : H.Mem()}:
  match ys:
    case Nil{}:
      mem.none(qs, a, b, m0, m, h)
    case Con{+e, rest}:
      mem.behind(rest, qs, Rs.Next(e, a), 1n+b, m0, Ra.One.mem(e, m, a, Nt.Mem.get(m0, b)), h)

# LAW. b: the place of the word of the first entry
def mem(+ps: Rs.Ones(), +ys: Rs.Ones(), +qs: Rs.Ones(), +a: Nat, +b: Nat, +m0: H.Mem(), +m: H.Mem(), +h: Quiet(ps), +g: Quiet(qs)) -> {Ra.All.mem(Pads(ps, ys, qs), a, b, m0, m) == Ra.All.mem(ys, a, Up(ps, b), m0, m) : H.Mem()}:
  +zs = List.append(&2, Rs.One, ys, qs)
  Equal.trans(H.Mem(), Ra.All.mem(Pads(ps, ys, qs), a, b, m0, m), Ra.All.mem(zs, a, Up(ps, b), m0, m), Ra.All.mem(ys, a, Up(ps, b), m0, m), mem.before(ps, zs, a, b, m0, m, h), mem.behind(ys, qs, a, Up(ps, b), m0, m, g))

# The notes
# ---------

def notes.before(ps: Rs.Ones(), +ys: Rs.Ones(), +a: Nat, +ns: H.Spots(), h: Quiet(ps)) -> {Rk.All.notes(List.append(&2, Rs.One, ps, ys), a, ns) == Rk.All.notes(ys, a, ns) : H.Spots()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Rs.One{True{}, _, _, _, _, _, _}, _} e:
      match e:
    case Con{Rs.One{False{}, _, _, _, _, _, _}, rest} t:
      notes.before(rest, ys, a, ns, t)

def notes.none(qs: Rs.Ones(), +a: Nat, +ns: H.Spots(), h: Quiet(qs)) -> {Rk.All.notes(qs, a, ns) == ns : H.Spots()}:
  match qs h:
    case Nil{} _:
      {==}
    case Con{Rs.One{True{}, _, _, _, _, _, _}, _} e:
      match e:
    case Con{Rs.One{False{}, _, _, _, _, _, _}, rest} t:
      notes.none(rest, a, ns, t)

def notes.behind(ys: Rs.Ones(), +qs: Rs.Ones(), +a: Nat, +ns: H.Spots(), +h: Quiet(qs)) -> {Rk.All.notes(List.append(&2, Rs.One, ys, qs), a, ns) == Rk.All.notes(ys, a, ns) : H.Spots()}:
  match ys:
    case Nil{}:
      notes.none(qs, a, ns, h)
    case Con{+e, rest}:
      notes.behind(rest, qs, Rs.Next(e, a), Rk.One.notes(e, a, ns), h)

# LAW
def notes(+ps: Rs.Ones(), +ys: Rs.Ones(), +qs: Rs.Ones(), +a: Nat, +ns: H.Spots(), +h: Quiet(ps), +g: Quiet(qs)) -> {Rk.All.notes(Pads(ps, ys, qs), a, ns) == Rk.All.notes(ys, a, ns) : H.Spots()}:
  +zs = List.append(&2, Rs.One, ys, qs)
  Equal.trans(H.Spots(), Rk.All.notes(Pads(ps, ys, qs), a, ns), Rk.All.notes(zs, a, ns), Rk.All.notes(ys, a, ns), notes.before(ps, zs, a, ns, h), notes.behind(ys, qs, a, ns, g))
