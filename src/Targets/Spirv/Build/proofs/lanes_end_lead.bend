# The offers that Report counts
# =============================
#
# The entries of a lane from the word 44 on are open offers and entries that are none (N.Entries.wait of ./lanes_now.bend). Report shows the open ones before the first one that is none, at most 4: Lead. So it counts them
# from the words of the entries alone.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/report_text.bend as Y
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_report.bend as Lr

def Es() -> Data:
  List<&2, S.Entry>

def Ids() -> Data:
  List<&2, Nat>

# the open offers before the first entry that is none, n of them at most
def Lead(n: Nat, os: Es()) -> Ids():
  match n os:
    case 1n+p Con{S.Entry{id, _, S.Phase.open{}, _}, rest}:
      Con{id, Lead(p, rest)}
    case _ _:
      Nil{}

# at most 4
def Four(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n:
      1n
    case 2n:
      2n
    case 3n:
      3n
    case 4n+_:
      4n

def Zero(+w: Y.Recs, +k: Nat) -> Bool:
  U32.is_eq(Y.Rec(w, k), 0)

# the entries os are those from the number k on, and w has their records
def Reads(os: Es(), +w: Y.Recs, +k: Nat) -> Data:
  match os:
    case Nil{}:
      Unit
    case Con{S.Entry{+id, _, _, _}, rest}:
      Gc.And(Gc.And({Y.Rec(w, k) == S.Bytes(id) : U32}, {Zero(w, k) == False{} : Bool}), Reads(rest, w, 1n+k))
    case Con{S.Entry.closed{_, _}, rest}:
      Gc.And({Zero(w, k) == True{} : Bool}, Reads(rest, w, 1n+k))

# How many
# --------

def cut(+i: U32, +t: U32, +z: Bool) -> U32:
  Bool.pick(U32, U32.is_lt(i, t) && z, i, t)

def cuts(+t: U32, +a: Bool, +b: Bool, +c: Bool, +d: Bool) -> U32:
  cut(3, cut(2, cut(1, cut(0, t, a), b), c), d)

def Counts(+os: Es(), +w: Y.Recs, +k: Nat) -> Data:
  {Y.Cuts(4n, w, k, Gr.U(Four(List.length(&2, S.Entry, os)))) == Gr.U(List.length(&2, Nat, Lead(4n, os))) : U32}

# the entries are as they are when nobody took one
def count(os: Es(), +w: Y.Recs, +k: Nat, wt: N.Entries.wait(os), h: Reads(os, w, k)) -> Counts(os, w, k):
  match os wt h:
    case Nil{} _ _:
      {==}
    case Con{S.Entry.closed{+f0, +g0}, Nil{}} _ Tuple{+z0, _}:
      %Equal.sym(Bool, Zero(w, k), True{}, z0) : {cuts(Gr.U(1n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(0n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Nil{}} _ Tuple{Tuple{_, +z0}, _}:
      %Equal.sym(Bool, Zero(w, k), False{}, z0) : {cuts(Gr.U(1n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(1n) : U32}
      {==}
    case Con{S.Entry.closed{+f0, +g0}, Con{+e1, Nil{}}} _ Tuple{+z0, _}:
      %Equal.sym(Bool, Zero(w, k), True{}, z0) : {cuts(Gr.U(2n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(0n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry.closed{+f1, +g1}, Nil{}}} _ Tuple{Tuple{_, +z0}, Tuple{+z1, _}}:
      %Equal.sym(Bool, Zero(w, k), False{}, z0) : {cuts(Gr.U(2n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(1n) : U32}
      %Equal.sym(Bool, Zero(w, 1n+k), True{}, z1) : {cuts(Gr.U(2n), False{}, _, Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(1n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.open{}, +g1}, Nil{}}} _ Tuple{Tuple{_, +z0}, Tuple{Tuple{_, +z1}, _}}:
      %Equal.sym(Bool, Zero(w, k), False{}, z0) : {cuts(Gr.U(2n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(2n) : U32}
      %Equal.sym(Bool, Zero(w, 1n+k), False{}, z1) : {cuts(Gr.U(2n), False{}, _, Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(2n) : U32}
      {==}
    case Con{S.Entry.closed{+f0, +g0}, Con{+e1, Con{+e2, Nil{}}}} _ Tuple{+z0, _}:
      %Equal.sym(Bool, Zero(w, k), True{}, z0) : {cuts(Gr.U(3n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(0n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry.closed{+f1, +g1}, Con{+e2, Nil{}}}} _ Tuple{Tuple{_, +z0}, Tuple{+z1, _}}:
      %Equal.sym(Bool, Zero(w, k), False{}, z0) : {cuts(Gr.U(3n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(1n) : U32}
      %Equal.sym(Bool, Zero(w, 1n+k), True{}, z1) : {cuts(Gr.U(3n), False{}, _, Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(1n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.open{}, +g1}, Con{S.Entry.closed{+f2, +g2}, Nil{}}}} _ Tuple{Tuple{_, +z0}, Tuple{Tuple{_, +z1}, Tuple{+z2, _}}}:
      %Equal.sym(Bool, Zero(w, k), False{}, z0) : {cuts(Gr.U(3n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(2n) : U32}
      %Equal.sym(Bool, Zero(w, 1n+k), False{}, z1) : {cuts(Gr.U(3n), False{}, _, Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(2n) : U32}
      %Equal.sym(Bool, Zero(w, 2n+k), True{}, z2) : {cuts(Gr.U(3n), False{}, False{}, _, Zero(w, 3n+k)) == Gr.U(2n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.open{}, +g1}, Con{S.Entry{+i2, +o2, S.Phase.open{}, +g2}, Nil{}}}} _ Tuple{Tuple{_, +z0}, Tuple{Tuple{_, +z1}, Tuple{Tuple{_, +z2}, _}}}:
      %Equal.sym(Bool, Zero(w, k), False{}, z0) : {cuts(Gr.U(3n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(3n) : U32}
      %Equal.sym(Bool, Zero(w, 1n+k), False{}, z1) : {cuts(Gr.U(3n), False{}, _, Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(3n) : U32}
      %Equal.sym(Bool, Zero(w, 2n+k), False{}, z2) : {cuts(Gr.U(3n), False{}, False{}, _, Zero(w, 3n+k)) == Gr.U(3n) : U32}
      {==}
    case Con{S.Entry.closed{+f0, +g0}, Con{+e1, Con{+e2, Con{+e3, +rest}}}} _ Tuple{+z0, _}:
      %Equal.sym(Bool, Zero(w, k), True{}, z0) : {cuts(Gr.U(4n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(0n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry.closed{+f1, +g1}, Con{+e2, Con{+e3, +rest}}}} _ Tuple{Tuple{_, +z0}, Tuple{+z1, _}}:
      %Equal.sym(Bool, Zero(w, k), False{}, z0) : {cuts(Gr.U(4n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(1n) : U32}
      %Equal.sym(Bool, Zero(w, 1n+k), True{}, z1) : {cuts(Gr.U(4n), False{}, _, Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(1n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.open{}, +g1}, Con{S.Entry.closed{+f2, +g2}, Con{+e3, +rest}}}} _ Tuple{Tuple{_, +z0}, Tuple{Tuple{_, +z1}, Tuple{+z2, _}}}:
      %Equal.sym(Bool, Zero(w, k), False{}, z0) : {cuts(Gr.U(4n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(2n) : U32}
      %Equal.sym(Bool, Zero(w, 1n+k), False{}, z1) : {cuts(Gr.U(4n), False{}, _, Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(2n) : U32}
      %Equal.sym(Bool, Zero(w, 2n+k), True{}, z2) : {cuts(Gr.U(4n), False{}, False{}, _, Zero(w, 3n+k)) == Gr.U(2n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.open{}, +g1}, Con{S.Entry{+i2, +o2, S.Phase.open{}, +g2}, Con{S.Entry.closed{+f3, +g3}, +rest}}}} _ Tuple{Tuple{_, +z0}, Tuple{Tuple{_, +z1}, Tuple{Tuple{_, +z2}, Tuple{+z3, _}}}}:
      %Equal.sym(Bool, Zero(w, k), False{}, z0) : {cuts(Gr.U(4n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(3n) : U32}
      %Equal.sym(Bool, Zero(w, 1n+k), False{}, z1) : {cuts(Gr.U(4n), False{}, _, Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(3n) : U32}
      %Equal.sym(Bool, Zero(w, 2n+k), False{}, z2) : {cuts(Gr.U(4n), False{}, False{}, _, Zero(w, 3n+k)) == Gr.U(3n) : U32}
      %Equal.sym(Bool, Zero(w, 3n+k), True{}, z3) : {cuts(Gr.U(4n), False{}, False{}, False{}, _) == Gr.U(3n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.open{}, +g1}, Con{S.Entry{+i2, +o2, S.Phase.open{}, +g2}, Con{S.Entry{+i3, +o3, S.Phase.open{}, +g3}, +rest}}}} _ Tuple{Tuple{_, +z0}, Tuple{Tuple{_, +z1}, Tuple{Tuple{_, +z2}, Tuple{Tuple{_, +z3}, _}}}}:
      %Equal.sym(Bool, Zero(w, k), False{}, z0) : {cuts(Gr.U(4n), _, Zero(w, 1n+k), Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(4n) : U32}
      %Equal.sym(Bool, Zero(w, 1n+k), False{}, z1) : {cuts(Gr.U(4n), False{}, _, Zero(w, 2n+k), Zero(w, 3n+k)) == Gr.U(4n) : U32}
      %Equal.sym(Bool, Zero(w, 2n+k), False{}, z2) : {cuts(Gr.U(4n), False{}, False{}, _, Zero(w, 3n+k)) == Gr.U(4n) : U32}
      %Equal.sym(Bool, Zero(w, 3n+k), False{}, z3) : {cuts(Gr.U(4n), False{}, False{}, False{}, _) == Gr.U(4n) : U32}
      {==}
    case Con{S.Entry{+i0, +o0, S.Phase.given{}, +g0}, +rest} x _:
      Empty.absurd(Counts(Con{S.Entry{i0, o0, S.Phase.given{}, g0}, rest}, w, k), x)
    case Con{S.Entry{+i0, +o0, S.Phase.self{+r}, +g0}, +rest} x _:
      Empty.absurd(Counts(Con{S.Entry{i0, o0, S.Phase.self{r}, g0}, rest}, w, k), x)
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.given{}, +g1}, +rest}} x _:
      Empty.absurd(Counts(Con{S.Entry{i0, o0, S.Phase.open{}, g0}, Con{S.Entry{i1, o1, S.Phase.given{}, g1}, rest}}, w, k), x)
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.self{+r}, +g1}, +rest}} x _:
      Empty.absurd(Counts(Con{S.Entry{i0, o0, S.Phase.open{}, g0}, Con{S.Entry{i1, o1, S.Phase.self{r}, g1}, rest}}, w, k), x)
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.open{}, +g1}, Con{S.Entry{+i2, +o2, S.Phase.given{}, +g2}, +rest}}} x _:
      Empty.absurd(Counts(Con{S.Entry{i0, o0, S.Phase.open{}, g0}, Con{S.Entry{i1, o1, S.Phase.open{}, g1}, Con{S.Entry{i2, o2, S.Phase.given{}, g2}, rest}}}, w, k), x)
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.open{}, +g1}, Con{S.Entry{+i2, +o2, S.Phase.self{+r}, +g2}, +rest}}} x _:
      Empty.absurd(Counts(Con{S.Entry{i0, o0, S.Phase.open{}, g0}, Con{S.Entry{i1, o1, S.Phase.open{}, g1}, Con{S.Entry{i2, o2, S.Phase.self{r}, g2}, rest}}}, w, k), x)
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.open{}, +g1}, Con{S.Entry{+i2, +o2, S.Phase.open{}, +g2}, Con{S.Entry{+i3, +o3, S.Phase.given{}, +g3}, +rest}}}} x _:
      Empty.absurd(Counts(Con{S.Entry{i0, o0, S.Phase.open{}, g0}, Con{S.Entry{i1, o1, S.Phase.open{}, g1}, Con{S.Entry{i2, o2, S.Phase.open{}, g2}, Con{S.Entry{i3, o3, S.Phase.given{}, g3}, rest}}}}, w, k), x)
    case Con{S.Entry{+i0, +o0, S.Phase.open{}, +g0}, Con{S.Entry{+i1, +o1, S.Phase.open{}, +g1}, Con{S.Entry{+i2, +o2, S.Phase.open{}, +g2}, Con{S.Entry{+i3, +o3, S.Phase.self{+r}, +g3}, +rest}}}} x _:
      Empty.absurd(Counts(Con{S.Entry{i0, o0, S.Phase.open{}, g0}, Con{S.Entry{i1, o1, S.Phase.open{}, g1}, Con{S.Entry{i2, o2, S.Phase.open{}, g2}, Con{S.Entry{i3, o3, S.Phase.self{r}, g3}, rest}}}}, w, k), x)

def few(n: Nat, os: Es()) -> Gc.Le(List.length(&2, Nat, Lead(n, os)), n):
  match n os:
    case 0n _:
      {==}
    case 1n+p Nil{}:
      K.le.of_zero(1n+p)
    case 1n+p Con{S.Entry{_, _, S.Phase.open{}, _}, rest}:
      few(p, rest)
    case 1n+p Con{S.Entry{_, _, S.Phase.given{}, _}, _}:
      K.le.of_zero(1n+p)
    case 1n+p Con{S.Entry{_, _, S.Phase.self{_}, _}, _}:
      K.le.of_zero(1n+p)
    case 1n+p Con{S.Entry.closed{_, _}, _}:
      K.le.of_zero(1n+p)

# they are the first open ones
def start.next(+id: Nat, +a: Ids(), +b: Ids(), h: S.Nats.start(a, b)) -> S.Nats.start(Con{id, a}, Con{id, b}):
  match h:
    case (+ys, e):
      (ys, Equal.cong(Ids(), Ids(), x => Con{id, x}, b, List.append(&2, Nat, a, ys), e))

def start(n: Nat, os: Es()) -> S.Nats.start(Lead(n, os), S.Entries.open(os)):
  match n os:
    case 0n +os:
      (S.Entries.open(os), {==})
    case 1n+p Nil{}:
      (Nil{}, {==})
    case 1n+(+p) Con{S.Entry{+id, _, S.Phase.open{}, _}, +rest}:
      start.next(id, Lead(p, rest), S.Entries.open(rest), start(p, rest))
    case 1n+p Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest}:
      (S.Entries.open(rest), {==})
    case 1n+p Con{S.Entry{+id, +o, S.Phase.self{+r}, +fs}, +rest}:
      (S.Entries.open(rest), {==})
    case 1n+p Con{S.Entry.closed{+f, +fs}, +rest}:
      (S.Entries.open(rest), {==})

# and w has their records
def records(n: Nat, os: Es(), +w: Y.Recs, +k: Nat, h: Reads(os, w, k)) -> Lr.Records.are(Lead(n, os), w, k):
  match n os h:
    case 1n+p Con{S.Entry{+id, _, S.Phase.open{}, _}, +rest} Tuple{Tuple{e, _}, more}:
      (e, records(p, rest, w, 1n+k, more))
    case 1n+p Con{S.Entry{_, _, S.Phase.given{}, _}, _} _:
      Unit{}
    case 1n+p Con{S.Entry{_, _, S.Phase.self{_}, _}, _} _:
      Unit{}
    case 1n+p Con{S.Entry.closed{_, _}, _} _:
      Unit{}
    case 1n+p Nil{} _:
      Unit{}
    case 0n _ _:
      Unit{}

# The entries that are old enough
# -------------------------------

def Opens(+x: U32, +k: Nat, +sp: U32) -> U32:
  Y.Least(Y.Open(x, k, sp), 4)

# n of them from the number k on, and all of them have a word: the word 45 is their end
def open.small(k: Nat, n: Nat, h: Gc.Le(Nat.add(k, n), 8n)) -> {Opens(Gr.U(Nat.add(k, n)), k, 0) == Gr.U(Four(n)) : U32}:
  match k n h:
    case 0n 0n _:
      {==}
    case 0n 1n _:
      {==}
    case 0n 2n _:
      {==}
    case 0n 3n _:
      {==}
    case 0n 4n _:
      {==}
    case 0n 5n _:
      {==}
    case 0n 6n _:
      {==}
    case 0n 7n _:
      {==}
    case 0n 8n _:
      {==}
    case 0n 9n+(+n) h:
      K.ff({Opens(Gr.U(Nat.add(0n, 9n+n)), 0n, 0) == Gr.U(Four(9n+n)) : U32}, h)
    case 1n 0n _:
      {==}
    case 1n 1n _:
      {==}
    case 1n 2n _:
      {==}
    case 1n 3n _:
      {==}
    case 1n 4n _:
      {==}
    case 1n 5n _:
      {==}
    case 1n 6n _:
      {==}
    case 1n 7n _:
      {==}
    case 1n 8n+(+n) h:
      K.ff({Opens(Gr.U(Nat.add(1n, 8n+n)), 1n, 0) == Gr.U(Four(8n+n)) : U32}, h)
    case 2n 0n _:
      {==}
    case 2n 1n _:
      {==}
    case 2n 2n _:
      {==}
    case 2n 3n _:
      {==}
    case 2n 4n _:
      {==}
    case 2n 5n _:
      {==}
    case 2n 6n _:
      {==}
    case 2n 7n+(+n) h:
      K.ff({Opens(Gr.U(Nat.add(2n, 7n+n)), 2n, 0) == Gr.U(Four(7n+n)) : U32}, h)
    case 3n 0n _:
      {==}
    case 3n 1n _:
      {==}
    case 3n 2n _:
      {==}
    case 3n 3n _:
      {==}
    case 3n 4n _:
      {==}
    case 3n 5n _:
      {==}
    case 3n 6n+(+n) h:
      K.ff({Opens(Gr.U(Nat.add(3n, 6n+n)), 3n, 0) == Gr.U(Four(6n+n)) : U32}, h)
    case 4n 0n _:
      {==}
    case 4n 1n _:
      {==}
    case 4n 2n _:
      {==}
    case 4n 3n _:
      {==}
    case 4n 4n _:
      {==}
    case 4n 5n+(+n) h:
      K.ff({Opens(Gr.U(Nat.add(4n, 5n+n)), 4n, 0) == Gr.U(Four(5n+n)) : U32}, h)
    case 5n 0n _:
      {==}
    case 5n 1n _:
      {==}
    case 5n 2n _:
      {==}
    case 5n 3n _:
      {==}
    case 5n 4n+(+n) h:
      K.ff({Opens(Gr.U(Nat.add(5n, 4n+n)), 5n, 0) == Gr.U(Four(4n+n)) : U32}, h)
    case 6n 0n _:
      {==}
    case 6n 1n _:
      {==}
    case 6n 2n _:
      {==}
    case 6n 3n+(+n) h:
      K.ff({Opens(Gr.U(Nat.add(6n, 3n+n)), 6n, 0) == Gr.U(Four(3n+n)) : U32}, h)
    case 7n 0n _:
      {==}
    case 7n 1n _:
      {==}
    case 7n 2n+(+n) h:
      K.ff({Opens(Gr.U(Nat.add(7n, 2n+n)), 7n, 0) == Gr.U(Four(2n+n)) : U32}, h)
    case 8n 0n _:
      {==}
    case 8n 1n+(+n) h:
      K.ff({Opens(Gr.U(Nat.add(8n, 1n+n)), 8n, 0) == Gr.U(Four(1n+n)) : U32}, h)
    case 9n+(+k) +n h:
      K.ff({Opens(Gr.U(Nat.add(9n+k, n)), 9n+k, 0) == Gr.U(Four(n)) : U32}, h)

# Least does not see how much more than 8 a word is
def least(+x: U32, +e: {U32.is_lt(x, 8) == False{} : Bool}) -> {Y.Least(x, 8) == Y.Least(8, 8) : U32}:
  %Equal.sym(Bool, U32.is_lt(x, 8), False{}, e) : {Bool.pick(U32, _, x, 8) == 8 : U32}
  {==}

def open.over(+x: U32, +k: Nat, +sp: U32, +e: {U32.is_lt(x, 8) == False{} : Bool}) -> {Opens(x, k, sp) == Opens(8, k, sp) : U32}:
  Equal.cong(U32, U32, m => Y.Least(Bool.pick(U32, U32.is_lt(U32.from_nat(k), m) && U32.is_eq(sp, 0), U32.sub(m, U32.from_nat(k)), 0), 4), Y.Least(x, 8), Y.Least(8, 8), least(x, e))

# none, when the lane is alone with its work
def alone(+x: U32, +k: Nat, +sp: U32, +e: {U32.is_eq(sp, 0) == False{} : Bool}) -> {Opens(x, k, sp) == 0 : U32}:
  +q = U32.is_lt(U32.from_nat(k), Y.Least(x, 8))
  %Equal.sym(Bool, U32.is_eq(sp, 0), False{}, e) : {Y.Least(Bool.pick(U32, q && _, U32.sub(Y.Least(x, 8), U32.from_nat(k)), 0), 4) == 0 : U32}
  %Equal.sym(Bool, Bool.and(q, False{}), False{}, K.and.f(q)) : {Y.Least(Bool.pick(U32, _, U32.sub(Y.Least(x, 8), U32.from_nat(k)), 0), 4) == 0 : U32}
  {==}

# none, when no entry is before the end
def past(+x: U32, +k: Nat, +sp: U32, +e: {U32.is_lt(U32.from_nat(k), Y.Least(x, 8)) == False{} : Bool}) -> {Opens(x, k, sp) == 0 : U32}:
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(k), Y.Least(x, 8)), False{}, e) : {Y.Least(Bool.pick(U32, _ && U32.is_eq(sp, 0), U32.sub(Y.Least(x, 8), U32.from_nat(k)), 0), 4) == 0 : U32}
  {==}

def none(+w: Y.Recs, +k: Nat, +x: U32, +sp: U32, +e: {Opens(x, k, sp) == 0 : U32}) -> {Y.Offers(w, k, x, sp) == 0 : U32}:
  %Equal.sym(U32, Opens(x, k, sp), 0, e) : {Y.Cuts(4n, w, k, _) == 0 : U32}
  {==}
