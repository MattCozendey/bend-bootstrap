# lanes: the entries of a lane after it showed
# ============================================
#
# The run goes over all eight entries, and only those from the ripe one on are new. Here the eight are three parts: j that stay, the new ones xs, and k that are not there. So the links say the old entries and then the new
# ones, as S.Offers.at says them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_make_numbers.bend as Mn
import ./lanes_state.bend as S
import ./lanes_steps_known.bend as Kn
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl

def Ones() -> Data:
  Rs.Ones()

def none() -> Rs.One:
  Rs.One{False{}, False{}, 0n, 0n, 0, 0, 0}

# j places before es at which nothing is written
def Stay(j: Nat, es: Ones()) -> Ones():
  match j:
    case 0n:
      es
    case 1n+p:
      Con{none(), Stay(p, es)}

def Both(xs: Ones(), ys: Ones()) -> Ones():
  List.append(&2, Rs.One, xs, ys)

# The writes
# ----------

def stay(j: Nat, +es: Ones(), +rel: U32, +n: Nat, +a: Nat, +cs: St.Stores(), +l: Gc.Le(Nat.add(n, j), 8n)) -> {Rs.All(Stay(j, es), rel, Gr.U(n), a, cs) == Rs.All(es, rel, Gr.U(Nat.add(n, j)), a, cs) : St.Stores()}:
  match j:
    case 0n:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Rs.All(es, rel, Gr.U(n), a, cs) == Rs.All(es, rel, Gr.U(_), a, cs) : St.Stores()}
      {==}
    case 1n+(+p):
      %Equal.sym(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), Rl.inc.is(n, Rl.head(n, p, l))) : {Rs.All(Stay(p, es), rel, _, a, cs) == Rs.All(es, rel, Gr.U(Nat.add(n, 1n+p)), a, cs) : St.Stores()}
      %Equal.sym(Nat, Nat.add(n, 1n+p), 1n+Nat.add(n, p), K.add.succ(n, p)) : {Rs.All(Stay(p, es), rel, Gr.U(1n+n), a, cs) == Rs.All(es, rel, Gr.U(_), a, cs) : St.Stores()}
      stay(p, es, rel, 1n+n, a, cs, Rl.tail(n, p, l))

def rest(k: Nat, +rel: U32, +i: U32, +a: Nat, +cs: St.Stores()) -> {Rs.All(Stay(k, Nil{}), rel, i, a, cs) == cs : St.Stores()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      rest(p, rel, U32.inc(i), a, cs)

def end(es: Ones(), +k: Nat, +rel: U32, +i: U32, +a: Nat, +cs: St.Stores()) -> {Rs.All(Both(es, Stay(k, Nil{})), rel, i, a, cs) == Rs.All(es, rel, i, a, cs) : St.Stores()}:
  match es:
    case Nil{}:
      rest(k, rel, i, a, cs)
    case Con{+e, +more}:
      end(more, k, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(Rs.One.recs(e, rel, i, a), cs))

# LEMMA: what the run writes is what the new entries write, from the place j on
def parts(+j: Nat, +k: Nat, +es: Ones(), +rel: U32, +a: Nat, +cs: St.Stores(), +l: Gc.Le(j, 8n)) -> {Rs.All(Stay(j, Both(es, Stay(k, Nil{}))), rel, 0, a, cs) == Rs.All(es, rel, Gr.U(j), a, cs) : St.Stores()}:
  Equal.trans(St.Stores(), Rs.All(Stay(j, Both(es, Stay(k, Nil{}))), rel, Gr.U(0n), a, cs), Rs.All(Both(es, Stay(k, Nil{})), rel, Gr.U(j), a, cs), Rs.All(es, rel, Gr.U(j), a, cs), stay(j, Both(es, Stay(k, Nil{})), rel, 0n, a, cs, l), end(es, k, rel, Gr.U(j), a, cs))

def end.none(k: Nat, +a: Nat) -> {Rs.All.end(Stay(k, Nil{}), a) == a : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      end.none(p, a)

def end.app(es: Ones(), +k: Nat, +a: Nat) -> {Rs.All.end(Both(es, Stay(k, Nil{})), a) == Rs.All.end(es, a) : Nat}:
  match es:
    case Nil{}:
      end.none(k, a)
    case Con{+e, +more}:
      end.app(more, k, Rs.Next(e, a))

# LEMMA: and where the records end
def end.is(j: Nat, +k: Nat, +es: Ones(), +a: Nat) -> {Rs.All.end(Stay(j, Both(es, Stay(k, Nil{}))), a) == Rs.All.end(es, a) : Nat}:
  match j:
    case 0n:
      end.app(es, k, a)
    case 1n+(+p):
      end.is(p, k, es, a)

# The old entries
# ---------------

# the two links of the entry n stay, when those from the entry j on get new ones
def two(+es: Ones(), +lk: Nat, +j: Nat, +n: Nat, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +h: Rl.Links(lk), +l: Gc.Le(Nat.add(j, Rl.Count(es)), 8n), +lt: Gc.Le(1n+n, j), +x: U32, +y: U32, a0: Rl.Said(cs, bs, lk, Gr.U(Rl.Rec(n)), x), b0: Rl.Said(cs, bs, lk, U32.inc(Gr.U(Rl.Rec(n))), y)) ->
  Gc.And(Rl.Said(Rs.All(es, Gr.U(lk), Gr.U(j), a, cs), bs, lk, Gr.U(Rl.Rec(n)), x), Rl.Said(Rs.All(es, Gr.U(lk), Gr.U(j), a, cs), bs, lk, U32.inc(Gr.U(Rl.Rec(n))), y)):
  +ds = Rs.All(es, Gr.U(lk), Gr.U(j), a, cs)
  +o1 = {Li.le([n, j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{1n}}}, (lt, (lt, Unit{})), {==}) : Gc.Le(1n+Rl.Rec(n), Rl.Rec(j))}
  +o2 = {Li.le([n, j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{66n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{1n}}}, (lt, (lt, Unit{})), {==}) : Gc.Le(1n+Rl.Phase(n), Rl.Rec(j))}
  +e1 = Rl.here(lk, n)
  +e2 = Rl.there(lk, n)
  ((%Equal.sym(U32, U32.add(Gr.U(lk), Gr.U(Rl.Rec(n))), Rl.Link(lk, Rl.Rec(n)), e1) : {St.Get(ds, bs, 0, _) == Some{x} : Maybe<&2, U32>};
    Equal.trans(Maybe<&2, U32>, St.Get(ds, bs, 0, Rl.Link(lk, Rl.Rec(n))), St.Get(cs, bs, 0, Rl.Link(lk, Rl.Rec(n))), Some{x}, Rl.kept(es, lk, j, a, cs, bs, Rl.Rec(n), h, l, Inl{o1}), (%e1 : {St.Get(cs, bs, 0, _) == Some{x} : Maybe<&2, U32>}; a0))),
    (%Equal.sym(U32, U32.add(Gr.U(lk), U32.inc(Gr.U(Rl.Rec(n)))), Rl.Link(lk, Rl.Phase(n)), e2) : {St.Get(ds, bs, 0, _) == Some{y} : Maybe<&2, U32>};
      Equal.trans(Maybe<&2, U32>, St.Get(ds, bs, 0, Rl.Link(lk, Rl.Phase(n))), St.Get(cs, bs, 0, Rl.Link(lk, Rl.Phase(n))), Some{y}, Rl.kept(es, lk, j, a, cs, bs, Rl.Phase(n), h, l, Inl{o2}), (%e2 : {St.Get(cs, bs, 0, _) == Some{y} : Maybe<&2, U32>}; b0))))

def less(+n: Nat, +k: Nat, +j: Nat, e: {Nat.add(n, 1n+k) == j : Nat}) -> Gc.Le(1n+n, j):
  %e : Gc.Le(1n+n, _)
  Li.le([n, k], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==})

def after(+n: Nat, +k: Nat, +j: Nat, e: {Nat.add(n, 1n+k) == j : Nat}) -> {Nat.add(1n+n, k) == j : Nat}:
  Equal.trans(Nat, 1n+Nat.add(n, k), Nat.add(n, 1n+k), j, Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), K.add.succ(n, k)), e)

# LAW: the old entries os from the number n on, and then the new ones xs
def entries(os: List<&2, S.Entry>, +xs: Rl.News(), +lk: Nat, +n: Nat, +j: Nat, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +h: Rl.Links(lk), +ej: {Nat.add(n, List.length(&2, S.Entry, os)) == j : Nat}, +l: Gc.Le(Nat.add(j, Rl.Count(Rl.Ones(xs))), 8n), old: Rl.Offers(os, cs, bs, lk, Gr.U(Rl.Rec(n)))) ->
  Rl.Offers(List.append(&2, S.Entry, os, Rl.Entries(xs, a)), Rs.All(Rl.Ones(xs), Gr.U(lk), Gr.U(j), a, cs), bs, lk, Gr.U(Rl.Rec(n))):
  match os ej old:
    case Nil{} +ej _:
      %Equal.sym(Nat, n, j, Equal.trans(Nat, n, Nat.add(n, 0n), j, Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)), ej)) : Rl.Offers(Rl.Entries(xs, a), Rs.All(Rl.Ones(xs), Gr.U(lk), Gr.U(j), a, cs), bs, lk, Gr.U(Rl.Rec(_)))
      Rl.offers(xs, lk, j, a, cs, bs, h, l)
    case Con{S.Entry.closed{+f, +fs}, +more} +ej Tuple{Tuple{x, y}, t}:
      (two(Rl.Ones(xs), lk, j, n, a, cs, bs, h, l, less(n, List.length(&2, S.Entry, more), j, ej), 0, 4, x, y),
        (%Equal.sym(U32, U32.add(Gr.U(Rl.Rec(n)), 2), Gr.U(Rl.Rec(1n+n)), Rl.next(n)) : Rl.Offers(List.append(&2, S.Entry, more, Rl.Entries(xs, a)), Rs.All(Rl.Ones(xs), Gr.U(lk), Gr.U(j), a, cs), bs, lk, _);
          entries(more, xs, lk, 1n+n, j, a, cs, bs, h, after(n, List.length(&2, S.Entry, more), j, ej), l, (%Rl.next(n) : Rl.Offers(more, cs, bs, lk, _); t))))
    case Con{S.Entry{+id, +o, +p, +fs}, +more} +ej Tuple{Tuple{x, y}, t}:
      (two(Rl.Ones(xs), lk, j, n, a, cs, bs, h, l, less(n, List.length(&2, S.Entry, more), j, ej), S.Bytes(id), S.Phase.number(p), x, y),
        (%Equal.sym(U32, U32.add(Gr.U(Rl.Rec(n)), 2), Gr.U(Rl.Rec(1n+n)), Rl.next(n)) : Rl.Offers(List.append(&2, S.Entry, more, Rl.Entries(xs, a)), Rs.All(Rl.Ones(xs), Gr.U(lk), Gr.U(j), a, cs), bs, lk, _);
          entries(more, xs, lk, 1n+n, j, a, cs, bs, h, after(n, List.length(&2, S.Entry, more), j, ej), l, (%Rl.next(n) : Rl.Offers(more, cs, bs, lk, _); t))))
