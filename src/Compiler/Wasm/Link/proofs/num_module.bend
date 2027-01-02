# Link: the bytes of a module
# ===========================
#
# The linker writes a module part by part, with the sizes that it knows. When these are
# right, the bytes are those of the statement: one list of functions, with the sizes of
# what is written (of).

import Base
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as K
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_cells.bend as C
import ./num_bytes.bend as B
import ./num_slots.bend as L
import ./num_parts.bend as P

# The section of the names
# ------------------------

# The numbers of the table
# ------------------------

# they are the numbers below n
def tables(+n: Nat, +a: Nat, +x: B.Bs()) -> {B.Then(Lk.Head.table(n, a, B.Size(L.Up(n, 0n, Nil{}))), L.Up(n, 0n, x)) == Md.Module.tables(n, a, 1n+a, x) : B.Bs()}:
  +h = Lk.Head.table(n, a, B.Size(L.Up(n, 0n, Nil{})))
  +es = Md.Counts(n, Nil{})
  %B.tables.is(n, a, 1n+a, x) : {B.Then(h, L.Up(n, 0n, x)) == _ : B.Bs()}
  %{{==} : {B.Size(es) == Md.Bytes.size(es) : Nat}} : {B.Then(h, L.Up(n, 0n, x)) == Md.Module.table(n, a, 1n+a, _, List.append(&2, Word(8n), es, x)) : B.Bs()}
  %Equal.sym(B.Bs(), List.append(&2, Word(8n), es, x), B.Then(es, x), B.then.is(es, x)) : {B.Then(h, L.Up(n, 0n, x)) == Md.Module.table(n, a, 1n+a, B.Size(es), _) : B.Bs()}
  %Equal.sym(B.Bs(), Md.Counts(n, Nil{}), L.Up(n, 0n, Nil{}), L.counts(n, Nil{})) : {B.Then(Lk.Head.table(n, a, B.Size(L.Up(n, 0n, Nil{}))), L.Up(n, 0n, x)) == Md.Module.table(n, a, 1n+a, B.Size(_), B.Then(_, x)) : B.Bs()}
  %Equal.sym(B.Bs(), B.Then(L.Up(n, 0n, Nil{}), x), L.Up(n, 0n, x), L.up.app(n, 0n, Nil{}, x)) : {B.Then(Lk.Head.table(n, a, B.Size(L.Up(n, 0n, Nil{}))), L.Up(n, 0n, x)) == Md.Module.table(n, a, 1n+a, B.Size(L.Up(n, 0n, Nil{})), _) : B.Bs()}
  %K.heads.eq(Word(8n), Md.Module.table(n, a, 1n+a, B.Size(L.Up(n, 0n, Nil{})), Nil{}), h, {==}) : {B.Then(_, L.Up(n, 0n, x)) == Md.Module.table(n, a, 1n+a, B.Size(L.Up(n, 0n, Nil{})), L.Up(n, 0n, x)) : B.Bs()}
  B.table.app(n, a, 1n+a, B.Size(L.Up(n, 0n, Nil{})), L.Up(n, 0n, x))

# The fields of a sum
# -------------------

def Size(s: Lk.Sum) -> Nat:
  match s:
    case Lk.Sum{z, _, _, _, _, _, _}:
      z

def Top(s: Lk.Sum) -> U32:
  match s:
    case Lk.Sum{_, _, _, _, p, _, _}:
      p

# The module
# ----------

def Slots(ps: P.Ps()) -> L.Ns():
  Nb.Parts.slots(ps)

# Module.of, unfolded once
def of.is(+size: Nat, +tz: Nat, +es: Nat, +m0: U32, +top: U32, +x0: U32, +o0: Nat, +z: Nat, +n: Nat, +a: Nat, +k: Nat, +ps: P.Ps(), +names: Lk.Naming, +ts: Lk.Homes<Ob.Rows>, +t0: Ob.Rows) ->
  {B.Then(Lk.Head.start(top, n, tz), Lk.Parts.types(ps, B.Then(Lk.Head.table(n, a, es), Lk.Parts.entries(ps, B.Then(Lk.Head.code(n, size), Lk.Parts.code(ps, ts, t0, B.Then(Lk.Head.names(k, z), Lk.Parts.names(ps, names, Nil{})))))))) ==
    Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, x0, o0}, z}, n, a, k, ps, names, ts, t0) : B.Bs()}:
  +m = Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, x0, o0}, z}, n, a, k, ps, names, ts, t0)
  +y1 = Lk.Parts.names(ps, names, Nil{})
  +y2 = Lk.Parts.code(ps, ts, t0, List.append(&2, Word(8n), Lk.Head.names(k, z), y1))
  +y3 = Lk.Parts.entries(ps, List.append(&2, Word(8n), Lk.Head.code(n, size), y2))
  +y4 = Lk.Parts.types(ps, List.append(&2, Word(8n), Lk.Head.table(n, a, es), y3))
  %B.then.is(Lk.Head.names(k, z), y1) : {B.Then(Lk.Head.start(top, n, tz), Lk.Parts.types(ps, B.Then(Lk.Head.table(n, a, es), Lk.Parts.entries(ps, B.Then(Lk.Head.code(n, size), Lk.Parts.code(ps, ts, t0, _)))))) == m : B.Bs()}
  %B.then.is(Lk.Head.code(n, size), y2) : {B.Then(Lk.Head.start(top, n, tz), Lk.Parts.types(ps, B.Then(Lk.Head.table(n, a, es), Lk.Parts.entries(ps, _)))) == m : B.Bs()}
  %B.then.is(Lk.Head.table(n, a, es), y3) : {B.Then(Lk.Head.start(top, n, tz), Lk.Parts.types(ps, _)) == m : B.Bs()}
  %B.then.is(Lk.Head.start(top, n, tz), y4) : {_ == m : B.Bs()}
  K.heads.eq(Word(8n), List.append(&2, Word(8n), Lk.Head.start(top, n, tz), y4), m, {==})

def Names(t: Lk.Total) -> Nat:
  match t:
    case Lk.Total{_, z}:
      z

# FACT: with the right sizes, the linker's bytes are the module of its functions
def of(t: Lk.Total, +n: Nat, +k: Nat, +ps: P.Ps(), +a: Nat, +names: Lk.Naming, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +ts: Lk.Homes<Ob.Rows>, +t0: Ob.Rows, +x: B.Bs(), +c: P.Chain(ps, 0n), w: P.Each(ps, ss => C.Slots.All(ss, f => L.Rows(rt, qs, l, ts, t0, f))),
  ex: {Lk.Parts.names(ps, names, Nil{}) == x : B.Bs()}, +hs: {P.Core(Lk.Total.sum(t)) == P.Sizes(Slots(ps), P.Total(ps), 0n) : Lk.Sum}, hn: {n == P.Total(ps) : Nat}, hk: {k == P.Fill(ps) : Nat}, hz: {Names(t) == B.Size(x) : Nat}) ->
  {Lk.Module.of(t, n, a, k, ps, names, ts, t0) ==
    Md.Module.bytes(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), Nb.Slots.types(Slots(ps)), a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, Md.Names.section(By.Uleb.nat(P.Fill(ps), x)))) : B.Bs()}:
  match t:
    case Lk.Total{Lk.Sum{+size, +tz, +es, +m0, +top, +x0, +o0}, +z}:
      +m = Md.Module.bytes(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), Nb.Slots.types(Slots(ps)), a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, Md.Names.section(By.Uleb.nat(P.Fill(ps), x))))
      +cs = {Lk.Sum{size, tz, es, 0, top, 0, 0n} : Lk.Sum}
      +ss = P.Sizes(Slots(ps), P.Total(ps), 0n)
      %Equal.sym(Nat, n, P.Total(ps), hn) : {Lk.Module.of(t, _, a, k, ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, k, P.Fill(ps), hk) : {Lk.Module.of(t, P.Total(ps), a, _, ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, z, B.Size(x), hz) : {Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, x0, o0}, _}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, size, Nb.Slots.size(Slots(ps)), Equal.cong(Lk.Sum, Nat, s => Size(s), cs, ss, hs)) : {Lk.Module.of(Lk.Total{Lk.Sum{_, tz, es, m0, top, x0, o0}, B.Size(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, tz, B.Size(Nb.Slots.types(Slots(ps))), Equal.cong(Lk.Sum, Nat, s => {\{Lk.Sum: _ => t2 => _ => _ => _ => _ => _ => t2; \{}} : @s2: Lk.Sum -> Nat}(s), cs, ss, hs)) : {Lk.Module.of(Lk.Total{Lk.Sum{Nb.Slots.size(Slots(ps)), _, es, m0, top, x0, o0}, B.Size(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, es, B.Size(L.Up(P.Total(ps), 0n, Nil{})), Equal.cong(Lk.Sum, Nat, s => {\{Lk.Sum: _ => _ => e => _ => _ => _ => _ => e; \{}} : @s3: Lk.Sum -> Nat}(s), cs, ss, hs)) :
        {Lk.Module.of(Lk.Total{Lk.Sum{Nb.Slots.size(Slots(ps)), B.Size(Nb.Slots.types(Slots(ps))), _, m0, top, x0, o0}, B.Size(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(U32, top, Nb.Slots.top(Slots(ps), 0), Equal.cong(Lk.Sum, U32, s => Top(s), cs, ss, hs)) :
        {Lk.Module.of(Lk.Total{Lk.Sum{Nb.Slots.size(Slots(ps)), B.Size(Nb.Slots.types(Slots(ps))), B.Size(L.Up(P.Total(ps), 0n, Nil{})), m0, _, x0, o0}, B.Size(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %of.is(Nb.Slots.size(Slots(ps)), B.Size(Nb.Slots.types(Slots(ps))), B.Size(L.Up(P.Total(ps), 0n, Nil{})), m0, Nb.Slots.top(Slots(ps), 0), x0, o0, B.Size(x), P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) : {_ == m : B.Bs()}
      +h1 = Lk.Head.start(Nb.Slots.top(Slots(ps), 0), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps))))
      +h2 = Lk.Head.table(P.Total(ps), a, B.Size(L.Up(P.Total(ps), 0n, Nil{})))
      +h3 = Lk.Head.code(P.Total(ps), Nb.Slots.size(Slots(ps)))
      +y0 = Md.Names.section(By.Uleb.nat(P.Fill(ps), x))
      +y1 = Md.Module.code(P.Total(ps), Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y0))
      +y2 = Md.Module.tables(P.Total(ps), a, 1n+a, y1)
      +x02 = B.Then(Lk.Head.names(P.Fill(ps), B.Size(x)), Lk.Parts.names(ps, names, Nil{}))
      +m3 = Md.Module.bytes(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), Nb.Slots.types(Slots(ps)), a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y0))
      %Equal.sym(B.Bs(), x02, y0, (%Equal.sym(B.Bs(), Lk.Parts.names(ps, names, Nil{}), x, ex) : {B.Then(Lk.Head.names(P.Fill(ps), B.Size(x)), _) == Md.Names.section(By.Uleb.nat(P.Fill(ps), x)) : B.Bs()}; +z2 = Nat.add(Lk.Uleb.room(L.U(P.Fill(ps))), B.Size(x)); %Equal.sym(Nat, B.Size(By.Uleb.nat(P.Fill(ps), x)), z2, B.uleb.size(L.U(P.Fill(ps)), x)) : {B.Then(Md.Names.head(z2, By.Uleb.nat(P.Fill(ps), Nil{})), x) == Md.Names.head(_, By.Uleb.nat(P.Fill(ps), x)) : B.Bs()}; Equal.trans(B.Bs(), B.Then(Md.Names.head(z2, By.Uleb.nat(P.Fill(ps), Nil{})), x), Md.Names.head(z2, B.Then(By.Uleb.nat(P.Fill(ps), Nil{}), x)), Md.Names.head(z2, By.Uleb.nat(P.Fill(ps), x)), (+m2 = Nat.add(6n, Nat.add(Ob.Uleb.size(z2), z2)); +x2 = By.Puts([4, 110, 97, 109, 101, 1], By.Uleb.nat(z2, By.Uleb.nat(P.Fill(ps), Nil{}))); +y = By.Puts([4, 110, 97, 109, 101, 1], By.Uleb.nat(z2, B.Then(By.Uleb.nat(P.Fill(ps), Nil{}), x))); Equal.cong(B.Bs(), B.Bs(), l2 => By.Put(0, l2), B.Then(By.Uleb.nat(m2, x2), x), By.Uleb.nat(m2, y), Equal.trans(B.Bs(), B.Then(By.Uleb.nat(m2, x2), x), By.Uleb.nat(m2, B.Then(x2, x)), By.Uleb.nat(m2, y), B.nat.app(m2, x2, x), Equal.cong(B.Bs(), B.Bs(), l2 => By.Uleb.nat(m2, l2), B.Then(x2, x), y, Equal.trans(B.Bs(), B.Then(x2, x), By.Puts([4, 110, 97, 109, 101, 1], B.Then(By.Uleb.nat(z2, By.Uleb.nat(P.Fill(ps), Nil{})), x)), y, B.puts.app([4, 110, 97, 109, 101, 1], By.Uleb.nat(z2, By.Uleb.nat(P.Fill(ps), Nil{})), x), Equal.cong(B.Bs(), B.Bs(), l2 => By.Puts([4, 110, 97, 109, 101, 1], l2), B.Then(By.Uleb.nat(z2, By.Uleb.nat(P.Fill(ps), Nil{})), x), By.Uleb.nat(z2, B.Then(By.Uleb.nat(P.Fill(ps), Nil{}), x)), B.nat.app(z2, By.Uleb.nat(P.Fill(ps), Nil{}), x))))))), Equal.cong(B.Bs(), B.Bs(), l3 => Md.Names.head(z2, l3), B.Then(By.Uleb.nat(P.Fill(ps), Nil{}), x), By.Uleb.nat(P.Fill(ps), x), B.nat.app(P.Fill(ps), Nil{}, x))))) : {B.Then(h1, Lk.Parts.types(ps, B.Then(h2, Lk.Parts.entries(ps, B.Then(h3, Lk.Parts.code(ps, ts, t0, _)))))) == m3 : B.Bs()}
      %Equal.sym(B.Bs(), B.Then(h3, Lk.Parts.code(ps, ts, t0, y0)), y1, (%Equal.sym(B.Bs(), Lk.Parts.code(ps, ts, t0, y0), Nb.Slots.code(Slots(ps), rt, qs, l, y0), P.code(ps, rt, qs, l, ts, t0, y0, w)) : {B.Then(Lk.Head.code(P.Total(ps), Nb.Slots.size(Slots(ps))), _) == Md.Module.code(P.Total(ps), Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y0)) : B.Bs()}; B.code.app(P.Total(ps), Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y0)))) : {B.Then(h1, Lk.Parts.types(ps, B.Then(h2, Lk.Parts.entries(ps, _)))) == m3 : B.Bs()}
      %Equal.sym(B.Bs(), B.Then(h2, Lk.Parts.entries(ps, y1)), y2, (%Equal.sym(B.Bs(), Lk.Parts.entries(ps, y1), L.Up(P.Total(ps), 0n, y1), P.entries(ps, 0n, y1, c)) : {B.Then(Lk.Head.table(P.Total(ps), a, B.Size(L.Up(P.Total(ps), 0n, Nil{}))), _) == Md.Module.tables(P.Total(ps), a, 1n+a, y1) : B.Bs()}; tables(P.Total(ps), a, y1))) : {B.Then(h1, Lk.Parts.types(ps, _)) == m3 : B.Bs()}
      +tz2 = Nb.Slots.types(Slots(ps))
      +top2 = U32.to_nat(Nb.Slots.top(Slots(ps), 0))
      +l0 = B.Then(h1, Lk.Parts.types(ps, y2))
      %B.bytes.is(top2, P.Total(ps), tz2, a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y0)) : {l0 == _ : B.Bs()}
      %Equal.sym(B.Bs(), List.append(&2, Word(8n), tz2, y2), B.Then(tz2, y2), B.then.is(tz2, y2)) : {l0 == Md.Module.start(top2, P.Total(ps), Md.Bytes.size(tz2), _) : B.Bs()}
      %{{==} : {B.Size(tz2) == Md.Bytes.size(tz2) : Nat}} : {l0 == Md.Module.start(top2, P.Total(ps), _, B.Then(tz2, y2)) : B.Bs()}
      %Equal.sym(B.Bs(), Lk.Parts.types(ps, y2), B.Then(Nb.Slots.types(Slots(ps)), y2), P.types(ps, y2)) : {B.Then(Lk.Head.start(Nb.Slots.top(Slots(ps), 0), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps)))), _) == Md.Module.start(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps))), B.Then(Nb.Slots.types(Slots(ps)), y2)) : B.Bs()}
      B.start.app(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps))), B.Then(Nb.Slots.types(Slots(ps)), y2))
