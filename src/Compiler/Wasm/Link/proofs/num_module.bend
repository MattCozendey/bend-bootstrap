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
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/sums.bend as Su
import ../../../Runtime/impl.bend as Imp
import ./terms.bend as Ter

# The section of the names
# ------------------------

# The numbers of the table
# ------------------------

# they are the numbers below n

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
  +t3 = Lk.Head.code(n, size)
  +t2 = Lk.Head.table(n, a, es)
  +t1 = Lk.Head.start(top, n, tz)
  +m = Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, x0, o0}, z}, n, a, k, ps, names, ts, t0)
  +y1 = Lk.Parts.names(ps, names, Nil{})
  +y2 = Lk.Parts.code(ps, ts, t0, List.append(&2, Word(8n), Lk.Head.names(k, z), y1))
  +y3 = Lk.Parts.entries(ps, List.append(&2, Word(8n), t3, y2))
  +y4 = Lk.Parts.types(ps, List.append(&2, Word(8n), t2, y3))
  %B.then.is(Lk.Head.names(k, z), y1) : {B.Then(t1, Lk.Parts.types(ps, B.Then(t2, Lk.Parts.entries(ps, B.Then(t3, Lk.Parts.code(ps, ts, t0, _)))))) == m : B.Bs()}
  %B.then.is(t3, y2) : {B.Then(t1, Lk.Parts.types(ps, B.Then(t2, Lk.Parts.entries(ps, _)))) == m : B.Bs()}
  %B.then.is(t2, y3) : {B.Then(t1, Lk.Parts.types(ps, _)) == m : B.Bs()}
  %B.then.is(t1, y4) : {_ == m : B.Bs()}
  K.heads.eq(Word(8n), List.append(&2, Word(8n), t1, y4), m, {==})

def Names(t: Lk.Total) -> Nat:
  match t:
    case Lk.Total{_, z}:
      z

# FACT: with the right sizes, the linker's bytes are the module of its functions
def of(t: Lk.Total, +n: Nat, +k: Nat, +ps: P.Ps(), +a: Nat, +names: Lk.Naming, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +ts: Lk.Homes<Ob.Rows>, +t0: Ob.Rows, +x: B.Bs(), +c: P.Chain(ps, 0n), w: P.Each(ps, ss => C.Slots.All(ss, f => L.Rows(rt, qs, l, ts, t0, f))),
  ex: {Lk.Parts.names(ps, names, Nil{}) == x : B.Bs()}, +hs: {P.Core(Lk.Total.sum(t)) == P.Sizes(Slots(ps), P.Total(ps), 0n) : Lk.Sum}, hn: {n == P.Total(ps) : Nat}, hk: {k == P.Fill(ps) : Nat}, hz: {Names(t) == Sd.Name.len(x) : Nat}) ->
  {Lk.Module.of(t, n, a, k, ps, names, ts, t0) ==
    Md.Module.bytes(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), Nb.Slots.types(Slots(ps)), a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, Md.Names.section(By.Uleb.nat(P.Fill(ps), x)))) : B.Bs()}:
  match t:
    case Lk.Total{Lk.Sum{+size, +tz, +es, +m0, +top, +x0, +o0}, +z}:
      +t11 = Lk.Head.code(P.Total(ps), Nb.Slots.size(Slots(ps)))
      +t8 = By.Uleb.nat(P.Fill(ps), x)
      +t7 = L.Up(P.Total(ps), 0n, Nil{})
      +t12 = Lk.Head.table(P.Total(ps), a, Sd.Name.len(t7))
      +t5 = By.Uleb.nat(P.Fill(ps), Nil{})
      +t4 = Nb.Slots.top(Slots(ps), 0)
      +t1 = Nb.Slots.types(Slots(ps))
      +t10 = Lk.Head.start(t4, P.Total(ps), Sd.Name.len(t1))
      +m = Md.Module.bytes(U32.to_nat(t4), P.Total(ps), t1, a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, Md.Names.section(t8)))
      +cs = {Lk.Sum{size, tz, es, 0, top, 0, 0n} : Lk.Sum}
      +ss = P.Sizes(Slots(ps), P.Total(ps), 0n)
      %Equal.sym(Nat, n, P.Total(ps), hn) : {Lk.Module.of(t, _, a, k, ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, k, P.Fill(ps), hk) : {Lk.Module.of(t, P.Total(ps), a, _, ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, z, Sd.Name.len(x), hz) : {Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, x0, o0}, _}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, size, Nb.Slots.size(Slots(ps)), (%hs : {Size(cs) == Size(_) : Nat}; {==})) : {Lk.Module.of(Lk.Total{Lk.Sum{_, tz, es, m0, top, x0, o0}, Sd.Name.len(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, tz, Sd.Name.len(t1), Equal.cong(Lk.Sum, Nat, s => {\{Lk.Sum: _ => t2 => _ => _ => _ => _ => _ => t2; \{}} : @s2: Lk.Sum -> Nat}(s), cs, ss, hs)) : {Lk.Module.of(Lk.Total{Lk.Sum{Nb.Slots.size(Slots(ps)), _, es, m0, top, x0, o0}, Sd.Name.len(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, es, Sd.Name.len(t7), Equal.cong(Lk.Sum, Nat, s => {\{Lk.Sum: _ => _ => e => _ => _ => _ => _ => e; \{}} : @s3: Lk.Sum -> Nat}(s), cs, ss, hs)) :
        {Lk.Module.of(Lk.Total{Lk.Sum{Nb.Slots.size(Slots(ps)), Sd.Name.len(t1), _, m0, top, x0, o0}, Sd.Name.len(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(U32, top, t4, (%hs : {Top(cs) == Top(_) : U32}; {==})) :
        {Lk.Module.of(Lk.Total{Lk.Sum{Nb.Slots.size(Slots(ps)), Sd.Name.len(t1), Sd.Name.len(t7), m0, _, x0, o0}, Sd.Name.len(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %of.is(Nb.Slots.size(Slots(ps)), Sd.Name.len(t1), Sd.Name.len(t7), m0, t4, x0, o0, Sd.Name.len(x), P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) : {_ == m : B.Bs()}
      +h1 = t10
      +h2 = t12
      +h3 = t11
      +y0 = Md.Names.section(t8)
      +t3 = Nb.Slots.code(Slots(ps), rt, qs, l, y0)
      +t6 = Md.Module.code(P.Total(ps), Nb.Slots.size(Slots(ps)), t3)
      +y1 = t6
      +t13 = Md.Module.tables(P.Total(ps), a, 1n+a, y1)
      +y2 = t13
      +x02 = B.Then(Lk.Head.names(P.Fill(ps), Sd.Name.len(x)), Lk.Parts.names(ps, names, Nil{}))
      +m3 = Md.Module.bytes(U32.to_nat(t4), P.Total(ps), t1, a, 1n+a, Nb.Slots.size(Slots(ps)), t3)
      %Equal.sym(B.Bs(), x02, y0, (%Equal.sym(B.Bs(), Lk.Parts.names(ps, names, Nil{}), x, ex) : {B.Then(Lk.Head.names(P.Fill(ps), Sd.Name.len(x)), _) == Md.Names.section(t8) : B.Bs()}; +z2 = Nat.add(Lk.Uleb.room(Su.U(P.Fill(ps))), Sd.Name.len(x)); %Equal.sym(Nat, Sd.Name.len(t8), z2, B.uleb.size(Su.U(P.Fill(ps)), x)) : {B.Then(Md.Names.head(z2, t5), x) == Md.Names.head(_, t8) : B.Bs()}; (%B.nat.app(P.Fill(ps), Nil{}, x) : {B.Then(Md.Names.head(z2, t5), x) == Md.Names.head(z2, _) : B.Bs()}; (+m2 = Nat.add(6n, Nat.add(Ob.Uleb.size(z2), z2)); +x2 = By.Puts([4, 110, 97, 109, 101, 1], By.Uleb.nat(z2, t5)); -t9 = By.Put(0, B.Then(By.Uleb.nat(m2, x2), x)); +y = By.Puts([4, 110, 97, 109, 101, 1], By.Uleb.nat(z2, B.Then(t5, x))); (%B.nat.app(z2, t5, x) : {t9 == By.Put(0, By.Uleb.nat(m2, By.Puts([4, 110, 97, 109, 101, 1], _))) : B.Bs()}; %B.puts.app([4, 110, 97, 109, 101, 1], By.Uleb.nat(z2, t5), x) : {t9 == By.Put(0, By.Uleb.nat(m2, _)) : B.Bs()}; %B.nat.app(m2, x2, x) : {t9 == By.Put(0, _) : B.Bs()}; {==}))))) : {B.Then(h1, Lk.Parts.types(ps, B.Then(h2, Lk.Parts.entries(ps, B.Then(h3, Lk.Parts.code(ps, ts, t0, _)))))) == m3 : B.Bs()}
      %Equal.sym(B.Bs(), B.Then(h3, Lk.Parts.code(ps, ts, t0, y0)), y1, (%Equal.sym(B.Bs(), Lk.Parts.code(ps, ts, t0, y0), t3, P.code(ps, rt, qs, l, ts, t0, y0, w)) : {B.Then(t11, _) == t6 : B.Bs()}; (%B.nats.app(Nat.add(Ob.Uleb.size(P.Total(ps)), Nb.Slots.size(Slots(ps))), P.Total(ps), Nil{}, t3) : {By.Put(10, B.Then(By.Uleb.nat(Nat.add(Ob.Uleb.size(P.Total(ps)), Nb.Slots.size(Slots(ps))), By.Uleb.nat(P.Total(ps), Nil{})), t3)) == By.Put(10, _) : B.Bs()}; {==}))) : {B.Then(h1, Lk.Parts.types(ps, B.Then(h2, Lk.Parts.entries(ps, _)))) == m3 : B.Bs()}
      %Equal.sym(B.Bs(), B.Then(h2, Lk.Parts.entries(ps, y1)), y2, (%Equal.sym(B.Bs(), Lk.Parts.entries(ps, y1), L.Up(P.Total(ps), 0n, y1), P.entries(ps, 0n, y1, c)) : {B.Then(t12, _) == t13 : B.Bs()}; (+t4 = Md.Counts(P.Total(ps), Nil{}); +t2 = L.Up(P.Total(ps), 0n, y1); +t1 = L.Up(P.Total(ps), 0n, Nil{}); +t3 = Lk.Head.table(P.Total(ps), a, Sd.Name.len(t1)); +h = t3; +es = t4; %K.heads.eq(Word(8n), Md.Module.table(P.Total(ps), a, 1n+a, Sd.Name.len(t4), List.append(&2, Word(8n), t4, y1)), Md.Module.tables(P.Total(ps), a, 1n+a, y1), {==}) : {B.Then(h, t2) == _ : B.Bs()}; %{{==} : {Sd.Name.len(es) == Sd.Name.len(es) : Nat}} : {B.Then(h, t2) == Md.Module.table(P.Total(ps), a, 1n+a, _, List.append(&2, Word(8n), es, y1)) : B.Bs()}; %Equal.sym(B.Bs(), List.append(&2, Word(8n), es, y1), B.Then(es, y1), B.then.is(es, y1)) : {B.Then(h, t2) == Md.Module.table(P.Total(ps), a, 1n+a, Sd.Name.len(es), _) : B.Bs()}; %Equal.sym(B.Bs(), t4, t1, L.counts(P.Total(ps), Nil{})) : {B.Then(t3, t2) == Md.Module.table(P.Total(ps), a, 1n+a, Sd.Name.len(_), B.Then(_, y1)) : B.Bs()}; %Equal.sym(B.Bs(), B.Then(t1, y1), t2, L.up.app(P.Total(ps), 0n, Nil{}, y1)) : {B.Then(t3, t2) == Md.Module.table(P.Total(ps), a, 1n+a, Sd.Name.len(t1), _) : B.Bs()}; %K.heads.eq(Word(8n), Md.Module.table(P.Total(ps), a, 1n+a, Sd.Name.len(t1), Nil{}), h, {==}) : {B.Then(_, t2) == Md.Module.table(P.Total(ps), a, 1n+a, Sd.Name.len(t1), t2) : B.Bs()}; (+t12 = By.Uleb.nat(P.Total(ps), Nil{}); +m = Nat.add(5n, Nat.add(Ob.Uleb.size(P.Total(ps)), Sd.Name.len(t1))); +t22 = By.Put(9, By.Uleb.nat(m, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(P.Total(ps), t2)))); %B.table.is(P.Total(ps), a, 1n+a, Sd.Name.len(t1), t2) : {B.Then(Md.Module.table(P.Total(ps), a, 1n+a, Sd.Name.len(t1), Nil{}), t2) == _ : B.Bs()}; %B.table.is(P.Total(ps), a, 1n+a, Sd.Name.len(t1), Nil{}) : {B.Then(_, t2) == Md.Section(4, By.Puts([1, 112, 0], t12), Md.Section(5, Ter.Puts.nat(), Md.Section(6, Ter.content.start(), Md.Section(7, Md.Exports.content(a, 1n+a), t22)))) : B.Bs()}; B.four.app(By.Puts([1, 112, 0], t12), Ter.Puts.nat(), Ter.content.start(), Md.Exports.content(a, 1n+a), By.Put(9, By.Uleb.nat(m, By.Puts([1, 0, 65, 0, 11], t12))), t22, t2, (+x = By.Puts([1, 0, 65, 0, 11], t12); -t3 = By.Put(9, B.Then(By.Uleb.nat(m, x), t2)); (%B.nat.app(P.Total(ps), Nil{}, t2) : {t3 == By.Put(9, By.Uleb.nat(m, By.Puts([1, 0, 65, 0, 11], _))) : B.Bs()}; %B.puts.app([1, 0, 65, 0, 11], t12, t2) : {t3 == By.Put(9, By.Uleb.nat(m, _)) : B.Bs()}; %B.nat.app(m, x, t2) : {t3 == By.Put(9, _) : B.Bs()}; {==}))))))) : {B.Then(h1, Lk.Parts.types(ps, _)) == m3 : B.Bs()}
      +tz2 = t1
      +top2 = U32.to_nat(t4)
      +l0 = B.Then(h1, Lk.Parts.types(ps, y2))
      %K.heads.eq(Word(8n), Md.Module.start(top2, P.Total(ps), Sd.Name.len(tz2), List.append(&2, Word(8n), tz2, Md.Module.tables(P.Total(ps), a, 1n+a, t6))), Md.Module.bytes(top2, P.Total(ps), tz2, a, 1n+a, Nb.Slots.size(Slots(ps)), t3), {==}) : {l0 == _ : B.Bs()}
      %Equal.sym(B.Bs(), List.append(&2, Word(8n), tz2, y2), B.Then(tz2, y2), B.then.is(tz2, y2)) : {l0 == Md.Module.start(top2, P.Total(ps), Sd.Name.len(tz2), _) : B.Bs()}
      %{{==} : {Sd.Name.len(tz2) == Sd.Name.len(tz2) : Nat}} : {l0 == Md.Module.start(top2, P.Total(ps), _, B.Then(tz2, y2)) : B.Bs()}
      %Equal.sym(B.Bs(), Lk.Parts.types(ps, y2), B.Then(t1, y2), P.types(ps, y2)) : {B.Then(t10, _) == Md.Module.start(U32.to_nat(t4), P.Total(ps), Sd.Name.len(t1), B.Then(t1, y2)) : B.Bs()}
      +t2 = Md.Types.content(U32.to_nat(t4))
      +x = By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(P.Total(ps)), Sd.Name.len(t1)), By.Uleb.nat(P.Total(ps), Nil{})))
      -t12 = B.Then(By.Puts([0, 97, 115, 109, 1, 0, 0, 0], Md.Section(1, t2, x)), B.Then(t1, y2))
      %B.nats.app(Nat.add(Ob.Uleb.size(P.Total(ps)), Sd.Name.len(t1)), P.Total(ps), Nil{}, B.Then(t1, y2)) : {t12 == By.Puts([0, 97, 115, 109, 1, 0, 0, 0], Md.Section(1, t2, By.Put(3, _))) : B.Bs()}
      %B.section.app(1, t2, x, B.Then(t1, y2)) : {t12 == By.Puts([0, 97, 115, 109, 1, 0, 0, 0], _) : B.Bs()}
      B.puts.app([0, 97, 115, 109, 1, 0, 0, 0], Md.Section(1, t2, x), B.Then(t1, y2))
