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
import ../../../shared/homes.bend as Hm
import ../numbers.bend as Nb
import ./num_cells.bend as C
import ./num_bytes.bend as B
import ./num_slots.bend as L
import ./num_parts.bend as P

# The section of the names
# ------------------------

def head.names(+z: Nat, +r: B.Bs(), +s: B.Bs()) -> {B.Then(Md.Names.head(z, r), s) == Md.Names.head(z, B.Then(r, s)) : B.Bs()}:
  +m = Nat.add(6n, Nat.add(Ob.Uleb.size(z), z))
  +x = By.Puts([4, 110, 97, 109, 101, 1], By.Uleb.nat(z, r))
  +y = By.Puts([4, 110, 97, 109, 101, 1], By.Uleb.nat(z, B.Then(r, s)))
  Equal.cong(B.Bs(), B.Bs(), l => By.Put(0, l), B.Then(By.Uleb.nat(m, x), s), By.Uleb.nat(m, y), Equal.trans(B.Bs(), B.Then(By.Uleb.nat(m, x), s), By.Uleb.nat(m, B.Then(x, s)), By.Uleb.nat(m, y), B.nat.app(m, x, s),
    Equal.cong(B.Bs(), B.Bs(), l => By.Uleb.nat(m, l), B.Then(x, s), y, Equal.trans(B.Bs(), B.Then(x, s), By.Puts([4, 110, 97, 109, 101, 1], B.Then(By.Uleb.nat(z, r), s)), y, B.puts.app([4, 110, 97, 109, 101, 1], By.Uleb.nat(z, r), s),
      Equal.cong(B.Bs(), B.Bs(), l => By.Puts([4, 110, 97, 109, 101, 1], l), B.Then(By.Uleb.nat(z, r), s), By.Uleb.nat(z, B.Then(r, s)), B.nat.app(z, r, s))))))

# ns: the names of the k functions
def section.names(+k: Nat, +ns: B.Bs()) -> {B.Then(Lk.Head.names(k, B.Size(ns)), ns) == Md.Names.section(By.Uleb.nat(k, ns)) : B.Bs()}:
  +z = Nat.add(Lk.Uleb.room(L.U(k)), B.Size(ns))
  %Equal.sym(Nat, B.Size(By.Uleb.nat(k, ns)), z, B.uleb.size(L.U(k), ns)) : {B.Then(Md.Names.head(z, By.Uleb.nat(k, Nil{})), ns) == Md.Names.head(_, By.Uleb.nat(k, ns)) : B.Bs()}
  Equal.trans(B.Bs(), B.Then(Md.Names.head(z, By.Uleb.nat(k, Nil{})), ns), Md.Names.head(z, B.Then(By.Uleb.nat(k, Nil{}), ns)), Md.Names.head(z, By.Uleb.nat(k, ns)), head.names(z, By.Uleb.nat(k, Nil{}), ns),
    Equal.cong(B.Bs(), B.Bs(), l => Md.Names.head(z, l), B.Then(By.Uleb.nat(k, Nil{}), ns), By.Uleb.nat(k, ns), B.nat.app(k, Nil{}, ns)))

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

def Types(s: Lk.Sum) -> Nat:
  match s:
    case Lk.Sum{_, t, _, _, _, _, _}:
      t

def Entries(s: Lk.Sum) -> Nat:
  match s:
    case Lk.Sum{_, _, e, _, _, _, _}:
      e

def Top(s: Lk.Sum) -> U32:
  match s:
    case Lk.Sum{_, _, _, _, p, _, _}:
      p

# The module
# ----------

def Slots(ps: P.Ps()) -> L.Ns():
  Nb.Parts.slots(ps)

# x: the names of the parts ps
def e.names(+ps: P.Ps(), +names: Lk.Naming, +x: B.Bs(), ex: {Lk.Parts.names(ps, names, Nil{}) == x : B.Bs()}) -> {B.Then(Lk.Head.names(P.Fill(ps), B.Size(x)), Lk.Parts.names(ps, names, Nil{})) == Md.Names.section(By.Uleb.nat(P.Fill(ps), x)) : B.Bs()}:
  %Equal.sym(B.Bs(), Lk.Parts.names(ps, names, Nil{}), x, ex) : {B.Then(Lk.Head.names(P.Fill(ps), B.Size(x)), _) == Md.Names.section(By.Uleb.nat(P.Fill(ps), x)) : B.Bs()}
  section.names(P.Fill(ps), x)

def e.code(+ps: P.Ps(), +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +ts: Hm.Homes<Ob.Rows>, +t0: Ob.Rows, +y: B.Bs(), w: P.Each(ps, ss => C.Slots.All(ss, f => L.Rows(rt, qs, l, ts, t0, f)))) ->
  {B.Then(Lk.Head.code(P.Total(ps), Nb.Slots.size(Slots(ps))), Lk.Parts.code(ps, ts, t0, y)) == Md.Module.code(P.Total(ps), Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y)) : B.Bs()}:
  %Equal.sym(B.Bs(), Lk.Parts.code(ps, ts, t0, y), Nb.Slots.code(Slots(ps), rt, qs, l, y), P.code(ps, rt, qs, l, ts, t0, y, w)) :
    {B.Then(Lk.Head.code(P.Total(ps), Nb.Slots.size(Slots(ps))), _) == Md.Module.code(P.Total(ps), Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y)) : B.Bs()}
  B.code.app(P.Total(ps), Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y))

def e.table(+ps: P.Ps(), +a: Nat, +y: B.Bs(), c: P.Chain(ps, 0n)) -> {B.Then(Lk.Head.table(P.Total(ps), a, B.Size(L.Up(P.Total(ps), 0n, Nil{}))), Lk.Parts.entries(ps, y)) == Md.Module.tables(P.Total(ps), a, 1n+a, y) : B.Bs()}:
  %Equal.sym(B.Bs(), Lk.Parts.entries(ps, y), L.Up(P.Total(ps), 0n, y), P.entries(ps, 0n, y, c)) : {B.Then(Lk.Head.table(P.Total(ps), a, B.Size(L.Up(P.Total(ps), 0n, Nil{}))), _) == Md.Module.tables(P.Total(ps), a, 1n+a, y) : B.Bs()}
  tables(P.Total(ps), a, y)

def e.start(+ps: P.Ps(), +y: B.Bs()) -> {B.Then(Lk.Head.start(Nb.Slots.top(Slots(ps), 0), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps)))), Lk.Parts.types(ps, y)) ==
    Md.Module.start(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps))), B.Then(Nb.Slots.types(Slots(ps)), y)) : B.Bs()}:
  %Equal.sym(B.Bs(), Lk.Parts.types(ps, y), B.Then(Nb.Slots.types(Slots(ps)), y), P.types(ps, y)) : {B.Then(Lk.Head.start(Nb.Slots.top(Slots(ps), 0), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps)))), _) ==
      Md.Module.start(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps))), B.Then(Nb.Slots.types(Slots(ps)), y)) : B.Bs()}
  B.start.app(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps))), B.Then(Nb.Slots.types(Slots(ps)), y))

# with the right sizes
def parts(+ps: P.Ps(), +a: Nat, +names: Lk.Naming, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +ts: Hm.Homes<Ob.Rows>, +t0: Ob.Rows, +x: B.Bs(), +c: P.Chain(ps, 0n), w: P.Each(ps, ss => C.Slots.All(ss, f => L.Rows(rt, qs, l, ts, t0, f))), ex: {Lk.Parts.names(ps, names, Nil{}) == x : B.Bs()}) ->
  {B.Then(Lk.Head.start(Nb.Slots.top(Slots(ps), 0), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps)))), Lk.Parts.types(ps,
      B.Then(Lk.Head.table(P.Total(ps), a, B.Size(L.Up(P.Total(ps), 0n, Nil{}))), Lk.Parts.entries(ps,
        B.Then(Lk.Head.code(P.Total(ps), Nb.Slots.size(Slots(ps))), Lk.Parts.code(ps, ts, t0,
          B.Then(Lk.Head.names(P.Fill(ps), B.Size(x)), Lk.Parts.names(ps, names, Nil{})))))))) ==
    Md.Module.bytes(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), Nb.Slots.types(Slots(ps)), a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, Md.Names.section(By.Uleb.nat(P.Fill(ps), x)))) : B.Bs()}:
  +h1 = Lk.Head.start(Nb.Slots.top(Slots(ps), 0), P.Total(ps), B.Size(Nb.Slots.types(Slots(ps))))
  +h2 = Lk.Head.table(P.Total(ps), a, B.Size(L.Up(P.Total(ps), 0n, Nil{})))
  +h3 = Lk.Head.code(P.Total(ps), Nb.Slots.size(Slots(ps)))
  +y0 = Md.Names.section(By.Uleb.nat(P.Fill(ps), x))
  +y1 = Md.Module.code(P.Total(ps), Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y0))
  +y2 = Md.Module.tables(P.Total(ps), a, 1n+a, y1)
  +x0 = B.Then(Lk.Head.names(P.Fill(ps), B.Size(x)), Lk.Parts.names(ps, names, Nil{}))
  +m = Md.Module.bytes(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), Nb.Slots.types(Slots(ps)), a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y0))
  %Equal.sym(B.Bs(), x0, y0, e.names(ps, names, x, ex)) : {B.Then(h1, Lk.Parts.types(ps, B.Then(h2, Lk.Parts.entries(ps, B.Then(h3, Lk.Parts.code(ps, ts, t0, _)))))) == m : B.Bs()}
  %Equal.sym(B.Bs(), B.Then(h3, Lk.Parts.code(ps, ts, t0, y0)), y1, e.code(ps, rt, qs, l, ts, t0, y0, w)) : {B.Then(h1, Lk.Parts.types(ps, B.Then(h2, Lk.Parts.entries(ps, _)))) == m : B.Bs()}
  %Equal.sym(B.Bs(), B.Then(h2, Lk.Parts.entries(ps, y1)), y2, e.table(ps, a, y1, c)) : {B.Then(h1, Lk.Parts.types(ps, _)) == m : B.Bs()}
  +tz = Nb.Slots.types(Slots(ps))
  +top = U32.to_nat(Nb.Slots.top(Slots(ps), 0))
  +l0 = B.Then(h1, Lk.Parts.types(ps, y2))
  %B.bytes.is(top, P.Total(ps), tz, a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, y0)) : {l0 == _ : B.Bs()}
  %Equal.sym(B.Bs(), List.append(&2, Word(8n), tz, y2), B.Then(tz, y2), B.then.is(tz, y2)) : {l0 == Md.Module.start(top, P.Total(ps), Md.Bytes.size(tz), _) : B.Bs()}
  %{{==} : {B.Size(tz) == Md.Bytes.size(tz) : Nat}} : {l0 == Md.Module.start(top, P.Total(ps), _, B.Then(tz, y2)) : B.Bs()}
  e.start(ps, y2)

def byte.list(-a: B.Bs(), -b: B.Bs(), h: {a == b : List<&2, Word(8n)>}) -> {a == b : B.Bs()}:
  h

# Module.of, unfolded once
def of.is(+size: Nat, +tz: Nat, +es: Nat, +m0: U32, +top: U32, +x0: U32, +o0: Nat, +z: Nat, +n: Nat, +a: Nat, +k: Nat, +ps: P.Ps(), +names: Lk.Naming, +ts: Hm.Homes<Ob.Rows>, +t0: Ob.Rows) ->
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
  byte.list(List.append(&2, Word(8n), Lk.Head.start(top, n, tz), y4), m, K.heads.eq(Word(8n), List.append(&2, Word(8n), Lk.Head.start(top, n, tz), y4), m, {==}))

def Names(t: Lk.Total) -> Nat:
  match t:
    case Lk.Total{_, z}:
      z

# FACT: with the right sizes, the linker's bytes are the module of its functions
def of(t: Lk.Total, +n: Nat, +k: Nat, +ps: P.Ps(), +a: Nat, +names: Lk.Naming, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, +ts: Hm.Homes<Ob.Rows>, +t0: Ob.Rows, +x: B.Bs(), +c: P.Chain(ps, 0n), w: P.Each(ps, ss => C.Slots.All(ss, f => L.Rows(rt, qs, l, ts, t0, f))),
  ex: {Lk.Parts.names(ps, names, Nil{}) == x : B.Bs()}, +hs: {P.Core(Lk.Total.sum(t)) == P.Sizes(Slots(ps), P.Total(ps), 0n) : Lk.Sum}, hn: {n == P.Total(ps) : Nat}, hk: {k == P.Fill(ps) : Nat}, hz: {Names(t) == B.Size(x) : Nat}) ->
  {Lk.Module.of(t, n, a, k, ps, names, ts, t0) ==
    Md.Module.bytes(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), Nb.Slots.types(Slots(ps)), a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, Md.Names.section(By.Uleb.nat(P.Fill(ps), x)))) : B.Bs()}:
  match t:
    case Lk.Total{Lk.Sum{+size, +tz, +es, +m0, +top, +x0, +o0}, +z}:
      +m = Md.Module.bytes(U32.to_nat(Nb.Slots.top(Slots(ps), 0)), P.Total(ps), Nb.Slots.types(Slots(ps)), a, 1n+a, Nb.Slots.size(Slots(ps)), Nb.Slots.code(Slots(ps), rt, qs, l, Md.Names.section(By.Uleb.nat(P.Fill(ps), x))))
      +cs = {Lk.Sum{size, tz, es, 0, top, 0, 0n} : Lk.Sum}
      +ss = P.Sizes(Slots(ps), P.Total(ps), 0n)
      %Equal.sym(Nat, n, P.Total(ps), hn) : {Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, x0, o0}, z}, _, a, k, ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, k, P.Fill(ps), hk) : {Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, x0, o0}, z}, P.Total(ps), a, _, ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, z, B.Size(x), hz) : {Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, x0, o0}, _}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, size, Nb.Slots.size(Slots(ps)), Equal.cong(Lk.Sum, Nat, s => Size(s), cs, ss, hs)) : {Lk.Module.of(Lk.Total{Lk.Sum{_, tz, es, m0, top, x0, o0}, B.Size(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, tz, B.Size(Nb.Slots.types(Slots(ps))), Equal.cong(Lk.Sum, Nat, s => Types(s), cs, ss, hs)) : {Lk.Module.of(Lk.Total{Lk.Sum{Nb.Slots.size(Slots(ps)), _, es, m0, top, x0, o0}, B.Size(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(Nat, es, B.Size(L.Up(P.Total(ps), 0n, Nil{})), Equal.cong(Lk.Sum, Nat, s => Entries(s), cs, ss, hs)) :
        {Lk.Module.of(Lk.Total{Lk.Sum{Nb.Slots.size(Slots(ps)), B.Size(Nb.Slots.types(Slots(ps))), _, m0, top, x0, o0}, B.Size(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %Equal.sym(U32, top, Nb.Slots.top(Slots(ps), 0), Equal.cong(Lk.Sum, U32, s => Top(s), cs, ss, hs)) :
        {Lk.Module.of(Lk.Total{Lk.Sum{Nb.Slots.size(Slots(ps)), B.Size(Nb.Slots.types(Slots(ps))), B.Size(L.Up(P.Total(ps), 0n, Nil{})), m0, _, x0, o0}, B.Size(x)}, P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) == m : B.Bs()}
      %of.is(Nb.Slots.size(Slots(ps)), B.Size(Nb.Slots.types(Slots(ps))), B.Size(L.Up(P.Total(ps), 0n, Nil{})), m0, Nb.Slots.top(Slots(ps), 0), x0, o0, B.Size(x), P.Total(ps), a, P.Fill(ps), ps, names, ts, t0) : {_ == m : B.Bs()}
      parts(ps, a, names, rt, qs, l, ts, t0, x, c, w, ex)
