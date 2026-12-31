# The host: its pieces are the module
# ===================================
#
# When the host has each head, each part and each function of a program, what it joins are
# the bytes that the linker would write at once (join).

import Base
import ../../../Targets/Wasm/shared/bytes.bend as By
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Emit/impl.bend as Em
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_bytes.bend as B
import ../../../Targets/Wasm/Link/proofs/num_slots.bend as N
import ../../../Shared/proofs/kit.bend as K
import ../spec.bend as Sp
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_nums.bend as M
import ../../../Shared/proofs/nums.bend as Nu

def Bs() -> Data:
  A.Bs()

# Bytes that follow others
# ------------------------

def uleb.eq(+x: U32, +r: Bs(), +s: Bs(), +m: Bs(), h: {B.Then(r, s) == m : Bs()}) -> {B.Then(By.Uleb(x, r), s) == By.Uleb(x, m) : Bs()}:
  %h : {B.Then(By.Uleb(x, r), s) == By.Uleb(x, _) : Bs()}
  B.uleb.app(x, r, s)

def types.app(ss: L.Slots(), +r: Bs(), +s: Bs()) -> {B.Then(Lk.Slots.types(ss, r), s) == Lk.Slots.types(ss, B.Then(r, s)) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      uleb.eq(0, Lk.Slots.types(rest, r), s, Lk.Slots.types(rest, B.Then(r, s)), types.app(rest, r, s))
    case Con{Lk.Slot.fn{+f}, +rest}:
      uleb.eq(Lk.Func.type(f), Lk.Slots.types(rest, r), s, Lk.Slots.types(rest, B.Then(r, s)), types.app(rest, r, s))

def entries.app(ss: L.Slots(), +i: U32, +r: Bs(), +s: Bs()) -> {B.Then(Lk.Slots.entries(ss, i, r), s) == Lk.Slots.entries(ss, i, B.Then(r, s)) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      uleb.eq(i, Lk.Slots.entries(rest, U32.inc(i), r), s, Lk.Slots.entries(rest, U32.inc(i), B.Then(r, s)), entries.app(rest, U32.inc(i), r, s))

# a name with its size
def name.eq(+m: Nat, +h: Nt.Home, +ds: List<&2, U32>, +r: Bs(), +s: Bs(), +t: Bs(), h0: {B.Then(r, s) == t : Bs()}) -> {B.Then(By.Uleb.nat(m, Lk.Home.name(h, ds, r)), s) == By.Uleb.nat(m, Lk.Home.name(h, ds, t)) : Bs()}:
  %h0 : {B.Then(By.Uleb.nat(m, Lk.Home.name(h, ds, r)), s) == By.Uleb.nat(m, Lk.Home.name(h, ds, _)) : Bs()}
  %B.name.app(h, ds, r, s) : {B.Then(By.Uleb.nat(m, Lk.Home.name(h, ds, r)), s) == By.Uleb.nat(m, _) : Bs()}
  B.nat.app(m, Lk.Home.name(h, ds, r), s)

def names.app(ss: L.Slots(), +i: U32, +r: Bs(), +s: Bs()) -> {B.Then(Lk.Slots.names(ss, i, r), s) == Lk.Slots.names(ss, i, B.Then(r, s)) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      names.app(rest, U32.inc(i), r, s)
    case Con{Lk.Slot.fn{Lk.Func{_, +h, _, _, +ds, +m, _, _}}, +rest}:
      +q = Lk.Slots.names(rest, U32.inc(i), r)
      +p = Lk.Slots.names(rest, U32.inc(i), B.Then(r, s))
      uleb.eq(i, By.Uleb.nat(m, Lk.Home.name(h, ds, q)), s, By.Uleb.nat(m, Lk.Home.name(h, ds, p)), name.eq(m, h, ds, q, s, p, names.app(rest, U32.inc(i), r, s)))

def short.eq(q: Maybe<&2, List<&2, U32>>, +h: Nt.Home, +ds: List<&2, U32>, +m: Nat, +r: Bs(), +s: Bs(), +t: Bs(), h0: {B.Then(r, s) == t : Bs()}) -> {B.Then(Lk.Short.name(q, h, ds, m, r), s) == Lk.Short.name(q, h, ds, m, t) : Bs()}:
  match q:
    case Some{+es}:
      +n = List.length(&2, U32, es)
      %h0 : {B.Then(By.Uleb.nat(n, Lk.Digits.put(es, r)), s) == By.Uleb.nat(n, Lk.Digits.put(es, _)) : Bs()}
      %B.digits.app(es, r, s) : {B.Then(By.Uleb.nat(n, Lk.Digits.put(es, r)), s) == By.Uleb.nat(n, _) : Bs()}
      B.nat.app(n, Lk.Digits.put(es, r), s)
    case None{}:
      name.eq(m, h, ds, r, s, t, h0)

def short.app(ss: L.Slots(), +i: U32, +ms: Hm.Homes<Lk.Member>, +r: Bs(), +s: Bs()) -> {B.Then(Lk.Slots.short(ss, i, ms, r), s) == Lk.Slots.short(ss, i, ms, B.Then(r, s)) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      short.app(rest, U32.inc(i), ms, r, s)
    case Con{Lk.Slot.fn{Lk.Func{_, +h, +u, +a, +ds, +m, _, _}}, +rest}:
      +q = Lk.Slots.short(rest, U32.inc(i), ms, r)
      +p = Lk.Slots.short(rest, U32.inc(i), ms, B.Then(r, s))
      uleb.eq(i, Lk.Short.name(Lk.Short.digits(h, u, a, ms), h, ds, m, q), s, Lk.Short.name(Lk.Short.digits(h, u, a, ms), h, ds, m, p), short.eq(Lk.Short.digits(h, u, a, ms), h, ds, m, q, s, p, short.app(rest, U32.inc(i), ms, r, s)))

def named.app(+ss: L.Slots(), +i: U32, n: Lk.Naming, +r: Bs(), +s: Bs()) -> {B.Then(Lk.Slots.named(ss, i, n, r), s) == Lk.Slots.named(ss, i, n, B.Then(r, s)) : Bs()}:
  match n:
    case Lk.Naming.full{}:
      names.app(ss, i, r, s)
    case Lk.Naming.short{+ms}:
      short.app(ss, i, ms, r, s)

def code.app(ps: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs(), +s: Bs()) -> {B.Then(Ob.Parts.bytes(ps, t, r), s) == Ob.Parts.bytes(ps, t, B.Then(r, s)) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{+b}, +rest}:
      code.app(rest, t, By.Put(b, r), s)
    case Con{Ob.Part.two{+y}, +rest}:
      code.app(rest, t, By.Put(y, By.Put(U32.shrn(y, 8n), r)), s)
    case Con{Ob.Part.three{+y}, +rest}:
      code.app(rest, t, By.Put(y, By.Put(U32.shrn(y, 8n), By.Put(U32.shrn(y, Nu.n16()), r))), s)
    case Con{Ob.Part.half{+y0, +y1, +y2, +y3}, +rest}:
      code.app(rest, t, Ob.Four(y3, Ob.Four(y2, Ob.Four(y1, Ob.Four(y0, r)))), s)
    case Con{Ob.Part.pair{+y0, +y1}, +rest}:
      code.app(rest, t, Ob.Four(y1, Ob.Four(y0, r)), s)
    case Con{Ob.Part.four{+w}, +rest}:
      code.app(rest, t, Ob.Four(w, r), s)
    case Con{Ob.Part.eight{+a, +b, +c, +d, +e, +f, +g, +h}, +rest}:
      code.app(rest, t, Ob.Four(h, Ob.Four(g, Ob.Four(f, Ob.Four(e, Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, r)))))))), s)
    case Con{Ob.Part.fn{+i, +p, +u}, +rest}:
      code.app(rest, t, Ob.Leb4(Ob.Rows.fn(i, p, u, t), r), s)
    case Con{Ob.Part.kind{+p}, +rest}:
      code.app(rest, t, Ob.Leb4(Ob.Rows.kind(p, t), r), s)
    case Con{Ob.Part.fn_low{+i, +p, +u}, +rest}:
      code.app(rest, t, Ob.Low4(Ob.Rows.fn(i, p, u, t), r), s)
    case Con{Ob.Part.kind_low{+p}, +rest}:
      code.app(rest, t, Ob.Low4(Ob.Rows.kind(p, t), r), s)
    case Con{Ob.Part.ctor{+p, +f, +lo}, +rest}:
      code.app(rest, t, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(p, t), f), lo, r), s)

def body.app(b: Ob.Body, +t: Ob.Rows, +r: Bs(), +s: Bs()) -> {B.Then(Ob.Body.bytes(b, t, r), s) == Ob.Body.bytes(b, t, B.Then(r, s)) : Bs()}:
  match b:
    case Ob.Body{_, +n, +ps}:
      %code.app(ps, t, r, s) : {B.Then(By.Uleb.nat(n, Ob.Parts.bytes(ps, t, r)), s) == By.Uleb.nat(n, _) : Bs()}
      B.nat.app(n, Ob.Parts.bytes(ps, t, r), s)

# Rows of pieces
# --------------

# the parts ps have the places n, n + 1, ..
def Places(ps: L.Parts(), +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{q, rest}:
      K.P2({A.Index(q) == N.U(n) : U32}, Places(rest, 1n+n))

# the host has the three pieces of the part q
def Part.is(+qs: A.Pieces(), +q: Lk.Part, +n: Lk.Naming) -> Data:
  K.P2({Sp.Host.at(qs, 84, A.Index(q)) == A.Row.bytes(A.Row.types{}, q, n) : Bs()}, K.P2({Sp.Host.at(qs, 88, A.Index(q)) == A.Row.bytes(A.Row.entries{}, q, n) : Bs()}, {Sp.Host.at(qs, 77, A.Index(q)) == A.Row.bytes(A.Row.names{}, q, n) : Bs()}))

def Parts.are(ps: L.Parts(), +qs: A.Pieces(), +n: Lk.Naming) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+q, rest}:
      K.P2(Part.is(qs, q, n), Parts.are(rest, qs, n))

# one piece more: x are its bytes, y those of the pieces after it
def piece(+k: U32, +i: U32, +n: Nat, +m: Nat, +qs: A.Pieces(), +r: Bs(), +x: Bs(), +y: Bs(), ei: {i == N.U(n) : U32}, e: {Sp.Host.at(qs, k, i) == x : Bs()}, h: {Sp.Host.row(m, qs, k, N.U(1n+n), r) == y : Bs()}) ->
  {Sp.Host.row(1n+m, qs, k, N.U(n), r) == B.Then(x, y) : Bs()}:
  %e : {B.Then(Sp.Host.at(qs, k, N.U(n)), Sp.Host.row(m, qs, k, N.U(1n+n), r)) == B.Then(_, y) : Bs()}
  %h : {B.Then(Sp.Host.at(qs, k, N.U(n)), Sp.Host.row(m, qs, k, N.U(1n+n), r)) == B.Then(Sp.Host.at(qs, k, i), _) : Bs()}
  %Equal.sym(U32, i, N.U(n), ei) : {B.Then(Sp.Host.at(qs, k, N.U(n)), Sp.Host.row(m, qs, k, N.U(1n+n), r)) == B.Then(Sp.Host.at(qs, k, _), Sp.Host.row(m, qs, k, N.U(1n+n), r)) : Bs()}
  {==}

def row.types(ps: L.Parts(), +n: Nat, +qs: A.Pieces(), +names: Lk.Naming, +r: Bs(), c: Places(ps, n), h: Parts.are(ps, qs, names)) -> {Sp.Host.row(List.length(&2, Lk.Part, ps), qs, 84, N.U(n), r) == Lk.Parts.types(ps, r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{+j, +i, +ss}, +rest}:
      (e, c2) = c
      (a, h2) = h
      (a1, _) = a
      +y = Lk.Parts.types(rest, r)
      Equal.trans(Bs(), Sp.Host.row(1n+List.length(&2, Lk.Part, rest), qs, 84, N.U(n), r), B.Then(Lk.Slots.types(ss, Nil{}), y), Lk.Slots.types(ss, y),
        piece(84, j, n, List.length(&2, Lk.Part, rest), qs, r, Lk.Slots.types(ss, Nil{}), y, e, a1, row.types(rest, 1n+n, qs, names, r, c2, h2)), types.app(ss, Nil{}, y))

def row.entries(ps: L.Parts(), +n: Nat, +qs: A.Pieces(), +names: Lk.Naming, +r: Bs(), c: Places(ps, n), h: Parts.are(ps, qs, names)) -> {Sp.Host.row(List.length(&2, Lk.Part, ps), qs, 88, N.U(n), r) == Lk.Parts.entries(ps, r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{+j, +i, +ss}, +rest}:
      (e, c2) = c
      (a, h2) = h
      (_, a1) = a
      (a2, _) = a1
      +y = Lk.Parts.entries(rest, r)
      Equal.trans(Bs(), Sp.Host.row(1n+List.length(&2, Lk.Part, rest), qs, 88, N.U(n), r), B.Then(Lk.Slots.entries(ss, i, Nil{}), y), Lk.Slots.entries(ss, i, y),
        piece(88, j, n, List.length(&2, Lk.Part, rest), qs, r, Lk.Slots.entries(ss, i, Nil{}), y, e, a2, row.entries(rest, 1n+n, qs, names, r, c2, h2)), entries.app(ss, i, Nil{}, y))

def row.names(ps: L.Parts(), +n: Nat, +qs: A.Pieces(), +names: Lk.Naming, +r: Bs(), c: Places(ps, n), h: Parts.are(ps, qs, names)) -> {Sp.Host.row(List.length(&2, Lk.Part, ps), qs, 77, N.U(n), r) == Lk.Parts.names(ps, names, r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{+j, +i, +ss}, +rest}:
      (e, c2) = c
      (a, h2) = h
      (_, a1) = a
      (_, a2) = a1
      +y = Lk.Parts.names(rest, names, r)
      Equal.trans(Bs(), Sp.Host.row(1n+List.length(&2, Lk.Part, rest), qs, 77, N.U(n), r), B.Then(Lk.Slots.named(ss, i, names, Nil{}), y), Lk.Slots.named(ss, i, names, y),
        piece(77, j, n, List.length(&2, Lk.Part, rest), qs, r, Lk.Slots.named(ss, i, names, Nil{}), y, e, a2, row.names(rest, 1n+n, qs, names, r, c2, h2)), named.app(ss, i, names, Nil{}, y))

# the host has the functions ns, the first of which has the number n
def Slot.bytes(+s: Nb.Slot, +rt: Ob.Obj, ps: List<&2, Nb.Part>, +l: Lk.Linked) -> Bs():
  Ob.Body.bytes(Nb.Slot.body(s), Nb.Slot.rows(s, rt, ps, l), Nil{})

def Fns.are(ns: M.Ns(), +n: Nat, +qs: A.Pieces(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{+s, rest}:
      K.P2({Sp.Host.at(qs, 70, N.U(n)) == Slot.bytes(s, rt, ps, l) : Bs()}, Fns.are(rest, 1n+n, qs, rt, ps, l))

def row.code(ns: M.Ns(), +n: Nat, +qs: A.Pieces(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +r: Bs(), h: Fns.are(ns, n, qs, rt, ps, l)) -> {Sp.Host.row(List.length(&2, Nb.Slot, ns), qs, 70, N.U(n), r) == Nb.Slots.code(ns, rt, ps, l, r) : Bs()}:
  match ns:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (a, h2) = h
      +y = Nb.Slots.code(rest, rt, ps, l, r)
      Equal.trans(Bs(), Sp.Host.row(1n+List.length(&2, Nb.Slot, rest), qs, 70, N.U(n), r), B.Then(Slot.bytes(s, rt, ps, l), y), Ob.Body.bytes(Nb.Slot.body(s), Nb.Slot.rows(s, rt, ps, l), y),
        piece(70, N.U(n), n, List.length(&2, Nb.Slot, rest), qs, r, Slot.bytes(s, rt, ps, l), y, {==}, a, row.code(rest, 1n+n, qs, rt, ps, l, r, h2)), body.app(Nb.Slot.body(s), Nb.Slot.rows(s, rt, ps, l), Nil{}, y))

# The module
# ----------

def Head(h: A.Head, t: Lk.Total, +n: Nat, +a: Nat, +k: Nat) -> Bs():
  match h t:
    case A.Head.start{} Lk.Total{Lk.Sum{_, tz, _, _, top, _, _}, _}:
      Lk.Head.start(top, n, tz)
    case A.Head.table{} Lk.Total{Lk.Sum{_, _, es, _, _, _, _}, _}:
      Lk.Head.table(n, a, es)
    case A.Head.code{} Lk.Total{Lk.Sum{size, _, _, _, _, _, _}, _}:
      Lk.Head.code(n, size)
    case A.Head.names{} Lk.Total{_, z}:
      Lk.Head.names(k, z)

def Head.is(+qs: A.Pieces(), +h: A.Head, +t: Lk.Total, +n: Nat, +a: Nat, +k: Nat) -> Data:
  {Sp.Host.at(qs, A.Head.kind(h), 0) == Head(h, t, n, a, k) : Bs()}

def one.row(+qs: A.Pieces(), +k: U32, +x: Bs(), +r: Bs(), +y: Bs(), e: {Sp.Host.at(qs, k, 0) == x : Bs()}, h: {r == y : Bs()}) -> {Sp.Host.row(1n, qs, k, 0, r) == B.Then(x, y) : Bs()}:
  %e : {B.Then(Sp.Host.at(qs, k, 0), r) == B.Then(_, y) : Bs()}
  %h : {B.Then(Sp.Host.at(qs, k, 0), r) == B.Then(Sp.Host.at(qs, k, 0), _) : Bs()}
  {==}

def all.row(+qs: A.Pieces(), +k: U32, +m: Nat, +p: Nat, +r: Bs(), +y: Bs(), +z: Bs(), e: {m == p : Nat}, h: {r == y : Bs()}, g: {Sp.Host.row(p, qs, k, 0, y) == z : Bs()}) -> {Sp.Host.row(m, qs, k, 0, r) == z : Bs()}:
  %Equal.sym(Nat, m, p, e) : {Sp.Host.row(_, qs, k, 0, r) == z : Bs()}
  %Equal.sym(Bs(), r, y, h) : {Sp.Host.row(p, qs, k, 0, _) == z : Bs()}
  g

# x1 to x4: the bytes of the heads. Their normal form is very long, so here they are variables
def join.of(+qs: A.Pieces(), +x1: Bs(), +x2: Bs(), +x3: Bs(), +x4: Bs(), +ps: L.Parts(), +ns: M.Ns(), +names: Lk.Naming, +ts: Hm.Homes<Ob.Rows>, +t0: Ob.Rows, +rt: Ob.Obj, +hs: List<&2, Nb.Part>, +l: Lk.Linked,
  cn: {U32.to_nat(Sp.Host.count(qs, 78)) == List.length(&2, Nb.Slot, ns) : Nat}, +cp: {U32.to_nat(Sp.Host.count(qs, 80)) == List.length(&2, Lk.Part, ps) : Nat},
  h1: {Sp.Host.at(qs, 65, 0) == x1 : Bs()}, h2: {Sp.Host.at(qs, 69, 0) == x2 : Bs()}, h3: {Sp.Host.at(qs, 67, 0) == x3 : Bs()}, h4: {Sp.Host.at(qs, 72, 0) == x4 : Bs()},
  +pl: Places(ps, 0n), +pa: Parts.are(ps, qs, names), fa: Fns.are(ns, 0n, qs, rt, hs, l), ec: @+r: Bs() -> {Lk.Parts.code(ps, ts, t0, r) == Nb.Slots.code(ns, rt, hs, l, r) : Bs()}) ->
  {Sp.Host.join(qs) == B.Then(x1, Lk.Parts.types(ps, B.Then(x2, Lk.Parts.entries(ps, B.Then(x3, Lk.Parts.code(ps, ts, t0, B.Then(x4, Lk.Parts.names(ps, names, Nil{})))))))) : Bs()}:
  +m = U32.to_nat(Sp.Host.count(qs, 78))
  +p = U32.to_nat(Sp.Host.count(qs, 80))
  +q = List.length(&2, Lk.Part, ps)
  +r8 = Sp.Host.row(p, qs, 77, 0, Nil{})
  +n8 = Lk.Parts.names(ps, names, Nil{})
  +r7 = Sp.Host.row(1n, qs, 72, 0, r8)
  +n7 = B.Then(x4, n8)
  +r6 = Sp.Host.row(m, qs, 70, 0, r7)
  +n6 = Lk.Parts.code(ps, ts, t0, n7)
  +r5 = Sp.Host.row(1n, qs, 67, 0, r6)
  +n5 = B.Then(x3, n6)
  +r4 = Sp.Host.row(p, qs, 88, 0, r5)
  +n4 = Lk.Parts.entries(ps, n5)
  +r3 = Sp.Host.row(1n, qs, 69, 0, r4)
  +n3 = B.Then(x2, n4)
  +r2 = Sp.Host.row(p, qs, 84, 0, r3)
  +n2 = Lk.Parts.types(ps, n3)
  one.row(qs, 65, x1, r2, n2, h1, all.row(qs, 84, p, q, r3, n3, n2, cp,
    one.row(qs, 69, x2, r4, n4, h2, all.row(qs, 88, p, q, r5, n5, n4, cp,
      one.row(qs, 67, x3, r6, n6, h3, all.row(qs, 70, m, List.length(&2, Nb.Slot, ns), r7, n7, n6, cn,
        one.row(qs, 72, x4, r8, n8, h4, all.row(qs, 77, p, q, Nil{}, Nil{}, n8, cp, {==}, row.names(ps, 0n, qs, names, Nil{}, pl, pa))),
        Equal.trans(Bs(), Sp.Host.row(List.length(&2, Nb.Slot, ns), qs, 70, 0, n7), Nb.Slots.code(ns, rt, hs, l, n7), n6, row.code(ns, 0n, qs, rt, hs, l, n7, fa), Equal.sym(Bs(), n6, Nb.Slots.code(ns, rt, hs, l, n7), ec(n7))))),
      row.entries(ps, 0n, qs, names, n5, pl, pa))),
    row.types(ps, 0n, qs, names, n3, pl, pa)))

# the same text around any four heads: no head is opened
def heads.around(+x: Bs(), +y: Bs(), +c: Bs(), +d: Bs(), +ps: L.Parts(), +names: Lk.Naming, +ts: Hm.Homes<Ob.Rows>, +t0: Ob.Rows) -> {List.append(&2, Word(8n), x, Lk.Parts.types(ps, List.append(&2, Word(8n), y, Lk.Parts.entries(ps, List.append(&2, Word(8n), c, Lk.Parts.code(ps, ts, t0, List.append(&2, Word(8n), d, Lk.Parts.names(ps, names, Nil{})))))))) == B.Then(x, Lk.Parts.types(ps, B.Then(y, Lk.Parts.entries(ps, B.Then(c, Lk.Parts.code(ps, ts, t0, B.Then(d, Lk.Parts.names(ps, names, Nil{})))))))) : List<&2, Word(8n)>}:
  {==}

# the module in the words of Head. This opens the head of the table, and no other proof here does
def module.heads(t: Lk.Total, +n: Nat, +a: Nat, +k: Nat, +ps: L.Parts(), +names: Lk.Naming, +ts: Hm.Homes<Ob.Rows>, +t0: Ob.Rows) ->
  {B.Then(Head(A.Head.start{}, t, n, a, k), Lk.Parts.types(ps, B.Then(Head(A.Head.table{}, t, n, a, k), Lk.Parts.entries(ps, B.Then(Head(A.Head.code{}, t, n, a, k), Lk.Parts.code(ps, ts, t0, B.Then(Head(A.Head.names{}, t, n, a, k), Lk.Parts.names(ps, names, Nil{})))))))) == Lk.Module.of(t, n, a, k, ps, names, ts, t0) : List<&2, Word(8n)>}:
  match t:
    case Lk.Total{Lk.Sum{+s0, +s1, +s2, +s3, +s4, +s5, +s6}, +z}:
      %K.heads.eq(Word(8n), Lk.Head.start(s4, n, s1), Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), {==}) : {B.Then(_, Lk.Parts.types(ps, B.Then(Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), Lk.Parts.entries(ps, B.Then(Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), Lk.Parts.code(ps, ts, t0, B.Then(Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), Lk.Parts.names(ps, names, Nil{})))))))) == Lk.Module.of(Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k, ps, names, ts, t0) : List<&2, Word(8n)>}
      %K.heads.eq(Word(8n), Lk.Head.table(n, a, s2), Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), {==}) : {B.Then(Lk.Head.start(s4, n, s1), Lk.Parts.types(ps, B.Then(_, Lk.Parts.entries(ps, B.Then(Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), Lk.Parts.code(ps, ts, t0, B.Then(Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), Lk.Parts.names(ps, names, Nil{})))))))) == Lk.Module.of(Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k, ps, names, ts, t0) : List<&2, Word(8n)>}
      %K.heads.eq(Word(8n), Lk.Head.code(n, s0), Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), {==}) : {B.Then(Lk.Head.start(s4, n, s1), Lk.Parts.types(ps, B.Then(Lk.Head.table(n, a, s2), Lk.Parts.entries(ps, B.Then(_, Lk.Parts.code(ps, ts, t0, B.Then(Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), Lk.Parts.names(ps, names, Nil{})))))))) == Lk.Module.of(Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k, ps, names, ts, t0) : List<&2, Word(8n)>}
      %K.heads.eq(Word(8n), Lk.Head.names(k, z), Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), {==}) : {B.Then(Lk.Head.start(s4, n, s1), Lk.Parts.types(ps, B.Then(Lk.Head.table(n, a, s2), Lk.Parts.entries(ps, B.Then(Lk.Head.code(n, s0), Lk.Parts.code(ps, ts, t0, B.Then(_, Lk.Parts.names(ps, names, Nil{})))))))) == Lk.Module.of(Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k, ps, names, ts, t0) : List<&2, Word(8n)>}
      %heads.around(Lk.Head.start(s4, n, s1), Lk.Head.table(n, a, s2), Lk.Head.code(n, s0), Lk.Head.names(k, z), ps, names, ts, t0) : {_ == Lk.Module.of(Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k, ps, names, ts, t0) : List<&2, Word(8n)>}
      K.heads.eq(Word(8n), List.append(&2, Word(8n), Lk.Head.start(s4, n, s1), Lk.Parts.types(ps, List.append(&2, Word(8n), Lk.Head.table(n, a, s2), Lk.Parts.entries(ps, List.append(&2, Word(8n), Lk.Head.code(n, s0), Lk.Parts.code(ps, ts, t0, List.append(&2, Word(8n), Lk.Head.names(k, z), Lk.Parts.names(ps, names, Nil{})))))))), Lk.Module.of(Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k, ps, names, ts, t0), {==})

def head.is(+qs: A.Pieces(), +h: A.Head, +j: U32, +x: Bs(), e: {A.Head.kind(h) == j : U32}, g: {Sp.Host.at(qs, A.Head.kind(h), 0) == x : Bs()}) -> {Sp.Host.at(qs, j, 0) == x : Bs()}:
  %e : {Sp.Host.at(qs, _, 0) == x : Bs()}
  g

# FACT: a host that has all pieces of a program has its module. ps: its parts; ns: its slots
def join(+qs: A.Pieces(), +t: Lk.Total, +n: Nat, +a: Nat, +k: Nat, +ps: L.Parts(), +ns: M.Ns(), +names: Lk.Naming, +ts: Hm.Homes<Ob.Rows>, +t0: Ob.Rows, +rt: Ob.Obj, +hs: List<&2, Nb.Part>, +l: Lk.Linked,
  cn: {U32.to_nat(Sp.Host.count(qs, 78)) == List.length(&2, Nb.Slot, ns) : Nat}, +cp: {U32.to_nat(Sp.Host.count(qs, 80)) == List.length(&2, Lk.Part, ps) : Nat},
  h1: Head.is(qs, A.Head.start{}, t, n, a, k), h2: Head.is(qs, A.Head.table{}, t, n, a, k), h3: Head.is(qs, A.Head.code{}, t, n, a, k), h4: Head.is(qs, A.Head.names{}, t, n, a, k),
  +pl: Places(ps, 0n), +pa: Parts.are(ps, qs, names), fa: Fns.are(ns, 0n, qs, rt, hs, l), ec: @+r: Bs() -> {Lk.Parts.code(ps, ts, t0, r) == Nb.Slots.code(ns, rt, hs, l, r) : Bs()}) ->
  {Sp.Host.join(qs) == Lk.Module.of(t, n, a, k, ps, names, ts, t0) : Bs()}:
  %module.heads(t, n, a, k, ps, names, ts, t0) : {Sp.Host.join(qs) == _ : Bs()}
  join.of(qs, Head(A.Head.start{}, t, n, a, k), Head(A.Head.table{}, t, n, a, k), Head(A.Head.code{}, t, n, a, k), Head(A.Head.names{}, t, n, a, k), ps, ns, names, ts, t0, rt, hs, l, cn, cp,
    head.is(qs, A.Head.start{}, 65, Head(A.Head.start{}, t, n, a, k), {==}, h1), head.is(qs, A.Head.table{}, 69, Head(A.Head.table{}, t, n, a, k), {==}, h2),
    head.is(qs, A.Head.code{}, 67, Head(A.Head.code{}, t, n, a, k), {==}, h3), head.is(qs, A.Head.names{}, 72, Head(A.Head.names{}, t, n, a, k), {==}, h4), pl, pa, fa, ec)
