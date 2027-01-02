# The host: parts that are alike
# ==============================
#
# The linker does not send a part that has the same functions at its numbers. Then its three
# pieces are the same (alike.row). For the names this needs that both programs name their
# functions in full, or that the part has functions of the runtime only (Names).

import Base
import ../../../Compiler/Wasm/shared/bytes.bend as By
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_func.bend as F
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_cells.bend as C
import ../../../Compiler/Wasm/Link/proofs/num_slots.bend as N
import ../../../Shared/proofs/kit.bend as K
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_sent.bend as S
import ../../../Shared/proofs/numop.bend as Q

def Bs() -> Data:
  A.Bs()

def same.cmp(+f: Lk.Func, +g: Lk.Func, h: K.Yes(Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g}))) -> {Lk.Func.cmp(f, g) == EQ{} : Cmp}:
  F.eq.cmp(f, g, K.and.l(Lk.Func.same(f, g), U32.is_eq(Lk.Func.type(f), Lk.Func.type(g)), h))

def types(ss: L.Slots(), ts: L.Slots(), +h: K.Yes(Lk.Slots.are_same(ss, ts))) -> {Lk.Slots.types(ss, Nil{}) == Lk.Slots.types(ts, Nil{}) : Bs()}:
  match ss ts:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({ss == Lk.Slots.types(ts, ss) : Bs()}, h)
    case Con{_, _} Nil{}:
      K.ff({Lk.Slots.types(ss, ts) == ts : Bs()}, h)
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.free{}, +more}:
      %types(rest, more, h) : {By.Uleb(0, Lk.Slots.types(rest, Nil{})) == By.Uleb(0, _) : Bs()}
      {==}
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.fn{+g}, +more}:
      K.ff({By.Uleb(0, Lk.Slots.types(rest, Nil{})) == By.Uleb(Lk.Func.type(g), Lk.Slots.types(more, Nil{})) : Bs()}, h)
    case Con{Lk.Slot.fn{+f}, +rest} Con{Lk.Slot.free{}, +more}:
      K.ff({By.Uleb(Lk.Func.type(f), Lk.Slots.types(rest, Nil{})) == By.Uleb(0, Lk.Slots.types(more, Nil{})) : Bs()}, h)
    case Con{Lk.Slot.fn{+f}, +rest} Con{Lk.Slot.fn{+g}, +more}:
      +t2 = Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g})
      +t1 = Lk.Func.type(f)
      -t3 = By.Uleb(t1, Lk.Slots.types(rest, Nil{}))
      %Q.eq.of(t1, Lk.Func.type(g), K.and.r(Lk.Func.same(f, g), U32.is_eq(t1, Lk.Func.type(g)), K.and.l(t2, Lk.Slots.are_same(rest, more), h))) : {t3 == By.Uleb(_, Lk.Slots.types(more, Nil{})) : Bs()}
      %types(rest, more, K.and.r(t2, Lk.Slots.are_same(rest, more), h)) : {t3 == By.Uleb(t1, _) : Bs()}
      {==}

def entries(ss: L.Slots(), ts: L.Slots(), +i: U32, +h: K.Yes(Lk.Slots.are_same(ss, ts))) -> {Lk.Slots.entries(ss, i, Nil{}) == Lk.Slots.entries(ts, i, Nil{}) : Bs()}:
  match ss ts:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({ss == Lk.Slots.entries(ts, i, ss) : Bs()}, h)
    case Con{_, _} Nil{}:
      K.ff({Lk.Slots.entries(ss, i, ts) == ts : Bs()}, h)
    case Con{+s, +rest} Con{+t, +more}:
      %entries(rest, more, U32.inc(i), K.and.r(Lk.Slot.is_same(s, t), Lk.Slots.are_same(rest, more), h)) : {By.Uleb(i, Lk.Slots.entries(rest, U32.inc(i), Nil{})) == By.Uleb(i, _) : Bs()}
      {==}

# Names
# -----

# the number i and the name of the function f, then r
def Named(f: Lk.Func, i: U32, r: Bs()) -> Bs():
  match f:
    case Lk.Func{_, h, _, _, ds, m, _, _}:
      By.Uleb(i, By.Uleb.nat(m, Lk.Home.name(h, ds, r)))

def names.fn(f: Lk.Func, -rest: L.Slots(), +i: U32) -> {Lk.Slots.names(Con{Lk.Slot.fn{f}, rest}, i, Nil{}) == Named(f, i, Lk.Slots.names(rest, U32.inc(i), Nil{})) : Bs()}:
  match f:
    case Lk.Func{_, _, _, _, _, _, _, _}:
      {==}

def names(ss: L.Slots(), ts: L.Slots(), +i: U32, +h: K.Yes(Lk.Slots.are_same(ss, ts)), o: N.Owned(ss), p: N.Owned(ts)) -> {Lk.Slots.names(ss, i, Nil{}) == Lk.Slots.names(ts, i, Nil{}) : Bs()}:
  match ss ts:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({ss == Lk.Slots.names(ts, i, ss) : Bs()}, h)
    case Con{_, _} Nil{}:
      K.ff({Lk.Slots.names(ss, i, ts) == ts : Bs()}, h)
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.free{}, +more}:
      (_, o2) = o
      (_, p2) = p
      names(rest, more, U32.inc(i), h, o2, p2)
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.fn{_}, _}:
      K.ff({Lk.Slots.names(rest, U32.inc(i), Nil{}) == Lk.Slots.names(ts, i, Nil{}) : Bs()}, h)
    case Con{Lk.Slot.fn{_}, _} Con{Lk.Slot.free{}, +more}:
      K.ff({Lk.Slots.names(ss, i, Nil{}) == Lk.Slots.names(more, U32.inc(i), Nil{}) : Bs()}, h)
    case Con{Lk.Slot.fn{+f}, +rest} Con{Lk.Slot.fn{+g}, +more}:
      (o1, o2) = o
      (p1, p2) = p
      +t3 = Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g})
      -t2 = Lk.Slots.names(Con{Lk.Slot.fn{g}, more}, i, Nil{})
      +t1 = Lk.Slots.names(rest, U32.inc(i), Nil{})
      %Equal.sym(Bs(), Lk.Slots.names(Con{Lk.Slot.fn{f}, rest}, i, Nil{}), Named(f, i, t1), names.fn(f, rest, i)) : {_ == t2 : Bs()}
      %Equal.sym(Bs(), t2, Named(g, i, Lk.Slots.names(more, U32.inc(i), Nil{})), names.fn(g, more, i)) : {Named(f, i, t1) == _ : Bs()}
      %names(rest, more, U32.inc(i), K.and.r(t3, Lk.Slots.are_same(rest, more), h), o2, p2) : {Named(f, i, t1) == Named(g, i, _) : Bs()}
      -t12 = F.Fn(F.H(f), F.U(f), F.B(f))
      %Equal.sym(Lk.Func, f, t12, F.own.eq(f, o1)) : {Named(_, i, t1) == Named(g, i, t1) : Bs()}
      %Equal.sym(Lk.Func, g, F.Fn(F.H(g), F.U(g), F.B(g)), F.own.eq(g, p1)) : {Named(t12, i, t1) == Named(_, i, t1) : Bs()}
      %F.same.h(f, g, same.cmp(f, g, K.and.l(t3, Lk.Slots.are_same(rest, more), h))) : {Named(t12, i, t1) == Named(F.Fn(_, F.U(g), F.B(g)), i, t1) : Bs()}
      %F.same.u(f, g, same.cmp(f, g, K.and.l(t3, Lk.Slots.are_same(rest, more), h))) : {Named(t12, i, t1) == Named(F.Fn(F.H(f), _, F.B(g)), i, t1) : Bs()}
      {==}

# all functions are the runtime's
def Rts(ss: L.Slots()) -> Data:
  C.Slots.All(ss, f => {F.H(f) == Nt.Home.rt{} : Nt.Home})

def rt.digits(h: Nt.Home, u: Nat, -a: U32, -ms: Lk.Homes<Lk.Member>, e: {h == Nt.Home.rt{} : Nt.Home}) -> {Lk.Short.digits(h, u, a, ms) == None{} : Maybe<&2, List<&2, U32>>}:
  match h u:
    case Nt.Home.rt{} _:
      {==}
    case Nt.Home.def{_, _} 0n:
      {==}
    case Nt.Home.def{+s, +k} 1n++v:
      K.ff({Lk.Short.digits(h, 1n+v, a, ms) == None{} : Maybe<&2, List<&2, U32>>}, Equal.sym(Bool, True{}, False{}, (%e : {E.Def.is(h) == E.Def.is(_) : Bool}; {==})))

# FACT: these have their full names in both styles
def rt.short(ss: L.Slots(), +i: U32, +ms: Lk.Homes<Lk.Member>, a: Rts(ss)) -> {Lk.Slots.short(ss, i, ms, Nil{}) == Lk.Slots.names(ss, i, Nil{}) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, a2) = a
      rt.short(rest, U32.inc(i), ms, a2)
    case Con{Lk.Slot.fn{Lk.Func{_, +h, +u, +y, +ds, +m, _, _}}, +rest}:
      (a1, a2) = a
      %Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Short.digits(h, u, y, ms), None{}, rt.digits(h, u, y, ms, a1)) : {By.Uleb(i, Lk.Short.name(_, h, ds, m, Lk.Slots.short(rest, U32.inc(i), ms, Nil{}))) == By.Uleb(i, By.Uleb.nat(m, Lk.Home.name(h, ds, Lk.Slots.names(rest, U32.inc(i), Nil{})))) : Bs()}
      Equal.cong(Bs(), Bs(), r => By.Uleb(i, By.Uleb.nat(m, Lk.Home.name(h, ds, r))), Lk.Slots.short(rest, U32.inc(i), ms, Nil{}), Lk.Slots.names(rest, U32.inc(i), Nil{}), rt.short(rest, U32.inc(i), ms, a2))

def rt.named(+ss: L.Slots(), +i: U32, n: Lk.Naming, a: Rts(ss)) -> {Lk.Slots.named(ss, i, n, Nil{}) == Lk.Slots.names(ss, i, Nil{}) : Bs()}:
  match n:
    case Lk.Naming.full{}:
      {==}
    case Lk.Naming.short{+ms}:
      rt.short(ss, i, ms, a)

def rts.same(ss: L.Slots(), ts: L.Slots(), +h: K.Yes(Lk.Slots.are_same(ss, ts)), a: Rts(ss)) -> Rts(ts):
  match ss ts:
    case _ Nil{}:
      Unit{}
    case Nil{} Con{_, _}:
      K.ff(Rts(ts), h)
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.free{}, +more}:
      (_, a2) = a
      (Unit{}, rts.same(rest, more, h, a2))
    case Con{Lk.Slot.free{}, _} Con{Lk.Slot.fn{_}, _}:
      K.ff(Rts(ts), h)
    case Con{Lk.Slot.fn{_}, _} Con{Lk.Slot.free{}, _}:
      K.ff(Rts(ts), h)
    case Con{Lk.Slot.fn{+f}, +rest} Con{Lk.Slot.fn{+g}, +more}:
      (a1, a2) = a
      +t1 = Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g})
      ((%F.same.h(f, g, same.cmp(f, g, K.and.l(t1, Lk.Slots.are_same(rest, more), h))) : {_ == Nt.Home.rt{} : Nt.Home}; a1), rts.same(rest, more, K.and.r(t1, Lk.Slots.are_same(rest, more), h), a2))

# Pieces
# ------

# why the names of p, in the style n, and those of q, in the style m, are the same
def Names(+p: Lk.Part, +q: Lk.Part, +n: Lk.Naming, +m: Lk.Naming) -> Data:
  K.P2(N.Owned(Lk.Part.slots(p)), K.P2(N.Owned(Lk.Part.slots(q)), Either<&2, &2, K.P2({n == Lk.Naming.full{} : Lk.Naming}, {m == Lk.Naming.full{} : Lk.Naming}), Rts(Lk.Part.slots(p))>))

def alike.start(-j: U32, -k: U32, -i: U32, -x: U32, -ss: L.Slots(), -ts: L.Slots(), a: S.Alike(Lk.Part{j, i, ss}, Lk.Part{k, x, ts})) -> {i == x : U32}:
  (_, w) = a
  (e, _) = w
  e

def alike.slots(-j: U32, -k: U32, -i: U32, -x: U32, -ss: L.Slots(), -ts: L.Slots(), a: S.Alike(Lk.Part{j, i, ss}, Lk.Part{k, x, ts})) -> K.Yes(Lk.Slots.are_same(ss, ts)):
  (_, w) = a
  (_, h) = w
  h

# FACT: a part that is like q has its pieces
def alike.row(r: A.Row, p: Lk.Part, q: Lk.Part, +n: Lk.Naming, +m: Lk.Naming, +a: S.Alike(p, q), y: Names(p, q, n, m)) -> {A.Row.bytes(r, p, n) == A.Row.bytes(r, q, m) : Bs()}:
  match r p q:
    case A.Row.types{} Lk.Part{+j, +i, +ss} Lk.Part{+k, +x, +ts}:
      types(ss, ts, alike.slots(j, k, i, x, ss, ts, a))
    case A.Row.entries{} Lk.Part{+j, +i, +ss} Lk.Part{+k, +x, +ts}:
      %alike.start(j, k, i, x, ss, ts, a) : {Lk.Slots.entries(ss, i, Nil{}) == Lk.Slots.entries(ts, _, Nil{}) : Bs()}
      entries(ss, ts, i, alike.slots(j, k, i, x, ss, ts, a))
    case A.Row.names{} Lk.Part{+j, +i, +ss} Lk.Part{+k, +x, +ts}:
      -t3 = Lk.Slots.named(ts, i, m, Nil{})
      +t2 = alike.slots(j, k, i, x, ss, ts, a)
      -t1 = Lk.Slots.named(ss, i, n, Nil{})
      %alike.start(j, k, i, x, ss, ts, a) : {t1 == Lk.Slots.named(ts, _, m, Nil{}) : Bs()}
      {\{Tuple: o => \{Tuple: p2 => \{Inl: \{Tuple: f => g => (%Equal.sym(Lk.Naming, n, Lk.Naming.full{}, f) : {Lk.Slots.named(ss, i, _, Nil{}) == t3 : Bs()}; %Equal.sym(Lk.Naming, m, Lk.Naming.full{}, g) : {Lk.Slots.names(ss, i, Nil{}) == Lk.Slots.named(ts, i, _, Nil{}) : Bs()}; names(ss, ts, i, t2, o, p2)); \{}}; \{Inr: +a2 => (%Equal.sym(Bs(), t3, Lk.Slots.names(ts, i, Nil{}), rt.named(ts, i, m, rts.same(ss, ts, t2, a2))) : {t1 == _ : Bs()}; %names(ss, ts, i, t2, o, p2) : {t1 == _ : Bs()}; rt.named(ss, i, n, a2)); \{}}}; \{}}; \{}} : @y2: Names(Lk.Part{j, i, ss}, Lk.Part{j, i, ts}, n, m) -> {t1 == t3 : Bs()}}(y)

def alike.index(p: Lk.Part, q: Lk.Part, a: S.Alike(p, q)) -> {A.Index(p) == A.Index(q) : U32}:
  match p q:
    case Lk.Part{_, _, _} Lk.Part{_, _, _}:
      (e, _) = a
      e
