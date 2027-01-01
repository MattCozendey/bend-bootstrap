# The host: parts that are alike
# ==============================
#
# The linker does not send a part that has the same functions at its numbers. Then its three
# pieces are the same (alike.row). For the names this needs that both programs name their
# functions in full, or that the part has functions of the runtime only (Names).

import Base
import ../../../Targets/Wasm/shared/bytes.bend as By
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/Wasm/Link/proofs/num_func.bend as F
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_cells.bend as C
import ../../../Targets/Wasm/Link/proofs/num_slots.bend as N
import ../../../Shared/proofs/kit.bend as K
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_sent.bend as S
import ./host_fns.bend as Fn
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

def Bs() -> Data:
  A.Bs()

def same.cmp(+f: Lk.Func, +g: Lk.Func, h: {Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g}) == True{} : Bool}) -> {Lk.Func.cmp(f, g) == EQ{} : Cmp}:
  F.eq.cmp(f, g, K.and.l(Lk.Func.same(f, g), U32.is_eq(Lk.Func.type(f), Lk.Func.type(g)), h))

def same.type(+f: Lk.Func, +g: Lk.Func, h: {Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g}) == True{} : Bool}) -> {Lk.Func.type(f) == Lk.Func.type(g) : U32}:
  Fn.u32.is(Lk.Func.type(f), Lk.Func.type(g), K.and.r(Lk.Func.same(f, g), U32.is_eq(Lk.Func.type(f), Lk.Func.type(g)), h))

def types(ss: L.Slots(), ts: L.Slots(), +h: {Lk.Slots.are_same(ss, ts) == True{} : Bool}) -> {Lk.Slots.types(ss, Nil{}) == Lk.Slots.types(ts, Nil{}) : Bs()}:
  match ss ts:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+t, +more}:
      K.ff({Nil{} == Lk.Slots.types(Con{t, more}, Nil{}) : Bs()}, h)
    case Con{+s, +rest} Nil{}:
      K.ff({Lk.Slots.types(Con{s, rest}, Nil{}) == Nil{} : Bs()}, h)
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.free{}, +more}:
      Equal.cong(Bs(), Bs(), r => By.Uleb(0, r), Lk.Slots.types(rest, Nil{}), Lk.Slots.types(more, Nil{}), types(rest, more, h))
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.fn{+g}, +more}:
      K.ff({By.Uleb(0, Lk.Slots.types(rest, Nil{})) == By.Uleb(Lk.Func.type(g), Lk.Slots.types(more, Nil{})) : Bs()}, h)
    case Con{Lk.Slot.fn{+f}, +rest} Con{Lk.Slot.free{}, +more}:
      K.ff({By.Uleb(Lk.Func.type(f), Lk.Slots.types(rest, Nil{})) == By.Uleb(0, Lk.Slots.types(more, Nil{})) : Bs()}, h)
    case Con{Lk.Slot.fn{+f}, +rest} Con{Lk.Slot.fn{+g}, +more}:
      %same.type(f, g, S.same.l(Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g}), u => Lk.Slots.are_same(rest, more), h)) : {By.Uleb(Lk.Func.type(f), Lk.Slots.types(rest, Nil{})) == By.Uleb(_, Lk.Slots.types(more, Nil{})) : Bs()}
      Equal.cong(Bs(), Bs(), r => By.Uleb(Lk.Func.type(f), r), Lk.Slots.types(rest, Nil{}), Lk.Slots.types(more, Nil{}), types(rest, more, S.same.r(Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g}), u => Lk.Slots.are_same(rest, more), h)))

def entries(ss: L.Slots(), ts: L.Slots(), +i: U32, +h: {Lk.Slots.are_same(ss, ts) == True{} : Bool}) -> {Lk.Slots.entries(ss, i, Nil{}) == Lk.Slots.entries(ts, i, Nil{}) : Bs()}:
  match ss ts:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+t, +more}:
      K.ff({Nil{} == Lk.Slots.entries(Con{t, more}, i, Nil{}) : Bs()}, h)
    case Con{+s, +rest} Nil{}:
      K.ff({Lk.Slots.entries(Con{s, rest}, i, Nil{}) == Nil{} : Bs()}, h)
    case Con{+s, +rest} Con{+t, +more}:
      Equal.cong(Bs(), Bs(), r => By.Uleb(i, r), Lk.Slots.entries(rest, U32.inc(i), Nil{}), Lk.Slots.entries(more, U32.inc(i), Nil{}), entries(rest, more, U32.inc(i), S.same.r(Lk.Slot.is_same(s, t), u => Lk.Slots.are_same(rest, more), h)))

# Names
# -----

# the number i and the name of the function f, then r
def Named(f: Lk.Func, i: U32, r: Bs()) -> Bs():
  match f:
    case Lk.Func{_, h, _, _, ds, m, _, _}:
      By.Uleb(i, By.Uleb.nat(m, Lk.Home.name(h, ds, r)))

def named.fn(+h: Nt.Home, +u: Nat, -b: Ob.Body, -c: Ob.Body, -i: U32, -r: Bs()) -> {Named(F.Fn(h, u, b), i, r) == Named(F.Fn(h, u, c), i, r) : Bs()}:
  {==}

# FACT: two functions of one home with one number have the same name
def named.same(+f: Lk.Func, +g: Lk.Func, +i: U32, +r: Bs(), o: F.Own(f), p: F.Own(g), +e: {Lk.Func.cmp(f, g) == EQ{} : Cmp}) -> {Named(f, i, r) == Named(g, i, r) : Bs()}:
  %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, o)) : {Named(_, i, r) == Named(g, i, r) : Bs()}
  %Equal.sym(Lk.Func, g, F.Fn(F.H(g), F.U(g), F.B(g)), F.own.eq(g, p)) : {Named(F.Fn(F.H(f), F.U(f), F.B(f)), i, r) == Named(_, i, r) : Bs()}
  %F.same.h(f, g, e) : {Named(F.Fn(F.H(f), F.U(f), F.B(f)), i, r) == Named(F.Fn(_, F.U(g), F.B(g)), i, r) : Bs()}
  %F.same.u(f, g, e) : {Named(F.Fn(F.H(f), F.U(f), F.B(f)), i, r) == Named(F.Fn(F.H(f), _, F.B(g)), i, r) : Bs()}
  named.fn(F.H(f), F.U(f), F.B(f), F.B(g), i, r)

def names.fn(f: Lk.Func, -rest: L.Slots(), +i: U32) -> {Lk.Slots.names(Con{Lk.Slot.fn{f}, rest}, i, Nil{}) == Named(f, i, Lk.Slots.names(rest, U32.inc(i), Nil{})) : Bs()}:
  match f:
    case Lk.Func{_, _, _, _, _, _, _, _}:
      {==}

def names.step(+f: Lk.Func, +g: Lk.Func, +rest: L.Slots(), +more: L.Slots(), +i: U32, e: {Named(f, i, Lk.Slots.names(rest, U32.inc(i), Nil{})) == Named(g, i, Lk.Slots.names(rest, U32.inc(i), Nil{})) : Bs()}, h: {Lk.Slots.names(rest, U32.inc(i), Nil{}) == Lk.Slots.names(more, U32.inc(i), Nil{}) : Bs()}) ->
  {Lk.Slots.names(Con{Lk.Slot.fn{f}, rest}, i, Nil{}) == Lk.Slots.names(Con{Lk.Slot.fn{g}, more}, i, Nil{}) : Bs()}:
  %Equal.sym(Bs(), Lk.Slots.names(Con{Lk.Slot.fn{f}, rest}, i, Nil{}), Named(f, i, Lk.Slots.names(rest, U32.inc(i), Nil{})), names.fn(f, rest, i)) : {_ == Lk.Slots.names(Con{Lk.Slot.fn{g}, more}, i, Nil{}) : Bs()}
  %Equal.sym(Bs(), Lk.Slots.names(Con{Lk.Slot.fn{g}, more}, i, Nil{}), Named(g, i, Lk.Slots.names(more, U32.inc(i), Nil{})), names.fn(g, more, i)) : {Named(f, i, Lk.Slots.names(rest, U32.inc(i), Nil{})) == _ : Bs()}
  %h : {Named(f, i, Lk.Slots.names(rest, U32.inc(i), Nil{})) == Named(g, i, _) : Bs()}
  e

def names(ss: L.Slots(), ts: L.Slots(), +i: U32, +h: {Lk.Slots.are_same(ss, ts) == True{} : Bool}, o: N.Owned(ss), p: N.Owned(ts)) -> {Lk.Slots.names(ss, i, Nil{}) == Lk.Slots.names(ts, i, Nil{}) : Bs()}:
  match ss ts:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+t, +more}:
      K.ff({Nil{} == Lk.Slots.names(Con{t, more}, i, Nil{}) : Bs()}, h)
    case Con{+s, +rest} Nil{}:
      K.ff({Lk.Slots.names(Con{s, rest}, i, Nil{}) == Nil{} : Bs()}, h)
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.free{}, +more}:
      (_, o2) = o
      (_, p2) = p
      names(rest, more, U32.inc(i), h, o2, p2)
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.fn{+g}, +more}:
      K.ff({Lk.Slots.names(rest, U32.inc(i), Nil{}) == Lk.Slots.names(Con{Lk.Slot.fn{g}, more}, i, Nil{}) : Bs()}, h)
    case Con{Lk.Slot.fn{+f}, +rest} Con{Lk.Slot.free{}, +more}:
      K.ff({Lk.Slots.names(Con{Lk.Slot.fn{f}, rest}, i, Nil{}) == Lk.Slots.names(more, U32.inc(i), Nil{}) : Bs()}, h)
    case Con{Lk.Slot.fn{+f}, +rest} Con{Lk.Slot.fn{+g}, +more}:
      (o1, o2) = o
      (p1, p2) = p
      names.step(f, g, rest, more, i, named.same(f, g, i, Lk.Slots.names(rest, U32.inc(i), Nil{}), o1, p1, same.cmp(f, g, S.same.l(Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g}), u => Lk.Slots.are_same(rest, more), h))),
        names(rest, more, U32.inc(i), S.same.r(Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g}), u => Lk.Slots.are_same(rest, more), h), o2, p2))

# all functions are the runtime's
def Rts(ss: L.Slots()) -> Data:
  C.Slots.All(ss, f => {F.H(f) == Nt.Home.rt{} : Nt.Home})

def rt.digits(h: Nt.Home, u: Nat, -a: U32, -ms: Hm.Homes<Lk.Member>, e: {h == Nt.Home.rt{} : Nt.Home}) -> {Lk.Short.digits(h, u, a, ms) == None{} : Maybe<&2, List<&2, U32>>}:
  match h u:
    case Nt.Home.rt{} _:
      {==}
    case Nt.Home.def{_, _} 0n:
      {==}
    case Nt.Home.def{+s, +k} 1n++v:
      K.ff({Lk.Short.digits(Nt.Home.def{s, k}, 1n+v, a, ms) == None{} : Maybe<&2, List<&2, U32>>}, Equal.sym(Bool, True{}, False{}, Equal.cong(Nt.Home, Bool, x => Tu.Home.is_def(x), Nt.Home.def{s, k}, Nt.Home.rt{}, e)))

# FACT: these have their full names in both styles
def rt.short(ss: L.Slots(), +i: U32, +ms: Hm.Homes<Lk.Member>, a: Rts(ss)) -> {Lk.Slots.short(ss, i, ms, Nil{}) == Lk.Slots.names(ss, i, Nil{}) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      (_, a2) = a
      rt.short(rest, U32.inc(i), ms, a2)
    case Con{Lk.Slot.fn{Lk.Func{+x, +h, +u, +y, +ds, +m, +w, +b}}, +rest}:
      (a1, a2) = a
      %Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Short.digits(h, u, y, ms), None{}, rt.digits(h, u, y, ms, a1)) : {By.Uleb(i, Lk.Short.name(_, h, ds, m, Lk.Slots.short(rest, U32.inc(i), ms, Nil{}))) == By.Uleb(i, By.Uleb.nat(m, Lk.Home.name(h, ds, Lk.Slots.names(rest, U32.inc(i), Nil{})))) : Bs()}
      Equal.cong(Bs(), Bs(), r => By.Uleb(i, By.Uleb.nat(m, Lk.Home.name(h, ds, r))), Lk.Slots.short(rest, U32.inc(i), ms, Nil{}), Lk.Slots.names(rest, U32.inc(i), Nil{}), rt.short(rest, U32.inc(i), ms, a2))

def rt.named(+ss: L.Slots(), +i: U32, n: Lk.Naming, a: Rts(ss)) -> {Lk.Slots.named(ss, i, n, Nil{}) == Lk.Slots.names(ss, i, Nil{}) : Bs()}:
  match n:
    case Lk.Naming.full{}:
      {==}
    case Lk.Naming.short{+ms}:
      rt.short(ss, i, ms, a)

def rts.same(ss: L.Slots(), ts: L.Slots(), +h: {Lk.Slots.are_same(ss, ts) == True{} : Bool}, a: Rts(ss)) -> Rts(ts):
  match ss ts:
    case Nil{} Nil{}:
      Unit{}
    case Con{_, _} Nil{}:
      Unit{}
    case Nil{} Con{+t, +more}:
      K.ff(Rts(Con{t, more}), h)
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.free{}, +more}:
      (_, a2) = a
      (Unit{}, rts.same(rest, more, h, a2))
    case Con{Lk.Slot.free{}, +rest} Con{Lk.Slot.fn{+g}, +more}:
      K.ff(Rts(Con{Lk.Slot.fn{g}, more}), h)
    case Con{Lk.Slot.fn{+f}, +rest} Con{Lk.Slot.free{}, +more}:
      K.ff(Rts(Con{Lk.Slot.free{}, more}), h)
    case Con{Lk.Slot.fn{+f}, +rest} Con{Lk.Slot.fn{+g}, +more}:
      (a1, a2) = a
      ((%F.same.h(f, g, same.cmp(f, g, S.same.l(Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g}), u => Lk.Slots.are_same(rest, more), h))) : {_ == Nt.Home.rt{} : Nt.Home}; a1), rts.same(rest, more, S.same.r(Lk.Slot.is_same(Lk.Slot.fn{f}, Lk.Slot.fn{g}), u => Lk.Slots.are_same(rest, more), h), a2))

# Pieces
# ------

# why the names of p, in the style n, and those of q, in the style m, are the same
def Names(+p: Lk.Part, +q: Lk.Part, +n: Lk.Naming, +m: Lk.Naming) -> Data:
  K.P2(N.Owned(Lk.Part.slots(p)), K.P2(N.Owned(Lk.Part.slots(q)), Either<&2, &2, K.P2({n == Lk.Naming.full{} : Lk.Naming}, {m == Lk.Naming.full{} : Lk.Naming}), Rts(Lk.Part.slots(p))>))

def names.by(+ss: L.Slots(), +ts: L.Slots(), +i: U32, +n: Lk.Naming, +m: Lk.Naming, +h: {Lk.Slots.are_same(ss, ts) == True{} : Bool}, e: {Lk.Slots.names(ss, i, Nil{}) == Lk.Slots.names(ts, i, Nil{}) : Bs()}, y: Either<&2, &2, K.P2({n == Lk.Naming.full{} : Lk.Naming}, {m == Lk.Naming.full{} : Lk.Naming}), Rts(ss)>) ->
  {Lk.Slots.named(ss, i, n, Nil{}) == Lk.Slots.named(ts, i, m, Nil{}) : Bs()}:
  match y:
    case Inl{Tuple{f, g}}:
      %Equal.sym(Lk.Naming, n, Lk.Naming.full{}, f) : {Lk.Slots.named(ss, i, _, Nil{}) == Lk.Slots.named(ts, i, m, Nil{}) : Bs()}
      %Equal.sym(Lk.Naming, m, Lk.Naming.full{}, g) : {Lk.Slots.names(ss, i, Nil{}) == Lk.Slots.named(ts, i, _, Nil{}) : Bs()}
      e
    case Inr{+a}:
      Equal.trans(Bs(), Lk.Slots.named(ss, i, n, Nil{}), Lk.Slots.names(ss, i, Nil{}), Lk.Slots.named(ts, i, m, Nil{}), rt.named(ss, i, n, a),
        Equal.trans(Bs(), Lk.Slots.names(ss, i, Nil{}), Lk.Slots.names(ts, i, Nil{}), Lk.Slots.named(ts, i, m, Nil{}), e, Equal.sym(Bs(), Lk.Slots.named(ts, i, m, Nil{}), Lk.Slots.names(ts, i, Nil{}), rt.named(ts, i, m, rts.same(ss, ts, h, a)))))

def names.of(+ss: L.Slots(), +ts: L.Slots(), +j: U32, +i: U32, +n: Lk.Naming, +m: Lk.Naming, +h: {Lk.Slots.are_same(ss, ts) == True{} : Bool}, y: Names(Lk.Part{j, i, ss}, Lk.Part{j, i, ts}, n, m)) -> {Lk.Slots.named(ss, i, n, Nil{}) == Lk.Slots.named(ts, i, m, Nil{}) : Bs()}:
  match y:
    case Tuple{o, Tuple{p, c}}:
      names.by(ss, ts, i, n, m, h, names(ss, ts, i, h, o, p), c)

def alike.start(-j: U32, -k: U32, -i: U32, -x: U32, -ss: L.Slots(), -ts: L.Slots(), a: S.Alike(Lk.Part{j, i, ss}, Lk.Part{k, x, ts})) -> {i == x : U32}:
  (_, w) = a
  (e, _) = w
  e

def alike.slots(-j: U32, -k: U32, -i: U32, -x: U32, -ss: L.Slots(), -ts: L.Slots(), a: S.Alike(Lk.Part{j, i, ss}, Lk.Part{k, x, ts})) -> {Lk.Slots.are_same(ss, ts) == True{} : Bool}:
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
      %alike.start(j, k, i, x, ss, ts, a) : {Lk.Slots.named(ss, i, n, Nil{}) == Lk.Slots.named(ts, _, m, Nil{}) : Bs()}
      names.of(ss, ts, j, i, n, m, alike.slots(j, k, i, x, ss, ts, a), y)

def alike.index(p: Lk.Part, q: Lk.Part, a: S.Alike(p, q)) -> {A.Index(p) == A.Index(q) : U32}:
  match p q:
    case Lk.Part{_, _, _} Lk.Part{_, _, _}:
      (e, _) = a
      e
