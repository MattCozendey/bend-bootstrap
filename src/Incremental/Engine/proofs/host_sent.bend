# The host: what the looks of a step send
# =======================================
#
# A part of the new program is among the patches, or it was there with the same numbers
# (from.res). A number that is free now gets a function that does nothing, or it was free
# (from.fill). The patches say nothing else of the parts (walk.only, walk.fills, walk.gives).

import Base
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_func.bend as F
import ../../../Shared/proofs/kit.bend as K
import ./host_at.bend as A
import ./host_looks.bend as L
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/lin.bend as L1

# The same numbers
# ----------------

# p has the place and the first number of q, and the same functions at its numbers
def Alike(p: Lk.Part, q: Lk.Part) -> Data:
  match p q:
    case Lk.Part{j, i, ss} Lk.Part{k, x, ts}:
      K.P2({j == k : U32}, K.P2({i == x : U32}, K.Yes(Lk.Slots.are_same(ss, ts))))

def slots.refl(ss: L.Slots()) -> K.Yes(Lk.Slots.are_same(ss, ss)):
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      K.and.i(Lk.Slot.is_same(s, s), Lk.Slots.are_same(rest, rest), {\{Lk.Slot.free: {==}; \{Lk.Slot.fn: +f => (%Equal.sym(Bool, Lk.Func.same(f, f), True{}, F.eq.refl(f)) : K.Yes(Bool.and(_, U32.is_eq(Lk.Func.type(f), Lk.Func.type(f)))); Q.eq.same(Lk.Func.type(f))); \{}}} : @s2: Lk.Slot -> K.Yes(Lk.Slot.is_same(s2, s2))}(s), slots.refl(rest))

# a part of os was like q
def Was(+os: L.Parts(), +q: Lk.Part) -> Data:
  Sigma<&2, &2, Lk.Part, p => K.P2(L.In(os, p), Alike(p, q))>

def Res(+qs: A.Patches(), +os: L.Parts(), +q: Lk.Part) -> Data:
  Either<&2, &2, K.Yes(A.Sends(qs, A.Index(q))), Was(os, q)>

# Fillers
# -------

def free.sends(b: Bool, t: Lk.Slot, -i: U32, -r: A.Patches(), -j: U32) -> {A.Sends(Lk.Slot.free.if(b, t, i, r), j) == A.Sends(r, j) : Bool}:
  match b t:
    case True{} Lk.Slot.free{}:
      {==}
    case _ Lk.Slot.fn{_}:
      {==}
    case False{} Lk.Slot.free{}:
      {==}
def frees.sends(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +j: U32) -> {A.Sends(Lk.Slots.frees(ss, ts, i, r), j) == A.Sends(r, j) : Bool}:
  match ss ts:
    case _ Nil{}:
      {==}
    case Nil{} Con{+t, +more}:
      +q = Lk.Slots.frees(ss, more, U32.inc(i), r)
      %frees.sends(ss, more, U32.inc(i), r, j) : {A.Sends(Lk.Slot.free.if(False{}, t, i, q), j) == _ : Bool}
      free.sends(False{}, t, i, q, j)
    case Con{+s, +rest} Con{+t, +more}:
      +q = Lk.Slots.frees(rest, more, U32.inc(i), r)
      %frees.sends(rest, more, U32.inc(i), r, j) : {A.Sends(Lk.Slot.free.if(Lk.Slot.is_same(s, t), t, i, q), j) == _ : Bool}
      free.sends(Lk.Slot.is_same(s, t), t, i, q, j)

# One look
# --------

# the part q, whose numbers were ss
def Before(q: Lk.Part, ss: L.Slots()) -> Lk.Part:
  match q:
    case Lk.Part{j, i, _}:
      Lk.Part{j, i, ss}

def had.before(+ss: L.Slots(), +os: L.Parts(), q: Lk.Part, h: L.Had(Some{ss}, os, q)) -> L.In(os, Before(q, ss)):
  match q:
    case Lk.Part{_, _, _}:
      h

def up.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +j: U32, h: K.Yes(A.Sends(r, j))) -> K.Yes(A.Sends(Lk.Part.patch.if(b, ss, p, n, r), j)):
  match b p:
    case True{} Lk.Part{_, _, _}:
      h
    case False{} Lk.Part{+i, +x, +ts}:
      Bo.or.r(U32.is_eq(j, i), A.Sends(Lk.Slots.frees(ss, ts, x, r), j), (%Equal.sym(Bool, A.Sends(Lk.Slots.frees(ss, ts, x, r), j), A.Sends(r, j), frees.sends(ss, ts, x, r, j)) : K.Yes(_); h))

# All looks
# ---------

def walk.res(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, s: L.Seen(ws, q), f: L.Fair(ws, ts, os)) -> Res(L.Walk(ws, n, r), os, q):
  match ws s:
    case Nil{} +e:
      K.ff(Res(r, os, q), e)
    case Con{L.Look.at{+m, +p}, +rest} Inl{e}:
      (g, _) = f
      (_, w) = g
      -t1 = L.Walk(rest, n, r)
      %e : Res(Lk.Part.patch(m, p, n, t1), os, _)
      {\{Some: +ss => +q3 => h2 => {\{True: \{Lk.Part: j => x => _ => i2 => e2 => Inr{(Lk.Part{j, x, ss}, (i2, ({==}, ({==}, e2))))}; \{}}; \{False: \{Lk.Part: +j => x => ts3 => i2 => e2 => Inl{(%Equal.sym(Bool, U32.is_eq(j, j), True{}, Q.eq.same(j)) : K.Yes(Bool.or(_, A.Sends(Lk.Slots.frees(ss, ts3, x, t1), j))); {==})}; \{}}; \{}}} : @b2: Bool -> @q2: Lk.Part -> @i2: L.In(os, Before(q2, ss)) -> @e2: {Lk.Slots.are_same(ss, Lk.Part.slots(q2)) == b2 : Bool} -> Res(Lk.Part.patch.if(b2, ss, q2, n, t1), os, q2)}(Lk.Slots.are_same(ss, Lk.Part.slots(q3)), q3, had.before(ss, os, q3, h2), {==}); \{None: \{Lk.Part: +j2 => x2 => ts2 => h2 => Inl{(%Equal.sym(Bool, U32.is_eq(j2, j2), True{}, Q.eq.same(j2)) : K.Yes(Bool.or(_, A.Sends(Lk.Slots.frees(Nil{}, ts2, x2, t1), j2))); {==})}; \{}}; \{}}} : @m2: L.Old() -> @+q3: Lk.Part -> @h2: L.Had(m2, os, q3) -> Res(Lk.Part.patch(m2, q3, n, t1), os, q3)}(m, p, w)
    case Con{L.Look.at{+m, +p}, +rest} Inr{s2}:
      (_, k) = f
      +t2 = L.Walk(rest, n, r)
      {\{Inl: e3 => Inl{{\{Some: +ss2 => up.if(Lk.Slots.are_same(ss2, Lk.Part.slots(p)), ss2, p, n, t2, A.Index(q), e3); \{None: up.if(False{}, Nil{}, p, n, t2, A.Index(q), e3); \{}}} : @m22: L.Old() -> K.Yes(A.Sends(Lk.Part.patch(m22, p, n, t2), A.Index(q)))}(m)}; \{Inr: w2406 => Inr{w2406}; \{}}} : @h3: Res(t2, os, q) -> Res(Lk.Part.patch(m, p, n, t2), os, q)}(walk.res(rest, n, r, ts, os, q, s2, k))

# FACT: a part is among the patches, or it was there
def from.res(+ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, f: L.Fair(ws, ts, os), h: L.From(ws, os, q)) -> Res(L.Walk(ws, n, r), os, q):
  match h:
    case Inl{s}:
      walk.res(ws, n, r, ts, os, q, s, f)
    case Inr{i}:
      Inr{(q, (i, {\{Lk.Part: _ => _ => ss => ({==}, ({==}, slots.refl(ss))); \{}} : @q2: Lk.Part -> Alike(q2, q2)}(q)))}

# One part for a place
# --------------------

# a part of ts with the place of q is q
def Uniq(ts: L.Parts(), +q: Lk.Part) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      K.P2(L1.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), Uniq(rest, q))

def uniq.in(ts: L.Parts(), +p: Lk.Part, +q: Lk.Part, i: L.In(ts, p), u: Uniq(ts, q)) -> L1.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}):
  match ts i:
    case Nil{} +e:
      K.ff(L1.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), e)
    case Con{_, _} Inl{e}:
      (a, _) = u
      %e : L1.When(U32.is_eq(A.Index(q), A.Index(_)), {_ == q : Lk.Part})
      a
    case Con{_, +rest} Inr{j}:
      (_, b) = u
      uniq.in(rest, p, q, j, b)

def free.only(b: Bool, t: Lk.Slot, -i: U32, -r: A.Patches(), -q: Lk.Part, -n: Lk.Naming, o: A.Only(r, q, n)) -> A.Only(Lk.Slot.free.if(b, t, i, r), q, n):
  match b t:
    case True{} Lk.Slot.free{}:
      o
    case _ Lk.Slot.fn{_}:
      o
    case False{} Lk.Slot.free{}:
      (Unit{}, o)
def frees.only(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +q: Lk.Part, +n: Lk.Naming, o: A.Only(r, q, n)) -> A.Only(Lk.Slots.frees(ss, ts, i, r), q, n):
  match ss ts:
    case _ Nil{}:
      o
    case Nil{} Con{+t, +more}:
      free.only(False{}, t, i, Lk.Slots.frees(ss, more, U32.inc(i), r), q, n, frees.only(ss, more, U32.inc(i), r, q, n, o))
    case Con{+s, +rest} Con{+t, +more}:
      free.only(Lk.Slot.is_same(s, t), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), q, n, frees.only(rest, more, U32.inc(i), r, q, n, o))

def only.if(b: Bool, +ss: L.Slots(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +q: Lk.Part, u: L1.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), o: A.Only(r, q, n)) -> A.Only(Lk.Part.patch.if(b, ss, p, n, r), q, n):
  match b p:
    case True{} Lk.Part{_, _, _}:
      o
    case False{} Lk.Part{+j, +x, +ts}:
      (By.bool(U32.is_eq(A.Index(q), j), b2 => @u2: L1.When(b2, {p == q : Lk.Part}) -> L1.When(b2, K.P2({p == q : Lk.Part}, {n == n : Lk.Naming})), u2 => (u2, {==}), u2 => Unit{})(u), frees.only(ss, ts, x, r, q, n, o))

# FACT: a patch for the place of q is q
def walk.only(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, f: L.Fair(ws, ts, os), +u: Uniq(ts, q), o: A.Only(r, q, n)) -> A.Only(L.Walk(ws, n, r), q, n):
  match ws:
    case Nil{}:
      o
    case Con{L.Look.at{+m, +p}, +rest}:
      (g, k) = f
      (i, _) = g
      {\{Some: +ss => only.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, L.Walk(rest, n, r), q, uniq.in(ts, p, q, i, u), walk.only(rest, n, r, ts, os, q, k, u, o)); \{None: only.if(False{}, Nil{}, p, n, L.Walk(rest, n, r), q, uniq.in(ts, p, q, i, u), walk.only(rest, n, r, ts, os, q, k, u, o)); \{}}} : @m2: L.Old() -> A.Only(Lk.Part.patch(m2, p, n, L.Walk(rest, n, r)), q, n)}(m)

# Free numbers
# ------------

def Slot.frees(s: Lk.Slot, i: U32, x: U32) -> Bool:
  match s:
    case Lk.Slot.free{}:
      U32.is_eq(x, i)
    case Lk.Slot.fn{_}:
      False{}

# whether x is a free number of ss, the first of which is i
def Frees(ss: L.Slots(), +i: U32, +x: U32) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case Con{s, rest}:
      Bool.or(Slot.frees(s, i, x), Frees(rest, U32.inc(i), x))

def Part.frees(q: Lk.Part, +x: U32) -> Bool:
  match q:
    case Lk.Part{_, i, ss}:
      Frees(ss, i, x)

# x was a free number of a part of os
def WasFree(+os: L.Parts(), +x: U32) -> Data:
  Sigma<&2, &2, Lk.Part, p => K.P2(L.In(os, p), K.Yes(Part.frees(p, x)))>

def Fill(+qs: A.Patches(), +os: L.Parts(), +x: U32) -> Data:
  Either<&2, &2, K.Yes(A.Makes(qs, x)), WasFree(os, x)>

def same.frees(ss: L.Slots(), ts: L.Slots(), +i: U32, +x: U32, h: K.Yes(Lk.Slots.are_same(ss, ts))) -> {Frees(ss, i, x) == Frees(ts, i, x) : Bool}:
  match ss ts:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({False{} == Frees(ts, i, x) : Bool}, h)
    case Con{_, _} Nil{}:
      K.ff(K.No(Frees(ss, i, x)), h)
    case Con{+s, +rest} Con{+t, +more}:
      -t1 = Bool.or(Slot.frees(s, i, x), Frees(rest, U32.inc(i), x))
      +h0 = h
      %{\{Lk.Slot.free: \{Lk.Slot.free: h2 => {==}; \{Lk.Slot.fn: _ => h2 => K.ff(K.No(Slot.frees(Lk.Slot.free{}, i, x)), h2); \{}}}; \{Lk.Slot.fn: _ => \{Lk.Slot.fn: _ => h2 => {==}; \{Lk.Slot.free: h2 => K.ff({False{} == Slot.frees(Lk.Slot.free{}, i, x) : Bool}, h2); \{}}}; \{}}} : @s2: Lk.Slot -> @t2: Lk.Slot -> @h2: K.Yes(Lk.Slot.is_same(s2, t2)) -> {Slot.frees(s2, i, x) == Slot.frees(t2, i, x) : Bool}}(s, t, K.and.l(Lk.Slot.is_same(s, t), Lk.Slots.are_same(rest, more), h0)) : {t1 == Bool.or(_, Frees(more, U32.inc(i), x)) : Bool}
      %same.frees(rest, more, U32.inc(i), x, K.and.r(Lk.Slot.is_same(s, t), Lk.Slots.are_same(rest, more), h0)) : {t1 == Bool.or(Slot.frees(s, i, x), _) : Bool}
      {==}

# c: whether x is the number of the slot; m: it is among the later patches; o: it was free
# later; f: it is free later
def sent.free(c: Bool, +m: Bool, +o: Bool, -f: Bool, h: K.Yes(Bool.or(c, f)), ih: K.Yes(f) -> Either<&2, &2, K.Yes(m), K.Yes(o)>) -> Either<&2, &2, K.Yes(Bool.or(c, m)), K.Yes(o)>:
  match c:
    case True{}:
      Inl{{==}}
    case False{}:
      ih(h)

def past.free(+c: Bool, -m: Bool, +o: Bool, h: Either<&2, &2, K.Yes(m), K.Yes(o)>) -> Either<&2, &2, K.Yes(m), K.Yes(Bool.or(c, o))>:
  match h:
    case Inl{_}:
      h
    case Inr{e}:
      Inr{Bo.or.r(c, o, e)}

# r: the patches of the later slots; f: x is a free number of the later slots
def slot.fill(b: Bool, s: Lk.Slot, t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, +o: Bool, -f: Bool, eb: {Lk.Slot.is_same(s, t) == b : Bool}, h: K.Yes(Bool.or(Slot.frees(t, i, x), f)),
  ih: K.Yes(f) -> Either<&2, &2, K.Yes(A.Makes(r, x)), K.Yes(o)>) -> Either<&2, &2, K.Yes(A.Makes(Lk.Slot.free.if(b, t, i, r), x)), K.Yes(Bool.or(Slot.frees(s, i, x), o))>:
  match b s t:
    case True{} Lk.Slot.free{} Lk.Slot.free{}:
      By.bool(U32.is_eq(x, i), c => @h2: K.Yes(Bool.or(c, f)) -> Either<&2, &2, K.Yes(A.Makes(r, x)), K.Yes(Bool.or(c, o))>, h2 => Inr{{==}}, h2 => ih(h2))(h)
    case False{} Lk.Slot.free{} Lk.Slot.free{}:
      K.ft(Either<&2, &2, K.Yes(A.Makes(Lk.Slot.free.if(b, s, i, r), x)), K.Yes(Bool.or(Slot.frees(s, i, x), o))>, eb)
    case True{} Lk.Slot.fn{+g} Lk.Slot.free{}:
      K.ff(Either<&2, &2, {A.Makes(Lk.Slot.free.if(b, t, i, r), x) == b : Bool}, {Bool.or(Slot.frees(s, i, x), o) == b : Bool}>, eb)
    case False{} Lk.Slot.fn{_} Lk.Slot.free{}:
      sent.free(U32.is_eq(x, i), A.Makes(r, x), o, f, h, ih)
    case _ Lk.Slot.free{} Lk.Slot.fn{_}:
      past.free(U32.is_eq(x, i), A.Makes(r, x), o, ih(h))
    case _ Lk.Slot.fn{_} Lk.Slot.fn{_}:
      ih(h)
# a number that is free now gets a filler, or it was free
def frees.fill(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +x: U32, h: K.Yes(Frees(ts, i, x))) -> Either<&2, &2, K.Yes(A.Makes(Lk.Slots.frees(ss, ts, i, r), x)), K.Yes(Frees(ss, i, x))>:
  match ss ts:
    case Nil{} Nil{}:
      K.ff(Either<&2, &2, K.Yes(A.Makes(r, x)), K.Yes(False{})>, h)
    case Con{+s, +rest} Nil{}:
      K.ff(Either<&2, &2, K.Yes(A.Makes(r, x)), K.Yes(Frees(ss, i, x))>, h)
    case Nil{} Con{+t, +more}:
      match t:
        case Lk.Slot.free{}:
          sent.free(U32.is_eq(x, i), A.Makes(Lk.Slots.frees(ss, more, U32.inc(i), r), x), False{}, Frees(more, U32.inc(i), x), h, g => frees.fill(ss, more, U32.inc(i), r, x, g))
        case Lk.Slot.fn{_}:
          frees.fill(ss, more, U32.inc(i), r, x, h)
    case Con{+s, +rest} Con{+t, +more}:
      slot.fill(Lk.Slot.is_same(s, t), s, t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), x, Frees(rest, U32.inc(i), x), Frees(more, U32.inc(i), x), {==}, h, g => frees.fill(rest, more, U32.inc(i), r, x, g))

def fill.none(-m: Bool, +os: L.Parts(), +x: U32, h: Either<&2, &2, K.Yes(m), K.Yes(False{})>) -> Either<&2, &2, K.Yes(m), WasFree(os, x)>:
  match h:
    case Inl{_}:
      h
    case Inr{e}:
      K.ff(Either<&2, &2, K.Yes(m), WasFree(os, x)>, e)

def look.fill(m: L.Old(), +q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +x: U32, h: K.Yes(Part.frees(q, x)), w: L.Had(m, os, q)) -> Fill(Lk.Part.patch(m, q, n, r), os, x):
  match m:
    case Some{+ss}:
      {\{True: \{Lk.Part: j => +k => +ts => h3 => i2 => e3 => Inr{(Lk.Part{j, k, ss}, (i2, (%Equal.sym(Bool, Frees(ss, k, x), Frees(ts, k, x), same.frees(ss, ts, k, x, e3)) : K.Yes(_); h3)))}; \{}}; \{False: \{Lk.Part: j => +k => +ts => h3 => i2 => e3 => (-t1 = K.Yes(A.Makes(Lk.Slots.frees(ss, ts, k, r), x)); {\{Inl: w2407 => Inl{w2407}; \{Inr: e2 => Inr{(Lk.Part{j, k, ss}, (i2, e2))}; \{}}} : @h2: Either<&2, &2, t1, K.Yes(Frees(ss, k, x))> -> Either<&2, &2, t1, WasFree(os, x)>}(frees.fill(ss, ts, k, r, x, h3))); \{}}; \{}}} : @b2: Bool -> @q2: Lk.Part -> @h3: K.Yes(Part.frees(q2, x)) -> @i2: L.In(os, Before(q2, ss)) -> @e3: {Lk.Slots.are_same(ss, Lk.Part.slots(q2)) == b2 : Bool} -> Fill(Lk.Part.patch.if(b2, ss, q2, n, r), os, x)}(Lk.Slots.are_same(ss, Lk.Part.slots(q)), q, h, had.before(ss, os, q, w), {==})
    case None{}:
      match q:
        case Lk.Part{_, +k2, +ts2}:
          fill.none(A.Makes(Lk.Slots.frees(Nil{}, ts2, k2, r), x), os, x, frees.fill(Nil{}, ts2, k2, r, x, h))

def free.makes(b: Bool, t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, h: K.Yes(A.Makes(r, x))) -> K.Yes(A.Makes(Lk.Slot.free.if(b, t, i, r), x)):
  match b t:
    case True{} Lk.Slot.free{}:
      h
    case _ Lk.Slot.fn{_}:
      h
    case False{} Lk.Slot.free{}:
      Bo.or.r(U32.is_eq(x, i), A.Makes(r, x), h)
def frees.makes(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +x: U32, h: K.Yes(A.Makes(r, x))) -> K.Yes(A.Makes(Lk.Slots.frees(ss, ts, i, r), x)):
  match ss ts:
    case _ Nil{}:
      h
    case Nil{} Con{+t, +more}:
      free.makes(False{}, t, i, Lk.Slots.frees(ss, more, U32.inc(i), r), x, frees.makes(ss, more, U32.inc(i), r, x, h))
    case Con{+s, +rest} Con{+t, +more}:
      free.makes(Lk.Slot.is_same(s, t), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), x, frees.makes(rest, more, U32.inc(i), r, x, h))

def makes.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, h: K.Yes(A.Makes(r, x))) -> K.Yes(A.Makes(Lk.Part.patch.if(b, ss, p, n, r), x)):
  match b p:
    case True{} Lk.Part{_, _, _}:
      h
    case False{} Lk.Part{_, +k, +ts}:
      frees.makes(ss, ts, k, r, x, h)

def look.makes(m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, h: K.Yes(A.Makes(r, x))) -> K.Yes(A.Makes(Lk.Part.patch(m, p, n, r), x)):
  match m:
    case Some{+ss}:
      makes.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, r, x, h)
    case None{}:
      makes.if(False{}, Nil{}, p, n, r, x, h)

# FACT: a function that is sent after the parts is sent
def walk.makes(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +x: U32, h: K.Yes(A.Makes(r, x))) -> K.Yes(A.Makes(L.Walk(ws, n, r), x)):
  match ws:
    case Nil{}:
      h
    case Con{L.Look.at{+m, +p}, +rest}:
      look.makes(m, p, n, L.Walk(rest, n, r), x, walk.makes(rest, n, r, x, h))

def seen.fill(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, +x: U32, +e: K.Yes(Part.frees(q, x)), s: L.Seen(ws, q), f: L.Fair(ws, ts, os)) -> Fill(L.Walk(ws, n, r), os, x):
  match ws s:
    case Nil{} +z:
      K.ff(Fill(r, os, x), z)
    case Con{L.Look.at{+m, +p}, +rest} Inl{+i}:
      (g, _) = f
      (_, w) = g
      look.fill(m, p, n, L.Walk(rest, n, r), os, x, (%Equal.sym(Lk.Part, p, q, i) : K.Yes(Part.frees(_, x)); e), w)
    case Con{L.Look.at{+m, +p}, +rest} Inr{s2}:
      (_, k) = f
      {\{Inl: e2 => Inl{look.makes(m, p, n, L.Walk(rest, n, r), x, e2)}; \{Inr: w2409 => Inr{w2409}; \{}}} : @h2: Fill(L.Walk(rest, n, r), os, x) -> Fill(Lk.Part.patch(m, p, n, L.Walk(rest, n, r)), os, x)}(seen.fill(rest, n, r, ts, os, q, x, e, s2, k))

# FACT: a free number of the part q gets a filler, or it was free
def from.fill(+ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, +x: U32, +e: K.Yes(Part.frees(q, x)), h: L.From(ws, os, q), f: L.Fair(ws, ts, os)) -> Fill(L.Walk(ws, n, r), os, x):
  match h:
    case Inl{s}:
      seen.fill(ws, n, r, ts, os, q, x, e, s, f)
    case Inr{i}:
      Inr{(q, (i, e))}

# What the fillers say
# --------------------

# the bytes of a function that does nothing
def Filler() -> A.Bs():
  Ob.Body.bytes(Ob.Body.filler(), Lk.Rows.none(), Nil{})

def when.not(b: Bool, -p: Data, h: K.No(b)) -> L1.When(b, p):
  match b:
    case True{}:
      K.ft(p, h)
    case False{}:
      Unit{}

# w is the filler, or x is not the number of the slot
def free.gives(b: Bool, t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, +w: A.Bs(), z: K.No(Slot.frees(t, i, x)), o: A.Gives(r, x, w)) -> A.Gives(Lk.Slot.free.if(b, t, i, r), x, w):
  match b t:
    case True{} Lk.Slot.free{}:
      o
    case _ Lk.Slot.fn{_}:
      o
    case False{} Lk.Slot.free{}:
      (when.not(U32.is_eq(x, i), {Filler() == w : A.Bs()}, z), o)
def frees.gives(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +x: U32, +w: A.Bs(), +z: K.No(Frees(ts, i, x)), o: A.Gives(r, x, w)) -> A.Gives(Lk.Slots.frees(ss, ts, i, r), x, w):
  match ss ts:
    case _ Nil{}:
      o
    case Nil{} Con{+t, +more}:
      free.gives(False{}, t, i, Lk.Slots.frees(ss, more, U32.inc(i), r), x, w, K.or.l(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), frees.gives(ss, more, U32.inc(i), r, x, w, K.or.r(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), o))
    case Con{+s, +rest} Con{+t, +more}:
      free.gives(Lk.Slot.is_same(s, t), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), x, w, K.or.l(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), frees.gives(rest, more, U32.inc(i), r, x, w, K.or.r(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), o))

def gives.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, +w: A.Bs(), +z: K.No(Part.frees(p, x)), o: A.Gives(r, x, w)) -> A.Gives(Lk.Part.patch.if(b, ss, p, n, r), x, w):
  match b p:
    case True{} Lk.Part{_, _, _}:
      o
    case False{} Lk.Part{_, +k, +ts}:
      (Unit{}, frees.gives(ss, ts, k, r, x, w, z, o))

# x is no free number of the parts ts
def NotFree(ts: L.Parts(), +x: U32) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2(K.No(Part.frees(p, x)), NotFree(rest, x))

def not.free.in(ts: L.Parts(), +p: Lk.Part, +x: U32, i: L.In(ts, p), z: NotFree(ts, x)) -> K.No(Part.frees(p, x)):
  match ts i:
    case Nil{} +e:
      K.ff(K.No(Part.frees(p, x)), e)
    case Con{_, _} Inl{e}:
      (a, _) = z
      %e : K.No(Part.frees(_, x))
      a
    case Con{_, +rest} Inr{j}:
      (_, b) = z
      not.free.in(rest, p, x, j, b)

# FACT: the fillers say nothing of a number that is not free
def walk.gives(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +x: U32, +w: A.Bs(), f: L.Fair(ws, ts, os), +z: NotFree(ts, x), o: A.Gives(r, x, w)) -> A.Gives(L.Walk(ws, n, r), x, w):
  match ws:
    case Nil{}:
      o
    case Con{L.Look.at{+m, +p}, +rest}:
      (g, k) = f
      (+i, _) = g
      {\{Some: +ss => gives.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, L.Walk(rest, n, r), x, w, not.free.in(ts, p, x, i, z), walk.gives(rest, n, r, ts, os, x, w, k, z, o)); \{None: gives.if(False{}, Nil{}, p, n, L.Walk(rest, n, r), x, w, not.free.in(ts, p, x, i, z), walk.gives(rest, n, r, ts, os, x, w, k, z, o)); \{}}} : @m2: L.Old() -> A.Gives(Lk.Part.patch(m2, p, n, L.Walk(rest, n, r)), x, w)}(m)

def free.fills(b: Bool, t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, o: A.Gives(r, x, Filler())) -> A.Gives(Lk.Slot.free.if(b, t, i, r), x, Filler()):
  match b t:
    case True{} Lk.Slot.free{}:
      o
    case _ Lk.Slot.fn{_}:
      o
    case False{} Lk.Slot.free{}:
      (By.bool(U32.is_eq(x, i), b2 => L1.When(b2, {Filler() == Filler() : A.Bs()}), {==}, Unit{}), o)
def frees.fills(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +x: U32, o: A.Gives(r, x, Filler())) -> A.Gives(Lk.Slots.frees(ss, ts, i, r), x, Filler()):
  match ss ts:
    case _ Nil{}:
      o
    case Nil{} Con{+t, +more}:
      free.fills(False{}, t, i, Lk.Slots.frees(ss, more, U32.inc(i), r), x, frees.fills(ss, more, U32.inc(i), r, x, o))
    case Con{+s, +rest} Con{+t, +more}:
      free.fills(Lk.Slot.is_same(s, t), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), x, frees.fills(rest, more, U32.inc(i), r, x, o))

def fills.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, o: A.Gives(r, x, Filler())) -> A.Gives(Lk.Part.patch.if(b, ss, p, n, r), x, Filler()):
  match b p:
    case True{} Lk.Part{_, _, _}:
      o
    case False{} Lk.Part{_, +k, +ts}:
      (Unit{}, frees.fills(ss, ts, k, r, x, o))

# FACT: all functions that come with the parts are fillers
def walk.fills(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +x: U32, o: A.Gives(r, x, Filler())) -> A.Gives(L.Walk(ws, n, r), x, Filler()):
  match ws:
    case Nil{}:
      o
    case Con{L.Look.at{+m, +p}, +rest}:
      match m:
        case Some{+ss}:
          fills.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, L.Walk(rest, n, r), x, walk.fills(rest, n, r, x, o))
        case None{}:
          fills.if(False{}, Nil{}, p, n, L.Walk(rest, n, r), x, walk.fills(rest, n, r, x, o))

def free.low(b: Bool, t: Lk.Slot, -i: U32, -r: A.Patches(), o: A.Low(r)) -> A.Low(Lk.Slot.free.if(b, t, i, r)):
  match b t:
    case True{} Lk.Slot.free{}:
      o
    case _ Lk.Slot.fn{_}:
      o
    case False{} Lk.Slot.free{}:
      ({==}, o)
def frees.low(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), o: A.Low(r)) -> A.Low(Lk.Slots.frees(ss, ts, i, r)):
  match ss ts:
    case _ Nil{}:
      o
    case Nil{} Con{+t, +more}:
      free.low(False{}, t, i, Lk.Slots.frees(ss, more, U32.inc(i), r), frees.low(ss, more, U32.inc(i), r, o))
    case Con{+s, +rest} Con{+t, +more}:
      free.low(Lk.Slot.is_same(s, t), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), frees.low(rest, more, U32.inc(i), r, o))

def low.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), o: A.Low(r)) -> A.Low(Lk.Part.patch.if(b, ss, p, n, r)):
  match b p:
    case True{} Lk.Part{_, _, _}:
      o
    case False{} Lk.Part{_, +k, +ts}:
      ({==}, frees.low(ss, ts, k, r, o))

# FACT: the looks send no head
def walk.low(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), o: A.Low(r)) -> A.Low(L.Walk(ws, n, r)):
  match ws:
    case Nil{}:
      o
    case Con{L.Look.at{+m, +p}, +rest}:
      match m:
        case Some{+ss}:
          low.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, L.Walk(rest, n, r), walk.low(rest, n, r, o))
        case None{}:
          low.if(False{}, Nil{}, p, n, L.Walk(rest, n, r), walk.low(rest, n, r, o))
