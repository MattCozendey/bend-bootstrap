# The host: what the looks of a step send
# =======================================
#
# A part of the new program is among the patches, or it was there with the same numbers
# (from.res). A number that is free now gets a function that does nothing, or it was free
# (from.fill). The patches say nothing else of the parts (walk.only, walk.fills, walk.gives).

import Base
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Link/proofs/num_order.bend as O
import ../../../Compiler/Link/proofs/num_func.bend as F
import ../../../Compiler/shared/wasm/kit.bend as K
import ./host_at.bend as A
import ./host_looks.bend as L

def u32.refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(a, a), EQ{}, O.u32.refl(a)) : {Cmp.is_eq(_) == True{} : Bool}
  {==}

def or.r(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# The same numbers
# ----------------

# p has the place and the first number of q, and the same functions at its numbers
def Alike(p: Lk.Part, q: Lk.Part) -> Data:
  match p q:
    case Lk.Part{j, i, ss} Lk.Part{k, x, ts}:
      K.P2({j == k : U32}, K.P2({i == x : U32}, {Lk.Slots.are_same(ss, ts) == True{} : Bool}))

def slot.refl(s: Lk.Slot) -> {Lk.Slot.is_same(s, s) == True{} : Bool}:
  match s:
    case Lk.Slot.free{}:
      {==}
    case Lk.Slot.fn{+f}:
      %Equal.sym(Cmp, Lk.Func.cmp(f, f), EQ{}, F.refl(f)) : {Bool.and(Cmp.is_eq(_), U32.is_eq(Lk.Func.type(f), Lk.Func.type(f))) == True{} : Bool}
      u32.refl(Lk.Func.type(f))

def slots.refl(ss: L.Slots()) -> {Lk.Slots.are_same(ss, ss) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      K.and.i(Lk.Slot.is_same(s, s), Lk.Slots.are_same(rest, rest), slot.refl(s), slots.refl(rest))

def alike.refl(q: Lk.Part) -> Alike(q, q):
  match q:
    case Lk.Part{_, _, +ss}:
      ({==}, ({==}, slots.refl(ss)))

# a part of os was like q
def Was(+os: L.Parts(), +q: Lk.Part) -> Data:
  Sigma<&2, &2, Lk.Part, p => K.P2(L.In(os, p), Alike(p, q))>

def Res(+qs: A.Patches(), +os: L.Parts(), +q: Lk.Part) -> Data:
  Either<&2, &2, {A.Sends(qs, A.Index(q)) == True{} : Bool}, Was(os, q)>

# Fillers
# -------

def free.sends(b: Bool, t: Lk.Slot, -i: U32, -r: A.Patches(), -j: U32) -> {A.Sends(Lk.Slot.free.if(b, t, i, r), j) == A.Sends(r, j) : Bool}:
  match b t:
    case True{} Lk.Slot.free{}:
      {==}
    case True{} Lk.Slot.fn{_}:
      {==}
    case False{} Lk.Slot.free{}:
      {==}
    case False{} Lk.Slot.fn{_}:
      {==}

def frees.sends(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +j: U32) -> {A.Sends(Lk.Slots.frees(ss, ts, i, r), j) == A.Sends(r, j) : Bool}:
  match ss ts:
    case Nil{} Nil{}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Nil{} Con{+t, +more}:
      +q = Lk.Slots.frees(Nil{}, more, U32.inc(i), r)
      Equal.trans(Bool, A.Sends(Lk.Slot.free.if(False{}, t, i, q), j), A.Sends(q, j), A.Sends(r, j), free.sends(False{}, t, i, q, j), frees.sends(Nil{}, more, U32.inc(i), r, j))
    case Con{+s, +rest} Con{+t, +more}:
      +q = Lk.Slots.frees(rest, more, U32.inc(i), r)
      Equal.trans(Bool, A.Sends(Lk.Slot.free.if(Lk.Slot.is_same(s, t), t, i, q), j), A.Sends(q, j), A.Sends(r, j), free.sends(Lk.Slot.is_same(s, t), t, i, q, j), frees.sends(rest, more, U32.inc(i), r, j))

# One look
# --------

# the part q, whose numbers were ss
def Before(q: Lk.Part, ss: L.Slots()) -> Lk.Part:
  match q:
    case Lk.Part{j, i, _}:
      Lk.Part{j, i, ss}

def look.if(b: Bool, +ss: L.Slots(), q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), i: L.In(os, Before(q, ss)), e: {Lk.Slots.are_same(ss, Lk.Part.slots(q)) == b : Bool}) -> Res(Lk.Part.patch.if(b, ss, q, n, r), os, q):
  match b q:
    case True{} Lk.Part{+j, +x, +ts}:
      Inr{(Lk.Part{j, x, ss}, (i, ({==}, ({==}, e))))}
    case False{} Lk.Part{+j, +x, +ts}:
      Inl{(%Equal.sym(Bool, U32.is_eq(j, j), True{}, u32.refl(j)) : {Bool.or(_, A.Sends(Lk.Slots.frees(ss, ts, x, r), j)) == True{} : Bool}; {==})}

def had.before(+ss: L.Slots(), +os: L.Parts(), q: Lk.Part, h: L.Had(Some{ss}, os, q)) -> L.In(os, Before(q, ss)):
  match q:
    case Lk.Part{_, _, _}:
      h

def look.new(q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts()) -> Res(Lk.Part.patch.if(False{}, Nil{}, q, n, r), os, q):
  match q:
    case Lk.Part{+j, +x, +ts}:
      Inl{(%Equal.sym(Bool, U32.is_eq(j, j), True{}, u32.refl(j)) : {Bool.or(_, A.Sends(Lk.Slots.frees(Nil{}, ts, x, r), j)) == True{} : Bool}; {==})}

def look.res(m: L.Old(), +q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), h: L.Had(m, os, q)) -> Res(Lk.Part.patch(m, q, n, r), os, q):
  match m:
    case Some{+ss}:
      look.if(Lk.Slots.are_same(ss, Lk.Part.slots(q)), ss, q, n, r, os, had.before(ss, os, q, h), {==})
    case None{}:
      look.new(q, n, r, os)

def up.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +j: U32, h: {A.Sends(r, j) == True{} : Bool}) -> {A.Sends(Lk.Part.patch.if(b, ss, p, n, r), j) == True{} : Bool}:
  match b p:
    case True{} Lk.Part{_, _, _}:
      h
    case False{} Lk.Part{+i, +x, +ts}:
      or.r(U32.is_eq(j, i), A.Sends(Lk.Slots.frees(ss, ts, x, r), j), (%Equal.sym(Bool, A.Sends(Lk.Slots.frees(ss, ts, x, r), j), A.Sends(r, j), frees.sends(ss, ts, x, r, j)) : {_ == True{} : Bool}; h))

def look.up(m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +j: U32, h: {A.Sends(r, j) == True{} : Bool}) -> {A.Sends(Lk.Part.patch(m, p, n, r), j) == True{} : Bool}:
  match m:
    case Some{+ss}:
      up.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, r, j, h)
    case None{}:
      up.if(False{}, Nil{}, p, n, r, j, h)

def res.up(+m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +q: Lk.Part, h: Res(r, os, q)) -> Res(Lk.Part.patch(m, p, n, r), os, q):
  match h:
    case Inl{e}:
      Inl{look.up(m, p, n, r, A.Index(q), e)}
    case Inr{w}:
      Inr{w}

# All looks
# ---------

def walk.res(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, s: L.Seen(ws, q), f: L.Fair(ws, ts, os)) -> Res(L.Walk(ws, n, r), os, q):
  match ws s:
    case Nil{} +e:
      K.ff(Res(r, os, q), e)
    case Con{L.Look.at{+m, +p}, +rest} Inl{e}:
      (g, _) = f
      (_, w) = g
      %e : Res(Lk.Part.patch(m, p, n, L.Walk(rest, n, r)), os, _)
      look.res(m, p, n, L.Walk(rest, n, r), os, w)
    case Con{L.Look.at{+m, +p}, +rest} Inr{s2}:
      (_, k) = f
      res.up(m, p, n, L.Walk(rest, n, r), os, q, walk.res(rest, n, r, ts, os, q, s2, k))

# FACT: a part is among the patches, or it was there
def from.res(+ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, f: L.Fair(ws, ts, os), h: L.From(ws, os, q)) -> Res(L.Walk(ws, n, r), os, q):
  match h:
    case Inl{s}:
      walk.res(ws, n, r, ts, os, q, s, f)
    case Inr{i}:
      Inr{(q, (i, alike.refl(q)))}

# One part for a place
# --------------------

# a part of ts with the place of q is q
def Uniq(ts: L.Parts(), +q: Lk.Part) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      K.P2(A.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), Uniq(rest, q))

def uniq.in(ts: L.Parts(), +p: Lk.Part, +q: Lk.Part, i: L.In(ts, p), u: Uniq(ts, q)) -> A.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}):
  match ts i:
    case Nil{} +e:
      K.ff(A.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), e)
    case Con{+p0, +rest} Inl{e}:
      (a, _) = u
      %e : A.When(U32.is_eq(A.Index(q), A.Index(_)), {_ == q : Lk.Part})
      a
    case Con{+p0, +rest} Inr{j}:
      (_, b) = u
      uniq.in(rest, p, q, j, b)

def when.names(b: Bool, -p: Lk.Part, -q: Lk.Part, -n: Lk.Naming, u: A.When(b, {p == q : Lk.Part})) -> A.When(b, K.P2({p == q : Lk.Part}, {n == n : Lk.Naming})):
  match b:
    case True{}:
      (u, {==})
    case False{}:
      Unit{}

def free.only(b: Bool, t: Lk.Slot, -i: U32, -r: A.Patches(), -q: Lk.Part, -n: Lk.Naming, o: A.Only(r, q, n)) -> A.Only(Lk.Slot.free.if(b, t, i, r), q, n):
  match b t:
    case True{} Lk.Slot.free{}:
      o
    case True{} Lk.Slot.fn{_}:
      o
    case False{} Lk.Slot.free{}:
      (Unit{}, o)
    case False{} Lk.Slot.fn{_}:
      o

def frees.only(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +q: Lk.Part, +n: Lk.Naming, o: A.Only(r, q, n)) -> A.Only(Lk.Slots.frees(ss, ts, i, r), q, n):
  match ss ts:
    case Nil{} Nil{}:
      o
    case Con{_, _} Nil{}:
      o
    case Nil{} Con{+t, +more}:
      free.only(False{}, t, i, Lk.Slots.frees(Nil{}, more, U32.inc(i), r), q, n, frees.only(Nil{}, more, U32.inc(i), r, q, n, o))
    case Con{+s, +rest} Con{+t, +more}:
      free.only(Lk.Slot.is_same(s, t), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), q, n, frees.only(rest, more, U32.inc(i), r, q, n, o))

def only.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +q: Lk.Part, u: A.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), o: A.Only(r, q, n)) -> A.Only(Lk.Part.patch.if(b, ss, p, n, r), q, n):
  match b p:
    case True{} Lk.Part{_, _, _}:
      o
    case False{} Lk.Part{+j, +x, +ts}:
      (when.names(U32.is_eq(A.Index(q), j), Lk.Part{j, x, ts}, q, n, u), frees.only(ss, ts, x, r, q, n, o))

def look.only(m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +q: Lk.Part, u: A.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), o: A.Only(r, q, n)) -> A.Only(Lk.Part.patch(m, p, n, r), q, n):
  match m:
    case Some{+ss}:
      only.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, r, q, u, o)
    case None{}:
      only.if(False{}, Nil{}, p, n, r, q, u, o)

# FACT: a patch for the place of q is q
def walk.only(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, f: L.Fair(ws, ts, os), +u: Uniq(ts, q), o: A.Only(r, q, n)) -> A.Only(L.Walk(ws, n, r), q, n):
  match ws:
    case Nil{}:
      o
    case Con{L.Look.at{+m, +p}, +rest}:
      (g, k) = f
      (i, _) = g
      look.only(m, p, n, L.Walk(rest, n, r), q, uniq.in(ts, p, q, i, u), walk.only(rest, n, r, ts, os, q, k, u, o))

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
  Sigma<&2, &2, Lk.Part, p => K.P2(L.In(os, p), {Part.frees(p, x) == True{} : Bool})>

def Fill(+qs: A.Patches(), +os: L.Parts(), +x: U32) -> Data:
  Either<&2, &2, {A.Makes(qs, x) == True{} : Bool}, WasFree(os, x)>

def same.free(s: Lk.Slot, t: Lk.Slot, -i: U32, -x: U32, h: {Lk.Slot.is_same(s, t) == True{} : Bool}) -> {Slot.frees(s, i, x) == Slot.frees(t, i, x) : Bool}:
  match s t:
    case Lk.Slot.free{} Lk.Slot.free{}:
      {==}
    case Lk.Slot.fn{_} Lk.Slot.fn{_}:
      {==}
    case Lk.Slot.free{} Lk.Slot.fn{_}:
      K.ff({Slot.frees(Lk.Slot.free{}, i, x) == False{} : Bool}, h)
    case Lk.Slot.fn{_} Lk.Slot.free{}:
      K.ff({False{} == Slot.frees(Lk.Slot.free{}, i, x) : Bool}, h)

def same.frees(ss: L.Slots(), ts: L.Slots(), +i: U32, +x: U32, h: {Lk.Slots.are_same(ss, ts) == True{} : Bool}) -> {Frees(ss, i, x) == Frees(ts, i, x) : Bool}:
  match ss ts:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+t, +more}:
      K.ff({False{} == Frees(Con{t, more}, i, x) : Bool}, h)
    case Con{+s, +rest} Nil{}:
      K.ff({Frees(Con{s, rest}, i, x) == False{} : Bool}, h)
    case Con{+s, +rest} Con{+t, +more}:
      +h0 = h
      %same.free(s, t, i, x, K.and.l(Lk.Slot.is_same(s, t), Lk.Slots.are_same(rest, more), h0)) : {Bool.or(Slot.frees(s, i, x), Frees(rest, U32.inc(i), x)) == Bool.or(_, Frees(more, U32.inc(i), x)) : Bool}
      %same.frees(rest, more, U32.inc(i), x, K.and.r(Lk.Slot.is_same(s, t), Lk.Slots.are_same(rest, more), h0)) : {Bool.or(Slot.frees(s, i, x), Frees(rest, U32.inc(i), x)) == Bool.or(Slot.frees(s, i, x), _) : Bool}
      {==}

# c: whether x is the number of the slot; m: it is among the later patches; o: it was free
# later; f: it is free later
def sent.free(c: Bool, +m: Bool, +o: Bool, -f: Bool, h: {Bool.or(c, f) == True{} : Bool}, ih: {f == True{} : Bool} -> Either<&2, &2, {m == True{} : Bool}, {o == True{} : Bool}>) -> Either<&2, &2, {Bool.or(c, m) == True{} : Bool}, {o == True{} : Bool}>:
  match c:
    case True{}:
      Inl{{==}}
    case False{}:
      ih(h)

def stay.free(c: Bool, +m: Bool, +o: Bool, -f: Bool, h: {Bool.or(c, f) == True{} : Bool}, ih: {f == True{} : Bool} -> Either<&2, &2, {m == True{} : Bool}, {o == True{} : Bool}>) -> Either<&2, &2, {m == True{} : Bool}, {Bool.or(c, o) == True{} : Bool}>:
  match c:
    case True{}:
      Inr{{==}}
    case False{}:
      ih(h)

def past.free(+c: Bool, -m: Bool, +o: Bool, h: Either<&2, &2, {m == True{} : Bool}, {o == True{} : Bool}>) -> Either<&2, &2, {m == True{} : Bool}, {Bool.or(c, o) == True{} : Bool}>:
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{or.r(c, o, e)}

# r: the patches of the later slots; f: x is a free number of the later slots
def slot.fill(b: Bool, s: Lk.Slot, t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, +o: Bool, -f: Bool, eb: {Lk.Slot.is_same(s, t) == b : Bool}, h: {Bool.or(Slot.frees(t, i, x), f) == True{} : Bool},
  ih: {f == True{} : Bool} -> Either<&2, &2, {A.Makes(r, x) == True{} : Bool}, {o == True{} : Bool}>) -> Either<&2, &2, {A.Makes(Lk.Slot.free.if(b, t, i, r), x) == True{} : Bool}, {Bool.or(Slot.frees(s, i, x), o) == True{} : Bool}>:
  match b s t:
    case True{} Lk.Slot.free{} Lk.Slot.free{}:
      stay.free(U32.is_eq(x, i), A.Makes(r, x), o, f, h, ih)
    case False{} Lk.Slot.free{} Lk.Slot.free{}:
      K.ft(Either<&2, &2, {A.Makes(Lk.Slot.free.if(False{}, Lk.Slot.free{}, i, r), x) == True{} : Bool}, {Bool.or(Slot.frees(Lk.Slot.free{}, i, x), o) == True{} : Bool}>, eb)
    case True{} Lk.Slot.fn{+g} Lk.Slot.free{}:
      K.ff(Either<&2, &2, {A.Makes(Lk.Slot.free.if(True{}, Lk.Slot.free{}, i, r), x) == True{} : Bool}, {Bool.or(Slot.frees(Lk.Slot.fn{g}, i, x), o) == True{} : Bool}>, eb)
    case False{} Lk.Slot.fn{_} Lk.Slot.free{}:
      sent.free(U32.is_eq(x, i), A.Makes(r, x), o, f, h, ih)
    case True{} Lk.Slot.free{} Lk.Slot.fn{_}:
      past.free(U32.is_eq(x, i), A.Makes(r, x), o, ih(h))
    case False{} Lk.Slot.free{} Lk.Slot.fn{_}:
      past.free(U32.is_eq(x, i), A.Makes(r, x), o, ih(h))
    case True{} Lk.Slot.fn{_} Lk.Slot.fn{_}:
      ih(h)
    case False{} Lk.Slot.fn{_} Lk.Slot.fn{_}:
      ih(h)

def new.fill(t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, -f: Bool, h: {Bool.or(Slot.frees(t, i, x), f) == True{} : Bool}, ih: {f == True{} : Bool} -> Either<&2, &2, {A.Makes(r, x) == True{} : Bool}, {False{} == True{} : Bool}>) ->
  Either<&2, &2, {A.Makes(Lk.Slot.free.if(False{}, t, i, r), x) == True{} : Bool}, {False{} == True{} : Bool}>:
  match t:
    case Lk.Slot.free{}:
      sent.free(U32.is_eq(x, i), A.Makes(r, x), False{}, f, h, ih)
    case Lk.Slot.fn{_}:
      ih(h)

# a number that is free now gets a filler, or it was free
def frees.fill(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +x: U32, h: {Frees(ts, i, x) == True{} : Bool}) -> Either<&2, &2, {A.Makes(Lk.Slots.frees(ss, ts, i, r), x) == True{} : Bool}, {Frees(ss, i, x) == True{} : Bool}>:
  match ss ts:
    case Nil{} Nil{}:
      K.ff(Either<&2, &2, {A.Makes(r, x) == True{} : Bool}, {False{} == True{} : Bool}>, h)
    case Con{+s, +rest} Nil{}:
      K.ff(Either<&2, &2, {A.Makes(r, x) == True{} : Bool}, {Frees(Con{s, rest}, i, x) == True{} : Bool}>, h)
    case Nil{} Con{+t, +more}:
      new.fill(t, i, Lk.Slots.frees(Nil{}, more, U32.inc(i), r), x, Frees(more, U32.inc(i), x), h, g => frees.fill(Nil{}, more, U32.inc(i), r, x, g))
    case Con{+s, +rest} Con{+t, +more}:
      slot.fill(Lk.Slot.is_same(s, t), s, t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), x, Frees(rest, U32.inc(i), x), Frees(more, U32.inc(i), x), {==}, h, g => frees.fill(rest, more, U32.inc(i), r, x, g))

# One look, for free numbers
# --------------------------

def fill.sent(+j: U32, +k: U32, +ss: L.Slots(), -m: Bool, +os: L.Parts(), +x: U32, i: L.In(os, Lk.Part{j, k, ss}), h: Either<&2, &2, {m == True{} : Bool}, {Frees(ss, k, x) == True{} : Bool}>) -> Either<&2, &2, {m == True{} : Bool}, WasFree(os, x)>:
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{(Lk.Part{j, k, ss}, (i, e))}

def fill.if(b: Bool, +ss: L.Slots(), q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +x: U32, h: {Part.frees(q, x) == True{} : Bool}, i: L.In(os, Before(q, ss)), e: {Lk.Slots.are_same(ss, Lk.Part.slots(q)) == b : Bool}) -> Fill(Lk.Part.patch.if(b, ss, q, n, r), os, x):
  match b q:
    case True{} Lk.Part{+j, +k, +ts}:
      Inr{(Lk.Part{j, k, ss}, (i, (%Equal.sym(Bool, Frees(ss, k, x), Frees(ts, k, x), same.frees(ss, ts, k, x, e)) : {_ == True{} : Bool}; h)))}
    case False{} Lk.Part{+j, +k, +ts}:
      fill.sent(j, k, ss, A.Makes(Lk.Slots.frees(ss, ts, k, r), x), os, x, i, frees.fill(ss, ts, k, r, x, h))

def fill.none(-m: Bool, +os: L.Parts(), +x: U32, h: Either<&2, &2, {m == True{} : Bool}, {False{} == True{} : Bool}>) -> Either<&2, &2, {m == True{} : Bool}, WasFree(os, x)>:
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      K.ff(Either<&2, &2, {m == True{} : Bool}, WasFree(os, x)>, e)

def fill.new(q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +x: U32, h: {Part.frees(q, x) == True{} : Bool}) -> Fill(Lk.Part.patch.if(False{}, Nil{}, q, n, r), os, x):
  match q:
    case Lk.Part{+j, +k, +ts}:
      fill.none(A.Makes(Lk.Slots.frees(Nil{}, ts, k, r), x), os, x, frees.fill(Nil{}, ts, k, r, x, h))

def look.fill(m: L.Old(), +q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +x: U32, h: {Part.frees(q, x) == True{} : Bool}, w: L.Had(m, os, q)) -> Fill(Lk.Part.patch(m, q, n, r), os, x):
  match m:
    case Some{+ss}:
      fill.if(Lk.Slots.are_same(ss, Lk.Part.slots(q)), ss, q, n, r, os, x, h, had.before(ss, os, q, w), {==})
    case None{}:
      fill.new(q, n, r, os, x, h)

def free.makes(b: Bool, t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, h: {A.Makes(r, x) == True{} : Bool}) -> {A.Makes(Lk.Slot.free.if(b, t, i, r), x) == True{} : Bool}:
  match b t:
    case True{} Lk.Slot.free{}:
      h
    case True{} Lk.Slot.fn{_}:
      h
    case False{} Lk.Slot.free{}:
      or.r(U32.is_eq(x, i), A.Makes(r, x), h)
    case False{} Lk.Slot.fn{_}:
      h

def frees.makes(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +x: U32, h: {A.Makes(r, x) == True{} : Bool}) -> {A.Makes(Lk.Slots.frees(ss, ts, i, r), x) == True{} : Bool}:
  match ss ts:
    case Nil{} Nil{}:
      h
    case Con{_, _} Nil{}:
      h
    case Nil{} Con{+t, +more}:
      free.makes(False{}, t, i, Lk.Slots.frees(Nil{}, more, U32.inc(i), r), x, frees.makes(Nil{}, more, U32.inc(i), r, x, h))
    case Con{+s, +rest} Con{+t, +more}:
      free.makes(Lk.Slot.is_same(s, t), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), x, frees.makes(rest, more, U32.inc(i), r, x, h))

def makes.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, h: {A.Makes(r, x) == True{} : Bool}) -> {A.Makes(Lk.Part.patch.if(b, ss, p, n, r), x) == True{} : Bool}:
  match b p:
    case True{} Lk.Part{_, _, _}:
      h
    case False{} Lk.Part{_, +k, +ts}:
      frees.makes(ss, ts, k, r, x, h)

def look.makes(m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, h: {A.Makes(r, x) == True{} : Bool}) -> {A.Makes(Lk.Part.patch(m, p, n, r), x) == True{} : Bool}:
  match m:
    case Some{+ss}:
      makes.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, r, x, h)
    case None{}:
      makes.if(False{}, Nil{}, p, n, r, x, h)

# FACT: a function that is sent after the parts is sent
def walk.makes(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +x: U32, h: {A.Makes(r, x) == True{} : Bool}) -> {A.Makes(L.Walk(ws, n, r), x) == True{} : Bool}:
  match ws:
    case Nil{}:
      h
    case Con{L.Look.at{+m, +p}, +rest}:
      look.makes(m, p, n, L.Walk(rest, n, r), x, walk.makes(rest, n, r, x, h))

def fill.up(+m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +x: U32, h: Fill(r, os, x)) -> Fill(Lk.Part.patch(m, p, n, r), os, x):
  match h:
    case Inl{e}:
      Inl{look.makes(m, p, n, r, x, e)}
    case Inr{w}:
      Inr{w}

def seen.fill(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, +x: U32, +e: {Part.frees(q, x) == True{} : Bool}, s: L.Seen(ws, q), f: L.Fair(ws, ts, os)) -> Fill(L.Walk(ws, n, r), os, x):
  match ws s:
    case Nil{} +z:
      K.ff(Fill(r, os, x), z)
    case Con{L.Look.at{+m, +p}, +rest} Inl{+i}:
      (g, _) = f
      (_, w) = g
      look.fill(m, p, n, L.Walk(rest, n, r), os, x, (%Equal.sym(Lk.Part, p, q, i) : {Part.frees(_, x) == True{} : Bool}; e), w)
    case Con{L.Look.at{+m, +p}, +rest} Inr{s2}:
      (_, k) = f
      fill.up(m, p, n, L.Walk(rest, n, r), os, x, seen.fill(rest, n, r, ts, os, q, x, e, s2, k))

# FACT: a free number of the part q gets a filler, or it was free
def from.fill(+ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, +x: U32, +e: {Part.frees(q, x) == True{} : Bool}, h: L.From(ws, os, q), f: L.Fair(ws, ts, os)) -> Fill(L.Walk(ws, n, r), os, x):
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

def when.refl(b: Bool, -w: A.Bs()) -> A.When(b, {w == w : A.Bs()}):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def when.not(b: Bool, -p: Data, h: {b == False{} : Bool}) -> A.When(b, p):
  match b:
    case True{}:
      K.ft(p, h)
    case False{}:
      Unit{}

def or.no.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def or.no.r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

# w is the filler, or x is not the number of the slot
def free.gives(b: Bool, t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, +w: A.Bs(), z: {Slot.frees(t, i, x) == False{} : Bool}, o: A.Gives(r, x, w)) -> A.Gives(Lk.Slot.free.if(b, t, i, r), x, w):
  match b t:
    case True{} Lk.Slot.free{}:
      o
    case True{} Lk.Slot.fn{_}:
      o
    case False{} Lk.Slot.free{}:
      (when.not(U32.is_eq(x, i), {Filler() == w : A.Bs()}, z), o)
    case False{} Lk.Slot.fn{_}:
      o

def frees.gives(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +x: U32, +w: A.Bs(), +z: {Frees(ts, i, x) == False{} : Bool}, o: A.Gives(r, x, w)) -> A.Gives(Lk.Slots.frees(ss, ts, i, r), x, w):
  match ss ts:
    case Nil{} Nil{}:
      o
    case Con{_, _} Nil{}:
      o
    case Nil{} Con{+t, +more}:
      free.gives(False{}, t, i, Lk.Slots.frees(Nil{}, more, U32.inc(i), r), x, w, or.no.l(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), frees.gives(Nil{}, more, U32.inc(i), r, x, w, or.no.r(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), o))
    case Con{+s, +rest} Con{+t, +more}:
      free.gives(Lk.Slot.is_same(s, t), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), x, w, or.no.l(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), frees.gives(rest, more, U32.inc(i), r, x, w, or.no.r(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), o))

def gives.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, +w: A.Bs(), +z: {Part.frees(p, x) == False{} : Bool}, o: A.Gives(r, x, w)) -> A.Gives(Lk.Part.patch.if(b, ss, p, n, r), x, w):
  match b p:
    case True{} Lk.Part{_, _, _}:
      o
    case False{} Lk.Part{_, +k, +ts}:
      (Unit{}, frees.gives(ss, ts, k, r, x, w, z, o))

def look.gives(m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, +w: A.Bs(), +z: {Part.frees(p, x) == False{} : Bool}, o: A.Gives(r, x, w)) -> A.Gives(Lk.Part.patch(m, p, n, r), x, w):
  match m:
    case Some{+ss}:
      gives.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, r, x, w, z, o)
    case None{}:
      gives.if(False{}, Nil{}, p, n, r, x, w, z, o)

# x is no free number of the parts ts
def NotFree(ts: L.Parts(), +x: U32) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2({Part.frees(p, x) == False{} : Bool}, NotFree(rest, x))

def not.free.in(ts: L.Parts(), +p: Lk.Part, +x: U32, i: L.In(ts, p), z: NotFree(ts, x)) -> {Part.frees(p, x) == False{} : Bool}:
  match ts i:
    case Nil{} +e:
      K.ff({Part.frees(p, x) == False{} : Bool}, e)
    case Con{+p0, +rest} Inl{e}:
      (a, _) = z
      %e : {Part.frees(_, x) == False{} : Bool}
      a
    case Con{+p0, +rest} Inr{j}:
      (_, b) = z
      not.free.in(rest, p, x, j, b)

# FACT: the fillers say nothing of a number that is not free
def walk.gives(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +x: U32, +w: A.Bs(), f: L.Fair(ws, ts, os), +z: NotFree(ts, x), o: A.Gives(r, x, w)) -> A.Gives(L.Walk(ws, n, r), x, w):
  match ws:
    case Nil{}:
      o
    case Con{L.Look.at{+m, +p}, +rest}:
      (g, k) = f
      (i, _) = g
      look.gives(m, p, n, L.Walk(rest, n, r), x, w, not.free.in(ts, p, x, i, z), walk.gives(rest, n, r, ts, os, x, w, k, z, o))

def free.fills(b: Bool, t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, o: A.Gives(r, x, Filler())) -> A.Gives(Lk.Slot.free.if(b, t, i, r), x, Filler()):
  match b t:
    case True{} Lk.Slot.free{}:
      o
    case True{} Lk.Slot.fn{_}:
      o
    case False{} Lk.Slot.free{}:
      (when.refl(U32.is_eq(x, i), Filler()), o)
    case False{} Lk.Slot.fn{_}:
      o

def frees.fills(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +x: U32, o: A.Gives(r, x, Filler())) -> A.Gives(Lk.Slots.frees(ss, ts, i, r), x, Filler()):
  match ss ts:
    case Nil{} Nil{}:
      o
    case Con{_, _} Nil{}:
      o
    case Nil{} Con{+t, +more}:
      free.fills(False{}, t, i, Lk.Slots.frees(Nil{}, more, U32.inc(i), r), x, frees.fills(Nil{}, more, U32.inc(i), r, x, o))
    case Con{+s, +rest} Con{+t, +more}:
      free.fills(Lk.Slot.is_same(s, t), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), x, frees.fills(rest, more, U32.inc(i), r, x, o))

def fills.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, o: A.Gives(r, x, Filler())) -> A.Gives(Lk.Part.patch.if(b, ss, p, n, r), x, Filler()):
  match b p:
    case True{} Lk.Part{_, _, _}:
      o
    case False{} Lk.Part{_, +k, +ts}:
      (Unit{}, frees.fills(ss, ts, k, r, x, o))

def look.fills(m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, o: A.Gives(r, x, Filler())) -> A.Gives(Lk.Part.patch(m, p, n, r), x, Filler()):
  match m:
    case Some{+ss}:
      fills.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, r, x, o)
    case None{}:
      fills.if(False{}, Nil{}, p, n, r, x, o)

# FACT: all functions that come with the parts are fillers
def walk.fills(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +x: U32, o: A.Gives(r, x, Filler())) -> A.Gives(L.Walk(ws, n, r), x, Filler()):
  match ws:
    case Nil{}:
      o
    case Con{L.Look.at{+m, +p}, +rest}:
      look.fills(m, p, n, L.Walk(rest, n, r), x, walk.fills(rest, n, r, x, o))

def free.low(b: Bool, t: Lk.Slot, -i: U32, -r: A.Patches(), o: A.Low(r)) -> A.Low(Lk.Slot.free.if(b, t, i, r)):
  match b t:
    case True{} Lk.Slot.free{}:
      o
    case True{} Lk.Slot.fn{_}:
      o
    case False{} Lk.Slot.free{}:
      ({==}, o)
    case False{} Lk.Slot.fn{_}:
      o

def frees.low(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), o: A.Low(r)) -> A.Low(Lk.Slots.frees(ss, ts, i, r)):
  match ss ts:
    case Nil{} Nil{}:
      o
    case Con{_, _} Nil{}:
      o
    case Nil{} Con{+t, +more}:
      free.low(False{}, t, i, Lk.Slots.frees(Nil{}, more, U32.inc(i), r), frees.low(Nil{}, more, U32.inc(i), r, o))
    case Con{+s, +rest} Con{+t, +more}:
      free.low(Lk.Slot.is_same(s, t), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), frees.low(rest, more, U32.inc(i), r, o))

def low.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), o: A.Low(r)) -> A.Low(Lk.Part.patch.if(b, ss, p, n, r)):
  match b p:
    case True{} Lk.Part{_, _, _}:
      o
    case False{} Lk.Part{_, +k, +ts}:
      ({==}, frees.low(ss, ts, k, r, o))

def look.low(m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), o: A.Low(r)) -> A.Low(Lk.Part.patch(m, p, n, r)):
  match m:
    case Some{+ss}:
      low.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, r, o)
    case None{}:
      low.if(False{}, Nil{}, p, n, r, o)

# FACT: the looks send no head
def walk.low(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), o: A.Low(r)) -> A.Low(L.Walk(ws, n, r)):
  match ws:
    case Nil{}:
      o
    case Con{L.Look.at{+m, +p}, +rest}:
      look.low(m, p, n, L.Walk(rest, n, r), walk.low(rest, n, r, o))
