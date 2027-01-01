# The host: what the looks of a step send
# =======================================
#
# A part of the new program is among the patches, or it was there with the same numbers
# (from.res). A number that is free now gets a function that does nothing, or it was free
# (from.fill). The patches say nothing else of the parts (walk.only, walk.fills, walk.gives).

import Base
import ../../../Shared/proofs/numop.bend as Qo
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/proofs/num_func.bend as F
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Bo
import ./host_at.bend as A
import ./host_looks.bend as L

def or.r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}: Bo.or.r(a, b, h)

# Generic patch-stream preservation across frees / patch / walk
# -------------------------------------------------------------

def Filler() -> A.Bs(): Ob.Body.bytes(Ob.Body.filler(), Lk.Rows.none(), Nil{})

def free.keep(~C: Data, ~P: C -> A.Patches() -> Type,
  ~on_fn: @+c: C -> @+i: U32 -> @+r: A.Patches() -> P(c, r) -> P(c, Con{Lk.Free.patch(i), r}),
  +c: C, b: Bool, t: Lk.Slot, +i: U32, +r: A.Patches(), h: P(c, r)) -> P(c, Lk.Slot.free.if(b, t, i, r)):
  match b t:
    case True{} Lk.Slot.free{}: h
    case True{} Lk.Slot.fn{_}: h
    case False{} Lk.Slot.free{}: on_fn(c, i, r, h)
    case False{} Lk.Slot.fn{_}: h

def frees.keep(~C: Data, ~P: C -> A.Patches() -> Type,
  ~on_fn: @+c: C -> @+i: U32 -> @+r: A.Patches() -> P(c, r) -> P(c, Con{Lk.Free.patch(i), r}),
  +c: C, ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), h: P(c, r)) -> P(c, Lk.Slots.frees(ss, ts, i, r)):
  match ss ts:
    case Nil{} Nil{}: h
    case Con{_, _} Nil{}: h
    case Nil{} Con{+t, +more}: free.keep(~C, ~P, ~on_fn, c, False{}, t, i, Lk.Slots.frees(Nil{}, more, U32.inc(i), r), frees.keep(~C, ~P, ~on_fn, c, Nil{}, more, U32.inc(i), r, h))
    case Con{+s, +rest} Con{+t, +more}: free.keep(~C, ~P, ~on_fn, c, Lk.Slot.was_free(s), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), frees.keep(~C, ~P, ~on_fn, c, rest, more, U32.inc(i), r, h))

def patch.if.keep(~C: Data, ~P: C -> A.Patches() -> Type,
  ~on_fn: @+c: C -> @+i: U32 -> @+r: A.Patches() -> P(c, r) -> P(c, Con{Lk.Free.patch(i), r}),
  ~on_part: @+c: C -> @+p: Lk.Part -> @+n: Lk.Naming -> @+r: A.Patches() -> P(c, r) -> P(c, Con{Lk.Patch.part{p, n}, r}),
  +c: C, b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), h: P(c, r)) -> P(c, Lk.Part.patch.if(b, ss, p, n, r)):
  match b p:
    case True{} Lk.Part{_, _, _}: h
    case False{} Lk.Part{+j, +k, +ts}: on_part(c, Lk.Part{j, k, ts}, n, Lk.Slots.frees(ss, ts, k, r), frees.keep(~C, ~P, ~on_fn, c, ss, ts, k, r, h))

def patch.keep(~C: Data, ~P: C -> A.Patches() -> Type,
  ~on_fn: @+c: C -> @+i: U32 -> @+r: A.Patches() -> P(c, r) -> P(c, Con{Lk.Free.patch(i), r}),
  ~on_part: @+c: C -> @+p: Lk.Part -> @+n: Lk.Naming -> @+r: A.Patches() -> P(c, r) -> P(c, Con{Lk.Patch.part{p, n}, r}),
  +c: C, m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), h: P(c, r)) -> P(c, Lk.Part.patch(m, p, n, r)):
  match m:
    case Some{+ss}: patch.if.keep(~C, ~P, ~on_fn, ~on_part, c, Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, r, h)
    case None{}: patch.if.keep(~C, ~P, ~on_fn, ~on_part, c, False{}, Nil{}, p, n, r, h)

def walk.keep(~C: Data, ~P: C -> A.Patches() -> Type,
  ~on_fn: @+c: C -> @+i: U32 -> @+r: A.Patches() -> P(c, r) -> P(c, Con{Lk.Free.patch(i), r}),
  ~on_part: @+c: C -> @+p: Lk.Part -> @+n: Lk.Naming -> @+r: A.Patches() -> P(c, r) -> P(c, Con{Lk.Patch.part{p, n}, r}),
  +c: C, ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), h: P(c, r)) -> P(c, L.Walk(ws, n, r)):
  match ws:
    case Nil{}: h
    case Con{L.Look.at{+m, +p}, +rest}: patch.keep(~C, ~P, ~on_fn, ~on_part, c, m, p, n, L.Walk(rest, n, r), walk.keep(~C, ~P, ~on_fn, ~on_part, c, rest, n, r, h))

# The same numbers
# ----------------

def Alike(p: Lk.Part, q: Lk.Part) -> Data:
  match p q:
    case Lk.Part{j, i, ss} Lk.Part{k, x, ts}: K.P2({j == k : U32}, K.P2({i == x : U32}, {Lk.Slots.are_same(ss, ts) == True{} : Bool}))

def slot.refl(s: Lk.Slot) -> {Lk.Slot.is_same(s, s) == True{} : Bool}:
  match s:
    case Lk.Slot.free{}: {==}
    case Lk.Slot.fn{+f}:
      %Equal.sym(Bool, Lk.Func.same(f, f), True{}, F.eq.refl(f)) : {Bool.and(_, U32.is_eq(Lk.Func.type(f), Lk.Func.type(f))) == True{} : Bool}
      Qo.eq.same(Lk.Func.type(f))

def same.l(a: Bool, -r: Unit -> Bool, h: {Lk.Same.if(a, r) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, h)

def same.r(a: Bool, -r: Unit -> Bool, h: {Lk.Same.if(a, r) == True{} : Bool}) -> {r(Unit{}) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({r(Unit{}) == True{} : Bool}, h)

def slots.refl(ss: L.Slots()) -> {Lk.Slots.are_same(ss, ss) == True{} : Bool}:
  match ss:
    case Nil{}: {==}
    case Con{+s, +rest}:
      %Equal.sym(Bool, Lk.Slot.is_same(s, s), True{}, slot.refl(s)) : {Lk.Same.if(_, u => Lk.Slots.are_same(rest, rest)) == True{} : Bool}
      slots.refl(rest)

def alike.refl(q: Lk.Part) -> Alike(q, q):
  match q:
    case Lk.Part{_, _, +ss}: ({==}, ({==}, slots.refl(ss)))

def Was(+os: L.Parts(), +q: Lk.Part) -> Data: Sigma<&2, &2, Lk.Part, p => K.P2(L.In(os, p), Alike(p, q))>
def Res(+qs: A.Patches(), +os: L.Parts(), +q: Lk.Part) -> Data: Either<&2, &2, {A.Sends(qs, A.Index(q)) == True{} : Bool}, Was(os, q)>

# One look
# --------

def Before(q: Lk.Part, ss: L.Slots()) -> Lk.Part:
  match q:
    case Lk.Part{j, i, _}: Lk.Part{j, i, ss}

def look.if(b: Bool, +ss: L.Slots(), q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), i: L.In(os, Before(q, ss)), e: {Lk.Slots.are_same(ss, Lk.Part.slots(q)) == b : Bool}) -> Res(Lk.Part.patch.if(b, ss, q, n, r), os, q):
  match b q:
    case True{} Lk.Part{+j, +x, +ts}: Inr{(Lk.Part{j, x, ss}, (i, ({==}, ({==}, e))))}
    case False{} Lk.Part{+j, +x, +ts}: Inl{(%Equal.sym(Bool, U32.is_eq(j, j), True{}, Qo.eq.same(j)) : {Bool.or(_, A.Sends(Lk.Slots.frees(ss, ts, x, r), j)) == True{} : Bool}; {==})}

def had.before(+ss: L.Slots(), +os: L.Parts(), q: Lk.Part, h: L.Had(Some{ss}, os, q)) -> L.In(os, Before(q, ss)):
  match q:
    case Lk.Part{_, _, _}: h

def look.new(q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts()) -> Res(Lk.Part.patch.if(False{}, Nil{}, q, n, r), os, q):
  match q:
    case Lk.Part{+j, +x, +ts}: Inl{(%Equal.sym(Bool, U32.is_eq(j, j), True{}, Qo.eq.same(j)) : {Bool.or(_, A.Sends(Lk.Slots.frees(Nil{}, ts, x, r), j)) == True{} : Bool}; {==})}

def look.res(m: L.Old(), +q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), h: L.Had(m, os, q)) -> Res(Lk.Part.patch(m, q, n, r), os, q):
  match m:
    case Some{+ss}: look.if(Lk.Slots.are_same(ss, Lk.Part.slots(q)), ss, q, n, r, os, had.before(ss, os, q, h), {==})
    case None{}: look.new(q, n, r, os)

def part.sends(+j: U32, p: Lk.Part, -n: Lk.Naming, +r: A.Patches(), h: {A.Sends(r, j) == True{} : Bool}) -> {A.Sends(Con{Lk.Patch.part{p, n}, r}, j) == True{} : Bool}:
  match p:
    case Lk.Part{+i, _, _}: Bo.or.r(U32.is_eq(j, i), A.Sends(r, j), h)

def look.up(+m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +j: U32, h: {A.Sends(r, j) == True{} : Bool}) -> {A.Sends(Lk.Part.patch(m, p, n, r), j) == True{} : Bool}:
  patch.keep(~U32, ~(c => q => {A.Sends(q, c) == True{} : Bool}), ~(+c => +i => +q => x => x), ~(+c => +p0 => +n0 => +q => x => part.sends(c, p0, n0, q, x)), j, m, p, n, r, h)

def res.up(+m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +q: Lk.Part, h: Res(r, os, q)) -> Res(Lk.Part.patch(m, p, n, r), os, q):
  match h:
    case Inl{e}: Inl{look.up(m, p, n, r, A.Index(q), e)}
    case Inr{w}: Inr{w}

# All looks
# ---------

def walk.res(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, s: L.Seen(ws, q), f: L.Fair(ws, ts, os)) -> Res(L.Walk(ws, n, r), os, q):
  match ws s:
    case Nil{} +e: K.ff(Res(r, os, q), e)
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
    case Inl{s}: walk.res(ws, n, r, ts, os, q, s, f)
    case Inr{i}: Inr{(q, (i, alike.refl(q)))}

# One part for a place
# --------------------

def Uniq(ts: L.Parts(), +q: Lk.Part) -> Data:
  match ts:
    case Nil{}: Unit
    case Con{+p, rest}: K.P2(A.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), Uniq(rest, q))

def uniq.in(ts: L.Parts(), +p: Lk.Part, +q: Lk.Part, i: L.In(ts, p), u: Uniq(ts, q)) -> A.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}):
  match ts i:
    case Nil{} +e: K.ff(A.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), e)
    case Con{+p0, +rest} Inl{e}:
      (a, _) = u
      %e : A.When(U32.is_eq(A.Index(q), A.Index(_)), {_ == q : Lk.Part})
      a
    case Con{+p0, +rest} Inr{j}:
      (_, b) = u
      uniq.in(rest, p, q, j, b)

def when.names(b: Bool, -p: Lk.Part, -q: Lk.Part, -n: Lk.Naming, u: A.When(b, {p == q : Lk.Part})) -> A.When(b, K.P2({p == q : Lk.Part}, {n == n : Lk.Naming})):
  match b:
    case True{}: (u, {==})
    case False{}: Unit{}

def only.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +q: Lk.Part, u: A.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), o: A.Only(r, q, n)) -> A.Only(Lk.Part.patch.if(b, ss, p, n, r), q, n):
  match b p:
    case True{} Lk.Part{_, _, _}: o
    case False{} Lk.Part{+j, +x, +ts}:
      (when.names(U32.is_eq(A.Index(q), j), Lk.Part{j, x, ts}, q, n, u),
        frees.keep(~K.P2(Lk.Part, Lk.Naming), ~(c => qs => A.Only(qs, K.p2.fst(Lk.Part, Lk.Naming, c), K.p2.snd(Lk.Part, Lk.Naming, c))), ~(+c => +i => +qs => x0 => (Unit{}, x0)), (q, n), ss, ts, x, r, o))

def look.only(m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +q: Lk.Part, u: A.When(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}), o: A.Only(r, q, n)) -> A.Only(Lk.Part.patch(m, p, n, r), q, n):
  match m:
    case Some{+ss}: only.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, r, q, u, o)
    case None{}: only.if(False{}, Nil{}, p, n, r, q, u, o)

# FACT: a patch for the place of q is q
def walk.only(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, f: L.Fair(ws, ts, os), +u: Uniq(ts, q), o: A.Only(r, q, n)) -> A.Only(L.Walk(ws, n, r), q, n):
  match ws:
    case Nil{}: o
    case Con{L.Look.at{+m, +p}, +rest}:
      (g, k) = f
      (i, _) = g
      look.only(m, p, n, L.Walk(rest, n, r), q, uniq.in(ts, p, q, i, u), walk.only(rest, n, r, ts, os, q, k, u, o))

# Free numbers
# ------------

def Slot.frees(s: Lk.Slot, i: U32, x: U32) -> Bool:
  match s:
    case Lk.Slot.free{}: U32.is_eq(x, i)
    case Lk.Slot.fn{_}: False{}

def Frees(ss: L.Slots(), +i: U32, +x: U32) -> Bool:
  match ss:
    case Nil{}: False{}
    case Con{s, rest}: Bool.or(Slot.frees(s, i, x), Frees(rest, U32.inc(i), x))

def Part.frees(q: Lk.Part, +x: U32) -> Bool:
  match q:
    case Lk.Part{_, i, ss}: Frees(ss, i, x)

def WasFree(+os: L.Parts(), +x: U32) -> Data: Sigma<&2, &2, Lk.Part, p => K.P2(L.In(os, p), {Part.frees(p, x) == True{} : Bool})>
def Fill(+qs: A.Patches(), +os: L.Parts(), +x: U32) -> Data: Either<&2, &2, {A.Makes(qs, x) == True{} : Bool}, WasFree(os, x)>

def same.free(s: Lk.Slot, t: Lk.Slot, -i: U32, -x: U32, h: {Lk.Slot.is_same(s, t) == True{} : Bool}) -> {Slot.frees(s, i, x) == Slot.frees(t, i, x) : Bool}:
  match s t:
    case Lk.Slot.free{} Lk.Slot.free{}: {==}
    case Lk.Slot.fn{_} Lk.Slot.fn{_}: {==}
    case Lk.Slot.free{} Lk.Slot.fn{_}: K.ff({Slot.frees(Lk.Slot.free{}, i, x) == False{} : Bool}, h)
    case Lk.Slot.fn{_} Lk.Slot.free{}: K.ff({False{} == Slot.frees(Lk.Slot.free{}, i, x) : Bool}, h)

def same.frees(ss: L.Slots(), ts: L.Slots(), +i: U32, +x: U32, h: {Lk.Slots.are_same(ss, ts) == True{} : Bool}) -> {Frees(ss, i, x) == Frees(ts, i, x) : Bool}:
  match ss ts:
    case Nil{} Nil{}: {==}
    case Nil{} Con{+t, +more}: K.ff({False{} == Frees(Con{t, more}, i, x) : Bool}, h)
    case Con{+s, +rest} Nil{}: K.ff({Frees(Con{s, rest}, i, x) == False{} : Bool}, h)
    case Con{+s, +rest} Con{+t, +more}:
      +h0 = h
      %same.free(s, t, i, x, same.l(Lk.Slot.is_same(s, t), u => Lk.Slots.are_same(rest, more), h0)) : {Bool.or(Slot.frees(s, i, x), Frees(rest, U32.inc(i), x)) == Bool.or(_, Frees(more, U32.inc(i), x)) : Bool}
      %same.frees(rest, more, U32.inc(i), x, same.r(Lk.Slot.is_same(s, t), u => Lk.Slots.are_same(rest, more), h0)) : {Bool.or(Slot.frees(s, i, x), Frees(rest, U32.inc(i), x)) == Bool.or(Slot.frees(s, i, x), _) : Bool}
      {==}

def sent.free(c: Bool, +m: Bool, +o: Bool, -f: Bool, h: {Bool.or(c, f) == True{} : Bool}, ih: {f == True{} : Bool} -> Either<&2, &2, {m == True{} : Bool}, {o == True{} : Bool}>) -> Either<&2, &2, {Bool.or(c, m) == True{} : Bool}, {o == True{} : Bool}>:
  match c:
    case True{}: Inl{{==}}
    case False{}: ih(h)

def stay.free(c: Bool, +m: Bool, +o: Bool, -f: Bool, h: {Bool.or(c, f) == True{} : Bool}, ih: {f == True{} : Bool} -> Either<&2, &2, {m == True{} : Bool}, {o == True{} : Bool}>) -> Either<&2, &2, {m == True{} : Bool}, {Bool.or(c, o) == True{} : Bool}>:
  match c:
    case True{}: Inr{{==}}
    case False{}: ih(h)

def past.free(+c: Bool, -m: Bool, +o: Bool, h: Either<&2, &2, {m == True{} : Bool}, {o == True{} : Bool}>) -> Either<&2, &2, {m == True{} : Bool}, {Bool.or(c, o) == True{} : Bool}>:
  match h:
    case Inl{e}: Inl{e}
    case Inr{e}: Inr{Bo.or.r(c, o, e)}

def slot.fill(b: Bool, s: Lk.Slot, t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, +o: Bool, -f: Bool, eb: {Lk.Slot.was_free(s) == b : Bool}, h: {Bool.or(Slot.frees(t, i, x), f) == True{} : Bool},
  ih: {f == True{} : Bool} -> Either<&2, &2, {A.Makes(r, x) == True{} : Bool}, {o == True{} : Bool}>) -> Either<&2, &2, {A.Makes(Lk.Slot.free.if(b, t, i, r), x) == True{} : Bool}, {Bool.or(Slot.frees(s, i, x), o) == True{} : Bool}>:
  match b s t:
    case True{} Lk.Slot.free{} Lk.Slot.free{}: stay.free(U32.is_eq(x, i), A.Makes(r, x), o, f, h, ih)
    case False{} Lk.Slot.free{} Lk.Slot.free{}: K.ft(Either<&2, &2, {A.Makes(Lk.Slot.free.if(False{}, Lk.Slot.free{}, i, r), x) == True{} : Bool}, {Bool.or(Slot.frees(Lk.Slot.free{}, i, x), o) == True{} : Bool}>, eb)
    case True{} Lk.Slot.fn{+g} Lk.Slot.free{}: K.ff(Either<&2, &2, {A.Makes(Lk.Slot.free.if(True{}, Lk.Slot.free{}, i, r), x) == True{} : Bool}, {Bool.or(Slot.frees(Lk.Slot.fn{g}, i, x), o) == True{} : Bool}>, eb)
    case False{} Lk.Slot.fn{_} Lk.Slot.free{}: sent.free(U32.is_eq(x, i), A.Makes(r, x), o, f, h, ih)
    case True{} Lk.Slot.free{} Lk.Slot.fn{_}: past.free(U32.is_eq(x, i), A.Makes(r, x), o, ih(h))
    case False{} Lk.Slot.free{} Lk.Slot.fn{_}: past.free(U32.is_eq(x, i), A.Makes(r, x), o, ih(h))
    case True{} Lk.Slot.fn{_} Lk.Slot.fn{_}: ih(h)
    case False{} Lk.Slot.fn{_} Lk.Slot.fn{_}: ih(h)

def new.fill(t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, -f: Bool, h: {Bool.or(Slot.frees(t, i, x), f) == True{} : Bool}, ih: {f == True{} : Bool} -> Either<&2, &2, {A.Makes(r, x) == True{} : Bool}, {False{} == True{} : Bool}>) ->
  Either<&2, &2, {A.Makes(Lk.Slot.free.if(False{}, t, i, r), x) == True{} : Bool}, {False{} == True{} : Bool}>:
  match t:
    case Lk.Slot.free{}: sent.free(U32.is_eq(x, i), A.Makes(r, x), False{}, f, h, ih)
    case Lk.Slot.fn{_}: ih(h)

def frees.fill(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +x: U32, h: {Frees(ts, i, x) == True{} : Bool}) -> Either<&2, &2, {A.Makes(Lk.Slots.frees(ss, ts, i, r), x) == True{} : Bool}, {Frees(ss, i, x) == True{} : Bool}>:
  match ss ts:
    case Nil{} Nil{}: K.ff(Either<&2, &2, {A.Makes(r, x) == True{} : Bool}, {False{} == True{} : Bool}>, h)
    case Con{+s, +rest} Nil{}: K.ff(Either<&2, &2, {A.Makes(r, x) == True{} : Bool}, {Frees(Con{s, rest}, i, x) == True{} : Bool}>, h)
    case Nil{} Con{+t, +more}: new.fill(t, i, Lk.Slots.frees(Nil{}, more, U32.inc(i), r), x, Frees(more, U32.inc(i), x), h, g => frees.fill(Nil{}, more, U32.inc(i), r, x, g))
    case Con{+s, +rest} Con{+t, +more}: slot.fill(Lk.Slot.was_free(s), s, t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), x, Frees(rest, U32.inc(i), x), Frees(more, U32.inc(i), x), {==}, h, g => frees.fill(rest, more, U32.inc(i), r, x, g))

# One look, for free numbers
# --------------------------

def fill.sent(+j: U32, +k: U32, +ss: L.Slots(), -m: Bool, +os: L.Parts(), +x: U32, i: L.In(os, Lk.Part{j, k, ss}), h: Either<&2, &2, {m == True{} : Bool}, {Frees(ss, k, x) == True{} : Bool}>) -> Either<&2, &2, {m == True{} : Bool}, WasFree(os, x)>:
  match h:
    case Inl{e}: Inl{e}
    case Inr{e}: Inr{(Lk.Part{j, k, ss}, (i, e))}

def fill.if(b: Bool, +ss: L.Slots(), q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +x: U32, h: {Part.frees(q, x) == True{} : Bool}, i: L.In(os, Before(q, ss)), e: {Lk.Slots.are_same(ss, Lk.Part.slots(q)) == b : Bool}) -> Fill(Lk.Part.patch.if(b, ss, q, n, r), os, x):
  match b q:
    case True{} Lk.Part{+j, +k, +ts}: Inr{(Lk.Part{j, k, ss}, (i, (%Equal.sym(Bool, Frees(ss, k, x), Frees(ts, k, x), same.frees(ss, ts, k, x, e)) : {_ == True{} : Bool}; h)))}
    case False{} Lk.Part{+j, +k, +ts}: fill.sent(j, k, ss, A.Makes(Lk.Slots.frees(ss, ts, k, r), x), os, x, i, frees.fill(ss, ts, k, r, x, h))

def fill.none(-m: Bool, +os: L.Parts(), +x: U32, h: Either<&2, &2, {m == True{} : Bool}, {False{} == True{} : Bool}>) -> Either<&2, &2, {m == True{} : Bool}, WasFree(os, x)>:
  match h:
    case Inl{e}: Inl{e}
    case Inr{e}: K.ff(Either<&2, &2, {m == True{} : Bool}, WasFree(os, x)>, e)

def fill.new(q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +x: U32, h: {Part.frees(q, x) == True{} : Bool}) -> Fill(Lk.Part.patch.if(False{}, Nil{}, q, n, r), os, x):
  match q:
    case Lk.Part{+j, +k, +ts}: fill.none(A.Makes(Lk.Slots.frees(Nil{}, ts, k, r), x), os, x, frees.fill(Nil{}, ts, k, r, x, h))

def look.fill(m: L.Old(), +q: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +x: U32, h: {Part.frees(q, x) == True{} : Bool}, w: L.Had(m, os, q)) -> Fill(Lk.Part.patch(m, q, n, r), os, x):
  match m:
    case Some{+ss}: fill.if(Lk.Slots.are_same(ss, Lk.Part.slots(q)), ss, q, n, r, os, x, h, had.before(ss, os, q, w), {==})
    case None{}: fill.new(q, n, r, os, x, h)

def look.makes(+m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, h: {A.Makes(r, x) == True{} : Bool}) -> {A.Makes(Lk.Part.patch(m, p, n, r), x) == True{} : Bool}:
  patch.keep(~U32, ~(c => q => {A.Makes(q, c) == True{} : Bool}), ~(+c => +i => +q => e => Bo.or.r(U32.is_eq(c, i), A.Makes(q, c), e)), ~(+c => +p0 => +n0 => +q => e => e), x, m, p, n, r, h)

# FACT: a function that is sent after the parts is sent
def walk.makes(+ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +x: U32, h: {A.Makes(r, x) == True{} : Bool}) -> {A.Makes(L.Walk(ws, n, r), x) == True{} : Bool}:
  walk.keep(~U32, ~(c => q => {A.Makes(q, c) == True{} : Bool}), ~(+c => +i => +q => e => Bo.or.r(U32.is_eq(c, i), A.Makes(q, c), e)), ~(+c => +p0 => +n0 => +q => e => e), x, ws, n, r, h)

def fill.up(+m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +os: L.Parts(), +x: U32, h: Fill(r, os, x)) -> Fill(Lk.Part.patch(m, p, n, r), os, x):
  match h:
    case Inl{e}: Inl{look.makes(m, p, n, r, x, e)}
    case Inr{w}: Inr{w}

def seen.fill(ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +ts: L.Parts(), +os: L.Parts(), +q: Lk.Part, +x: U32, +e: {Part.frees(q, x) == True{} : Bool}, s: L.Seen(ws, q), f: L.Fair(ws, ts, os)) -> Fill(L.Walk(ws, n, r), os, x):
  match ws s:
    case Nil{} +z: K.ff(Fill(r, os, x), z)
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
    case Inl{s}: seen.fill(ws, n, r, ts, os, q, x, e, s, f)
    case Inr{i}: Inr{(q, (i, e))}

# What the fillers say
# --------------------

def when.refl(b: Bool, -w: A.Bs()) -> A.When(b, {w == w : A.Bs()}):
  match b:
    case True{}: {==}
    case False{}: Unit{}

def when.not(b: Bool, -p: Data, h: {b == False{} : Bool}) -> A.When(b, p):
  match b:
    case True{}: K.ft(p, h)
    case False{}: Unit{}

def free.gives(b: Bool, t: Lk.Slot, +i: U32, +r: A.Patches(), +x: U32, +w: A.Bs(), z: {Slot.frees(t, i, x) == False{} : Bool}, o: A.Gives(r, x, w)) -> A.Gives(Lk.Slot.free.if(b, t, i, r), x, w):
  match b t:
    case True{} Lk.Slot.free{}: o
    case True{} Lk.Slot.fn{_}: o
    case False{} Lk.Slot.free{}: (when.not(U32.is_eq(x, i), {Filler() == w : A.Bs()}, z), o)
    case False{} Lk.Slot.fn{_}: o

def frees.gives(ss: L.Slots(), ts: L.Slots(), +i: U32, +r: A.Patches(), +x: U32, +w: A.Bs(), +z: {Frees(ts, i, x) == False{} : Bool}, o: A.Gives(r, x, w)) -> A.Gives(Lk.Slots.frees(ss, ts, i, r), x, w):
  match ss ts:
    case Nil{} Nil{}: o
    case Con{_, _} Nil{}: o
    case Nil{} Con{+t, +more}:
      free.gives(False{}, t, i, Lk.Slots.frees(Nil{}, more, U32.inc(i), r), x, w, Bo.or.f.l(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), frees.gives(Nil{}, more, U32.inc(i), r, x, w, Bo.or.f.r(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), o))
    case Con{+s, +rest} Con{+t, +more}:
      free.gives(Lk.Slot.was_free(s), t, i, Lk.Slots.frees(rest, more, U32.inc(i), r), x, w, Bo.or.f.l(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), frees.gives(rest, more, U32.inc(i), r, x, w, Bo.or.f.r(Slot.frees(t, i, x), Frees(more, U32.inc(i), x), z), o))

def gives.if(b: Bool, +ss: L.Slots(), p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, +w: A.Bs(), +z: {Part.frees(p, x) == False{} : Bool}, o: A.Gives(r, x, w)) -> A.Gives(Lk.Part.patch.if(b, ss, p, n, r), x, w):
  match b p:
    case True{} Lk.Part{_, _, _}: o
    case False{} Lk.Part{_, +k, +ts}: (Unit{}, frees.gives(ss, ts, k, r, x, w, z, o))

def look.gives(m: L.Old(), +p: Lk.Part, +n: Lk.Naming, +r: A.Patches(), +x: U32, +w: A.Bs(), +z: {Part.frees(p, x) == False{} : Bool}, o: A.Gives(r, x, w)) -> A.Gives(Lk.Part.patch(m, p, n, r), x, w):
  match m:
    case Some{+ss}: gives.if(Lk.Slots.are_same(ss, Lk.Part.slots(p)), ss, p, n, r, x, w, z, o)
    case None{}: gives.if(False{}, Nil{}, p, n, r, x, w, z, o)

def NotFree(ts: L.Parts(), +x: U32) -> Data:
  match ts:
    case Nil{}: Unit
    case Con{p, rest}: K.P2({Part.frees(p, x) == False{} : Bool}, NotFree(rest, x))

def not.free.in(ts: L.Parts(), +p: Lk.Part, +x: U32, i: L.In(ts, p), z: NotFree(ts, x)) -> {Part.frees(p, x) == False{} : Bool}:
  match ts i:
    case Nil{} +e: K.ff({Part.frees(p, x) == False{} : Bool}, e)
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
    case Nil{}: o
    case Con{L.Look.at{+m, +p}, +rest}:
      (g, k) = f
      (i, _) = g
      look.gives(m, p, n, L.Walk(rest, n, r), x, w, not.free.in(ts, p, x, i, z), walk.gives(rest, n, r, ts, os, x, w, k, z, o))

# FACT: all functions that come with the parts are fillers
def walk.fills(+ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), +x: U32, o: A.Gives(r, x, Filler())) -> A.Gives(L.Walk(ws, n, r), x, Filler()):
  walk.keep(~U32, ~(c => q => A.Gives(q, c, Filler())), ~(+c => +i => +q => h => (when.refl(U32.is_eq(c, i), Filler()), h)), ~(+c => +p0 => +n0 => +q => h => (Unit{}, h)), x, ws, n, r, o)

# FACT: the looks send no head
def walk.low(+ws: L.Looks(), +n: Lk.Naming, +r: A.Patches(), o: A.Low(r)) -> A.Low(L.Walk(ws, n, r)):
  walk.keep(~Unit, ~(_ => q => A.Low(q)), ~(+_ => +i => +q => h => ({==}, h)), ~(+_ => +p0 => +n0 => +q => h => ({==}, h)), Unit{}, ws, n, r, o)
