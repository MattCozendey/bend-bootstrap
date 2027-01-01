# Words of control that are put back
# ==================================
#
# Back(js, yb, z) is z, but the words js of control are those of yb. A word that was the same in both is the same still.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Mu() -> Data:
  Maybe<&2, U32>

def Mbs() -> Data:
  Maybe<&2, Mm.Buffers>

def Nats() -> Data:
  List<&2, Nat>

# the word k of control
def Rd(+u: Mm.Buffers, +k: U32) -> Mu():
  Me.Read(u, 0, k)

def One(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers) -> Mm.Buffers:
  N.Started.or(Maybe.bind(&2, U32, Mm.Buffers, Rd(yb, Gr.U(j)), +x => Me.Write(u, 0, Gr.U(j), x)), u)

def Back(js: Nats(), +yb: Mm.Buffers, +z: Mm.Buffers) -> Mm.Buffers:
  match js:
    case Nil{}:
      z
    case Con{+j, rest}:
      One(j, yb, Back(rest, yb, z))

# One word
# --------

def Step(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt({w == u : Mm.Buffers}, Hp.Ex(U32, x => Gc.And({Rd(yb, Gr.U(j)) == Some{x} : Mu()}, {Me.Write(u, 0, Gr.U(j), x) == Some{w} : Mbs()})))

def step.put(m: Mbs(), +j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, +x: U32, a: {Rd(yb, Gr.U(j)) == Some{x} : Mu()}, e: {Me.Write(u, 0, Gr.U(j), x) == m : Mbs()}) -> Step(j, yb, u, N.Started.or(m, u)):
  match m:
    case Some{+w}:
      Inr{(x, (a, e))}
    case None{}:
      Inl{{==}}

def step.read(m: Mu(), +j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, e: {Rd(yb, Gr.U(j)) == m : Mu()}) -> Step(j, yb, u, N.Started.or(Maybe.bind(&2, U32, Mm.Buffers, m, +x => Me.Write(u, 0, Gr.U(j), x)), u)):
  match m:
    case Some{+x}:
      step.put(Me.Write(u, 0, Gr.U(j), x), j, yb, u, x, e, {==})
    case None{}:
      Inl{{==}}

def step(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers) -> Step(j, yb, u, One(j, yb, u)):
  step.read(Rd(yb, Gr.U(j)), j, yb, u, {==})

def Mix(+yb: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +k: U32) -> Data:
  Gc.Alt({Rd(w, k) == Rd(u, k) : Mu()}, {Rd(w, k) == Rd(yb, k) : Mu()})

def apart(+k: U32, +j: U32, +e: {U32.is_eq(k, j) == False{} : Bool}) -> {W.Apart(0, j, 0, k) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(k, j), False{}, e) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}
  {==}

def mix.at(b: Bool, +j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +k: U32, +x: U32, +e: {U32.is_eq(k, Gr.U(j)) == b : Bool}, a: {Rd(yb, Gr.U(j)) == Some{x} : Mu()}, wr: {Me.Write(u, 0, Gr.U(j), x) == Some{w} : Mbs()}) -> Mix(yb, u, w, k):
  match b:
    case True{}:
      %Equal.sym(U32, k, Gr.U(j), No.eq.of(k, Gr.U(j), e)) : Mix(yb, u, w, _)
      Inr{Equal.trans(Mu(), Rd(w, Gr.U(j)), Some{x}, Rd(yb, Gr.U(j)), W.there(u, 0, Gr.U(j), x, w, wr), Equal.sym(Mu(), Rd(yb, Gr.U(j)), Some{x}, a))}
    case False{}:
      Inl{W.other(u, 0, Gr.U(j), x, w, 0, k, wr, apart(k, Gr.U(j), e))}

def mix.one(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +k: U32, h: Step(j, yb, u, w)) -> Mix(yb, u, w, k):
  match h:
    case Inl{e}:
      Inl{Equal.cong(Mm.Buffers, Mu(), v => Rd(v, k), w, u, e)}
    case Inr{Tuple{+x, Tuple{a, wr}}}:
      mix.at(U32.is_eq(k, Gr.U(j)), j, yb, u, w, k, x, {==}, a, wr)

def same.join(+yb: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +k: U32, e: {Rd(u, k) == Rd(yb, k) : Mu()}, h: Mix(yb, u, w, k)) -> {Rd(w, k) == Rd(yb, k) : Mu()}:
  match h:
    case Inl{a}:
      Equal.trans(Mu(), Rd(w, k), Rd(u, k), Rd(yb, k), a, e)
    case Inr{a}:
      a

def keep.one(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, +k: U32, e: {Rd(u, k) == Rd(yb, k) : Mu()}) -> {Rd(One(j, yb, u), k) == Rd(yb, k) : Mu()}:
  same.join(yb, u, One(j, yb, u), k, e, mix.one(j, yb, u, One(j, yb, u), k, step(j, yb, u)))

# LEMMA. A word that was that of yb is it still
def keep(js: Nats(), +yb: Mm.Buffers, +z: Mm.Buffers, +k: U32, e: {Rd(z, k) == Rd(yb, k) : Mu()}) -> {Rd(Back(js, yb, z), k) == Rd(yb, k) : Mu()}:
  match js:
    case Nil{}:
      e
    case Con{+j, +rest}:
      keep.one(j, yb, Back(rest, yb, z), k, keep(rest, yb, z, k, e))

# Another word
# ------------

def Misses(js: Nats(), +k: U32) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      Gc.And({U32.is_eq(k, Gr.U(j)) == False{} : Bool}, Misses(rest, k))

def miss.one(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +k: U32, +n: {U32.is_eq(k, Gr.U(j)) == False{} : Bool}, h: Step(j, yb, u, w)) -> {Rd(w, k) == Rd(u, k) : Mu()}:
  match h:
    case Inl{e}:
      Equal.cong(Mm.Buffers, Mu(), v => Rd(v, k), w, u, e)
    case Inr{Tuple{+x, Tuple{_, wr}}}:
      W.other(u, 0, Gr.U(j), x, w, 0, k, wr, apart(k, Gr.U(j), n))

# LEMMA
def miss(js: Nats(), +yb: Mm.Buffers, +z: Mm.Buffers, +k: U32, h: Misses(js, k)) -> {Rd(Back(js, yb, z), k) == Rd(z, k) : Mu()}:
  match js h:
    case Nil{} _:
      {==}
    case Con{+j, +rest} Tuple{+n, t}:
      +u = {Back(rest, yb, z) : Mm.Buffers}
      Equal.trans(Mu(), Rd(One(j, yb, u), k), Rd(u, k), Rd(z, k), miss.one(j, yb, u, One(j, yb, u), k, n, step(j, yb, u)), miss(rest, yb, z, k, t))

def ne.if(b: Bool, +a: Nat, +c: Nat, +fa: {Nu.fits(Nm.n32(), a) == True{} : Bool}, +fc: {Nu.fits(Nm.n32(), c) == True{} : Bool}, +ne: {Nat.is_eq(a, c) == False{} : Bool}, +e: {U32.is_eq(Gr.U(a), Gr.U(c)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +i = {Equal.trans(Nat, a, U32.to_nat(Gr.U(a)), c, Equal.sym(Nat, U32.to_nat(Gr.U(a)), a, Nu.fits.eq(Nm.n32(), a, fa)), Equal.trans(Nat, U32.to_nat(Gr.U(a)), U32.to_nat(Gr.U(c)), c, Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(a), Gr.U(c), No.eq.of(Gr.U(a), Gr.U(c), e)), Nu.fits.eq(Nm.n32(), c, fc))) : {a == c : Nat}}
      K.ff({True{} == False{} : Bool}, (%ne : {_ == True{} : Bool}; %i : {Nat.is_eq(a, _) == True{} : Bool}; K.eq.refl(a)))

# LEMMA. Two numbers of words
def ne(+a: Nat, +c: Nat, +fa: {Nu.fits(Nm.n32(), a) == True{} : Bool}, +fc: {Nu.fits(Nm.n32(), c) == True{} : Bool}, +n: {Nat.is_eq(a, c) == False{} : Bool}) -> {U32.is_eq(Gr.U(a), Gr.U(c)) == False{} : Bool}:
  ne.if(U32.is_eq(Gr.U(a), Gr.U(c)), a, c, fa, fc, n, {==})

# The words that are put back
# ---------------------------

def has.of(q: Bool, +x: U32, +y: U32, h: {Bool.pick(Mu(), q, Some{y}, None{}) == Some{x} : Mu()}) -> {q == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      K.none.some(U32, {False{} == True{} : Bool}, x, h)

def can.of(a: Maybe<&2, Mm.Buffer>, +u: Mm.Buffers, +g: U32, +x: U32, +y: U32, e: {Mm.Buffers.at(u, 0) == a : Maybe<&2, Mm.Buffer>}, h: {Maybe.bind(&2, Mm.Buffer, U32, a, c => Me.Read.of(c, g)) == Some{x} : Mu()}) -> W.Can(u, 0, g, y):
  match a:
    case None{}:
      K.none.some(U32, W.Can(u, 0, g, y), x, h)
    case Some{+d}:
      W.can.of(u, 0, g, y, (d, (e, has.of(Me.Has(d, g), x, U32{Mm.Buffer.word(d, g)}, h))))

def Held(+u: Mm.Buffers, +k: U32) -> Data:
  Hp.Ex(U32, x => {Rd(u, k) == Some{x} : Mu()})

def hit.can(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, +x: U32, +a: {Rd(yb, Gr.U(j)) == Some{x} : Mu()}, h: W.Can(u, 0, Gr.U(j), x)) -> {Rd(One(j, yb, u), Gr.U(j)) == Rd(yb, Gr.U(j)) : Mu()}:
  match h:
    case Tuple{+w, +e}:
      %Equal.sym(Mu(), Rd(yb, Gr.U(j)), Some{x}, a) : {Rd(N.Started.or(Maybe.bind(&2, U32, Mm.Buffers, _, +x => Me.Write(u, 0, Gr.U(j), x)), u), Gr.U(j)) == _ : Mu()}
      %Equal.sym(Mbs(), Me.Write(u, 0, Gr.U(j), x), Some{w}, e) : {Rd(N.Started.or(_, u), Gr.U(j)) == Some{x} : Mu()}
      W.there(u, 0, Gr.U(j), x, w, e)

def hit(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, a: Held(yb, Gr.U(j)), b: Held(u, Gr.U(j))) -> {Rd(One(j, yb, u), Gr.U(j)) == Rd(yb, Gr.U(j)) : Mu()}:
  match a b:
    case Tuple{+x, +a} Tuple{+y, b}:
      hit.can(j, yb, u, x, a, can.of(Mm.Buffers.at(u, 0), u, Gr.U(j), y, x, {==}, b))

def held.one(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, +k: U32, +a: Held(yb, k), +b: Held(u, k), h: Mix(yb, u, One(j, yb, u), k)) -> Held(One(j, yb, u), k):
  match a b h:
    case _ Tuple{+x, e} Inl{f}:
      (x, Equal.trans(Mu(), Rd(One(j, yb, u), k), Rd(u, k), Some{x}, f, e))
    case Tuple{+x, e} _ Inr{f}:
      (x, Equal.trans(Mu(), Rd(One(j, yb, u), k), Rd(yb, k), Some{x}, f, e))

def held(js: Nats(), +yb: Mm.Buffers, +z: Mm.Buffers, +k: U32, +a: Held(yb, k), +b: Held(z, k)) -> Held(Back(js, yb, z), k):
  match js:
    case Nil{}:
      b
    case Con{+j, +rest}:
      +u = {Back(rest, yb, z) : Mm.Buffers}
      held.one(j, yb, u, k, a, held(rest, yb, z, k, a, b), mix.one(j, yb, u, One(j, yb, u), k, step(j, yb, u)))

def Helds(js: Nats(), +yb: Mm.Buffers, +z: Mm.Buffers) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      Gc.And(Gc.And(Held(yb, Gr.U(j)), Held(z, Gr.U(j))), Helds(rest, yb, z))

def Hits(js: Nats(), +yb: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      Gc.And({Rd(w, Gr.U(j)) == Rd(yb, Gr.U(j)) : Mu()}, Hits(rest, yb, w))

def hits.one(ks: Nats(), +j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, h: Hits(ks, yb, u)) -> Hits(ks, yb, One(j, yb, u)):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{+k, rest} Tuple{e, t}:
      (keep.one(j, yb, u, Gr.U(k), e), hits.one(rest, j, yb, u, t))

# LEMMA
def hits(js: Nats(), +yb: Mm.Buffers, +z: Mm.Buffers, h: Helds(js, yb, z)) -> Hits(js, yb, Back(js, yb, z)):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{Tuple{+a, +b}, t}:
      +u = {Back(rest, yb, z) : Mm.Buffers}
      (hit(j, yb, u, a, held(rest, yb, z, Gr.U(j), a, b)), hits.one(rest, j, yb, u, hits(rest, yb, z, t)))

# The other buffers, and the lengths
# ----------------------------------

def size.one(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, h: Step(j, yb, u, w)) -> {W.Size(w, b) == W.Size(u, b) : Mu()}:
  match h:
    case Inl{e}:
      Equal.cong(Mm.Buffers, Mu(), v => W.Size(v, b), w, u, e)
    case Inr{Tuple{+x, Tuple{_, wr}}}:
      W.size(u, 0, Gr.U(j), x, w, b, wr)

# LEMMA
def size(js: Nats(), +yb: Mm.Buffers, +z: Mm.Buffers, +b: U32) -> {W.Size(Back(js, yb, z), b) == W.Size(z, b) : Mu()}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +u = {Back(rest, yb, z) : Mm.Buffers}
      Equal.trans(Mu(), W.Size(One(j, yb, u), b), W.Size(u, b), W.Size(z, b), size.one(j, yb, u, One(j, yb, u), b, step(j, yb, u)), size(rest, yb, z, b))

def other.of(+u: Mm.Buffers, +i: U32, +x: U32, +w: Mm.Buffers, +c: U32, +nc: {U32.is_eq(c, 0) == False{} : Bool}, h: W.Changed(u, 0, i, x, w)) -> Sc.Buffer.same(w, u, c):
  match h:
    case Tuple{+d, Tuple{_, Tuple{_, e}}}:
      %e : Sc.Buffer.same(_, u, c)
      W.with.other(u, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x)), c, nc)

def other.one(+j: Nat, +yb: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, +nc: {U32.is_eq(c, 0) == False{} : Bool}, h: Step(j, yb, u, w)) -> Sc.Buffer.same(w, u, c):
  match h:
    case Inl{e}:
      Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffer>, v => Mm.Buffers.at(v, c), w, u, e)
    case Inr{Tuple{+x, Tuple{_, wr}}}:
      other.of(u, Gr.U(j), x, w, c, nc, W.changed(u, 0, Gr.U(j), x, w, wr))

def other(js: Nats(), +yb: Mm.Buffers, +z: Mm.Buffers, +c: U32, +nc: {U32.is_eq(c, 0) == False{} : Bool}) -> Sc.Buffer.same(Back(js, yb, z), z, c):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +u = {Back(rest, yb, z) : Mm.Buffers}
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(One(j, yb, u), c), Mm.Buffers.at(u, c), Mm.Buffers.at(z, c), other.one(j, yb, u, One(j, yb, u), c, nc, step(j, yb, u)), other(rest, yb, z, c, nc))

# LEMMA
def shared(+js: Nats(), +yb: Mm.Buffers, +z: Mm.Buffers) -> Sc.Shared.same(Back(js, yb, z), z):
  (other(js, yb, z, 1, {==}), (other(js, yb, z, 2, {==}), other(js, yb, z, 3, {==})))
