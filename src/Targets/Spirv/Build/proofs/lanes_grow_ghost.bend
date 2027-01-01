# The walk of the first lane, when the host answers
# =================================================
#
# The state names the buffers w where the walk of the plain machine ended. The host answers between two turns of this walk, so the walk goes on from other buffers: Ghost is w after the same answer (To of ./lanes_grow.bend), with the word 5 of control 0. Its
# memory has the words of w up to the old end, and behind it those that the first lane has (Over of ./lanes_grow_over.bend): the state asks that both have the same words there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Qn
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/note_code.bend as Nc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_steps.bend as Ste
import ./lanes_own_view.bend as O
import ./lanes_host.bend as H
import ./lanes_grow.bend as Q
import ./lanes_grow_over.bend as Ov

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Up(+x: H.Act, +t: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Q.Say(x, H.To(v, x, t))

def Five(+x: H.Act, +t: Nat, +w: Mm.Buffers) -> Mm.Buffers:
  Sv.Spirv.with_control(Up(x, t, w), 5, 0)

# d: the memory of w, e: that of the first lane after the answer
def Ghost(+x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> Mm.Buffers:
  Mm.Buffers.with(Five(x, t, w), 1, Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e))

# The buffers
# -----------

def at.one(+x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> {Mm.Buffers.at(Ghost(x, t, w, d, e), 1) == Some{Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e)} : MB()}:
  W.with.same(Five(x, t, w), 1, Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e))

def at.five(+x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +b: U32, h: H.No(U32.is_eq(b, 1))) -> {Mm.Buffers.at(Ghost(x, t, w, d, e), b) == Mm.Buffers.at(Five(x, t, w), b) : MB()}:
  W.with.other(Five(x, t, w), 1, Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e), b, h)

def at.up(+x: H.Act, +t: Nat, +w: Mm.Buffers, +b: U32, +h: H.No(U32.is_eq(b, 0))) -> {Mm.Buffers.at(Five(x, t, w), b) == Mm.Buffers.at(H.Done(w, x), b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Five(x, t, w), b), Mm.Buffers.at(Up(x, t, w), b), Mm.Buffers.at(H.Done(w, x), b), H.put.at(Up(x, t, w), 5, 0, b, h),
    Equal.trans(MB(), Mm.Buffers.at(Up(x, t, w), b), Mm.Buffers.at(H.To(w, x, t), b), Mm.Buffers.at(H.Done(w, x), b), Q.say.at(x, H.To(w, x, t), b, h), H.to.at(w, x, t, b, h)))

def at.other(+x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +b: U32, +h: H.No(U32.is_eq(b, 0)), +g: H.No(U32.is_eq(b, 1))) -> {Mm.Buffers.at(Ghost(x, t, w, d, e), b) == Mm.Buffers.at(H.Done(w, x), b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Ghost(x, t, w, d, e), b), Mm.Buffers.at(Five(x, t, w), b), Mm.Buffers.at(H.Done(w, x), b), at.five(x, t, w, d, e, b, g), at.up(x, t, w, b, h))

# LEMMA: the code
def code(+x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, f: H.Fine(w, x)) -> {Mm.Buffers.at(Ghost(x, t, w, d, e), 3) == Mm.Buffers.at(w, 3) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Ghost(x, t, w, d, e), 3), Mm.Buffers.at(H.Done(w, x), 3), Mm.Buffers.at(w, 3), at.other(x, t, w, d, e, 3, {==}, {==}), H.done.code(w, x, f))

# LEMMA: two that had the same buffer b have the same one
def both(+x: H.Act, +t: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +b: U32, +h: H.No(U32.is_eq(b, 0)), +g: H.No(U32.is_eq(b, 1)), s: {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : MB()}) -> {Mm.Buffers.at(Ghost(x, t, w, d, e), b) == Mm.Buffers.at(Up(x, t, v), b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Ghost(x, t, w, d, e), b), Mm.Buffers.at(H.Done(w, x), b), Mm.Buffers.at(Up(x, t, v), b), at.other(x, t, w, d, e, b, h, g),
    Equal.trans(MB(), Mm.Buffers.at(H.Done(w, x), b), Mm.Buffers.at(H.Done(v, x), b), Mm.Buffers.at(Up(x, t, v), b), Q.done.at(w, v, x, b, h, s),
      Equal.sym(MB(), Mm.Buffers.at(Up(x, t, v), b), Mm.Buffers.at(H.Done(v, x), b), Equal.trans(MB(), Mm.Buffers.at(Up(x, t, v), b), Mm.Buffers.at(H.To(v, x, t), b), Mm.Buffers.at(H.Done(v, x), b), Q.say.at(x, H.To(v, x, t), b, h), H.to.at(v, x, t, b, h)))))

# The memory
# ----------

def Else(m: Mu(), n: Mu()) -> Mu():
  match m:
    case Some{x}:
      Some{x}
    case None{}:
      n

# no buffer is so long that a number of it is 2^30 or more
def Short(+d: Mm.Buffer) -> Data:
  H.Yes(U32.is_le(Mm.Buffer.size(d), 1073741824))

def over.if(q: Bool, +d: Mm.Buffer, +e: Mm.Buffer, +i: U32, +sh: Short(d), +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Mm.Buffer.size(e))), +s: {U32.is_lt(i, Mm.Buffer.size(d)) == q : Bool}) ->
  {Me.Read.of(Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e), i) == Else(Me.Read.of(d, i), Me.Read.of(e, i)) : Mu()}:
  match q s:
    case True{} s:
      +n = {U32.to_nat(Mm.Buffer.size(d)) : Nat}
      +l = {(%Na.lt.to(i, Mm.Buffer.size(d)) : {_ == True{} : Bool}; s) : {Nat.is_lt(U32.to_nat(i), n) == True{} : Bool}}
      +top = {(%Equal.sym(Bool, U32.is_lt(i, 1073741824), Nat.is_lt(U32.to_nat(i), U32.to_nat(1073741824)), Na.lt.to(i, 1073741824)) : {_ == True{} : Bool};
        K.lt.le.lt(U32.to_nat(i), n, U32.to_nat(1073741824), l, (%Na.le.to(Mm.Buffer.size(d), 1073741824) : {_ == True{} : Bool}; sh))) : H.Yes(U32.is_lt(i, 1073741824))}
      +le2 = {(%Equal.sym(Bool, U32.is_lt(i, Mm.Buffer.size(e)), Nat.is_lt(U32.to_nat(i), U32.to_nat(Mm.Buffer.size(e))), Na.lt.to(i, Mm.Buffer.size(e))) : {_ == True{} : Bool}; K.lt.le.lt(U32.to_nat(i), n, U32.to_nat(Mm.Buffer.size(e)), l, le)) : H.Yes(U32.is_lt(i, Mm.Buffer.size(e)))}
      %Equal.sym(Bool, Me.Has(d, i), True{}, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, Mm.Buffer.size(d)), top, s)) : {Me.Read.of(Ov.Over(n, d, e), i) == Else(Bool.pick(Mu(), _, Some{U32{Mm.Buffer.word(d, i)}}, None{}), Me.Read.of(e, i)) : Mu()}
      Ov.below(n, d, e, i, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, Mm.Buffer.size(e)), top, le2), K.lt.le(U32.to_nat(i), n, l))
    case False{} s:
      +n = {U32.to_nat(Mm.Buffer.size(d)) : Nat}
      %Equal.sym(Bool, U32.is_lt(i, Mm.Buffer.size(d)), False{}, s) : {Me.Read.of(Ov.Over(n, d, e), i) == Else(Bool.pick(Mu(), U32.is_lt(i, 1073741824) && _, Some{U32{Mm.Buffer.word(d, i)}}, None{}), Me.Read.of(e, i)) : Mu()}
      %Equal.sym(Bool, U32.is_lt(i, 1073741824) && False{}, False{}, K.and.f(U32.is_lt(i, 1073741824))) : {Me.Read.of(Ov.Over(n, d, e), i) == Else(Bool.pick(Mu(), _, Some{U32{Mm.Buffer.word(d, i)}}, None{}), Me.Read.of(e, i)) : Mu()}
      Ov.above(n, d, e, i, K.lt.not(U32.to_nat(i), n, (%Na.lt.to(i, Mm.Buffer.size(d)) : {_ == False{} : Bool}; s)))

# LEMMA: what the walk had it has, and behind it the words of the lane
def over(+d: Mm.Buffer, +e: Mm.Buffer, +i: U32, +sh: Short(d), +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Mm.Buffer.size(e)))) -> {Me.Read.of(Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e), i) == Else(Me.Read.of(d, i), Me.Read.of(e, i)) : Mu()}:
  over.if(U32.is_lt(i, Mm.Buffer.size(d)), d, e, i, sh, le, {==})

# what it says of the whole buffers. u: what the first lane has after the answer
def Filled(+w: Mm.Buffers, +g: Mm.Buffers, +u: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(g, 1, i) == Else(Me.Read(w, 1, i), Me.Read(u, 1, i)) : Mu()}

def filled(+x: H.Act, +t: Nat, +w: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +i: U32, +dw: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +eu: {Mm.Buffers.at(u, 1) == Some{e} : MB()}, +sh: Short(d), +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Mm.Buffer.size(e)))) -> Filled(w, Ghost(x, t, w, d, e), u, i):
  %Equal.sym(MB(), Mm.Buffers.at(w, 1), Some{d}, dw) : {Me.Read(Ghost(x, t, w, d, e), 1, i) == Else(Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)), Me.Read(u, 1, i)) : Mu()}
  %Equal.sym(MB(), Mm.Buffers.at(u, 1), Some{e}, eu) : {Me.Read(Ghost(x, t, w, d, e), 1, i) == Else(Me.Read.of(d, i), Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i))) : Mu()}
  %Equal.sym(MB(), Mm.Buffers.at(Ghost(x, t, w, d, e), 1), Some{Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e)}, at.one(x, t, w, d, e)) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Else(Me.Read.of(d, i), Me.Read.of(e, i)) : Mu()}
  over(d, e, i, sh, le)

def or.same(a: Mu(), +b: Mu(), +c: Mu(), +e: {a == b : Mu()}, k: @+x: U32 -> {b == Some{x} : Mu()} -> {c == Some{x} : Mu()}) -> {Else(a, c) == c : Mu()}:
  match a e:
    case None{} _:
      {==}
    case Some{+x} e:
      Equal.sym(Mu(), c, Some{x}, k(x)(Equal.sym(Mu(), Some{x}, b, e)))

# LEMMA: where the walk had the word that the lane had, it has it now
def same(+w: Mm.Buffers, +g: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +f: Filled(w, g, u, i), +gr: Q.Grows(v, u, 1), +e: {Me.Read(w, 1, i) == Me.Read(v, 1, i) : Mu()}) -> {Me.Read(g, 1, i) == Me.Read(u, 1, i) : Mu()}:
  Equal.trans(Mu(), Me.Read(g, 1, i), Else(Me.Read(w, 1, i), Me.Read(u, 1, i)), Me.Read(u, 1, i), f, or.same(Me.Read(w, 1, i), Me.Read(v, 1, i), Me.Read(u, 1, i), e, +y => h => Q.read(v, u, i, y, gr, h)))

# The notes of the first lane
# ---------------------------

# all in the memory
def Ones(ps: O.Ps()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nc.Note{b, _, _}, rest}:
      Gc.And({b == 1 : U32}, Ones(rest))

def Mids(+m: Mm.Buffers, +i: U32, +x: U32, +rest: O.Ps(), +u: Mm.Buffers) -> Data:
  O.Mid(m, 1, i, x, rest, u)

def mids(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +rest: O.Ps(), +u: Mm.Buffers, o: {b == 1 : U32}, e: {O.Puts(Con{Nc.Note{b, i, x}, rest}, m) == Some{u} : O.Ms()}) -> Mids(m, i, x, rest, u):
  %o : O.Mid(m, _, i, x, rest, u)
  O.mid.of(Me.Write(m, b, i, x), rest, u, e)

def fill.if(q: Bool, +w: Mm.Buffers, +g: Mm.Buffers, +u: Mm.Buffers, +k: U32, +x: U32, +w2: Mm.Buffers, +g2: Mm.Buffers, +i: U32, +s: {U32.is_eq(i, k) == q : Bool}, +e: {Me.Write(w, 1, k, x) == Some{w2} : O.Ms()}, +d: {Me.Write(g, 1, k, x) == Some{g2} : O.Ms()}, +f: Filled(w, g, u, i)) -> Filled(w2, g2, u, i):
  match q s:
    case True{} s:
      %Equal.sym(U32, i, k, Qn.eq.of(i, k, s)) : Filled(w2, g2, u, _)
      %Equal.sym(Mu(), Me.Read(w2, 1, k), Some{x}, W.there(w, 1, k, x, w2, e)) : {Me.Read(g2, 1, k) == Else(_, Me.Read(u, 1, k)) : Mu()}
      W.there(g, 1, k, x, g2, d)
    case False{} s:
      +ap = {(%Equal.sym(Bool, U32.is_eq(i, k), False{}, s) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}; {==}) : {W.Apart(1, k, 1, i) == True{} : Bool}}
      %Equal.sym(Mu(), Me.Read(w2, 1, i), Me.Read(w, 1, i), W.other(w, 1, k, x, w2, 1, i, e, ap)) : {Me.Read(g2, 1, i) == Else(_, Me.Read(u, 1, i)) : Mu()}
      Equal.trans(Mu(), Me.Read(g2, 1, i), Me.Read(g, 1, i), Else(Me.Read(w, 1, i), Me.Read(u, 1, i)), W.other(g, 1, k, x, g2, 1, i, d, ap), f)

def fill.of(+rest: O.Ps(), +w: Mm.Buffers, +g: Mm.Buffers, +u: Mm.Buffers, +k: U32, +x: U32, +w2: Mm.Buffers, +g2: Mm.Buffers, +i: U32, a: Mids(w, k, x, rest, w2), c: Mids(g, k, x, rest, g2), +f: Filled(w, g, u, i),
  next: @+p: Mm.Buffers -> @+q: Mm.Buffers -> Filled(p, q, u, i) -> {O.Puts(rest, p) == Some{w2} : O.Ms()} -> {O.Puts(rest, q) == Some{g2} : O.Ms()} -> Filled(w2, g2, u, i)) -> Filled(w2, g2, u, i):
  match a c:
    case Tuple{+p, Tuple{+e, r}} Tuple{+q, Tuple{+d, z}}:
      next(p)(q)(fill.if(U32.is_eq(i, k), w, g, u, k, x, p, q, i, {==}, e, d, f))(r)(z)

# LEMMA: after the notes too
def fill(ps: O.Ps(), +w: Mm.Buffers, +g: Mm.Buffers, +u: Mm.Buffers, +w2: Mm.Buffers, +g2: Mm.Buffers, +i: U32, o: Ones(ps), +f: Filled(w, g, u, i), e: {O.Puts(ps, w) == Some{w2} : O.Ms()}, d: {O.Puts(ps, g) == Some{g2} : O.Ms()}) -> Filled(w2, g2, u, i):
  match ps o e d:
    case Nil{} _ e d:
      %K.some.inj(Mm.Buffers, w, w2, e) : Filled(_, g2, u, i)
      %K.some.inj(Mm.Buffers, g, g2, d) : Filled(w, _, u, i)
      f
    case Con{Nc.Note{+b, +k, +x}, +rest} Tuple{+o, os} e d:
      fill.of(rest, w, g, u, k, x, w2, g2, i, mids(w, b, k, x, rest, w2, o, e), mids(g, b, k, x, rest, g2, o, d), f, p => q => h => r => z => fill(rest, p, q, u, w2, g2, i, os, h, r, z))

# the memory of g is no shorter than that of w
def Wider(+w: Mm.Buffers, +g: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Hp.Ex(U32, m => Gc.And(Gc.And({W.Size(w, 1) == Some{n} : Mu()}, {W.Size(g, 1) == Some{m} : Mu()}), Gc.Le(U32.to_nat(n), U32.to_nat(m)))))

def wider.in(+w: Mm.Buffers, +g: Mm.Buffers, +k: U32, r: Wider(w, g), i: W.In(w, 1, k)) -> W.In(g, 1, k):
  match r i:
    case Tuple{+n, Tuple{+m, Tuple{Tuple{+a, c}, le}}} Tuple{+z, Tuple{+e, +l}}:
      +zn = {K.some.inj(U32, z, n, Equal.trans(Mu(), Some{z}, W.Size(w, 1), Some{n}, Equal.sym(Mu(), W.Size(w, 1), Some{z}, e), a)) : {z == n : U32}}
      +lt = {(%zn : H.Yes(U32.is_lt(k, _)); K.and.r(U32.is_lt(k, 1073741824), U32.is_lt(k, z), l)) : H.Yes(U32.is_lt(k, n))}
      (m, (c, K.and.i(U32.is_lt(k, 1073741824), U32.is_lt(k, m), K.and.l(U32.is_lt(k, 1073741824), U32.is_lt(k, z), l),
        (%Equal.sym(Bool, U32.is_lt(k, m), Nat.is_lt(U32.to_nat(k), U32.to_nat(m)), Na.lt.to(k, m)) : {_ == True{} : Bool}; K.lt.le.lt(U32.to_nat(k), U32.to_nat(n), U32.to_nat(m), (%Na.lt.to(k, n) : {_ == True{} : Bool}; lt), le)))))

def wider.wrote(+w: Mm.Buffers, +g: Mm.Buffers, +k: U32, +x: U32, +p: Mm.Buffers, +q: Mm.Buffers, e: {Me.Write(w, 1, k, x) == Some{p} : O.Ms()}, d: {Me.Write(g, 1, k, x) == Some{q} : O.Ms()}, r: Wider(w, g)) -> Wider(p, q):
  match r:
    case Tuple{+n, Tuple{+m, Tuple{Tuple{a, c}, le}}}:
      (n, (m, ((Equal.trans(Mu(), W.Size(p, 1), W.Size(w, 1), Some{n}, W.size(w, 1, k, x, p, 1, e), a), Equal.trans(Mu(), W.Size(q, 1), W.Size(g, 1), Some{m}, W.size(g, 1, k, x, q, 1, d), c)), le)))

def Puts.some(+ps: O.Ps(), +g: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, g2 => {O.Puts(ps, g) == Some{g2} : O.Ms()})

def can.bind(+q: Mm.Buffers, +m: O.Ms(), +rest: O.Ps(), e: {m == Some{q} : O.Ms()}, h: Puts.some(rest, q)) -> Hp.Ex(Mm.Buffers, g2 => {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, u => O.Puts(rest, u)) == Some{g2} : O.Ms()}):
  match h:
    case Tuple{+g2, +z}:
      (g2, (%Equal.sym(O.Ms(), m, Some{q}, e) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, u => O.Puts(rest, u)) == Some{g2} : O.Ms()}; z))

def can.then(+w: Mm.Buffers, +g: Mm.Buffers, +k: U32, +x: U32, +rest: O.Ps(), +w2: Mm.Buffers, +p: Mm.Buffers, +r: Wider(w, g), +e: {Me.Write(w, 1, k, x) == Some{p} : O.Ms()}, z: {O.Puts(rest, p) == Some{w2} : O.Ms()}, c: W.Can(g, 1, k, x),
  next: @+p: Mm.Buffers -> @+q: Mm.Buffers -> Wider(p, q) -> {O.Puts(rest, p) == Some{w2} : O.Ms()} -> Puts.some(rest, q)) -> Puts.some(Con{Nc.Note{1, k, x}, rest}, g):
  match c:
    case Tuple{+q, +d}:
      can.bind(q, Me.Write(g, 1, k, x), rest, d, next(p)(q)(wider.wrote(w, g, k, x, p, q, e, d, r))(z))

def can.of(+w: Mm.Buffers, +g: Mm.Buffers, +k: U32, +x: U32, +rest: O.Ps(), +w2: Mm.Buffers, +r: Wider(w, g), a: Mids(w, k, x, rest, w2), next: @+p: Mm.Buffers -> @+q: Mm.Buffers -> Wider(p, q) -> {O.Puts(rest, p) == Some{w2} : O.Ms()} -> Puts.some(rest, q)) -> Puts.some(Con{Nc.Note{1, k, x}, rest}, g):
  match a:
    case Tuple{+p, Tuple{+e, z}}:
      can.then(w, g, k, x, rest, w2, p, r, e, z, W.can(g, 1, k, x, wider.in(w, g, k, r, W.in.move(p, w, 1, k, Equal.sym(Mu(), W.Size(p, 1), W.Size(w, 1), W.size(w, 1, k, x, p, 1, e)), Ste.in.read(p, 1, k, x, W.there(w, 1, k, x, p, e))))), next)

# LEMMA: the same notes can be put there
def can(ps: O.Ps(), +w: Mm.Buffers, +g: Mm.Buffers, +w2: Mm.Buffers, o: Ones(ps), +r: Wider(w, g), e: {O.Puts(ps, w) == Some{w2} : O.Ms()}) -> Puts.some(ps, g):
  match ps o e:
    case Nil{} _ _:
      (g, {==})
    case Con{Nc.Note{+b, +k, +x}, +rest} Tuple{+o, os} e:
      %Equal.sym(U32, b, 1, o) : Puts.some(Con{Nc.Note{_, k, x}, rest}, g)
      can.of(w, g, k, x, rest, w2, r, mids(w, b, k, x, rest, w2, o, e), p => q => h => z => can(rest, p, q, w2, os, h, z))

def wrote.at(+w: Mm.Buffers, +k: U32, +x: U32, +p: Mm.Buffers, +c: U32, +h: H.No(U32.is_eq(c, 1)), a: W.Changed(w, 1, k, x, p)) -> {Mm.Buffers.at(p, c) == Mm.Buffers.at(w, c) : MB()}:
  match a:
    case Tuple{+d, Tuple{_, Tuple{_, e}}}:
      %e : {Mm.Buffers.at(_, c) == Mm.Buffers.at(w, c) : MB()}
      W.with.other(w, 1, Mm.Buffer.with_word(d, k, Me.Word.of(x)), c, h)

def keep.if(+b: U32, +c: U32, +k: U32, +x: U32, +rest: O.Ps(), +w: Mm.Buffers, +w2: Mm.Buffers, +h: H.No(U32.is_eq(c, 1)), a: Mids(w, k, x, rest, w2), next: @+p: Mm.Buffers -> {O.Puts(rest, p) == Some{w2} : O.Ms()} -> {Mm.Buffers.at(w2, c) == Mm.Buffers.at(p, c) : MB()}) -> {Mm.Buffers.at(w2, c) == Mm.Buffers.at(w, c) : MB()}:
  match a:
    case Tuple{+p, Tuple{+e, z}}:
      Equal.trans(MB(), Mm.Buffers.at(w2, c), Mm.Buffers.at(p, c), Mm.Buffers.at(w, c), next(p)(z), wrote.at(w, k, x, p, c, h, W.changed(w, 1, k, x, p, e)))

# LEMMA: the other buffers stay
def keep(ps: O.Ps(), +w: Mm.Buffers, +w2: Mm.Buffers, +c: U32, o: Ones(ps), +h: H.No(U32.is_eq(c, 1)), e: {O.Puts(ps, w) == Some{w2} : O.Ms()}) -> {Mm.Buffers.at(w2, c) == Mm.Buffers.at(w, c) : MB()}:
  match ps o e:
    case Nil{} _ e:
      Equal.cong(Mm.Buffers, MB(), m => Mm.Buffers.at(m, c), w2, w, Equal.sym(Mm.Buffers, w, w2, K.some.inj(Mm.Buffers, w, w2, e)))
    case Con{Nc.Note{+b, +k, +x}, +rest} Tuple{+o, os} e:
      keep.if(b, c, k, x, rest, w, w2, h, mids(w, b, k, x, rest, w2, o, e), p => z => keep(rest, p, w2, c, os, h, z))

def long.if(+c: U32, +k: U32, +x: U32, +rest: O.Ps(), +w: Mm.Buffers, +w2: Mm.Buffers, a: Mids(w, k, x, rest, w2), next: @+p: Mm.Buffers -> {O.Puts(rest, p) == Some{w2} : O.Ms()} -> {W.Size(w2, c) == W.Size(p, c) : Mu()}) -> {W.Size(w2, c) == W.Size(w, c) : Mu()}:
  match a:
    case Tuple{+p, Tuple{+e, z}}:
      Equal.trans(Mu(), W.Size(w2, c), W.Size(p, c), W.Size(w, c), next(p)(z), W.size(w, 1, k, x, p, c, e))

# LEMMA: the sizes stay
def long(ps: O.Ps(), +w: Mm.Buffers, +w2: Mm.Buffers, +c: U32, o: Ones(ps), e: {O.Puts(ps, w) == Some{w2} : O.Ms()}) -> {W.Size(w2, c) == W.Size(w, c) : Mu()}:
  match ps o e:
    case Nil{} _ e:
      Equal.cong(Mm.Buffers, Mu(), m => W.Size(m, c), w2, w, Equal.sym(Mm.Buffers, w, w2, K.some.inj(Mm.Buffers, w, w2, e)))
    case Con{Nc.Note{+b, +k, +x}, +rest} Tuple{+o, os} e:
      long.if(c, k, x, rest, w, w2, mids(w, b, k, x, rest, w2, o, e), p => z => long(rest, p, w2, c, os, z))
