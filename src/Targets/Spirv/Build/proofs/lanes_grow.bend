# What the host does not touch
# ===========================
#
# Between two dispatches the host writes the words 0, 2 and 4 of control, and may make the memory or the arrays longer (To of ./lanes_host.bend). The first lane starts with the count of the pages (Started of ./lanes_now.bend), the word 34 or 38: this belongs to the step too. So the state after a dispatch is the state before the next one. The files
# ./lanes_grow_*.bend say so, and they go as those of the end of a lane do (./lanes_still.bend): Near speaks of the buffers before and after, Sim of what one lane sees. A lane that is not the first one sees the same, but the
# memory may be longer. The first lane has a break in its walk (Reply): its question is answered.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32.bend as Sh
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_host.bend as H
import ./lanes_boots_act.bend as Ac
import ./lanes_scans.bend as Cn
import ../../Model/impl.bend as Sv
import ../../Machine/proofs/slice_view.bend as Sv0
import ../../../../Shared/proofs/numop.bend as Qn
import ../../Machine/group.bend as G

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

# What the host did
# -----------------

# the question was none, or the answer changed nothing; the program asked for pages; the first lane asked for pages of its own, and has more now
type Reply is Data:
  Reply.stay{}
  Reply.said{}
  Reply.more{}

# the bank of the turn, the act of the host, and the turns of the next dispatch, less 1
type Host is Data:
  Host{bank: Bool, act: H.Act, turns: Nat, kind: Reply}

def Bank(r: Host) -> Bool:
  match r:
    case Host{b, _, _, _}:
      b

# how far the first lane is then
def Later(k: Reply, +f: N.Far) -> N.Far:
  match k f:
    case Reply.said{} N.Far.on{+ag, +j, _}:
      N.Far.on{ag, 1n+j, True{}}
    case Reply.more{} N.Far.on{+ag, +j, +last}:
      N.Far.on{ag, 1n+j, last}
    case Reply.said{} N.Far.gathers{+j, _}:
      N.Far.gathers{1n+j, True{}}
    case Reply.more{} N.Far.gathers{+j, +last}:
      N.Far.gathers{1n+j, last}
    case _ f:
      f

def Ix.of(i: Maybe<&2, N.Far>, +k: Reply) -> Maybe<&2, N.Far>:
  match i:
    case None{}:
      None{}
    case Some{+f}:
      Some{Later(k, f)}

def Ix(r: Host, +i: Maybe<&2, N.Far>) -> Maybe<&2, N.Far>:
  match r:
    case Host{_, _, _, k}:
      Ix.of(i, k)

# The words
# ---------

# the host writes these words of the first slice
def Is.loose(+links: Nat, p: Nat) -> Bool:
  match p:
    case 0n:
      True{}
    case 2n:
      True{}
    case 4n:
      True{}
    case 5n+(+q):
      Nat.is_eq(5n+q, 34n) || Nat.is_eq(5n+q, 38n)
    case _:
      False{}

def Is.link(+q: Nat) -> Bool:
  False{}

def Same.at(+u: Mm.Buffers, +v: Mm.Buffers, +p: Nat) -> Data:
  {Me.Read(u, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}

def Word.sim(+b: Bool, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat) -> Data:
  Gc.Alt(S.Yes(b && Is.loose(links, p)), Same.at(u, v, p))

def Words.sim(n: Nat, +b: Bool, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Word.sim(b, links, v, u, p), Words.sim(p, b, links, v, u))

# The memory
# ----------

# the buffer b has all that it had, and is no shorter
def Grows(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  Gc.And(N.Longer(v, u, b), Hp.Ex(U32, n => Hp.Ex(U32, m => Gc.And(Gc.And({W.Size(v, b) == Some{n} : Mu()}, {W.Size(u, b) == Some{m} : Mu()}), Gc.Le(U32.to_nat(n), U32.to_nat(m))))))

def Shared.same(+u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Grows(v, u, 1), Gc.And(Grows(v, u, 2), Sc.Buffer.same(u, v, 3)))

# What the host was asked
# -----------------------

# the first lane waits for its pieces, or it is short of memory
def Wish(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.Alt(S.Link.is(v, two, G.At.mode(), G.Mode.asked()), S.Link.is(v, two, G.At.short(), 2))

# The question, as the first lane left it in v, and the act
def Facts(k: Reply, x: H.Act, +two: Nat, +v: Mm.Buffers) -> Data:
  match k x:
    case Reply.stay{} H.Act.idle{}:
      S.Control.is(v, 0, 0)
    case Reply.stay{} H.Act.more{+a, +k}:
      Gc.And({a == 1 : U32}, Gc.And(S.Control.is(v, 0, 4), Gc.And(S.Link.is(v, two, G.At.asks(), 0), Gc.And({W.Size(v, 1) == Some{U32.mul(k, 16384)} : Mu()}, S.Control.is(v, 34, k)))))
    case Reply.said{} H.Act.more{+a, +k}:
      Gc.And(S.Control.is(v, 0, 4), Gc.And(S.Control.is(v, 3, a), Gc.And(S.Control.is(v, 5, 0), Gc.And(S.Link.is(v, two, G.At.asks(), a), Gc.And(S.Yes(U32.is_lt(k, 65536)), N.Pages.more(v, a, k))))))
    case Reply.more{} H.Act.more{+a, +k}:
      Gc.And({a == 1 : U32}, Gc.And(S.Control.is(v, 0, 4), Gc.And(S.Control.is(v, 3, 1), Gc.And(S.Control.is(v, 5, 0), Gc.And(S.Link.is(v, two, G.At.asks(), 0), Gc.And(S.Yes(U32.is_lt(k, 65536)), Gc.And(Wish(two, v), Hp.Ex(U32, p => Gc.And(N.Pages.are(v, 1, p), S.Yes(U32.is_lt(p, k)))))))))))
    case _ _:
      Empty

def Base(r: Host, +two: Nat, +v: Mm.Buffers) -> Data:
  match r:
    case Host{_, +x, _, +k}:
      Gc.And(H.Fine(v, x), Gc.And(Gc.And(H.Whole(v, 1), H.Whole(v, 2)), Facts(k, x, two, v)))

# the count of the pages that the first lane writes first
def Say(x: H.Act, v: Mm.Buffers) -> Mm.Buffers:
  match x:
    case H.Act.idle{}:
      v
    case H.Act.more{+a, +k}:
      Sv.Spirv.with_control(v, N.Served.count(a), k)

def To(r: Host, +v: Mm.Buffers) -> Mm.Buffers:
  match r:
    case Host{_, +x, +t, _}:
      Say(x, H.To(v, x, t))

# the first lane: all of it. Another one: its status, and the words of a question
def Status(b: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match b:
    case True{}:
      Gc.And({u == To(r, v) : Mm.Buffers}, Base(r, two, v))
    case False{}:
      S.Words.both(5n, u, 0, 0n, v, 0, 0n)

# what a lane sees. b: whether it is the first one
def Sim(+b: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Words.sim(Sl.Slice.size(two), b, Sl.Slice.links(two), v, u), Gc.And(Status(b, r, two, v, u), Shared.same(u, v)))

# all slices are numbers below 2^30
def Room(+two: Nat) -> Data:
  S.Yes(Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))))

# the host answered: from bs to cs
def Near(+l: Nat, +r: Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({l == 0n : Nat}, Gc.And({cs == To(r, bs) : Mm.Buffers}, Gc.And(Room(two), Base(r, two, bs))))

# One word
# --------

def loose.no(b: Bool, +q: Bool, +h: {q == False{} : Bool}) -> {b && q == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def word.of(+b: Bool, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +nl: {b && Is.loose(links, p) == False{} : Bool}, h: Word.sim(b, links, v, u, p)) -> Same.at(u, v, p):
  match h:
    case Inl{e}:
      K.ff(Same.at(u, v, p), (%nl : {_ == True{} : Bool}; e))
    case Inr{e}:
      e

def words.if(q: Bool, +n: Nat, +p: Nat, +b: Bool, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: {Nat.is_eq(p, n) == q : Bool}, +h: {Nat.is_lt(p, 1n+n) == True{} : Bool}, +x: Word.sim(b, links, v, u, n), next: {Nat.is_lt(p, n) == True{} : Bool} -> Word.sim(b, links, v, u, p)) -> Word.sim(b, links, v, u, p):
  match q:
    case True{}:
      %Equal.sym(Nat, p, n, K.eq.nat(p, n, e)) : Word.sim(b, links, v, u, _)
      x
    case False{}:
      next(K.lt.before(p, n, h, e))

def words(n: Nat, +p: Nat, +b: Bool, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +h: {Nat.is_lt(p, n) == True{} : Bool}, w: Words.sim(n, b, links, v, u)) -> Word.sim(b, links, v, u, p):
  match n w:
    case 0n _:
      K.lt.zero((Word.sim(b, links, v, u, p)), p, h)
    case 1n++n Tuple{+x, +rest}:
      words.if(Nat.is_eq(p, n), n, p, b, links, v, u, {==}, h, x, g => words(n, p, b, links, v, u, g, rest))

# A word that may not change is the same
def same(+b: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +hp: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +nl: {b && Is.loose(Sl.Slice.links(two), p) == False{} : Bool}, h: Sim(b, r, two, v, u)) -> Same.at(u, v, p):
  match h:
    case (w, _):
      word.of(b, Sl.Slice.links(two), v, u, p, nl, words(Sl.Slice.size(two), p, b, Sl.Slice.links(two), v, u, hp, w))

def link.loose(+b: Bool, +r: Host, +two: Nat, +q: Nat, +nl: {b && Is.link(q) == False{} : Bool}) -> {b && Is.loose(Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), q)) == False{} : Bool}:
  nl

# A link stays
def link.at(+b: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +x: U32, +s: Sim(b, r, two, v, u), +hq: Gc.Le(1n+q, 128n), +nl: {b && Is.link(q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(u, two, Gr.U(q), x):
  +z = Sl.Slice.links(two)
  %Gr.nat(z, q) : {Me.Read(u, 0, _) == Some{x} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(Nat.add(z, q))), Me.Read(v, 0, Gr.U(Nat.add(z, q))), Some{x}, same(b, r, two, v, u, Nat.add(z, q), K.le.lt(Nat.add(z, q), Sl.Slice.size(two), Sl.link.word(two, q, hq)), link.loose(b, r, two, q, nl), s),
    (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : {Me.Read(v, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def first.lt(+two: Nat, +p: Nat, +hp: Gc.Le(1n+p, 128n)) -> {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}:
  K.le.lt(p, Sl.Slice.size(two), K.le.trans(1n+p, 128n, Sl.Slice.size(two), hp, {==}))

# the same for a number that is written out: it is none of the words that may change
def link(+b: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +x: U32, +s: Sim(b, r, two, v, u), +hq: Gc.Le(1n+q, 128n), +nl: {Is.link(q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(u, two, Gr.U(q), x):
  link.at(b, r, two, v, u, q, x, s, hq, loose.no(b, Is.link(q), nl), h)

def control.at(+b: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +x: U32, +s: Sim(b, r, two, v, u), +hp: Gc.Le(1n+p, 128n), +nl: {b && Is.loose(Sl.Slice.links(two), p) == False{} : Bool}, h: S.Control.is(v, Gr.U(p), x)) -> S.Control.is(u, Gr.U(p), x):
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Some{x}, same(b, r, two, v, u, p, first.lt(two, p, hp), nl, s), h)

# a word of the machine stays
def control(+b: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +x: U32, +s: Sim(b, r, two, v, u), +hp: Gc.Le(1n+p, 128n), +nl: {Is.loose(Sl.Slice.links(two), p) == False{} : Bool}, h: S.Control.is(v, Gr.U(p), x)) -> S.Control.is(u, Gr.U(p), x):
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Some{x}, same(b, r, two, v, u, p, first.lt(two, p, hp), loose.no(b, Is.loose(Sl.Slice.links(two), p), nl), s), h)

# The memory
# ----------

def at.read(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +e: {Mm.Buffers.at(u, b) == Mm.Buffers.at(v, b) : MB()}) -> {Me.Read(u, b, i) == Me.Read(v, b, i) : Mu()}:
  Equal.cong(MB(), Mu(), m => W.Read.at(m, i), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), e)

def at.size(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +n: U32, +e: {Mm.Buffers.at(u, b) == Mm.Buffers.at(v, b) : MB()}, h: {W.Size(v, b) == Some{n} : Mu()}) -> {W.Size(u, b) == Some{n} : Mu()}:
  Equal.trans(Mu(), W.Size(u, b), W.Size(v, b), Some{n}, Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), e), h)

def both.move(n: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +v2: Mm.Buffers, +u2: Mm.Buffers, +e: {Mm.Buffers.at(v2, b) == Mm.Buffers.at(v, b) : MB()}, +f: {Mm.Buffers.at(u2, b) == Mm.Buffers.at(u, b) : MB()}, h: S.Words.both(n, v, b, 0n, u, b, 0n)) -> S.Words.both(n, v2, b, 0n, u2, b, 0n):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, more}:
      (Equal.trans(Mu(), Me.Read(v2, b, Gr.U(p)), Me.Read(v, b, Gr.U(p)), Me.Read(u2, b, Gr.U(p)), at.read(v, v2, b, Gr.U(p), e), Equal.trans(Mu(), Me.Read(v, b, Gr.U(p)), Me.Read(u, b, Gr.U(p)), Me.Read(u2, b, Gr.U(p)), x, Equal.sym(Mu(), Me.Read(u2, b, Gr.U(p)), Me.Read(u, b, Gr.U(p)), at.read(u, u2, b, Gr.U(p), f)))),
        both.move(p, v, u, b, v2, u2, e, f, more))

def grows.move(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +v2: Mm.Buffers, +u2: Mm.Buffers, +e: {Mm.Buffers.at(v2, b) == Mm.Buffers.at(v, b) : MB()}, +f: {Mm.Buffers.at(u2, b) == Mm.Buffers.at(u, b) : MB()}, h: Grows(v, u, b)) -> Grows(v2, u2, b):
  match h:
    case Tuple{Tuple{+n, Tuple{a, c}}, Tuple{+m, Tuple{+k, Tuple{Tuple{x, y}, z}}}}:
      ((n, (at.size(v, v2, b, n, e, a), both.move(U32.to_nat(n), v, u, b, v2, u2, e, f, c))), (m, (k, ((at.size(v, v2, b, m, e, x), at.size(u, u2, b, k, f, y)), z))))

def grows.refl(+v: Mm.Buffers, +b: U32, h: H.Whole(v, b)) -> Grows(v, v, b):
  match h:
    case Tuple{+n, Tuple{+s, _}}:
      ((n, (s, H.sames(U32.to_nat(n), v, v, b, {==}))), (n, (n, ((s, s), K.le.refl(U32.to_nat(n))))))

def wider.at(+v: Mm.Buffers, +t: Nat, +a: U32, +k: U32, +n: U32, +pa: H.Place(a), +s: {W.Size(v, a) == Some{n} : Mu()}, +le: Gc.Le(U32.to_nat(n), U32.to_nat(U32.mul(k, 16384))), z: H.Sized(v, a, n)) ->
  Hp.Ex(U32, n => Hp.Ex(U32, m => Gc.And(Gc.And({W.Size(v, a) == Some{n} : Mu()}, {W.Size(H.To(v, H.Act.more{a, k}, t), a) == Some{m} : Mu()}), Gc.Le(U32.to_nat(n), U32.to_nat(m))))):
  (+d, (+e, +q)) = z
  +h0 = {H.place.back(a, pa) : H.No(U32.is_eq(a, 0))}
  +w = {H.To(v, H.Act.more{a, k}, t) : Mm.Buffers}
  (n, (U32.mul(k, 16384), ((s, (%H.long.size(d, k) : {W.Size(w, a) == Some{_} : Mu()}; H.size.of(w, a, H.Long(k, d), Equal.trans(MB(), Mm.Buffers.at(w, a), Mm.Buffers.at(H.Done(v, H.Act.more{a, k}), a), Some{H.Long(k, d)}, H.to.at(v, H.Act.more{a, k}, t, a, h0),
      Equal.trans(MB(), Mm.Buffers.at(H.Done(v, H.Act.more{a, k}), a), Mm.Buffers.at(H.Grown(v, a, k), a), Some{H.Long(k, d)}, H.put.at(H.Grown(v, a, k), 4, k, a, h0), H.grown.same(v, a, k, d, e)))))), le)))

def wider.if(q: Bool, +v: Mm.Buffers, +t: Nat, +a: U32, +k: U32, +b: U32, +pb: H.Place(b), +e: {U32.is_eq(b, a) == q : Bool}, f: H.Fine(v, H.Act.more{a, k}), h: H.Whole(v, b)) -> Hp.Ex(U32, n => Hp.Ex(U32, m => Gc.And(Gc.And({W.Size(v, b) == Some{n} : Mu()}, {W.Size(H.To(v, H.Act.more{a, k}, t), b) == Some{m} : Mu()}), Gc.Le(U32.to_nat(n), U32.to_nat(m))))):
  match q f h:
    case True{} Tuple{+pa, Tuple{_, Tuple{+n, Tuple{+s, +le}}}} _:
      +d0 = {H.sized(v, a, n, s) : H.Sized(v, a, n)}
      %Equal.sym(U32, b, a, Qn.eq.of(b, a, e)) : Hp.Ex(U32, n => Hp.Ex(U32, m => Gc.And(Gc.And({W.Size(v, _) == Some{n} : Mu()}, {W.Size(H.To(v, H.Act.more{a, k}, t), _) == Some{m} : Mu()}), Gc.Le(U32.to_nat(n), U32.to_nat(m)))))
      wider.at(v, t, a, k, n, pa, s, le, d0)
    case False{} _ Tuple{+n, Tuple{+s, _}}:
      +same = {Equal.trans(MB(), Mm.Buffers.at(H.To(v, H.Act.more{a, k}, t), b), Mm.Buffers.at(H.Done(v, H.Act.more{a, k}), b), Mm.Buffers.at(v, b), H.to.at(v, H.Act.more{a, k}, t, b, H.place.back(b, pb)),
          Equal.trans(MB(), Mm.Buffers.at(H.Done(v, H.Act.more{a, k}), b), Mm.Buffers.at(H.Grown(v, a, k), b), Mm.Buffers.at(v, b), H.put.at(H.Grown(v, a, k), 4, k, b, H.place.back(b, pb)), H.grown.other(v, a, k, b, e))) : {Mm.Buffers.at(H.To(v, H.Act.more{a, k}, t), b) == Mm.Buffers.at(v, b) : MB()}}
      (n, (n, ((s, at.size(v, H.To(v, H.Act.more{a, k}, t), b, n, same, s)), K.le.refl(U32.to_nat(n)))))

def wider(+v: Mm.Buffers, x: H.Act, +t: Nat, +b: U32, +pb: H.Place(b), f: H.Fine(v, x), h: H.Whole(v, b)) -> Hp.Ex(U32, n => Hp.Ex(U32, m => Gc.And(Gc.And({W.Size(v, b) == Some{n} : Mu()}, {W.Size(H.To(v, x, t), b) == Some{m} : Mu()}), Gc.Le(U32.to_nat(n), U32.to_nat(m))))):
  match x f h:
    case H.Act.idle{} _ Tuple{+n, Tuple{+s, _}}:
      (n, (n, ((s, at.size(v, H.To(v, H.Act.idle{}, t), b, n, H.to.at(v, H.Act.idle{}, t, b, H.place.back(b, pb)), s)), K.le.refl(U32.to_nat(n)))))
    case H.Act.more{+a, +k} f h:
      wider.if(U32.is_eq(b, a), v, t, a, k, b, pb, {==}, f, h)

# LEMMA: the host leaves all that was there
def grows(+v: Mm.Buffers, +x: H.Act, +t: Nat, +b: U32, +pb: H.Place(b), +f: H.Fine(v, x), +h: H.Whole(v, b)) -> Grows(v, H.To(v, x, t), b):
  (K.p2.fst(N.Longer(v, H.To(v, x, t), b), H.Whole(H.To(v, x, t), b), H.kept(v, x, t, b, pb, f, h)), wider(v, x, t, b, pb, f, h))

# Say writes one word, of the buffer 0
def say.at(x: H.Act, +v: Mm.Buffers, +b: U32, +h0: H.No(U32.is_eq(b, 0))) -> {Mm.Buffers.at(Say(x, v), b) == Mm.Buffers.at(v, b) : MB()}:
  match x:
    case H.Act.idle{}:
      {==}
    case H.Act.more{+a, +k}:
      H.put.at(v, N.Served.count(a), k, b, h0)

def Free(+j: U32) -> Data:
  Gc.And(H.No(U32.is_eq(j, 34)), H.No(U32.is_eq(j, 38)))

def say.word.of(a: U32, +v: Mm.Buffers, +k: U32, +j: U32, pa: H.Place(a), h: Free(j)) -> {Me.Read(Sv.Spirv.with_control(v, N.Served.count(a), k), 0, j) == Me.Read(v, 0, j) : Mu()}:
  match pa h:
    case Inl{e} Tuple{x, _}:
      %Equal.sym(U32, a, 1, e) : {Me.Read(Sv.Spirv.with_control(v, N.Served.count(_), k), 0, j) == Me.Read(v, 0, j) : Mu()}
      H.put.other(v, 34, k, j, x)
    case Inr{e} Tuple{_, y}:
      %Equal.sym(U32, a, 2, e) : {Me.Read(Sv.Spirv.with_control(v, N.Served.count(_), k), 0, j) == Me.Read(v, 0, j) : Mu()}
      H.put.other(v, 38, k, j, y)

def say.word(x: H.Act, +bs: Mm.Buffers, +v: Mm.Buffers, +j: U32, f: H.Fine(bs, x), h: Free(j)) -> {Me.Read(Say(x, v), 0, j) == Me.Read(v, 0, j) : Mu()}:
  match x f:
    case H.Act.idle{} _:
      {==}
    case H.Act.more{+a, +k} Tuple{+pa, _}:
      say.word.of(a, v, k, j, pa, h)

def shared.to(r: Host, +two: Nat, +v: Mm.Buffers, h: Base(r, two, v)) -> Shared.same(To(r, v), v):
  match r h:
    case Host{_, +x, +t, _} Tuple{+f, Tuple{Tuple{+a, +c}, _}}:
      +w = {H.To(v, x, t) : Mm.Buffers}
      (grows.move(v, w, 1, v, Say(x, w), {==}, say.at(x, w, 1, {==}), grows(v, x, t, 1, Inl{{==}}, f, a)), (grows.move(v, w, 2, v, Say(x, w), {==}, say.at(x, w, 2, {==}), grows(v, x, t, 2, Inr{{==}}, f, c)),
        Equal.trans(MB(), Mm.Buffers.at(Say(x, w), 3), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), say.at(x, w, 3, {==}), Equal.trans(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(H.Done(v, x), 3), Mm.Buffers.at(v, 3), H.to.at(v, x, t, 3, {==}), H.done.code(v, x, f)))))

def shared(+b: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, s: Sim(b, r, two, v, u)) -> Shared.same(u, v):
  match s:
    case (_, (_, e)):
      e

def status(+b: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, s: Sim(b, r, two, v, u)) -> Status(b, r, two, v, u):
  match s:
    case (_, (e, _)):
      e

def memory(+b: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, s: Sim(b, r, two, v, u)) -> Grows(v, u, 1):
  match s:
    case (_, (_, (e, _))):
      e

# a word of the memory stays
def read(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, e: Grows(v, u, 1), h: {Me.Read(v, 1, i) == Some{x} : Mu()}) -> {Me.Read(u, 1, i) == Some{x} : Mu()}:
  match e:
    case (l, _):
      Cn.longer(1, v, u, l, i, x, h)

# The words of control
# --------------------

def far.word.of(+x: H.Act, +t: Nat, +v: Mm.Buffers, +j: U32, +hj: H.Far(j), +fj: Free(j), +f: H.Fine(v, x)) -> {Me.Read(Say(x, H.To(v, x, t)), 0, j) == Me.Read(v, 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(Say(x, H.To(v, x, t)), 0, j), Me.Read(H.To(v, x, t), 0, j), Me.Read(v, 0, j), say.word(x, v, H.To(v, x, t), j, f, fj), H.to.word(v, x, t, j, hj, f))

def near.word(+r: Host, +two: Nat, +v: Mm.Buffers, +j: U32, +hj: H.Far(j), +fj: Free(j), h: Base(r, two, v)) -> {Me.Read(To(r, v), 0, j) == Me.Read(v, 0, j) : Mu()}:
  match r h:
    case Host{_, +x, +t, _} Tuple{f, _}:
      far.word.of(x, t, v, j, hj, fj, f)

# above 38 there is no such word
def free.far(+p: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +lt: S.Yes(Nat.is_lt(38n, p))) -> Free(Gr.U(p)):
  (H.far.one(34n, p, {==}, fp, K.lt.le.lt(34n, 38n, p, {==}, K.lt.weak(38n, p, lt))), H.far.one(38n, p, {==}, fp, lt))

def far.word(+r: Host, +two: Nat, +v: Mm.Buffers, +p: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +lt: S.Yes(Nat.is_lt(38n, p)), h: Base(r, two, v)) -> Same.at(To(r, v), v, p):
  near.word(r, two, v, Gr.U(p), H.far(p, fp, K.lt.le.lt(4n, 38n, p, {==}, K.lt.weak(38n, p, lt))), free.far(p, fp, lt), h)

def eq.word(+p: Nat, +c: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +fc: S.Yes(Nu.fits(Nm.n32(), c)), h: {Nat.is_eq(p, c) == False{} : Bool}) -> H.No(U32.is_eq(Gr.U(p), Gr.U(c))):
  %Nu.u32.from(p) : H.No(U32.is_eq(_, Gr.U(c)))
  %Nu.u32.from(c) : H.No(U32.is_eq(U32.from_nat(p), _))
  Equal.trans(Bool, U32.is_eq(U32.from_nat(p), U32.from_nat(c)), Nat.is_eq(p, c), False{}, Sh.u32.eq.nat(p, c, fp, fc), h)

def or.no(a: Bool, b: Bool, h: {a || b == False{} : Bool}) -> Gc.And({a == False{} : Bool}, {b == False{} : Bool}):
  match a b h:
    case False{} False{} _:
      ({==}, {==})
    case False{} True{} h:
      K.ft(Gc.And({False{} == False{} : Bool}, {True{} == False{} : Bool}), h)
    case True{} _ h:
      K.ft(Gc.And({True{} == False{} : Bool}, {b == False{} : Bool}), h)

def word.six(+r: Host, +two: Nat, +v: Mm.Buffers, +q: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), 5n+q)), +h: Base(r, two, v), n: Gc.And({Nat.is_eq(5n+q, 34n) == False{} : Bool}, {Nat.is_eq(5n+q, 38n) == False{} : Bool})) -> Same.at(To(r, v), v, 5n+q):
  (n1, n2) = n
  near.word(r, two, v, Gr.U(5n+q), H.far(5n+q, fp, {==}), (eq.word(5n+q, 34n, fp, {==}, n1), eq.word(5n+q, 38n, fp, {==}, n2)), h)

def word.five(c: Bool, +r: Host, +two: Nat, +v: Mm.Buffers, +q: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), 5n+q)), +h: Base(r, two, v), e: {Nat.is_eq(5n+q, 34n) || Nat.is_eq(5n+q, 38n) == c : Bool}) -> Gc.Alt(S.Yes(c), Same.at(To(r, v), v, 5n+q)):
  match c e:
    case True{} _:
      Inl{{==}}
    case False{} e:
      Inr{word.six(r, two, v, q, fp, h, or.no(Nat.is_eq(5n+q, 34n), Nat.is_eq(5n+q, 38n), e))}

def word.to(p: Nat, +r: Host, +two: Nat, +v: Mm.Buffers, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +h: Base(r, two, v)) -> Word.sim(True{}, Sl.Slice.links(two), v, To(r, v), p):
  match p fp:
    case 0n _:
      Inl{{==}}
    case 1n _:
      Inr{near.word(r, two, v, 1, ({==}, ({==}, {==})), ({==}, {==}), h)}
    case 2n _:
      Inl{{==}}
    case 3n _:
      Inr{near.word(r, two, v, 3, ({==}, ({==}, {==})), ({==}, {==}), h)}
    case 4n _:
      Inl{{==}}
    case 5n+(+q) +fp:
      word.five(Nat.is_eq(5n+q, 34n) || Nat.is_eq(5n+q, 38n), r, two, v, q, fp, h, {==})

def words.to(n: Nat, +r: Host, +two: Nat, +v: Mm.Buffers, +fn: S.Yes(Nu.fits(Nm.n32(), n)), +h: Base(r, two, v)) -> Words.sim(n, True{}, Sl.Slice.links(two), v, To(r, v)):
  match n fn:
    case 0n _:
      Unit{}
    case 1n++p +fn:
      +fp = {Nu.fits.le(Nm.n32(), p, 1n+p, K.le.succ(p, p, K.le.refl(p)), fn) : S.Yes(Nu.fits(Nm.n32(), p))}
      (word.to(p, r, two, v, fp, h), words.to(p, r, two, v, fp, h))

def small(+two: Nat, +sm: Sw.Small(two)) -> S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))):
  (a, _) = sm
  a

# LEMMA: what the first lane sees
def first.to(+r: Host, +two: Nat, +v: Mm.Buffers, +f: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Base(r, two, v)) -> Sim(True{}, r, two, v, To(r, v)):
  (words.to(Sl.Slice.size(two), r, two, v, f, h), (({==}, h), shared.to(r, two, v, h)))

# A lane that is not the first one
# --------------------------------

def other.word(+r: Host, +two: Nat, +bs: Mm.Buffers, +j: Nat, +p: Nat, +rm: Room(two), +hj: Gc.Le(2n+j, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), h: Base(r, two, bs)) ->
  {Me.Read(To(r, bs), 0, U32.add(Sw.At(1n+j, two), Gr.U(p))) == Me.Read(bs, 0, U32.add(Sw.At(1n+j, two), Gr.U(p))) : Mu()}:
  +z = {Sl.Slice.size(two) : Nat}
  +a = {Nat.add(Nat.mul(1n+j, z), p) : Nat}
  +in = {K.le.trans(a, 1n+a, Nat.mul(64n, z), K.le.succ(a, a, K.le.refl(a)), Ac.inside(1n+j, p, z, hj, hp)) : Gc.Le(a, Nat.mul(64n, z))}
  +fp = {Nu.fits.le(Nm.n32(), a, Nat.mul(64n, z), in, Nu.fits.more(Nm.n30(), 2n, Nat.mul(64n, z), rm)) : S.Yes(Nu.fits(Nm.n32(), a))}
  +up = {K.le.trans(z, Nat.mul(1n+j, z), a, K.le.add(z, Nat.mul(j, z)), K.le.add(Nat.mul(1n+j, z), p)) : Gc.Le(z, a)}
  +lt = {K.le.lt(38n, a, K.le.trans(39n, z, a, {==}, up)) : S.Yes(Nat.is_lt(38n, a))}
  %Gr.nat(Nat.mul(1n+j, z), p) : {Me.Read(To(r, bs), 0, _) == Me.Read(bs, 0, _) : Mu()}
  far.word(r, two, bs, a, fp, lt, h)

def other.words(n: Nat, +r: Host, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +j: Nat, +rm: Room(two), +hj: Gc.Le(2n+j, 64n), +hn: Gc.Le(n, Sl.Slice.size(two)), +h: Base(r, two, bs), +vw: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(1n+j, two)), +uw: Sc.Words.same(Sl.Slice.size(two), u, To(r, bs), Sw.At(1n+j, two))) ->
  Words.sim(n, False{}, Sl.Slice.links(two), v, u):
  match n hn:
    case 0n _:
      Unit{}
    case 1n++p +hn:
      +at = {U32.add(Sw.At(1n+j, two), Gr.U(p)) : U32}
      +lt = {K.le.lt(p, Sl.Slice.size(two), hn) : {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}}
      (Inr{Equal.trans(Mu(), Me.Read(u, 0, Gr.U(p)), Me.Read(To(r, bs), 0, at), Me.Read(v, 0, Gr.U(p)), Sc.words.at(Sl.Slice.size(two), u, To(r, bs), Sw.At(1n+j, two), p, lt, uw),
          Equal.trans(Mu(), Me.Read(To(r, bs), 0, at), Me.Read(bs, 0, at), Me.Read(v, 0, Gr.U(p)), other.word(r, two, bs, j, p, rm, hj, hn, h), Equal.sym(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, at), Sc.words.at(Sl.Slice.size(two), v, bs, Sw.At(1n+j, two), p, lt, vw))))},
        other.words(p, r, two, bs, v, u, j, rm, hj, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), h, vw, uw))

def five(n: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +hn: Gc.Le(n, Sl.Slice.size(two)), +w: Words.sim(Sl.Slice.size(two), False{}, Sl.Slice.links(two), v, u)) -> S.Words.both(n, u, 0, 0n, v, 0, 0n):
  match n hn:
    case 0n _:
      Unit{}
    case 1n++p +hn:
      (word.of(False{}, Sl.Slice.links(two), v, u, p, {==}, words(Sl.Slice.size(two), p, False{}, Sl.Slice.links(two), v, u, K.le.lt(p, Sl.Slice.size(two), hn), w)), five(p, two, v, u, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), w))

# each lane sees u now, in place of v
def Seen(+b: Bool, +r: Host, +i: Nat, +two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, two, u), Sim(b, r, two, v, u)))

def same.move(+v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, a: Sc.Shared.same(v, bs), b: Shared.same(cs, bs), c: Sc.Shared.same(u, cs)) -> Shared.same(u, v):
  match a b c:
    case Tuple{+a1, Tuple{+a2, +a3}} Tuple{b1, Tuple{b2, b3}} Tuple{+c1, Tuple{+c2, +c3}}:
      (grows.move(bs, cs, 1, v, u, a1, c1, b1), (grows.move(bs, cs, 2, v, u, a2, c2, b2), Equal.trans(MB(), Mm.Buffers.at(u, 3), Mm.Buffers.at(cs, 3), Mm.Buffers.at(v, 3), c3, Equal.trans(MB(), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), Mm.Buffers.at(v, 3), b3, Equal.sym(MB(), Mm.Buffers.at(v, 3), Mm.Buffers.at(bs, 3), a3)))))

def seen.other(+j: Nat, +r: Host, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +rm: Room(two), +hj: Gc.Le(2n+j, 64n), +h: Base(r, two, bs), vw: S.View.of(bs, 1n+j, two, v), x: Sigma<&2, &2, Mm.Buffers, u => S.View.of(To(r, bs), 1n+j, two, u)>) -> Seen(False{}, r, 1n+j, two, v, To(r, bs)):
  match vw x:
    case Tuple{+a, Tuple{_, +b}} Tuple{+u, Tuple{+c, Tuple{+d, +e}}}:
      +w = {other.words(Sl.Slice.size(two), r, two, bs, v, u, j, rm, hj, K.le.refl(Sl.Slice.size(two)), h, a, c) : Words.sim(Sl.Slice.size(two), False{}, Sl.Slice.links(two), v, u)}
      (u, ((c, (d, e)), (w, (five(5n, two, v, u, {==}, w), same.move(v, bs, To(r, bs), u, b, shared.to(r, two, bs, h), e)))))

# The first lane
# --------------

def view.lt(+two: Nat, +p: Nat, +f: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +hp: Gc.Le(1n+p, 128n)) -> {U32.is_lt(Gr.U(p), Gr.U(Sl.Slice.size(two))) == True{} : Bool}:
  +z = Sl.Slice.size(two)
  +hz = {K.le.trans(1n+p, 128n, z, hp, {==}) : Gc.Le(1n+p, z)}
  Sv0.u.lt(p, z, Nu.fits.le(Nm.n32(), p, z, K.le.trans(p, 1n+p, z, K.le.succ(p, p, K.le.refl(p)), hz), f), f, K.le.lt(p, z, hz))

def view.has(+two: Nat, +v: Mm.Buffers, +p: Nat, +f: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +hp: Gc.Le(1n+p, 128n), +lo: S.Yes(U32.is_lt(Gr.U(p), 1073741824)), z: H.Sized(v, 0, Gr.U(Sl.Slice.size(two)))) -> H.Has(v, Gr.U(p)):
  match z:
    case Tuple{+d, Tuple{e, +s}}:
      (d, (e, K.and.i(U32.is_lt(Gr.U(p), 1073741824), U32.is_lt(Gr.U(p), Mm.Buffer.size(d)), lo, (%Equal.sym(U32, Mm.Buffer.size(d), Gr.U(Sl.Slice.size(two)), s) : {U32.is_lt(Gr.U(p), _) == True{} : Bool}; view.lt(two, p, f, hp)))))

def has.read(+v: Mm.Buffers, +j: U32, h: H.Has(v, j)) -> Hp.Ex(U32, y => S.Control.is(v, j, y)):
  match h:
    case Tuple{+d, Tuple{+e, +y}}:
      (U32{Mm.Buffer.word(d, j)}, (%Equal.sym(MB(), Mm.Buffers.at(v, 0), Some{d}, e) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, j)) == Some{U32{Mm.Buffer.word(d, j)}} : Mu()}; %Equal.sym(Bool, Me.Has(d, j), True{}, y) : {Bool.pick(Mu(), _, Some{U32{Mm.Buffer.word(d, j)}}, None{}) == Some{U32{Mm.Buffer.word(d, j)}} : Mu()}; {==}))

def first.word(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +w: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(0n, two))) -> Same.at(v, bs, p):
  %Gr.zero.l(Gr.U(p)) : {Me.Read(v, 0, Gr.U(p)) == Me.Read(bs, 0, _) : Mu()}
  Sc.words.at(Sl.Slice.size(two), v, bs, Sw.At(0n, two), p, K.le.lt(p, Sl.Slice.size(two), hp), w)

def has.move(+v: Mm.Buffers, +bs: Mm.Buffers, +j: U32, +e: {Me.Read(v, 0, j) == Me.Read(bs, 0, j) : Mu()}, h: Hp.Ex(U32, y => S.Control.is(v, j, y))) -> H.Has(bs, j):
  match h:
    case Tuple{+y, +x}:
      H.has(bs, j, y, Equal.trans(Mu(), Me.Read(bs, 0, j), Me.Read(v, 0, j), Some{y}, Equal.sym(Mu(), Me.Read(v, 0, j), Me.Read(bs, 0, j), e), x))

def some.both(+v: Mm.Buffers, +bs: Mm.Buffers, +j: U32, +y: U32, a: S.Control.is(v, j, y), b: S.Control.is(bs, j, y)) -> {Me.Read(v, 0, j) == Me.Read(bs, 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(v, 0, j), Some{y}, Me.Read(bs, 0, j), a, Equal.sym(Mu(), Me.Read(bs, 0, j), Some{y}, b))

def turns(+v: Mm.Buffers, +x: H.Act, +t: Nat, +f: H.Fine(v, x), h: H.Has(v, 2)) -> S.Control.is(H.To(v, x, t), 2, U32.from_nat(t)):
  H.put.there(Sv.Spirv.with_control(H.Done(v, x), 0, 0), 2, U32.from_nat(t), H.put.has(H.Done(v, x), 0, 0, 2, H.done.has(v, x, 2, f, h)))

def four.done(+v: Mm.Buffers, +x: H.Act, +t: Nat) -> {Me.Read(H.To(v, x, t), 0, 4) == Me.Read(H.Done(v, x), 0, 4) : Mu()}:
  Equal.trans(Mu(), Me.Read(H.To(v, x, t), 0, 4), Me.Read(Sv.Spirv.with_control(H.Done(v, x), 0, 0), 0, 4), Me.Read(H.Done(v, x), 0, 4), H.put.other(Sv.Spirv.with_control(H.Done(v, x), 0, 0), 2, U32.from_nat(t), 4, {==}), H.put.other(H.Done(v, x), 0, 0, 4, {==}))

def four.at(+v: Mm.Buffers, +bs: Mm.Buffers, x: H.Act, +e: {Me.Read(v, 0, 4) == Me.Read(bs, 0, 4) : Mu()}, f: H.Fine(v, x), hv: H.Has(v, 4), hb: H.Has(bs, 4)) -> {Me.Read(H.Done(v, x), 0, 4) == Me.Read(H.Done(bs, x), 0, 4) : Mu()}:
  match x f:
    case H.Act.idle{} _:
      e
    case H.Act.more{+a, +k} Tuple{+pa, _}:
      some.both(H.Done(v, H.Act.more{a, k}), H.Done(bs, H.Act.more{a, k}), 4, k, H.put.there(H.Grown(v, a, k), 4, k, H.grown.has(v, a, k, pa, 4, hv)), H.put.there(H.Grown(bs, a, k), 4, k, H.grown.has(bs, a, k, pa, 4, hb)))

def four(+v: Mm.Buffers, +bs: Mm.Buffers, +x: H.Act, +t: Nat, +e: {Me.Read(v, 0, 4) == Me.Read(bs, 0, 4) : Mu()}, +f: H.Fine(v, x), hv: H.Has(v, 4), hb: H.Has(bs, 4)) -> {Me.Read(H.To(v, x, t), 0, 4) == Me.Read(H.To(bs, x, t), 0, 4) : Mu()}:
  Equal.trans(Mu(), Me.Read(H.To(v, x, t), 0, 4), Me.Read(H.Done(v, x), 0, 4), Me.Read(H.To(bs, x, t), 0, 4), four.done(v, x, t), Equal.trans(Mu(), Me.Read(H.Done(v, x), 0, 4), Me.Read(H.Done(bs, x), 0, 4), Me.Read(H.To(bs, x, t), 0, 4), four.at(v, bs, x, e, f, hv, hb), Equal.sym(Mu(), Me.Read(H.To(bs, x, t), 0, 4), Me.Read(H.Done(bs, x), 0, 4), four.done(bs, x, t))))

def kept.word(+v: Mm.Buffers, +bs: Mm.Buffers, +x: H.Act, +t: Nat, +j: U32, +hj: H.Far(j), +e: {Me.Read(v, 0, j) == Me.Read(bs, 0, j) : Mu()}, +f: H.Fine(v, x), +g: H.Fine(bs, x)) -> {Me.Read(H.To(v, x, t), 0, j) == Me.Read(H.To(bs, x, t), 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(H.To(v, x, t), 0, j), Me.Read(v, 0, j), Me.Read(H.To(bs, x, t), 0, j), H.to.word(v, x, t, j, hj, f), Equal.trans(Mu(), Me.Read(v, 0, j), Me.Read(bs, 0, j), Me.Read(H.To(bs, x, t), 0, j), e, Equal.sym(Mu(), Me.Read(H.To(bs, x, t), 0, j), Me.Read(bs, 0, j), H.to.word(bs, x, t, j, hj, g))))

# all words of the first slice, in two buffers that had the same ones
def Has3(+v: Mm.Buffers) -> Data:
  Gc.And(H.Has(v, 0), Gc.And(H.Has(v, 2), H.Has(v, 4)))

def slice.word(p: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +x: H.Act, +t: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +e: Same.at(v, bs, p), +f: H.Fine(v, x), +g: H.Fine(bs, x), +hv: Has3(v), +hb: Has3(bs)) -> Same.at(H.To(v, x, t), H.To(bs, x, t), p):
  match p fp e hv hb:
    case 0n _ _ Tuple{a, _} Tuple{b, _}:
      some.both(H.To(v, x, t), H.To(bs, x, t), 0, 0, H.open(v, t, x, H.done.has(v, x, 0, f, a)), H.open(bs, t, x, H.done.has(bs, x, 0, g, b)))
    case 1n _ +e _ _:
      kept.word(v, bs, x, t, 1, ({==}, ({==}, {==})), e, f, g)
    case 2n _ _ Tuple{_, Tuple{a, _}} Tuple{_, Tuple{b, _}}:
      some.both(H.To(v, x, t), H.To(bs, x, t), 2, U32.from_nat(t), turns(v, x, t, f, a), turns(bs, x, t, g, b))
    case 3n _ +e _ _:
      kept.word(v, bs, x, t, 3, ({==}, ({==}, {==})), e, f, g)
    case 4n _ +e Tuple{_, Tuple{_, a}} Tuple{_, Tuple{_, b}}:
      four(v, bs, x, t, e, f, a, b)
    case 5n+(+q) +fp +e _ _:
      kept.word(v, bs, x, t, Gr.U(5n+q), H.far(5n+q, fp, {==}), e, f, g)

def whole.move(+v: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(bs, b) : MB()}, h: H.Whole(bs, b)) -> H.Whole(v, b):
  match h:
    case Tuple{+n, Tuple{+s, +p}}:
      (n, (at.size(bs, v, b, n, e, s), p))

def size.move(+v: Mm.Buffers, +bs: Mm.Buffers, +a: U32, +n: U32, pa: H.Place(a), +sh: Sc.Shared.same(v, bs), h: {W.Size(bs, a) == Some{n} : Mu()}) -> {W.Size(v, a) == Some{n} : Mu()}:
  match pa sh:
    case Inl{+e} Tuple{+e1, _}:
      %Equal.sym(U32, a, 1, e) : {W.Size(v, _) == Some{n} : Mu()}
      at.size(bs, v, 1, n, e1, (%e : {W.Size(bs, _) == Some{n} : Mu()}; h))
    case Inr{+e} Tuple{_, Tuple{+e2, _}}:
      %Equal.sym(U32, a, 2, e) : {W.Size(v, _) == Some{n} : Mu()}
      at.size(bs, v, 2, n, e2, (%e : {W.Size(bs, _) == Some{n} : Mu()}; h))

def fine.move(+v: Mm.Buffers, +bs: Mm.Buffers, x: H.Act, +sh: Sc.Shared.same(v, bs), h: H.Fine(bs, x)) -> H.Fine(v, x):
  match x h:
    case H.Act.idle{} _:
      Unit{}
    case H.Act.more{+a, +k} Tuple{+pa, Tuple{+p, Tuple{+n, Tuple{+s, +le}}}}:
      (pa, (p, (n, (size.move(v, bs, a, n, pa, sh, s), le))))

def control.move(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +p: Nat, +x: U32, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +vw: S.View.of(bs, 0n, two, v), h: S.Control.is(bs, Gr.U(p), x)) -> S.Control.is(v, Gr.U(p), x):
  match vw:
    case (w, _):
      Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, Gr.U(p)), Some{x}, first.word(bs, two, v, p, hp, w), h)

def asks.move(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +x: U32, +f: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, 0n, two, v), h: S.Link.is(bs, two, G.At.asks(), x)) -> S.Link.is(v, two, G.At.asks(), x):
  Sw.slot.link(bs, 0n, two, v, 123n, x, f, {==}, vw, Sw.first.slot(bs, two, 123n, x, h))

def one.same(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, vw: S.View.of(bs, 0n, two, v)) -> {Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : MB()}:
  match vw:
    case (_, (_, (e, _))):
      e

def more.move(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +a: U32, +k: U32, +pa: H.Place(a), +vw: S.View.of(bs, 0n, two, v), h: N.Pages.more(bs, a, k)) -> N.Pages.more(v, a, k):
  match vw h:
    case Tuple{+w, Tuple{+s, +e}} Tuple{+y, Tuple{+p, Tuple{c, Tuple{Tuple{l, +z}, o}}}}:
      (y, (p, (control.move(bs, two, v, 4n, y, {==}, (w, (s, e)), c), ((l, size.move(v, bs, a, U32.mul(p, 16384), pa, e, z)), o))))

def wish.move(+two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +f: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, 0n, two, v), h: Wish(two, bs)) -> Wish(two, v):
  match h:
    case Inl{a}:
      Inl{Sw.slot.link(bs, 0n, two, v, 49n, G.Mode.asked(), f, {==}, vw, Sw.first.slot(bs, two, 49n, G.Mode.asked(), a))}
    case Inr{a}:
      Inr{Sw.slot.link(bs, 0n, two, v, 89n, 2, f, {==}, vw, Sw.first.slot(bs, two, 89n, 2, a))}

def facts.move(k: Reply, x: H.Act, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +f: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, 0n, two, v), fb: H.Fine(bs, x), h: Facts(k, x, two, bs)) -> Facts(k, x, two, v):
  match k x fb h:
    case Reply.stay{} H.Act.idle{} _ a:
      control.move(bs, two, v, 0n, 0, {==}, vw, a)
    case Reply.stay{} H.Act.more{+a, +k} _ Tuple{e, Tuple{b, Tuple{c, Tuple{+d, i}}}}:
      (e, (control.move(bs, two, v, 0n, 4, {==}, vw, b), (asks.move(bs, two, v, 0, f, vw, c), (at.size(bs, v, 1, U32.mul(k, 16384), one.same(bs, two, v, vw), d), control.move(bs, two, v, 34n, k, {==}, vw, i)))))
    case Reply.said{} H.Act.more{+a, +k} Tuple{+pa, _} Tuple{b, Tuple{c, Tuple{d, Tuple{e, Tuple{i, +m}}}}}:
      (control.move(bs, two, v, 0n, 4, {==}, vw, b), (control.move(bs, two, v, 3n, a, {==}, vw, c), (control.move(bs, two, v, 5n, 0, {==}, vw, d), (asks.move(bs, two, v, a, f, vw, e), (i, more.move(bs, two, v, a, k, pa, vw, m))))))
    case Reply.more{} H.Act.more{+a, +k} _ Tuple{e, Tuple{b, Tuple{c, Tuple{d, Tuple{g, Tuple{i, Tuple{w, Tuple{+p, Tuple{Tuple{+p1, +p2}, l}}}}}}}}}:
      (e, (control.move(bs, two, v, 0n, 4, {==}, vw, b), (control.move(bs, two, v, 3n, 1, {==}, vw, c), (control.move(bs, two, v, 5n, 0, {==}, vw, d), (asks.move(bs, two, v, 0, f, vw, g), (i, (wish.move(two, bs, v, f, vw, w), (p, ((p1, at.size(bs, v, 1, U32.mul(p, 16384), one.same(bs, two, v, vw), p2)), l)))))))))
    case Reply.said{} H.Act.idle{} _ a:
      Empty.absurd(Facts(Reply.said{}, H.Act.idle{}, two, v), a)
    case Reply.more{} H.Act.idle{} _ a:
      Empty.absurd(Facts(Reply.more{}, H.Act.idle{}, two, v), a)

def base.move(r: Host, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +f: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, 0n, two, v), h: Base(r, two, bs)) -> Base(r, two, v):
  match r vw h:
    case Host{_, +x, _, +k} Tuple{+w, Tuple{+s, Tuple{+e1, Tuple{+e2, +e3}}}} Tuple{+a, Tuple{Tuple{b, c}, d}}:
      (fine.move(v, bs, x, (e1, (e2, e3)), a), ((whole.move(v, bs, 1, e1, b), whole.move(v, bs, 2, e2, c)), facts.move(k, x, two, bs, v, f, (w, (s, (e1, (e2, e3)))), a, d)))

def Longs(m: MB(), +k: U32) -> MB():
  Maybe.map(&2, Mm.Buffer, Mm.Buffer, d => H.Long(k, d), m)

def grown.long(m: MB(), +v: Mm.Buffers, +a: U32, +k: U32, +e: {Mm.Buffers.at(v, a) == m : MB()}) -> {Mm.Buffers.at(H.Grown(v, a, k), a) == Longs(m, k) : MB()}:
  match m:
    case Some{+d}:
      H.grown.same(v, a, k, d, e)
    case None{}:
      %Equal.sym(MB(), Mm.Buffers.at(v, a), None{}, e) : {Mm.Buffers.at(H.Grow.of(v, a, k, _), a) == None{} : MB()}
      e

def grown.some(q: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +a: U32, +k: U32, +b: U32, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(bs, b) : MB()}, +s: {U32.is_eq(b, a) == q : Bool}, f: {Mm.Buffers.at(v, a) == Mm.Buffers.at(bs, a) : MB()}) -> {Mm.Buffers.at(H.Grown(v, a, k), a) == Mm.Buffers.at(H.Grown(bs, a, k), a) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(H.Grown(v, a, k), a), Longs(Mm.Buffers.at(v, a), k), Mm.Buffers.at(H.Grown(bs, a, k), a), grown.long(Mm.Buffers.at(v, a), v, a, k, {==}),
    Equal.trans(MB(), Longs(Mm.Buffers.at(v, a), k), Longs(Mm.Buffers.at(bs, a), k), Mm.Buffers.at(H.Grown(bs, a, k), a), Equal.cong(MB(), MB(), m => Longs(m, k), Mm.Buffers.at(v, a), Mm.Buffers.at(bs, a), f), Equal.sym(MB(), Mm.Buffers.at(H.Grown(bs, a, k), a), Longs(Mm.Buffers.at(bs, a), k), grown.long(Mm.Buffers.at(bs, a), bs, a, k, {==}))))

# The same buffer, as long as before in both, is the same when both got longer
def grown.at(q: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +a: U32, +k: U32, +b: U32, +s: {U32.is_eq(b, a) == q : Bool}, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(bs, b) : MB()}) -> {Mm.Buffers.at(H.Grown(v, a, k), b) == Mm.Buffers.at(H.Grown(bs, a, k), b) : MB()}:
  match q:
    case True{}:
      +ba = {Qn.eq.of(b, a, s) : {b == a : U32}}
      %Equal.sym(U32, b, a, ba) : {Mm.Buffers.at(H.Grown(v, a, k), _) == Mm.Buffers.at(H.Grown(bs, a, k), _) : MB()}
      grown.some(True{}, v, bs, a, k, b, e, s, (%ba : {Mm.Buffers.at(v, _) == Mm.Buffers.at(bs, _) : MB()}; e))
    case False{}:
      Equal.trans(MB(), Mm.Buffers.at(H.Grown(v, a, k), b), Mm.Buffers.at(v, b), Mm.Buffers.at(H.Grown(bs, a, k), b), H.grown.other(v, a, k, b, s), Equal.trans(MB(), Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), Mm.Buffers.at(H.Grown(bs, a, k), b), e, Equal.sym(MB(), Mm.Buffers.at(H.Grown(bs, a, k), b), Mm.Buffers.at(bs, b), H.grown.other(bs, a, k, b, s))))

def done.at(+v: Mm.Buffers, +bs: Mm.Buffers, x: H.Act, +b: U32, +h0: H.No(U32.is_eq(b, 0)), +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(bs, b) : MB()}) -> {Mm.Buffers.at(H.Done(v, x), b) == Mm.Buffers.at(H.Done(bs, x), b) : MB()}:
  match x:
    case H.Act.idle{}:
      e
    case H.Act.more{+a, +k}:
      Equal.trans(MB(), Mm.Buffers.at(H.Done(v, H.Act.more{a, k}), b), Mm.Buffers.at(H.Grown(v, a, k), b), Mm.Buffers.at(H.Done(bs, H.Act.more{a, k}), b), H.put.at(H.Grown(v, a, k), 4, k, b, h0),
        Equal.trans(MB(), Mm.Buffers.at(H.Grown(v, a, k), b), Mm.Buffers.at(H.Grown(bs, a, k), b), Mm.Buffers.at(H.Done(bs, H.Act.more{a, k}), b), grown.at(U32.is_eq(b, a), v, bs, a, k, b, {==}, e), Equal.sym(MB(), Mm.Buffers.at(H.Done(bs, H.Act.more{a, k}), b), Mm.Buffers.at(H.Grown(bs, a, k), b), H.put.at(H.Grown(bs, a, k), 4, k, b, h0))))

def to.same(+v: Mm.Buffers, +bs: Mm.Buffers, +x: H.Act, +t: Nat, +b: U32, +h0: H.No(U32.is_eq(b, 0)), +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(bs, b) : MB()}) -> {Mm.Buffers.at(H.To(v, x, t), b) == Mm.Buffers.at(H.To(bs, x, t), b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(H.To(v, x, t), b), Mm.Buffers.at(H.Done(v, x), b), Mm.Buffers.at(H.To(bs, x, t), b), H.to.at(v, x, t, b, h0), Equal.trans(MB(), Mm.Buffers.at(H.Done(v, x), b), Mm.Buffers.at(H.Done(bs, x), b), Mm.Buffers.at(H.To(bs, x, t), b), done.at(v, bs, x, b, h0, e), Equal.sym(MB(), Mm.Buffers.at(H.To(bs, x, t), b), Mm.Buffers.at(H.Done(bs, x), b), H.to.at(bs, x, t, b, h0))))

def slice.words(n: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +x: H.Act, +t: Nat, +hn: Gc.Le(n, Sl.Slice.size(two)), +fn: S.Yes(Nu.fits(Nm.n32(), n)), +w: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(0n, two)), +f: H.Fine(v, x), +g: H.Fine(bs, x), +hv: Has3(v), +hb: Has3(bs)) -> Sc.Words.same(n, H.To(v, x, t), H.To(bs, x, t), Sw.At(0n, two)):
  match n hn fn:
    case 0n _ _:
      Unit{}
    case 1n++p +hn +fn:
      +fp = {Nu.fits.le(Nm.n32(), p, 1n+p, K.le.succ(p, p, K.le.refl(p)), fn) : S.Yes(Nu.fits(Nm.n32(), p))}
      ((%Equal.sym(U32, U32.add(0, Gr.U(p)), Gr.U(p), Gr.zero.l(Gr.U(p))) : {Me.Read(H.To(v, x, t), 0, Gr.U(p)) == Me.Read(H.To(bs, x, t), 0, _) : Mu()}; slice.word(p, v, bs, x, t, fp, first.word(bs, two, v, p, hn, w), f, g, hv, hb)),
        slice.words(p, two, v, bs, x, t, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), fp, w, f, g, hv, hb))

def has3(+two: Nat, +v: Mm.Buffers, +f: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}) -> Has3(v):
  +z = {H.sized(v, 0, Gr.U(Sl.Slice.size(two)), s) : H.Sized(v, 0, Gr.U(Sl.Slice.size(two)))}
  (view.has(two, v, 0n, f, {==}, {==}, z), (view.has(two, v, 2n, f, {==}, {==}, z), view.has(two, v, 4n, f, {==}, {==}, z)))

def has3.move(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +w: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(0n, two)), h: Has3(v)) -> Has3(bs):
  match h:
    case Tuple{a, Tuple{b, c}}:
      (has.move(v, bs, 0, first.word(bs, two, v, 0n, {==}, w), has.read(v, 0, a)), (has.move(v, bs, 2, first.word(bs, two, v, 2n, {==}, w), has.read(v, 2, b)), has.move(v, bs, 4, first.word(bs, two, v, 4n, {==}, w), has.read(v, 4, c))))

def word.size(x: U32, +s: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>, +i: U32, +n: U32, h: {W.Size.of(Some{Mm.Buffer{s, ws, cs}}) == Some{n} : Mu()}) -> {W.Size.of(H.Worded(i, x, Some{Mm.Buffer{s, ws, cs}})) == Some{n} : Mu()}:
  match x:
    case U32{_}:
      h

def worded.size(m: MB(), +i: U32, +x: U32, +n: U32, h: {W.Size.of(m) == Some{n} : Mu()}) -> {W.Size.of(H.Worded(i, x, m)) == Some{n} : Mu()}:
  match m h:
    case None{} h:
      h
    case Some{Mm.Buffer{+s, +ws, +cs}} h:
      word.size(x, s, ws, cs, i, n, h)

def put.size(+bs: Mm.Buffers, +i: U32, +x: U32, +n: U32, h: {W.Size(bs, 0) == Some{n} : Mu()}) -> {W.Size(Sv.Spirv.with_control(bs, i, x), 0) == Some{n} : Mu()}:
  %Equal.sym(MB(), Mm.Buffers.at(Sv.Spirv.with_control(bs, i, x), 0), H.Worded(i, x, Mm.Buffers.at(bs, 0)), H.put.zero(bs, i, x)) : {W.Size.of(_) == Some{n} : Mu()}
  worded.size(Mm.Buffers.at(bs, 0), i, x, n, h)

def done.size(+v: Mm.Buffers, x: H.Act, +n: U32, f: H.Fine(v, x), h: {W.Size(v, 0) == Some{n} : Mu()}) -> {W.Size(H.Done(v, x), 0) == Some{n} : Mu()}:
  match x f:
    case H.Act.idle{} _:
      h
    case H.Act.more{+a, +k} Tuple{+pa, _}:
      put.size(H.Grown(v, a, k), 4, k, n, at.size(v, H.Grown(v, a, k), 0, n, H.grown.other(v, a, k, 0, H.place.zero(a, pa)), h))

def size.zero(+v: Mm.Buffers, +x: H.Act, +t: Nat, +n: U32, f: H.Fine(v, x), s: {W.Size(v, 0) == Some{n} : Mu()}) -> {W.Size(H.To(v, x, t), 0) == Some{n} : Mu()}:
  put.size(Sv.Spirv.with_control(H.Done(v, x), 0, 0), 2, U32.from_nat(t), n, put.size(H.Done(v, x), 0, 0, n, done.size(v, x, n, f, s)))

def say.size(x: H.Act, +v: Mm.Buffers, +n: U32, h: {W.Size(v, 0) == Some{n} : Mu()}) -> {W.Size(Say(x, v), 0) == Some{n} : Mu()}:
  match x:
    case H.Act.idle{}:
      h
    case H.Act.more{+a, +k}:
      put.size(v, N.Served.count(a), k, n, h)

def size.to(+r: Host, +two: Nat, +v: Mm.Buffers, +n: U32, h: Base(r, two, v), s: {W.Size(v, 0) == Some{n} : Mu()}) -> {W.Size(To(r, v), 0) == Some{n} : Mu()}:
  match r h:
    case Host{_, +x, +t, _} Tuple{f, _}:
      say.size(x, H.To(v, x, t), n, size.zero(v, x, t, n, f, s))

def facts.has(k: Reply, x: H.Act, +two: Nat, +v: Mm.Buffers, h: Facts(k, x, two, v)) -> H.Has(v, 0):
  match k x h:
    case Reply.stay{} H.Act.idle{} a:
      H.has(v, 0, 0, a)
    case Reply.stay{} H.Act.more{_, _} Tuple{_, Tuple{b, _}}:
      H.has(v, 0, 4, b)
    case Reply.said{} H.Act.more{_, _} Tuple{b, _}:
      H.has(v, 0, 4, b)
    case Reply.more{} H.Act.more{_, _} Tuple{_, Tuple{b, _}}:
      H.has(v, 0, 4, b)
    case Reply.said{} H.Act.idle{} a:
      Empty.absurd(H.Has(v, 0), a)
    case Reply.more{} H.Act.idle{} a:
      Empty.absurd(H.Has(v, 0), a)

def size.some(+v: Mm.Buffers, h: H.Has(v, 0)) -> Hp.Ex(U32, n => {W.Size(v, 0) == Some{n} : Mu()}):
  match h:
    case Tuple{+d, Tuple{e, _}}:
      (Mm.Buffer.size(d), H.size.of(v, 0, d, e))

def size.at(r: Host, +two: Nat, +v: Mm.Buffers, h: Base(r, two, v)) -> Hp.Ex(U32, n => {W.Size(v, 0) == Some{n} : Mu()}):
  match r h:
    case Host{_, +x, _, +k} Tuple{_, Tuple{_, f}}:
      size.some(v, facts.has(k, x, two, v, f))

def size.as(+r: Host, +two: Nat, +v: Mm.Buffers, +h: Base(r, two, v), e: Hp.Ex(U32, n => {W.Size(v, 0) == Some{n} : Mu()})) -> {W.Size(To(r, v), 0) == W.Size(v, 0) : Mu()}:
  match e:
    case Tuple{+n, +s}:
      Equal.trans(Mu(), W.Size(To(r, v), 0), Some{n}, W.Size(v, 0), size.to(r, two, v, n, h, s), Equal.sym(Mu(), W.Size(v, 0), Some{n}, s))

def size.same(+r: Host, +two: Nat, +v: Mm.Buffers, +h: Base(r, two, v)) -> {W.Size(To(r, v), 0) == W.Size(v, 0) : Mu()}:
  size.as(r, two, v, h, size.at(r, two, v, h))

# the first lane sees To(v) of To(bs)
def view.to.of(+x: H.Act, +t: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +g: H.Fine(bs, x), +f: H.Fine(v, x), vw: S.View.of(bs, 0n, two, v)) -> S.View.of(H.To(bs, x, t), 0n, two, H.To(v, x, t)):
  match vw:
    case Tuple{+w, Tuple{+s, Tuple{+e1, Tuple{+e2, +e3}}}}:
      +hv = {has3(two, v, fs, s) : Has3(v)}
      (slice.words(Sl.Slice.size(two), two, v, bs, x, t, K.le.refl(Sl.Slice.size(two)), fs, w, f, g, hv, has3.move(two, v, bs, w, hv)), (size.zero(v, x, t, Gr.U(Sl.Slice.size(two)), f, s), (to.same(v, bs, x, t, 1, {==}, e1), (to.same(v, bs, x, t, 2, {==}, e2), to.same(v, bs, x, t, 3, {==}, e3)))))

# the word that Say writes is the same one in both
def put.same.if(q: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +i: U32, +k: U32, +j: U32, +s: {U32.is_eq(j, i) == q : Bool}, hv: H.Has(v, i), hb: H.Has(bs, i), e: {Me.Read(v, 0, j) == Me.Read(bs, 0, j) : Mu()}) -> {Me.Read(Sv.Spirv.with_control(v, i, k), 0, j) == Me.Read(Sv.Spirv.with_control(bs, i, k), 0, j) : Mu()}:
  match q s:
    case True{} s:
      %Equal.sym(U32, j, i, Qn.eq.of(j, i, s)) : {Me.Read(Sv.Spirv.with_control(v, i, k), 0, _) == Me.Read(Sv.Spirv.with_control(bs, i, k), 0, _) : Mu()}
      some.both(Sv.Spirv.with_control(v, i, k), Sv.Spirv.with_control(bs, i, k), i, k, H.put.there(v, i, k, hv), H.put.there(bs, i, k, hb))
    case False{} s:
      Equal.trans(Mu(), Me.Read(Sv.Spirv.with_control(v, i, k), 0, j), Me.Read(v, 0, j), Me.Read(Sv.Spirv.with_control(bs, i, k), 0, j), H.put.other(v, i, k, j, s),
        Equal.trans(Mu(), Me.Read(v, 0, j), Me.Read(bs, 0, j), Me.Read(Sv.Spirv.with_control(bs, i, k), 0, j), e, Equal.sym(Mu(), Me.Read(Sv.Spirv.with_control(bs, i, k), 0, j), Me.Read(bs, 0, j), H.put.other(bs, i, k, j, s))))

def say.words(n: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +i: U32, +k: U32, +hn: Gc.Le(n, Sl.Slice.size(two)), +w: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(0n, two)), +hv: H.Has(v, i), +hb: H.Has(bs, i)) -> Sc.Words.same(n, Sv.Spirv.with_control(v, i, k), Sv.Spirv.with_control(bs, i, k), Sw.At(0n, two)):
  match n hn:
    case 0n _:
      Unit{}
    case 1n++p +hn:
      ((%Equal.sym(U32, U32.add(0, Gr.U(p)), Gr.U(p), Gr.zero.l(Gr.U(p))) : {Me.Read(Sv.Spirv.with_control(v, i, k), 0, Gr.U(p)) == Me.Read(Sv.Spirv.with_control(bs, i, k), 0, _) : Mu()};
          put.same.if(U32.is_eq(Gr.U(p), i), v, bs, i, k, Gr.U(p), {==}, hv, hb, first.word(bs, two, v, p, hn, w))),
        say.words(p, two, v, bs, i, k, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), w, hv, hb))

def say.has(+two: Nat, +v: Mm.Buffers, +a: U32, pa: H.Place(a), +f: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), z: H.Sized(v, 0, Gr.U(Sl.Slice.size(two)))) -> H.Has(v, N.Served.count(a)):
  match pa:
    case Inl{e}:
      %Equal.sym(U32, a, 1, e) : H.Has(v, N.Served.count(_))
      view.has(two, v, 34n, f, {==}, {==}, z)
    case Inr{e}:
      %Equal.sym(U32, a, 2, e) : H.Has(v, N.Served.count(_))
      view.has(two, v, 38n, f, {==}, {==}, z)

def say.has.move(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +a: U32, pa: H.Place(a), +w: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(0n, two)), h: H.Has(v, N.Served.count(a))) -> H.Has(bs, N.Served.count(a)):
  match pa h:
    case Inl{+e} h:
      %Equal.sym(U32, a, 1, e) : H.Has(bs, N.Served.count(_))
      has.move(v, bs, 34, first.word(bs, two, v, 34n, {==}, w), has.read(v, 34, (%e : H.Has(v, N.Served.count(_)); h)))
    case Inr{+e} h:
      %Equal.sym(U32, a, 2, e) : H.Has(bs, N.Served.count(_))
      has.move(v, bs, 38, first.word(bs, two, v, 38n, {==}, w), has.read(v, 38, (%e : H.Has(v, N.Served.count(_)); h)))

def say.both(+v: Mm.Buffers, +bs: Mm.Buffers, +i: U32, +k: U32, +b: U32, +h0: H.No(U32.is_eq(b, 0)), +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(bs, b) : MB()}) -> {Mm.Buffers.at(Sv.Spirv.with_control(v, i, k), b) == Mm.Buffers.at(Sv.Spirv.with_control(bs, i, k), b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Sv.Spirv.with_control(v, i, k), b), Mm.Buffers.at(v, b), Mm.Buffers.at(Sv.Spirv.with_control(bs, i, k), b), H.put.at(v, i, k, b, h0), Equal.trans(MB(), Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), Mm.Buffers.at(Sv.Spirv.with_control(bs, i, k), b), e, Equal.sym(MB(), Mm.Buffers.at(Sv.Spirv.with_control(bs, i, k), b), Mm.Buffers.at(bs, b), H.put.at(bs, i, k, b, h0))))

def say.view(x: H.Act, +two: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +bs: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), f: H.Fine(cs, x), vw: S.View.of(bs, 0n, two, v)) -> S.View.of(Say(x, bs), 0n, two, Say(x, v)):
  match x f vw:
    case H.Act.idle{} _ vw:
      vw
    case H.Act.more{+a, +k} Tuple{+pa, _} Tuple{+w, Tuple{+s, Tuple{+e1, Tuple{+e2, +e3}}}}:
      +i = {N.Served.count(a) : U32}
      +hv = {say.has(two, v, a, pa, fs, H.sized(v, 0, Gr.U(Sl.Slice.size(two)), s)) : H.Has(v, N.Served.count(a))}
      (say.words(Sl.Slice.size(two), two, v, bs, i, k, K.le.refl(Sl.Slice.size(two)), w, hv, say.has.move(two, v, bs, a, pa, w, hv)), (put.size(v, i, k, Gr.U(Sl.Slice.size(two)), s), (say.both(v, bs, i, k, 1, {==}, e1), (say.both(v, bs, i, k, 2, {==}, e2), say.both(v, bs, i, k, 3, {==}, e3)))))

def view.to(r: Host, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, 0n, two, v), h: Base(r, two, bs), k: Base(r, two, v)) -> S.View.of(To(r, bs), 0n, two, To(r, v)):
  match r h k:
    case Host{_, +x, +t, _} Tuple{+g, _} Tuple{f, _}:
      say.view(x, two, bs, H.To(v, x, t), H.To(bs, x, t), fs, g, view.to.of(x, t, two, v, bs, fs, g, f, vw))

def seen.first(+r: Host, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Base(r, two, bs), +vw: S.View.of(bs, 0n, two, v)) -> Seen(True{}, r, 0n, two, v, To(r, bs)):
  +k = {base.move(r, two, bs, v, fs, vw, h) : Base(r, two, v)}
  (To(r, v), (view.to(r, two, v, bs, fs, vw, h, k), first.to(r, two, v, fs, k)))

def seen.at(i: Nat, +r: Host, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +sm: Sw.Small(two), +rm: Room(two), +h: Base(r, two, bs), +vw: S.View.of(bs, i, two, v), +e: {W.Size(To(r, bs), 0) == W.Size(bs, 0) : Mu()}) -> Seen(Nat.is_eq(i, 0n), r, i, two, v, To(r, bs)):
  match i hi vw:
    case 0n _ +vw:
      seen.first(r, two, v, bs, small(two, sm), h, vw)
    case 1n++j +hi +vw:
      seen.other(j, r, two, v, bs, rm, K.lt.le(1n+j, 64n, hi), h, vw, Sw.view.move(1n+j, two, v, bs, To(r, bs), sm, vw, e))

# LEMMA: each lane sees the same, but for the words that may change
def seen(+l: Nat, +r: Host, +i: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +sm: Sw.Small(two), n: Near(l, r, two, bs, cs), +vw: S.View.of(bs, i, two, v)) -> Seen(Nat.is_eq(i, l), r, i, two, v, cs):
  match n:
    case (+e, (+c, (+rm, +h))):
      %Equal.sym(Nat, l, 0n, e) : Seen(Nat.is_eq(i, _), r, i, two, v, cs)
      %Equal.sym(Mm.Buffers, cs, To(r, bs), c) : Seen(Nat.is_eq(i, 0n), r, i, two, v, _)
      seen.at(i, r, two, v, bs, hi, sm, rm, h, vw, size.same(r, two, bs, h))

# LEMMA: the first lane without a view
def first(+l: Nat, +r: Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), n: Near(l, r, two, bs, cs)) -> Sim(Nat.is_eq(0n, l), r, two, bs, cs):
  match n:
    case (+e, (+c, (_, +h))):
      %Equal.sym(Nat, l, 0n, e) : Sim(Nat.is_eq(0n, _), r, two, bs, cs)
      %Equal.sym(Mm.Buffers, cs, To(r, bs), c) : Sim(True{}, r, two, bs, _)
      first.to(r, two, bs, small(two, sm), h)

# LEMMA: a link of the lane i stays, as board_text.bend of the machine says it
def slot.at(+r: Host, +two: Nat, +bs: Mm.Buffers, +i: Nat, +q: Nat, +x: U32, +rm: Room(two), +h: Base(r, two, bs), +hi: Gc.Le(1n+i, 64n), +hq: Gc.Le(1n+q, 128n), s: Bt.Slot.is(bs, two, i, q, x)) -> Bt.Slot.is(To(r, bs), two, i, q, x):
  +z = {Sl.Slice.size(two) : Nat}
  +p = {Nat.add(Sl.Slice.links(two), q) : Nat}
  +a = {Nat.add(Nat.mul(i, z), p) : Nat}
  +hp = {Sl.link.word(two, q, hq) : Gc.Le(1n+p, z)}
  +in = {K.le.trans(a, 1n+a, Nat.mul(64n, z), K.le.succ(a, a, K.le.refl(a)), Ac.inside(i, p, z, hi, hp)) : Gc.Le(a, Nat.mul(64n, z))}
  +fp = {Nu.fits.le(Nm.n32(), a, Nat.mul(64n, z), in, Nu.fits.more(Nm.n30(), 2n, Nat.mul(64n, z), rm)) : S.Yes(Nu.fits(Nm.n32(), a))}
  +lt = {K.le.lt(38n, a, K.le.trans(39n, p, a, {==}, K.le.right(Nat.mul(i, z), p))) : S.Yes(Nat.is_lt(38n, a))}
  Equal.trans(Mu(), Me.Read(To(r, bs), 0, Gr.U(a)), Me.Read(bs, 0, Gr.U(a)), Some{x}, far.word(r, two, bs, a, fp, lt, h), s)

def slot(+l: Nat, +r: Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +q: Nat, +x: U32, n: Near(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +hq: Gc.Le(1n+q, 128n), +nl: {Nat.is_eq(i, l) && Is.link(q) == False{} : Bool}, h: Bt.Slot.is(bs, two, i, q, x)) -> Bt.Slot.is(cs, two, i, q, x):
  match n:
    case (_, (+c, (+rm, +b))):
      %Equal.sym(Mm.Buffers, cs, To(r, bs), c) : Bt.Slot.is(_, two, i, q, x)
      slot.at(r, two, bs, i, q, x, rm, b, K.lt.le(i, 64n, hi), hq, h)
