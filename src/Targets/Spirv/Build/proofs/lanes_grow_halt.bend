# THE ANSWER OF THE HOST, IN A STOP
#
# N.Halts of ./lanes_now.bend. In a stop the walk of the first lane has the whole memory. When the answer changed nothing that a turn reads, the walk stands where it stood: the host set the size of a buffer that had this size
# already, so it is the same buffer. Else the walk takes one step more, and it has the longer buffer then.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_grow.bend as Q
import ./lanes_grow_ghost.bend as Gh
import ./lanes_grow_goes.bend as Go
import ./lanes_grow_lane.bend as L
import ./lanes_grow_out.bend as Ot
import ./lanes_grow_stay.bend as St
import ./lanes_grow_step.bend as Sp
import ./lanes_halt_settle.bend as Hs
import ./lanes_host.bend as H
import ./lanes_next_moved.bend as Nx
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Spots() -> Data:
  List<&2, Gc.Spot>

# no places, and a space that starts at 0
def Empty.space() -> S.Space:
  S.Space{0n, 0n, 0n, 0n, Gc.Regs{0n, 0n, Nt.Wd.num{0n}, Nt.Wd.num{0n}, 0n, 0n, 0n, Nt.Wd.num{0n}}, S.Lay{Nil{}, Nil{}}}

def Empty.layout() -> Rt.Layout:
  Rt.Layout{0, 0, 0, 0, 0, 0, 0, 0n}

# The walk has the buffers of the lane
# ------------------------------------

def view(+w: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +n: U32, +e: {W.Size(w, 1) == Some{n} : Mu()}, h: S.View.same(0n, w, v, two)) -> Se.Lane.view(0n, Empty.layout(), Nil{}, Empty.space(), w, v, two):
  match h:
    case Tuple{Tuple{+e1, Tuple{+e2, e3}}, k}:
      +f1 = {Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), e1) : Sc.Buffer.same(v, w, 1)}
      (Se.spots.moved(Con{Se.Bottom(), Nil{}}, w, w, v, e1, Se.spots.refl(Con{Se.Bottom(), Nil{}}, w)), (Se.spots.moved(S.Space.spans(Empty.layout(), Empty.space()), w, w, v, e1, Se.spots.refl(S.Space.spans(Empty.layout(), Empty.space()), w)),
        ((Se.words.moved(4n, w, w, v, 0n, e1, Se.words.refl(4n, w, 1, 0n)), (e2, (n, (e, (Se.size.moved(w, v, n, e1, e), Se.words.moved(Nat.sub(U32.to_nat(n), 0n), w, w, v, 0n, e1, Se.words.refl(Nat.sub(U32.to_nat(n), 0n), w, 1, 0n))))))), (e3, k))))

# after the answer: the buffers g of the walk, and those of the lane, u
def With(+g: Mm.Buffers, +e: Mm.Buffer) -> Mm.Buffers:
  Mm.Buffers.with(g, 1, e)

def read(+b: U32, +i: U32, +x: Mu(), +v: Mm.Buffers, +u: Mm.Buffers, e: Sc.Buffer.same(u, v, b), h: {Me.Read(v, b, i) == x : Mu()}) -> {Me.Read(u, b, i) == x : Mu()}:
  Hs.read(b, i, x, v, u, e, h)

def right(n: Nat, +b: U32, +i: Nat, +w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, g, b), h: S.Words.both(n, w, b, i, g, b, i)) -> S.Words.both(n, w, b, i, x, b, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, rest}:
      (Equal.trans(Mu(), Me.Read(w, b, Gr.U(Nat.add(i, p))), Me.Read(g, b, Gr.U(Nat.add(i, p))), Me.Read(x, b, Gr.U(Nat.add(i, p))), a, Equal.sym(Mu(), Me.Read(x, b, Gr.U(Nat.add(i, p))), Me.Read(g, b, Gr.U(Nat.add(i, p))), read(b, Gr.U(Nat.add(i, p)), Me.Read(g, b, Gr.U(Nat.add(i, p))), g, x, e, {==}))), right(p, b, i, w, g, x, e, rest))

def stays(+v: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +i: U32, +e: Sc.Buffer.same(x, g, 0), h: N.Word.stays(v, g, i)) -> N.Word.stays(v, x, i):
  read(0, i, Me.Read(v, 0, i), g, x, e, h)

def size(+b: U32, +n: Mu(), +g: Mm.Buffers, +x: Mm.Buffers, e: {W.Size(x, b) == W.Size(g, b) : Mu()}, h: {W.Size(g, b) == n : Mu()}) -> {W.Size(x, b) == n : Mu()}:
  Equal.trans(Mu(), W.Size(x, b), W.Size(g, b), n, e, h)

# all that a statement on the buffers g may ask of them, when it reads the memory only by its size
def Alike(+g: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Gc.And(Sc.Buffer.same(x, g, 0), Gc.And(Sc.Buffer.same(x, g, 2), Gc.And(Sc.Buffer.same(x, g, 3), {W.Size(x, 1) == W.Size(g, 1) : Mu()})))

def size.two(+g: Mm.Buffers, +x: Mm.Buffers, e: Sc.Buffer.same(x, g, 2)) -> {W.Size(x, 2) == W.Size(g, 2) : Mu()}:
  Hs.size(2, g, x, e)

def size.zero(+g: Mm.Buffers, +x: Mm.Buffers, e: Sc.Buffer.same(x, g, 0)) -> {W.Size(x, 0) == W.Size(g, 0) : Mu()}:
  Hs.size(0, g, x, e)

def size.of(+b: U32, +g: Mm.Buffers, +x: Mm.Buffers, l: Alike(g, x), p: H.Place(b)) -> {W.Size(x, b) == W.Size(g, b) : Mu()}:
  match l p:
    case Tuple{_, Tuple{_, Tuple{_, z}}} Inl{e}:
      %Equal.sym(U32, b, 1, e) : {W.Size(x, _) == W.Size(g, _) : Mu()}
      z
    case Tuple{_, Tuple{e2, _}} Inr{e}:
      %Equal.sym(U32, b, 2, e) : {W.Size(x, _) == W.Size(g, _) : Mu()}
      size.two(g, x, e2)

def said(+b: U32, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), +p: H.Place(b), h: N.Pages.said(g, b)) -> N.Pages.said(x, b):
  match h:
    case Tuple{+q, Tuple{a, s}}:
      (q, (read(0, 4, Some{q}, g, x, K.p2.fst(Sc.Buffer.same(x, g, 0), Gc.And(Sc.Buffer.same(x, g, 2), Gc.And(Sc.Buffer.same(x, g, 3), {W.Size(x, 1) == W.Size(g, 1) : Mu()})), l), a), size(b, Some{U32.mul(q, 16384)}, g, x, size.of(b, g, x, l, p), s)))

def are(+b: U32, +q: U32, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), +p: H.Place(b), h: N.Pages.are(g, b, q)) -> N.Pages.are(x, b, q):
  match h:
    case Tuple{a, s}:
      (a, size(b, Some{U32.mul(q, 16384)}, g, x, size.of(b, g, x, l, p), s))

def grown(+w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), h: N.Break.grown(w, g)) -> N.Break.grown(w, x):
  match h:
    case Tuple{a, Tuple{+p, Tuple{+q, Tuple{Tuple{b, c}, d}}}}:
      (a, (p, (q, ((b, are(1, q, g, x, l, Inl{{==}}, c)), d))))

def unread(+la: Bool, +w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, g, 0), h: N.Unread(la, w, g)) -> N.Unread(la, w, x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Inl{b}}}:
      Inr{(right(3n, 0, 3n, w, g, x, e, a), Inl{read(0, 0, Some{0}, g, x, e, b)})}
    case Inr{Tuple{a, Inr{b}}}:
      Inr{(right(3n, 0, 3n, w, g, x, e, a), Inr{read(0, 0, Me.Read(w, 0, 0), g, x, e, b)})}

def next(+la: Bool, +nx: Bool, +w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), +e: Sc.Buffer.same(x, g, 0), h: N.Break.next(la, w, g, nx)) -> N.Break.next(la, w, x, nx):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Tuple{b, c}}}:
      Inr{(grown(w, g, x, l, a), (b, c))}

# THE SAME BUFFER. The host sets the size of a buffer, and no more. So a buffer that is as long as before is the buffer of before
# ---------------

def long(+k: U32, +d: Mm.Buffer, h: {U32.mul(k, 16384) == Mm.Buffer.size(d) : U32}) -> {H.Long(k, d) == d : Mm.Buffer}:
  match d h:
    case Mm.Buffer{+n, +ws, +cs} +h:
      Equal.cong(U32, Mm.Buffer, m => Mm.Buffer{m, ws, cs}, U32.mul(k, 16384), n, h)

def sized(+v: Mm.Buffers, +b: U32, +d: Mm.Buffer, +e: {Mm.Buffers.at(v, b) == Some{d} : MB()}) -> {W.Size(v, b) == Some{Mm.Buffer.size(d)} : Mu()}:
  Equal.cong(MB(), Mu(), m => Maybe.map(&2, Mm.Buffer, U32, Mm.Buffer.size, m), Mm.Buffers.at(v, b), Some{d}, e)

# the buffer b of the lane after the answer, b is not control
def up.at(x: H.Act, +t: Nat, +v: Mm.Buffers, +b: U32, +h: H.No(U32.is_eq(b, 0))) -> {Mm.Buffers.at(Gh.Up(x, t, v), b) == Mm.Buffers.at(H.Done(v, x), b) : MB()}:
  match x:
    case H.Act.idle{}:
      H.to.at(v, H.Act.idle{}, t, b, h)
    case H.Act.more{+a, +k}:
      Equal.trans(MB(), Mm.Buffers.at(Gh.Up(H.Act.more{a, k}, t, v), b), Mm.Buffers.at(H.To(v, H.Act.more{a, k}, t), b), Mm.Buffers.at(H.Done(v, H.Act.more{a, k}), b), H.put.at(H.To(v, H.Act.more{a, k}, t), N.Served.count(a), k, b, h), H.to.at(v, H.Act.more{a, k}, t, b, h))

def up.more(+a: U32, +k: U32, +t: Nat, +v: Mm.Buffers, +b: U32, +h: H.No(U32.is_eq(b, 0))) -> {Mm.Buffers.at(Gh.Up(H.Act.more{a, k}, t, v), b) == Mm.Buffers.at(H.Grown(v, a, k), b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Gh.Up(H.Act.more{a, k}, t, v), b), Mm.Buffers.at(H.Done(v, H.Act.more{a, k}), b), Mm.Buffers.at(H.Grown(v, a, k), b), up.at(H.Act.more{a, k}, t, v, b, h), H.put.at(H.Grown(v, a, k), 4, k, b, h))

def Of(+v: Mm.Buffers, +b: U32) -> Data:
  Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(v, b) == Some{d} : MB()})

def long.size(+k: U32, d: Mm.Buffer) -> {U32.mul(k, 16384) == Mm.Buffer.size(H.Long(k, d)) : U32}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def grown.back(+k: U32, +t: Nat, +v: Mm.Buffers, +z: {W.Size(Gh.Up(H.Act.more{1, k}, t, v), 1) == W.Size(v, 1) : Mu()}, o: Of(v, 1)) -> {Mm.Buffers.at(Gh.Up(H.Act.more{1, k}, t, v), 1) == Mm.Buffers.at(v, 1) : MB()}:
  (+d, +e) = o
  +f = {Equal.trans(MB(), Mm.Buffers.at(Gh.Up(H.Act.more{1, k}, t, v), 1), Mm.Buffers.at(H.Grown(v, 1, k), 1), Some{H.Long(k, d)}, up.more(1, k, t, v, 1, {==}), H.grown.same(v, 1, k, d, e)) : {Mm.Buffers.at(Gh.Up(H.Act.more{1, k}, t, v), 1) == Some{H.Long(k, d)} : MB()}}
  +m = {K.some.inj(U32, Mm.Buffer.size(H.Long(k, d)), Mm.Buffer.size(d), Equal.trans(Mu(), Some{Mm.Buffer.size(H.Long(k, d))}, W.Size(Gh.Up(H.Act.more{1, k}, t, v), 1), Some{Mm.Buffer.size(d)}, Equal.sym(Mu(), W.Size(Gh.Up(H.Act.more{1, k}, t, v), 1), Some{Mm.Buffer.size(H.Long(k, d))}, sized(Gh.Up(H.Act.more{1, k}, t, v), 1, H.Long(k, d), f)), Equal.trans(Mu(), W.Size(Gh.Up(H.Act.more{1, k}, t, v), 1), W.Size(v, 1), Some{Mm.Buffer.size(d)}, z, sized(v, 1, d, e)))) : {Mm.Buffer.size(H.Long(k, d)) == Mm.Buffer.size(d) : U32}}
  Equal.trans(MB(), Mm.Buffers.at(Gh.Up(H.Act.more{1, k}, t, v), 1), Some{H.Long(k, d)}, Mm.Buffers.at(v, 1), f, Equal.trans(MB(), Some{H.Long(k, d)}, Some{d}, Mm.Buffers.at(v, 1), Equal.cong(Mm.Buffer, MB(), x => Some{x}, H.Long(k, d), d, long(k, d, Equal.trans(U32, U32.mul(k, 16384), Mm.Buffer.size(H.Long(k, d)), Mm.Buffer.size(d), long.size(k, d), m))), Equal.sym(MB(), Mm.Buffers.at(v, 1), Some{d}, e)))

def there(+v: Mm.Buffers, +b: U32, m: MB(), e: {Mm.Buffers.at(v, b) == m : MB()}, h: Hp.Ex(U32, n => {W.Size(v, b) == Some{n} : Mu()})) -> Of(v, b):
  match m e h:
    case Some{+d} +e _:
      (d, e)
    case None{} +e Tuple{+n, +s}:
      K.none.some(U32, Of(v, b), n, Equal.trans(Mu(), None{}, W.Size(v, b), Some{n}, Equal.sym(Mu(), W.Size(v, b), None{}, Equal.cong(MB(), Mu(), m => Maybe.map(&2, Mm.Buffer, U32, Mm.Buffer.size, m), Mm.Buffers.at(v, b), None{}, e)), s))

def whole.size(+v: Mm.Buffers, +b: U32, h: H.Whole(v, b)) -> Hp.Ex(U32, n => {W.Size(v, b) == Some{n} : Mu()}):
  (+n, (s, _)) = h
  (n, s)

# LEMMA
def back(x: H.Act, +t: Nat, +v: Mm.Buffers, f: H.Fine(v, x), +w: H.Whole(v, 1), z: {W.Size(Gh.Up(x, t, v), 1) == W.Size(v, 1) : Mu()}) -> {Mm.Buffers.at(Gh.Up(x, t, v), 1) == Mm.Buffers.at(v, 1) : MB()}:
  match x f z:
    case H.Act.idle{} _ _:
      up.at(H.Act.idle{}, t, v, 1, {==})
    case H.Act.more{+a, +k} Tuple{Inl{+e}, _} +z:
      %Equal.sym(U32, a, 1, e) : {Mm.Buffers.at(Gh.Up(H.Act.more{_, k}, t, v), 1) == Mm.Buffers.at(v, 1) : MB()}
      grown.back(k, t, v, (%e : {W.Size(Gh.Up(H.Act.more{_, k}, t, v), 1) == W.Size(v, 1) : Mu()}; z), there(v, 1, Mm.Buffers.at(v, 1), {==}, whole.size(v, 1, w)))
    case H.Act.more{+a, +k} Tuple{Inr{+e}, _} _:
      %Equal.sym(U32, a, 2, e) : {Mm.Buffers.at(Gh.Up(H.Act.more{_, k}, t, v), 1) == Mm.Buffers.at(v, 1) : MB()}
      Equal.trans(MB(), Mm.Buffers.at(Gh.Up(H.Act.more{2, k}, t, v), 1), Mm.Buffers.at(H.Grown(v, 2, k), 1), Mm.Buffers.at(v, 1), up.more(2, k, t, v, 1, {==}), H.grown.other(v, 2, k, 1, {==}))

# THE STEP OF THE WALK, with the buffer of the lane
# ----------------

def e0(+g: Mm.Buffers, +x: Mm.Buffers, l: Alike(g, x)) -> Sc.Buffer.same(x, g, 0):
  (a, _) = l
  a

def e2(+g: Mm.Buffers, +x: Mm.Buffers, l: Alike(g, x)) -> Sc.Buffer.same(x, g, 2):
  (_, (a, _)) = l
  a

def e3(+g: Mm.Buffers, +x: Mm.Buffers, l: Alike(g, x)) -> Sc.Buffer.same(x, g, 3):
  (_, (_, (a, _))) = l
  a

def z1(+g: Mm.Buffers, +x: Mm.Buffers, l: Alike(g, x)) -> {W.Size(x, 1) == W.Size(g, 1) : Mu()}:
  (_, (_, (_, a))) = l
  a

# a buffer of x that is as long as in w is that of w
def Same.long(+w: Mm.Buffers, +x: Mm.Buffers) -> Type:
  {W.Size(x, 1) == W.Size(w, 1) : Mu()} -> {Mm.Buffers.at(x, 1) == Mm.Buffers.at(w, 1) : MB()}

def control(+i: U32, +r: U32, +g: Mm.Buffers, +x: Mm.Buffers, l: Alike(g, x), h: S.Control.is(g, i, r)) -> S.Control.is(x, i, r):
  read(0, i, Some{r}, g, x, e0(g, x, l), h)

def word(+i: U32, +w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, l: Alike(g, x), h: N.Word.stays(w, g, i)) -> N.Word.stays(w, x, i):
  stays(w, g, x, i, e0(g, x, l), h)

def answer(+w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), f: Same.long(w, x), h: N.Answer.puts(w, g)) -> N.Answer.puts(w, x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Inl{Tuple{+b, Tuple{c3, Tuple{+p, Tuple{s, Tuple{+q, Tuple{c4, r}}}}}}}}}:
      Inr{(control(5, 0, g, x, l, a), Inl{(b, (c3, (p, (said(b, g, x, l, p, s), (q, (control(4, q, g, x, l, c4), r))))))})}
    case Inr{Tuple{a, Inr{Tuple{c4, Tuple{+b1, b2}}}}}:
      Inr{(control(5, 0, g, x, l, a), Inr{(control(4, 0, g, x, l, c4), (f(Equal.trans(Mu(), W.Size(x, 1), W.Size(g, 1), W.Size(w, 1), z1(g, x, l), Hs.size(1, w, g, b1))), Equal.trans(MB(), Mm.Buffers.at(x, 2), Mm.Buffers.at(g, 2), Mm.Buffers.at(w, 2), e2(g, x, l), b2)))})}

def asked(+w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), h: N.Pages.asked(w, g)) -> N.Pages.asked(w, x):
  (a, b) = h
  (a, word(34, w, g, x, l, b))

def known(+w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), h: N.Pages.known(w, g)) -> N.Pages.known(w, x):
  match h:
    case Tuple{+p, Tuple{+q, Tuple{Tuple{a, b}, Tuple{c, Inl{d}}}}}:
      (p, (q, ((a, are(1, q, g, x, l, Inl{{==}}, b)), (c, Inl{d}))))
    case Tuple{+p, Tuple{+q, Tuple{Tuple{a, b}, Tuple{c, Inr{Inl{d}}}}}}:
      (p, (q, ((a, are(1, q, g, x, l, Inl{{==}}, b)), (c, Inr{Inl{control(34, q, g, x, l, d)}}))))
    case Tuple{+p, Tuple{+q, Tuple{Tuple{a, b}, Tuple{c, Inr{Inr{Inl{d}}}}}}}:
      (p, (q, ((a, are(1, q, g, x, l, Inl{{==}}, b)), (c, Inr{Inr{Inl{control(34, 0, g, x, l, d)}}}))))
    case Tuple{+p, Tuple{+q, Tuple{Tuple{a, b}, Tuple{c, Inr{Inr{Inr{d}}}}}}}:
      (p, (q, ((a, are(1, q, g, x, l, Inl{{==}}, b)), (c, Inr{Inr{Inr{asked(w, g, x, l, d)}}}))))

def page(+i: U32, +b: U32, +w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), +p: H.Place(b), h: N.Page.puts(w, g, i, b)) -> N.Page.puts(w, x, i, b):
  match h:
    case Inl{a}:
      Inl{word(i, w, g, x, l, a)}
    case Inr{Tuple{+a, s}}:
      Inr{(Equal.trans(Mu(), Me.Read(x, 0, i), Me.Read(g, 0, 4), Me.Read(x, 0, 4), read(0, i, Me.Read(g, 0, 4), g, x, e0(g, x, l), a), Equal.sym(Mu(), Me.Read(x, 0, 4), Me.Read(g, 0, 4), read(0, 4, Me.Read(g, 0, 4), g, x, e0(g, x, l), {==}))), said(b, g, x, l, p, s))}

def longer(+w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), h: N.Longer(w, g, 2)) -> N.Longer(w, x, 2):
  match h:
    case Tuple{+n, Tuple{a, b}}:
      (n, (a, right(U32.to_nat(n), 2, 0n, w, g, x, e2(g, x, l), b)))

def rest(+two: Nat, +w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), lo: N.Longer(w, x, 1), h: N.Host.rest(w, g, two)) -> N.Host.rest(w, x, two):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{e, Tuple{_, Tuple{f, k}}}}}}}:
      (a, (right(3n, 0, 35n, w, g, x, e0(g, x, l), b), (right(Nat.sub(Sl.Slice.size(two), 39n), 0, 39n, w, g, x, e0(g, x, l), c), (page(34, 1, w, g, x, l, Inl{{==}}, d), (page(38, 2, w, g, x, l, Inr{{==}}, e), (lo, (longer(w, g, x, l, f), Equal.trans(MB(), Mm.Buffers.at(x, 3), Mm.Buffers.at(g, 3), Mm.Buffers.at(w, 3), e3(g, x, l), k))))))))

def puts(+two: Nat, +w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), f: Same.long(w, x), lo: N.Longer(w, x, 1), h: N.Break.puts(w, g, two)) -> N.Break.puts(w, x, two):
  match h:
    case Tuple{Tuple{a, Tuple{b, Tuple{Tuple{c, d}, e}}}, Tuple{k, z}}:
      ((control(0, 0, g, x, l, a), (right(23n, 0, 11n, w, g, x, e0(g, x, l), b), ((answer(w, g, x, l, f, c), known(w, g, x, l, d)), rest(two, w, g, x, l, lo, e)))),
        (Equal.trans(Maybe<&2, Mt.Tree<Word(Nms.n32())>>, N.Buffer.all(Mm.Buffers.at(x, 2)), N.Buffer.all(Mm.Buffers.at(g, 2)), N.Buffer.all(Mm.Buffers.at(w, 2)), Equal.cong(MB(), Maybe<&2, Mt.Tree<Word(Nms.n32())>>, m => N.Buffer.all(m), Mm.Buffers.at(x, 2), Mm.Buffers.at(g, 2), e2(g, x, l)), k),
          size(0, W.Size(w, 0), g, x, size.zero(g, x, e0(g, x, l)), z)))

def counted(+i: U32, +q: U32, +w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), h: Gc.Alt(S.Control.is(g, i, q), N.Word.stays(w, g, i))) -> Gc.Alt(S.Control.is(x, i, q), N.Word.stays(w, x, i)):
  match h:
    case Inl{a}:
      Inl{control(i, q, g, x, l, a)}
    case Inr{a}:
      Inr{word(i, w, g, x, l, a)}

def served.pages(+w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), h: N.Served.pages(w, g)) -> N.Served.pages(w, x):
  match h:
    case Tuple{+b, Tuple{+y, Tuple{+p, Tuple{+q, Tuple{Tuple{+bp, c}, Tuple{Tuple{pv, pw}, Tuple{Tuple{s4, Tuple{s5, alt}}, m}}}}}}}:
      (b, (y, (p, (q, ((bp, c), ((pv, are(b, q, g, x, l, bp, pw)), ((control(4, q, g, x, l, s4), (control(5, 0, g, x, l, s5), counted(N.Served.count(b), q, w, g, x, l, alt))), m)))))))

def served.memory(+w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), h: N.Served.memory(w, g)) -> N.Served.memory(w, x):
  match h:
    case Tuple{+p, Tuple{+q, Tuple{Tuple{a, b}, Inl{Tuple{e, Inl{c}}}}}}:
      (p, (q, ((a, are(1, q, g, x, l, Inl{{==}}, b)), Inl{(e, Inl{word(34, w, g, x, l, c)})})))
    case Tuple{+p, Tuple{+q, Tuple{Tuple{a, b}, Inl{Tuple{e, Inr{c}}}}}}:
      (p, (q, ((a, are(1, q, g, x, l, Inl{{==}}, b)), Inl{(e, Inr{control(34, q, g, x, l, c)})})))
    case Tuple{+p, Tuple{+q, Tuple{Tuple{a, b}, Inr{Tuple{e, Inl{c}}}}}}:
      (p, (q, ((a, are(1, q, g, x, l, Inl{{==}}, b)), Inr{(e, Inl{control(34, q, g, x, l, c)})})))
    case Tuple{+p, Tuple{+q, Tuple{Tuple{a, b}, Inr{Tuple{e, Inr{c}}}}}}:
      (p, (q, ((a, are(1, q, g, x, l, Inl{{==}}, b)), Inr{(e, Inr{asked(w, g, x, l, c)})})))

def served.arrays(+w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), h: Gc.Alt(Gc.And(S.Control.is(w, 0, 4), S.Control.is(w, 3, 2)), Gc.And(N.Size.stays(w, g, 2), N.Word.stays(w, g, 38)))) -> Gc.Alt(Gc.And(S.Control.is(w, 0, 4), S.Control.is(w, 3, 2)), Gc.And(N.Size.stays(w, x, 2), N.Word.stays(w, x, 38))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, b}}:
      Inr{(size(2, W.Size(w, 2), g, x, size.two(g, x, e2(g, x, l)), a), word(38, w, g, x, l, b))}

def served.asked(+w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), h: Gc.Alt(S.Control.is(w, 0, 0), N.Served.pages(w, g))) -> Gc.Alt(S.Control.is(w, 0, 0), N.Served.pages(w, x)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{served.pages(w, g, x, l, a)}

def served(+w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), h: N.Served(0n, w, g)) -> N.Served(0n, w, x):
  match h:
    case Tuple{Tuple{a, b}, Tuple{c, Tuple{d, e}}}:
      ((word(1, w, g, x, l, a), control(5, 0, g, x, l, b)), (served.asked(w, g, x, l, c), (served.arrays(w, g, x, l, d), served.memory(w, g, x, l, e))))

# LEMMA
def ahead(+two: Nat, +la: Bool, +nx: Bool, +w: Mm.Buffers, +g: Mm.Buffers, +x: Mm.Buffers, +l: Alike(g, x), f: Same.long(w, x), lo: N.Longer(w, x, 1), h: Sp.Ahead(two, w, g, la, nx)) -> Sp.Ahead(two, w, x, la, nx):
  match h:
    case Tuple{a, Tuple{b, c}}:
      (puts(two, w, g, x, l, f, lo, a), (next(la, nx, w, g, x, l, e0(g, x, l), b), served(w, g, x, l, c)))

# THE STOP
# --------

def Steps(k: Q.Reply, +j: Nat) -> Nat:
  match k:
    case Q.Reply.stay{}:
      j
    case _:
      1n+j

def epoch(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(True{}, r, two, v, u), h: N.Epoch.stops(v, two)) -> N.Epoch.stops(u, two):
  match h:
    case Tuple{+e, Tuple{+x, Tuple{a, Tuple{b, Tuple{c, Tuple{+y, Tuple{d, n}}}}}}}:
      (e, (x, (Q.link(True{}, r, two, v, u, 47n, e, s, {==}, {==}, a), (Q.link(True{}, r, two, v, u, 127n, x, s, {==}, {==}, b), (c, (y, (Q.link(True{}, r, two, v, u, 124n, y, s, {==}, {==}, d), n)))))))

def Links(+v: Mm.Buffers, +two: Nat) -> Data:
  N.Stop.links(v, two)

def links(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(True{}, r, two, v, u), h: Links(v, two)) -> Links(u, two):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{Tuple{Tuple{+x, Tuple{x1, x2}}, y}, d}}}}:
      (Q.link(True{}, r, two, v, u, 119n, 0, s, {==}, {==}, a), (Q.link(True{}, r, two, v, u, 44n, 0, s, {==}, {==}, b), (Q.link(True{}, r, two, v, u, 45n, 0, s, {==}, {==}, c), (((x, (Q.link(True{}, r, two, v, u, 20n, x, s, {==}, {==}, x1), x2)), Q.link(True{}, r, two, v, u, 21n, 0, s, {==}, {==}, y)), epoch(r, two, v, u, s, d)))))

# the lane u stands for the walk, which is at g
def Stands(+two: Nat, +j: Nat, +nx: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +u: Mm.Buffers, +g: Mm.Buffers) -> Data:
  Gc.And(N.Collects.on(j, two, x, o, z, g, nx), Gc.And(Go.Status2(two, nx, g, u), Gc.And(S.View.same(0n, g, u, two), N.Scan.same(g, u, two))))

def left(n: Nat, +b: U32, +i: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +e: Sc.Buffer.same(w, v, b), h: S.Words.both(n, v, b, i, u, b, i)) -> S.Words.both(n, w, b, i, u, b, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, rest}:
      (read(b, Gr.U(Nat.add(i, p)), Me.Read(u, b, Gr.U(Nat.add(i, p))), v, w, e, a), left(p, b, i, v, w, u, e, rest))

def longer.one(+v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, +ew: Sc.Buffer.same(w, v, 1), +ex: Sc.Buffer.same(x, u, 1), h: N.Longer(v, u, 1)) -> N.Longer(w, x, 1):
  match h:
    case Tuple{+n, Tuple{a, b}}:
      (n, (size(1, Some{n}, v, w, Hs.size(1, v, w, ew), a), left(U32.to_nat(n), 1, 0n, v, w, x, ew, right(U32.to_nat(n), 1, 0n, v, u, x, ex, b))))

# what the lane asks is what the walk asks
def unread.left(+nx: Bool, +g: Mm.Buffers, +x: Mm.Buffers, +u: Mm.Buffers, +e: Sc.Buffer.same(x, g, 0), h: N.Unread(nx, g, u)) -> N.Unread(nx, x, u):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Inl{b}}}:
      Inr{(left(3n, 0, 3n, g, x, u, e, a), Inl{b})}
    case Inr{Tuple{a, Inr{b}}}:
      Inr{(left(3n, 0, 3n, g, x, u, e, a), Inr{Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(g, 0, 0), Me.Read(x, 0, 0), b, Equal.sym(Mu(), Me.Read(x, 0, 0), Me.Read(g, 0, 0), read(0, 0, Me.Read(g, 0, 0), g, x, e, {==})))})}

def the.same(+g: Mm.Buffers, +u: Mm.Buffers, +e: Mm.Buffer, +eu: {Mm.Buffers.at(u, 1) == Some{e} : MB()}) -> Sc.Buffer.same(With(g, e), u, 1):
  Equal.trans(MB(), Mm.Buffers.at(With(g, e), 1), Some{e}, Mm.Buffers.at(u, 1), W.with.same(g, 1, e), Equal.sym(MB(), Mm.Buffers.at(u, 1), Some{e}, eu))

def alike(+g: Mm.Buffers, +u: Mm.Buffers, +e: Mm.Buffer, +n: U32, +eu: {Mm.Buffers.at(u, 1) == Some{e} : MB()}, +zg: {W.Size(g, 1) == Some{n} : Mu()}, +zu: {W.Size(u, 1) == Some{n} : Mu()}) -> Alike(g, With(g, e)):
  (W.with.other(g, 1, e, 0, {==}), (W.with.other(g, 1, e, 2, {==}), (W.with.other(g, 1, e, 3, {==}), Equal.trans(Mu(), W.Size(With(g, e), 1), W.Size(u, 1), W.Size(g, 1), Hs.size(1, u, With(g, e), the.same(g, u, e, eu)), Equal.trans(Mu(), W.Size(u, 1), Some{n}, W.Size(g, 1), zu, Equal.sym(Mu(), W.Size(g, 1), Some{n}, zg))))))

# the walk with one step more
def Went(+two: Nat, +j: Nat, +nx: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, g => Stands(two, j, nx, x, z, o, u, g))

def hop(+two: Nat, +j: Nat, +la: Bool, +nx: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +y: Mm.Buffers, st: N.Collects.on(j, two, x, o, z, w, la), ah: Sp.Ahead(two, w, y, la, nx), s: Gc.And(Go.Status2(two, nx, y, u), Gc.And(S.View.same(0n, y, u, two), N.Scan.same(y, u, two)))) -> Went(two, 1n+j, nx, x, z, o, u):
  match ah:
    case Tuple{+a, Tuple{+b, +c}}:
      (y, (Go.collects(j, False{}, la, two, S.Cpu.vars(x, Gr.U(two)), o, z, w, y, nx, a, b, c, st), s))

def went(+two: Nat, +j: Nat, +la: Bool, +nx: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +g: Mm.Buffers, +n: U32, st: N.Collects.on(j, two, x, o, z, w, la), +ew: Sc.Buffer.same(w, v, 1), f: Same.long(v, u), lo: N.Longer(v, u, 1), ah: Sp.Ahead(two, w, g, la, nx), s: N.Status.first(two, g, u), un: N.Unread(nx, g, u),
  +zg: {W.Size(g, 1) == Some{n} : Mu()}, +zu: {W.Size(u, 1) == Some{n} : Mu()}, +b2: Sc.Buffer.same(g, u, 2), +b3: Sc.Buffer.same(g, u, 3), k: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), g, 0, 16n, u, 0, 16n), sc: N.Scan.same(g, u, two), d: Of(u, 1)) -> Went(two, 1n+j, nx, x, z, o, u):
  match d:
    case Tuple{+e, +eu}:
      +y = {With(g, e) : Mm.Buffers}
      +l = {alike(g, u, e, n, eu, zg, zu) : Alike(g, y)}
      +e1 = {the.same(g, u, e, eu) : Sc.Buffer.same(y, u, 1)}
      +h0 = {e0(g, y, l) : Sc.Buffer.same(y, g, 0)}
      +zz = {Hs.size(1, u, y, e1) : {W.Size(y, 1) == W.Size(u, 1) : Mu()}}
      +zw = {Hs.size(1, v, w, ew) : {W.Size(w, 1) == W.Size(v, 1) : Mu()}}
      hop(two, j, la, nx, x, z, o, u, w, y, st, ahead(two, la, nx, w, g, y, l,
          m => Equal.trans(MB(), Mm.Buffers.at(y, 1), Mm.Buffers.at(u, 1), Mm.Buffers.at(w, 1), e1, Equal.trans(MB(), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(w, 1), f(Equal.trans(Mu(), W.Size(u, 1), W.Size(y, 1), W.Size(v, 1), Equal.sym(Mu(), W.Size(y, 1), W.Size(u, 1), zz), Equal.trans(Mu(), W.Size(y, 1), W.Size(w, 1), W.Size(v, 1), m, zw))), Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), ew))),
          longer.one(v, u, w, y, ew, e1, lo), ah),
        ((Hs.status(two, g, y, u, h0, s), unread.left(nx, g, y, u, h0, un)), (((e1, (Equal.trans(MB(), Mm.Buffers.at(y, 2), Mm.Buffers.at(g, 2), Mm.Buffers.at(u, 2), e2(g, y, l), b2), Equal.trans(MB(), Mm.Buffers.at(y, 3), Mm.Buffers.at(g, 3), Mm.Buffers.at(u, 3), e3(g, y, l), b3))), Nx.control(Nat.sub(Sl.Slice.links(two), 16n), 16n, y, g, u, h0, k)), Nx.control(4n, Nat.add(Sl.Slice.links(two), 96n), y, g, u, h0, sc))))

def seen(+two: Nat, +j: Nat, +la: Bool, +nx: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +g: Mm.Buffers, st: N.Collects.on(j, two, x, o, z, w, la), +ew: Sc.Buffer.same(w, v, 1), f: Same.long(v, u), lo: N.Longer(v, u, 1), ah: Sp.Ahead(two, w, g, la, nx), s: N.Status.first(two, g, u), un: N.Unread(nx, g, u),
  lv: Se.Lane.view(0n, Empty.layout(), Nil{}, Empty.space(), g, u, two), sc: N.Scan.same(g, u, two)) -> Went(two, 1n+j, nx, x, z, o, u):
  match lv:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{b2, Tuple{+n, Tuple{zg, Tuple{+zu, _}}}}}, Tuple{b3, k}}}}:
      went(two, j, la, nx, x, z, o, v, u, w, g, n, st, ew, f, lo, ah, s, un, zg, zu, b2, b3, k, sc, there(u, 1, Mm.Buffers.at(u, 1), {==}, (n, zu)))

def out(+two: Nat, +j: Nat, +la: Bool, +nx: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, st: N.Collects.on(j, two, x, o, z, w, la), +ew: Sc.Buffer.same(w, v, 1), f: Same.long(v, u), lo: N.Longer(v, u, 1), h: Ot.Out(Nil{}, Empty.layout(), Nil{}, Empty.space(), two, w, u, la, nx)) -> Went(two, 1n+j, nx, x, z, o, u):
  match h:
    case Tuple{+g, Tuple{+t, Tuple{ah, Tuple{Tuple{s, un}, Tuple{+e, Tuple{+lv, +sc}}}}}}:
      +eg = {Equal.sym(Mm.Buffers, g, t, K.some.inj(Mm.Buffers, g, t, e)) : {t == g : Mm.Buffers}}
      seen(two, j, la, nx, x, z, o, v, u, w, g, st, ew, f, lo, ah, s, un, (%eg : Se.Lane.view(0n, Empty.layout(), Nil{}, Empty.space(), _, u, two); lv), (%eg : N.Scan.same(_, u, two); sc))

# ONE ANSWER
# ----------

def flat.size(+v: Mm.Buffers, +u: Mm.Buffers, h: Hp.Ex(U32, n => St.Flat(n, v, u))) -> {W.Size(u, 1) == W.Size(v, 1) : Mu()}:
  match h:
    case Tuple{+n, Tuple{b, Tuple{a, _}}}:
      Equal.trans(Mu(), W.Size(u, 1), Some{n}, W.Size(v, 1), b, Equal.sym(Mu(), W.Size(v, 1), Some{n}, a))

# the host sets the size of the memory, and no more
def long.of(r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, b: Q.Base(r, two, v), +e: {u == Q.To(r, v) : Mm.Buffers}) -> Same.long(v, u):
  match r b e:
    case Q.Host{_, +x, +t, _} Tuple{f, Tuple{Tuple{wh, _}, _}} +e:
      z => (%Equal.sym(Mm.Buffers, u, Gh.Up(x, t, v), e) : {Mm.Buffers.at(_, 1) == Mm.Buffers.at(v, 1) : MB()}; back(x, t, v, f, wh, (%e : {W.Size(_, 1) == W.Size(v, 1) : Mu()}; z)))

def whole.of(r: Q.Host, +two: Nat, +v: Mm.Buffers, b: Q.Base(r, two, v)) -> H.Whole(v, 1):
  match r b:
    case Q.Host{_, _, _, _} Tuple{_, Tuple{Tuple{wh, _}, _}}:
      wh

def moved(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +m: {Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : MB()}, f: Gc.And(Sc.Buffer.same(v, u, 2), Sc.Buffer.same(v, u, 3)), k: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), v, 0, 16n, u, 0, 16n), h: S.View.same(0n, w, v, two)) -> S.View.same(0n, w, u, two):
  match f h:
    case Tuple{f2, f3} Tuple{Tuple{a1, Tuple{a2, a3}}, b}:
      ((Equal.trans(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), a1, Equal.sym(MB(), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), m)), (Equal.trans(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(u, 2), a2, f2), Equal.trans(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), a3, f3))),
        Se.words.trans(Nat.sub(Sl.Slice.links(two), 16n), w, v, u, 0, 16n, b, k))

def stood(+r: Q.Host, +two: Nat, +j: Nat, +la: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, a: N.Collects.on(j, two, x, o, z, w, la), b: Go.Status2(two, la, w, u), c: S.View.same(0n, w, v, two), d: N.Scan.same(w, u, two), f: Same.long(v, u), h: St.Still(two, v, u)) -> Went(two, j, la, x, z, o, u):
  match h:
    case Tuple{n, Tuple{m, k}}:
      (w, (a, (b, (moved(two, v, w, u, f(flat.size(v, u, n)), m, k, c), d))))

def still(+r: Q.Host, +two: Nat, +j: Nat, +la: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +k: St.Is.stay(r), +s: Q.Sim(True{}, r, two, v, u), q: Gc.And({u == Q.To(r, v) : Mm.Buffers}, Q.Base(r, two, v)), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))),
  a: N.Collects.on(j, two, x, o, z, w, la), b: Go.Status2(two, la, w, v), c: S.View.same(0n, w, v, two), d: N.Scan.same(w, v, two)) -> Went(two, j, la, x, z, o, u):
  match q:
    case Tuple{+e, +g}:
      stood(r, two, j, la, x, z, o, v, u, w, a, Go.status(r, two, la, w, v, u, k, s, b), c, L.scan.same(True{}, r, two, w, v, u, s, d), long.of(r, two, v, u, g, e), St.still.to(r, two, v, u, k, fs, e, g, Q.shared(True{}, r, two, v, u, s)))

def stay(+r: Q.Host, +two: Nat, +j: Nat, +la: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +k: St.Is.stay(r), +s: Q.Sim(True{}, r, two, v, u), h: Stands(two, j, la, x, z, o, v, w)) -> Went(two, j, la, x, z, o, u):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, d}}}:
      still(r, two, j, la, x, z, o, v, u, w, k, s, Q.status(True{}, r, two, v, u, s), fs, a, b, c, d)

def sides(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +ew: Sc.Buffer.same(w, v, 1), +c: S.View.same(0n, w, v, two), h: Hp.Ex(U32, n => {W.Size(v, 1) == Some{n} : Mu()})) -> Se.Lane.view(0n, Empty.layout(), Nil{}, Empty.space(), w, v, two):
  match h:
    case Tuple{+n, a}:
      view(w, v, two, n, size(1, Some{n}, v, w, Hs.size(1, v, w, ew), a), c)

def going(+r: Q.Host, +two: Nat, +j: Nat, +la: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, k: Go.Is.step(r), +s: Q.Sim(True{}, r, two, v, u), q: Gc.And({u == Q.To(r, v) : Mm.Buffers}, Q.Base(r, two, v)), g: Q.Shared.same(u, v), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))),
  a: N.Collects.on(j, two, x, o, z, w, la), b: Go.Status2(two, la, w, v), +c: S.View.same(0n, w, v, two), d: N.Scan.same(w, v, two)) -> Went(two, 1n+j, Go.Next(Go.Sort(r), la), x, z, o, u):
  match q g:
    case Tuple{+e, +y} Tuple{Tuple{lo, _}, _}:
      +ew = {K.p2.fst(Sc.Buffer.same(w, v, 1), Gc.And(Sc.Buffer.same(w, v, 2), Sc.Buffer.same(w, v, 3)), K.p2.fst(Sc.Shared.same(w, v), S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), w, 0, 16n, v, 0, 16n), c)) : Sc.Buffer.same(w, v, 1)}
      out(two, j, la, Go.Next(Go.Sort(r), la), x, z, o, v, u, w, a, ew, long.of(r, two, v, u, y, e), lo,
        Go.out(r, Nil{}, Empty.layout(), Nil{}, Empty.space(), two, w, w, v, u, la, k, s, ((fs, b), ((Unit{}, {==}), (sides(two, w, v, ew, c, whole.size(v, 1, whole.of(r, two, v, y))), d)))))

def step(+r: Q.Host, +two: Nat, +j: Nat, +la: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), k: Go.Is.step(r), +s: Q.Sim(True{}, r, two, v, u), h: Stands(two, j, la, x, z, o, v, w)) -> Went(two, 1n+j, Go.Next(Go.Sort(r), la), x, z, o, u):
  match h:
    case Tuple{a, Tuple{b, Tuple{+c, d}}}:
      going(r, two, j, la, x, z, o, v, u, w, k, s, Q.status(True{}, r, two, v, u, s), Q.shared(True{}, r, two, v, u, s), fs, a, b, c, d)

# LEMMA
def answered(r: Q.Host, +two: Nat, +j: Nat, +la: Bool, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +s: Q.Sim(True{}, r, two, v, u), h: Stands(two, j, la, x, z, o, v, w)) -> Went(two, Steps(Go.Sort(r), j), Go.Next(Go.Sort(r), la), x, z, o, u):
  match r s:
    case Q.Host{+b, +a, +t, Q.Reply.stay{}} +s:
      stay(Q.Host{b, a, t, Q.Reply.stay{}}, two, j, la, x, z, o, v, u, w, fs, Unit{}, s, h)
    case Q.Host{+b, +a, +t, Q.Reply.said{}} +s:
      step(Q.Host{b, a, t, Q.Reply.said{}}, two, j, la, x, z, o, v, u, w, fs, Unit{}, s, h)
    case Q.Host{+b, +a, +t, Q.Reply.more{}} +s:
      step(Q.Host{b, a, t, Q.Reply.more{}}, two, j, la, x, z, o, v, u, w, fs, Unit{}, s, h)

def later(k: Q.Reply, +j: Nat, +la: Bool) -> {Q.Later(k, N.Far.on{False{}, j, la}) == N.Far.on{False{}, Steps(k, j), Go.Next(k, la)} : N.Far}:
  match k:
    case Q.Reply.stay{}:
      {==}
    case Q.Reply.said{}:
      {==}
    case Q.Reply.more{}:
      {==}

def New.at(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +j: Nat, +la: Bool, +ps: Spots()) -> Data:
  Hp.Ex(Mm.Buffers, o => Hp.Ex(Mm.Buffers, w => N.Halts.body(g, q, c, ck, u, x, z, o, w, j, la, ps)))

def New(+r: Q.Host, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +j: Nat, +la: Bool, +ps: Spots()) -> Data:
  New.at(g, q, c, ck, u, x, z, Steps(Go.Sort(r), j), Go.Next(Go.Sort(r), la), ps)

def new(+r: Q.Host, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +j: Nat, +la: Bool, +ps: Spots(), +o: Mm.Buffers, a: Gc.And(N.Calls.in(o, N.Prog.two(g)), N.Halted.at(g, q, c, ck, x, o, ps)), d: S.Cpu.stands(z, u), f: Links(u, N.Prog.two(g)), w: Went(N.Prog.two(g), Steps(Go.Sort(r), j), Go.Next(Go.Sort(r), la), x, z, o, u)) -> New(r, g, q, c, ck, u, x, z, j, la, ps):
  match w:
    case Tuple{+t, Tuple{b, Tuple{e, Tuple{y, k}}}}:
      (o, (t, (a, (b, ((d, (e, f)), (Inl{y}, k))))))

def body(+r: Q.Host, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +u: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +j: Nat, +la: Bool, +ps: Spots(), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), +s: Q.Sim(True{}, r, N.Prog.two(g), v, u), h: Hs.Settled(g, q, c, ck, v, x, z, j, la, ps)) -> New(r, g, q, c, ck, u, x, z, j, la, ps):
  match h:
    case Tuple{+o, Tuple{+w, Tuple{Tuple{a, Tuple{b, Tuple{Tuple{d, Tuple{e, f}}, Tuple{_, k}}}}, y}}}:
      new(r, g, q, c, ck, u, x, z, j, la, ps, o, a, L.stands(z, True{}, r, N.Prog.two(g), v, u, s, d), links(r, N.Prog.two(g), v, u, s, f), answered(r, N.Prog.two(g), j, la, x, z, o, v, u, w, fs, s, (b, (e, (y, k)))))

def halts.ix(ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +j: Nat, +la: Bool, +ps: Spots(), h: N.Asked(ix, 0n, N.Far.on{False{}, j, la}, New.at(g, q, c, ck, u, x, z, j, la, ps))) -> N.Halts.at.far(ix, g, q, c, ck, u):
  match ix h:
    case None{} Tuple{+o, Tuple{+w, a}}:
      (x, (z, (o, (w, (j, (la, (ps, a)))))))
    case Some{+f} Tuple{e, Tuple{+o, Tuple{+w, a}}}:
      (x, (z, (o, (w, (j, (la, (ps, (e, a))))))))

def halts.to(+r: Q.Host, +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +j: Nat, +la: Bool, +ps: Spots(), h: N.Asked(Q.Ix(r, ix), 0n, N.Far.on{False{}, Steps(Go.Sort(r), j), Go.Next(Go.Sort(r), la)}, New(r, g, q, c, ck, u, x, z, j, la, ps))) -> N.Halts.at.far(Q.Ix(r, ix), g, q, c, ck, u):
  halts.ix(Q.Ix(r, ix), g, q, c, ck, u, x, z, Steps(Go.Sort(r), j), Go.Next(Go.Sort(r), la), ps, h)

# LEMMA
def halts(+r: Q.Host, +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), +s: Q.Sim(True{}, r, N.Prog.two(g), v, u), h: N.Halts.at.far(ix, g, q, c, ck, v)) -> N.Halts.at.far(Q.Ix(r, ix), g, q, c, ck, u):
  match h:
    case Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+j, Tuple{+la, Tuple{+ps, a}}}}}}}:
      halts.to(r, ix, g, q, c, ck, u, x, z, j, la, ps, Go.ix(r, ix, N.Far.on{False{}, j, la}, N.Far.on{False{}, Steps(Go.Sort(r), j), Go.Next(Go.Sort(r), la)}, N.Halts.body(g, q, c, ck, v, x, z, o, w, j, la, ps), New(r, g, q, c, ck, u, x, z, j, la, ps), later(Go.Sort(r), j, la),
        y => body(r, g, q, c, good, ck, v, u, x, z, j, la, ps, fs, s, Hs.settled(g, q, c, good, ck, v, x, z, o, w, j, la, ps, y)), a))
