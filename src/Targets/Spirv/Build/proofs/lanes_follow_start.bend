import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as Nm
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_ask.bend as Fk
import ./lanes_follow_answer.bend as An
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_turn.bend as Fu
import ./lanes_follow_keeps.bend as Kp
import ./lanes_follow_late.bend as Lt
import ./lanes_follow_paged.bend as Pd
import ./lanes_follow_serves.bend as Se
import ./lanes_follow_status.bend as Ws
import ./lanes_follow_tail_cells.bend as Tc
import ./lanes_follow_tail_turn.bend as Td
import ./lanes_follow_tail_moves.bend as Mo
import ./lanes_follow_tail_first.bend as Tf
import ./lanes_follow_tail_push.bend as Pu
import ../../../../Shared/proofs/order.bend as Od
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_follow_grant.bend as Gt
import ./lanes_follow_hat.bend as Fh
import ../../../../Shared/proofs/double.bend as Db
import ../../Model/shared/shared/tree.bend as Mt
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Machine/proofs/like_same.bend as Sk
import ../../Machine/proofs/host/rest.bend as Re
import ../../Machine/proofs/floats/numbers.bend as Fx
import ./lanes_quits_sets.bend as Qs
import ./lanes_solo_answer.bend as Sa

# The buffers with which the model starts
# =======================================
#
# Start.law of ./lanes_follow_way.bend. The model is given all that the host will put in the memory on the way (Hosts), at places that the lane does not have yet: fill writes each word of it behind the size of the buffer, where no read finds it until the memory gets longer. The rest is the slice of the lane, and its word 1 is 0.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# The words
# ---------
def Bw(+d: Mm.Buffer, +i: U32) -> U32:
  U32{Mm.Buffer.word(d, i)}

def put(y: Mu(), +d: Mm.Buffer, +i: U32) -> Mm.Buffer:
  match y:
    case None{}:
      d
    case Some{x}:
      Mm.Buffer.with_word(d, i, Me.Word.of(x))

def Want(+hs: L.Hs(), +v: Mm.Buffers, +i: U32) -> Mu():
  Sk.Else(Me.Read(v, 1, i), Sk.Fst(hs, i))

def fill(n: Nat, +hs: L.Hs(), +v: Mm.Buffers, +d: Mm.Buffer) -> Mm.Buffer:
  match n:
    case 0n:
      d
    case 1n++p:
      put(Want(hs, v, Gr.U(p)), fill(p, hs, v, d), Gr.U(p))

def num(x: U32) -> {U32{Me.Word.of(x)} == x : U32}:
  match x:
    case U32{_}:
      {==}

def put.here(d: Mm.Buffer, +i: U32, +x: U32) -> {Bw(Mm.Buffer.with_word(d, i, Me.Word.of(x)), i) == x : U32}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.trans(U32, Bw(Mm.Buffer.with_word(Mm.Buffer{n, ws, cs}, i, Me.Word.of(x)), i), U32{Me.Word.of(x)}, x, Equal.cong(Maybe<&2, Word(32n)>, U32, z => U32{Maybe.default(&2, Word(32n), z, Word.zero(32n))}, Mt.Tree.get(Word(32n), Mt.Tree.set(Word(32n), ws, i, Me.Word.of(x)), i), Some{Me.Word.of(x)}, Tp.set(Word(32n), i, Me.Word.of(x), ws)), num(x))

def put.size(y: Mu(), d: Mm.Buffer, +i: U32) -> {Mm.Buffer.size(put(y, d, i)) == Mm.Buffer.size(d) : U32}:
  match y d:
    case None{} _:
      {==}
    case Some{_} Mm.Buffer{_, _, _}:
      {==}

def fill.size(n: Nat, +hs: L.Hs(), +v: Mm.Buffers, +d: Mm.Buffer) -> {Mm.Buffer.size(fill(n, hs, v, d)) == Mm.Buffer.size(d) : U32}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(U32, Mm.Buffer.size(put(Want(hs, v, Gr.U(p)), fill(p, hs, v, d), Gr.U(p))), Mm.Buffer.size(fill(p, hs, v, d)), Mm.Buffer.size(d), put.size(Want(hs, v, Gr.U(p)), fill(p, hs, v, d), Gr.U(p)), fill.size(p, hs, v, d))

# the word i of the buffer is the one that is wanted
def Ok(y: Mu(), +d: Mm.Buffer, +i: U32) -> Data:
  Sk.Opt(y, Some{Bw(d, i)})

def ok.here(y: Mu(), +d: Mm.Buffer, +i: U32) -> Ok(y, put(y, d, i), i):
  match y:
    case None{}:
      Unit{}
    case Some{+x}:
      Equal.cong(U32, Mu(), z => Some{z}, Bw(Mm.Buffer.with_word(d, i, Me.Word.of(x)), i), x, put.here(d, i, x))

def ok.keep(z: Mu(), +y: Mu(), +d: Mm.Buffer, +j: U32, +i: U32, +ne: {U32.is_eq(j, i) == False{} : Bool}, h: Ok(y, d, j)) -> Ok(y, put(z, d, i), j):
  match z:
    case None{}:
      h
    case Some{+x}:
      %Equal.sym(U32, Bw(Mm.Buffer.with_word(d, i, Me.Word.of(x)), j), Bw(d, j), Sk.word.raw(d, i, x, j, ne)) : Sk.Opt(y, Some{_})
      h

def Oks(k: Nat, +hs: L.Hs(), +v: Mm.Buffers, +d: Mm.Buffer) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      K.P2(Ok(Want(hs, v, Gr.U(p)), d, Gr.U(p)), Oks(p, hs, v, d))

def oks.keep(k: Nat, +hs: L.Hs(), +v: Mm.Buffers, +d: Mm.Buffer, +z: Mu(), +p: Nat, +fp: Fx.Fits(p), +l: Gc.Le(k, p), h: Oks(k, hs, v, d)) -> Oks(k, hs, v, put(z, d, Gr.U(p))):
  match k h:
    case 0n _:
      Unit{}
    case 1n++j Tuple{a, b}:
      (ok.keep(z, Want(hs, v, Gr.U(j)), d, Gr.U(j), Gr.U(p), Qs.low(j, p, l, fp), a), oks.keep(j, hs, v, d, z, p, fp, K.le.trans(j, 1n+j, p, K.le.succ(j, j, K.le.refl(j)), l), b))

# LEMMA: fill writes all of them
def fill.oks(k: Nat, +hs: L.Hs(), +v: Mm.Buffers, +d: Mm.Buffer, +fk: Fx.Fits(k)) -> Oks(k, hs, v, fill(k, hs, v, d)):
  match k fk:
    case 0n _:
      Unit{}
    case 1n++p +fk:
      (ok.here(Want(hs, v, Gr.U(p)), fill(p, hs, v, d), Gr.U(p)), oks.keep(p, hs, v, fill(p, hs, v, d), Want(hs, v, Gr.U(p)), p, Nm.fits.pred(32n, p, fk), K.le.refl(p), fill.oks(p, hs, v, d, Nm.fits.pred(32n, p, fk))))

def mems(k: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +e: {Mm.Buffers.at(m, 1) == Some{d} : MB()}, h: Oks(k, hs, v, d)) -> L.Mems(k, hs, m, v):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, b}:
      ((%Equal.sym(MB(), Mm.Buffers.at(m, 1), Some{d}, e) : Sk.Opt(Want(hs, v, Gr.U(p)), Sk.Raw.of(_, Gr.U(p))); a), mems(p, hs, m, v, d, e, b))

# what the lane reads, the model reads too
def else.some(x: Mu(), +y: Mu(), +r: Mu(), +k: U32, +e: {x == Some{k} : Mu()}, h: Sk.Opt(Sk.Else(x, y), r)) -> {r == Some{k} : Mu()}:
  (%e : Sk.Opt(Sk.Else(_, y), r); h)

def one.at(+hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, x: Sigma<&2, &2, U32, k => {Me.Read(v, 1, i) == Some{k} : Mu()}>, +g: W.In(m, 1, i), h: Sk.Mem(Sk.Late{hs, m, v}, i)) -> Sk.Is(v, m, 1, i):
  (+k, +e) = x
  Equal.trans(Mu(), Me.Read(v, 1, i), Some{k}, Me.Read(m, 1, i), e, Equal.sym(Mu(), Me.Read(m, 1, i), Some{k}, Equal.trans(Mu(), Me.Read(m, 1, i), Sk.Raw(m, 1, i), Some{k}, Sk.in.raw(m, 1, i, g), else.some(Me.Read(v, 1, i), Sk.Fst(hs, i), Sk.Raw(m, 1, i), k, e, h))))

def in.move(+v: Mm.Buffers, +m: Mm.Buffers, +b: U32, +i: U32, +e: F.Size.same(v, m, b), g: W.In(v, b, i)) -> W.In(m, b, i):
  (+n, g1) = g
  (en, l) = g1
  (n, (Equal.trans(Mu(), W.Size(m, b), W.Size(v, b), Some{n}, e, en), l))

def longer.go(k: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +a: U32, +j: Nat, +h: L.Mems(j, hs, m, v), +z: {j == U32.to_nat(1073741824) : Nat}, +e: {W.Size(v, 1) == Some{a} : Mu()}, +f: F.Size.same(v, m, 1), +o: Gc.Le(k, U32.to_nat(a))) -> S.Words.both(k, v, 1, 0n, m, 1, 0n):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (L.longer.one(U32.is_lt(Gr.U(p), 1073741824), v, m, 1, a, Gr.U(p), e, L.below(p, 1n+p, a, K.le.refl(1n+p), o), {==}, +g => one.at(hs, m, v, Gr.U(p), Sk.in.some(v, 1, Gr.U(p), g), in.move(v, m, 1, Gr.U(p), f, g), Sk.all.at(~Sk.Late, ~Sk.Mem, Sk.Late{hs, m, v}, j, Gr.U(p), h, Sk.in.small(v, 1, Gr.U(p), j, g, z)))), longer.go(p, hs, m, v, a, j, h, z, e, f, K.le.trans(p, 1n+p, U32.to_nat(a), K.le.succ(p, p, K.le.refl(p)), o)))

# The slice
# ---------
def M(+v: Mm.Buffers, +d: Mm.Buffer) -> Mm.Buffers:
  Mm.Buffers.with(Sv.Spirv.with_control(v, 1, 0), 1, d)

def at.m(+v: Mm.Buffers, +d: Mm.Buffer, +c: U32, +e: {U32.is_eq(c, 1) == False{} : Bool}) -> {Mm.Buffers.at(M(v, d), c) == Mm.Buffers.at(Sv.Spirv.with_control(v, 1, 0), c) : MB()}:
  W.with.other(Sv.Spirv.with_control(v, 1, 0), 1, d, c, e)

def far.one(b: Bool, +i: U32, +e: {U32.is_eq(i, 1) == b : Bool}, +h: {U32.is_eq(i, 1) == False{} : Bool}) -> Yes(W.Apart(0, 1, 0, i)):
  %Equal.sym(Bool, U32.is_eq(i, 1), False{}, h) : Yes(Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)))
  {==}

def word(+v: Mm.Buffers, +d: Mm.Buffer, +w: Re.Wrote(v, 1, 0, Sv.Spirv.with_control(v, 1, 0)), +i: U32, +h: {U32.is_eq(i, 1) == False{} : Bool}) -> Sk.Is(M(v, d), v, 0, i):
  Equal.trans(Mu(), Me.Read(M(v, d), 0, i), Me.Read(Sv.Spirv.with_control(v, 1, 0), 0, i), Me.Read(v, 0, i), Equal.cong(MB(), Mu(), x => W.Read.at(x, i), Mm.Buffers.at(M(v, d), 0), Mm.Buffers.at(Sv.Spirv.with_control(v, 1, 0), 0), at.m(v, d, 0, {==})), W.other(v, 0, 1, 0, Sv.Spirv.with_control(v, 1, 0), 0, i, w, far.one(False{}, i, h, h)))

def one(+v: Mm.Buffers, +d: Mm.Buffer, +w: Re.Wrote(v, 1, 0, Sv.Spirv.with_control(v, 1, 0))) -> {Me.Read(M(v, d), 0, 1) == Some{0} : Mu()}:
  Equal.trans(Mu(), Me.Read(M(v, d), 0, 1), Me.Read(Sv.Spirv.with_control(v, 1, 0), 0, 1), Some{0}, Equal.cong(MB(), Mu(), x => W.Read.at(x, 1), Mm.Buffers.at(M(v, d), 0), Mm.Buffers.at(Sv.Spirv.with_control(v, 1, 0), 0), at.m(v, d, 0, {==})), W.there(v, 0, 1, 0, Sv.Spirv.with_control(v, 1, 0), w))

def stays(+v: Mm.Buffers, +d: Mm.Buffer, +w: Re.Wrote(v, 1, 0, Sv.Spirv.with_control(v, 1, 0)), +c: U32, +a: {U32.is_eq(c, 1) == False{} : Bool}, +b: {U32.is_eq(c, 0) == False{} : Bool}) -> {Mm.Buffers.at(M(v, d), c) == Mm.Buffers.at(v, c) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(M(v, d), c), Mm.Buffers.at(Sv.Spirv.with_control(v, 1, 0), c), Mm.Buffers.at(v, c), at.m(v, d, c, a), Sk.at.stays(v, 0, 1, 0, Sv.Spirv.with_control(v, 1, 0), c, w, b))

def size.zero(+v: Mm.Buffers, +d: Mm.Buffer, +w: Re.Wrote(v, 1, 0, Sv.Spirv.with_control(v, 1, 0))) -> F.Size.same(v, M(v, d), 0):
  Equal.trans(Mu(), W.Size(M(v, d), 0), W.Size(Sv.Spirv.with_control(v, 1, 0), 0), W.Size(v, 0), Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(M(v, d), 0), Mm.Buffers.at(Sv.Spirv.with_control(v, 1, 0), 0), at.m(v, d, 0, {==})), W.size(v, 0, 1, 0, Sv.Spirv.with_control(v, 1, 0), 0, w))

def size.one(+v: Mm.Buffers, +d: Mm.Buffer, +d0: Mm.Buffer, +e: {Mm.Buffers.at(v, 1) == Some{d0} : MB()}, +s: {Mm.Buffer.size(d) == Mm.Buffer.size(d0) : U32}) -> F.Size.same(v, M(v, d), 1):
  %Equal.sym(MB(), Mm.Buffers.at(M(v, d), 1), Some{d}, W.with.same(Sv.Spirv.with_control(v, 1, 0), 1, d)) : {W.Size.of(_) == W.Size(v, 1) : Mu()}
  %Equal.sym(MB(), Mm.Buffers.at(v, 1), Some{d0}, e) : {W.Size.of(Some{d}) == W.Size.of(_) : Mu()}
  Equal.cong(U32, Mu(), x => Some{x}, Mm.Buffer.size(d), Mm.Buffer.size(d0), s)

def free.one(b: Bool, +asked: Bool, +v: Mm.Buffers, +d: Mm.Buffer, +w: Re.Wrote(v, 1, 0, Sv.Spirv.with_control(v, 1, 0)), +i: U32, +e: {U32.is_eq(i, 1) == b : Bool}) -> L.Wd(L.Pt{M(v, d), v, asked, False{}}, i):
  match b e:
    case True{} e:
      %Equal.sym(U32, i, 1, Q.eq.of(i, 1, e)) : L.Wd(L.Pt{M(v, d), v, asked, False{}}, _)
      Inl{{==}}
    case False{} e:
      Inr{word(v, d, w, i, e)}

def words(k: Nat, +asked: Bool, +v: Mm.Buffers, +d: Mm.Buffer, +w: Re.Wrote(v, 1, 0, Sv.Spirv.with_control(v, 1, 0))) -> Sk.All(~L.Pt, ~L.Wd, L.Pt{M(v, d), v, asked, False{}}, k):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (free.one(U32.is_eq(Gr.U(p), 1), asked, v, d, w, Gr.U(p), {==}), words(p, asked, v, d, w))

# a word of v is the same word of m
def back(+v: Mm.Buffers, +d: Mm.Buffer, +w: Re.Wrote(v, 1, 0, Sv.Spirv.with_control(v, 1, 0)), +i: U32, +h: {U32.is_eq(i, 1) == False{} : Bool}) -> F.Word.same(M(v, d), v, i):
  Equal.sym(Mu(), Me.Read(M(v, d), 0, i), Me.Read(v, 0, i), word(v, d, w, i, h))

def size.two(+v: Mm.Buffers, +d: Mm.Buffer, +w: Re.Wrote(v, 1, 0, Sv.Spirv.with_control(v, 1, 0))) -> F.Size.same(v, M(v, d), 2):
  Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(M(v, d), 2), Mm.Buffers.at(v, 2), stays(v, d, w, 2, {==}, {==}))

def size.back(+v: Mm.Buffers, +m: Mm.Buffers, +b: U32, e: F.Size.same(v, m, b)) -> F.Size.same(m, v, b):
  Equal.sym(Mu(), W.Size(m, b), W.Size(v, b), e)

# The pages
# ---------
def pages(host: Bool, +v: Mm.Buffers, +d: Mm.Buffer, +w: Re.Wrote(v, 1, 0, Sv.Spirv.with_control(v, 1, 0)), +s1: F.Size.same(v, M(v, d), 1), pg: F.Paged.at(host, v)) -> F.Pages.like(host, M(v, d), v):
  match host pg:
    case True{} Tuple{Tuple{+p, +a}, _}:
      ((size.back(v, M(v, d), 2, size.two(v, d, w)), Inl{back(v, d, w, 38, {==})}), (p, (p, (Lr.le.same(p), ((Lr.pages.move(v, M(v, d), 1, p, a, s1), a), Inl{back(v, d, w, 34, {==})})))))
    case False{} _:
      (back(v, d, w, 34, {==}), back(v, d, w, 38, {==}))

def even(host: Bool, +v: Mm.Buffers, +m: Mm.Buffers, +s1: F.Size.same(v, m, 1)) -> L.Even(host, m, v):
  match host:
    case True{}:
      Inl{size.back(v, m, 1, s1)}
    case False{}:
      Unit{}

def less(+v: Mm.Buffers, +m: Mm.Buffers, +b: U32, +e: F.Size.same(v, m, b), h: Hp.Ex(U32, n => {W.Size(v, b) == Some{n} : Mu()})) -> Sk.Less(m, v, b):
  (+n, +a) = h
  (n, (Equal.trans(Mu(), W.Size(m, b), W.Size(v, b), Some{n}, e, a), Inr{(n, (a, Inl{Lr.le.same(n)}))}))

def sizes(host: Bool, +v: Mm.Buffers, pg: F.Paged.at(host, v)) -> K.P2(Hp.Ex(U32, n => {W.Size(v, 1) == Some{n} : Mu()}), Hp.Ex(U32, n => {W.Size(v, 2) == Some{n} : Mu()})):
  match host pg:
    case True{} Tuple{Tuple{+p, Tuple{_, a}}, Tuple{+q, Tuple{_, b}}}:
      ((U32.mul(p, 16384), a), (U32.mul(q, 16384), b))
    case False{} Tuple{Tuple{+p, Tuple{_, a}}, b}:
      ((U32.mul(p, 16384), a), b)

def there.of(+v: Mm.Buffers, +p: U32, h: Gt.There(v, 1, p)) -> Sigma<&2, &2, Mm.Buffer, d => {Mm.Buffers.at(v, 1) == Some{d} : MB()}>:
  (+d, h1) = h
  (e, _) = h1
  (d, e)

def there(host: Bool, +v: Mm.Buffers, pg: F.Paged.at(host, v)) -> Sigma<&2, &2, Mm.Buffer, d => {Mm.Buffers.at(v, 1) == Some{d} : MB()}>:
  match host pg:
    case True{} Tuple{Tuple{+p, a}, _}:
      there.of(v, p, Gt.there(v, 1, p, a))
    case False{} Tuple{Tuple{+p, a}, _}:
      there.of(v, p, Gt.there(v, 1, p, a))

# The place of the model
# ----------------------
def fresh(+two: Nat, d: S.Cpu) -> K.P2(Tr.From(two, Fw.Fresh(two, d), d), K.P2(S.Vars.has(Fw.Fresh(two, d), Ma.Run(), 1), K.P2(S.Vars.has(Fw.Fresh(two, d), Ma.Left(), 0), S.Vars.has(Fw.Fresh(two, d), Ma.Next(), 1)))):
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      (({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==})), ({==}, ({==}, {==})))

def number.fits(+n: Nat, e: {n == U32.to_nat(1073741824) : Nat}) -> Fx.Fits(n):
  %Equal.sym(Nat, n, U32.to_nat(1073741824), e) : {Nm.fits(32n, _) == True{} : Bool}
  Db.fits.u32(1073741824)

# LEMMA
def start.at(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +c: S.Cpu, +v: Mm.Buffers, +en: {n == U32.to_nat(1073741824) : Nat}, +v0: S.Control.is(v, 0, 0), +bv: Lo.Big(v), +v4: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}, +pg: F.Paged.at(Md.Has.host(most), v), +sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, ss: K.P2(Hp.Ex(U32, n => {W.Size(v, 1) == Some{n} : Mu()}), Hp.Ex(U32, n => {W.Size(v, 2) == Some{n} : Mu()})), +d0: Mm.Buffer, +e0: {Mm.Buffers.at(v, 1) == Some{d0} : MB()}, fr: K.P2(Tr.From(two, Fw.Fresh(two, c), c), K.P2(S.Vars.has(Fw.Fresh(two, c), Ma.Run(), 1), K.P2(S.Vars.has(Fw.Fresh(two, c), Ma.Left(), 0), S.Vars.has(Fw.Fresh(two, c), Ma.Next(), 1))))) -> Fw.Start.at(two, most, n, hs, c, v):
  (ss1, ss2) = ss
  (+n1, +s1) = ss1
  (+n2, +s2) = ss2
  (f0, f1) = fr
  (fr1, f2) = f1
  (fl, fn) = f2
  +d = fill(n, hs, v, d0)
  +m = M(v, d)
  +w = {Lo.wrote(v, 1, 0, bv, {==}) : Re.Wrote(v, 1, 0, Sv.Spirv.with_control(v, 1, 0))}
  +em = {W.with.same(Sv.Spirv.with_control(v, 1, 0), 1, d) : {Mm.Buffers.at(M(v, d), 1) == Some{d} : MB()}}
  +t0 = {size.zero(v, d, w) : F.Size.same(v, M(v, d), 0)}
  +t1 = {size.one(v, d, d0, e0, fill.size(n, hs, v, d0)) : F.Size.same(v, M(v, d), 1)}
  +t2 = {size.two(v, d, w) : F.Size.same(v, M(v, d), 2)}
  +a3 = {stays(v, d, w, 3, {==}, {==}) : {Mm.Buffers.at(M(v, d), 3) == Mm.Buffers.at(v, 3) : MB()}}
  +a2 = {stays(v, d, w, 2, {==}, {==}) : {Mm.Buffers.at(M(v, d), 2) == Mm.Buffers.at(v, 2) : MB()}}
  +ms = {mems(n, hs, M(v, d), v, d, em, fill.oks(n, hs, v, d0, number.fits(n, en))) : L.Mems(n, hs, M(v, d), v)}
  (m, ((at.m(v, d, 0, {==}), (a3, ((t1, (n1, (s1, longer.go(U32.to_nat(n1), hs, M(v, d), v, n1, n, ms, en, s1, t1, K.le.refl(U32.to_nat(n1)))))), (t2, Sa.grown(v, M(v, d), 2, n2, s2, Inl{Equal.sym(MB(), Mm.Buffers.at(M(v, d), 2), Mm.Buffers.at(v, 2), a2)}))))),
    (f0, ((words(Sl.Slice.size(two), F.Asked(v), v, d, w), ((pages(Md.Has.host(most), v, d, w, t1, pg), even(Md.Has.host(most), v, M(v, d), t1)), ((ms, (Equal.cong(MB(), Sk.Ws(), x => Sk.Words.of(x), Mm.Buffers.at(M(v, d), 2), Mm.Buffers.at(v, 2), a2), (less(v, M(v, d), 0, t0, (Gr.U(Sl.Slice.size(two)), sz)), (less(v, M(v, d), 1, t1, (n1, s1)), less(v, M(v, d), 2, t2, (n2, s2)))))),
      (Equal.trans(Mu(), W.Size(M(v, d), 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, t0, sz), (a3, (one(v, d, w), (Equal.trans(Mu(), Me.Read(M(v, d), 3, 4), Me.Read(v, 3, 4), Some{Gr.U(two)}, Equal.cong(MB(), Mu(), x => W.Read.at(x, 4), Mm.Buffers.at(M(v, d), 3), Mm.Buffers.at(v, 3), a3), v4), (Lo.big.move(v, M(v, d), bv, t0), en)))))))),
      ((v0, fr1), (fl, fn))))))

def start.to(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +c: S.Cpu, +v: Mm.Buffers, +en: {n == U32.to_nat(1073741824) : Nat}, +v0: S.Control.is(v, 0, 0), +bv: Lo.Big(v), +v4: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}, +pg: F.Paged.at(Md.Has.host(most), v), +sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, d: Sigma<&2, &2, Mm.Buffer, d => {Mm.Buffers.at(v, 1) == Some{d} : MB()}>) -> Fw.Start.at(two, most, n, hs, c, v):
  (+d0, e0) = d
  start.at(two, most, n, hs, c, v, en, v0, bv, v4, pg, sz, sizes(Md.Has.host(most), v, pg), d0, e0, fresh(two, c))

def start.of(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +c: S.Cpu, +v: Mm.Buffers, e: Fw.Env(two, most, n), h: F.Starts(two, most, v)) -> Fw.Start.at(two, most, n, hs, c, v):
  (_, e1) = e
  (_, en) = e1
  (h1, h2) = h
  (v0, h3) = h1
  (bv, v4) = h3
  (h4, h5) = h2
  (_, +pg) = h4
  (sz, _) = h5
  start.to(two, most, n, hs, c, v, en, v0, bv, v4, pg, sz, there(Md.Has.host(most), v, pg))

# LEMMA
def start() -> Fw.Start.law():
  +two => +most => +n => +d => +v => +as => _ => _ => e => h => _ => start.of(two, most, n, Fw.Hosts(as), d, v, e, h)
