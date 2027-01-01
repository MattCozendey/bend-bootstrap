# The words behind the pass of a lane that left and works again
# =============================================================
#
# ./lanes_back_pass.bend says what the pass writes: the link 17, and the words of Top. New: when the words of Top had these values already, each word but the link 17 is as it was. LEMMA passed: so the save of ./lanes_back_save.bend can begin there, from the buffers that are as before, but with the
# cells of the memory behind the pass (Only of ./lanes_ghost.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_back_pass.bend as Bp
import ./lanes_back_save.bend as Bs
import ./lanes_decide_left.bend as Dl
import ./lanes_ghost.bend as Gh
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_left_again.bend as La
import ./lanes_left_pass.bend as Lp
import ./lanes_left_same.bend as Ls
import ./lanes_links.bend as Ln
import ./lanes_ready_save.bend as Sv
import ./lanes_saved.bend as Sa

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# The pass
# --------

def Lane(i: Lp.Words) -> Nat:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      l

def Twos(i: Lp.Words) -> Nat:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      two

# the words of Top
def Known(i: Lp.Words, j: La.Tops, +cs: Mm.Buffers) -> Data:
  match i j:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} La.Tops{+a, +o0, +o1, +wa, +ph}:
      V.All(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), La.At(l, two), cs)

# they have the values already that Top writes
def New(i: Lp.Words, j: La.Tops) -> Data:
  match i j:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} La.Tops{+a, +o0, +o1, +wa, +ph}:
      Gc.And({o0 == U32.from_nat(m) : U32}, {o1 == To.Keeps(Gr.U(l), G.Mode.none()) : U32})

def Ran(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers) -> Data:
  {Me.Code.run(Pa.Pass(), Gr.U(Lane(i)), 0, 0, vs, bs) == Some{Me.St{ys, cs}} : Out()}

def before(i: Lp.Words, j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, h: La.Found(i, j, vs, bs)) -> Known(i, j, bs):
  match i j h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} La.Tops{+a, +o0, +o1, +wa, +ph} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +ht}}}}}}}}}}:
      ht

# the address of the link 17, as the pass has it
def At17(+two: Nat, +l: Nat) -> U32:
  A.Addr(Lg.Rs(Y.Halves(two), 0n, 0n), La.At(l, two), 1n, 17)

def at17(+two: Nat, +l: Nat) -> {At17(two, l) == Bs.L17(two, l) : U32}:
  Equal.cong(Nat, U32, n => U32.add(Ko.Start(l, two), U32.add(Gr.U(n), 17)), Nat.double(Y.Halves(two)), Sl.Slice.links(two), Ln.halves(two))

def other.of(i: Lp.Words, j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +c: U32, +q: U32, go: Ran(i, vs, bs, ys, cs), d: La.Done(i, c, q, vs, bs)) -> Ls.Stays(bs, cs, c, q):
  match i j go d:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} _ +go Tuple{+zs, Tuple{+ds, Tuple{+run, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +e0}}}}}}}}:
      %Ls.same.end(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), zs, ds, ys, cs, run, go) : Ls.Stays(bs, _, c, q)
      Equal.sym(Mu(), Me.Read(ds, c, q), Me.Read(bs, c, q), e0)

def other(+i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +c: U32, +q: U32, h: La.Found(i, j, vs, bs), go: Ran(i, vs, bs, ys, cs), mi: La.Other(i, j, c, q)) -> Ls.Stays(bs, cs, c, q):
  other.of(i, j, vs, bs, ys, cs, c, q, go, La.passes(i, j, c, q, vs, bs, h, mi))

# the words of both buffers, but the link 17
def each.of(i: Lp.Words, j: La.Tops, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +q: U32, k: La.Other(i, j, c, q) -> Ls.Stays(bs, cs, c, q), h: Known(i, j, bs), g: Known(i, j, cs), +ap: {W.Apart(0, At17(Twos(i), Lane(i)), c, q) == True{} : Bool}) -> Ls.Stays(bs, cs, c, q):
  match i j k h g ap:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} La.Tops{+a, +o0, +o1, +wa, +ph} k h g +ap:
      Ls.word(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), La.At(l, two), bs, cs, c, q, mi => k((ap, mi)), h, g)

def each(+i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +c: U32, +q: U32, +h: La.Found(i, j, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, j, cs), +ap: {W.Apart(0, At17(Twos(i), Lane(i)), c, q) == True{} : Bool}) -> Ls.Stays(bs, cs, c, q):
  each.of(i, j, bs, cs, c, q, mi => other(i, j, vs, bs, ys, cs, c, q, h, go, mi), before(i, j, vs, bs, h), kn, ap)

def cells(+i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +q: U32, +h: La.Found(i, j, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, j, cs)) -> Ls.Stays(bs, cs, 1, q):
  each(i, j, vs, bs, ys, cs, 1, q, h, go, kn, {==})

def not.not(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b h:
    case True{} _:
      {==}
    case False{} h:
      K.ft({False{} == True{} : Bool}, h)

def control.if(z: Bool, +i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +q: U32, +h: La.Found(i, j, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, j, cs), +ez: {W.Apart(0, At17(Twos(i), Lane(i)), 0, q) == z : Bool}) -> Bs.One(Twos(i), Lane(i), bs, cs, q):
  match z ez:
    case True{} +ez:
      Inr{Equal.sym(Mu(), Me.Read(bs, 0, q), Me.Read(cs, 0, q), each(i, j, vs, bs, ys, cs, 0, q, h, go, kn, ez))}
    case False{} +ez:
      Inl{(%at17(Twos(i), Lane(i)) : {U32.is_eq(q, _) == True{} : Bool}; not.not(U32.is_eq(q, At17(Twos(i), Lane(i))), ez))}

def control(+i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +q: U32, +h: La.Found(i, j, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, j, cs)) -> Bs.One(Twos(i), Lane(i), bs, cs, q):
  control.if(W.Apart(0, At17(Twos(i), Lane(i)), 0, q), i, j, vs, bs, ys, cs, q, h, go, kn, {==})

# The buffers from which the save begins
# --------------------------------------

# z: the buffers of the state before the pass
def twin(+z: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +q: U32, k: Ks.Same(z, bs)) -> {Me.Read(z, b, q) == Me.Read(bs, b, q) : Mu()}:
  match k:
    case Inl{+a}:
      Equal.sym(Mu(), Me.Read(bs, b, q), Me.Read(z, b, q), Ks.read.one(z, bs, b, q, a))
    case Inr{+a}:
      Ks.read.one(bs, z, b, q, a)

def moved(+two: Nat, +l: Nat, +z: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +d: Mm.Buffer, +q: U32, +k: Ks.Same(z, bs), h: Bs.One(two, l, bs, cs, q)) -> Bs.One(two, l, Gh.At(z, d), cs, q):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{+e}:
      Inr{Equal.trans(Mu(), Me.Read(cs, 0, q), Me.Read(bs, 0, q), Me.Read(Gh.At(z, d), 0, q), e, Equal.sym(Mu(), Me.Read(Gh.At(z, d), 0, q), Me.Read(bs, 0, q), Equal.trans(Mu(), Me.Read(Gh.At(z, d), 0, q), Me.Read(z, 0, q), Me.Read(bs, 0, q), Gh.same(z, Gh.At(z, d), 0, q, Gh.zero(z, d)), twin(z, bs, 0, q, k))))}

def slice(n: Nat, +i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +d: Mm.Buffer, +k: Ks.Same(z, bs), +h: La.Found(i, j, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, j, cs)) -> Bs.Slice(n, Twos(i), Lane(i), Gh.At(z, d), cs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (moved(Twos(i), Lane(i), z, bs, cs, d, U32.add(Ko.Start(Lane(i), Twos(i)), Gr.U(p)), k, control(i, j, vs, bs, ys, cs, U32.add(Ko.Start(Lane(i), Twos(i)), Gr.U(p)), h, go, kn)), slice(p, i, j, vs, bs, ys, cs, z, d, k, h, go, kn))

def all(n: Nat, +i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +d: Mm.Buffer, +k: Ks.Same(z, bs), +h: La.Found(i, j, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, j, cs)) -> Bs.All(n, Twos(i), Lane(i), Gh.At(z, d), cs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (moved(Twos(i), Lane(i), z, bs, cs, d, Gr.U(p), k, control(i, j, vs, bs, ys, cs, Gr.U(p), h, go, kn)), all(p, i, j, vs, bs, ys, cs, z, d, k, h, go, kn))

# d: the cells behind the pass
def cell(+z: Mm.Buffers, +cs: Mm.Buffers, +d: Mm.Buffer, +ed: {Mm.Buffers.at(cs, 1) == Some{d} : Mb()}) -> {Mm.Buffers.at(Gh.At(z, d), 1) == Mm.Buffers.at(cs, 1) : Mb()}:
  Equal.trans(Mb(), Mm.Buffers.at(Gh.At(z, d), 1), Some{d}, Mm.Buffers.at(cs, 1), W.with.same(z, 1, d), Equal.sym(Mb(), Mm.Buffers.at(cs, 1), Some{d}, ed))

def words(n: Nat, +i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +d: Mm.Buffer, +ed: {Mm.Buffers.at(cs, 1) == Some{d} : Mb()}, +k: Ks.Same(z, bs), +h: La.Found(i, j, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, j, cs)) -> Sa.Words.but(n, Nil{}, z, Gh.At(z, d), 1):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Inr{Equal.trans(Mu(), Me.Read(z, 1, Gr.U(p)), Me.Read(bs, 1, Gr.U(p)), Me.Read(Gh.At(z, d), 1, Gr.U(p)), twin(z, bs, 1, Gr.U(p), k), Equal.trans(Mu(), Me.Read(bs, 1, Gr.U(p)), Me.Read(cs, 1, Gr.U(p)), Me.Read(Gh.At(z, d), 1, Gr.U(p)), cells(i, j, vs, bs, ys, cs, Gr.U(p), h, go, kn),
        Equal.sym(Mu(), Me.Read(Gh.At(z, d), 1, Gr.U(p)), Me.Read(cs, 1, Gr.U(p)), Gh.same(cs, Gh.At(z, d), 1, Gr.U(p), cell(z, cs, d, ed)))))}, words(p, i, j, vs, bs, ys, cs, z, d, ed, k, h, go, kn))

def size(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +b: U32, +k: Ks.Same(z, bs), +go: Ran(i, vs, bs, ys, cs)) -> {W.Size(z, b) == W.Size(cs, b) : Mu()}:
  Equal.trans(Mu(), W.Size(z, b), W.Size(bs, b), W.Size(cs, b), Equal.sym(Mu(), W.Size(bs, b), W.Size(z, b), Ks.size(z, bs, b, k)), Ls.size(Gr.U(Lane(i)), vs, bs, ys, cs, b, go))

def decides(i: Lp.Words, j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, h: La.Found(i, j, vs, bs)) -> {Me.Code.run(Pa.Pass(), Gr.U(Lane(i)), 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(Lane(i)), 0, 0, vs, bs) : Out()}:
  match i j h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} La.Tops{+a, +o0, +o1, +wa, +ph} Tuple{Tuple{+en, _}, Tuple{Tuple{+ha, _}, _}}:
      Dl.nine(Gr.U(l), vs, bs, Le.room(vs, en), Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha))

def third(+z: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +a: Sc.Buffer.same(z, bs, b), +e: {Mm.Buffers.at(bs, b) == Mm.Buffers.at(cs, b) : Mb()}) -> Sc.Buffer.same(z, cs, b):
  Equal.trans(Mb(), Mm.Buffers.at(z, b), Mm.Buffers.at(bs, b), Mm.Buffers.at(cs, b), a, e)

# What comes out
# --------------

def Ends(+two: Nat, +l: Nat, +z: Mm.Buffers, +cs: Mm.Buffers, +d: Mm.Buffer) -> Data:
  Gc.And(Bs.Passed(two, l, Gh.At(z, d), cs), Gh.Only(z, Gh.At(z, d)))

def all.of(+i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +d: Mm.Buffer, +ed: {Mm.Buffers.at(cs, 1) == Some{d} : Mb()}, tw: Sv.Twin(z, bs), +h: La.Found(i, j, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, j, cs), +l1: {Me.Read(cs, 0, Bs.L17(Twos(i), Lane(i))) == Some{1} : Mu()}) -> Ends(Twos(i), Lane(i), z, cs, d):
  match tw:
    case Tuple{+k, Tuple{_, Tuple{+s2, +s3}}}:
      +n = Gr.U(Lane(i))
      +u = Gh.At(z, d)
      +e = {decides(i, j, vs, bs, h) : {Me.Code.run(Pa.Pass(), Gr.U(Lane(i)), 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(Lane(i)), 0, 0, vs, bs) : Out()}}
      +t2 = {W.with.other(z, 1, d, 2, {==}) : Sc.Buffer.same(u, z, 2)}
      +t3 = {W.with.other(z, 1, d, 3, {==}) : Sc.Buffer.same(u, z, 3)}
      (((Equal.trans(Mu(), W.Size(u, 0), W.Size(z, 0), W.Size(cs, 0), Gh.size.same(z, u, 0, Gh.zero(z, d)), size(i, vs, bs, ys, cs, z, 0, k, go)),
          (cell(z, cs, d, ed), (third(u, z, cs, 2, t2, third(z, bs, cs, 2, s2, Ls.whole(n, vs, bs, ys, cs, 2, {==}, e, go))), third(u, z, cs, 3, t3, third(z, bs, cs, 3, s3, Ls.whole(n, vs, bs, ys, cs, 3, {==}, e, go)))))),
          (l1, (slice(Ko.Size(Twos(i)), i, j, vs, bs, ys, cs, z, d, k, h, go, kn), all(Sa.Long(u, 0), i, j, vs, bs, ys, cs, z, d, k, h, go, kn)))),
        (Gh.zero(z, d), ((Equal.trans(Mu(), W.Size(z, 1), W.Size(cs, 1), W.Size(u, 1), size(i, vs, bs, ys, cs, z, 1, k, go), Equal.sym(Mu(), W.Size(u, 1), W.Size(cs, 1), Gh.size.same(cs, u, 1, cell(z, cs, d, ed)))), words(Sa.Long(z, 1), i, j, vs, bs, ys, cs, z, d, ed, k, h, go, kn)), (t2, t3))))

def there(m: Mb(), +n: U32, +e: {Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), m) == Some{n} : Mu()}) -> Hp.Ex(Mm.Buffer, d => {m == Some{d} : Mb()}):
  match m e:
    case Some{+d} _:
      (d, {==})
    case None{} e:
      K.none.some(U32, Hp.Ex(Mm.Buffer, d => {None{} == Some{d} : Mb()}), n, e)

def Passed(+i: Lp.Words, +z: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffer, d => Gc.And({Mm.Buffers.at(cs, 1) == Some{d} : Mb()}, Ends(Twos(i), Lane(i), z, cs, d)))

def passed.of(+i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, tw: Sv.Twin(z, bs), +h: La.Found(i, j, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, j, cs), +l1: {Me.Read(cs, 0, Bs.L17(Twos(i), Lane(i))) == Some{1} : Mu()}, hd: Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(cs, 1) == Some{d} : Mb()})) -> Passed(i, z, cs):
  match hd:
    case Tuple{+d, +ed}:
      (d, (ed, all.of(i, j, vs, bs, ys, cs, z, d, ed, tw, h, go, kn, l1)))

def sized(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +go: Ran(i, vs, bs, ys, cs), tw: Sv.Twin(z, bs), w: Hp.Ex(U32, n => {W.Size(z, 1) == Some{n} : Mu()})) -> Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(cs, 1) == Some{d} : Mb()}):
  match tw w:
    case Tuple{+k, _} Tuple{+n, +e}:
      there(Mm.Buffers.at(cs, 1), n, Equal.trans(Mu(), W.Size(cs, 1), W.Size(z, 1), Some{n}, Equal.sym(Mu(), W.Size(z, 1), W.Size(cs, 1), size(i, vs, bs, ys, cs, z, 1, k, go)), e))

# LEMMA. go, kn, l1: as Got says
def passed(+i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +tw: Sv.Twin(z, bs), +h: La.Found(i, j, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, j, cs), +l1: {Me.Read(cs, 0, Bs.L17(Twos(i), Lane(i))) == Some{1} : Mu()}, w: Hp.Ex(U32, n => {W.Size(z, 1) == Some{n} : Mu()})) -> Passed(i, z, cs):
  passed.of(i, j, vs, bs, ys, cs, z, tw, h, go, kn, l1, sized(i, vs, bs, ys, cs, z, go, tw, w))

# the variables behind the pass
def Vars(i: Lp.Words, +vs: Xs(), +ys: Xs()) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Bp.Vars(Bp.Stay(l, two, tn, b, p, m, jo, vs), m, Gr.U(fc), rp, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), ys)

def Got(+i: Lp.Words, +j: La.Tops, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And(Ran(i, vs, bs, ys, cs), Gc.And(Gc.And({Me.Read(cs, 0, Bs.L17(Twos(i), Lane(i))) == Some{1} : Mu()}, Known(i, j, cs)), Vars(i, vs, ys)))))

# LEMMA. What the pass writes, when Top writes what is there
def got(i: Lp.Words, j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, n: New(i, j), h: Bp.Wrote(i, j, vs, bs)) -> Got(i, j, vs, bs):
  match i j n h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} La.Tops{+a, +o0, +o1, +wa, +ph} Tuple{+e0, +e1} Tuple{+ys, Tuple{+cs, Tuple{+go, Tuple{Tuple{+l1, +al}, +va}}}}:
      (ys, (cs, (go, (((%at17(two, l) : {Me.Read(cs, 0, _) == Some{1} : Mu()}; l1), (%Equal.sym(U32, o0, U32.from_nat(m), e0) : V.All(To.Words(m, _, o1, wa, ph), To.Areas(Y.Halves(two), a), La.At(l, two), cs); %Equal.sym(U32, o1, To.Keeps(Gr.U(l), G.Mode.none()), e1) : V.All(To.Words(m, U32.from_nat(m), _, wa, ph), To.Areas(Y.Halves(two), a), La.At(l, two), cs); al)), va))))
