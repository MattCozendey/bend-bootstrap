# The words behind the pass of a lane that left and gives its own work up
# =======================================================================
#
# ./lanes_gone_pass.bend says what the pass writes. LEMMA passed: the save begins from the buffers that are as before, but with the cells of the memory behind the pass, and with 5 at the link 17. LEMMA view: what the lane sees then.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_back_save.bend as Bs
import ./lanes_back_save.bend as Sb
import ./lanes_decide_left.bend as Dl
import ./lanes_ghost.bend as Gh
import ./lanes_gives_two.bend as Gt
import ./lanes_gone_pass.bend as Gp
import ./lanes_kept_back.bend as Kb
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_left_pass.bend as Lp
import ./lanes_left_same.bend as Ls
import ./lanes_links.bend as Ln
import ./lanes_ready_save.bend as Sv
import ./lanes_saved.bend as Sa
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# x at the link 17, and the other words as they were
def Went(+x: U32, +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers) -> Data:
  Gc.And(Gc.And({W.Size(u, 0) == W.Size(c1, 0) : Mu()}, Sc.Shared.same(u, c1)), Gc.And({Me.Read(c1, 0, Sb.L17(two, l)) == Some{x} : Mu()}, Gc.And(Sb.Slice(Ko.Size(two), two, l, u, c1), Sb.All(Sa.Long(u, 0), two, l, u, c1))))

# The words
# ---------

def Asks(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), Gc.And(Gp.Gone(i), Lp.Found(i, vs, bs)))

def each(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +c: U32, +q: U32, h: Asks(i, vs, bs), +go: Gp.Ran(i, vs, bs, ys, cs), +kn: Gp.Known(i, 5, cs), +ap: {W.Apart(0, Gp.At17(Gp.Twos(i), Gp.Lane(i)), c, q) == True{} : Bool}) -> Ls.Stays(bs, cs, c, q):
  match h:
    case Tuple{+hv, Tuple{+gn, +fo}}:
      Gp.each(i, vs, bs, ys, cs, c, q, hv, gn, fo, go, kn, ap)

def at17(+two: Nat, +l: Nat) -> {Gp.At17(two, l) == Bs.L17(two, l) : U32}:
  Equal.cong(Nat, U32, n => U32.add(Ko.Start(l, two), U32.add(Gr.U(n), 17)), Nat.double(Y.Halves(two)), Sl.Slice.links(two), Ln.halves(two))

def cells(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +q: U32, +h: Asks(i, vs, bs), +go: Gp.Ran(i, vs, bs, ys, cs), +kn: Gp.Known(i, 5, cs)) -> Ls.Stays(bs, cs, 1, q):
  each(i, vs, bs, ys, cs, 1, q, h, go, kn, {==})

def not.not(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b h:
    case True{} _:
      {==}
    case False{} h:
      K.ft({False{} == True{} : Bool}, h)

def control.if(z: Bool, +i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +q: U32, +h: Asks(i, vs, bs), +go: Gp.Ran(i, vs, bs, ys, cs), +kn: Gp.Known(i, 5, cs), +ez: {W.Apart(0, Gp.At17(Gp.Twos(i), Gp.Lane(i)), 0, q) == z : Bool}) -> Bs.One(Gp.Twos(i), Gp.Lane(i), bs, cs, q):
  match z ez:
    case True{} +ez:
      Inr{Equal.sym(Mu(), Me.Read(bs, 0, q), Me.Read(cs, 0, q), each(i, vs, bs, ys, cs, 0, q, h, go, kn, ez))}
    case False{} +ez:
      Inl{(%at17(Gp.Twos(i), Gp.Lane(i)) : {U32.is_eq(q, _) == True{} : Bool}; not.not(U32.is_eq(q, Gp.At17(Gp.Twos(i), Gp.Lane(i))), ez))}

def control(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +q: U32, +h: Asks(i, vs, bs), +go: Gp.Ran(i, vs, bs, ys, cs), +kn: Gp.Known(i, 5, cs)) -> Bs.One(Gp.Twos(i), Gp.Lane(i), bs, cs, q):
  control.if(W.Apart(0, Gp.At17(Gp.Twos(i), Gp.Lane(i)), 0, q), i, vs, bs, ys, cs, q, h, go, kn, {==})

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

def slice(n: Nat, +i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +d: Mm.Buffer, +k: Ks.Same(z, bs), +h: Asks(i, vs, bs), +go: Gp.Ran(i, vs, bs, ys, cs), +kn: Gp.Known(i, 5, cs)) -> Bs.Slice(n, Gp.Twos(i), Gp.Lane(i), Gh.At(z, d), cs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (moved(Gp.Twos(i), Gp.Lane(i), z, bs, cs, d, U32.add(Ko.Start(Gp.Lane(i), Gp.Twos(i)), Gr.U(p)), k, control(i, vs, bs, ys, cs, U32.add(Ko.Start(Gp.Lane(i), Gp.Twos(i)), Gr.U(p)), h, go, kn)), slice(p, i, vs, bs, ys, cs, z, d, k, h, go, kn))

def all(n: Nat, +i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +d: Mm.Buffer, +k: Ks.Same(z, bs), +h: Asks(i, vs, bs), +go: Gp.Ran(i, vs, bs, ys, cs), +kn: Gp.Known(i, 5, cs)) -> Bs.All(n, Gp.Twos(i), Gp.Lane(i), Gh.At(z, d), cs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (moved(Gp.Twos(i), Gp.Lane(i), z, bs, cs, d, Gr.U(p), k, control(i, vs, bs, ys, cs, Gr.U(p), h, go, kn)), all(p, i, vs, bs, ys, cs, z, d, k, h, go, kn))

def cell(+z: Mm.Buffers, +cs: Mm.Buffers, +d: Mm.Buffer, +ed: {Mm.Buffers.at(cs, 1) == Some{d} : Mb()}) -> {Mm.Buffers.at(Gh.At(z, d), 1) == Mm.Buffers.at(cs, 1) : Mb()}:
  Equal.trans(Mb(), Mm.Buffers.at(Gh.At(z, d), 1), Some{d}, Mm.Buffers.at(cs, 1), W.with.same(z, 1, d), Equal.sym(Mb(), Mm.Buffers.at(cs, 1), Some{d}, ed))

def words(n: Nat, +i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +d: Mm.Buffer, +ed: {Mm.Buffers.at(cs, 1) == Some{d} : Mb()}, +k: Ks.Same(z, bs), +h: Asks(i, vs, bs), +go: Gp.Ran(i, vs, bs, ys, cs), +kn: Gp.Known(i, 5, cs)) -> Sa.Words.but(n, Nil{}, z, Gh.At(z, d), 1):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Inr{Equal.trans(Mu(), Me.Read(z, 1, Gr.U(p)), Me.Read(bs, 1, Gr.U(p)), Me.Read(Gh.At(z, d), 1, Gr.U(p)), twin(z, bs, 1, Gr.U(p), k), Equal.trans(Mu(), Me.Read(bs, 1, Gr.U(p)), Me.Read(cs, 1, Gr.U(p)), Me.Read(Gh.At(z, d), 1, Gr.U(p)), cells(i, vs, bs, ys, cs, Gr.U(p), h, go, kn),
        Equal.sym(Mu(), Me.Read(Gh.At(z, d), 1, Gr.U(p)), Me.Read(cs, 1, Gr.U(p)), Gh.same(cs, Gh.At(z, d), 1, Gr.U(p), cell(z, cs, d, ed)))))}, words(p, i, vs, bs, ys, cs, z, d, ed, k, h, go, kn))

def size(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +b: U32, +k: Ks.Same(z, bs), +go: Gp.Ran(i, vs, bs, ys, cs)) -> {W.Size(z, b) == W.Size(cs, b) : Mu()}:
  Equal.trans(Mu(), W.Size(z, b), W.Size(bs, b), W.Size(cs, b), Equal.sym(Mu(), W.Size(bs, b), W.Size(z, b), Ks.size(z, bs, b, k)), Ls.size(Gr.U(Gp.Lane(i)), vs, bs, ys, cs, b, go))

def decides(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Lp.Found(i, vs, bs)) -> {Me.Code.run(Pa.Pass(), Gr.U(Gp.Lane(i)), 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(Gp.Lane(i)), 0, 0, vs, bs) : Out()}:
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{Tuple{+en, _}, Tuple{+ha, _}}:
      Dl.nine(Gr.U(l), vs, bs, Le.room(vs, en), Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha))

def found(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Asks(i, vs, bs)) -> Lp.Found(i, vs, bs):
  match h:
    case Tuple{_, Tuple{_, f}}:
      f

def third(+z: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +a: Sc.Buffer.same(z, bs, b), +e: {Mm.Buffers.at(bs, b) == Mm.Buffers.at(cs, b) : Mb()}) -> Sc.Buffer.same(z, cs, b):
  Equal.trans(Mb(), Mm.Buffers.at(z, b), Mm.Buffers.at(bs, b), Mm.Buffers.at(cs, b), a, e)

def Ends(+two: Nat, +l: Nat, +z: Mm.Buffers, +cs: Mm.Buffers, +d: Mm.Buffer) -> Data:
  Gc.And(Went(5, two, l, Gh.At(z, d), cs), Gh.Only(z, Gh.At(z, d)))

def all.of(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +d: Mm.Buffer, +ed: {Mm.Buffers.at(cs, 1) == Some{d} : Mb()}, tw: Sv.Twin(z, bs), +h: Asks(i, vs, bs), +go: Gp.Ran(i, vs, bs, ys, cs), +kn: Gp.Known(i, 5, cs), +l1: {Me.Read(cs, 0, Bs.L17(Gp.Twos(i), Gp.Lane(i))) == Some{5} : Mu()}) -> Ends(Gp.Twos(i), Gp.Lane(i), z, cs, d):
  match tw:
    case Tuple{+k, Tuple{_, Tuple{+s2, +s3}}}:
      +n = Gr.U(Gp.Lane(i))
      +u = Gh.At(z, d)
      +e = {decides(i, vs, bs, found(i, vs, bs, h)) : {Me.Code.run(Pa.Pass(), Gr.U(Gp.Lane(i)), 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(Gp.Lane(i)), 0, 0, vs, bs) : Out()}}
      +t2 = {W.with.other(z, 1, d, 2, {==}) : Sc.Buffer.same(u, z, 2)}
      +t3 = {W.with.other(z, 1, d, 3, {==}) : Sc.Buffer.same(u, z, 3)}
      (((Equal.trans(Mu(), W.Size(u, 0), W.Size(z, 0), W.Size(cs, 0), Gh.size.same(z, u, 0, Gh.zero(z, d)), size(i, vs, bs, ys, cs, z, 0, k, go)),
          (cell(z, cs, d, ed), (third(u, z, cs, 2, t2, third(z, bs, cs, 2, s2, Ls.whole(n, vs, bs, ys, cs, 2, {==}, e, go))), third(u, z, cs, 3, t3, third(z, bs, cs, 3, s3, Ls.whole(n, vs, bs, ys, cs, 3, {==}, e, go)))))),
          (l1, (slice(Ko.Size(Gp.Twos(i)), i, vs, bs, ys, cs, z, d, k, h, go, kn), all(Sa.Long(u, 0), i, vs, bs, ys, cs, z, d, k, h, go, kn)))),
        (Gh.zero(z, d), ((Equal.trans(Mu(), W.Size(z, 1), W.Size(cs, 1), W.Size(u, 1), size(i, vs, bs, ys, cs, z, 1, k, go), Equal.sym(Mu(), W.Size(u, 1), W.Size(cs, 1), Gh.size.same(cs, u, 1, cell(z, cs, d, ed)))), words(Sa.Long(z, 1), i, vs, bs, ys, cs, z, d, ed, k, h, go, kn)), (t2, t3))))

def there(m: Mb(), +n: U32, +e: {Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), m) == Some{n} : Mu()}) -> Hp.Ex(Mm.Buffer, d => {m == Some{d} : Mb()}):
  match m e:
    case Some{+d} _:
      (d, {==})
    case None{} e:
      K.none.some(U32, Hp.Ex(Mm.Buffer, d => {None{} == Some{d} : Mb()}), n, e)

def Passed(+i: Lp.Words, +z: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffer, d => Gc.And({Mm.Buffers.at(cs, 1) == Some{d} : Mb()}, Ends(Gp.Twos(i), Gp.Lane(i), z, cs, d)))

def passed.of(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, tw: Sv.Twin(z, bs), +h: Asks(i, vs, bs), +go: Gp.Ran(i, vs, bs, ys, cs), +kn: Gp.Known(i, 5, cs), +l1: {Me.Read(cs, 0, Bs.L17(Gp.Twos(i), Gp.Lane(i))) == Some{5} : Mu()}, hd: Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(cs, 1) == Some{d} : Mb()})) -> Passed(i, z, cs):
  match hd:
    case Tuple{+d, +ed}:
      (d, (ed, all.of(i, vs, bs, ys, cs, z, d, ed, tw, h, go, kn, l1)))

def sized(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +go: Gp.Ran(i, vs, bs, ys, cs), tw: Sv.Twin(z, bs), w: Hp.Ex(U32, n => {W.Size(z, 1) == Some{n} : Mu()})) -> Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(cs, 1) == Some{d} : Mb()}):
  match tw w:
    case Tuple{+k, _} Tuple{+n, +e}:
      there(Mm.Buffers.at(cs, 1), n, Equal.trans(Mu(), W.Size(cs, 1), W.Size(z, 1), Some{n}, Equal.sym(Mu(), W.Size(z, 1), W.Size(cs, 1), size(i, vs, bs, ys, cs, z, 1, k, go)), e))

def passed(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +z: Mm.Buffers, +tw: Sv.Twin(z, bs), +h: Asks(i, vs, bs), +go: Gp.Ran(i, vs, bs, ys, cs), +kn: Gp.Known(i, 5, cs), +l1: {Me.Read(cs, 0, Bs.L17(Gp.Twos(i), Gp.Lane(i))) == Some{5} : Mu()}, w: Hp.Ex(U32, n => {W.Size(z, 1) == Some{n} : Mu()})) -> Passed(i, z, cs):
  passed.of(i, vs, bs, ys, cs, z, tw, h, go, kn, l1, sized(i, vs, bs, ys, cs, z, go, tw, w))

# the word 5
def five(i: Lp.Words, +cs: Mm.Buffers, h: Gp.Known(i, 5, cs)) -> {Me.Read(cs, 0, Sb.L17(Gp.Twos(i), Gp.Lane(i))) == Some{5} : Mu()}:
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{Tuple{+a, _}, _}:
      (%at17(two, l) : {Me.Read(cs, 0, _) == Some{5} : Mu()}; a)

def Got(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And(Gp.Ran(i, vs, bs, ys, cs), Gc.And(Gp.Vars(i, vs, ys), Passed(i, z, cs)))))

def got.of(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +z: Mm.Buffers, +tw: Sv.Twin(z, bs), +h: Asks(i, vs, bs), w: Hp.Ex(U32, n => {W.Size(z, 1) == Some{n} : Mu()}), g: Gp.Got(i, vs, bs)) -> Got(i, vs, bs, z):
  match g:
    case Tuple{+ys, Tuple{+cs, Tuple{+go, Tuple{+kn, +va}}}}:
      (ys, (cs, (go, (va, passed(i, vs, bs, ys, cs, z, tw, h, go, kn, five(i, cs, kn), w)))))

def got.at(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Asks(i, vs, bs)) -> Gp.Got(i, vs, bs):
  match h:
    case Tuple{+hv, Tuple{+gn, +fo}}:
      Gp.got(i, vs, bs, hv, gn, fo)

# LEMMA. z: the buffers of the state before the pass
def got(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +z: Mm.Buffers, +tw: Sv.Twin(z, bs), +h: Asks(i, vs, bs), w: Hp.Ex(U32, n => {W.Size(z, 1) == Some{n} : Mu()})) -> Got(i, vs, bs, z):
  got.of(i, vs, bs, z, tw, h, w, got.at(i, vs, bs, h))

# What the lane sees
# ------------------

def view.word(z: Bool, +x: U32, +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +i: Sb.At17(two, v), +h1: {Me.Read(c1, 0, Sb.L17(two, l)) == Some{x} : Mu()}, +vu: {Me.Read(v, 0, Gr.U(p)) == Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}, +e: {U32.is_eq(Gt.Lk17(two), Gr.U(p)) == z : Bool}, o: Sb.One(two, l, u, c1, U32.add(Ko.Start(l, two), Gr.U(p)))) -> {Me.Read(Sb.With(two, x, v), 0, Gr.U(p)) == Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}:
  match z o:
    case True{} _:
      +q = {No.eq.of(Gt.Lk17(two), Gr.U(p), e) : {Gt.Lk17(two) == Gr.U(p) : U32}}
      Equal.trans(Mu(), Me.Read(Sb.With(two, x, v), 0, Gr.U(p)), Some{x}, Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Sb.same.if(True{}, two, x, v, Gr.U(p), i, e), Equal.sym(Mu(), Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Some{x}, (%q : {Me.Read(c1, 0, U32.add(Ko.Start(l, two), _)) == Some{x} : Mu()}; h1)))
    case False{} Inl{+y}:
      +q = {Sb.same17(Ko.Start(l, two), Gr.U(p), Gt.Lk17(two), y) : {Gr.U(p) == Gt.Lk17(two) : U32}}
      K.ft({Me.Read(Sb.With(two, x, v), 0, Gr.U(p)) == Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}, Equal.trans(Bool, True{}, U32.is_eq(Gt.Lk17(two), Gr.U(p)), False{}, (%Equal.sym(U32, Gr.U(p), Gt.Lk17(two), q) : {True{} == U32.is_eq(Gt.Lk17(two), _) : Bool}; Equal.sym(Bool, U32.is_eq(Gt.Lk17(two), Gt.Lk17(two)), True{}, No.eq.same(Gt.Lk17(two)))), e))
    case False{} Inr{+y}:
      Equal.trans(Mu(), Me.Read(Sb.With(two, x, v), 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Sb.same.if(False{}, two, x, v, Gr.U(p), i, e), Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), vu, Equal.sym(Mu(), Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))), y)))

def view.words(n: Nat, +x: U32, +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +v: Mm.Buffers, +i: Sb.At17(two, v), +h1: {Me.Read(c1, 0, Sb.L17(two, l)) == Some{x} : Mu()}, +vu: S.View.of(u, l, two, v), +hn: Gc.Le(n, Ko.Size(two)), o: Sb.Slice(n, two, l, u, c1)) -> Sc.Words.same(n, Sb.With(two, x, v), c1, Ko.Start(l, two)):
  match n o:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+a, rest}:
      (view.word(U32.is_eq(Gt.Lk17(two), Gr.U(p)), x, two, l, u, c1, v, p, i, h1, Kb.in.view(v, u, l, two, p, K.le.lt(p, Sl.Slice.size(two), hn), vu), {==}, a), view.words(p, x, two, l, u, c1, v, i, h1, vu, K.le.trans(p, 1n+p, Ko.Size(two), K.le.succ(p, p, K.le.refl(p)), hn), rest))

def view(+x: U32, +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +v: Mm.Buffers, +s: So.Sized(two, v), +vu: S.View.of(u, l, two, v), h: Went(x, two, l, u, c1)) -> S.View.of(c1, l, two, Sb.With(two, x, v)):
  match vu h:
    case Tuple{+w, Tuple{+z, +o}} Tuple{Tuple{_, +sh}, Tuple{+h1, Tuple{+sl, _}}}:
      +i = {Sb.in17(two, v, s) : Sb.At17(two, v)}
      (view.words(Ko.Size(two), x, two, l, u, c1, v, i, h1, (w, (z, o)), K.le.refl(Ko.Size(two)), sl), (Equal.trans(Mu(), W.Size(Sb.With(two, x, v), 0), W.Size(v, 0), Some{Gr.U(Ko.Size(two))}, St.do.size(v, 0, Gt.Lk17(two), x, 0, i), z), Sv.shared.then(Sb.With(two, x, v), v, c1, Sb.shared(two, x, v, i), Sv.shared.then(v, u, c1, o, sh))))

