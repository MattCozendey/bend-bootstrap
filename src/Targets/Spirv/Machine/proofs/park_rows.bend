# The first lane parks its place: the entries
# ===========================================
#
# The 16 words of the entries, from M(64) on, and the 16 words of their frames, from Root(0) on, go to the parked place behind the words of the two frames, or come back. LEMMA: rows.
# b: where the memory of the lane starts, in words of 64 bits (Reg.base); r: the first word of the frames of the entries.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_turn.bend as Tu
import ./park_twin.bend as Tw

def Vals() -> Data:
  List<&2, U32>

# Places
# ------

# the words of the parked place behind the two frames
def Note1(+two: Nat, +a: Nat) -> Nat:
  Nat.add(Pw.Note0(a), Ps.Two(two))

def Ent0(+two: Nat) -> Nat:
  Nat.add(Sl.Slice.links(two), 64n)

# the entries, and their frames
def Ents(out: Bool, +two: Nat, +a: Nat) -> Tw.Track:
  match out:
    case True{}:
      Tw.Track{0, Ent0(two), 1, Note1(two, a)}
    case False{}:
      Tw.Track{1, Note1(two, a), 0, Ent0(two)}

def Roots(out: Bool, +two: Nat, +a: Nat, +r: Nat) -> Tw.Track:
  match out:
    case True{}:
      Tw.Track{1, r, 1, Nat.add(Note1(two, a), 16n)}
    case False{}:
      Tw.Track{1, Nat.add(Note1(two, a), 16n), 1, r}

# what the addresses are made of
def Base(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat) -> Data:
  K.P2(K.P2(Ps.Held(vs, Ma.Two(), Gr.U(two)), Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))),
    K.P2({Me.Read(v, 0, Gr.U(Nat.add(Sl.Slice.links(two), 119n))) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}, {Me.Read(v, 0, Gr.U(54n)) == Some{Gr.U(Nat.mul(8n, b))} : Maybe<&2, U32>}))

def Nums(+two: Nat, +a: Nat, +b: Nat, +r: Nat) -> Data:
  K.P2(K.P2(Pc.Fits(Nat.mul(8n, a)), Pc.Fits(Nat.mul(8n, b))), K.P2({Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, Pc.Fits(Sl.Slice.size(two))))

# The addresses
# -------------

def word(+x: Sh.Exp, +n: U32, +vs: Vals(), +v: Mm.Buffers, +b: U32, +i: U32, +y: U32, h: {Me.Exp.eval(x, n, vs, v) == Some{i} : Maybe<&2, U32>}, g: {Me.Read(v, b, i) == Some{y} : Maybe<&2, U32>}) -> {Me.Exp.eval(Sh.Exp.at{b, x}, n, vs, v) == Some{y} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(x, n, vs, v), Some{i}, h) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(v, b, j)) == Some{y} : Maybe<&2, U32>}
  g

def link(+vs: Vals(), +v: Mm.Buffers, +n: U32, +two: Nat, +i: Nat, h: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))) -> {Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), n, vs, v) == Some{Gr.U(Nat.add(Sl.Slice.links(two), i))} : Maybe<&2, U32>}:
  Pw.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(Gr.U(i)), n, vs, v, Gr.U(Sl.Slice.links(two)), Gr.U(i), Gr.U(Nat.add(Sl.Slice.links(two), i)), h, {==}, Pw.sum(Sl.Slice.links(two), i))

# a word behind the frames in the parked place
def note.at(+vs: Vals(), +v: Mm.Buffers, +n: U32, +two: Nat, +a: Nat, +b: Nat, h: Base(vs, v, two, a, b), +f: Pc.Fits(Nat.mul(8n, a)), +i: Nat) -> {Me.Exp.eval(G.Park.at(Gr.U(i)), n, vs, v) == Some{Gr.U(Nat.add(Note1(two, a), i))} : Maybe<&2, U32>}:
  ((+ht, +hr), (+hp, _)) = h
  +l = Sl.Slice.links(two)
  Pw.op(Sh.Bin.add{}, Ma.Add(Ma.Shr(G.M(G.K(119)), 2), G.Park.frames()), G.K(Gr.U(i)), n, vs, v, Gr.U(Note1(two, a)), Gr.U(i), Gr.U(Nat.add(Note1(two, a), i)),
    Pw.op(Sh.Bin.add{}, Ma.Shr(G.M(G.K(119)), 2), G.Park.frames(), n, vs, v, Gr.U(Pw.Note0(a)), Gr.U(Ps.Two(two)), Gr.U(Note1(two, a)),
      Pw.op(Sh.Bin.shr{}, G.M(G.K(119)), G.K(2), n, vs, v, Gr.U(Nat.mul(8n, a)), 2, Gr.U(Pw.Note0(a)), word(Ma.Add(G.V(G.Rel()), G.K(119)), n, vs, v, 0, Gr.U(Nat.add(l, 119n)), Gr.U(Nat.mul(8n, a)), link(vs, v, n, two, 119n, hr), hp), {==}, Pw.quarter(a, f)),
      Pc.frames.eval(vs, n, v, two, ht), Pw.sum(Pw.Note0(a), Ps.Two(two))), {==}, Pw.sum(Note1(two, a), i))

# the word k behind the word j
def note.more(+vs: Vals(), +v: Mm.Buffers, +n: U32, +two: Nat, +a: Nat, +b: Nat, +h: Base(vs, v, two, a, b), +f: Pc.Fits(Nat.mul(8n, a)), +j: Nat, +k: Nat) -> {Me.Exp.eval(G.Park.at(U32.add(Gr.U(j), Gr.U(k))), n, vs, v) == Some{Gr.U(Nat.add(Nat.add(Note1(two, a), j), k))} : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(Gr.U(j), Gr.U(k)), Gr.U(Nat.add(j, k)), Gr.add.nat(j, k)) : {Me.Exp.eval(G.Park.at(_), n, vs, v) == Some{Gr.U(Nat.add(Nat.add(Note1(two, a), j), k))} : Maybe<&2, U32>}
  %Equal.sym(Nat, Nat.add(Nat.add(Note1(two, a), j), k), Nat.add(Note1(two, a), Nat.add(j, k)), K.add.assoc(Note1(two, a), j, k)) : {Me.Exp.eval(G.Park.at(Gr.U(Nat.add(j, k))), n, vs, v) == Some{Gr.U(_)} : Maybe<&2, U32>}
  note.at(vs, v, n, two, a, b, h, f, Nat.add(j, k))

def ent.at(+vs: Vals(), +v: Mm.Buffers, +n: U32, +two: Nat, +a: Nat, +b: Nat, h: Base(vs, v, two, a, b), +k: Nat) -> {Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(U32.add(64, Gr.U(k)))), n, vs, v) == Some{Gr.U(Nat.add(Ent0(two), k))} : Maybe<&2, U32>}:
  ((_, +hr), _) = h
  %Equal.sym(U32, U32.add(Gr.U(64n), Gr.U(k)), Gr.U(Nat.add(64n, k)), Gr.add.nat(64n, k)) : {Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(_)), n, vs, v) == Some{Gr.U(Nat.add(Ent0(two), k))} : Maybe<&2, U32>}
  %Equal.sym(Nat, Nat.add(Ent0(two), k), Nat.add(Sl.Slice.links(two), Nat.add(64n, k)), K.add.assoc(Sl.Slice.links(two), 64n, k)) : {Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(Gr.U(Nat.add(64n, k)))), n, vs, v) == Some{Gr.U(_)} : Maybe<&2, U32>}
  link(vs, v, n, two, Nat.add(64n, k), hr)

def root.sub(+b: Nat, +r: Nat, e: {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}) -> {Me.Bin.eval(Sh.Bin.sub{}, Gr.U(Nat.add(Pw.Note0(b), 0n)), 1918) == Some{Gr.U(r)} : Maybe<&2, U32>}:
  %Equal.sym(Nat, Nat.add(Pw.Note0(b), 0n), Pw.Note0(b), K.add.zero(Pw.Note0(b))) : {Some{U32.sub(Gr.U(_), 1918)} == Some{Gr.U(r)} : Maybe<&2, U32>}
  %Equal.sym(Nat, Pw.Note0(b), Nat.add(r, 1918n), e) : {Some{U32.sub(Gr.U(_), 1918)} == Some{Gr.U(r)} : Maybe<&2, U32>}
  %Gr.add.nat(r, 1918n) : {Some{U32.sub(_, 1918)} == Some{Gr.U(r)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.sub(U32.add(Gr.U(r), 1918), 1918), Gr.U(r), Gr.forth(Gr.U(r), 1918))

def root.at(+vs: Vals(), +v: Mm.Buffers, +n: U32, +two: Nat, +a: Nat, +b: Nat, +r: Nat, h: Base(vs, v, two, a, b), +fb: Pc.Fits(Nat.mul(8n, b)), +e: {Pw.Note0(b) == Nat.add(r, 1918n) : Nat}, +k: Nat) -> {Me.Exp.eval(Ma.Add(G.Root(G.K(0)), G.K(Gr.U(k))), n, vs, v) == Some{Gr.U(Nat.add(r, k))} : Maybe<&2, U32>}:
  (_, (_, +hb)) = h
  +s = Ma.Shr(G.Reg(G.Reg.base()), 2)
  Pw.op(Sh.Bin.add{}, G.Root(G.K(0)), G.K(Gr.U(k)), n, vs, v, Gr.U(r), Gr.U(k), Gr.U(Nat.add(r, k)),
    Pw.op(Sh.Bin.sub{}, Ma.Add(s, Ma.Shl(G.K(0), 1)), G.K(1918), n, vs, v, Gr.U(Nat.add(Pw.Note0(b), 0n)), 1918, Gr.U(r),
      Pw.op(Sh.Bin.add{}, s, Ma.Shl(G.K(0), 1), n, vs, v, Gr.U(Pw.Note0(b)), Gr.U(0n), Gr.U(Nat.add(Pw.Note0(b), 0n)),
        Pw.op(Sh.Bin.shr{}, G.Reg(G.Reg.base()), G.K(2), n, vs, v, Gr.U(Nat.mul(8n, b)), 2, Gr.U(Pw.Note0(b)), word(G.K(54), n, vs, v, 0, 54, Gr.U(Nat.mul(8n, b)), {==}, hb), {==}, Pw.quarter(b, fb)), {==}, Pw.sum(Pw.Note0(b), 0n)), {==}, root.sub(b, r, e)), {==}, Pw.sum(r, k))

# The code
# --------

def Body(out: Bool, +i: U32) -> Sh.Code:
  match out:
    case True{}:
      Ma.Put(1, G.Park.at(i), G.M(G.K(U32.add(64, i))), Ma.Put(1, G.Park.at(U32.add(16, i)), Sh.Exp.at{1, Ma.Add(G.Root(G.K(0)), G.K(i))}, Ma.End()))
    case False{}:
      G.Hold(G.K(U32.add(64, i)), Sh.Exp.at{1, G.Park.at(i)}, Ma.Put(1, Ma.Add(G.Root(G.K(0)), G.K(i)), Sh.Exp.at{1, G.Park.at(U32.add(16, i))}, Ma.End()))

def Bodies(n: Nat, +out: Bool, +i: Nat) -> Sh.Code:
  match n:
    case 0n:
      Ma.End()
    case 1n+p:
      Sh.Code.if{Sh.Exp.k{1}, Body(out, Gr.U(i)), Ma.End(), Bodies(p, out, 1n+i)}

def sixteen.out() -> {Bodies(16n, True{}, 0n) == G.Each(~(i => Ma.Put(1, G.Park.at(i), G.M(G.K(U32.add(64, i))), Ma.Put(1, G.Park.at(U32.add(16, i)), Sh.Exp.at{1, Ma.Add(G.Root(G.K(0)), G.K(i))}, Ma.End()))), 16n, 0) : Sh.Code}:
  {==}

def sixteen.in() -> {Bodies(16n, False{}, 0n) == G.Each(~(i => G.Hold(G.K(U32.add(64, i)), Sh.Exp.at{1, G.Park.at(i)}, Ma.Put(1, Ma.Add(G.Root(G.K(0)), G.K(i)), Sh.Exp.at{1, G.Park.at(U32.add(16, i))}, Ma.End()))), 16n, 0) : Sh.Code}:
  {==}

# a word goes from the place that s says to the place that d says, and then c runs
def go(+t: Tw.Track, +k: Nat, +s: Sh.Exp, +d: Sh.Exp, +c: Sh.Code, +n: U32, +vs: Vals(), +v: Mm.Buffers, +hs: {Me.Exp.eval(s, n, vs, v) == Some{Gr.U(Nat.add(Tw.From.i(t), k))} : Maybe<&2, U32>}, +hd: {Me.Exp.eval(d, n, vs, v) == Some{Gr.U(Nat.add(Tw.To.j(t), k))} : Maybe<&2, U32>}, +b: Tw.Bounds(16n, t, v), +lt: Li.Le(1n+k, 16n)) ->
  {Me.Code.run(Sh.Code.put{Tw.To.c(t), d, Sh.Exp.at{Tw.From.b(t), s}, c}, n, 0, 0, vs, v) == Me.Code.run(c, n, 0, 0, vs, Tw.Go(t, k, v)) : Maybe<&2, Me.St>}:
  +i = Gr.U(Nat.add(Tw.From.i(t), k))
  +x = Pw.Val(Me.Read(v, Tw.From.b(t), i))
  Tu.put.of(Tw.To.c(t), d, Sh.Exp.at{Tw.From.b(t), s}, c, n, vs, v, Gr.U(Nat.add(Tw.To.j(t), k)), x, hd, word(s, n, vs, v, Tw.From.b(t), i, x, hs, Pw.read.some(v, Tw.From.b(t), i, Tw.from.in(16n, t, k, v, b, lt))), Tw.to.in(16n, t, k, v, b, lt))

# the words that the addresses are made of are none of a target
def ents.off(out: Bool, +two: Nat, +a: Nat, +k: Nat) -> K.P2(Tw.Off(16n, Ents(out, two, a), k, 0, Nat.add(Sl.Slice.links(two), 119n)), Tw.Off(16n, Ents(out, two, a), k, 0, 54n)):
  match out:
    case True{}:
      (Inl{{==}}, Inl{{==}})
    case False{}:
      (Inr{Inr{Li.lin([two], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{64n}}, Li.Ex.k{16n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{119n}}, {==}, {==})}},
        Inr{Inl{Li.lin([two, k], Nil{}, Li.Ex.k{55n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{64n}}, Li.Ex.v{1n}}, {==}, {==})}})

def roots.off(out: Bool, +two: Nat, +a: Nat, +r: Nat, +k: Nat, +y: Nat) -> Tw.Off(16n, Roots(out, two, a, r), k, 0, y):
  match out:
    case True{}:
      Inl{{==}}
    case False{}:
      Inl{{==}}

def small() -> Pc.Fits(54n):
  {==}

def link.fits(+two: Nat, +f: Pc.Fits(Sl.Slice.size(two))) -> Pc.Fits(Nat.add(Sl.Slice.links(two), 119n)):
  N.fits.le(Nu.n32(), Nat.add(Sl.Slice.links(two), 119n), Sl.Slice.size(two), Pp.link.end(two), f)

# a word of the first track does not change them
def base.one(+out: Bool, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +k: Nat, h: Base(vs, v, two, a, b), +fs: Pc.Fits(Sl.Slice.size(two)), +bo: Tw.Bounds(16n, Ents(out, two, a), v), +lt: Li.Le(1n+k, 16n), o: K.P2(Tw.Off(16n, Ents(out, two, a), k, 0, Nat.add(Sl.Slice.links(two), 119n)), Tw.Off(16n, Ents(out, two, a), k, 0, 54n))) -> Base(vs, Tw.Go(Ents(out, two, a), k, v), two, a, b):
  (hv, (hp, hb)) = h
  (+o1, +o2) = o
  +t = Ents(out, two, a)
  +y = Nat.add(Sl.Slice.links(two), 119n)
  +u = Tw.Go(t, k, v)
  (hv, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)), Some{Gr.U(Nat.mul(8n, a))}, Tw.go.stays(16n, t, k, v, bo, 0, y, link.fits(two, fs), lt, o1), hp),
    Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(54n)), Me.Read(v, 0, Gr.U(54n)), Some{Gr.U(Nat.mul(8n, b))}, Tw.go.stays(16n, t, k, v, bo, 0, 54n, small(), lt, o2), hb)))

# nor one of the second
def base.two(+out: Bool, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +k: Nat, h: Base(vs, v, two, a, b), +fs: Pc.Fits(Sl.Slice.size(two)), +bo: Tw.Bounds(16n, Roots(out, two, a, r), v), +lt: Li.Le(1n+k, 16n)) -> Base(vs, Tw.Go(Roots(out, two, a, r), k, v), two, a, b):
  (hv, (hp, hb)) = h
  +t = Roots(out, two, a, r)
  +y = Nat.add(Sl.Slice.links(two), 119n)
  +u = Tw.Go(t, k, v)
  (hv, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)), Some{Gr.U(Nat.mul(8n, a))}, Tw.go.stays(16n, t, k, v, bo, 0, y, link.fits(two, fs), lt, roots.off(out, two, a, r, k, y)), hp),
    Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(54n)), Me.Read(v, 0, Gr.U(54n)), Some{Gr.U(Nat.mul(8n, b))}, Tw.go.stays(16n, t, k, v, bo, 0, 54n, small(), lt, roots.off(out, two, a, r, k, 54n)), hb)))

# the second track finds its places after the word of the first one
def Both(+out: Bool, +two: Nat, +a: Nat, +r: Nat, +v: Mm.Buffers) -> Data:
  Tw.Rooms(16n, Ents(out, two, a), Roots(out, two, a, r), v)

def second(+out: Bool, +two: Nat, +a: Nat, +r: Nat, +k: Nat, +v: Mm.Buffers, h: Both(out, two, a, r, v), +lt: Li.Le(1n+k, 16n)) -> K.P2(Tw.Bounds(16n, Ents(out, two, a), v), Tw.Bounds(16n, Roots(out, two, a, r), Tw.Go(Ents(out, two, a), k, v))):
  (+bp, +bq) = h
  (bp, Tw.bounds.go(16n, Ents(out, two, a), k, v, Roots(out, two, a, r), bq, Tw.to.in(16n, Ents(out, two, a), k, v, bp, lt)))

def body.at(out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +k: Nat, +v: Mm.Buffers, nu: Nums(two, a, b, r), h: K.P2(Tw.Bounds(16n, Ents(out, two, a), v), Tw.Bounds(16n, Roots(out, two, a, r), Tw.Go(Ents(out, two, a), k, v))), +hv: Base(vs, v, two, a, b), +hu: Base(vs, Tw.Go(Ents(out, two, a), k, v), two, a, b), +lt: Li.Le(1n+k, 16n)) ->
  {Me.Code.run(Body(out, Gr.U(k)), n, 0, 0, vs, v) == Some{Me.St{vs, Tw.Two(Ents(out, two, a), Roots(out, two, a, r), k, v)}} : Maybe<&2, Me.St>}:
  match out nu h:
    case True{} Tuple{Tuple{+fa, +fb}, Tuple{+e, _}} Tuple{+bp, +bq}:
      +p = Ents(True{}, two, a)
      +q = Roots(True{}, two, a, r)
      +u = Tw.Go(p, k, v)
      +c = Ma.Put(1, G.Park.at(U32.add(16, Gr.U(k))), Sh.Exp.at{1, Ma.Add(G.Root(G.K(0)), G.K(Gr.U(k)))}, Ma.End())
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Body(True{}, Gr.U(k)), n, 0, 0, vs, v), Me.Code.run(c, n, 0, 0, vs, u), Some{Me.St{vs, Tw.Go(q, k, u)}},
        go(p, k, Ma.Add(G.V(G.Rel()), G.K(U32.add(64, Gr.U(k)))), G.Park.at(Gr.U(k)), c, n, vs, v, ent.at(vs, v, n, two, a, b, hv, k), note.at(vs, v, n, two, a, b, hv, fa, k), bp, lt),
        go(q, k, Ma.Add(G.Root(G.K(0)), G.K(Gr.U(k))), G.Park.at(U32.add(16, Gr.U(k))), Ma.End(), n, vs, u, root.at(vs, u, n, two, a, b, r, hu, fb, e, k), note.more(vs, u, n, two, a, b, hu, fa, 16n, k), bq, lt))
    case False{} Tuple{Tuple{+fa, +fb}, Tuple{+e, _}} Tuple{+bp, +bq}:
      +p = Ents(False{}, two, a)
      +q = Roots(False{}, two, a, r)
      +u = Tw.Go(p, k, v)
      +c = Ma.Put(1, Ma.Add(G.Root(G.K(0)), G.K(Gr.U(k))), Sh.Exp.at{1, G.Park.at(U32.add(16, Gr.U(k)))}, Ma.End())
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Body(False{}, Gr.U(k)), n, 0, 0, vs, v), Me.Code.run(c, n, 0, 0, vs, u), Some{Me.St{vs, Tw.Go(q, k, u)}},
        go(p, k, G.Park.at(Gr.U(k)), Ma.Add(G.V(G.Rel()), G.K(U32.add(64, Gr.U(k)))), c, n, vs, v, note.at(vs, v, n, two, a, b, hv, fa, k), ent.at(vs, v, n, two, a, b, hv, k), bp, lt),
        go(q, k, G.Park.at(U32.add(16, Gr.U(k))), Ma.Add(G.Root(G.K(0)), G.K(Gr.U(k))), Ma.End(), n, vs, u, note.more(vs, u, n, two, a, b, hu, fa, 16n, k), root.at(vs, u, n, two, a, b, r, hu, fb, e, k), bq, lt))

def after.one(+out: Bool, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, -r: Nat, +k: Nat, nu: Nums(two, a, b, r), h: Tw.Bounds(16n, Ents(out, two, a), v), +hv: Base(vs, v, two, a, b), +lt: Li.Le(1n+k, 16n)) -> Base(vs, Tw.Go(Ents(out, two, a), k, v), two, a, b):
  (_, (_, +fs)) = nu
  base.one(out, vs, v, two, a, b, k, hv, fs, h, lt, ents.off(out, two, a, k))

def first(+out: Bool, +two: Nat, +a: Nat, -r: Nat, +v: Mm.Buffers, h: Both(out, two, a, r, v)) -> Tw.Bounds(16n, Ents(out, two, a), v):
  (bp, _) = h
  bp

def after.two(+out: Bool, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +k: Nat, nu: Nums(two, a, b, r), h: K.P2(Tw.Bounds(16n, Ents(out, two, a), v), Tw.Bounds(16n, Roots(out, two, a, r), Tw.Go(Ents(out, two, a), k, v))), +hu: Base(vs, Tw.Go(Ents(out, two, a), k, v), two, a, b), +lt: Li.Le(1n+k, 16n)) -> Base(vs, Tw.Two(Ents(out, two, a), Roots(out, two, a, r), k, v), two, a, b):
  (_, (_, +fs)) = nu
  (_, +bq) = h
  base.two(out, vs, Tw.Go(Ents(out, two, a), k, v), two, a, b, r, k, hu, fs, bq, lt)

def Copied(n: Nat, +out: Bool, +two: Nat, +a: Nat, +r: Nat, +k: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Tw.Twins(n, Ents(out, two, a), Roots(out, two, a, r), k, v)

def rows.next(+s: Nat, +out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +k: Nat, +v: Mm.Buffers, e: {Me.Code.run(Body(out, Gr.U(k)), n, 0, 0, vs, v) == Some{Me.St{vs, Tw.Two(Ents(out, two, a), Roots(out, two, a, r), k, v)}} : Maybe<&2, Me.St>},
  h: K.P2({Me.Code.run(Bodies(s, out, 1n+k), n, 0, 0, vs, Tw.Two(Ents(out, two, a), Roots(out, two, a, r), k, v)) == Some{Me.St{vs, Copied(1n+s, out, two, a, r, k, v)}} : Maybe<&2, Me.St>}, Base(vs, Copied(1n+s, out, two, a, r, k, v), two, a, b))) ->
  K.P2({Me.Code.run(Bodies(1n+s, out, k), n, 0, 0, vs, v) == Some{Me.St{vs, Copied(1n+s, out, two, a, r, k, v)}} : Maybe<&2, Me.St>}, Base(vs, Copied(1n+s, out, two, a, r, k, v), two, a, b)):
  (+g, +w) = h
  +u = Tw.Two(Ents(out, two, a), Roots(out, two, a, r), k, v)
  (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Bodies(1n+s, out, k), n, 0, 0, vs, v), Me.Code.run(Bodies(s, out, 1n+k), n, 0, 0, vs, u), Some{Me.St{vs, Copied(1n+s, out, two, a, r, k, v)}}, Le.seq(Body(out, Gr.U(k)), Bodies(s, out, 1n+k), n, vs, v, vs, u, e), g), w)

# LEMMA: the code moves the words of both tracks, and the addresses stay known
def rows(m: Nat, +out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +k: Nat, +v: Mm.Buffers, +nu: Nums(two, a, b, r), +h: Both(out, two, a, r, v), +hv: Base(vs, v, two, a, b), +le: Li.Le(Nat.add(m, k), 16n)) ->
  K.P2({Me.Code.run(Bodies(m, out, k), n, 0, 0, vs, v) == Some{Me.St{vs, Copied(m, out, two, a, r, k, v)}} : Maybe<&2, Me.St>}, Base(vs, Copied(m, out, two, a, r, k, v), two, a, b)):
  match m:
    case 0n:
      ({==}, hv)
    case 1n+(+s):
      +lt = Tw.more(s, k, 16n, le)
      +p = Ents(out, two, a)
      +q = Roots(out, two, a, r)
      +se = second(out, two, a, r, k, v, h, lt)
      +hu = after.one(out, vs, v, two, a, b, r, k, nu, first(out, two, a, r, v, h), hv, lt)
      rows.next(s, out, vs, n, two, a, b, r, k, v, body.at(out, vs, n, two, a, b, r, k, v, nu, se, hv, hu, lt), rows(s, out, vs, n, two, a, b, r, 1n+k, Tw.Two(p, q, k, v), nu, Tw.rooms.two(16n, p, q, k, v, h, lt), after.two(out, vs, v, two, a, b, r, k, nu, se, hu, lt), Tw.later(s, k, 16n, le)))
