# The frame that the lane watches, after it wrote base or many
# ============================================================
#
# As ./lanes_links_vars.bend. The phase of the last entry is read only for an offer, and there are 8 offers at the most: so it is none of the links base and many.
#
#   looks    LEMMA: Looks.by of ./lanes_lane_call.bend, where the rest of the pass is the end alone
#   slot     LEMMA: the values of the jump have the same place

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/banks_end.bend as Be
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/pass_far.bend as Pf
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_ends.bend as En
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_links_sim.bend as R
import ./lanes_links_tasks.bend as Tt
import ./lanes_links_vars.bend as Tv

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# The phase
# ---------

def Alike(+n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs()) -> Data:
  Gc.Alt({Lv.Eval(Tw.Phase(), n, vs, ds) == Lv.Eval(Tw.Phase(), n, vs, bs) : Mu()}, {Lv.Eval(Tw.Older(), n, vs, bs) == Some{0} : Mu()})

def last.no(e: Nat, h: Gc.Le(e, 8n)) -> {R.Is.link(En.Last(e)) == False{} : Bool}:
  match e:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n+(+p):
      K.ff({R.Is.link(En.Last(9n+p)) == False{} : Bool}, h)

def over(e: Nat, h: {Nat.is_le(e, 8n) == False{} : Bool}) -> {Nat.is_lt(8n, e) == True{} : Bool}:
  match e:
    case 0n:
      K.ft({Nat.is_lt(8n, 0n) == True{} : Bool}, h)
    case 1n:
      K.ft({Nat.is_lt(8n, 1n) == True{} : Bool}, h)
    case 2n:
      K.ft({Nat.is_lt(8n, 2n) == True{} : Bool}, h)
    case 3n:
      K.ft({Nat.is_lt(8n, 3n) == True{} : Bool}, h)
    case 4n:
      K.ft({Nat.is_lt(8n, 4n) == True{} : Bool}, h)
    case 5n:
      K.ft({Nat.is_lt(8n, 5n) == True{} : Bool}, h)
    case 6n:
      K.ft({Nat.is_lt(8n, 6n) == True{} : Bool}, h)
    case 7n:
      K.ft({Nat.is_lt(8n, 7n) == True{} : Bool}, h)
    case 8n:
      K.ft({Nat.is_lt(8n, 8n) == True{} : Bool}, h)
    case 9n+_:
      {==}

def phase.if(q: Bool, +l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +e: Nat, +f: Nat, +he: Tw.Is(vs, G.Ent(), Gr.U(e)), +le: Gc.Le(e, 24n), +hf: Tw.Is(vs, G.Fc(), Gr.U(f)), +lf: Gc.Le(f, 8n), +mv: Tt.Moved(two, l, bs, ds), p: En.Placed(l, two, b, vs), +h: {Nat.is_le(e, 8n) == q : Bool}) -> Alike(Gr.U(l), vs, bs, ds):
  match q p:
    case True{} Tuple{+hb, Tuple{+hr, _}}:
      Inl{En.phase.same(l, two, e, vs, bs, ds, hb, hr, he, Tv.own(l, two, bs, ds, En.Last(e), En.last.low(e, le), last.no(e, h), mv))}
    case False{} _:
      +ne = {Pp.other.word(e, f, Nu.fits.le(Nm.n32(), e, 24n, le, {==}), Nu.fits.le(Nm.n32(), f, 8n, lf, {==}), Be.ne.less(f, e, K.le.trans(1n+f, 9n, e, lf, K.lt.le(8n, e, over(e, h))))) : {U32.is_eq(Gr.U(e), Gr.U(f)) == False{} : Bool}}
      Inr{(%ne : {Lv.Eval(Tw.Older(), Gr.U(l), vs, bs) == Some{Me.Bit(_)} : Mu()}; Tw.older.is(Gr.U(l), vs, bs, Gr.U(e), Gr.U(f), he, hf))}

# Top
# ---

def phased(+n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +q: U32, +v: {Lv.Eval(Tw.Older(), n, vs, bs) == Some{q} : Mu()}, a: Alike(n, vs, bs, ds), p: Tw.Phased(n, vs, bs, q)) -> Tw.Phased(n, vs, ds, q):
  match a p:
    case Inl{+g} +p:
      Pe.phased.move(n, vs, bs, ds, q, g, p)
    case Inr{_} Inl{x}:
      Inl{x}
    case Inr{+z} Inr{Tuple{h, _}}:
      K.ff(Tw.Phased(n, vs, ds, q), (%Tw.same(Lv.Eval(Tw.Older(), n, vs, bs), q, 0, v, z) : {U32.is_ne(_, 0) == True{} : Bool}; h))

def watched(+n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +e: U32, +gr: {Lv.Eval(Tw.Root(), n, vs, ds) == Lv.Eval(Tw.Root(), n, vs, bs) : Mu()}, +g: Alike(n, vs, bs, ds), p: Tw.Watched(n, vs, bs, e)) -> Tw.Watched(n, vs, ds, e):
  match p:
    case Inl{a}:
      Inl{a}
    case Inr{(h, (f, (+q, (+v, r))))}:
      Inr{(h, (Pe.fix.move(G.Watch(), Tw.Root(), n, vs, bs, ds, gr, f), (q, (v, phased(n, vs, bs, ds, q, v, g, r)))))}

def topped(+n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +e1: {Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +g: {Lv.Eval(Tw.First(), n, vs, ds) == Lv.Eval(Tw.First(), n, vs, bs) : Mu()}, +gp: Alike(n, vs, bs, ds), h: Tw.Topped(n, vs, bs)) -> Tw.Topped(n, vs, ds):
  match h:
    case (+e, (he, ((+t, (ht, (h1, (+k, (hk, h2))))), (f, w)))):
      (e, (he, ((t, (Equal.trans(Mu(), Lv.Eval(Tw.First(), n, vs, ds), Lv.Eval(Tw.First(), n, vs, bs), Some{t}, g, ht), (Lv.held.move(bs, ds, 1, U32.sub(t, 1920), e, e1, h1), (k, (hk, Lv.held.move(bs, ds, 1, U32.sub(t, 2), k, e1, h2)))))), (f, watched(n, vs, bs, ds, e, Pe.root.move(n, vs, bs, ds, e1, g), gp, w)))))

# The phase as Knows wants it
# ---------------------------

def none(q: Bool, +m: U32) -> {Me.Pick(U32.and(Me.Bit(q), 0), m, 0) == 0 : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def late.zero(+n: U32, +vs: Vs(), +bs: Bs(), +e: U32, +he: Tw.Is(vs, G.Ent(), e), +z: {Lv.Eval(Tw.Older(), n, vs, bs) == Some{0} : Mu()}, x: Hp.Ex(U32, x => {Lv.Eval(Tw.Phase(), n, vs, bs) == Some{x} : Mu()})) -> {Lv.Eval(Tw.Last.phase(), n, vs, bs) == Some{0} : Mu()}:
  match x:
    case (+m, +hm):
      Equal.trans(Mu(), Lv.Eval(Tw.Last.phase(), n, vs, bs), Some{Me.Pick(U32.and(Me.Bit(U32.is_ne(e, 0)), 0), m, 0)}, Some{0}, Tw.last.eval(n, vs, bs, e, 0, m, he, z, hm), Equal.cong(U32, Mu(), y => Some{y}, Me.Pick(U32.and(Me.Bit(U32.is_ne(e, 0)), 0), m, 0), 0, none(U32.is_ne(e, 0), m)))

def phase.eval(+n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +e: U32, +he: Tw.Is(vs, G.Ent(), e), +x: Hp.Ex(U32, x => {Lv.Eval(Tw.Phase(), n, vs, bs) == Some{x} : Mu()}), +y: Hp.Ex(U32, x => {Lv.Eval(Tw.Phase(), n, vs, ds) == Some{x} : Mu()}), a: Alike(n, vs, bs, ds)) -> {Lv.Eval(Tw.Last.phase(), n, vs, ds) == Lv.Eval(Tw.Last.phase(), n, vs, bs) : Mu()}:
  match a:
    case Inl{g}:
      Equal.cong(Mu(), Mu(), m => En.Mixed(Lv.Eval(Tw.Last.ask(), n, vs, bs), m), Lv.Eval(Tw.Phase(), n, vs, ds), Lv.Eval(Tw.Phase(), n, vs, bs), g)
    case Inr{+z}:
      Equal.trans(Mu(), Lv.Eval(Tw.Last.phase(), n, vs, ds), Some{0}, Lv.Eval(Tw.Last.phase(), n, vs, bs), late.zero(n, vs, ds, e, he, z, y), Equal.sym(Mu(), Lv.Eval(Tw.Last.phase(), n, vs, bs), Some{0}, late.zero(n, vs, bs, e, he, z, x)))

def base.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), p: En.Placed(l, two, b, vs)) -> Tw.Is(vs, G.Base(), Gr.U(En.At(l, two))):
  match p:
    case (h, _):
      h

# The looks
# ---------

# c: what came behind it before, and comes no more
def looks.of(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +rm: Le.Room(vs), +e: {L.Does(c, n, Me.St{vs, bs}) == L.Does(Lc.Quiet.code(), n, Me.St{vs, ds}) : Maybe<&2, Me.St>}, +e1: {Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +g: {Lv.Eval(Tw.First(), n, vs, ds) == Lv.Eval(Tw.First(), n, vs, bs) : Mu()}, +gp: Alike(n, vs, bs, ds), +gl: {Lv.Eval(Tw.Last.phase(), n, vs, ds) == Lv.Eval(Tw.Last.phase(), n, vs, bs) : Mu()},
  h: Gc.Alt(L.Stays(G.Top(), n, Me.St{vs, bs}), Gc.And(Lc.Since.then(c, n, Me.St{vs, bs}), L.Stays(L.Phase.code(), n, Me.St{vs, bs})))) -> Gc.Alt(L.Stays(G.Top(), n, Me.St{vs, ds}), Gc.And(Lc.Since.then(Lc.Quiet.code(), n, Me.St{vs, ds}), L.Stays(L.Phase.code(), n, Me.St{vs, ds}))):
  match h:
    case Inl{t}:
      Inl{Tw.back(n, vs, ds, topped(n, vs, bs, ds, e1, g, gp, Tw.facts(n, vs, bs, vs, bs, rm, t)))}
    case Inr{((+j, (+y, (+x, (p, (t, (r, (s, f))))))), q)}:
      Inr{((j, (y, (x, (p, (t, (Equal.trans(Maybe<&2, Me.St>, L.Run(Pa.Pass(), n, x), L.Does(c, n, Me.St{vs, bs}), L.Does(Lc.Quiet.code(), n, Me.St{vs, ds}), r, e), (s, f))))))), Pf.row(G.Group.slice(L.Phase.code()), n, vs, bs, ds, rm, {==}, (gl, Unit{}), q))}

# the offers are 8 at the most, where the pass looks at no top any more
def Bound(+vs: Vs()) -> Data:
  Gc.Alt(Tw.Is(vs, G.Again(), 1), Hp.Ex(Nat, f => Gc.And(Tw.Is(vs, G.Fc(), Gr.U(f)), Gc.Le(f, 8n))))

def looks.at(+c: Sh.Code, +l: Nat, +two: Nat, +b: Nat, +e: Nat, +f: Nat, +x: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +sm: Sw.Small(two), +rm: Le.Room(vs), +he: Tw.Is(vs, G.Ent(), Gr.U(e)), +le: Gc.Le(e, 24n), +hf: Tw.Is(vs, G.Fc(), Gr.U(f)), +lf: Gc.Le(f, 8n), +p: En.Placed(l, two, b, vs), +mv: Tt.Moved(two, l, bs, ds), +kb: N.Lane.link(bs, two, l, 47, x), +kd: N.Lane.link(ds, two, l, 47, x), +e1: {Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>},
  +ed: {L.Does(c, Gr.U(l), Me.St{vs, bs}) == L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, ds}) : Maybe<&2, Me.St>}, h: Gc.Alt(L.Stays(G.Top(), Gr.U(l), Me.St{vs, bs}), Gc.And(Lc.Since.then(c, Gr.U(l), Me.St{vs, bs}), L.Stays(L.Phase.code(), Gr.U(l), Me.St{vs, bs})))) ->
  Gc.Alt(L.Stays(G.Top(), Gr.U(l), Me.St{vs, ds}), Gc.And(Lc.Since.then(Lc.Quiet.code(), Gr.U(l), Me.St{vs, ds}), L.Stays(L.Phase.code(), Gr.U(l), Me.St{vs, ds}))):
  +a = {phase.if(Nat.is_le(e, 8n), l, two, b, vs, bs, ds, e, f, he, le, hf, lf, mv, p, {==}) : Alike(Gr.U(l), vs, bs, ds)}
  looks.of(c, Gr.U(l), vs, bs, ds, rm, ed, e1, En.first.same(l, two, vs, bs, ds, base.of(l, two, b, vs, p), Tv.machine(l, two, bs, ds, 54n, {==}, mv)), a,
    phase.eval(Gr.U(l), vs, bs, ds, Gr.U(e), he, En.phase.there(l, two, b, e, vs, bs, 47, x, sm, le, he, p, kb), En.phase.there(l, two, b, e, vs, ds, 47, x, sm, le, he, p, kd), a), h)

# LEMMA
def looks(+c: Sh.Code, +l: Nat, +two: Nat, +b: Nat, +e: Nat, +x: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +sm: Sw.Small(two), +rm: Le.Room(vs), +he: Tw.Is(vs, G.Ent(), Gr.U(e)), +le: Gc.Le(e, 24n), f8: Bound(vs), +p: En.Placed(l, two, b, vs), +mv: Tt.Moved(two, l, bs, ds), +kb: N.Lane.link(bs, two, l, 47, x), +kd: N.Lane.link(ds, two, l, 47, x), +e1: {Mm.Buffers.at(ds, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>},
  +ed: {L.Does(c, Gr.U(l), Me.St{vs, bs}) == L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, ds}) : Maybe<&2, Me.St>}, h: Lc.Looks.by(c, Gr.U(l), Me.St{vs, bs})) -> Lc.Looks.by(Lc.Quiet.code(), Gr.U(l), Me.St{vs, ds}):
  match f8 h:
    case _ Inl{a}:
      Inl{a}
    case Inl{+a1} Inr{Tuple{+a0, _}}:
      K.ff(Lc.Looks.by(Lc.Quiet.code(), Gr.U(l), Me.St{vs, ds}), (%Tw.same(Me.At(U32, vs, G.Again(), 0), 1, 0, a1, a0) : {U32.is_ne(_, 0) == True{} : Bool}; {==}))
    case Inr{Tuple{+f, Tuple{+hf, +lf}}} Inr{Tuple{a0, a}}:
      Inr{(a0, looks.at(c, l, two, b, e, f, x, vs, bs, ds, sm, rm, he, le, hf, lf, p, mv, kb, kd, e1, ed, a))}

# LEMMA
def slot(+two: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +e: {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, h: Lc.Slot(two, Me.St{vs, bs})) -> Lc.Slot(two, Me.St{vs, ds}):
  match h:
    case (jd, (a, (b, (i, (v, (k, (lo, (m, (+f, (p, (n, (y, (x1, ((r, x2), x3)))))))))))))):
      (jd, (a, (b, (i, (v, (k, (lo, (m, (f, (p, (n, (y, (x1, ((Equal.trans(Mu(), Me.Read(ds, 3, f), Me.Read(bs, 3, f), Some{n}, Pe.buf.read(bs, ds, 3, f, e), r), x2), x3))))))))))))))
