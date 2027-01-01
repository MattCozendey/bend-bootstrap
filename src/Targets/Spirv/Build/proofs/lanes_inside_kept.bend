# From the slice of a lane to what it has saved
# =============================================
#
# A pass in a call leads from the slice v to the slice w; the lane has saved its words behind v in u, and behind w in z (./lanes_inside_save.bend). What holds from v to w is said here from u to z: LEMMA steady (Steady of ./lanes_inside_slice.bend),
# LEMMA same (Same of ./lanes_inside_count.bend), LEMMA count (the pages), LEMMA up (the end of the memory of the first lane) and LEMMA aside.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Code/impl.bend as Cd
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as Ss
import ./lanes_state.bend as S
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_rest_word.bend as Wo
import ./lanes_steps.bend as T
import ./lanes_save_plain.bend as Sp
import ./lanes_shows_same.bend as Sh
import ./lanes_boots_act.bend as Boa
import ../../Machine/proofs/writes.bend as Wr
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_went.bend as W
import ./lanes_went_still.bend as Ws
import ./lanes_rest.bend as Re
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_parks.bend as Pk
import ./lanes_joins_slice.bend as Js
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_save_sees.bend as Sv
import ./lanes_halt_same.bend as Hs
import ./lanes_ground.bend as E
import ./lanes_goes_runs.bend as Gs
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_lens.bend as Le
import ./lanes_inside_on.bend as On
import ./lanes_inside_own.bend as Ow
import ./lanes_inside_open.bend as Op
import ./lanes_inside_rest.bend as Rs
import ./lanes_inside_same.bend as Sm
import ./lanes_inside_count.bend as Co
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_clean_code.bend as Cc
import ./lanes_start_saved.bend as Sd
import ./lanes_next_call.bend as Nc

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

def Two(+l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Gc.And(So.Sized(two, v), So.Sized(two, w)), Gc.And(S.View.of(u, l, two, So.Out(two, vs, v)), S.View.of(z, l, two, So.Out(two, ws, w))))

def Low(+vs: Vs(), +p: Nat) -> Data:
  {Ss.Not(Sp.Low(T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc())), 0, Gr.U(p)) == True{} : Bool}

# the place of a word of the slice itself
def zero(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +q: U32, e: {Me.Read(w, 0, U32.add(Ko.Start(0n, two), q)) == Me.Read(v, 0, U32.add(Ko.Start(0n, two), q)) : Mu()}) -> {Me.Read(w, 0, q) == Me.Read(v, 0, q) : Mu()}:
  %Boa.zero.add(q) : {Me.Read(w, 0, _) == Me.Read(v, 0, _) : Mu()}
  e

# a word that the save does not write
def word(+l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +sz: So.Sized(two, v), vw: S.View.of(u, l, two, So.Out(two, vs, v)), +h: Gc.Le(1n+p, 66n), b: Low(vs, p)) -> {Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  Equal.trans(Mu(), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Me.Read(So.Out(two, vs, v), 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)),
    Equal.sym(Mu(), Me.Read(So.Out(two, vs, v), 0, Gr.U(p)), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Js.view.at(l, two, u, So.Out(two, vs, v), p, Is.small(two, p, h), vw)), Cl.low(two, vs, v, p, sz, h, b))

def word.same(+l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +p: Nat, d: Two(l, two, vs, v, ws, w, u, z), +h: Gc.Le(1n+p, 66n), b: Low(vs, p), c: Low(ws, p), +e: {Me.Read(w, 0, U32.add(Ko.Start(0n, two), Gr.U(p))) == Me.Read(v, 0, U32.add(Ko.Start(0n, two), Gr.U(p))) : Mu()}) ->
    {Me.Read(z, 0, U32.add(Ko.Start(l, two), Gr.U(p))) == Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}:
  ((+sv, +sw), (+vu, +vz)) = d
  +q = Gr.U(p)
  +j = {U32.add(Ko.Start(l, two), q) : U32}
  Equal.trans(Mu(), Me.Read(z, 0, j), Me.Read(w, 0, q), Me.Read(u, 0, j), word(l, two, ws, w, z, p, sw, vz, h, c), Equal.trans(Mu(), Me.Read(w, 0, q), Me.Read(v, 0, q), Me.Read(u, 0, j), zero(two, v, w, q, e), Equal.sym(Mu(), Me.Read(u, 0, j), Me.Read(v, 0, q), word(l, two, vs, v, u, p, sv, vu, h, b))))

def names(+l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +d: Two(l, two, vs, v, ws, w, u, z), s: Is.Sames(Is.Named(), 0n, two, v, w)) -> Is.Sames(Is.Named(), l, two, u, z):
  (n0, (n1, (n2, (n3, (n4, (n5, (n6, (n7, (n8, (n9, (n10, (n11, (n12, (n13, (n14, (n15, (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, (k10, _))))))))))))))))))))))))))) = s
  (word.same(l, two, vs, v, ws, w, u, z, 17n, d, {==}, {==}, {==}, n0), (word.same(l, two, vs, v, ws, w, u, z, 19n, d, {==}, {==}, {==}, n1), (word.same(l, two, vs, v, ws, w, u, z, 21n, d, {==}, {==}, {==}, n2), (word.same(l, two, vs, v, ws, w, u, z, 23n, d, {==}, {==}, {==}, n3), (word.same(l, two, vs, v, ws, w, u, z, 25n, d, {==}, {==}, {==}, n4), (word.same(l, two, vs, v, ws, w, u, z, 27n, d, {==}, {==}, {==}, n5), (word.same(l, two, vs, v, ws, w, u, z, 29n, d, {==}, {==}, {==}, n6), (word.same(l, two, vs, v, ws, w, u, z, 30n, d, {==}, {==}, {==}, n7), (word.same(l, two, vs, v, ws, w, u, z, 31n, d, {==}, {==}, {==}, n8), (word.same(l, two, vs, v, ws, w, u, z, 41n, d, {==}, {==}, {==}, n9), (word.same(l, two, vs, v, ws, w, u, z, 42n, d, {==}, {==}, {==}, n10), (word.same(l, two, vs, v, ws, w, u, z, 43n, d, {==}, {==}, {==}, n11), (word.same(l, two, vs, v, ws, w, u, z, 44n, d, {==}, {==}, {==}, n12), (word.same(l, two, vs, v, ws, w, u, z, 45n, d, {==}, {==}, {==}, n13), (word.same(l, two, vs, v, ws, w, u, z, 51n, d, {==}, {==}, {==}, n14), (word.same(l, two, vs, v, ws, w, u, z, 55n, d, {==}, {==}, {==}, n15), (word.same(l, two, vs, v, ws, w, u, z, 57n, d, {==}, {==}, {==}, k0), (word.same(l, two, vs, v, ws, w, u, z, 64n, d, {==}, {==}, {==}, k1), (word.same(l, two, vs, v, ws, w, u, z, 65n, d, {==}, {==}, {==}, k2), (word.same(l, two, vs, v, ws, w, u, z, 32n, d, {==}, {==}, {==}, k3), (word.same(l, two, vs, v, ws, w, u, z, 33n, d, {==}, {==}, {==}, k4), (word.same(l, two, vs, v, ws, w, u, z, 34n, d, {==}, {==}, {==}, k5), (word.same(l, two, vs, v, ws, w, u, z, 35n, d, {==}, {==}, {==}, k6), (word.same(l, two, vs, v, ws, w, u, z, 36n, d, {==}, {==}, {==}, k7), (word.same(l, two, vs, v, ws, w, u, z, 37n, d, {==}, {==}, {==}, k8), (word.same(l, two, vs, v, ws, w, u, z, 38n, d, {==}, {==}, {==}, k9), (word.same(l, two, vs, v, ws, w, u, z, 39n, d, {==}, {==}, {==}, k10), Unit{})))))))))))))))))))))))))))

# Steady
# ------

# what the turn leaves, with the words of the save
def Firm(l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Is.Steady(0n, two, So.Out(two, vs, v), So.Out(two, ws, w))
    case 1n+_:
      Is.Sames(Is.Named(), 0n, two, v, w)

# the links that the task reads are the same
def firm(l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, c: Ah.Calm(l, two, v, w), ls: Sm.Ls(two, So.Out(two, vs, v), So.Out(two, ws, w))) -> Firm(l, two, vs, v, ws, w):
  match l c ls:
    case 0n _ +ls:
      +a = So.Out(two, vs, v)
      +b = So.Out(two, ws, w)
      Inr{((Sh.at(Sm.Links(), 20, two, a, b, ls, {==}), Sh.at(Sm.Links(), 21, two, a, b, ls, {==})), (Sh.at(Sm.Links(), 44, two, a, b, ls, {==}), Sh.at(Sm.Links(), 45, two, a, b, ls, {==})))}
    case 1n+_ c _:
      c

def up.link(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +i: U32, +h: {Nat.is_lt(U32.to_nat(i), 128n) == True{} : Bool}, a: S.View.of(u, 0n, two, v), b: S.View.of(z, 0n, two, w), e: Is.Link.same(two, v, w, i)) -> Is.Link.same(two, u, z, i):
  Equal.trans(Mu(), S.Link(z, two, i), S.Link(w, two, i), S.Link(u, two, i), Equal.sym(Mu(), S.Link(w, two, i), S.Link(z, two, i), Gs.seen(w, z, two, i, h, b)), Equal.trans(Mu(), S.Link(w, two, i), S.Link(v, two, i), S.Link(u, two, i), e, Gs.seen(v, u, two, i, h, a)))

def steady.zero(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +a: S.View.of(u, 0n, two, v), +b: S.View.of(z, 0n, two, w), s: Is.Steady(0n, two, v, w)) -> Is.Steady(0n, two, u, z):
  match s:
    case Inl{Tuple{+m, Tuple{+e, +n}}}:
      Inl{(m, (Equal.trans(Mu(), S.Link(u, two, G.At.mode()), S.Link(v, two, G.At.mode()), Some{m}, Equal.sym(Mu(), S.Link(v, two, G.At.mode()), S.Link(u, two, G.At.mode()), Gs.seen(v, u, two, G.At.mode(), {==}, a)), e), n))}
    case Inr{Tuple{Tuple{e1, e2}, Tuple{e3, e4}}}:
      Inr{((up.link(two, v, w, u, z, 20, {==}, a, b, e1), up.link(two, v, w, u, z, 21, {==}, a, b, e2)), (up.link(two, v, w, u, z, 44, {==}, a, b, e3), up.link(two, v, w, u, z, 45, {==}, a, b, e4)))}

# LEMMA
def steady(l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +d: Two(l, two, vs, v, ws, w, u, z), f: Firm(l, two, vs, v, ws, w)) -> Is.Steady(l, two, u, z):
  match l d f:
    case 0n Tuple{_, Tuple{+a, +b}} f:
      steady.zero(two, So.Out(two, vs, v), So.Out(two, ws, w), u, z, a, b, f)
    case 1n++i +d f:
      names(1n+i, two, vs, v, ws, w, u, z, d, f)

# Same
# ----

def Pages.word(l: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      {Me.Read(w, 0, G.Pages.all()) == Me.Read(v, 0, G.Pages.all()) : Mu()}
    case 1n+_:
      Unit

def word.low(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +vs: Vs(), +p: Nat, +sz: So.Sized(two, v), +vw: S.View.of(u, 0n, two, So.Out(two, vs, v)), +h: Gc.Le(1n+p, 66n), b: Low(vs, p)) -> {Me.Read(u, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  %Boa.zero.add(Gr.U(p)) : {Me.Read(u, 0, _) == Me.Read(v, 0, Gr.U(p)) : Mu()}
  word(0n, two, vs, v, u, p, sz, vw, h, b)

def pages(l: Nat, +g: N.Prog, +cs: S.Cells, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, k: Le.Wrote(g, l, cs, u, z), d: Two(l, N.Prog.two(g), vs, v, ws, w, u, z), e: Pages.word(l, v, w)) -> {Me.Read(u, 0, Gr.U(34n)) == Me.Read(z, 0, Gr.U(34n)) : Mu()}:
  match l k d e:
    case 0n _ Tuple{Tuple{+sv, +sw}, Tuple{+vu, +vz}} e:
      +two = N.Prog.two(g)
      Equal.trans(Mu(), Me.Read(u, 0, 34), Me.Read(v, 0, 34), Me.Read(z, 0, 34), word.low(two, v, u, vs, 34n, sv, vu, {==}, {==}),
        Equal.trans(Mu(), Me.Read(v, 0, 34), Me.Read(w, 0, 34), Me.Read(z, 0, 34), Equal.sym(Mu(), Me.Read(w, 0, 34), Me.Read(v, 0, 34), e), Equal.sym(Mu(), Me.Read(z, 0, 34), Me.Read(w, 0, 34), word.low(two, w, z, ws, 34n, sw, vz, {==}, {==}))))
    case 1n++i Tuple{Tuple{_, +ro}, Tuple{+kp, _}} _ _:
      Qu.word(g, 1n+i, Nil{}, Nil{}, Nil{}, cs, u, z, 34n, Unit{}, ro, {==}, Is.small(N.Prog.two(g), 34n, {==}), kp)

def keep(l: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +z: Mm.Buffers, +q: Nat, +hq: Gc.Le(1n+q, 128n), +hi: Gc.Le(1n+U32.to_nat(Gr.U(q)), 128n), +n: Is.No(Zo.Zones.have(Wo.Rel(), Wo.At0(Gr.U(q)))), k: Le.Wrote(g, l, cs, u, z)) -> Ws.Keeps(N.Prog.two(g), u, z, Gr.U(q)):
  match l k:
    case 0n +k:
      Equal.sym(Mu(), S.Link(z, N.Prog.two(g), Gr.U(q)), S.Link(u, N.Prog.two(g), Gr.U(q)), On.first(g, cs, u, z, Gr.U(q), hi, n, k))
    case 1n++i Tuple{Tuple{_, +ro}, Tuple{+kp, _}}:
      Qu.link(g, 1n+i, Nil{}, Nil{}, Nil{}, cs, u, z, q, Unit{}, ro, {==}, hq, kp)

def size(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +z: Mm.Buffers, +c: U32, +n: {Sc.Buffer.is_known(c) == True{} : Bool}, k: Le.Wrote(g, l, cs, u, z)) -> {Wr.Size(u, c) == Wr.Size(z, c) : Mu()}:
  (_, (kp, _)) = k
  Qu.sizes(Is.Zones(g, l, cs), u, z, c, kp, n)

# LEMMA
def same(+l: Nat, +g: N.Prog, +cs: S.Cells, +a: S.All, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +k: Le.Wrote(g, l, cs, u, z), +d: Two(l, N.Prog.two(g), vs, v, ws, w, u, z), e: Pages.word(l, v, w), t: {W.Lost(a, u) == W.Lost(a, z) : W.Nats()}) -> Co.Same(N.Prog.two(g), a, u, z):
  (((size(g, l, cs, u, z, 1, {==}, k)), (size(g, l, cs, u, z, 2, {==}, k), (pages(l, g, cs, vs, v, ws, w, u, z, k, d, e), t))),
    ((keep(l, g, cs, u, z, 49n, {==}, {==}, {==}, k), (keep(l, g, cs, u, z, 100n, {==}, {==}, {==}, k), keep(l, g, cs, u, z, 57n, {==}, {==}, {==}, k))),
      (keep(l, g, cs, u, z, 127n, {==}, {==}, {==}, k), (keep(l, g, cs, u, z, 121n, {==}, {==}, {==}, k), (keep(l, g, cs, u, z, 124n, {==}, {==}, {==}, k), keep(l, g, cs, u, z, 89n, {==}, {==}, {==}, k))))))

# The first lane
# --------------

# LEMMA
def count(l: Nat, +u: Mm.Buffers, +z: Mm.Buffers, +e1: {Wr.Size(u, 1) == Wr.Size(z, 1) : Mu()}, +e2: {Me.Read(u, 0, Gr.U(34n)) == Me.Read(z, 0, Gr.U(34n)) : Mu()}, h: N.Counted(u)) -> Op.Count(l, u, z):
  match l h:
    case 0n Tuple{+p, Tuple{+n, Tuple{a, Tuple{b, c}}}}:
      ((p, (n, (Equal.trans(Mu(), Me.Read(z, 0, 34), Me.Read(u, 0, 34), Some{p}, Equal.sym(Mu(), Me.Read(u, 0, 34), Me.Read(z, 0, 34), e2), a), (Equal.trans(Mu(), Wr.Size(z, 1), Wr.Size(u, 1), Some{n}, Equal.sym(Mu(), Wr.Size(u, 1), Wr.Size(z, 1), e1), b), c)))), Equal.sym(Mu(), Me.Read(u, 0, 34), Me.Read(z, 0, 34), e2))
    case 1n+_ _:
      Unit{}

def adr(+u: Mm.Buffers, +v: Mm.Buffers, +e: Nat, +a: {Me.Read(u, 0, Gr.U(28n)) == Me.Read(v, 0, Gr.U(28n)) : Mu()}, +b: {Me.Read(u, 0, Gr.U(29n)) == Me.Read(v, 0, Gr.U(29n)) : Mu()}, h: Cc.Adr(v, 14n, e)) -> Cc.Adr(u, 14n, e):
  (x, y) = h
  (Equal.trans(Mu(), Me.Read(u, 0, 28), Me.Read(v, 0, 28), Some{Cd.Low8(e)}, a, x), Equal.trans(Mu(), Me.Read(u, 0, 29), Me.Read(v, 0, 29), Some{0}, b, y))

def ends.out(+w: Mm.Buffers, +z: Mm.Buffers, +e: Nat, +a: {Me.Read(z, 0, Gr.U(28n)) == Me.Read(w, 0, Gr.U(28n)) : Mu()}, +b: {Me.Read(z, 0, Gr.U(29n)) == Me.Read(w, 0, Gr.U(29n)) : Mu()}, h: Hp.Ex(Nat, f => Gc.And(Cc.Adr(w, 14n, f), Gc.And(Cc.Low(f), Gc.Le(e, f))))) -> Hp.Ex(Nat, f => Gc.And(Cc.Adr(z, 14n, f), Gc.And(Cc.Low(f), Gc.Le(e, f)))):
  (+f, (x, y)) = h
  (f, (adr(z, w, f, a, b, x), y))

def ends(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +a1: {Me.Read(v, 0, Gr.U(28n)) == Me.Read(u, 0, Gr.U(28n)) : Mu()}, +a2: {Me.Read(v, 0, Gr.U(29n)) == Me.Read(u, 0, Gr.U(29n)) : Mu()}, +b1: {Me.Read(z, 0, Gr.U(28n)) == Me.Read(w, 0, Gr.U(28n)) : Mu()}, +b2: {Me.Read(z, 0, Gr.U(29n)) == Me.Read(w, 0, Gr.U(29n)) : Mu()}, up: E.Ends.up(v, w)) -> E.Ends.up(u, z):
  +e => h => i => ends.out(w, z, e, b1, b2, up(e)(adr(v, u, e, a1, a2, h))(i))

# LEMMA
def up(l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, d: Two(l, two, vs, v, ws, w, u, z), e: On.Up(l, v, w)) -> On.Up(l, u, z):
  match l d e:
    case 0n Tuple{Tuple{+sv, +sw}, Tuple{+vu, +vz}} e:
      ends(v, w, u, z, Equal.sym(Mu(), Me.Read(u, 0, 28), Me.Read(v, 0, 28), word.low(two, v, u, vs, 28n, sv, vu, {==}, {==})), Equal.sym(Mu(), Me.Read(u, 0, 29), Me.Read(v, 0, 29), word.low(two, v, u, vs, 29n, sv, vu, {==}, {==})),
        word.low(two, w, z, ws, 28n, sw, vz, {==}, {==}), word.low(two, w, z, ws, 29n, sw, vz, {==}, {==}), e)
    case 1n+_ _ _:
      Unit{}

# the buffer of the arrays, and that of the cells
def buffers(+l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +u: Mm.Buffers, se: Nc.Sees(two, v, So.Out(two, vs, v)), vw: S.View.of(u, l, two, So.Out(two, vs, v))) -> Gc.And(Sc.Buffer.same(v, u, 1), Sc.Buffer.same(v, u, 2)):
  ((a, (b, _)), _) = se
  (_, (_, (c, (d, _)))) = vw
  +o = So.Out(two, vs, v)
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(o, 1), Mm.Buffers.at(u, 1), a, c), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 2), Mm.Buffers.at(o, 2), Mm.Buffers.at(u, 2), b, d))

def high(+w: Mm.Buffers, +z: Mm.Buffers, +i: U32, +e: Sc.Buffer.same(w, z, 1), h: {Me.Read(w, 1, i) == Some{0} : Mu()}) -> {Me.Read(z, 1, i) == Some{0} : Mu()}:
  Equal.trans(Mu(), Me.Read(z, 1, i), Me.Read(w, 1, i), Some{0}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)), Mm.Buffers.at(z, 1), Mm.Buffers.at(w, 1), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 1), Mm.Buffers.at(z, 1), e)), h)

def high.same(+w: Mm.Buffers, +z: Mm.Buffers, +i: U32, +e: Sc.Buffer.same(w, z, 1)) -> {Me.Read(z, 1, i) == Me.Read(w, 1, i) : Mu()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)), Mm.Buffers.at(z, 1), Mm.Buffers.at(w, 1), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 1), Mm.Buffers.at(z, 1), e))

def high.count(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +i: U32, +a: Sc.Buffer.same(v, u, 1), +b: Sc.Buffer.same(w, z, 1), h: Is.Kept.zero(v, w, i)) -> Is.Kept.zero(u, z, i):
  match h:
    case Inl{e}:
      Inl{Equal.trans(Mu(), Me.Read(z, 1, i), Me.Read(w, 1, i), Me.Read(u, 1, i), high.same(w, z, i, b), Equal.trans(Mu(), Me.Read(w, 1, i), Me.Read(v, 1, i), Me.Read(u, 1, i), e, Equal.sym(Mu(), Me.Read(u, 1, i), Me.Read(v, 1, i), high.same(v, u, i, a))))}
    case Inr{e}:
      Inr{high(w, z, i, b, e)}

def quiet(+cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +sp: Ah.Space.is(0n, cs, s), a: Gc.And(Sc.Buffer.same(v, u, 1), Sc.Buffer.same(v, u, 2)), b: Gc.And(Sc.Buffer.same(w, z, 1), Sc.Buffer.same(w, z, 2)), h: Gc.And(Is.Counts(s, v, w), Sc.Buffer.same(w, v, 2))) -> Ow.Quiet(cs, u, z):
  match a b h:
    case Tuple{+a1, a2} Tuple{+b1, b2} Tuple{Tuple{h1, h2}, e}:
      (s, (sp, ((high.count(v, w, u, z, U32.add(Ls.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1), a1, b1, h1), high.count(v, w, u, z, U32.add(Ls.At(S.Space.watch(s, 958n)), 1), a1, b1, h2)),
        Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, 2), Mm.Buffers.at(w, 2), Mm.Buffers.at(u, 2), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 2), Mm.Buffers.at(z, 2), b2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(u, 2), e, a2)))))

# LEMMA
def aside(l: Nat, own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, d: Two(l, two, vs, v, ws, w, u, z), sp: Ah.Space.is(l, cs, s), h: Ah.Aside(l, own, s, v, w)) -> Ow.Aside(l, own, cs, u, z):
  match l own d sp h:
    case 0n Some{_} Tuple{Tuple{+sv, +sw}, Tuple{+vu, +vz}} +sp h:
      quiet(cs, s, v, w, u, z, sp, buffers(0n, two, vs, v, u, Sd.sees(two, vs, v, sv), vu), buffers(0n, two, ws, w, z, Sd.sees(two, ws, w, sw), vz), h)
    case 0n None{} _ _ _:
      Unit{}
    case 1n+_ _ _ _ _:
      Unit{}
