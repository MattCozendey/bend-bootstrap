# The first lane stays in its part of the deal from a turn on
# ===========================================================
#
# From a state in which the lane works (L.Works) on, all passes of the first lane and its last code touch what is in its zones, and the loop comes to a state that the lane may save (LEMMA goes). Two facts of a single state are
# asked: what the lane sees when it takes a turn (Next.may.law), and how many entries it offers when it is done (Last.may.law).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/shader.bend as Sd
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/end_drops.bend as Ed
import ../../Machine/proofs/first_known.bend as Fk
import ../../Machine/proofs/first_zones.bend as Fz
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/idle_loops.bend as Ip
import ../../Machine/proofs/idle_symbols.bend as Is
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/lane_same.bend as Ln
import ../../Machine/proofs/lane_union.bend as Lu
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as Ls
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_state.bend as St
import ../../Machine/proofs/turn_walks.bend as Tw
import ../../Machine/proofs/turn_zones.bend as Tz
import ../../Machine/proofs/walks_begin.bend as Wb
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_boots_laps.bend as Lps
import ./lanes_boots_loop.bend as Bl
import ./lanes_boots_opened.bend as Ot
import ./lanes_boots_own.bend as Ob
import ./lanes_boots_pass.bend as Bp
import ./lanes_code_says.bend as Cy
import ./lanes_first_vars.bend as Fv
import ./lanes_inside_law.bend as Iw
import ./lanes_lane.bend as L
import ./lanes_lane_proof.bend as Lp
import ./lanes_main.bend as M
import ./lanes_near_pass.bend as Np
import ./lanes_near_walk.bend as Nw
import ./lanes_now.bend as No
import ./lanes_sizes_on.bend as Sz

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# What is asked of a state
# ------------------------

# a variable is at most 8
def Low(+vs: Vs(), +i: U32) -> Data:
  Sigma<&2, &2, U32, x => K.P2(St.Has(vs, i, x), Gc.Le(U32.to_nat(x), 8n))>

# a variable is at most 24
def Most(+vs: Vs(), +i: U32) -> Data:
  Sigma<&2, &2, U32, x => K.P2(St.Has(vs, i, x), Gc.Le(U32.to_nat(x), 24n))>

# A lane watches up to 24 entries and offers up to 8 (Entries.most and Entries of ../../Machine/group.bend). With more than 8 the last one is not offered: it has no phase, and no call beside waits for it
def Ents(+vs: Vs()) -> Data:
  K.P2(Most(vs, G.Ent()), Gc.Alt(Low(vs, G.Ent()), Gc.And(St.Has(vs, G.Phase(), 0), St.Has(vs, G.Join(), 0))))

def May(+two: Nat, +vs: Vs(), +cs: Mm.Buffers) -> Data:
  K.P2(Np.Turning(two, vs, cs), K.P2(Ents(vs), Low(vs, G.Fc())))

# LAW, open. When the first lane works, it takes a turn: what its instruction touches is in its frames and its slice. How many entries it has is in Ents, and it offers at most 8
def Next.may.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> {L.Here.l(h) == 0n : Nat} -> M.Right(L.Here.t(h)) -> Lp.In(h) -> L.Bounds(h) -> L.Works(h, x) -> L.Works(h, x) & May(L.Here.two(h), C.St.vs(x), C.St.bs(x))

# LAW (./lanes_last_may.bend). When the first lane is done, it offers at most 8 entries, or its last code takes them away
def Last.may.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> {L.Here.l(h) == 0n : Nat} -> L.Over(h, x) -> L.Over(h, x) & Gc.Alt(Low(C.St.vs(x), G.Fc()), Ed.Dropped(C.St.vs(x), C.St.bs(x)))

def May.copies(k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Next.may.law() & May.copies(p)

# Small numbers
# -------------

def low.at(n: Nat, +x: U32, +e: {x == Gr.U(n) : U32}, +le: Gc.Le(n, 8n)) -> Kn.Is(Tw.Few(), x, Nil{}):
  match n:
    case 0n:
      Inl{e}
    case 1n:
      Inr{Inl{e}}
    case 2n:
      Inr{Inr{Inl{e}}}
    case 3n:
      Inr{Inr{Inr{Inl{e}}}}
    case 4n:
      Inr{Inr{Inr{Inr{Inl{e}}}}}
    case 5n:
      Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}
    case 6n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}
    case 7n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}
    case 8n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}
    case 9n+p:
      K.ff(Kn.Is(Tw.Few(), x, Nil{}), le)

def few(+vs: Vs(), +i: U32, h: Low(vs, i)) -> Ip.At(vs, Nil{}, i, Tw.Few()):
  match h:
    case Tuple{+x, Tuple{+e, +le}}:
      (x, (e, low.at(U32.to_nat(x), x, Equal.sym(U32, Gr.U(U32.to_nat(x)), x, Pc.u.to(x)), le)))

def most.at(n: Nat, +x: U32, +e: {x == Gr.U(n) : U32}, +le: Gc.Le(n, 24n)) -> Kn.Is(Tz.Most(), x, Nil{}):
  match n:
    case 0n:
      Inl{e}
    case 1n:
      Inr{Inl{e}}
    case 2n:
      Inr{Inr{Inl{e}}}
    case 3n:
      Inr{Inr{Inr{Inl{e}}}}
    case 4n:
      Inr{Inr{Inr{Inr{Inl{e}}}}}
    case 5n:
      Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}
    case 6n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}
    case 7n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}
    case 8n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}
    case 9n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}
    case 10n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}
    case 11n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}
    case 12n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}
    case 13n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}
    case 14n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}
    case 15n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}}
    case 16n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}}}
    case 17n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}}}}
    case 18n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}}}}}
    case 19n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}}}}}}
    case 20n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}}}}}}}
    case 21n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}}}}}}}}
    case 22n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}}}}}}}}}
    case 23n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}}}}}}}}}}
    case 24n:
      Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{e}}}}}}}}}}}}}}}}}}}}}}}}}
    case 25n+p:
      K.ff(Kn.Is(Tz.Most(), x, Nil{}), le)

def most(+vs: Vs(), h: Most(vs, G.Ent())) -> Ip.At(vs, Nil{}, G.Ent(), Tz.Most()):
  match h:
    case Tuple{+x, Tuple{+e, +le}}:
      (x, (e, most.at(U32.to_nat(x), x, Equal.sym(U32, Gr.U(U32.to_nat(x)), x, Pc.u.to(x)), le)))

def ents(+vs: Vs(), h: Ents(vs)) -> St.Ents(vs):
  match h:
    case Tuple{_, Inl{+l}}:
      Inl{few(vs, G.Ent(), l)}
    case Tuple{+m, Inr{Tuple{+p, +j}}}:
      Inr{(most(vs, m), (p, j))}

# What the lane knows at the start
# --------------------------------

def same.bit(b: Bool) -> {No.Other(Me.Bit(Bool.not(b))) == Fk.Bit(b) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def fixed(+vs: Vs(), +bs: Mm.Buffers, +two: Nat, +r: Ls.Room(vs), +t: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}, h: Cy.Says(L.Fixed.code(), 0, vs, bs)) -> St.Has(vs, G.On(), 1):
  match h:
    case (_, (_, (_, (_, (_, (+e, _)))))):
      Fv.value(G.On(), G.K(1), 0, Nil{}, vs, bs, 1, r, {==}, Unit{}, {==}, e)

def own.at(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +on: St.Has(vs, G.On(), 1), +bk: St.Has(vs, G.Bank(), Fk.Bit(b)), +w: St.Has(vs, G.Vars(), Fz.W(k)), h: Ls.Has.all(Fv.Own(two), vs)) -> Nw.Own(b, two, k, vs):
  match h:
    case (+me, (+ba, (+tw, (+re, _)))):
      (on, (ba, (me, (bk, (re, (tw, w))))))

def rest(+vs: Vs(), +n: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}) -> Ln.Fits(vs):
  (Sd.Zeros(Nat.sub(Nat.add(U32.to_nat(G.Vars()), 2n), 28n)), Equal.trans(Vs(), Gt.Shape(vs), Sd.Zeros(Nat.add(U32.to_nat(G.Vars()), 2n)), List.append(&2, U32, Gt.First(), Sd.Zeros(Nat.sub(Nat.add(U32.to_nat(G.Vars()), 2n), 28n))), Bl.full.of(Nat.add(U32.to_nat(G.Vars()), 2n), vs, n), {==}))

def start(+h: L.Here, +b: Bool, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, +hn: {L.Here.n(h) == 0 : U32}, +hb: {No.Other(L.Turn.r(L.Here.t(h))) == Fk.Bit(b) : U32}, +hw: {M.Turn.w(L.Here.t(h)) == Bn.Pow(k) : Nat}, +g: {Me.Read(cs, 3, 4) == Some{Gr.U(L.Here.two(h))} : Mu()}, +kn: L.Known(h, Me.St{vs, cs})) -> Np.Inv(b, L.Here.two(h), k, cs, vs, cs):
  match kn:
    case Tuple{+fx, Tuple{_, Tuple{+bk, Tuple{+vr, +e}}}}:
      +two = {L.Here.two(h) : Nat}
      +r = {Iw.room(h, vs, cs, kn) : Ls.Room(vs)}
      +f0 = {(%hn : Cy.Runs(L.Fixed.code(), _, vs, cs, vs, cs); fx) : Cy.Runs(L.Fixed.code(), 0, vs, cs, vs, cs)}
      +n = {Equal.trans(Nat, List.length(&2, U32, vs), List.length(&2, U32, M.Vars(L.Here.d(h))), Nat.add(U32.to_nat(G.Vars()), 2n), e, Sz.vars.long(L.Here.d(h))) : {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
      (own.at(b, two, k, vs, fixed(vs, cs, two, r, g, Cy.says(L.Fixed.code(), 0, vs, cs, r, {==}, f0)), (%hb : St.Has(vs, G.Bank(), _); bk), (%hw : St.Has(vs, G.Vars(), Gr.U(_)); vr), Fv.fixed(vs, cs, two, r, g, f0)),
        ((rest(vs, n), (%Equal.sym(Nat, List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), n) : Yes(Nat.is_le(U32.to_nat(G.Vars()), _)); {==})), ({==}, {==})))

# One pass and all after it
# -------------------------

def test.is(+vs: Vs(), +cs: Mm.Buffers, +a: U32, +e: {Me.Exp.eval(Pa.Test(), 0, vs, cs) == Some{a} : Mu()}) -> St.Has(vs, Ma.Run(), a):
  e

def lap(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +a: U32, +r: St.Has(vs, Ma.Run(), a), +ne: {U32.is_ne(a, 0) == True{} : Bool}, +e: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, ds}} : Mst()}) -> {Lps.Loop(1n+p, vs, cs) == T.Both(Ob.Of(Re.Loop(), vs, cs), Lps.Loop(p, ws, ds)) : T.Touches()}:
  +ts = Ob.Of(Re.Loop(), vs, cs)
  %Equal.sym(Mu(), Me.At(U32, vs, Ma.Run(), 0), Some{a}, r) : {T.Next(_, x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(ts, T.After(Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), us => es => Lps.Loop(p, us, es))), Nil{})) == T.Both(ts, Lps.Loop(p, ws, ds)) : T.Touches()}
  %Equal.sym(Bool, U32.is_ne(a, 0), True{}, ne) : {Bool.pick(T.Touches(), _, T.Both(ts, T.After(Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), us => es => Lps.Loop(p, us, es))), Nil{}) == T.Both(ts, Lps.Loop(p, ws, ds)) : T.Touches()}
  %Equal.sym(Mst(), Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), Some{Me.St{ws, ds}}, e) : {T.Both(ts, T.After(_, us => es => Lps.Loop(p, us, es))) == T.Both(ts, Lps.Loop(p, ws, ds)) : T.Touches()}
  {==}

def tail.more(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +g: L.Pass(0, Me.St{vs, cs}, Me.St{ws, ds})) -> {Ot.Tail(1n+p, vs, cs) == T.Both(Ob.Of(Re.Loop(), vs, cs), Ot.Tail(p, ws, ds)) : T.Touches()}:
  match g:
    case Tuple{Tuple{+a, Tuple{+r, +ne}}, +e}:
      %Equal.sym(Mst(), Bp.Loop(1n+p, vs, cs), Bp.Loop(p, ws, ds), Lp.loop.more(p, 0, Me.St{vs, cs}, Me.St{ws, ds}, g)) : {T.Both(Lps.Loop(1n+p, vs, cs), T.After(_, a => b => Ot.End(a, b))) == T.Both(Ob.Of(Re.Loop(), vs, cs), Ot.Tail(p, ws, ds)) : T.Touches()}
      %Equal.sym(T.Touches(), Lps.Loop(1n+p, vs, cs), T.Both(Ob.Of(Re.Loop(), vs, cs), Lps.Loop(p, ws, ds)), lap(p, vs, cs, ws, ds, a, r, ne, e)) : {T.Both(_, T.After(Bp.Loop(p, ws, ds), a => b => Ot.End(a, b))) == T.Both(Ob.Of(Re.Loop(), vs, cs), Ot.Tail(p, ws, ds)) : T.Touches()}
      Lps.three(Ob.Of(Re.Loop(), vs, cs), Lps.Loop(p, ws, ds), T.After(Bp.Loop(p, ws, ds), a => b => Ot.End(a, b)))

def tail.stops(+m: Nat, +vs: Vs(), +cs: Mm.Buffers, +r: L.Stopped(0, Me.St{vs, cs})) -> {Ot.Tail(m, vs, cs) == Ot.End(vs, cs) : T.Touches()}:
  %Equal.sym(Mst(), Bp.Loop(m, vs, cs), Some{Me.St{vs, cs}}, Lp.loop.ends(m, 0, Me.St{vs, cs}, r)) : {T.Both(Lps.Loop(m, vs, cs), T.After(_, a => b => Ot.End(a, b))) == Ot.End(vs, cs) : T.Touches()}
  %Equal.sym(T.Touches(), Lps.Loop(m, vs, cs), Nil{}, Lps.stop(m, vs, cs, r)) : {T.Both(_, Ot.End(vs, cs)) == Ot.End(vs, cs) : T.Touches()}
  {==}

def tail.none(+vs: Vs(), +cs: Mm.Buffers, +z: Me.St, +g: L.Pass(0, Me.St{vs, cs}, z)) -> {Ot.Tail(0n, vs, cs) == Nil{} : T.Touches()}:
  %Equal.sym(Mst(), Bp.Loop(0n, vs, cs), None{}, K.p2.snd(Lp.Fine(0n, 0, Me.St{vs, cs}), {Lp.Loop(0n, 0, Me.St{vs, cs}) == None{} : Mst()}, Lp.loop.none(0, Me.St{vs, cs}, z, g))) : {T.Both(Lps.Loop(0n, vs, cs), T.After(_, a => b => Ot.End(a, b))) == Nil{} : T.Touches()}
  {==}

# What the walk knows at a state
# ------------------------------

# the lane comes to a state that the law knows
def Met(+h: L.Here, +y: Me.St) -> Type:
  L.OneOf(L.Works(h, y) & May(L.Here.two(h), C.St.vs(y), C.St.bs(y)), L.Over(h, y))

def met(+h: L.Here, +y: Me.St, +l0: {L.Here.l(h) == 0n : Nat}, may: Next.may.law(), right: M.Right(L.Here.t(h)), +i: Lp.In(h), +bo: L.Bounds(h), g: L.Goal(h, y)) -> Met(h, y):
  match g:
    case Inl{w}:
      Inl{may(h)(y)(l0)(right)(i)(bo)(w)}
    case Inr{o}:
      Inr{o}

# the next pass, what it touches, and where the passes after it lead
def Ahead(+h: L.Here, +b: Bool, +k: Nat, +vs: Vs(), +cs: Mm.Buffers) -> Type:
  L.OneOf(L.Over(h, Me.St{vs, cs}), Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => Sigma<&2, &1, Vs(), ws => Sigma<&2, &1, Mm.Buffers, ds =>
    K.P2(K.P2(L.Pass(0, Me.St{vs, cs}, Me.St{ws, ds}), L.Between(j, L.Here.n(h), Me.St{ws, ds}, y)), Np.Walked(b, L.Here.two(h), k, vs, cs, ws)) & Met(h, y)>>>>)

def pass.ran(+vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +g: L.Pass(0, Me.St{vs, cs}, Me.St{ws, ds})) -> {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, ds}} : Mst()}:
  match g:
    case Tuple{_, +e}:
      e

def runs(+vs: Vs(), +cs: Mm.Buffers, +z: Me.St, +g: L.Pass(0, Me.St{vs, cs}, z)) -> Np.Runs(vs):
  match g:
    case Tuple{+a, _}:
      a

def pass0(+h: L.Here, +x: Me.St, +y: Me.St, +hn: {L.Here.n(h) == 0 : U32}, +g: L.Pass(L.Here.n(h), x, y)) -> L.Pass(0, x, y):
  %hn : L.Pass(_, x, y)
  g

# what L.Works says but for the state that the lane may save
def Works.rest(+h: L.Here, +vs: Vs(), +cs: Mm.Buffers) -> Data:
  Gc.And(L.Var(Me.St{vs, cs}, Ma.Run(), 1), Gc.And(L.Knows(h, Me.St{vs, cs}), Gc.And(L.Watches(L.Here.n(h), Me.St{vs, cs}), L.Busy(h, Me.St{vs, cs}))))

def Works.data(+h: L.Here, +vs: Vs(), +cs: Mm.Buffers) -> Data:
  Gc.And(L.Var(Me.St{vs, cs}, G.Stage(), 0), Works.rest(h, vs, cs))

def calm.data(+h: L.Here, +vs: Vs(), +cs: Mm.Buffers, +en: Ents(vs), w: Works.data(h, vs, cs)) -> Np.Calm(vs):
  match w:
    case Tuple{+s0, Tuple{+r1, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+f0, Tuple{+g0, Tuple{+a0, _}}}}}}, _}}}:
      (f0, (g0, (a0, (r1, (s0, ents(vs, en))))))

def calm.keep(+h: L.Here, +vs: Vs(), +cs: Mm.Buffers, +en: Ents(vs), w: L.Works(h, Me.St{vs, cs})) -> Np.Calm(vs) & L.Works(h, Me.St{vs, cs}):
  match w:
    case Tuple{+q, sv}:
      (calm.data(h, vs, cs, en, q), (q, sv))

def done.stage(+vs: Vs(), +st: U32, +h: St.Has(vs, G.Stage(), st), +nz: {U32.is_eq(st, 0) == False{} : Bool}) -> Nw.Done(vs):
  Inr{(st, (h, Inl{nz}))}

def done.walks(+vs: Vs(), h: Np.Walks(vs)) -> Nw.Done(vs):
  match h:
    case Inl{+a}:
      done.stage(vs, 10, a, {==})
    case Inr{Inl{+a}}:
      done.stage(vs, 11, a, {==})
    case Inr{Inr{+a}}:
      done.stage(vs, 12, a, {==})

def met.after(+h: L.Here, +vs: Vs(), +cs: Mm.Buffers, +hn: {L.Here.n(h) == 0 : U32}, m: Met(h, Me.St{vs, cs})) -> Np.After(vs) & Met(h, Me.St{vs, cs}):
  match m:
    case Inl{Tuple{Tuple{+q, sv}, Tuple{+t, Tuple{+en, +fc}}}}:
      (Inr{Inr{(0, (K.p2.fst(L.Var(Me.St{vs, cs}, G.Stage(), 0), Works.rest(h, vs, cs), q), Inr{few(vs, G.Fc(), fc)}))}}, Inl{((q, sv), (t, (en, fc)))})
    case Inr{Tuple{+s, sv}}:
      (Inl{(%hn : L.Stopped(_, Me.St{vs, cs}); s)}, Inr{(s, sv)})

def after.of(j: Nat, +h: L.Here, +ws: Vs(), +ds: Mm.Buffers, +y: Me.St, +hn: {L.Here.n(h) == 0 : U32}, +r: L.Between(j, L.Here.n(h), Me.St{ws, ds}, y), m: Met(h, y)) -> Np.After(ws) & Met(h, y):
  match j r:
    case 0n +e:
      %e : Np.After(ws) & Met(h, _)
      met.after(h, ws, ds, hn, (%Equal.sym(Me.St, Me.St{ws, ds}, y, e) : Met(h, _); m))
    case 1n++i Tuple{_, Tuple{Tuple{+w, _}, _}}:
      (Inr{done.walks(ws, w)}, m)

# The next pass
# -------------

# what is the same at all states of the walk
def Same(+h: L.Here, +k: Nat) -> Data:
  K.P2(K.P2({L.Here.l(h) == 0n : Nat}, {L.Here.n(h) == 0 : U32}), K.P2(K.P2(Lp.In(h), L.Bounds(h)), K.P2(Cs.Fits(L.Here.two(h)), Yes(Nat.is_lt(k, 7n)))))

# what is known between two passes, and the word of the frames
def Now(+h: L.Here, +b: Bool, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers) -> Data:
  K.P2(Np.Inv(b, L.Here.two(h), k, bs, vs, cs), {Me.Read(cs, 3, 4) == Some{Gr.U(L.Here.two(h))} : Mu()})

def fits(+b: Bool, +two: Nat, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, h: Np.Inv(b, two, k, bs, vs, cs)) -> K.P2(Ln.Fits(vs), Le.Enough(vs)):
  match h:
    case Tuple{_, Tuple{+e, _}}:
      e

def level(+h: L.Here, +k: Nat, sa: Same(h, k)) -> {L.Here.l(h) == 0n : Nat}:
  match sa:
    case Tuple{Tuple{+a, _}, _}:
      a

def lane(+h: L.Here, +k: Nat, sa: Same(h, k)) -> {L.Here.n(h) == 0 : U32}:
  match sa:
    case Tuple{Tuple{_, +a}, _}:
      a

def ahead.turn(+h: L.Here, +b: Bool, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +sa: Same(h, k), +nw: Now(h, b, k, bs, vs, cs), +t: Np.Turning(L.Here.two(h), vs, cs), +c: Np.Calm(vs), may: Next.may.law(), right: M.Right(L.Here.t(h)), g: L.Goes(h, Me.St{vs, cs})) -> Ahead(h, b, k, vs, cs):
  match sa nw g:
    case Tuple{Tuple{+l0, +hn}, Tuple{Tuple{+i, +bo}, Tuple{+f, +hk}}} Tuple{+inv, +g4} Tuple{+j, Tuple{+y, Tuple{Tuple{Me.St{+ws, +ds}, Tuple{+p, +r}}, goal}}}:
      +two = {L.Here.two(h) : Nat}
      +p0 = {pass0(h, Me.St{vs, cs}, Me.St{ws, ds}, hn, p) : L.Pass(0, Me.St{vs, cs}, Me.St{ws, ds})}
      Inr{(j, (y, (ws, (ds, (((p0, r), Np.turn(b, two, k, vs, cs, ws, ds, f, hk, fits(b, two, k, bs, vs, cs, inv), Np.room(b, two, k, bs, vs, cs, inv), Np.own(b, two, k, bs, vs, cs, inv), g4, c, t, pass.ran(vs, cs, ws, ds, p0))), met(h, y, l0, may, right, i, bo, goal))))))}

def ahead.works(+h: L.Here, +b: Bool, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +sa: Same(h, k), +nw: Now(h, b, k, bs, vs, cs), +t: Np.Turning(L.Here.two(h), vs, cs), laws: L.Turn.laws(), may: Next.may.law(), right: M.Right(L.Here.t(h)), right2: M.Right(L.Here.t(h)), w: Np.Calm(vs) & L.Works(h, Me.St{vs, cs})) -> Ahead(h, b, k, vs, cs):
  match sa w:
    case Tuple{_, Tuple{Tuple{+i, +bo}, _}} Tuple{+c, w}:
      ahead.turn(h, b, k, bs, vs, cs, sa, nw, t, c, may, right2, Lp.deed(L.Deed.of(L.Here.n(h), Me.St{vs, cs}), laws)(h)(Me.St{vs, cs})(right)(i)(bo)({==})(w))

def ahead.met(+h: L.Here, +b: Bool, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +sa: Same(h, k), +nw: Now(h, b, k, bs, vs, cs), laws: L.Turn.laws(), may: Next.may.law(), right: M.Right(L.Here.t(h)), right2: M.Right(L.Here.t(h)), m: Met(h, Me.St{vs, cs})) -> Ahead(h, b, k, vs, cs):
  match m:
    case Inr{o}:
      Inl{o}
    case Inl{Tuple{w, Tuple{+t, Tuple{+en, _}}}}:
      ahead.works(h, b, k, bs, vs, cs, sa, nw, t, laws, may, right, right2, calm.keep(h, vs, cs, en, w))

def ahead.walk(+h: L.Here, +b: Bool, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +j: Nat, +y: Me.St, +ws: Vs(), +ds: Mm.Buffers, +sa: Same(h, k), +nw: Now(h, b, k, bs, vs, cs), +q: Wb.Begun(Np.N2(L.Here.two(h)), vs), +w: Np.Walks(vs), +p: L.Pass(L.Here.n(h), Me.St{vs, cs}, Me.St{ws, ds}), +r: L.Between(j, L.Here.n(h), Me.St{ws, ds}, y), a: Np.After(ws) & Met(h, y)) -> Ahead(h, b, k, vs, cs):
  match sa nw a:
    case Tuple{Tuple{_, +hn}, Tuple{_, Tuple{+f, +hk}}} Tuple{+inv, +g4} Tuple{+e, m}:
      +two = {L.Here.two(h) : Nat}
      +p0 = {pass0(h, Me.St{vs, cs}, Me.St{ws, ds}, hn, p) : L.Pass(0, Me.St{vs, cs}, Me.St{ws, ds})}
      Inr{(j, (y, (ws, (ds, (((p0, r), Np.walk(b, two, k, vs, cs, ws, ds, f, hk, Np.room(b, two, k, bs, vs, cs, inv), Np.own(b, two, k, bs, vs, cs, inv), g4, w, pass.ran(vs, cs, ws, ds, p0), runs(vs, cs, Me.St{ws, ds}, p0), e, q)), m)))))}

def ahead(j: Nat, +h: L.Here, +b: Bool, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +y: Me.St, +sa: Same(h, k), +nw: Now(h, b, k, bs, vs, cs), +q: Wb.Begun(Np.N2(L.Here.two(h)), vs), +r: L.Between(j, L.Here.n(h), Me.St{vs, cs}, y), laws: L.Turn.laws(), may: Next.may.law(), right: M.Right(L.Here.t(h)), right2: M.Right(L.Here.t(h)), m: Met(h, y)) -> Ahead(h, b, k, vs, cs):
  match j r:
    case 0n +e:
      ahead.met(h, b, k, bs, vs, cs, sa, nw, laws, may, right, right2, (%Equal.sym(Me.St, Me.St{vs, cs}, y, e) : Met(h, _); m))
    case 1n++i Tuple{Me.St{+ws, +ds}, Tuple{Tuple{+w, +p}, +r2}}:
      ahead.walk(h, b, k, bs, vs, cs, i, y, ws, ds, sa, nw, q, w, p, r2, after.of(i, h, ws, ds, y, lane(h, k, sa), r2, m))

# The walk
# --------

# the passes from here on and then the last code
def Whole(+m: Nat, +vs: Vs(), +cs: Mm.Buffers) -> Mst():
  Me.St.then(Bp.Loop(m, vs, cs), a => c => Me.Code.run(Lu.End(), 0, 0, 0, a, c))

# when the lane ends, all that it touches from here on is in zs
def Stays(+zs: Zo.Zones(), +m: Nat, +vs: Vs(), +cs: Mm.Buffers) -> Type:
  @+z: Me.St -> {Whole(m, vs, cs) == Some{z} : Mst()} -> Zo.Inside(Ot.Tail(m, vs, cs), zs)

def Goes(+h: L.Here, +zs: Zo.Zones(), +m: Nat, +vs: Vs(), +cs: Mm.Buffers) -> Type:
  Stays(zs, m, vs, cs) & Lp.Out(m, h, Me.St{vs, cs})

def whole.more(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +z: Me.St, +g: L.Pass(0, Me.St{vs, cs}, Me.St{ws, ds}), +e: {Whole(1n+p, vs, cs) == Some{z} : Mst()}) -> {Whole(p, ws, ds) == Some{z} : Mst()}:
  %Lp.loop.more(p, 0, Me.St{vs, cs}, Me.St{ws, ds}, g) : {Me.St.then(_, a => c => Me.Code.run(Lu.End(), 0, 0, 0, a, c)) == Some{z} : Mst()}
  e

def whole.stops(+m: Nat, +vs: Vs(), +cs: Mm.Buffers, +z: Me.St, +r: L.Stopped(0, Me.St{vs, cs}), +e: {Whole(m, vs, cs) == Some{z} : Mst()}) -> {Me.Code.run(Lu.End(), 0, 0, 0, vs, cs) == Some{z} : Mst()}:
  %Lp.loop.ends(m, 0, Me.St{vs, cs}, r) : {Me.St.then(_, a => c => Me.Code.run(Lu.End(), 0, 0, 0, a, c)) == Some{z} : Mst()}
  e

def goes.none(+h: L.Here, +zs: Zo.Zones(), +vs: Vs(), +cs: Mm.Buffers, +z: Me.St, +hn: {L.Here.n(h) == 0 : U32}, +g: L.Pass(0, Me.St{vs, cs}, z)) -> Goes(h, zs, 0n, vs, cs):
  (+_ => _ => (%Equal.sym(T.Touches(), Ot.Tail(0n, vs, cs), Nil{}, tail.none(vs, cs, z, g)) : Zo.Inside(_, zs); Unit{}), Inr{Lp.loop.none(L.Here.n(h), Me.St{vs, cs}, z, (%Equal.sym(U32, L.Here.n(h), 0, hn) : L.Pass(_, Me.St{vs, cs}, z); g))})

def goes.more(+p: Nat, +h: L.Here, +zs: Zo.Zones(), +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +hn: {L.Here.n(h) == 0 : U32}, +g: L.Pass(0, Me.St{vs, cs}, Me.St{ws, ds}), +n: Zo.Inside(Ob.Of(Re.Loop(), vs, cs), zs), r: Goes(h, zs, p, ws, ds)) -> Goes(h, zs, 1n+p, vs, cs):
  match r:
    case Tuple{s, o}:
      (+z => +e => (%Equal.sym(T.Touches(), Ot.Tail(1n+p, vs, cs), T.Both(Ob.Of(Re.Loop(), vs, cs), Ot.Tail(p, ws, ds)), tail.more(p, vs, cs, ws, ds, g)) : Zo.Inside(_, zs); Lu.both(Ob.Of(Re.Loop(), vs, cs), Ot.Tail(p, ws, ds), zs, n, s(z)(whole.more(p, vs, cs, ws, ds, z, g, e)))),
        Lp.out.more(p, h, Me.St{vs, cs}, Me.St{ws, ds}, (%Equal.sym(U32, L.Here.n(h), 0, hn) : L.Pass(_, Me.St{vs, cs}, Me.St{ws, ds}); g), o))

def last.of(+vs: Vs(), +cs: Mm.Buffers, l: Gc.Alt(Low(vs, G.Fc()), Ed.Dropped(vs, cs))) -> Nw.Lasts(vs, cs):
  match l:
    case Inl{+a}:
      Inl{few(vs, G.Fc(), a)}
    case Inr{+d}:
      Inr{d}

def last.near(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, y: Me.St, +f: Cs.Fits(two), +hk: Yes(Nat.is_lt(k, 7n)), +r: Ls.Room(vs), +o: Nw.Own(b, two, k, vs), +g: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Mu()}, +l: Gc.Alt(Low(vs, G.Fc()), Ed.Dropped(vs, cs)), +e: {Me.Code.run(Lu.End(), 0, 0, 0, vs, cs) == Some{y} : Mst()}) -> Nw.Near(Lu.End(), two, b, k, vs, cs):
  match y e:
    case Me.St{+ws, +u} +e:
      Nw.last(b, two, k, vs, cs, ws, u, f, hk, r, o, g, last.of(vs, cs, l), e)

def over.near(+m: Nat, +b: Bool, +two: Nat, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +y: Me.St, +z: Lps.Sized(Ot.Rm(bs, b, Bn.Pow(k)), bs), +sp: Bl.Space(bs, cs), +r: L.Stopped(0, Me.St{vs, cs}), +e: {Me.Code.run(Lu.End(), 0, 0, 0, vs, cs) == Some{y} : Mst()}, n: Nw.Near(Lu.End(), two, b, k, vs, cs)) -> Zo.Inside(Ot.Tail(m, vs, cs), Ot.Zs(two, bs, b, Bn.Pow(k))):
  %Equal.sym(T.Touches(), Ot.Tail(m, vs, cs), Ot.End(vs, cs), tail.stops(m, vs, cs, r)) : Zo.Inside(_, Ot.Zs(two, bs, b, Bn.Pow(k)))
  Np.deal(Lu.End(), b, two, k, bs, vs, cs, y, z, sp, Ob.end.fair(), e, n)

def goes.over(+m: Nat, +h: L.Here, +b: Bool, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +sa: Same(h, k), +nw: Now(h, b, k, bs, vs, cs), +z: Lps.Sized(Ot.Rm(bs, b, Bn.Pow(k)), bs), o: L.Over(h, Me.St{vs, cs}) & Gc.Alt(Low(vs, G.Fc()), Ed.Dropped(vs, cs))) -> Goes(h, Ot.Zs(L.Here.two(h), bs, b, Bn.Pow(k)), m, vs, cs):
  match sa nw o:
    case Tuple{Tuple{_, +hn}, Tuple{_, Tuple{+f, +hk}}} Tuple{+inv, +g4} Tuple{Tuple{+s, sv}, +l}:
      +two = {L.Here.two(h) : Nat}
      +s0 = {(%hn : L.Stopped(_, Me.St{vs, cs}); s) : L.Stopped(0, Me.St{vs, cs})}
      (+y => +e => over.near(m, b, two, k, bs, vs, cs, y, z, Np.space(b, two, k, bs, vs, cs, inv), s0, whole.stops(m, vs, cs, y, s0, e), last.near(b, two, k, vs, cs, y, f, hk, Np.room(b, two, k, bs, vs, cs, inv), Np.own(b, two, k, bs, vs, cs, inv), g4, l, whole.stops(m, vs, cs, y, s0, e))),
        Inl{(Me.St{vs, cs}, (Lp.loop.ends(m, L.Here.n(h), Me.St{vs, cs}, s), sv))})

def now.next(+h: L.Here, +b: Bool, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +g3: {Me.Read(bs, 3, 4) == Some{Gr.U(L.Here.two(h))} : Mu()}, +e: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, ds}} : Mst()}, nw: Now(h, b, k, bs, vs, cs)) -> Now(h, b, k, bs, ws, ds):
  match nw:
    case Tuple{+inv, _}:
      +two = {L.Here.two(h) : Nat}
      +i2 = {Np.inv(b, two, k, bs, vs, cs, ws, ds, e, inv) : Np.Inv(b, two, k, bs, ws, ds)}
      (i2, Np.read4(two, bs, ds, g3, Np.space(b, two, k, bs, ws, ds, i2)))

def pass.near(+h: L.Here, +b: Bool, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +z: Lps.Sized(Ot.Rm(bs, b, Bn.Pow(k)), bs), nw: Now(h, b, k, bs, vs, cs), +e: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, ds}} : Mst()}, n: Np.Walked(b, L.Here.two(h), k, vs, cs, ws)) -> Zo.Inside(Ob.Of(Re.Loop(), vs, cs), Ot.Zs(L.Here.two(h), bs, b, Bn.Pow(k))):
  match nw n:
    case Tuple{+inv, _} Tuple{n, _}:
      Np.deal(Re.Loop(), b, L.Here.two(h), k, bs, vs, cs, Me.St{ws, ds}, z, Np.space(b, L.Here.two(h), k, bs, vs, cs, inv), {==}, e, n)

def begun(+h: L.Here, +b: Bool, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), n: Np.Walked(b, L.Here.two(h), k, vs, cs, ws)) -> Wb.Begun(Np.N2(L.Here.two(h)), ws):
  match n:
    case Tuple{_, +q}:
      q

def started(+h: L.Here, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, sa: Same(h, k), may: Next.may.law(), right: M.Right(L.Here.t(h)), w: L.Works(h, Me.St{vs, cs})) -> Met(h, Me.St{vs, cs}):
  match sa:
    case Tuple{Tuple{+l0, _}, Tuple{Tuple{+i, +bo}, _}}:
      Inl{may(h)(Me.St{vs, cs})(l0)(right)(i)(bo)(w)}

def walk(m: Nat, +h: L.Here, +b: Bool, +k: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +sa: Same(h, k), +nw: Now(h, b, k, bs, vs, cs), +g3: {Me.Read(bs, 3, 4) == Some{Gr.U(L.Here.two(h))} : Mu()}, +z: Lps.Sized(Ot.Rm(bs, b, Bn.Pow(k)), bs), laws: L.Turn.copies(m), mays: May.copies(m), last: Last.may.law(), rights: L.Rights(m, L.Here.t(h)), rights2: L.Rights(m, L.Here.t(h)),
  a: Ahead(h, b, k, vs, cs)) -> Goes(h, Ot.Zs(L.Here.two(h), bs, b, Bn.Pow(k)), m, vs, cs):
  match m laws mays rights rights2 a:
    case 0n _ _ _ _ Inl{o}:
      goes.over(0n, h, b, k, bs, vs, cs, sa, nw, z, last(h)(Me.St{vs, cs})(level(h, k, sa))(o))
    case 1n++p _ _ _ _ Inl{o}:
      goes.over(1n+p, h, b, k, bs, vs, cs, sa, nw, z, last(h)(Me.St{vs, cs})(level(h, k, sa))(o))
    case 0n _ _ _ _ Inr{Tuple{_, Tuple{_, Tuple{+ws, Tuple{+ds, Tuple{Tuple{Tuple{+g, _}, _}, _}}}}}}:
      goes.none(h, Ot.Zs(L.Here.two(h), bs, b, Bn.Pow(k)), vs, cs, Me.St{ws, ds}, lane(h, k, sa), g)
    case 1n++p Tuple{one, laws} Tuple{may, mays} Tuple{right, rights} Tuple{right2, rights2} Inr{Tuple{+j, Tuple{+y, Tuple{+ws, Tuple{+ds, Tuple{Tuple{Tuple{+g, +r}, +n}, t}}}}}}:
      +n2 = {now.next(h, b, k, bs, vs, cs, ws, ds, g3, pass.ran(vs, cs, ws, ds, g), nw) : Now(h, b, k, bs, ws, ds)}
      goes.more(p, h, Ot.Zs(L.Here.two(h), bs, b, Bn.Pow(k)), vs, cs, ws, ds, lane(h, k, sa), g, pass.near(h, b, k, bs, vs, cs, ws, ds, z, nw, pass.ran(vs, cs, ws, ds, g), n),
        walk(p, h, b, k, bs, ws, ds, sa, n2, g3, z, laws, mays, last, rights, rights2, ahead(j, h, b, k, bs, ws, ds, y, sa, n2, begun(h, b, k, vs, cs, ws, n), r, one, may, right, right2, t)))

# LEMMA. m: how many passes are left
def goes(+m: Nat, +h: L.Here, +b: Bool, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, +sa: Same(h, k), +inv: Np.Inv(b, L.Here.two(h), k, cs, vs, cs), +g: {Me.Read(cs, 3, 4) == Some{Gr.U(L.Here.two(h))} : Mu()}, +z: Lps.Sized(Ot.Rm(cs, b, Bn.Pow(k)), cs), laws: L.Turn.copies(1n+m), mays: May.copies(2n+m), last: Last.may.law(), rights: L.Rights(1n+m, L.Here.t(h)), rights2: L.Rights(2n+m, L.Here.t(h)), w: L.Works(h, Me.St{vs, cs})) ->
  Goes(h, Ot.Zs(L.Here.two(h), cs, b, Bn.Pow(k)), m, vs, cs):
  (one, laws) = laws
  (may, mays1) = mays
  (may2, mays2) = mays1
  (right, rights) = rights
  (ra, r1) = rights2
  (rb, r2) = r1
  walk(m, h, b, k, cs, vs, cs, sa, (inv, g), g, z, laws, mays2, last, rights, r2, ahead.met(h, b, k, cs, vs, cs, sa, (inv, g), one, may2, right, rb, started(h, k, vs, cs, sa, may, ra, w)))

# From the buffers of a dispatch
# ------------------------------

def pos.dbl(x: Nat, h: Gc.Le(1n, x)) -> Gc.Le(1n, Nat.double(x)):
  match x:
    case 0n:
      h
    case 1n+_:
      {==}

def pos(k: Nat) -> Gc.Le(1n, Bn.Pow(k)):
  match k:
    case 0n:
      {==}
    case 1n++p:
      pos.dbl(Bn.Pow(p), pos(p))

def far.pow(x: Nat, h: Gc.Le(1n, x), g: Gc.Le(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(x))))))), No.Lanes.most())) -> Empty:
  match x:
    case 0n:
      K.ff(Empty, h)
    case 1n+_:
      K.ff(Empty, g)

def small(k: Nat, h: Gc.Le(Bn.Pow(k), No.Lanes.most())) -> Yes(Nat.is_lt(k, 7n)):
  match k:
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
    case 7n++p:
      Empty.absurd(Yes(Nat.is_lt(7n+p, 7n)), far.pow(Bn.Pow(p), pos(p), h))

def fits.slices(+n: Nat, +size: U32, +kk: Nat, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(M.Disp{n, size, kk}, two, w, bs)) -> Cs.Fits(two):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, +g}, Tuple{+le, _}}}}:
      N.fits.more(Nm.n30(), 2n, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), N.fits.le(Nm.n30(), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(size), le, g))

def fits.two(+n: Nat, +size: U32, +kk: Nat, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(M.Disp{n, size, kk}, two, w, bs)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+y, _}}}}}:
      y

# what L.Works knows of the variables, and the state again
def knows(+h: L.Here, +vs: Vs(), +cs: Mm.Buffers, w: L.Works(h, Me.St{vs, cs})) -> L.Known(h, Me.St{vs, cs}) & L.Works(h, Me.St{vs, cs}):
  match w:
    case Tuple{Tuple{+a, Tuple{+b, Tuple{Tuple{+kn, +kr}, +d}}}, sv}:
      (kn, ((a, (b, ((kn, kr), d))), sv))

# LEMMA. From a state in which the lane works
def from(+m: Nat, +h: L.Here, +b: Bool, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +vs: Vs(), +cs: Mm.Buffers, +l0: {L.Here.l(h) == 0n : Nat}, +hn: {L.Here.n(h) == 0 : U32}, +hb: {No.Other(L.Turn.r(L.Here.t(h))) == Fk.Bit(b) : U32}, +hw: {M.Turn.w(L.Here.t(h)) == Bn.Pow(k) : Nat}, +i: Lp.In(h), +bo: L.Bounds(h), +most: Gc.Le(Bn.Pow(k), No.Lanes.most()),
  +fd: M.Fits(M.Disp{n, size, kk}, L.Here.two(h), Bn.Pow(k), cs), laws: L.Turn.copies(1n+m), mays: May.copies(2n+m), last: Last.may.law(), rights: L.Rights(1n+m, L.Here.t(h)), rights2: L.Rights(2n+m, L.Here.t(h)), w: L.Known(h, Me.St{vs, cs}) & L.Works(h, Me.St{vs, cs})) -> Goes(h, Ot.Zs(L.Here.two(h), cs, b, Bn.Pow(k)), m, vs, cs):
  match w:
    case Tuple{+kn, w}:
      +two = {L.Here.two(h) : Nat}
      +g = {fits.two(n, size, kk, two, Bn.Pow(k), cs, fd) : {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Mu()}}
      goes(m, h, b, k, vs, cs, ((l0, hn), ((i, bo), (fits.slices(n, size, kk, two, Bn.Pow(k), cs, fd), small(k, most)))), start(h, b, k, vs, cs, hn, hb, hw, g, kn), g, Ot.sized(two, n, size, kk, b, Bn.Pow(k), cs, fd), laws, mays, last, rights, rights2, w)
