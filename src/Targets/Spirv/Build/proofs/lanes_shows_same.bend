# lanes: the task on two views with the same links
# ================================================
#
# What the state says of the task at the start of a call (On of ./lanes_shows_views.bend) reads some links, the words 6 to 10, the words from 16 to the links, and the other buffers. LAW on: where these are the same on two views, it holds on
# both. LAW told: so the lane may say that it has no room, or that its memory is full (the links full and short).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_steps.bend as Ts
import ./lanes_records_links.bend as Rl
import ./lanes_save_sees.bend as Sv
import ./lanes_next_call.bend as Nc
import ./lanes_shows_base.bend as Sb
import ./lanes_shows_views.bend as Vi

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# Some links are the same
# -----------------------

def Same(qs: List<&2, U32>, +two: Nat, +v: Bs(), +u: Bs()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{+q, rest}:
      Gc.And({S.Link(u, two, q) == S.Link(v, two, q) : Mu()}, Same(rest, two, v, u))

def at.if(b: Bool, +k: U32, +q: U32, +rest: List<&2, U32>, +two: Nat, +v: Bs(), +u: Bs(), +e: {U32.is_eq(k, q) == b : Bool}, a: {S.Link(u, two, k) == S.Link(v, two, k) : Mu()}, next: {Bt.Numbers.has(rest, q) == True{} : Bool} -> {S.Link(u, two, q) == S.Link(v, two, q) : Mu()}, w: {Bool.or(b, Bt.Numbers.has(rest, q)) == True{} : Bool}) -> {S.Link(u, two, q) == S.Link(v, two, q) : Mu()}:
  match b:
    case True{}:
      %No.eq.of(k, q, e) : {S.Link(u, two, _) == S.Link(v, two, _) : Mu()}
      a
    case False{}:
      next(w)

def at(qs: List<&2, U32>, +q: U32, +two: Nat, +v: Bs(), +u: Bs(), s: Same(qs, two, v, u), w: {Bt.Numbers.has(qs, q) == True{} : Bool}) -> {S.Link(u, two, q) == S.Link(v, two, q) : Mu()}:
  match qs s w:
    case Nil{} _ w:
      K.ff({S.Link(u, two, q) == S.Link(v, two, q) : Mu()}, w)
    case Con{+k, +rest} Tuple{a, +more} w:
      at.if(U32.is_eq(k, q), k, q, rest, two, v, u, {==}, a, g => at(rest, q, two, v, u, more, g), w)

# those that the task reads
def Links() -> List<&2, U32>:
  [47, 17, 49, 119, 104, 103, 102, 44, 45, 20, 21, 96, 97, 98, 99, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]

def Ls(+two: Nat, +v: Bs(), +u: Bs()) -> Data:
  Same(Links(), two, v, u)

def link(+q: U32, +x: U32, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), +w: {Bt.Numbers.has(Links(), q) == True{} : Bool}, h: S.Link.is(v, two, q, x)) -> S.Link.is(u, two, q, x):
  Equal.trans(Mu(), S.Link(u, two, q), S.Link(v, two, q), Some{x}, at(Links(), q, two, v, u, s, w), h)

# The clauses
# -----------

def own.at(o: Maybe<&2, S.Own>, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), h: S.Own.at(o, v, two)) -> S.Own.at(o, u, two):
  match o h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} Tuple{a, Tuple{b, c}}:
      (link(64, S.Bytes(id), two, v, u, s, {==}, a), (link(65, 3, two, v, u, s, {==}, b), link(G.At.own(), S.Bytes(id), two, v, u, s, {==}, c)))

def place(o: Maybe<&2, S.Own>, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), h: N.Own.place(o, v, two)) -> N.Own.place(o, u, two):
  match o h:
    case None{} a:
      link(G.At.park(), 0, two, v, u, s, {==}, a)
    case Some{_} a:
      link(G.At.echo(), 0, two, v, u, s, {==}, a)

def ready(+two: Nat, +v: Bs(), +u: Bs(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +said: List<&2, Nat>, +s: Ls(two, v, u), h: N.Ready.of(v, two, own, es, said)) -> N.Ready.of(u, two, own, es, said):
  match h:
    case (+rs, (a, b)):
      (rs, (link(G.At.ready(), rs, two, v, u, s, {==}, a), b))

def scan(+two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), h: N.Scan.none(v, two)) -> N.Scan.none(u, two):
  match h:
    case (a, b):
      (link(G.At.follow(), 0, two, v, u, s, {==}, a), link(G.At.copy(), 0, two, v, u, s, {==}, b))

def alt(+two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), +c: Nat, +x: U32, h: Gc.Alt({x == Gr.U(c) : U32}, Gc.And({c == N.Offers.most() : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(v, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y)))))))) ->
  Gc.Alt({x == Gr.U(c) : U32}, Gc.And({c == N.Offers.most() : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(u, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y))))))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{(a, (+y, (b, c)))}:
      Inr{(a, (y, (link(20, y, two, v, u, s, {==}, b), c)))}

def count(+two: Nat, +v: Bs(), +u: Bs(), +o: Nat, +es: List<&2, S.Entry>, +s: Ls(two, v, u), h: N.Entries.count(v, two, o, es)) -> N.Entries.count(u, two, o, es):
  match h:
    case (+ds, (+os, (a, (b, (c, (d, (e, (+x, (f, g))))))))):
      (ds, (os, (a, (b, (c, (d, (link(44, Gr.U(Nat.add(o, List.length(&2, S.Entry, ds))), two, v, u, s, {==}, e), (x, (link(45, x, two, v, u, s, {==}, f), alt(two, v, u, s, Nat.add(o, List.length(&2, S.Entry, es)), x, g))))))))))

def join(+two: Nat, +v: Bs(), +u: Bs(), +c: Ss.Call, +own: Bool, +fs: List<&2, S.Frames()>, +s: Ls(two, v, u), h: N.Join.now(v, two, c, own, fs)) -> N.Join.now(u, two, c, own, fs):
  match h:
    case Inl{(a, ((+x, (b, (d, e))), f))}:
      Inl{(link(21, 1, two, v, u, s, {==}, a), ((x, (link(20, x, two, v, u, s, {==}, b), (link(44, x, two, v, u, s, {==}, d), e))), f))}
    case Inr{(a, b)}:
      Inr{(link(21, 0, two, v, u, s, {==}, a), b)}

def given(+two: Nat, +v: Bs(), +u: Bs(), +es: List<&2, S.Entry>, +s: Ls(two, v, u), h: N.Join.given(v, two, es)) -> N.Join.given(u, two, es):
  match h:
    case Inl{x}:
      Inl{link(21, 0, two, v, u, s, {==}, x)}
    case Inr{y}:
      Inr{y}

# the two words of an offer
def Entry(+two: Nat, +v: Bs(), +u: Bs(), +i: U32) -> Data:
  Gc.And({S.Link(u, two, i) == S.Link(v, two, i) : Mu()}, {S.Link(u, two, U32.inc(i)) == S.Link(v, two, U32.inc(i)) : Mu()})

def Entries(n: Nat, +two: Nat, +v: Bs(), +u: Bs(), +i: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Entry(two, v, u, i), Entries(p, two, v, u, U32.add(i, 2)))

def one(+i: U32, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), +a: {Bt.Numbers.has(Links(), i) == True{} : Bool}, +b: {Bt.Numbers.has(Links(), U32.inc(i)) == True{} : Bool}) -> Entry(two, v, u, i):
  (at(Links(), i, two, v, u, s, a), at(Links(), U32.inc(i), two, v, u, s, b))

# from 64 or 66 on
def eight(o: Maybe<&2, S.Own>, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u)) -> Entries(Nat.sub(8n, S.Own.count(o)), two, v, u, Gr.U(Nat.add(64n, Nat.double(S.Own.count(o))))):
  match o:
    case None{}:
      (one(64, two, v, u, s, {==}, {==}), (one(66, two, v, u, s, {==}, {==}), (one(68, two, v, u, s, {==}, {==}), (one(70, two, v, u, s, {==}, {==}), (one(72, two, v, u, s, {==}, {==}), (one(74, two, v, u, s, {==}, {==}), (one(76, two, v, u, s, {==}, {==}), (one(78, two, v, u, s, {==}, {==}), Unit{}))))))))
    case Some{_}:
      (one(66, two, v, u, s, {==}, {==}), (one(68, two, v, u, s, {==}, {==}), (one(70, two, v, u, s, {==}, {==}), (one(72, two, v, u, s, {==}, {==}), (one(74, two, v, u, s, {==}, {==}), (one(76, two, v, u, s, {==}, {==}), (one(78, two, v, u, s, {==}, {==}), Unit{})))))))

def is.of(+two: Nat, +v: Bs(), +u: Bs(), +i: U32, +x: U32, e: {S.Link(u, two, i) == S.Link(v, two, i) : Mu()}, h: S.Link.is(v, two, i, x)) -> S.Link.is(u, two, i, x):
  Equal.trans(Mu(), S.Link(u, two, i), S.Link(v, two, i), Some{x}, e, h)

def offers(es: List<&2, S.Entry>, +n: Nat, +two: Nat, +v: Bs(), +u: Bs(), +i: U32, l: Gc.Le(List.length(&2, S.Entry, es), n), s: Entries(n, two, v, u, i), h: S.Offers.at(es, v, two, i)) -> S.Offers.at(es, u, two, i):
  match es n l s h:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{+x, +rest} 0n l _ _:
      K.ff(S.Offers.at(Con{x, rest}, u, two, i), l)
    case Con{S.Entry.closed{+a, +b}, +rest} 1n+p l Tuple{Tuple{e1, e2}, more} Tuple{Tuple{h1, h2}, g}:
      ((is.of(two, v, u, i, 0, e1, h1), is.of(two, v, u, U32.inc(i), 4, e2, h2)), offers(rest, p, two, v, u, U32.add(i, 2), l, more, g))
    case Con{S.Entry{+id, +o, +ph, +fs}, +rest} 1n+p l Tuple{Tuple{e1, e2}, more} Tuple{Tuple{h1, h2}, g}:
      ((is.of(two, v, u, i, S.Bytes(id), e1, h1), is.of(two, v, u, U32.inc(i), S.Phase.number(ph), e2, h2)), offers(rest, p, two, v, u, U32.add(i, 2), l, more, g))

def most(+v: Bs(), +two: Nat, +o: Nat, +es: List<&2, S.Entry>, h: N.Entries.count(v, two, o, es)) -> Gc.Le(Nat.add(o, List.length(&2, S.Entry, es)), 8n):
  match h:
    case (_, (_, (_, (_, (_, (d, _)))))):
      d

def rest.le(o: Maybe<&2, S.Own>, +n: Nat, h: Gc.Le(Nat.add(S.Own.count(o), n), 8n)) -> Gc.Le(n, Nat.sub(8n, S.Own.count(o))):
  match o:
    case None{}:
      h
    case Some{_}:
      h

def words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +two: Nat, +v: Bs(), +u: Bs(), cs: S.Cells, +p: S.Space, +s: Ls(two, v, u), h: N.Task.words(own, c, w, es, xs, Nil{}, v, two, cs, p)) -> N.Task.words(own, c, w, es, xs, Nil{}, u, two, cs, p):
  match cs h:
    case S.Cells{+m, +shown, _, _} Tuple{+a, Tuple{b, Tuple{d, Tuple{e, Tuple{Tuple{f, f2}, g}}}}}:
      (count(two, v, u, S.Own.count(own), es, s, a), (link(20, Gr.U(Nat.add(N.Task.count(own, es, xs), 0n)), two, v, u, s, {==}, b), (own.at(own, two, v, u, s, d),
        (offers(es, Nat.sub(8n, S.Own.count(own)), two, v, u, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), rest.le(own, List.length(&2, S.Entry, es), most(v, two, S.Own.count(own), es, a)), eight(own, two, v, u, s), e),
          ((join(two, v, u, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs))), s, f), given(two, v, u, es, s, f2)), g)))))

# The task
# --------

# the five words of the machine
def Five(+v: Bs(), +u: Bs()) -> Data:
  Gc.And({Me.Read(u, 0, 6) == Me.Read(v, 0, 6) : Mu()}, Gc.And({Me.Read(u, 0, 7) == Me.Read(v, 0, 7) : Mu()}, Gc.And({Me.Read(u, 0, 8) == Me.Read(v, 0, 8) : Mu()}, Gc.And({Me.Read(u, 0, 9) == Me.Read(v, 0, 9) : Mu()}, {Me.Read(u, 0, 10) == Me.Read(v, 0, 10) : Mu()}))))

def to(+v: Bs(), +u: Bs(), +i: U32, +x: U32, e: {Me.Read(u, 0, i) == Me.Read(v, 0, i) : Mu()}, h: S.Control.is(v, i, x)) -> S.Control.is(u, i, x):
  Equal.trans(Mu(), Me.Read(u, 0, i), Me.Read(v, 0, i), Some{x}, e, h)

def saved(x: S.Cpu, +v: Bs(), +u: Bs(), f: Five(v, u), h: S.Cpu.saved(x, v)) -> S.Cpu.saved(x, u):
  match x f h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}} Tuple{p, Tuple{q, Tuple{r, Tuple{s, t}}}}:
      (to(v, u, 6, pc, a, p), (to(v, u, 7, fp, b, q), (to(v, u, 8, alt, c, r), (to(v, u, 9, sp, d, s), to(v, u, 10, acc, e, t)))))

def stands(+x: S.Cpu, +v: Bs(), +u: Bs(), f: Five(v, u), h: S.Cpu.stands(x, v)) -> S.Cpu.stands(x, u):
  match h:
    case Tuple{h1, h2}:
      (saved(x, v, u, f, h1), h2)

def mode.goes(l: Nat, +two: Nat, +v: Bs(), +u: Bs(), +ls: Ls(two, v, u)) -> Se.Mode.goes(l, v, u, two):
  match l:
    case 0n:
      +m => h => link(G.At.mode(), m, two, v, u, ls, {==}, h)
    case 1n+_:
      Unit{}

def same.one(+two: Nat, +v: Bs(), +u: Bs(), h: Nc.Sees(two, v, u)) -> Sc.Buffer.same(v, u, 1):
  match h:
    case Tuple{Tuple{e, _}, _}:
      e

def start(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +s: S.Space, +m: H.Mem(), +k: Nt.Wd, +x: S.Cpu, +t: Bs(), +v: Bs(), +u: Bs(), +ls: Ls(N.Prog.two(g), v, u), +f: Five(v, u), +se: Nc.Sees(N.Prog.two(g), v, u), h: Nc.At.start(g, l, own, e, es, xs, cs, s, m, Se.Cells.shown(cs), k, x, t, v)) ->
  Nc.At.start(g, l, own, e, es, xs, cs, s, m, Se.Cells.shown(cs), k, x, t, u):
  match g h:
    case N.Prog{_, +n, _, +top, +two, +ms} Tuple{Tuple{sn, Tuple{c, sc}}, Tuple{call, Tuple{Tuple{me, cp}, Tuple{nf, w}}}}:
      ((sn, (stands(x, v, u, f, c), Sb.trans(l, two, t, v, u, sc, Nc.seen(l, two, v, u, se)))), (call, ((me, Se.cap.same(l, s, v, u, two, same.one(two, v, u, se), mode.goes(l, two, v, u, ls), cp)), (nf, words(own, e, k, es, xs, two, v, u, Se.Cells.seen(cs, m, Se.Cells.shown(cs)), s, ls, w)))))

# LAW
def on(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +v: Bs(), +u: Bs(), +ls: Ls(N.Prog.two(g), v, u), +f: Five(v, u), +se: Nc.Sees(N.Prog.two(g), v, u), h: Vi.On(g, ep, said, cs, l, own, e, es, v)) -> Vi.On(g, ep, said, cs, l, own, e, es, u):
  match h:
    case (ek, ((ed, (pl, rd)), (+s, (sp, (+m, (st, (+xs, (+k, (+x, (+t, a)))))))))):
      +two = N.Prog.two(g)
      (link(G.At.epoch(), ep, two, v, u, ls, {==}, ek), ((link(17, S.Doing(l, own), two, v, u, ls, {==}, ed), (place(own, two, v, u, ls, pl), ready(two, v, u, own, es, said, ls, rd))),
        (s, (sp, (m, (st, (xs, (k, (x, (t, start(g, l, own, e, es, xs, cs, s, m, k, x, t, v, u, ls, f, se, a)))))))))))
