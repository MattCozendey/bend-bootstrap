# The checkpoint begins and ends
# ==============================
#
# What lanes_ground.bend keeps from step to step (Held and Clear) is there when Pieces.make of ../../Machine/group.bend sets the checkpoint, and a run of the collector that finds no memory leaves it. After the last stop
# of a turn there is none.
#
#   none.read   the word 0 of the arrays is 0, so no array is there (what the machine sees: ../../Machine/proofs/arrays_seen.bend)
#   held.start  the checkpoint of the call that goes on now
#   clear.made  the pieces and the new nursery are behind it
#   held.same   it stays when its words and the bottom frame do, so also after a collection that was refused
#   last.end    the last stop leaves no checkpoint

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/arrays_seen.bend as Se
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/ops_base.bend as Ob
import ../../Link/proofs/turn.bend as Lt
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_fresh.bend as Fr
import ./lanes_checkpoint.bend as Ck
import ./lanes_ground.bend as E

# No array
# --------

def small.zero(+k: Nat, +lo: U32, +hi: U32, +n: Lr.Nums, +r: Lr.Is(n, Nt.Wd.num{k}, lo, hi), z: {lo == 0 : U32}) -> {k == 0n : Nat}:
  +e = {Equal.trans(U32, U32.from_nat(k), lo, 0, Equal.sym(U32, lo, U32.from_nat(k), Lt.num.re.lo(n, k, lo, hi, r)), z) : {U32.from_nat(k) == 0 : U32}}
  Equal.trans(Nat, k, U32.to_nat(U32.from_nat(k)), 0n, Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, U.to.from(k, Ob.num.fits.of(n, k, lo, hi, r))), Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(k), 0, e))

def first.zero(+w: Nt.Wd, +k: Nat, +n: Lr.Nums, +v: Mm.Buffers, +z: Se.Zero(v), +e: {w == Nt.Wd.num{k} : Nt.Wd}, has: Ls.Has(n, w, v, 2, 0n)) -> {k == 0n : Nat}:
  (+lo, (+hi, (+r, (+rl, _)))) = has
  small.zero(k, lo, hi, n, (%e : Lr.Is(n, _, lo, hi); r), K.some.inj(U32, lo, 0, Equal.trans(Maybe<&2, U32>, Some{lo}, Me.Read(v, 2, 0), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 2, 0), Some{lo}, rl), z)))

# the first word is a number that is 0, so it is not where a memory with blocks ends
def end.zero(ws: List<&2, Nt.Wd>, +k: Nat, +n: Lr.Nums, +v: Mm.Buffers, +z: Se.Zero(v), e: {A.At(ws, 0n) == Nt.Wd.num{k} : Nt.Wd}, h: Ls.Words(ws, n, v, 2, 0n)) -> {k == 0n : Nat}:
  match ws h:
    case Nil{} _:
      Equal.sym(Nat, 0n, k, Equal.cong(Nt.Wd, Nat, w => H.Num.at_most(w), Nt.Wd.num{0n}, Nt.Wd.num{k}, e))
    case Con{+w, _} Tuple{+has, _}:
      first.zero(w, k, n, v, z, e, has)

def none.of(+m: H.Mem(), +n: Lr.Nums, +v: Mm.Buffers, +ds: List<&2, A.Blk>, +z: Se.Zero(v), +ws: Ls.Words(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), n, v, 2, 0n), d: Ah.Dir.of(m, ds)) -> H.Flat.none(m):
  (_, (_, (_, ((ends, _), _)))) = d
  match ends:
    case Inl{Tuple{e, _}}:
      e
    case Inr{+e}:
      K.ff(H.Flat.none(m), (%end.zero(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), A.Dir.end(ds), n, v, z, e, ws) : Gc.Le(8n, _); Am.end.low(ds)))

def none.read(+m: H.Mem(), +n: Lr.Nums, +v: Mm.Buffers, +ds: List<&2, A.Blk>, +z: Se.Zero(v), d: Ah.Dir.of(m, ds), h: Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, v)) -> H.Flat.none(m):
  (ws, _) = h
  none.of(m, n, v, ds, z, ws, d)

# The checkpoint is set
# ---------------------

# where the call c is: its words ws are at a, at the end of the old space, and its function is at fw
def Comes(+n: Lr.Nums, +y: Rt.Layout, +m: H.Mem(), +c: Ss.Call, +top: Nat, +a: Nat, +fw: U32, +ws: H.Mem()) -> Data:
  Gc.And(Lr.Place.at(n, Ss.Call.fn(c), fw), Gc.And({ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), m, a) : List<&2, Nt.Wd>}, Gc.And(N.Call.goes(c), Gc.And(Gc.Le(Rt.Layout.old(y), a), Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), top)))))

# what Pieces.make writes in the slice of the first lane
def Made(+v: Mm.Buffers, +two: Nat, +b: Nat, +a: Nat, +fw: U32, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat) -> Data:
  Gc.And(S.Link.is(v, two, G.At.ground(), S.Bytes(b)), Gc.And(S.Link.is(v, two, G.At.back(), S.Bytes(a)), Gc.And(S.Link.is(v, two, U32.inc(G.At.back()), fw), Gc.And(S.Link.is(v, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from))),
    Gc.And(S.Link.is(v, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to))), Gc.And(S.Link.is(v, two, U32.add(G.At.back(), 4), S.Bytes(top)), S.Link.is(v, two, U32.add(G.At.back(), 5), S.Bytes(full))))))))

# LAW: the first lane has just collected, with the memory of one lane and no array, and goes on with the call c. After Pieces.make the call is the checkpoint below the word b
def held.start(g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +v: Mm.Buffers, +c: Ss.Call, +b: Nat, +e: Hp.Eng, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), +tb: Gc.Le(top, b), +wide: Gc.Le(Nat.add(Rt.Layout.spare(N.Prog.layout(g)), Rt.Layout.old(N.Prog.layout(g))), b), some: {U32.is_eq(S.Bytes(b), 0) == False{} : Bool},
  t: Ss.Here.tight(q, Ss.Here{m, Gc.Regs{Rt.Layout.start(N.Prog.layout(g)), Rt.Layout.lim(N.Prog.layout(g)), from, to, top, full, end, next}, e, Nil{}, olds}),
  al: Ss.Here.all(Ss.Here{m, Gc.Regs{Rt.Layout.start(N.Prog.layout(g)), Rt.Layout.lim(N.Prog.layout(g)), from, to, top, full, end, next}, e, Nil{}, olds}, Ss.Call.trees(c), ws),
  cm: Comes(N.Prog.nums(g), N.Prog.layout(g), m, c, top, a, fw, ws), st: Made(v, N.Prog.two(g), b, a, fw, from, to, top, full), none: H.Flat.none(m), en: N.Check.ends(v, to, full, end)) -> E.Held(g, q, m, v, c, b):
  match g t al cm st:
    case N.Prog{_, +n, +y, _, +two, _} t0 a0 Tuple{pl, Tuple{wm, Tuple{go, Tuple{lo, +hi}}}} Tuple{l0, Tuple{l1, Tuple{l2, Tuple{l3, Tuple{l4, Tuple{l5, l6}}}}}}:
      (Ss.Here{m, Gc.Regs{Rt.Layout.start(y), Rt.Layout.lim(y), from, to, top, full, end, next}, e, Nil{}, olds}, (a, (fw, (ws,
        (((l0, some), (l1, (l2, (pl, (wm, (t0, (a0, (go, ({==}, ({==}, ({==}, (tb, (l3, (l4, (l5, (l6, ({==}, en))))))))))))))))),
          ((lo, (hi, wide)), ({==}, none)))))))

def pieces.behind(n: Nat, +b: Nat, +p: Nat, +lo: Nat, +le: Gc.Le(lo, b)) -> E.Notes.past(Fr.Pieces(n, b, p), lo):
  match n:
    case 0n:
      Unit{}
    case 1n+j:
      (le, pieces.behind(j, Nat.add(p, b), p, lo, K.le.trans(lo, b, Nat.add(p, b), le, K.le.right(p, b))))

# LAW: n pieces of p words from the word b1 on, and the nursery of nb words behind them, are clear of the checkpoint below b. notes, base: the notes before, and the first nursery of the lane. This holds when the checkpoint is
# set (b1 is b), and when there are pieces again
def clear.made(+y: Rt.Layout, +b: Nat, +b1: Nat, +n: Nat, +p: Nat, +nb: Nat, +k: Nat, +base: Nat, +e: Nat, +next: Nt.Wd, +notes: H.Spots(), +lb: Gc.Le(Rt.Layout.old(y), b), +bb: Gc.Le(b, b1), old: Hp.Spots.apart(notes, Rt.Layout.old(y), E.Below(y, b)),
  w: Gc.Alt(Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), Rt.Layout.old(y)), Gc.Le(b, Nat.sub(base, S.Watch.words())))) -> E.Clear(y, b, Ap.app(Fr.Pieces(n, b1, p), notes), [S.Lane{0n, Ck.After(y, k, base, n, b1, p, nb, e, next)}]):
  +u = Fr.Pieces.end(n, b1, p)
  +bu = K.le.trans(b, b1, u, bb, Fr.pieces.le(n, b1, p))
  E.apart.both(Ap.app(Fr.Pieces(n, b1, p), notes), S.Spaces.spans([S.Lane{0n, Ck.After(y, k, base, n, b1, p, nb, e, next)}], y), Rt.Layout.old(y), E.Below(y, b),
    E.apart.both(Fr.Pieces(n, b1, p), notes, Rt.Layout.old(y), E.Below(y, b), E.notes.clear(Fr.Pieces(n, b1, p), Rt.Layout.old(y), b, lb, pieces.behind(n, b1, p, b, bb)), old),
    E.spans.clear([S.Lane{0n, Ck.After(y, k, base, n, b1, p, nb, e, next)}], y, Rt.Layout.old(y), b, lb, ((bu, K.le.trans(b, u, Nat.add(nb, u), bu, K.le.right(nb, u))), Unit{}), (w, Unit{})))

# the notes of a lane alone end before its old space, which is that of one lane when there is no checkpoint
def notes.before(ps: H.Spots(), +lo: Nat, +k: Nat, h: S.Spots.below(ps, lo)) -> Hp.Spots.apart(ps, lo, k):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{l, t}:
      (Inr{(%K.add.comm(a, n) : Gc.Le(_, lo); l)}, notes.before(rest, lo, k, t))

# The words stay
# --------------

# the words of the checkpoint, and the bottom frame
def Places(+y: Rt.Layout, +b: Nat) -> H.Spots():
  [Gc.Spot{Rt.Layout.old(y), E.Below(y, b)}, Gc.Spot{Rt.Bottom.frame(), 2n}]

# LAW: when these words stay, the checkpoint does. A collection that is refused is one such step: Hp.Spots.same for these places is all that its law has to say
def held.same.of(+q: Ss.Fix, +n: Lr.Nums, +y: Rt.Layout, +two: Nat, +m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +b: Nat, +h: Ss.Here, +a: Nat, +fw: U32, +ws: H.Mem(), l: E.Links.same(E.Marks(), v, w, two), up: E.Ends.up(v, w), +low: {Hp.Mem.words(E.Below(y, b), k, Rt.Layout.old(y)) == Hp.Mem.words(E.Below(y, b), m, Rt.Layout.old(y)) : List<&2, Nt.Wd>},
  +bt: {Hp.Mem.words(2n, k, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : List<&2, Nt.Wd>}, t: E.Kept(q, n, y, two, m, v, c, b, h, a, fw, ws), s: E.Sure(y, m, b, h, a, ws)) -> Gc.And(E.Kept(q, n, y, two, k, w, c, b, h, a, fw, ws), E.Sure(y, k, b, h, a, ws)):
  match h l t s:
    case Ss.Here{+hm, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, +hg, +new, +old} Tuple{+l0, Tuple{+l1, Tuple{+l2, Tuple{+l3, Tuple{+l4, Tuple{+l5, Tuple{+l6, _}}}}}}}
      Tuple{Tuple{+t0, +ne}, Tuple{+t1, Tuple{+t2, Tuple{+pl, Tuple{+wm, Tuple{+ti, Tuple{+al, Tuple{+go, Tuple{+r1, Tuple{+r2, Tuple{+r3, Tuple{+r4, Tuple{+t3, Tuple{+t4, Tuple{+t5, Tuple{+t6, Tuple{+was, en}}}}}}}}}}}}}}}}} Tuple{Tuple{+s1, Tuple{+s2, +s3}}, Tuple{+bot, +none}}:
      +lo = Rt.Layout.old(y)
      +ln = List.length(&2, Nt.Wd, ws)
      +sb = {K.le.trans(Nat.add(ln, a), top, b, s2, r4) : Gc.Le(Nat.add(ln, a), b)}
      +lb = K.le.trans(lo, a, b, s1, K.le.trans(a, Nat.add(ln, a), b, K.le.right(ln, a), sb))
      +far = {Ap.end.up(lo, b) : Gc.Le(b, Nat.add(E.Below(y, b), lo))}
      +n0 = Nat.sub(top, lo)
      +kw = {E.part(ln, E.Below(y, b), m, k, lo, a, low, s1, K.le.trans(Nat.add(ln, a), b, Nat.add(E.Below(y, b), lo), sb, far)) : {Hp.Mem.words(ln, k, a) == Hp.Mem.words(ln, m, a) : List<&2, Nt.Wd>}}
      +ko = {E.part(n0, E.Below(y, b), m, k, lo, lo, low, K.le.refl(lo), K.le.trans(Nat.add(n0, lo), b, Nat.add(E.Below(y, b), lo), E.part.le(lo, top, b, r4, lb, M.le.or(lo, top)), far)) : {Hp.Mem.words(n0, k, lo) == Hp.Mem.words(n0, m, lo) : List<&2, Nt.Wd>}}
      (((E.link.move(v, w, two, G.At.ground(), S.Bytes(b), l0, t0), ne), (E.link.move(v, w, two, G.At.back(), S.Bytes(a), l1, t1), (E.link.move(v, w, two, U32.inc(G.At.back()), fw, l2, t2), (pl,
          (Equal.trans(List<&2, Nt.Wd>, ws, Hp.Mem.words(ln, m, a), Hp.Mem.words(ln, k, a), wm, Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(ln, k, a), Hp.Mem.words(ln, m, a), kw)), (ti, (al, (go, (r1, (r2, (r3, (r4,
            (E.link.move(v, w, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from)), l3, t3), (E.link.move(v, w, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to)), l4, t4), (E.link.move(v, w, two, U32.add(G.At.back(), 4), S.Bytes(top), l5, t5), (E.link.move(v, w, two, U32.add(G.At.back(), 5), S.Bytes(full), l6, t6),
              Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n0, k, lo), Hp.Mem.words(n0, m, lo), Hp.Mem.words(n0, hm, lo), ko, was), E.ends.go(v, w, to, full, end, up, en))))))))))))))))),
        ((s1, (s2, s3)), (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, k, Rt.Bottom.frame()), Hp.Mem.words(2n, m, Rt.Bottom.frame()), Hp.Mem.words(2n, hm, Rt.Bottom.frame()), bt, bot), none)))

def held.same(g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +b: Nat, l: E.Links.same(E.Marks(), v, w, N.Prog.two(g)), up: E.Ends.up(v, w), s: Hp.Spots.same(Places(N.Prog.layout(g), b), m, k), h: E.Held(g, q, m, v, c, b)) -> E.Held(g, q, k, w, c, b):
  match g l s h:
    case N.Prog{_, +n, +y, _, +two, _} l0 Tuple{low, Tuple{bt, _}} Tuple{+h0, Tuple{+a, Tuple{+fw, Tuple{+ws, Tuple{t, u}}}}}:
      (h0, (a, (fw, (ws, held.same.of(q, n, y, two, m, k, v, w, c, b, h0, a, fw, ws, l0, up, low, bt, t, u)))))

# The last stop
# -------------

# the end of Collected of ../../Machine/group.bend in a stop: whether it was the last one
def Ends() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.M(G.K(G.At.last())), G.K(1)), G.Hold(G.K(G.At.last()), G.K(0), G.Hold(G.K(G.At.ground()), G.K(0), Ma.Let(G.Early.var(), G.K(0), Ma.End()))),
    G.When(G.M(G.K(G.At.last())), Ma.Let(G.Wish(), G.K(2), Ma.Let(G.Goes(), G.K(1), Ma.End()))), Ma.End()}

# it is that part of the code
def Stopped(+c: Sh.Code) -> Sh.Code:
  Ma.Put(0, G.K(G.Reg.start()), G.Ground(), Ma.Put(0, G.K(16), G.Ground(), Ma.Put(0, G.K(18), Ma.Sub(G.Reg(G.Reg.old()), G.K(512)), Ma.Put(0, G.K(G.Reg.lim()), Ma.Sub(G.Reg(G.Reg.old()), G.K(512)), G.Hold(G.K(G.At.hole()), G.K(0), G.Hold(G.K(G.At.full()), G.K(0), G.Mode.put(G.Mode.none(), c)))))))

def Collected.of(+c: Sh.Code) -> Sh.Code:
  Ma.Let(G.Ent(), Sh.Exp.at{1, Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(1920))}, G.Seq(G.When(Ma.Ne(G.V(G.Mode()), G.K(G.Mode.stop())), Sh.Code.if{G.V(G.Me()), G.Hold(G.K(G.At.count()), Ma.Add(G.M(G.K(G.At.count())), G.K(1)), Ma.End()), G.Bump(G.Host.own(), G.K(1), Ma.End()), Ma.End()}),
    G.Seq(G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.stop())), Stopped(c)),
      G.Seq(G.When(Ma.And(Ma.And(Ma.Lt(G.V(G.Ripe()), G.V(G.Ent())), G.Bare()), Ma.And(Ma.Eq(G.V(G.Flat()), G.K(0)), Ma.Eq(G.Reg(18), G.Reg(G.Reg.lim())))), G.Pieces.make()), G.Seq(G.Settle(), G.Tops())))))

def collected.of() -> {G.Collected() == Collected.of(Ends()) : Sh.Code}:
  {==}

def link.at(+rel: U32, +i: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, e: {Me.At(U32, vs, G.Rel(), 0) == Some{rel} : Maybe<&2, U32>}) -> {Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(i)), n, vs, bs) == Some{U32.add(rel, i)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Rel(), 0), Some{rel}, e) : {Maybe.bind(&2, U32, U32, _, a => Some{U32.add(a, i)}) == Some{U32.add(rel, i)} : Maybe<&2, U32>}
  {==}

# two words of the slice are set to 0, one after the other
def Twice(+i: U32, +j: U32, +c: Sh.Code) -> Sh.Code:
  G.Hold(G.K(i), G.K(0), G.Hold(G.K(j), G.K(0), c))

# what the machine does with a word of the slice
def hold.run(+rel: U32, +i: U32, +c: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +y: Me.St, +e: {Me.At(U32, vs, G.Rel(), 0) == Some{rel} : Maybe<&2, U32>}, h: {Me.Code.run(G.Hold(G.K(i), G.K(0), c), n, 0, 0, vs, bs) == Some{y} : Maybe<&2, Me.St>}) ->
  Sigma<Mm.Buffers, ds => {Me.Write(bs, 0, U32.add(rel, i), 0) == Some{ds} : Maybe<&2, Mm.Buffers>} & {Me.Code.run(c, n, 0, 0, vs, ds) == Some{y} : Maybe<&2, Me.St>}>:
  Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, 0, U32.add(rel, i), 0), ds => Me.Code.run(c, n, 0, 0, vs, ds), y,
    (%link.at(rel, i, n, vs, bs, e) : {Maybe.bind(&2, U32, Me.St, _, j => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, j, 0), ds => Me.Code.run(c, n, 0, 0, vs, ds))) == Some{y} : Maybe<&2, Me.St>}; h))

# the word i of the slice is 0 then, and so is the word j
def Zeros(+cs: Mm.Buffers, +rel: U32, +i: U32, +j: U32) -> Data:
  Gc.And({Me.Read(cs, 0, U32.add(rel, i)) == Some{0} : Maybe<&2, U32>}, {Me.Read(cs, 0, U32.add(rel, j)) == Some{0} : Maybe<&2, U32>})

def Early() -> Sh.Code:
  Ma.Let(G.Early.var(), G.K(0), Ma.End())

def twice.last(+rel: U32, +i: U32, +j: U32, +n: U32, +vs: List<&2, U32>, +ds: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +ne: {U32.is_eq(U32.add(rel, i), U32.add(rel, j)) == False{} : Bool}, +r: {Me.Read(ds, 0, U32.add(rel, i)) == Some{0} : Maybe<&2, U32>},
  s: Sigma<Mm.Buffers, es => {Me.Write(ds, 0, U32.add(rel, j), 0) == Some{es} : Maybe<&2, Mm.Buffers>} & {Me.Code.run(Early(), n, 0, 0, vs, es) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Zeros(cs, rel, i, j):
  match s:
    case (+es, (+w, h)):
      %Equal.cong(Me.St, Mm.Buffers, x => Sp.St.buffers(x), Me.St{Me.With(U32, vs, G.Early.var(), 0, 0), es}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{Me.With(U32, vs, G.Early.var(), 0, 0), es}, Me.St{ws, cs}, h)) : Zeros(_, rel, i, j)
      (Equal.trans(Maybe<&2, U32>, Me.Read(es, 0, U32.add(rel, i)), Me.Read(ds, 0, U32.add(rel, i)), Some{0}, W.other(ds, 0, U32.add(rel, j), 0, es, 0, U32.add(rel, i), w, (%Equal.sym(Bool, U32.is_eq(U32.add(rel, i), U32.add(rel, j)), False{}, ne) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}; {==})), r), W.there(ds, 0, U32.add(rel, j), 0, es, w))

def twice.first(+rel: U32, +i: U32, +j: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +e: {Me.At(U32, vs, G.Rel(), 0) == Some{rel} : Maybe<&2, U32>}, +ne: {U32.is_eq(U32.add(rel, i), U32.add(rel, j)) == False{} : Bool},
  s: Sigma<Mm.Buffers, ds => {Me.Write(bs, 0, U32.add(rel, i), 0) == Some{ds} : Maybe<&2, Mm.Buffers>} & {Me.Code.run(G.Hold(G.K(j), G.K(0), Early()), n, 0, 0, vs, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Zeros(cs, rel, i, j):
  match s:
    case (+ds, (+w, h)):
      twice.last(rel, i, j, n, vs, ds, ws, cs, ne, W.there(bs, 0, U32.add(rel, i), 0, ds, w), hold.run(rel, j, Early(), n, vs, ds, Me.St{ws, cs}, e, h))

def last.test(+rel: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +e: {Me.At(U32, vs, G.Rel(), 0) == Some{rel} : Maybe<&2, U32>}, +l: {Me.Read(bs, 0, U32.add(rel, G.At.last())) == Some{1} : Maybe<&2, U32>}) -> {Me.Exp.eval(Ma.Eq(G.M(G.K(G.At.last())), G.K(1)), n, vs, bs) == Some{1} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(G.At.last())), n, vs, bs), Some{U32.add(rel, G.At.last())}, link.at(rel, G.At.last(), n, vs, bs, e)) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, 0, j)), a => Some{Me.Bit(U32.is_eq(a, 1))}) == Some{1} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, U32.add(rel, G.At.last())), Some{1}, l) : {Maybe.bind(&2, U32, U32, _, a => Some{Me.Bit(U32.is_eq(a, 1))}) == Some{1} : Maybe<&2, U32>}
  {==}

def none.at(g: N.Prog, +q: Ss.Fix, cells: S.Cells, +v: Mm.Buffers, +b: Nat, z: Zeros(v, Gr.U(Sl.Slice.links(N.Prog.two(g))), G.At.last(), G.At.ground())) -> Gc.And(S.Link.is(v, N.Prog.two(g), G.At.last(), 0), N.Check.at(g, q, cells, v, None{}, b)):
  match g cells z:
    case N.Prog{_, _, _, _, _, _} S.Cells{_, _, _, _} z0:
      z0

# LAW: after the last stop no checkpoint is there: the state of the lanes says None. v: the slice of the first lane after it
def last.end(+g: N.Prog, +q: Ss.Fix, +cells: S.Cells, +b: Nat, +n: U32, +vs: List<&2, U32>, +v0: Mm.Buffers, +ws: List<&2, U32>, +v: Mm.Buffers, +e: {Me.At(U32, vs, G.Rel(), 0) == Some{Gr.U(Sl.Slice.links(N.Prog.two(g)))} : Maybe<&2, U32>}, +l: S.Link.is(v0, N.Prog.two(g), G.At.last(), 1),
  h: {Me.Code.run(Ends(), n, 0, 0, vs, v0) == Some{Me.St{ws, v}} : Maybe<&2, Me.St>}) -> Gc.And(S.Link.is(v, N.Prog.two(g), G.At.last(), 0), N.Check.at(g, q, cells, v, None{}, b)):
  +rel = Gr.U(Sl.Slice.links(N.Prog.two(g)))
  none.at(g, q, cells, v, b, twice.first(rel, G.At.last(), G.At.ground(), n, vs, v0, ws, v, e, Sc.add.ne(rel, G.At.last(), G.At.ground(), {==}), hold.run(rel, G.At.last(), G.Hold(G.K(G.At.ground()), G.K(0), Early()), n, vs, v0, Me.St{ws, v}, e,
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Twice(G.At.last(), G.At.ground(), Early()), n, 0, 0, vs, v0), Me.Code.run(Ends(), n, 0, 0, vs, v0), Some{Me.St{ws, v}}, Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Ends(), n, 0, 0, vs, v0), Me.Code.run(Twice(G.At.last(), G.At.ground(), Early()), n, 0, 0, vs, v0),
      E.if.part(True{}, Ma.Eq(G.M(G.K(G.At.last())), G.K(1)), Twice(G.At.last(), G.At.ground(), Early()), G.When(G.M(G.K(G.At.last())), Ma.Let(G.Wish(), G.K(2), Ma.Let(G.Goes(), G.K(1), Ma.End()))), n, vs, v0, 1, last.test(rel, n, vs, v0, e, l), {==})), h))))
