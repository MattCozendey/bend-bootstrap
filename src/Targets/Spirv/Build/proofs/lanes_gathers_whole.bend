# Gathers.law, from the next turn of the collection
# =================================================
#
# The first lane collects for the call that it came back to (Lane.gathers of ./lanes_now.bend). As ./lanes_halt_laws.bend for a stop, but here the other lanes have their cells, so the turn keeps the rule of the lane (Ruled). Next.law says what the next turn is, and the kind of the lane says which of the ways its pass makes (Kinds). LEMMA gathers: so Gathers.law of ./lanes_inside_ahead.bend.

import Base
import ./lanes_inside_ahead.bend as Ah
import ./lanes_behind_here.bend as Bh
import ./lanes_block.bend as Bl
import ../../Shader/proofs/code.bend as C
import ./lanes_inside_counts.bend as Ct
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_inside_goes.bend as Go
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as Ist
import ./lanes_inside_stay.bend as Isy
import ./lanes_kept_rule.bend as Kr
import ./lanes_lane.bend as L
import ./lanes_says.bend as Lss
import ./lanes_halt_laws.bend as Lw
import ./lanes_main.bend as M
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./lanes_inside_more.bend as Mr
import ./lanes_now.bend as N
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_inside_store.bend as Sr
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_inside_step.bend as St
import ./lanes_inside_stays.bend as Sy
import ./lanes_track.bend as Tr

def Vs() -> Data:
  List<&2, U32>

# What is told
# ------------

def Args(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +c: Ss.Call, +es: Isy.Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +x1: S.Cpu, +u1: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +last: Bool) -> Data:
  Gc.And(Gc.And({L.Here.l(h) == 0n : Nat}, Ah.Before(q, h, x, u, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es)), Gc.And(Gc.And(Ah.Cut(C.St.vs(x), vm, more), Ah.Space.is(0n, cs, s)), Gc.And(Ah.Before.call(St.Prog(I.Tn(h)), c, es, k, cs, s, x0, x1, u1, m, ks), Ah.Gathers.on(St.Prog(I.Tn(h)), cs, s, x1, u1, m, ks, j, z, w, last, vm, Ah.V(h, x)))))

# The next turn of the collection
# -------------------------------

# the lane has the places p, and the turn keeps the rule of them
def Ruled(+h: L.Here, +cs: S.Cells, +s: S.Space, +m: Ah.Wds(), +ks: Ah.Spots(), +last: Bool, +z: S.Cpu, +w: Mm.Buffers, +vs: Vs(), +z1: S.Cpu, +ws: Vs(), +t: Mm.Buffers) -> Data:
  Hp.Ex(Nat, pg => Hp.Ex(Bl.Where, p => Gc.And(Gc.And(Sr.Stand(Hs.Word.count(), St.Prog(I.Tn(h)), Go.Fx(h, pg), 0n, cs, Bh.Mem(0n, m), ks, s, p), Ct.Near(s, p)),
    Gc.And(Lss.Step.says(Tr.Act.turn{}, False{}, False{}, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Go.Two(h), z, w, z1, t), Mr.More(0n, Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Nil{}, vs, w, ws, t)))))

# a turn of the machine that asks for nothing and is no end. The program has no arrays (Gathers.mode of ./lanes_now.bend), so the collection writes none of their words
def Runs(+h: L.Here, +cs: S.Cells, +s: S.Space, +m: Ah.Wds(), +ks: Ah.Spots(), +last: Bool, +z: S.Cpu, +w: Mm.Buffers) -> Type:
  Sigma<&2, &1, Vs(), vs => Sigma<&2, &1, S.Cpu, z1 => Sigma<&2, &1, Vs(), ws => Sigma<&2, &1, Mm.Buffers, t => Sy.Ends(0n, w, t) & Gc.And(Gc.And(Gc.And(Tr.From(Go.Two(h), vs, z), N.Turned(Go.Two(h), vs, w, ws, t)), Gc.And(S.Vars.cpu(ws, z1), Gc.And(S.Placed(z1), S.Control.is(t, 0, 0)))), Gc.And(Ruled(h, cs, s, m, ks, last, z, w, vs, z1, ws, t), Gc.And(N.Gathering(ws, t), {Me.Read(t, 2, 0) == Some{0} : Maybe<&2, U32>})))>>>>

def Way.at(r: Lw.Way, +h: L.Here, +cs: S.Cells, +s: S.Space, +m: Ah.Wds(), +ks: Ah.Spots(), +last: Bool, +z: S.Cpu, +w: Mm.Buffers) -> Type:
  match r:
    case Lw.Way.runs{}:
      Runs(h, cs, s, m, ks, last, z, w)
    case Lw.Way.bulks{}:
      Lw.Bulks(Go.Two(h), z, w)
    case Lw.Way.asks{}:
      Gc.And(Unit, Lw.Asks(Go.Two(h), z, w))
    case Lw.Way.backs{}:
      Gc.And(Unit, Lw.Backs(Go.Two(h), z, w))

def Ahead(+h: L.Here, +cs: S.Cells, +s: S.Space, +m: Ah.Wds(), +ks: Ah.Spots(), +last: Bool, +z: S.Cpu, +w: Mm.Buffers) -> Type:
  L.OneOf(Way.at(Lw.Way.runs{}, h, cs, s, m, ks, last, z, w), L.OneOf(Way.at(Lw.Way.bulks{}, h, cs, s, m, ks, last, z, w), L.OneOf(Way.at(Lw.Way.asks{}, h, cs, s, m, ks, last, z, w), Way.at(Lw.Way.backs{}, h, cs, s, m, ks, last, z, w))))

# PREMISE, for each kind: the collection goes on, and its walks come to an end
def Next.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+c: Ss.Call -> @+es: Isy.Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+x0: S.Cpu -> @+x1: S.Cpu -> @+u1: Mm.Buffers -> @+m: Ah.Wds() -> @+ks: Ah.Spots() -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+last: Bool ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Args(q, h, x, u, a, cs, xs, ys, c, es, vm, more, s, k, x0, x1, u1, m, ks, j, z, w, last) -> N.Means(I.Tn(h), a) & (Ah.Stops(Go.Two(h), x1, u1) & Ahead(h, cs, s, m, ks, last, z, w))

# What each kind does of it
# -------------------------

def Behind(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +c: Ss.Call, +es: Isy.Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +x1: S.Cpu, +u1: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +last: Bool) -> Type:
  L.OneOf(N.Means(I.Tn(h), a) & Ah.Gathered(St.Prog(I.Tn(h)), cs, s, x1, u1, m, ks, j, vm, more, Ah.V(h, x)), Sk.Goes(h, x, u, a, Some{cs}))

# PREMISE, for each kind and each way
def Kind.law(+q: L.Deed, +r: Lw.Way) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+c: Ss.Call -> @+es: Isy.Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+x0: S.Cpu -> @+x1: S.Cpu -> @+u1: Mm.Buffers -> @+m: Ah.Wds() -> @+ks: Ah.Spots() -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+last: Bool ->
    Args(q, h, x, u, a, cs, xs, ys, c, es, vm, more, s, k, x0, x1, u1, m, ks, j, z, w, last) -> N.Means(I.Tn(h), a) -> Ah.Stops(Go.Two(h), x1, u1) -> Way.at(r, h, cs, s, m, ks, last, z, w) -> Behind(h, x, u, a, cs, xs, ys, c, es, vm, more, s, k, x0, x1, u1, m, ks, j, z, w, last)

def Kinds(+q: L.Deed) -> Type:
  Kind.law(q, Lw.Way.runs{}) & (Kind.law(q, Lw.Way.bulks{}) & (Kind.law(q, Lw.Way.asks{}) & Kind.law(q, Lw.Way.backs{})))

# The law
# -------

def went(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +c: Ss.Call, +es: Isy.Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +x1: S.Cpu, +u1: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +last: Bool, kinds: Kinds(q), +ar: Args(q, h, x, u, a, cs, xs, ys, c, es, vm, more, s, k, x0, x1, u1, m, ks, j, z, w, last), me: N.Means(I.Tn(h), a), stop: Ah.Stops(Go.Two(h), x1, u1), e: Ahead(h, cs, s, m, ks, last, z, w)) -> Behind(h, x, u, a, cs, xs, ys, c, es, vm, more, s, k, x0, x1, u1, m, ks, j, z, w, last):
  match kinds e:
    case Tuple{f, _} Inl{e}:
      f(h)(x)(u)(a)(cs)(xs)(ys)(c)(es)(vm)(more)(s)(k)(x0)(x1)(u1)(m)(ks)(j)(z)(w)(last)(ar)(me)(stop)(e)
    case Tuple{_, Tuple{f, _}} Inr{Inl{e}}:
      f(h)(x)(u)(a)(cs)(xs)(ys)(c)(es)(vm)(more)(s)(k)(x0)(x1)(u1)(m)(ks)(j)(z)(w)(last)(ar)(me)(stop)(e)
    case Tuple{_, Tuple{_, Tuple{f, _}}} Inr{Inr{Inl{e}}}:
      f(h)(x)(u)(a)(cs)(xs)(ys)(c)(es)(vm)(more)(s)(k)(x0)(x1)(u1)(m)(ks)(j)(z)(w)(last)(ar)(me)(stop)(e)
    case Tuple{_, Tuple{_, Tuple{_, f}}} Inr{Inr{Inr{e}}}:
      f(h)(x)(u)(a)(cs)(xs)(ys)(c)(es)(vm)(more)(s)(k)(x0)(x1)(u1)(m)(ks)(j)(z)(w)(last)(ar)(me)(stop)(e)

def joined(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +c: Ss.Call, +es: Isy.Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +x0: S.Cpu, +x1: S.Cpu, +u1: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +last: Bool, kinds: Kinds(q), +ar: Args(q, h, x, u, a, cs, xs, ys, c, es, vm, more, s, k, x0, x1, u1, m, ks, j, z, w, last), e: N.Means(I.Tn(h), a) & (Ah.Stops(Go.Two(h), x1, u1) & Ahead(h, cs, s, m, ks, last, z, w))) -> Behind(h, x, u, a, cs, xs, ys, c, es, vm, more, s, k, x0, x1, u1, m, ks, j, z, w, last):
  (me, e) = e
  (stop, e) = e
  went(q, h, x, u, a, cs, xs, ys, c, es, vm, more, s, k, x0, x1, u1, m, ks, j, z, w, last, kinds, ar, me, stop, e)

# LEMMA. Gathers.law of ./lanes_inside_ahead.bend, for each kind
def gathers(+q: L.Deed, next: Next.law(q), kinds: Kinds(q)) -> Ah.Gathers.law(q):
  +h => +x => +u => +a => +cs => +xs => +ys => +c => +es => +vm => +more => +s => +k => +x0 => +x1 => +u1 => +m => +ks => +j => +z => +w => +last => +el => right => me => +be => +cu => +sa => +bc => +on =>
    joined(q, h, x, u, a, cs, xs, ys, c, es, vm, more, s, k, x0, x1, u1, m, ks, j, z, w, last, kinds, ((el, be), ((cu, sa), (bc, on))), next(h)(x)(u)(a)(cs)(xs)(ys)(c)(es)(vm)(more)(s)(k)(x0)(x1)(u1)(m)(ks)(j)(z)(w)(last)(right)(me)(((el, be), ((cu, sa), (bc, on)))))
