# The last step of a turn that comes to a call
# ============================================
#
# The first lane comes from the call c to the call e by a step of the program, or by one pass fewer. So the last step of the turn is more than the place (Goes), and a stop behind it still is progress.
#
#   LEMMA goes   as LEMMA grown of ./lanes_behind_count.bend, for Goes

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ./lanes_behind_count.bend as Bc
import ./lanes_grown.bend as Gw
import ./lanes_grown_next.bend as Gn
import ./lanes_joins_count.bend as Jc
import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_went.bend as We
import ./lanes_went_next.bend as Wn
import ./lanes_went_steps.bend as St
import ./lanes_went_still.bend as Sl

def Es() -> Data:
  List<&2, S.Entry>

def ran(+n: Nat, +c: Ss.Call, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: Wn.Less(n, c, e)) -> We.Ran(n, Wn.All(Nil{}, Wn.Runs(0n, None{}, c, es), ys, ss, ck), Wn.All(Nil{}, Wn.Runs(0n, None{}, e, fs), ys, ss, ck)):
  match h:
    case Inl{l}:
      Inl{l}
    case Inr{l}:
      Inr{l}

# the step itself
def Last(+g: N.Prog, +a: S.All, +v: Mm.Buffers, +b: S.All, +z: Mm.Buffers) -> Data:
  Hp.Ex(Nat, n => Gc.And(We.Root.went(N.All.tasks(a), N.All.tasks(b), N.Prog.blocks(g), We.Had(a, We.Lost(a, v)), We.Had(b, We.Lost(b, z)), n),
    Gc.And(Gc.And(S.All.once(b), We.Jobs.went(S.Tasks.rest(N.All.tasks(b)), N.Prog.blocks(g), S.Tasks.rest(N.All.tasks(a)), We.Free(a, We.Lost(a, v)), We.Had(a, We.Lost(a, v)), We.Had(b, We.Lost(b, z)))), We.Above(N.Prog.two(g), n, a, v, b, z))))

def last(+g: N.Prog, +n: Nat, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +z: Mm.Buffers, o: S.All.once(Wn.All(Nil{}, Wn.Runs(0n, None{}, e, Gn.Add(es, ds)), ys, ss, ck)),
  +h: Gn.Did(N.Prog.blocks(g), 0n, None{}, c, e, Gn.Add(es, ds), n), k: Gn.Words(N.Prog.two(g), Wn.All(Nil{}, Wn.Runs(0n, None{}, e, es), ys, ss, ck), v, z)) -> Last(g, Wn.All(Nil{}, Wn.Runs(0n, None{}, c, es), ys, ss, ck), v, Wn.All(Nil{}, Wn.Runs(0n, None{}, e, Gn.Add(es, ds)), ys, ss, ck), z):
  match k:
    case Tuple{Tuple{eb, _}, Tuple{_, lo}}:
      +a = {Wn.All(Nil{}, Wn.Runs(0n, None{}, c, es), ys, ss, ck) : S.All}
      +m = {Wn.All(Nil{}, Wn.Runs(0n, None{}, e, es), ys, ss, ck) : S.All}
      +b = {Wn.All(Nil{}, Wn.Runs(0n, None{}, e, Gn.Add(es, ds)), ys, ss, ck) : S.All}
      +bl = {N.Prog.blocks(g) : S.Blocks()}
      +two = {N.Prog.two(g) : Nat}
      +hs = {We.Had(a, We.Lost(a, v)) : We.Nats()}
      +hs1 = {We.Had(b, We.Lost(b, z)) : We.Nats()}
      +gr = {Gn.trans(hs, We.Had(m, We.Lost(m, v)), hs1, Wn.grown(Nil{}, 0n, None{}, c, e, es, ys, ss, ck, v), Gn.had(Nil{}, 0n, None{}, e, es, ds, ys, ss, ck, v, z, lo)) : St.Grown(hs, hs1)}
      +how = {K.p2.fst(Gn.How(bl, c, e, n), Gc.And(We.Point.went(None{}, bl, S.Point.call{c}, S.Point.call{e}, n), We.Task.new(bl, Wn.Runs(0n, None{}, e, Gn.Add(es, ds)))), h) : Gn.How(bl, c, e, n)}
      (n, ((Gn.not.done(bl, c, e, n, how), Gn.task(bl, 0n, None{}, c, e, es, Gn.Add(es, ds), n, hs, hs1, h)), ((o, St.stay(ys, bl, ys, We.Free(a, We.Lost(a, v)), hs, hs1, St.among.all(ys), gr)),
        (%Gn.before(Nil{}, two, 0n, None{}, e, es, Gn.Add(es, ds), ys, ss, ck, z) : We.Lex(We.Before(two, a, v), _, We.Ran(n, a, b));
          (%eb : We.Lex(We.Before(two, a, v), _, We.Ran(n, a, b)); Wn.before(bl, two, 0n, None{}, c, e, es, ys, ss, ck, v, Gn.live(bl, c, e, n, how), We.Ran(n, a, b), ran(n, c, e, es, Gn.Add(es, ds), ys, ss, ck, Gn.less(bl, c, e, n, how))))))))

# the same, with no more offers
def last.nil(+g: N.Prog, +n: Nat, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +z: Mm.Buffers, +o: S.All.once(Wn.All(Nil{}, Wn.Runs(0n, None{}, e, es), ys, ss, ck)),
  +h: Gn.Stepped(N.Prog.blocks(g), None{}, c, e, n), +f: Gw.Task.fits(N.Prog.blocks(g), Wn.Runs(0n, None{}, e, es)), +k: Gn.Words(N.Prog.two(g), Wn.All(Nil{}, Wn.Runs(0n, None{}, e, es), ys, ss, ck), v, z)) -> Last(g, Wn.All(Nil{}, Wn.Runs(0n, None{}, c, es), ys, ss, ck), v, Wn.All(Nil{}, Wn.Runs(0n, None{}, e, es), ys, ss, ck), z):
  +q = {K.app.nil(S.Entry, es) : {List.append(&2, S.Entry, es, Nil{}) == es : Es()}}
  %q : Last(g, Wn.All(Nil{}, Wn.Runs(0n, None{}, c, es), ys, ss, ck), v, Wn.All(Nil{}, Wn.Runs(0n, None{}, e, _), ys, ss, ck), z)
  last(g, n, c, e, es, Nil{}, ys, ss, ck, v, z, (%Equal.sym(Es(), List.append(&2, S.Entry, es, Nil{}), es, q) : S.All.once(Wn.All(Nil{}, Wn.Runs(0n, None{}, e, _), ys, ss, ck)); o),
    Gn.stepped(N.Prog.blocks(g), 0n, None{}, c, e, Gn.Add(es, Nil{}), n, h, (%Equal.sym(Es(), List.append(&2, S.Entry, es, Nil{}), es, q) : Gw.Task.fits(N.Prog.blocks(g), Wn.Runs(0n, None{}, e, _)); f)), k)

# behind what was before
def behind(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, +b: S.All, +z: Mm.Buffers, +m: Bool, h: We.Moved(m, N.Turn{g, x, s, r0, e0, wd}, a, r, bs, c, i, v), k: Last(g, c, v, b, z)) -> We.Goes(N.Turn{g, x, s, r0, e0, wd}, a, r, bs, b, z):
  (+ks, (_, ch)) = h
  (ks, (c, (i, (v, (ch, k)))))

def behind.any(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, +b: S.All, +z: Mm.Buffers, h: L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, 0n, a, r, bs, c, i, v), k: Last(g, c, v, b, z)) -> We.Goes(N.Turn{g, x, s, r0, e0, wd}, a, r, bs, b, z):
  match h:
    case Inl{h}:
      behind(g, x, s, r0, e0, wd, a, r, bs, c, i, v, b, z, True{}, h, k)
    case Inr{h}:
      behind(g, x, s, r0, e0, wd, a, r, bs, c, i, v, b, z, False{}, h, k)

# A task before that of the first lane is not its own
def runs.no(+m: Nat, +e: {m == 0n : Nat}, +h: {Nat.is_eq(m, 0n) == False{} : Bool}) -> Empty:
  K.ft(Empty, (%e : {Nat.is_eq(_, 0n) == False{} : Bool}; h))

def parked(t: S.Task, +rest: We.Tasks(), +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, -X: Data, +o: S.All.once(Wn.All(Con{t, rest}, Wn.Runs(0n, own, e, es), ys, ss, ck))) -> We.When.runs(Wn.All(Con{t, rest}, Wn.Runs(0n, own, e, es), ys, ss, ck), X):
  match t:
    case S.Task{None{}, S.Hand.runs{+m}, +p, +fs}:
      Empty.absurd(X, runs.no(m, Sl.lead(Wn.All(Con{S.Task{None{}, S.Hand.runs{m}, p, fs}, rest}, Wn.Runs(0n, own, e, es), ys, ss, ck), o),
        Gn.other.task(S.Task{None{}, S.Hand.runs{m}, p, fs}, 0n, Wn.At(rest, Wn.Runs(0n, own, e, es), ys), Gn.has(rest, 0n, own, e, es, ys), Wn.lanes.of(Wn.All(Con{S.Task{None{}, S.Hand.runs{m}, p, fs}, rest}, Wn.Runs(0n, own, e, es), ys, ss, ck), o))))
    case S.Task{Some{+w}, S.Hand.runs{+m}, +p, +fs}:
      Empty.absurd(X, Sl.lead(Wn.All(Con{S.Task{Some{w}, S.Hand.runs{m}, p, fs}, rest}, Wn.Runs(0n, own, e, es), ys, ss, ck), o))
    case S.Task{_, S.Hand.parks{}, _, _}:
      Unit{}
    case S.Task{_, S.Hand.leaves{_}, _, _}:
      Unit{}
    case S.Task{_, S.Hand.left{}, _, _}:
      Unit{}

def of.own(own: Maybe<&2, S.Own>, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +n: Nat, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +r: Nat, +bs: Mm.Buffers, +o: S.All.once(Wn.All(Nil{}, Wn.Runs(0n, own, e, es), ys, ss, ck)),
  +f: Gw.Task.fits(N.Prog.blocks(g), Wn.Runs(0n, own, e, es)), +st: Gn.Stepped(N.Prog.blocks(g), own, c, e, n), +sm: Sl.Same(N.Prog.two(g), u, w), +sh: Sl.Keeps(N.Prog.two(g), u, w, G.At.short()), +sd: Wn.Stands(N.Prog.two(g), ck, u),
  b: L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, 0n, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(Nil{}, Wn.Runs(0n, own, c, es), ys, ss, ck), u), i, u)) -> We.Goes(N.Turn{g, x, s, r0, e0, wd}, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(Nil{}, Wn.Runs(0n, own, e, es), ys, ss, ck), w), w):
  match own:
    case None{}:
      +new = {Wn.All(Nil{}, Wn.Runs(0n, None{}, e, es), ys, ss, ck) : S.All}
      +old = {Wn.All(Nil{}, Wn.Runs(0n, None{}, c, es), ys, ss, ck) : S.All}
      +two = {N.Prog.two(g) : Nat}
      %Equal.sym(S.All, We.Seen(two, new, w), new, Wn.seen(two, Wn.At(Nil{}, Wn.Runs(0n, None{}, e, es), ys), ss, ck, w, Gn.stands(two, ck, u, w, Gn.ground(two, u, w, sm), sd))) : We.Goes(N.Turn{g, x, s, r0, e0, wd}, a, r, bs, _, w)
      behind.any(g, x, s, r0, e0, wd, a, r, bs, old, i, u, new, w, (%Wn.seen(two, Wn.At(Nil{}, Wn.Runs(0n, None{}, c, es), ys), ss, ck, u, sd) : L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, 0n, a, r, bs, _, i, u); b),
        last.nil(g, n, c, e, es, ys, ss, ck, u, w, o, st, f, Gn.words(two, new, u, w, w, sm, sh, Bc.kept(two, new, w))))
    case Some{+y}:
      Empty.absurd(We.Goes(N.Turn{g, x, s, r0, e0, wd}, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(Nil{}, Wn.Runs(0n, Some{y}, e, es), ys, ss, ck), w), w), Sl.lead(Wn.All(Nil{}, Wn.Runs(0n, Some{y}, e, es), ys, ss, ck), o))

def of(xs: We.Tasks(), +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +r: Nat, +bs: Mm.Buffers, +o: S.All.once(Wn.All(xs, Wn.Runs(0n, own, e, es), ys, ss, ck)),
  +f: Gw.Task.fits(N.Prog.blocks(g), Wn.Runs(0n, own, e, es)), +st: Gn.Stepped(N.Prog.blocks(g), own, c, e, n), +sm: Sl.Same(N.Prog.two(g), u, w), +sh: Sl.Keeps(N.Prog.two(g), u, w, G.At.short()), +sd: Wn.Stands(N.Prog.two(g), ck, u),
  b: L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, 0n, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(xs, Wn.Runs(0n, own, c, es), ys, ss, ck), u), i, u)) -> We.When.runs(Wn.All(xs, Wn.Runs(0n, own, e, es), ys, ss, ck), We.Goes(N.Turn{g, x, s, r0, e0, wd}, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(xs, Wn.Runs(0n, own, e, es), ys, ss, ck), w), w)):
  match xs:
    case Nil{}:
      of.own(own, g, x, s, r0, e0, wd, n, c, e, es, ys, ss, ck, i, u, w, a, r, bs, o, f, st, sm, sh, sd, b)
    case Con{+t, +rest}:
      parked(t, rest, own, e, es, ys, ss, ck, We.Goes(N.Turn{g, x, s, r0, e0, wd}, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(Con{t, rest}, Wn.Runs(0n, own, e, es), ys, ss, ck), w), w), o)

# LEMMA
def goes(l: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +xs: We.Tasks(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +i: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +r: Nat, +bs: Mm.Buffers, +o: S.All.once(Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck)),
  +f: Gw.Task.fits(N.Prog.blocks(g), Wn.Runs(l, own, e, es)), h: Bc.Counted(g, l, cs, ck, own, c, e, n, u, w),
  b: L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(xs, Wn.Runs(l, own, c, es), ys, ss, ck), u), i, u)) -> L.Either.lane(l, We.When.runs(Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), We.Goes(N.Turn{g, x, s, r0, e0, wd}, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), w), w)), Unit):
  match l h:
    case 0n Tuple{Tuple{+hl, +ro}, Tuple{+st, Tuple{+k, +sd}}}:
      of(xs, g, x, s, r0, e0, wd, n, own, c, e, es, ys, ss, ck, i, u, w, a, r, bs, o, f, st, Jc.same(g, 0n, cs, u, w, hl, ro, k), Jc.link(0n, g, cs, u, w, G.At.short(), hl, ro, {==}, k), sd, b)
    case 1n+_ _:
      Unit{}
