# Behind a turn inside a function the lane is in its call, and at no start
# ========================================================================
#
# LEMMA still gives Still of ./lanes_hops_clear.bend for a turn that is Inside (./lanes_hops.bend), from two facts that the texts do not say yet (number 11 of handover/worker/round.txt):
#
#   Strong   Stays.vars of ../../Machine/proofs/host/more.bend without its first case: also behind a question or a trap the lane is in its call, and at no start
#   Listed   the starts that ak has (Asks.starts) are those of each function of the program
#
# LEMMA clear gives Want.clear for the way Hops, from these two and Want.alone.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/same.bend as Sm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/host/more.bend as Mo
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../../shared/place.bend as Pl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_hops.bend as Hs
import ./lanes_hops_clear.bend as Hc

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The two facts
# -------------

def Strong(+ss: Vs(), +ws: Vs()) -> Bool:
  Bool.not(Mo.Is(Mo.Var(ws, Ma.Sp()), 0)) && Mo.Then(Mo.Is(Mo.Var(ws, Ma.Sp()), 1), Bool.not(Mo.Among(ss, Mo.Var(ws, Ma.Pc()))))

def Listed.at(m: Mu(), +ss: Vs()) -> Bool:
  match m:
    case Some{+at}:
      Mo.Among(ss, Some{U32.inc(at)})
    case None{}:
      True{}

def Listed(fs: List<&2, Nt.Fun>, +ps: Pl.Places, +ss: Vs()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Nt.Fun{+g, _, _}, rest}:
      Listed.at(Pl.Places.get(ps, Lk.Fn.key(g), 5), ss) && Listed(rest, ps, ss)

# The starts of fns
# -----------------

def listed.if(b: Bool, +d: Nt.Fun, +rest: P.Fs(), +g: Nt.Fn, +f: Nt.Fn, +ps: Pl.Places, +ss: Vs(), +i: {Nt.Fn.is_eq(g, f) == b : Bool}, +h: {Listed.at(Pl.Places.get(ps, Lk.Fn.key(g), 5), ss) == True{} : Bool},
  r: {Maybe.is_some(&2, Nt.Fun, Nt.Fun.find(rest, f)) == True{} : Bool} -> {Listed.at(Pl.Places.get(ps, Lk.Fn.key(f), 5), ss) == True{} : Bool}, e: {Maybe.is_some(&2, Nt.Fun, Nt.Fun.find.if(b, d, u => Nt.Fun.find(rest, f))) == True{} : Bool}) -> {Listed.at(Pl.Places.get(ps, Lk.Fn.key(f), 5), ss) == True{} : Bool}:
  match b:
    case True{}:
      %Sm.fn.eq(g, f, i) : {Listed.at(Pl.Places.get(ps, Lk.Fn.key(_), 5), ss) == True{} : Bool}
      h
    case False{}:
      r(e)

def listed.of(fs: P.Fs(), +ps: Pl.Places, +ss: Vs(), +f: Nt.Fn, +h: {Listed(fs, ps, ss) == True{} : Bool}, e: {Maybe.is_some(&2, Nt.Fun, Nt.Fun.find(fs, f)) == True{} : Bool}) -> {Listed.at(Pl.Places.get(ps, Lk.Fn.key(f), 5), ss) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.ff({Listed.at(Pl.Places.get(ps, Lk.Fn.key(f), 5), ss) == True{} : Bool}, e)
    case Con{Nt.Fun{+g, +m, +c}, +rest}:
      +a = Listed.at(Pl.Places.get(ps, Lk.Fn.key(g), 5), ss)
      listed.if(Nt.Fn.is_eq(g, f), Nt.Fun{g, m, c}, rest, g, f, ps, ss, {==}, K.and.l(a, Listed(rest, ps, ss), h), e2 => listed.of(rest, ps, ss, f, K.and.r(a, Listed(rest, ps, ss), h), e2), e)

# pc is not among the starts that ak has: so no function that is listed is there
def place.no(m: Mu(), +ss: Vs(), +pc: U32, +b: Bool, +eb: {N.Place.is(m, pc) == b : Bool}, +h: {Listed.at(m, ss) == True{} : Bool}, +no: {Mo.Among(ss, Some{pc}) == False{} : Bool}) -> {b == False{} : Bool}:
  match m b:
    case None{} _:
      Equal.sym(Bool, False{}, b, eb)
    case Some{+at} False{}:
      {==}
    case Some{+at} True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Mo.Among(ss, Some{U32.inc(at)}), False{}, Equal.sym(Bool, Mo.Among(ss, Some{U32.inc(at)}), True{}, h), (%U32p.u32.eq(pc, U32.inc(at), eb) : {Mo.Among(ss, Some{_}) == False{} : Bool}; no)))

def or.no(a: Bool, b: Bool, x: {a == False{} : Bool}, y: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, x)
    case False{}:
      y

def starts.no(fns: List<&2, Nt.Fn>, +fs: P.Fs(), +ps: Pl.Places, +ss: Vs(), +pc: U32, +kn: {Wy.Known(fns, fs) == True{} : Bool}, +li: {Listed(fs, ps, ss) == True{} : Bool}, +no: {Mo.Among(ss, Some{pc}) == False{} : Bool}) -> {N.Starts.at(fns, ps, pc) == False{} : Bool}:
  match fns:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +at = Pl.Places.get(ps, Lk.Fn.key(f), 5)
      +so = Maybe.is_some(&2, Nt.Fun, Nt.Fun.find(fs, f))
      or.no(N.Place.is(at, pc), N.Starts.at(rest, ps, pc), place.no(at, ss, pc, N.Place.is(at, pc), {==}, listed.of(fs, ps, ss, f, li, K.and.l(so, Wy.Known(rest, fs), kn)), no), starts.no(rest, fs, ps, ss, pc, K.and.r(so, Wy.Known(rest, fs), kn), li, no))

def Listed.nums(n: Lr.Nums, +fs: P.Fs(), +ss: Vs()) -> Bool:
  match n:
    case Lr.Nums{+ps, _, _}:
      Listed(fs, ps, ss)

def nums.no(n: Lr.Nums, +fns: List<&2, Nt.Fn>, +fs: P.Fs(), +ss: Vs(), +pc: U32, +kn: {Wy.Known(fns, fs) == True{} : Bool}, +li: {Listed.nums(n, fs, ss) == True{} : Bool}, +no: {Mo.Among(ss, Some{pc}) == False{} : Bool}) -> {N.Starts.nums(n, fns, pc) == False{} : Bool}:
  match n:
    case Lr.Nums{+ps, _, _}:
      starts.no(fns, fs, ps, ss, pc, kn, li, no)

# The lane behind the turn
# ------------------------

# a turn inside a function, and Strong behind it
def In(+q: Ck.Rule, +ak: Mo.Asks, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Hs.Inside(q, ak, two, d, v, d1, u), Hp.Ex(Vs(), ws => Gc.And(S.Vars.cpu(ws, d1), {Strong(Mo.Asks.starts(ak), ws) == True{} : Bool})))

# one: the stack is that of the call. a: pc is among the starts
def enters.no(one: Bool, a: Bool, +st: Bool, e: {Mo.Then(one, Bool.not(a)) == True{} : Bool}, k: {a == False{} : Bool} -> {st == False{} : Bool}) -> {(one && st) == False{} : Bool}:
  match one a:
    case False{} _:
      {==}
    case True{} False{}:
      k({==})
    case True{} True{}:
      K.ff({st == False{} : Bool}, e)

def not.yes(b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, e)
    case False{}:
      {==}

def still.of(d1: S.Cpu, +n: Lr.Nums, +fns: List<&2, Nt.Fn>, +fs: P.Fs(), +ss: Vs(), +ws: Vs(), +kn: {Wy.Known(fns, fs) == True{} : Bool}, +li: {Listed.nums(n, fs, ss) == True{} : Bool}, +c: S.Vars.cpu(ws, d1), +h: {Strong(ss, ws) == True{} : Bool}) -> Hc.Still(n, fns, d1):
  match d1 c:
    case S.Cpu{+pc, _, _, +sp, _} Tuple{+hp, Tuple{_, Tuple{_, Tuple{+hs, _}}}}:
      +q = {(%hp : {(Bool.not(Mo.Is(Some{sp}, 0)) && Mo.Then(Mo.Is(Some{sp}, 1), Bool.not(Mo.Among(ss, _)))) == True{} : Bool}; (%hs : {(Bool.not(Mo.Is(_, 0)) && Mo.Then(Mo.Is(_, 1), Bool.not(Mo.Among(ss, Mo.Var(ws, Ma.Pc()))))) == True{} : Bool}; h)) :
        {(Bool.not(U32.is_eq(sp, 0)) && Mo.Then(U32.is_eq(sp, 1), Bool.not(Mo.Among(ss, Some{pc})))) == True{} : Bool}}
      +a = Bool.not(U32.is_eq(sp, 0))
      +b = Mo.Then(U32.is_eq(sp, 1), Bool.not(Mo.Among(ss, Some{pc})))
      (enters.no(U32.is_eq(sp, 1), Mo.Among(ss, Some{pc}), N.Starts.nums(n, fns, pc), K.and.r(a, b, q), no => nums.no(n, fns, fs, ss, pc, kn, li, no)), not.yes(U32.is_eq(sp, 0), K.and.l(a, b, q)))

# LEMMA
def still(+n: Lr.Nums, +fns: List<&2, Nt.Fn>, +fs: P.Fs(), +q: Ck.Rule, +ak: Mo.Asks, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +kn: {Wy.Known(fns, fs) == True{} : Bool}, +li: {Listed.nums(n, fs, Mo.Asks.starts(ak)) == True{} : Bool}, h: In(q, ak, two, d, v, d1, u)) -> Hc.Still(n, fns, d1):
  (_, (+ws, (+c, +st))) = h
  still.of(d1, n, fns, fs, Mo.Asks.starts(ak), ws, kn, li, c, st)

# The way
# -------

# Hops with Strong behind each turn inside a function
def Firm(as: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Hs.Over(a, x, q, ev)
    case Con{Tr.Act.host{+w}, rest}:
      Firm(rest, a, q, ak, ev, two, x, d, w)
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Firm(rest, a, q, ak, ev, two, x, d1, u)
    case Con{Tr.Act.turn{}, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.Alt(Gc.And(In(q, ak, two, d, v, d1, u), Firm(rest, a, q, ak, ev, two, x, d1, u)),
        Hp.Ex(Isq.How, how => Hp.Ex(Hs.Spot, y => Hp.Ex(Nt.Ins, c => Gc.And(Gc.And(Hs.Spot.code(x, c, q, ev), Hs.Gone(how, y, ev, Hs.Spot.tags(x, c, q, ev))), Gc.And(Gc.And(Hs.Jump(how, q, ak, I.Env.n(I.Env.at(ev, Hs.Spot.f(x))), two, d, v, d1, u), Hs.Spot.begins(y, ev, d1, u)), Firm(rest, a, q, ak, ev, two, y, d1, u)))))))))

# PREMISE, STATE: with number 11 Firm is Hops, as Inside says Strong then
def Firm.law() -> Type:
  @+as: Tr.Acts() -> @+a: Wk.Aim -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+ev: I.Env -> @+two: Nat -> @+x: Hs.Spot -> @+d: S.Cpu -> @+v: Mm.Buffers -> Hs.Hops(as, a, q, ak, ev, two, x, d, v) -> Firm(as, a, q, ak, ev, two, x, d, v)

def told(as: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: List<&2, Nt.Fn>, +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers, +kn: {Wy.Known(fns, I.Env.fs(ev)) == True{} : Bool}, +li: {Listed.nums(I.Env.n(ev), I.Env.fs(ev), Mo.Asks.starts(ak)) == True{} : Bool}, h: Firm(as, a, q, ak, ev, two, x, d, v)) -> Hc.Told(as, a, q, ak, ev, two, fns, x, d, v):
  match as h:
    case Nil{} h0:
      h0
    case Con{Tr.Act.host{+w}, +rest} h0:
      told(rest, a, q, ak, ev, two, fns, x, d, w, kn, li, h0)
    case Con{Tr.Act.bulk{+d1, +u}, +rest} h0:
      told(rest, a, q, ak, ev, two, fns, x, d1, u, kn, li, h0)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inl{Tuple{+y, r}}}}:
      (d1, (u, Inl{((K.p2.fst(Hs.Inside(q, ak, two, d, v, d1, u), Hp.Ex(Vs(), ws => Gc.And(S.Vars.cpu(ws, d1), {Strong(Mo.Asks.starts(ak), ws) == True{} : Bool})), y), still(I.Env.n(ev), fns, I.Env.fs(ev), q, ak, two, d, v, d1, u, kn, li, y)), told(rest, a, q, ak, ev, two, fns, x, d1, u, kn, li, r))}))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Inr{Tuple{+how, Tuple{+y, Tuple{+c, Tuple{+go, Tuple{+j, r}}}}}}}}:
      (d1, (u, Inr{(how, (y, (c, (go, (j, told(rest, a, q, ak, ev, two, fns, y, d1, u, kn, li, r))))))}))

def known(+a: Wk.Aim, +ev: I.Env, +fns: List<&2, Nt.Fn>, +f: Nt.Fn, +us: Bl.Words(), +nf: Nat, +s: Nt.State, h: Wy.Want.alone(Some{fns}, a, ev, f, us, nf, s)) -> {Wy.Known(fns, I.Env.fs(ev)) == True{} : Bool}:
  (_, (e, _)) = h
  e

# LEMMA
def clear(firm: Firm.law(), +bs: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +fns: List<&2, Nt.Fn>, +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +st: I.St, +oks: List<&2, Bool>, +z: S.Cpu, +v: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +al: Wy.Want.alone(Some{fns}, a, ev, f, us, nf, I.St.nt(st, ev, oks)),
  +li: {Listed.nums(I.Env.n(ev), I.Env.fs(ev), Mo.Asks.starts(ak)) == True{} : Bool}, h: Hs.Hops(bs, a, q, ak, ev, two, Hs.Spot{nf, f, us, st, oks}, z, v), t: Tr.Track(bs, two, z, v, z2, u, hs), fr: Wy.Far(a, bs), m: Wy.Meets(a, ev, two, z2, u)) -> Wy.Want.clear(Some{fns}, a, ev, two, z, v, bs):
  +kn = {known(a, ev, fns, f, us, nf, I.St.nt(st, ev, oks), al) : {Wy.Known(fns, I.Env.fs(ev)) == True{} : Bool}}
  Hc.clear(bs, a, q, ak, ev, two, fns, nf, f, us, st, oks, z, v, z2, u, hs, al, told(bs, a, q, ak, ev, two, fns, Hs.Spot{nf, f, us, st, oks}, z, v, kn, li, firm(bs)(a)(q)(ak)(ev)(two)(Hs.Spot{nf, f, us, st, oks})(z)(v)(h)), t, fr, m)
