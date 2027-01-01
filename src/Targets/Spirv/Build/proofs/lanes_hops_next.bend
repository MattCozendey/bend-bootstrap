# The next function of a way, in the run of Native
# ================================================
#
# For ./lanes_hops_clear.bend. Hops of ./lanes_hops.bend has the run of the code by the rule, with the words of the gotos; Want.alone of ./lanes_ways.bend has the run of Native. LEMMA run.of: the function that comes in the first is the one that comes in the
# second. LEMMA next: so it is the next one of Alone.run, or the aim. LEMMA falls: a way that comes to an aim with j steps begins with j steps or more.
#
# The machine is at the start of one of fns only when it is at the start of a function with the place of one. Apart says that the functions fns have no place of another function of the program. LEMMA enters.no.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hits.bend as Ch
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ../../../../Compiler/Native/proofs/checked_same.bend as Cs
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/same.bend as Sm
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../../shared/place.bend as Pl
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_ways.bend as Wy
import ./lanes_hops.bend as Hs
import ./lanes_hops_goes.bend as Go
import ./lane_twice.bend as Tw
import ./lane_live.bend as Lv

def Fns() -> Data:
  List<&2, Nt.Fn>

def Mu() -> Data:
  Maybe<&2, U32>

# The places of the functions
# ---------------------------

# both are at one place
def Meet(+a: Mu(), b: Mu()) -> Bool:
  match b:
    case Some{+at}:
      N.Place.is(a, U32.inc(at))
    case None{}:
      False{}

# each of fns is g, or it is at another place
def Off.at(fns: Fns(), +ps: Pl.Places, +g: Nt.Fn) -> Bool:
  match fns:
    case Nil{}:
      True{}
    case Con{+f, rest}:
      (Nt.Fn.is_eq(f, g) || Bool.not(Meet(Pl.Places.get(ps, Lk.Fn.key(f), 5), Pl.Places.get(ps, Lk.Fn.key(g), 5)))) && Off.at(rest, ps, g)

def Off(n: Lr.Nums, +fns: Fns(), +g: Nt.Fn) -> Bool:
  match n:
    case Lr.Nums{+ps, _, _}:
      Off.at(fns, ps, g)

# no function of the program is at the place of another one that is in fns
def Apart(fs: List<&2, Nt.Fun>, +n: Lr.Nums, +fns: Fns()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Nt.Fun{+g, _, _}, rest}:
      Off(n, fns, g) && Apart(rest, n, fns)

def off.if(hit: Bool, +d: Nt.Fun, +rest: List<&2, Nt.Fun>, +g: Nt.Fn, +f: Nt.Fn, +n: Lr.Nums, +fns: Fns(), +eh: {Nt.Fn.is_eq(g, f) == hit : Bool}, +h: {Off(n, fns, g) == True{} : Bool}, r: {Maybe.is_some(&2, Nt.Fun, Nt.Fun.find(rest, f)) == True{} : Bool} -> {Off(n, fns, f) == True{} : Bool},
  e: {Maybe.is_some(&2, Nt.Fun, Nt.Fun.find.if(hit, d, _ => Nt.Fun.find(rest, f))) == True{} : Bool}) -> {Off(n, fns, f) == True{} : Bool}:
  match hit:
    case True{}:
      %Sm.fn.eq(g, f, eh) : {Off(n, fns, _) == True{} : Bool}
      h
    case False{}:
      r(e)

def off.of(fs: List<&2, Nt.Fun>, +n: Lr.Nums, +fns: Fns(), +f: Nt.Fn, +h: {Apart(fs, n, fns) == True{} : Bool}, e: {Maybe.is_some(&2, Nt.Fun, Nt.Fun.find(fs, f)) == True{} : Bool}) -> {Off(n, fns, f) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.ff({Off(n, fns, f) == True{} : Bool}, e)
    case Con{Nt.Fun{+g, +m, +c}, +rest}:
      off.if(Nt.Fn.is_eq(g, f), Nt.Fun{g, m, c}, rest, g, f, n, fns, {==}, K.and.l(Off(n, fns, g), Apart(rest, n, fns), h), e2 => off.of(rest, n, fns, f, K.and.r(Off(n, fns, g), Apart(rest, n, fns), h), e2), e)

def some.code(d: Maybe<&2, Nt.Fun>, +n: Nat, +c: Nt.Ins, e: {Nt.Fun.code(d, n) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Maybe.is_some(&2, Nt.Fun, d) == True{} : Bool}:
  match d:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Nt.Ins, {False{} == True{} : Bool}, c, e)

def step.no(a: Bool, b: Bool, +p: Bool, +q: Bool, h: {((a || Bool.not(b)) && p) == True{} : Bool}, o: {(a || q) == False{} : Bool}) -> Gc.And({b == False{} : Bool}, Gc.And({p == True{} : Bool}, {q == False{} : Bool})):
  match a b:
    case True{} _:
      K.ft(Gc.And({b == False{} : Bool}, Gc.And({p == True{} : Bool}, {q == False{} : Bool})), o)
    case False{} True{}:
      K.ff(Gc.And({True{} == False{} : Bool}, Gc.And({p == True{} : Bool}, {q == False{} : Bool})), h)
    case False{} False{}:
      ({==}, (h, o))

def or.no(a: Bool, +b: Bool, h: {a == False{} : Bool}, k: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{}:
      k

def starts.step(+b: Bool, +p: Bool, +q: Bool, +r: Bool, h: Gc.And({b == False{} : Bool}, Gc.And({p == True{} : Bool}, {q == False{} : Bool})), k: {p == True{} : Bool} -> {q == False{} : Bool} -> {r == False{} : Bool}) -> {(b || r) == False{} : Bool}:
  (e1, (e2, e3)) = h
  or.no(b, r, e1, k(e2)(e3))

def starts.no(fns: Fns(), +ps: Pl.Places, +g: Nt.Fn, +at: U32, +e: {Pl.Places.get(ps, Lk.Fn.key(g), 5) == Some{at} : Mu()}, +h: {Off.at(fns, ps, g) == True{} : Bool}, +o: {Wy.Fns.has(fns, g) == False{} : Bool}) -> {N.Starts.at(fns, ps, U32.inc(at)) == False{} : Bool}:
  match fns:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      starts.step(N.Place.is(Pl.Places.get(ps, Lk.Fn.key(f), 5), U32.inc(at)), Off.at(rest, ps, g), Wy.Fns.has(rest, g), N.Starts.at(rest, ps, U32.inc(at)),
        step.no(Nt.Fn.is_eq(f, g), N.Place.is(Pl.Places.get(ps, Lk.Fn.key(f), 5), U32.inc(at)), Off.at(rest, ps, g), Wy.Fns.has(rest, g), (%e : {((Nt.Fn.is_eq(f, g) || Bool.not(Meet(Pl.Places.get(ps, Lk.Fn.key(f), 5), _))) && Off.at(rest, ps, g)) == True{} : Bool}; h), o),
        h2 => o2 => starts.no(rest, ps, g, at, e, h2, o2))

# LEMMA
def enters.no(n: Lr.Nums, +fns: Fns(), +g: Nt.Fn, +at: U32, +e: Lr.Place.at(n, g, at), +h: {Off(n, fns, g) == True{} : Bool}, +o: {Wy.Fns.has(fns, g) == False{} : Bool}) -> {N.Starts.nums(n, fns, U32.inc(at)) == False{} : Bool}:
  match n:
    case Lr.Nums{+ps, _, _}:
      starts.no(fns, ps, g, at, e, h, o)

# The run
# -------

# the word of the goto stands in front of the function; without it the result is the tail
def plain.of(how: Isq.How, +g: Nt.Fn, +p: Nat, +vs: Bl.Words(), +t: I.St, +oks: List<&2, Bool>, +ev: I.Env, +r: Nt.Res, h: Hs.Gone(how, Hs.Spot{p, g, vs, t, oks}, ev, r)) -> {Tg.Plain(r) == Ho.tail(p, g, vs, I.St.nt(t, ev, oks)) : Nt.Res}:
  match how:
    case Isq.How.jump{+f}:
      Equal.cong(Nt.Res, Nt.Res, z => Tg.Plain(z), r, Ho.tail(p, g, vs, I.St.nt(t, ev, oks)), K.p2.snd({f == Cd.Word32.fn{g} : Cd.Word32}, {r == Ho.tail(p, g, vs, I.St.nt(t, ev, oks)) : Nt.Res}, h))
    case Isq.How.goto{+x}:
      Equal.cong(Nt.Res, Nt.Res, z => Tg.Plain(z), r, Tg.gone(p, x, g, vs, I.St.nt(t, ev, oks)), h)

# LEMMA
def run.of(+how: Isq.How, +q: Ck.Rule, +ev: I.Env, +nf: Nat, +c: Nt.Ins, +us: Bl.Words(), +s: Nt.State, +g: Nt.Fn, +p: Nat, +vs: Bl.Words(), +t: I.St, +oks: List<&2, Bool>, +h: Hs.Gone(how, Hs.Spot{p, g, vs, t, oks}, ev, Tg.run(q, nf, c, us, s, I.Env.fs(ev)))) ->
  {Ho.run(nf, c, us, s, I.Env.fs(ev)) == Ho.tail(p, g, vs, I.St.nt(t, ev, oks)) : Nt.Res}:
  +fs = I.Env.fs(ev)
  +a = Hoc.run(q, nf, c, us, s, fs)
  +r = Ho.tail(p, g, vs, I.St.nt(t, ev, oks))
  +e = {Equal.trans(Nt.Res, a, Tg.Plain(Tg.run(q, nf, c, us, s, fs)), r, Tg.plain(q, nf, c, us, s, fs), plain.of(how, g, p, vs, t, oks, ev, Tg.run(q, nf, c, us, s, fs), h)) : {a == r : Nt.Res}}
  Equal.trans(Nt.Res, Ho.run(nf, c, us, s, fs), a, r, Equal.sym(Nt.Res, a, Ho.run(nf, c, us, s, fs), Lv.one.of(a, Ho.run(nf, c, us, s, fs), (%Equal.sym(Nt.Res, a, r, e) : {Cs.Bad(_) == False{} : Bool}; {==}), Ch.hops(q, nf, c, us, s, fs))), e)

# nothing is asked of the code
def by.none(c: Nt.Ins) -> Go.By(c, None{}):
  match c:
    case Nt.Ins.let{_, d}:
      by.none(d)
    case Nt.Ins.cell{_, _, d}:
      by.none(d)
    case Nt.Ins.store{_, _, _, d}:
      by.none(d)
    case Nt.Ins.set{_, _, d}:
      by.none(d)
    case Nt.Ins.put{_, _, _, d}:
      by.none(d)
    case Nt.Ins.grow{_, d}:
      by.none(d)
    case Nt.Ins.flat_get{_, d}:
      by.none(d)
    case Nt.Ins.flat_set{_, _, d}:
      by.none(d)
    case Nt.Ins.flat_grow{_, d}:
      by.none(d)
    case Nt.Ins.call{_, _, d}:
      by.none(d)
    case Nt.Ins.fix{_, _, _, _, _, _, d}:
      by.none(d)
    case Nt.Ins.if{_, _, _, a, b}:
      (by.none(a), by.none(b))
    case Nt.Ins.jump{_, _}:
      Unit{}
    case Nt.Ins.goto{_, _}:
      Unit{}
    case Nt.Ins.ret{_}:
      Unit{}
    case Nt.Ins.trap{}:
      Unit{}

def low.of(how: Isq.How, +g: Nt.Fn, +p: Nat, +vs: Bl.Words(), +t: I.St, +oks: List<&2, Bool>, +ev: I.Env, +r: Nt.Res, +n: Nat, h: Hs.Gone(how, Hs.Spot{p, g, vs, t, oks}, ev, r), k: Go.Low(r, n)) -> Gc.Le(1n+p, n):
  match how h:
    case Isq.How.jump{_} Tuple{_, +e}:
      (%e : Go.Low(_, n); k)
    case Isq.How.goto{_} +e:
      (%e : Go.Low(_, n); k)

# LEMMA: the next function has fewer steps
def less(+how: Isq.How, +q: Ck.Rule, +ev: I.Env, +nf: Nat, +c: Nt.Ins, +us: Bl.Words(), +s: Nt.State, +g: Nt.Fn, +p: Nat, +vs: Bl.Words(), +t: I.St, +oks: List<&2, Bool>, +h: Hs.Gone(how, Hs.Spot{p, g, vs, t, oks}, ev, Tg.run(q, nf, c, us, s, I.Env.fs(ev)))) -> Gc.Le(1n+p, nf):
  +r = Tg.run(q, nf, c, us, s, I.Env.fs(ev))
  low.of(how, g, p, vs, t, oks, ev, r, nf, h, K.p2.fst(Go.Low(r, nf), Go.Left(r, None{}), Go.goes(None{}, q, nf, c, us, s, I.Env.fs(ev), by.none(c), Unit{})))

# The next function of Alone.run
# ------------------------------

# g may come behind f with the words us, and the way goes on from it
def Goes(+fns: Fns(), +fs: P.Fs(), +f: Nt.Fn, +us: Bl.Words(), +e: Nt.Res, +m: Nat, +p: Nat, +g: Nt.Fn, +vs: Bl.Words(), +t: Nt.State) -> Data:
  Gc.And(Gc.Alt({Wy.Fns.has(fns, g) == False{} : Bool}, Hp.Ex(Nt.Wd, x => Hp.Ex(Bl.Words(), xs => Hp.Ex(Nt.Wd, w => Tw.Asked(fs, f, Con{x, xs}, w, us, g))))), Wy.Alone.run(m, fns, fs, p, g, vs, t, e))

# g is the next one, or it is the aim e
def Next(+fns: Fns(), +fs: P.Fs(), +f: Nt.Fn, +us: Bl.Words(), +e: Nt.Res, +p: Nat, +g: Nt.Fn, +vs: Bl.Words(), +t: Nt.State) -> Data:
  Gc.Alt(Hp.Ex(Nat, m => Goes(fns, fs, f, us, e, m, p, g, vs, t)), {Ho.tail(p, g, vs, t) == e : Nt.Res})

def same.run(+fs: P.Fs(), +nf: Nat, +us: Bl.Words(), +s: Nt.State, +c: Nt.Ins, +c2: Nt.Ins, +f: Nt.Fn, +r: Nt.Res, +r2: Nt.Res, +e1: {Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}, +e2: {Wk.Code(f, us, fs) == Some{c2} : Maybe<&2, Nt.Ins>}, +a: {Ho.run(nf, c, us, s, fs) == r : Nt.Res}, +b: {Ho.run(nf, c2, us, s, fs) == r2 : Nt.Res}) -> {r2 == r : Nt.Res}:
  +e = {K.some.inj(Nt.Ins, c2, c, Equal.trans(Maybe<&2, Nt.Ins>, Some{c2}, Wk.Code(f, us, fs), Some{c}, Equal.sym(Maybe<&2, Nt.Ins>, Wk.Code(f, us, fs), Some{c2}, e2), e1)) : {c2 == c : Nt.Ins}}
  K.trans3(Nt.Res, r2, Ho.run(nf, c2, us, s, fs), Ho.run(nf, c, us, s, fs), r, Equal.sym(Nt.Res, Ho.run(nf, c2, us, s, fs), r2, b), Equal.cong(Nt.Ins, Nt.Res, z => Ho.run(nf, z, us, s, fs), c2, c, e), a)

# LEMMA
def next(i: Nat, +fns: Fns(), +fs: P.Fs(), +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +s: Nt.State, +e: Nt.Res, +c: Nt.Ins, +p: Nat, +g: Nt.Fn, +vs: Bl.Words(), +t: Nt.State, +ec: {Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}, +er: {Ho.run(nf, c, us, s, fs) == Ho.tail(p, g, vs, t) : Nt.Res}, h: Wy.Alone.run(i, fns, fs, nf, f, us, s, e)) -> Next(fns, fs, f, us, e, p, g, vs, t):
  match i h:
    case 0n Tuple{+c2, Tuple{+e1, +e2}}:
      Inr{same.run(fs, nf, us, s, c2, c, f, e, Ho.tail(p, g, vs, t), e1, ec, e2, er)}
    case 1n+(+m) Tuple{+c2, Tuple{+j, Tuple{+g2, Tuple{+ws, Tuple{+t2, Tuple{+e1, Tuple{+e2, +h}}}}}}}:
      Inl{(m, Lv.same(a => b => d => l => Goes(fns, fs, f, us, e, m, a, b, d, l), j, g2, ws, t2, p, g, vs, t, same.run(fs, nf, us, s, c, c2, f, Ho.tail(p, g, vs, t), Ho.tail(j, g2, ws, t2), ec, e1, er, e2), h))}

def code.up(+q: Ck.Rule, +f: Nt.Fn, +us: Bl.Words(), +fs: P.Fs(), +c: Nt.Ins, e: {Wr.Code(q, f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}:
  Hoc.up(q, fs, f, List.length(&2, Nt.Wd, us), c, e)

# a function that goes on is in the program
def known(i: Nat, +fns: Fns(), +fs: P.Fs(), +nf: Nat, +f: Nt.Fn, +us: Bl.Words(), +s: Nt.State, +e: Nt.Res, h: Wy.Alone.run(i, fns, fs, nf, f, us, s, e)) -> {Maybe.is_some(&2, Nt.Fun, Nt.Fun.find(fs, f)) == True{} : Bool}:
  match i h:
    case 0n Tuple{+c, Tuple{+e1, _}}:
      some.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us), c, e1)
    case 1n+_ Tuple{+c, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e1, _}}}}}}:
      some.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us), c, e1)
