# collector of a lane: Room.code, and how a collection of a lane ends
# ===================================================================
#
# As gc_room.bend, with the places q of the lane in registers in place of those of the layout, and with cells ks that stay: the shown
# ones. A run that counts the memory (Sp.Lim.most) is one of a single lane, whose places are those of the layout. Where there are
# more lanes, a collection may end for want of memory, and the first lane goes back to its checkpoint.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_pass.bend as Ps
import ./gc_move.bend as Mv
import ./gc_inv.bend as In
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_sim.bend as Se
import ./gc_room.bend as Rm
import ./gc_core.bend as Cr
import ./gc_major.bend as Mj
import ./gc_went.bend as Gw
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh

# Places
# ------

def Start(q: R.Places) -> Nat:
  match q:
    case R.Places{start, _, _}:
      start

def Lim(q: R.Places) -> Nat:
  match q:
    case R.Places{_, lim, _}:
      lim

def Old(q: R.Places) -> Nat:
  match q:
    case R.Places{_, _, old}:
      old

# memory is counted only for one lane alone
def Alone(lq: Sp.Lim, +y: Rt.Layout, +q: R.Places) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, _}:
      {q == R.Places.of(y) : R.Places}

# how many roots there may be: the words of a function and the frames that the machine watches. Where memory is counted, there are no more than for one lane
def Few(+lq: Sp.Lim, +n: Nat) -> Data:
  Cr.Few(lq, n)

def few.ask(+lq: Sp.Lim, +n: Nat, h: Few(lq, n)) -> Sp.Le(n, U32.to_nat(Sp.Ask.most())):
  Mj.ask.few(lq, n, h)

# where memory is counted, the cells have no more words than a run may have. Sp.Lim.asks says it of the trees of the roots, but a frame that the machine watches is a part of
# the tree of another root: its cells are there once
def Within(lq: Sp.Lim, +z: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{l, _}:
      Sp.Le(z, l)

def within.le(lq: Sp.Lim, +x: Nat, +z: Nat, h: Within(lq, z), +le: Sp.Le(x, z)) -> Within(lq, x):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{+l, _} e:
      K.le.trans(x, z, l, le, e)

# and the function asks for no more words than one may ask for
def Asked(lq: Sp.Lim, +a: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, m}:
      Sp.Le(a, m)

def asked.of(lq: Sp.Lim, +xs: Sp.Tree, +a: Nat, h: Sp.Lim.asks(lq, xs, a)) -> Asked(lq, a):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} Tuple{_, e}:
      e

def asked.room(+y: Rt.Layout, lq: Sp.Lim, +a: Nat, +top: Nat, +full: Nat, +end: Nat, k: Asked(lq, a), lt: Sp.Le(1n+top, full)) -> Rm.Asks(y, lq, a, top, full, end):
  match lq k:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} ha:
      Inl{(ha, K.le.trans(top, 1n+top, full, K.le.succ(top, top, K.le.refl(top)), lt))}

# the state of a lane
def St(+m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>) -> Nt.State:
  R.State.wide(Hp.State.of(m, rg, g), xs)

def ne.sym(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      ne.sym(p, q)

def ne.up(+b: Nat, +s: Nat, h: Sp.Le(1n+s, b)) -> {Nat.is_eq(b, s) == False{} : Bool}:
  %ne.sym(s, b) : {_ == False{} : Bool}
  K.lt.ne(s, b, K.le.lt(s, b, h))

# a room at the end of the old space, which ends at top, does not end where the nursery does, so Rt.reserve can tell them apart; but for a stop, after which
# the old space may end before the nursery that was
def Apart(+y: Rt.Layout, +q: R.Places, +lim: Nat, +top: Nat) -> Data:
  Sp.Alt(Sp.And({Nat.is_eq(lim, Lim(q)) == False{} : Bool}, Sp.Le(Start(q), Nat.add(Rt.Layout.spare(y), Lim(q)))), Sp.Le(1n+top, Start(q)))

def apart.big(+y: Rt.Layout, +q: R.Places, +a: Nat, +top: Nat, +lt: Sp.Le(1n+Lim(q), Nat.add(a, Start(q))), +hs: Sp.Le(Start(q), Nat.add(Rt.Layout.spare(y), Lim(q))), o: Sp.Alt(Sp.Le(Start(q), top), Sp.Le(1n+top, Start(q)))) -> Apart(y, q, Nat.add(a, top), top):
  match o:
    case Inl{e}:
      Inl{(ne.up(Nat.add(a, top), Lim(q), K.le.trans(1n+Lim(q), Nat.add(a, Start(q)), Nat.add(a, top), lt, K.le.mono(a, Start(q), top, e))), hs)}
    case Inr{e}:
      Inr{e}

# as Sp.Regs.fit, with these places: the nursery may end in its spare words (S.Space.fit of Targets/Spirv/Build/proofs/lanes_state.bend)
def Fit(+y: Rt.Layout, +q: R.Places, rg: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>) -> Data:
  match rg:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _}:
      Sp.Alt(Sp.And({lim == Lim(q) : Nat}, Sp.And(Sp.Spots.fit(new, Start(q), hp), Sp.And(Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lim(q))),
          Sp.And(Sp.Regs.aged(from, to, old, Old(q), top), Sp.Le(top, end))))),
        Sp.And(Apart(y, q, lim, top), Sp.And(Sp.Le(Old(q), lim), Sp.And({new == Nil{} : List<&2, Sp.Spot>}, Sp.And(Sp.Regs.aged(from, to, old, Old(q), hp),
          Sp.And(Sp.Le(hp, Nat.add(Rt.Layout.spare(y), lim)), Sp.Le(Nat.add(Rt.Layout.spare(y), lim), end)))))))

# Since the start of a collection
# --------------------------------

# the memory before a collection, where the roots were in it, and how many words the cells of the lane had
type Was is Data:
  Was{m: List<&2, Nt.Wd>, r: Nat, words: Nat}

def Was.mem(was: Was) -> List<&2, Nt.Wd>:
  match was:
    case Was{m, _, _}:
      m

def Was.count(was: Was) -> Nat:
  match was:
    case Was{_, _, words}:
      words

# the shown cells have the words that they had, the roots are now at r, not before o, and each pointer that they reach has become what one function of words says.
# So a frame that the machine watches still has one address with the pointer to it in a word of the program
def Since(+o: Nat, +ks: List<&2, Sp.Spot>, was: Was, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +r: Nat) -> Data:
  match was:
    case Was{+m0, +r0, _}:
      Sp.And(Sp.Le(o, r), Sp.And(Sh.Stays(ks, m0, m), Gw.Went(xs, m0, r0, m, r)))

def stays.trans(+ks: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, a: Sh.Stays(ks, m, n), b: Sh.Stays(ks, n, o)) -> Sh.Stays(ks, m, o):
  (sa, ba) = a
  (sb, bb) = b
  (Kp.same.trans(ks, m, n, o, sa, sb), Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, o, Rt.Bottom.frame()), Hp.Mem.words(2n, n, Rt.Bottom.frame()), Hp.Mem.words(2n, m, Rt.Bottom.frame()), bb, ba))

# one step more, from m to n
def since.next(+o: Nat, +o2: Nat, +ks: List<&2, Sp.Spot>, was: Was, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +r: Nat, +n: List<&2, Nt.Wd>, +s: Nat, h: Since(o, ks, was, xs, m, r), le: Sp.Le(o2, s), st: Sh.Stays(ks, m, n), w: Gw.Went(xs, m, r, n, s)) -> Since(o2, ks, was, xs, n, s):
  match was h:
    case Was{+m0, +r0, _} Tuple{_, Tuple{a, b}}:
      (le, (stays.trans(ks, m0, m, n, a, st), Gw.trans(xs, m0, r0, m, r, n, s, b, w)))

def since.from(+o: Nat, +o2: Nat, +ks: List<&2, Sp.Spot>, was: Was, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +r: Nat, h: Since(o, ks, was, xs, m, r), le: Sp.Le(o2, r)) -> Since(o2, ks, was, xs, m, r):
  match was h:
    case Was{_, _, _} Tuple{_, t}:
      (le, t)

# the shown cells and the bottom frame have the words that they had
def Kept(+ks: List<&2, Sp.Spot>, was: Was, +m: List<&2, Nt.Wd>) -> Data:
  match was:
    case Was{+m0, _, _}:
      Sh.Stays(ks, m0, m)

def since.kept(+o: Nat, +ks: List<&2, Sp.Spot>, was: Was, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +r: Nat, h: Since(o, ks, was, xs, m, r)) -> Kept(ks, was, m):
  match was h:
    case Was{_, _, _} Tuple{_, Tuple{a, _}}:
      a

# The end of a collection
# -----------------------

def Topped(+q: R.Places, rg: Sp.Regs, +cs: List<&2, Sp.Spot>) -> Data:
  match rg:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, _, _}:
      Sp.And(Sp.Regs.aged(from, to, cs, Old(q), top), Sp.Alt({lim == Lim(q) : Nat}, Sp.Le(top, hp)))

# when dn is True, each word of the old space holds a tree, and the n roots at r are some of them
def Dense(dn: Bool, +q: R.Places, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +ks: List<&2, Sp.Spot>, +top: Nat, +n: Nat, +r: Nat, +xs: Sp.Tree) -> Data:
  match dn:
    case True{}:
      Hp.Ex(Sp.Tree, zs => Sp.And(Sh.Sees.list(zs, m, Nil{}, cs, ks, Old(q)), Sp.And({Nat.add(Sp.Tree.count(zs), Old(q)) == top : Nat}, Sp.And(Sp.Le(Old(q), r), Sp.And(Sp.Le(Nat.add(n, r), top), In.Parts(zs, xs))))))
    case False{}:
      Unit

# What a lane keeps: the places are q, the memory of arrays is fl, the shown cells ks have the words that they had before, and each pointer that the roots reach went as Since says, the engine was g0; and there is room for a words.
# When there is no more memory, the shown cells ks have their words too: ks may be any words outside of the nursery and before the old space, as those that a checkpoint needs. The old space itself
# may have moved then, when only the room for a words was refused
def Got.is(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Was, +g0: Hp.Eng, +xs: Sp.Tree, +a: Nat, e: Rm.Got) -> Data:
  match e:
    case Rm.Got.goes{+r, +m, +rg, +g, +cs}:
      Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sp.And(Since(Old(q), ks, was, xs, m, r), Sp.And(Fit(y, q, rg, Nil{}, cs), Sp.And({Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g),
        Sp.And(Sh.Sees.list(xs, m, Nil{}, cs, ks, r), Sp.And(Sp.Regs.room(rg, a), Sp.And(Sp.Lim.bounds(y, lq, rg), Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), r), Rm.Top(rg)), Sp.And(Topped(q, rg, cs), Sp.And(Sp.Le(Rm.Top(rg), Sp.Regs.end(rg)),
          Dense(dn, q, m, cs, ks, Rm.Top(rg), Sp.Tree.count(xs), r, xs)))))))))))))
    case Rm.Got.full{+m, _, +g}:
      Sp.And(En.Grown(g0, g), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, Sp.And(En.Stopped(y, g0, g), Kept(ks, was, m))))

# Rt.ensure in the state of a lane
def Reach(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.Alt(
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], St(m, r, g, xs), fs) == Nt.Res.ret{Nt.Wd.num{0n}, St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
      Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end), Sp.Le(e, end))))))),
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], St(m, r, g, xs), fs) == Nt.Res.ret{Nt.Wd.none{}, St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
      Sp.And(Sp.Le(1n+Sp.Regs.end(r), e), Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h))))))))

# there is none only when the address e is past the end
def reach.none(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +h: Hp.Eng, +end: Nat, run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], St(m, r, g, xs), fs) == Nt.Res.ret{Nt.Wd.none{}, St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
  pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h), +up: Sp.Le(Sp.Regs.end(r), end), +lt: Sp.Le(1n+end, e), why: En.Stopped(y, g, h), room: Re.Roomy(y, lq, g, e)) -> Reach(y, lq, k, e, m, r, g, xs, fs):
  match lq room:
    case Sp.Lim.none{} _:
      Inr{(h, (end, (run, (K.le.trans(1n+Sp.Regs.end(r), 1n+end, e, up, lt), (gr, ({==}, why))))))}
    case Sp.Lim.most{+l, +a0} Inl{there}:
      Se.no.both(Reach(y, Sp.Lim.most{l, a0}, k, e, m, r, g, xs, fs), end, e, lt, K.le.trans(e, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end, there, Re.grown.end(g, h, end, pg, gr)))
    case Sp.Lim.most{+l, +a0} Inr{Tuple{nil, rm}}:
      Re.stop.no(Reach(y, Sp.Lim.most{l, a0}, k, e, m, r, g, xs, fs), y, g, h, e, end, pg, lt, nil, rm, why)

def reach.alt(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +h: Hp.Eng, +end: Nat, +ok: Bool, to: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], St(m, r, g, xs), fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
  pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h), +up: Sp.Le(Sp.Regs.end(r), end), alt: Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, Sp.And(Sp.Le(1n+end, e), En.Stopped(y, g, h)))), room: Re.Roomy(y, lq, g, e)) -> Reach(y, lq, k, e, m, r, g, xs, fs):
  match alt:
    case Inl{(o, le)}:
      Inl{(h, (end, ((%o : {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], St(m, r, g, xs), fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res}; to), (pg, (gr, (up, le))))))}
    case Inr{(o, (lt, why))}:
      reach.none(y, lq, k, e, m, r, g, xs, fs, h, end, (%o : {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], St(m, r, g, xs), fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res}; to), pg, gr, up, lt, why, room)

# it does what it does without the registers xs, in a program f0 (lane_regs.bend: same)
def reach.wide(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>,
  same: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], St(m, r, g, xs), fs) == R.Res.wide(En.Ensure(k, e, m, r, g, f0), xs) : Nt.Res}, s: En.Ensured(y, k, e, m, r, g, f0), room: Re.Roomy(y, lq, g, e)) -> Reach(y, lq, k, e, m, r, g, xs, fs):
  (+h, (+end, (+ok, (run, (pg, (gr, (+up, alt))))))) = s
  reach.alt(y, lq, k, e, m, r, g, xs, fs, h, end, ok, Equal.trans(Nt.Res, Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], St(m, r, g, xs), fs), R.Res.wide(En.Ensure(k, e, m, r, g, f0), xs), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), St(m, Hp.Regs.ended(r, end), h, xs)}, same,
    Equal.cong(Nt.Res, Nt.Res, z => R.Res.wide(z, xs), En.Ensure(k, e, m, r, g, f0), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)}, run)), pg, gr, up, alt, room)

# Room.code
# ---------

# Rl.Room.code with the comparison that is right when a nursery starts in the spare words of the one before
def Room.code(+y: Rt.Layout) -> Nt.Ins:
  Rt.Lt(Nt.Exp.reg{Rl.Reg.lim()}, Rt.Plus(Nt.Exp.reg{Rl.Reg.start()}, Rt.L(1n)),
    Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(Rt.Reg(Nt.Reg.top()), Rt.L(1n)), Rt.N(Rt.Layout.spare(y)))], Rt.If1(Nt.Test.none{}, Rt.L(2n), Rt.Ret(Nt.Wd.none{}),
      Nt.Ins.set{Nt.Reg.hp(), Rt.Reg(Nt.Reg.top()), Nt.Ins.set{Nt.Reg.lim(), Rt.Plus(Rt.Reg(Nt.Reg.top()), Rt.L(1n)), Nt.Ins.ret{Rt.L(0n)}}})},
    Nt.Ins.ret{Rt.L(0n)})

def Room.fun(+y: Rt.Layout) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.room()}, 2n, Room.code(y)}

# the state before it: no cell is in the nursery, and the old space ends at top
def Rest.regs(+q: R.Places, s: Rm.Rest) -> Sp.Regs:
  match s:
    case Rm.Rest{from, to, top, full, end, next}:
      Sp.Regs{Start(q), Lim(q), from, to, top, full, end, next}

def Rest.is(+y: Rt.Layout, +q: R.Places, s: Rm.Rest, +lq: Sp.Lim, +g: Hp.Eng, +cs: List<&2, Sp.Spot>, +r: Nat, +xs: Sp.Tree, +a: Nat) -> Data:
  match s:
    case Rm.Rest{+from, +to, +top, +full, +end, _}:
      Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(Ft.Cap(Sp.Pages.most(), end), Sp.And(En.Engine(g), Sp.And(Sp.Regs.aged(from, to, cs, Old(q), top), Sp.And(Sp.Le(top, end),
        Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), Sp.And(Re.Bound(y, lq, g, full), Rm.Asks(y, lq, a, top, full, end))))))))

# the places: a nursery may start in the spare words after its end
def Places.fine(+y: Rt.Layout, +q: R.Places, +end: Nat) -> Data:
  Sp.And(Sp.Le(Start(q), Nat.add(Rt.Layout.spare(y), Lim(q))), Sp.Le(Start(q), end))

# when the end e finds no more memory, f holds
def Fell(e: Rm.Got, +f: Bool) -> Data:
  match e:
    case Rm.Got.goes{_, _, _, _, _}:
      Unit
    case Rm.Got.full{_, _, _}:
      {f == True{} : Bool}

def fell.unit(e: Rm.Got) -> Fell(e, True{}):
  match e:
    case Rm.Got.goes{_, _, _, _, _}:
      Unit{}
    case Rm.Got.full{_, _, _}:
      {==}

def fell.map(e: Rm.Got, +f: Bool, +h: Bool, to: {f == True{} : Bool} -> {h == True{} : Bool}, x: Fell(e, f)) -> Fell(e, h):
  match e x:
    case Rm.Got.goes{_, _, _, _, _} _:
      Unit{}
    case Rm.Got.full{_, _, _} y:
      to(y)

# there is no room at the end of the old space for a words and the spare ones
def Short(+y: Rt.Layout, +q: R.Places, +a: Nat, +s: Rm.Rest) -> Bool:
  Nat.is_le(1n+Sp.Regs.end(Rest.regs(q, s)), Rm.Room.arg(y, a, Rm.Rest.top(s)))

def Roomed(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Was, +k: Nat, +r: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.room()}, [Nt.Wd.adr{r}, Nt.Wd.num{a}], St(m, Rest.regs(q, s), g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Sp.And(Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e), Fell(e, Short(y, q, a, s)))))

# what is there before it: us are the registers from 8 on, was is what was there before the collection
def Before(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Was, +r: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree) -> Data:
  Sp.And(R.Placed(us, q), Sp.And(Alone(lq, y, q), Sp.And(Places.fine(y, q, Sp.Regs.end(Rest.regs(q, s))), Sp.And(Sh.Sees.list(xs, m, Nil{}, cs, ks, r), Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd},
    Sp.And(Since(Old(q), ks, was, xs, m, r), Sp.And(Dense(dn, q, m, cs, ks, Rm.Rest.top(s), Sp.Tree.count(xs), r, xs), Rest.is(y, q, s, lq, g, cs, r, xs, a))))))))

# the place start + a, and whether it is past the end of the nursery
def test.room(+m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +q: R.Places, +r: Nat, +a: Nat, +b: Bool, placed: R.Placed(us, q), fit: {Nt.Nat.fits(Nat.add(a, Start(q))) == True{} : Bool},
  h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{Lim(q)}, Nt.Wd.adr{Nat.add(a, Start(q))}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.test(St(m, rg, g, us), Nt.Test.lt{}, Nt.Exp.reg{Rl.Reg.lim()}, Rt.Plus(Nt.Exp.reg{Rl.Reg.start()}, Rt.L(1n)), [Nt.Wd.adr{r}, Nt.Wd.num{a}]) == Some{b} : Maybe<&2, Bool>}:
  match rg q placed fit h:
    case Sp.Regs{+hp, +l, +from, +to, +top, +full, +end, +next} R.Places{+start, +lim, +old} Tuple{e4, Tuple{e9, _}} f t:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(us, 4n), Some{Nt.Wd.adr{start}}, e4) : {Nt.Exp.test.run(Nt.Test.lt{}, Nt.Wds.get(us, 9n), Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{a}})) == Some{b} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(us, 9n), Some{Nt.Wd.adr{lim}}, e9) : {Nt.Exp.test.run(Nt.Test.lt{}, _, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{start}, Nt.Wd.num{a})) == Some{b} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{start}, Nt.Wd.num{a}), Some{Nt.Wd.adr{Nat.add(a, start)}}, O.plus(start, a, f)) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{lim}}, _) == Some{b} : Maybe<&2, Bool>}
      t

# The proof
# ---------

def places.of(+y: Rt.Layout, +q: R.Places, e: {q == R.Places.of(y) : R.Places}) -> {Old(q) == Rt.Layout.old(y) : Nat}:
  Equal.cong(R.Places, Nat, p => Old(p), q, R.Places.of(y), e)

def places.lim(+y: Rt.Layout, +q: R.Places, e: {q == R.Places.of(y) : R.Places}) -> {Lim(q) == Rt.Layout.lim(y) : Nat}:
  Equal.cong(R.Places, Nat, p => Lim(p), q, R.Places.of(y), e)

# the memory for a room at the end of the old space
def roomy(+y: Rt.Layout, +q: R.Places, lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +top: Nat, +full: Nat, +end: Nat, al: Alone(lq, y, q), pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, ot: Sp.Le(Old(q), top), b: Re.Bound(y, lq, g, full), k: Rm.Asks(y, lq, a, top, full, end)) ->
  Re.Roomy(y, lq, g, Nat.add(Rt.Layout.spare(y), Nat.add(a, top))):
  match lq al b k:
    case Sp.Lim.none{} _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} e +b0 +k0:
      Rm.roomy(y, Sp.Lim.most{l, a0}, g, a, top, full, end, pg, (%places.of(y, q, e) : Sp.Le(_, top); ot : Sp.Le(Rt.Layout.old(y), top)), b0, k0)

# the bounds of the registers when the nursery stays
def bounds.small(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, al: Alone(lq, y, q), +ot: Sp.Le(Old(q), top), b: Re.Bound(y, lq, g, full),
  k: Rm.Asks(y, lq, a, top, full, end)) -> Sp.Lim.bounds(y, lq, Sp.Regs{hp, Lim(q), from, to, top, full, end, next}):
  match lq al b k:
    case Sp.Lim.none{} _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} +e +b0 +k0:
      +old = Rt.Layout.old(y)
      +lim = Rt.Layout.lim(y)
      +ot2 = {(%places.of(y, q, e) : Sp.Le(_, top); ot) : Sp.Le(old, top)}
      Rm.bounds(y, Sp.Lim.most{l, a0}, g, a, hp, Lim(q), from, to, top, full, end, end, next, b0, k0, K.le.refl(end), (%Equal.sym(Nat, Lim(q), lim, places.lim(y, q, e)) : Sp.Le(_, Nat.add(a, top));
        K.le.trans(lim, top, Nat.add(a, top), K.le.trans(lim, old, top, K.le.trans(lim, 1n+lim, old, K.le.succ(lim, lim, K.le.refl(lim)), Wr.lim.lt(y, fine)), ot2), L.le.up(a, top))))

# there is room in the nursery
def room.small(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Was, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Room.fun(y)} : Maybe<&2, Nt.Fun>},
  +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, bf: Before(y, q, lq, fl, dn, ks, was, r, a, m, s, g, us, cs, xs), +le: Sp.Le(Nat.add(a, Start(q)), Lim(q))) ->
  Roomed(y, q, lq, fl, dn, ks, was, 1n+k, r, a, m, s, g, us, xs, fs):
  match s bf:
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{Tuple{+hs, +se}, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}}:
      +rg = {Sp.Regs{Start(q), Lim(q), from, to, top, full, end, next} : Sp.Regs}
      +e = {Rm.Got.goes{r, m, rg, g, cs} : Rm.Got}
      +ot = Wr.old.le(from, to, cs, Old(q), top, fit)
      +f = Ft.near(Nat.add(a, Start(q)), end, c, Rm.room.two(a, Start(q), end, U32.to_nat(Sp.Ask.most()), ask, se))
      (e, (D.fun.run(Room.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{a}], St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==}, Inr{(test.room(m, rg, g, us, q, r, a, False{}, placed, f, O.lt.no(Lim(q), Nat.add(a, Start(q)), le)), (Nt.Wd.adr{r}, ({==}, {==})))}),
        ((wf, (same, (Inl{({==}, (K.le.refl(Start(q)), (hs, (fit, te))))}, (pg, (ok, (En.grown.refl(g, Re.engine.le(g, ok)), (holds, (le, (bounds.small(y, fine, q, lq, g, a, Start(q), from, to, top, full, end, next, al, ot, b, as),
          (rn, ((fit, Inl{{==}}), (te, dense)))))))))))), Unit{})))

# the sum of the code, for spare words that the memory has
def room.exp(+y: Rt.Layout, +a: Nat, +top: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +te: Sp.Le(top, end), +se: Sp.Le(Rt.Layout.spare(y), end)) ->
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{top}, Nt.Wd.num{a}), Some{Nt.Wd.num{Rt.Layout.spare(y)}}), Some{Nil{}}) == Some{[Nt.Wd.adr{Rm.Room.arg(y, a, top)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +s = Rt.Layout.spare(y)
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{top}, Nt.Wd.num{a}), Some{Nt.Wd.num{s}}), Nt.Wd.adr{Rm.Room.arg(y, a, top)},
    Mv.with(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{top}, Nt.Wd.num{a}), Nt.Wd.adr{Nat.add(a, top)}, Nt.Wd.num{s}, Some{Nt.Wd.adr{Rm.Room.arg(y, a, top)}}, O.plus(top, a, Rm.room.fit(a, top, end, c, Ft.wide.up(a, ask), te)),
      O.plus(Nat.add(a, top), s, Ft.near(Nat.add(s, Nat.add(a, top)), end, c, Rm.room.sum(s, a, top, end, U32.to_nat(Sp.Ask.most()), se, ask, te)))))

# a room at the end of the old space
def room.big(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Was, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Room.fun(y)} : Maybe<&2, Nt.Fun>},
  +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, bf: Before(y, q, lq, fl, dn, ks, was, r, a, m, s, g, us, cs, xs), +lt: Sp.Le(1n+Lim(q), Nat.add(a, Start(q))),
  +sp: Sp.Le(Rt.Layout.spare(y), Sp.Regs.end(Rest.regs(q, s))), re: Reach(y, lq, k, Rm.Room.arg(y, a, Rm.Rest.top(s)), m, Rest.regs(q, s), g, us, fs)) -> Roomed(y, q, lq, fl, dn, ks, was, 1n+k, r, a, m, s, g, us, xs, fs):
  match s bf sp re:
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{Tuple{+hs, +se}, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}} +sp0 Inl{Tuple{+h, Tuple{+end2, Tuple{run, Tuple{+pg2, Tuple{+gr, Tuple{+up, +le}}}}}}}:
      +rg = {Sp.Regs{Start(q), Lim(q), from, to, top, full, end, next} : Sp.Regs}
      +rg1 = {Sp.Regs{Start(q), Lim(q), from, to, top, full, end2, next} : Sp.Regs}
      +rg2 = {Sp.Regs{top, Nat.add(a, top), from, to, top, full, end2, next} : Sp.Regs}
      +e = {Rm.Got.goes{r, m, rg2, h, cs} : Rm.Got}
      +ot = Wr.old.le(from, to, cs, Old(q), top, fit)
      +arg = Rm.Room.arg(y, a, top)
      +f = Ft.near(Nat.add(a, Start(q)), end, c, Rm.room.two(a, Start(q), end, U32.to_nat(Sp.Ask.most()), ask, se))
      (e, (D.fun.run(Room.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{a}], St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==},
          Inl{(test.room(m, rg, g, us, q, r, a, True{}, placed, f, O.lt.yes(Lim(q), Nat.add(a, Start(q)), lt)), ([Nt.Wd.adr{arg}], (Nt.Wd.num{0n}, (St(m, rg1, h, us), (room.exp(y, a, top, end, c, ask, te, sp0), (run,
            Inr{({==}, (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(a, top)}, (O.plus(top, a, Rm.room.fit(a, top, end, c, Ft.wide.up(a, ask), te)), (Nt.Wd.adr{r}, ({==}, {==})))))))}))))))}),
        ((wf, (same, (Inr{(apart.big(y, q, a, top, lt, hs, M.le.or(Start(q), top)), (K.le.trans(Old(q), top, Nat.add(a, top), ot, L.le.up(a, top)), ({==}, (fit, (K.le.trans(top, Nat.add(a, top), arg, L.le.up(a, top), L.le.up(Rt.Layout.spare(y), Nat.add(a, top))), le)))))}, (pg2, (Re.engine.later(g, h, gr, ok), (gr, (holds,
          (K.le.refl(Nat.add(a, top)), (Rm.bounds(y, lq, g, a, top, Nat.add(a, top), from, to, top, full, end, end2, next, b, as, up, K.le.refl(Nat.add(a, top))),
            (rn, ((fit, Inr{K.le.refl(top)}), (K.le.trans(top, end, end2, te, up), dense)))))))))))), Unit{})))
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{Tuple{+hs, +se}, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}} +sp0 Inr{Tuple{+h, Tuple{+end2, Tuple{run, Tuple{+short, Tuple{+gr, Tuple{+no, +why}}}}}}}:
      +rg = {Sp.Regs{Start(q), Lim(q), from, to, top, full, end, next} : Sp.Regs}
      +rg1 = {Sp.Regs{Start(q), Lim(q), from, to, top, full, end2, next} : Sp.Regs}
      +e = {Rm.Got.full{m, rg1, h} : Rm.Got}
      +f = Ft.near(Nat.add(a, Start(q)), end, c, Rm.room.two(a, Start(q), end, U32.to_nat(Sp.Ask.most()), ask, se))
      (e, (D.fun.run(Room.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{a}], St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==},
          Inl{(test.room(m, rg, g, us, q, r, a, True{}, placed, f, O.lt.yes(Lim(q), Nat.add(a, Start(q)), lt)), ([Nt.Wd.adr{Rm.Room.arg(y, a, top)}], (Nt.Wd.none{}, (St(m, rg1, h, us), (room.exp(y, a, top, end, c, ask, te, sp0), (run,
            Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))}),
        ((gr, (no, (why, since.kept(Old(q), ks, was, xs, m, r, same)))), short)))

# Rt.ensure for each address, in the state of the lane
def Ensures(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +us: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>) -> Type:
  @+e: Nat -> @+m: List<&2, Nt.Wd> -> @+r: Sp.Regs -> @+g: Hp.Eng -> @+pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat} -> @+ok: En.Engine(g) -> @+fuel: Sp.Le(2n+Hp.Eng.max(g), k) -> @+room: Re.Roomy(y, lq, g, e) ->
    Reach(y, lq, k, e, m, r, g, us, fs)

# LEMMA ROOM. After it there is room for a words between Reg.hp and Reg.lim (Got.is: Sp.Regs.room), for each number a that a function may ask for; or the memory is at its end.
# No cell and no word of the memory has changed. So a caller that looks again finds its room, and does not come back
def room.run(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Was, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Room.fun(y)} : Maybe<&2, Nt.Fun>},
  +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, bf: Before(y, q, lq, fl, dn, ks, was, r, a, m, s, g, us, cs, xs),
  +sp: Sp.Le(Rt.Layout.spare(y), Sp.Regs.end(Rest.regs(q, s))), +enough: Sp.Le(2n+Hp.Eng.max(g), k), ens: Ensures(y, lq, k, us, fs), o: Sp.Alt(Sp.Le(Nat.add(a, Start(q)), Lim(q)), Sp.Le(1n+Lim(q), Nat.add(a, Start(q))))) -> Roomed(y, q, lq, fl, dn, ks, was, 1n+k, r, a, m, s, g, us, xs, fs):
  match s bf sp o:
    case Rm.Rest{+from, +to, +top, +full, +end, +next} b _ Inl{le}:
      room.small(k, y, fine, q, lq, fl, dn, ks, was, fs, found, r, a, ask, m, Rm.Rest{from, to, top, full, end, next}, g, us, cs, xs, b, le)
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{+pf, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}} +sp0 Inr{lt}:
      +s0 = {Rm.Rest{from, to, top, full, end, next} : Rm.Rest}
      room.big(k, y, fine, q, lq, fl, dn, ks, was, fs, found, r, a, ask, m, s0, g, us, cs, xs, (placed, (al, (pf, (holds, (wf, (same, (dense, (pg, (c, (ok, (fit, (te, (rn, (b, as)))))))))))))), lt, sp0,
        ens(Rm.Room.arg(y, a, top), m, Rest.regs(q, s0), g, pg, ok, enough, roomy(y, q, lq, g, a, top, full, end, al, pg, Wr.old.le(from, to, cs, Old(q), top, fit), b, as)))

# Rt.ensure of the program f0 without the registers us gives it (lane_regs.bend: same)
def ensures.of(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +us: List<&2, Nt.Wd>, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(f0, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)),
  same: @+e: Nat -> @+m: List<&2, Nt.Wd> -> @+r: Sp.Regs -> @+g: Hp.Eng -> {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], St(m, r, g, us), fs) == R.Res.wide(En.Ensure(k, e, m, r, g, f0), us) : Nt.Res}) -> Ensures(y, lq, k, us, fs):
  +e => +m => +r => +g => +pg => +ok => +fuel => +room => reach.wide(y, lq, k, e, m, r, g, us, f0, fs, same(e, m, r, g), Re.ensured.eng(k, y, f0, found, some, e, m, r, g, pg, ok, fuel), room)

# What is said when a stop finds no more memory. f: whether the old space can be so short that there is no room after the move; ps: words that stay as long as no old cell moves; on: whether they stay in each case, as they are before the old space
type Aim is Data:
  Aim{f: Bool, ps: List<&2, Sp.Spot>, on: Bool}

def Ways(ex: Aim, was: Was, +us: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>) -> Data:
  match ex was:
    case Aim{+f, +ps, _} Was{+m0, _, _}:
      Sp.Alt(Sp.And({ws == vs : List<&2, Nt.Wd>}, {f == True{} : Bool}), Sp.And({ws == us : List<&2, Nt.Wd>}, Hp.Spots.same(ps, m0, m)))

# nothing more is said
def Nothing() -> Aim:
  Aim{True{}, Nil{}, False{}}

# without that
def Aim.off(ex: Aim) -> Aim:
  match ex:
    case Aim{f, ps, _}:
      Aim{f, ps, False{}}

# what stays in each case
def Stay(ex: Aim, +m0: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>) -> Data:
  match ex:
    case Aim{_, +ps, True{}}:
      Hp.Spots.same(ps, m0, m)
    case Aim{_, _, False{}}:
      Unit

# and is none of the n words from a on
def Off(ex: Aim, +a: Nat, +n: Nat) -> Data:
  match ex:
    case Aim{_, +ps, True{}}:
      Hp.Spots.apart(ps, a, n)
    case Aim{_, _, False{}}:
      Unit

def Aim.ps(ex: Aim) -> List<&2, Sp.Spot>:
  match ex:
    case Aim{_, ps, _}:
      ps

def ways.none(ex: Aim, +m: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +m1: List<&2, Nt.Wd>, h: Hp.Spots.same(Aim.ps(ex), m, m1)) -> Ways(ex, Was{m, 0n, 0n}, us, vs, us, m1):
  match ex h:
    case Aim{_, _, _} x:
      Inr{({==}, x)}

# the words ps stayed from m to m1, before the collection had its roots
def ways.before(ex: Aim, +m: List<&2, Nt.Wd>, +m1: List<&2, Nt.Wd>, +r: Nat, +us: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +hs: List<&2, Nt.Wd>, +m2: List<&2, Nt.Wd>, h: Hp.Spots.same(Aim.ps(ex), m, m1), w: Ways(ex, Was{m1, r, 0n}, us, vs, hs, m2)) -> Ways(ex, Was{m, 0n, 0n}, us, vs, hs, m2):
  match ex h w:
    case Aim{_, _, _} _ Inl{x}:
      Inl{x}
    case Aim{_, +ps, _} a Inr{Tuple{e, b}}:
      Inr{(e, Kp.same.trans(ps, m, m1, m2, a, b))}
