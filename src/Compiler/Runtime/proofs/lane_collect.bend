# collector of a lane: Rt.collect with the frames that the machine watches
# ========================================================================
#
# Outside of a stop. Space is what S.Space.fit and S.Task.words say of a lane (Targets/Spirv/Build/proofs/lanes_state.bend), and Collected says how the function ends: with the
# words and the frames, whose trees and whose sharing are the same, in such a space again, with the room that was asked for; or for want of memory, which
# cannot be where memory is counted. What Rt.tidy does is a premise (Tidies).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Select/impl.bend as Sel
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_ensure.bend as En
import ./gc_marks.bend as Mk
import ./gc_sim.bend as Sm
import ./gc_list.bend as Li
import ./gc_room.bend as Rm
import ./gc_gather.bend as Ga
import ./gc_reserve.bend as Rs
import ./gc_kept.bend as Ke
import ./gc_went.bend as Gw
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_whole.bend as W
import ./lane_gather.bend as G
import ./lane_reserve.bend as Rv
import ./lane_code.bend as Lc

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# Words and their trees
# ---------------------

# the words ws, which are in no memory, hold the trees xs
def Sees.all(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), ws: Words()) -> Data:
  match xs ws:
    case Sp.Tree.nil{} Nil{}:
      Unit
    case Sp.Tree.con{x, rest} Con{w, more}:
      Sp.And(Sh.Sees.at(x, m, new, old, ks, Sp.At.word{w}), Sees.all(rest, m, new, old, ks, more))
    case _ _:
      Empty

# each pointer that they reach in m is, from the words vs on, in n what the steps say
def Went.all(xs: Sp.Tree, +ss: Gw.Steps(), +m: Words(), ws: Words(), +n: Words(), vs: Words()) -> Data:
  match xs ws vs:
    case Sp.Tree.nil{} Nil{} Nil{}:
      Unit
    case Sp.Tree.con{x, rest} Con{w, more} Con{v, moved}:
      Sp.And(Gw.Went.at(x, ss, m, Sp.At.word{w}, n, Sp.At.word{v}), Went.all(rest, ss, m, more, n, moved))
    case _ _ _:
      Empty

def take(n: Nat, zs: Sp.Tree) -> Sp.Tree:
  match n zs:
    case 1n+p Sp.Tree.con{z, rest}:
      Sp.Tree.con{z, take(p, rest)}
    case _ _:
      Sp.Tree.nil{}

# the frames that a collection keeps, with the roots xs: the first ones, as many as may be
def Keep(+x: Nat, +xs: Sp.Tree, +zs: Sp.Tree) -> Sp.Tree:
  take(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs)

# The space of a lane
# -------------------

# where its cells and its registers are, as S.Space.fit has it: in its nursery, or in a room at the end of its old space
def Fits(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots()) -> Data:
  match r:
    case Sp.Regs{+hp, +l, +from, +to, +top, _, +end, _}:
      Sp.Alt(Sp.And({l == Lm.Lim(q) : Nat}, Sp.And(Sp.Spots.fit(new, Lm.Start(q), hp), Sp.And(Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), Sp.And(Sp.Regs.aged(from, to, old, Lm.Old(q), top), Sp.Le(top, end))))),
        Sp.And({Nat.is_eq(l, Lm.Lim(q)) == False{} : Bool}, Sp.And(Sp.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), Sp.And(Sp.Le(Lm.Old(q), l), Sp.And({new == Nil{} : Spots()}, Sp.And(Sp.Regs.aged(from, to, old, Lm.Old(q), hp),
          Sp.And(Sp.Le(hp, Nat.add(Rt.Layout.spare(y), l)), Sp.Le(Nat.add(Rt.Layout.spare(y), l), end))))))))

# what does not change: the places and the registers of the lane, the shown cells, which are apart from its words, and the place w of the number of frames, 960 words before its base
def Place(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat) -> Data:
  Sp.And(Sp.And(R.Placed(us, q), Sp.And({Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}, {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : Maybe<&2, Nt.Wd>})),
    Sp.And(Lm.Alone(lq, y, q), Sp.And(Sp.And(Sp.Le(4n, w), Sp.And(Sp.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), Sp.And(Rv.Before(y, q), Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q))))),
      Sp.And(Sp.And(Sh.Cells(ks), Sh.High(ks)), Sp.And(Hp.Spots.apart(ks, w, Rl.Watch.back()), Sm.Spots.far(ks, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), most))))))

# what does: the frames at 1 + w hold the trees zs, the word at w is their number, that at 959 + w is x, and the words ws hold the trees xs
def Space(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree) -> Data:
  Sp.And(Fits(y, q, r, new, old), Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), Sp.And(Sp.Lim.fits(y, lq, Lm.St(m, r, g, Nil{}), r),
    Sp.And(Lc.Marks(m, w, Sp.Tree.count(zs), x), Sp.And(Sh.Sees.list(zs, m, new, old, ks, 1n+w), Sees.all(xs, m, new, old, ks, ws))))))))

# The end
# -------

type End is Data:
  End.goes{m: Words(), r: Sp.Regs, g: Hp.Eng, cs: Spots(), vs: Words(), ys: Sp.Tree, fs: Sp.Tree}
  End.full{m: Words(), r: Sp.Regs, g: Hp.Eng}

def End.res(e: End, +us: Words(), +p: Nat, +f: Nt.Fn, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match e:
    case End.goes{+m, +r, +g, _, +vs, _, _}:
      Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, vs, Lm.St(m, r, g, us), fs)
    case End.full{+m, +r, +g}:
      Nt.Res.ret{Nt.Status.memory(), Lm.St(m, r, g, us)}

# from the state with m and g, for the arrays ds and a words of room
def End.is(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +m0: Words(), +g0: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, e: End) -> Data:
  match e:
    case End.goes{+m, +r, +g, +cs, +vs, +ys, +fs}:
      Sp.And(Space(y, q, lq, ks, w, x, m, r, g, Nil{}, cs, vs, ys, fs), Sp.And(Sp.Regs.room(r, a), Sp.And(En.Grown(g0, g), Sp.And(Sh.Stays(ks, m0, m),
        Sp.And(Ke.Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), Hp.Eng.max(g0), ds, Li.Tree.app(xs, Keep(x, xs, zs)), Li.Tree.app(ys, fs)),
          Hp.Ex(Gw.Steps(), ss => Sp.And(Went.all(xs, ss, m0, ws, m, vs), Gw.Went.at(Keep(x, xs, zs), ss, m0, Sp.At.list{1n+w}, m, Sp.At.list{1n+w}))))))))
    case End.full{_, _, +g}:
      Sp.And(En.Grown(g0, g), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g0, g)))

def Collect(+k: Nat, +n: Nat, +ws: Words(), +a: Nat, +f: Nt.Fn, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sel.Rt.collect(n)}, Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, g, us), fs)

# THE STATEMENT: the end is the same for each number of steps p that is large enough
def Collected(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, End, e => Sigma<&1, &1, End.is(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), End.res(e, us, p, f, fs)))>>

# What Rt.tidy does
# -----------------

# for the roots rs, which are the last words of the old space
def Tidied(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +rs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +t: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Nt.Wd, fl => Hp.Ex(Sp.Tree, ys => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Ga.Gather.words(t, Sp.Tree.count(rs), a, Rs.Regs.full(rg)), Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res},
    Sp.And(Lm.Got.is(y, q, lq, fl, False{}, ks, Lm.Was{m, t, 0n}, g, ys, a, e), Ke.Flat.kept(fl, Hp.Eng.max(g), ds, rs, ys))))))

def Tidies(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +rs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>) -> Type:
  @+t: Nat -> @+m: Words() -> @+b: Nat -> @+c: Nat -> @+hp: Nat -> @+full: Nat -> @+end: Nat -> @+next: Nt.Wd -> @+g: Hp.Eng -> @+new: Spots() -> @+old: Spots() -> @+sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)) ->
    @+before: G.Before(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, ks, rs, t, m, full, b, c, hp, full, end, g, new, old) -> @+flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)) ->
      Tidied(4n+k, y, q, lq, ks, fs, us, rs, a, ds, t, m, G.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(rs), t), full, end, next), g)

# The premises
# ------------

# the program has the function, which has n words and asks for a words. x fewer than 64 words may be kept: 24 where memory is counted
def Asks(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +n: Nat, +x: Nat, +a: Nat) -> Data:
  Sp.And(Sp.Layout.fine(y), Sp.And(Rv.Wide(y), Sp.And(Sp.And(Sp.Funs.in(W.Funs(y), fs), {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(n)}) == Some{Lc.Collect.fun(n)} : Maybe<&2, Nt.Fun>}),
    Sp.And(Sp.And(Sp.Le(n, Nu.n40()), Sp.And(Sp.Le(x, 24n), Lm.Few(lq, Nat.sub(64n, x)))), Sp.And(Lm.Asked(lq, a), Sp.Le(a, U32.to_nat(Sp.Ask.most())))))))

# the arrays that the trees have
def Arrays(+m: Words(), +g: Hp.Eng, +xs: Sp.Tree, +zs: Sp.Tree, +ds: List<&2, A.Blk>) -> Data:
  Sp.And(A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), Sp.And(Ke.Valid(xs, ds), Ke.Valid(zs, ds)))

# the two words of numbers count as shown cells: so the collector does not change them
def Marked(+ks: Spots(), +w: Nat) -> Spots():
  Con{Sp.Spot{w, 1n}, Con{Sp.Spot{Nat.add(959n, w), 1n}, ks}}

# what the lemma collect.lane says, with the words of the cells counted
def Collects(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  @+m: Words() -> @+r: Sp.Regs -> @+g: Hp.Eng -> @+new: Spots() -> @+old: Spots() -> @+ws: Words() -> @+asks: Asks(y, lq, fs, Sp.Tree.count(xs), x, a) -> @+place: Place(y, q, lq, ks, us, w, G.Most(g)) ->
    @+space: Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs) -> @+within: Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))) -> @+arrays: Arrays(m, g, xs, zs, ds) ->
      @+much: Sp.Le(8n+Nat.double(Nat.double(G.Most(g))), k) -> @+steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))) -> @tidies: Tidies(k, y, q, lq, Marked(ks, w), fs, us, Li.Tree.app(xs, Keep(x, xs, zs)), a, ds) ->
        Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds)
