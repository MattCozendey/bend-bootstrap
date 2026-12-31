# The first lane learns which forks are there: all passes
# =======================================================
#
# LEMMA learns: from the pass in which the turn finds that Learn is to begin (lanes_learn_turn.bend), through the walk (lanes_learns.bend), as the shader runs them (lanes_learns_slice.bend). At the end the lane does its turns
# again, at the very same jump, and it tracks the lowest 24 forks of its stack, or none when its turns ended first. vs, bs: the lane before that turn; v: the view of its slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sg
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/learn_pass.bend as Lp
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/lane_text.bend as Lx
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_now.bend as Nw
import ./lanes_lane.bend as L
import ./lanes_learn_cut.bend as Cu
import ./lanes_learns.bend as Ln
import ./lanes_learns_slice.bend as Sl
import ./lanes_learn_begins.bend as Lb
import ./lanes_learn_turn.bend as Lt

def Vals() -> Data:
  List<&2, U32>

# The first pass
# --------------

# a pass that does a turn
def turns(+n: U32, +vs: Vals(), +bs: Mm.Buffers, +h: S.Vars.has(vs, G.Stage(), 0)) -> {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, bs) : Maybe<&2, Me.St>}:
  %Ps.pass.is() : {Me.Code.run(_, n, 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, bs) : Maybe<&2, Me.St>}
  Pw.way(G.V(G.Stage()), Ps.Early(), Ps.Turns(), n, vs, bs, 0, False{}, h, {==})

def first.join(+m: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +bs: Mm.Buffers, +xs: Vals(), +cs: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, +q: U32, +hr: S.Vars.has(vs, Ma.Run(), 1), +r: {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{xs, cs}} : Maybe<&2, Me.St>}, +k: Sc.Kept(start, size, bs, cs, q), h: Sl.Went(m, n, start, size, xs, cs, ws, u, q)) -> Sl.Went(1n+m, n, start, size, vs, bs, ws, u, q):
  (+ds, (p, (vw, (hb, k2)))) = h
  (ds, ((Me.St{xs, cs}, (((1, (hr, {==})), r), p)), (vw, (hb, Sc.kept.trans(Sc.Slice.has(start, size, q), bs, cs, ds, q, k, k2)))))

def first.of(+m: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +bs: Mm.Buffers, +xs: Vals(), +x: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, +q: U32, +hr: S.Vars.has(vs, Ma.Run(), 1), e: Sc.Ends(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), start, size, bs, xs, x, q),
  more: @+cs: Mm.Buffers -> Sc.View(x, cs, start, size) -> Sc.Based(xs, start) -> Sl.Went(m, n, start, size, xs, cs, ws, u, q)) -> Sl.Went(1n+m, n, start, size, vs, bs, ws, u, q):
  (+cs, (+r, (vw, (hb, +k)))) = e
  first.join(m, n, start, size, vs, bs, xs, cs, ws, u, q, hr, r, k, more(cs)(vw)(hb))

def first(+m: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vals(), +x: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, +q: U32, +fs: Sc.Yes(N.fits(Nu.n32(), size)), +hr: S.Vars.has(vs, Ma.Run(), 1), +h0: S.Vars.has(vs, G.Stage(), 0), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +e: J.Runs(G.Group.turn(), vs, v, xs, x),
  more: @+cs: Mm.Buffers -> Sc.View(x, cs, start, size) -> Sc.Based(xs, start) -> Sl.Went(m, n, start, size, xs, cs, ws, u, q)) -> Sl.Went(1n+m, n, start, size, vs, bs, ws, u, q):
  first.of(m, n, start, size, vs, bs, xs, x, ws, u, q, hr, Sc.ends.run(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, bs), start, size, bs, xs, x, q,
    Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, bs), turns(n, vs, bs, h0)), Sc.slice(G.Group.turn(), n, 0, 0, 0, vs, v, bs, start, size, xs, x, q, fs, Lx.turn.local(), hb, vw, e)), more)

# The variables
# -------------

# those that the first turn may set, behind its head
def Set.vars() -> Vals():
  List.append(&2, U32, [G.Goes()], Lb.Begun.vars())

def Off(us: Le.Sets()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Le.Known{+i, _}, rest}:
      K.P2({Bt.Numbers.has(Set.vars(), i) == False{} : Bool}, Off(rest))

def off.all(us: Le.Sets(), +xs: Vals(), +zs: Vals(), +r: Le.Room(xs), +s: J.Sets(xs, zs, Set.vars()), o: Off(us), h: Le.Has.all(us, xs)) -> Le.Has.all(us, zs):
  match us o h:
    case Nil{} _ _:
      Unit{}
    case Con{Le.Known{+i, +x}, +rest} Tuple{a, more} Tuple{b, less}:
      (T.sets.stay(xs, zs, Set.vars(), i, x, r, a, s, b), off.all(rest, xs, zs, r, s, more, less))

# us, and what is so from the first turn on: the lane has nothing to learn any more, and the jump at p comes again
def Then(+p: U32, +us: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.Late.var(), 0}, Con{Le.Known{G.Goes(), 0}, Con{Le.Known{Ma.Pc(), p}, us}}}

def Fine(+us: Le.Sets()) -> Data:
  K.P2(Off(us), K.P2(Lp.Loose(us), Ln.Clear(us)))

def begins.of(+two: Nat, +us: Le.Sets(), +zs: Vals(), +l: U32, +h: U32, +p: U32, +k: U32, +rz: Le.Room(zs), +lo: Lp.Loose(us), +cl: Ln.Clear(us), a: Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Ln.Kept(two, us)}, zs), w: Lb.Walks(zs, l, h, p, k)) -> Ln.Begins(two, Then(p, us), k, l, h, zs):
  (+a0, (+a1, (+a2, (+a3, (+a4, (+a5, +rest)))))) = a
  ((+w1, (+w2, (+w3, (+w4, (+w5, (+w6, (+w7, (+w8, (+w9, _))))))))), (+g, (+hp, +hk))) = w
  ((((hk, (w9, (a0, (w1, (w2, (a1, (a2, (a3, (a4, (a5, (w8, (g, (hp, rest))))))))))))), rz), (w3, (w4, (w6, (w5, (w7, Unit{})))))), (lo, ({==}, ({==}, ({==}, cl)))))

def begins(+two: Nat, +us: Le.Sets(), +xs: Vals(), +zs: Vals(), +l: U32, +h: U32, +p: U32, +k: U32, +r: Le.Room(xs), +rz: Le.Room(zs), +s: J.Sets(xs, zs, Set.vars()), f: Fine(us), +ks: Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Ln.Kept(two, us)}, xs), +w: Lb.Walks(zs, l, h, p, k)) -> Ln.Begins(two, Then(p, us), k, l, h, zs):
  (+o, (+lo, +cl)) = f
  begins.of(two, us, zs, l, h, p, k, rz, lo, cl, off.all(Con{Le.Known{Ma.Run(), 1}, Ln.Kept(two, us)}, xs, zs, r, s, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, o)))))), ks), w)

# STATEMENT
# ---------

# j passes after x = vs, bs the lane n is at zs, with u as the view of its slice, and tracks the forks fs of the call c. q: any word of control
def Learnt(+c: Ss.Call, +us: Le.Sets(), +n: U32, +start: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +q: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(Vals(), zs => Hp.Ex(Mm.Buffers, u => Hp.Ex(H.Mem(), k => Hp.Ex(List<&2, S.Noted>, fs =>
    Gc.And(Sl.Went(1n+j, n, start, size, vs, bs, zs, u, q), Gc.And(Gc.And(J.Tracks(None{}, Nil{}, fs, False{}, False{}, zs, u, nn, ms, two, S.Cells{k, shown, notes, ss}, s), Nw.Room.now(k, s, J.Count(None{}, Nil{}, fs))),
      Gc.And(Gc.And(Nw.Noted.fine(fs, c, 0n), S.Wrote(m0, k, [J.Watch.spot(s)])), Gc.And(Gc.And(S.Vars.has(zs, G.Stage(), 0), S.Vars.has(zs, G.Mode(), G.Mode.none())), Gc.And(Le.Has.all(Con{Le.Known{Ma.Run(), 1}, us}, zs),
        Hp.Ex(Mm.Buffers, x => Gc.And(Cu.Alike(v, x), J.Writes(x, u, [Gr.U(Po.L(two, 49n))], J.Top.words(s))))))))))))))

def walked(+c: Ss.Call, +us: Le.Sets(), +n: U32, +start: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +q: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +ys: Vals(), +fs: Sc.Yes(N.fits(Nu.n32(), size)), +hr: S.Vars.has(vs, Ma.Run(), 1), +h0: S.Vars.has(vs, G.Stage(), 0), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +e: J.Runs(G.Group.turn(), vs, v, ys, v), h: Ln.Learned(c, us, ys, v, nn, ms, two, m0, shown, notes, ss, s)) ->
  Learnt(c, us, n, start, size, vs, v, bs, q, nn, ms, two, m0, shown, notes, ss, s):
  (+m, (+ws, (+d, (+zs, (+u, (+k, (+xs, (a, b)))))))) = h
  (+r, (+hl, +g)) = a
  (1n+m, (zs, (u, (k, (xs, (first(1n+m, n, start, size, vs, v, bs, ys, v, zs, u, q, fs, hr, h0, hb, vw, e, +cs => +w2 => +b2 => Sl.all(m, n, start, size, ys, v, cs, ws, d, zs, u, q, fs, b2, w2, r, hl, g)), b))))))

# LEMMA. xs: the variables behind the head of the first turn; f on fs: the frames of the jump, those of the call c; us: variables that stay
def learns.of(+c: Ss.Call, +us: Le.Sets(), +n: U32, +start0: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +q: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ns: H.Spots(), +os: H.Spots(), +lane: Nat, +xs: Vals(), +k: U32, +p: U32, +kl: U32, +kh: U32, +f: Fl.Frame, +fs: S.Frames(),
  +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hr: S.Vars.has(vs, Ma.Run(), 1), +h0: S.Vars.has(vs, G.Stage(), 0), +hb: Sc.Based(vs, start0), +vw: Sc.View(v, bs, start0, size), +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +fu: Fine(us), +ks: Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Ln.Kept(two, us)}, xs),
  +st: J.Stands(lane, S.Cells{m0, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}, v), +hsp: S.Space.at(nn, v, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}), +hi: W.In(v, 0, Gr.U(Po.L(two, 49n))), +fl: {N.fits(Nu.n32(), Po.L(two, 49n)) == True{} : Bool}, +nu: Nw.Room.now(m0, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}, 0n),
  +hwo: Lw.Words(m0, nn, ms, v, 1, 0n), +o: Nw.On(S.Call.frames(c), Con{f, fs}), +fw: J.Frame.word(nn, S.Cells{m0, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}, f, fs, kl, kh), t: Lt.Turned(vs, v, xs, v, kl, kh, p, k)) ->
  Learnt(c, Then(p, us), n, start0, size, vs, v, bs, q, nn, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}):
  (+ys, (+e, (+sy, wk))) = t
  walked(c, Then(p, us), n, start0, size, vs, v, bs, q, nn, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}, ys, fz, hr, h0, hb, vw, e,
    Ln.learned(c, Then(p, us), ys, v, nn, ms, two, m0, shown, notes, ss, start, lim, b, old, r, ns, os, lane, U32.sub(k, 1), kl, kh, f, fs,
      begins(two, us, xs, ys, kl, kh, p, U32.sub(k, 1), T.room(xs, long), T.room(ys, Jo.long.sets(xs, ys, Set.vars(), long, sy)), sy, fu, ks, wk), st, hsp, hi, fl, nu, hwo, o, fw))
