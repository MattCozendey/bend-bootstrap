# What the lane watches at its next call
# ======================================
#
# The list had the frames xs at the call in the memory m0 of the walk, and the lane noted zs (./lanes_next_notes.bend). LAW all: in the memory k of the lane (./lanes_next_memory.bend) the list has both.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_ground.bend as Gm
import ./lanes_holds.bend as H
import ./lanes_next_frames.bend as Nf
import ./lanes_next_memory.bend as Nm
import ./lanes_next_notes.bend as No
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa

def Lists() -> Data:
  List<&2, S.Frames()>

def Len(fs: S.Frames()) -> Nat:
  List.length(&2, Fl.Frame, fs)

def Many(xs: Lists()) -> Nat:
  List.length(&2, S.Frames(), xs)

# The list
# --------

# the words of the list, from the word b on, are in k those of the walk with the notes
def Room(+b: Nat, +m0: H.Mem(), +vs: List<&2, S.Put>, +k: H.Mem()) -> Data:
  {Hp.Mem.words(960n, k, b) == Hp.Mem.words(960n, S.Puts.on(vs, m0), b) : H.Mem()}

def get(+b: Nat, +m0: H.Mem(), +vs: List<&2, S.Put>, +k: H.Mem(), +a: Nat, +lo: Gc.Le(b, a), +hi: Gc.Le(1n+a, Nat.add(960n, b)), +r: Room(b, m0, vs, k)) -> {Nt.Mem.get(k, a) == Nt.Mem.get(S.Puts.on(vs, m0), a) : Nt.Wd}:
  Gm.point(960n, S.Puts.on(vs, m0), k, b, a, r, lo, hi)

# The frames from before
# ----------------------

def sub.le(a: Nat, b: Nat) -> Gc.Le(Nat.sub(a, b), a):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.le.refl(p)
    case 1n+(+p) 1n+(+q):
      K.le.trans(Nat.sub(p, q), p, 1n+p, sub.le(p, q), K.le.right(1n, p))

# what the two memories are to each other, and the call: js are its frames, and w is their word
def Sure(+m0: H.Mem(), +k: H.Mem(), +y: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +js: S.Frames(), +w: Nt.Wd) -> Data:
  Gc.And(Nm.Kept(m0, k, y, ks, shown), Gc.And(Ah.Grows(m0, k), S.Holds(m0, y, ks, Re.Frames.tree(js), w)))

def One(+k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +fs: S.Frames(), +a: Nat, +w: Nt.Wd, +n: Nat) -> Data:
  Gc.And(S.Holds(k, y, shown, Re.Frames.tree(fs), Nt.Mem.get(k, a)), Gc.And(Gc.Le(Len(fs), n), {Nt.Mem.get(k, a) == N.Frame.down(Nat.sub(n, Len(fs)), k, w) : Nt.Wd}))

def old.one(+fs: S.Frames(), +a: Nat, +m0: H.Mem(), +k: H.Mem(), +y: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +js: S.Frames(), +w: Nt.Wd, +e: {Nt.Mem.get(k, a) == Nt.Mem.get(m0, a) : Nt.Wd}, u: Sure(m0, k, y, ks, shown, js, w), h: One(m0, y, ks, fs, a, w, Len(js))) -> One(k, y, shown, fs, a, w, Len(js)):
  match u h:
    case Tuple{Tuple{Tuple{+sa, +ss}, +kp}, Tuple{+g, +hw}} Tuple{x, Tuple{+l, +d}}:
      +i = Nat.sub(Len(js), Len(fs))
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(m0, a), e) : S.Holds(k, y, shown, Re.Frames.tree(fs), _); H.keep(m0, y, ks, k, y, shown, Re.Frames.tree(fs), Nt.Mem.get(m0, a), kp, g, x)),
        (l, Equal.trans(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(m0, a), N.Frame.down(i, k, w), e, Equal.trans(Nt.Wd, Nt.Mem.get(m0, a), N.Frame.down(i, m0, w), N.Frame.down(i, k, w), d,
          Equal.sym(Nt.Wd, N.Frame.down(i, k, w), N.Frame.down(i, m0, w), Nf.still(i, js, m0, k, y, ks, w, sa, ss, sub.le(Len(js), Len(fs)), hw))))))

def more.lo(+b: Nat, +a: Nat, h: Gc.Le(b, a)) -> Gc.Le(b, 1n+a):
  K.le.trans(b, a, 1n+a, h, K.le.right(1n, a))

def more.hi(+n: Nat, +a: Nat, +t: Nat, h: Gc.Le(Nat.add(1n+n, a), t)) -> Gc.Le(Nat.add(n, 1n+a), t):
  (%Equal.sym(Nat, Nat.add(n, 1n+a), 1n+Nat.add(n, a), K.add.succ(n, a)) : Gc.Le(_, t); h)

def here(+n: Nat, +a: Nat, +t: Nat, h: Gc.Le(Nat.add(1n+n, a), t)) -> Gc.Le(1n+a, t):
  K.le.trans(1n+a, 1n+Nat.add(n, a), t, K.le.right(n, a), h)

# LEMMA
def olds(xs: Lists(), +a: Nat, +b: Nat, +m0: H.Mem(), +vs: List<&2, S.Put>, +k: H.Mem(), +y: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +js: S.Frames(), +w: Nt.Wd, +lo: Gc.Le(b, a), +hi: Gc.Le(Nat.add(Many(xs), a), Nat.add(960n, b)), +r: Room(b, m0, vs, k), +u: Sure(m0, k, y, ks, shown, js, w), ne: Wa.Misses(Many(xs), vs, a), h: N.Watched.at(xs, m0, y, ks, a, w, Len(js))) ->
  N.Watched.at(xs, k, y, shown, a, w, Len(js)):
  match xs ne h:
    case Nil{} _ _:
      Unit{}
    case Con{+fs, +rest} Tuple{+m, ms} Tuple{x, t}:
      (old.one(fs, a, m0, k, y, ks, shown, js, w, Equal.trans(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(S.Puts.on(vs, m0), a), Nt.Mem.get(m0, a), get(b, m0, vs, k, a, lo, here(Many(rest), a, Nat.add(960n, b), hi), r), Wa.get.other(vs, m0, a, m)), u, x),
        olds(rest, 1n+a, b, m0, vs, k, y, ks, shown, js, w, more.lo(b, a, lo), more.hi(Many(rest), a, Nat.add(960n, b), hi), r, u, ms, t))

# The frames that it noted
# ------------------------

def on.len(+js: S.Frames(), +gs: S.Frames(), h: N.On(js, gs)) -> Gc.Le(Len(gs), Len(js)):
  (+us, +e) = h
  %Equal.sym(S.Frames(), js, Nf.Joint(us, gs), e) : Gc.Le(Len(gs), Len(_))
  %Equal.sym(Nat, Len(Nf.Joint(us, gs)), Nat.add(Len(us), Len(gs)), Nf.len.app(us, gs)) : Gc.Le(Len(gs), _)
  K.le.right(Len(us), Len(gs))

def new.of(+gs: S.Frames(), +a: Nat, +m0: H.Mem(), +k: H.Mem(), +y: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +n: Nat, +w: Nt.Wd, +e: {Nt.Mem.get(k, a) == N.Frame.down(Nat.sub(n, Len(gs)), m0, w) : Nt.Wd}, +kp: H.Keeps(m0, y, ks, k, y, shown), +g: Ah.Grows(m0, k), +l: Gc.Le(Len(gs), n), d: Nf.Down(Nat.sub(n, Len(gs)), m0, k, y, ks, gs, w)) -> One(k, y, shown, gs, a, w, n):
  (+s, x) = d
  +i = Nat.sub(n, Len(gs))
  ((%Equal.sym(Nt.Wd, Nt.Mem.get(k, a), N.Frame.down(i, m0, w), e) : S.Holds(k, y, shown, Re.Frames.tree(gs), _); H.keep(m0, y, ks, k, y, shown, Re.Frames.tree(gs), N.Frame.down(i, m0, w), kp, g, x)),
    (l, Equal.trans(Nt.Wd, Nt.Mem.get(k, a), N.Frame.down(i, m0, w), N.Frame.down(i, k, w), e, Equal.sym(Nt.Wd, N.Frame.down(i, k, w), N.Frame.down(i, m0, w), s))))

def new.one(+gs: S.Frames(), +a: Nat, +m0: H.Mem(), +k: H.Mem(), +y: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +js: S.Frames(), +w: Nt.Wd, +e: {Nt.Mem.get(k, a) == N.Frame.down(Nat.sub(Len(js), Len(gs)), m0, w) : Nt.Wd}, u: Sure(m0, k, y, ks, shown, js, w), +on: N.On(js, gs)) -> One(k, y, shown, gs, a, w, Len(js)):
  match u:
    case Tuple{Tuple{Tuple{+sa, +ss}, +kp}, Tuple{+g, +hw}}:
      new.of(gs, a, m0, k, y, ks, shown, Len(js), w, e, kp, g, on.len(js, gs, on), Nf.down(js, gs, m0, k, y, ks, w, sa, ss, on, hw))

# LEMMA
def news(zs: No.Noteds(), +a: Nat, +i: Nat, +b: Nat, +m0: H.Mem(), +vs: List<&2, S.Put>, +k: H.Mem(), +y: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +c: Ss.Call, +w: Nt.Wd, +lo: Gc.Le(b, a), +hi: Gc.Le(Nat.add(No.Count(zs), a), Nat.add(960n, b)), +r: Room(b, m0, vs, k), +u: Sure(m0, k, y, ks, shown, S.Call.frames(c), w), l: No.Listed(zs, S.Puts.on(vs, m0), a, Len(S.Call.frames(c)), m0, w), f: N.Noted.fine(zs, c, i)) ->
  N.Watched.at(S.Watched.noted(zs), k, y, shown, a, w, Len(S.Call.frames(c))):
  match zs l f:
    case Nil{} _ _:
      Unit{}
    case Con{S.Noted{+g, +fs}, +rest} Tuple{+e, more} Tuple{Tuple{+on, _}, t}:
      +js = {S.Call.frames(c) : S.Frames()}
      (new.one(Con{g, fs}, a, m0, k, y, ks, shown, js, w, Equal.trans(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(S.Puts.on(vs, m0), a), N.Frame.down(Nat.sub(Len(js), 1n+Len(fs)), m0, w), get(b, m0, vs, k, a, lo, here(No.Count(rest), a, Nat.add(960n, b), hi), r), e), u, on),
        news(rest, 1n+a, 1n+Len(fs), b, m0, vs, k, y, ks, shown, c, w, more.lo(b, a, lo), more.hi(No.Count(rest), a, Nat.add(960n, b), hi), r, u, more, t))

# Both
# ----

def both(xs: Lists(), +ys: Lists(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(xs, m, y, shown, a, w, n), g: N.Watched.at(ys, m, y, shown, Nat.add(Many(xs), a), w, n)) -> N.Watched.at(List.append(&2, S.Frames(), xs, ys), m, y, shown, a, w, n):
  match xs h:
    case Nil{} _:
      g
    case Con{+fs, +rest} Tuple{x, t}:
      (x, both(rest, ys, m, y, shown, 1n+a, w, n, t, (%Equal.sym(Nat, Nat.add(Many(rest), 1n+a), 1n+Nat.add(Many(rest), a), K.add.succ(Many(rest), a)) : N.Watched.at(ys, m, y, shown, _, w, n); g)))

def spot(+b: Nat, +c: Nat) -> {1n+Nat.add(b, c) == Nat.add(c, 1n+b) : Nat}:
  Li.eq([b, c], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Unit{}, {==}, {==})

# LAW. b: the word before the list
def all(+xs: Lists(), +zs: No.Noteds(), +i: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +rs: Gc.Regs, +y: S.Lay, +m0: H.Mem(), +vs: List<&2, S.Put>, +k: H.Mem(), +ks: H.Spots(), +shown: H.Spots(), +c: Ss.Call, +w: Nt.Wd, +few: Gc.Le(Nat.add(Many(xs), No.Count(zs)), 24n), +r: Room(b, m0, vs, k), +u: Sure(m0, k, y, ks, shown, S.Call.frames(c), w),
  ne: Wa.Misses(Many(xs), vs, S.Space.watch(No.Sp(start, lim, b, old, rs, y), 0n)), +h: N.Watched.at(xs, m0, y, ks, S.Space.watch(No.Sp(start, lim, b, old, rs, y), 0n), w, Len(S.Call.frames(c))), l: No.Listed(zs, S.Puts.on(vs, m0), S.Space.watch(No.Sp(start, lim, b, old, rs, y), Many(xs)), Len(S.Call.frames(c)), m0, w), f: N.Noted.fine(zs, c, i)) ->
    N.Watched.at(List.append(&2, S.Frames(), xs, S.Watched.noted(zs)), k, y, shown, S.Space.watch(No.Sp(start, lim, b, old, rs, y), 0n), w, Len(S.Call.frames(c))):
  +x = Many(xs)
  +z = No.Count(zs)
  +n = Len(S.Call.frames(c))
  +e = {No.first(b) : {1n+Nat.add(b, 0n) == 1n+b : Nat}}
  +v1 = {(%Equal.sym(Nat, 1n+Nat.add(b, 0n), 1n+b, No.first(b)) : Gc.Le(b, _); K.le.right(1n, b)) : Gc.Le(b, 1n+Nat.add(b, 0n))}
  +a1 = {Li.le([b, x, z], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.k{24n}}], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (few, Unit{}), {==}) : Gc.Le(Nat.add(x, 1n+b), Nat.add(960n, b))}
  +a2 = {Li.le([b, x, z], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.k{24n}}], Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (few, Unit{}), {==}) : Gc.Le(Nat.add(z, 1n+Nat.add(b, x)), Nat.add(960n, b))}
  +lo2 = {Li.le([b, x], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}) : Gc.Le(b, 1n+Nat.add(b, x))}
  both(xs, S.Watched.noted(zs), k, y, shown, 1n+Nat.add(b, 0n), w, n,
    olds(xs, 1n+Nat.add(b, 0n), b, m0, vs, k, y, ks, shown, S.Call.frames(c), w, (%Equal.sym(Nat, 1n+Nat.add(b, 0n), 1n+b, e) : Gc.Le(b, _); K.le.right(1n, b)), (%Equal.sym(Nat, 1n+Nat.add(b, 0n), 1n+b, e) : Gc.Le(Nat.add(x, _), Nat.add(960n, b)); a1), r, u, ne, h),
    (%Equal.sym(Nat, 1n+Nat.add(b, 0n), 1n+b, e) : N.Watched.at(S.Watched.noted(zs), k, y, shown, Nat.add(x, _), w, n); %spot(b, x) : N.Watched.at(S.Watched.noted(zs), k, y, shown, _, w, n);
      news(zs, 1n+Nat.add(b, x), i, b, m0, vs, k, y, ks, shown, c, w, lo2, a2, r, u, l, f)))

def room.of(+c: Nat, +x: Nat, +a: Nat, +d: Nat, +b: Nat, +m0: H.Mem(), +vs: List<&2, S.Put>, +k: H.Mem(), +r: Room(b, m0, vs, k), +z: {a == b : Nat}, +dl: Gc.Le(b, d), +dh: Gc.Le(1n+d, Nat.add(960n, b)), h: {Nt.Mem.get(S.Puts.on(vs, m0), a) == Nt.Wd.num{c} : Nt.Wd}, f: {Nt.Mem.get(S.Puts.on(vs, m0), d) == Nt.Wd.num{x} : Nt.Wd}, l: Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n))) -> Gc.And({Nt.Mem.get(k, a) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, z => Gc.And({Nt.Mem.get(k, d) == Nt.Wd.num{z} : Nt.Wd}, Gc.And(Gc.Le(z, 24n), Gc.Le(c, 24n))))):
  (Equal.trans(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(S.Puts.on(vs, m0), a), Nt.Wd.num{c}, get(b, m0, vs, k, a, (%Equal.sym(Nat, a, b, z) : Gc.Le(b, _); K.le.refl(b)), (%Equal.sym(Nat, a, b, z) : Gc.Le(1n+_, Nat.add(960n, b)); No.head.in(b)), r), h),
    (x, (Equal.trans(Nt.Wd, Nt.Mem.get(k, d), Nt.Mem.get(S.Puts.on(vs, m0), d), Nt.Wd.num{x}, get(b, m0, vs, k, d, dl, dh, r), f), l)))

# LEMMA: how many frames the list has, and the last word of its room
def room(+c: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +rs: Gc.Regs, +y: S.Lay, +m0: H.Mem(), +vs: List<&2, S.Put>, +k: H.Mem(), +r: Room(b, m0, vs, k), h: N.Room.now(S.Puts.on(vs, m0), No.Sp(start, lim, b, old, rs, y), c)) -> N.Room.now(k, No.Sp(start, lim, b, old, rs, y), c):
  (e, (+x, (f, l))) = h
  room.of(c, x, Nat.sub(1n+Nat.add(b, 0n), 1n), 1n+Nat.add(b, 958n), b, m0, vs, k, r, No.head(b), Li.le([b], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Unit{}, {==}), No.late.in(b), e, f, l)
