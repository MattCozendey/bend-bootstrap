# The first lane at its next call
# ===============================
#
# Road.law of ./lanes_road.bend leads the lane to its next call, with what Native says of it there (Stands of ./lanes_turns.bend). LEMMA arrives makes At of ./lanes_solo_call.bend from this: the places are those of the call before, and the
# memory may be longer. What Flow did (the run to the call, and who holds its frames) and the limit of the registers are premises here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Gl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../tuning.bend as Tl
import ./lanes_words.bend as Lw
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_offer_real.bend as Of
import ./lanes_memory.bend as Em
import ./lanes_make_memory.bend as Mk
import ./lanes_make_numbers.bend as Mn
import ./lanes_due_places.bend as Dp
import ./lanes_watch.bend as Wa
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_goes.bend as Go
import ./lanes_shows_told.bend as St
import ./lanes_home_proof.bend as Ho
import ./lanes_next_space.bend as Sp
import ./lanes_next_room.bend as Rm
import ./lanes_next_over.bend as Ov
import ./lanes_next_means.bend as Ne
import ./lanes_jump_proof.bend as Jo
import ./lanes_next_way.bend as Wy
import ./lanes_meets.bend as Mt
import ./path_ways.bend as Pw
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_pass.bend as Pa
import ./lanes_next_on.bend as No
import ./lanes_stands_watch.bend as Wt
import ./lanes_solo_call.bend as Ca

def Words() -> Data:
  List<&2, Nt.Wd>

def L() -> Rt.Layout:
  Tl.layout()

# The places of the first lane alone
# ----------------------------------

def Home(+y: Rt.Layout, s: S.Space) -> Data:
  match s:
    case S.Space{+start, +lim, +base, +old, _, _}:
      Gc.And({start == Rt.Layout.start(y) : Nat}, Gc.And({lim == Rt.Layout.lim(y) : Nat}, Gc.And({base == Rt.Layout.start(y) : Nat}, {old == Rt.Layout.old(y) : Nat})))

def home(+y: Rt.Layout, +fx: Ss.Fix, s: S.Space, s2: S.Space, k: Tu.Space.like(s, s2), rs: N.Rested(y, None{}, 0n, 0, s), li: N.Root.limits([S.Lane{0n, s}], y, fx, None{})) -> Home(y, s2):
  match s s2 k rs li:
    case S.Space{+start, +lim, +base, +old, _, _} S.Space{+start2, +lim2, +base2, +old2, _, _} Tuple{e1, Tuple{e2, Tuple{e3, Tuple{e4, _}}}} Tuple{a, Tuple{b, c}} Tuple{d, _}:
      (Equal.trans(Nat, start2, start, Rt.Layout.start(y), e1, a), (Equal.trans(Nat, lim2, lim, Rt.Layout.lim(y), e2, b), (Equal.trans(Nat, base2, base, Rt.Layout.start(y), e3, d), Equal.trans(Nat, old2, old, Rt.Layout.old(y), e4, c))))

# a space with these places
def Sh(+r: Gc.Regs, +ly: S.Lay) -> S.Space:
  S.Space{Rt.Layout.start(L()), Rt.Layout.lim(L()), Rt.Layout.start(L()), Rt.Layout.old(L()), r, ly}

# what the next call says of the space, and how long the memory is there
def Gets(+y: Rt.Layout, +fx: Ss.Fix, +m: Words(), +s: S.Space, +v: Mm.Buffers) -> Data:
  Gc.And(S.Space.fit(y, s), Gc.And(N.Room.now(m, s, 0n), Gc.And(Sp.Pages(y, Go.Space.regs(s)), Gc.And(Em.First(fx, None{}, Go.Space.regs(s)), Hp.Ex(Nat, q => Rm.Paged(0n, s, v, q))))))

# Space and Places of ./lanes_solo_call.bend, but for the words
def Spaced(+y: Rt.Layout, +fx: Ss.Fix, +m: Words(), +x: S.Space, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Cells.fine(y, B.One(m, x)), Gc.And(Gc.And(N.Spaces.order([S.Lane{0n, x}], y), N.Room.now(m, x, 0n)), Gc.And(N.Spaces.pages([S.Lane{0n, x}], y), Gc.And(N.Root.limits([S.Lane{0n, x}], y, fx, None{}), N.Rested(y, None{}, 0n, 0, x))))),
    N.Cells.real(y, v, B.One(m, x)))

def ends(+y: Rt.Layout, s: S.Space, f: S.Space.fit(y, s)) -> N.Regs.ends(Go.Space.regs(s)):
  match s f:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, S.Lay{_, _}} Tuple{_, Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, t}}}}}}:
      t
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, S.Lay{_, _}} Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, t}}}}}}}}}:
      t

def old.in(+r: Gc.Regs, h: Sp.Pages(L(), r)) -> Gc.Le(Rt.Layout.old(L()), Gc.Regs.end(r)):
  (+p, (+e, (a, _))) = h
  %Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(p, N.Page.words()), e) : Gc.Le(Rt.Layout.old(L()), _)
  K.le.trans(Rt.Layout.old(L()), Nat.mul(Rt.Layout.pages(L()), N.Page.words()), Nat.mul(p, N.Page.words()), {==}, Gl.le.mul(Rt.Layout.pages(L()), p, N.Page.words(), a))

def real(+m: Words(), +r: Gc.Regs, +ly: S.Lay, +v: Mm.Buffers, +oe: Gc.Le(Rt.Layout.old(L()), Gc.Regs.end(r)), h: Hp.Ex(Nat, q => Rm.Paged(0n, Sh(r, ly), v, q))) -> N.Cells.real(L(), v, B.One(m, Sh(r, ly))):
  (+q, (+sq, (+pg, +t))) = h
  +n = U32.mul(U32.from_nat(q), 16384)
  Ho.real(m, Nt.Wd.num{0n}, Nt.Wd.num{0n}, 0n, 0n, Gc.Regs.end(r), Nt.Wd.num{0n}, Nil{}, v, n, pg, oe,
    (%Equal.sym(Nat, U32.to_nat(U32.shrn(n, 1n)), Mn.W(q), Mk.half.size(q, sq)) : Gc.Le(Gc.Regs.end(r), _); %Equal.sym(Nat, Mn.W(q), Dp.Total(q), Dp.total(q)) : Gc.Le(Gc.Regs.end(r), _); t))

def spaced.home(+fx: Ss.Fix, +m: Words(), +r: Gc.Regs, +ly: S.Lay, +v: Mm.Buffers, h: Gets(L(), fx, m, Sh(r, ly), v)) -> Spaced(L(), fx, m, Sh(r, ly), v):
  (+f, (+rm, (+pg, (+fi, +q)))) = h
  ((((f, Unit{}), (({==}, (Unit{}, (Unit{}, Unit{}))), {==})), (((({==}, {==}), Unit{}), rm), ((pg, (ends(L(), Sh(r, ly), f), Unit{})), (({==}, fi), ({==}, ({==}, {==})))))), real(m, r, ly, v, old.in(r, pg), q))

def spaced.at(+fx: Ss.Fix, +m: Words(), s: S.Space, +v: Mm.Buffers, h: Home(L(), s)) -> (Gets(L(), fx, m, s, v) -> Spaced(L(), fx, m, s, v)):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, +ly} Tuple{a, Tuple{b, Tuple{c, d}}}:
      %Equal.sym(Nat, start, Rt.Layout.start(L()), a) : (Gets(L(), fx, m, S.Space{_, lim, base, old, r, ly}, v) -> Spaced(L(), fx, m, S.Space{_, lim, base, old, r, ly}, v))
      %Equal.sym(Nat, lim, Rt.Layout.lim(L()), b) : (Gets(L(), fx, m, S.Space{Rt.Layout.start(L()), _, base, old, r, ly}, v) -> Spaced(L(), fx, m, S.Space{Rt.Layout.start(L()), _, base, old, r, ly}, v))
      %Equal.sym(Nat, base, Rt.Layout.start(L()), c) : (Gets(L(), fx, m, S.Space{Rt.Layout.start(L()), Rt.Layout.lim(L()), _, old, r, ly}, v) -> Spaced(L(), fx, m, S.Space{Rt.Layout.start(L()), Rt.Layout.lim(L()), _, old, r, ly}, v))
      %Equal.sym(Nat, old, Rt.Layout.old(L()), d) : (Gets(L(), fx, m, S.Space{Rt.Layout.start(L()), Rt.Layout.lim(L()), Rt.Layout.start(L()), _, r, ly}, v) -> Spaced(L(), fx, m, S.Space{Rt.Layout.start(L()), Rt.Layout.lim(L()), Rt.Layout.start(L()), _, r, ly}, v))
      (x => spaced.home(fx, m, r, ly, v, x))

def spaced(+y: Rt.Layout, +ly: {y == L() : Rt.Layout}, +fx: Ss.Fix, +m: Words(), +s: S.Space, +v: Mm.Buffers) -> (Home(y, s) -> Gets(y, fx, m, s, v) -> Spaced(y, fx, m, s, v)):
  %Equal.sym(Rt.Layout, y, L(), ly) : (Home(_, s) -> Gets(_, fx, m, s, v) -> Spaced(_, fx, m, s, v))
  (h => g => spaced.at(fx, m, s, v, h)(g))

# What Native says at the call
# ----------------------------

def facts.pages(+y: Rt.Layout, +x: Ss.Fix, s: S.Space, h: Sp.Facts(y, x, 0n, s)) -> Sp.Pages(y, Go.Space.regs(s)):
  match s h:
    case S.Space{_, _, _, _, _, S.Lay{_, _}} Tuple{_, Tuple{p, _}}:
      p

# the words that the state says of the slice, whoever else is there
def Says(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +d: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +v: Mm.Buffers, +m: Words(), +x: S.Space) -> Data:
  Gc.And(S.Control.is(v, 0, 0), Gc.And(Se.Cells.told(n, ms, v, B.One(m, x)), N.Call.at(n, ms, top, 0n, d, k, z, v, B.One(m, x), x)))

def says(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +d: Ss.Call, +k: Nt.Wd, z: S.Cpu, +v: Mm.Buffers, +m: Words(), +x: S.Space, +ss: List<&2, S.Lane>, +h: N.Call.at(n, ms, top, 0n, d, k, z, v, S.Cells{m, Nil{}, Nil{}, ss}, x)) -> Says(n, ms, top, d, k, z, v, m, x):
  match z h:
    case S.Cpu{_, _, _, _, _} +h:
      (+bk, (+at, (+ws, (_, (_, (_, (_, (_, (+wo, (_, (_, (_, (_, (_, ((+c0, _), _))))))))))))))) = h
      (c0, (St.told(n, ms, v, m, Nil{}, Nil{}, [S.Lane{0n, x}], wo), h))

def close(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +s: Fl.Step, +d: Ss.Call, +w: Nt.Wd, +m2: Words(), +x2: S.Space, +z: S.Cpu, +v: Mm.Buffers, called: Ca.Called(N.Prog{bs, n, y, top, two, ms}, s, d),
  sy: Says(n, ms, top, d, w, z, v, m2, x2), sp: Spaced(y, fx, m2, x2, v), sq: B.Spare.at(y, two, m2, x2, v), ci: N.Calls.in(v, two)) -> Ca.At(N.Prog{bs, n, y, top, two, ms}, fx, s, d, m2, x2, z, v):
  (c0, (to, ca)) = sy
  ((fine, ((order, room), rest)), re) = sp
  (called, (((fine, ((order, (room, sq)), rest)), (re, to)), (c0, (ci, (w, ca)))))

def gets(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +fn: Ss.Fix, +m: Words(), +x: S.Space, +d: Ss.Call, +m2: Words(), +x2: S.Space, +v: Mm.Buffers, +cs: S.Cells, +p: Bl.Where, +e: Hp.Eng,
  +v0: Mm.Buffers, sp: Ca.Space(N.Prog{bs, n, y, top, two, ms}, fx, m, x, v0), +k: Tu.Space.like(x, x2), wi: Bl.Where.is(0n, y, cs, x2, p), ti: Bl.Lane.tight(fn, p, Bl.Space.here(x2, m2, e), Gc.Tree.nil{}), kn: Ov.Known(y, top, two, fn, 0n, d, x2, v), fi: Em.First(fx, None{}, Go.Space.regs(x2))) -> Gc.And(Home(y, x2), Gets(y, fx, m2, x2, v)):
  (((ft, _), _), (_, (_, (li, rs)))) = sp
  (_, (+fa, (_, pg))) = kn
  (home(y, fx, x, x2, k, rs, li), (Sp.fit(y, fn, 0n, x, x2, k, ft, fa), (Rm.room(fn, p, x2, 0n, y, cs, m2, e, Gc.Tree.nil{}, wi, ti, {==}), (facts.pages(y, fn, x2, fa), (fi, pg)))))

def spaced.of(+y: Rt.Layout, +ly: {y == L() : Rt.Layout}, +fx: Ss.Fix, +m: Words(), +s: S.Space, +v: Mm.Buffers, h: Gc.And(Home(y, s), Gets(y, fx, m, s, v))) -> Spaced(y, fx, m, s, v):
  (a, b) = h
  spaced(y, ly, fx, m, s, v)(a)(b)

# LEMMA. c: the call before, in the space x and the memory m. ss: the cells that the road speaks of have the space of the call before
def at.of(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +fn: Ss.Fix, +s: Fl.Step, +m: Words(), +x: S.Space, +d: Ss.Call, +m2: Words(), +x2: S.Space, +z: S.Cpu, +v: Mm.Buffers, +ss: List<&2, S.Lane>, +p: Bl.Where, +e: Hp.Eng, +ws: Bl.Words(), +o: Ss.Go,
  +ly: {y == L() : Rt.Layout}, +v0: Mm.Buffers, sp: Ca.Space(N.Prog{bs, n, y, top, two, ms}, fx, m, x, v0), +k: Tu.Space.like(x, x2), st: Tu.Stands(N.Prog{bs, n, y, top, two, ms}, fn, 0n, d, z, v, S.Cells{m2, Nil{}, Nil{}, ss}, x2, p, e, Gc.Tree.nil{}, ws, o), fr: Tu.Fresh(N.Prog{bs, n, y, top, two, ms}, d, v), +gd: {Ss.Call.is_good(d) == True{} : Bool},
  run: Hp.Ex(Nat, j => {Fl.State.run(j, bs, s) == Ss.Call.step(bs, d) : Fl.Step}), held: Of.Held(S.Call.frames(d), None{}, bs, s), size: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, fi: Em.First(fx, None{}, Go.Space.regs(x2)), sq: B.Spare.at(y, two, m2, x2, v)) -> Ca.At(N.Prog{bs, n, y, top, two, ms}, fx, s, d, m2, x2, z, v):
  (+w, (_, ((calls, _), (+wi, (+ti, (_, (_, (has, (en, _))))))))) = st
  ((_, there), sc) = fr
  close(bs, n, y, top, two, ms, fx, s, d, w, m2, x2, z, v, (run, (held, (gd, there))), says(n, ms, top, d, w, z, v, m2, x2, ss, calls),
    spaced.of(y, ly, fx, m2, x2, v, gets(bs, n, y, top, two, ms, fx, fn, m, x, d, m2, x2, v, S.Cells{m2, Nil{}, Nil{}, ss}, p, e, v0, sp, k, wi, ti,
      Ov.known.of(bs, n, y, top, two, ms, fn, 0n, d, m2, x2, Gc.Tree.nil{}, v, S.Cells{m2, Nil{}, Nil{}, ss}, p, e, gd, wi, ti, en, Ov.layout(fn, bs, n, y, top, two, ms, v, has)), fi)), sq, (sc, size))

# What Flow did
# -------------

# the program is alone: the state has one task, which is at the call c
def Alone(+bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call) -> Type:
  J.Means(bs, s, Ne.All(Nil{}, Nil{}, Nil{}, None{}, None{}, 0n, c, Nil{}))

def alone(+g: N.Prog, +s: Fl.Step, +c: Ss.Call, h: Ca.Called(g, s, c)) -> Alone(N.Prog.blocks(g), s, c):
  ((+n, +e), (held, su)) = h
  (((((n, e), (su, Unit{})), Unit{}), (Unit{}, (({==}, (Unit{}, ({==}, ({==}, {==})))), (Unit{}, Unit{})))), (((Unit{}, held), Unit{}), Unit{}))

def called.of(+g: N.Prog, +s: Fl.Step, +c: Ss.Call, h: Alone(N.Prog.blocks(g), s, c)) -> Ca.Called(g, s, c):
  (((((+n, +e), (+su, _)), _), _), (((_, +held), _), _)) = h
  ((n, e), (held, su))

def there(x: Ss.Fix) -> J.Rt.there(Ss.Fix.bs(x)):
  match x:
    case Ss.Fix{_, _, _, +st, +ps}:
      Pa.there(st, ps)

# the function of the next call is there: the lane stands at it
def hop(+bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +d: Ss.Call, +rt: J.Rt.there(bs), +g: S.Call.suits(bs, d), h: Mt.Hop(bs, c, d), m: Alone(bs, s, c)) -> Alone(bs, s, d):
  match h:
    case Inl{Tuple{+i, Tuple{+u, Tuple{+go, +k}}}}:
      Jo.runs(bs, s, Nil{}, Nil{}, Nil{}, None{}, None{}, 0n, c, d, i, u, Nil{}, Nil{}, Jo.open(bs, s, Nil{}, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}, Nil{}, Nil{}, None{}, m), (Mt.goes.plain(Pw.Call.away(c), bs, i, u, Ss.Call.step(bs, c), d, go), (g, Ne.pasts(c, bs, None{}, Nil{}, No.keeps.over(bs, c, k), K.le.of_zero(No.Len(Bl.Call.below(c)))))))
    case Inr{Tuple{a, t}}:
      Jo.passes(bs, s, Nil{}, Nil{}, Nil{}, None{}, None{}, 0n, c, d, Nil{}, Jo.open(bs, s, Nil{}, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}, Nil{}, Nil{}, None{}, m), (a, (t, (g, rt))))

def block(+bs: S.Blocks(), +s: Fl.Step, +a: Mt.Pose, +b: Mt.Pose, +rt: J.Rt.there(bs), h: Mt.Blocks(1n, bs, a, b), +th: S.There(bs, Mt.Pose.call(b)), m: Alone(bs, s, Mt.Pose.call(a))) -> Alone(bs, s, Mt.Pose.call(b)):
  (+d, ((p, _), (+g, +e))) = h
  %e : Alone(bs, s, Mt.Pose.call(_))
  hop(bs, s, Mt.Pose.call(a), Mt.Pose.call(d), rt, (g, (%Equal.sym(Mt.Pose, d, b, e) : S.There(bs, Mt.Pose.call(_)); th)), p, m)

# LEMMA: the next call is one of the run too
def called(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +a: Mt.Pose, +b: Mt.Pose, +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, h: Mt.Blocks(1n, N.Prog.blocks(g), a, b), +th: S.There(N.Prog.blocks(g), Mt.Pose.call(b)), c: Ca.Called(g, s, Mt.Pose.call(a))) -> Ca.Called(g, s, Mt.Pose.call(b)):
  called.of(g, s, Mt.Pose.call(b), block(N.Prog.blocks(g), s, a, b, (%Equal.sym(S.Blocks(), N.Prog.blocks(g), Ss.Fix.bs(x), e) : J.Rt.there(_); there(x)), h, th, alone(g, s, Mt.Pose.call(a), c)))

def Pose.trees(a: Mt.Pose) -> Gc.Tree:
  match a:
    case Mt.Pose{_, _, _, _, zs}:
      zs

def stays.trees(a: Mt.Pose, b: Mt.Pose, h: Mt.Stays(a, b)) -> {Pose.trees(b) == Pose.trees(a) : Gc.Tree}:
  match a b h:
    case Mt.Pose{_, _, _, _, _} Mt.Pose{_, _, _, _, _} Tuple{_, Tuple{e, _}}:
      e

def trees(+bs: S.Blocks(), +a: Mt.Pose, +b: Mt.Pose, h: Mt.Blocks(1n, bs, a, b)) -> {Pose.trees(b) == Pose.trees(a) : Gc.Tree}:
  (+d, ((_, (st, _)), (_, +e))) = h
  %e : {Pose.trees(_) == Pose.trees(a) : Gc.Tree}
  stays.trees(a, d, st)

# The next call
# -------------

def call.suits(+g: N.Prog, +s: Fl.Step, +c: Ss.Call, h: Ca.Called(g, s, c)) -> Gc.And(Hp.Ex(Nat, j => {Fl.State.run(j, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), Gc.And(Of.Held(S.Call.frames(c), None{}, N.Prog.blocks(g), s), {Ss.Call.is_good(c) == True{} : Bool})):
  (a, (b, (c0, _))) = h
  (a, (b, c0))

def at.stands(+g: N.Prog, +fx: Ss.Fix, +fn: Ss.Fix, +s: Fl.Step, +m: Words(), +x: S.Space, +d: Ss.Call, +m2: Words(), +x2: S.Space, +z: S.Cpu, +v: Mm.Buffers, +ss: List<&2, S.Lane>, +p: Bl.Where, +e: Hp.Eng, +ws: Bl.Words(), +o: Ss.Go, +ly: {N.Prog.layout(g) == L() : Rt.Layout}, +v0: Mm.Buffers, sp: Ca.Space(g, fx, m, x, v0), +k: Tu.Space.like(x, x2),
  st: Tu.Stands(g, fn, 0n, d, z, v, S.Cells{m2, Nil{}, Nil{}, ss}, x2, p, e, Gc.Tree.nil{}, ws, o), fr: Tu.Fresh(g, d, v), c: Gc.And(Hp.Ex(Nat, j => {Fl.State.run(j, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), d) : Fl.Step}), Gc.And(Of.Held(S.Call.frames(d), None{}, N.Prog.blocks(g), s), {Ss.Call.is_good(d) == True{} : Bool})),
  size: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}, fi: Em.First(fx, None{}, Go.Space.regs(x2)), sq: B.Spare.at(N.Prog.layout(g), N.Prog.two(g), m2, x2, v)) -> Ca.At(g, fx, s, d, m2, x2, z, v):
  match g ly sp st fr c size sq:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +ly sp st fr Tuple{run, Tuple{held, +gd}} size sq:
      at.of(bs, n, y, top, two, ms, fx, fn, s, m, x, d, m2, x2, z, v, ss, p, e, ws, o, ly, v0, sp, k, st, fr, gd, run, held, size, fi, sq)

# LEMMA at: the lane stands at a call of the run, in the places of the call before
def at(+g: N.Prog, +fx: Ss.Fix, +fn: Ss.Fix, +s: Fl.Step, +m: Words(), +x: S.Space, +d: Ss.Call, +m2: Words(), +x2: S.Space, +z: S.Cpu, +v: Mm.Buffers, +ss: List<&2, S.Lane>, +p: Bl.Where, +e: Hp.Eng, +ws: Bl.Words(), +o: Ss.Go, +ly: {N.Prog.layout(g) == L() : Rt.Layout}, +v0: Mm.Buffers, sp: Ca.Space(g, fx, m, x, v0), +k: Tu.Space.like(x, x2),
  st: Tu.Stands(g, fn, 0n, d, z, v, S.Cells{m2, Nil{}, Nil{}, ss}, x2, p, e, Gc.Tree.nil{}, ws, o), fr: Tu.Fresh(g, d, v), c: Ca.Called(g, s, d),
  size: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}, fi: Em.First(fx, None{}, Go.Space.regs(x2)), sq: B.Spare.at(N.Prog.layout(g), N.Prog.two(g), m2, x2, v)) -> Ca.At(g, fx, s, d, m2, x2, z, v):
  at.stands(g, fx, fn, s, m, x, d, m2, x2, z, v, ss, p, e, ws, o, ly, v0, sp, k, st, fr, call.suits(g, s, d, c), size, fi, sq)
