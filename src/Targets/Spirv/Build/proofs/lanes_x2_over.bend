# X2: a dispatch of the first module, when a turn ends in it
# ==========================================================
#
# What one dispatch of the first module gives (Out): the program is before its first call (Ahead), behind a call, or its turn ended in this dispatch (Ended). In the last case the lane goes on from the last call (Past of lanes_solo_on.bend) to the
# host, which has to hear what the turn gave; LAW Ends says how: a Way, or an Early for ever when the program went on without the slices of control. LEMMA past: then the rest of this dispatch is as before a first call. No first call comes in it: the host has to answer first.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/sizes_kept.bend as Sk
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/host/low.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_first.bend as Fi
import ./lanes_first_rest.bend as Fr
import ./lanes_first_turn.bend as Ft
import ./lanes_boots.bend as Br
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_main.bend as Mn
import ./lanes_solo_turns.bend as Tn
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_early.bend as Es
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_on.bend as Son
import ./lanes_solo_state.bend as Sst
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_zeros.bend as Ze
import ./lanes_control_zero.bend as Cz

def MU() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# What a dispatch gives
# ---------------------

# the first lane ends the dispatch before the first call. cs: the buffers before it, with m passes of the loop. u: those for the host
def Ahead(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers) -> Type:
  Sigma<Br.Vars(), ws => Sigma<Mm.Buffers, u => {Fs.Run(m, cs) == Some{Me.St{ws, u}} : Mst()} & Sigma<Nat, j => Gc.Le(1n+j, k) & X.Ahead(False{}, b, j, z, o, s, xs, u)>>>

# the turn that starts at s ends with r
def Gives(+z: X.Fixed, +s: Fl.Step, +r: Fl.Val) -> Data:
  Hp.Ex(Nat, n => {Fl.State.run(n, X.Fixed.blocks(z), s) == Fl.Step.done{r} : Fl.Step})

def Steps(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +r: Fl.Val) -> Nat:
  X.Done.steps(X.Fixed.size(z), s, r, xs)

def Said(+r: Fl.Val) -> Br.Says:
  Br.Says.gives{Fp.Val.turn(r)}

def Then(+s: Fl.Step, +xs: X.Bs(), +r: Fl.Val) -> Fl.Step:
  Br.Start.next(Fp.Val.turn(r), xs, s)

# THE TURN ENDED, and the host does not know it yet
def Ended(+z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +u: Mm.Buffers) -> Type:
  Sigma<Fl.Val, r => Gc.And({o == Br.Says.has{} : Br.Says}, Gives(z, s, r)) & Sigma<Nat, j => Gc.Le(1n+j, 1n+Steps(z, s, xs, r)) & X.Ahead(False{}, b, j, z, Said(r), Then(s, xs, r), xs, u)>>

# WHAT A DISPATCH GIVES
def Out(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers) -> Type:
  Sigma<Br.Vars(), ws => Sigma<Mm.Buffers, u => {Fs.Run(m, cs) == Some{Me.St{ws, u}} : Mst()} &
    Either<(Sigma<Nat, j => Gc.Le(1n+j, k) & X.Ahead(False{}, b, j, z, o, s, xs, u)>), Either<({o == Br.Says.has{} : Br.Says} & X.Behind(False{}, b, X.Fixed.g(z), X.Fixed.x(z), s, u)), Ended(z, b, o, s, xs, u)>>>>

def ahead(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, h: Ahead(z, b, k, o, s, xs, m, cs)) -> Out(z, b, k, o, s, xs, m, cs):
  (+ws, (+u, (e, x))) = h
  (ws, (u, (e, Inl{x})))

def ended(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +r: Fl.Val, f: Gc.And({o == Br.Says.has{} : Br.Says}, Gives(z, s, r)), h: Ahead(z, b, 1n+Steps(z, s, xs, r), Said(r), Then(s, xs, r), xs, m, cs)) -> Out(z, b, k, o, s, xs, m, cs):
  (+ws, (+u, (e, x))) = h
  (ws, (u, (e, Inr{Inr{(r, (f, x))}})))

# The size of control
# -------------------

# control has the slices of all lanes, and nothing is behind the machines
def Wide(+two: Nat, +cs: Mm.Buffers) -> Data:
  X.Slices(two, cs)

def size(+u: Mm.Buffers, +w: Mm.Buffers, +e: {Mz.Sizes(w) == Mz.Sizes(u) : Tr.Tree<U32>}) -> {W.Size(w, 0) == W.Size(u, 0) : MU()}:
  Equal.trans(MU(), W.Size(w, 0), Tr.Tree.get(U32, Mz.Sizes(w), 0), W.Size(u, 0), Equal.sym(MU(), Tr.Tree.get(U32, Mz.Sizes(w), 0), W.Size(w, 0), Mz.size.at(w, 0)),
    Equal.trans(MU(), Tr.Tree.get(U32, Mz.Sizes(w), 0), Tr.Tree.get(U32, Mz.Sizes(u), 0), W.Size(u, 0), Equal.cong(Tr.Tree<U32>, MU(), t => Tr.Tree.get(U32, t, 0), Mz.Sizes(w), Mz.Sizes(u), e), Mz.size.at(u, 0)))

def sizes(+m: Nat, +cs: Mm.Buffers, +ws: Br.Vars(), +u: Mm.Buffers, +e: {Fs.Run(m, cs) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}) -> {W.Size(u, 0) == W.Size(cs, 0) : MU()}:
  size(cs, u, Sk.shader(Ma.Machine.shader(), m, 0, cs, Me.St{ws, u}, e))

def wide(+two: Nat, +cs: Mm.Buffers, +u: Mm.Buffers, +e: {W.Size(u, 0) == W.Size(cs, 0) : MU()}, +t: Fr.Tail(two, cs, u), h: Wide(two, cs)) -> Wide(two, u):
  match h:
    case Tuple{Tuple{Tuple{+n, Tuple{s, l}}, Tuple{+n2, Tuple{s2, l2}}}, b}:
      (((n, (Equal.trans(MU(), W.Size(u, 0), W.Size(cs, 0), Some{n}, e, s), l)), (n2, (Equal.trans(MU(), W.Size(u, 0), W.Size(cs, 0), Some{n2}, e, s2), l2))), Sst.blank(two, cs, u, t, b))

# THE LAW
# -------

def Sized(+z: X.Fixed, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Br.Memory(cs), Mn.Whole(cs, 2)), Br.Pages.most(cs, X.Fixed.most(z)))

# what it gives for one r. G: what is true of the buffers where the road P begins
def Ends.to(-P: Br.Driver -> Br.Says -> Fl.Step -> Nat -> Type, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs()) -> Type:
  Sigma<Fl.Val, r => Gives(z, s, r) & P(X.Fixed.driver(z))(Said(r))(Then(s, xs, r))(Steps(z, s, xs, r))>

# control has the slices of all lanes. v: what the first lane sees
def Ends.way(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs()) -> Type:
  @+x: S.Cpu -> @+v: Mm.Buffers -> Ca.Over(X.Fixed.g(z), X.Fixed.x(z), s, x, v) -> Sized(z, v) -> So.Blank(v, N.Prog.two(X.Fixed.g(z))) -> S.Control.is(v, 5, 0) ->
    Br.Count.zero(v) & Ends.to(d => o => s2 => k => So.Way(k, d, X.Fixed.g(z), X.Fixed.x(z), s2, False{}, o, xs, x, v), z, s, xs)

# control has no slices, and never gets them. cs: all buffers, and v what the first lane sees of them
def Ends.early(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs()) -> Type:
  @+x: S.Cpu -> @+v: Mm.Buffers -> @+cs: Mm.Buffers -> Ca.Over(X.Fixed.g(z), X.Fixed.x(z), s, x, v) -> Sized(z, v) -> S.View.of(cs, 0n, N.Prog.two(X.Fixed.g(z)), v) -> S.Control.is(cs, G.Wait.wide(), 0) -> S.Control.is(cs, 5, 0) ->
    So.Early.count(cs) & Ends.to(d => o => s2 => k => So.Early(k, False{}, d, X.Fixed.g(z), X.Fixed.x(z), s2, False{}, o, xs, x, cs), z, s, xs)

def Ends(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs()) -> Type:
  Ends.way(z, s, xs) & Ends.early(z, s, xs)

# only a program that has the input can come to the end of the turn
def Once(+o: Br.Says, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs()) -> Type:
  {o == Br.Says.has{} : Br.Says} -> Ends(z, s, xs)

# LAW Ends, for each turn of a session. xs: the responses that the host still has
def Ends.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+xs: X.Bs() -> L.Turn.at(z, s, xs) -> Ends(z, s, xs)

def sized(+z: X.Fixed, +v: Mm.Buffers, +cs: Mm.Buffers, h: Sized(z, cs), sh: Fs.Shares(v, cs)) -> Sized(z, v):
  (((+a, (ea, pa)), (+b, (eb, pb))), (+n, (+m, ((en, em), l)))) = h
  (_, (+s1, +s2)) = sh
  (((a, (Equal.trans(MU(), W.Size(v, 1), W.Size(cs, 1), Some{a}, s1, ea), pa)), (b, (Equal.trans(MU(), W.Size(v, 2), W.Size(cs, 2), Some{b}, s2, eb), pb))),
    (n, (m, ((Equal.trans(MU(), W.Size(v, 1), W.Size(cs, 1), Some{n}, s1, en), Equal.trans(MU(), W.Size(v, 2), W.Size(cs, 2), Some{m}, s2, em)), l))))

# The dispatch ends on a Way
# --------------------------

def rest(+g: N.Prog, +cs: Mm.Buffers, h: Wide(N.Prog.two(g), cs)) -> A.Rest(g, 0, 0, 1n, cs):
  ((f, _), b) = h
  Ze.rest(g, cs, f, b)

# the words of the first lane at cs2, some time in the dispatch
def blank(+two: Nat, +cs: Mm.Buffers, +cs2: Mm.Buffers, +w: Mm.Buffers, +vw: S.View.of(cs2, 0n, two, w), +t: Fr.Tail(two, cs, cs2), h: Wide(two, cs)) -> So.Blank(w, two):
  (_, b) = h
  Ze.blank(w, two, Fi.zero.slice(128n, 0n, cs2, two, w, vw, Sst.blank(two, cs, cs2, t, b), {==}, {==}))

def ends.to(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +wd: Wide(N.Prog.two(X.Fixed.g(z)), cs), h: Fs.Ends(k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, 0, 1n, xs, m, cs)) -> Ahead(z, b, k, o, s, xs, m, cs):
  (+ws, (+u, ((+e, +t), (+j, (le, x))))) = h
  (ws, (u, (e, (j, (le, Inl{(wide(N.Prog.two(X.Fixed.g(z)), cs, u, sizes(m, cs, ws, u, e), t, wd), x)})))))

def trans(+two: Nat, +cs: Mm.Buffers, +cs2: Mm.Buffers, +cs3: Mm.Buffers, t: Fr.Tail(two, cs, cs2), r: Fr.Tail(two, cs2, cs3)) -> Fr.Tail(two, cs, cs3):
  Bh.both.trans(Nat.sub(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), Sl.Slice.links(two)), cs, cs2, cs3, Sl.Slice.links(two), t, r)

# LEMMA. The loop goes on from ws, w and cs2 with n passes, and stops on a Way
def halts(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +wd: Wide(N.Prog.two(X.Fixed.g(z)), cs), +ws: Br.Vars(), +cs2: Mm.Buffers, +w: Mm.Buffers, +n: Nat, +j: Nat, +lk: Gc.Le(j, k), +l: {Fs.Works(m, cs) == Tn.Loop(n, ws, cs2) : Mst()}, +t: Fr.Tail(N.Prog.two(X.Fixed.g(z)), cs, cs2), +bw: So.Blank(w, N.Prog.two(X.Fixed.g(z))), +mem: Br.Memory(w),
  h: Tn.Halted(j, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, o, xs, n, ws, w, cs2)) -> Ahead(z, b, k, o, s, xs, m, cs):
  (+us, (+y, (+w3, (+cs3, (+q, (+i, ((+l3, ((_, +cpu), (+st, ((sa, (+vw, t3)), (c, (five, le)))))), wy))))))) = h
  +two = N.Prog.two(X.Fixed.g(z))
  +g5 = {Fs.writes(y, w3, Fs.big(two, cs3, w3, fw, vw)) : Fs.Wrote5(y, w3)}
  +sv = Fs.links.saves(two, y, w3, fw, g5)
  ends.to(z, b, k, o, s, xs, m, cs, wd, Fs.stops.of(i, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, 0, 1n, xs, m, cs, w, us, y, w3, cs3, q, fw, g5, K.le.trans(1n+i, j, k, le, lk), Equal.trans(Mst(), Fs.Works(m, cs), Tn.Loop(n, ws, cs2), Some{Me.St{us, cs3}}, l, l3), st, sa,
    trans(two, cs, cs2, cs3, t, t3), c, five, bw, rest(X.Fixed.g(z), cs, wd), mem, wy, Ft.both(Ma.Machine.save(), two, us, w3, cs3, us, Fs.Saves(y, w3), fw, {==}, vw, Fs.save(y, us, w3, cpu, g5), sv), sv))

# The dispatch ends without the slices
# ------------------------------------

def saved.run(+m: Nat, +cs: Mm.Buffers, +ws: Br.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +l: {Fs.Works(m, cs) == Some{Me.St{ws, cs2}} : Mst()}, cpu: S.Vars.cpu(ws, y), +g5: Fs.Wrote5(y, cs2)) -> {Fs.Run(m, cs) == Some{Me.St{ws, Fs.Saves(y, cs2)}} : Mst()}:
  Fs.run(m, cs, ws, cs2, Fs.Saves(y, cs2), l, Fs.save(y, ws, cs2, cpu, g5))

def count.saves(+y: S.Cpu, +w: Mm.Buffers, +g: Fs.Wrote5(y, w), h: So.Early.count(w)) -> So.Early.count(Fs.Saves(y, w)):
  match h:
    case Inl{z}:
      Inl{Fs.moved(y, w, G.Reg.base(), 0, Fs.far(y, w, G.Reg.base(), {==}, g), z)}
    case Inr{c}:
      Inr{Fs.count.saves(y, w, g, c)}

def zeros.saves(+y: S.Cpu, +w: Mm.Buffers, h: Fs.Wrote5(y, w), z: Cz.Zeros(w)) -> Cz.Zeros(Fs.Saves(y, w)):
  match y h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{Tuple{+m1, Tuple{+m2, Tuple{+m3, Tuple{+m4, Tuple{w1, Tuple{w2, Tuple{w3, Tuple{w4, w5}}}}}}}}, _}:
      Cz.write(m4, 0, 10, acc, Fs.Saves(S.Cpu{pc, fp, alt, sp, acc}, w), w5, Cz.write(m3, 0, 9, sp, m4, w4, Cz.write(m2, 0, 8, alt, m3, w3, Cz.write(m1, 0, 7, fp, m2, w2, Cz.write(w, 0, 6, pc, m1, w1, z)))))

# a write of control leaves the memory
def whole.of(+m: Mm.Buffers, +i: U32, +x: U32, +m2: Mm.Buffers, c: W.Changed(m, 0, i, x, m2), z: Cz.Whole(Mm.Buffers.at(m, 1))) -> Cz.Whole(Mm.Buffers.at(m2, 1)):
  (+d, (_, (_, e))) = c
  %e : Cz.Whole(Mm.Buffers.at(_, 1))
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(W.Written(m, 0, i, x, d), 1), Mm.Buffers.at(m, 1), W.with.other(m, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x)), 1, {==})) : Cz.Whole(_)
  z

def whole.at(+m: Mm.Buffers, +i: U32, +x: U32, +m2: Mm.Buffers, h: {Me.Write(m, 0, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, z: Cz.Whole(Mm.Buffers.at(m, 1))) -> Cz.Whole(Mm.Buffers.at(m2, 1)):
  whole.of(m, i, x, m2, W.changed(m, 0, i, x, m2, h), z)

def whole.saves(+y: S.Cpu, +w: Mm.Buffers, h: Fs.Wrote5(y, w), z: Cz.Whole(Mm.Buffers.at(w, 1))) -> Cz.Whole(Mm.Buffers.at(Fs.Saves(y, w), 1)):
  match y h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{Tuple{+m1, Tuple{+m2, Tuple{+m3, Tuple{+m4, Tuple{w1, Tuple{w2, Tuple{w3, Tuple{w4, w5}}}}}}}}, _}:
      whole.at(m4, 10, acc, Fs.Saves(S.Cpu{pc, fp, alt, sp, acc}, w), w5, whole.at(m3, 9, sp, m4, w4, whole.at(m2, 8, alt, m3, w3, whole.at(m1, 7, fp, m2, w2, whole.at(w, 6, pc, m1, w1, z)))))

def early.back(+two: Nat, +y: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +f: A.Fits(two), +h: Fs.Wrote5(y, w), n: So.Early.near(two, Fs.Saves(y, w), u)) -> So.Early.near(two, w, u):
  ((a, e), (g, gw)) = n
  ((Fs.back(True{}, two, y, w, u, f, h, a), Equal.trans(MU(), Me.Read(w, 0, 1), Me.Read(Fs.Saves(y, w), 0, 1), Me.Read(u, 0, 1), Fs.near(y, w, 1, {==}, {==}, {==}, {==}, {==}, h), e)), (z => g(zeros.saves(y, w, h, z)), z1 => gw(whole.saves(y, w, h, z1))))

# LEMMA. bl: of the words behind the machine, when the lane has saved
def stays(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +start: Bool, +p: Nat, +ws: Br.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +q: U32, +le: Gc.Le(2n+p, k), +r: {Fs.Run(m, cs) == Some{Me.St{ws, Fs.Saves(y, cs2)}} : Mst()}, +st: S.Control.is(cs2, 0, q),
  +c: So.Early.count(cs2), +five: S.Control.is(cs2, 5, 0), +bf: {b == False{} : Bool}, +wi: S.Control.is(cs2, G.Wait.wide(), 0), +pl: S.Placed(y), +g5: Fs.Wrote5(y, cs2), bl: X.Blanks(start, X.Fixed.g(z), Fs.Saves(y, cs2)),
  f: @+u: Mm.Buffers -> So.Early.near(N.Prog.two(X.Fixed.g(z)), cs2, u) -> So.Early.at(keep2 => o2 => ys => y2 => w => So.Early(p, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep2, o2, ys, y2, w), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, xs, y, u, Br.Status(u), o)) -> Ahead(z, b, k, o, s, xs, m, cs):
  +two = N.Prog.two(X.Fixed.g(z))
  +u = Fs.Saves(y, cs2)
  +st2 = {Fs.moved(y, cs2, 0, q, Fs.near(y, cs2, 0, {==}, {==}, {==}, {==}, {==}, g5), st) : S.Control.is(u, 0, q)}
  +wi2 = {Fs.moved(y, cs2, G.Wait.wide(), 0, Fs.far(y, cs2, G.Wait.wide(), {==}, g5), wi) : S.Control.is(u, G.Wait.wide(), 0)}
  +kq = {(%Equal.sym(U32, Sv.Spirv.control(u, 0), q, Bh.control(u, 0, q, st2)) : {Tn.Asked(q) == X.Nonzero(_) : Bool}; {==}) : {Tn.Asked(q) == X.Nonzero(Sv.Spirv.control(u, 0)) : Bool}}
  (ws, (u, (r, (1n+p, (le, Inr{(y, (Tn.Asked(q), (start, ((((wi2, bf), (Fs.saved(y, cs2, g5), kq)), (Fs.five.saves(y, cs2, g5, five), (count.saves(y, cs2, g5, c), bl))),
    Inr{((wi2, pl), +u2 => nr => f(u2)(early.back(two, y, cs2, u2, fw, g5, nr)))}))))})))))

# The turn ended
# --------------

def Says.has(o: Br.Says) -> Bool:
  match o:
    case Br.Says.has{}:
      True{}
    case Br.Says.wants{}:
      False{}
    case Br.Says.gives{_}:
      False{}

# the program that gives something is not on its way to a call
def no(-C: Type, +r: Fl.Val, e: {Said(r) == Br.Says.has{} : Br.Says}) -> C:
  K.ft(C, Equal.sym(Bool, False{}, True{}, Equal.cong(Br.Says, Bool, x => Says.has(x), Said(r), Br.Says.has{}, e)))

def way.stops(+d: Nat, +z: X.Fixed, +s: Fl.Step, +r: Fl.Val, +xs: X.Bs(), +n: Nat, +ws: Br.Vars(), +w: Mm.Buffers, +cs2: Mm.Buffers, h: Tn.After(d, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, ws, w, cs2)) -> Tn.Halted(1n+d, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, ws, w, cs2):
  match h:
    case Inl{Tuple{+us, Tuple{+y, Tuple{+w3, Tuple{+cs3, Tuple{+q, Tuple{+j, Tuple{Tuple{l, Tuple{a, Tuple{st, Tuple{c, Tuple{e, Tuple{kept, +le}}}}}}, x}}}}}}}}:
      (us, (y, (w3, (cs3, (q, (j, ((l, (a, (st, (c, (e, (kept, K.lt.weak(j, d, K.le.lt(j, d, le)))))))), x)))))))
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}, _}}}}}}}}:
      no(Tn.Halted(1n+d, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, ws, w, cs2), r, e)

def way.runs(+d: Nat, +z: X.Fixed, +s: Fl.Step, +r: Fl.Val, +xs: X.Bs(), +n: Nat, +ws: Br.Vars(), +y: S.Cpu, +w: Mm.Buffers, +cs2: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +vw: S.View.of(cs2, 0n, N.Prog.two(X.Fixed.g(z)), w), +st: S.Control.is(w, 0, 0), +five: S.Control.is(w, 5, 0), c: Br.Count.zero(w),
  x: So.Way(d, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, False{}, Said(r), xs, y, w), h: Son.Runs(ws, N.Prog.two(X.Fixed.g(z)), y, n)) -> Tn.Halted(1n+d, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, ws, w, cs2):
  match h:
    case Inl{Tuple{+i, Tuple{+run, +le}}}:
      way.stops(d, z, s, r, xs, n, ws, w, cs2, Tn.turns(d, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, i, ws, y, w, cs2, False{}, fw, le, run, vw, st, five, c, x))
    case Inr{Tuple{a, off}}:
      (ws, (y, (w, (cs2, (0, (d, ((Tn.loop.stop(n, ws, cs2, off), (a, (st, ((Tn.same.refl(N.Prog.two(X.Fixed.g(z)), w), Tn.held.refl(N.Prog.two(X.Fixed.g(z)), cs2, w, vw)), (c, (five, K.le.refl(1n+d))))))), x)))))))

def way.of(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +has: {o == Br.Says.has{} : Br.Says}, +wd: Wide(N.Prog.two(X.Fixed.g(z)), cs), +ws: Br.Vars(), +y: S.Cpu, +w: Mm.Buffers, +cs2: Mm.Buffers, +n: Nat, +l: {Fs.Works(m, cs) == Tn.Loop(n, ws, cs2) : Mst()}, rn: Son.Runs(ws, N.Prog.two(X.Fixed.g(z)), y, n), +st: S.Control.is(w, 0, 0), +five: S.Control.is(w, 5, 0), +vw: S.View.of(cs2, 0n, N.Prog.two(X.Fixed.g(z)), w),
  +t: Fr.Tail(N.Prog.two(X.Fixed.g(z)), cs, cs2), +bw: So.Blank(w, N.Prog.two(X.Fixed.g(z))), +mem: Br.Memory(w), h: Br.Count.zero(w) & Ends.to(d => o2 => s2 => k2 => So.Way(k2, d, X.Fixed.g(z), X.Fixed.x(z), s2, False{}, o2, xs, y, w), z, s, xs)) -> Out(z, b, k, o, s, xs, m, cs):
  (c, (+r, (to, x))) = h
  +d = Steps(z, s, xs, r)
  ended(z, b, k, o, s, xs, m, cs, r, (has, to), halts(z, b, 1n+d, Said(r), Then(s, xs, r), xs, m, cs, fw, wd, ws, cs2, w, n, 1n+d, K.le.refl(1n+d), l, t, bw, mem, way.runs(d, z, Then(s, xs, r), r, xs, n, ws, y, w, cs2, fw, vw, st, five, c, x, rn)))

def memory(+z: X.Fixed, +v: Mm.Buffers, h: Sized(z, v)) -> Br.Memory(v):
  ((m, _), _) = h
  m

# LEMMA. The turn ended in a dispatch with the slices of all lanes
def past.way(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +u0: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +has: {o == Br.Says.has{} : Br.Says}, +wd: Wide(N.Prog.two(X.Fixed.g(z)), cs), +f0: S.Control.is(u0, 5, 0), +sz: Sized(z, cs), lw1: Ends.way(z, s, xs), h: Son.Passes(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, u0)) -> Out(z, b, k, o, s, xs, m, cs):
  (+v, ((+v0, (+t, +sh)), (+ws, (+y, (+w, (+cs2, (+n, ((+l, (rn, (+st, (((_, +lw), (+wv, _)), (+vw, +t2))))), ov)))))))) = h
  +two = N.Prog.two(X.Fixed.g(z))
  +t3 = {trans(two, cs, u0, cs2, t, t2) : Fr.Tail(two, cs, cs2)}
  +bw = {blank(two, cs, cs2, w, vw, t3, wd) : So.Blank(w, two)}
  +sw = {sized(z, w, cs, sz, Fs.shares(v, w, cs, lw, sh)) : Sized(z, w)}
  +five = {Son.five(v, w, wv, Son.five(u0, v, Son.viewed(two, v, u0, v0), f0)) : S.Control.is(w, 5, 0)}
  way.of(z, b, k, o, s, xs, m, cs, fw, has, wd, ws, y, w, cs2, n, l, rn, st, five, vw, t3, bw, memory(z, w, sw), lw1(y)(w)(ov)(sw)(bw)(five))

# Without the slices
# ------------------

def early.stops(+d: Nat, +z: X.Fixed, +s: Fl.Step, +r: Fl.Val, +xs: X.Bs(), +n: Nat, +ws: Br.Vars(), +cs2: Mm.Buffers, h: Es.After(d, False{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, ws, cs2)) -> Es.Halted(1n+d, False{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, ws, cs2):
  match h:
    case Inl{Tuple{+us, Tuple{+y, Tuple{+cs3, Tuple{+q, Tuple{+j, Tuple{Tuple{l, Tuple{a, Tuple{st, Tuple{c, Tuple{e, Tuple{kept, +le}}}}}}, x}}}}}}}:
      (us, (y, (cs3, (q, (j, ((l, (a, (st, (c, (e, (kept, K.lt.weak(j, d, K.le.lt(j, d, le)))))))), x))))))
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}}}}}}:
      Bh.never(Es.Halted(1n+d, False{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, ws, cs2), x)
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{e, _}}}, _}}}}}}}}:
      no(Es.Halted(1n+d, False{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, ws, cs2), r, e)

def early.runs(+d: Nat, +z: X.Fixed, +s: Fl.Step, +r: Fl.Val, +xs: X.Bs(), +n: Nat, +ws: Br.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +sz: Es.Sized(cs2), +st: S.Control.is(cs2, 0, 0), +five: S.Control.is(cs2, 5, 0), c: So.Early.count(cs2), x: So.Early(d, False{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, False{}, Said(r), xs, y, cs2), h: Son.Runs(ws, N.Prog.two(X.Fixed.g(z)), y, n)) ->
  Es.Halted(1n+d, False{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, ws, cs2):
  match h:
    case Inl{Tuple{+i, Tuple{+run, +le}}}:
      early.stops(d, z, s, r, xs, n, ws, cs2, Es.turns(d, False{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Said(r), xs, n, i, ws, y, cs2, False{}, le, run, st, five, c, sz, x))
    case Inr{Tuple{Tuple{_, cpu}, off}}:
      (ws, (y, (cs2, (0, (d, ((Tn.loop.stop(n, ws, cs2, off), (cpu, (st, (Es.same.refl(N.Prog.two(X.Fixed.g(z)), cs2, sz), (c, (five, K.le.refl(1n+d))))))), x))))))

def blanks(+g: N.Prog, +start: Bool, +cs: Mm.Buffers, +u: Mm.Buffers, +e: {W.Size(u, 0) == W.Size(cs, 0) : MU()}, h: X.Blanks(start, g, cs)) -> X.Blanks(False{}, g, u):
  (+n, (s, (l, _))) = h
  (n, (Equal.trans(MU(), W.Size(u, 0), W.Size(cs, 0), Some{n}, e, s), (l, Unit{})))

def big(+g: N.Prog, +start: Bool, +cs: Mm.Buffers, +cs2: Mm.Buffers, +e: {W.Size(cs2, 0) == W.Size(cs, 0) : MU()}, h: X.Blanks(start, g, cs)) -> Lw.Big(cs2):
  (+n, (s, (l, _))) = h
  (n, (Equal.trans(MU(), W.Size(cs2, 0), W.Size(cs, 0), Some{n}, e, s), (%Equal.sym(Bool, U32.is_lt(127, n), Nat.is_lt(U32.to_nat(127), U32.to_nat(n)), Na.lt.to(127, n)) : {_ == True{} : Bool}; K.le.lt(127n, U32.to_nat(n), l))))

def has.size(+g: N.Prog, +start: Bool, +cs: Mm.Buffers, h: X.Blanks(start, g, cs)) -> Es.Sized(cs):
  (+n, (s, _)) = h
  (n, s)

def halts.early(j: Nat, +z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), +ws: Br.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +q: U32, +le: Gc.Le(1n+j, k), +l: {Fs.Works(m, cs) == Some{Me.St{ws, cs2}} : Mst()}, +cpu: S.Vars.cpu(ws, y), +st: S.Control.is(cs2, 0, q), +e: {W.Size(cs2, 0) == W.Size(cs, 0) : MU()},
  +c: So.Early.count(cs2), +five: S.Control.is(cs2, 5, 0), +bf: {b == False{} : Bool}, x: So.Early(j, False{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Tn.Asked(q), o, xs, y, cs2)) -> Ahead(z, b, k, o, s, xs, m, cs):
  match j le x:
    case 0n _ no0:
      Bh.never(Ahead(z, b, k, o, s, xs, m, cs), no0)
    case 1n++p +le Inl{no0}:
      Bh.never(Ahead(z, b, k, o, s, xs, m, cs), no0)
    case 1n++p +le Inr{Tuple{Tuple{wi, pl}, f}}:
      +g5 = {Fs.writes(y, cs2, big(X.Fixed.g(z), start, cs, cs2, e, bl)) : Fs.Wrote5(y, cs2)}
      +r = {saved.run(m, cs, ws, y, cs2, l, cpu, g5) : {Fs.Run(m, cs) == Some{Me.St{ws, Fs.Saves(y, cs2)}} : Mst()}}
      stays(z, b, k, o, s, xs, m, cs, fw, False{}, p, ws, y, cs2, q, le, r, st, c, five, bf, wi, pl, g5, blanks(X.Fixed.g(z), start, cs, Fs.Saves(y, cs2), sizes(m, cs, ws, Fs.Saves(y, cs2), r), bl), f)

def early.halts(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), +bf: {b == False{} : Bool}, +ws: Br.Vars(), +cs2: Mm.Buffers, +n: Nat, +l: {Fs.Works(m, cs) == Tn.Loop(n, ws, cs2) : Mst()}, +e: {W.Size(cs2, 0) == W.Size(cs, 0) : MU()},
  h: Es.Halted(k, False{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, o, xs, n, ws, cs2)) -> Ahead(z, b, k, o, s, xs, m, cs):
  (+us, (+y, (+cs3, (+q, (+j, ((+l3, (+cpu, (+st, (sa, (+c, (+five, +le)))))), x)))))) = h
  halts.early(j, z, b, k, o, s, xs, m, cs, fw, start, bl, us, y, cs3, q, le, Equal.trans(Mst(), Fs.Works(m, cs), Tn.Loop(n, ws, cs2), Some{Me.St{us, cs3}}, l, l3), cpu, st, Equal.trans(MU(), W.Size(cs3, 0), W.Size(cs2, 0), W.Size(cs, 0), Es.size(N.Prog.two(X.Fixed.g(z)), cs2, cs3, sa), e), c, five, bf, x)

def early.of(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +has: {o == Br.Says.has{} : Br.Says}, +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), +bf: {b == False{} : Bool}, +ws: Br.Vars(), +y: S.Cpu, +cs2: Mm.Buffers, +n: Nat, +l: {Fs.Works(m, cs) == Tn.Loop(n, ws, cs2) : Mst()}, rn: Son.Runs(ws, N.Prog.two(X.Fixed.g(z)), y, n), +st: S.Control.is(cs2, 0, 0), +five: S.Control.is(cs2, 5, 0), +e: {W.Size(cs2, 0) == W.Size(cs, 0) : MU()},
  h: So.Early.count(cs2) & Ends.to(d => o2 => s2 => k2 => So.Early(k2, False{}, d, X.Fixed.g(z), X.Fixed.x(z), s2, False{}, o2, xs, y, cs2), z, s, xs)) -> Out(z, b, k, o, s, xs, m, cs):
  (c, (+r, (to, x))) = h
  +d = Steps(z, s, xs, r)
  ended(z, b, k, o, s, xs, m, cs, r, (has, to), early.halts(z, b, 1n+d, Said(r), Then(s, xs, r), xs, m, cs, fw, start, bl, bf, ws, cs2, n, l, e, early.runs(d, z, Then(s, xs, r), r, xs, n, ws, y, cs2, has.size(X.Fixed.g(z), False{}, cs2, blanks(X.Fixed.g(z), start, cs, cs2, e, bl)), st, five, c, x, rn)))

# LEMMA. The turn ended in a dispatch without the slices. lk: from the start of the dispatch to u0
def past.early(+z: X.Fixed, +b: Bool, +k: Nat, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Nat, +cs: Mm.Buffers, +u0: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +has: {o == Br.Says.has{} : Br.Says}, +start: Bool, +bl: X.Blanks(start, X.Fixed.g(z), cs), +bf: {b == False{} : Bool}, +wi: S.Control.is(u0, G.Wait.wide(), 0), +f0: S.Control.is(u0, 5, 0), +lk: {W.Size(u0, 0) == W.Size(cs, 0) : MU()}, +sz: Sized(z, cs), lw1: Ends.early(z, s, xs),
  h: Son.Passes(X.Fixed.g(z), X.Fixed.x(z), s, m, cs, u0)) -> Out(z, b, k, o, s, xs, m, cs):
  (+v, ((+v0, (_, +sh)), (+ws, (+y, (+w, (+cs2, (+n, ((+l, (rn, (+st, (((_, +lw), (+wv, (+ez, _))), (+vw, _))))), ov)))))))) = h
  +two = N.Prog.two(X.Fixed.g(z))
  +wd = {Ca.wide.then(u0, v, cs2, Son.viewed(two, v, u0, v0), Ca.wide.then(v, w, cs2, wv, Ca.wide.back(cs2, w, Son.viewed(two, w, cs2, vw)))) : Ca.Wide(u0, cs2)}
  +wi2 = {Son.wide.zero(u0, cs2, wd, wi) : S.Control.is(cs2, G.Wait.wide(), 0)}
  +f2 = {Son.five(u0, cs2, wd, f0) : S.Control.is(cs2, 5, 0)}
  +st2 = {Equal.trans(MU(), Me.Read(cs2, 0, 0), Me.Read(w, 0, 0), Some{0}, Equal.sym(MU(), Me.Read(w, 0, 0), Me.Read(cs2, 0, 0), Ft.inside(w, cs2, Sl.Slice.size(two), 0n, K.lt.le.lt(0n, 1n, Sl.Slice.size(two), {==}, {==}), vw)), st) : S.Control.is(cs2, 0, 0)}
  early.of(z, b, k, o, s, xs, m, cs, fw, has, start, bl, bf, ws, y, cs2, n, l, rn, st2, f2, Equal.trans(MU(), W.Size(cs2, 0), W.Size(u0, 0), W.Size(cs, 0), Fs.size.like(u0, cs2, 0, ez), lk), lw1(y)(w)(cs2)(ov)(sized(z, w, cs, sz, Fs.shares(v, w, cs, lw, sh)))(vw)(wi2)(f2))
