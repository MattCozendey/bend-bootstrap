# A call that asks for more words than there are
# =============================================
#
# LEMMA asks: Asks.law of ./lanes_behind_last.bend, from Asked.law. Such a call stands again behind one collection, and no fork is noted up to there. A lane whose place is behind that collection has the call again as its last one (Tr.On), so its place is before it. Asked.law is Road.law of ./lanes_road.bend, when a way with no collection
# also says that its call did not ask.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_meets.bend as Mt
import ./lanes_road.bend as Rl
import ./lane_named.bend as Nm
import ./lanes_road_law.bend as Rw
import ./lanes_call_enters.bend as Ce
import ./seen_law/behind.bend as Bh
import ./lanes_next_turn.bend as Nx
import ./lanes_kept_behind.bend as Kb
import ./lanes_behind_last.bend as Ls
import ../../../../Shared/proofs/kit.bend as K

def T() -> Tr.Act:
  Tr.Act.turn{}

# on a way as long as as, or comparable with it, the lane collects and stands at c again
def Asked(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +zs: Gc.Tree, +as: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(Bl.Where, p => Hp.Ex(Nat, i => Hp.Ex(Ss.Go, o => Gc.And(Sy.Along(as, bs), Tu.Again(g, x, l, c, z, v, cs, s, p, Lc.take(i, zs), o, bs))))))

# or the run ends first, with no word or with no lane, and no fork is noted up to there
def Short(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Maybe<&2, Nt.Res>, r => Gc.And(Gc.And(Sy.Along(as, bs), Tu.Behind(r, as, bs)), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, Nil{}), Gc.And(Tu.Stops(g, l, z2, u, r), Rl.Why(l, x, c, r))))))))

def Comes(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +zs: Gc.Tree, +as: Tr.Acts()) -> Data:
  Gc.Alt(Asked(g, x, l, c, z, v, cs, s, zs, as), Short(g, x, l, c, z, v, as))

# PREMISE
def Asked.law() -> Type:
  @+n9: Nat -> @+last: Bool -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(c) == True{} : Bool} -> {Bh.Asks(Bh.Call.room(Ss.Fix.bs(x), c), Bh.Here.regs(Rw.Now(s, cs, e, Nil{}))) == True{} : Bool} -> Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) ->
      Gc.Alt(Mt.Near(x, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}), Comes(g, x, l, c, z, v, cs, s, zs, as))

# Up to the collection
# --------------------

# behind the steps b1, which note no fork, a turn goes back from a collection to the start of a function
def Ret(b1: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match b1:
    case Nil{}:
      Mt.Return.at(T(), g, z, v)
    case Con{+b, q}:
      Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, u => Gc.And(Tr.Step(b, N.Prog.two(g), z, v, d, u, Nil{}), Ret(q, g, d, u))))

def No(l: N.Halfs()) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def one(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  match h:
    case Tuple{a, _}:
      a

def two(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  match h:
    case Tuple{_, b}:
      b

def cat.nil(gs: N.Halfs(), +ks: N.Halfs(), +e: {Nil{} == Tr.Cat(gs, ks) : N.Halfs()}) -> Gc.And({gs == Nil{} : N.Halfs()}, {ks == Nil{} : N.Halfs()}):
  match gs e:
    case Nil{} +e:
      ({==}, Equal.sym(N.Halfs(), Nil{}, ks, e))
    case Con{+a, +r} +e:
      K.ft(Gc.And({Con{a, r} == Nil{} : N.Halfs()}, {ks == Nil{} : N.Halfs()}), Equal.cong(N.Halfs(), Bool, l => No(l), Nil{}, Con{a, Tr.Cat(r, ks)}, e))

def ret.make(b1: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +d0: S.Cpu, +v0: Mm.Buffers, t: Tr.Track(b1, N.Prog.two(g), z, v, d0, v0, Nil{}), +r: Mt.Return.at(T(), g, d0, v0)) -> Ret(b1, g, z, v):
  match b1 t:
    case Nil{} Tuple{+a, Tuple{+b, _}}:
      %a : Mt.Return.at(T(), g, _, v)
      %b : Mt.Return.at(T(), g, d0, _)
      r
    case Con{+b, +q} Tuple{+d, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{+e, t}}}}}}:
      +e1 = {one({gs == Nil{} : N.Halfs()}, {ks == Nil{} : N.Halfs()}, cat.nil(gs, ks, e)) : {gs == Nil{} : N.Halfs()}}
      +e2 = {two({gs == Nil{} : N.Halfs()}, {ks == Nil{} : N.Halfs()}, cat.nil(gs, ks, e)) : {ks == Nil{} : N.Halfs()}}
      (d, (u, ((%e1 : Tr.Step(b, N.Prog.two(g), z, v, d, u, _); s), ret.make(q, g, d, u, d0, v0, (%e2 : Tr.Track(q, N.Prog.two(g), d, u, d0, v0, _); t), r))))

def ret.at(+b1: Tr.Acts(), +g: N.Prog, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Ret(b1, g, d, u)) -> Ret(b1, g, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Ret(b1, g, _, u2)
      %b : Ret(b1, g, d, _)
      h

def along.tail(+a: Tr.Act, +b: Tr.Act, +as: Tr.Acts(), +bs: Tr.Acts(), h: Sy.Along(Con{a, as}, Con{b, bs})) -> Gc.And({b == a : Tr.Act}, Sy.Along(as, bs)):
  match h:
    case Tuple{+r, Inl{+e}}:
      (Equal.sym(Tr.Act, a, b, Equal.cong(Tr.Acts(), Tr.Act, l => Mt.Head(l), Con{a, as}, Con{b, Tr.Join(bs, r)}, e)), (r, Inl{Equal.cong(Tr.Acts(), Tr.Acts(), l => Mt.Tail(l), Con{a, as}, Con{b, Tr.Join(bs, r)}, e)}))
    case Tuple{+r, Inr{+e}}:
      (Equal.cong(Tr.Acts(), Tr.Act, l => Mt.Head(l), Con{b, bs}, Con{a, Tr.Join(as, r)}, e), (r, Inr{Equal.cong(Tr.Acts(), Tr.Acts(), l => Mt.Tail(l), Con{b, bs}, Con{a, Tr.Join(as, r)}, e)}))

def same.one(+a: Tr.Act, +b: Tr.Act, +ab: {b == a : Tr.Act}, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, +hs: N.Halfs(), +s: Tr.Step(b, two, z, v, d, u, gs), +k: Tr.Step(a, two, z, v, e, y, hs)) -> Tr.One(d, u, gs, e, y, hs):
  Tr.step.one(a, two, z, v, d, u, gs, e, y, hs, (%ab : Tr.Step(_, two, z, v, d, u, gs); s), k)

def cat.first(+hh: N.Halfs(), +gs: N.Halfs(), +ks: N.Halfs(), +q: {hh == Tr.Cat(gs, ks) : N.Halfs()}, +n: {Nil{} == gs : N.Halfs()}, +k: {ks == Nil{} : N.Halfs()}) -> {hh == Nil{} : N.Halfs()}:
  %k : {hh == _ : N.Halfs()}
  (%Equal.sym(N.Halfs(), Nil{}, gs, n) : {hh == Tr.Cat(_, ks) : N.Halfs()}; q)

def one.last(+d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2)) -> {gs == gs2 : N.Halfs()}:
  match o:
    case Tuple{_, Tuple{_, +e}}:
      e

# LEMMA: the place of the lane is not behind the collection, so it noted no fork since the call
def none(b1: Tr.Acts(), as: Tr.Acts(), +b2: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +al: Sy.Along(as, Tr.Join(b1, Con{T(), b2})), on: Tr.On(as, g, z, v, zh, vh, hh), r: Ret(b1, g, z, v)) -> {hh == Nil{} : N.Halfs()}:
  match b1 as al on r:
    case _ Nil{} _ Tuple{_, Tuple{_, +e}} _:
      e
    case Nil{} Con{+a, +q} +al Inl{Tuple{+d, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{+s, o}, _}}}}}} r:
      +ab = {one({T() == a : Tr.Act}, Sy.Along(q, b2), along.tail(a, T(), q, b2, al)) : {T() == a : Tr.Act}}
      Mt.back.at(a, {hh == Nil{} : N.Halfs()}, g, z, v, d, u, gs, s, (%ab : Mt.Return.at(_, g, z, v); r), Mt.out.calm(a, g, z, v, d, u, o))
    case Nil{} Con{+a, +q} +al Inr{Tuple{+d, Tuple{+u, Tuple{Tuple{+s, o}, _}}}} r:
      +ab = {one({T() == a : Tr.Act}, Sy.Along(q, b2), along.tail(a, T(), q, b2, al)) : {T() == a : Tr.Act}}
      Mt.back.at(a, {hh == Nil{} : N.Halfs()}, g, z, v, d, u, Nil{}, s, (%ab : Mt.Return.at(_, g, z, v); r), o)
    case Con{+b, +p} Con{+a, +q} +al Inl{Tuple{+d, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{+s, _}, Tuple{+e, i}}}}}}} Tuple{+d1, Tuple{+u1, Tuple{+s1, r}}}:
      +ab = {one({b == a : Tr.Act}, Sy.Along(q, Tr.Join(p, Con{T(), b2})), along.tail(a, b, q, Tr.Join(p, Con{T(), b2}), al)) : {b == a : Tr.Act}}
      +on1 = same.one(a, b, ab, N.Prog.two(g), z, v, d1, u1, Nil{}, d, u, gs, s1, s)
      cat.first(hh, gs, ks, e, one.last(d1, u1, Nil{}, d, u, gs, on1), none(p, q, b2, g, d, u, zh, vh, ks, two({b == a : Tr.Act}, Sy.Along(q, Tr.Join(p, Con{T(), b2})), along.tail(a, b, q, Tr.Join(p, Con{T(), b2}), al)), Tr.in.on(q, g, d, u, zh, vh, ks, i), ret.at(p, g, d1, u1, Nil{}, d, u, gs, on1, r)))
    case Con{+b, +p} Con{+a, +q} +al Inr{Tuple{+d, Tuple{+u, Tuple{Tuple{+s, _}, i}}}} Tuple{+d1, Tuple{+u1, Tuple{+s1, r}}}:
      +ab = {one({b == a : Tr.Act}, Sy.Along(q, Tr.Join(p, Con{T(), b2})), along.tail(a, b, q, Tr.Join(p, Con{T(), b2}), al)) : {b == a : Tr.Act}}
      none(p, q, b2, g, d, u, zh, vh, hh, two({b == a : Tr.Act}, Sy.Along(q, Tr.Join(p, Con{T(), b2})), along.tail(a, b, q, Tr.Join(p, Con{T(), b2}), al)), i, ret.at(p, g, d1, u1, Nil{}, d, u, Nil{}, same.one(a, b, ab, N.Prog.two(g), z, v, d1, u1, Nil{}, d, u, Nil{}, s1, s), r))

# At the call again
# -----------------

def backs(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Tu.Turn.back(two, d, v, d1, u, 1)) -> Tr.Backs(True{}, two, d, v):
  (+vs, (+ws, (a, (b, (_, k))))) = h
  (vs, (ws, (u, (1, (a, (b, (k, {==})))))))

def stood(+x: Ss.Fix, +g: N.Prog, +l: Nat, +c: Ss.Call, +kw: Nt.Wd, +m: Bl.Words(), +s: S.Space, +zs: Gc.Tree, +b1: Tr.Acts(), +b2: Tr.Acts(), +as: Tr.Acts(), +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +d0: S.Cpu, +v0: Mm.Buffers, +z1: S.Cpu, +v1: Mm.Buffers, +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()},
  al: Sy.Along(as, Tr.Join(b1, Con{T(), b2})), on: Tr.On(as, g, z, v, zh, vh, hh), t: Tr.Track(b1, N.Prog.two(g), z, v, d0, v0, Nil{}), st: Tr.Step(T(), N.Prog.two(g), d0, v0, z1, v1, Nil{}), b: Tu.Turn.back(N.Prog.two(g), d0, v0, z1, v1, 1),
  h: Gc.Alt({N.Enters(g, z1) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step})) -> Gc.Alt(Mt.Near(x, Mt.Pose{c, kw, m, s, zs}), {hh == Nil{} : N.Halfs()}):
  match h:
    case Inl{+en}:
      Inr{none(b1, as, b2, g, z, v, zh, vh, hh, al, on, ret.make(b1, g, z, v, d0, v0, t, (z1, (v1, (Nil{}, (st, (en, backs(N.Prog.two(g), d0, v0, z1, v1, b))))))))}
    case Inr{+w}:
      Inl{Rl.wrong.at(x, N.Prog.blocks(g), Mt.Pose{c, kw, m, s, zs}, bl, w)}

def again(+x: Ss.Fix, +g: N.Prog, +l: Nat, +c: Ss.Call, +kw: Nt.Wd, +m0: Bl.Words(), +s: S.Space, +zs: Gc.Tree, +as: Tr.Acts(), +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, on: Tr.On(as, g, z, v, zh, vh, hh), h: Asked(g, x, l, c, z, v, cs, s, zs, as)) -> Gc.Alt(Mt.Near(x, Mt.Pose{c, kw, m0, s, zs}), {hh == Nil{} : N.Halfs()}):
  match h:
    case Tuple{+bs, Tuple{+p, Tuple{+i, Tuple{+o, Tuple{al, Tuple{+b1, Tuple{+b2, Tuple{+d0, Tuple{+v0, Tuple{+z1, Tuple{+v1, Tuple{+m, Tuple{+s1, Tuple{+e, Tuple{+us, Tuple{+q, Tuple{Tuple{t, Tuple{st, b}}, Tuple{Tuple{Tuple{+w, Tuple{_, Tuple{Tuple{ca, _}, _}}}, _}, _}}}}}}}}}}}}}}}}}}:
      stood(x, g, l, c, kw, m0, s, zs, b1, b2, as, z, v, zh, vh, hh, d0, v0, z1, v1, bl, (%q : Sy.Along(as, _); al), on, t, st, b, Ce.enters(g, l, c, w, z1, v1, S.Cells.with(cs, m), s1, ca))

def out(-A: Data, -B: Data, -C: Data, h: Gc.Alt(A, B)) -> Gc.Alt(A, Gc.Alt(B, C)):
  match h:
    case Inl{h}:
      Inl{h}
    case Inr{h}:
      Inr{Inl{h}}

# Where the run ends first
# ------------------------

def first.at(+p: N.Halfs(), +gs: N.Halfs(), +ks: N.Halfs(), +e: {Nil{} == Tr.Cat(gs, ks) : N.Halfs()}, +o: {gs == p : N.Halfs()}) -> {Nil{} == p : N.Halfs()}:
  +e1 = {one({gs == Nil{} : N.Halfs()}, {ks == Nil{} : N.Halfs()}, cat.nil(gs, ks, e)) : {gs == Nil{} : N.Halfs()}}
  %o : {Nil{} == _ : N.Halfs()}
  Equal.sym(N.Halfs(), gs, Nil{}, e1)

def rest.at(+gs: N.Halfs(), +ks: N.Halfs(), +e: {Nil{} == Tr.Cat(gs, ks) : N.Halfs()}) -> {ks == Nil{} : N.Halfs()}:
  two({gs == Nil{} : N.Halfs()}, {ks == Nil{} : N.Halfs()}, cat.nil(gs, ks, e))

# the steps of a host note none
def host.none(r: Tr.Acts(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), ho: Tu.Hosts(r), t: Tr.Track(r, two, z, v, zh, vh, hh)) -> {hh == Nil{} : N.Halfs()}:
  match r ho t:
    case Nil{} _ Tuple{_, Tuple{_, +e}}:
      e
    case Con{Tr.Act.host{+w}, +q} ho Tuple{+d, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{Tuple{_, Tuple{_, +n}}, _}, Tuple{+e, t}}}}}}:
      cat.first(hh, gs, ks, e, Equal.sym(N.Halfs(), gs, Nil{}, n), host.none(q, two, d, u, zh, vh, ks, ho, t))
    case Con{Tr.Act.turn{}, _} ho _:
      Empty.absurd({hh == Nil{} : N.Halfs()}, ho)
    case Con{Tr.Act.bulk{_, _}, _} ho _:
      Empty.absurd({hh == Nil{} : N.Halfs()}, ho)

# two ways with the same start: one of them notes none
def less.none(as: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, t: Tr.Track(as, two, z, v, zh, vh, hh), k: Tr.Track(Tr.Join(as, r), two, z, v, z2, u, Nil{})) -> {hh == Nil{} : N.Halfs()}:
  match as t k:
    case Nil{} Tuple{_, Tuple{_, +e}} _:
      e
    case Con{+a, +q} Tuple{+d, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{+e, t}}}}}} Tuple{+d1, Tuple{+y1, Tuple{+g1, Tuple{+k1, Tuple{+s1, Tuple{+e1, k}}}}}}:
      +o = Tr.step.one(a, two, z, v, d1, y1, g1, d, y, gs, s1, s)
      cat.first(hh, gs, ks, e, first.at(gs, g1, k1, e1, one.last(d1, y1, g1, d, y, gs, o)), less.none(q, r, two, d, y, zh, vh, ks, z2, u, t, (%rest.at(g1, k1, e1) : Tr.Track(Tr.Join(q, r), two, d, y, z2, u, _); Nx.track.at(Tr.Join(q, r), two, d1, y1, g1, d, y, gs, z2, u, k1, o, k))))

def more.none(bs: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, ho: Tu.Hosts(r), t: Tr.Track(Tr.Join(bs, r), two, z, v, zh, vh, hh), k: Tr.Track(bs, two, z, v, z2, u, Nil{})) -> {hh == Nil{} : N.Halfs()}:
  match bs t k:
    case Nil{} t _:
      host.none(r, two, z, v, zh, vh, hh, ho, t)
    case Con{+a, +q} Tuple{+d, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{+e, t}}}}}} Tuple{+d1, Tuple{+y1, Tuple{+g1, Tuple{+k1, Tuple{+s1, Tuple{+e1, k}}}}}}:
      +o = Tr.step.one(a, two, z, v, d1, y1, g1, d, y, gs, s1, s)
      cat.first(hh, gs, ks, e, first.at(gs, g1, k1, e1, one.last(d1, y1, g1, d, y, gs, o)), more.none(q, r, two, d, y, zh, vh, ks, z2, u, ho, t, (%rest.at(g1, k1, e1) : Tr.Track(q, two, d, y, z2, u, _); Nx.track.at(q, two, d1, y1, g1, d, y, gs, z2, u, k1, o, k))))

def short.at(r: Maybe<&2, Nt.Res>, +rl: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +k: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, Nil{}),
  e: Tu.Stops(g, l, z2, u, r), +y: Rl.Why(l, x, Mt.Pose.call(c), r), kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh), a: Sy.Along(as, bs), b: Tu.Behind(r, as, bs)) -> Gc.Alt({hh == Nil{} : N.Halfs()}, Nx.There(rl, last, g, x, l, c, cs, zh, vh)):
  match r e y a b:
    case Some{+w} e +y Tuple{+q, Inl{+j}} _:
      Inr{Nx.end.past(w, rl, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, q, z2, u, Nil{}, j, k, y, e, kn)}
    case Some{+w} _ +y Tuple{+q, Inr{+j}} _:
      Inl{less.none(as, q, N.Prog.two(g), z, v, zh, vh, hh, z2, u, t, (%j : Tr.Track(_, N.Prog.two(g), z, v, z2, u, Nil{}); k))}
    case None{} _ +y _ Tuple{+q, Inl{+j}}:
      Inl{less.none(as, q, N.Prog.two(g), z, v, zh, vh, hh, z2, u, t, (%j : Tr.Track(_, N.Prog.two(g), z, v, z2, u, Nil{}); k))}
    case None{} _ +y _ Tuple{+q, Inr{Tuple{+j, ho}}}:
      Inl{more.none(bs, q, N.Prog.two(g), z, v, zh, vh, hh, z2, u, ho, (%j : Tr.Track(_, N.Prog.two(g), z, v, zh, vh, hh); t), k)}

def short(+rl: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh), h: Short(g, x, l, Mt.Pose.call(c), z, v, as)) -> Gc.Alt({hh == Nil{} : N.Halfs()}, Nx.There(rl, last, g, x, l, c, cs, zh, vh)):
  match h:
    case Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+r, Tuple{Tuple{a, b}, Tuple{+k, Tuple{e, +y}}}}}}}:
      short.at(r, rl, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, z2, u, t, k, e, y, kn, a, b)

def by(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), on: Tr.On(as, g, z, v, zh, vh, hh), kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh), h: Gc.Alt(Mt.Near(x, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}), Comes(g, x, l, c, z, v, cs, s, zs, as))) -> Gc.Alt(Mt.Near(x, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}), Gc.Alt({hh == Nil{} : N.Halfs()}, Nx.There(Kb.Rule(n9, x, p), last, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, cs, zh, vh))):
  match gi h:
    case _ Inl{h}:
      Inl{h}
    case Tuple{Tuple{Tuple{_, Tuple{+bl, _}}, _}, _} Inr{Inl{h}}:
      out(Mt.Near(x, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}), {hh == Nil{} : N.Halfs()}, Nx.There(Kb.Rule(n9, x, p), last, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, cs, zh, vh), again(x, g, l, c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs, as, z, v, cs, zh, vh, hh, bl, on, h))
    case _ Inr{Inr{h}}:
      Inr{short(Kb.Rule(n9, x, p), last, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as, zh, vh, hh, Tr.on.track(as, g, z, v, zh, vh, hh, on), kn, h)}

# LEMMA
def asks(asked: Asked.law()) -> Ls.Asks.law():
  +n9 => +last => +g => +x => +l => +c => +z => +v => +cs => +s => +p => +e => +zs => +ws => +o => +as => +zh => +vh => +hh => +fi => +la => +wf => +gd => +q => +gi => +on => +ct => +kn =>
    by(n9, last, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, gi, on, kn, asked(n9)(last)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fi)(la)(wf)(gd)(q)(gi))
