# The next turn of the first module, from its call
# ================================================
#
# Stand of ./lanes_solo_call.bend says where the walk of the one lane began, and that it came to no start of a function since then. So the lane stands at its call c (Here of ./lanes_meets.bend), and Road.law of ./lanes_road.bend can be used there:
# LEMMA step: the next turn goes on as Turned of ./lanes_solo_near.bend says, or the run of c has its end at this place (Past of ./lanes_next_turn.bend). Or the program goes wrong (Wrongs).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/walk_fast.bend as Wf
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../tuning.bend as Tn
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Li
import ./lane_named.bend as Na
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_program.bend as Pr
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_meets.bend as Mt
import ./lanes_kept_rule.bend as Kr
import ./lanes_road.bend as Rl
import ./lanes_next_turn.bend as Nx
import ./lanes_since_flag.bend as Sf
import ./lanes_stands_watch.bend as Wt
import ./lanes_stands_first.bend as Fi
import ./lanes_here_state.bend as He
import ./lanes_here_slice.bend as Hs
import ./lanes_solo_go.bend as Go
import ./lanes_solo_near.bend as Ne
import ./lanes_solo_above.bend as Ab
import ./lanes_solo_begin.bend as Sb
import ./lanes_solo_call.bend as Ca
import ./lanes_big.bend as Bg

def Words() -> Data:
  List<&2, Nt.Wd>

# the road is that of a program with no limit
def R(+fx: Ss.Fix) -> Ss.Fix:
  He.With(fx, N.Pages.all())

def T() -> Tr.Act:
  Tr.Act.turn{}

# One more turn
# -------------

def track.con(+a: Tr.Act, +r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +g1: N.Halfs(), +d2: S.Cpu, +u: Mm.Buffers, +t: Tr.Step(a, two, d, v, e, y, g1), h: Hp.Ex(N.Halfs(), ks => Tr.Track(Tr.Join(r, [T()]), two, e, y, d2, u, ks))) -> Hp.Ex(N.Halfs(), ks => Tr.Track(Con{a, Tr.Join(r, [T()])}, two, d, v, d2, u, ks)):
  match h:
    case Tuple{+ks, i}:
      (List.append(&2, N.Half, g1, ks), (e, (y, (g1, (ks, (t, ({==}, i)))))))

def track.snoc(as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), h: Tr.Track(as, two, d, v, d1, w, hs), +s: Tr.Step(T(), two, d1, w, d2, u, gs)) -> Hp.Ex(N.Halfs(), ks => Tr.Track(Tr.Join(as, [T()]), two, d, v, d2, u, ks)):
  match as h:
    case Nil{} Tuple{+a, Tuple{+b, _}}:
      (List.append(&2, N.Half, gs, Nil{}), (d2, (u, (gs, (Nil{}, ((%a : Tr.Step(T(), two, _, v, d2, u, gs); (%b : Tr.Step(T(), two, d1, _, d2, u, gs); s)), ({==}, ({==}, ({==}, {==})))))))))
    case Con{+a, +r} Tuple{+e, Tuple{+y, Tuple{+g1, Tuple{+ks, Tuple{+t, Tuple{_, i}}}}}}:
      track.con(a, r, two, d, v, e, y, g1, d2, u, t, track.snoc(r, two, e, y, d1, w, ks, d2, u, gs, i, s))

# The road from the call
# ----------------------

def Roads(+g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts()) -> Data:
  Hp.Ex(Bl.Where, p => Gc.And(Bl.Where.is(0n, N.Prog.layout(g), cs, Nx.Pose.space(c), p), Rl.Road(Kr.Rule(0n, x, p), Nil{}, g, x, 0n, c, z, v, cs, as)))

def road(rl: Rl.Road.law(), +g: N.Prog, +x: Ss.Fix, c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), he: Mt.Here(g, x, 0n, c, z, v, cs), tr: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), ho: Sy.Hosted(as, False{}, 0n, N.Prog.two(g), z, v)) -> Roads(g, x, c, z, v, cs, as):
  match c he:
    case Mt.Pose{+d, +w, +m, +s, +zs} Tuple{+em, Tuple{+hw, Tuple{Tuple{Tuple{+fi, +la}, Tuple{+fr, +gd}}, Tuple{+p0, Tuple{+e, Tuple{+ws, Tuple{+o, Tuple{Tuple{+cl, Tuple{+ew, +wf}}, +sd}}}}}}}}:
      (p0, (Nx.where.of(g, x, 0n, d, z, v, cs, s, p0, e, zs, ws, o, sd), (%Equal.sym(Nt.Wd, w, N.Call.word(d, ws), ew) : Rl.Road(Kr.Rule(0n, x, p0), Nil{}, g, x, 0n, Mt.Pose{d, _, m, s, zs}, z, v, cs, as);
        (%em : Rl.Road(Kr.Rule(0n, x, p0), Nil{}, g, x, 0n, Mt.Pose{d, N.Call.word(d, ws), _, s, zs}, z, v, cs, as);
          rl(0n)(Nil{})(g)(x)(0n)(d)(z)(v)(cs)(s)(p0)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fi)(la)(wf)(gd)({==})(((sd, (fr, hw)), (tr, ho)))))))

# The lane now
# ------------

# the run of c has its end at this place (Past), or a turn goes on from zh and vh, in the call, to y and w
def Seen(+last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Gc.Alt(Nx.Past(g, x, 0n, c, zh, vh), Hp.Ex(Bl.Where, p => Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w => Hp.Ex(N.Halfs(), gs => Gc.And(Gc.And(Gc.And(Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), N.Above(zh)), Bl.Where.is(0n, N.Prog.layout(g), cs, Nx.Pose.space(c), p)), Ne.Turned(Kr.Rule(0n, x, p), last, g, x, 0n, c, cs, zh, vh, y, w)))))))

def Sees(+last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Gc.Alt(Ne.Wrong(x, c), Seen(last, g, x, c, cs, zh, vh))

def sees.of(+p: Bl.Where, +last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +wi: Bl.Where.is(0n, N.Prog.layout(g), cs, Nx.Pose.space(c), p), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), a: Ab.Road(g, x, c, zh, vh), h: Ne.Second(Kr.Rule(0n, x, p), last, g, x, 0n, c, cs, zh, vh, y, w)) -> Sees(last, g, x, c, cs, zh, vh):
  match a h:
    case _ Inl{e}:
      Inl{e}
    case Inl{e} Inr{_}:
      Inl{e}
    case Inr{Inl{ab}} Inr{Inl{t}}:
      Inr{Inr{(p, (y, (w, (gs, (((st, ab), wi), t)))))}}
    case Inr{Inr{q}} Inr{Inl{_}}:
      Inr{Inl{q}}
    case Inr{_} Inr{Inr{q}}:
      Inr{Inl{q}}

def second.at(+last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +i: Tr.In(as, g, z, v, zh, vh, hh), +pl: Ab.Plain(as), +ab: N.Above(z), +kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), h: Roads(g, x, c, z, v, cs, Tr.Join(as, [T()]))) -> Sees(last, g, x, c, cs, zh, vh):
  (+p, (+wi, +rd)) = h
  sees.of(p, last, g, x, c, cs, zh, vh, y, w, gs, wi, st, Ab.road(Kr.Rule(0n, x, p), last, g, x, c, z, v, cs, as, zh, vh, hh, pl, ab, i, kn, rd), Ne.second(Kr.Rule(0n, x, p), last, g, x, c, z, v, cs, as, zh, vh, hh, y, w, gs, st, i, kn, rd))

def hosted(+last: Bool, +g: N.Prog, +x: Ss.Fix, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), h: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh)) -> Sy.Hosted(as, False{}, 0n, N.Prog.two(g), z, v):
  (_, ((_, ho), _)) = h
  ho

def turn.road(rl: Rl.Road.law(), +last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +i: Tr.In(as, g, z, v, zh, vh, hh), +pl: Ab.Plain(as), +ab: N.Above(z), +kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), +he: Mt.Here(g, x, 0n, c, z, v, cs), t: Hp.Ex(N.Halfs(), ks => Tr.Track(Tr.Join(as, [T()]), N.Prog.two(g), z, v, y, w, ks))) -> Sees(last, g, x, c, cs, zh, vh):
  (+ks, tr) = t
  second.at(last, g, x, c, z, v, cs, as, zh, vh, hh, y, w, gs, st, i, pl, ab, kn, road(rl, g, x, c, z, v, cs, Tr.Join(as, [T()]), y, w, ks, he, tr, Ho.snoc(as, False{}, 0n, N.Prog.two(g), z, v, zh, vh, hh, y, w, gs, Tr.in.track(as, g, z, v, zh, vh, hh, i), st, Unit{}, hosted(last, g, x, z, v, as, zh, vh, hh, kn))))

def turn(rl: Rl.Road.law(), +last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +i: Tr.In(as, g, z, v, zh, vh, hh), +pl: Ab.Plain(as), +ab: N.Above(z), +kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), +he: Mt.Here(g, x, 0n, c, z, v, cs), h: Go.Goes(N.Prog.two(g), zh, vh)) -> Sees(last, g, x, c, cs, zh, vh):
  (+y, (+w, (+gs, +st))) = h
  turn.road(rl, last, g, x, c, z, v, cs, as, zh, vh, hh, y, w, gs, st, i, pl, ab, kn, he, track.snoc(as, N.Prog.two(g), z, v, zh, vh, hh, y, w, gs, Tr.in.track(as, g, z, v, zh, vh, hh, i), st))

def bulk(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +sc: N.Scan.none(v, two), h: Hp.Ex(S.Cpu, d3 => Hp.Ex(Mm.Buffers, w => Hp.Ex(S.Cpu, z1 => Hp.Ex(Mm.Buffers, u1 => Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.bulk{d3, w}, two, d, v, z1, u1, gs))))))) -> Go.Goes(two, d, v):
  (+d3, (+w, (+z1, (+u1, (+gs, st))))) = h
  Go.plain(two, d, v, z1, u1, gs, d3, w, sc, st)

# the turn may be at a mark: no scan is open, so the first module makes it as any other
def near(rl: Rl.Road.law(), +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +sc: N.Scan.none(vh, N.Prog.two(g)), +i: Tr.In(as, g, z, v, zh, vh, hh), +pl: Ab.Plain(as), +ab: N.Above(z), +kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), +he: Mt.Here(g, x, 0n, c, z, v, cs), h: Ne.First(q, last, g, x, 0n, c, cs, zh, vh)) -> Sees(last, g, x, c, cs, zh, vh):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Inl{Tuple{_, Tuple{+y, Tuple{+w, Tuple{+gs, Tuple{+st, _}}}}}}}}:
      turn(rl, last, g, x, c, z, v, cs, as, zh, vh, hh, i, pl, ab, kn, he, (y, (w, (gs, st))))
    case Inr{Inl{Inr{Tuple{+d3, Tuple{+w3, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+b, _}}}}}}}}}:
      turn(rl, last, g, x, c, z, v, cs, as, zh, vh, hh, i, pl, ab, kn, he, bulk(N.Prog.two(g), zh, vh, sc, (d3, (w3, (z1, (u1, (gs, b)))))))
    case Inr{Inr{Inl{p}}}:
      Inr{Inl{p}}
    case Inr{Inr{Inr{Tuple{l, _}}}}:
      K.ff(Sees(last, g, x, c, cs, zh, vh), l)

# the first lane gives up nowhere
def no.stuck(+q: Ck.Rule, +last: Bool, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers) -> Nx.Stuck(q, last, 0n, g, z, v, as, zh, vh):
  +bs => +r => +z2 => +u => +hs => l => j => ho => tr => y => K.ff(Nx.Gave.head(q, last, g, zh, vh), l)

def sees.with(r2: Rl.Road.law(), +last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +sc: N.Scan.none(vh, N.Prog.two(g)), +i: Tr.In(as, g, z, v, zh, vh, hh), +pl: Ab.Plain(as), +ab: N.Above(z), +kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), +he: Mt.Here(g, x, 0n, c, z, v, cs), h: Roads(g, x, c, z, v, cs, as)) -> Sees(last, g, x, c, cs, zh, vh):
  (+p, (_, rd)) = h
  near(r2, Kr.Rule(0n, x, p), last, g, x, c, z, v, cs, as, zh, vh, hh, sc, i, pl, ab, kn, he, Ne.first(Kr.Rule(0n, x, p), last, g, x, 0n, c, z, v, cs, as, zh, vh, hh, i, kn, no.stuck(Kr.Rule(0n, x, p), last, g, z, v, as, zh, vh), rd))

# LEMMA, with the way since the call named
def sees(r1: Rl.Road.law(), r2: Rl.Road.law(), +last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +sc: N.Scan.none(vh, N.Prog.two(g)), +i: Tr.In(as, g, z, v, zh, vh, hh), +pl: Ab.Plain(as), +ab: N.Above(z), +kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), +he: Mt.Here(g, x, 0n, c, z, v, cs)) -> Sees(last, g, x, c, cs, zh, vh):
  sees.with(r2, last, g, x, c, z, v, cs, as, zh, vh, hh, sc, i, pl, ab, kn, he, road(r1, g, x, c, z, v, cs, as, zh, vh, hh, he, Tr.in.track(as, g, z, v, zh, vh, hh, i), hosted(last, g, x, z, v, as, zh, vh, hh, kn)))

# The program does not go wrong
# -----------------------------

# the turn that starts at s is one of them. V.Never says that it is not
def Wrongs(+bs: S.Blocks(), +s: Fl.Step) -> Data:
  Hp.Ex(Nat, n => {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step})

def wrongs(+x: Ss.Fix, +bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +e: {bs == Ss.Fix.bs(x) : S.Blocks()}, r: Hp.Ex(Nat, n => {Fl.State.run(n, bs, s) == Ss.Call.step(bs, c) : Fl.Step}), w: Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c))) -> Wrongs(bs, s):
  (+n, +r1) = r
  (+i, +w1) = w
  (Nat.add(n, i), Wf.run.back(n, i, bs, s, Ss.Call.step(bs, c), Fl.Step.wrong{}, r1, (%Equal.sym(S.Blocks(), bs, Ss.Fix.bs(x), e) : {Fl.State.run(i, _, Ss.Call.step(_, c)) == Fl.Step.wrong{} : Fl.Step}; w1)))

# What the premises of Next.law give
# ----------------------------------

def prog(g: N.Prog, +fx: Ss.Fix, +v: Mm.Buffers, h: B.Code.there(g, fx, v)) -> Gc.And(Tu.Prog.has(g, fx, v), Gc.And({Me.Read(v, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, Gc.And({N.Prog.layout(g) == Tn.layout() : Rt.Layout}, Ss.Fix.fine(fx)))):
  match g h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{pr, Tuple{Tuple{_, r4}, r}}:
      (pr, (r4, r))

def few.of(x: Ss.Fix, h: He.Fix.few(R(x))) -> He.Fix.few(x):
  match x:
    case Ss.Fix{_, _, _, _, _}:
      h

def blocks.at(q: Ss.Fix, +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, h: Pr.Loaded(q, bs, n, y, top, two, ms, v)) -> {bs == Ss.Fix.bs(R(q)) : S.Blocks()}:
  match q h:
    case Ss.Fix{_, _, _, +st, +ps} Tuple{Tuple{_, e}, _}:
      e

def blocks(g: N.Prog, +x: Ss.Fix, +v: Mm.Buffers, h: Tu.Prog.has(g, x, v)) -> {N.Prog.blocks(g) == Ss.Fix.bs(R(x)) : S.Blocks()}:
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} h:
      blocks.at(x, bs, n, y, top, two, ms, v, h)

def arrays(g: N.Prog, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +u: Mm.Buffers, +m: Words(), +x: S.Space, h: N.Prog.calls(g, 0n, c, k, z, u, B.One(m, x), x)) -> S.Arrays.at(0n, N.Prog.nums(g), u, m, x):
  match g z h:
    case N.Prog{_, _, _, _, _, _} S.Cpu{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}:
      a

def size.fits(+two: Nat, f: Ac.Fits(two)) -> {Nu.fits(Nm.n30(), Sl.Slice.size(two)) == True{} : Bool}:
  Nu.fits.le(Nm.n30(), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), f)

# The lane stands at its call c, and made the steps as since then. k: the word of the frames, x0 and u: where the call was
def Stood(+g: N.Prog, +fx: Ss.Fix, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +k: Nt.Wd, +x0: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +la: Bool) -> Data:
  Gc.And(Mt.Here(g, R(fx), 0n, Sb.Pose(c, k, m, x), x0, u, B.One(m, x)), Gc.And(Gc.And(Ab.Plain(as), N.Above(x0)), Gc.And(Tr.In(as, g, x0, u, z, v, hs), Nx.Know(la, g, R(fx), 0n, x0, u, as, z, v, hs))))

def Stays(+g: N.Prog, +fx: Ss.Fix, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nt.Wd, k => Hp.Ex(S.Cpu, x0 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Tr.Acts(), as => Hp.Ex(Bool, la => Stood(g, fx, c, m, x, hs, z, v, k, x0, u, as, la))))))

def stood.here(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +x0: S.Cpu, +u: Mm.Buffers, +e: {N.Prog.blocks(g) == Ss.Fix.bs(R(fx)) : S.Blocks()}, r: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), h: He.At(g, R(fx), 0n, c, k, m, x, Wt.Trees(Nil{}), x0, u, B.One(m, x))) ->
  Gc.Alt(Wrongs(N.Prog.blocks(g), s), Mt.Here(g, R(fx), 0n, Sb.Pose(c, k, m, x), x0, u, B.One(m, x))):
  match h:
    case Inl{w}:
      Inl{wrongs(R(fx), N.Prog.blocks(g), s, c, e, r, Mt.near.ends(R(fx), Sb.Pose(c, k, m, x), w))}
    case Inr{h}:
      Inr{h}

def stood.way(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +hs: N.Halfs(), +x0: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +e: {N.Prog.blocks(g) == Ss.Fix.bs(R(fx)) : S.Blocks()}, +st: S.Control.is(v, 0, 0), h: Gc.Alt(Wrongs(N.Prog.blocks(g), s), Mt.Here(g, R(fx), 0n, Sb.Pose(c, k, m, x), x0, u, B.One(m, x))), +la: Bool, ab: N.Above(x0), w: Hp.Ex(Tr.Acts(), as => Ab.In(as, False{}, la, g, x0, u, z, v, hs))) -> Gc.Alt(Wrongs(N.Prog.blocks(g), s), Stays(g, fx, c, m, x, hs, z, v)):
  match h w:
    case Inl{w} _:
      Inl{w}
    case Inr{+he} Tuple{+as, Tuple{pl, Tuple{+i, Tuple{ho, fl}}}}:
      Inr{(k, (x0, (u, (as, (la, (he, ((pl, ab), (i, (((e, Bg.here(0n, g, R(fx), Sb.Pose(c, k, m, x), x0, u, B.One(m, x), he)), st), ((Tr.in.on(as, g, x0, u, z, v, hs, i), ho), fl))))))))))}

def Parts(+g: N.Prog, +fx: Ss.Fix, +v: Mm.Buffers) -> Data:
  Gc.And(Tu.Prog.has(g, fx, v), Gc.And({Me.Read(v, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, Gc.And({N.Prog.layout(g) == Tn.layout() : Rt.Layout}, Ss.Fix.fine(fx))))

def stood.with(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +hs: N.Halfs(), +x0: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +j: Nat, +la: Bool, fw: Ac.Fits(N.Prog.two(g)), co: B.Code.there(g, fx, v), +st: S.Control.is(v, 0, 0),
  run: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), suits: S.Call.suits(N.Prog.blocks(g), c), sp: Ca.Space(g, fx, m, x, v), +cin: N.Calls.in(u, N.Prog.two(g)), +cl: N.Prog.calls(g, 0n, c, k, x0, u, B.One(m, x), x), +go: Ca.Goes(j, g, x0, u, z, v, la, hs), pr: Parts(g, fx, v)) -> Gc.Alt(Wrongs(N.Prog.blocks(g), s), Stays(g, fx, c, m, x, hs, z, v)):
  (+has, (+r4, (_, +fi))) = pr
  stood.way(g, fx, s, c, k, m, x, hs, x0, u, z, v, blocks(g, fx, v, has), st,
    stood.here(g, fx, s, c, k, m, x, x0, u, blocks(g, fx, v, has), run,
      Sb.at(g, fx, c, k, m, x, x0, u, v, co, few.of(fx, Hs.few(g, R(fx), v, Hs.has.fix(g, fx, N.Pages.all(), v, has), Sb.fine.with(fx, N.Pages.all(), fi))), sp, suits, Li.fst(N.Scan.none(u, N.Prog.two(g)), {W.Size(u, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}, cin), cl,
        Hs.first(g, fx, v, u, m, x, has, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), Hs.within(j, False{}, la, 0n, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, hs, Ca.goes.within(j, False{}, la, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, hs, go))), r4, size.fits(N.Prog.two(g), fw), cin, arrays(g, c, k, x0, u, m, x, cl)))),
    la, Ab.call(g, 0n, c, k, x0, u, B.One(m, x), x, cl), Ab.way(j, la, g, x0, u, z, v, hs, go))

# LEMMA
def stood(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, fw: Ac.Fits(N.Prog.two(g)), +co: B.Code.there(g, fx, v), +st: S.Control.is(v, 0, 0), h: Ca.Stand(g, fx, s, c, m, x, hs, z, v)) -> Gc.Alt(Wrongs(N.Prog.blocks(g), s), Stays(g, fx, c, m, x, hs, z, v)):
  ((run, (_, (suits, _))), (sp, (_, (_, (+x0, (+u, (+k, (+j, (+la, ((+cin, +cl), +go)))))))))) = h
  stood.with(g, fx, s, c, k, m, x, hs, x0, u, z, v, j, la, fw, co, st, run, suits, sp, cin, cl, go, prog(g, fx, v, co))

# LEMMA: what the next turn does, with the way since the call
def Steps(+g: N.Prog, +fx: Ss.Fix, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nt.Wd, k => Hp.Ex(S.Cpu, x0 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Tr.Acts(), as => Hp.Ex(Bool, la => Gc.And(Stood(g, fx, c, m, x, hs, z, v, k, x0, u, as, la), Seen(la, g, R(fx), Sb.Pose(c, k, m, x), B.One(m, x), z, v)))))))

def seen.of(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +xs: S.Space, +la: Bool, +cs: S.Cells, +z: S.Cpu, +v: Mm.Buffers, +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, r: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), h: Sees(la, g, x, Sb.Pose(c, k, m, xs), cs, z, v)) -> Gc.Alt(Wrongs(N.Prog.blocks(g), s), Seen(la, g, x, Sb.Pose(c, k, m, xs), cs, z, v)):
  match h:
    case Inl{w}:
      Inl{wrongs(x, N.Prog.blocks(g), s, c, e, r, Mt.near.ends(x, Sb.Pose(c, k, m, xs), w))}
    case Inr{h}:
      Inr{h}

def steps(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +k: Nt.Wd, +x0: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +la: Bool, sd: Stood(g, fx, c, m, x, hs, z, v, k, x0, u, as, la), h: Gc.Alt(Wrongs(N.Prog.blocks(g), s), Seen(la, g, R(fx), Sb.Pose(c, k, m, x), B.One(m, x), z, v))) ->
  Gc.Alt(Wrongs(N.Prog.blocks(g), s), Steps(g, fx, c, m, x, hs, z, v)):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{h}:
      Inr{(k, (x0, (u, (as, (la, (sd, h))))))}

def step.of(r1: Rl.Road.law(), r2: Rl.Road.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, run: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), +sc: N.Scan.none(v, N.Prog.two(g)), h: Gc.Alt(Wrongs(N.Prog.blocks(g), s), Stays(g, fx, c, m, x, hs, z, v))) ->
  Gc.Alt(Wrongs(N.Prog.blocks(g), s), Steps(g, fx, c, m, x, hs, z, v)):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+k, Tuple{+x0, Tuple{+u, Tuple{+as, Tuple{+la, Tuple{+he, Tuple{Tuple{+pl, +ab}, Tuple{+i, Tuple{Tuple{Tuple{+e, +b}, +st}, +ho}}}}}}}}}}:
      steps(g, fx, s, c, m, x, hs, z, v, k, x0, u, as, la, (he, ((pl, ab), (i, (((e, b), st), ho)))), seen.of(g, R(fx), s, c, k, m, x, la, B.One(m, x), z, v, e, run, sees(r1, r2, la, g, R(fx), Sb.Pose(c, k, m, x), x0, u, B.One(m, x), as, z, v, hs, sc, i, pl, ab, (((e, b), st), ho), he)))

def stand.run(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, h: Ca.Stand(g, fx, s, c, m, x, hs, z, v)) -> Gc.And(Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), N.Scan.none(v, N.Prog.two(g))):
  ((r, _), (_, (_, (sc, _)))) = h
  (r, sc)
