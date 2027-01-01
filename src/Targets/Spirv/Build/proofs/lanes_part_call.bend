# A run of the runtime, from its start to its return
# ==================================================
#
# For the calls in Turn.out. The lane is at the start of a function (Begins of ./lanes_ways.bend). LEMMA runs: when the run of Native gives a word, keeps the rule of ./lanes_part_laws.bend, and goes through no other function, the lane comes before its return (Back), in so many turns
# as Ways.law says. For a word that says "no memory" the driver is not free.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/same.bend as Fr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/lane_ways.bend as Wa
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/asked.bend as Ad
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_hops.bend as Hs
import ./lanes_hops_more.bend as Hm
import ./lanes_now.bend as N
import ./lanes_part_calm.bend as Cm
import ./lanes_part_came.bend as Pn
import ./lanes_part_home.bend as Pz
import ./lanes_part_hop.bend as Pp
import ./lanes_part_join.bend as Pj
import ./lanes_part_laws.bend as Pl
import ./lanes_part_only.bend as Pu
import ./lanes_part_ran.bend as Pf
import ./lanes_part_stays.bend as Py
import ./lanes_runs.bend as Kn
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_x2.bend as X

def Wds() -> Data:
  List<&2, Nt.Wd>

def Is.none(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.none{}:
      True{}
    case _:
      False{}

# What a run asks for
# -------------------

# f with the words us, in the state st. nf: the steps of Native
type Call is Data:
  Call{f: Nt.Fn, us: Wds(), c: Nt.Ins, st: I.St, nf: Nat}

# the functions that it calls
def Mutes(k: Call, +ns: List<&2, Nt.Fn>, +ev: I.Env) -> Data:
  match k:
    case Call{+f, +us, +c, _, _}:
      Gc.And({Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, Gc.And({Py.Calm(c) == True{} : Bool}, Gc.And(Pl.Milds([f], True{}, ns, I.Env.fs(ev)), Pl.Milds(ns, False{}, ns, I.Env.fs(ev)))))

def Call.begins(k: Call, +ev: I.Env, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match k:
    case Call{+f, +us, _, +st, _}:
      Wy.Begins(ev, st, f, us, d, v)

def Call.res(+k: Call, +ev: I.Env, +oks: List<&2, Bool>) -> Nt.Res:
  match k:
    case Call{_, +us, +c, +st, +nf}:
      Nt.Ins.run(nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev))

def Call.turns(k: Call, +ev: I.Env) -> Nat:
  match k:
    case Call{_, _, _, _, nf}:
      Wy.Most(nf, ev)

def Call.kept(+k: Call, +z: X.Fixed, +q: Ck.Rule, +ev: I.Env) -> Type:
  match k:
    case Call{_, +us, +c, +st, +nf}:
      Kn.Kept(q, nf, ev, st, us, c) & Pl.Enough(z, q, nf, ev, st, us, c)

# what ak asks of the run, for the word that it gives
def Call.asked(+k: Call, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env) -> Type:
  match k:
    case Call{_, +us, +c, +st, +nf}:
      @+oks: List<&2, Bool> -> @+w: Nt.Wd -> @+t: Nt.State -> {Nt.Ins.run(nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) == Nt.Res.ret{w, t} : Nt.Res} -> Ad.Asked(ak, q, None{}, nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev))

# What it gives
# -------------

# with a free driver the word is no none
def Given(+z: X.Fixed, +w: Nt.Wd) -> Data:
  Gc.Alt({Dp.Free(z) == False{} : Bool}, {Is.none(w) == False{} : Bool})

def state.of(s: Nt.State) -> I.St:
  match s:
    case Nt.State{+m, +gs, +pg, _, _}:
      I.St{m, gs, pg}

# what the run leaves, from v to u: no scan, the program, control as long, the two counts, and the frames of the depth 0
def Left(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(N.Scan.none(u, two), Gc.And(Pz.Stay(v, u), Gc.And(Dp.Both(u), Pl.Under(two, v, u))))

def Back(+z: X.Fixed, +k: Call, +ev: I.Env, +v: Mm.Buffers, +y: Bool, +e: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, Bool>, oks => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Gc.And({Call.res(k, ev, oks) == Nt.Res.ret{w, t} : Nt.Res}, Gc.And(Given(z, w), Gc.And(Wy.Returns(ev, state.of(t), w, e, u), Gc.And({y == False{} : Bool}, Left(N.Prog.two(X.Fixed.g(z)), v, u))))))))

# the program of z, for Ways.law
def Facts(+ev: I.Env) -> Data:
  Gc.And({I.Env.xs(ev) == Nil{} : Md.Bytes()}, Gc.And({Md.Plain(I.Env.most(ev)) == False{} : Bool}, Gc.And({Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, {Sy.Is.first(0n) == Lr.Nums.has_host(I.Env.n(ev)) : Bool})))

def xs.none(g: N.Prog, +fx: Ss.Fix, +ds: List<&2, Nat>) -> {I.Env.xs(Dp.Env(g, fx, ds)) == Nil{} : Md.Bytes()}:
  match g:
    case N.Prog{_, _, _, _, _, _}:
      {==}

def facts(+g: N.Prog, +fx: Ss.Fix, +ds: List<&2, Nat>, k: Cm.Known(g, fx, ds)) -> Facts(Dp.Env(g, fx, ds)):
  ((+h, +m), _) = k
  +ev = Dp.Env(g, fx, ds)
  (xs.none(g, fx, ds), ((%Equal.sym(U32, I.Env.most(ev), Md.Unasked(), m) : {Md.Plain(_) == False{} : Bool}; {==}),
    ((%Equal.sym(Bool, Lr.Nums.has_host(I.Env.n(ev)), True{}, h) : {Md.Has.host(I.Env.most(ev)) == _ : Bool}; (%Equal.sym(U32, I.Env.most(ev), Md.Unasked(), m) : {Md.Has.host(_) == True{} : Bool}; {==})), Equal.sym(Bool, Lr.Nums.has_host(I.Env.n(ev)), True{}, h))))

# The way
# -------

def Part(+z: X.Fixed) -> Dw.Part:
  Dw.Part.of(z, False{}, False{})

def gives(fr: Bool, +as: Tr.Acts(), +most: U32, +g: N.Prog, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +h: {fr == True{} : Bool}, ca: Pj.Came(as, Dw.Part{False{}, fr, most, False{}, g}, False{}, last, d, v, e, y)) -> Wy.Gives(as, most, N.Prog.two(g), d, v):
  match fr h ca:
    case True{} _ ca0:
      Pn.gives(as, False{}, most, False{}, g, False{}, last, d, v, e, y, ca0)
    case False{} h0 _:
      K.ff(Wy.Gives(as, most, N.Prog.two(g), d, v), h0)

def none.is(w: Nt.Wd, h: {Is.none(w) == True{} : Bool}) -> {w == Nt.Wd.none{} : Nt.Wd}:
  match w h:
    case Nt.Wd.ptr{+a1, +a2, +a3, +a4} h0:
      K.ff({Nt.Wd.ptr{a1, a2, a3, a4} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.ctor{+a1} h0:
      K.ff({Nt.Wd.ctor{a1} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.odd{+a1} h0:
      K.ff({Nt.Wd.odd{a1} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.lab{+a1} h0:
      K.ff({Nt.Wd.lab{a1} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.rfl{} h0:
      K.ff({Nt.Wd.rfl{} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.opq{} h0:
      K.ff({Nt.Wd.opq{} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.nil{} h0:
      K.ff({Nt.Wd.nil{} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.nat{+a1} h0:
      K.ff({Nt.Wd.nat{a1} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.word{+a1, +a2} h0:
      K.ff({Nt.Wd.word{a1, a2} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.u32{+a1} h0:
      K.ff({Nt.Wd.u32{a1} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.fun{+a1} h0:
      K.ff({Nt.Wd.fun{a1} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.exp{+a1} h0:
      K.ff({Nt.Wd.exp{a1} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.none{} _:
      {==}
    case Nt.Wd.hdr{+a1, +a2} h0:
      K.ff({Nt.Wd.hdr{a1, a2} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.fwd{+a1} h0:
      K.ff({Nt.Wd.fwd{a1} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.adr{+a1} h0:
      K.ff({Nt.Wd.adr{a1} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.num{+a1} h0:
      K.ff({Nt.Wd.num{a1} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.arr{+a1, +a2, +a3, +a4} h0:
      K.ff({Nt.Wd.arr{a1, a2, a3, a4} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.flat{+a1, +a2} h0:
      K.ff({Nt.Wd.flat{a1, a2} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.slot{+a1, +a2} h0:
      K.ff({Nt.Wd.slot{a1, a2} == Nt.Wd.none{} : Nt.Wd}, h0)
    case Nt.Wd.raw{+a1} h0:
      K.ff({Nt.Wd.raw{a1} == Nt.Wd.none{} : Nt.Wd}, h0)

def given(fr: Bool, b: Bool, +z: X.Fixed, +w: Nt.Wd, +e: {Dp.Free(z) == fr : Bool}, +g: {Is.none(w) == b : Bool}, no: {Dp.Free(z) == True{} : Bool} -> {w == Nt.Wd.none{} : Nt.Wd} -> Empty) -> Given(z, w):
  match fr b:
    case False{} _:
      Inl{e}
    case True{} False{}:
      Inr{g}
    case True{} True{}:
      Empty.absurd(Given(z, w), no(e)(none.is(w, g)))

def meets(+w: Nt.Wd, t: Nt.State, +ev: I.Env, +two: Nat, +e: S.Cpu, +u: Mm.Buffers, h: Wy.Meets(Wk.Aim.last{w, t}, ev, two, e, u)) -> Wy.Returns(ev, state.of(t), w, e, u):
  match t h:
    case Nt.State{_, _, _, _, _} h0:
      h0

def forks(+q: Ck.Rule, +hs: N.Halfs(), +e: {Iq.Forks(q) == Some{Nil{}} : Maybe<&2, List<&2, U32>>}, h: Hs.Forked(Iq.Forks(q), hs)) -> {hs == Nil{} : N.Halfs()}:
  Pf.none(hs, (%e : Hs.Forked(_, hs); h))

def over.at(-G: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +n: Nat, +group: Bool, +as: Tr.Acts(), +bs: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +e: S.Cpu, +u: Mm.Buffers, +b: Bool, w: Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), n), Wy.Cells(Dw.len(as), bs, group, Dw.Part.two(p), zh, vh))),
  +f: {b == False{} : Bool}, g: Gc.And({b == False{} : Bool}, Left(Dw.Part.two(p), v, u)) -> G(b)(e)(u), +bo: Dp.Both(v), +sc: N.Scan.none(u, Dw.Part.two(p)), ud: Pl.Unders(bs, Dw.Part.two(p), d, v), +r: Pj.Ran(bs, Dw.len(as), p, False{}, b, d, v, e, u)) -> Pj.Gone(G, p, False{}, n, group, as, d, v, zh, vh):
  (bs, (e, (u, (b, ((w, r), g((f, (sc, (Pz.stays(bs, Dw.len(as), p, False{}, b, d, v, e, u, r), (Pz.both(bs, Dw.len(as), p, b, d, v, e, u, r, f, bo), Pf.under(bs, Dw.len(as), p, False{}, b, d, v, e, u, r, ud)))))))))))

def over(-G: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +n: Nat, +group: Bool, +as: Tr.Acts(), +bs: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +e: S.Cpu, +u: Mm.Buffers, w: Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), n), Wy.Cells(Dw.len(as), bs, group, Dw.Part.two(p), zh, vh))),
  +k: Pl.Heard(bs, False{}, Dw.Part.two(p), d, v), g: @+b: Bool -> Gc.And({b == False{} : Bool}, Left(Dw.Part.two(p), v, u)) -> G(b)(e)(u), +bo: Dp.Both(v), ud: Pl.Unders(bs, Dw.Part.two(p), d, v), h: Pf.Goes(bs, Dw.len(as), p, False{}, d, v, e, u)) -> Pj.Gone(G, p, False{}, n, group, as, d, v, zh, vh):
  match h:
    case Tuple{+b, +r}:
      +hd = {Pf.heard(bs, Dw.len(as), p, False{}, b, d, v, e, u, r, k) : Gc.And({b == False{} : Bool}, N.Scan.none(u, Dw.Part.two(p)))}
      over.at(G, p, n, group, as, bs, d, v, zh, vh, e, u, b, w, K.p2.fst({b == False{} : Bool}, N.Scan.none(u, Dw.Part.two(p)), hd), g(b), bo, K.p2.snd({b == False{} : Bool}, N.Scan.none(u, Dw.Part.two(p)), hd), ud, r)

def Goal(+z: X.Fixed, +k: Call, +ev: I.Env, +v: Mm.Buffers) -> Bool -> S.Cpu -> Mm.Buffers -> Type:
  +y => +e => +u => Back(z, k, ev, v, y, e, u)

def env(+z: X.Fixed, +ds: List<&2, Nat>) -> I.Env:
  Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds)

# the way of the law, for the word w
def came(+z: X.Fixed, +ds: List<&2, Nat>, +ns: List<&2, Nt.Fn>, +q: Ck.Rule, +ak: Mo.Asks, +f: Nt.Fn, +us: Wds(), +c: Nt.Ins, +st: I.St, +nf: Nat, +d: S.Cpu, +v: Mm.Buffers, +oks: List<&2, Bool>, +w: Nt.Wd, +t: Nt.State, +group: Bool, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +mu: Mutes(Call{f, us, c, st, nf}, ns, env(z, ds)), +ks: {Iq.Forks(q) == Some{Nil{}} : Maybe<&2, List<&2, U32>>},
  +bo: Dp.Both(v), b: Gc.And({Call.res(Call{f, us, c, st, nf}, env(z, ds), oks) == Nt.Res.ret{w, t} : Nt.Res}, Given(z, w)),
  r: Pl.Reaches(Pl.Quiet.some{[f], ns}, Wy.Want{None{}, True{}}, group, Wk.Aim.last{w, t}, env(z, ds), q, ak, Pj.Places(Part(z)), Dw.Part.two(Part(z)), Hs.Spot{nf, f, us, st, oks}, nf, d, v, as, zh, vh)) -> Pj.Gone(Goal(z, Call{f, us, c, st, nf}, env(z, ds), v), Part(z), False{}, Wy.Most(nf, env(z, ds)), group, as, d, v, zh, vh):
  match mu b r:
    case Tuple{+co, Tuple{+ca, _}} Tuple{+e, +gi} Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{wh, Tuple{_, Tuple{tr, Tuple{Tuple{me, Tuple{ho, fo}}, Tuple{sa, Tuple{Tuple{_, cn}, Tuple{ar, Tuple{ud, hd}}}}}}}}}}}}:
      +ev = env(z, ds)
      +rt = {meets(w, t, ev, Dw.Part.two(Part(z)), z2, u, me) : Wy.Returns(ev, state.of(t), w, z2, u)}
      over(Goal(z, Call{f, us, c, st, nf}, ev, v), Part(z), Wy.Most(nf, ev), group, as, bs, d, v, zh, vh, z2, u, wh, hd, +b => +y => (oks, (w, (t, (e, (gi, (rt, y)))))), bo, ud,
        Pf.ran(bs, Dw.len(as), Part(z), False{}, q, ak, Wk.Aim.last{w, t}, ev, Hs.Spot{nf, f, us, st, oks}, d, v, z2, u, hs, {==}, (c, (co, ca)), Pp.calm(ev, state.of(t), w, z2, u, rt), forks(q, hs, ks, fo), tr, ho, sa, cn, ar))

def keeps.forks(+q: Ck.Rule, +y: Rt.Layout, h: Pl.Keeps(q, y)) -> {Iq.Forks(q) == Some{Nil{}} : Maybe<&2, List<&2, U32>>}:
  (_, (e, _)) = h
  e

# a driver that is free has the memory
def no.none(+z: X.Fixed, +ds: List<&2, Nat>, +q: Ck.Rule, +us: Wds(), +c: Nt.Ins, +st: I.St, +nf: Nat, +d: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +last: Bool, +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>, +w: Nt.Wd, +t: Nt.State, +kn: Cm.Known(X.Fixed.g(z), X.Fixed.x(z), ds), +mo: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, +ca: Pj.Came(as, Part(z), False{}, last, d, v, zh, vh),
  fa: Wy.Fair.all(0n, env(z, ds), st, us, c, d, v, nf, q, as, oks), en: Pl.Enough(z, q, nf, env(z, ds), st, us, c), +e: {Nt.Ins.run(nf, c, us, I.St.nt(st, env(z, ds), oks), I.Env.fs(env(z, ds))) == Nt.Res.ret{w, t} : Nt.Res}) -> {Dp.Free(z) == True{} : Bool} -> {w == Nt.Wd.none{} : Nt.Wd} -> Empty:
  +fe => +wn => en(fe)(oks)(t)(fa(X.Fixed.most(z))({==})(mo)((%K.p2.snd(Gc.And({Lr.Nums.has_host(I.Env.n(env(z, ds))) == True{} : Bool}, {I.Env.most(env(z, ds)) == Md.Unasked() : U32}), {N.Prog.two(X.Fixed.g(z)) == Nat.double(I.Env.top(env(z, ds))) : Nat}, kn) : Wy.Gives(as, X.Fixed.most(z), _, d, v);
    gives(Dp.Free(z), as, X.Fixed.most(z), X.Fixed.g(z), last, d, v, zh, vh, fe, ca))))((%wn : {Nt.Ins.run(nf, c, us, I.St.nt(st, env(z, ds), oks), I.Env.fs(env(z, ds))) == Nt.Res.ret{_, t} : Nt.Res}; e))

def has(+f: Nt.Fn) -> {Wy.Fns.has([f], f) == True{} : Bool}:
  %Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, Fr.fn.refl(f)) : {(_ || False{}) == True{} : Bool}
  {==}

# what the law asks for the word w
def quiet(+ev: I.Env, +ns: List<&2, Nt.Fn>, +f: Nt.Fn, +us: Wds(), +c: Nt.Ins, +st: I.St, +nf: Nat, +v: Mm.Buffers, +oks: List<&2, Bool>, +w: Nt.Wd, +t: Nt.State, mu: Mutes(Call{f, us, c, st, nf}, ns, ev), +cn: Wy.Count.true(v, 38, 2), +e: {Nt.Ins.run(nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) == Nt.Res.ret{w, t} : Nt.Res}) ->
  Pl.Quiet.given(Pl.Quiet.some{[f], ns}, Wk.Aim.last{w, t}, ev, f, us, nf, I.St.nt(st, ev, oks), v):
  match mu:
    case Tuple{+co, Tuple{+ca, mi}}:
      (mi, ((0n, (has(f), (c, (co, Pu.gives(nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev), w, t, ca, e))))), cn))

def word.at(+z: X.Fixed, +ds: List<&2, Nat>, +ns: List<&2, Nt.Fn>, +q: Ck.Rule, +ak: Mo.Asks, +f: Nt.Fn, +us: Wds(), +c: Nt.Ins, +st: I.St, +nf: Nat, +d: S.Cpu, +v: Mm.Buffers, +last: Bool, +group: Bool, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>, +kn: Cm.Known(X.Fixed.g(z), X.Fixed.x(z), ds), +mo: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, +ca: Pj.Came(as, Part(z), False{}, last, d, v, zh, vh), +sg: Wy.Single(as),
  +mu: Mutes(Call{f, us, c, st, nf}, ns, env(z, ds)), +ks: {Iq.Forks(q) == Some{Nil{}} : Maybe<&2, List<&2, U32>>}, +bo: Dp.Both(v), fa: Wy.Fair.all(0n, env(z, ds), st, us, c, d, v, nf, q, as, oks), ai: Pl.Aims.all(0n, group, env(z, ds), st, f, us, c, d, v, nf, q, ak, Pj.Places(Part(z)), as, zh, vh, oks),
  kp: @+a: Wk.Aim -> Wa.Natural(a, nf, c, us, I.St.nt(st, env(z, ds), oks), I.Env.fs(env(z, ds))) -> Wr.To(q, a, Hr.HopRun(q, nf, c, us, st, env(z, ds), oks), I.Env.fs(env(z, ds))), en: Pl.Enough(z, q, nf, env(z, ds), st, us, c), sk: Call.asked(Call{f, us, c, st, nf}, q, ak, env(z, ds)),
  x: Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => {Nt.Ins.run(nf, c, us, I.St.nt(st, env(z, ds), oks), I.Env.fs(env(z, ds))) == Nt.Res.ret{w, t} : Nt.Res}))) -> Pj.Gone(Goal(z, Call{f, us, c, st, nf}, env(z, ds), v), Part(z), False{}, Wy.Most(nf, env(z, ds)), group, as, d, v, zh, vh):
  match x:
    case Tuple{+w, Tuple{+t, +e}}:
      came(z, ds, ns, q, ak, f, us, c, st, nf, d, v, oks, w, t, group, as, zh, vh, mu, ks, bo, (e, given(Dp.Free(z), Is.none(w), z, w, {==}, {==}, no.none(z, ds, q, us, c, st, nf, d, v, as, last, zh, vh, oks, w, t, kn, mo, ca, fa, en, e))),
        (%Equal.sym(Nat, N.Prog.two(X.Fixed.g(z)), Nat.double(I.Env.top(env(z, ds))), K.p2.snd(Gc.And({Lr.Nums.has_host(I.Env.n(env(z, ds))) == True{} : Bool}, {I.Env.most(env(z, ds)) == Md.Unasked() : U32}), {N.Prog.two(X.Fixed.g(z)) == Nat.double(I.Env.top(env(z, ds))) : Nat}, kn)) :
          Pl.Reaches(Pl.Quiet.some{[f], ns}, Wy.Want{None{}, True{}}, group, Wk.Aim.last{w, t}, env(z, ds), q, ak, Pj.Places(Part(z)), _, Hs.Spot{nf, f, us, st, oks}, nf, d, v, as, zh, vh);
          ai(Wk.Aim.last{w, t})(Wy.Want{None{}, True{}})(Pl.Quiet.some{[f], ns})((Unit{}, ({==}, sg)))(quiet(env(z, ds), ns, f, us, c, st, nf, v, oks, w, t, mu, K.p2.snd(N.Counted(v), Wy.Count.true(v, 38, 2), bo), e))(kp(Wk.Aim.last{w, t})(e))(sk(oks)(w)(t)(e))))

# each answer gives a word
def Words(+k: Call, +ev: I.Env) -> Type:
  @+oks: List<&2, Bool> -> Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => {Call.res(k, ev, oks) == Nt.Res.ret{w, t} : Nt.Res}))

def law.at(+z: X.Fixed, +ds: List<&2, Nat>, +ns: List<&2, Nt.Fn>, +q: Ck.Rule, +ak: Mo.Asks, +f: Nt.Fn, +us: Wds(), +c: Nt.Ins, +st: I.St, +nf: Nat, +d: S.Cpu, +v: Mm.Buffers, +last: Bool, +group: Bool, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +kn: Cm.Known(X.Fixed.g(z), X.Fixed.x(z), ds), +mo: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, +ca: Pj.Came(as, Part(z), False{}, last, d, v, zh, vh), +sg: Wy.Single(as),
  +mu: Mutes(Call{f, us, c, st, nf}, ns, env(z, ds)), +ks: {Iq.Forks(q) == Some{Nil{}} : Maybe<&2, List<&2, U32>>}, +bo: Dp.Both(v), kp: Call.kept(Call{f, us, c, st, nf}, z, q, env(z, ds)), ws: Words(Call{f, us, c, st, nf}, env(z, ds)), sk: Call.asked(Call{f, us, c, st, nf}, q, ak, env(z, ds)),
  h: Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(0n, env(z, ds), st, us, c, d, v, nf, q, as, oks) & Pl.Aims.all(0n, group, env(z, ds), st, f, us, c, d, v, nf, q, ak, Pj.Places(Part(z)), as, zh, vh, oks)>) -> Pj.Gone(Goal(z, Call{f, us, c, st, nf}, env(z, ds), v), Part(z), False{}, Wy.Most(nf, env(z, ds)), group, as, d, v, zh, vh):
  match kp h:
    case Tuple{ke, en} Tuple{+oks, Tuple{fa, ai}}:
      word.at(z, ds, ns, q, ak, f, us, c, st, nf, d, v, last, group, as, zh, vh, oks, kn, mo, ca, sg, mu, ks, bo, fa, ai, ke(oks), en, sk, ws(oks))

# the law along the schedule
def along(all: Pl.Ways.quiet.law(), +z: X.Fixed, +ds: List<&2, Nat>, +ns: List<&2, Nt.Fn>, +q: Ck.Rule, +ak: Mo.Asks, +f: Nt.Fn, +us: Wds(), +c: Nt.Ins, +st: I.St, +nf: Nat, +d: S.Cpu, +v: Mm.Buffers, +group: Bool, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +kn: Cm.Known(X.Fixed.g(z), X.Fixed.x(z), ds), +rs: Iq.Runs(I.Env.fs(env(z, ds))), +ho: Sy.Hosted(as, False{}, 0n, N.Prog.two(X.Fixed.g(z)), d, v), mu: Mutes(Call{f, us, c, st, nf}, ns, env(z, ds)),
  +kq: Pl.Keeps(q, N.Prog.layout(X.Fixed.g(z))), +be: Wy.Begins(env(z, ds), st, f, us, d, v), fs: Facts(env(z, ds)), fo: Hm.Follows.any(ak, q, env(z, ds)), +ao: {Hs.Alone(ak, Md.Has.host(I.Env.most(env(z, ds)))) == True{} : Bool}, tr: Hp.Ex(N.Halfs(), hs => Tr.Track(as, N.Prog.two(X.Fixed.g(z)), d, v, zh, vh, hs))) -> Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(0n, env(z, ds), st, us, c, d, v, nf, q, as, oks) & Pl.Aims.all(0n, group, env(z, ds), st, f, us, c, d, v, nf, q, ak, Pj.Places(Part(z)), as, zh, vh, oks)>:
  match mu kq fs fo tr:
    case Tuple{+co, _} Tuple{+mk, Tuple{_, +sh}} Tuple{+f1, Tuple{+f2, Tuple{+f3, +f4}}} fo0 Tuple{+hs, +t}:
      +e2 = {K.p2.snd(Gc.And({Lr.Nums.has_host(I.Env.n(env(z, ds))) == True{} : Bool}, {I.Env.most(env(z, ds)) == Md.Unasked() : U32}), {N.Prog.two(X.Fixed.g(z)) == Nat.double(I.Env.top(env(z, ds))) : Nat}, kn) : {N.Prog.two(X.Fixed.g(z)) == Nat.double(I.Env.top(env(z, ds))) : Nat}}
      all(0n)(group)(env(z, ds))(st)(f)(us)(c)(d)(v)(nf)(q)(ak)(Pj.Places(Part(z)))(as)(zh)(vh)(hs)(f1)(f2)(f3)(f4)(mk)(rs)(co)(be)((%e2 : Tr.Track(as, _, d, v, zh, vh, hs); t))((%e2 : Sy.Hosted(as, False{}, 0n, _, d, v); ho))(sh)(fo0)(ao)

# LEMMA
def runs(all: Pl.Ways.quiet.law(), +z: X.Fixed, +ds: List<&2, Nat>, +ns: List<&2, Nt.Fn>, +q: Ck.Rule, +ak: Mo.Asks, +f: Nt.Fn, +us: Wds(), +c: Nt.Ins, +st: I.St, +nf: Nat, +d: S.Cpu, +v: Mm.Buffers, +kn: Cm.Known(X.Fixed.g(z), X.Fixed.x(z), ds), +mo: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, +rs: Iq.Runs(I.Env.fs(env(z, ds))), +mu: Mutes(Call{f, us, c, st, nf}, ns, env(z, ds)), +kq: Pl.Keeps(q, N.Prog.layout(X.Fixed.g(z))),
  +be: Wy.Begins(env(z, ds), st, f, us, d, v), +bo: Dp.Both(v), kp: Call.kept(Call{f, us, c, st, nf}, z, q, env(z, ds)), ws: Words(Call{f, us, c, st, nf}, env(z, ds)), fo: Hm.Follows.any(ak, q, env(z, ds)), +ao: {Hs.Alone(ak, Md.Has.host(I.Env.most(env(z, ds)))) == True{} : Bool}, sk: Call.asked(Call{f, us, c, st, nf}, q, ak, env(z, ds))) -> Pj.Legs(Goal(z, Call{f, us, c, st, nf}, env(z, ds), v), Part(z), False{}, Wy.Most(nf, env(z, ds)), d, v):
  +group => +as => +last => +zh => +vh => +ca => +sg =>
    law.at(z, ds, ns, q, ak, f, us, c, st, nf, d, v, last, group, as, zh, vh, kn, mo, ca, sg, mu, keeps.forks(q, N.Prog.layout(X.Fixed.g(z)), kq), bo, kp, ws, sk,
      along(all, z, ds, ns, q, ak, f, us, c, st, nf, d, v, group, as, zh, vh, kn, rs, Pn.hosted(as, Part(z), False{}, last, d, v, zh, vh, ca), mu, kq, be, facts(X.Fixed.g(z), X.Fixed.x(z), ds, kn), fo, ao, Pn.track(as, Part(z), False{}, last, d, v, zh, vh, ca)))
