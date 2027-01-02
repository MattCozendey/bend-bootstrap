# selection: codes that look at an array
# ======================================
#
# Code.len, Code.at and Code.put, from what the functions of the runtime do (tree_spec.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./join_env.bend as Je
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_spec.bend as A
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_atoms.bend as Sa
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_call.bend as Sc
import ./sim_pair.bend as Sp2
import ./sim_ctor.bend as Sk2
import ./walk_val.bend as W
import ./walk_test.bend as Wx
import ./walk_fast.bend as Fa
import ./tree_spec.bend as Ts
import ./tree_put.bend as Tpu
import ./tree_size.bend as Tz
import ./tree_at.bend as Ta
import ./tree_num.bend as Tn
import ./tree_view.bend as Tv
import ./tree_near.bend as Tr
import ../../../Shared/proofs/split.bend as By
import ./sim_open.bend as Ssim_op
import ./rt_kit.bend as Srt_kit
import ./terms.bend as Te

# After the word
# --------------

# the word in the local m says no by the test o: then the code d, else c with the new value
def Rest(+o: Nt.Test, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat) -> Nt.Ins:
  Nt.Ins.if{o, Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, 1n+m)), Sn.code.gen(c, env, m, k)}

def Rest.none(c: Fl.Code, d: Fl.Code, env: Sl.Env, k: Nt.Exp, m: Nat) -> Nt.Ins:
  Rest(Nt.Test.none{}, c, d, env, k, m)


def then.some(+x: Ss.Fix, +n: Nat, +o: Nt.Test, +c: Fl.Code, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, h, i), +w: Nt.Wd,
  holds: Ss.holds.of(i, v, w), good: K.Yes(Re.is_good.value(v)), t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Te.next.State(c, e, v, fs), Nt.Ins.run(n, Rest(o, c, d, env, k, m), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Te.next.State(c, e, v, fs), Nt.Ins.run(n, Rest(o, c, d, env, k, m), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.code.gen(c, env, m, k), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)),
    St.run.one(n, False{}, o, Nt.Exp.loc{m}, Sn.Gen.code(Sl.Code.gen(d, env, k, 1n+m)), Sn.code.gen(c, env, m, k), Nt.Wds.snoc(ls, w), i, Ss.Fix.fs(x), w, Ssim_op.get.new(x, Nat.add(a, room), Sp.Pt{env, k, m, ls, h, e, fs}, at, w, i), t),
    Sa.bind.point(x, n, c, a, room, env, k, m, ls, h, e, fs, at, v, i, live, after, w, holds, good, ih))

def then.none(+x: Ss.Fix, +n: Nat, +o: Nt.Test, +c: Fl.Code, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, h, i), +w: Nt.Wd,
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Te.next.State2(d, e, fs), Nt.Ins.run(n, Rest(o, c, d, env, k, m), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  +t2 = Sn.Gen.code(Sl.Code.gen(d, env, k, 1n+m))
  +t1: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Te.next.State2(d, e, fs), Nt.Ins.run(n, Rest(o, c, d, env, k, m), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)), Nt.Ins.run(n, t2, Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)),
    St.run.one(n, True{}, o, Nt.Exp.loc{m}, t2, Sn.code.gen(c, env, m, k), Nt.Wds.snoc(ls, w), i, Ss.Fix.fs(x), w, Ssim_op.get.new(x, Nat.add(a, room), t1, at, w, i), t),
    ih(Sp.Pt.local(t1, w, i), Sp.at.local(x, a, room, t1, at, w, i, live, after)))

def One() -> Nt.Wd:
  Ts.Wu(1)

def Count(+e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.count{}, e, Sl.Exp.any()}

def Args(+e: Nt.Exp) -> List<&2, Nt.Exp>:
  [e, Nt.Exp.imm{One()}]

def args(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Ss.exp.state(h, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(Ss.Here.state(h), Args(e), ls) == Some{[w, One()]} : Maybe<&2, List<&2, Nt.Wd>>}:
  Srt_kit.exps.con(h, e, [Nt.Exp.imm{One()}], ls, w, [One()], g, Sc.exps.one(h, Nt.Exp.imm{One()}, ls, One(), Se.exp.imm(h, One(), ls)))

def Ends.at(+x: Ss.Fix, +n: Nat, +t: Fl.Step, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Ss.run.fs(n, i, ls, h, x))

def size.any(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +w: Nt.Wd, +v: Fl.Val, +term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v)), +holds: Ss.holds.of(h, v, w), +g: {Ss.exp.state(h, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: Tv.View(x, h, v, w),
  o: Ends.at(x, n, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h)) -> Ends.at(x, n, t, Sl.Size.ins(e, i), ls, h):
  match q:
    case Inl{+no}:
      -t6 = Sl.Size.ins(e, i)
      +t4 = Ts.Size.wd(Fl.Val.size(v))
      +t2 = Srt_kit.test.one(h, Nt.Test.arr{}, e, ls, w, False{}, g, no)
      +t1 = Ss.Here.state(h)
      {\{Zero: o2 => Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, t, Nt.Ins.run(0n, t6, ls, t1, Ss.Fix.fs(x)), Sr.res.fix(Nt.State.test(t1, Nt.Test.arr{}, e, Sl.Exp.any(), ls), False{}, Nt.State.exp(t1, Count(e), ls), w3 => Nt.Ins.run(0n, i, Nt.Wds.snoc(ls, w3), t1, Ss.Fix.fs(x)), u4 => Nt.Res.more{}, t2), {==}); \{Succ: +p2 => o2 => (-t5 = Ss.Helper.run(x, p2, Sl.Rt.tree.size(), [w, One()], h); (-t3 = Nt.Ins.run(1n+p2, t6, ls, t1, Ss.Fix.fs(x)); {\{Inl: \{Tuple: b => l => Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p2, t, t3, Sr.run.fix.call(p2, Nt.Test.arr{}, e, Sl.Exp.any(), Count(e), Sl.Rt.tree.size(), Args(e), i, ls, t1, Ss.Fix.fs(x), [w, One()], Nt.Res.more{}, t2, args(h, e, ls, w, g), b), Sc.short.lt(x, p2, l)); \{}}; \{Inr: b => (+y = t4; St.ends.same(x, Sn.Code.steps(x), 1n, 1n+p2, t, t3, Nt.Ins.run(1n+p2, i, Nt.Wds.snoc(ls, y), t1, Ss.Fix.fs(x)), (%Sr.need.some(y, t1, w2 => s2 => Nt.Ins.run(1n+p2, i, Nt.Wds.snoc(ls, w2), s2, Ss.Fix.fs(x)), {\{Inl: g22 => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, g22) : {Nt.Test.run(Nt.Test.none{}, Ts.Size.wd(_), Ts.Size.wd(_)) == Some{False{}} : Maybe<&2, Bool>}; {==}); \{Inr: \{Tuple: +u3 => g22 => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{Fl.Val.u32{u3}}, g22) : {Nt.Test.run(Nt.Test.none{}, Ts.Size.wd(_), Ts.Size.wd(_)) == Some{False{}} : Maybe<&2, Bool>}; {\{U32: _ => {==}; \{}} : @u2: U32 -> {Nt.Test.run(Nt.Test.none{}, Ts.Wu(u2), Ts.Wu(u2)) == Some{False{}} : Maybe<&2, Bool>}}(u3)); \{}}; \{}}} : @q2: Tv.Sized(Fl.Val.size(v)) -> {Nt.Test.run(Nt.Test.none{}, t4, t4) == Some{False{}} : Maybe<&2, Bool>}}(Tv.sized(v))) : {t3 == _ : Nt.Res}; Sr.run.fix.call(p2, Nt.Test.arr{}, e, Sl.Exp.any(), Count(e), Sl.Rt.tree.size(), Args(e), i, ls, t1, Ss.Fix.fs(x), [w, One()], Ss.ret.state(y, h), t2, args(h, e, ls, w, g), b)), o2)); \{}}} : @r2: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p2, t5), {t5 == Nt.Res.ret{t4, t1} : Nt.Res}) -> Ends.at(x, 1n+p2, t, t6, ls, h)}(Ts.size(x, fine, h, live, v, term, good, w, holds, p2)))); \{}}} : @n2: Nat -> @o2: Ends.at(x, n2, t, i, Nt.Wds.snoc(ls, t4), h) -> Ends.at(x, n2, t, t6, ls, h)}(n, o)
    case Inr{f}:
      match f:
        case Tuple{+ds, Tuple{_, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+tr, op}}}}}}}}}}:
          +t7: Nt.Wd = Nt.Wd.arr{p, s, k, u}
          +g2 = {(%ew : {Ss.exp.state(h, e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g) : {Ss.exp.state(h, e, ls) == Some{t7} : Maybe<&2, Nt.Wd>}}
          St.ends.same(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.Size.ins(e, i), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, i, Nt.Wds.snoc(ls, Tn.Wn(W.Size(k))), Ss.Here.state(h), Ss.Fix.fs(x)),
            Sr.run.fix.has(n, Nt.Test.arr{}, e, Sl.Exp.any(), Count(e), Sl.Rt.tree.size(), Args(e), i, ls, Ss.Here.state(h), Ss.Fix.fs(x), Tn.Wn(W.Size(k)), Srt_kit.test.one(h, Nt.Test.arr{}, e, ls, t7, True{}, g2, {==}), {\{Ss.Here: m => r => g0 => _ => _ => g3 => (%Equal.sym(Maybe<&2, Nt.Wd>, Hp.exp.of(m, r, g0, e, ls), Some{t7}, g3) : {Nt.Exp.op.run(Nt.Op.count{}, _, Some{Nt.Wd.none{}}) == Some{Tn.Wn(W.Size(k))} : Maybe<&2, Nt.Wd>}; Tv.count(p, s, k, u, Nt.Wd.none{})); \{}} : @h2: Ss.Here -> @g3: {Ss.exp.state(h2, e, ls) == Some{t7} : Maybe<&2, Nt.Wd>} -> {Nt.State.exp(Ss.Here.state(h2), Count(e), ls) == Some{Tn.Wn(W.Size(k))} : Maybe<&2, Nt.Wd>}}(h, g2)),
            (%Tv.size.flat(v, ds, p, s, k, sh, es, tr, op) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, i, Nt.Wds.snoc(ls, Ts.Size.wd(_)), Ss.Here.state(h), Ss.Fix.fs(x))); o))

def sim.len(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: K.Yes(Fl.Atom.fits(b)), i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.len{b, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t6 = Sl.Atom.exp(env, b)
      +t4 = Ss.Here.state(h)
      +t2 = Sa.at.live(x, room, env, k, m, ls, h, e, fs, at)
      +t1 = Rest(Nt.Test.nil{}, c, d, env, k, m)
      +s = {Fl.State{Fl.Code.len{b, c, d}, e, fs} : Fl.State}
      St.ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Te.gen.snoc(c, env, m, k), Sl.Code.gen(d, env, k, 1n+m), ch => cm => Sl.Size.ins(t6, Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{m}, Sl.Exp.any(), cm, ch}), ls, t4, Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, v => Fl.Step.found(Fl.Val.size(v), c, d, e, fs), Nt.Ins.run(n, Sl.Size.ins(t6, t1), ls, t4, Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.found(Fl.Val.size(v), c, d, e, fs), {==}, {==}),
          +v => +a => ev => +term => given => (+t5 = Fl.Val.size(v); (+t3 = Fl.Step.found(t5, c, d, e, fs); {\{Tuple: +good => \{Tuple: g => holds0 => (+holds = {holds0 : Sv.holds.of(h, v, a)}; +live = t2; size.any(x, fine, n, t3, t6, t1, ls, h, live, Sv.Val.word(v, a), v, term, good, holds, g, Tv.view(x, h, live, v, term, good, Sv.Val.word(v, a), holds), {\{Inl: g2 => i12 => i22 => (%Equal.sym(Maybe<&2, Fl.Val>, t5, None{}, g2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.found(_, c, d, e, fs), Nt.Ins.run(n, t1, Nt.Wds.snoc(ls, Ts.Size.wd(_)), t4, Ss.Fix.fs(x))); then.none(x, n, Nt.Test.nil{}, c, d, 0n, room, env, k, m, ls, h, e, fs, at, h, t2, Sh.after.refl(h), Nt.Wd.nil{}, {==}, i22)); \{Inr: \{Tuple: +u => g2 => i12 => i22 => (%Equal.sym(Maybe<&2, Fl.Val>, t5, Some{Fl.Val.u32{u}}, g2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.found(_, c, d, e, fs), Nt.Ins.run(n, t1, Nt.Wds.snoc(ls, Ts.Size.wd(_)), t4, Ss.Fix.fs(x))); then.some(x, n, Nt.Test.nil{}, c, d, 0n, room, env, k, m, ls, h, e, fs, at, Fl.Val.u32{u}, h, t2, Sh.after.refl(h), Ts.Wu(u), Sp.flat.holds(Fl.Val.u32{u}, h, {==}), Sp.flat.good(Fl.Val.u32{u}, {==}), {\{U32: _ => {==}; \{}} : @u2: U32 -> {Nt.Test.run(Nt.Test.nil{}, Ts.Wu(u2), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}}(u), i12)); \{}}; \{}}} : @q2: Tv.Sized(t5) -> @i12: (@+q2: Sp.Pt -> Sp.At(x, q2, room) -> Sn.Sim(x, n, c, q2)) -> @i22: (@+q2: Sp.Pt -> Sp.At(x, q2, room) -> Sn.Sim(x, n, d, q2)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, t3, Nt.Ins.run(n, t1, Nt.Wds.snoc(ls, Ts.Size.wd(t5)), t4, Ss.Fix.fs(x)))}(Tv.sized(v), i1, i2))); \{}}; \{}} : @given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a) -> Ends.at(x, n, t3, Sl.Size.ins(t6, t1), ls, h)}(given)))))

def call.any(n: Nat, +v: Maybe<&2, Fl.Val>, +x: Ss.Fix, +u: Nat, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +a: Nat, +room: Nat, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)),
  +ex: {Ss.exps.state(h, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, r: @+p: Nat -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss.Helper.run(x, p, u, ws, h)), Ts.Finds(x, a, h, v, Ss.Helper.run(x, p, u, ws, h))),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ends.at(x, n, Fl.Step.found(v, c, d, e, fs), Nt.Ins.call{u, es, Rest.none(c, d, env, k, m)}, ls, h):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.found(v, c, d, e, fs), Nt.Ins.run(0n, Nt.Ins.call{u, es, Rest.none(c, d, env, k, m)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==})
    case 1n+(+p):
      -t2 = Ss.Helper.run(x, p, u, ws, h)
      +t1 = Rest.none(c, d, env, k, m)
      -t3 = Ends.at(x, 1n+p, Fl.Step.found(v, c, d, e, fs), Nt.Ins.call{u, es, t1}, ls, h)
      {\{Inl: y => {\{Tuple: r3 => l => Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.found(v, c, d, e, fs), Nt.Ins.run(1n+p, Nt.Ins.call{u, es, t1}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.call(p, u, es, t1, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, Nt.Res.more{}, ex, r3), Sc.short.lt(x, p, l)); \{}} : @g2: Ss.Ends.more(Ss.Helper.steps(x), p, t2) -> t3}(y); \{Inr: z => {\{Some: +v0 => \{Tuple: \{Tuple: term => good => \{Tuple: +w => \{Tuple: +i => \{Tuple: g => \{Tuple: live => \{Tuple: after => holds0 => (+holds = {holds0 : Ss.holds.of(i, v0, w)}; Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Te.next.State(c, e, v0, fs), u, es, t1, ls, h, Ss.Fix.fs(x), ws, w, i, ex, g, then.some(x, 1n+p, Nt.Test.none{}, c, d, a, room, env, k, m, ls, h, e, fs, at, v0, i, live, after, w, holds, good, Tr.not.none(w, Sk2.some.word(v0, w, i, term, holds)), i1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{None: \{Tuple: +i => \{Tuple: g => \{Tuple: live => after => Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Te.next.State2(d, e, fs), u, es, t1, ls, h, Ss.Fix.fs(x), ws, Nt.Wd.none{}, i, ex, g, then.none(x, 1n+p, Nt.Test.none{}, c, d, a, room, env, k, m, ls, h, e, fs, at, i, live, after, Nt.Wd.none{}, {==}, i2)); \{}}; \{}}; \{}}; \{}}} : @v2: Maybe<&2, Fl.Val> -> @r2: Ts.Finds(x, a, h, v2, t2) -> Ends.at(x, 1n+p, Fl.Step.found(v2, c, d, e, fs), Nt.Ins.call{u, es, t1}, ls, h)}(v, z); \{}}} : @q2: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, t2), Ts.Finds(x, a, h, v, t2)) -> t3}(r(p))

def Nums(+y: Fl.Val, +z: Fl.Val, -f: Nat -> Nat -> Maybe<&2, Fl.Val>) -> Data:
  Gc.Alt({Fl.Val.two_u32(y, z, f) == None{} : Maybe<&2, Maybe<&2, Fl.Val>>}, Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And({y == Fl.Val.u32{a} : Fl.Val}, {z == Fl.Val.u32{b} : Fl.Val}))))

def num.exp(+env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +b: Fl.Atom, +y: Fl.Val, +a: U32, +ey: {y == Fl.Val.u32{a} : Fl.Val}, +j: Sv.Ad, g: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, y, j)) -> {Ss.exp.exp(h, env, b, ls) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>}:
  match g:
    case Tuple{_, Tuple{g1, _}}:
      %Wx.u32.word(a, j) : {Ss.exp.exp(h, env, b, ls) == Some{_} : Maybe<&2, Nt.Wd>}
      (%ey : {Ss.exp.exp(h, env, b, ls) == Some{Sv.Val.word(_, j)} : Maybe<&2, Nt.Wd>}; g1)

def two.nums(my: Maybe<&2, Fl.Val>, mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +an: Fl.Atom, +ai: Fl.Atom, +fn: K.Yes(Fl.Atom.fits(an)), +fi: K.Yes(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ey: {Fl.Atom.val(e, an) == my : Maybe<&2, Fl.Val>}, +ez: {Fl.Atom.val(e, ai) == mz : Maybe<&2, Fl.Val>}, go: @+a: U32 -> @+b: U32 -> {Ss.exp.exp(h, env, an, ls) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>} -> {Ss.exp.exp(h, env, ai, ls) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(x, n, Fl.Step.found(f(U32.to_nat(a), U32.to_nat(b)), c, d, e, fs), i, ls, h)) ->
  Ends.at(x, n, Fl.Step.with2(my, mz, y => z => Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, e, fs)), i, ls, h):
  match my mz:
    case Some{+y} Some{+z}:
      -t3 = Fl.Val.two_u32(y, z, f)
      +t2: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      -t1 = Ends.at(x, n, Fl.Step.array(t3, c, d, e, fs), i, ls, h)
      St.given.use(t2, an, y, t1, St.given.word(t2, an, y, Sn.atom.word(an, t2, x, fine, room, at, fn, y, ey)), j1 => g1 =>
        St.given.use(t2, ai, z, t1, St.given.word(t2, ai, z, Sn.atom.word(ai, t2, x, fine, room, at, fi, z, ez)), j2 => g2 =>
          {\{Inl: no => (%Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, t3, None{}, no) : Ends.at(x, n, Fl.Step.array(_, c, d, e, fs), i, ls, h); Inl{(0n, {==})}); \{Inr: \{Tuple: +a2 => \{Tuple: +b2 => \{Tuple: +ey2 => +ez2 => (%Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, t3, Some{f(U32.to_nat(a2), U32.to_nat(b2))}, (%Equal.sym(Fl.Val, y, Fl.Val.u32{a2}, ey2) : {Fl.Val.two_u32(_, z, f) == Some{f(U32.to_nat(a2), U32.to_nat(b2))} : Maybe<&2, Maybe<&2, Fl.Val>>}; %Equal.sym(Fl.Val, z, Fl.Val.u32{b2}, ez2) : {Fl.Val.two_u32(Fl.Val.u32{a2}, _, f) == Some{f(U32.to_nat(a2), U32.to_nat(b2))} : Maybe<&2, Maybe<&2, Fl.Val>>}; {==})) : Ends.at(x, n, Fl.Step.array(_, c, d, e, fs), i, ls, h); go(a2)(b2)(num.exp(env, k, m, ls, h, e, fs, an, y, a2, ey2, j1, g1))(num.exp(env, k, m, ls, h, e, fs, ai, z, b2, ez2, j2, g2))); \{}}; \{}}; \{}}; \{}}} : @q2: Nums(y, z, f) -> t1}({\{Fl.Val.lab: _ => z2 => Inl{{==}}; \{Fl.Val.rfl: z2 => Inl{{==}}; \{Fl.Val.opq: z2 => Inl{{==}}; \{Fl.Val.tup: _ => _ => _ => z2 => Inl{{==}}; \{Fl.Val.ctor: _ => _ => z2 => Inl{{==}}; \{Fl.Val.nat: _ => z2 => Inl{{==}}; \{Fl.Val.u32: u1 => \{Fl.Val.lab: _ => Inl{{==}}; \{Fl.Val.rfl: Inl{{==}}; \{Fl.Val.opq: Inl{{==}}; \{Fl.Val.tup: _ => _ => _ => Inl{{==}}; \{Fl.Val.ctor: _ => _ => Inl{{==}}; \{Fl.Val.nat: _ => Inl{{==}}; \{Fl.Val.u32: u12 => Inr{(u1, (u12, ({==}, {==})))}; \{Fl.Val.word: _ => _ => Inl{{==}}; \{Fl.Val.odd: _ => Inl{{==}}; \{Fl.Val.fun: _ => _ => Inl{{==}}; \{Fl.Val.exp: _ => _ => Inl{{==}}; \{Fl.Val.nil: Inl{{==}}; \{Fl.Val.con: _ => _ => Inl{{==}}; \{}}}}}}}}}}}}}}; \{Fl.Val.word: _ => _ => z2 => Inl{{==}}; \{Fl.Val.odd: _ => z2 => Inl{{==}}; \{Fl.Val.fun: _ => _ => z2 => Inl{{==}}; \{Fl.Val.exp: _ => _ => z2 => Inl{{==}}; \{Fl.Val.nil: z2 => Inl{{==}}; \{Fl.Val.con: _ => _ => z2 => Inl{{==}}; \{}}}}}}}}}}}}}} : @y2: Fl.Val -> @+z2: Fl.Val -> Nums(y2, z2, f)}(y, z))))
    case Some{_} None{}:
      Inl{(0n, {==})}
    case None{} _:
      Inl{(0n, {==})}

def Alone(+s: Fl.Val, +v: Fl.Val, +z: Fl.Val, -f: Nat -> Nat -> Maybe<&2, Fl.Val>) -> Data:
  Gc.Alt({Fl.Val.near(Some{s}, v, z, f) == None{} : Maybe<&2, Maybe<&2, Fl.Val>>}, Hp.Ex(U32, b => {z == Fl.Val.u32{b} : Fl.Val}))

def one.nums(mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +ai: Fl.Atom, +fi: K.Yes(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ez: {Fl.Atom.val(e, ai) == mz : Maybe<&2, Fl.Val>},
  go: @+b: U32 -> {Fl.Atom.val(e, ai) == Some{Fl.Val.u32{b}} : Maybe<&2, Fl.Val>} -> {Ss.exp.exp(h, env, ai, ls) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(x, n, Fl.Step.found(Fl.Val.wrap(Fl.Val.size(v), v, b, f), c, d, e, fs), i, ls, h)) ->
  Ends.at(x, n, Fl.Step.with2(Some{Fl.Val.nil{}}, mz, y => z => Fl.Step.array(Fl.Val.index(True{}, v, y, z, f), c, d, e, fs)), i, ls, h):
  match mz:
    case Some{+z}:
      +t2: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      -t1 = Ends.at(x, n, Fl.Step.array(Fl.Val.index(True{}, v, Fl.Val.nil{}, z, f), c, d, e, fs), i, ls, h)
      St.given.use(t2, ai, z, t1, St.given.word(t2, ai, z, Sn.atom.word(ai, t2, x, fine, room, at, fi, z, ez)), j => g =>
        {\{Inl: no => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{s}, es) : Ends.at(x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, e, fs), i, ls, h); %Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, Fl.Val.near(Some{s}, v, z, f), None{}, no) : Ends.at(x, n, Fl.Step.array(_, c, d, e, fs), i, ls, h); Inl{(0n, {==})}); \{Inr: \{Tuple: +b2 => ez0 => (+ez2 = {ez0 : {z == Fl.Val.u32{b2} : Fl.Val}}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{s}, es) : Ends.at(x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, e, fs), i, ls, h); +gz = {num.exp(env, k, m, ls, h, e, fs, ai, z, b2, ez2, j, g) : {Ss.exp.exp(h, env, ai, ls) == Some{Ts.Wu(b2)} : Maybe<&2, Nt.Wd>}}; %Equal.sym(Fl.Val, z, Fl.Val.u32{b2}, ez2) : Ends.at(x, n, Fl.Step.array(Fl.Val.near(Some{s}, v, _, f), c, d, e, fs), i, ls, h); %es : Ends.at(x, n, Fl.Step.found(Fl.Val.wrap(_, v, b2, f), c, d, e, fs), i, ls, h); go(b2)((%ez2 : {Fl.Atom.val(e, ai) == Some{_} : Maybe<&2, Fl.Val>}; ez))(gz)); \{}}; \{}}} : @q2: Alone(s, v, z, f) -> t1}({\{Fl.Val.lab: _ => Inl{{==}}; \{Fl.Val.rfl: Inl{{==}}; \{Fl.Val.opq: Inl{{==}}; \{Fl.Val.tup: _ => _ => _ => Inl{{==}}; \{Fl.Val.ctor: _ => _ => Inl{{==}}; \{Fl.Val.nat: _ => Inl{{==}}; \{Fl.Val.u32: u1 => Inr{(u1, {==})}; \{Fl.Val.word: _ => _ => Inl{{==}}; \{Fl.Val.odd: _ => Inl{{==}}; \{Fl.Val.fun: _ => _ => Inl{{==}}; \{Fl.Val.exp: _ => _ => Inl{{==}}; \{Fl.Val.nil: Inl{{==}}; \{Fl.Val.con: _ => _ => Inl{{==}}; \{}}}}}}}}}}}}}} : @z2: Fl.Val -> Alone(s, v, z2, f)}(z)))
    case None{}:
      Inl{(0n, {==})}

# no array: any index gives no element
def one.none(mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +ai: Fl.Atom, +fi: K.Yes(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ez: {Fl.Atom.val(e, ai) == mz : Maybe<&2, Fl.Val>},
  go: @+w: Nt.Wd -> {Ss.exp.exp(h, env, ai, ls) == Some{w} : Maybe<&2, Nt.Wd>} -> Ends.at(x, n, Fl.Step.found(None{}, c, d, e, fs), i, ls, h)) ->
  Ends.at(x, n, Fl.Step.with2(Some{Fl.Val.nil{}}, mz, y => z => Fl.Step.array(Fl.Val.index(True{}, v, y, z, f), c, d, e, fs)), i, ls, h):
  match mz:
    case Some{+z}:
      -t2 = Ends.at(x, n, Fl.Step.found(None{}, c, d, e, fs), i, ls, h)
      +t1: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no) : Ends.at(x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, e, fs), i, ls, h)
      St.given.use(t1, ai, z, t2, St.given.word(t1, ai, z, Sn.atom.word(ai, t1, x, fine, room, at, fi, z, ez)), +j => g =>
        {\{Tuple: _ => \{Tuple: x2 => _ => go(Sv.Val.word(z, j))(x2); \{}}; \{}} : @given2: St.Given(t1, ai, z, j) -> t2}(g))
    case None{}:
      Inl{(0n, {==})}

# An element
# ----------

def Look.step(+an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val) -> Fl.Step:
  Fl.Step.with2(Fl.Atom.val(e, an), Fl.Atom.val(e, ai), y => z => Fl.Step.array(Te.index.is_nil(an, v, y, z), c, d, e, fs))

def sim.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Sl.Row.most(), room)), +fits: K.Yes(Fl.Atom.fits(b)), +fn: K.Yes(Fl.Atom.fits(an)), +fi: K.Yes(Fl.Atom.fits(ai)),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.at{b, an, ai, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t10 = Sl.Atom.exp(env, an)
      +t9 = Fl.Atom.val(e, ai)
      +t7 = Sa.at.room(x, Sl.Row.most(), room, env, k, m, ls, h, e, fs, at, {==})
      +t5 = Sa.at.live(x, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at)
      +t4 = Sl.Atom.exp(env, b)
      +t3 = Rest.none(c, d, env, k, m)
      -t8 = Sl.Look.call(an, env, b, ai, t3)
      +t2 = Sl.Atom.exp(env, ai)
      +t6: Nt.Ins = Nt.Ins.call{Sl.Rt.near.at(), [t4, t2], t3}
      +t1: Nt.Ins = Nt.Ins.call{Sl.Rt.tree.at(), [t4, t10, t2], t3}
      +s = {Fl.State{Fl.Code.at{b, an, ai, c, d}, e, fs} : Fl.State}
      +g1 = Te.gen.snoc(c, env, m, k)
      +g2 = Sl.Code.gen(d, env, k, 1n+m)
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Gen.or(g1, g2, ch => cm => Sl.Look.call(an, env, b, ai, Te.if.none(m, cm, ch))), Sl.Row.most(), i => i, ls, Ss.Here.state(h), Ss.Fix.fs(x),
      St.ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g1, g2, ch => cm => Sl.Look.call(an, env, b, ai, Te.if.none(m, cm, ch)), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Sl.Row.most(), room), at, b, fits, s, v => Look.step(an, ai, c, d, e, fs, v), Nt.Ins.run(n, t8, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Look.step(an, ai, c, d, e, fs, v), {==}, {==}),
          +v => +a => ev => +term => given => (-t11 = St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a); {\{True: en2 => (%Equal.sym(Fl.Atom, an, Sl.Atom.nil(), Je.nil.is(an, en2)) : Ends.at(x, n, Look.step(_, ai, c, d, e, fs, v), Sl.Look.call(_, env, b, ai, t3), ls, h); {\{None: +ez3 => \{Tuple: good3 => \{Tuple: g3 => holds03 => (+holds3 = {holds03 : Sv.holds.of(h, v, a)}; +w3 = Sv.Val.word(v, a); one.none(t9, x, fine, n, ai, fi, c, d, t6, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at, v, ez3, n04 => i04 => Fl.Val.look(v, n04, i04), {==}, +z4 => gz3 => call.any(n, None{}, x, Sl.Rt.near.at(), [t4, t2], [w3, z4], Sl.Row.most(), room, c, d, env, k, m, ls, h, e, fs, at, Srt_kit.exps.con(h, t4, [t2], ls, w3, [z4], g3, Sc.exps.one(h, t2, ls, z4, gz3)), p3 => Ts.near_none(x, fine, h, t5, v, term, good3, ez3, w3, holds3, z4, p3), i1, i2))); \{}}; \{}}; \{Some: s2 => ez3 => \{Tuple: good2 => \{Tuple: g22 => holds02 => (+holds2 = {holds02 : Sv.holds.of(h, v, a)}; +w2 = Sv.Val.word(v, a); one.nums(t9, x, fine, n, ai, fi, c, d, t6, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at, v, s2, ez3, n022 => i022 => Fl.Val.look(v, n022, i022), {==}, +z22 => ez2 => gz2 => call.any(n, Fl.Val.wrap(Fl.Val.size(v), v, z22, n022 => i022 => Fl.Val.look(v, n022, i022)), x, Sl.Rt.near.at(), [t4, t2], [w2, Ts.Wu(z22)], Sl.Row.most(), room, c, d, env, k, m, ls, h, e, fs, at, Srt_kit.exps.con(h, t4, [t2], ls, w2, [Ts.Wu(z22)], g22, Sc.exps.one(h, t2, ls, Ts.Wu(z22), gz2)), p2 => Ts.near(x, fine, h, t5, t7, v, term, good2, z22, w2, holds2, p2), i1, i2))); \{}}; \{}}; \{}}} : @mz2: Maybe<&2, Fl.Val> -> @+ez3: {Fl.Val.size(v) == mz2 : Maybe<&2, Fl.Val>} -> @given22: t11 -> Ends.at(x, n, Look.step(Sl.Atom.nil(), ai, c, d, e, fs, v), t6, ls, h)}(Fl.Val.size(v), {==}, given)); \{False: +en2 => (%Equal.sym(Nt.Ins, t8, t1, {\{Fl.Atom.loc: _ => e2 => {==}; \{Fl.Atom.imm: \{Fl.Val.lab: _ => e2 => {==}; \{Fl.Val.rfl: e2 => {==}; \{Fl.Val.opq: e2 => {==}; \{Fl.Val.tup: _ => _ => _ => e2 => {==}; \{Fl.Val.ctor: _ => _ => e2 => {==}; \{Fl.Val.nat: _ => e2 => {==}; \{Fl.Val.u32: _ => e2 => {==}; \{Fl.Val.word: _ => _ => e2 => {==}; \{Fl.Val.odd: _ => e2 => {==}; \{Fl.Val.fun: _ => _ => e2 => {==}; \{Fl.Val.exp: _ => _ => e2 => {==}; \{Fl.Val.nil: e2 => K.ft({Sl.Look.call(Fl.Atom.imm{Fl.Val.nil{}}, env, b, ai, t3) == Nt.Ins.call{Sl.Rt.tree.at(), [t4, Sl.Atom.exp(env, Fl.Atom.imm{Fl.Val.nil{}}), t2], t3} : Nt.Ins}, e2); \{Fl.Val.con: _ => _ => e2 => {==}; \{}}}}}}}}}}}}}}; \{}}} : @a2: Fl.Atom -> @e2: K.No(Fl.Atom.is_nil(a2)) -> {Sl.Look.call(a2, env, b, ai, t3) == Nt.Ins.call{Sl.Rt.tree.at(), [t4, Sl.Atom.exp(env, a2), t2], t3} : Nt.Ins}}(an, en2)) : Ends.at(x, n, Look.step(an, ai, c, d, e, fs, v), _, ls, h); %Equal.sym(Bool, Fl.Atom.is_nil(an), False{}, en2) : Ends.at(x, n, Fl.Step.with2(Fl.Atom.val(e, an), t9, y => z => Fl.Step.array(Fl.Val.index(_, v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), c, d, e, fs)), t1, ls, h); {\{Tuple: good => \{Tuple: g => holds0 => (+holds = {holds0 : Sv.holds.of(h, v, a)}; +w = Sv.Val.word(v, a); two.nums(Fl.Atom.val(e, an), t9, x, fine, n, an, ai, fn, fi, c, d, t1, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at, n02 => i02 => Fl.Val.look(v, n02, i02), {==}, {==}, +y2 => +z2 => gy => gz => call.any(n, Fl.Val.look(v, U32.to_nat(y2), U32.to_nat(z2)), x, Sl.Rt.tree.at(), [t4, t10, t2], [w, Ts.Wu(y2), Ts.Wu(z2)], Sl.Row.most(), room, c, d, env, k, m, ls, h, e, fs, at, Srt_kit.exps.con(h, t4, [t10, t2], ls, w, [Ts.Wu(y2), Ts.Wu(z2)], g, Srt_kit.exps.con(h, t10, [t2], ls, Ts.Wu(y2), [Ts.Wu(z2)], gy, Sc.exps.one(h, t2, ls, Ts.Wu(z2), gz))), p4 => Ts.look(x, fine, h, t5, t7, v, term, good, y2, z2, w, holds, p4), i1, i2))); \{}}; \{}} : @given2: t11 -> Ends.at(x, n, Fl.Step.with2(Fl.Atom.val(e, an), t9, y3 => z3 => Fl.Step.array(Fl.Val.two_u32(y3, z3, n03 => i03 => Fl.Val.look(v, n03, i03)), c, d, e, fs)), t1, ls, h)}(given)); \{}}} : @near2: Bool -> @+en2: {Fl.Atom.is_nil(an) == near2 : Bool} -> Ends.at(x, n, Look.step(an, ai, c, d, e, fs, v), t8, ls, h)}(Fl.Atom.is_nil(an), {==})))))

# An array with another element
# -----------------------------

def Write.step(+an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +y0: Fl.Val) -> Fl.Step:
  Fl.Step.with2(Fl.Atom.val(e, an), Fl.Atom.val(e, ai), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(an), v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, y0)), c, d, e, fs))

def sim.put(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Put.room(), room)), +fits: K.Yes(Fl.Atom.fits(b)), +fn: K.Yes(Fl.Atom.fits(an)), +fi: K.Yes(Fl.Atom.fits(ai)), +fx: K.Yes(Fl.Atom.fits(bx)),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.put{b, an, ai, bx, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t16 = Sl.Atom.exp(env, an)
      +t14 = Fl.Atom.is_nil(an)
      +t13 = Sa.at.room(x, Fl.Put.room(), room, env, k, m, ls, h, e, fs, at, {==})
      -t12: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      +t8 = Sa.at.live(x, Nat.add(Fl.Put.room(), room), env, k, m, ls, h, e, fs, at)
      +t6 = Sl.Atom.exp(env, b)
      +t5 = Fl.Atom.val(e, ai)
      +t4 = Rest.none(c, d, env, k, m)
      -t11 = Sl.Write.call(an, env, b, ai, bx, t4)
      +t3 = Sl.Atom.exp(env, ai)
      +t2 = Sl.Atom.exp(env, bx)
      +t9: Nt.Ins = Nt.Ins.call{Sl.Rt.near.put(), [t6, t3, t2], t4}
      +t1: Nt.Ins = Nt.Ins.call{Sl.Rt.tree.put(), [t6, t16, t2, t3], t4}
      +s = {Fl.State{Fl.Code.put{b, an, ai, bx, c, d}, e, fs} : Fl.State}
      +g1 = Te.gen.snoc(c, env, m, k)
      +g2 = Sl.Code.gen(d, env, k, 1n+m)
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Gen.or(g1, g2, ch => cm => Sl.Write.call(an, env, b, ai, bx, Te.if.none(m, cm, ch))), Fl.Put.room(), i => i, ls, Ss.Here.state(h), Ss.Fix.fs(x),
      St.ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g1, g2, ch => cm => Sl.Write.call(an, env, b, ai, bx, Te.if.none(m, cm, ch)), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        Sw.with.two(x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Put.room(), room), at, b, bx, fits, fx, s, +v => w => Fl.Val.is_term(v) && (Fl.Val.is_term(w) || Fl.Val.skips(t14, v, t5)), v => w => Write.step(an, ai, c, d, e, fs, v, w), Nt.Ins.run(n, t11, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sw.two.step(Fl.Atom.val(e, b), Fl.Atom.val(e, bx), Ss.Fix.bs(x), s, +v => w => Fl.Val.is_term(v) && (Fl.Val.is_term(w) || Fl.Val.skips(t14, v, t5)), v => w => Write.step(an, ai, c, d, e, fs, v, w), {==}, {==}),
          +v => +w => +a => +j => t => g => h2 => (+t10 = Fl.Val.is_term(v); (+t7 = Fl.Val.is_term(w); {\{True: +term2 => en2 => (+t15 = K.and.l(t10, t7 || Fl.Val.skips(True{}, v, t5), term2); (%Equal.sym(Fl.Atom, an, Sl.Atom.nil(), Je.nil.is(an, en2)) : Ends.at(x, n, Write.step(_, ai, c, d, e, fs, v, w), Sl.Write.call(_, env, b, ai, bx, t4), ls, h); {\{None: +ez3 => \{Tuple: good4 => \{Tuple: g3 => holds03 => \{Tuple: _ => \{Tuple: gx3 => holds13 => (+holds4 = {holds03 : Sv.holds.of(h, v, a)}; +holds23 = {holds13 : Sv.holds.of(h, w, j)}; +w4 = Sv.Val.word(v, a); +w23 = Sv.Val.word(w, j); one.none(t5, x, fine, n, ai, fi, c, d, t9, Nat.add(Fl.Put.room(), room), env, k, m, ls, h, e, fs, at, v, ez3, n04 => i04 => Fl.Val.write(v, n04, i04, w), {==}, +z4 => gz3 => call.any(n, None{}, x, Sl.Rt.near.put(), [t6, t3, t2], [w4, z4, w23], Fl.Put.room(), room, c, d, env, k, m, ls, h, e, fs, at, Srt_kit.exps.con(h, t6, [t3, t2], ls, w4, [z4, w23], g3, Srt_kit.exps.con(h, t3, [t2], ls, z4, [w23], gz3, Sc.exps.one(h, t2, ls, w23, gx3))), p3 => Ts.near_put_none(x, fine, h, t8, v, t15, good4, ez3, w4, holds4, z4, w23, p3), i1, i2))); \{}}; \{}}; \{}}; \{}}; \{Some: +s2 => +ez3 => \{Tuple: good3 => \{Tuple: g22 => holds02 => \{Tuple: good22 => \{Tuple: gx2 => holds12 => (+holds3 = {holds02 : Sv.holds.of(h, v, a)}; +holds22 = {holds12 : Sv.holds.of(h, w, j)}; +w3 = Sv.Val.word(v, a); +w22 = Sv.Val.word(w, j); one.nums(t5, x, fine, n, ai, fi, c, d, t9, Nat.add(Fl.Put.room(), room), env, k, m, ls, h, e, fs, at, v, s2, ez3, n032 => i032 => Fl.Val.write(v, n032, i032, w), {==}, +z22 => ez2 => gz2 => call.any(n, Fl.Val.wrap(Fl.Val.size(v), v, z22, n032 => i032 => Fl.Val.write(v, n032, i032, w)), x, Sl.Rt.near.put(), [t6, t3, t2], [w3, Ts.Wu(z22), w22], Fl.Put.room(), room, c, d, env, k, m, ls, h, e, fs, at, Srt_kit.exps.con(h, t6, [t3, t2], ls, w3, [Ts.Wu(z22), w22], g22, Srt_kit.exps.con(h, t3, [t2], ls, Ts.Wu(z22), [w22], gz2, Sc.exps.one(h, t2, ls, w22, gx2))), p2 => Ts.near_put(x, fine, h, t8, t13, v, t15, good3, z22, w, (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{s2}, ez3) : K.Yes(t7 || Maybe.is_none(&2, Fl.Val, Fl.Val.wrap(_, v, z22, n022 => i022 => Fl.Val.look(v, n022, i022)))); %By.maybe(Fl.Val, Fl.Val.wrap(Some{s2}, v, z22, n022 => i022 => Fl.Val.look(v, n022, i022)), o => {Fl.Found.is_none(Some{o}) == Maybe.is_none(&2, Fl.Val, o) : Bool}, {==}, _ => {==}) : K.Yes(t7 || _); %ez3 : K.Yes(t7 || Fl.Found.is_none(Fl.Val.near(_, v, Fl.Val.u32{z22}, n022 => i022 => Fl.Val.look(v, n022, i022)))); %ez2 : K.Yes(t7 || Fl.Val.skips(True{}, v, _)); K.and.r(t10, t7 || Fl.Val.skips(True{}, v, t5), term2)), good22, w3, holds3, w22, holds22, p2), i1, i2))); \{}}; \{}}; \{}}; \{}}; \{}}} : @mz2: Maybe<&2, Fl.Val> -> @+ez3: {Fl.Val.size(v) == mz2 : Maybe<&2, Fl.Val>} -> @given32: St.Given(t12, b, v, a) -> @given222: St.Given(t12, bx, w, j) -> Ends.at(x, n, Write.step(Sl.Atom.nil(), ai, c, d, e, fs, v, w), t9, ls, h)}(Fl.Val.size(v), {==}, g, h2))); \{False: +term2 => +en2 => (%Equal.sym(Nt.Ins, t11, t1, {\{Fl.Atom.loc: _ => e2 => {==}; \{Fl.Atom.imm: \{Fl.Val.lab: _ => e2 => {==}; \{Fl.Val.rfl: e2 => {==}; \{Fl.Val.opq: e2 => {==}; \{Fl.Val.tup: _ => _ => _ => e2 => {==}; \{Fl.Val.ctor: _ => _ => e2 => {==}; \{Fl.Val.nat: _ => e2 => {==}; \{Fl.Val.u32: _ => e2 => {==}; \{Fl.Val.word: _ => _ => e2 => {==}; \{Fl.Val.odd: _ => e2 => {==}; \{Fl.Val.fun: _ => _ => e2 => {==}; \{Fl.Val.exp: _ => _ => e2 => {==}; \{Fl.Val.nil: e2 => K.ft({Sl.Write.call(Fl.Atom.imm{Fl.Val.nil{}}, env, b, ai, bx, t4) == Nt.Ins.call{Sl.Rt.tree.put(), [t6, Sl.Atom.exp(env, Fl.Atom.imm{Fl.Val.nil{}}), t2, t3], t4} : Nt.Ins}, e2); \{Fl.Val.con: _ => _ => e2 => {==}; \{}}}}}}}}}}}}}}; \{}}} : @a3: Fl.Atom -> @e2: K.No(Fl.Atom.is_nil(a3)) -> {Sl.Write.call(a3, env, b, ai, bx, t4) == Nt.Ins.call{Sl.Rt.tree.put(), [t6, Sl.Atom.exp(env, a3), t2, t3], t4} : Nt.Ins}}(an, en2)) : Ends.at(x, n, Write.step(an, ai, c, d, e, fs, v, w), _, ls, h); %Equal.sym(Bool, t14, False{}, en2) : Ends.at(x, n, Fl.Step.with2(Fl.Atom.val(e, an), t5, y => z => Fl.Step.array(Fl.Val.index(_, v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, w)), c, d, e, fs)), t1, ls, h); {\{Tuple: good => \{Tuple: g4 => holds0 => \{Tuple: good2 => \{Tuple: gx => holds1 => (+holds = {holds0 : Sv.holds.of(h, v, a)}; +holds2 = {holds1 : Sv.holds.of(h, w, j)}; +w5 = Sv.Val.word(v, a); +w2 = Sv.Val.word(w, j); two.nums(Fl.Atom.val(e, an), t5, x, fine, n, an, ai, fn, fi, c, d, t1, Nat.add(Fl.Put.room(), room), env, k, m, ls, h, e, fs, at, n02 => i02 => Fl.Val.write(v, n02, i02, w), {==}, {==}, +y2 => +z2 => gy => gz => call.any(n, Fl.Val.write(v, U32.to_nat(y2), U32.to_nat(z2), w), x, Sl.Rt.tree.put(), [t6, t16, t2, t3], [w5, Ts.Wu(y2), w2, Ts.Wu(z2)], Fl.Put.room(), room, c, d, env, k, m, ls, h, e, fs, at, Srt_kit.exps.con(h, t6, [t16, t2, t3], ls, w5, [Ts.Wu(y2), w2, Ts.Wu(z2)], g4, Srt_kit.exps.con(h, t16, [t2, t3], ls, Ts.Wu(y2), [w2, Ts.Wu(z2)], gy, Srt_kit.exps.con(h, t2, [t3], ls, w2, [Ts.Wu(z2)], gx, Sc.exps.one(h, t3, ls, Ts.Wu(z2), gz)))), p4 => Ts.write(x, fine, h, t8, t13, v, K.and.l(t10, t7 || Fl.Val.skips(False{}, v, t5), term2), good, y2, z2, w, By.bool(t7, b2 => @h22: K.Yes(b2 || False{}) -> K.Yes(b2), h22 => {==}, h22 => h22)(K.and.r(t10, t7 || Fl.Val.skips(False{}, v, t5), term2)), good2, w5, holds, w2, holds2, p4), i1, i2))); \{}}; \{}}; \{}}; \{}} : @given3: St.Given(t12, b, v, a) -> @given22: St.Given(t12, bx, w, j) -> Ends.at(x, n, Fl.Step.with2(Fl.Atom.val(e, an), t5, y3 => z3 => Fl.Step.array(Fl.Val.two_u32(y3, z3, n03 => i03 => Fl.Val.write(v, n03, i03, w)), c, d, e, fs)), t1, ls, h)}(g, h2)); \{}}} : @near2: Bool -> @+term2: K.Yes(t10 && (t7 || Fl.Val.skips(near2, v, t5))) -> @+en2: {t14 == near2 : Bool} -> Ends.at(x, n, Write.step(an, ai, c, d, e, fs, v, w), t11, ls, h)}(t14, t, {==}))))))
