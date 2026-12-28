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

# After the word
# --------------

# the word in the local m says no by the test o: then the code d, else c with the new value
def Rest(+o: Nt.Test, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat) -> Nt.Ins:
  Nt.Ins.if{o, Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, 1n+m)), Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}

def then.some(+x: Ss.Fix, +n: Nat, +o: Nt.Test, +c: Fl.Code, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, h, i), +w: Nt.Wd,
  holds: Ss.Here.holds(i, Re.Tree.of(v), w), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Rest(o, c, d, env, k, m), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Rest(o, c, d, env, k, m), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)),
    St.run.one(n, False{}, o, Nt.Exp.loc{m}, Sn.Gen.code(Sl.Code.gen(d, env, k, 1n+m)), Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), i, Ss.Fix.fs(x), w, Sp2.get.new(x, Nat.add(a, room), Sp.Pt{env, k, m, ls, h, e, fs}, at, w, i), t),
    Sa.bind.point(x, n, c, a, room, env, k, m, ls, h, e, fs, at, v, i, live, after, w, holds, good, ih))

def then.none(+x: Ss.Fix, +n: Nat, +o: Nt.Test, +c: Fl.Code, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, h, i), +w: Nt.Wd,
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Nt.Ins.run(n, Rest(o, c, d, env, k, m), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Nt.Ins.run(n, Rest(o, c, d, env, k, m), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)),
    St.run.one(n, True{}, o, Nt.Exp.loc{m}, Sn.Gen.code(Sl.Code.gen(d, env, k, 1n+m)), Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), i, Ss.Fix.fs(x), w, Sp2.get.new(x, Nat.add(a, room), Sp.Pt{env, k, m, ls, h, e, fs}, at, w, i), t),
    ih(Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, w, i), Sp.at.local(x, a, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, i, live, after)))

# The size
# --------

def wu.not_nil(u: U32) -> {Nt.Test.run(Nt.Test.nil{}, Ts.Wu(u), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match u:
    case U32{_}:
      {==}

def wu.not_none(u: U32) -> {Nt.Test.run(Nt.Test.none{}, Ts.Wu(u), Ts.Wu(u)) == Some{False{}} : Maybe<&2, Bool>}:
  match u:
    case U32{_}:
      {==}

def len.then(+s: Maybe<&2, Fl.Val>, q: Tv.Sized(s), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.found(s, c, d, e, fs), Nt.Ins.run(n, Rest(Nt.Test.nil{}, c, d, env, k, m), Nt.Wds.snoc(ls, Ts.Size.wd(s)), Ss.Here.state(h), Ss.Fix.fs(x))):
  match q:
    case Inl{g}:
      %Equal.sym(Maybe<&2, Fl.Val>, s, None{}, g) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.found(_, c, d, e, fs), Nt.Ins.run(n, Rest(Nt.Test.nil{}, c, d, env, k, m), Nt.Wds.snoc(ls, Ts.Size.wd(_)), Ss.Here.state(h), Ss.Fix.fs(x)))
      then.none(x, n, Nt.Test.nil{}, c, d, 0n, room, env, k, m, ls, h, e, fs, at, h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h), Nt.Wd.nil{}, {==}, i2)
    case Inr{Tuple{+u, g}}:
      %Equal.sym(Maybe<&2, Fl.Val>, s, Some{Fl.Val.u32{u}}, g) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.found(_, c, d, e, fs), Nt.Ins.run(n, Rest(Nt.Test.nil{}, c, d, env, k, m), Nt.Wds.snoc(ls, Ts.Size.wd(_)), Ss.Here.state(h), Ss.Fix.fs(x)))
      then.some(x, n, Nt.Test.nil{}, c, d, 0n, room, env, k, m, ls, h, e, fs, at, Fl.Val.u32{u}, h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h), Ts.Wu(u), Sp.flat.holds(Fl.Val.u32{u}, h, {==}), Sp.flat.good(Fl.Val.u32{u}, {==}), wu.not_nil(u), i1)

def size.some(s: Maybe<&2, Fl.Val>, q: Tv.Sized(s)) -> {Nt.Test.run(Nt.Test.none{}, Ts.Size.wd(s), Ts.Size.wd(s)) == Some{False{}} : Maybe<&2, Bool>}:
  match q:
    case Inl{g}:
      %Equal.sym(Maybe<&2, Fl.Val>, s, None{}, g) : {Nt.Test.run(Nt.Test.none{}, Ts.Size.wd(_), Ts.Size.wd(_)) == Some{False{}} : Maybe<&2, Bool>}
      {==}
    case Inr{Tuple{+u, g}}:
      %Equal.sym(Maybe<&2, Fl.Val>, s, Some{Fl.Val.u32{u}}, g) : {Nt.Test.run(Nt.Test.none{}, Ts.Size.wd(_), Ts.Size.wd(_)) == Some{False{}} : Maybe<&2, Bool>}
      wu.not_none(u)

def One() -> Nt.Wd:
  Ts.Wu(1)

def Count(+e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.count{}, e, Sl.Exp.any()}

def Args(+e: Nt.Exp) -> List<&2, Nt.Exp>:
  [e, Nt.Exp.imm{One()}]

def args(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(Ss.Here.state(h), Args(e), ls) == Some{[w, One()]} : Maybe<&2, List<&2, Nt.Wd>>}:
  Sc.exps.con(h, e, [Nt.Exp.imm{One()}], ls, w, [One()], g, Sc.exps.one(h, Nt.Exp.imm{One()}, ls, One(), Se.exp.imm(h, One(), ls)))

def count.exp(h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +p: Nat, +s: Nat, +k: Nat, +u: Bool, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.arr{p, s, k, u}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Count(e), ls) == Some{Tn.Wn(W.Size(k))} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{Nt.Wd.arr{p, s, k, u}}, g) : {Nt.Exp.op.run(Nt.Op.count{}, _, Some{Nt.Wd.none{}}) == Some{Tn.Wn(W.Size(k))} : Maybe<&2, Nt.Wd>}
      Tv.count(p, s, k, u, Nt.Wd.none{})

def Ends.at(+x: Ss.Fix, +n: Nat, +t: Fl.Step, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, i, ls, Ss.Here.state(h), Ss.Fix.fs(x)))

def size.has(+x: Ss.Fix, +n: Nat, +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +v: Fl.Val, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, f: Tv.Flat(x, h, v, w), o: Ends.at(x, n, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h)) -> Ends.at(x, n, t, Sl.Size.ins(e, i), ls, h):
  match f:
    case Tuple{+ds, Tuple{_, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+tr, op}}}}}}}}}}:
      +g2 = {(%ew : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g) : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.arr{p, s, k, u}} : Maybe<&2, Nt.Wd>}}
      St.ends.same(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Sl.Size.ins(e, i), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, i, Nt.Wds.snoc(ls, Tn.Wn(W.Size(k))), Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.run.fix.has(n, Nt.Test.arr{}, e, Sl.Exp.any(), Count(e), Sl.Rt.tree.size(), Args(e), i, ls, Ss.Here.state(h), Ss.Fix.fs(x), Tn.Wn(W.Size(k)), Sn.test.one(h, Nt.Test.arr{}, e, ls, Nt.Wd.arr{p, s, k, u}, True{}, g2, {==}), count.exp(h, e, ls, p, s, k, u, g2)),
        (%Tv.size.flat(v, ds, p, s, k, sh, es, tr, op) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, i, Nt.Wds.snoc(ls, Ts.Size.wd(_)), Ss.Here.state(h), Ss.Fix.fs(x))); o))

def size.said(+p: Nat, +x: Ss.Fix, +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +v: Fl.Val, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +no: Tv.Deep(w), o: Ends.at(x, 1n+p, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h),
  r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss.Helper.run(x, p, Sl.Rt.tree.size(), [w, One()], h)), {Ss.Helper.run(x, p, Sl.Rt.tree.size(), [w, One()], h) == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res})) -> Ends.at(x, 1n+p, t, Sl.Size.ins(e, i), ls, h):
  match r:
    case Inl{Tuple{b, l}}:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, t, Nt.Ins.run(1n+p, Sl.Size.ins(e, i), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.run.fix.call(p, Nt.Test.arr{}, e, Sl.Exp.any(), Count(e), Sl.Rt.tree.size(), Args(e), i, ls, Ss.Here.state(h), Ss.Fix.fs(x), [w, One()], Nt.Res.more{}, Sn.test.one(h, Nt.Test.arr{}, e, ls, w, False{}, g, no), args(h, e, ls, w, g), b), Sc.short.lt(x, p, l))
    case Inr{b}:
      +y = Ts.Size.wd(Fl.Val.size(v))
      St.ends.same(x, Sn.Code.steps(x), 1n, 1n+p, t, Nt.Ins.run(1n+p, Sl.Size.ins(e, i), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+p, i, Nt.Wds.snoc(ls, y), Ss.Here.state(h), Ss.Fix.fs(x)),
        Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Sl.Size.ins(e, i), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.need(Nt.Res.ret{y, Ss.Here.state(h)}, w => s2 => Nt.Ins.run(1n+p, i, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x))), Nt.Ins.run(1n+p, i, Nt.Wds.snoc(ls, y), Ss.Here.state(h), Ss.Fix.fs(x)),
          Sr.run.fix.call(p, Nt.Test.arr{}, e, Sl.Exp.any(), Count(e), Sl.Rt.tree.size(), Args(e), i, ls, Ss.Here.state(h), Ss.Fix.fs(x), [w, One()], Nt.Res.ret{y, Ss.Here.state(h)}, Sn.test.one(h, Nt.Test.arr{}, e, ls, w, False{}, g, no), args(h, e, ls, w, g), b),
          Sr.need.some(y, Ss.Here.state(h), w => s2 => Nt.Ins.run(1n+p, i, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)), size.some(Fl.Val.size(v), Tv.sized(v)))), o)

def size.call(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +w: Nt.Wd, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +no: Tv.Deep(w),
  o: Ends.at(x, n, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h)) -> Ends.at(x, n, t, Sl.Size.ins(e, i), ls, h):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, t, Nt.Ins.run(0n, Sl.Size.ins(e, i), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.res.fix(Nt.State.test(Ss.Here.state(h), Nt.Test.arr{}, e, Sl.Exp.any(), ls), False{}, Nt.State.exp(Ss.Here.state(h), Count(e), ls), w => Nt.Ins.run(0n, i, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), u => Nt.Res.more{}, Sn.test.one(h, Nt.Test.arr{}, e, ls, w, False{}, g, no)), {==})
    case 1n+(+p):
      size.said(p, x, t, e, i, ls, h, w, v, g, no, o, Ts.size(x, fine, h, live, v, term, good, w, holds, p))

def size.any(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +w: Nt.Wd, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: Tv.View(x, h, v, w),
  o: Ends.at(x, n, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h)) -> Ends.at(x, n, t, Sl.Size.ins(e, i), ls, h):
  match q:
    case Inl{no}:
      size.call(n, x, fine, t, e, i, ls, h, live, w, v, term, good, holds, g, no, o)
    case Inr{f}:
      size.has(x, n, t, e, i, ls, h, w, v, g, f, o)

def len.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ends.at(x, n, Fl.Step.found(Fl.Val.size(v), c, d, e, fs), Sl.Size.ins(Sl.Atom.exp(env, b), Rest(Nt.Test.nil{}, c, d, env, k, m)), ls, h):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a))}
      +live = Sa.at.live(x, room, env, k, m, ls, h, e, fs, at)
      size.any(x, fine, n, Fl.Step.found(Fl.Val.size(v), c, d, e, fs), Sl.Atom.exp(env, b), Rest(Nt.Test.nil{}, c, d, env, k, m), ls, h, live, Sv.Val.word(v, a), v, term, good, holds, g, Tv.view(x, h, live, v, term, good, Sv.Val.word(v, a), holds),
        len.then(Fl.Val.size(v), Tv.sized(v), x, n, c, d, room, env, k, m, ls, h, e, fs, at, i1, i2))

def sim.len(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.len{b, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.len{b, c, d}, e, fs} : Fl.State}
      St.ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), Sl.Code.gen(d, env, k, 1n+m), ch => cm => Sl.Size.ins(Sl.Atom.exp(env, b), Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{m}, Sl.Exp.any(), cm, ch}), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, b, fits, s, v => Fl.Step.found(Fl.Val.size(v), c, d, e, fs), Nt.Ins.run(n, Sl.Size.ins(Sl.Atom.exp(env, b), Rest(Nt.Test.nil{}, c, d, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.found(Fl.Val.size(v), c, d, e, fs), {==}, {==}),
          +v => +a => ev => term => given => len.given(x, fine, n, b, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, given, i1, i2)))

# A call that finds
# -----------------

# what the function u gives for the words ws, and then the codes c and d
def call.finds(v: Maybe<&2, Fl.Val>, +x: Ss.Fix, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +a: Nat, +room: Nat, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)),
  ex: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, r: Ts.Finds(x, a, h, v, Ss.Helper.run(x, p, u, ws, h)),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) -> Ends.at(x, 1n+p, Fl.Step.found(v, c, d, e, fs), Nt.Ins.call{u, es, Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  match v r:
    case Some{+v0} Tuple{Tuple{+term, good}, Tuple{+w, Tuple{+i, Tuple{g, Tuple{live, Tuple{after, holds0}}}}}}:
      +holds = {holds0 : Ss.Here.holds(i, Re.Tree.of(v0), w)}
      Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, v0), fs}}, u, es, Rest(Nt.Test.none{}, c, d, env, k, m), ls, h, Ss.Fix.fs(x), ws, w, i, ex, g,
        then.some(x, 1n+p, Nt.Test.none{}, c, d, a, room, env, k, m, ls, h, e, fs, at, v0, i, live, after, w, holds, good, Tr.not.none(w, Sk2.some.word(v0, w, i, term, holds)), i1))
    case None{} Tuple{+i, Tuple{g, Tuple{live, after}}}:
      Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{d, e, fs}}, u, es, Rest(Nt.Test.none{}, c, d, env, k, m), ls, h, Ss.Fix.fs(x), ws, Nt.Wd.none{}, i, ex, g,
        then.none(x, 1n+p, Nt.Test.none{}, c, d, a, room, env, k, m, ls, h, e, fs, at, i, live, after, Nt.Wd.none{}, {==}, i2))

def call.more(+x: Ss.Fix, +t: Fl.Step, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Ss.Helper.steps(x), p, Ss.Helper.run(x, p, u, ws, h))) -> Ends.at(x, 1n+p, t, Nt.Ins.call{u, es, d}, ls, h):
  (r, l) = g
  Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.call(p, u, es, d, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, Nt.Res.more{}, a, r), Sc.short.lt(x, p, l))

def alt.go(-a: Data, -b: Data, -g: Data, q: Gc.Alt(a, b), f1: a -> g, f2: b -> g) -> g:
  match q:
    case Inl{y}:
      f1(y)
    case Inr{z}:
      f2(z)

def call.any(n: Nat, +v: Maybe<&2, Fl.Val>, +x: Ss.Fix, +u: Nat, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +a: Nat, +room: Nat, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)),
  +ex: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, r: @+p: Nat -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss.Helper.run(x, p, u, ws, h)), Ts.Finds(x, a, h, v, Ss.Helper.run(x, p, u, ws, h))),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ends.at(x, n, Fl.Step.found(v, c, d, e, fs), Nt.Ins.call{u, es, Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.found(v, c, d, e, fs), Nt.Ins.run(0n, Nt.Ins.call{u, es, Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==})
    case 1n+(+p):
      alt.go(Ss.Ends.more(Ss.Helper.steps(x), p, Ss.Helper.run(x, p, u, ws, h)), Ts.Finds(x, a, h, v, Ss.Helper.run(x, p, u, ws, h)), Ends.at(x, 1n+p, Fl.Step.found(v, c, d, e, fs), Nt.Ins.call{u, es, Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h), r(p),
        more => call.more(x, Fl.Step.found(v, c, d, e, fs), p, u, es, Rest(Nt.Test.none{}, c, d, env, k, m), ls, h, ws, ex, more),
        f => call.finds(v, x, p, u, es, ws, a, room, c, d, env, k, m, ls, h, e, fs, at, ex, f, i1, i2))

# Two numbers
# -----------

def Both(+y: Fl.Val, +z: Fl.Val) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And({y == Fl.Val.u32{a} : Fl.Val}, {z == Fl.Val.u32{b} : Fl.Val})))

def Nums(+y: Fl.Val, +z: Fl.Val, -f: Nat -> Nat -> Maybe<&2, Fl.Val>) -> Data:
  Gc.Alt({Fl.Val.two_u32(y, z, f) == None{} : Maybe<&2, Maybe<&2, Fl.Val>>}, Both(y, z))

def nums.right(z: Fl.Val, +a: U32, -f: Nat -> Nat -> Maybe<&2, Fl.Val>) -> Nums(Fl.Val.u32{a}, z, f):
  match z:
    case Fl.Val.lab{+k1}:
      Inl{{==}}
    case Fl.Val.rfl{}:
      Inl{{==}}
    case Fl.Val.opq{}:
      Inl{{==}}
    case Fl.Val.tup{+q1, +a1, +b1}:
      Inl{{==}}
    case Fl.Val.ctor{+k1, +vs1}:
      Inl{{==}}
    case Fl.Val.nat{+n1}:
      Inl{{==}}
    case Fl.Val.u32{+u1}:
      Inr{(a, (u1, ({==}, {==})))}
    case Fl.Val.word{+n1, +w1}:
      Inl{{==}}
    case Fl.Val.odd{+k1}:
      Inl{{==}}
    case Fl.Val.fun{+f1, +vs1}:
      Inl{{==}}
    case Fl.Val.exp{+f1, +vs1}:
      Inl{{==}}
    case Fl.Val.nil{}:
      Inl{{==}}
    case Fl.Val.con{+a1, +b1}:
      Inl{{==}}

def nums(y: Fl.Val, +z: Fl.Val, -f: Nat -> Nat -> Maybe<&2, Fl.Val>) -> Nums(y, z, f):
  match y:
    case Fl.Val.lab{+k1}:
      Inl{{==}}
    case Fl.Val.rfl{}:
      Inl{{==}}
    case Fl.Val.opq{}:
      Inl{{==}}
    case Fl.Val.tup{+q1, +a1, +b1}:
      Inl{{==}}
    case Fl.Val.ctor{+k1, +vs1}:
      Inl{{==}}
    case Fl.Val.nat{+n1}:
      Inl{{==}}
    case Fl.Val.u32{+u1}:
      nums.right(z, u1, f)
    case Fl.Val.word{+n1, +w1}:
      Inl{{==}}
    case Fl.Val.odd{+k1}:
      Inl{{==}}
    case Fl.Val.fun{+f1, +vs1}:
      Inl{{==}}
    case Fl.Val.exp{+f1, +vs1}:
      Inl{{==}}
    case Fl.Val.nil{}:
      Inl{{==}}
    case Fl.Val.con{+a1, +b1}:
      Inl{{==}}

def num.exp(+env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +b: Fl.Atom, +y: Fl.Val, +a: U32, +ey: {y == Fl.Val.u32{a} : Fl.Val}, +j: Sv.Ad, g: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, y, j)) -> {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>}:
  match g:
    case Tuple{_, Tuple{g1, _}}:
      %Wx.u32.word(a, j) : {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{_} : Maybe<&2, Nt.Wd>}
      (%ey : {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{Sv.Val.word(_, j)} : Maybe<&2, Nt.Wd>}; g1)

def two.step.eq(+y: Fl.Val, +z: Fl.Val, +a: U32, +b: U32, +ey: {y == Fl.Val.u32{a} : Fl.Val}, +ez: {z == Fl.Val.u32{b} : Fl.Val}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>) -> {Fl.Val.two_u32(y, z, f) == Some{f(U32.to_nat(a), U32.to_nat(b))} : Maybe<&2, Maybe<&2, Fl.Val>>}:
  %Equal.sym(Fl.Val, y, Fl.Val.u32{a}, ey) : {Fl.Val.two_u32(_, z, f) == Some{f(U32.to_nat(a), U32.to_nat(b))} : Maybe<&2, Maybe<&2, Fl.Val>>}
  %Equal.sym(Fl.Val, z, Fl.Val.u32{b}, ez) : {Fl.Val.two_u32(Fl.Val.u32{a}, _, f) == Some{f(U32.to_nat(a), U32.to_nat(b))} : Maybe<&2, Maybe<&2, Fl.Val>>}
  {==}

def two.both(+x: Ss.Fix, +n: Nat, +an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +y: Fl.Val, +z: Fl.Val, +j1: Sv.Ad, +j2: Sv.Ad, g1: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, an, y, j1), g2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, ai, z, j2), q: Nums(y, z, f), go: @+a: U32 -> @+b: U32 -> {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, an), ls) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>} -> {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, ai), ls) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(x, n, Fl.Step.found(f(U32.to_nat(a), U32.to_nat(b)), c, d, e, fs), i, ls, h)) ->
  Ends.at(x, n, Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, e, fs), i, ls, h):
  match q:
    case Inl{no}:
      %Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, Fl.Val.two_u32(y, z, f), None{}, no) : Ends.at(x, n, Fl.Step.array(_, c, d, e, fs), i, ls, h)
      Inl{(0n, {==})}
    case Inr{Tuple{+a, Tuple{+b, Tuple{+ey, +ez}}}}:
      %Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, Fl.Val.two_u32(y, z, f), Some{f(U32.to_nat(a), U32.to_nat(b))}, two.step.eq(y, z, a, b, ey, ez, f)) : Ends.at(x, n, Fl.Step.array(_, c, d, e, fs), i, ls, h)
      go(a)(b)(num.exp(env, k, m, ls, h, e, fs, an, y, a, ey, j1, g1))(num.exp(env, k, m, ls, h, e, fs, ai, z, b, ez, j2, g2))

def two.nums(my: Maybe<&2, Fl.Val>, mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ey: {Fl.Atom.val(e, an) == my : Maybe<&2, Fl.Val>}, +ez: {Fl.Atom.val(e, ai) == mz : Maybe<&2, Fl.Val>}, go: @+a: U32 -> @+b: U32 -> {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, an), ls) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>} -> {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, ai), ls) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(x, n, Fl.Step.found(f(U32.to_nat(a), U32.to_nat(b)), c, d, e, fs), i, ls, h)) ->
  Ends.at(x, n, Fl.Step.with2(my, mz, y => z => Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, e, fs)), i, ls, h):
  match my mz:
    case Some{+y} Some{+z}:
      St.given.use(Sp.Pt{env, k, m, ls, h, e, fs}, an, y, Ends.at(x, n, Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, e, fs), i, ls, h), St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, an, y, Sn.atom.word(an, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, fn, y, ey)), +j1 => g1 =>
        St.given.use(Sp.Pt{env, k, m, ls, h, e, fs}, ai, z, Ends.at(x, n, Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, e, fs), i, ls, h), St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, ai, z, Sn.atom.word(ai, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, fi, z, ez)), +j2 => g2 =>
          two.both(x, n, an, ai, c, d, i, env, k, m, ls, h, e, fs, f, y, z, j1, j2, g1, g2, nums(y, z, f), go)))
    case Some{_} None{}:
      Inl{(0n, {==})}
    case None{} _:
      Inl{(0n, {==})}

# A size that is no value
# -----------------------

def look.far(a: Fl.Atom, +env: Sl.Env, +b: Fl.Atom, +i: Fl.Atom, +c: Nt.Ins, e: {Fl.Atom.is_nil(a) == False{} : Bool}) -> {Sl.Look.call(a, env, b, i, c) == Nt.Ins.call{Sl.Rt.tree.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, a), Sl.Atom.exp(env, i)], c} : Nt.Ins}:
  match a:
    case Fl.Atom.loc{+j}:
      {==}
    case Fl.Atom.imm{v}:
      match v:
        case Fl.Val.lab{+k1}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{+q1, +a1, +b1}:
          {==}
        case Fl.Val.ctor{+k1, +vs1}:
          {==}
        case Fl.Val.nat{+n1}:
          {==}
        case Fl.Val.u32{+u1}:
          {==}
        case Fl.Val.word{+n1, +w1}:
          {==}
        case Fl.Val.odd{+k1}:
          {==}
        case Fl.Val.fun{+f1, +vs1}:
          {==}
        case Fl.Val.exp{+f1, +vs1}:
          {==}
        case Fl.Val.nil{}:
          K.ft({Sl.Look.call(Fl.Atom.imm{Fl.Val.nil{}}, env, b, i, c) == Nt.Ins.call{Sl.Rt.tree.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, Fl.Atom.imm{Fl.Val.nil{}}), Sl.Atom.exp(env, i)], c} : Nt.Ins}, e)
        case Fl.Val.con{+a1, +b1}:
          {==}

def write.far(a: Fl.Atom, +env: Sl.Env, +b: Fl.Atom, +i: Fl.Atom, +x: Fl.Atom, +c: Nt.Ins, e: {Fl.Atom.is_nil(a) == False{} : Bool}) -> {Sl.Write.call(a, env, b, i, x, c) == Nt.Ins.call{Sl.Rt.tree.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, a), Sl.Atom.exp(env, x), Sl.Atom.exp(env, i)], c} : Nt.Ins}:
  match a:
    case Fl.Atom.loc{+j}:
      {==}
    case Fl.Atom.imm{v}:
      match v:
        case Fl.Val.lab{+k1}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{+q1, +a1, +b1}:
          {==}
        case Fl.Val.ctor{+k1, +vs1}:
          {==}
        case Fl.Val.nat{+n1}:
          {==}
        case Fl.Val.u32{+u1}:
          {==}
        case Fl.Val.word{+n1, +w1}:
          {==}
        case Fl.Val.odd{+k1}:
          {==}
        case Fl.Val.fun{+f1, +vs1}:
          {==}
        case Fl.Val.exp{+f1, +vs1}:
          {==}
        case Fl.Val.nil{}:
          K.ft({Sl.Write.call(Fl.Atom.imm{Fl.Val.nil{}}, env, b, i, x, c) == Nt.Ins.call{Sl.Rt.tree.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, Fl.Atom.imm{Fl.Val.nil{}}), Sl.Atom.exp(env, x), Sl.Atom.exp(env, i)], c} : Nt.Ins}, e)
        case Fl.Val.con{+a1, +b1}:
          {==}

def Alone(+s: Fl.Val, +v: Fl.Val, +z: Fl.Val, -f: Nat -> Nat -> Maybe<&2, Fl.Val>) -> Data:
  Gc.Alt({Fl.Val.near(Some{s}, v, z, f) == None{} : Maybe<&2, Maybe<&2, Fl.Val>>}, Hp.Ex(U32, b => {z == Fl.Val.u32{b} : Fl.Val}))

def one.num(z: Fl.Val, +s: Fl.Val, +v: Fl.Val, -f: Nat -> Nat -> Maybe<&2, Fl.Val>) -> Alone(s, v, z, f):
  match z:
    case Fl.Val.lab{+k1}:
      Inl{{==}}
    case Fl.Val.rfl{}:
      Inl{{==}}
    case Fl.Val.opq{}:
      Inl{{==}}
    case Fl.Val.tup{+q1, +a1, +b1}:
      Inl{{==}}
    case Fl.Val.ctor{+k1, +vs1}:
      Inl{{==}}
    case Fl.Val.nat{+n1}:
      Inl{{==}}
    case Fl.Val.u32{+u1}:
      Inr{(u1, {==})}
    case Fl.Val.word{+n1, +w1}:
      Inl{{==}}
    case Fl.Val.odd{+k1}:
      Inl{{==}}
    case Fl.Val.fun{+f1, +vs1}:
      Inl{{==}}
    case Fl.Val.exp{+f1, +vs1}:
      Inl{{==}}
    case Fl.Val.nil{}:
      Inl{{==}}
    case Fl.Val.con{+a1, +b1}:
      Inl{{==}}

def given.exp(-env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, -b: Fl.Atom, -v: Fl.Val, -a: Sv.Ad, -g: Data, given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), go: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>} -> g) -> g:
  match given:
    case Tuple{_, Tuple{x, _}}:
      go(x)

def one.both(+x: Ss.Fix, +n: Nat, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +z: Fl.Val, +j: Sv.Ad, ev: {Fl.Atom.val(e, ai) == Some{z} : Maybe<&2, Fl.Val>}, g: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, ai, z, j), q: Alone(s, v, z, f),
  go: @+b: U32 -> {Fl.Atom.val(e, ai) == Some{Fl.Val.u32{b}} : Maybe<&2, Fl.Val>} -> {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, ai), ls) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(x, n, Fl.Step.found(Fl.Val.wrap(Fl.Val.size(v), v, b, f), c, d, e, fs), i, ls, h)) -> Ends.at(x, n, Fl.Step.array(Fl.Val.index(True{}, v, Fl.Val.nil{}, z, f), c, d, e, fs), i, ls, h):
  match q:
    case Inl{no}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{s}, es) : Ends.at(x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, e, fs), i, ls, h)
      %Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, Fl.Val.near(Some{s}, v, z, f), None{}, no) : Ends.at(x, n, Fl.Step.array(_, c, d, e, fs), i, ls, h)
      Inl{(0n, {==})}
    case Inr{Tuple{+b, ez0}}:
      +ez = {ez0 : {z == Fl.Val.u32{b} : Fl.Val}}
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{s}, es) : Ends.at(x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, e, fs), i, ls, h)
      +gz = {num.exp(env, k, m, ls, h, e, fs, ai, z, b, ez, j, g) : {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, ai), ls) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>}}
      %Equal.sym(Fl.Val, z, Fl.Val.u32{b}, ez) : Ends.at(x, n, Fl.Step.array(Fl.Val.near(Some{s}, v, _, f), c, d, e, fs), i, ls, h)
      %es : Ends.at(x, n, Fl.Step.found(Fl.Val.wrap(_, v, b, f), c, d, e, fs), i, ls, h)
      go(b)((%ez : {Fl.Atom.val(e, ai) == Some{_} : Maybe<&2, Fl.Val>}; ev))(gz)

def one.nums(mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ez: {Fl.Atom.val(e, ai) == mz : Maybe<&2, Fl.Val>},
  go: @+b: U32 -> {Fl.Atom.val(e, ai) == Some{Fl.Val.u32{b}} : Maybe<&2, Fl.Val>} -> {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, ai), ls) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(x, n, Fl.Step.found(Fl.Val.wrap(Fl.Val.size(v), v, b, f), c, d, e, fs), i, ls, h)) ->
  Ends.at(x, n, Fl.Step.with2(Some{Fl.Val.nil{}}, mz, y => z => Fl.Step.array(Fl.Val.index(True{}, v, y, z, f), c, d, e, fs)), i, ls, h):
  match mz:
    case Some{+z}:
      St.given.use(Sp.Pt{env, k, m, ls, h, e, fs}, ai, z, Ends.at(x, n, Fl.Step.array(Fl.Val.index(True{}, v, Fl.Val.nil{}, z, f), c, d, e, fs), i, ls, h), St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, ai, z, Sn.atom.word(ai, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, fi, z, ez)), +j => g =>
        one.both(x, n, ai, c, d, i, env, k, m, ls, h, e, fs, v, s, es, f, z, j, ez, g, one.num(z, s, v, f), go))
    case None{}:
      Inl{(0n, {==})}

# no array: any index gives no element
def one.none(mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ez: {Fl.Atom.val(e, ai) == mz : Maybe<&2, Fl.Val>},
  go: @+w: Nt.Wd -> {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, ai), ls) == Some{w} : Maybe<&2, Nt.Wd>} -> Ends.at(x, n, Fl.Step.found(None{}, c, d, e, fs), i, ls, h)) ->
  Ends.at(x, n, Fl.Step.with2(Some{Fl.Val.nil{}}, mz, y => z => Fl.Step.array(Fl.Val.index(True{}, v, y, z, f), c, d, e, fs)), i, ls, h):
  match mz:
    case Some{+z}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no) : Ends.at(x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, e, fs), i, ls, h)
      St.given.use(Sp.Pt{env, k, m, ls, h, e, fs}, ai, z, Ends.at(x, n, Fl.Step.found(None{}, c, d, e, fs), i, ls, h), St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, ai, z, Sn.atom.word(ai, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, fi, z, ez)), +j => g =>
        given.exp(env, k, m, ls, h, e, fs, ai, z, j, Ends.at(x, n, Fl.Step.found(None{}, c, d, e, fs), i, ls, h), g, go(Sv.Val.word(z, j))))
    case None{}:
      Inl{(0n, {==})}

# An element
# ----------

def Look.step(+an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val) -> Fl.Step:
  Fl.Step.with2(Fl.Atom.val(e, an), Fl.Atom.val(e, ai), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(an), v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), c, d, e, fs))

# the size is a value
def look.sized(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Fl.Step.with2(Fl.Atom.val(e, an), Fl.Atom.val(e, ai), y => z => Fl.Step.array(Fl.Val.two_u32(y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), c, d, e, fs)), Nt.Ins.call{Sl.Rt.tree.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, an), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a))}
      +w = Sv.Val.word(v, a)
      two.nums(Fl.Atom.val(e, an), Fl.Atom.val(e, ai), x, fine, n, an, ai, fn, fi, c, d, Nt.Ins.call{Sl.Rt.tree.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, an), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at, n0 => i0 => Fl.Val.look(v, n0, i0), {==}, {==},
        +y => +z => gy => gz => call.any(n, Fl.Val.look(v, U32.to_nat(y), U32.to_nat(z)), x, Sl.Rt.tree.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, an), Sl.Atom.exp(env, ai)], [w, Ts.Wu(y), Ts.Wu(z)], Sl.Row.most(), room, c, d, env, k, m, ls, h, e, fs, at,
          Sc.exps.con(h, Sl.Atom.exp(env, b), [Sl.Atom.exp(env, an), Sl.Atom.exp(env, ai)], ls, w, [Ts.Wu(y), Ts.Wu(z)], g, Sc.exps.con(h, Sl.Atom.exp(env, an), [Sl.Atom.exp(env, ai)], ls, Ts.Wu(y), [Ts.Wu(z)], gy, Sc.exps.one(h, Sl.Atom.exp(env, ai), ls, Ts.Wu(z), gz))),
          +p => Ts.look(x, fine, h, Sa.at.live(x, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at), Sa.at.room(x, Sl.Row.most(), room, env, k, m, ls, h, e, fs, at, {==}), v, term, good, y, z, w, holds, p), i1, i2))

# the index goes to the size
def look.none(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Look.step(Sl.Atom.nil(), ai, c, d, e, fs, v), Nt.Ins.call{Sl.Rt.near.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a))}
      +w = Sv.Val.word(v, a)
      one.none(Fl.Atom.val(e, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at, v, no, n0 => i0 => Fl.Val.look(v, n0, i0), {==},
        +z => gz => call.any(n, None{}, x, Sl.Rt.near.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai)], [w, z], Sl.Row.most(), room, c, d, env, k, m, ls, h, e, fs, at,
          Sc.exps.con(h, Sl.Atom.exp(env, b), [Sl.Atom.exp(env, ai)], ls, w, [z], g, Sc.exps.one(h, Sl.Atom.exp(env, ai), ls, z, gz)),
          +p => Ts.near_none(x, fine, h, Sa.at.live(x, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at), v, term, good, no, w, holds, z, p), i1, i2))

def look.some(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Look.step(Sl.Atom.nil(), ai, c, d, e, fs, v), Nt.Ins.call{Sl.Rt.near.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a))}
      +w = Sv.Val.word(v, a)
      one.nums(Fl.Atom.val(e, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at, v, s, es, n0 => i0 => Fl.Val.look(v, n0, i0), {==},
        +z => ez => gz => call.any(n, Fl.Val.wrap(Fl.Val.size(v), v, z, n0 => i0 => Fl.Val.look(v, n0, i0)), x, Sl.Rt.near.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai)], [w, Ts.Wu(z)], Sl.Row.most(), room, c, d, env, k, m, ls, h, e, fs, at,
          Sc.exps.con(h, Sl.Atom.exp(env, b), [Sl.Atom.exp(env, ai)], ls, w, [Ts.Wu(z)], g, Sc.exps.one(h, Sl.Atom.exp(env, ai), ls, Ts.Wu(z), gz)),
          +p => Ts.near(x, fine, h, Sa.at.live(x, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at), Sa.at.room(x, Sl.Row.most(), room, env, k, m, ls, h, e, fs, at, {==}), v, term, good, z, w, holds, p), i1, i2))

def look.size(mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, ez: {Fl.Val.size(v) == mz : Maybe<&2, Fl.Val>}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Look.step(Sl.Atom.nil(), ai, c, d, e, fs, v), Nt.Ins.call{Sl.Rt.near.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  match mz:
    case None{}:
      look.none(x, fine, n, b, ai, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, ez, a, term, given, i1, i2)
    case Some{+s}:
      look.some(x, fine, n, b, ai, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, s, ez, a, term, given, i1, i2)

def look.near(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Look.step(Sl.Atom.nil(), ai, c, d, e, fs, v), Nt.Ins.call{Sl.Rt.near.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  look.size(Fl.Val.size(v), x, fine, n, b, ai, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, {==}, a, term, given, i1, i2)

def look.case(near: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q), +en: {Fl.Atom.is_nil(an) == near : Bool}) ->
  Ends.at(x, n, Look.step(an, ai, c, d, e, fs, v), Sl.Look.call(an, env, b, ai, Rest(Nt.Test.none{}, c, d, env, k, m)), ls, h):
  match near:
    case True{}:
      %Equal.sym(Fl.Atom, an, Sl.Atom.nil(), Je.nil.is(an, en)) : Ends.at(x, n, Look.step(_, ai, c, d, e, fs, v), Sl.Look.call(_, env, b, ai, Rest(Nt.Test.none{}, c, d, env, k, m)), ls, h)
      look.near(x, fine, n, b, ai, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, given, i1, i2)
    case False{}:
      %Equal.sym(Nt.Ins, Sl.Look.call(an, env, b, ai, Rest(Nt.Test.none{}, c, d, env, k, m)), Nt.Ins.call{Sl.Rt.tree.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, an), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, look.far(an, env, b, ai, Rest(Nt.Test.none{}, c, d, env, k, m), en)) : Ends.at(x, n, Look.step(an, ai, c, d, e, fs, v), _, ls, h)
      %Equal.sym(Bool, Fl.Atom.is_nil(an), False{}, en) : Ends.at(x, n, Fl.Step.with2(Fl.Atom.val(e, an), Fl.Atom.val(e, ai), y => z => Fl.Step.array(Fl.Val.index(_, v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), c, d, e, fs)), Nt.Ins.call{Sl.Rt.tree.at(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, an), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h)
      look.sized(x, fine, n, b, an, ai, fn, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, given, i1, i2)

def look.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Look.step(an, ai, c, d, e, fs, v), Sl.Look.call(an, env, b, ai, Rest(Nt.Test.none{}, c, d, env, k, m)), ls, h):
  look.case(Fl.Atom.is_nil(an), x, fine, n, b, an, ai, fn, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, given, i1, i2, {==})

def sim.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Sl.Row.most(), room)), +fits: Ss.T(Fl.Atom.fits(b)), +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.at{b, an, ai, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.at{b, an, ai, c, d}, e, fs} : Fl.State}
      +g1 = Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)
      +g2 = Sl.Code.gen(d, env, k, 1n+m)
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Gen.or(g1, g2, ch => cm => Sl.Look.call(an, env, b, ai, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), cm, ch})), Sl.Row.most(), i => i, ls, Ss.Here.state(h), Ss.Fix.fs(x),
      St.ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g1, g2, ch => cm => Sl.Look.call(an, env, b, ai, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), cm, ch}), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room), at, b, fits, s, v => Look.step(an, ai, c, d, e, fs, v), Nt.Ins.run(n, Sl.Look.call(an, env, b, ai, Rest(Nt.Test.none{}, c, d, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Look.step(an, ai, c, d, e, fs, v), {==}, {==}),
          +v => +a => ev => term => given => look.given(x, fine, n, b, an, ai, fn, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, given, i1, i2))))

# An array with another element
# -----------------------------

def Write.step(+an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +y0: Fl.Val) -> Fl.Step:
  Fl.Step.with2(Fl.Atom.val(e, an), Fl.Atom.val(e, ai), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(an), v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, y0)), c, d, e, fs))

# the size is a value
def or.no(b: Bool, h: Ss.T(b || False{})) -> Ss.T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def write.sized(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(False{}, v, Fl.Atom.val(e, ai)))), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, bx, v2, a2),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Fl.Step.with2(Fl.Atom.val(e, an), Fl.Atom.val(e, ai), y => z => Fl.Step.array(Fl.Val.two_u32(y, z, n0 => i0 => Fl.Val.write(v, n0, i0, v2)), c, d, e, fs)), Nt.Ins.call{Sl.Rt.tree.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, an), Sl.Atom.exp(env, bx), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  match given given2:
    case Tuple{+good, Tuple{+g, holds0}} Tuple{+good2, Tuple{+gx, holds1}}:
      +holds = {holds0 : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a))}
      +holds2 = {holds1 : Ss.Here.holds(h, Re.Tree.of(v2), Sv.Val.word(v2, a2))}
      +w = Sv.Val.word(v, a)
      +w2 = Sv.Val.word(v2, a2)
      two.nums(Fl.Atom.val(e, an), Fl.Atom.val(e, ai), x, fine, n, an, ai, fn, fi, c, d, Nt.Ins.call{Sl.Rt.tree.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, an), Sl.Atom.exp(env, bx), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, Nat.add(Fl.Put.room(), room), env, k, m, ls, h, e, fs, at, n0 => i0 => Fl.Val.write(v, n0, i0, v2), {==}, {==},
        +y => +z => gy => gz => call.any(n, Fl.Val.write(v, U32.to_nat(y), U32.to_nat(z), v2), x, Sl.Rt.tree.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, an), Sl.Atom.exp(env, bx), Sl.Atom.exp(env, ai)], [w, Ts.Wu(y), w2, Ts.Wu(z)], Fl.Put.room(), room, c, d, env, k, m, ls, h, e, fs, at,
          Sc.exps.con(h, Sl.Atom.exp(env, b), [Sl.Atom.exp(env, an), Sl.Atom.exp(env, bx), Sl.Atom.exp(env, ai)], ls, w, [Ts.Wu(y), w2, Ts.Wu(z)], g, Sc.exps.con(h, Sl.Atom.exp(env, an), [Sl.Atom.exp(env, bx), Sl.Atom.exp(env, ai)], ls, Ts.Wu(y), [w2, Ts.Wu(z)], gy, Sc.exps.con(h, Sl.Atom.exp(env, bx), [Sl.Atom.exp(env, ai)], ls, w2, [Ts.Wu(z)], gx, Sc.exps.one(h, Sl.Atom.exp(env, ai), ls, Ts.Wu(z), gz)))),
          +p => Ts.write(x, fine, h, Sa.at.live(x, Nat.add(Fl.Put.room(), room), env, k, m, ls, h, e, fs, at), Sa.at.room(x, Fl.Put.room(), room, env, k, m, ls, h, e, fs, at, {==}), v, K.and.l(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(False{}, v, Fl.Atom.val(e, ai)), term), good, y, z, v2, or.no(Fl.Val.is_term(v2), K.and.r(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(False{}, v, Fl.Atom.val(e, ai)), term)), good2, w, holds, w2, holds2, p), i1, i2))

# the index goes to the size
def is.none(o: Maybe<&2, Fl.Val>) -> {Fl.Found.is_none(Some{o}) == Maybe.is_none(&2, Fl.Val, o) : Bool}:
  match o:
    case Some{_}:
      {==}
    case None{}:
      {==}

def skips.wrap(+y: Fl.Val, +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, +m: Maybe<&2, Fl.Val>, +b: U32, ez: {m == Some{Fl.Val.u32{b}} : Maybe<&2, Fl.Val>}, t: Ss.T(Fl.Val.is_term(y) || Fl.Val.skips(True{}, v, m))) -> Ss.T(Fl.Val.is_term(y) || Ts.Near.skips(v, b)):
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{s}, es) : Ss.T(Fl.Val.is_term(y) || Maybe.is_none(&2, Fl.Val, Fl.Val.wrap(_, v, b, n0 => i0 => Fl.Val.look(v, n0, i0))))
  %is.none(Fl.Val.wrap(Some{s}, v, b, n0 => i0 => Fl.Val.look(v, n0, i0))) : Ss.T(Fl.Val.is_term(y) || _)
  %es : Ss.T(Fl.Val.is_term(y) || Fl.Found.is_none(Fl.Val.near(_, v, Fl.Val.u32{b}, n0 => i0 => Fl.Val.look(v, n0, i0))))
  %ez : Ss.T(Fl.Val.is_term(y) || Fl.Val.skips(True{}, v, _))
  t

def write.none(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Fl.Atom.val(e, ai)))), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, bx, v2, a2),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Write.step(Sl.Atom.nil(), ai, c, d, e, fs, v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai), Sl.Atom.exp(env, bx)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  match given given2:
    case Tuple{+good, Tuple{+g, holds0}} Tuple{+good2, Tuple{+gx, holds1}}:
      +holds = {holds0 : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a))}
      +holds2 = {holds1 : Ss.Here.holds(h, Re.Tree.of(v2), Sv.Val.word(v2, a2))}
      +w = Sv.Val.word(v, a)
      +w2 = Sv.Val.word(v2, a2)
      one.none(Fl.Atom.val(e, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai), Sl.Atom.exp(env, bx)], Rest(Nt.Test.none{}, c, d, env, k, m)}, Nat.add(Fl.Put.room(), room), env, k, m, ls, h, e, fs, at, v, no, n0 => i0 => Fl.Val.write(v, n0, i0, v2), {==},
        +z => gz => call.any(n, None{}, x, Sl.Rt.near.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai), Sl.Atom.exp(env, bx)], [w, z, w2], Fl.Put.room(), room, c, d, env, k, m, ls, h, e, fs, at,
          Sc.exps.con(h, Sl.Atom.exp(env, b), [Sl.Atom.exp(env, ai), Sl.Atom.exp(env, bx)], ls, w, [z, w2], g, Sc.exps.con(h, Sl.Atom.exp(env, ai), [Sl.Atom.exp(env, bx)], ls, z, [w2], gz, Sc.exps.one(h, Sl.Atom.exp(env, bx), ls, w2, gx))),
          +p => Ts.near_put_none(x, fine, h, Sa.at.live(x, Nat.add(Fl.Put.room(), room), env, k, m, ls, h, e, fs, at), v, K.and.l(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Fl.Atom.val(e, ai)), term), good, no, w, holds, z, w2, p), i1, i2))

def write.some(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Fl.Atom.val(e, ai)))), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, bx, v2, a2),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Write.step(Sl.Atom.nil(), ai, c, d, e, fs, v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai), Sl.Atom.exp(env, bx)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  match given given2:
    case Tuple{+good, Tuple{+g, holds0}} Tuple{+good2, Tuple{+gx, holds1}}:
      +holds = {holds0 : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a))}
      +holds2 = {holds1 : Ss.Here.holds(h, Re.Tree.of(v2), Sv.Val.word(v2, a2))}
      +w = Sv.Val.word(v, a)
      +w2 = Sv.Val.word(v2, a2)
      one.nums(Fl.Atom.val(e, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai), Sl.Atom.exp(env, bx)], Rest(Nt.Test.none{}, c, d, env, k, m)}, Nat.add(Fl.Put.room(), room), env, k, m, ls, h, e, fs, at, v, s, es, n0 => i0 => Fl.Val.write(v, n0, i0, v2), {==},
        +z => ez => gz => call.any(n, Fl.Val.wrap(Fl.Val.size(v), v, z, n0 => i0 => Fl.Val.write(v, n0, i0, v2)), x, Sl.Rt.near.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai), Sl.Atom.exp(env, bx)], [w, Ts.Wu(z), w2], Fl.Put.room(), room, c, d, env, k, m, ls, h, e, fs, at,
          Sc.exps.con(h, Sl.Atom.exp(env, b), [Sl.Atom.exp(env, ai), Sl.Atom.exp(env, bx)], ls, w, [Ts.Wu(z), w2], g, Sc.exps.con(h, Sl.Atom.exp(env, ai), [Sl.Atom.exp(env, bx)], ls, Ts.Wu(z), [w2], gz, Sc.exps.one(h, Sl.Atom.exp(env, bx), ls, w2, gx))),
          +p => Ts.near_put(x, fine, h, Sa.at.live(x, Nat.add(Fl.Put.room(), room), env, k, m, ls, h, e, fs, at), Sa.at.room(x, Fl.Put.room(), room, env, k, m, ls, h, e, fs, at, {==}), v, K.and.l(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Fl.Atom.val(e, ai)), term), good, z, v2, skips.wrap(v2, v, s, es, Fl.Atom.val(e, ai), z, ez, K.and.r(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Fl.Atom.val(e, ai)), term)), good2, w, holds, w2, holds2, p), i1, i2))

def write.size(mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, ez: {Fl.Val.size(v) == mz : Maybe<&2, Fl.Val>}, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Fl.Atom.val(e, ai)))), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, bx, v2, a2),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Write.step(Sl.Atom.nil(), ai, c, d, e, fs, v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai), Sl.Atom.exp(env, bx)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  match mz:
    case None{}:
      write.none(x, fine, n, b, ai, bx, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, ez, v2, a, a2, term, given, given2, i1, i2)
    case Some{+s}:
      write.some(x, fine, n, b, ai, bx, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, s, ez, v2, a, a2, term, given, given2, i1, i2)

def write.near(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Fl.Atom.val(e, ai)))), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, bx, v2, a2),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Write.step(Sl.Atom.nil(), ai, c, d, e, fs, v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, ai), Sl.Atom.exp(env, bx)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h):
  write.size(Fl.Val.size(v), x, fine, n, b, ai, bx, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, {==}, v2, a, a2, term, given, given2, i1, i2)

def write.case(near: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(near, v, Fl.Atom.val(e, ai)))), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, bx, v2, a2),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q), +en: {Fl.Atom.is_nil(an) == near : Bool}) ->
  Ends.at(x, n, Write.step(an, ai, c, d, e, fs, v, v2), Sl.Write.call(an, env, b, ai, bx, Rest(Nt.Test.none{}, c, d, env, k, m)), ls, h):
  match near:
    case True{}:
      %Equal.sym(Fl.Atom, an, Sl.Atom.nil(), Je.nil.is(an, en)) : Ends.at(x, n, Write.step(_, ai, c, d, e, fs, v, v2), Sl.Write.call(_, env, b, ai, bx, Rest(Nt.Test.none{}, c, d, env, k, m)), ls, h)
      write.near(x, fine, n, b, ai, bx, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, v2, a, a2, term, given, given2, i1, i2)
    case False{}:
      %Equal.sym(Nt.Ins, Sl.Write.call(an, env, b, ai, bx, Rest(Nt.Test.none{}, c, d, env, k, m)), Nt.Ins.call{Sl.Rt.tree.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, an), Sl.Atom.exp(env, bx), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, write.far(an, env, b, ai, bx, Rest(Nt.Test.none{}, c, d, env, k, m), en)) : Ends.at(x, n, Write.step(an, ai, c, d, e, fs, v, v2), _, ls, h)
      %Equal.sym(Bool, Fl.Atom.is_nil(an), False{}, en) : Ends.at(x, n, Fl.Step.with2(Fl.Atom.val(e, an), Fl.Atom.val(e, ai), y => z => Fl.Step.array(Fl.Val.index(_, v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, v2)), c, d, e, fs)), Nt.Ins.call{Sl.Rt.tree.put(), [Sl.Atom.exp(env, b), Sl.Atom.exp(env, an), Sl.Atom.exp(env, bx), Sl.Atom.exp(env, ai)], Rest(Nt.Test.none{}, c, d, env, k, m)}, ls, h)
      write.sized(x, fine, n, b, an, ai, bx, fn, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, v2, a, a2, term, given, given2, i1, i2)

def write.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(Fl.Atom.is_nil(an), v, Fl.Atom.val(e, ai)))), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, bx, v2, a2),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.at(x, n, Write.step(an, ai, c, d, e, fs, v, v2), Sl.Write.call(an, env, b, ai, bx, Rest(Nt.Test.none{}, c, d, env, k, m)), ls, h):
  write.case(Fl.Atom.is_nil(an), x, fine, n, b, an, ai, bx, fn, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, v2, a, a2, term, given, given2, i1, i2, {==})

def sim.put(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Put.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +fx: Ss.T(Fl.Atom.fits(bx)),
  i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.put{b, an, ai, bx, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.put{b, an, ai, bx, c, d}, e, fs} : Fl.State}
      +g1 = Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)
      +g2 = Sl.Code.gen(d, env, k, 1n+m)
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Gen.or(g1, g2, ch => cm => Sl.Write.call(an, env, b, ai, bx, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), cm, ch})), Fl.Put.room(), i => i, ls, Ss.Here.state(h), Ss.Fix.fs(x),
      St.ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g1, g2, ch => cm => Sl.Write.call(an, env, b, ai, bx, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), cm, ch}), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        Sw.with.two(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Put.room(), room), at, b, bx, fits, fx, s, +v => w => Fl.Val.is_term(v) && (Fl.Val.is_term(w) || Fl.Val.skips(Fl.Atom.is_nil(an), v, Fl.Atom.val(e, ai))), v => w => Write.step(an, ai, c, d, e, fs, v, w), Nt.Ins.run(n, Sl.Write.call(an, env, b, ai, bx, Rest(Nt.Test.none{}, c, d, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sw.two.step(Fl.Atom.val(e, b), Fl.Atom.val(e, bx), Ss.Fix.bs(x), s, +v => w => Fl.Val.is_term(v) && (Fl.Val.is_term(w) || Fl.Val.skips(Fl.Atom.is_nil(an), v, Fl.Atom.val(e, ai))), v => w => Write.step(an, ai, c, d, e, fs, v, w), {==}, {==}),
          +v => +w => +a => +j => t => g => h2 => write.given(x, fine, n, b, an, ai, bx, fn, fi, c, d, room, env, k, m, ls, h, e, fs, at, v, w, a, j, t, g, h2, i1, i2))))
