# selection: the case of a constructor of arrays
# ===============================================
#
# The case of ANode has the two halves of the array in its environment, and the case of ALeaf
# its element in a new local: they are the words of a cell, or parts of a flat array.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_layout.bend as Y
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_row.bend as Sw
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_array.bend as Sy
import ../../Runtime/proofs/arr_half.bend as Af
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_flat.bend as Sf
import ./sim_node.bend as Nd
import ./join_env.bend as Je
import ./good_list.bend as Gl
import ./rt_kit.bend as Srt_kit
import ../../../Shared/proofs/lin.bend as Slin
import ./terms.bend as Te
import ../../Spirv/Build/proofs/terms.bend as Te2
import ../../Spirv/Link/proofs/terms.bend as Te3

# Lists of fields
# ---------------

# Fields from a cell
# ------------------

# each of the values us, which the cell in the local l has from the word i on, is a value of the environment

# end of lists

def fix.ptr(+l: Nat, c: Fl.Code, env: Sl.Env, m: Nat, k: Nt.Exp) -> Nt.Ins:
  Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Te.load.loc(l), Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.code.gen(c, env, m, k)}

def next.State(c: Fl.Code, e: Fl.Val, u: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}

def no.fields(+us: Fl.Val, +good: K.Yes(Re.is_good.fields(us)), len: {Fl.Val.length(us) == 0n : Nat}) -> {us == Fl.Val.nil{} : Fl.Val}:
  {Gl.cases(us => @len: {Fl.Val.length(us) == 0n : Nat} -> {us == Fl.Val.nil{} : Fl.Val}, len => {==}, a => +b => _ => len => K.zero.succ({Fl.Val.con{a, b} == Fl.Val.nil{} : Fl.Val}, Fl.Val.length(b), Equal.sym(Nat, 1n+Fl.Val.length(b), 0n, len)), us, good) : @len: {Fl.Val.length(us) == 0n : Nat} -> {us == Fl.Val.nil{} : Fl.Val}}(len)

def some.field(+n: Nat, +us: Fl.Val, +good: K.Yes(Re.is_good.fields(us)), len: {Fl.Val.length(us) == 1n+n : Nat}) -> Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({us == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(K.Yes(Re.is_good.fields(vs)), {Fl.Val.length(vs) == n : Nat})))):
  {Gl.cases(us => @len: {Fl.Val.length(us) == 1n+n : Nat} -> Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({us == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(K.Yes(Re.is_good.fields(vs)), {Fl.Val.length(vs) == n : Nat})))), len => K.zero.succ(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.nil{} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(K.Yes(Re.is_good.fields(vs)), {Fl.Val.length(vs) == n : Nat})))), n, len), +a => +b => +good => len => (a, (b, ({==}, (Gl.field.rest(a, b, good), K.succ.inj(Fl.Val.length(b), n, len))))), us, good) : @len: {Fl.Val.length(us) == 1n+n : Nat} -> Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({us == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(K.Yes(Re.is_good.fields(vs)), {Fl.Val.length(vs) == n : Nat}))))}(len)

def eq.con(+u: Fl.Val, +a: Fl.Val, +b: Fl.Val, e: {a == b : Fl.Val}) -> {Fl.Val.con{u, a} == Fl.Val.con{u, b} : Fl.Val}:
  Equal.cong(Fl.Val, Fl.Val, y => Fl.Val.con{u, y}, a, b, e)

def one.field(+us: Fl.Val, +good: K.Yes(Re.is_good.fields(us)), len: {Fl.Val.length(us) == 1n : Nat}) -> Hp.Ex(Fl.Val, u => {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}):
  {\{Tuple: +u2 => \{Tuple: +vs => \{Tuple: e => \{Tuple: good2 => len2 => (u2, (%eq.con(u2, vs, Fl.Val.nil{}, no.fields(vs, good2, len2)) : {us == _ : Fl.Val}; e)); \{}}; \{}}; \{}}; \{}} : @h2: Hp.Ex(Fl.Val, u3 => Hp.Ex(Fl.Val, vs2 => Gc.And({us == Fl.Val.con{u3, vs2} : Fl.Val}, Gc.And(K.Yes(Re.is_good.fields(vs2)), {Fl.Val.length(vs2) == 0n : Nat})))) -> Hp.Ex(Fl.Val, u3 => {us == Fl.Val.con{u3, Fl.Val.nil{}} : Fl.Val})}(some.field(0n, us, good, len))

def two.fields.at(+us: Fl.Val, +u: Fl.Val, +vs: Fl.Val, e: {us == Fl.Val.con{u, vs} : Fl.Val}, h: Hp.Ex(Fl.Val, v => {vs == Fl.Val.con{v, Fl.Val.nil{}} : Fl.Val})) -> Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, v => {us == Te.con.con(u, v) : Fl.Val})):
  (+v, q) = h
  (u, (v, (%eq.con(u, vs, Fl.Val.con{v, Fl.Val.nil{}}, q) : {us == _ : Fl.Val}; e)))

def two.fields(+us: Fl.Val, +good: K.Yes(Re.is_good.fields(us)), len: {Fl.Val.length(us) == 2n : Nat}) -> Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, v => {us == Te.con.con(u, v) : Fl.Val})):
  {\{Tuple: u2 => \{Tuple: +vs => \{Tuple: e => \{Tuple: good2 => len2 => two.fields.at(us, u2, vs, e, one.field(vs, good2, len2)); \{}}; \{}}; \{}}; \{}} : @h2: Hp.Ex(Fl.Val, u3 => Hp.Ex(Fl.Val, vs2 => Gc.And({us == Fl.Val.con{u3, vs2} : Fl.Val}, Gc.And(K.Yes(Re.is_good.fields(vs2)), {Fl.Val.length(vs2) == 1n : Nat})))) -> Hp.Ex(Fl.Val, u3 => Hp.Ex(Fl.Val, v3 => {us == Te.con.con(u3, v3) : Fl.Val}))}(some.field(1n, us, good, len))

# The case of ANode
# -----------------

# the code i is that of the case c, whose fields are us
def Hit(+x: Ss.Fix, +n: Nat, +c: Fl.Code, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +us: Fl.Val, +i: Nt.Ins) -> Data:
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Ss.run.fs(n, i, ls, h, x))

# the value u of a new local
def one.at(+x: Ss.Fix, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +w1: Nt.Wd, holds: Ss.holds.of(h, u, w1), g1: K.Yes(Re.is_good.value(u))) ->
  Sp.At(x, Sp.Pt{Te2.snoc.loc(env, m), k, 1n+m, Nt.Wds.snoc(ls, w1), h, Fl.Val.snoc(e, u), fs}, room):
  +t1: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
  +p1 = Sp.Pt.local(t1, w1, h)
  Sp.at.value(x, room, p1, Sp.at.local(x, 0n, room, t1, at, w1, h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h)), Nt.Exp.loc{m}, u, Sp.at.last(x, room, t1, at, w1, h, Re.Tree.of(u), holds), g1)

# the word of a half of the array w in the local l
def half.word(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Fl.Val, +v: Fl.Val, +z: Fl.Val, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Te.con.con(u, v)}), w),
  +at: {Hp.Tree.at(Re.Val.tree(Te.con.con(u, v), True{}), Af.Half.i(first)) == Some{Re.Tree.of(z)} : Maybe<&2, Gc.Tree>}) -> Se.Evals(Sl.Exp.half(l, first), Re.Tree.of(z), ls, h):
  Sy.half(x, fine, h, live, first, l, ls, w, Fl.Val.is_data(Fl.Val.ctor{Sl.Name.node(), Te.con.con(u, v)}), Re.Val.tree(Te.con.con(u, v), True{}), Re.Tree.of(z), Sp.tree.value(z), g, holds, at)

def node.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Te.con.con(u, v)}), w), +good: K.Yes(Re.Val.is_good(Te.con.con(u, v), Re.Place.fields{})), +ge: K.Yes(Re.is_good.held(e)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Te.con.con(u, v), Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Te.with.loc2(m, env), k, 2n+m), 0n, i => Te.let.half(l, i)))):
  +t14 = Te.snoc.snoc(e, u, v)
  +t13 = Sl.Exp.half(l, True{})
  +t12 = Sl.Exp.half(l, False{})
  +t11 = Fl.Val.snoc(e, u)
  +t10 = Sa.at.live(x, room, env, k, m, ls, h, e, fs, at)
  +t6: Fl.Val = Fl.Val.con{v, Fl.Val.nil{}}
  +t5 = Ss.Here.state(h)
  +t3 = Sl.Code.gen(c, Te.with.loc2(m, env), k, 2n+m)
  -t2: Fl.Step = Fl.Step.next{Fl.State{c, Fl.Val.append(e, Te.con.con(u, v)), fs}}
  +t1: Nt.Ins = Nt.Ins.let{t12, Sn.Gen.code(t3)}
  -t7 = Nt.Ins.run(n, Nt.Ins.let{t13, t1}, ls, t5, Ss.Fix.fs(x))
  +g1 = Gl.field.good(u, t6, good)
  +g2 = Gl.field.good(v, Fl.Val.nil{}, Gl.field.rest(u, t6, good))
  +a = {{\{Ss.Here: _ => _ => _ => _ => _ => g3 => g3; \{}} : @h2: Ss.Here -> @g3: {Nt.State.exp(Ss.Here.state(h2), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>} -> {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}}(h, g) : {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}}
  St.ends.with(x, Sn.Code.steps(x), 1n, n, t2, t3, 0n, i => Te.let.half(l, i), ls, t5, Ss.Fix.fs(x),
    {\{Tuple: +w1 => (+t9 = Nt.Wds.snoc(ls, w1); (-t4 = Nt.Ins.run(n, t1, t9, t5, Ss.Fix.fs(x)); \{Tuple: b => h1 => St.ends.same(x, Sn.Code.steps(x), 1n, n, t2, t7, t4, Sr.run.let(n, t13, t1, ls, t5, Ss.Fix.fs(x), w1, b), {\{Tuple: +w2 => (-t8 = Nt.Ins.run(n, Sn.Gen.code(t3), Te3.snoc.snoc(ls, w1, w2), t5, Ss.Fix.fs(x)); \{Tuple: b2 => h22 => St.ends.same(x, Sn.Code.steps(x), 1n, n, t2, t4, t8, Sr.run.let(n, t12, Sn.Gen.code(t3), t9, t5, Ss.Fix.fs(x), w2, b2), (%Equal.trans(Fl.Val, t14, Fl.Val.append(t11, t6), Fl.Val.append(e, Te.con.con(u, v)), Equal.sym(Fl.Val, Fl.Val.append(t11, t6), t14, Je.snoc.app(t11, v)), Je.app.snoc(e, u, t6)) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, fs}}, t8); ih(Sp.Pt{Te.with.loc2(m, env), k, 2n+m, Te3.snoc.snoc(ls, w1, w2), h, t14, fs}, one.at(x, room, Te2.snoc.loc(env, m), k, 1n+m, t9, h, t11, fs, one.at(x, room, env, k, m, ls, h, e, fs, at, u, w1, h1, g1), v, w2, h22, g2)))); \{}}); \{}} : @r2: Se.Evals(t12, Re.Tree.of(v), t9, h) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, t2, t4)}(half.word(x, fine, h, t10, False{}, l, t9, w, u, v, v, Se.get.snoc(ls, l, w1, w, a), holds, {==}))); \{}})); \{}} : @r3: Se.Evals(t13, Re.Tree.of(u), ls, h) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, t2, t7)}(half.word(x, fine, h, t10, True{}, l, ls, w, u, v, u, a, holds, {==})))

def ptr.not(-z: Gc.Tree, -m: List<&2, Nt.Wd>, +w: Nt.Wd, h: Ah.Flat(z, m, w)) -> {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  (_, (+a, (+s, (+k, (+u, (e, _)))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}
  {==}

# the element w is in a new local
def leaf.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(Sl.Row.most(), h, i), +w: Nt.Wd, holds: Ss.holds.of(i, u, w), +g1: K.Yes(Re.is_good.value(u)), +ge: K.Yes(Re.is_good.held(e)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(c, e, u, fs), Nt.Ins.run(n, Sn.code.gen(c, env, m, k), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  %Equal.sym(Fl.Val, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), Fl.Val.snoc(e, u), Je.snoc.app(e, u)) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, fs}}, Nt.Ins.run(n, Sn.code.gen(c, env, m, k), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)))
  Sa.bind.point(x, n, c, Sl.Row.most(), room, env, k, m, ls, h, e, fs, at, u, i, live, after, w, holds, g1, ih)

def leaf.open(h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w)) -> Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, Sf.Here.mem(h), w), Sh.Here.cell(h, t, d, zs, w)):
  match h:
    case Ss.Here{+mm, _, _, +new, +old}:
      Ah.open(t, d, zs, mm, new, old, w, holds)

def leaf.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}), w), +good: K.Yes(Re.is_good.con(u)), +ge: K.Yes(Re.is_good.held(e)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.nil{}}, fix.ptr(l, c, env, m, k)):
  -t11 = Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{})
  +t10 = Te.load.loc(l)
  -t9 = next.State(c, e, u, fs)
  +t7: Fl.Val = Fl.Val.con{u, Fl.Val.nil{}}
  +t6 = Nd.One(Re.Tree.of(u))
  +t5 = Sn.code.gen(c, env, m, k)
  +t4 = Sa.at.live(x, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at)
  +t3 = Ss.Here.state(h)
  -t2 = fix.ptr(l, c, env, m, k)
  +d = Fl.Val.is_data(Fl.Val.ctor{Sl.Name.leaf(), t7})
  {\{Inl: +f => (+t1 = Srt_kit.test.one(h, Nt.Test.ptr{}, Nt.Exp.loc{l}, ls, w, False{}, g, ptr.not(Gc.Tree.cell{Nd.Leaf(), d, t6}, Sf.Here.mem(h), w, f)); {\{Zero: ih2 => Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, t9, Nt.Ins.run(0n, t2, ls, t3, Ss.Fix.fs(x)), Sr.res.fix(Nt.State.test(t3, Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), ls), False{}, Nt.State.exp(t3, t10, ls), w3 => Nt.Ins.run(0n, t5, Nt.Wds.snoc(ls, w3), t3, Ss.Fix.fs(x)), u4 => Nt.Res.more{}, t1), {==}); \{Succ: +p => ih2 => (-t8 = Nt.Ins.run(1n+p, t2, ls, t3, Ss.Fix.fs(x)); {\{Inl: \{Tuple: b2 => lt => Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, t9, t8, Sr.run.fix.call(p, Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), t10, Sl.Rt.leaf(), [Nt.Exp.loc{l}], t5, ls, t3, Ss.Fix.fs(x), [w], Nt.Res.more{}, t1, Sc.exps.one(h, Nt.Exp.loc{l}, ls, w, g), b2), K.lt.le.lt(1n+p, Nat.add(12n, Nat.double(Nat.double(Nat.mul(Ss.Fix.max(x), Nt.Page.words())))), Sn.Code.steps(x), lt, Slin.le.right(12n, 65n, Nat.double(Nat.double(Nat.mul(Ss.Fix.max(x), Nt.Page.words()))), {==}))); \{}}; \{Inr: \{Tuple: +y3 => \{Tuple: +i => \{Tuple: b2 => \{Tuple: live => \{Tuple: after => holds0 => (+holds2 = {holds0 : Ss.holds.of(i, u, y3)}; St.ends.same(x, Sn.Code.steps(x), 1n, 1n+p, t9, t8, Nt.Ins.run(1n+p, t5, Nt.Wds.snoc(ls, y3), Ss.Here.state(i), Ss.Fix.fs(x)), (%Sr.need.some(y3, Ss.Here.state(i), w2 => s2 => Nt.Ins.run(1n+p, t5, Nt.Wds.snoc(ls, w2), s2, Ss.Fix.fs(x)), {\{Tuple: +a3 => e22 => (%Equal.sym(Nt.Wd, y3, Sv.word.of(u, a3), e22) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}; Sv.test.none(u, a3, Sv.word.of(u, a3), Gl.field.term(u, Fl.Val.nil{}, good))); \{}} : @h22: Hp.Ex(Sv.Ad, a22 => {y3 == Sv.word.of(u, a22) : Nt.Wd}) -> {Nt.Test.run(Nt.Test.none{}, y3, y3) == Some{False{}} : Maybe<&2, Bool>}}(Sv.tree.word(Re.Tree.of(u), i, y3, Sp.tree.value(u), holds2))) : {t8 == _ : Nt.Res}; Sr.run.fix.call(p, Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), t10, Sl.Rt.leaf(), [Nt.Exp.loc{l}], t5, ls, t3, Ss.Fix.fs(x), [w], Ss.ret.state(y3, i), t1, Sc.exps.one(h, Nt.Exp.loc{l}, ls, w, g), b2)), leaf.go(x, fine, 1n+p, c, room, env, k, m, ls, h, e, fs, at, u, i, live, after, y3, holds2, Gl.field.good(u, Fl.Val.nil{}, good), ge, ih2))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @r22: Nd.Taken(x, h, Re.Tree.of(u), p, Ss.Helper.run(x, p, Sl.Rt.leaf(), [w], h)) -> Hit(x, 1n+p, c, ls, h, e, fs, t7, t2)}(Nd.leaf(x, fine, h, t4, Sa.at.room(x, Sl.Row.most(), room, env, k, m, ls, h, e, fs, at, {==}), d, Re.Tree.of(u), w, f, p))); \{}}} : @n2: Nat -> @ih2: (@+q2: Sp.Pt -> Sp.At(x, q2, room) -> Sn.Sim(x, n2, c, q2)) -> Hit(x, n2, c, ls, h, e, fs, t7, t2)}(n, ih)); \{Inr: +q3 => {\{Tuple: +y => \{Tuple: b => holds3 => St.ends.same(x, Sn.Code.steps(x), 1n, n, t9, Nt.Ins.run(n, t2, ls, t3, Ss.Fix.fs(x)), Nt.Ins.run(n, t5, Nt.Wds.snoc(ls, y), t3, Ss.Fix.fs(x)), Sr.run.fix.has(n, Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), t10, Sl.Rt.leaf(), [Nt.Exp.loc{l}], t5, ls, t3, Ss.Fix.fs(x), y, Srt_kit.test.one(h, Nt.Test.ptr{}, Nt.Exp.loc{l}, ls, w, True{}, g, {\{Ss.Here: mm => _ => _ => new => old => c2 => {\{Tuple: a => \{Tuple: u3 => e2 => (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nd.Leaf(), d, a, u3}, e2) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}); \{}}; \{}} : @h2: Hp.Ex(Nat, a2 => Hp.Ex(Bool, u2 => {w == Nt.Wd.ptr{Nd.Leaf(), d, a2, u2} : Nt.Wd})) -> {t11 == Some{True{}} : Maybe<&2, Bool>}}(Ah.pointer(Nd.Leaf(), d, t6, mm, new, old, w, c2)); \{}} : @h3: Ss.Here -> @c2: Sh.Here.cell(h3, Nd.Leaf(), d, t6, w) -> {t11 == Some{True{}} : Maybe<&2, Bool>}}(h, q3)), b), leaf.go(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, h, t4, Sw.after.up(Sl.Row.most(), h, h, 0n, {==}, Sh.after.refl(h)), y, holds3, Gl.field.good(u, Fl.Val.nil{}, good), ge, ih)); \{}}; \{}} : @r2: Hp.Ex(Nt.Wd, y2 => Gc.And({Nt.State.exp(t3, t10, ls) == Some{y2} : Maybe<&2, Nt.Wd>}, Ss.holds.of(h, u, y2))) -> Hit(x, n, c, ls, h, e, fs, t7, t2)}(Sh.load.cell(x, fine, h, t4, Nd.Leaf(), d, t6, w, q3, 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), Nt.Exp.loc{l}, ls, g)); \{}}} : @o2: Gc.Alt(Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, t6}, Sf.Here.mem(h), w), Sh.Here.cell(h, Nd.Leaf(), d, t6, w)) -> Hit(x, n, c, ls, h, e, fs, t7, t2)}(leaf.open(h, Nd.Leaf(), d, t6, w, holds))

def get.new(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: Sp.At(x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(Ss.Here.state(i), Nt.Exp.loc{Sp.Pt.n(p)}, Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{_, _, +n, +ls, _, _, _} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      Srt_kit.exp.loc(i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

# the word of ea, which is no local, gets one
def node.let(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +ea: Nt.Exp, +w: Nt.Wd, g: {Ss.exp.state(h, ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Te.con.con(u, v)}), w), +good: K.Yes(Re.Val.is_good(Te.con.con(u, v), Re.Place.fields{})), +ge: K.Yes(Re.is_good.held(e)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Te.con.con(u, v), Sn.Gen.code(Sl.Gen.with(Sl.Gen.with(Te.gen.with2(c, m, env, k), 0n, i => Te.let.half(m, i)), 0n, i => Nt.Ins.let{ea, i}))):
  +t3 = Ss.Here.state(h)
  -t2: Fl.Step = Fl.Step.next{Fl.State{c, Fl.Val.append(e, Te.con.con(u, v)), fs}}
  +t1 = Te.gen.with2(c, m, env, k)
  St.ends.with(x, Sn.Code.steps(x), 1n, n, t2, Sl.Gen.with(t1, 0n, i => Te.let.half(m, i)), 0n, i => Nt.Ins.let{ea, i}, ls, t3, Ss.Fix.fs(x),
    St.ends.same(x, Sn.Code.steps(x), 1n, n, t2, Nt.Ins.run(n, Nt.Ins.let{ea, Sn.Gen.code(Sl.Gen.with(t1, 0n, i => Te.let.half(m, i)))}, ls, t3, Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.with(t1, 0n, i => Te.let.half(m, i))), Nt.Wds.snoc(ls, w), t3, Ss.Fix.fs(x)),
      Sr.run.let(n, ea, Sn.Gen.code(Sl.Gen.with(t1, 0n, i => Te.let.half(m, i))), ls, t3, Ss.Fix.fs(x), w, g),
      node.at(x, fine, n, c, room, env, k, 1n+m, Nt.Wds.snoc(ls, w), h, e, fs, Sp.at.local(x, 0n, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h)), u, v, m, w, get.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h), holds, good, ge, ih)))

def node.hit(s: Sl.Fields, ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +g: {Ss.exp.state(h, ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Te.con.con(u, v)}), w), +good: K.Yes(Re.Val.is_good(Te.con.con(u, v), Re.Place.fields{})), +ge: K.Yes(Re.is_good.held(e)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Te.con.con(u, v), Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2)))):
  match s ea:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      node.at(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, l, w, g, holds, good, ge, ih)
    case _ Nt.Exp.imm{+w1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.load{+x1, +i1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.reg{+i1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.field{+k1, +x1, +i1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.byte{+x1, +y1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.op{+o1, +x1, +y1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, ea, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      node.at(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, l, w, g, holds, good, ge, ih)
# the word of ea, which is no local, gets one
def leaf.let(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +ea: Nt.Exp, +w: Nt.Wd, g: {Ss.exp.state(h, ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}), w), +good: K.Yes(Re.is_good.con(u)), +ge: K.Yes(Re.is_good.held(e)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.nil{}}, Sn.Gen.code(Sl.Gen.with(Sl.Gen.with(Sl.Code.gen(c, Te.snoc.loc(env, m), k, 1n+1n+m), Sl.Row.most(), i => Te.fix.ptr(m, i)), 0n, i => Nt.Ins.let{ea, i}))):
  -t3 = next.State(c, e, u, fs)
  +t2 = Ss.Here.state(h)
  +t1 = Sl.Code.gen(c, Te.snoc.loc(env, m), k, 1n+1n+m)
  St.ends.with(x, Sn.Code.steps(x), 1n, n, t3, Sl.Gen.with(t1, Sl.Row.most(), i => Te.fix.ptr(m, i)), 0n, i => Nt.Ins.let{ea, i}, ls, t2, Ss.Fix.fs(x),
    St.ends.same(x, Sn.Code.steps(x), 1n, n, t3, Nt.Ins.run(n, Nt.Ins.let{ea, Sn.Gen.code(Sl.Gen.with(t1, Sl.Row.most(), i => Te.fix.ptr(m, i)))}, ls, t2, Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.with(t1, Sl.Row.most(), i => Te.fix.ptr(m, i))), Nt.Wds.snoc(ls, w), t2, Ss.Fix.fs(x)),
      Sr.run.let(n, ea, Sn.Gen.code(Sl.Gen.with(t1, Sl.Row.most(), i => Te.fix.ptr(m, i))), ls, t2, Ss.Fix.fs(x), w, g),
      St.ends.with(x, Sn.Code.steps(x), 1n, n, t3, t1, Sl.Row.most(), i => Te.fix.ptr(m, i), Nt.Wds.snoc(ls, w), t2, Ss.Fix.fs(x), leaf.at(x, fine, n, c, room, env, k, 1n+m, Nt.Wds.snoc(ls, w), h, e, fs, Sp.at.local(x, 0n, Nat.add(Sl.Row.most(), room), Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h, Sa.at.live(x, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at), Sh.after.refl(h)), u, m, w, get.new(x, Nat.add(Sl.Row.most(), room), Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h), holds, good, ge, ih))))

def leaf.hit(s: Sl.Fields, ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +w: Nt.Wd, +g: {Ss.exp.state(h, ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}), w), +good: K.Yes(Re.is_good.con(u)), +ge: K.Yes(Re.is_good.held(e)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.nil{}}, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2)))):
  match s ea:
    case _ Nt.Exp.loc{+l}:
      St.ends.with(x, Sn.Code.steps(x), 1n, n, next.State(c, e, u, fs), Te.gen.snoc(c, env, m, k), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, ea, Sl.Exp.any(), Nt.Exp.load{ea, 0n}, Sl.Rt.leaf(), [ea], i}, ls, Ss.Here.state(h), Ss.Fix.fs(x), leaf.at(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, l, w, g, holds, good, ge, ih))
    case Sl.Fields.load{} Nt.Exp.imm{+w1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.load{+x1, +i1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.reg{+i1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.field{+k1, +x1, +i1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.byte{+x1, +y1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.op{+o1, +x1, +y1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, ea, w, g, holds, good, ge, ih)
    case _ Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, ea, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.imm{+w1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, ea, w, g, holds, good, ge, ih)
