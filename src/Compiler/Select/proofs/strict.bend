# selection: Rt.strict
# ====================
#
# Law strict (done_spec.bend): the code around Rt.fields, whose loop is in strict_fields.bend.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_layout.bend as Y
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./rt_norm.bend as Rn
import ./done_spec.bend as Ds
import ./strict_fields.bend as Sf
import ../../../Shared/proofs/nums.bend as Nu

# The code of Rt.strict
# ---------------------

def Strict.no() -> Nt.Ins:
  Rt.Ret(Nt.Wd.odd{Rf.Unit.name()})

def Strict.last() -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), Nt.Ins.ret{Rt.L(3n)}}

def Strict.words() -> List<&2, Nt.Exp>:
  [Nt.Exp.load{Rt.L(0n), 1n}, Rt.A(Sf.Place()), Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(1n)]

def Strict.call() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.fields(), Strict.words(), Strict.last()}

def Strict.open() -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), Strict.call()}}

def Strict.lab() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.load{Rt.L(0n), 0n}, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Strict.open(), Strict.no())}

def Strict.live() -> Nt.Ins:
  Rt.Eq(Rt.N(1n), Rt.N(0n), Strict.lab(), Strict.no())

def Strict.two() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Strict.live(), Strict.no())

def Strict.code() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Strict.lab(), Strict.two())

def strict.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.strict()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.strict()}, 1n, Strict.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

def Strict(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here) -> Nt.Res:
  Ss.Helper.run(x, n, Rt.Rt.strict(), [w], c)

def strict.start(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here) -> {Strict(x, n, w, c) == Rf.Runs(x, n, Strict.code(), [w], c) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.strict()}, 1n, Strict.code(), [w], Ss.Here.state(c), Ss.Fix.fs(x), strict.found(x), {==})

# a test of the word w, which is the local i
def loc.if(+x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +i: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +c: Ss.Here, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Rf.Runs(x, n, Rt.If1(o, Rt.L(i), e, f), ls, c) == Rf.Runs(x, n, Sr.Pick(b, e, f), ls, c) : Nt.Res}:
  Sr.run.if(n, b, o, Rt.L(i), Sl.Exp.any(), e, f, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.one(c, o, Rt.L(i), ls, w, b, Rk.exp.loc(c, i, ls, w, g), t))

def no.run(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {Rf.Runs(x, n, Strict.no(), ls, c) == Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, Ss.Here.state(c)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.odd{Rf.Unit.name()}}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.odd{Rf.Unit.name()}, Rk.exp.imm(c, Nt.Wd.odd{Rf.Unit.name()}, ls))

# a word that is no pair of the quantity Q1
def none.run(b: Bool, +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Strict(x, n, w, c) == Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, Ss.Here.state(c)} : Nt.Res}:
  match b:
    case True{}:
      +e = {Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, Ss.Here.state(c)} : Nt.Res}
      Equal.trans(Nt.Res, Strict(x, n, w, c), Rf.Runs(x, n, Strict.code(), [w], c), e, strict.start(x, n, w, c),
        Equal.trans(Nt.Res, Rf.Runs(x, n, Strict.code(), [w], c), Rf.Runs(x, n, Strict.two(), [w], c), e, loc.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, 0n, Strict.lab(), Strict.two(), [w], w, c, {==}, t1),
          Equal.trans(Nt.Res, Rf.Runs(x, n, Strict.two(), [w], c), Rf.Runs(x, n, Strict.live(), [w], c), e, loc.if(x, n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, 0n, Strict.live(), Strict.no(), [w], w, c, {==}, t2),
            Equal.trans(Nt.Res, Rf.Runs(x, n, Strict.live(), [w], c), Rf.Runs(x, n, Strict.no(), [w], c), e,
              Sr.run.if(n, False{}, Nt.Test.eq{}, Rt.N(1n), Rt.N(0n), Strict.lab(), Strict.no(), [w], Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.two(c, Nt.Test.eq{}, Rt.N(1n), Rt.N(0n), [w], Nt.Wd.num{1n}, Nt.Wd.num{0n}, Some{False{}}, Rk.exp.imm(c, Nt.Wd.num{1n}, [w]), Rk.exp.imm(c, Nt.Wd.num{0n}, [w]), {==})),
              no.run(x, n, [w], c)))))
    case False{}:
      +e = {Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, Ss.Here.state(c)} : Nt.Res}
      Equal.trans(Nt.Res, Strict(x, n, w, c), Rf.Runs(x, n, Strict.code(), [w], c), e, strict.start(x, n, w, c),
        Equal.trans(Nt.Res, Rf.Runs(x, n, Strict.code(), [w], c), Rf.Runs(x, n, Strict.two(), [w], c), e, loc.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, 0n, Strict.lab(), Strict.two(), [w], w, c, {==}, t1),
          Equal.trans(Nt.Res, Rf.Runs(x, n, Strict.two(), [w], c), Rf.Runs(x, n, Strict.no(), [w], c), e, loc.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, 0n, Strict.live(), Strict.no(), [w], w, c, {==}, t2), no.run(x, n, [w], c))))

# the code after the first component v of a pair
def Strict.rest() -> Nt.Ins:
  Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Strict.open(), Strict.no())

def pair.run(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here, +v: Nt.Wd, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, ld: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.L(0n), 0n}, [w]) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Strict(x, n, w, c) == Rf.Runs(x, n, Strict.rest(), [w, v], c) : Nt.Res}:
  Equal.trans(Nt.Res, Strict(x, n, w, c), Rf.Runs(x, n, Strict.code(), [w], c), Rf.Runs(x, n, Strict.rest(), [w, v], c), strict.start(x, n, w, c),
    Equal.trans(Nt.Res, Rf.Runs(x, n, Strict.code(), [w], c), Rf.Runs(x, n, Strict.lab(), [w], c), Rf.Runs(x, n, Strict.rest(), [w, v], c), loc.if(x, n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, 0n, Strict.lab(), Strict.two(), [w], w, c, {==}, t1),
      Sr.run.let(n, Nt.Exp.load{Rt.L(0n), 0n}, Strict.rest(), [w], Ss.Here.state(c), Ss.Fix.fs(x), v, ld)))

# The heap
# --------

# what Rt.strict gives for the constructor z, as law strict says it
def Gives(h: Sf.Given, +z: Fl.Val, +r: Nt.Res) -> Data:
  match h:
    case Sf.Given{+h0, +a, +k}:
      Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({r == Nt.Res.ret{Sv.Val.cell(z, Rt.Strict.fields(), False{}), Ss.Here.state(Ds.Here.with(h0, m))} : Nt.Res}, Gc.And(Ds.Here.keeps(h0, m, a, k), Ds.Here.fields(h0, z, m, Rt.Strict.fields()))))

# with no constructor nothing is written
def odd.gives(x: Ss.Fix, h: Ss.Here, +live: Ss.Here.live(x, h), +a: Nat, +k: Nat, +r: Nt.Res, e: {r == Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, Ss.Here.state(h)} : Nt.Res}) -> Gives(Sf.Given{h, a, k}, Fl.Val.odd{Rf.Unit.name()}, r):
  match h:
    case Ss.Here{+m0, +r0, +g, +new, +old}:
      (m0, (e, ((Ah.keeps.refl(m0, new, old), ({==}, Sh.flats.top(x, m0, r0, g, new, old, live))), Unit{})))

# hp as it is at the start
def hp.fits(+x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Sf.Given, live0: Sf.Ok(x, h)) -> {Nt.Nat.fits(Sf.Here.top(h)) == True{} : Bool}:
  match x fine h live0:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, _, _} Tuple{+lv, Tuple{+spare, _}}:
      +live = Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, lv)
      +hp = Gc.Regs.hp(r)
      +end = Gc.Regs.end(r)
      Ft.below(hp, end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live), Gr.live.pages(y, q, max, r, g, new, old, live)),
        K.le.trans(hp, Hp.Regs.most(y, r), end, Sf.past.of(hp, Hp.Regs.most(y, r), spare), L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live)))))

def set.back(h: Sf.Given, +m: List<&2, Nt.Wd>, +e: Nat) -> {Nt.State.set(Ss.Here.state(Sf.At(h, m, e)), Nt.Reg.hp(), Nt.Wd.adr{Sf.Here.top(h)}) == Ss.Here.state(Sf.At(h, m, Sf.Here.top(h))) : Nt.State}:
  match h:
    case Sf.Given{Ss.Here{_, +r, +g, _, _}, _, _}:
      %Rk.at.twice(r, e, Gc.Regs.hp(r)) : {Nt.State.set(Hp.State.of(m, Hp.Regs.at(r, e), g), Nt.Reg.hp(), Nt.Wd.adr{Gc.Regs.hp(r)}) == Hp.State.of(m, _, g) : Nt.State}
      Hp.set.hp(m, Hp.Regs.at(r, e), g, Gc.Regs.hp(r))

# hp goes to where it was, which is the local 2
def hp.back(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +m: List<&2, Nt.Wd>, +e: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, has: {Nt.Wds.get(ls, 2n) == Some{Nt.Wd.adr{Sf.Here.top(h)}} : Maybe<&2, Nt.Wd>}) ->
  {Rf.Runs(x, n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), d}, ls, Sf.At(h, m, e)) == Rf.Runs(x, n, d, ls, Sf.At(h, m, Sf.Here.top(h))) : Nt.Res}:
  +c = Sf.At(h, m, e)
  +hp = Sf.Here.top(h)
  %set.back(h, m, e) : {Rf.Runs(x, n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), d}, ls, Sf.At(h, m, e)) == Nt.Ins.run(n, d, ls, _, Ss.Fix.fs(x)) : Nt.Res}
  Rk.run.set(n, Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), d, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.adr{hp},
    Rk.exp.op(c, Nt.Op.plus{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.adr{hp}, Nt.Wd.num{0n}, Some{Nt.Wd.adr{hp}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.adr{hp}, has), Rk.exp.imm(c, Nt.Wd.num{0n}, ls), O.plus(hp, 0n, hp.fits(x, fine, h, live0))))

# After Rt.fields
# ---------------

# the word of the constructor k of the fields c
def pack.word(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Nat) -> {Rf.Pack.word(n, k, d, a) == Sv.Tree.cell(Re.Ctor.tree(n, k, d, xs), a, False{}) : Nt.Wd}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def pack.of(c: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +a: Nat) -> {Rf.Pack.of(c, k, a) == Sv.Val.cell(Fl.Norm.of(k, c), a, False{}) : Nt.Wd}:
  match c:
    case Some{+vs}:
      pack.word(Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Re.Val.tree(vs, True{}), a)
    case None{}:
      {==}

# with hp back, only the memory is new
def ret.back(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +c: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>) ->
  {Nt.Res.ret{Rf.Pack.of(c, k, Sf.Place()), Hp.State.of(m, Hp.Regs.at(r, Gc.Regs.hp(r)), g)} == Nt.Res.ret{Sv.Val.cell(Fl.Norm.of(k, c), Rt.Strict.fields(), False{}), Hp.State.of(m, r, g)} : Nt.Res}:
  %pack.of(c, k, Sf.Place()) : {Nt.Res.ret{Rf.Pack.of(c, k, Sf.Place()), Hp.State.of(m, Hp.Regs.at(r, Gc.Regs.hp(r)), g)} == Nt.Res.ret{_, Hp.State.of(m, r, g)} : Nt.Res}
  %Rn.at.self(r) : {Nt.Res.ret{Rf.Pack.of(c, k, Sf.Place()), Hp.State.of(m, Hp.Regs.at(r, Gc.Regs.hp(r)), g)} == Nt.Res.ret{Rf.Pack.of(c, k, Sf.Place()), Hp.State.of(m, _, g)} : Nt.Res}
  {==}

def pack.gives(x: Ss.Fix, h: Sf.Given, c: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, -e: Nat, +r1: Nt.Res, eq: {r1 == Nt.Res.ret{Rf.Pack.of(c, k, Sf.Place()), Ss.Here.state(Sf.At(h, m, Sf.Here.top(h)))} : Nt.Res}, says: Sf.Pack.says(x, h, c, m, e)) -> Gives(h, Fl.Norm.of(k, c), r1):
  match h c says:
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +j} Some{+vs} Tuple{Tuple{lv, Tuple{Tuple{keep, same}, hl}}, _}:
      (m, (Equal.trans(Nt.Res, r1, Nt.Res.ret{Rf.Pack.of(Some{vs}, k, Sf.Place()), Hp.State.of(m, Hp.Regs.at(r, Gc.Regs.hp(r)), g)}, Nt.Res.ret{Sv.Val.cell(Fl.Norm.of(k, Some{vs}), Rt.Strict.fields(), False{}), Hp.State.of(m, r, g)}, eq, ret.back(m, r, g, Some{vs}, k)), ((keep, (same, Sh.flats.top(x, m, Hp.Regs.at(r, e), g, new, old, lv))), hl)))
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +j} None{} Tuple{lv, Tuple{Tuple{keep, same}, _}}:
      (m, (Equal.trans(Nt.Res, r1, Nt.Res.ret{Rf.Pack.of(None{}, k, Sf.Place()), Hp.State.of(m, Hp.Regs.at(r, Gc.Regs.hp(r)), g)}, Nt.Res.ret{Sv.Val.cell(Fl.Norm.of(k, None{}), Rt.Strict.fields(), False{}), Hp.State.of(m, r, g)}, eq, ret.back(m, r, g, None{}, k)), ((keep, (same, Sh.flats.top(x, m, Hp.Regs.at(r, e), g, new, old, lv))), Unit{})))

# the rest of the code after a call that gives r1
def After(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +r1: Nt.Res) -> Nt.Res:
  Nt.Res.then(r1, w => s2 => Nt.Ins.run(n, Strict.last(), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

# the locals: the pair, its label, and hp
def Locals(+t: Nt.Wd, +k: List<&2, Word(8n)>, +h: Sf.Given) -> List<&2, Nt.Wd>:
  [t, Nt.Wd.lab{k}, Nt.Wd.adr{Sf.Here.top(h)}]

def Says(+h: Sf.Given, +z: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Gives(h, z, r))

def says.eq(-h: Sf.Given, -z: Fl.Val, -b: Nat, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Says(h, z, b, n, q)) -> Says(h, z, b, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Says(h, z, b, n, _)
  g

def after.says(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +c: Maybe<&2, Fl.Val>, +r1: Nt.Res, p: Sf.Packed(x, h, k, c, Rf.Bound(x, 15n), n, r1)) -> Says(h, Fl.Norm.of(k, c), 1n+Rf.Bound(x, 15n), 1n+n, After(x, 1n+n, Locals(t, k, h), r1)):
  match p:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Says(h, Fl.Norm.of(k, c), 1n+Rf.Bound(x, 15n), 1n+n, After(x, 1n+n, Locals(t, k, h), _))
      Inl{({==}, lt)}
    case Inr{Tuple{+m, Tuple{+e2, Tuple{+e, says}}}}:
      +w = Rf.Pack.of(c, k, Sf.Place())
      +ls = {[t, Nt.Wd.lab{k}, Nt.Wd.adr{Sf.Here.top(h)}, w] : List<&2, Nt.Wd>}
      +c2 = Sf.At(h, m, Sf.Here.top(h))
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{w, Ss.Here.state(Sf.At(h, m, e2))}, e) : Says(h, Fl.Norm.of(k, c), 1n+Rf.Bound(x, 15n), 1n+n, After(x, 1n+n, Locals(t, k, h), _))
      Inr{pack.gives(x, h, c, k, m, e2, Rf.Runs(x, 1n+n, Strict.last(), ls, Sf.At(h, m, e2)),
        Equal.trans(Nt.Res, Rf.Runs(x, 1n+n, Strict.last(), ls, Sf.At(h, m, e2)), Rf.Runs(x, 1n+n, Nt.Ins.ret{Rt.L(3n)}, ls, c2), Nt.Res.ret{w, Ss.Here.state(c2)}, hp.back(x, fine, h, live0, 1n+n, m, e2, Nt.Ins.ret{Rt.L(3n)}, ls, {==}),
          Sr.run.ret(1n+n, Rt.L(3n), ls, Ss.Here.state(c2), Ss.Fix.fs(x), w, Rk.exp.loc(c2, 3n, ls, w, {==}))), says)}

# The call
# --------

def call.exps(+c: Ss.Here, +t: Nt.Wd, +k: List<&2, Word(8n)>, +h: Sf.Given, +t2: Nt.Wd, el: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.L(0n), 1n}, Locals(t, k, h)) == Some{t2} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(Ss.Here.state(c), Strict.words(), Locals(t, k, h)) == Some{Sf.Args(t2, Sf.Place(), 0n, k, True{})} : Maybe<&2, List<&2, Nt.Wd>>}:
  +ls = Locals(t, k, h)
  +a = {Nt.Wd.adr{Sf.Place()} : Nt.Wd}
  +e6 = Rk.exps.con(c, Rt.N(1n), Nil{}, ls, Nt.Wd.num{1n}, Nil{}, Rk.exp.imm(c, Nt.Wd.num{1n}, ls), Rk.exps.nil(c, ls))
  +e5 = Rk.exps.con(c, Rt.N(1n), [Rt.N(1n)], ls, Nt.Wd.num{1n}, [Nt.Wd.num{1n}], Rk.exp.imm(c, Nt.Wd.num{1n}, ls), e6)
  +e4 = Rk.exps.con(c, Rt.L(1n), [Rt.N(1n), Rt.N(1n)], ls, Nt.Wd.lab{k}, [Nt.Wd.num{1n}, Nt.Wd.num{1n}], Rk.exp.loc(c, 1n, ls, Nt.Wd.lab{k}, {==}), e5)
  +e3 = Rk.exps.con(c, Rt.N(0n), [Rt.L(1n), Rt.N(1n), Rt.N(1n)], ls, Nt.Wd.num{0n}, [Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{1n}], Rk.exp.imm(c, Nt.Wd.num{0n}, ls), e4)
  +e2 = Rk.exps.con(c, Rt.A(Sf.Place()), [Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(1n)], ls, a, [Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{1n}], Rk.exp.imm(c, a, ls), e3)
  Rk.exps.con(c, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.A(Sf.Place()), Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(1n)], ls, t2, [a, Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{1n}], el, e2)

def call.says(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Sf.Given, +live0: Sf.Ok(x, h), +c: Ss.Here, +k: List<&2, Word(8n)>, +t: Nt.Wd, +t2: Nt.Wd, +z: Maybe<&2, Fl.Val>, +el: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.L(0n), 1n}, Locals(t, k, h)) == Some{t2} : Maybe<&2, Nt.Wd>},
  p: @+q: Nat -> Sf.Packed(x, h, k, z, Rf.Bound(x, 15n), q, Sf.Fields(x, q, t2, Sf.Place(), 0n, k, True{}, c))) -> Says(h, Fl.Norm.of(k, z), 1n+Rf.Bound(x, 15n), n, Rf.Runs(x, n, Strict.call(), Locals(t, k, h), c)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +r1 = Sf.Fields(x, q, t2, Sf.Place(), 0n, k, True{}, c)
      says.eq(h, Fl.Norm.of(k, z), 1n+Rf.Bound(x, 15n), 1n+q, Rf.Runs(x, 1n+q, Strict.call(), Locals(t, k, h), c), After(x, 1n+q, Locals(t, k, h), r1),
        Sr.run.call(q, Rt.Rt.fields(), Strict.words(), Strict.last(), Locals(t, k, h), Ss.Here.state(c), Ss.Fix.fs(x), Sf.Args(t2, Sf.Place(), 0n, k, True{}), r1, call.exps(c, t, k, h, t2, el), {==}), after.says(x, fine, h, live0, q, k, t, z, r1, p(q)))

# A pair with a label
# -------------------

# the heap h itself, with hp where it is
def Self(h: Sf.Given) -> Ss.Here:
  match h:
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +k}:
      Sf.At(Sf.Given{Ss.Here{m0, r, g, new, old}, a, k}, m0, Gc.Regs.hp(r))

def heap(h: Sf.Given) -> Ss.Here:
  match h:
    case Sf.Given{h0, _, _}:
      h0

def self.eq(h: Sf.Given) -> {Self(h) == heap(h) : Ss.Here}:
  match h:
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, _, _}:
      Equal.cong(Gc.Regs, Ss.Here, s => Ss.Here{m0, s, g, new, old}, Hp.Regs.at(r, Gc.Regs.hp(r)), r, Rn.at.self(r))

def ok.live(-x: Ss.Fix, h: Sf.Given, live0: Sf.Ok(x, h)) -> Ss.Here.live(x, heap(h)):
  match h live0:
    case Sf.Given{_, _, _} Tuple{lv, _}:
      lv

def self.live(+x: Ss.Fix, +h: Sf.Given, live0: Sf.Ok(x, h)) -> Ss.Here.live(x, Self(h)):
  %Equal.sym(Ss.Here, Self(h), heap(h), self.eq(h)) : Ss.Here.live(x, _)
  ok.live(x, h, live0)

def self.holds(+h: Sf.Given, +z: Gc.Tree, +w: Nt.Wd, hw: Ss.Here.holds(heap(h), z, w)) -> Ss.Here.holds(Self(h), z, w):
  %Equal.sym(Ss.Here, Self(h), heap(h), self.eq(h)) : Ss.Here.holds(_, z, w)
  hw

def top.low(+x: Ss.Fix, fine: Ss.Fix.fine(x), h: Sf.Given, live0: Sf.Ok(x, h)) -> Gc.Le(Nu.n24(), Sf.Here.top(h)):
  match x fine h live0:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, _, _} Tuple{lv, _}:
      Sf.hp.low(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, lv)))

# Rt.fields starts with no field, and the pairs of b0 in the word at j
def fields.start(+x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +k: List<&2, Word(8n)>, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +j: Sv.Ad, +hj: Ss.Here.holds(Self(h), Re.Tree.of(b0), Sv.Val.word(b0, j))) ->
  Sf.Packed(x, h, k, Ds.Strict.fields(15n, b0), Rf.Bound(x, 15n), n, Sf.Fields(x, n, Sv.Val.word(b0, j), Sf.Place(), 0n, k, True{}, Self(h))):
  match h:
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +i}:
      +h1 = {Sf.Given{Ss.Here{m0, r, g, new, old}, a, i} : Sf.Given}
      +fl = {(self.live(x, h1, live0), ((Ah.keeps.refl(m0, new, old), {==}), Unit{})) : Sf.Filled(x, h1, m0, Gc.Regs.hp(r), Fl.Val.nil{})}
      %Rn.total.nil(Ds.Strict.fields(15n, b0)) : Sf.Packed(x, h1, k, _, Rf.Bound(x, 15n), n, Sf.Fields(x, n, Sv.Val.word(b0, j), Sf.Place(), 0n, k, True{}, Self(h1)))
      Sf.fields.at(15n, b0, j, n, x, fine, h1, live0, top.low(x, fine, h1, live0), k, m0, Fl.Val.nil{}, {==}, fl, {==}, tb, gb, hj)

def rest.says(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})),
  o: Hp.Ex(Nt.Wd, y1 => Gc.And({Nt.State.exp(Ss.Here.state(Self(h)), Nt.Exp.load{Rt.L(0n), 1n}, Locals(t, k, h)) == Some{y1} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(Self(h), Re.Tree.of(b0), y1)))) -> Says(h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, Rf.Runs(x, n, Strict.call(), Locals(t, k, h), Self(h))):
  (+t2, (el, +h2)) = o
  call.says(n, x, fine, h, live0, Self(h), k, t, t2, Ds.Strict.fields(15n, b0), el, +q => Rf.by.word(b0, t2, Self(h), w => Sf.Packed(x, h, k, Ds.Strict.fields(15n, b0), Rf.Bound(x, 15n), q, Sf.Fields(x, q, w, Sf.Place(), 0n, k, True{}, Self(h))), Sv.tree.word(Re.Tree.of(b0), Self(h), t2, Sp.tree.value(b0), h2), h2,
    +j => +hj => fields.start(x, fine, h, live0, q, k, b0, tb, gb, j, hj)))

# hp goes to the local 2, and stays
def open.run(+x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd) -> {Rf.Runs(x, n, Strict.open(), [t, Nt.Wd.lab{k}], heap(h)) == Rf.Runs(x, n, Strict.call(), Locals(t, k, h), Self(h)) : Nt.Res}:
  match h:
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +i}:
      +h1 = {Sf.Given{Ss.Here{m0, r, g, new, old}, a, i} : Sf.Given}
      +set = {Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), Strict.call()} : Nt.Ins}
      Equal.trans(Nt.Res, Rf.Runs(x, n, Strict.open(), [t, Nt.Wd.lab{k}], heap(h1)), Rf.Runs(x, n, set, Locals(t, k, h1), heap(h1)), Rf.Runs(x, n, Strict.call(), Locals(t, k, h1), Self(h1)),
        Sr.run.let(n, Rt.Reg(Nt.Reg.hp()), set, [t, Nt.Wd.lab{k}], Hp.State.of(m0, r, g), Ss.Fix.fs(x), Nt.Wd.adr{Gc.Regs.hp(r)}, Rn.reg.hp(m0, r, g, [t, Nt.Wd.lab{k}])),
        (%self.eq(h1) : {Rf.Runs(x, n, set, Locals(t, k, h1), _) == Rf.Runs(x, n, Strict.call(), Locals(t, k, h1), Self(h1)) : Nt.Res}; hp.back(x, fine, h1, live0, n, m0, Gc.Regs.hp(r), Strict.call(), Locals(t, k, h1), {==})))

# LAW: a pair with the label k and the rest b0 gives the constructor of the fields of b0
def lab.says(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})),
  +hw: Ss.Here.holds(heap(h), Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b0}), t)) -> Says(h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, Rf.Runs(x, n, Strict.open(), [t, Nt.Wd.lab{k}], heap(h))):
  +ls = Locals(t, k, h)
  says.eq(h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, Rf.Runs(x, n, Strict.open(), [t, Nt.Wd.lab{k}], heap(h)), Rf.Runs(x, n, Strict.call(), ls, Self(h)), open.run(x, fine, h, live0, n, k, t),
    rest.says(x, fine, h, live0, n, k, t, b0, tb, gb,
      Sh.load(x, fine, Self(h), self.live(x, h, live0), Nt.Cell.pair{Bk.Quan.Q1{}}, {==}, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b0}), Re.Pair.trees(Re.Tree.of(Fl.Val.lab{k}), Re.Tree.of(b0)), t, self.holds(h, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b0}), t, hw), 1n, Re.Tree.of(b0), {==}, Sp.tree.value(b0), Rt.L(0n), ls, Rk.exp.loc(Self(h), 0n, ls, t, {==}))))

# Each value
# ----------

def odd.says(+x: Ss.Fix, h: Sf.Given, +live0: Sf.Ok(x, h), +b: Nat, +n: Nat, +r: Nt.Res, e: {r == Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, Ss.Here.state(heap(h))} : Nt.Res}) -> Says(h, Fl.Val.odd{Rf.Unit.name()}, b, n, r):
  match h live0:
    case Sf.Given{+h0, +a, +k} Tuple{live, _}:
      Inr{odd.gives(x, h0, live, a, k, r, e)}

def steps.most(+x: Ss.Fix, -h: Sf.Given, -z: Fl.Val, +n: Nat, -r: Nt.Res, g: Says(h, z, 1n+Rf.Bound(x, 15n), n, r)) -> Says(h, z, Ss.Helper.steps(x), n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, 1n+Rf.Bound(x, 15n), Ss.Helper.steps(x), lt, Y.le.right(Nu.n33(), Nu.n64(), Ss.Far(x), {==})))}
    case Inr{o}:
      Inr{o}

# the first component is no label
def first.no(+x: Ss.Fix, +h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +w: Nt.Wd, +v: Nt.Wd, no: {Nt.Test.run(Nt.Test.is_lab{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Says(h, Fl.Val.odd{Rf.Unit.name()}, 1n+Rf.Bound(x, 15n), n, Rf.Runs(x, n, Strict.rest(), [w, v], heap(h))):
  +c = heap(h)
  odd.says(x, h, live0, 1n+Rf.Bound(x, 15n), n, Rf.Runs(x, n, Strict.rest(), [w, v], c), Equal.trans(Nt.Res, Rf.Runs(x, n, Strict.rest(), [w, v], c), Rf.Runs(x, n, Strict.no(), [w, v], c), Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, Ss.Here.state(c)},
    loc.if(x, n, False{}, Nt.Test.is_lab{}, 1n, Strict.open(), Strict.no(), [w, v], v, c, {==}, no), no.run(x, n, [w, v], c)))

# the first component a0 is in the word of a0 at i
def first.says(a0: Fl.Val, +i: Sv.Ad, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +t: Nt.Wd, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +hw: Ss.Here.holds(heap(h), Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), t)) ->
  Says(h, Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), 1n+Rf.Bound(x, 15n), n, Rf.Runs(x, n, Strict.rest(), [t, Sv.Val.word(a0, i)], heap(h))):
  match a0:
    case Fl.Val.lab{+k}:
      +ls = {[t, Nt.Wd.lab{k}] : List<&2, Nt.Wd>}
      says.eq(h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, Rf.Runs(x, n, Strict.rest(), ls, heap(h)), Rf.Runs(x, n, Strict.open(), ls, heap(h)), loc.if(x, n, True{}, Nt.Test.is_lab{}, 1n, Strict.open(), Strict.no(), ls, Nt.Wd.lab{k}, heap(h), {==}, {==}),
        lab.says(x, fine, h, live0, n, k, t, b0, tb, gb, hw))
    case Fl.Val.rfl{}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.rfl{}, i), Sv.test.label(Fl.Val.rfl{}, i, Nt.Wd.none{}, ta))
    case Fl.Val.opq{}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.opq{}, i), Sv.test.label(Fl.Val.opq{}, i, Nt.Wd.none{}, ta))
    case Fl.Val.tup{+q2, +c1, +c2}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.tup{q2, c1, c2}, i), Sv.test.label(Fl.Val.tup{q2, c1, c2}, i, Nt.Wd.none{}, ta))
    case Fl.Val.ctor{+k0, +vs0}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.ctor{k0, vs0}, i), Sv.test.label(Fl.Val.ctor{k0, vs0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.nat{+n0}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.nat{n0}, i), Sv.test.label(Fl.Val.nat{n0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.u32{+u0}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.u32{u0}, i), Sv.test.label(Fl.Val.u32{u0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.word{+n0, +w0}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.word{n0, w0}, i), Sv.test.label(Fl.Val.word{n0, w0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.odd{+k0}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.odd{k0}, i), Sv.test.label(Fl.Val.odd{k0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.fun{+f0, +vs0}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.fun{f0, vs0}, i), Sv.test.label(Fl.Val.fun{f0, vs0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.exp{+f0, +vs0}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.exp{f0, vs0}, i), Sv.test.label(Fl.Val.exp{f0, vs0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.nil{}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.nil{}, i), Sv.test.label(Fl.Val.nil{}, i, Nt.Wd.none{}, ta))
    case Fl.Val.con{+c1, +c2}:
      first.no(x, h, live0, n, t, Sv.Val.word(Fl.Val.con{c1, c2}, i), Sv.test.label(Fl.Val.con{c1, c2}, i, Nt.Wd.none{}, ta))

def tup.says(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +j: Sv.Ad, +a0: Fl.Val, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +hw: Ss.Here.holds(heap(h), Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)),
  o: Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(heap(h)), Nt.Exp.load{Rt.L(0n), 0n}, [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)]) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(heap(h), Re.Tree.of(a0), v)))) ->
  Says(h, Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), Ss.Helper.steps(x), n, Strict(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j), heap(h))):
  (+v, (ld, +hv)) = o
  +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)
  +z = Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0})
  +c = heap(h)
  steps.most(x, h, z, n, Strict(x, n, w, c), says.eq(h, z, 1n+Rf.Bound(x, 15n), n, Strict(x, n, w, c), Rf.Runs(x, n, Strict.rest(), [w, v], c), pair.run(x, n, w, c, v, {==}, ld),
    Rf.by.word(a0, v, c, u => Says(h, z, 1n+Rf.Bound(x, 15n), n, Rf.Runs(x, n, Strict.rest(), [w, u], c)), Sv.tree.word(Re.Tree.of(a0), c, v, Sp.tree.value(a0), hv), hv, +i => +hi => first.says(a0, i, x, fine, h, live0, n, w, b0, ta, tb, gb, hw))))

# a value that is no pair of the quantity Q1. b: its quantity is Q2
def none.says(+b: Bool, +x: Ss.Fix, +h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +w: Nt.Wd, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  Says(h, Fl.Val.odd{Rf.Unit.name()}, Ss.Helper.steps(x), n, Strict(x, n, w, heap(h))):
  odd.says(x, h, live0, Ss.Helper.steps(x), n, Strict(x, n, w, heap(h)), none.run(b, x, n, w, heap(h), t1, t2))

def value.says(v: Fl.Val, +j: Sv.Ad, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Sf.Given, +live0: Sf.Ok(x, h), +n: Nat, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +hw: Ss.Here.holds(heap(h), Re.Tree.of(v), Sv.Val.word(v, j))) ->
  Says(h, Ds.Val.strict(v), Ss.Helper.steps(x), n, Strict(x, n, Sv.Val.word(v, j), heap(h))):
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)
      tup.says(x, fine, h, live0, n, j, a0, b0, Rf.tup.a(a0, b0, good), Rf.tup.b(a0, b0, good), Rf.tup.gb(a0, b0, good), hw,
        Sh.load(x, fine, heap(h), ok.live(x, h, live0), Nt.Cell.pair{Bk.Quan.Q1{}}, {==}, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), Re.Pair.trees(Re.Tree.of(a0), Re.Tree.of(b0)), w, hw, 0n, Re.Tree.of(a0), {==}, Sp.tree.value(a0), Rt.L(0n), [w], Rk.exp.loc(heap(h), 0n, [w], w, {==})))
    case Fl.Val.tup{Bk.Quan.Q2{}, +a0, +b0}:
      none.says(True{}, x, h, live0, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, j), {==}, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +a0, +b0}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, j), {==}, {==})
    case Fl.Val.lab{+k0}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.lab{k0}, j), {==}, {==})
    case Fl.Val.rfl{}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.rfl{}, j), Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.opq{}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.opq{}, j), Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.ctor{+k0, +vs0}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.ctor{k0, vs0}, j), Rf.quan.no(Fl.Val.ctor{k0, vs0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.ctor{k0, vs0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.nat{+n0}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.nat{n0}, j), Rf.quan.no(Fl.Val.nat{n0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.nat{n0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.u32{+u0}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.u32{u0}, j), Rf.quan.no(Fl.Val.u32{u0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.u32{u0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.word{+n0, +w0}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.word{n0, w0}, j), Rf.quan.no(Fl.Val.word{n0, w0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.word{n0, w0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.odd{+k0}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.odd{k0}, j), Rf.quan.no(Fl.Val.odd{k0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.odd{k0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.fun{+f0, +vs0}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.fun{f0, vs0}, j), Rf.quan.no(Fl.Val.fun{f0, vs0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.fun{f0, vs0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.exp{+f0, +vs0}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.exp{f0, vs0}, j), Rf.quan.no(Fl.Val.exp{f0, vs0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.exp{f0, vs0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.nil{}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.nil{}, j), Rf.quan.no(Fl.Val.nil{}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.nil{}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.con{+c1, +c2}:
      none.says(False{}, x, h, live0, n, Sv.Val.word(Fl.Val.con{c1, c2}, j), Rf.quan.no(Fl.Val.con{c1, c2}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.con{c1, c2}, Bk.Quan.Q2{}, j, term, {==}))

# FACT: Rt.strict, with any words that it does not write (Ds.Here.apart)
def strict.apart(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +w: Nt.Wd,
  +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat) ->
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, Rt.Rt.strict(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ss.Helper.run(x, n, Rt.Rt.strict(), [w], h) == Nt.Res.ret{Sv.Val.cell(Ds.Val.strict(v), Rt.Strict.fields(), False{}), Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res},
      Gc.And(Ds.Here.keeps(h, m, a, k), Ds.Here.fields(h, Ds.Val.strict(v), m, Rt.Strict.fields()))))):
  Rf.by.word(v, w, h, w0 => Says(Sf.Given{h, a, k}, Ds.Val.strict(v), Ss.Helper.steps(x), n, Strict(x, n, w0, h)), Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds), holds,
    +j => +hj => value.says(v, j, x, fine, Sf.Given{h, a, k}, (live, (spare, past)), n, term, good, hj))

def Ds.strict(x, fine, h, live, spare, v, term, good, other, w, holds, a, past, k, n):
  strict.apart(x, fine, h, live, spare, v, term, good, other, w, holds, a, k, Ds.past.apart(h, a, k, past), n)
