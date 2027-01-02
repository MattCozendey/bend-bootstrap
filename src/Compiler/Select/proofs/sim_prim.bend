# selection: the operations of numbers
# ====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/limits.bend as L
import ../../../Shared/proofs/counts.bend as Ct
import ../../../Shared/proofs/divide.bend as Dv
import ../../Native/impl.bend as Nt
import ../../Native/proofs/calc.bend as Nc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_num.bend as Su
import ./sim_good.bend as Sg
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So
import ./sim_memory.bend as Sm
import ../../../Shared/f32.bend as F32
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By

# Numbers that a word holds
# -------------------------

def Number.good(z: Nt.Number) -> Bool:
  match z:
    case Nt.Number.nat{n}:
      Nt.Nat.fits(n)
    case Nt.Number.u32{_}:
      True{}
    case Nt.Number.word{n, _}:
      Nat.is_le(n, 32n)

def sub.le(a: Nat, b: Nat) -> Ss.T(Nat.is_le(Nat.sub(a, b), a)):
  match a b:
    case +a0 0n:
      By.nat(a0, a2 => Ss.T(Nat.is_le(Nat.sub(a2, 0n), a2)), {==}, +p2 => K.le.refl(1n+p2))
    case 0n 1n+_:
      {==}
    case 1n+(+p) 1n+(+r):
      K.le.succ(Nat.sub(p, r), p, sub.le(p, r))

def if.good(b: Bool, +y: Nt.Number, h: {b == True{} : Bool} -> Ss.T(Number.good(y))) -> K.All(Nt.Number, Nt.Number.if(b, y), z => Ss.T(Number.good(z))):
  match b:
    case True{}: h({==})
    case False{}: Unit{}

def flo.good(two: Bool, +o: F32.Flo, x: Maybe<&2, Word(32n)>, y: Maybe<&2, Word(32n)>) -> K.All(Nt.Number, Nt.Flo.number(two, o, x, y), z => Ss.T(Number.good(z))):
  match two x y:
    case True{} Some{_} Some{_}: {==}
    case True{} Some{_} None{}: Unit{}
    case True{} None{} Some{_}: Unit{}
    case True{} None{} None{}: Unit{}
    case False{} Some{_} _: {==}
    case False{} None{} _: Unit{}

# whether the number that a t takes is good
def Arg.good(t: Nt.Arg, v: Nt.Arg.Of(t)) -> Bool:
  match t v:
    case Nt.Arg.nat{} n: Nt.Nat.fits(n)
    case Nt.Arg.word{} Nt.Bits{n, _}: Nat.is_le(n, 32n)
    case _ _: True{}

# an operation that does not grow gives a good number for a good one
def value.good(p: Nt.Prim, a: Nt.Arg.Of(Nt.Prim.first(p)), b: Nt.Arg.Of(Nt.Prim.second(p)), small: {Sl.Prim.grows(p) == False{} : Bool}, +good: Ss.T(Arg.good(Nt.Prim.first(p), a))) -> K.All(Nt.Number, Nt.Prim.value(p, a, b), z => Ss.T(Number.good(z))):
  match p a b:
    case Nt.Prim.nat_add{} +a +b: K.ft(Ss.T(Nt.Nat.fits(Nat.add(a, b))), small)
    case Nt.Prim.nat_mul{} +a +b: K.ft(Ss.T(Nt.Nat.fits(Nat.mul(a, b))), small)
    case Nt.Prim.nat_double{} +a _: K.ft(Ss.T(Nt.Nat.fits(Nat.double(a))), small)
    case Nt.Prim.nat_sub{} +a +b: L.fits.le(Nat.sub(a, b), a, sub.le(a, b), good)
    case Nt.Prim.nat_div{} +a +b: L.fits.le(Nat.div(a, b), a, Dv.div.le(a, b), good)
    case Nt.Prim.nat_mod{} +a +b: L.fits.le(Nat.mod(a, b), a, Dv.mod.le(a, b), good)
    case Nt.Prim.nat_pred{} 0n _: Unit{}
    case Nt.Prim.nat_pred{} 1n+(+a) _: L.fits.le(a, 1n+a, Sg.le.one(a), good)
    case Nt.Prim.u32_to_nat{} a _: L.fits.u32(a)
    case Nt.Prim.u32_count{+c} +a _: Ct.fits(c, a)
    case Nt.Prim.u32_fit{+m} U32{+w} _: if.good(Nat.is_le(m, 32n), Nt.Number.word{m, Sd.Word.resize(32n, m, w)}, h => h)
    case Nt.Prim.word_u32{+m} Nt.Bits{+n, +w} _: if.good(Nat.is_eq(m, n), Nt.Number.u32{U32{Sd.Word.resize(n, 32n, w)}}, _ => {==})
    case Nt.Prim.word_nat{+m} Nt.Bits{+n, +w} _: if.good(Nat.is_eq(m, n), Nt.Number.nat{Word.to_nat(n, w)}, _ => L.fits.back(Word.to_nat(n, w), (%K.le.sub(n, 32n, good) : Ss.T(N.fits(_, Word.to_nat(n, w))); N.fits.more(n, Nat.sub(32n, n), Word.to_nat(n, w), Dou.fits.to(n, w)))))
    case Nt.Prim.u32_word{} U32{_} _: {==}
    case Nt.Prim.word_tail{_} Nt.Bits{0n, _} _: Unit{}
    case Nt.Prim.word_tail{+m} Nt.Bits{1n+(+n), WCon{_, +w}} _: if.good(Nat.is_eq(m, n), Nt.Number.word{n, w}, _ => Sg.le.pred(n, 32n, good))
    case Nt.Prim.f32{+o} +x y: {\{True: y0 => flo.good(True{}, o, Nt.Number.float(x), Nt.Number.float(y0)); \{False: _ => flo.good(False{}, o, Nt.Number.float(x), None{}); \{}}} : @two2: Bool -> @y2: Nt.Arg.Of(Bool.pick(Nt.Arg, two2, Nt.Arg.number{}, Nt.Arg.none{})) -> K.All(Nt.Number, Nt.Flo.value(two2, o, x, y2), z3 => Ss.T(Number.good(z3)))}(F32.Flo.is_two(o), y)
    case Nt.Prim.u32_add{} _ _: {==}
    case Nt.Prim.u32_sub{} _ _: {==}
    case Nt.Prim.u32_mul{} _ _: {==}
    case Nt.Prim.u32_div{} _ _: {==}
    case Nt.Prim.u32_mod{} _ _: {==}
    case Nt.Prim.u32_and{} _ _: {==}
    case Nt.Prim.u32_or{} _ _: {==}
    case Nt.Prim.u32_xor{} _ _: {==}
    case Nt.Prim.u32_not{} _ _: {==}
    case Nt.Prim.u32_inc{} _ _: {==}
    case Nt.Prim.u32_shl{} _ _: {==}
    case Nt.Prim.u32_shr{} _ _: {==}
    case Nt.Prim.u32_shln{} _ _: {==}
    case Nt.Prim.u32_shrn{} _ _: {==}
    case Nt.Prim.u32_from_nat{} _ _: {==}

# one that grows gives a Nat
def Grows(b: Bool, P: Type) -> Type:
  match b:
    case True{}: P
    case False{}: Unit

def grows.get(b: Bool, -P: Type, h: Ss.T(b), g: Grows(b, P)) -> P:
  match b:
    case True{}: g
    case False{}: K.ff(P, h)

# the number of a value
def number.good(v: Fl.Val, +z: Nt.Number, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), e: {Fl.Val.number(v) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match v:
    case Fl.Val.lab{_}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Fl.Val.rfl{}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Fl.Val.opq{}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Fl.Val.tup{_, _, _}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Fl.Val.ctor{_, _}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Fl.Val.nat{+n1}:
      %K.some.inj(Nt.Number, Nt.Number.nat{n1}, z, e) : Ss.T(Number.good(_))
      good
    case Fl.Val.u32{+u1}:
      %K.some.inj(Nt.Number, Nt.Number.u32{u1}, z, e) : Ss.T(Number.good(_))
      {==}
    case Fl.Val.word{+n1, +w1}:
      %K.some.inj(Nt.Number, Nt.Number.word{n1, w1}, z, e) : Ss.T(Number.good(_))
      good
    case Fl.Val.odd{_}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Fl.Val.fun{_, _}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Fl.Val.exp{_, _}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Fl.Val.nil{}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Fl.Val.con{_, _}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)

def number.flat(z: Nt.Number, h: Ss.T(Number.good(z))) -> Ss.T(Fl.Val.is_flat(Fl.Number.val(z))):
  match z:
    case Nt.Number.nat{_}:
      h
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      h

# the operation on the words of u and v
def prim.run(+p: Nt.Prim, +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +y: Nt.Number, +z: Nt.Number, en: {Fl.Val.number(u) == Some{y} : Maybe<&2, Nt.Number>}, second: Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)),
  e: {Nt.Prim.run(p, y, Fl.Number.or(Fl.Val.number(v))) == Some{z} : Maybe<&2, Nt.Number>}) -> {Nt.Op.run(Nt.Op.prim{p}, Sv.Val.word(u, i), Sv.Val.word(v, j)) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.calc(Nt.Op.prim{p}, Sv.Val.word(u, i), Sv.Val.word(v, j)), Some{Nt.Number.wd(z)},
    Nc.prim.calc(p, Sv.Val.word(u, i), Sv.Val.word(v, j), y, Fl.Number.or(Fl.Val.number(v)), z, Su.number.is(u, i, y, en), Su.second.word(Nt.Prim.is_two(p), v, j, second), e)) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, _, w => Nt.Wd.fit(w)) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}
  {==}

# The code
# --------

def prim.point(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +z: Nt.Number, +good: Ss.T(Number.good(z)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Sl.Wd.of(Fl.Number.val(z))), Ss.Here.state(h), Ss.Fix.fs(x))):
  Sa.bind.point(x, n, d, 0n, room, env, k, m, ls, h, e, fs, at, Fl.Number.val(z), h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h), Sl.Wd.of(Fl.Number.val(z)), Sp.flat.holds(Fl.Number.val(z), h, number.flat(z, good)), Sp.flat.good(Fl.Number.val(z), number.flat(z, good)), ih)

# a number that a word holds, in a new local
def prim.fits(grows: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +z: Nt.Number, +good: Ss.T(Number.good(z)), +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Some{Sl.Wd.of(Fl.Number.val(z))} : Maybe<&2, Nt.Wd>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(grows, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match grows:
    case False{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(grows, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Sl.Wd.of(Fl.Number.val(z))), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), Sl.Wd.of(Fl.Number.val(z)), g),
        prim.point(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, z, good, ih))
    case True{}:
      +w = Sl.Wd.of(Fl.Number.val(z))
      +c2 = {Sl.Prim.ins(grows, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))) : Nt.Ins}
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(grows, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)),
        Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(grows, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c2, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, c2, ls, Ss.Here.state(h), Ss.Fix.fs(x), w, g),
          St.run.one(n, False{}, Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Ins.memory(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), h, Ss.Fix.fs(x), w, Sa.at.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h), {\{Nt.Number.nat: _ => good2 => {==}; \{Nt.Number.u32: \{U32: _ => good2 => {==}; \{}}; \{Nt.Number.word: _ => _ => good2 => {==}; \{}}}} : @z2: Nt.Number -> @good2: Ss.T(Number.good(z2)) -> {Nt.Test.run(Nt.Test.none{}, Sl.Wd.of(Fl.Number.val(z2)), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}}(z, good))),
        prim.point(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, z, good, ih))

# the run is too short for the end, or there is no more memory
def More.or(+x: Ss.Fix, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Sn.Code.steps(x), n, r), Ss.Ends.memory(x, t, r))

# either end, as one of a step
def more.lift(+x: Ss.Fix, +n: Nat, +t: Fl.Step, +u: Fl.Step, +r: Nt.Res, h: More.or(x, n, t, r)) -> Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, u, r), Ss.Ends.memory(x, t, r)):
  match h:
    case Inl{_}:
      Inl{Inr{Inr{h}}}
    case Inr{_}:
      h

def Inv(+p: Nt.Prim, +m1: Maybe<&2, Nt.Number>, +y2: Nt.Number, +t: Fl.Val) -> Data:
  Hp.Ex(Nt.Number, y => Hp.Ex(Nt.Number, z => Gc.And({m1 == Some{y} : Maybe<&2, Nt.Number>}, Gc.And({Nt.Prim.run(p, y, y2) == Some{z} : Maybe<&2, Nt.Number>}, {Fl.Number.val(z) == t : Fl.Val}))))

# the numbers of an operation that has a result
def inv(m1: Maybe<&2, Nt.Number>, +p: Nt.Prim, +y2: Nt.Number, +t: Fl.Val, e: {Maybe.bind(&2, Nt.Number, Fl.Val, m1, x => Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, x, y2))) == Some{t} : Maybe<&2, Fl.Val>}) -> Inv(p, m1, y2, t):
  match m1:
    case Some{+y}:
      By.maybe.of(Nt.Number, Nt.Prim.run(p, y, y2), r => @e2: {Maybe.map(&2, Nt.Number, Fl.Val, z2 => Fl.Number.val(z2), r) == Some{t} : Maybe<&2, Fl.Val>} -> Inv(p, Some{y}, y2, t), +er => e2 => K.none.some(Fl.Val, Inv(p, Some{y}, y2, t), t, e2), +z2 => +er => e2 => (y, (z2, ({==}, (er, K.some.inj(Fl.Val, Fl.Number.val(z2), t, e2))))))(e)
    case None{}:
      K.none.some(Fl.Val, Inv(p, m1, y2, t), t, e)

def second.is(+p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +v: Fl.Val, +ev: {Fl.Atom.val(e, b) == Some{v} : Maybe<&2, Fl.Val>}, h: Ss.T(Fl.Second.is_fine(Nt.Prim.is_two(p), e, b))) -> Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)):
  %ev : Ss.T(Su.Second.ok(Nt.Prim.is_two(p), Sw.Val.or(_)))
  %Sw.second.eq(Nt.Prim.is_two(p), e, b) : Ss.T(_)
  h

# s goes to f(v), or memory ends
def with.large(-x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, -m: Maybe<&2, Fl.Val>, -b: Bool, -f: Fl.Val -> Fl.Step, -r: Nt.Res, o: So.Has(Ss.Fix.bs(x), s, m, b, f),
  go: @+v: Fl.Val -> {m == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(b) -> Gc.Alt(Ss.Ends(x, y, k, n, f(v), r), Ss.Ends.memory(x, Fl.Step.next{s}, r))) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{fine, es}}}}:
      {\{Inl: h => Sn.ends.go(x, y, k, n, s, f(v), r, r, es, {==}, h); \{Inr: h => Inr{Inr{Inr{Inl{h}}}}; \{}}} : @i2: Gc.Alt(Ss.Ends(x, y, k, n, f(v), r), Ss.Ends.memory(x, Fl.Step.next{s}, r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r)}(go(v, ev, fine))

def sim.prim(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p0: Sp.Pt, +at: Sp.At(x, p0, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.prim{p, a, b})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.prim{p, a, b}, d}, p0):
  match p0:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), 0n, i => Sl.Op.ins(Fl.Op.prim{p, a, b}, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.large(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.prim{p, a, b}, e), Fl.Op.is_fine(Fl.Op.prim{p, a, b}, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.prim{p, a, b}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          So.has.step(Fl.Op.run(Fl.Op.prim{p, a, b}, e), Fl.Op.is_fine(Fl.Op.prim{p, a, b}, e), Ss.Fix.bs(x), s, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, {==}, {==}),
          +t => +ev => +terms => {\{Tuple: +u => \{Tuple: +v4 => \{Tuple: +e1 => \{Tuple: +e2 => e3 => {\{Tuple: +i6 => \{Tuple: o1 => \{Tuple: +g1 => _ => \{Tuple: +j => \{Tuple: _ => \{Tuple: +g2 => _ => \{Tuple: +y2 => \{Tuple: +z => \{Tuple: +en => \{Tuple: +er => +q4 => (%q4 : Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), Ss.Ends.memory(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))); By.bool.of(Number.good(z), b0 => Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), Ss.Ends.memory(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))), +eb => Inl{prim.fits(Sl.Prim.grows(p), x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, z, eb, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls), Nt.Wd.fit(Nt.Number.wd(z)), Some{Sl.Wd.of(Fl.Number.val(z))}, So.op.two(h, Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ls, Sv.Val.word(u, i6), Sv.Val.word(v4, j), Nt.Wd.fit(Nt.Number.wd(z)), g1, g2, prim.run(p, u, v4, i6, j, y2, z, en, second.is(p, a, b, e, v4, e2, terms), er)), (%Equal.sym(Nt.Wd, Nt.Number.wd(z), Sl.Wd.of(Fl.Number.val(z)), {\{Nt.Number.nat: +n1 => h2 => (%Equal.sym(Bool, Nt.Nat.fits(n1), True{}, h2) : {Nt.Wd.nat.if(_, n1) == Nt.Wd.nat{n1} : Nt.Wd}; {==}); \{Nt.Number.u32: \{U32: _ => h2 => {==}; \{}}; \{Nt.Number.word: _ => _ => h2 => {==}; \{}}}} : @z2: Nt.Number -> @h2: Ss.T(Number.good(z2)) -> {Nt.Number.wd(z2) == Sl.Wd.of(Fl.Number.val(z2)) : Nt.Wd}}(z, eb)) : {Nt.Wd.fit(_) == Some{Sl.Wd.of(Fl.Number.val(z))} : Maybe<&2, Nt.Wd>}; {\{Nt.Number.nat: +n12 => h3 => (%Equal.sym(Bool, Nt.Nat.fits(n12), True{}, h3) : {Nt.Op.fit(_, Nt.Wd.nat{n12}) == Some{Nt.Wd.nat{n12}} : Maybe<&2, Nt.Wd>}; {==}); \{Nt.Number.u32: \{U32: _ => h3 => {==}; \{}}; \{Nt.Number.word: +n12 => +w1 => h3 => (%Equal.sym(Bool, Nat.is_le(n12, 32n), True{}, h3) : {Nt.Op.fit(_, Nt.Wd.word{n12, w1}) == Some{Nt.Wd.word{n12, w1}} : Maybe<&2, Nt.Wd>}; {==}); \{}}}} : @z4: Nt.Number -> @h3: Ss.T(Number.good(z4)) -> {Nt.Wd.fit(Sl.Wd.of(Fl.Number.val(z4))) == Some{Sl.Wd.of(Fl.Number.val(z4))} : Maybe<&2, Nt.Wd>}}(z, eb))), ih)}, +eb => more.lift(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), By.bool.of(Sl.Prim.grows(p), g0 => More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), +eg => (%Equal.sym(Bool, Sl.Prim.grows(p), True{}, eg) : More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(_, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); {\{Tuple: +i4 => +q3 => {\{Zero: +at2 => (+c2 = {Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))) : Nt.Ins}; Inl{(Equal.trans(Nt.Res, Nt.Ins.run(0n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(0n, c2, Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.more{}, Sr.run.let(0n, Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, c2, ls, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls), Nt.Wd.fit(Nt.Wd.nat.if(Nt.Nat.fits(i4), i4)), Some{Nt.Wd.none{}}, (%q3 : {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Nt.Wd.fit(Nt.Number.wd(_)) : Maybe<&2, Nt.Wd>}; So.op.two(h, Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ls, Sv.Val.word(u, i6), Sv.Val.word(v4, j), Nt.Wd.fit(Nt.Number.wd(z)), g1, g2, prim.run(p, u, v4, i6, j, y2, z, en, second.is(p, a, b, e, v4, e2, terms), er))), (%Equal.sym(Bool, Nt.Nat.fits(i4), False{}, (%q3 : {Number.good(_) == False{} : Bool}; eb)) : {Nt.Wd.fit(Nt.Wd.nat.if(_, i4)) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}; {==}))), Equal.trans(Nt.Res, Nt.Ins.run(0n, c2, Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(0n, Sl.Ins.memory(), Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.more{}, St.run.one(0n, True{}, Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Ins.memory(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Nt.Wd.none{}), h, Ss.Fix.fs(x), Nt.Wd.none{}, Sa.at.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at2, Nt.Wd.none{}, h), {==}), {==})), {==})}); \{Succ: q2 => \{Tuple: +lv => +w2148 => (+c2 = {Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))) : Nt.Ins}; Inr{Sm.memory.of(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(1n+q2, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+q2, Sl.Ins.memory(), Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Nt.Ins.run(1n+q2, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+q2, c2, Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+q2, Sl.Ins.memory(), Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(1n+q2, Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, c2, ls, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls), Nt.Wd.fit(Nt.Wd.nat.if(Nt.Nat.fits(i4), i4)), Some{Nt.Wd.none{}}, (%q3 : {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Nt.Wd.fit(Nt.Number.wd(_)) : Maybe<&2, Nt.Wd>}; So.op.two(h, Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ls, Sv.Val.word(u, i6), Sv.Val.word(v4, j), Nt.Wd.fit(Nt.Number.wd(z)), g1, g2, prim.run(p, u, v4, i6, j, y2, z, en, second.is(p, a, b, e, v4, e2, terms), er))), (%Equal.sym(Bool, Nt.Nat.fits(i4), False{}, (%q3 : {Number.good(_) == False{} : Bool}; eb)) : {Nt.Wd.fit(Nt.Wd.nat.if(_, i4)) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}; {==}))), St.run.one(1n+q2, True{}, Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Ins.memory(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Nt.Wd.none{}), h, Ss.Fix.fs(x), Nt.Wd.none{}, Sa.at.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, (lv, w2148), Nt.Wd.none{}, h), {==})), Sm.jump.memory(x, h, fine, lv, q2, Nt.Wds.snoc(ls, Nt.Wd.none{})), Inr{(0n, (Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}, ({==}, (i4, ((%q3 : {Number.good(_) == False{} : Bool}; eb), (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Op.run(Fl.Op.prim{p, a, b}, e), Some{Fl.Val.nat{i4}}, (%q3 : {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{Fl.Number.val(_)} : Maybe<&2, Fl.Val>}; (%Equal.sym(Fl.Val, Fl.Number.val(z), t, q4) : {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{_} : Maybe<&2, Fl.Val>}; ev))) : Gc.Le(i4, Fs.Maybe.words(_, False{})); %Equal.sym(Bool, Nt.Nat.fits(i4), False{}, (%q3 : {Number.good(_) == False{} : Bool}; eb)) : Gc.Le(i4, Fs.Nat.words(_, i4)); K.le.refl(i4)))))))})}); \{}}; \{}}} : @+n2: Nat -> @+at2: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room) -> More.or(x, n2, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n2, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(n, at); \{}} : @r3: Hp.Ex(Nat, i5 => {z == Nt.Number.nat{i5} : Nt.Number}) -> More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Nc.prim(p, y2, Fl.Number.or(Fl.Val.number(v4)), z, Hp.Ex(Nat, i22 => {z == Nt.Number.nat{i22} : Nt.Number}), er, +a4 => +b4 => _ => _ => +ev3 => K.all.get(Nt.Number, Nt.Prim.value(p, a4, b4), z, r2 => Hp.Ex(Nat, i22 => {r2 == Nt.Number.nat{i22} : Nt.Number}), ev3, grows.get(Sl.Prim.grows(p), K.All(Nt.Number, Nt.Prim.value(p, a4, b4), r2 => Hp.Ex(Nat, i22 => {r2 == Nt.Number.nat{i22} : Nt.Number})), eg, {\{Nt.Prim.nat_add: +a22 => +b22 => (Nat.add(a22, b22), {==}); \{Nt.Prim.nat_mul: +a22 => +b22 => (Nat.mul(a22, b22), {==}); \{Nt.Prim.nat_double: +a22 => _ => (Nat.double(a22), {==}); \{Nt.Prim.u32_add: _ => _ => Unit{}; \{Nt.Prim.u32_sub: _ => _ => Unit{}; \{Nt.Prim.u32_mul: _ => _ => Unit{}; \{Nt.Prim.u32_div: _ => _ => Unit{}; \{Nt.Prim.u32_mod: _ => _ => Unit{}; \{Nt.Prim.u32_and: _ => _ => Unit{}; \{Nt.Prim.u32_or: _ => _ => Unit{}; \{Nt.Prim.u32_xor: _ => _ => Unit{}; \{Nt.Prim.u32_not: _ => _ => Unit{}; \{Nt.Prim.u32_inc: _ => _ => Unit{}; \{Nt.Prim.u32_shl: _ => _ => Unit{}; \{Nt.Prim.u32_shr: _ => _ => Unit{}; \{Nt.Prim.u32_shln: _ => _ => Unit{}; \{Nt.Prim.u32_shrn: _ => _ => Unit{}; \{Nt.Prim.u32_from_nat: _ => _ => Unit{}; \{Nt.Prim.nat_sub: _ => _ => Unit{}; \{Nt.Prim.nat_div: _ => _ => Unit{}; \{Nt.Prim.nat_mod: _ => _ => Unit{}; \{Nt.Prim.nat_pred: _ => _ => Unit{}; \{Nt.Prim.u32_to_nat: _ => _ => Unit{}; \{Nt.Prim.u32_count: _ => _ => _ => Unit{}; \{Nt.Prim.u32_fit: _ => _ => _ => Unit{}; \{Nt.Prim.word_u32: _ => _ => _ => Unit{}; \{Nt.Prim.word_nat: _ => _ => _ => Unit{}; \{Nt.Prim.u32_word: _ => _ => Unit{}; \{Nt.Prim.word_tail: _ => _ => _ => Unit{}; \{Nt.Prim.f32: _ => _ => _ => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @p2: Nt.Prim -> @a3: Nt.Arg.Of(Nt.Prim.first(p2)) -> @b3: Nt.Arg.Of(Nt.Prim.second(p2)) -> Grows(Sl.Prim.grows(p2), K.All(Nt.Number, Nt.Prim.value(p2, a3, b3), z3 => Hp.Ex(Nat, i3 => {z3 == Nt.Number.nat{i3} : Nt.Number})))}(p, a4, b4)))))), +eg => K.ff(More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), (%eb : {_ == True{} : Bool}; Nc.prim(p, y2, Fl.Number.or(Fl.Val.number(v4)), z, Ss.T(Number.good(z)), er, +a2 => +b2 => +ea => _ => +ev2 => K.all.get(Nt.Number, Nt.Prim.value(p, a2, b2), z, r4 => Ss.T(Number.good(r4)), ev2, value.good(p, a2, b2, eg, K.all.get(Nt.Arg.Of(Nt.Prim.first(p)), Nt.Number.as(Nt.Prim.first(p), y2), a2, v2 => Ss.T(Arg.good(Nt.Prim.first(p), v2)), ea, {\{Nt.Arg.nat: \{Nt.Number.nat: _ => good2 => good2; \{Nt.Number.u32: _ => good2 => Unit{}; \{Nt.Number.word: _ => _ => good2 => Unit{}; \{}}}}; \{Nt.Arg.word: \{Nt.Number.word: _ => _ => good2 => good2; \{Nt.Number.nat: _ => good2 => Unit{}; \{Nt.Number.u32: _ => good2 => Unit{}; \{}}}}; \{Nt.Arg.none: \{Nt.Number.nat: _ => good2 => {==}; \{Nt.Number.u32: _ => good2 => {==}; \{Nt.Number.word: _ => _ => good2 => {==}; \{}}}}; \{Nt.Arg.any: \{Nt.Number.nat: _ => good2 => {==}; \{Nt.Number.u32: _ => good2 => {==}; \{Nt.Number.word: _ => _ => good2 => {==}; \{}}}}; \{Nt.Arg.number: \{Nt.Number.nat: _ => good2 => {==}; \{Nt.Number.u32: _ => good2 => {==}; \{Nt.Number.word: _ => _ => good2 => {==}; \{}}}}; \{Nt.Arg.u32: \{Nt.Number.nat: _ => good2 => Unit{}; \{Nt.Number.u32: _ => good2 => {==}; \{Nt.Number.word: _ => _ => good2 => Unit{}; \{}}}}; \{Nt.Arg.adr: \{Nt.Number.nat: _ => good2 => Unit{}; \{Nt.Number.u32: _ => good2 => Unit{}; \{Nt.Number.word: _ => _ => good2 => Unit{}; \{}}}}; \{Nt.Arg.num: \{Nt.Number.nat: _ => good2 => Unit{}; \{Nt.Number.u32: _ => good2 => Unit{}; \{Nt.Number.word: _ => _ => good2 => Unit{}; \{}}}}; \{Nt.Arg.lab: \{Nt.Number.nat: _ => good2 => Unit{}; \{Nt.Number.u32: _ => good2 => Unit{}; \{Nt.Number.word: _ => _ => good2 => Unit{}; \{}}}}; \{Nt.Arg.ptr: \{Nt.Number.nat: _ => good2 => Unit{}; \{Nt.Number.u32: _ => good2 => Unit{}; \{Nt.Number.word: _ => _ => good2 => Unit{}; \{}}}}; \{Nt.Arg.arr: \{Nt.Number.nat: _ => good2 => Unit{}; \{Nt.Number.u32: _ => good2 => Unit{}; \{Nt.Number.word: _ => _ => good2 => Unit{}; \{}}}}; \{}}}}}}}}}}}} : @t2: Nt.Arg -> @x2: Nt.Number -> @good2: Ss.T(Number.good(x2)) -> K.All(Nt.Arg.Of(t2), Nt.Number.as(t2, x2), v3 => Ss.T(Arg.good(t2, v3)))}(Nt.Prim.first(p), y2, number.good(u, y2, o1, en)))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @i12: Hp.Ex(Sv.Ad, j2 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, j2)) -> @i23: Hp.Ex(Sv.Ad, j2 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v4, j2)) -> @r5: Inv(p, Fl.Val.number(u), Fl.Number.or(Fl.Val.number(v4)), t) -> Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, t), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), Ss.Ends.memory(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))))}(St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, K.and.r(Nt.Op.is_valid(Nt.Op.prim{p}), Fl.Atom.fits(a), K.and.l(Nt.Op.is_valid(Nt.Op.prim{p}) && Fl.Atom.fits(a), Fl.Atom.fits(b), fits)), u, e1)), St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, b, v4, Sn.atom.word(b, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, K.and.r(Nt.Op.is_valid(Nt.Op.prim{p}) && Fl.Atom.fits(a), Fl.Atom.fits(b), fits), v4, e2)), inv(Fl.Val.number(u), p, Fl.Number.or(Fl.Val.number(v4)), t, e3)); \{}}; \{}}; \{}}; \{}} : @i2: So.Both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x3 => y3 => Fl.Prim.run(p, x3, y3), t) -> Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, t), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), Ss.Ends.memory(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))))}(So.both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Prim.run(p, x, y), t, ev))))

# The value of one of two atoms
# -----------------------------

def if.exp(c: Bool, h: Ss.Here, +o: Nt.Test, +e1: Nt.Exp, +e2: Nt.Exp, +env: Sl.Env, +y1: Fl.Atom, +y2: Fl.Atom, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, t: {Nt.State.test(Ss.Here.state(h), o, e1, e2, ls) == Some{c} : Maybe<&2, Bool>},
  g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, Fl.Pick.atom(c, y1, y2)), ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.if{o, e1, e2, Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match c h:
    case True{} Ss.Here{+m, +r0, +g0, _, _}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r0, g0), o, e1, e2, ls), Some{c}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r0, g0), Sl.Atom.exp(env, y1), ls), Nt.State.exp(Hp.State.of(m, r0, g0), Sl.Atom.exp(env, y2), ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g
    case False{} Ss.Here{+m, +r0, +g0, _, _}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r0, g0), o, e1, e2, ls), Some{c}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r0, g0), Sl.Atom.exp(env, y1), ls), Nt.State.exp(Hp.State.of(m, r0, g0), Sl.Atom.exp(env, y2), ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g

def Picked(+e: Fl.Val, +r: Nt.Rel, +m1: Maybe<&2, Fl.Val>, +m2: Maybe<&2, Fl.Val>, +y1: Fl.Atom, +y2: Fl.Atom, +v: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, w => Hp.Ex(Bool, c => Gc.And({m1 == Some{u} : Maybe<&2, Fl.Val>}, Gc.And({m2 == Some{w} : Maybe<&2, Fl.Val>}, Gc.And({Fl.Rel.run(r, u, w) == Some{c} : Maybe<&2, Bool>}, {Fl.Atom.val(e, Fl.Pick.atom(c, y1, y2)) == Some{v} : Maybe<&2, Fl.Val>}))))))

def sim.pick(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +y1: Fl.Atom, +y2: Fl.Atom, +d: Fl.Code, +room: Nat, p0: Sp.Pt, +at: Sp.At(x, p0, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.pick{r, a, b, y1, y2})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.pick{r, a, b, y1, y2}, d}, p0):
  match p0:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.op{Fl.Op.pick{r, a, b, y1, y2}, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), 0n, i => Sl.Op.ins(Fl.Op.pick{r, a, b, y1, y2}, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        So.with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.pick{r, a, b, y1, y2}, e), Fl.Op.is_fine(Fl.Op.pick{r, a, b, y1, y2}, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.pick{r, a, b, y1, y2}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          So.has.step(Fl.Op.run(Fl.Op.pick{r, a, b, y1, y2}, e), Fl.Op.is_fine(Fl.Op.pick{r, a, b, y1, y2}, e), Ss.Fix.bs(x), s, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, {==}, {==}),
          +v => +ev => +terms => {\{Tuple: +u2 => \{Tuple: +w2 => \{Tuple: +c3 => \{Tuple: +e1 => \{Tuple: +e2 => \{Tuple: e3 => e4 => {\{Tuple: +i4 => \{Tuple: _ => \{Tuple: g1 => _ => \{Tuple: +j => \{Tuple: _ => \{Tuple: g2 => _ => \{Tuple: +l => \{Tuple: good => \{Tuple: g3 => holds => St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Sv.Val.word(v, l)), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), Sv.Val.word(v, l), if.exp(c3, h, Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), env, y1, y2, ls, Sv.Val.word(v, l), Sw.test.two(h, Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ls, Sv.Val.word(u2, i4), Sv.Val.word(w2, j), c3, g1, g2, Su.test.rel(u2, r, w2, i4, j, c3, (%e2 : Ss.T(Su.Second.ok(Nt.Rel.is_two(r), Sw.Val.or(_))); %Sw.second.eq(Nt.Rel.is_two(r), e, b) : Ss.T(_); terms), e3)), g3)), Sa.bind.point(x, n, d, 0n, room, env, k, m, ls, h, e, fs, at, v, h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h), Sv.Val.word(v, l), holds, good, ih)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @i12: Hp.Ex(Sv.Ad, j2 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, u2, j2)) -> @i22: Hp.Ex(Sv.Ad, j2 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, w2, j2)) -> @i32: Hp.Ex(Sv.Ad, j2 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, Fl.Pick.atom(c3, y1, y2), v, j2)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u2, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits))), u2, e1)), St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, b, w2, Sn.atom.word(b, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits))), w2, e2)), St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, Fl.Pick.atom(c3, y1, y2), v, Sn.atom.word(Fl.Pick.atom(c3, y1, y2), Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, By.bool(c3, c22 => Ss.T(Fl.Atom.fits(Fl.Pick.atom(c22, y1, y2))), K.and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits)), K.and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits)), v, e4))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @i2: Picked(e, r, Fl.Atom.val(e, a), Fl.Atom.val(e, b), y1, y2, v) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}({\{Some: +u => \{Some: +w => h3 => By.maybe.of(Bool, Fl.Rel.run(r, u, w), o => @h2: {Maybe.bind(&2, Bool, Fl.Val, o, c2 => Fl.Atom.val(e, Fl.Pick.atom(c2, y1, y2))) == Some{v} : Maybe<&2, Fl.Val>} -> Picked(e, r, Some{u}, Some{w}, y1, y2, v), eo => h2 => K.none.some(Fl.Val, Picked(e, r, Some{u}, Some{w}, y1, y2, v), v, h2), +c2 => eo => h2 => (u, (w, (c2, ({==}, ({==}, (eo, h2)))))))(h3); \{None: h3 => K.none.some(Fl.Val, Picked(e, r, Some{u}, None{}, y1, y2, v), v, h3); \{}}}; \{None: +m0 => h3 => K.none.some(Fl.Val, Picked(e, r, None{}, m0, y1, y2, v), v, h3); \{}}} : @m12: Maybe<&2, Fl.Val> -> @m22: Maybe<&2, Fl.Val> -> @h3: {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(r, m12, m22), c => Fl.Atom.val(e, Fl.Pick.atom(c, y1, y2))) == Some{v} : Maybe<&2, Fl.Val>} -> Picked(e, r, m12, m22, y1, y2, v)}(Fl.Atom.val(e, a), Fl.Atom.val(e, b), ev))))
