import Base
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./nums.bend as Ln
import ./host_step.bend as Hs
import ./exp.bend as Ex
import ./cells.bend as Ce
import ./grow.bend as Gw
import ./control.bend as Ct
import ./session.bend as Ss
import ./ins_step.bend as Is

# L8 Full Instruction Simulation (`ins.bend`)
# ===========================================
#
# Instantiates `Ss.ExecFn` for all 16 `Nt.Ins` instructions, closing the SPIR-V L8
# refinement proof (`FnBound`, `exec.ins`, `exec.fn`).

# Section 1: Driver-Independent Step Budgets & Pure Helpers
# ---------------------------------------------------------

def InsBound.go(c: Nt.Ins, +fn_b: Nat) -> Nat:
  match c:
    case Nt.Ins.let{e, d}:
      Nat.add(Ex.Exp.budget(e), InsBound.go(d, fn_b))
    case Nt.Ins.if{_, x, y, h, m}:
      Nat.add(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)),
        Nat.max(InsBound.go(h, fn_b), InsBound.go(m, fn_b)))
    case Nt.Ins.cell{_, es, d}:
      Nat.add(Is.CellBudget(es), InsBound.go(d, fn_b))
    case Nt.Ins.store{a, _, e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), InsBound.go(d, fn_b))
    case Nt.Ins.set{_, e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 2n), InsBound.go(d, fn_b))
    case Nt.Ins.put{a, x, e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), InsBound.go(d, fn_b))
    case Nt.Ins.grow{e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 23n), InsBound.go(d, fn_b))
    case Nt.Ins.flat_get{e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 2n), InsBound.go(d, fn_b))
    case Nt.Ins.flat_set{a, e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), InsBound.go(d, fn_b))
    case Nt.Ins.flat_grow{e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 23n), InsBound.go(d, fn_b))
    case Nt.Ins.call{_, es, d}:
      Nat.add(Ct.Exps.budget(es), Nat.add(fn_b, InsBound.go(d, fn_b)))
    case Nt.Ins.fix{_, x, y, a, _, es, d}:
      Nat.add(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)),
        Nat.add(Nat.max(Nat.add(Ex.Exp.budget(a), 2n), Nat.add(Ct.Exps.budget(es), Nat.add(fn_b, 4n))),
          InsBound.go(d, fn_b)))
    case Nt.Ins.jump{_, es}:
      Nat.add(Ct.Exps.budget(es), fn_b)
    case Nt.Ins.goto{e, es}:
      Nat.add(Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es)), fn_b)
    case Nt.Ins.ret{e}:
      Nat.add(Ex.Exp.budget(e), 2n)
    case Nt.Ins.trap{}:
      3n

def MaxFunBound.go(gs: List<&2, Nt.Fun>, +fn_b: Nat) -> Nat:
  match gs:
    case Nil{}:
      0n
    case Con{Nt.Fun{_, _, body}, rest}:
      Nat.max(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b))

def FnBound(nf: Nat, +fs: List<&2, Nt.Fun>) -> Nat:
  match nf:
    case 0n:
      MaxFunBound.go(fs, 0n)
    case 1n+p:
      MaxFunBound.go(fs, FnBound(p, fs))

def FnBoundPrev(nf: Nat, +fs: List<&2, Nt.Fun>) -> Nat:
  match nf:
    case 0n:
      0n
    case 1n+p:
      FnBound(p, fs)

def InsBound(+nf: Nat, c: Nt.Ins, +fs: List<&2, Nt.Fun>) -> Nat:
  InsBound.go(c, FnBoundPrev(nf, fs))

def nat.max.ge.l(a: Nat, b: Nat) -> L.Le(a, Nat.max(a, b)):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.le.refl(a)
    case 1n+p 1n+q:
      nat.max.ge.l(p, q)

def nat.max.ge.r(a: Nat, b: Nat) -> L.Le(b, Nat.max(a, b)):
  match a b:
    case 0n _:
      K.le.refl(b)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.max.ge.r(p, q)

def nat.min.le.r(a: Nat, b: Nat) -> L.Le(Nat.min(a, b), b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.min.le.r(p, q)

def fun.find.bound.if(hit: Bool, +g: Nt.Fn, +ar: Nat, +body: Nt.Ins, +rest: List<&2, Nt.Fun>,
  +f: Nt.Fn, +f0: Nt.Fn, +ar0: Nat, +body0: Nt.Ins, +fn_b: Nat,
  h: {Nt.Fun.find.if(hit, Nt.Fun{g, ar, body}, u => Nt.Fun.find(rest, f)) == Some{Nt.Fun{f0, ar0, body0}} : Maybe<&2, Nt.Fun>},
  rec: {Nt.Fun.find(rest, f) == Some{Nt.Fun{f0, ar0, body0}} : Maybe<&2, Nt.Fun>} ->
    L.Le(InsBound.go(body0, fn_b), MaxFunBound.go(rest, fn_b))) ->
  L.Le(InsBound.go(body0, fn_b), Nat.max(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b))):
  match hit h:
    case True{} h0:
      +eb : {body == body0 : Nt.Ins} =
        Equal.cong(Nt.Fun, Nt.Ins, d => Is.Fun.body(d), Nt.Fun{g, ar, body}, Nt.Fun{f0, ar0, body0},
          K.some.inj(Nt.Fun, Nt.Fun{g, ar, body}, Nt.Fun{f0, ar0, body0}, h0))
      %eb : L.Le(InsBound.go(_, fn_b), Nat.max(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b)))
      nat.max.ge.l(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b))
    case False{} h0:
      K.le.trans(InsBound.go(body0, fn_b), MaxFunBound.go(rest, fn_b),
        Nat.max(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b)),
        rec(h0), nat.max.ge.r(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b)))

def max_fun_bound.find(gs: List<&2, Nt.Fun>, +f: Nt.Fn, +f0: Nt.Fn, +ar0: Nat, +body0: Nt.Ins, +fn_b: Nat,
  hfind: {Nt.Fun.find(gs, f) == Some{Nt.Fun{f0, ar0, body0}} : Maybe<&2, Nt.Fun>}) ->
  L.Le(InsBound.go(body0, fn_b), MaxFunBound.go(gs, fn_b)):
  match gs hfind:
    case Nil{} hf:
      K.none.some(Nt.Fun, L.Le(InsBound.go(body0, fn_b), 0n), Nt.Fun{f0, ar0, body0}, hf)
    case Con{Nt.Fun{+g, +ar, +body}, +rest} h0:
      fun.find.bound.if(Nt.Fn.is_eq(g, f), g, ar, body, rest, f, f0, ar0, body0, fn_b, h0,
        hr => max_fun_bound.find(rest, f, f0, ar0, body0, fn_b, hr))

def fn.bound.find(+nf: Nat, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +f0: Nt.Fn, +ar0: Nat, +body0: Nt.Ins,
  hfind: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f0, ar0, body0}} : Maybe<&2, Nt.Fun>}) ->
  L.Le(InsBound(nf, body0, fs), FnBound(nf, fs)):
  match nf:
    case 0n:
      max_fun_bound.find(fs, f, f0, ar0, body0, 0n, hfind)
    case 1n+p:
      max_fun_bound.find(fs, f, f0, ar0, body0, FnBound(p, fs), hfind)

def fn.depth.le14(f: Nt.Fn, +ds: List<&2, Nat>) -> Li.Le(Nt.Fn.depth(f, ds), 14n):
  match f:
    case Nt.Fn.rt{u}:
      nat.min.le.r(Maybe.default(&2, Nat, List.get(&2, Nat, ds, u), 14n), 14n)
    case Nt.Fn.def{_, _, _}:
      {==}

def number.fn.eq(n: Re.Nums, +f: Nt.Fn, +at_f: U32, hpl: Re.Place.at(n, f, at_f)) ->
  {Re.Number(n, Cd.Word32.fn{f}) == at_f : U32}:
  match n hpl:
    case Re.Nums{+ps, _} h0:
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Lk.Fn.key(f), ps), Some{at_f}, h0) :
        {Maybe.default(&2, U32, _, 0) == at_f : U32}
      {==}

def place.at.unique(n: Re.Nums, +f: Nt.Fn, +a: U32, +b: U32,
  ha: Re.Place.at(n, f, a), hb: Re.Place.at(n, f, b)) -> {a == b : U32}:
  match n ha hb:
    case Re.Nums{+ps, _} ha0 hb0:
      K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, Nm.Trie.get(U32, Lk.Fn.key(f), ps), Some{b},
        Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Lk.Fn.key(f), ps), Some{a}, ha0), hb0))

def wd.fn.elo(w: Nt.Wd, +n: Re.Nums, +g: Nt.Fn, +at_g: U32,
  hfn: {Nt.Wd.fn(w) == Some{g} : Maybe<&2, Nt.Fn>},
  hpl: Re.Place.at(n, g, at_g),
  +lo: U32, +hi: U32, hre: Re.Is(n, w, lo, hi)) -> {lo == at_g : U32}:
  match w hfn hre:
    case Nt.Wd.hdr{_, +f} h0 Tuple{_, Tuple{elo, _}}:
      +ef = K.some.inj(Nt.Fn, f, g, h0)
      Equal.trans(U32, lo, Re.Number(n, Cd.Word32.fn{f}), at_g, elo,
        (%Equal.sym(Nt.Fn, f, g, ef) : {Re.Number(n, Cd.Word32.fn{_}) == at_g : U32}; number.fn.eq(n, g, at_g, hpl)))
    case Nt.Wd.fun{+f} h0 Tuple{_, Tuple{elo, _}}:
      +ef = K.some.inj(Nt.Fn, f, g, h0)
      Equal.trans(U32, lo, Re.Number(n, Cd.Word32.fn{f}), at_g, elo,
        (%Equal.sym(Nt.Fn, f, g, ef) : {Re.Number(n, Cd.Word32.fn{_}) == at_g : U32}; number.fn.eq(n, g, at_g, hpl)))
    case Nt.Wd.exp{+f} h0 Tuple{_, Tuple{elo, _}}:
      +ef = K.some.inj(Nt.Fn, f, g, h0)
      Equal.trans(U32, lo, Re.Number(n, Cd.Word32.fn{f}), at_g, elo,
        (%Equal.sym(Nt.Fn, f, g, ef) : {Re.Number(n, Cd.Word32.fn{_}) == at_g : U32}; number.fn.eq(n, g, at_g, hpl)))
    case Nt.Wd.ptr{_, _, _, _} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.ctor{_} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.odd{_} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.lab{_} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.rfl{} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.opq{} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.nil{} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.nat{_} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.word{_, _} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.u32{_} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.none{} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.adr{_} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.fwd{_} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.num{_} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.arr{_, _, _, _} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.flat{_, _} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.slot{_, _} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)
    case Nt.Wd.raw{_} hf _: K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf)

def u32.ne.of_nat_ne.if(b: Bool, +x: Nat, +y: Nat,
  eb: {U32.is_eq(U32.from_nat(x), U32.from_nat(y)) == b : Bool},
  +hx: {N.fits(32n, x) == True{} : Bool}, +hy: {N.fits(32n, y) == True{} : Bool},
  hne: {Nat.is_eq(x, y) == False{} : Bool}) -> {b == False{} : Bool}:
  match b eb:
    case False{} _:
      {==}
    case True{} et:
      +eu : {U32.from_nat(x) == U32.from_nat(y) : U32} = Q.eq.of(U32.from_nat(x), U32.from_nat(y), et)
      +ex : {U32.to_nat(U32.from_nat(x)) == x : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.from_nat(x)), N.to(32n, N.from(32n, x)), x,
          Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(x), U32{N.from(32n, x)}, N.u32.from(x)),
          N.fits.eq(32n, x, hx))
      +ey : {U32.to_nat(U32.from_nat(y)) == y : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.from_nat(y)), N.to(32n, N.from(32n, y)), y,
          Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(y), U32{N.from(32n, y)}, N.u32.from(y)),
          N.fits.eq(32n, y, hy))
      +exy : {x == y : Nat} =
        Equal.trans(Nat, x, U32.to_nat(U32.from_nat(x)), y, Equal.sym(Nat, U32.to_nat(U32.from_nat(x)), x, ex),
          Equal.trans(Nat, U32.to_nat(U32.from_nat(x)), U32.to_nat(U32.from_nat(y)), y,
            Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(x), U32.from_nat(y), eu), ey))
      +et_nat : {Nat.is_eq(x, y) == True{} : Bool} =
        (%exy : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))
      K.ft({True{} == False{} : Bool},
        Equal.trans(Bool, True{}, Nat.is_eq(x, y), False{}, Equal.sym(Bool, Nat.is_eq(x, y), True{}, et_nat), hne))

def u32.ne.of_nat_ne(+x: Nat, +y: Nat,
  +hx: {Nat.is_lt(x, Nt.Fun.limit()) == True{} : Bool},
  +hy: {Nat.is_lt(y, Nt.Fun.limit()) == True{} : Bool},
  hne: {Nat.is_eq(x, y) == False{} : Bool}) ->
  {U32.is_eq(U32.from_nat(x), U32.from_nat(y)) == False{} : Bool}:
  +fx = N.fits.le(32n, x, Nt.Fun.limit(),
    Li.le([x], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (K.lt.le(x, Nt.Fun.limit(), hx), Unit{}), {==}), {==})
  +fy = N.fits.le(32n, y, Nt.Fun.limit(),
    Li.le([y], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (K.lt.le(y, Nt.Fun.limit(), hy), Unit{}), {==}), {==})
  u32.ne.of_nat_ne.if(U32.is_eq(U32.from_nat(x), U32.from_nat(y)), x, y, {==}, fx, fy, hne)

def list.app.assoc(a: List<&2, Bool>, +b: List<&2, Bool>, +c: List<&2, Bool>) ->
  {List.append(&2, Bool, List.append(&2, Bool, a, b), c) == List.append(&2, Bool, a, List.append(&2, Bool, b, c)) : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, zs => Con{x, zs},
        List.append(&2, Bool, List.append(&2, Bool, rest, b), c),
        List.append(&2, Bool, rest, List.append(&2, Bool, b, c)),
        list.app.assoc(rest, b, c))

def all_true.from_is(bs: List<&2, Bool>, h: Is.AllTrue(bs)) -> Ss.AllTrue(bs):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Tuple{eb, hr}:
      (eb, all_true.from_is(rest, hr))

def open_all_true.from_is.go(g: Bool, +oks: List<&2, Bool>,
  h: Bool.pick(Data, g, Is.AllTrue(oks), Unit)) -> Bool.pick(Data, g, Ss.AllTrue(oks), Unit):
  match g h:
    case True{} h0:
      all_true.from_is(oks, h0)
    case False{} _:
      Unit{}

def open_all_true.from_is(+gs: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>,
  h: Is.OpenAllTrue(gs, oks)) -> Ss.OpenAllTrue(gs, oks):
  open_all_true.from_is.go(Sv.Spirv.grants(gs), oks, h)

# Suffix dropping for Is.InstrWordsOk (needed for if/fix branch tails)
def iwo.drop_ins(+r: Cd.Out, +i: Cd.Instr, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Out.ins(r, i)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  K.p2.snd(Is.InstrOk(i, n), Is.InstrWordsOk(Ex.Out.xs(r), n), Is.instr_words_ok.ins(r, i, n, h))

def iwo.drop_give(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Give(o, x, y, d, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  iwo.drop_ins(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, n,
    Is.instr_words_ok.uses(Cd.Put(o, x, y, d, r), d, n, h))

def iwo.drop_steps(ss: List<&2, Cd.Step>, +y: U32, +no: U32, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Steps.put(ss, y, no, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match ss h:
    case Nil{} h0:
      h0
    case Con{Cd.Step.hit{+o, +a, +b}, +rest} h0:
      iwo.drop_steps(rest, y, no, r, n,
        iwo.drop_ins(Cd.Steps.put(rest, y, no, r), Cd.Instr{Ma.Op.no{o}, a, b, 0, Cd.Far(y, Cd.Steps.put(rest, y, no, r))}, n, h0))
    case Con{Cd.Step.need{+o, +a, +b}, +rest} h0:
      iwo.drop_steps(rest, y, no, r, n,
        iwo.drop_ins(Cd.Steps.put(rest, y, no, r), Cd.Instr{o, a, b, 0, Cd.Far(no, Cd.Steps.put(rest, y, no, r))}, n, h0))

def iwo.drop_calc(c: Cd.Calc, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Calc.put(c, d, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match c h:
    case Cd.Calc{+o, +x, +y} h0:
      iwo.drop_give(o, x, y, d, r, n, h0)
    case Cd.Calc.two{+o, +x, +y, +p, +z} h0:
      iwo.drop_give(p, Cd.Ref.local{d}, z, d, r, n,
        iwo.drop_give(o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, z, d, r), n, h0))

def iwo.drop_field(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Field.put(s, i, x, d, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match s h:
    case Nt.Special.none{} h0:
      iwo.drop_give(Ma.Op.load{}, x, Cd.Num(i), d, r, n, h0)
    case Nt.Special.zero{} h0:
      +cell = Cd.Load.put(x, i, d, r)
      +gc = Cd.Go(Cd.Out.count(r), cell)
      +cp = Cd.Calc.put(Cd.Special.field(Nt.Special.zero{}, i, x), d, gc)
      iwo.drop_give(Ma.Op.load{}, x, Cd.Num(i), d, r, n,
        iwo.drop_ins(cell, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), cell)}, n,
          iwo.drop_calc(Cd.Special.field(Nt.Special.zero{}, i, x), d, gc, n,
            iwo.drop_ins(cp, Cd.Instr{Ma.Op.kind{}, x, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)}, n, h0))))
    case Nt.Special.succ{} h0:
      +cell = Cd.Load.put(x, i, d, r)
      +gc = Cd.Go(Cd.Out.count(r), cell)
      +cp = Cd.Calc.put(Cd.Special.field(Nt.Special.succ{}, i, x), d, gc)
      iwo.drop_give(Ma.Op.load{}, x, Cd.Num(i), d, r, n,
        iwo.drop_ins(cell, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), cell)}, n,
          iwo.drop_calc(Cd.Special.field(Nt.Special.succ{}, i, x), d, gc, n,
            iwo.drop_ins(cp, Cd.Instr{Ma.Op.kind{}, x, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)}, n, h0))))
    case Nt.Special.wnil{} h0:
      +cell = Cd.Load.put(x, i, d, r)
      +gc = Cd.Go(Cd.Out.count(r), cell)
      +cp = Cd.Calc.put(Cd.Special.field(Nt.Special.wnil{}, i, x), d, gc)
      iwo.drop_give(Ma.Op.load{}, x, Cd.Num(i), d, r, n,
        iwo.drop_ins(cell, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), cell)}, n,
          iwo.drop_calc(Cd.Special.field(Nt.Special.wnil{}, i, x), d, gc, n,
            iwo.drop_ins(cp, Cd.Instr{Ma.Op.kind{}, x, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)}, n, h0))))
    case Nt.Special.wcon{} h0:
      +cell = Cd.Load.put(x, i, d, r)
      +gc = Cd.Go(Cd.Out.count(r), cell)
      +cp = Cd.Calc.put(Cd.Special.field(Nt.Special.wcon{}, i, x), d, gc)
      iwo.drop_give(Ma.Op.load{}, x, Cd.Num(i), d, r, n,
        iwo.drop_ins(cell, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), cell)}, n,
          iwo.drop_calc(Cd.Special.field(Nt.Special.wcon{}, i, x), d, gc, n,
            iwo.drop_ins(cp, Cd.Instr{Ma.Op.kind{}, x, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)}, n, h0))))
    case Nt.Special.u32{} h0:
      +cell = Cd.Load.put(x, i, d, r)
      +gc = Cd.Go(Cd.Out.count(r), cell)
      +cp = Cd.Calc.put(Cd.Special.field(Nt.Special.u32{}, i, x), d, gc)
      iwo.drop_give(Ma.Op.load{}, x, Cd.Num(i), d, r, n,
        iwo.drop_ins(cell, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), cell)}, n,
          iwo.drop_calc(Cd.Special.field(Nt.Special.u32{}, i, x), d, gc, n,
            iwo.drop_ins(cp, Cd.Instr{Ma.Op.kind{}, x, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)}, n, h0))))

def iwo.pick(b: Bool, +a: Cd.Out, +b0: Cd.Out, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Bool.pick(Cd.Out, b, a, b0)), n),
  fa: Is.InstrWordsOk(Ex.Out.xs(a), n) -> Is.InstrWordsOk(Ex.Out.xs(r), n),
  fb: Is.InstrWordsOk(Ex.Out.xs(b0), n) -> Is.InstrWordsOk(Ex.Out.xs(r), n)) ->
  Is.InstrWordsOk(Ex.Out.xs(r), n):
  match b h:
    case True{} h0:
      fa(h0)
    case False{} h0:
      fb(h0)

def iwo.drop_exp(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, d, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match e h:
    case Nt.Exp.loc{+i} h0:
      iwo.drop_give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, n, h0)
    case Nt.Exp.imm{+w} h0:
      iwo.drop_give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, n, h0)
    case Nt.Exp.reg{+i} h0:
      iwo.drop_give(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r, n, h0)
    case Nt.Exp.load{+x, +i} h0:
      +ld1 = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +ld2 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
        Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld1, Cd.Exp.put(x, t, t, ld2)),
        r, n, h0,
        ha => iwo.drop_give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r, n, ha),
        hb => iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld1, Cd.Exp.put(x, t, t, ld2), r, n, hb,
          h1 => iwo.drop_give(Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r, n, h1),
          h2 => iwo.drop_give(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(i), d, r, n, iwo.drop_exp(x, t, t, ld2, n, h2))))
    case Nt.Exp.field{+k, +x, +i} h0:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o), r, n, h0,
        ha => iwo.drop_field(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, n, ha),
        hb => iwo.drop_field(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, n, iwo.drop_exp(x, t, t, o, n, hb)))
    case Nt.Exp.byte{+x, +y} h0:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      +ho = iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), o, n, h0,
        hp => iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), o, n, hp, z => z, hy => iwo.drop_exp(y, u, u, o, n, hy)),
        hx => iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), o, n, iwo.drop_exp(x, t, t, p, n, hx), z => z, hy => iwo.drop_exp(y, u, u, o, n, hy)))
      iwo.drop_give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, n, ho)
    case Nt.Exp.op{+op, +x, +y} h0:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hq = iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), q, n, h0,
        hp => iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), q, n, hp, z => z, hy => iwo.drop_exp(y, u, u, q, n, hy)),
        hx => iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), q, n, iwo.drop_exp(x, t, t, p, n, hx), z => z, hy => iwo.drop_exp(y, u, u, q, n, hy)))
      iwo.drop_calc(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r, n, hq)
    case Nt.Exp.if{+o, +x, +y, +a, +b} h0:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +gm = Cd.Go(Cd.Out.count(r), m0)
      +h1 = Cd.Exp.put(a, d, t, gm)
      +q = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h1), Cd.Out.count(m0), h1)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hq = iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), q, n, h0,
        hp => iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), q, n, hp, z => z, hy => iwo.drop_exp(y, u, u, q, n, hy)),
        hx => iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), q, n, iwo.drop_exp(x, t, t, p, n, hx), z => z, hy => iwo.drop_exp(y, u, u, q, n, hy)))
      +hh = iwo.drop_steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h1), Cd.Out.count(m0), h1, n, hq)
      +hgm = iwo.drop_exp(a, d, t, gm, n, hh)
      +hm = iwo.drop_ins(m0, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), m0)}, n, hgm)
      iwo.drop_exp(b, d, t, r, n, hm)

def iwo.drop_need(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  iwo.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), r, n, h, z => z, hp => iwo.drop_exp(e, t, t, r, n, hp))

def iwo.drop_args_one(+op: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Args.one(op, x, i, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  +p = Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  iwo.drop_ins(r, Cd.Instr{op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, n, iwo.drop_need(x, True{}, t, p, n, h))

def iwo.drop_args_two(+op: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Args.two(op, x, y, i, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +ny = Cd.Exp.need(y, ok, u, p)
  iwo.drop_ins(r, Cd.Instr{op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), 0, Cd.Word32.k{U32.from_nat(i)}}, n,
    iwo.drop_need(y, ok, u, p, n, iwo.drop_need(x, True{}, t, ny, n, h)))

def iwo.drop_call(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, f, d, i, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match es h:
    case Nil{} h0:
      +l = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      iwo.drop_ins(r, Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, n, Is.instr_words_ok.uses(l, d, n, h0))
    case Con{+x, Nil{}} h0:
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      iwo.drop_ins(r, Cd.Instr{Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}}, n,
        Is.instr_words_ok.uses(l, d, n, iwo.drop_need(x, False{}, t, Cd.Out.uses(l, d), n, h0)))
    case Con{+x, Con{+y, Nil{}}} h0:
      +r2 = Cd.Call.put([y], f, d, 1n+i, t, r)
      iwo.drop_call([y], f, d, 1n+i, t, r, n, iwo.drop_args_one(Ma.Op.call_arg{}, x, i, t, r2, n, h0))
    case Con{+x, Con{+y, Con{+z, +rest}}} h0:
      +r2 = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      iwo.drop_call(Con{z, rest}, f, d, 2n+i, t, r, n, iwo.drop_args_two(Ma.Op.call_arg_two{}, x, y, i, t, r2, n, h0))

def iwo.drop_jump(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Jump.put(es, f, i, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match es h:
    case Nil{} h0:
      iwo.drop_ins(r, Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, n, h0)
    case Con{+x, Nil{}} h0:
      +l = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      iwo.drop_ins(r, Cd.Instr{Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, U32.from_nat(i), f}, n, iwo.drop_need(x, False{}, t, l, n, h0))
    case Con{+x, Con{+y, Nil{}}} h0:
      +u = Cd.Exp.next(x, False{}, t)
      +l = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      +ny = Cd.Exp.need(y, False{}, u, l)
      iwo.drop_ins(r, Cd.Instr{Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), U32.from_nat(i), f}, n,
        iwo.drop_need(y, False{}, u, l, n, iwo.drop_need(x, False{}, t, ny, n, h0)))
    case Con{+x, Con{+y, Con{+z, +rest}}} h0:
      +r2 = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      iwo.drop_jump(Con{z, rest}, f, 2n+i, t, r, n, iwo.drop_args_two(Ma.Op.arg_two{}, x, y, i, t, r2, n, h0))

def iwo.drop_goto(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n0: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Goto.put(es, g, n0, i, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match es h:
    case Nil{} h0:
      +l = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n0, r)
      iwo.drop_ins(r, Cd.Instr{Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0, n0}, n, iwo.drop_need(g, False{}, t, l, n, h0))
    case Con{+y, Nil{}} h0:
      +u = Cd.Exp.next(g, False{}, t)
      +l = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n0, r)
      +ny = Cd.Exp.need(y, False{}, u, l)
      iwo.drop_ins(r, Cd.Instr{Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), U32.from_nat(i), n0}, n,
        iwo.drop_need(y, False{}, u, l, n, iwo.drop_need(g, False{}, t, ny, n, h0)))
    case Con{+x, Con{+y, Nil{}}} h0:
      +r2 = Cd.Goto.put([y], g, n0, 1n+i, t, r)
      iwo.drop_goto([y], g, n0, 1n+i, t, r, n, iwo.drop_args_one(Ma.Op.arg{}, x, i, t, r2, n, h0))
    case Con{+x, Con{+y, Con{+z, +rest}}} h0:
      +r2 = Cd.Goto.put(Con{z, rest}, g, n0, 2n+i, t, r)
      iwo.drop_goto(Con{z, rest}, g, n0, 2n+i, t, r, n, iwo.drop_args_two(Ma.Op.arg_two{}, x, y, i, t, r2, n, h0))

def iwo.drop_exps_need(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Exps.need(es, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match es h:
    case Nil{} h0: h0
    case Con{+e, +rest} h0:
      +r2 = Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r)
      iwo.drop_exps_need(rest, Cd.Exp.next(e, False{}, t), r, n, iwo.drop_need(e, False{}, t, r2, n, h0))

def iwo.drop_fields_put(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Fields.put(es, i, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match es h:
    case Nil{} h0: h0
    case Con{+x, Nil{}} h0:
      iwo.drop_ins(r, Cd.Instr{Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, n, h0)
    case Con{+x, Con{+y, +rest}} h0:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      +r2 = Cd.Fields.put(rest, 2n+i, v, r)
      iwo.drop_fields_put(rest, 2n+i, v, r, n,
        iwo.drop_ins(r2, Cd.Instr{Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}, n, h0))

def iwo.drop_cell_fields.two.of(+t: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Cell.fields(t, [x, y], i, r)), n),
  hs: Either<&2, &1,
    K.P2({t == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(t, [x, y], i, r) == Is.CellFieldsQ0(x, y, i, r) : Cd.Out}),
    {Cd.Cell.fields(t, [x, y], i, r) == Is.CellFieldsTwo(x, y, i, r) : Cd.Out}>) ->
  Is.InstrWordsOk(Ex.Out.xs(r), n):
  match hs:
    case Inl{Tuple{_, eq}}:
      +h1 : Is.InstrWordsOk(Ex.Out.xs(Is.CellFieldsQ0(x, y, i, r)), n) = (%eq : Is.InstrWordsOk(Ex.Out.xs(_), n); h)
      +u = Cd.Exp.next(x, False{}, i)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +p2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)
      +ny = Cd.Exp.need(y, True{}, u, p2)
      iwo.drop_ins(r, Cd.Instr{Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0, Cd.Word32.k{0}}, n,
        iwo.drop_ins(p1, Cd.Instr{Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 0, Cd.Word32.k{1}}, n,
          iwo.drop_need(y, True{}, u, p2, n, iwo.drop_need(x, False{}, i, ny, n, h1))))
    case Inr{eq}:
      +h1 : Is.InstrWordsOk(Ex.Out.xs(Is.CellFieldsTwo(x, y, i, r)), n) = (%eq : Is.InstrWordsOk(Ex.Out.xs(_), n); h)
      +u = Cd.Exp.next(x, True{}, i)
      +ok = Cd.Exp.ok2(x, True{}, i)
      +p1 = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
      +ny = Cd.Exp.need(y, ok, u, p1)
      iwo.drop_ins(r, Cd.Instr{Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0, Cd.Word32.k{0}}, n,
        iwo.drop_need(y, ok, u, p1, n, iwo.drop_need(x, True{}, i, ny, n, h1)))

def iwo.drop_cell_fields(+t: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Cell.fields(t, es, i, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match es h:
    case Nil{} h0:
      +h1 : Is.InstrWordsOk(Ex.Out.xs(Is.CellFieldsGen(Nil{}, i, r)), n) = (%Is.cell_fields.eq.nil(t, i, r) : Is.InstrWordsOk(Ex.Out.xs(_), n); h0)
      iwo.drop_fields_put(Nil{}, 0n, i, r, n, iwo.drop_exps_need(Nil{}, i, Cd.Fields.put(Nil{}, 0n, i, r), n, h1))
    case Con{+x, Nil{}} h0:
      +es0 : List<&2, Nt.Exp> = [x]
      +h1 : Is.InstrWordsOk(Ex.Out.xs(Is.CellFieldsGen(es0, i, r)), n) = (%Is.cell_fields.eq.one(t, x, i, r) : Is.InstrWordsOk(Ex.Out.xs(_), n); h0)
      iwo.drop_fields_put(es0, 0n, i, r, n, iwo.drop_exps_need(es0, i, Cd.Fields.put(es0, 0n, i, r), n, h1))
    case Con{+x, Con{+y, Nil{}}} h0:
      iwo.drop_cell_fields.two.of(t, x, y, i, r, n, h0, Is.cell_fields.eq.two(t, x, y, i, r))
    case Con{+x, Con{+y, Con{+z, +rest}}} h0:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      +h1 : Is.InstrWordsOk(Ex.Out.xs(Is.CellFieldsGen(es0, i, r)), n) = (%Is.cell_fields.eq.many(t, x, y, z, rest, i, r) : Is.InstrWordsOk(Ex.Out.xs(_), n); h0)
      iwo.drop_fields_put(es0, 0n, i, r, n, iwo.drop_exps_need(es0, i, Cd.Fields.put(es0, 0n, i, r), n, h1))

def iwo.drop_grow(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Grow.put(b, x, d, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +g0 = Cd.Go(Cd.Out.count(r), no)
  +reg0 = Cd.Reg.put(p, l, g0)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, reg0)
  +n0 = Cd.Out.count(no)
  +t1 = Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes)
  +r2 = Cd.Reg.put(q, Cd.Ref.reg{2}, t1)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, r2)
  +sub1 = Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)
  +t2 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), sub1)
  +t3 = Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n0, t2)
  +add1 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3)
  +h1 = iwo.drop_ins(add1, Cd.Instr{Ma.Op.lt{}, x, Cd.Const(65536, 0), 0, Cd.Far(n0, add1)}, n, h)
  +h2 = iwo.drop_give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3, n, h1)
  +h3 = iwo.drop_ins(t2, Cd.Instr{Ma.Op.lt{}, l, Cd.Const(65536, 0), 0, Cd.Far(n0, t2)}, n, h2)
  +h4 = iwo.drop_ins(sub1, Cd.Instr{Ma.Op.lt{}, Cd.Ref.reg{q}, l, 0, Cd.Far(Cd.Out.count(yes), sub1)}, n, h3)
  +h5 = iwo.drop_give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask, n, h4)
  +h6 = iwo.drop_ins(r2, Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{Cd.Status.pages()}}, n, h5)
  +h7 = iwo.drop_ins(t1, Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{q}}, n, h6)
  +h8 = iwo.drop_ins(yes, Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, 0, Cd.Far(n0, yes)}, n, h7)
  +h9 = iwo.drop_give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, reg0, n, h8)
  +h10 = iwo.drop_ins(g0, Cd.Instr{Ma.Op.set{}, l, Cd.Ref.any{}, 0, Cd.Word32.k{p}}, n, h9)
  +h11 = iwo.drop_ins(no, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), no)}, n, h10)
  iwo.drop_give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r, n, h11)

def iwo.drop_ins_code(c: Nt.Ins, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(c, t, r)), n)) -> Is.InstrWordsOk(Ex.Out.xs(r), n):
  match c h:
    case Nt.Ins.let{+e, +d} h0:
      iwo.drop_ins_code(d, 1n+t, r, n, iwo.drop_exp(e, t, t, Cd.Ins.code(d, 1n+t, r), n, h0))
    case Nt.Ins.if{+o, +x, +y, +a, +b} h0:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Ins.code(b, t, r)
      +h1 = Cd.Ins.code(a, t, m0)
      +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h1), Cd.Out.count(m0), h1)
      +ny = Cd.Exp.need(y, ok, u, st)
      iwo.drop_ins_code(b, t, r, n, iwo.drop_ins_code(a, t, m0, n,
        iwo.drop_steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h1), Cd.Out.count(m0), h1, n,
          iwo.drop_need(y, ok, u, st, n, iwo.drop_need(x, True{}, t, ny, n, h0)))))
    case Nt.Ins.cell{+ct, +es, +d} h0:
      +d0 = Cd.Ins.code(d, 1n+t, r)
      +g0 = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, t, d0)
      iwo.drop_ins_code(d, 1n+t, r, n,
        iwo.drop_give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, t, d0, n,
          iwo.drop_cell_fields(ct, es, t, g0, n, h0)))
    case Nt.Ins.call{+u, +es, +d} h0:
      +d0 = Cd.Ins.code(d, 1n+t, r)
      iwo.drop_ins_code(d, 1n+t, r, n, iwo.drop_call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0, n, h0))
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} h0:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q0 = Cd.Ins.code(d, 1n+t, r)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      +m0 = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, t, 0n, t, tr)
      +gm = Cd.Go(Cd.Out.count(q0), m0)
      +h1 = Cd.Exp.put(a, t, t, gm)
      +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h1), Cd.Out.count(m0), h1)
      +ny = Cd.Exp.need(y, ok, u, st)
      +hh = iwo.drop_steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h1), Cd.Out.count(m0), h1, n,
        iwo.drop_need(y, ok, u, st, n, iwo.drop_need(x, True{}, t, ny, n, h0)))
      +hm = iwo.drop_ins(m0, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(q0), m0)}, n, iwo.drop_exp(a, t, t, gm, n, hh))
      +htr = iwo.drop_call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, t, 0n, t, tr, n, hm)
      +hp1 = iwo.drop_ins(p1, Cd.Instr{Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), 0, Cd.Far(Cd.Out.count(q0), p1)}, n, htr)
      +hq = iwo.drop_ins(q0, Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, n, hp1)
      iwo.drop_ins_code(d, 1n+t, r, n, hq)
    case Nt.Ins.store{+a, +i, +e, +d} h0:
      +u = Cd.Exp.next(a, False{}, t)
      +d0 = Cd.Ins.code(d, t, r)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), i, d0)
      +ne = Cd.Exp.need(e, True{}, u, p1)
      iwo.drop_ins_code(d, t, r, n,
        iwo.drop_ins(d0, Cd.Instr{Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}, n,
          iwo.drop_need(e, True{}, u, p1, n, iwo.drop_need(a, False{}, t, ne, n, h0))))
    case Nt.Ins.set{+i, +e, +d} h0:
      +d0 = Cd.Ins.code(d, t, r)
      +p1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, t), d0)
      iwo.drop_ins_code(d, t, r, n,
        iwo.drop_ins(d0, Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}, n,
          iwo.drop_need(e, True{}, t, p1, n, h0)))
    case Nt.Ins.put{+a, +x, +e, +d} h0:
      +u = Cd.Exp.next(a, True{}, t)
      +ok = Cd.Exp.ok2(a, True{}, t)
      +d0 = Cd.Ins.code(d, t, r)
      +p2 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0n, d0)
      +n2 = Cd.Exp.need(e, True{}, 1n+t, p2)
      +g1 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok, u), t, n2)
      +nx = Cd.Exp.need(x, ok, u, g1)
      +hn2 = iwo.drop_give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok, u), t, n2, n,
        iwo.drop_need(x, ok, u, g1, n, iwo.drop_need(a, True{}, t, nx, n, h0)))
      iwo.drop_ins_code(d, t, r, n,
        iwo.drop_ins(d0, Cd.Instr{Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0, Cd.Word32.k{0}}, n,
          iwo.drop_need(e, True{}, 1n+t, p2, n, hn2)))
    case Nt.Ins.grow{+e, +d} h0:
      +d0 = Cd.Ins.code(d, 1n+t, r)
      +g0 = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      iwo.drop_ins_code(d, 1n+t, r, n, iwo.drop_grow(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0, n, iwo.drop_need(e, False{}, t, g0, n, h0)))
    case Nt.Ins.flat_get{+e, +d} h0:
      +d0 = Cd.Ins.code(d, 1n+t, r)
      +g0 = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0)
      iwo.drop_ins_code(d, 1n+t, r, n, iwo.drop_give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0, n, iwo.drop_need(e, True{}, t, g0, n, h0)))
    case Nt.Ins.flat_set{+a, +e, +d} h0:
      +u = Cd.Exp.next(a, True{}, t)
      +ok = Cd.Exp.ok2(a, True{}, t)
      +d0 = Cd.Ins.code(d, t, r)
      +p1 = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok, u), 0n, d0)
      +ne = Cd.Exp.need(e, ok, u, p1)
      iwo.drop_ins_code(d, t, r, n,
        iwo.drop_ins(d0, Cd.Instr{Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok, u), 0, Cd.Word32.k{0}}, n,
          iwo.drop_need(e, ok, u, p1, n, iwo.drop_need(a, True{}, t, ne, n, h0))))
    case Nt.Ins.flat_grow{+e, +d} h0:
      +d0 = Cd.Ins.code(d, 1n+t, r)
      +g0 = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      iwo.drop_ins_code(d, 1n+t, r, n, iwo.drop_grow(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0, n, iwo.drop_need(e, False{}, t, g0, n, h0)))
    case Nt.Ins.jump{+f, +es} h0:
      iwo.drop_jump(es, Cd.Word32.fn{f}, 0n, t, r, n, h0)
    case Nt.Ins.goto{+e, +es} h0:
      iwo.drop_goto(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, t, r, n, h0)
    case Nt.Ins.ret{+e} h0:
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r)
      iwo.drop_ins(r, Cd.Instr{Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, n, iwo.drop_need(e, True{}, t, p1, n, h0))
    case Nt.Ins.trap{} h0:
      iwo.drop_ins(r, Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, n, h0)

# Section 2: Generalized `ExecRet` / `ExecOut` & Outcome Combinators
# ------------------------------------------------------------------

def ExecRet(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  -c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32, +oks: List<&2, Bool>) -> Type:
  +sp0 = List.length(&2, Fr.Saved, rest_cs)
  Sigma<&2, &1, Nt.Wd, w_out => Sigma<&2, &1, List<&2, Nt.Wd>, ws2 => Sigma<&2, &1, List<&2, Nt.Wd>, gs_r2 => Sigma<&2, &1, Nat, pg2 =>
    Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m2 => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 =>
      Ce.P2T(
        K.P2(L.Le(k, bound),
          K.P2(Gw.GrantsKept(gs, gs2),
            K.P2(Ss.OpenAllTrue(gs, oks),
              K.P2(Bl.Same3(m, m2),
                K.P2(Ss.StateInv(n, top, two, ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs_caller, w_out), rest_cs, bank_caller, m2, most),
                  Aw.At(Md.Steps(k, c, most), m2, U32.add(pc_call, 4),
                    U32.from_nat(Fr.Fp(sp0, top, bank_caller)), U32.from_nat(Fr.Alt(sp0, top, bank_caller)),
                    U32.from_nat(sp0), two, 4294967295, gs2, xs, qs)))))),
        @+tail: List<&2, Bool> ->
          {Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks, tail)}, fs) ==
           Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}} : Nt.Res})>>>>>>>

def ExecOut(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  -c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks =>
    Either<&2, &1, Ss.CallWrong(nf, body, vs_args, ws, gs_r, pg, fs, gs, most, oks),
      Either<&2, &1, Ss.CallMore(nf, body, vs_args, ws, gs_r, pg, fs, c, gs, most, oks),
        Either<&2, &1, Ss.CallTrap(bound, nf, body, vs_args, ws, gs_r, pg, fs, c, gs, most, oks),
          ExecRet(bound, nf, n, top, two, bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most, oks)>>>>

def out.wrong(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  ew: {Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == Nt.Res.wrong{} : Nt.Res}) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  (Nil{}, Inl{(Ss.open_all_true.nil(gs), ew)})

def out.more.at.of(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(nf, k),
  em: {Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == Nt.Res.more{} : Nt.Res},
  on: Sigma<&2, &2, List<&2, U32>, vs_on => Sigma<&2, &2, Mm.Buffers, mb_on =>
    Sigma<&2, &2, Nat, b_on => Sigma<&2, &2, Md.Rest, r_on =>
      {Md.Steps(k, c, most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg}>>>>) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  (+vs_on, (+mb_on, (+b_on, (+r_on, hon)))) = on
  (Nil{}, Inr{Inl{(Ss.open_all_true.nil(gs), (em, (k, (vs_on, (mb_on, (b_on, (r_on, (hk, hon))))))))}})

def out.more.at(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +fp1: U32, +alt1: U32, +sp1: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(nf, k),
  em: {Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == Nt.Res.more{} : Nt.Res},
  at: Aw.At(Md.Steps(k, c, most), m1, pc1, fp1, alt1, sp1, two, 4294967295, gs, xs, qs)) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  out.more.at.of(bound, nf, n, top, two, bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, k, m, gs, xs, qs, most, hk, em,
    Is.at.cfg.on(Md.Steps(k, c, most), m1, pc1, fp1, alt1, sp1, two, 4294967295, gs, xs, qs, at))

def out.trap(+b1: Nat, +bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(b1, bound),
  et: {Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == Nt.Res.trap{} : Nt.Res},
  tr: Is.TrapOut5(b1, c, most)) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  (+k, (+hk, hend)) = tr
  (Nil{}, Inr{Inr{Inl{(Ss.open_all_true.nil(gs), (et, (k, (K.le.trans(k, b1, bound, hk, hle), hend))))}}})

def out.ret(+b1: Nat, +bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +w_out: Nt.Wd, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(b1, bound),
  er: @+tail: List<&2, Bool> -> {Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), tail}, fs) == Nt.Res.ret{w_out, Nt.State{ws, gs_r, pg, U32.to_nat(most), tail}} : Nt.Res},
  rt: Is.RetOut5(b1, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs_caller, w_out), rest_cs, bank_caller, pc_call, c, m, 4294967295, gs, xs, qs, most)) ->
  ExecOut(bound, nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  (+k, (+m2, (+hk, (s3, (hsi2, at2))))) = rt
  (Nil{}, Inr{Inr{Inr{(w_out, (ws, (gs_r, (pg, (k, (m2, (gs,
    ((K.le.trans(k, b1, bound, hk, hle), (Gw.grants.kept.same(gs), (Ss.open_all_true.nil(gs), (s3, (hsi2, at2))))),
     er))))))))}}})

def out.lift(+b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +nf2: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>,
  +pg: Nat, +pg2: Nat, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hmore: L.Le(nf, Nat.add(k1, nf2)),
  erun: @+oks: List<&2, Bool> ->
    {Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) ==
     Nt.Ins.run(nf2, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), oks}, fs) : Nt.Res},
  sub: ExecOut(b2, nf2, n, top, two, bank_caller, pc_call, body2, vs2, vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k1, c, most), m1, gs, xs, qs, most)) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match sub:
    case Tuple{+oks, Inl{Tuple{ho, ew}}}:
      (oks, Inl{(ho, Equal.trans(Nt.Res,
        Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
        Nt.Ins.run(nf2, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), oks}, fs), Nt.Res.wrong{}, erun(oks), ew))})
    case Tuple{+oks, Inr{Inl{Tuple{ho, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, hon}}}}}}}}}}}:
      (oks, Inr{Inl{(ho, (Equal.trans(Nt.Res,
        Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
        Nt.Ins.run(nf2, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), oks}, fs), Nt.Res.more{}, erun(oks), em),
        (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
          (K.le.trans(nf, Nat.add(k1, nf2), Nat.add(k1, k2), hmore, Ct.le.add(k1, k1, nf2, k2, K.le.refl(k1), hk2)),
           Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.on{vs_on, mb_on, b_on, r_on},
             Hs.steps.add(k1, k2, c, most), hon)))))))))}})
    case Tuple{+oks, Inr{Inr{Inl{Tuple{ho, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (oks, Inr{Inr{Inl{(ho, (Equal.trans(Nt.Res,
        Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
        Nt.Ins.run(nf2, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), oks}, fs), Nt.Res.trap{}, erun(oks), et),
        (Nat.add(k1, k2), (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
          Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
            Hs.steps.add(k1, k2, c, most), hend)))))}}})
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws3, Tuple{+gs_r3, Tuple{+pg3, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr, Tuple{ho, Tuple{s3_2, Tuple{hsi2, at2}}}}}, er}}}}}}}}}}}}:
      +sp0 = List.length(&2, Fr.Saved, rest_cs)
      (oks, Inr{Inr{Inr{(w_out, (ws3, (gs_r3, (pg3, (Nat.add(k1, k2), (m2, (gs2,
        ((K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
          (hgr, (ho, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
            (hsi2,
             %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
               Aw.At(_, m2, U32.add(pc_call, 4), U32.from_nat(Fr.Fp(sp0, top, bank_caller)), U32.from_nat(Fr.Alt(sp0, top, bank_caller)), U32.from_nat(sp0), two, 4294967295, gs2, xs, qs);
             at2))))),
         +tail => Equal.trans(Nt.Res,
           Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks, tail)}, fs),
           Nt.Ins.run(nf2, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), List.append(&2, Bool, oks, tail)}, fs),
           Nt.Res.ret{w_out, Nt.State{ws3, gs_r3, pg3, U32.to_nat(most), tail}},
           erun(List.append(&2, Bool, oks, tail)), er(tail))))))))))}}})

def out.lift_grow(+b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>,
  +pg: Nat, +pg2: Nat, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers,
  +gs: List<&2, Maybe<&2, Nat>>, +gs1: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hgr1: Gw.GrantsKept(gs, gs1), +ho1: Ss.OpenAllTrue(gs, oks1),
  erun: @+tail: List<&2, Bool> ->
    {Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs) ==
     Nt.Ins.run(nf, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}, fs) : Nt.Res},
  sub: ExecOut(b2, nf, n, top, two, bank_caller, pc_call, body2, vs2, vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k1, c, most), m1, gs1, xs, qs, most)) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match sub:
    case Tuple{+oks2, Inl{Tuple{ho2, ew}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      (oks, Inl{(Ss.open_all_true.app(gs, gs1, oks1, oks2, hgr1, ho1, ho2),
        Equal.trans(Nt.Res,
          Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
          Nt.Ins.run(nf, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), oks2}, fs), Nt.Res.wrong{}, erun(oks2), ew))})
    case Tuple{+oks2, Inr{Inl{Tuple{ho2, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, hon}}}}}}}}}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      (oks, Inr{Inl{(Ss.open_all_true.app(gs, gs1, oks1, oks2, hgr1, ho1, ho2),
        (Equal.trans(Nt.Res,
          Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
          Nt.Ins.run(nf, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), oks2}, fs), Nt.Res.more{}, erun(oks2), em),
         (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
           (Li.le([nf, k1, k2], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (hk2, Unit{}), {==}),
            Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.on{vs_on, mb_on, b_on, r_on},
              Hs.steps.add(k1, k2, c, most), hon)))))))))}})
    case Tuple{+oks2, Inr{Inr{Inl{Tuple{ho2, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      (oks, Inr{Inr{Inl{(Ss.open_all_true.app(gs, gs1, oks1, oks2, hgr1, ho1, ho2),
        (Equal.trans(Nt.Res,
          Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
          Nt.Ins.run(nf, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), oks2}, fs), Nt.Res.trap{}, erun(oks2), et),
         (Nat.add(k1, k2), (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
           Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
             Hs.steps.add(k1, k2, c, most), hend)))))}}})
    case Tuple{+oks2, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws3, Tuple{+gs_r3, Tuple{+pg3, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr2, Tuple{ho2, Tuple{s3_2, Tuple{hsi2, at2}}}}}, er}}}}}}}}}}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      +sp0 = List.length(&2, Fr.Saved, rest_cs)
      (oks, Inr{Inr{Inr{(w_out, (ws3, (gs_r3, (pg3, (Nat.add(k1, k2), (m2, (gs2,
        ((K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
          (Ss.grants.kept.trans(gs, gs1, gs2, hgr1, hgr2),
           (Ss.open_all_true.app(gs, gs1, oks1, oks2, hgr1, ho1, ho2),
            (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
             (hsi2,
              %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
                Aw.At(_, m2, U32.add(pc_call, 4), U32.from_nat(Fr.Fp(sp0, top, bank_caller)), U32.from_nat(Fr.Alt(sp0, top, bank_caller)), U32.from_nat(sp0), two, 4294967295, gs2, xs, qs);
              at2))))),
         +tail =>
           Equal.trans(Nt.Res,
             Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks, tail)}, fs),
             Nt.Ins.run(nf, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), List.append(&2, Bool, oks2, tail)}, fs),
             Nt.Res.ret{w_out, Nt.State{ws3, gs_r3, pg3, U32.to_nat(most), tail}},
             (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, List.append(&2, Bool, oks1, oks2), tail), List.append(&2, Bool, oks1, List.append(&2, Bool, oks2, tail)), list.app.assoc(oks1, oks2, tail)) :
               {Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), _}, fs) ==
                Nt.Ins.run(nf, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), List.append(&2, Bool, oks2, tail)}, fs) : Nt.Res};
              erun(List.append(&2, Bool, oks2, tail))),
             er(tail))))))))))}}})

def out.chain_call(+b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +bank_caller: Bool, +pc_call_outer: U32,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +pc_call: U32, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, b_d)), bound),
  +hge1: L.Le(1n, k1), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  erun: @+oks: List<&2, Bool> ->
    {Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) ==
     Nt.Res.then(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
       w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)) : Nt.Res},
  sub_f: ExecOut(b_cal, p, n, top, two, bank, pc_call, body_f, vs_args, vs, Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, fs, Md.Steps(k1, c, most), m1, gs, xs, qs, most),
  cont_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k2: Nat -> @+m2: Mm.Buffers -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m1, m2) ->
    Ss.StateInv(n, top, two, ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, bank, m2, most) ->
    Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(pc_call, 4),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), two, 4294967295, gs2, xs, qs) ->
    ExecOut(b_d, 1n+p, n, top, two, bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, gs2, xs, qs, most)) ->
  ExecOut(bound, 1n+p, n, top, two, bank_caller, pc_call_outer, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match sub_f:
    case Tuple{+oks1, Inl{Tuple{ho1, ew}}}:
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), Nt.Res.wrong{}, ew)
      (oks1, Inl{(ho1, Equal.trans(Nt.Res, Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs),
        Nt.Res.then(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Res.wrong{}, erun(oks1), ef))})
    case Tuple{+oks1, Inr{Inl{Tuple{ho1, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, hon}}}}}}}}}}}:
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), Nt.Res.more{}, em)
      (oks1, Inr{Inl{(ho1, (Equal.trans(Nt.Res, Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs),
        Nt.Res.then(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Res.more{}, erun(oks1), ef),
        (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
          (Ct.le.add(1n, k1, p, k2, hge1, hk2),
           Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.on{vs_on, mb_on, b_on, r_on},
             Hs.steps.add(k1, k2, c, most), hon)))))))))}})
    case Tuple{+oks1, Inr{Inr{Inl{Tuple{ho1, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), Nt.Res.trap{}, et)
      (oks1, Inr{Inr{Inl{(ho1, (Equal.trans(Nt.Res, Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs),
        Nt.Res.then(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Res.trap{}, erun(oks1), ef),
        (Nat.add(k1, k2),
          (K.le.trans(Nat.add(k1, k2), Nat.add(b1, Nat.add(b_cal, b_d)), bound,
            Li.le([k1, b1, k2, b_cal, b_d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}, (hk1, (hk2, Unit{})), {==}), hle),
           Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
             Hs.steps.add(k1, k2, c, most), hend)))))}}})
    case Tuple{+oks1, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr1, Tuple{ho1, Tuple{+s3_2, Tuple{hsi2, at2}}}}}, er_f}}}}}}}}}}}}:
      +k12 = Nat.add(k1, k2)
      +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
      +hk12 = Ct.le.add(k1, b1, k2, b_cal, hk1, hk2)
      sub_d = cont_d(w_out)(ws2)(gs_r2)(pg2)(k2)(m2)(gs2)(s3_2)(hsi2)(at2)
      er_d : @+tail: List<&2, Bool> ->
        {Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs) ==
         Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}, fs) : Nt.Res} =
        +tail =>
          Equal.trans(Nt.Res,
            Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
            Nt.Res.then(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
              w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
            Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}, fs),
            erun(List.append(&2, Bool, oks1, tail)),
            Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
              Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
              Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}}, er_f(tail)))
      +hle_d : L.Le(Nat.add(Nat.add(b1, b_cal), b_d), bound) =
        K.le.trans(Nat.add(Nat.add(b1, b_cal), b_d), Nat.add(b1, Nat.add(b_cal, b_d)), bound,
          Li.le([b1, b_cal, b_d], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==}), hle)
      sub_d2 : ExecOut(b_d, 1n+p, n, top, two, bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k12, c, most), m2, gs2, xs, qs, most) =
        (%Equal.sym(Md.Cfg, Md.Steps(k12, c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
          ExecOut(b_d, 1n+p, n, top, two, bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, _, m2, gs2, xs, qs, most);
         sub_d)
      out.lift_grow(Nat.add(b1, b_cal), b_d, bound, 1n+p, n, top, two, bank_caller, pc_call_outer,
        body, d_ins, vs, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws, ws2, gs_r, gs_r2, pg, pg2, fs,
        c, k12, m, m2, gs, gs2, oks1, xs, qs, most, hle_d, hk12, s3_12, hgr1, ho1,
        +tail => er_d(tail), sub_d2)

def out.weaken(+b1: Nat, +b2: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(b1, b2),
  sub: ExecOut(b1, nf, n, top, two, bank_caller, pc_call, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most)) ->
  ExecOut(b2, nf, n, top, two, bank_caller, pc_call, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match sub:
    case Tuple{+oks, Inl{hw}}:
      (oks, Inl{hw})
    case Tuple{+oks, Inr{Inl{hm}}}:
      (oks, Inr{Inl{hm}})
    case Tuple{+oks, Inr{Inr{Inl{Tuple{ho, Tuple{et, Tuple{+k, Tuple{+hk, hend}}}}}}}}:
      (oks, Inr{Inr{Inl{(ho, (et, (k, (K.le.trans(k, b1, b2, hk, hle), hend))))}}})
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk, rest}, er}}}}}}}}}}}}:
      (oks, Inr{Inr{Inr{(w_out, (ws2, (gs_r2, (pg2, (k, (m2, (gs2, ((K.le.trans(k, b1, b2, hk, hle), rest), er))))))))}}})

def out.chain_fix.ret_true(+b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +n: Re.Nums, +top: Nat,
  +bank_caller: Bool, +pc_call_outer: U32,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>,
  +pg: Nat, +pg2: Nat, +w_out: Nt.Wd, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m2: Mm.Buffers,
  +gs: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound),
  +hk12: L.Le(Nat.add(k1, k2), Nat.add(b1, b_cal)), +s3_12: Bl.Same3(m, m2),
  +hgr1: Gw.GrantsKept(gs, gs2), +ho1: Ss.OpenAllTrue(gs, oks1),
  etrue: {Nt.Test.run(Nt.Test.none{}, w_out, w_out) == Some{True{}} : Maybe<&2, Bool>},
  erun: @+oks: List<&2, Bool> ->
    {Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) ==
     Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
       w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)) : Nt.Res},
  er_f: @+tail: List<&2, Bool> ->
    {Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs) ==
     Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}} : Nt.Res},
  rt: Is.RetOut5(4n, n, top, ws2, gs_r2, pg2, Nt.Wds.snoc(vs_caller, Nt.Status.none()), rest_cs, bank_caller, pc_call_outer, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, 4294967295, gs2, xs, qs, most)) ->
  ExecOut(bound, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  (+k3, (+m3, (+hk3, (s3_3, (hsi3, at3))))) = rt
  +k12 = Nat.add(k1, k2)
  +sp0 = List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  +hk_tot : L.Le(Nat.add(k12, k3), bound) =
    K.le.trans(Nat.add(k12, k3), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
      Li.le([k12, b1, b_cal, k3, b_d], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.Two{Li.E.v{3n}, Li.E.k{4n}}],
        Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{4n}, Li.E.v{4n}}}}, (hk12, (hk3, Unit{})), {==}), hle)
  +estep : {Md.Steps(Nat.add(k12, k3), c, most) == Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(Nat.add(k12, k3), c, most), Md.Steps(k3, Md.Steps(k12, c, most), most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most),
      Hs.steps.add(k12, k3, c, most),
      Equal.cong(Md.Cfg, Md.Cfg, z => Md.Steps(k3, z, most), Md.Steps(k12, c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)))
  (oks1, Inr{Inr{Inr{(Nt.Status.none(), (ws2, (gs_r2, (pg2, (Nat.add(k12, k3), (m3, (gs2,
    ((hk_tot, (hgr1, (ho1, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12),
      (hsi3,
       %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k12, k3), c, most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), estep) :
         Aw.At(_, m3, U32.add(pc_call_outer, 4), U32.from_nat(Fr.Fp(sp0, top, bank_caller)), U32.from_nat(Fr.Alt(sp0, top, bank_caller)), U32.from_nat(sp0), two, 4294967295, gs2, xs, qs);
       at3))))),
     +tail =>
       Equal.trans(Nt.Res,
         Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
         Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
         Nt.Res.ret{Nt.Status.none(), Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}},
         erun(List.append(&2, Bool, oks1, tail)),
         Equal.trans(Nt.Res,
           Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
           Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
           Nt.Res.ret{Nt.Status.none(), Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}},
           Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
             Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
             Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}}, er_f(tail)),
           Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.need.if(z, w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
             Nt.Test.run(Nt.Test.none{}, w_out, w_out), Some{True{}}, etrue)))))))))))}}})

def out.chain_fix.ret_false(+b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +n: Re.Nums, +top: Nat,
  +bank_caller: Bool, +pc_call_outer: U32,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins, +q0: Cd.Out,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>,
  +pg: Nat, +pg2: Nat, +w_out: Nt.Wd, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m2: Mm.Buffers,
  +gs: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound),
  +hk12: L.Le(Nat.add(k1, k2), Nat.add(b1, b_cal)), +s3_12: Bl.Same3(m, m2),
  +hgr1: Gw.GrantsKept(gs, gs2), +ho1: Ss.OpenAllTrue(gs, oks1),
  efalse: {Nt.Test.run(Nt.Test.none{}, w_out, w_out) == Some{False{}} : Maybe<&2, Bool>},
  erun: @+oks: List<&2, Bool> ->
    {Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) ==
     Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
       w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)) : Nt.Res},
  er_f: @+tail: List<&2, Bool> ->
    {Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs) ==
     Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}} : Nt.Res},
  st3: Is.Step5(2n, n, top, ws2, gs_r2, pg2, Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, bank, q0, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, 4294967295, gs2, xs, qs, most),
  cont_d: @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 ->
    Bl.Same3(m2, m3) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, bank, m3, most) ->
    Bl.Block(Ex.Out.xs(q0), n, m3, pc3, kc3) ->
    Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, pc3,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(b_d, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, gs2, xs, qs, most)) ->
  ExecOut(bound, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  (+k3, (+m3, (+pc3, (+kc3, (+hk3, (+s3_3, (hb3, (hsi3, at3)))))))) = st3
  +k12 = Nat.add(k1, k2)
  +k123 = Nat.add(k12, k3)
  +two = U32.from_nat(Nat.double(top))
  +s3_123 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12)
  +hk123 = Ct.le.add(k12, Nat.add(b1, b_cal), k3, 4n, hk12, K.le.trans(k3, 2n, 4n, hk3, {==}))
  +estep : {Md.Steps(k123, c, most) == Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(k123, c, most), Md.Steps(k3, Md.Steps(k12, c, most), most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most),
      Hs.steps.add(k12, k3, c, most),
      Equal.cong(Md.Cfg, Md.Cfg, z => Md.Steps(k3, z, most), Md.Steps(k12, c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)))
  sub_d = cont_d(k3)(m3)(pc3)(kc3)(s3_3)(hsi3)(hb3)(at3)
  sub_d2 : ExecOut(b_d, 1n+p, n, top, two, bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k123, c, most), m3, gs2, xs, qs, most) =
    (%Equal.sym(Md.Cfg, Md.Steps(k123, c, most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), estep) :
      ExecOut(b_d, 1n+p, n, top, two, bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, _, m3, gs2, xs, qs, most);
     sub_d)
  +hle_d : L.Le(Nat.add(Nat.add(Nat.add(b1, b_cal), 4n), b_d), bound) =
    K.le.trans(Nat.add(Nat.add(Nat.add(b1, b_cal), 4n), b_d), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
      Li.le([b1, b_cal, b_d], [], Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{4n}}, Li.E.v{2n}},
        Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.v{2n}}}}, Unit{}, {==}), hle)
  out.lift_grow(Nat.add(Nat.add(b1, b_cal), 4n), b_d, bound, 1n+p, n, top, two, bank_caller, pc_call_outer,
    body, d_ins, vs, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws, ws2, gs_r, gs_r2, pg, pg2, fs,
    c, k123, m, m3, gs, gs2, oks1, xs, qs, most, hle_d, hk123, s3_123, hgr1, ho1,
    +tail =>
      Equal.trans(Nt.Res,
        Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
        Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}, fs),
        erun(List.append(&2, Bool, oks1, tail)),
        Equal.trans(Nt.Res,
          Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
          Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
          Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}, fs),
          Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
            Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
            Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}}, er_f(tail)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.need.if(z, w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
            Nt.Test.run(Nt.Test.none{}, w_out, w_out), Some{False{}}, efalse))),
    sub_d2)

def out.chain_fix.ret_check(tb: Maybe<&2, Bool>,
  +b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +n: Re.Nums, +top: Nat,
  +bank_caller: Bool, +pc_call_outer: U32,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins, +q0: Cd.Out,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>,
  +pg: Nat, +pg2: Nat, +w_out: Nt.Wd, +fs: List<&2, Nt.Fun>,
  +pc_call: U32, +kc_tr: U32, +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  +gs: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +etb: {Nt.Test.run(Nt.Test.none{}, w_out, w_out) == tb : Maybe<&2, Bool>},
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound),
  +hk12: L.Le(Nat.add(k1, k2), Nat.add(b1, b_cal)), +s3_12: Bl.Same3(m, m2), +s3_2: Bl.Same3(m1, m2),
  +hgr1: Gw.GrantsKept(gs, gs2), +ho1: Ss.OpenAllTrue(gs, oks1),
  +hvs_top: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hvs2_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  hdat2: F.At(m2, 3, U32.add(pc_call_outer, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi2: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, bank, m2, most),
  hb_tr2: Bl.Block(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))), n, m2, U32.add(pc_call, 4), kc_tr),
  at2: Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(pc_call, 4),
    U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs),
  erun: @+oks: List<&2, Bool> ->
    {Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) ==
     Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
       w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)) : Nt.Res},
  er_f: @+tail: List<&2, Bool> ->
    {Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs) ==
     Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), tail}} : Nt.Res},
  cont_d: @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 ->
    Bl.Same3(m2, m3) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, bank, m3, most) ->
    Bl.Block(Ex.Out.xs(q0), n, m3, pc3, kc3) ->
    Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, pc3,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(b_d, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, gs2, xs, qs, most)) ->
  ExecOut(bound, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match tb etb:
    case None{} enone:
      +er_f0 : {Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs) == Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), Nil{}}} : Nt.Res} =
        (%K.app.nil(Bool, oks1) : {Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), _}, fs) == Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), Nil{}}} : Nt.Res}; er_f(Nil{}))
      +ew1 = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs),
        Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), Nil{}}}, er_f0)
      +ew2 = Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.need.if(z, w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), Nil{}}, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Test.run(Nt.Test.none{}, w_out, w_out), None{}, enone)
      (oks1, Inl{(ho1, Equal.trans(Nt.Res,
        Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs),
        Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Res.wrong{}, erun(oks1),
        Equal.trans(Nt.Res,
          Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
          Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), Nil{}}, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
          Nt.Res.wrong{}, ew1, ew2)))})
    case Some{True{}} +etrue:
      out.chain_fix.ret_true(b1, b_cal, b_d, bound, p, n, top, bank_caller, pc_call_outer, body, body_f, d_ins,
        vs, vs_args, vs_caller, rest_cs, ws, ws2, gs_r, gs_r2, pg, pg2, w_out, fs, c, k1, k2, m, m2, gs, gs2, oks1, xs, qs, most,
        hle, hk12, s3_12, hgr1, ho1, etrue, erun, er_f,
        Is.step.fix.none_check(n, top, ws2, gs_r2, pg2, vs, w_out, pc_call_outer, bank_caller, vs_caller, rest_cs, bank,
          q0, True{}, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(pc_call, 4), kc_tr, 4294967295, gs2, xs, qs, most,
          hvs_top, hvs2_top, hsp, hbool, hu, etrue, hdat2, hsi2, hb_tr2, at2))
    case Some{False{}} +efalse:
      out.chain_fix.ret_false(b1, b_cal, b_d, bound, p, n, top, bank_caller, pc_call_outer, body, body_f, d_ins, q0,
        vs, vs_args, vs_caller, rest_cs, bank, ws, ws2, gs_r, gs_r2, pg, pg2, w_out, fs, c, k1, k2, m, m2, gs, gs2, oks1, xs, qs, most,
        hle, hk12, s3_12, hgr1, ho1, efalse, erun, er_f,
        Is.step.fix.none_check(n, top, ws2, gs_r2, pg2, vs, w_out, pc_call_outer, bank_caller, vs_caller, rest_cs, bank,
          q0, False{}, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(pc_call, 4), kc_tr, 4294967295, gs2, xs, qs, most,
          hvs_top, hvs2_top, hsp, hbool, hu, efalse, hdat2, hsi2, hb_tr2, at2),
        cont_d)

def out.chain_fix(+b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +n: Re.Nums, +top: Nat,
  +bank_caller: Bool, +pc_call_outer: U32,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins, +q0: Cd.Out,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +pc_call: U32, +kc_tr: U32, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound),
  +hge1: L.Le(1n, k1), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hvs_top: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hvs2_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  hdat1: F.At(m1, 3, U32.add(pc_call_outer, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  hb_tr1: Bl.Block(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))), n, m1, U32.add(pc_call, 4), kc_tr),
  erun: @+oks: List<&2, Bool> ->
    {Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) ==
     Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
       w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)) : Nt.Res},
  sub_f: ExecOut(b_cal, p, n, top, U32.from_nat(Nat.double(top)), bank, pc_call, body_f, vs_args, vs, Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, fs, Md.Steps(k1, c, most), m1, gs, xs, qs, most),
  cont_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k2: Nat -> @+k3: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m1, m2) -> Bl.Same3(m2, m3) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, bank, m3, most) ->
    Bl.Block(Ex.Out.xs(q0), n, m3, pc3, kc3) ->
    Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, pc3,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(b_d, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, gs2, xs, qs, most)) ->
  ExecOut(bound, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match sub_f:
    case Tuple{+oks1, Inl{Tuple{ho1, ew}}}:
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), Nt.Res.wrong{}, ew)
      (oks1, Inl{(ho1, Equal.trans(Nt.Res, Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs),
        Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Res.wrong{}, erun(oks1), ef))})
    case Tuple{+oks1, Inr{Inl{Tuple{ho1, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, hon}}}}}}}}}}}:
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), Nt.Res.more{}, em)
      (oks1, Inr{Inl{(ho1, (Equal.trans(Nt.Res, Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs),
        Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Res.more{}, erun(oks1), ef),
        (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
          (Ct.le.add(1n, k1, p, k2, hge1, hk2),
           Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.on{vs_on, mb_on, b_on, r_on},
             Hs.steps.add(k1, k2, c, most), hon)))))))))}})
    case Tuple{+oks1, Inr{Inr{Inl{Tuple{ho1, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), Nt.Res.trap{}, et)
      (oks1, Inr{Inr{Inl{(ho1, (Equal.trans(Nt.Res, Nt.Ins.run(1n+p, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs),
        Nt.Res.need(Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks1}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nt.Res.trap{}, erun(oks1), ef),
        (Nat.add(k1, k2),
          (K.le.trans(Nat.add(k1, k2), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([k1, b1, k2, b_cal, b_d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.k{4n}, Li.E.v{4n}}}}, (hk1, (hk2, Unit{})), {==}), hle),
           Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
             Hs.steps.add(k1, k2, c, most), hend)))))}}})
    case Tuple{+oks1, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr1, Tuple{ho1, Tuple{+s3_2, Tuple{hsi2, at2}}}}}, er_f}}}}}}}}}}}}:
      +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
      +hdat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, U32.add(pc_call_outer, 3)), Me.Read(m1, 3, U32.add(pc_call_outer, 3)), Some{U32.from_nat(List.length(&2, Nt.Wd, vs_caller))}, Bl.same3.read(m1, m2, U32.add(pc_call_outer, 3), s3_2), hdat1)
      +hb_tr2 = Bl.block.same3(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))), n, m1, m2, U32.add(pc_call, 4), kc_tr, s3_2, hb_tr1)
      out.chain_fix.ret_check(Nt.Test.run(Nt.Test.none{}, w_out, w_out),
        b1, b_cal, b_d, bound, p, n, top, bank_caller, pc_call_outer, body, body_f, d_ins, q0,
        vs, vs_args, vs_caller, rest_cs, bank, ws, ws2, gs_r, gs_r2, pg, pg2, w_out, fs,
        pc_call, kc_tr, c, k1, k2, m, m1, m2, gs, gs2, oks1, xs, qs, most,
        {==}, hle, Ct.le.add(k1, b1, k2, b_cal, hk1, hk2), s3_12, s3_2, hgr1, ho1,
        hvs_top, hvs2_top, hsp, hbool, hu, hdat2, hsi2, hb_tr2, at2, erun, er_f,
        +k3 => +m3 => +pc3 => +kc3 => s3_3 => hsi3 => hb3 => at3 => cont_d(w_out)(ws2)(gs_r2)(pg2)(k2)(k3)(m2)(m3)(pc3)(kc3)(gs2)(s3_2)(s3_3)(hsi3)(hb3)(at3))

def exec.step_go.peeled(+q0: Cd.Out, +m0: Cd.Out, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 2n), +s3: Bl.Same3(m, m1),
  +hsi1: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  peeled: Sigma<&2, &2, U32, kc1 => Bl.Block(Ex.Out.xs(q0), n, m1, Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), kc1)>,
  at1: Aw.At(Md.Steps(k, c, most), m1, Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)),
    U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)) ->
  Is.Step5(2n, n, top, ws, gs_r, pg, vs, cs, bank, q0, c, m, 4294967295, gs, xs, qs, most):
  (+kc1, hbq1) = peeled
  (k, (m1, (Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), (kc1, (hk, (s3, (hbq1, (hsi1, at1))))))))

def exec.step_go.of(+q0: Cd.Out, +m0: Cd.Out, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  pmq: Ex.Peel(m0, q0),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Go(Cd.Out.count(q0), m0)), n, m, pc, kc),
  jr: Ex.JumpRes(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank,
    Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), 2n, c, m, 4294967295, gs, xs, qs, most)) ->
  Is.Step5(2n, n, top, ws, gs_r, pg, vs, cs, bank, q0, c, m, 4294967295, gs, xs, qs, most):
  (+k, (+m1, (hk, (+s3, (sm, (_, (_, (hi1, at1)))))))) = jr
  +two = U32.from_nat(Nat.double(top))
  +go_o = Cd.Go(Cd.Out.count(q0), m0)
  +hsi1 = Is.state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm, hi1, hsi)
  +hb1 = Bl.block.same3(Ex.Out.xs(go_o), n, m, m1, pc, kc, s3, hb)
  pgq = Ex.peel.trans(go_o, m0, q0, Ex.peel.go(Cd.Out.count(q0), m0), pmq)
  exec.step_go.peeled(q0, m0, n, top, ws, gs_r, pg, vs, cs, bank, c, k, m, m1, pc, gs, xs, qs, most, hk, s3, hsi1, pgq(n)(m1)(pc)(kc)(hb1), at1)

def exec.step_go(+q0: Cd.Out, +m0: Cd.Out, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top), +htop: Li.Le(1n, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  pmq: Ex.Peel(m0, q0),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  +hb: Bl.Block(Ex.Out.xs(Cd.Go(Cd.Out.count(q0), m0)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)) ->
  Is.Step5(2n, n, top, ws, gs_r, pg, vs, cs, bank, q0, c, m, 4294967295, gs, xs, qs, most):
  +two = U32.from_nat(Nat.double(top))
  exec.step_go.of(q0, m0, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, kc, gs, xs, qs, most, pmq, hsi, hb,
    Ex.go.step(Cd.Out.count(q0), m0, n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, c, m, pc, kc, 4294967295, gs, xs, qs, most,
      Is.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
      hvs_top, htop, hsp, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at))

def step5.to_out(+b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat,
  +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>,
  +pg: Nat, +pg2: Nat, +fs: List<&2, Nt.Fun>,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bound),
  erun: @+oks: List<&2, Bool> ->
    {Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) ==
     Nt.Ins.run(nf, body2, vs2, Nt.State{ws2, gs_r2, pg2, U32.to_nat(most), oks}, fs) : Nt.Res},
  st: Is.Step5(b1, n, top, ws2, gs_r2, pg2, vs2, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, r, c, m, 4294967295, gs, xs, qs, most),
  go: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Bl.Block(Ex.Out.xs(r), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), vs2, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, c, most), m1, pc1,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(b2, nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body2, vs2, vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k1, c, most), m1, gs, xs, qs, most)) ->
  ExecOut(bound, nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))) = st
  out.lift(b1, b2, bound, nf, nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call,
    body, body2, vs, vs2, vs_caller, rest_cs, ws, ws2, gs_r, gs_r2, pg, pg2, fs,
    c, k1, m, m1, gs, xs, qs, most, hle, hk1, s3_1,
    Li.le([nf, k1], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}),
    erun, go(k1)(m1)(pc1)(kc1)(s3_1)(hb1)(hsi1)(at1))

# Section 3: Per-Instruction Execution Helpers
# --------------------------------------------

def prog_env.top1(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers,
  henv: Ss.ProgEnv(c, ds, top, ps, ls, m)) -> Li.Le(1n, top):
  (_, (h8, _)) = henv
  Li.le([top], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (h8, Unit{}), {==})

def prog_env.fits24(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers,
  henv: Ss.ProgEnv(c, ds, top, ps, ls, m)) -> {N.fits(24n, top) == True{} : Bool}:
  (_, (_, (h24, _))) = henv
  h24

def prog_env.bools(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers,
  henv: Ss.ProgEnv(c, ds, top, ps, ls, m)) -> Ln.Bools(Ex.Nums.ls(Re.Nums{ps, Lk.Labels.trie(ls)})):
  (_, (_, (_, (_, (_, ((_, (_, hb)), _)))))) = henv
  hb

def prog_env.inj(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers,
  henv: Ss.ProgEnv(c, ds, top, ps, ls, m)) -> Ln.Inj(Ex.Nums.ls(Re.Nums{ps, Lk.Labels.trie(ls)})):
  (_, (_, (_, (_, (_, ((_, (hi, _)), _)))))) = henv
  hi

def hd_sp.to_hsp(+d: Nat, +sp0: Nat, h: Li.Le(Nat.add(d, 1n+sp0), 15n)) -> Li.Le(2n+sp0, 16n):
  Li.le([d, sp0], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{15n}}],
    Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.k{16n}, (h, Unit{}), {==})

def bool.not.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b h:
    case False{} _: {==}
    case True{} hf: K.ff({True{} == False{} : Bool}, hf)

def bool.not_eq.false(+b: Nat, h: {Bool.not(Nat.is_eq(b, 1n)) == True{} : Bool}) -> {Nat.is_eq(b, 1n) == False{} : Bool}:
  bool.not.true(Nat.is_eq(b, 1n), h)

def snoc.valid_le(+vs: List<&2, Nt.Wd>, +w: Nt.Wd, +top: Nat, h: Li.Le(1n+List.length(&2, Nt.Wd, vs), top)) ->
  Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top):
  %Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+List.length(&2, Nt.Wd, vs), Ct.snoc.len(vs, w)) : Li.Le(_, top)
  h

def dat.same3(+m: Mm.Buffers, +m1: Mm.Buffers, +pc_call: U32, +vs_caller: List<&2, Nt.Wd>,
  +s3: Bl.Same3(m, m1), hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller)))) ->
  F.At(m1, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))):
  Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, U32.add(pc_call, 3)), Me.Read(m, 3, U32.add(pc_call, 3)),
    Some{U32.from_nat(List.length(&2, Nt.Wd, vs_caller))}, Bl.same3.read(m, m1, U32.add(pc_call, 3), s3), hdat)

def top.of_test(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +t: Nat, +h0: Cd.Out, +m0: Cd.Out, +top: Nat,
  ht: Li.Le(Ex.Out.top(Cd.Exp.need(x, True{}, t,
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t),
      Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(h0), Cd.Out.count(m0), h0)))), top)) ->
  Li.Le(Ex.Out.top(h0), top):
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +h1 = K.le.trans(Ex.Out.top(Cd.Exp.need(y, ok2, u, st)), Ex.Out.top(Cd.Exp.need(x, True{}, t, Cd.Exp.need(y, ok2, u, st))), top,
    Is.out.top.need.ge(x, True{}, t, Cd.Exp.need(y, ok2, u, st)), ht)
  +h2 = K.le.trans(Ex.Out.top(st), Ex.Out.top(Cd.Exp.need(y, ok2, u, st)), top, Is.out.top.need.ge(y, ok2, u, st), h1)
  %Ex.out.top.steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0) : Li.Le(_, top)
  h2

def ins.run.let(nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.let{e, d}, ls, s, fs) == Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(nf, d, Nt.Wds.snoc(ls, w), s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.if(nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Nt.Res.if(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(nf, h, ls, s, fs), u => Nt.Ins.run(nf, m, ls, s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.cell(nf: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.cell{t, es, d}, ls, s, fs) == Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.store(nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.store{a, i, e, d}, ls, s, fs) == Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(nf, d, ls, s2, fs)))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.set(nf: Nat, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.set{i, e, d}, ls, s, fs) == Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(nf, d, ls, Nt.State.set(s, i, w), fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.put(nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d}, ls, s, fs) == Nt.Res.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), p => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p, b), s2 => Nt.Ins.run(nf, d, ls, s2, fs)))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.grow(nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.grow{e, d}, ls, s, fs) == Nt.Res.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_get(nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.flat_get{e, d}, ls, s, fs) == Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(nf, d, Nt.Wds.snoc(ls, w), s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_set(nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.flat_set{a, e, d}, ls, s, fs) == Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(nf, d, ls, s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_grow(nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.flat_grow{e, d}, ls, s, fs) == Nt.Res.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.ret(nf: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.ret{e}, ls, s, fs) == Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.trap(nf: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.trap{}, ls, s, fs) == Nt.Res.trap{} : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def res.num.wd(w: Nt.Wd, -f: Nat -> Nt.Res) ->
  Either<&2, &2, Sigma<&2, &2, Nat, k => {w == Nt.Wd.num{k} : Nt.Wd}>, {Nt.Res.num(Some{w}, f) == Nt.Res.wrong{} : Nt.Res}>:
  match w:
    case Nt.Wd.num{+k}: Inl{(k, {==})}
    case Nt.Wd.ptr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.ctor{_}: Inr{{==}}
    case Nt.Wd.odd{_}: Inr{{==}}
    case Nt.Wd.lab{_}: Inr{{==}}
    case Nt.Wd.rfl{}: Inr{{==}}
    case Nt.Wd.opq{}: Inr{{==}}
    case Nt.Wd.nil{}: Inr{{==}}
    case Nt.Wd.nat{_}: Inr{{==}}
    case Nt.Wd.word{_, _}: Inr{{==}}
    case Nt.Wd.u32{_}: Inr{{==}}
    case Nt.Wd.fun{_}: Inr{{==}}
    case Nt.Wd.exp{_}: Inr{{==}}
    case Nt.Wd.none{}: Inr{{==}}
    case Nt.Wd.hdr{_, _}: Inr{{==}}
    case Nt.Wd.fwd{_}: Inr{{==}}
    case Nt.Wd.adr{_}: Inr{{==}}
    case Nt.Wd.arr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.flat{_, _}: Inr{{==}}
    case Nt.Wd.slot{_, _}: Inr{{==}}
    case Nt.Wd.raw{_}: Inr{{==}}

def res.num.split.of(+w: Nt.Wd, -f: Nat -> Nt.Res,
  h: Either<&2, &2, Sigma<&2, &2, Nat, k => {w == Nt.Wd.num{k} : Nt.Wd}>, {Nt.Res.num(Some{w}, f) == Nt.Res.wrong{} : Nt.Res}>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, k => {Some{w} == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}>, {Nt.Res.num(Some{w}, f) == Nt.Res.wrong{} : Nt.Res}>:
  match h:
    case Inl{Tuple{+k, ew}}: Inl{(k, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, z => Some{z}, w, Nt.Wd.num{k}, ew))}
    case Inr{er}: Inr{er}

def res.num.split(m: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res) ->
  Either<&2, &2, Sigma<&2, &2, Nat, k => {m == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}>, {Nt.Res.num(m, f) == Nt.Res.wrong{} : Nt.Res}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}: res.num.split.of(w, f, res.num.wd(w, f))

def res.byte.wd(w: Nt.Wd, -f: Word(8n) -> Nt.Res) ->
  Either<&2, &2, Sigma<&2, &2, Word(8n), b => {w == Nt.Wd.word{8n, b} : Nt.Wd}>, {Nt.Res.byte(Some{w}, f) == Nt.Res.wrong{} : Nt.Res}>:
  match w:
    case Nt.Wd.word{0n, _}: Inr{{==}}
    case Nt.Wd.word{1n, _}: Inr{{==}}
    case Nt.Wd.word{2n, _}: Inr{{==}}
    case Nt.Wd.word{3n, _}: Inr{{==}}
    case Nt.Wd.word{4n, _}: Inr{{==}}
    case Nt.Wd.word{5n, _}: Inr{{==}}
    case Nt.Wd.word{6n, _}: Inr{{==}}
    case Nt.Wd.word{7n, _}: Inr{{==}}
    case Nt.Wd.word{8n, +b}: Inl{(b, {==})}
    case Nt.Wd.word{9n+_, _}: Inr{{==}}
    case Nt.Wd.ptr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.ctor{_}: Inr{{==}}
    case Nt.Wd.odd{_}: Inr{{==}}
    case Nt.Wd.lab{_}: Inr{{==}}
    case Nt.Wd.rfl{}: Inr{{==}}
    case Nt.Wd.opq{}: Inr{{==}}
    case Nt.Wd.nil{}: Inr{{==}}
    case Nt.Wd.nat{_}: Inr{{==}}
    case Nt.Wd.u32{_}: Inr{{==}}
    case Nt.Wd.fun{_}: Inr{{==}}
    case Nt.Wd.exp{_}: Inr{{==}}
    case Nt.Wd.none{}: Inr{{==}}
    case Nt.Wd.hdr{_, _}: Inr{{==}}
    case Nt.Wd.fwd{_}: Inr{{==}}
    case Nt.Wd.adr{_}: Inr{{==}}
    case Nt.Wd.num{_}: Inr{{==}}
    case Nt.Wd.arr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.flat{_, _}: Inr{{==}}
    case Nt.Wd.slot{_, _}: Inr{{==}}
    case Nt.Wd.raw{_}: Inr{{==}}

def res.byte.split.of(+w: Nt.Wd, -f: Word(8n) -> Nt.Res,
  h: Either<&2, &2, Sigma<&2, &2, Word(8n), b => {w == Nt.Wd.word{8n, b} : Nt.Wd}>, {Nt.Res.byte(Some{w}, f) == Nt.Res.wrong{} : Nt.Res}>) ->
  Either<&2, &2, Sigma<&2, &2, Word(8n), b => {Some{w} == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}>, {Nt.Res.byte(Some{w}, f) == Nt.Res.wrong{} : Nt.Res}>:
  match h:
    case Inl{Tuple{+b, ew}}: Inl{(b, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, z => Some{z}, w, Nt.Wd.word{8n, b}, ew))}
    case Inr{er}: Inr{er}

def res.byte.split(m: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res) ->
  Either<&2, &2, Sigma<&2, &2, Word(8n), b => {m == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}>, {Nt.Res.byte(m, f) == Nt.Res.wrong{} : Nt.Res}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}: res.byte.split.of(w, f, res.byte.wd(w, f))

def flat.get.wd(+fm: Nt.Wd, w: Nt.Wd) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => {w == Nt.Wd.adr{a0} : Nt.Wd}>, {Nt.Flat.get(fm, Some{w}) == None{} : Maybe<&2, Nt.Wd>}>:
  match w:
    case Nt.Wd.adr{+a0}: Inl{(a0, {==})}
    case Nt.Wd.ptr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.ctor{_}: Inr{{==}}
    case Nt.Wd.odd{_}: Inr{{==}}
    case Nt.Wd.lab{_}: Inr{{==}}
    case Nt.Wd.rfl{}: Inr{{==}}
    case Nt.Wd.opq{}: Inr{{==}}
    case Nt.Wd.nil{}: Inr{{==}}
    case Nt.Wd.nat{_}: Inr{{==}}
    case Nt.Wd.word{_, _}: Inr{{==}}
    case Nt.Wd.u32{_}: Inr{{==}}
    case Nt.Wd.fun{_}: Inr{{==}}
    case Nt.Wd.exp{_}: Inr{{==}}
    case Nt.Wd.none{}: Inr{{==}}
    case Nt.Wd.hdr{_, _}: Inr{{==}}
    case Nt.Wd.fwd{_}: Inr{{==}}
    case Nt.Wd.num{_}: Inr{{==}}
    case Nt.Wd.arr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.flat{_, _}: Inr{{==}}
    case Nt.Wd.slot{_, _}: Inr{{==}}
    case Nt.Wd.raw{_}: Inr{{==}}

def flat.get.split.of(+fm: Nt.Wd, +w: Nt.Wd,
  h: Either<&2, &2, Sigma<&2, &2, Nat, a0 => {w == Nt.Wd.adr{a0} : Nt.Wd}>, {Nt.Flat.get(fm, Some{w}) == None{} : Maybe<&2, Nt.Wd>}>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => {Some{w} == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.get(fm, Some{w}) == None{} : Maybe<&2, Nt.Wd>}>:
  match h:
    case Inl{Tuple{+a0, ew}}: Inl{(a0, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, z => Some{z}, w, Nt.Wd.adr{a0}, ew))}
    case Inr{er}: Inr{er}

def flat.get.split(+fm: Nt.Wd, m: Maybe<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => {m == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.get(fm, m) == None{} : Maybe<&2, Nt.Wd>}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}: flat.get.split.of(fm, w, flat.get.wd(fm, w))

def flat.set.wd(+fm: Nt.Wd, w: Nt.Wd, +ew: Nt.Wd) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => {w == Nt.Wd.adr{a0} : Nt.Wd}>, {Nt.Flat.set(fm, Some{w}, ew) == None{} : Maybe<&2, Nt.Wd>}>:
  match w:
    case Nt.Wd.adr{+a0}: Inl{(a0, {==})}
    case Nt.Wd.ptr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.ctor{_}: Inr{{==}}
    case Nt.Wd.odd{_}: Inr{{==}}
    case Nt.Wd.lab{_}: Inr{{==}}
    case Nt.Wd.rfl{}: Inr{{==}}
    case Nt.Wd.opq{}: Inr{{==}}
    case Nt.Wd.nil{}: Inr{{==}}
    case Nt.Wd.nat{_}: Inr{{==}}
    case Nt.Wd.word{_, _}: Inr{{==}}
    case Nt.Wd.u32{_}: Inr{{==}}
    case Nt.Wd.fun{_}: Inr{{==}}
    case Nt.Wd.exp{_}: Inr{{==}}
    case Nt.Wd.none{}: Inr{{==}}
    case Nt.Wd.hdr{_, _}: Inr{{==}}
    case Nt.Wd.fwd{_}: Inr{{==}}
    case Nt.Wd.num{_}: Inr{{==}}
    case Nt.Wd.arr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.flat{_, _}: Inr{{==}}
    case Nt.Wd.slot{_, _}: Inr{{==}}
    case Nt.Wd.raw{_}: Inr{{==}}

def flat.set.split.of(+fm: Nt.Wd, +w: Nt.Wd, +ew: Nt.Wd,
  h: Either<&2, &2, Sigma<&2, &2, Nat, a0 => {w == Nt.Wd.adr{a0} : Nt.Wd}>, {Nt.Flat.set(fm, Some{w}, ew) == None{} : Maybe<&2, Nt.Wd>}>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => {Some{w} == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.set(fm, Some{w}, ew) == None{} : Maybe<&2, Nt.Wd>}>:
  match h:
    case Inl{Tuple{+a0, ew0}}: Inl{(a0, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, z => Some{z}, w, Nt.Wd.adr{a0}, ew0))}
    case Inr{er}: Inr{er}

def flat.set.split(+fm: Nt.Wd, m: Maybe<&2, Nt.Wd>, +ew: Nt.Wd) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => {m == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.set(fm, m, ew) == None{} : Maybe<&2, Nt.Wd>}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}: flat.set.split.of(fm, w, ew, flat.set.wd(fm, w, ew))

def wd.place.num(+a0: Nat, w: Nt.Wd) ->
  Either<&2, &2, Sigma<&2, &2, Nat, off => {w == Nt.Wd.num{off} : Nt.Wd}>, {Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{w}) == None{} : Maybe<&2, Nt.Place>}>:
  match w:
    case Nt.Wd.num{+off}: Inl{(off, {==})}
    case Nt.Wd.ptr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.ctor{_}: Inr{{==}}
    case Nt.Wd.odd{_}: Inr{{==}}
    case Nt.Wd.lab{_}: Inr{{==}}
    case Nt.Wd.rfl{}: Inr{{==}}
    case Nt.Wd.opq{}: Inr{{==}}
    case Nt.Wd.nil{}: Inr{{==}}
    case Nt.Wd.nat{_}: Inr{{==}}
    case Nt.Wd.word{_, _}: Inr{{==}}
    case Nt.Wd.u32{_}: Inr{{==}}
    case Nt.Wd.fun{_}: Inr{{==}}
    case Nt.Wd.exp{_}: Inr{{==}}
    case Nt.Wd.none{}: Inr{{==}}
    case Nt.Wd.hdr{_, _}: Inr{{==}}
    case Nt.Wd.fwd{_}: Inr{{==}}
    case Nt.Wd.adr{_}: Inr{{==}}
    case Nt.Wd.arr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.flat{_, _}: Inr{{==}}
    case Nt.Wd.slot{_, _}: Inr{{==}}
    case Nt.Wd.raw{_}: Inr{{==}}

def wd.place.adr(w: Nt.Wd, +mx: Maybe<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => {w == Nt.Wd.adr{a0} : Nt.Wd}>, {Nt.Wd.place(Some{w}, mx) == None{} : Maybe<&2, Nt.Place>}>:
  match w:
    case Nt.Wd.adr{+a0}: Inl{(a0, {==})}
    case Nt.Wd.ptr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.ctor{_}: Inr{{==}}
    case Nt.Wd.odd{_}: Inr{{==}}
    case Nt.Wd.lab{_}: Inr{{==}}
    case Nt.Wd.rfl{}: Inr{{==}}
    case Nt.Wd.opq{}: Inr{{==}}
    case Nt.Wd.nil{}: Inr{{==}}
    case Nt.Wd.nat{_}: Inr{{==}}
    case Nt.Wd.word{_, _}: Inr{{==}}
    case Nt.Wd.u32{_}: Inr{{==}}
    case Nt.Wd.fun{_}: Inr{{==}}
    case Nt.Wd.exp{_}: Inr{{==}}
    case Nt.Wd.none{}: Inr{{==}}
    case Nt.Wd.hdr{_, _}: Inr{{==}}
    case Nt.Wd.fwd{_}: Inr{{==}}
    case Nt.Wd.num{_}: Inr{{==}}
    case Nt.Wd.arr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.flat{_, _}: Inr{{==}}
    case Nt.Wd.slot{_, _}: Inr{{==}}
    case Nt.Wd.raw{_}: Inr{{==}}

def wd.place.split.mx.of(+a0: Nat, +w: Nt.Wd,
  h: Either<&2, &2, Sigma<&2, &2, Nat, off => {w == Nt.Wd.num{off} : Nt.Wd}>, {Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{w}) == None{} : Maybe<&2, Nt.Place>}>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, off => {Some{w} == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>}>, {Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{w}) == None{} : Maybe<&2, Nt.Place>}>:
  match h:
    case Inl{Tuple{+off, ew}}: Inl{(off, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, z => Some{z}, w, Nt.Wd.num{off}, ew))}
    case Inr{er}: Inr{er}

def wd.place.split.mx(+a0: Nat, mx: Maybe<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, off => {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>}>, {Nt.Wd.place(Some{Nt.Wd.adr{a0}}, mx) == None{} : Maybe<&2, Nt.Place>}>:
  match mx:
    case None{}: Inr{{==}}
    case Some{+w}: wd.place.split.mx.of(a0, w, wd.place.num(a0, w))

def wd.place.split.of2(+wa: Nt.Wd, +mx: Maybe<&2, Nt.Wd>, +a0: Nat, +ewa: {wa == Nt.Wd.adr{a0} : Nt.Wd},
  hx: Either<&2, &2, Sigma<&2, &2, Nat, off => {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>}>, {Nt.Wd.place(Some{Nt.Wd.adr{a0}}, mx) == None{} : Maybe<&2, Nt.Place>}>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a1 => Sigma<&2, &2, Nat, off => K.P2({Some{wa} == Some{Nt.Wd.adr{a1}} : Maybe<&2, Nt.Wd>}, {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Nt.Wd.place(Some{wa}, mx) == None{} : Maybe<&2, Nt.Place>}>:
  match hx:
    case Inl{Tuple{+off, emx}}: Inl{(a0, (off, (Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, z => Some{z}, wa, Nt.Wd.adr{a0}, ewa), emx)))}
    case Inr{er}:
      Inr{Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Some{wa}, mx), Nt.Wd.place(Some{Nt.Wd.adr{a0}}, mx), None{},
        Equal.cong(Nt.Wd, Maybe<&2, Nt.Place>, z => Nt.Wd.place(Some{z}, mx), wa, Nt.Wd.adr{a0}, ewa), er)}

def wd.place.split.of(+wa: Nt.Wd, +mx: Maybe<&2, Nt.Wd>,
  ha: Either<&2, &2, Sigma<&2, &2, Nat, a0 => {wa == Nt.Wd.adr{a0} : Nt.Wd}>, {Nt.Wd.place(Some{wa}, mx) == None{} : Maybe<&2, Nt.Place>}>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => Sigma<&2, &2, Nat, off => K.P2({Some{wa} == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}, {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Nt.Wd.place(Some{wa}, mx) == None{} : Maybe<&2, Nt.Place>}>:
  match ha:
    case Inr{er}: Inr{er}
    case Inl{Tuple{+a0, +ewa}}: wd.place.split.of2(wa, mx, a0, ewa, wd.place.split.mx(a0, mx))

def wd.place.split(ma: Maybe<&2, Nt.Wd>, +mx: Maybe<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => Sigma<&2, &2, Nat, off => K.P2({ma == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}, {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Nt.Wd.place(ma, mx) == None{} : Maybe<&2, Nt.Place>}>:
  match ma:
    case None{}: Inr{{==}}
    case Some{+wa}: wd.place.split.of(wa, mx, wd.place.adr(wa, mx))

def state.cell.wd(w: Nt.Wd, +ws: List<&2, Nt.Wd>, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +ct: Nt.Cell, +vals: List<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, h => {w == Nt.Wd.adr{h} : Nt.Wd}>,
    {Nt.State.cell(Nt.State{ws, Con{w, gs_rest}, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>:
  match w:
    case Nt.Wd.adr{+h}: Inl{(h, {==})}
    case Nt.Wd.ptr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.ctor{_}: Inr{{==}}
    case Nt.Wd.odd{_}: Inr{{==}}
    case Nt.Wd.lab{_}: Inr{{==}}
    case Nt.Wd.rfl{}: Inr{{==}}
    case Nt.Wd.opq{}: Inr{{==}}
    case Nt.Wd.nil{}: Inr{{==}}
    case Nt.Wd.nat{_}: Inr{{==}}
    case Nt.Wd.word{_, _}: Inr{{==}}
    case Nt.Wd.u32{_}: Inr{{==}}
    case Nt.Wd.fun{_}: Inr{{==}}
    case Nt.Wd.exp{_}: Inr{{==}}
    case Nt.Wd.none{}: Inr{{==}}
    case Nt.Wd.hdr{_, _}: Inr{{==}}
    case Nt.Wd.fwd{_}: Inr{{==}}
    case Nt.Wd.num{_}: Inr{{==}}
    case Nt.Wd.arr{_, _, _, _}: Inr{{==}}
    case Nt.Wd.flat{_, _}: Inr{{==}}
    case Nt.Wd.slot{_, _}: Inr{{==}}
    case Nt.Wd.raw{_}: Inr{{==}}

def state.cell.gs.split.of(+w: Nt.Wd, +ws: List<&2, Nt.Wd>, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +ct: Nt.Cell, +vals: List<&2, Nt.Wd>,
  h: Either<&2, &2, Sigma<&2, &2, Nat, h => {w == Nt.Wd.adr{h} : Nt.Wd}>,
    {Nt.State.cell(Nt.State{ws, Con{w, gs_rest}, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, h => Sigma<&2, &2, List<&2, Nt.Wd>, gr => {Con{w, gs_rest} == Con{Nt.Wd.adr{h}, gr} : List<&2, Nt.Wd>}>>,
    {Nt.State.cell(Nt.State{ws, Con{w, gs_rest}, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>:
  match h:
    case Inl{Tuple{+h0, ew}}: Inl{(h0, (gs_rest, Equal.cong(Nt.Wd, List<&2, Nt.Wd>, z => Con{z, gs_rest}, w, Nt.Wd.adr{h0}, ew)))}
    case Inr{er}: Inr{er}

def state.cell.gs.split(gs_r: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +ct: Nt.Cell, +vals: List<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, h => Sigma<&2, &2, List<&2, Nt.Wd>, gs_rest => {gs_r == Con{Nt.Wd.adr{h}, gs_rest} : List<&2, Nt.Wd>}>>,
    {Nt.State.cell(Nt.State{ws, gs_r, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>:
  match gs_r:
    case Nil{}: Inr{{==}}
    case Con{+w, +gs_rest}: state.cell.gs.split.of(w, ws, gs_rest, pg, max, oks, ct, vals, state.cell.wd(w, ws, gs_rest, pg, max, oks, ct, vals))

# 3.1 exec.let
def exec.let.of(me: Maybe<&2, Nt.Wd>, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eme: {Nt.Exp.run(e, vs, ws, gs_r, pg) == me : Maybe<&2, Nt.Wd>},
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), top),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.let{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.let{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match me eme:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.let{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.let{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.let{e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)), Nt.Res.wrong{},
          ins.run.let(nf, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Exp.run(e, vs, ws, gs_r, pg), None{}, enone)))
    case Some{+w} +esome:
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +ht = Ex.out.top.exp(e, t, t, d0)
      +hvs2 = snoc.valid_le(vs, w, top, K.le.trans(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0)), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0))), Li.Le(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0))), ht), htop_o))
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0)), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0))), Li.Le(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0))), ht), htop_o)
      +st_p = Is.step.let(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, e, w, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, hvs_top, htop_o, hsp, hbool, hu, hve, esome, hiw, hsi, hb, at)
      +hiw_d = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(Ex.Exp.budget(e), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +st = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(Ex.Exp.budget(e), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +elen = Ct.snoc.len(vs, w)
      step5.to_out(Ex.Exp.budget(e), InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.let{e, d_ins}, fs), nf, n, top, bank_caller, pc_call,
        Nt.Ins.let{e, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, ws, ws, gs_r, gs_r, pg, pg, fs, d0, cfg, m, gs, xs, qs, most,
        K.le.refl(InsBound(nf, Nt.Ins.let{e, d_ins}, fs)),
        +oks =>
          Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.let{e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w0 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w0), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
            Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            ins.run.let(nf, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w0 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w0), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
              Nt.Exp.run(e, vs, ws, gs_r, pg), Some{w}, esome)),
        st,
        +k1 => +m1 => +pc1 => +kc1 => s3_1 => hb1 => hsi1 => at1 =>
          go_d(w)(k1)(m1)(pc1)(kc1)(s3_1)(hvs2)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); htd)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m1, pc1, kc1); hb1)(hsi1)(at1))

# 3.2 exec.if
def exec.if.branch(res: Bool, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +evx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +evy: {Nt.Exp.run(y, vs, ws, gs_r, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +evt: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +ht_h0: Li.Le(Ex.Out.top(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), top),
  +hiw_h0: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), n),
  st: Is.Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
    Bool.pick(Cd.Out, res, Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), cfg, m, 4294967295, gs, xs, qs, most),
  go_h: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, h_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, h_ins, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most),
  go_m: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, m_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, m_ins, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match res evt st:
    case True{} +et st0:
      +t = List.length(&2, Nt.Wd, vs)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      +m0 = Cd.Ins.code(m_ins, t, r)
      +h0 = Cd.Ins.code(h_ins, t, m0)
      +et_st : {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{True{}} : Maybe<&2, Bool>} =
        Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}), Some{True{}},
          Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, evx),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, Some{xw}, z), Nt.Exp.run(y, vs, ws, gs_r, pg), Some{yw}, evy)), et)
      step5.to_out(bt, InsBound(nf, h_ins, fs), InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, fs), nf, n, top, bank_caller, pc_call,
        Nt.Ins.if{o, x, y, h_ins, m_ins}, h_ins, vs, vs, vs_caller, rest_cs, bank, ws, ws, gs_r, gs_r, pg, pg, fs, h0, cfg, m, gs, xs, qs, most,
        Ct.le.add(bt, bt, InsBound(nf, h_ins, fs), Nat.max(InsBound(nf, h_ins, fs), InsBound(nf, m_ins, fs)), K.le.refl(bt), nat.max.ge.l(InsBound(nf, h_ins, fs), InsBound(nf, m_ins, fs))),
        +oks =>
          Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Nt.Res.if(Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), u => Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), u => Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
            Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            ins.run.if(nf, o, x, y, h_ins, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, u => Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), u => Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
              Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Some{True{}}, et_st)),
        st0, +k1 => +m1 => +pc1 => +kc1 => s3_1 => hb1 => hsi1 => at1 => go_h(k1)(m1)(pc1)(kc1)(s3_1)(ht_h0)(hiw_h0)(hb1)(hsi1)(at1))
    case False{} +ef st0:
      +t = List.length(&2, Nt.Wd, vs)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      +m0 = Cd.Ins.code(m_ins, t, r)
      +h0 = Cd.Ins.code(h_ins, t, m0)
      +ef_st : {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{False{}} : Maybe<&2, Bool>} =
        Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}), Some{False{}},
          Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, evx),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, Some{xw}, z), Nt.Exp.run(y, vs, ws, gs_r, pg), Some{yw}, evy)), ef)
      +ht_m0 = K.le.trans(Ex.Out.top(m0), Ex.Out.top(h0), top, Is.out.top.ins_code.ge(h_ins, t, m0), ht_h0)
      +hiw_m0 = iwo.drop_ins_code(h_ins, t, m0, n, hiw_h0)
      step5.to_out(bt, InsBound(nf, m_ins, fs), InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, fs), nf, n, top, bank_caller, pc_call,
        Nt.Ins.if{o, x, y, h_ins, m_ins}, m_ins, vs, vs, vs_caller, rest_cs, bank, ws, ws, gs_r, gs_r, pg, pg, fs, m0, cfg, m, gs, xs, qs, most,
        Ct.le.add(bt, bt, InsBound(nf, m_ins, fs), Nat.max(InsBound(nf, h_ins, fs), InsBound(nf, m_ins, fs)), K.le.refl(bt), nat.max.ge.r(InsBound(nf, h_ins, fs), InsBound(nf, m_ins, fs))),
        +oks =>
          Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Nt.Res.if(Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), u => Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), u => Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
            Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            ins.run.if(nf, o, x, y, h_ins, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, u => Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), u => Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
              Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Some{False{}}, ef_st)),
        st0, +k1 => +m1 => +pc1 => +kc1 => s3_1 => hb1 => hsi1 => at1 => go_m(k1)(m1)(pc1)(kc1)(s3_1)(ht_m0)(hiw_m0)(hb1)(hsi1)(at1))

def exec.if.test(mt: Maybe<&2, Bool>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  emt: {Nt.Test.run(o, xw, yw) == mt : Maybe<&2, Bool>},
  +evx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +evy: {Nt.Exp.run(y, vs, ws, gs_r, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool},
  +hvx: {Nt.Exp.is_valid(x, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hvy: {Nt.Exp.is_valid(y, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_h: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, h_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, h_ins, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most),
  go_m: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, m_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, m_ins, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match mt emt:
    case None{} enone:
      +ew = Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}), None{},
        Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}),
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, evx),
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, Some{xw}, z), Nt.Exp.run(y, vs, ws, gs_r, pg), Some{yw}, evy)), enone)
      out.wrong(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.if(Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), u => Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), u => Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
          Nt.Res.wrong{}, ins.run.if(nf, o, x, y, h_ins, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, u => Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), u => Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), None{}, ew)))
    case Some{+res} +eres:
      +t = List.length(&2, Nt.Wd, vs)
      +m0 = Cd.Ins.code(m_ins, t, r)
      +h0 = Cd.Ins.code(h_ins, t, m0)
      +ht_h0 = top.of_test(o, x, y, t, h0, m0, top, htop_o)
      +st_p = Is.step.test(o, x, y, h0, m0, xw, yw, res, n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
        htop, hvs_top, htop_o, hsp, hbool, hu, hvo, hvx, hvy, evx, evy, eres, hiw, hsi, Is.peel.ins_code(h_ins, t, m0), hb, at)
      +hiw_h0 = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(h0), n), Is.Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, Bool.pick(Cd.Out, res, h0, m0), cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +st = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(h0), n), Is.Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, Bool.pick(Cd.Out, res, h0, m0), cfg, m, 4294967295, gs, xs, qs, most), st_p)
      exec.if.branch(res, nf, o, x, y, h_ins, m_ins, r, xw, yw, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, evx, evy, eres, ht_h0, hiw_h0, st, go_h, go_m)

def exec.if.of(mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  emx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == mx : Maybe<&2, Nt.Wd>},
  emy: {Nt.Exp.run(y, vs, ws, gs_r, pg) == my : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool},
  +hvx: {Nt.Exp.is_valid(x, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hvy: {Nt.Exp.is_valid(y, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_h: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r))), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, h_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, h_ins, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most),
  go_m: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, m_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, m_ins, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match mx my emx emy:
    case None{} _ ex _:
      out.wrong(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.if(Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), u => Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), u => Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
          Nt.Res.wrong{}, ins.run.if(nf, o, x, y, h_ins, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.if(Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), u => Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), u => Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Exp.run(x, vs, ws, gs_r, pg), None{}, ex)))
    case Some{+xw} None{} ex ey:
      +et = Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, None{}), None{},
        Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, None{}),
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, ex),
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, Some{xw}, z), Nt.Exp.run(y, vs, ws, gs_r, pg), None{}, ey)), {==})
      out.wrong(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.if(Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), u => Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), u => Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
          Nt.Res.wrong{}, ins.run.if(nf, o, x, y, h_ins, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, u => Nt.Ins.run(nf, h_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), u => Nt.Ins.run(nf, m_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), None{}, et)))
    case Some{+xw} Some{+yw} ex ey:
      exec.if.test(Nt.Test.run(o, xw, yw), nf, o, x, y, h_ins, m_ins, r, xw, yw, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        {==}, ex, ey, htop, hvs_top, htop_o, hsp, hbool, hu, hvo, hvx, hvy, hiw, hsi, hb, at, go_h, go_m)

# 3.3 exec.cell
def exec.cell.ok(ok: Bool, +nf: Nat, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +vals: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eok: {Nat.is_lt(1n, h) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(ct, List.length(&2, Nt.Wd, vals), vals) == ok : Bool},
  +evws: {Nt.Exp.runs(es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>},
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws2, gs_r2, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.cell{ct, es, d_ins}, vs, vs_caller, rest_cs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, fs, cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      +e0 = ins.run.cell(nf, ct, es, d_ins, vs, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, fs)
      +e1 = Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
        Nt.Exp.runs(es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg), Some{vals}, evws)
      +e2 = Equal.cong(Bool, Nt.Res, b => Nt.Res.made(Nt.State.cell.if(b, ct, vals, h, ws, gs_rest, pg, U32.to_nat(most), Nil{}), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Nat.is_lt(1n, h) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(ct, List.length(&2, Nt.Wd, vals), vals), False{}, ef)
      out.wrong(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.cell{ct, es, d_ins}, vs, vs_caller, rest_cs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.cell{ct, es, d_ins}, vs, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.words(Nt.Exp.runs(es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg), xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.wrong{}, e0, Equal.trans(Nt.Res,
            Nt.Res.words(Nt.Exp.runs(es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg), xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Res.made(Nt.State.cell(Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, ct, vals), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs)), Nt.Res.wrong{}, e1, e2)))
    case True{} +et:
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +h12 = K.and.l(Nat.is_lt(1n, h) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())), Nt.Cell.fits(ct, List.length(&2, Nt.Wd, vals), vals), et)
      +hfits = K.and.r(Nat.is_lt(1n, h) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())), Nt.Cell.fits(ct, List.length(&2, Nt.Wd, vals), vals), et)
      +hgt1 = K.and.l(Nat.is_lt(1n, h), Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())), h12)
      +hlen = K.and.r(Nat.is_lt(1n, h), Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())), h12)
      +evp = Is.exps.runs.eval(es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vals, evws)
      +elen_v = K.p2.fst({List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg), evp)
      +hev = K.p2.snd({List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg), evp)
      +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, t, d0)
      +ht_gn = K.le.trans(Ex.Out.top(gnew), Ex.Out.top(Cd.Cell.put(ct, es, t, d0)), top, Is.out.top.cell_fields.ge(ct, es, t, gnew), htop_o)
      +gg = Is.out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, t, d0)
      +w_out : Nt.Wd = Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}
      +ws2 = Nt.Mem.put(vals, ws, h)
      +gs_r2 : List<&2, Nt.Wd> = Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}
      +hvs2 = snoc.valid_le(vs, w_out, top, K.le.trans(1n+t, Ex.Out.top(gnew), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Li.Le(Ex.Out.top(d0), Ex.Out.top(gnew)), gg), ht_gn))
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(gnew), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(gnew)), Li.Le(Ex.Out.top(d0), Ex.Out.top(gnew)), gg), ht_gn)
      +st_p = Is.step.cell(ct, es, vals, n, top, ws, h, gs_rest, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, pc, kc, gs, xs, qs, most, t,
        hvs_top, htop_o, hsp, hbool, hu, hv, elen_v, hev, hgt1, hlen, hfits, hiw, hsi, hb, at)
      +hiw_d = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(Is.CellBudget(es), n, top, ws2, gs_r2, pg, Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +st = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(Is.CellBudget(es), n, top, ws2, gs_r2, pg, Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +elen = Ct.snoc.len(vs, w_out)
      step5.to_out(Is.CellBudget(es), InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs), nf, n, top, bank_caller, pc_call,
        Nt.Ins.cell{ct, es, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, bank, ws, ws2, Con{Nt.Wd.adr{h}, gs_rest}, gs_r2, pg, pg, fs, d0, cfg, m, gs, xs, qs, most,
        K.le.refl(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs)),
        +oks =>
          Equal.trans(Nt.Res,
            Nt.Ins.run(nf, Nt.Ins.cell{ct, es, d_ins}, vs, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), oks}, fs),
            Nt.Res.words(Nt.Exp.runs(es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg), xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), oks}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws2, gs_r2, pg, U32.to_nat(most), oks}, fs),
            ins.run.cell(nf, ct, es, d_ins, vs, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), oks}, fs),
            Equal.trans(Nt.Res,
              Nt.Res.words(Nt.Exp.runs(es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg), xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), oks}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
              Nt.Res.made(Nt.State.cell(Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), oks}, ct, vals), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
              Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws2, gs_r2, pg, U32.to_nat(most), oks}, fs),
              Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), oks}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
                Nt.Exp.runs(es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg), Some{vals}, evws),
              Equal.cong(Bool, Nt.Res, b => Nt.Res.made(Nt.State.cell.if(b, ct, vals, h, ws, gs_rest, pg, U32.to_nat(most), oks), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
                Nat.is_lt(1n, h) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(ct, List.length(&2, Nt.Wd, vals), vals), True{}, et))),
        st,
        +k1 => +m1 => +pc1 => +kc1 => s3_1 => hb1 => hsi1 => at1 =>
          go_d(w_out)(ws2)(gs_r2)(k1)(m1)(pc1)(kc1)(s3_1)(hvs2)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); htd)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m1, pc1, kc1); hb1)(hsi1)(at1))

def exec.cell.gs.sp(+gs_r: List<&2, Nt.Wd>, +nf: Nat, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, h => Sigma<&2, &2, List<&2, Nt.Wd>, gs_rest => {gs_r == Con{Nt.Wd.adr{h}, gs_rest} : List<&2, Nt.Wd>}>>,
    {Nt.State.cell(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>,
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>},
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws2, gs_r2, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.cell{ct, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match sp:
    case Inl{Tuple{+h, Tuple{+gs_rest, +egs}}}:
      %Equal.sym(List<&2, Nt.Wd>, gs_r, Con{Nt.Wd.adr{h}, gs_rest}, egs) : ExecOut(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.cell{ct, es, d_ins}, vs, vs_caller, rest_cs, ws, _, pg, fs, cfg, m, gs, xs, qs, most)
      +evws0 : {Nt.Exp.runs(es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>} = (%egs : {Nt.Exp.runs(es, vs, ws, _, pg) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>}; evws)
      +hsi0 : Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most) =
        (%egs : Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, _, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most); hsi)
      exec.cell.ok(Nat.is_lt(1n, h) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(ct, List.length(&2, Nt.Wd, vals), vals),
        nf, ct, es, d_ins, r, vals, h, gs_rest, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        {==}, evws0, hvs_top, htop_o, hsp, hbool, hu, hv, hiw, hsi0, hb, at, go_d)
    case Inr{er}:
      out.wrong(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.cell{ct, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.cell{ct, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.wrong{}, ins.run.cell(nf, ct, es, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.trans(Nt.Res,
            Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Res.made(Nt.State.cell(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, ct, vals), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
              Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{vals}, evws),
            Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
              Nt.State.cell(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, ct, vals), Nt.Made.wrong{}, er))))

def exec.cell.of(mws: Maybe<&2, List<&2, Nt.Wd>>, +nf: Nat, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  emws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws2, gs_r2, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.cell{ct, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match mws emws:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.cell{ct, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.cell{ct, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.wrong{}, ins.run.cell(nf, ct, es, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Nt.State.cell(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), None{}, enone)))
    case Some{+vals} evws:
      exec.cell.gs.sp(gs_r, nf, ct, es, d_ins, r, vals, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        state.cell.gs.split(gs_r, ws, pg, U32.to_nat(most), Nil{}, ct, vals),
        evws, hvs_top, htop_o, hsp, hbool, hu, hv, hiw, hsi, hb, at, go_d)

# 3.4 exec.store
def exec.store.ok(ok: Bool, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +b: Nat, +ew: Nt.Wd, +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eok: {Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)) == ok : Bool},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{aw} : Maybe<&2, Nt.Wd>},
  +eplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.store{a, i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      +ep : {Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i) == Some{b} : Maybe<&2, Nat>} =
        Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), Nt.Wd.plus(Some{aw}, i), Some{b},
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{aw}, eva), eplus)
      +e1 = Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
        Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), Some{b}, ep)
      +e2 = Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
        Nt.Exp.run(e, vs, ws, gs_r, pg), Some{ew}, eve)
      +e3 = Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.store.if(k, b, ew, ws, gs_r, pg, U32.to_nat(most), Nil{}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
        Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)), False{}, ef)
      out.wrong(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.store{a, i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.store{a, i, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.adr(Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
          Nt.Res.wrong{}, ins.run.store(nf, a, i, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.trans(Nt.Res,
            Nt.Res.adr(Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
            Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
            Nt.Res.wrong{}, e1, Equal.trans(Nt.Res,
              Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
              Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b, ew), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)), Nt.Res.wrong{}, e2, e3))))
    case True{} +et:
      +ep : {Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i) == Some{b} : Maybe<&2, Nat>} =
        Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), Nt.Wd.plus(Some{aw}, i), Some{b},
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{aw}, eva), eplus)
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +hhas = K.and.l(Nt.Mem.has(b, pg), Bool.not(Nat.is_eq(b, 1n)), et)
      +hne1 = bool.not_eq.false(b, K.and.r(Nt.Mem.has(b, pg), Bool.not(Nat.is_eq(b, 1n)), et))
      +u = Cd.Exp.next(a, False{}, t)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), i, d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.need(e, True{}, u, p1)), top,
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, True{}, u, p1))); Is.out.top.need.ge(e, True{}, u, p1)),
        K.le.trans(Ex.Out.top(Cd.Exp.need(e, True{}, u, p1)), Ex.Out.top(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, t, r)), top, Is.out.top.need.ge(a, False{}, t, Cd.Exp.need(e, True{}, u, p1)), htop_o))
      +st_p = Is.step.store(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, a, i, e, aw, b, ew, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
        htop, hvs_top, htop_o, hsp, hbool, hu, hva, hve, eva, eve, eplus, hhas, hne1, hiw, hsi, hb, at)
      +bt = Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n))
      +hiw_d = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, Nt.Wds.set(ws, b, ew), gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +st = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, Nt.Wds.set(ws, b, ew), gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      step5.to_out(bt, InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, bank_caller, pc_call,
        Nt.Ins.store{a, i, e, d_ins}, d_ins, vs, vs, vs_caller, rest_cs, bank, ws, Nt.Wds.set(ws, b, ew), gs_r, gs_r, pg, pg, fs, d0, cfg, m, gs, xs, qs, most,
        K.le.refl(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs)),
        +oks =>
          Equal.trans(Nt.Res,
            Nt.Ins.run(nf, Nt.Ins.store{a, i, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Nt.Res.adr(Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
            Nt.Ins.run(nf, d_ins, vs, Nt.State{Nt.Wds.set(ws, b, ew), gs_r, pg, U32.to_nat(most), oks}, fs),
            ins.run.store(nf, a, i, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Equal.trans(Nt.Res,
              Nt.Res.adr(Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
              Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
              Nt.Ins.run(nf, d_ins, vs, Nt.State{Nt.Wds.set(ws, b, ew), gs_r, pg, U32.to_nat(most), oks}, fs),
              Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
                Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), Some{b}, ep),
              Equal.trans(Nt.Res,
                Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
                Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, b, ew), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                Nt.Ins.run(nf, d_ins, vs, Nt.State{Nt.Wds.set(ws, b, ew), gs_r, pg, U32.to_nat(most), oks}, fs),
                Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
                  Nt.Exp.run(e, vs, ws, gs_r, pg), Some{ew}, eve),
                Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.store.if(k, b, ew, ws, gs_r, pg, U32.to_nat(most), oks), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                  Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)), True{}, et)))),
        st, +k1 => +m1 => +pc1 => +kc1 => s3_1 => hb1 => hsi1 => at1 => go_d(Nt.Wds.set(ws, b, ew))(k1)(m1)(pc1)(kc1)(s3_1)(ht_d0)(hiw_d)(hb1)(hsi1)(at1))

def exec.store.e(me: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +b: Nat, +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eme: {Nt.Exp.run(e, vs, ws, gs_r, pg) == me : Maybe<&2, Nt.Wd>},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{aw} : Maybe<&2, Nt.Wd>},
  +eplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.store{a, i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match me eme:
    case None{} enone:
      +ep : {Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i) == Some{b} : Maybe<&2, Nat>} =
        Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), Nt.Wd.plus(Some{aw}, i), Some{b},
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{aw}, eva), eplus)
      out.wrong(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.store{a, i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.store{a, i, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.adr(Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
          Nt.Res.wrong{}, ins.run.store(nf, a, i, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.trans(Nt.Res,
            Nt.Res.adr(Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
            Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
              Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), Some{b}, ep),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
              Nt.Exp.run(e, vs, ws, gs_r, pg), None{}, enone))))
    case Some{+ew} eve:
      exec.store.ok(Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)), nf, a, i, e, d_ins, r, aw, b, ew, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        {==}, eva, eplus, eve, htop, hvs_top, htop_o, hsp, hbool, hu, hva, hve, hiw, hsi, hb, at, go_d)

def exec.store.plus(mp: Maybe<&2, Nat>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  emp: {Nt.Wd.plus(Some{aw}, i) == mp : Maybe<&2, Nat>},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{aw} : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.store{a, i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match mp emp:
    case None{} enone:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), Nt.Wd.plus(Some{aw}, i), None{},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{aw}, eva), enone)
      out.wrong(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.store{a, i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.store{a, i, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.adr(Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
          Nt.Res.wrong{}, ins.run.store(nf, a, i, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
            Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), None{}, ep)))
    case Some{+b} eplus:
      exec.store.e(Nt.Exp.run(e, vs, ws, gs_r, pg), nf, a, i, e, d_ins, r, aw, b, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        {==}, eva, eplus, htop, hvs_top, htop_o, hsp, hbool, hu, hva, hve, hiw, hsi, hb, at, go_d)

def exec.store.of(ma: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  ema: {Nt.Exp.run(a, vs, ws, gs_r, pg) == ma : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.store{a, i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match ma ema:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.store{a, i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.store{a, i, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.adr(Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i), b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
          Nt.Res.wrong{}, ins.run.store(nf, a, i, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.adr(Nt.Wd.plus(z, i), b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
            Nt.Exp.run(a, vs, ws, gs_r, pg), None{}, enone)))
    case Some{+aw} eva:
      exec.store.plus(Nt.Wd.plus(Some{aw}, i), nf, a, i, e, d_ins, r, aw, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        {==}, eva, htop, hvs_top, htop_o, hsp, hbool, hu, hva, hve, hiw, hsi, hb, at, go_d)

# 3.5 exec.set
def exec.set.of(me: Maybe<&2, Nt.Wd>, +nf: Nat, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eme: {Nt.Exp.run(e, vs, ws, gs_r, pg) == me : Maybe<&2, Nt.Wd>},
  +hi8: Li.Le(1n+i, 8n), +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+gs_r2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r2, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws, gs_r2, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.set{i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.set{i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match me eme:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.set{i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.set{i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.set{i, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Ins.run(nf, d_ins, vs, Nt.State{ws, Nt.Wds.set(gs_r, i, w), pg, U32.to_nat(most), Nil{}}, fs)),
          Nt.Res.wrong{}, ins.run.set(nf, i, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Ins.run(nf, d_ins, vs, Nt.State{ws, Nt.Wds.set(gs_r, i, w), pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Exp.run(e, vs, ws, gs_r, pg), None{}, enone)))
    case Some{+w} +esome:
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +p1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, t), d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, t, r)), top,
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, True{}, t, p1))); Is.out.top.need.ge(e, True{}, t, p1)), htop_o)
      +st_p = Is.step.set(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, i, e, w, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
        hi8, htop, hvs_top, htop_o, hsp, hbool, hu, hve, esome, hiw, hsi, hb, at)
      +bt = Nat.add(Ex.Exp.budget(e), 2n)
      +hiw_d = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, ws, Nt.Wds.set(gs_r, i, w), pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +st = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, ws, Nt.Wds.set(gs_r, i, w), pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      step5.to_out(bt, InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.set{i, e, d_ins}, fs), nf, n, top, bank_caller, pc_call,
        Nt.Ins.set{i, e, d_ins}, d_ins, vs, vs, vs_caller, rest_cs, bank, ws, ws, gs_r, Nt.Wds.set(gs_r, i, w), pg, pg, fs, d0, cfg, m, gs, xs, qs, most,
        K.le.refl(InsBound(nf, Nt.Ins.set{i, e, d_ins}, fs)),
        +oks =>
          Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.set{i, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w0 => Nt.Ins.run(nf, d_ins, vs, Nt.State{ws, Nt.Wds.set(gs_r, i, w0), pg, U32.to_nat(most), oks}, fs)),
            Nt.Ins.run(nf, d_ins, vs, Nt.State{ws, Nt.Wds.set(gs_r, i, w), pg, U32.to_nat(most), oks}, fs),
            ins.run.set(nf, i, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w0 => Nt.Ins.run(nf, d_ins, vs, Nt.State{ws, Nt.Wds.set(gs_r, i, w0), pg, U32.to_nat(most), oks}, fs)),
              Nt.Exp.run(e, vs, ws, gs_r, pg), Some{w}, esome)),
        st, +k1 => +m1 => +pc1 => +kc1 => s3_1 => hb1 => hsi1 => at1 => go_d(Nt.Wds.set(gs_r, i, w))(k1)(m1)(pc1)(kc1)(s3_1)(ht_d0)(hiw_d)(hb1)(hsi1)(at1))

# 3.6 exec.put
def exec.put.ok(ok: Bool, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eok: {Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)) == ok : Bool},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +eraw: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hvx: {Nt.Exp.is_valid(x, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      +ep : {Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)) == Some{Nt.Place{b, j}} : Maybe<&2, Nt.Place>} =
        Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)}, Some{Nt.Place{b, j}},
          Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)},
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z => Nt.Wd.place(z, Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eva),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z => Nt.Wd.place(Some{Nt.Wd.adr{a0}}, z), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{Nt.Wd.num{off}}, evx)),
          Equal.cong(Nt.Place, Maybe<&2, Nt.Place>, p0 => Some{p0}, Nt.Place.of(off, a0), Nt.Place{b, j}, epl))
      +e1 = Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
        Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place{b, j}}, ep)
      +e2 = Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
        Nt.Exp.run(e, vs, ws, gs_r, pg), Some{Nt.Wd.word{8n, byte}}, eve)
      +e3 = Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.put.of(z, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
        Nt.Raw.put(j, Nt.Mem.get(ws, b), byte), Some{w_new}, eraw)
      +e4 = Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.store.if(k, b, w_new, ws, gs_r, pg, U32.to_nat(most), Nil{}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
        Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)), False{}, ef)
      out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.place(Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
          Nt.Res.wrong{}, ins.run.put(nf, a, x, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.trans(Nt.Res,
            Nt.Res.place(Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
            Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
            Nt.Res.wrong{}, e1, Equal.trans(Nt.Res,
              Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
              Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, byte), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
              Nt.Res.wrong{}, e2, Equal.trans(Nt.Res,
                Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, byte), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b, w_new), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)), Nt.Res.wrong{}, e3, e4)))))
    case True{} +et:
      +ep : {Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)) == Some{Nt.Place{b, j}} : Maybe<&2, Nt.Place>} =
        Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)}, Some{Nt.Place{b, j}},
          Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)},
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z => Nt.Wd.place(z, Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eva),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z => Nt.Wd.place(Some{Nt.Wd.adr{a0}}, z), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{Nt.Wd.num{off}}, evx)),
          Equal.cong(Nt.Place, Maybe<&2, Nt.Place>, p0 => Some{p0}, Nt.Place.of(off, a0), Nt.Place{b, j}, epl))
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +hhas = K.and.l(Nt.Mem.has(b, pg), Bool.not(Nat.is_eq(b, 1n)), et)
      +hne1 = bool.not_eq.false(b, K.and.r(Nt.Mem.has(b, pg), Bool.not(Nat.is_eq(b, 1n)), et))
      +u = Cd.Exp.next(a, True{}, t)
      +ok2 = Cd.Exp.ok2(a, True{}, t)
      +p2 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0n, d0)
      +n2 = Cd.Exp.need(e, True{}, 1n+t, p2)
      +g1 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2)
      +nx = Cd.Exp.need(x, ok2, u, g1)
      +ht_g1 = K.le.trans(Ex.Out.top(g1), Ex.Out.top(nx), top, Is.out.top.need.ge(x, ok2, u, g1),
        K.le.trans(Ex.Out.top(nx), Ex.Out.top(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, t, r)), top, Is.out.top.need.ge(a, True{}, t, nx), htop_o))
      +ht_n2 = K.le.trans(Ex.Out.top(n2), Ex.Out.top(g1), top,
        K.p2.snd(Li.Le(1n+t, Ex.Out.top(g1)), Li.Le(Ex.Out.top(n2), Ex.Out.top(g1)), Is.out.top.give.ge(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2)), ht_g1)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(n2), top,
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0, Cd.Word32.k{0}}) : Li.Le(_, Ex.Out.top(n2)); Is.out.top.need.ge(e, True{}, 1n+t, p2)), ht_n2)
      +bt = Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n)))
      +st_p = Is.step.put(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, a, x, e, a0, off, b, j, byte, w_new, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
        htop, hvs_top, htop_o, hsp, hbool, hu, hva, hvx, hve, eva, evx, eve, epl, hhas, hne1, eraw, hiw, hsi, hb, at)
      +hiw_d = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +st = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      step5.to_out(bt, InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, bank_caller, pc_call,
        Nt.Ins.put{a, x, e, d_ins}, d_ins, vs, vs, vs_caller, rest_cs, bank, ws, Nt.Wds.set(ws, b, w_new), gs_r, gs_r, pg, pg, fs, d0, cfg, m, gs, xs, qs, most,
        K.le.refl(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs)),
        +oks =>
          Equal.trans(Nt.Res,
            Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Nt.Res.place(Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
            Nt.Ins.run(nf, d_ins, vs, Nt.State{Nt.Wds.set(ws, b, w_new), gs_r, pg, U32.to_nat(most), oks}, fs),
            ins.run.put(nf, a, x, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Equal.trans(Nt.Res,
              Nt.Res.place(Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
              Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
              Nt.Ins.run(nf, d_ins, vs, Nt.State{Nt.Wds.set(ws, b, w_new), gs_r, pg, U32.to_nat(most), oks}, fs),
              Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
                Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place{b, j}}, ep),
              Equal.trans(Nt.Res,
                Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
                Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, Nt.Place{b, j}, byte), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                Nt.Ins.run(nf, d_ins, vs, Nt.State{Nt.Wds.set(ws, b, w_new), gs_r, pg, U32.to_nat(most), oks}, fs),
                Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
                  Nt.Exp.run(e, vs, ws, gs_r, pg), Some{Nt.Wd.word{8n, byte}}, eve),
                Equal.trans(Nt.Res,
                  Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, Nt.Place{b, j}, byte), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                  Nt.Res.state(Nt.State.store(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, b, w_new), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                  Nt.Ins.run(nf, d_ins, vs, Nt.State{Nt.Wds.set(ws, b, w_new), gs_r, pg, U32.to_nat(most), oks}, fs),
                  Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.put.of(z, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, b), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                    Nt.Raw.put(j, Nt.Mem.get(ws, b), byte), Some{w_new}, eraw),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.store.if(k, b, w_new, ws, gs_r, pg, U32.to_nat(most), oks), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                    Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)), True{}, et))))),
        st, +k1 => +m1 => +pc1 => +kc1 => s3_1 => hb1 => hsi1 => at1 => go_d(Nt.Wds.set(ws, b, w_new))(k1)(m1)(pc1)(kc1)(s3_1)(ht_d0)(hiw_d)(hb1)(hsi1)(at1))

def exec.put.raw(mr: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n),
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  emr: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == mr : Maybe<&2, Nt.Wd>},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hvx: {Nt.Exp.is_valid(x, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match mr emr:
    case None{} enone:
      +ep : {Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)) == Some{Nt.Place{b, j}} : Maybe<&2, Nt.Place>} =
        Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)}, Some{Nt.Place{b, j}},
          Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)},
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z => Nt.Wd.place(z, Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eva),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z => Nt.Wd.place(Some{Nt.Wd.adr{a0}}, z), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{Nt.Wd.num{off}}, evx)),
          Equal.cong(Nt.Place, Maybe<&2, Nt.Place>, p0 => Some{p0}, Nt.Place.of(off, a0), Nt.Place{b, j}, epl))
      out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.place(Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
          Nt.Res.wrong{}, ins.run.put(nf, a, x, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.trans(Nt.Res,
            Nt.Res.place(Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
            Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
              Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place{b, j}}, ep),
            Equal.trans(Nt.Res,
              Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
              Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, byte), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
              Nt.Res.wrong{},
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
                Nt.Exp.run(e, vs, ws, gs_r, pg), Some{Nt.Wd.word{8n, byte}}, eve),
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.put.of(z, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                Nt.Raw.put(j, Nt.Mem.get(ws, b), byte), None{}, enone)))))
    case Some{+w_new} eraw:
      exec.put.ok(Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)), nf, a, x, e, d_ins, r, a0, off, b, j, byte, w_new, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        {==}, eva, evx, epl, eve, eraw, htop, hvs_top, htop_o, hsp, hbool, hu, hva, hvx, hve, hiw, hsi, hb, at, go_d)

def exec.put.e(pl: Nt.Place, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  sp: Either<&2, &2, Sigma<&2, &2, Word(8n), byte => {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>}>,
    {Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place.of(off, a0), by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))) == Nt.Res.wrong{} : Nt.Res}>,
  epl: {Nt.Place.of(off, a0) == pl : Nt.Place},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hvx: {Nt.Exp.is_valid(x, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match pl sp epl:
    case Nt.Place{+b, +j} Inl{Tuple{+byte, eve}} epl0:
      exec.put.raw(Nt.Raw.put(j, Nt.Mem.get(ws, b), byte), nf, a, x, e, d_ins, r, a0, off, b, j, byte, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        {==}, eva, evx, epl0, eve, htop, hvs_top, htop_o, hsp, hbool, hu, hva, hvx, hve, hiw, hsi, hb, at, go_d)
    case _ Inr{er} _:
      +ep = Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z => Nt.Wd.place(z, Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eva),
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z => Nt.Wd.place(Some{Nt.Wd.adr{a0}}, z), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{Nt.Wd.num{off}}, evx))
      out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.place(Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
          Nt.Res.wrong{}, ins.run.put(nf, a, x, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.trans(Nt.Res,
            Nt.Res.place(Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
            Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place.of(off, a0), by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
              Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)}, ep), er)))

def exec.put.of(+nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, a0 => Sigma<&2, &2, Nat, off => K.P2({Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}, {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)) == None{} : Maybe<&2, Nt.Place>}>,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hvx: {Nt.Exp.is_valid(x, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match sp:
    case Inl{Tuple{+a0, Tuple{+off, Tuple{eva, evx}}}}:
      exec.put.e(Nt.Place.of(off, a0), nf, a, x, e, d_ins, r, a0, off, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        res.byte.split(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place.of(off, a0), by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
        {==}, eva, evx, htop, hvs_top, htop_o, hsp, hbool, hu, hva, hvx, hve, hiw, hsi, hb, at, go_d)
    case Inr{ep}:
      out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.place(Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
          Nt.Res.wrong{}, ins.run.put(nf, a, x, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))),
            Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), None{}, ep)))

# 3.7 exec.grow
def exec.grow.run(+nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +xv: Nat,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hvs_top1: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +ht_d0: Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)), top),
  gst: Ce.P2T(Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)), n),
    Is.GrowStep5(Nat.add(Ex.Exp.budget(e), 23n), n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r), cfg, m, 4294967295, gs, xs, qs, most,
      oks => Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, xv))),
  go_d: @+w: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+pg2: Nat -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> @+gs1: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m1) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs1, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws2, gs_r, pg2, fs, Md.Steps(k1, cfg, most), m1, gs1, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.grow{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  (+hiw_d, (+oks1, (+w_out, (+ws2, (+pg2, (+gs1, ((+hgr1, (+ho1, (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))))), emade))))))) = gst
  +t = List.length(&2, Nt.Wd, vs)
  +elen = Ct.snoc.len(vs, w_out)
  out.lift_grow(Nat.add(Ex.Exp.budget(e), 23n), InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call,
    Nt.Ins.grow{e, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws, ws2, gs_r, gs_r, pg, pg2, fs,
    cfg, k1, m, m1, gs, gs1, oks1, xs, qs, most,
    K.le.refl(InsBound(nf, Nt.Ins.grow{e, d_ins}, fs)), hk1, s3_1, hgr1, open_all_true.from_is(gs, oks1, ho1),
    +tail =>
      Equal.trans(Nt.Res,
        Nt.Ins.run(nf, Nt.Ins.grow{e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
        Nt.Res.num(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
        Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws2, gs_r, pg2, U32.to_nat(most), tail}, fs),
        ins.run.grow(nf, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
        Equal.trans(Nt.Res,
          Nt.Res.num(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.made(Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, xv), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
          Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws2, gs_r, pg2, U32.to_nat(most), tail}, fs),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.num(z, k => Nt.Res.made(Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Exp.run(e, vs, ws, gs_r, pg), Some{Nt.Wd.num{xv}}, eve),
          Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
            Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, xv), Nt.Made{w_out, Nt.State{ws2, gs_r, pg2, U32.to_nat(most), tail}}, emade(tail)))),
    go_d(w_out)(ws2)(pg2)(k1)(m1)(pc1)(kc1)(gs1)(s3_1)(snoc.valid_le(vs, w_out, top, hvs_top1))(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_d0)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m1, pc1, kc1); hb1)(hsi1)(at1))

def exec.grow.of(+nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, xv => {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>}>,
    {Nt.Res.num(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))) == Nt.Res.wrong{} : Nt.Res}>,
  +hmost: {U32.is_lt(most, 65536) == True{} : Bool},
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+pg2: Nat -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> @+gs1: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m1) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs1, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws2, gs_r, pg2, fs, Md.Steps(k1, cfg, most), m1, gs1, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.grow{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match sp:
    case Inl{Tuple{+xv, +eve}}:
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.grow{e, d_ins}, t, r)), top, Is.out.top.need.ge(e, False{}, t, g0), htop_o)
      +gg = Is.out.top.grow.ge(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +gg2 = K.p2.snd(Li.Le(2n+(1n+t), Ex.Out.top(g0)), K.P2(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(d0), Ex.Out.top(g0))), gg)
      +hvs_top1 = K.le.trans(1n+t, Ex.Out.top(g0), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(d0), Ex.Out.top(g0)), gg2), ht_g0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(d0), Ex.Out.top(g0)), gg2), ht_g0)
      exec.grow.run(nf, e, d_ins, r, xv, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        eve, hvs_top1, ht_d0,
        Is.step.grow(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, e, xv, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
          hmost, hvs_top, htop_o, hsp, hbool, hu, hve, eve, hiw, hsi, hb, at), go_d)
    case Inr{er}:
      out.wrong(InsBound(nf, Nt.Ins.grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.grow{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.grow{e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.num(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.wrong{}, ins.run.grow(nf, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), er))

# 3.8 exec.flat_get
def exec.flat_get.ok(ok: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +a0: Nat,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eok: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == ok : Bool},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_get{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      out.wrong(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_get{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.flat_get{e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
          Nt.Res.wrong{}, ins.run.flat_get(nf, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.trans(Nt.Res,
            Nt.Res.word(Nt.Flat.get(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Res.word(Nt.Flat.get.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), Nt.Mem.get(ws, Nt.Flat.at()), a0), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(Nt.Flat.get(Nt.Mem.get(ws, Nt.Flat.at()), z), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
              Nt.Exp.run(e, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eve),
            Equal.cong(Bool, Nt.Res, k => Nt.Res.word(Nt.Flat.get.if(k, Nt.Mem.get(ws, Nt.Flat.at()), a0), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
              Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), False{}, ef))))
    case True{} +et:
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, t, r)), top, Is.out.top.need.ge(e, True{}, t, g0), htop_o)
      +gg = Is.out.top.give.ge(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0)
      +w_out = Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a0), Nt.Flat.word())
      +hvs2 = snoc.valid_le(vs, w_out, top, K.le.trans(1n+t, Ex.Out.top(g0), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(d0), Ex.Out.top(g0)), gg), ht_g0))
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(d0), Ex.Out.top(g0)), gg), ht_g0)
      +bt = Nat.add(Ex.Exp.budget(e), 2n)
      +st_p = Is.step.flat_get(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, e, a0, w_out, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
        hvs_top, htop_o, hsp, hbool, hu, hve, eve, et, {==}, hiw, hsi, hb, at)
      +hiw_d = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +st = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +elen = Ct.snoc.len(vs, w_out)
      step5.to_out(bt, InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.flat_get{e, d_ins}, fs), nf, n, top, bank_caller, pc_call,
        Nt.Ins.flat_get{e, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, bank, ws, ws, gs_r, gs_r, pg, pg, fs, d0, cfg, m, gs, xs, qs, most,
        K.le.refl(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, fs)),
        +oks =>
          Equal.trans(Nt.Res,
            Nt.Ins.run(nf, Nt.Ins.flat_get{e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Nt.Res.word(Nt.Flat.get(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
            Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            ins.run.flat_get(nf, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Equal.trans(Nt.Res,
              Nt.Res.word(Nt.Flat.get(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
              Nt.Res.word(Nt.Flat.get.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), Nt.Mem.get(ws, Nt.Flat.at()), a0), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
              Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(Nt.Flat.get(Nt.Mem.get(ws, Nt.Flat.at()), z), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
                Nt.Exp.run(e, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eve),
              Equal.cong(Bool, Nt.Res, k => Nt.Res.word(Nt.Flat.get.if(k, Nt.Mem.get(ws, Nt.Flat.at()), a0), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
                Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), True{}, et))),
        st,
        +k1 => +m1 => +pc1 => +kc1 => s3_1 => hb1 => hsi1 => at1 =>
          go_d(w_out)(k1)(m1)(pc1)(kc1)(s3_1)(hvs2)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_d0)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m1, pc1, kc1); hb1)(hsi1)(at1))

def exec.flat_get.of(+nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, a0 => {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}>,
    {Nt.Flat.get(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)) == None{} : Maybe<&2, Nt.Wd>}>,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_get{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match sp:
    case Inl{Tuple{+a0, eve}}:
      exec.flat_get.ok(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), nf, e, d_ins, r, a0, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        {==}, eve, hvs_top, htop_o, hsp, hbool, hu, hve, hiw, hsi, hb, at, go_d)
    case Inr{efg}:
      out.wrong(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_get{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.flat_get{e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
          Nt.Res.wrong{}, ins.run.flat_get(nf, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Flat.get(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)), None{}, efg)))

# 3.9 exec.flat_set
def exec.flat_set.ok(ok: Bool, +nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +a0: Nat, +ew: Nt.Wd,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eok: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == ok : Bool},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_set{a, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      out.wrong(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_set{a, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.flat_set{a, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
          Nt.Res.wrong{}, ins.run.flat_set(nf, a, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.trans(Nt.Res,
            Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
            Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
              Nt.Exp.run(e, vs, ws, gs_r, pg), Some{ew}, eve),
            Equal.trans(Nt.Res,
              Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
              Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), Nt.Mem.get(ws, Nt.Flat.at()), a0, ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
              Nt.Res.wrong{},
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), z, ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                Nt.Exp.run(a, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eva),
              Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(k, Nt.Mem.get(ws, Nt.Flat.at()), a0, ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), False{}, ef)))))
    case True{} +et:
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +u = Cd.Exp.next(a, True{}, t)
      +ok2 = Cd.Exp.ok2(a, True{}, t)
      +p1 = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0n, d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.need(e, ok2, u, p1)), top,
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0, Cd.Word32.k{0}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, ok2, u, p1))); Is.out.top.need.ge(e, ok2, u, p1)),
        K.le.trans(Ex.Out.top(Cd.Exp.need(e, ok2, u, p1)), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, t, r)), top, Is.out.top.need.ge(a, True{}, t, Cd.Exp.need(e, ok2, u, p1)), htop_o))
      +bt = Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n))
      +ws2 = Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a0, ew), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))})
      +st_p = Is.step.flat_set(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, a, e, a0, ew, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
        htop, hvs_top, htop_o, hsp, hbool, hu, hva, hve, eva, eve, et, hiw, hsi, hb, at)
      +hiw_d = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, ws2, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +st = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, ws2, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p)
      step5.to_out(bt, InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, fs), nf, n, top, bank_caller, pc_call,
        Nt.Ins.flat_set{a, e, d_ins}, d_ins, vs, vs, vs_caller, rest_cs, bank, ws, ws2, gs_r, gs_r, pg, pg, fs, d0, cfg, m, gs, xs, qs, most,
        K.le.refl(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, fs)),
        +oks =>
          Equal.trans(Nt.Res,
            Nt.Ins.run(nf, Nt.Ins.flat_set{a, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
            Nt.Ins.run(nf, d_ins, vs, Nt.State{ws2, gs_r, pg, U32.to_nat(most), oks}, fs),
            ins.run.flat_set(nf, a, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Equal.trans(Nt.Res,
              Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
              Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
              Nt.Ins.run(nf, d_ins, vs, Nt.State{ws2, gs_r, pg, U32.to_nat(most), oks}, fs),
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
                Nt.Exp.run(e, vs, ws, gs_r, pg), Some{ew}, eve),
              Equal.trans(Nt.Res,
                Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), Nt.Mem.get(ws, Nt.Flat.at()), a0, ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                Nt.Ins.run(nf, d_ins, vs, Nt.State{ws2, gs_r, pg, U32.to_nat(most), oks}, fs),
                Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), z, ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                  Nt.Exp.run(a, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eva),
                Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(k, Nt.Mem.get(ws, Nt.Flat.at()), a0, ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
                  Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), True{}, et)))),
        st, +k1 => +m1 => +pc1 => +kc1 => s3_1 => hb1 => hsi1 => at1 => go_d(ws2)(k1)(m1)(pc1)(kc1)(s3_1)(ht_d0)(hiw_d)(hb1)(hsi1)(at1))

def exec.flat_set.a(+nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +ew: Nt.Wd,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, a0 => {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}>,
    {Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), ew) == None{} : Maybe<&2, Nt.Wd>}>,
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_set{a, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match sp:
    case Inl{Tuple{+a0, eva}}:
      exec.flat_set.ok(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), nf, a, e, d_ins, r, a0, ew, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        {==}, eve, eva, htop, hvs_top, htop_o, hsp, hbool, hu, hva, hve, hiw, hsi, hb, at, go_d)
    case Inr{efs}:
      out.wrong(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_set{a, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.flat_set{a, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
          Nt.Res.wrong{}, ins.run.flat_set(nf, a, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.trans(Nt.Res,
            Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
            Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), ew), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
              Nt.Exp.run(e, vs, ws, gs_r, pg), Some{ew}, eve),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(z, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)),
              Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), ew), None{}, efs))))

def exec.flat_set.of(me: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eme: {Nt.Exp.run(e, vs, ws, gs_r, pg) == me : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, vs), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_set{a, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match me eme:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_set{a, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.flat_set{a, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
          Nt.Res.wrong{}, ins.run.flat_set(nf, a, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
            Nt.Exp.run(e, vs, ws, gs_r, pg), None{}, enone)))
    case Some{+ew} eve:
      exec.flat_set.a(nf, a, e, d_ins, r, ew, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        flat.set.split(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), ew),
        eve, htop, hvs_top, htop_o, hsp, hbool, hu, hva, hve, hiw, hsi, hb, at, go_d)

# 3.10 exec.flat_grow
def exec.flat_grow.run(+nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +xv: Nat,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hvs_top1: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +ht_d0: Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)), top),
  gst: Ce.P2T(Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)), n),
    Is.GrowStep5(Nat.add(Ex.Exp.budget(e), 23n), n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r), cfg, m, 4294967295, gs, xs, qs, most,
      oks => Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, xv))),
  go_d: @+w: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+pg2: Nat -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> @+gs1: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m1) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs1, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws2, gs_r, pg2, fs, Md.Steps(k1, cfg, most), m1, gs1, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_grow{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  (+hiw_d, (+oks1, (+w_out, (+ws2, (+pg2, (+gs1, ((+hgr1, (+ho1, (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))))), emade))))))) = gst
  +t = List.length(&2, Nt.Wd, vs)
  +elen = Ct.snoc.len(vs, w_out)
  out.lift_grow(Nat.add(Ex.Exp.budget(e), 23n), InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.flat_grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call,
    Nt.Ins.flat_grow{e, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws, ws2, gs_r, gs_r, pg, pg2, fs,
    cfg, k1, m, m1, gs, gs1, oks1, xs, qs, most,
    K.le.refl(InsBound(nf, Nt.Ins.flat_grow{e, d_ins}, fs)), hk1, s3_1, hgr1, open_all_true.from_is(gs, oks1, ho1),
    +tail =>
      Equal.trans(Nt.Res,
        Nt.Ins.run(nf, Nt.Ins.flat_grow{e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
        Nt.Res.num(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
        Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws2, gs_r, pg2, U32.to_nat(most), tail}, fs),
        ins.run.flat_grow(nf, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, fs),
        Equal.trans(Nt.Res,
          Nt.Res.num(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.made(Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, xv), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
          Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w_out), Nt.State{ws2, gs_r, pg2, U32.to_nat(most), tail}, fs),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.num(z, k => Nt.Res.made(Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Exp.run(e, vs, ws, gs_r, pg), Some{Nt.Wd.num{xv}}, eve),
          Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
            Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), List.append(&2, Bool, oks1, tail)}, xv), Nt.Made{w_out, Nt.State{ws2, gs_r, pg2, U32.to_nat(most), tail}}, emade(tail)))),
    go_d(w_out)(ws2)(pg2)(k1)(m1)(pc1)(kc1)(gs1)(s3_1)(snoc.valid_le(vs, w_out, top, hvs_top1))(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_d0)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m1, pc1, kc1); hb1)(hsi1)(at1))

def exec.flat_grow.of(+nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, xv => {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>}>,
    {Nt.Res.num(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))) == Nt.Res.wrong{} : Nt.Res}>,
  +hmost: {U32.is_lt(most, 65536) == True{} : Bool},
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+pg2: Nat -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> @+gs1: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m1) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), r)), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs1, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws2, gs_r, pg2, fs, Md.Steps(k1, cfg, most), m1, gs1, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_grow{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match sp:
    case Inl{Tuple{+xv, +eve}}:
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_grow{e, d_ins}, t, r)), top, Is.out.top.need.ge(e, False{}, t, g0), htop_o)
      +gg = Is.out.top.grow.ge(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +gg2 = K.p2.snd(Li.Le(2n+(1n+t), Ex.Out.top(g0)), K.P2(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(d0), Ex.Out.top(g0))), gg)
      +hvs_top1 = K.le.trans(1n+t, Ex.Out.top(g0), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(d0), Ex.Out.top(g0)), gg2), ht_g0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(d0), Ex.Out.top(g0)), gg2), ht_g0)
      exec.flat_grow.run(nf, e, d_ins, r, xv, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        eve, hvs_top1, ht_d0,
        Is.step.flat_grow(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, e, xv, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
          hmost, hvs_top, htop_o, hsp, hbool, hu, hve, eve, hiw, hsi, hb, at), go_d)
    case Inr{er}:
      out.wrong(InsBound(nf, Nt.Ins.flat_grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_grow{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.flat_grow{e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.num(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.wrong{}, ins.run.flat_grow(nf, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), er))

# 3.11 exec.ret & 3.12 exec.trap
def exec.ret.of(me: Maybe<&2, Nt.Wd>, +nf: Nat, +e: Nt.Exp, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eme: {Nt.Exp.run(e, vs, ws, gs_r, pg) == me : Maybe<&2, Nt.Wd>},
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.ret{e}, List.length(&2, Nt.Wd, vs), r)), top),
  +hvc_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.ret{e}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.ret{e}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)) ->
  ExecOut(InsBound(nf, Nt.Ins.ret{e}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.ret{e}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match me eme:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.ret{e}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.ret{e}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.ret{e}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.ret{w, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}}),
          Nt.Res.wrong{}, ins.run.ret(nf, e, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.ret{w, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}}),
            Nt.Exp.run(e, vs, ws, gs_r, pg), None{}, enone)))
    case Some{+we} +eve:
      +t = List.length(&2, Nt.Wd, vs)
      out.ret(Nat.add(Ex.Exp.budget(e), 2n), InsBound(nf, Nt.Ins.ret{e}, fs), nf, n, top, bank_caller, pc_call, Nt.Ins.ret{e}, vs, vs_caller, rest_cs, ws, gs_r, pg, we, fs, cfg, m, gs, xs, qs, most,
        K.le.refl(Nat.add(Ex.Exp.budget(e), 2n)),
        +tail =>
          Equal.trans(Nt.Res, Nt.Ins.run(nf, Nt.Ins.ret{e}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), tail}, fs),
            Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.ret{w, Nt.State{ws, gs_r, pg, U32.to_nat(most), tail}}),
            Nt.Res.ret{we, Nt.State{ws, gs_r, pg, U32.to_nat(most), tail}},
            ins.run.ret(nf, e, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), tail}, fs),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.ret{w, Nt.State{ws, gs_r, pg, U32.to_nat(most), tail}}),
              Nt.Exp.run(e, vs, ws, gs_r, pg), Some{we}, eve)),
        Is.ret.code5(n, top, ws, gs_r, pg, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, e, we, t, r, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
          K.le.refl(t), hvs_top, htop_o, hvc_top, hsp, hbool, hu, hve, eve, hdat, hiw, hsi, hb, at))

def exec.trap(+nf: Nat, +r: Cd.Out, +n: Re.Nums, +top: Nat,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top), +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hsi: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.trap{}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)) ->
  ExecOut(InsBound(nf, Nt.Ins.trap{}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.trap{}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  out.trap(3n, InsBound(nf, Nt.Ins.trap{}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.trap{}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
    {==}, ins.run.trap(nf, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
    Is.step.trap(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, r, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, htop, hsp, hsi, hb, at))


# Section 3b: Control-Flow Instruction Handlers (call, fix, jump, goto)
# ---------------------------------------------------------------------

def prog.funs.eq(c: Rp.Source) -> {Ss.Program.funs(c) == Is.Program.funs(c) : List<&2, Nt.Fun>}:
  match c:
    case Rp.Source{_, _, _}: {==}

def lookup.prog_env(+c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins,
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}) ->
  K.P2({f0 == f : Nt.Fn}, Is.ProgBody(Ss.Program.funs(c_src), ds, top, Re.Nums{ps, Lk.Labels.trie(ls)}, m, f, ar, body)):
  +ef = prog.funs.eq(c_src)
  +hf2 : {Nt.Fun.find(Is.Program.funs(c_src), f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>} =
    (%ef : {Nt.Fun.find(_, f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}; hfind)
  +lu = Is.prog_env.lookup(c_src, ds, top, ps, ls, m, f, f0, ar, body, henv, hf2)
  %Equal.sym(List<&2, Nt.Fun>, Ss.Program.funs(c_src), Is.Program.funs(c_src), ef) :
    K.P2({f0 == f : Nt.Fn}, Is.ProgBody(_, ds, top, Re.Nums{ps, Lk.Labels.trie(ls)}, m, f, ar, body))
  lu

def any_takes.prog_env(+c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers, +k: Nat,
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hany: {Nt.Fun.any_takes(Ss.Program.funs(c_src), k) == True{} : Bool}) ->
  K.P2({Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, Li.Le(k, top)):
  +ha2 : {Nt.Fun.any_takes(Is.Program.funs(c_src), k) == True{} : Bool} =
    (%prog.funs.eq(c_src) : {Nt.Fun.any_takes(_, k) == True{} : Bool}; hany)
  Is.prog_env.any_takes(c_src, ds, top, ps, ls, m, k, henv, ha2)

def with.prog_body.of(+all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +ar: Nat, +body: Nt.Ins, R: Type,
  pb: Is.ProgBody(all_fs, ds, top, n, m, f, ar, body),
  k: @+at_f: U32 ->
    Re.Place.at(n, f, at_f) ->
    {Nat.is_lt(ar, Nt.Fun.limit()) == True{} : Bool} ->
    {Nt.Ins.is_valid(body, ar, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool} ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})), n) ->
    F.At(m, 3, at_f, U32.from_nat(ar)) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})), n, m, U32.add(at_f, 1),
      U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})))), 2n))) -> R) -> R:
  (+at_f, +rest) = pb
  +out = Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})
  +kc = U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(out))), 2n))
  +hpl_f = K.p2.fst(Re.Place.at(n, f, at_f),
    K.P2({Nat.is_lt(ar, Nt.Fun.limit()) == True{} : Bool}, K.P2({Nt.Ins.is_valid(body, ar, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool}, K.P2(Li.Le(Ex.Out.top(out), top), K.P2(Is.InstrWordsOk(Ex.Out.xs(out), n), K.P2(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc)))))), rest)
  +r2 = K.p2.snd(Re.Place.at(n, f, at_f),
    K.P2({Nat.is_lt(ar, Nt.Fun.limit()) == True{} : Bool}, K.P2({Nt.Ins.is_valid(body, ar, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool}, K.P2(Li.Le(Ex.Out.top(out), top), K.P2(Is.InstrWordsOk(Ex.Out.xs(out), n), K.P2(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc)))))), rest)
  +hlt_ar = K.p2.fst({Nat.is_lt(ar, Nt.Fun.limit()) == True{} : Bool},
    K.P2({Nt.Ins.is_valid(body, ar, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool}, K.P2(Li.Le(Ex.Out.top(out), top), K.P2(Is.InstrWordsOk(Ex.Out.xs(out), n), K.P2(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc))))), r2)
  +r3 = K.p2.snd({Nat.is_lt(ar, Nt.Fun.limit()) == True{} : Bool},
    K.P2({Nt.Ins.is_valid(body, ar, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool}, K.P2(Li.Le(Ex.Out.top(out), top), K.P2(Is.InstrWordsOk(Ex.Out.xs(out), n), K.P2(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc))))), r2)
  +hvi_f = K.p2.fst({Nt.Ins.is_valid(body, ar, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool},
    K.P2(Li.Le(Ex.Out.top(out), top), K.P2(Is.InstrWordsOk(Ex.Out.xs(out), n), K.P2(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc)))), r3)
  +r4 = K.p2.snd({Nt.Ins.is_valid(body, ar, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool},
    K.P2(Li.Le(Ex.Out.top(out), top), K.P2(Is.InstrWordsOk(Ex.Out.xs(out), n), K.P2(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc)))), r3)
  +htop_f = K.p2.fst(Li.Le(Ex.Out.top(out), top),
    K.P2(Is.InstrWordsOk(Ex.Out.xs(out), n), K.P2(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc))), r4)
  +r5 = K.p2.snd(Li.Le(Ex.Out.top(out), top),
    K.P2(Is.InstrWordsOk(Ex.Out.xs(out), n), K.P2(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc))), r4)
  +hiw_f = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(out), n),
    K.P2(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc)), r5)
  +r6 = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(out), n),
    K.P2(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc)), r5)
  +hfat_f = K.p2.fst(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc), r6)
  +hb_f = K.p2.snd(F.At(m, 3, at_f, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), kc), r6)
  k(at_f)(hpl_f)(hlt_ar)(hvi_f)(htop_f)(hiw_f)(hfat_f)(hb_f)

def with.prog_body(+all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins, R: Type,
  lu: K.P2({f0 == f : Nt.Fn}, Is.ProgBody(all_fs, ds, top, n, m, f, ar, body)),
  k: @+at_f: U32 ->
    Re.Place.at(n, f, at_f) ->
    {Nat.is_lt(ar, Nt.Fun.limit()) == True{} : Bool} ->
    {Nt.Ins.is_valid(body, ar, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool} ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})), n) ->
    F.At(m, 3, at_f, U32.from_nat(ar)) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})), n, m, U32.add(at_f, 1),
      U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})))), 2n))) -> R) -> R:
  with.prog_body.of(all_fs, ds, top, n, m, f, ar, body, R,
    K.p2.snd({f0 == f : Nt.Fn}, Is.ProgBody(all_fs, ds, top, n, m, f, ar, body), lu), k)

def with.step5(+b: Nat, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  R: Type,
  st: Is.Step5(b, n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most),
  k: @+k0: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    L.Le(k0, b) -> Bl.Same3(m, m1) -> Bl.Block(Ex.Out.xs(r), n, m1, pc1, kc1) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most) ->
    Aw.At(Md.Steps(k0, c, most), m1, pc1,
      U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
      U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
      U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs) -> R) -> R:
  (+k0, (+m1, (+pc1, (+kc1, (+hk0, (+s3, (hb, (hsi, at)))))))) = st
  k(k0)(m1)(pc1)(kc1)(hk0)(s3)(hb)(hsi)(at)

# 3.13 exec.call
def exec.call.run(+p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins, +at_f: U32,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +ear_eq: {Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)) == True{} : Bool},
  +ear: {ar == List.length(&2, Nt.Wd, ws_args) : Nat},
  +hpl_f: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{u}, at_f),
  +hvi_f: {Nt.Ins.is_valid(body_f, ar, Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool},
  +htop_f: Li.Le(Ex.Out.top(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), top),
  +hiw_f: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}),
  +hb_f: Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m, U32.add(at_f, 1),
    U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})))), 2n))),
  +hvs_top1: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +ht_d0: Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)), top),
  +hiw_d0: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  +hd_sp_f: Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  co: Is.CallOut5(Ct.Exps.budget(es), Re.Nums{ps, Lk.Labels.trie(ls)}, top, ws, gs_r, pg, vs, ws_args,
    Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, at_f, List.length(&2, Nt.Wd, vs),
    Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r), cfg, m, 4294967295, gs, xs, qs, most),
  go_callee: @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), U32.from_nat(List.length(&2, Nt.Wd, vs))) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(2n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m2) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m2, U32.add(pc_c, 4), kc_a) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m2, most) ->
    Aw.At(Md.Steps(k2, Md.Steps(k1, cfg, most), most), m2, U32.add(pc_c, 4),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps(k2, Md.Steps(k1, cfg, most), most), m2, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  (+k1, (+m1, (+pc_c, (+kc_a, (+hge1, (+hk1, (+s3_1, (hdat_c, (hbd_1, (hsi_1, at_1)))))))))) = co
  +fs = Ss.Program.funs(c_src)
  +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +d0 = Cd.Ins.code(d_ins, 1n+t, r)
  +henv1 = Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3_1, henv)
  +kc_f = U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})))), 2n))
  +hvi_f2 : {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), fs, ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool} =
    (%ear : {Nt.Ins.is_valid(body_f, _, fs, ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool}; hvi_f)
  +htop_f2 : Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) =
    (%ear : Li.Le(Ex.Out.top(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), top); htop_f)
  +hiw_f2 : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n) =
    (%ear : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n); hiw_f)
  +hb_f2 : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n, m1, U32.add(at_f, 1), kc_f) =
    Bl.block.same3(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n, m, m1, U32.add(at_f, 1), kc_f, s3_1,
      (%ear : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})))), 2n))); hb_f))
  +hws_top : Li.Le(List.length(&2, Nt.Wd, ws_args), top) =
    K.le.trans(List.length(&2, Nt.Wd, ws_args), Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top,
      Is.out.top.ins_code.ge(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}}), htop_f2)
  sub_f = out.weaken(InsBound(p, body_f, fs), FnBound(p, fs), p, n, top, two, bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most,
    fn.bound.find(p, fs, Nt.Fn.rt{u}, f0, ar, body_f, hfind),
    go_callee(pc_c)(k1)(m1)(kc_f)(henv1)(hdat_c)(hvs_top1)(hd_sp_f)(hvi_f2)(hws_top)(htop_f2)(hiw_f2)(hb_f2)(hsi_1)(at_1))
  out.chain_call(Ct.Exps.budget(es), FnBound(p, fs), InsBound(1n+p, d_ins, fs), InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, fs),
    p, n, top, two, bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, body_f, d_ins, vs, ws_args, vs_caller, rest_cs, bank,
    ws, gs_r, pg, fs, pc_c, cfg, k1, m, m1, gs, xs, qs, most, K.le.refl(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, fs)), hge1, hk1, s3_1,
    +oks =>
      Equal.trans(Nt.Res,
        Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
        Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
        Nt.Res.then(Nt.Ins.run(p, body_f, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.then(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
          Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
        Equal.trans(Nt.Res,
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), body_f), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.then(Nt.Ins.run(p, body_f, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), True{}, ear_eq))),
    sub_f,
    +w_out => +ws2 => +gs_r2 => +pg2 => +k2 => +m2 => +gs2 => +s3_2 => hsi2 => at2 =>
      +elen = Ct.snoc.len(vs, w_out)
      +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
      +hbd_2 = Bl.block.same3(Ex.Out.xs(d0), n, m1, m2, U32.add(pc_c, 4), kc_a, s3_2, hbd_1)
      go_d(w_out)(ws2)(gs_r2)(pg2)(k1)(k2)(m2)(pc_c)(kc_a)(gs2)(s3_12)(snoc.valid_le(vs, w_out, top, hvs_top1))(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_d0)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d0)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m2, U32.add(pc_c, 4), kc_a); hbd_2)(hsi2)(at2))

def exec.call.arity(ok: Bool, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  eok: {Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)) == ok : Bool},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), U32.from_nat(List.length(&2, Nt.Wd, vs))) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(2n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m2) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m2, U32.add(pc_c, 4), kc_a) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m2, most) ->
    Aw.At(Md.Steps(k2, Md.Steps(k1, cfg, most), most), m2, U32.add(pc_c, 4),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps(k2, Md.Steps(k1, cfg, most), most), m2, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.then(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
          Equal.trans(Nt.Res,
            Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), body_f), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
              Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
            Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
              Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), False{}, ef))))
    case True{} +et:
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +t = List.length(&2, Nt.Wd, vs)
      +sp0 = List.length(&2, Fr.Saved, rest_cs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +ear = K.eq.nat(ar, List.length(&2, Nt.Wd, ws_args), et)
      with.prog_body(Ss.Program.funs(c_src), ds, top, n, m, Nt.Fn.rt{u}, f0, ar, body_f,
        ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most),
        lookup.prog_env(c_src, ds, top, ps, ls, m, Nt.Fn.rt{u}, f0, ar, body_f, henv, hfind),
        +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +hb_f =>
          +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, hd_lt)
          +hsp_call : Li.Le(3n+sp0, 16n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.k{16n}, (hd_le, (hd_sp, Unit{})), {==})
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+sp0), 15n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
          +evp = Is.exps.runs.eval(es, vs, ws, gs_r, pg, ws_args, evws)
          +hev = K.p2.snd({List.length(&2, Nt.Wd, ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +har_top : Li.Le(ar, top) = K.le.trans(ar, Ex.Out.top(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), top, Is.out.top.ins_code.ge(body_f, ar, Cd.Out{0, ar, Nil{}}), htop_f)
          +hlen_ws : Li.Le(List.length(&2, Nt.Wd, ws_args), top) = (%ear : Li.Le(_, top); har_top)
          +hlim_ws : Li.Le(List.length(&2, Nt.Wd, ws_args), 32768n) =
            (%ear : Li.Le(_, 32768n); Li.le([ar], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (K.lt.le(ar, 32768n, hlt_ar), Unit{}), {==}))
          +cg = Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0)
          +hvs_top1 = K.le.trans(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), top,
            K.p2.fst(Li.Le(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r))), Li.Le(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r))), cg), htop_o)
          +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), top,
            K.p2.snd(Li.Le(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r))), Li.Le(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r))), cg), htop_o)
          +hiw_d0 = iwo.drop_call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0, n, hiw)
          +co0 = Is.call.put5(es, ws_args, n, top, ws, gs_r, pg, vs, Nil{}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
            Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hsp_call,
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hves, hev, hiw, hsi, Unit{}, hb, at)
          +co : Is.CallOut5(Ct.Exps.budget(es), n, top, ws, gs_r, pg, vs, ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, at_f, t, d0, cfg, m, 4294967295, gs, xs, qs, most) =
            (%number.fn.eq(n, Nt.Fn.rt{u}, at_f, hpl_f) : Is.CallOut5(Ct.Exps.budget(es), n, top, ws, gs_r, pg, vs, ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, _, t, d0, cfg, m, 4294967295, gs, xs, qs, most); co0)
          exec.call.run(p, u, es, d_ins, r, ws_args, f0, ar, body_f, at_f, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, gs, xs, qs, most, d,
            evws, hfind, et, ear, hpl_f, hvi_f, htop_f, hiw_f, hb_f, hvs_top1, ht_d0, hiw_d0, hd_sp_f, henv, co, go_callee(at_f), go_d))

def exec.call.find(mf: Maybe<&2, Nt.Fun>, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emf: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}) == mf : Maybe<&2, Nt.Fun>},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+body_f: Nt.Ins -> @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), U32.from_nat(List.length(&2, Nt.Wd, vs))) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(2n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m2) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m2, U32.add(pc_c, 4), kc_a) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m2, most) ->
    Aw.At(Md.Steps(k2, Md.Steps(k1, cfg, most), most), m2, U32.add(pc_c, 4),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps(k2, Md.Steps(k1, cfg, most), most), m2, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mf emf:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.then(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.then(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Fun.find(fs, Nt.Fn.rt{u}), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.call.arity(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), p, u, es, d_ins, r, ws_args, f0, ar, body_f, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
        {==}, evws, hfind, henv, hvs_top, htop_o, hd_sp, hves, hd_lt, hiw, hsi, hb, at, go_callee(body_f), go_d)

def exec.call.of(mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), U32.from_nat(List.length(&2, Nt.Wd, vs))) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(2n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m2) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m2, U32.add(pc_c, 4), kc_a) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m2, most) ->
    Aw.At(Md.Steps(k2, Md.Steps(k1, cfg, most), most), m2, U32.add(pc_c, 4),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps(k2, Md.Steps(k1, cfg, most), most), m2, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mws emws:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.then(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
          Nt.Exp.runs(es, vs, ws, gs_r, pg), None{}, enone))
    case Some{+ws_args} evws:
      exec.call.find(Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}), p, u, es, d_ins, r, ws_args, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
        {==}, evws, henv, hvs_top, htop_o, hd_sp, hves, hd_lt, hiw, hsi, hb, at, go_callee(ws_args), go_d)

# 3.14 exec.fix
def ins.run.fix.none(nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins,
  +ls: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>,
  h: {Nt.Exp.test.run(o, Nt.Exp.run(x, ls, ws, gs_r, pg), Nt.Exp.run(y, ls, ws, gs_r, pg)) == None{} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(nf, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, Nt.State{ws, gs_r, pg, max, oks}, fs) == Nt.Res.wrong{} : Nt.Res}:
  match nf:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, ls, ws, gs_r, pg), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Nt.State{ws, gs_r, pg, max, oks}, fs), u0 => Nt.Res.more{}),
        Nt.Exp.test.run(o, Nt.Exp.run(x, ls, ws, gs_r, pg), Nt.Exp.run(y, ls, ws, gs_r, pg)), None{}, h)
    case 1n+p:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, ls, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Nt.State{ws, gs_r, pg, max, oks}, fs),
        u0 => Nt.Res.words(Nt.Exp.runs(es, ls, ws, gs_r, pg), +ws0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws0)), b => Nt.Res.need(Nt.Ins.run(p, b, ws0, Nt.State{ws, gs_r, pg, max, oks}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))),
        Nt.Exp.test.run(o, Nt.Exp.run(x, ls, ws, gs_r, pg), Nt.Exp.run(y, ls, ws, gs_r, pg)), None{}, h)

def ins.run.fix.true(nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins,
  +ls: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>,
  h: {Nt.Exp.test.run(o, Nt.Exp.run(x, ls, ws, gs_r, pg), Nt.Exp.run(y, ls, ws, gs_r, pg)) == Some{True{}} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(nf, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, Nt.State{ws, gs_r, pg, max, oks}, fs) ==
   Nt.Res.word(Nt.Exp.run(a, ls, ws, gs_r, pg), w => Nt.Ins.run(nf, d, Nt.Wds.snoc(ls, w), Nt.State{ws, gs_r, pg, max, oks}, fs)) : Nt.Res}:
  match nf:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, ls, ws, gs_r, pg), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Nt.State{ws, gs_r, pg, max, oks}, fs), u0 => Nt.Res.more{}),
        Nt.Exp.test.run(o, Nt.Exp.run(x, ls, ws, gs_r, pg), Nt.Exp.run(y, ls, ws, gs_r, pg)), Some{True{}}, h)
    case 1n+p:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, ls, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Nt.State{ws, gs_r, pg, max, oks}, fs),
        u0 => Nt.Res.words(Nt.Exp.runs(es, ls, ws, gs_r, pg), +ws0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws0)), b => Nt.Res.need(Nt.Ins.run(p, b, ws0, Nt.State{ws, gs_r, pg, max, oks}, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))),
        Nt.Exp.test.run(o, Nt.Exp.run(x, ls, ws, gs_r, pg), Nt.Exp.run(y, ls, ws, gs_r, pg)), Some{True{}}, h)

def exec.fix.true.step2(+nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out, +wa: Nt.Wd,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +k_t: Nat, +m: Mm.Buffers, +m_t: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Bl.Same3(m, m_t),
  +et_st: {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{True{}} : Maybe<&2, Bool>},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{wa} : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top1: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +ht_q0: Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)), top),
  +hiw_q0: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)), n),
  st_a: Is.Step5(Ex.Exp.budget(a), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
    Cd.Go(Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
          Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))),
    Md.Steps(k_t, cfg, most), m_t, 4294967295, gs, xs, qs, most),
  go_d: @+k_all: Nat -> @+m_d: Mm.Buffers -> @+pc_d: U32 -> @+kc_d: U32 ->
    Bl.Same3(m, m_d) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), n, m_d, pc_d, kc_d) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_d, most) ->
    Aw.At(Md.Steps(k_all, cfg, most), m_d, pc_d,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k_all, cfg, most), m_d, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  (+k_a, (+m_a, (+pc_a, (+kc_a, (+hk_a, (+s3_a, (hb_a, (hsi_a, at_a)))))))) = st_a
  +t = List.length(&2, Nt.Wd, vs)
  +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
  +q0 = Cd.Ins.code(d_ins, 1n+t, r)
  +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
  +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
  +m0 = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr)
  pmq = Ex.peel.trans(m0, tr, q0, Is.peel.call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr),
    Ex.peel.trans(tr, p1, q0, Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1),
      Ex.peel.put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)))
  +vs2 = Nt.Wds.snoc(vs, wa)
  +elen = Ct.snoc.len(vs, wa)
  +hvs2 = snoc.valid_le(vs, wa, top, hvs_top1)
  with.step5(2n, n, top, ws, gs_r, pg, vs2, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, q0,
    Md.Steps(k_a, Md.Steps(k_t, cfg, most), most), m_a, 4294967295, gs, xs, qs, most,
    ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most),
    exec.step_go(q0, m0, n, top, ws, gs_r, pg, vs2, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
      Md.Steps(k_a, Md.Steps(k_t, cfg, most), most), m_a, pc_a, kc_a, gs, xs, qs, most, hvs2, htop, hsp, pmq, hsi_a, hb_a, at_a),
    +k_g => +m_g => +pc_g => +kc_g => +hk_g => +s3_g => hb_g => hsi_g => at_g =>
      +k_ta = Nat.add(k_t, k_a)
      +k_all = Nat.add(k_ta, k_g)
      +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_g, 3), Mm.Buffers.at(m_a, 3), Mm.Buffers.at(m, 3), s3_g,
        Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_a, 3), Mm.Buffers.at(m_t, 3), Mm.Buffers.at(m, 3), s3_a, s3_t))
      +estep : {Md.Steps(k_all, cfg, most) == Md.Steps(k_g, Md.Steps(k_a, Md.Steps(k_t, cfg, most), most), most) : Md.Cfg} =
        Equal.trans(Md.Cfg, Md.Steps(k_all, cfg, most), Md.Steps(k_g, Md.Steps(k_ta, cfg, most), most), Md.Steps(k_g, Md.Steps(k_a, Md.Steps(k_t, cfg, most), most), most),
          Hs.steps.add(k_ta, k_g, cfg, most),
          Equal.cong(Md.Cfg, Md.Cfg, z => Md.Steps(k_g, z, most), Md.Steps(k_ta, cfg, most), Md.Steps(k_a, Md.Steps(k_t, cfg, most), most), Hs.steps.add(k_t, k_a, cfg, most)))
      +b1 = Nat.add(bt, Nat.add(Ex.Exp.budget(a), 2n))
      +hk_all : L.Le(k_all, b1) =
        Li.le([k_t, bt, k_a, Ex.Exp.budget(a), k_g],
          [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}, Li.Two{Li.E.v{4n}, Li.E.k{2n}}],
          Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{4n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.k{2n}}}, (hk_t, (hk_a, (hk_g, Unit{}))), {==})
      +ba2 = Nat.add(Ex.Exp.budget(a), 2n)
      +b_cal = Nat.add(Ct.Exps.budget(es), Nat.add(FnBoundPrev(nf, fs), 4n))
      +hle : L.Le(Nat.add(b1, InsBound(nf, d_ins, fs)), InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs)) =
        Li.le([bt, ba2, Nat.max(ba2, b_cal), InsBound(nf, d_ins, fs)],
          [Li.Two{Li.E.v{1n}, Li.E.v{2n}}],
          Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{3n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}},
          (nat.max.ge.l(ba2, b_cal), Unit{}), {==})
      +at_all : Aw.At(Md.Steps(k_all, cfg, most), m_g, pc_g,
        U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
        U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
        U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) =
        (%Equal.sym(Md.Cfg, Md.Steps(k_all, cfg, most), Md.Steps(k_g, Md.Steps(k_a, Md.Steps(k_t, cfg, most), most), most), estep) :
          Aw.At(_, m_g, pc_g, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs); at_g)
      out.lift(b1, InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call,
        Nt.Ins.fix{o, x, y, a, u, es, d_ins}, d_ins, vs, vs2, vs_caller, rest_cs, ws, ws, gs_r, gs_r, pg, pg, fs,
        cfg, k_all, m, m_g, gs, xs, qs, most, hle, hk_all, s3_all,
        Li.le([nf, k_all], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}),
        +oks =>
          Equal.trans(Nt.Res,
            Nt.Ins.run(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Nt.Res.word(Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
            Nt.Ins.run(nf, d_ins, vs2, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            ins.run.fix.true(nf, o, x, y, a, u, es, d_ins, vs, ws, gs_r, pg, U32.to_nat(most), oks, fs, et_st),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
              Nt.Exp.run(a, vs, ws, gs_r, pg), Some{wa}, eva)),
        go_d(k_all)(m_g)(pc_g)(kc_g)(s3_all)(hvs2)(%Equal.sym(Nat, List.length(&2, Nt.Wd, vs2), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_q0)(%Equal.sym(Nat, List.length(&2, Nt.Wd, vs2), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_q0)(%Equal.sym(Nat, List.length(&2, Nt.Wd, vs2), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m_g, pc_g, kc_g); hb_g)(hsi_g)(at_all)))

def exec.fix.true(ma: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +k_t: Nat, +m: Mm.Buffers, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  ema: {Nt.Exp.run(a, vs, ws, gs_r, pg) == ma : Maybe<&2, Nt.Wd>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Bl.Same3(m, m_t),
  +et_st: {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{True{}} : Maybe<&2, Bool>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +ht_h0: Li.Le(Ex.Out.top(Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
    Cd.Go(Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
          Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))))), top),
  +hiw_h0: Is.InstrWordsOk(Ex.Out.xs(Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
    Cd.Go(Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
          Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))))), n),
  +hsi_t: Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_t, most),
  hb_t: Bl.Block(Ex.Out.xs(Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
    Cd.Go(Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
          Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))))), n, m_t, pc_t, kc_t),
  at_t: Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
    U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+wa: Nt.Wd -> @+k_all: Nat -> @+m_d: Mm.Buffers -> @+pc_d: U32 -> @+kc_d: U32 ->
    Bl.Same3(m, m_d) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), n, m_d, pc_d, kc_d) ->
    Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_d, most) ->
    Aw.At(Md.Steps(k_all, cfg, most), m_d, pc_d,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k_all, cfg, most), m_d, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match ma ema:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
          Nt.Res.wrong{}, ins.run.fix.true(nf, o, x, y, a, u, es, d_ins, vs, ws, gs_r, pg, U32.to_nat(most), Nil{}, fs, et_st),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Exp.run(a, vs, ws, gs_r, pg), None{}, enone)))
    case Some{+wa} +eva:
      +t = List.length(&2, Nt.Wd, vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      +m0 = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr)
      +gm = Cd.Go(Cd.Out.count(q0), m0)
      +ht_exp = Ex.out.top.exp(a, t, t, gm)
      +hvs_top1 = K.le.trans(1n+t, Ex.Out.top(Cd.Exp.put(a, t, t, gm)), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(Cd.Exp.put(a, t, t, gm))), Li.Le(Ex.Out.top(gm), Ex.Out.top(Cd.Exp.put(a, t, t, gm))), ht_exp), ht_h0)
      +ht_gm = K.le.trans(Ex.Out.top(gm), Ex.Out.top(Cd.Exp.put(a, t, t, gm)), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(Cd.Exp.put(a, t, t, gm))), Li.Le(Ex.Out.top(gm), Ex.Out.top(Cd.Exp.put(a, t, t, gm))), ht_exp), ht_h0)
      +ht_m0 : Li.Le(Ex.Out.top(m0), top) = (%Ex.out.top.ins(m0, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(q0), m0)}) : Li.Le(_, top); ht_gm)
      +ht_tr = K.le.trans(Ex.Out.top(tr), Ex.Out.top(m0), top,
        K.p2.snd(Li.Le(1n+t, Ex.Out.top(m0)), Li.Le(Ex.Out.top(tr), Ex.Out.top(m0)), Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr)), ht_m0)
      +ht_p1 : Li.Le(Ex.Out.top(p1), top) = (%Ex.out.top.ins(p1, Cd.Instr{Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), 0, Cd.Far(Cd.Out.count(q0), p1)}) : Li.Le(_, top); ht_tr)
      +ht_q0 : Li.Le(Ex.Out.top(q0), top) = (%Ex.out.top.ins(q0, Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{0}}) : Li.Le(_, top); ht_p1)
      +st_p = Is.step.let(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, a, wa, gm, Md.Steps(k_t, cfg, most), m_t, pc_t, kc_t, 4294967295, gs, xs, qs, most, t,
        hvs_top, ht_h0, hsp, hbool, hu, hva, eva, hiw_h0, hsi_t, hb_t, at_t)
      +hiw_gm = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(gm), n), Is.Step5(Ex.Exp.budget(a), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, gm, Md.Steps(k_t, cfg, most), m_t, 4294967295, gs, xs, qs, most), st_p)
      +st_a = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(gm), n), Is.Step5(Ex.Exp.budget(a), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, gm, Md.Steps(k_t, cfg, most), m_t, 4294967295, gs, xs, qs, most), st_p)
      +hiw_m0 = iwo.drop_ins(m0, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(q0), m0)}, n, hiw_gm)
      +hiw_tr = iwo.drop_call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr, n, hiw_m0)
      +hiw_p1 = iwo.drop_ins(p1, Cd.Instr{Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), 0, Cd.Far(Cd.Out.count(q0), p1)}, n, hiw_tr)
      +hiw_q0 = iwo.drop_ins(q0, Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, n, hiw_p1)
      exec.fix.true.step2(nf, o, x, y, a, u, es, d_ins, r, wa, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs,
        cfg, k_t, m, m_t, gs, xs, qs, most, hk_t, s3_t, et_st, eva, htop, hvs_top1, hsp, ht_q0, hiw_q0, st_a, go_d(wa))

def exec.fix.false.run(+p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins, +at_f: U32,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +k_t: Nat, +m: Mm.Buffers, +m_t: Mm.Buffers,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Bl.Same3(m, m_t),
  +ef_st: {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +ear_eq: {Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)) == True{} : Bool},
  +ear: {ar == List.length(&2, Nt.Wd, ws_args) : Nat},
  +hpl_f: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{u}, at_f),
  +hvi_f: {Nt.Ins.is_valid(body_f, ar, Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool},
  +htop_f: Li.Le(Ex.Out.top(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), top),
  +hiw_f: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}),
  +hb_f: Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m_t, U32.add(at_f, 1),
    U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})))), 2n))),
  +hvs_top1: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hvc_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +ht_q0: Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)), top),
  +hiw_q0: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  +hd_sp_f: Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +henv_t: Ss.ProgEnv(c_src, ds, top, ps, ls, m_t),
  hdat_t: F.At(m_t, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  co: Is.CallOut5(Ct.Exps.budget(es), Re.Nums{ps, Lk.Labels.trie(ls)}, top, ws, gs_r, pg, vs, ws_args,
    Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, at_f, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))),
    Md.Steps(k_t, cfg, most), m_t, 4294967295, gs, xs, qs, most),
  go_callee: @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), U32.from_nat(List.length(&2, Nt.Wd, vs))) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps(k1, Md.Steps(k_t, cfg, most), most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(2n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, Md.Steps(k_t, cfg, most), most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m3) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, pc3, kc3) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m3, most) ->
    Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, Md.Steps(k_t, cfg, most), most), most), most), m3, pc3,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, Md.Steps(k_t, cfg, most), most), most), most), m3, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  (+k1, (+m1, (+pc_c, (+kc_tr, (+hge1, (+hk1, (+s3_1, (hdat_c, (hb_tr1, (hsi_1, at_1)))))))))) = co
  +fs = Ss.Program.funs(c_src)
  +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +q0 = Cd.Ins.code(d_ins, 1n+t, r)
  +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
  +b_rem = Nat.add(Nat.max(Nat.add(Ex.Exp.budget(a), 2n), Nat.add(Ct.Exps.budget(es), Nat.add(FnBound(p, fs), 4n))), InsBound(1n+p, d_ins, fs))
  +henv1 = Ss.prog_env.same3(c_src, ds, top, ps, ls, m_t, m1, s3_1, henv_t)
  +hdat_1 = dat.same3(m_t, m1, pc_call, vs_caller, s3_1, hdat_t)
  +kc_f = U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})))), 2n))
  +hvi_f2 : {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), fs, ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool} =
    (%ear : {Nt.Ins.is_valid(body_f, _, fs, ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool}; hvi_f)
  +htop_f2 : Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) =
    (%ear : Li.Le(Ex.Out.top(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), top); htop_f)
  +hiw_f2 : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n) =
    (%ear : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n); hiw_f)
  +hb_f2 : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n, m1, U32.add(at_f, 1), kc_f) =
    Bl.block.same3(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n, m_t, m1, U32.add(at_f, 1), kc_f, s3_1,
      (%ear : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n, m_t, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})))), 2n))); hb_f))
  +hws_top : Li.Le(List.length(&2, Nt.Wd, ws_args), top) =
    K.le.trans(List.length(&2, Nt.Wd, ws_args), Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top,
      Is.out.top.ins_code.ge(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}}), htop_f2)
  sub_f = out.weaken(InsBound(p, body_f, fs), FnBound(p, fs), p, n, top, two, bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, fs, Md.Steps(k1, Md.Steps(k_t, cfg, most), most), m1, gs, xs, qs, most,
    fn.bound.find(p, fs, Nt.Fn.rt{u}, f0, ar, body_f, hfind),
    go_callee(pc_c)(k1)(m1)(kc_f)(henv1)(hdat_c)(hvs_top1)(hd_sp_f)(hvi_f2)(hws_top)(htop_f2)(hiw_f2)(hb_f2)(hsi_1)(at_1))
  +ba2 = Nat.add(Ex.Exp.budget(a), 2n)
  +b_cf = Nat.add(Ct.Exps.budget(es), Nat.add(FnBound(p, fs), 4n))
  +hle_rem : L.Le(Nat.add(Ct.Exps.budget(es), Nat.add(FnBound(p, fs), Nat.add(4n, InsBound(1n+p, d_ins, fs)))), b_rem) =
    Li.le([Ct.Exps.budget(es), FnBound(p, fs), Nat.max(ba2, b_cf), InsBound(1n+p, d_ins, fs)],
      [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{4n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.v{3n}}}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}},
      (nat.max.ge.r(ba2, b_cf), Unit{}), {==})
  sub_rem = out.chain_fix(Ct.Exps.budget(es), FnBound(p, fs), InsBound(1n+p, d_ins, fs), b_rem,
    p, n, top, bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, body_f, d_ins, q0,
    vs, ws_args, vs_caller, rest_cs, bank, ws, gs_r, pg, fs, pc_c, kc_tr, Md.Steps(k_t, cfg, most), k1, m_t, m1, gs, xs, qs, most,
    hle_rem, hge1, hk1, s3_1, hvs_top1, hvc_top, hsp,
    prog_env.bools(c_src, ds, top, ps, ls, m_t, henv_t), prog_env.inj(c_src, ds, top, ps, ls, m_t, henv_t),
    hdat_1, hb_tr1,
    +oks =>
      Equal.trans(Nt.Res,
        Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
        Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
        Nt.Res.need(Nt.Ins.run(p, body_f, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
        Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
          u0 => Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))))),
          Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Some{False{}}, ef_st),
        Equal.trans(Nt.Res,
          Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
          Nt.Res.need(Nt.Ins.run(p, body_f, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
          Equal.trans(Nt.Res,
            Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), body_f), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Res.need(Nt.Ins.run(p, body_f, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)),
            Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
              Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
            Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
              Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), True{}, ear_eq)))),
    sub_f,
    +w_out => +ws2 => +gs_r2 => +pg2 => +k2 => +k3 => +m2 => +m3 => +pc3 => +kc3 => +gs2 => s3_2 => s3_3 => hsi3 => hb3 => at3 =>
      +elen = Ct.snoc.len(vs, w_out)
      +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3,
        Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2,
          Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m1, 3), Mm.Buffers.at(m_t, 3), Mm.Buffers.at(m, 3), s3_1, s3_t)))
      go_d(w_out)(ws2)(gs_r2)(pg2)(k1)(k2)(k3)(m3)(pc3)(kc3)(gs2)(s3_all)(snoc.valid_le(vs, w_out, top, hvs_top1))(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_q0)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_q0)(%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m3, pc3, kc3); hb3)(hsi3)(at3))
  out.lift(bt, b_rem, InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+p, 1n+p, n, top, two, bank_caller, pc_call,
    Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs, vs_caller, rest_cs, ws, ws, gs_r, gs_r, pg, pg, fs,
    cfg, k_t, m, m_t, gs, xs, qs, most, K.le.refl(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs)), hk_t, s3_t,
    Li.le([k_t, p], [], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==}),
    +oks => {==}, sub_rem)

def exec.fix.false.arity(ok: Bool, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +k_t: Nat, +m: Mm.Buffers, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  eok: {Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)) == ok : Bool},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Bl.Same3(m, m_t),
  +ef_st: {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +henv_t: Ss.ProgEnv(c_src, ds, top, ps, ls, m_t),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvc_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d) == True{} : Bool},
  +ht_m0: Li.Le(Ex.Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), top),
  +hiw_m0: Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat_t: F.At(m_t, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi_t: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_t, most),
  hb_t: Bl.Block(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}, m_t, pc_t, kc_t),
  at_t: Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
    U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), U32.from_nat(List.length(&2, Nt.Wd, vs))) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps(k1, Md.Steps(k_t, cfg, most), most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(2n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, Md.Steps(k_t, cfg, most), most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m3) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, pc3, kc3) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m3, most) ->
    Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, Md.Steps(k_t, cfg, most), most), most), most), m3, pc3,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, Md.Steps(k_t, cfg, most), most), most), most), m3, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
            u0 => Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))))),
            Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Some{False{}}, ef_st),
          Equal.trans(Nt.Res,
            Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
            Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
              Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
            Equal.trans(Nt.Res,
              Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
              Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), body_f), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
              Nt.Res.wrong{},
              Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
                Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
              Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
                Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), False{}, ef)))))
    case True{} +et:
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +t = List.length(&2, Nt.Wd, vs)
      +sp0 = List.length(&2, Fr.Saved, rest_cs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      +m0 = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr)
      +ear = K.eq.nat(ar, List.length(&2, Nt.Wd, ws_args), et)
      with.prog_body(Ss.Program.funs(c_src), ds, top, n, m_t, Nt.Fn.rt{u}, f0, ar, body_f,
        ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most),
        lookup.prog_env(c_src, ds, top, ps, ls, m_t, Nt.Fn.rt{u}, f0, ar, body_f, henv_t, hfind),
        +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +hb_f =>
          +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, hd_lt)
          +hsp_call : Li.Le(3n+sp0, 16n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.k{16n}, (hd_le, (hd_sp, Unit{})), {==})
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+sp0), 15n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
          +evp = Is.exps.runs.eval(es, vs, ws, gs_r, pg, ws_args, evws)
          +hev = K.p2.snd({List.length(&2, Nt.Wd, ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +har_top : Li.Le(ar, top) = K.le.trans(ar, Ex.Out.top(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), top, Is.out.top.ins_code.ge(body_f, ar, Cd.Out{0, ar, Nil{}}), htop_f)
          +hlen_ws : Li.Le(List.length(&2, Nt.Wd, ws_args), top) = (%ear : Li.Le(_, top); har_top)
          +hlim_ws : Li.Le(List.length(&2, Nt.Wd, ws_args), 32768n) =
            (%ear : Li.Le(_, 32768n); Li.le([ar], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (K.lt.le(ar, 32768n, hlt_ar), Unit{}), {==}))
          +cg = Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr)
          +hvs_top1 = K.le.trans(1n+t, Ex.Out.top(m0), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(m0)), Li.Le(Ex.Out.top(tr), Ex.Out.top(m0)), cg), ht_m0)
          +ht_tr = K.le.trans(Ex.Out.top(tr), Ex.Out.top(m0), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(m0)), Li.Le(Ex.Out.top(tr), Ex.Out.top(m0)), cg), ht_m0)
          +ht_p1 : Li.Le(Ex.Out.top(p1), top) = (%Ex.out.top.ins(p1, Cd.Instr{Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), 0, Cd.Far(Cd.Out.count(q0), p1)}) : Li.Le(_, top); ht_tr)
          +ht_q0 : Li.Le(Ex.Out.top(q0), top) = (%Ex.out.top.ins(q0, Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{0}}) : Li.Le(_, top); ht_p1)
          +hiw_tr = iwo.drop_call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr, n, hiw_m0)
          +hiw_p1 = iwo.drop_ins(p1, Cd.Instr{Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), 0, Cd.Far(Cd.Out.count(q0), p1)}, n, hiw_tr)
          +hiw_q0 = iwo.drop_ins(q0, Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, n, hiw_p1)
          +co0 = Is.call.put5(es, ws_args, n, top, ws, gs_r, pg, vs, Nil{}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
            Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, tr, Md.Steps(k_t, cfg, most), m_t, pc_t, kc_t, 4294967295, gs, xs, qs, most, t,
            prog_env.top1(c_src, ds, top, ps, ls, m_t, henv_t), K.le.refl(t), hvs_top, ht_m0, hlen_ws, hlim_ws, hsp_call,
            prog_env.bools(c_src, ds, top, ps, ls, m_t, henv_t), prog_env.inj(c_src, ds, top, ps, ls, m_t, henv_t),
            hves, hev, hiw_m0, hsi_t, Unit{}, hb_t, at_t)
          +co : Is.CallOut5(Ct.Exps.budget(es), n, top, ws, gs_r, pg, vs, ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, at_f, t, tr, Md.Steps(k_t, cfg, most), m_t, 4294967295, gs, xs, qs, most) =
            (%number.fn.eq(n, Nt.Fn.rt{u}, at_f, hpl_f) : Is.CallOut5(Ct.Exps.budget(es), n, top, ws, gs_r, pg, vs, ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, _, t, tr, Md.Steps(k_t, cfg, most), m_t, 4294967295, gs, xs, qs, most); co0)
          exec.fix.false.run(p, o, x, y, a, u, es, d_ins, r, ws_args, f0, ar, body_f, at_f, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, k_t, m, m_t, gs, xs, qs, most,
            hk_t, s3_t, ef_st, evws, hfind, et, ear, hpl_f, hvi_f, htop_f, hiw_f, hb_f, hvs_top1, hvc_top, hd_sp.to_hsp(d, sp0, hd_sp), ht_q0, hiw_q0, hd_sp_f, henv_t, hdat_t, co, go_callee(at_f), go_d))

def exec.fix.false.find(mf: Maybe<&2, Nt.Fun>, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +k_t: Nat, +m: Mm.Buffers, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emf: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}) == mf : Maybe<&2, Nt.Fun>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Bl.Same3(m, m_t),
  +ef_st: {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +henv_t: Ss.ProgEnv(c_src, ds, top, ps, ls, m_t),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvc_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d) == True{} : Bool},
  +ht_m0: Li.Le(Ex.Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), top),
  +hiw_m0: Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat_t: F.At(m_t, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi_t: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_t, most),
  hb_t: Bl.Block(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}, m_t, pc_t, kc_t),
  at_t: Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
    U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+body_f: Nt.Ins -> @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), U32.from_nat(List.length(&2, Nt.Wd, vs))) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps(k1, Md.Steps(k_t, cfg, most), most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(2n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, Md.Steps(k_t, cfg, most), most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m3) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, pc3, kc3) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m3, most) ->
    Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, Md.Steps(k_t, cfg, most), most), most), most), m3, pc3,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, Md.Steps(k_t, cfg, most), most), most), most), m3, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mf emf:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
            u0 => Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))))),
            Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Some{False{}}, ef_st),
          Equal.trans(Nt.Res,
            Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
            Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
              Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
            Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, List.length(&2, Nt.Wd, ws_args)), b => Nt.Res.need(Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
              Nt.Fun.find(fs, Nt.Fn.rt{u}), None{}, enone))))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.fix.false.arity(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), p, o, x, y, a, u, es, d_ins, r, ws_args, f0, ar, body_f, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, k_t, m, m_t, pc_t, kc_t, gs, xs, qs, most, d,
        {==}, hk_t, s3_t, ef_st, evws, hfind, henv_t, hvs_top, hvc_top, hd_sp, hves, hd_lt, ht_m0, hiw_m0, hdat_t, hsi_t, hb_t, at_t, go_callee(body_f), go_d)

def exec.fix.false.exps(mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +k_t: Nat, +m: Mm.Buffers, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Bl.Same3(m, m_t),
  +ef_st: {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{False{}} : Maybe<&2, Bool>},
  +henv_t: Ss.ProgEnv(c_src, ds, top, ps, ls, m_t),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvc_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d) == True{} : Bool},
  +ht_m0: Li.Le(Ex.Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), top),
  +hiw_m0: Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat_t: F.At(m_t, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi_t: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_t, most),
  hb_t: Bl.Block(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}, m_t, pc_t, kc_t),
  at_t: Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
    U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), U32.from_nat(List.length(&2, Nt.Wd, vs))) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps(k1, Md.Steps(k_t, cfg, most), most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+List.length(&2, Fr.Saved, rest_cs), top, False{})),
      U32.from_nat(2n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, Md.Steps(k_t, cfg, most), most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m3) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, pc3, kc3) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m3, most) ->
    Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, Md.Steps(k_t, cfg, most), most), most), most), m3, pc3,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, Md.Steps(k_t, cfg, most), most), most), most), m3, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mws emws:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
            u0 => Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))))),
            Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Some{False{}}, ef_st),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, xs0)), b => Nt.Res.need(Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs)))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), None{}, enone)))
    case Some{+ws_args} evws:
      exec.fix.false.find(Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}), p, o, x, y, a, u, es, d_ins, r, ws_args, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, k_t, m, m_t, pc_t, kc_t, gs, xs, qs, most, d,
        {==}, hk_t, s3_t, ef_st, evws, henv_t, hvs_top, hvc_top, hd_sp, hves, hd_lt, ht_m0, hiw_m0, hdat_t, hsi_t, hb_t, at_t, go_callee(ws_args), go_d)

def exec.fix.branch(res: Bool, nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  +evx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +evy: {Nt.Exp.run(y, vs, ws, gs_r, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +evt: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvc_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d) == True{} : Bool},
  +ht_h0: Li.Le(Ex.Out.top(Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
    Cd.Go(Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
          Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))))), top),
  +hiw_h0: Is.InstrWordsOk(Ex.Out.xs(Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
    Cd.Go(Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
      Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
          Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))))), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  st: Is.Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), Re.Nums{ps, Lk.Labels.trie(ls)}, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
    Bool.pick(Cd.Out, res,
      Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
        Cd.Go(Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
          Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
            Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
              Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)))))),
      Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
          Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))),
    cfg, m, 4294967295, gs, xs, qs, most),
  go_d_true: @+wa: Nt.Wd -> @+k_all: Nat -> @+m_d: Mm.Buffers -> @+pc_d: U32 -> @+kc_d: U32 ->
    Bl.Same3(m, m_d) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m_d, pc_d, kc_d) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_d, most) ->
    Aw.At(Md.Steps(k_all, cfg, most), m_d, pc_d,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, Ss.Program.funs(c_src)), nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k_all, cfg, most), m_d, gs, xs, qs, most),
  go_false: @+p: Nat -> {nf == 1n+p : Nat} ->
    @+k_t: Nat -> @+m_t: Mm.Buffers -> @+pc_t: U32 -> @+kc_t: U32 ->
    L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))) -> Bl.Same3(m, m_t) ->
    {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{False{}} : Maybe<&2, Bool>} ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m_t) ->
    Li.Le(Ex.Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
        Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
        Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    F.At(m_t, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_t, most) ->
    Bl.Block(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
        Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}, m_t, pc_t, kc_t) ->
    Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match res nf evt st go_d_true go_false:
    case True{} +nf0 +et st0 gdt _:
      (+k_t, (+m_t, (+pc_t, (+kc_t, (+hk_t, (+s3_t, (hb_t, (hsi_t, at_t)))))))) = st0
      +et_st : {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{True{}} : Maybe<&2, Bool>} =
        Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}), Some{True{}},
          Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, evx),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, Some{xw}, z), Nt.Exp.run(y, vs, ws, gs_r, pg), Some{yw}, evy)), et)
      exec.fix.true(Nt.Exp.run(a, vs, ws, gs_r, pg), nf0, o, x, y, a, u, es, d_ins, r, Re.Nums{ps, Lk.Labels.trie(ls)}, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, Ss.Program.funs(c_src),
        cfg, k_t, m, m_t, pc_t, kc_t, gs, xs, qs, most, {==}, hk_t, s3_t, et_st,
        prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
        prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
        hva, ht_h0, hiw_h0, hsi_t, hb_t, at_t, gdt)
    case False{} 0n +ef st0 _ _:
      (+k_t, (+m_t, (+pc_t, (_, (_, (_, (_, (_, at_t)))))))) = st0
      +fs = Ss.Program.funs(c_src)
      +ef_st : {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{False{}} : Maybe<&2, Bool>} =
        Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}), Some{False{}},
          Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, evx),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, Some{xw}, z), Nt.Exp.run(y, vs, ws, gs_r, pg), Some{yw}, evy)), ef)
      out.more.at(InsBound(0n, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 0n, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call,
        Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs,
        cfg, k_t, m, m_t, pc_t, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)),
        gs, xs, qs, most, Li.le([k_t], [], Li.E.k{0n}, Li.E.v{0n}, Unit{}, {==}),
        Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(0n, d_ins, Nt.Wds.snoc(vs, w), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs), u0 => Nt.Res.more{}),
          Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Some{False{}}, ef_st), at_t)
    case False{} 1n++p +ef st0 _ gfl:
      (+k_t, (+m_t, (+pc_t, (+kc_t, (+hk_t, (+s3_t, (hb_t, (hsi_t, at_t)))))))) = st0
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +t = List.length(&2, Nt.Wd, vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      +m0 = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr)
      +gm = Cd.Go(Cd.Out.count(q0), m0)
      +ht_gm = K.le.trans(Ex.Out.top(gm), Ex.Out.top(Cd.Exp.put(a, t, t, gm)), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(Cd.Exp.put(a, t, t, gm))), Li.Le(Ex.Out.top(gm), Ex.Out.top(Cd.Exp.put(a, t, t, gm))), Ex.out.top.exp(a, t, t, gm)), ht_h0)
      +ht_m0 : Li.Le(Ex.Out.top(m0), top) = (%Ex.out.top.ins(m0, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(q0), m0)}) : Li.Le(_, top); ht_gm)
      +hiw_m0 = iwo.drop_ins(m0, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(q0), m0)}, n, iwo.drop_exp(a, t, t, gm, n, hiw_h0))
      +ef_st : {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{False{}} : Maybe<&2, Bool>} =
        Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}), Some{False{}},
          Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, evx),
            Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, Some{xw}, z), Nt.Exp.run(y, vs, ws, gs_r, pg), Some{yw}, evy)), ef)
      gfl(p)({==})(k_t)(m_t)(pc_t)(kc_t)(hk_t)(s3_t)(ef_st)(Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m_t, s3_t, henv))(ht_m0)(hiw_m0)(dat.same3(m, m_t, pc_call, vs_caller, s3_t, hdat))(hsi_t)(hb_t)(at_t)

def exec.fix.test(mt: Maybe<&2, Bool>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emt: {Nt.Test.run(o, xw, yw) == mt : Maybe<&2, Bool>},
  +evx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +evy: {Nt.Exp.run(y, vs, ws, gs_r, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hvc_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool},
  +hvx: {Nt.Exp.is_valid(x, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hvy: {Nt.Exp.is_valid(y, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d_true: @+wa: Nt.Wd -> @+k_all: Nat -> @+m_d: Mm.Buffers -> @+pc_d: U32 -> @+kc_d: U32 ->
    Bl.Same3(m, m_d) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m_d, pc_d, kc_d) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_d, most) ->
    Aw.At(Md.Steps(k_all, cfg, most), m_d, pc_d,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, Ss.Program.funs(c_src)), nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k_all, cfg, most), m_d, gs, xs, qs, most),
  go_false: @+p: Nat -> {nf == 1n+p : Nat} ->
    @+k_t: Nat -> @+m_t: Mm.Buffers -> @+pc_t: U32 -> @+kc_t: U32 ->
    L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))) -> Bl.Same3(m, m_t) ->
    {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{False{}} : Maybe<&2, Bool>} ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m_t) ->
    Li.Le(Ex.Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
        Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
        Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    F.At(m_t, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_t, most) ->
    Bl.Block(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
        Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}, m_t, pc_t, kc_t) ->
    Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mt emt:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      +ew = Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}), None{},
        Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Some{yw}),
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, evx),
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, Some{xw}, z), Nt.Exp.run(y, vs, ws, gs_r, pg), Some{yw}, evy)), enone)
      out.wrong(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        ins.run.fix.none(nf, o, x, y, a, u, es, d_ins, vs, ws, gs_r, pg, U32.to_nat(most), Nil{}, fs, ew))
    case Some{+res} +eres:
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +t = List.length(&2, Nt.Wd, vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      +m0 = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr)
      +gm = Cd.Go(Cd.Out.count(q0), m0)
      +h0 = Cd.Exp.put(a, t, t, gm)
      phm = Ex.peel.trans(h0, gm, m0, Ex.peel.exp(a, t, t, gm), Ex.peel.go(Cd.Out.count(q0), m0))
      +ht_h0 = top.of_test(o, x, y, t, h0, m0, top, htop_o)
      +st_p = Is.step.test(o, x, y, h0, m0, xw, yw, res, n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
        prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop_o, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
        prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
        hvo, hvx, hvy, evx, evy, eres, hiw, hsi, phm, hb, at)
      +hiw_h0 = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(h0), n), Is.Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, Bool.pick(Cd.Out, res, h0, m0), cfg, m, 4294967295, gs, xs, qs, most), st_p)
      +st = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(h0), n), Is.Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, Bool.pick(Cd.Out, res, h0, m0), cfg, m, 4294967295, gs, xs, qs, most), st_p)
      exec.fix.branch(res, nf, o, x, y, a, u, es, d_ins, r, xw, yw, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, gs, xs, qs, most, d,
        evx, evy, eres, henv, hvs_top, hvc_top, hd_sp, hva, hves, hd_lt, ht_h0, hiw_h0, hdat, st, go_d_true, go_false)

def exec.fix.of(mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == mx : Maybe<&2, Nt.Wd>},
  emy: {Nt.Exp.run(y, vs, ws, gs_r, pg) == my : Maybe<&2, Nt.Wd>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hvc_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool},
  +hvx: {Nt.Exp.is_valid(x, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hvy: {Nt.Exp.is_valid(y, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hva: {Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d_true: @+wa: Nt.Wd -> @+k_all: Nat -> @+m_d: Mm.Buffers -> @+pc_d: U32 -> @+kc_d: U32 ->
    Bl.Same3(m, m_d) ->
    Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m_d, pc_d, kc_d) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_d, most) ->
    Aw.At(Md.Steps(k_all, cfg, most), m_d, pc_d,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, Ss.Program.funs(c_src)), nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k_all, cfg, most), m_d, gs, xs, qs, most),
  go_false: @+p: Nat -> {nf == 1n+p : Nat} ->
    @+k_t: Nat -> @+m_t: Mm.Buffers -> @+pc_t: U32 -> @+kc_t: U32 ->
    L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))) -> Bl.Same3(m, m_t) ->
    {Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)) == Some{False{}} : Maybe<&2, Bool>} ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m_t) ->
    Li.Le(Ex.Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
        Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
        Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    F.At(m_t, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_t, most) ->
    Bl.Block(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)),
        Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))))), Re.Nums{ps, Lk.Labels.trie(ls)}, m_t, pc_t, kc_t) ->
    Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mx my emx emy:
    case None{} _ ex _:
      +fs = Ss.Program.funs(c_src)
      +ew = Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), None{}, ex)
      out.wrong(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        ins.run.fix.none(nf, o, x, y, a, u, es, d_ins, vs, ws, gs_r, pg, U32.to_nat(most), Nil{}, fs, ew))
    case Some{+xw} None{} ex ey:
      +fs = Ss.Program.funs(c_src)
      +ew = Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, None{}), None{},
        Equal.trans(Maybe<&2, Bool>, Nt.Exp.test.run(o, Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.test.run(o, Some{xw}, None{}),
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, ex),
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, Some{xw}, z), Nt.Exp.run(y, vs, ws, gs_r, pg), None{}, ey)), {==})
      out.wrong(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        ins.run.fix.none(nf, o, x, y, a, u, es, d_ins, vs, ws, gs_r, pg, U32.to_nat(most), Nil{}, fs, ew))
    case Some{+xw} Some{+yw} ex ey:
      exec.fix.test(Nt.Test.run(o, xw, yw), nf, o, x, y, a, u, es, d_ins, r, xw, yw, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
        {==}, ex, ey, henv, hvs_top, htop_o, hvc_top, hd_sp, hvo, hvx, hvy, hva, hves, hd_lt, hiw, hdat, hsi, hb, at, go_d_true, go_false)

# 3.15 exec.jump
def exec.jump.run(+p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins, +at_f: U32,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), f) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +ear_eq: {Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)) == True{} : Bool},
  +ear: {ar == List.length(&2, Nt.Wd, ws_args) : Nat},
  +hvi_f: {Nt.Ins.is_valid(body_f, ar, Ss.Program.funs(c_src), ds, Nt.Fn.depth(f, ds)) == True{} : Bool},
  +htop_f: Li.Le(Ex.Out.top(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), top),
  +hiw_f: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}),
  +hb_f: Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m, U32.add(at_f, 1),
    U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})))), 2n))),
  +hd_sp_f: Li.Le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  jo: Is.JumpOut5(Ct.Exps.budget(es), Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, ws_args,
    Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, at_f, cfg, m, 4294967295, gs, xs, qs, most),
  go_callee: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Li.Le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(f, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_f, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  (+k1, (+m1, (+hge1, (+hk1, (+s3_1, (hsi_1, at_1)))))) = jo
  +fs = Ss.Program.funs(c_src)
  +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
  +two = U32.from_nat(Nat.double(top))
  +henv1 = Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3_1, henv)
  +hdat1 = dat.same3(m, m1, pc_call, vs_caller, s3_1, hdat)
  +kc_f = U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})))), 2n))
  +hvi_f2 : {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool} =
    (%ear : {Nt.Ins.is_valid(body_f, _, fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool}; hvi_f)
  +htop_f2 : Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) =
    (%ear : Li.Le(Ex.Out.top(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), top); htop_f)
  +hiw_f2 : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n) =
    (%ear : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n); hiw_f)
  +hb_f2 : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n, m1, U32.add(at_f, 1), kc_f) =
    Bl.block.same3(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n, m, m1, U32.add(at_f, 1), kc_f, s3_1,
      (%ear : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})))), 2n))); hb_f))
  +hws_top : Li.Le(List.length(&2, Nt.Wd, ws_args), top) =
    K.le.trans(List.length(&2, Nt.Wd, ws_args), Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top,
      Is.out.top.ins_code.ge(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}}), htop_f2)
  out.lift(Ct.Exps.budget(es), InsBound(p, body_f, fs), InsBound(1n+p, Nt.Ins.jump{f, es}, fs), 1n+p, p, n, top, two, bank_caller, pc_call,
    Nt.Ins.jump{f, es}, body_f, vs, ws_args, vs_caller, rest_cs, ws, ws, gs_r, gs_r, pg, pg, fs,
    cfg, k1, m, m1, gs, xs, qs, most,
    Ct.le.add(Ct.Exps.budget(es), Ct.Exps.budget(es), InsBound(p, body_f, fs), FnBound(p, fs), K.le.refl(Ct.Exps.budget(es)), fn.bound.find(p, fs, f, f0, ar, body_f, hfind)),
    hk1, s3_1, Ct.le.add(1n, k1, p, p, hge1, K.le.refl(p)),
    +oks =>
      Equal.trans(Nt.Res,
        Nt.Ins.run(1n+p, Nt.Ins.jump{f, es}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
        Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws_args)), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
        Nt.Ins.run(p, body_f, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, xs0)), b => Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs))),
          Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
        Equal.trans(Nt.Res,
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws_args)), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), body_f), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
          Nt.Ins.run(p, body_f, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, List.length(&2, Nt.Wd, ws_args)), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
            Nt.Fun.find(fs, f), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
            Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), True{}, ear_eq))),
    go_callee(k1)(m1)(kc_f)(henv1)(hdat1)(hd_sp_f)(hvi_f2)(hws_top)(htop_f2)(hiw_f2)(hb_f2)(hsi_1)(at_1))

def exec.jump.arity(ok: Bool, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  eok: {Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)) == ok : Bool},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), f) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, ds), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+at_f: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Li.Le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(f, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_f, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.jump{f, es}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(1n+p, Nt.Ins.jump{f, es}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws_args)), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, xs0)), b => Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
          Equal.trans(Nt.Res,
            Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws_args)), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), body_f), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, List.length(&2, Nt.Wd, ws_args)), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
              Nt.Fun.find(fs, f), Some{Nt.Fun{f0, ar, body_f}}, hfind),
            Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
              Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), False{}, ef))))
    case True{} +et:
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.from_nat(Nat.double(top))
      +t = List.length(&2, Nt.Wd, vs)
      +sp0 = List.length(&2, Fr.Saved, rest_cs)
      +ear = K.eq.nat(ar, List.length(&2, Nt.Wd, ws_args), et)
      with.prog_body(Ss.Program.funs(c_src), ds, top, n, m, f, f0, ar, body_f,
        ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Ss.Program.funs(c_src)), 1n+p, n, top, two, bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most),
        lookup.prog_env(c_src, ds, top, ps, ls, m, f, f0, ar, body_f, henv, hfind),
        +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +hb_f =>
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(f, ds), 1n+sp0), 15n) =
            Li.le([Nt.Fn.depth(f, ds), d, sp0],
              [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
          +evp = Is.exps.runs.eval(es, vs, ws, gs_r, pg, ws_args, evws)
          +hev = K.p2.snd({List.length(&2, Nt.Wd, ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +har_top : Li.Le(ar, top) = K.le.trans(ar, Ex.Out.top(Cd.Ins.code(body_f, ar, Cd.Out{0, ar, Nil{}})), top, Is.out.top.ins_code.ge(body_f, ar, Cd.Out{0, ar, Nil{}}), htop_f)
          +hlen_ws : Li.Le(List.length(&2, Nt.Wd, ws_args), top) = (%ear : Li.Le(_, top); har_top)
          +hlim_ws : Li.Le(List.length(&2, Nt.Wd, ws_args), 32768n) =
            (%ear : Li.Le(_, 32768n); Li.le([ar], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (K.lt.le(ar, 32768n, hlt_ar), Unit{}), {==}))
          +jo0 = Is.jump.put5(es, ws_args, n, top, two, ws, gs_r, pg, vs, Nil{}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
            Cd.Word32.fn{f}, t, r, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hd_sp.to_hsp(d, sp0, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hves, hev, hiw, hsi, Unit{}, hb, at)
          +jo : Is.JumpOut5(Ct.Exps.budget(es), n, top, two, ws, gs_r, pg, ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, at_f, cfg, m, 4294967295, gs, xs, qs, most) =
            (%number.fn.eq(n, f, at_f, hpl_f) : Is.JumpOut5(Ct.Exps.budget(es), n, top, two, ws, gs_r, pg, ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, _, cfg, m, 4294967295, gs, xs, qs, most); jo0)
          exec.jump.run(p, f, es, ws_args, f0, ar, body_f, at_f, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, gs, xs, qs, most,
            evws, hfind, et, ear, hvi_f, htop_f, hiw_f, hb_f, hd_sp_f, henv, hdat, jo, go_callee(at_f)))

def exec.jump.find(mf: Maybe<&2, Nt.Fun>, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emf: {Nt.Fun.find(Ss.Program.funs(c_src), f) == mf : Maybe<&2, Nt.Fun>},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, ds), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+body_f: Nt.Ins -> @+at_f: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Li.Le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(f, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_f, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mf emf:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.jump{f, es}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(1n+p, Nt.Ins.jump{f, es}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws_args)), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, xs0)), b => Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, List.length(&2, Nt.Wd, ws_args)), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Fun.find(fs, f), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.jump.arity(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), p, f, es, r, ws_args, f0, ar, body_f, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
        {==}, evws, hfind, henv, hvs_top, htop_o, hd_sp, hves, hd_le, hiw, hdat, hsi, hb, at, go_callee(body_f))

def exec.jump.of(mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, ds), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Li.Le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_f, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(f, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_f, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mws emws:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.jump{f, es}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, xs0)), b => Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
          Nt.Exp.runs(es, vs, ws, gs_r, pg), None{}, enone))
    case Some{+ws_args} evws:
      exec.jump.find(Nt.Fun.find(Ss.Program.funs(c_src), f), p, f, es, r, ws_args, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
        {==}, evws, henv, hvs_top, htop_o, hd_sp, hves, hd_le, hiw, hdat, hsi, hb, at, go_callee(ws_args))

# 3.16 exec.goto
def exec.goto.run(+p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body_g: Nt.Ins, +at_g: U32,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), g) == Some{Nt.Fun{f0, ar, body_g}} : Maybe<&2, Nt.Fun>},
  +ear_eq: {Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)) == True{} : Bool},
  +ear: {ar == List.length(&2, Nt.Wd, ws_args) : Nat},
  +hvi_g: {Nt.Ins.is_valid(body_g, ar, Ss.Program.funs(c_src), ds, Nt.Fn.depth(g, ds)) == True{} : Bool},
  +htop_g: Li.Le(Ex.Out.top(Cd.Ins.code(body_g, ar, Cd.Out{0, ar, Nil{}})), top),
  +hiw_g: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_g, ar, Cd.Out{0, ar, Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}),
  +hb_g: Bl.Block(Ex.Out.xs(Cd.Ins.code(body_g, ar, Cd.Out{0, ar, Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m, U32.add(at_g, 1),
    U32.add(U32.add(at_g, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_g, ar, Cd.Out{0, ar, Nil{}})))), 2n))),
  +hd_sp_g: Li.Le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  jo: Is.JumpOut5(Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es)), Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, ws_args,
    Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, at_g, cfg, m, 4294967295, gs, xs, qs, most),
  go_callee: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_g: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Li.Le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_g, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(g, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_g, 1), kc_g) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_g, 1),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_g, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_g, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  (+k1, (+m1, (+hge1, (+hk1, (+s3_1, (hsi_1, at_1)))))) = jo
  +fs = Ss.Program.funs(c_src)
  +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
  +two = U32.from_nat(Nat.double(top))
  +b1 = Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es))
  +henv1 = Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3_1, henv)
  +hdat1 = dat.same3(m, m1, pc_call, vs_caller, s3_1, hdat)
  +kc_g = U32.add(U32.add(at_g, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})))), 2n))
  +hvi_g2 : {Nt.Ins.is_valid(body_g, List.length(&2, Nt.Wd, ws_args), fs, ds, Nt.Fn.depth(g, ds)) == True{} : Bool} =
    (%ear : {Nt.Ins.is_valid(body_g, _, fs, ds, Nt.Fn.depth(g, ds)) == True{} : Bool}; hvi_g)
  +htop_g2 : Li.Le(Ex.Out.top(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) =
    (%ear : Li.Le(Ex.Out.top(Cd.Ins.code(body_g, _, Cd.Out{0, _, Nil{}})), top); htop_g)
  +hiw_g2 : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n) =
    (%ear : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_g, _, Cd.Out{0, _, Nil{}})), n); hiw_g)
  +hb_g2 : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n, m1, U32.add(at_g, 1), kc_g) =
    Bl.block.same3(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), n, m, m1, U32.add(at_g, 1), kc_g, s3_1,
      (%ear : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_g, _, Cd.Out{0, _, Nil{}})), n, m, U32.add(at_g, 1), U32.add(U32.add(at_g, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_g, _, Cd.Out{0, _, Nil{}})))), 2n))); hb_g))
  +hws_top : Li.Le(List.length(&2, Nt.Wd, ws_args), top) =
    K.le.trans(List.length(&2, Nt.Wd, ws_args), Ex.Out.top(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top,
      Is.out.top.ins_code.ge(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}}), htop_g2)
  out.lift(b1, InsBound(p, body_g, fs), InsBound(1n+p, Nt.Ins.goto{e, es}, fs), 1n+p, p, n, top, two, bank_caller, pc_call,
    Nt.Ins.goto{e, es}, body_g, vs, ws_args, vs_caller, rest_cs, ws, ws, gs_r, gs_r, pg, pg, fs,
    cfg, k1, m, m1, gs, xs, qs, most,
    Ct.le.add(b1, b1, InsBound(p, body_g, fs), FnBound(p, fs), K.le.refl(b1), fn.bound.find(p, fs, g, f0, ar, body_g, hfind)),
    hk1, s3_1, Ct.le.add(1n, k1, p, p, hge1, K.le.refl(p)),
    +oks =>
      Equal.trans(Nt.Res,
        Nt.Ins.run(1n+p, Nt.Ins.goto{e, es}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
        Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs))),
        Nt.Ins.run(p, body_g, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, xs0), b => Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)))),
          Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
        Equal.trans(Nt.Res,
          Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs))),
          Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(wg)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
          Nt.Ins.run(p, body_g, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs))),
            Nt.Exp.run(e, vs, ws, gs_r, pg), Some{wg}, eve),
          Equal.trans(Nt.Res,
            Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(wg)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
            Nt.Res.goto(Nt.Fun.find(fs, g), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
            Nt.Ins.run(p, body_g, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
            Equal.cong(Maybe<&2, Nt.Fn>, Nt.Res, z => Nt.Res.goto(Nt.Fun.named(fs, z), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
              Nt.Wd.fn(wg), Some{g}, efn),
            Equal.trans(Nt.Res,
              Nt.Res.goto(Nt.Fun.find(fs, g), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
              Nt.Res.goto.if(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), body_g, b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
              Nt.Ins.run(p, body_g, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
              Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
                Nt.Fun.find(fs, g), Some{Nt.Fun{f0, ar, body_g}}, hfind),
              Equal.cong(Bool, Nt.Res, k => Nt.Res.goto.if(k, body_g, b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)),
                Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), True{}, ear_eq))))),
    go_callee(k1)(m1)(kc_g)(henv1)(hdat1)(hd_sp_g)(hvi_g2)(hws_top)(htop_g2)(hiw_g2)(hb_g2)(hsi_1)(at_1))

def exec.goto.arity(ok: Bool, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body_g: Nt.Ins,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  eok: {Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)) == ok : Bool},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), g) == Some{Nt.Fun{f0, ar, body_g}} : Maybe<&2, Nt.Fun>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Ss.Program.funs(c_src), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+at_g: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_g: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Li.Le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_g, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(g, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_g, 1), kc_g) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_g, 1),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_g, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_g, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} +ef:
      +fs = Ss.Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.from_nat(Nat.double(top))
      +t = List.length(&2, Nt.Wd, vs)
      +sp0 = List.length(&2, Fr.Saved, rest_cs)
      with.prog_body(fs, ds, top, n, m, g, f0, ar, body_g,
        ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, fs), 1n+p, n, top, two, bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most),
        lookup.prog_env(c_src, ds, top, ps, ls, m, g, f0, ar, body_g, henv, hfind),
        +at_g => +hpl_g => +hlt_ar => _ => _ => _ => +hfat_g => _ =>
          +at_b = any_takes.prog_env(c_src, ds, top, ps, ls, m, List.length(&2, Nt.Exp, es), henv, hany)
          +hlt_es = K.p2.fst({Nat.is_lt(List.length(&2, Nt.Exp, es), Nt.Fun.limit()) == True{} : Bool}, Li.Le(List.length(&2, Nt.Exp, es), top), at_b)
          +hle_es = K.p2.snd({Nat.is_lt(List.length(&2, Nt.Exp, es), Nt.Fun.limit()) == True{} : Bool}, Li.Le(List.length(&2, Nt.Exp, es), top), at_b)
          +evp = Is.exps.runs.eval(es, vs, ws, gs_r, pg, ws_args, evws)
          +elen_ws = K.p2.fst({List.length(&2, Nt.Wd, ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +hev = K.p2.snd({List.length(&2, Nt.Wd, ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +hlen_ws : Li.Le(List.length(&2, Nt.Wd, ws_args), top) = (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws_args), List.length(&2, Nt.Exp, es), elen_ws) : Li.Le(_, top); hle_es)
          +hlim_ws : Li.Le(List.length(&2, Nt.Wd, ws_args), 32768n) =
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws_args), List.length(&2, Nt.Exp, es), elen_ws) : Li.Le(_, 32768n);
             Li.le([List.length(&2, Nt.Exp, es)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (K.lt.le(List.length(&2, Nt.Exp, es), 32768n, hlt_es), Unit{}), {==}))
          +hne_es : {Nat.is_eq(ar, List.length(&2, Nt.Exp, es)) == False{} : Bool} = (%elen_ws : {Nat.is_eq(ar, _) == False{} : Bool}; ef)
          +hne_u = u32.ne.of_nat_ne(ar, List.length(&2, Nt.Exp, es), hlt_ar, hlt_es, hne_es)
          +b1 = Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es))
          +et : {Nt.Ins.run(1n+p, Nt.Ins.goto{e, es}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == Nt.Res.trap{} : Nt.Res} =
            Equal.trans(Nt.Res,
              Nt.Ins.run(1n+p, Nt.Ins.goto{e, es}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
              Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
              Nt.Res.trap{},
              Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, xs0), b => Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)))),
                Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
              Equal.trans(Nt.Res,
                Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
                Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(wg)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
                Nt.Res.trap{},
                Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
                  Nt.Exp.run(e, vs, ws, gs_r, pg), Some{wg}, eve),
                Equal.trans(Nt.Res,
                  Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(wg)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
                  Nt.Res.goto(Nt.Fun.find(fs, g), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
                  Nt.Res.trap{},
                  Equal.cong(Maybe<&2, Nt.Fn>, Nt.Res, z => Nt.Res.goto(Nt.Fun.named(fs, z), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
                    Nt.Wd.fn(wg), Some{g}, efn),
                  Equal.trans(Nt.Res,
                    Nt.Res.goto(Nt.Fun.find(fs, g), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
                    Nt.Res.goto.if(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), body_g, b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
                    Nt.Res.trap{},
                    Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
                      Nt.Fun.find(fs, g), Some{Nt.Fun{f0, ar, body_g}}, hfind),
                    Equal.cong(Bool, Nt.Res, k => Nt.Res.goto.if(k, body_g, b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
                      Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), False{}, ef)))))
          out.trap(b1, InsBound(1n+p, Nt.Ins.goto{e, es}, fs), 1n+p, n, top, two, bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
            K.le.add(b1, FnBound(p, fs)), et,
            Is.goto.put.wrong5(es, ws_args, n, top, two, ws, gs_r, pg, vs, Nil{}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
              e, wg, at_g, U32.from_nat(List.length(&2, Nt.Exp, es)), U32.from_nat(ar), t, r, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
              prog_env.top1(c_src, ds, top, ps, ls, m, henv), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hd_sp.to_hsp(d, sp0, hd_sp),
              prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
              hve, hves, eve, hev, +lo => +hi => hre => wd.fn.elo(wg, n, g, at_g, efn, hpl_g, lo, hi, hre),
              hfat_g, hne_u, hiw, hsi, Unit{}, hb, at)))
    case True{} +et:
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.from_nat(Nat.double(top))
      +t = List.length(&2, Nt.Wd, vs)
      +sp0 = List.length(&2, Fr.Saved, rest_cs)
      +ear = K.eq.nat(ar, List.length(&2, Nt.Wd, ws_args), et)
      with.prog_body(Ss.Program.funs(c_src), ds, top, n, m, g, f0, ar, body_g,
        ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Ss.Program.funs(c_src)), 1n+p, n, top, two, bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most),
        lookup.prog_env(c_src, ds, top, ps, ls, m, g, f0, ar, body_g, henv, hfind),
        +at_g => +hpl_g => +hlt_ar => +hvi_g => +htop_g => +hiw_g => +hfat_g => +hb_g =>
          +hd_g14 = fn.depth.le14(g, ds)
          +hd_sp_g : Li.Le(Nat.add(Nt.Fn.depth(g, ds), 1n+sp0), 15n) =
            Li.le([Nt.Fn.depth(g, ds), d, sp0],
              [Li.Two{Li.E.v{0n}, Li.E.k{14n}}, Li.Two{Li.E.k{14n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_g14, (hd14, (hd_sp, Unit{}))), {==})
          +evp = Is.exps.runs.eval(es, vs, ws, gs_r, pg, ws_args, evws)
          +elen_ws = K.p2.fst({List.length(&2, Nt.Wd, ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +hev = K.p2.snd({List.length(&2, Nt.Wd, ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +ear_es = Equal.trans(Nat, ar, List.length(&2, Nt.Wd, ws_args), List.length(&2, Nt.Exp, es), ear, elen_ws)
          +har_top : Li.Le(ar, top) = K.le.trans(ar, Ex.Out.top(Cd.Ins.code(body_g, ar, Cd.Out{0, ar, Nil{}})), top, Is.out.top.ins_code.ge(body_g, ar, Cd.Out{0, ar, Nil{}}), htop_g)
          +hlen_ws : Li.Le(List.length(&2, Nt.Wd, ws_args), top) = (%ear : Li.Le(_, top); har_top)
          +hlim_ws : Li.Le(List.length(&2, Nt.Wd, ws_args), 32768n) =
            (%ear : Li.Le(_, 32768n); Li.le([ar], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (K.lt.le(ar, 32768n, hlt_ar), Unit{}), {==}))
          +hfat_es : F.At(m, 3, at_g, U32.from_nat(List.length(&2, Nt.Exp, es))) = (%ear_es : F.At(m, 3, at_g, U32.from_nat(_)); hfat_g)
          +jo = Is.goto.put.ok5(es, ws_args, n, top, two, ws, gs_r, pg, vs, Nil{}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
            e, wg, at_g, U32.from_nat(List.length(&2, Nt.Exp, es)), t, r, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hd_sp.to_hsp(d, sp0, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hves, eve, hev, +lo => +hi => hre => wd.fn.elo(wg, n, g, at_g, efn, hpl_g, lo, hi, hre),
            hfat_es, hiw, hsi, Unit{}, hb, at)
          exec.goto.run(p, e, es, ws_args, wg, g, f0, ar, body_g, at_g, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, gs, xs, qs, most,
            evws, eve, efn, hfind, et, ear, hvi_g, htop_g, hiw_g, hb_g, hd_sp_g, henv, hdat, jo, go_callee(at_g)))

def exec.goto.find(mf: Maybe<&2, Nt.Fun>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emf: {Nt.Fun.find(Ss.Program.funs(c_src), g) == mf : Maybe<&2, Nt.Fun>},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Ss.Program.funs(c_src), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+body_g: Nt.Ins -> @+at_g: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_g: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Li.Le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_g, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(g, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_g, 1), kc_g) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_g, 1),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_g, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_g, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mf emf:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.goto{e, es}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(1n+p, Nt.Ins.goto{e, es}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, xs0), b => Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
          Equal.trans(Nt.Res,
            Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
            Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(wg)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
              Nt.Exp.run(e, vs, ws, gs_r, pg), Some{wg}, eve),
            Equal.trans(Nt.Res,
              Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(wg)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
              Nt.Res.goto(Nt.Fun.find(fs, g), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
              Nt.Res.wrong{},
              Equal.cong(Maybe<&2, Nt.Fn>, Nt.Res, z => Nt.Res.goto(Nt.Fun.named(fs, z), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
                Nt.Wd.fn(wg), Some{g}, efn),
              Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
                Nt.Fun.find(fs, g), None{}, enone)))))
    case Some{Nt.Fun{+f0, +ar, +body_g}} hfind:
      exec.goto.arity(Nat.is_eq(ar, List.length(&2, Nt.Wd, ws_args)), p, e, es, r, ws_args, wg, g, f0, ar, body_g, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
        {==}, evws, eve, efn, hfind, henv, hvs_top, htop_o, hd_sp, hve, hves, hany, hd14, hiw, hdat, hsi, hb, at, go_callee(body_g))

def exec.goto.fn(mg: Maybe<&2, Nt.Fn>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emg: {Nt.Wd.fn(wg) == mg : Maybe<&2, Nt.Fn>},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Ss.Program.funs(c_src), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+g: Nt.Fn -> @+body_g: Nt.Ins -> @+at_g: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_g: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Li.Le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_g, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(g, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_g, 1), kc_g) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_g, 1),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_g, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_g, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mg emg:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.goto{e, es}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(1n+p, Nt.Ins.goto{e, es}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, xs0), b => Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
          Equal.trans(Nt.Res,
            Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
            Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(wg)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
              Nt.Exp.run(e, vs, ws, gs_r, pg), Some{wg}, eve),
            Equal.cong(Maybe<&2, Nt.Fn>, Nt.Res, z => Nt.Res.goto(Nt.Fun.named(fs, z), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)),
              Nt.Wd.fn(wg), None{}, enone))))
    case Some{+g} efn:
      exec.goto.find(Nt.Fun.find(Ss.Program.funs(c_src), g), p, e, es, r, ws_args, wg, g, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
        {==}, evws, eve, efn, henv, hvs_top, htop_o, hd_sp, hve, hves, hany, hd14, hiw, hdat, hsi, hb, at, go_callee(g))

def exec.goto.of(mws: Maybe<&2, List<&2, Nt.Wd>>, me: Maybe<&2, Nt.Wd>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  eme: {Nt.Exp.run(e, vs, ws, gs_r, pg) == me : Maybe<&2, Nt.Wd>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hve: {Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hves: {Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Ss.Program.funs(c_src), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+ws_args: List<&2, Nt.Wd> -> @+g: Nt.Fn -> @+body_g: Nt.Ins -> @+at_g: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_g: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))) ->
    Li.Le(Nat.add(Nt.Fn.depth(g, ds), 1n+List.length(&2, Fr.Saved, rest_cs)), 15n) ->
    {Nt.Ins.is_valid(body_g, List.length(&2, Nt.Wd, ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(g, ds)) == True{} : Bool} ->
    Li.Le(List.length(&2, Nt.Wd, ws_args), top) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(body_g, List.length(&2, Nt.Wd, ws_args), Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}})), Re.Nums{ps, Lk.Labels.trie(ls)}, m1, U32.add(at_g, 1), kc_g) ->
    Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_g, 1),
      U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, Bool.not(bank))),
      U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_g, Ss.Program.funs(c_src)), p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_g, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mws me emws eme:
    case None{} _ enone _:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.goto{e, es}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, xs0), b => Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)))),
          Nt.Exp.runs(es, vs, ws, gs_r, pg), None{}, enone))
    case Some{+ws_args} None{} evws enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.goto{e, es}, fs), 1n+p, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.trans(Nt.Res,
          Nt.Ins.run(1n+p, Nt.Ins.goto{e, es}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs),
          Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, xs0), b => Nt.Ins.run(p, b, xs0, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, ws_args), b => Nt.Ins.run(p, b, ws_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs))),
            Nt.Exp.run(e, vs, ws, gs_r, pg), None{}, enone)))
    case Some{+ws_args} Some{+wg} evws eve:
      exec.goto.fn(Nt.Wd.fn(wg), p, e, es, r, ws_args, wg, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
        {==}, evws, eve, henv, hvs_top, htop_o, hd_sp, hve, hves, hany, hd14, hiw, hdat, hsi, hb, at, go_callee(ws_args))

# Section 4: Full Instruction Simulation (`exec.ins`)
# ---------------------------------------------------

def zero.succ(-G: Type, +p: Nat, e: {0n == 1n+p : Nat}) -> G:
  K.ft(G, Equal.cong(Nat, Bool, n => Nat.is_eq(0n, n), 0n, 1n+p, e))

def exec.ins(+nf: Nat, c: Nt.Ins, +r: Cd.Out,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  +hmost: {U32.is_lt(most, 65536) == True{} : Bool},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hdat: F.At(m, 3, U32.add(pc_call, 3), U32.from_nat(List.length(&2, Nt.Wd, vs_caller))),
  +hvc_top: Li.Le(1n+List.length(&2, Nt.Wd, vs_caller), top),
  +hd_sp: Li.Le(Nat.add(d, 1n+List.length(&2, Fr.Saved, rest_cs)), 15n),
  +hvi: {Nt.Ins.is_valid(c, List.length(&2, Nt.Wd, vs), Ss.Program.funs(c_src), ds, d) == True{} : Bool},
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(c, List.length(&2, Nt.Wd, vs), r)), top),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(c, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}),
  +hsi: Ss.StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(c, List.length(&2, Nt.Wd, vs), r)), Re.Nums{ps, Lk.Labels.trie(ls)}, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)) ->
  ExecOut(InsBound(nf, c, Ss.Program.funs(c_src)), nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, c, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match nf:
    case 0n:
      match c hvi htop_o hiw hb:
        case Nt.Ins.let{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.let.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 0n, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hvs_top, htop0, hiw0, hsi, hb0, at,
            +w => +k1 => +m1 => +pc1 => +kc1 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi1 => at1 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.if{+o, +x, +y, +h_ins, +m_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Ins.is_valid(h_ins, t, fs, ds, d), Nt.Ins.is_valid(m_ins, t, fs, ds, d), hvi0)
          +hvm = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Ins.is_valid(h_ins, t, fs, ds, d), Nt.Ins.is_valid(m_ins, t, fs, ds, d), hvi0)
          +v2 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t), Nt.Ins.is_valid(h_ins, t, fs, ds, d), v1)
          +hvh = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t), Nt.Ins.is_valid(h_ins, t, fs, ds, d), v1)
          +v3 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(y, t), v2)
          +hvy = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(y, t), v2)
          +hvo = K.and.l(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, t), v3)
          +hvx = K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, t), v3)
          exec.if.of(Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg), 0n, o, x, y, h_ins, m_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hvo, hvx, hvy, hiw0, hsi, hb0, at,
            +k1 => +m1 => +pc1 => +kc1 => +s3 => +hth => +hiwh => hbh => hsi1 => at1 =>
              exec.ins(0n, h_ins, Cd.Ins.code(m_ins, t, r), c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvh, hvs_top, hth, hiwh, hsi1, hbh, at1),
            +k1 => +m1 => +pc1 => +kc1 => +s3 => +htm => +hiwm => hbm => hsi1 => at1 =>
              exec.ins(0n, m_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvm, hvs_top, htm, hiwm, hsi1, hbm, at1))
        case Nt.Ins.cell{+ct, +es, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +hves = K.and.l(Nt.Exp.all_valid(es, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.all_valid(es, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.cell.of(Nt.Exp.runs(es, vs, ws, gs_r, pg), 0n, ct, es, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hves, hiw0, hsi, hb0, at,
            +w => +ws2 => +gs_r2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi1 => at1 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r2, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.store{+a, +i, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hva = K.and.l(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(e, t), v1)
          +hve = K.and.r(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(e, t), v1)
          exec.store.of(Nt.Exp.run(a, vs, ws, gs_r, pg), 0n, a, i, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hve, hiw0, hsi, hb0, at,
            +ws2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => +htd => +hiwd => hbd => hsi1 => at1 =>
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.set{+i, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hi8 = K.lt.le(i, 8n, K.and.l(Nat.is_lt(i, 8n), Nt.Exp.is_valid(e, t), v1))
          +hve = K.and.r(Nat.is_lt(i, 8n), Nt.Exp.is_valid(e, t), v1)
          exec.set.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 0n, i, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hi8, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +gs_r2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => +htd => +hiwd => hbd => hsi1 => at1 =>
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r2, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.put{+a, +x, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +v2 = K.and.l(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(e, t), v1)
          +hve = K.and.r(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(e, t), v1)
          +hva = K.and.l(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(x, t), v2)
          +hvx = K.and.r(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(x, t), v2)
          exec.put.of(0n, a, x, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            wd.place.split(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)),
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hvx, hve, hiw0, hsi, hb0, at,
            +ws2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => +htd => +hiwd => hbd => hsi1 => at1 =>
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.grow{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.grow.of(0n, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            res.num.split(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, k), w => s2 => Nt.Ins.run(0n, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            hmost, hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => +ws2 => +pg2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi1 => at1 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg2,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs1, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_get{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.flat_get.of(0n, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            flat.get.split(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)),
            hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => +k1 => +m1 => +pc1 => +kc1 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi1 => at1 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_set{+a, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hva = K.and.l(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(e, t), v1)
          +hve = K.and.r(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(e, t), v1)
          exec.flat_set.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 0n, a, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hve, hiw0, hsi, hb0, at,
            +ws2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => +htd => +hiwd => hbd => hsi1 => at1 =>
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_grow{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.flat_grow.of(0n, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            res.num.split(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, k), w => s2 => Nt.Ins.run(0n, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            hmost, hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => +ws2 => +pg2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi1 => at1 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg2,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs1, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.ret{+e} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          exec.ret.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 0n, e, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hvs_top, htop0, hvc_top, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hvi0, hdat, hiw0, hsi, hb0, at)
        case Nt.Ins.trap{} _ _ _ hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          exec.trap(0n, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp), hsi, hb0, at)
        case Nt.Ins.call{+u, +es, +d_ins} _ _ _ _:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +two = U32.from_nat(Nat.double(top))
          out.more.at(InsBound(0n, Nt.Ins.call{u, es, d_ins}, fs), 0n, n, top, two, bank_caller, pc_call,
            Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, 0n, m, m, pc,
            U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
            U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
            U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), gs, xs, qs, most, {==}, {==}, at)
        case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +two = U32.from_nat(Nat.double(top))
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t) && Nt.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t) && Nt.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +v2 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t) && Nt.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), v1)
          +hcv = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t) && Nt.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), v1)
          +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), hcv)
          +v3 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t), Nt.Exp.all_valid(es, t), v2)
          +hves = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t), Nt.Exp.all_valid(es, t), v2)
          +v4 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t), Nt.Exp.is_valid(a, t), v3)
          +hva = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t), Nt.Exp.is_valid(a, t), v3)
          +v5 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(y, t), v4)
          +hvy = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(y, t), v4)
          +hvo = K.and.l(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, t), v5)
          +hvx = K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, t), v5)
          exec.fix.of(Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg), 0n, o, x, y, a, u, es, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
            {==}, {==}, henv, hvs_top, htop0, hvc_top, hd_sp, hvo, hvx, hvy, hva, hves, hd_lt, hiw0, hdat, hsi, hb0, at,
            +wa => +k_all => +m_d => +pc_d => +kc_d => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi_d => at_d =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), 1n+t, Ct.snoc.len(vs, wa)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k_all, cfg, most), m_d, pc_d, kc_d, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m_d, s3, henv), dat.same3(m, m_d, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi_d, hbd, at_d),
            +p0 => eq => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ =>
              zero.succ(ExecOut(InsBound(1n+p0, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+p0, n, top, two, bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most), p0, eq))
        case Nt.Ins.jump{+f, +es} _ _ _ _:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +two = U32.from_nat(Nat.double(top))
          out.more.at(InsBound(0n, Nt.Ins.jump{f, es}, fs), 0n, n, top, two, bank_caller, pc_call,
            Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, 0n, m, m, pc,
            U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
            U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
            U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), gs, xs, qs, most, {==}, {==}, at)
        case Nt.Ins.goto{+e, +es} _ _ _ _:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +two = U32.from_nat(Nat.double(top))
          out.more.at(InsBound(0n, Nt.Ins.goto{e, es}, fs), 0n, n, top, two, bank_caller, pc_call,
            Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, 0n, m, m, pc,
            U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
            U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
            U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), gs, xs, qs, most, {==}, {==}, at)
    case 1n+p:
      match c hvi htop_o hiw hb:
        case Nt.Ins.let{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.let.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 1n+p, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hvs_top, htop0, hiw0, hsi, hb0, at,
            +w => +k1 => +m1 => +pc1 => +kc1 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi1 => at1 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.if{+o, +x, +y, +h_ins, +m_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Ins.is_valid(h_ins, t, fs, ds, d), Nt.Ins.is_valid(m_ins, t, fs, ds, d), hvi0)
          +hvm = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Ins.is_valid(h_ins, t, fs, ds, d), Nt.Ins.is_valid(m_ins, t, fs, ds, d), hvi0)
          +v2 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t), Nt.Ins.is_valid(h_ins, t, fs, ds, d), v1)
          +hvh = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t), Nt.Ins.is_valid(h_ins, t, fs, ds, d), v1)
          +v3 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(y, t), v2)
          +hvy = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(y, t), v2)
          +hvo = K.and.l(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, t), v3)
          +hvx = K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, t), v3)
          exec.if.of(Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg), 1n+p, o, x, y, h_ins, m_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hvo, hvx, hvy, hiw0, hsi, hb0, at,
            +k1 => +m1 => +pc1 => +kc1 => +s3 => +hth => +hiwh => hbh => hsi1 => at1 =>
              exec.ins(1n+p, h_ins, Cd.Ins.code(m_ins, t, r), c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvh, hvs_top, hth, hiwh, hsi1, hbh, at1),
            +k1 => +m1 => +pc1 => +kc1 => +s3 => +htm => +hiwm => hbm => hsi1 => at1 =>
              exec.ins(1n+p, m_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvm, hvs_top, htm, hiwm, hsi1, hbm, at1))
        case Nt.Ins.cell{+ct, +es, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +hves = K.and.l(Nt.Exp.all_valid(es, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.all_valid(es, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.cell.of(Nt.Exp.runs(es, vs, ws, gs_r, pg), 1n+p, ct, es, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hves, hiw0, hsi, hb0, at,
            +w => +ws2 => +gs_r2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi1 => at1 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r2, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.store{+a, +i, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hva = K.and.l(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(e, t), v1)
          +hve = K.and.r(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(e, t), v1)
          exec.store.of(Nt.Exp.run(a, vs, ws, gs_r, pg), 1n+p, a, i, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hve, hiw0, hsi, hb0, at,
            +ws2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => +htd => +hiwd => hbd => hsi1 => at1 =>
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.set{+i, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hi8 = K.lt.le(i, 8n, K.and.l(Nat.is_lt(i, 8n), Nt.Exp.is_valid(e, t), v1))
          +hve = K.and.r(Nat.is_lt(i, 8n), Nt.Exp.is_valid(e, t), v1)
          exec.set.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 1n+p, i, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hi8, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +gs_r2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => +htd => +hiwd => hbd => hsi1 => at1 =>
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r2, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.put{+a, +x, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +v2 = K.and.l(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(e, t), v1)
          +hve = K.and.r(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(e, t), v1)
          +hva = K.and.l(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(x, t), v2)
          +hvx = K.and.r(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(x, t), v2)
          exec.put.of(1n+p, a, x, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            wd.place.split(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)),
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hvx, hve, hiw0, hsi, hb0, at,
            +ws2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => +htd => +hiwd => hbd => hsi1 => at1 =>
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.grow{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.grow.of(1n+p, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            res.num.split(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, k), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            hmost, hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => +ws2 => +pg2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi1 => at1 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg2,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs1, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_get{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.flat_get.of(1n+p, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            flat.get.split(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)),
            hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => +k1 => +m1 => +pc1 => +kc1 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi1 => at1 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_set{+a, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(a, t) && Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, t, fs, ds, d), hvi0)
          +hva = K.and.l(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(e, t), v1)
          +hve = K.and.r(Nt.Exp.is_valid(a, t), Nt.Exp.is_valid(e, t), v1)
          exec.flat_set.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 1n+p, a, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hve, hiw0, hsi, hb0, at,
            +ws2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => +htd => +hiwd => hbd => hsi1 => at1 =>
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_grow{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.flat_grow.of(1n+p, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            res.num.split(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, k), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            hmost, hvs_top, htop0, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => +ws2 => +pg2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi1 => at1 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg2,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs1, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.ret{+e} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          exec.ret.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 1n+p, e, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hvs_top, htop0, hvc_top, hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hvi0, hdat, hiw0, hsi, hb0, at)
        case Nt.Ins.trap{} _ _ _ hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          exec.trap(1n+p, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), hd_sp.to_hsp(d, List.length(&2, Fr.Saved, rest_cs), hd_sp), hsi, hb0, at)
        case Nt.Ins.call{+u, +es, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hves = K.and.l(Nt.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), v1)
          +hcv = K.and.r(Nt.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), v1)
          +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), hcv)
          exec.call.of(Nt.Exp.runs(es, vs, ws, gs_r, pg), p, u, es, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
            {==}, henv, hvs_top, htop0, hd_sp, hves, hd_lt, hiw0, hsi, hb0, at,
            +ws_args => +body_f => +at_f => +pc_c => +k1 => +m1 => +kc_f => +henv1 => +hdat_c => +hvs1 => +hd_sp_f => +hvi_f => +hws_top => +htop_f => +hiw_f => hb_f => hsi_1 => at_1 =>
              exec.ins(p, body_f, Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}}, c_src, ds, top, ps, ls, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, False{}, bank, pc_c, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1), kc_f, gs, xs, qs, most, Nt.Fn.depth(Nt.Fn.rt{u}, ds), hmost, henv1, hdat_c, hvs1, hd_sp_f, hvi_f, hws_top, htop_f, hiw_f, hsi_1, hb_f, at_1),
            +w_out => +ws2 => +gs_r2 => +pg2 => +k1 => +k2 => +m2 => +pc_c => +kc_a => +gs2 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi2 => at2 =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, Ct.snoc.len(vs, w_out)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r2, pg2,
                Md.Steps(k2, Md.Steps(k1, cfg, most), most), m2, U32.add(pc_c, 4), kc_a, gs2, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m2, s3, henv), dat.same3(m, m2, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi2, hbd, at2))
        case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
          +two = U32.from_nat(Nat.double(top))
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t) && Nt.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t) && Nt.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +v2 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t) && Nt.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), v1)
          +hcv = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t) && Nt.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), v1)
          +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), hcv)
          +v3 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t), Nt.Exp.all_valid(es, t), v2)
          +hves = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t) && Nt.Exp.is_valid(a, t), Nt.Exp.all_valid(es, t), v2)
          +v4 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t), Nt.Exp.is_valid(a, t), v3)
          +hva = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t) && Nt.Exp.is_valid(y, t), Nt.Exp.is_valid(a, t), v3)
          +v5 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(y, t), v4)
          +hvy = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, t), Nt.Exp.is_valid(y, t), v4)
          +hvo = K.and.l(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, t), v5)
          +hvx = K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, t), v5)
          exec.fix.of(Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg), 1n+p, o, x, y, a, u, es, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
            {==}, {==}, henv, hvs_top, htop0, hvc_top, hd_sp, hvo, hvx, hvy, hva, hves, hd_lt, hiw0, hdat, hsi, hb0, at,
            +wa => +k_all => +m_d => +pc_d => +kc_d => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi_d => at_d =>
              +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), fs, ds, d) == True{} : Bool} =
                (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, wa)), 1n+t, Ct.snoc.len(vs, wa)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k_all, cfg, most), m_d, pc_d, kc_d, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m_d, s3, henv), dat.same3(m, m_d, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi_d, hbd, at_d),
            +p0 => eq => +k_t => +m_t => +pc_t => +kc_t => +hk_t => +s3_t => +ef_st => +henv_t => +ht_m0 => +hiw_m0 => hdat_t => hsi_t => hb_t => at_t =>
              +ep = K.succ.inj(p, p0, eq)
              %ep : ExecOut(InsBound(1n+_, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+_, n, top, two, bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)
              exec.fix.false.exps(Nt.Exp.runs(es, vs, ws, gs_r, pg), p, o, x, y, a, u, es, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, k_t, m, m_t, pc_t, kc_t, gs, xs, qs, most, d,
                {==}, hk_t, s3_t, ef_st, henv_t, hvs_top, hvc_top, hd_sp, hves, hd_lt, ht_m0, hiw_m0, hdat_t, hsi_t, hb_t, at_t,
                +ws_args => +body_f => +at_f => +pc_c => +k1 => +m1 => +kc_f => +henv1 => +hdat_c => +hvs1 => +hd_sp_f => +hvi_f => +hws_top => +htop_f => +hiw_f => hb_f => hsi_1 => at_1 =>
                  exec.ins(p, body_f, Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}}, c_src, ds, top, ps, ls, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, False{}, bank, pc_c, ws, gs_r, pg,
                    Md.Steps(k1, Md.Steps(k_t, cfg, most), most), m1, U32.add(at_f, 1), kc_f, gs, xs, qs, most, Nt.Fn.depth(Nt.Fn.rt{u}, ds), hmost, henv1, hdat_c, hvs1, hd_sp_f, hvi_f, hws_top, htop_f, hiw_f, hsi_1, hb_f, at_1),
                +w_out => +ws2 => +gs_r2 => +pg2 => +k1 => +k2 => +k3 => +m3 => +pc3 => +kc3 => +gs2 => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi3 => at3 =>
                  +hvd2 : {Nt.Ins.is_valid(d_ins, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), fs, ds, d) == True{} : Bool} =
                    (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w_out)), 1n+t, Ct.snoc.len(vs, w_out)) : {Nt.Ins.is_valid(d_ins, _, fs, ds, d) == True{} : Bool}; hvd)
                  exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r2, pg2,
                    Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, Md.Steps(k_t, cfg, most), most), most), most), m3, pc3, kc3, gs2, xs, qs, most, d, hmost,
                    Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m3, s3, henv), dat.same3(m, m3, pc_call, vs_caller, s3, hdat),
                    hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi3, hbd, at3)))
        case Nt.Ins.jump{+f, +es} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), hvi0)
          +hd_le = K.and.r(Nt.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), hvi0)
          +hves = K.and.l(Nt.Exp.all_valid(es, t), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), v1)
          exec.jump.of(Nt.Exp.runs(es, vs, ws, gs_r, pg), p, f, es, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
            {==}, henv, hvs_top, htop0, hd_sp, hves, hd_le, hiw0, hdat, hsi, hb0, at,
            +ws_args => +body_f => +at_f => +k1 => +m1 => +kc_f => +henv1 => +hdat1 => +hd_sp_f => +hvi_f => +hws_top => +htop_f => +hiw_f => hb_f => hsi_1 => at_1 =>
              exec.ins(p, body_f, Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}}, c_src, ds, top, ps, ls, ws_args, vs_caller, rest_cs, Bool.not(bank), bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1), kc_f, gs, xs, qs, most, Nt.Fn.depth(f, ds), hmost, henv1, hdat1, hvc_top, hd_sp_f, hvi_f, hws_top, htop_f, hiw_f, hsi_1, hb_f, at_1))
        case Nt.Ins.goto{+e, +es} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +t = List.length(&2, Nt.Wd, vs)
          +v1 = K.and.l(Nt.Exp.is_valid(e, t) && Nt.Exp.all_valid(es, t) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), hvi0)
          +hd14 = K.and.r(Nt.Exp.is_valid(e, t) && Nt.Exp.all_valid(es, t) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), hvi0)
          +v2 = K.and.l(Nt.Exp.is_valid(e, t) && Nt.Exp.all_valid(es, t), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), v1)
          +hany = K.and.r(Nt.Exp.is_valid(e, t) && Nt.Exp.all_valid(es, t), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), v1)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Exp.all_valid(es, t), v2)
          +hves = K.and.r(Nt.Exp.is_valid(e, t), Nt.Exp.all_valid(es, t), v2)
          exec.goto.of(Nt.Exp.runs(es, vs, ws, gs_r, pg), Nt.Exp.run(e, vs, ws, gs_r, pg), p, e, es, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
            {==}, {==}, henv, hvs_top, htop0, hd_sp, hve, hves, hany, hd14, hiw0, hdat, hsi, hb0, at,
            +ws_args => +g => +body_g => +at_g => +k1 => +m1 => +kc_g => +henv1 => +hdat1 => +hd_sp_g => +hvi_g => +hws_top => +htop_g => +hiw_g => hb_g => hsi_1 => at_1 =>
              exec.ins(p, body_g, Cd.Out{0, List.length(&2, Nt.Wd, ws_args), Nil{}}, c_src, ds, top, ps, ls, ws_args, vs_caller, rest_cs, Bool.not(bank), bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, U32.add(at_g, 1), kc_g, gs, xs, qs, most, Nt.Fn.depth(g, ds), hmost, henv1, hdat1, hvc_top, hd_sp_g, hvi_g, hws_top, htop_g, hiw_g, hsi_1, hb_g, at_1))

# Section 5: Top-Level Entry Point (`exec.fn` matching `Ss.ExecFn`)
# -----------------------------------------------------------------

def exec.fn(+c_src: Rp.Source, +nf: Nat) -> Ss.ExecFn(c_src, nf, FnBound(nf, Ss.Program.funs(c_src))):
  +ds => +top => +ps => +ls => +u => +at_f => +body =>
  +vs_args => +vs_caller => +bank => +pc_call =>
  +ws => +gs_r => +pg =>
  +cfg => +m => +gs => +xs => +qs => +most =>
  +hmost => +henv => +hpl => +hfind => +hdat => +hvc_top => +hsi0 => hat0 =>
    +fs = Ss.Program.funs(c_src)
    +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
    +ar = List.length(&2, Nt.Wd, vs_args)
    +etwo = Is.two.eq(top, prog_env.fits24(c_src, ds, top, ps, ls, m, henv))
    +hsi : Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs_args, [Fr.Saved{pc_call, bank, vs_caller}], False{}, m, most) =
      (%etwo : Ss.StateInv(n, top, _, ws, gs_r, pg, U32.to_nat(most), vs_args, [Fr.Saved{pc_call, bank, vs_caller}], False{}, m, most); hsi0)
    hat : Aw.At(cfg, m, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) =
      (%etwo : Aw.At(cfg, m, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, _, 4294967295, gs, xs, qs); hat0)
    with.prog_body(fs, ds, top, n, m, Nt.Fn.rt{u}, Nt.Fn.rt{u}, ar, body,
      Ss.CallOut(FnBound(nf, fs), nf, n, top, U32.mul(2, U32.from_nat(top)), bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most),
      lookup.prog_env(c_src, ds, top, ps, ls, m, Nt.Fn.rt{u}, Nt.Fn.rt{u}, ar, body, henv, hfind),
      +at_f2 => +hpl2 => _ => +hvi => +htop_f => +hiw_f => _ => +hb_f2 =>
        +eat = place.at.unique(n, Nt.Fn.rt{u}, at_f2, at_f, hpl2, hpl)
        +out_f = Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})
        +kc_f = U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(out_f))), 2n))
        +hb_f : Bl.Block(Ex.Out.xs(out_f), n, m, U32.add(at_f, 1), kc_f) =
          (%eat : Bl.Block(Ex.Out.xs(out_f), n, m, U32.add(_, 1), U32.add(U32.add(_, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(out_f))), 2n))); hb_f2)
        +hvs_top = K.le.trans(ar, Ex.Out.top(out_f), top, Is.out.top.ins_code.ge(body, ar, Cd.Out{0, ar, Nil{}}), htop_f)
        +hd_sp : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 1n), 15n) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds)], [Li.Two{Li.E.v{0n}, Li.E.k{14n}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{15n}, (fn.depth.le14(Nt.Fn.rt{u}, ds), Unit{}), {==})
        res = out.weaken(InsBound(nf, body, fs), FnBound(nf, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank, pc_call, body, vs_args, vs_caller, Nil{}, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
          fn.bound.find(nf, fs, Nt.Fn.rt{u}, Nt.Fn.rt{u}, ar, body, hfind),
          exec.ins(nf, body, Cd.Out{0, ar, Nil{}}, c_src, ds, top, ps, ls, vs_args, vs_caller, Nil{}, False{}, bank, pc_call, ws, gs_r, pg, cfg, m, U32.add(at_f, 1), kc_f, gs, xs, qs, most, Nt.Fn.depth(Nt.Fn.rt{u}, ds),
            hmost, henv, hdat, hvc_top, hd_sp, hvi, hvs_top, htop_f, hiw_f, hsi, hb_f, hat))
        %Equal.sym(U32, U32.mul(2, U32.from_nat(top)), U32.from_nat(Nat.double(top)), etwo) :
          Ss.CallOut(FnBound(nf, fs), nf, n, top, _, bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)
        res)
