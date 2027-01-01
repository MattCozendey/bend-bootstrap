import Base
import ./valid.bend as Va
import ../../../../Shared/proofs/max.bend as Mx
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../tuning.bend as Tune
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./step.bend as Sp
import ./contracts.bend as Ic
import ./buffers.bend as Bf
import ./rel.bend as Re
import ./alike.bend as Al
import ./frames.bend as Fr
import ./block.bend as Bl
import ./nums.bend as Ln
import ./host_step.bend as Hs
import ./exp.bend as Ex
import ./cells.bend as Ce
import ./grow.bend as Gw
import ./control.bend as Ct
import ./session.bend as Ss
import ./ins_step.bend as Is
import ./lead.bend as Ld
import ./layout.bend as Ly
import ../../../../Shared/proofs/nums.bend as Nu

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
      Nat.add(Nat.add(Ex.Exp.budget(e), Nu.n23()), InsBound.go(d, fn_b))
    case Nt.Ins.flat_get{e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 2n), InsBound.go(d, fn_b))
    case Nt.Ins.flat_set{a, e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), InsBound.go(d, fn_b))
    case Nt.Ins.flat_grow{e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(e), Nu.n23()), InsBound.go(d, fn_b))
    case Nt.Ins.call{_, es, d}:
      Nat.add(Nat.add(Ct.Exps.budget(es), 2n), Nat.add(fn_b, InsBound.go(d, fn_b)))
    case Nt.Ins.fix{_, x, y, a, _, es, d}:
      Nat.add(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)),
        Nat.add(Nat.max(Nat.add(Ex.Exp.budget(a), 2n), Nat.add(Nat.add(Ct.Exps.budget(es), 2n), Nat.add(fn_b, 4n))),
          InsBound.go(d, fn_b)))
    case Nt.Ins.jump{_, es}:
      Nat.add(Nat.add(Ct.Exps.budget(es), 2n), fn_b)
    case Nt.Ins.goto{e, es}:
      Nat.add(Nat.add(Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es)), 2n), fn_b)
    case Nt.Ins.ret{e}:
      Nat.add(Ex.Exp.budget(e), 2n)
    case Nt.Ins.trap{}:
      3n

def MaxFunBound.go(gs: List<&2, Nt.Fun>, +fn_b: Nat) -> Nat:
  match gs:
    case Nil{}: 0n
    case Con{Nt.Fun{_, _, body}, rest}: Nat.max(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b))

def FnBound(nf: Nat, +fs: List<&2, Nt.Fun>) -> Nat:
  match nf:
    case 0n: MaxFunBound.go(fs, 0n)
    case 1n+p: MaxFunBound.go(fs, FnBound(p, fs))

def FnBoundPrev(nf: Nat, +fs: List<&2, Nt.Fun>) -> Nat:
  match nf:
    case 0n: 0n
    case 1n+p: FnBound(p, fs)

def InsBound(+nf: Nat, c: Nt.Ins, +fs: List<&2, Nt.Fun>) -> Nat:
  InsBound.go(c, FnBoundPrev(nf, fs))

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
      Mx.max.l(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b))
    case False{} h0:
      K.le.trans(InsBound.go(body0, fn_b), MaxFunBound.go(rest, fn_b),
        Nat.max(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b)),
        rec(h0), Mx.max.r(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b)))

def max_fun_bound.find(gs: List<&2, Nt.Fun>, +f: Nt.Fn, +f0: Nt.Fn, +ar0: Nat, +body0: Nt.Ins, +fn_b: Nat,
  hfind: {Nt.Fun.find(gs, f) == Some{Nt.Fun{f0, ar0, body0}} : Maybe<&2, Nt.Fun>}) ->
  L.Le(InsBound.go(body0, fn_b), MaxFunBound.go(gs, fn_b)):
  match gs hfind:
    case Nil{} hf: K.none.some(Nt.Fun, L.Le(InsBound.go(body0, fn_b), 0n), Nt.Fun{f0, ar0, body0}, hf)
    case Con{Nt.Fun{+g, +ar, +body}, +rest} h0:
      fun.find.bound.if(Nt.Fn.is_eq(g, f), g, ar, body, rest, f, f0, ar0, body0, fn_b, h0,
        hr => max_fun_bound.find(rest, f, f0, ar0, body0, fn_b, hr))

def fn.bound.find(+nf: Nat, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +f0: Nt.Fn, +ar0: Nat, +body0: Nt.Ins,
  hfind: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f0, ar0, body0}} : Maybe<&2, Nt.Fun>}) ->
  L.Le(InsBound(nf, body0, fs), FnBound(nf, fs)):
  match nf:
    case 0n: max_fun_bound.find(fs, f, f0, ar0, body0, 0n, hfind)
    case 1n+p: max_fun_bound.find(fs, f, f0, ar0, body0, FnBound(p, fs), hfind)

def fn.depth.le14(f: Nt.Fn, +ds: List<&2, Nat>) -> Li.Le(Nt.Fn.depth(f, ds), 14n):
  match f:
    case Nt.Fn.rt{u}: Mx.min.r(Maybe.default(&2, Nat, List.get(&2, Nat, ds, u), 14n), 14n)
    case Nt.Fn.def{_, _, _}: {==}

def number.fn.eq(n: Re.Nums, +f: Nt.Fn, +at_f: U32, hpl: Re.Place.at(n, f, at_f)) ->
  {Re.Number(n, Cd.Word32.fn{f}) == at_f : U32}:
  match n hpl:
    case Re.Nums{+ps, _, +ms} h0:
      %Equal.sym(Maybe<&2, U32>, Pl.Places.get(ps, Lk.Fn.key(f), 5), Some{at_f}, h0) :
        {Maybe.default(&2, U32, _, 0) == at_f : U32}
      {==}

def place.at.unique(n: Re.Nums, +f: Nt.Fn, +a: U32, +b: U32,
  ha: Re.Place.at(n, f, a), hb: Re.Place.at(n, f, b)) -> {a == b : U32}:
  match n ha hb:
    case Re.Nums{+ps, _, +ms} ha0 hb0:
      K.some.inj(U32, a, b, K.sym_trans(Maybe<&2, U32>, Pl.Places.get(ps, Lk.Fn.key(f), 5), Some{a}, Some{b}, ha0, hb0))

def wd.fn.elo.hit(+n: Re.Nums, +f: Nt.Fn, +g: Nt.Fn, +at_g: U32, +lo: U32,
  h0: {Some{f} == Some{g} : Maybe<&2, Nt.Fn>},
  hpl: Re.Place.at(n, g, at_g), elo: {lo == Re.Number(n, Cd.Word32.fn{f}) : U32}) -> {lo == at_g : U32}:
  +ef = K.some.inj(Nt.Fn, f, g, h0)
  Equal.trans(U32, lo, Re.Number(n, Cd.Word32.fn{f}), at_g, elo,
    (%Equal.sym(Nt.Fn, f, g, ef) : {Re.Number(n, Cd.Word32.fn{_}) == at_g : U32}; number.fn.eq(n, g, at_g, hpl)))

def wd.fn.elo.hit_is(+n: Re.Nums, +w: Nt.Wd, +f: Nt.Fn, +g: Nt.Fn, +at_g: U32, +lo: U32, +hi: U32,
  h0: {Some{f} == Some{g} : Maybe<&2, Nt.Fn>},
  hpl: Re.Place.at(n, g, at_g),
  elo_eq: {Re.Lo(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.fn{f}) : U32},
  hre: Re.Whole(n, w, lo, hi)) -> {lo == at_g : U32}:
  match hre:
    case Tuple{_, Tuple{elo, _}}:
      wd.fn.elo.hit(n, f, g, at_g, lo, h0, hpl, Equal.trans(U32, lo, Re.Lo(n, Cd.Wd.ref(w)), Re.Number(n, Cd.Word32.fn{f}), elo, elo_eq))

def wd.fn.elo.hdr(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +g: Nt.Fn, +at_g: U32, +lo: U32, +hi: U32,
  h0: {Some{f} == Some{g} : Maybe<&2, Nt.Fn>}, hpl: Re.Place.at(n, g, at_g), hre: Re.Header(n, m, f, lo, hi)) -> {lo == at_g : U32}:
  match hre:
    case Tuple{_, Tuple{_, Tuple{elo, _}}}:
      wd.fn.elo.hit(n, f, g, at_g, lo, h0, hpl, elo)

def wd.fn.elo(w: Nt.Wd, +n: Re.Nums, +g: Nt.Fn, +at_g: U32,
  hfn: {Nt.Wd.fn(w) == Some{g} : Maybe<&2, Nt.Fn>},
  +hpl: Re.Place.at(n, g, at_g),
  +lo: U32, +hi: U32, hre: Re.Is(n, w, lo, hi)) -> {lo == at_g : U32}:
  Nv.wd.at.f(13n, Maybe<&2, Nt.Fn>, w, u => Nt.Wd.fn(u),
    Nv.wd.mask_f2(10n, 11n, Maybe<&2, Nt.Fn>, _ => None{}, u => Nt.Wd.fn(u)),
    u => r => {r == Some{g} : Maybe<&2, Nt.Fn>} -> Re.Is(n, u, lo, hi) -> {lo == at_g : U32},
    +u => Nv.wd.at.f2(10n, 11n, Maybe<&2, Nt.Fn>, u,
      Nv.wd.mask_f2(10n, 11n, Maybe<&2, Nt.Fn>, _ => None{}, x => Nt.Wd.fn(x)),
      _ => None{},
      x => r => {r == Some{g} : Maybe<&2, Nt.Fn>} -> Re.Is(n, x, lo, hi) -> {lo == at_g : U32},
      _ => hf => _ => K.none.some(Nt.Fn, {lo == at_g : U32}, g, hf), {==},
      +f => h0 => hre0 => wd.fn.elo.hit_is(n, Nt.Wd.fun{f}, f, g, at_g, lo, hi, h0, hpl, {==}, hre0),
      +f => h0 => hre0 => wd.fn.elo.hit_is(n, Nt.Wd.exp{f}, f, g, at_g, lo, hi, h0, hpl, {==}, hre0)),
    {==},
    +m => +f => h0 => hre0 => wd.fn.elo.hdr(n, m, f, g, at_g, lo, hi, h0, hpl, hre0))(hfn)(hre)

def u32.ne.of_nat_ne.if(b: Bool, +x: Nat, +y: Nat,
  eb: {U32.is_eq(U32.from_nat(x), U32.from_nat(y)) == b : Bool},
  +hx: {N.fits(Nu.n32(), x) == True{} : Bool}, +hy: {N.fits(Nu.n32(), y) == True{} : Bool},
  hne: {Nat.is_eq(x, y) == False{} : Bool}) -> {b == False{} : Bool}:
  match b eb:
    case False{} _: {==}
    case True{} et:
      +eu = Q.eq.of(U32.from_nat(x), U32.from_nat(y), et)
      +ex = Equal.trans(Nat, U32.to_nat(U32.from_nat(x)), N.to(Nu.n32(), N.from(Nu.n32(), x)), x,
        Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(x), U32{N.from(Nu.n32(), x)}, N.u32.from(x)), N.fits.eq(Nu.n32(), x, hx))
      +ey = Equal.trans(Nat, U32.to_nat(U32.from_nat(y)), N.to(Nu.n32(), N.from(Nu.n32(), y)), y,
        Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(y), U32{N.from(Nu.n32(), y)}, N.u32.from(y)), N.fits.eq(Nu.n32(), y, hy))
      +exy = K.trans3(Nat, x, U32.to_nat(U32.from_nat(x)), U32.to_nat(U32.from_nat(y)), y,
        Equal.sym(Nat, U32.to_nat(U32.from_nat(x)), x, ex),
        Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(x), U32.from_nat(y), eu), ey)
      +et_nat : {Nat.is_eq(x, y) == True{} : Bool} = (%exy : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))
      K.ft({True{} == False{} : Bool}, K.sym_trans(Bool, Nat.is_eq(x, y), True{}, False{}, et_nat, hne))

def u32.ne.of_nat_ne(+x: Nat, +y: Nat,
  +hx: {Nat.is_lt(x, Nt.Fun.limit()) == True{} : Bool},
  +hy: {Nat.is_lt(y, Nt.Fun.limit()) == True{} : Bool},
  hne: {Nat.is_eq(x, y) == False{} : Bool}) ->
  {U32.is_eq(U32.from_nat(x), U32.from_nat(y)) == False{} : Bool}:
  +fx = N.fits.le(Nu.n32(), x, Nt.Fun.limit(),
    Li.le([x], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n32768()}}], Li.E.v{0n}, Li.E.k{Nu.n32768()}, (K.lt.le(x, Nt.Fun.limit(), hx), Unit{}), {==}), {==})
  +fy = N.fits.le(Nu.n32(), y, Nt.Fun.limit(),
    Li.le([y], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n32768()}}], Li.E.v{0n}, Li.E.k{Nu.n32768()}, (K.lt.le(y, Nt.Fun.limit(), hy), Unit{}), {==}), {==})
  u32.ne.of_nat_ne.if(U32.is_eq(U32.from_nat(x), U32.from_nat(y)), x, y, {==}, fx, fy, hne)

def list.app.assoc(a: List<&2, Bool>, +b: List<&2, Bool>, +c: List<&2, Bool>) ->
  {List.append(&2, Bool, List.append(&2, Bool, a, b), c) == List.append(&2, Bool, a, List.append(&2, Bool, b, c)) : List<&2, Bool>}:
  match a:
    case Nil{}: {==}
    case Con{+x, rest}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, zs => Con{x, zs},
        List.append(&2, Bool, List.append(&2, Bool, rest, b), c),
        List.append(&2, Bool, rest, List.append(&2, Bool, b, c)), list.app.assoc(rest, b, c))

def same3.trans(+m0: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  s12: Bl.Same3(m1, m2), s01: Bl.Same3(m0, m1)) -> Bl.Same3(m0, m2):
  Bf.trans(3, m2, m1, m0, s12, s01)

def steps.add2(+k1: Nat, +k2: Nat, +k3: Nat, +c: Md.Cfg, +most: U32) ->
  {Sure.Steps(Nat.add(Nat.add(k1, k2), k3), c, most) == Sure.Steps(k3, Sure.Steps(k2, Sure.Steps(k1, c, most), most), most) : Md.Cfg}:
  Equal.trans(Md.Cfg, Sure.Steps(Nat.add(Nat.add(k1, k2), k3), c, most),
    Sure.Steps(k3, Sure.Steps(Nat.add(k1, k2), c, most), most),
    Sure.Steps(k3, Sure.Steps(k2, Sure.Steps(k1, c, most), most), most),
    Hs.steps.add(Nat.add(k1, k2), k3, c, most),
    Equal.cong(Md.Cfg, Md.Cfg, z => Sure.Steps(k3, z, most), Sure.Steps(Nat.add(k1, k2), c, most),
      Sure.Steps(k2, Sure.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)))

def bool.not_eq.false(+b: Nat, h: {Bool.not(Nat.is_eq(b, 1n)) == True{} : Bool}) -> {Nat.is_eq(b, 1n) == False{} : Bool}:
  K.not.t(Nat.is_eq(b, 1n), h)

def snoc.valid_le(+vs: List<&2, Nt.Wd>, +w: Nt.Wd, +top: Nat, h: Li.Le(1n+Nv.Wds.length(vs), top)) ->
  Li.Le(Nv.Wds.length(Nt.Wds.snoc(vs, w)), top):
  %Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(vs, w)), 1n+Nv.Wds.length(vs), Ct.snoc.len(vs, w)) : Li.Le(_, top)
  h

# Section 2: Bundled Simulation Contexts & Outcome Combinators
# ------------------------------------------------------------

type Env is Data:
  Env{c: Rp.Source, ds: List<&2, Nat>, top: Nat, ps: Pl.Places, ls: Lb.Labels, xs: Md.Bytes(), qs: Md.Bytes(), most: U32, ms: Re.Marks()}

def Env.c(e: Env) -> Rp.Source:
  match e:
    case Env{c, _, _, _, _, _, _, _, _}: c

def Env.ds(e: Env) -> List<&2, Nat>:
  match e:
    case Env{_, ds, _, _, _, _, _, _, _}: ds

def Env.top(e: Env) -> Nat:
  match e:
    case Env{_, _, top, _, _, _, _, _, _}: top

def Env.ps(e: Env) -> Pl.Places:
  match e:
    case Env{_, _, _, ps, _, _, _, _, _}: ps

def Env.ls(e: Env) -> Lb.Labels:
  match e:
    case Env{_, _, _, _, ls, _, _, _, _}: ls

def Env.xs(e: Env) -> Md.Bytes():
  match e:
    case Env{_, _, _, _, _, xs, _, _, _}: xs

def Env.qs(e: Env) -> Md.Bytes():
  match e:
    case Env{_, _, _, _, _, _, qs, _, _}: qs

def Env.most(e: Env) -> U32:
  match e:
    case Env{_, _, _, _, _, _, _, most, _}: most

def Env.ms(e: Env) -> Re.Marks():
  match e:
    case Env{_, _, _, _, _, _, _, _, ms}: ms

def Env.n(+e: Env) -> Re.Nums:
  Re.Nums{Env.ps(e), Env.ls(e), Env.ms(e)}

def Env.fs(+e: Env) -> List<&2, Nt.Fun>:
  Ss.Program.funs(Env.c(e))

def Env.two(+e: Env) -> U32:
  U32.from_nat(Nat.double(Env.top(e)))

def Env.pe(+e: Env, +m: Mm.Buffers) -> Data:
  Ic.ProgEnv(Env.c(e), Env.ds(e), Env.top(e), Env.ps(e), Env.ls(e), Env.ms(e), m)

# the code of f runs
def Env.at(+e: Env, +f: Nt.Fn) -> Env:
  Env{Env.c(e), Env.ds(e), Env.top(e), Env.ps(e), Env.ls(e), Env.xs(e), Env.qs(e), Env.most(e), Re.Marks.at(Env.ms(e), f)}

type Cal is Data:
  Cal{bank: Bool, pc: U32, vs: List<&2, Nt.Wd>, cs: List<&2, Fr.Saved>}

def Cal.bank(c: Cal) -> Bool:
  match c:
    case Cal{b, _, _, _}: b

def Cal.pc(c: Cal) -> U32:
  match c:
    case Cal{_, p, _, _}: p

def Cal.vs(c: Cal) -> List<&2, Nt.Wd>:
  match c:
    case Cal{_, _, v, _}: v

def Cal.cs(c: Cal) -> List<&2, Fr.Saved>:
  match c:
    case Cal{_, _, _, s}: s

def Cal.saved(+c: Cal) -> List<&2, Fr.Saved>:
  Con{Fr.Saved{Cal.pc(c), Cal.bank(c), Cal.vs(c)}, Cal.cs(c)}

def Cal.sp(+c: Cal) -> Nat:
  List.length(&2, Fr.Saved, Cal.cs(c))

def Cal.push(+c: Cal, +pc: U32, +bank: Bool, +vs: List<&2, Nt.Wd>) -> Cal:
  Cal{bank, pc, vs, Cal.saved(c)}

type St is Data:
  St{ws: List<&2, Nt.Wd>, gs_r: List<&2, Nt.Wd>, pg: Nat}

def St.ws(s: St) -> List<&2, Nt.Wd>:
  match s:
    case St{w, _, _}: w

def St.gs_r(s: St) -> List<&2, Nt.Wd>:
  match s:
    case St{_, g, _}: g

def St.pg(s: St) -> Nat:
  match s:
    case St{_, _, p}: p

def st.eta(s: St) -> {s == St{St.ws(s), St.gs_r(s), St.pg(s)} : St}:
  match s:
    case St{_, _, _}: {==}

def St.nt(+s: St, +e: Env, +oks: List<&2, Bool>) -> Nt.State:
  Nt.State{St.ws(s), St.gs_r(s), St.pg(s), Md.Max(Env.most(e)), oks}

def St.set_ws(+s: St, +ws2: List<&2, Nt.Wd>) -> St:
  St{ws2, St.gs_r(s), St.pg(s)}

def St.set_gs(+s: St, +gs2: List<&2, Nt.Wd>) -> St:
  St{St.ws(s), gs2, St.pg(s)}

type Mch is Data:
  Mch{cfg: Md.Cfg, m: Mm.Buffers, gs: List<&2, Maybe<&2, Nat>>}

def Mch.cfg(mc: Mch) -> Md.Cfg:
  match mc:
    case Mch{c, _, _}: c

def Mch.m(mc: Mch) -> Mm.Buffers:
  match mc:
    case Mch{_, m, _}: m

def Mch.gs(mc: Mch) -> List<&2, Maybe<&2, Nat>>:
  match mc:
    case Mch{_, _, g}: g

def Mch.step(+mc: Mch, +ev: Env, +k: Nat, +m1: Mm.Buffers, +gs1: List<&2, Maybe<&2, Nat>>) -> Mch:
  Mch{Sure.Steps(k, Mch.cfg(mc), Env.most(ev)), m1, gs1}

def Mch.step0(+mc: Mch, +ev: Env, +k: Nat, +m1: Mm.Buffers) -> Mch:
  Mch{Sure.Steps(k, Mch.cfg(mc), Env.most(ev)), m1, Mch.gs(mc)}

# Short predicate aliases (all `Data` except `ExecRet`/`ExecOut`)
def ExpRun(+e: Nt.Exp, +vs: List<&2, Nt.Wd>, +st: St) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.run(e, vs, St.ws(st), St.gs_r(st), St.pg(st))

def ExpsRun(+es: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>, +st: St) -> Maybe<&2, List<&2, Nt.Wd>>:
  Nt.Exp.runs(es, vs, St.ws(st), St.gs_r(st), St.pg(st))

def TestRun(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +st: St) -> Maybe<&2, Bool>:
  Nt.Exp.test.run(o, ExpRun(x, vs, st), ExpRun(y, vs, st))

def InsRun(+nf: Nat, +c: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +ev: Env, +oks: List<&2, Bool>) -> Nt.Res:
  Nt.Ins.run(nf, c, vs, St.nt(st, ev, oks), Env.fs(ev))

def SI(+ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +m: Mm.Buffers) -> Data:
  Ss.StateInv(Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st),
    Md.Max(Env.most(ev)), vs, Cal.saved(cl), bank, m, Env.most(ev))

def AtF(+ev: Env, +cl: Cal, +bank: Bool, +mc: Mch, +pc: U32) -> Data:
  Aw.At(Mch.cfg(mc), Mch.m(mc), pc,
    U32.from_nat(Fr.Fp(1n+Cal.sp(cl), Env.top(ev), bank)),
    U32.from_nat(Fr.Alt(1n+Cal.sp(cl), Env.top(ev), bank)),
    U32.from_nat(1n+Cal.sp(cl)), Env.two(ev), 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev))

def Dat(+cl: Cal, +m: Mm.Buffers) -> Data:
  F.At(m, 3, U32.add(Cal.pc(cl), 3), U32.from_nat(Nv.Wds.length(Cal.vs(cl))))

def BTop(+ev: Env, +out: Cd.Out) -> Data:
  Li.Le(Ex.Out.top(out), Env.top(ev))

def Iwo(+ev: Env, +out: Cd.Out) -> Data:
  Is.InstrWordsOk(Ex.Out.xs(out), Env.n(ev))

def Blk(+ev: Env, +out: Cd.Out, +m: Mm.Buffers, +pc: U32, +kc: U32) -> Data:
  Bl.Block(Ex.Out.xs(out), Env.n(ev), m, pc, kc)

def Step5R(+b: Nat, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +out: Cd.Out, +mc: Mch) -> Data:
  Is.Step5(b, Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank, out,
    Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev))

def EnvOk(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat) -> Data:
  K.P2({Md.Has.host(Env.most(ev)) == Re.Nums.has_host(Env.n(ev)) : Bool},
    K.P2(Env.pe(ev, m),
      K.P2(Dat(cl, m),
        K.P2(Li.Le(1n+Nv.Wds.length(Cal.vs(cl)), Env.top(ev)),
          Li.Le(Nat.add(d, 1n+Cal.sp(cl)), 15n)))))

def CodeOk(+ev: Env, +c: Nt.Ins, +r: Cd.Out, +vs: List<&2, Nt.Wd>, +m: Mm.Buffers, +pc: U32, +kc: U32, +d: Nat) -> Data:
  +t = Nv.Wds.length(vs)
  +out = Cd.Ins.code(c, t, r)
  K.P2({Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), c, t, Env.fs(ev), Env.ds(ev), d) == True{} : Bool},
    K.P2(Li.Le(t, Env.top(ev)),
      K.P2(BTop(ev, out),
        K.P2(Iwo(ev, out),
          Blk(ev, out, m, pc, kc)))))

def PostCode(+ev: Env, +c: Nt.Ins, +r: Cd.Out, +vs: List<&2, Nt.Wd>, +m: Mm.Buffers, +pc: U32, +kc: U32) -> Data:
  +t = Nv.Wds.length(vs)
  +out = Cd.Ins.code(c, t, r)
  K.P2(Li.Le(t, Env.top(ev)), K.P2(BTop(ev, out), K.P2(Iwo(ev, out), Blk(ev, out, m, pc, kc))))

def PostOut(+ev: Env, +out: Cd.Out, +m: Mm.Buffers, +pc: U32, +kc: U32) -> Data:
  K.P2(BTop(ev, out), K.P2(Iwo(ev, out), Blk(ev, out, m, pc, kc)))

def post.snoc(+ev: Env, +d_ins: Nt.Ins, +r: Cd.Out, +vs: List<&2, Nt.Wd>, +w: Nt.Wd,
  +m: Mm.Buffers, +pc: U32, +kc: U32,
  +hvs: Li.Le(1n+Nv.Wds.length(vs), Env.top(ev)),
  +htd: BTop(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
  +hiwd: Iwo(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
  hbd: Blk(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r), m, pc, kc)) ->
  PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w), m, pc, kc):
  +el = Ct.snoc.len(vs, w)
  +t = Nv.Wds.length(vs)
  (snoc.valid_le(vs, w, Env.top(ev), hvs),
    ((%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(vs, w)), 1n+t, el) : BTop(ev, Cd.Ins.code(d_ins, _, r)); htd),
     ((%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(vs, w)), 1n+t, el) : Iwo(ev, Cd.Ins.code(d_ins, _, r)); hiwd),
      (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(vs, w)), 1n+t, el) : Blk(ev, Cd.Ins.code(d_ins, _, r), m, pc, kc); hbd))))

def code_ok.snoc(+ev: Env, +d_ins: Nt.Ins, +r: Cd.Out, +vs: List<&2, Nt.Wd>, +w: Nt.Wd,
  +m: Mm.Buffers, +pc: U32, +kc: U32, +d: Nat,
  +hvd: {Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+Nv.Wds.length(vs), Env.fs(ev), Env.ds(ev), d) == True{} : Bool},
  pc0: PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w), m, pc, kc)) ->
  CodeOk(ev, d_ins, r, Nt.Wds.snoc(vs, w), m, pc, kc, d):
  +hvd2 : {Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, Nv.Wds.length(Nt.Wds.snoc(vs, w)), Env.fs(ev), Env.ds(ev), d) == True{} : Bool} =
    (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(vs, w)), 1n+Nv.Wds.length(vs), Ct.snoc.len(vs, w)) :
      {Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, _, Env.fs(ev), Env.ds(ev), d) == True{} : Bool}; hvd)
  (hvd2, pc0)

def ExecRet(+bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +oks: List<&2, Bool>) -> Type:
  +sp0 = Cal.sp(cl)
  Sigma<&2, &1, Nt.Wd, w_out => Sigma<&2, &1, List<&2, Nt.Wd>, ws2 => Sigma<&2, &1, List<&2, Nt.Wd>, gs_r2 => Sigma<&2, &1, Nat, pg2 =>
    Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m2 => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 =>
      Ce.P2T(
        K.P2(L.Le(k, bound),
          K.P2(Gw.GrantsKept(Mch.gs(mc), gs2),
            K.P2(Ic.OpenAllTrue(Md.Says(Env.most(ev)), Mch.gs(mc), oks),
              K.P2(Bl.Same3(Mch.m(mc), m2),
                K.P2(Ss.StateInv(Env.n(ev), Env.top(ev), Env.two(ev), ws2, gs_r2, pg2, Md.Max(Env.most(ev)),
                       Nt.Wds.snoc(Cal.vs(cl), w_out), Cal.cs(cl), Cal.bank(cl), m2, Env.most(ev)),
                  Aw.At(Sure.Steps(k, Mch.cfg(mc), Env.most(ev)), m2, U32.add(Cal.pc(cl), 4),
                    U32.from_nat(Fr.Fp(sp0, Env.top(ev), Cal.bank(cl))),
                    U32.from_nat(Fr.Alt(sp0, Env.top(ev), Cal.bank(cl))),
                    U32.from_nat(sp0), Env.two(ev), 4294967295, gs2, Env.xs(ev), Env.qs(ev))))))),
        @+tail: List<&2, Bool> ->
          {InsRun(nf, body, vs, st, ev, List.append(&2, Bool, oks, tail)) ==
           Nt.Res.ret{w_out, Nt.State{ws2, gs_r2, pg2, Md.Max(Env.most(ev)), tail}} : Nt.Res})>>>>>>>

def ExecOut(+bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks =>
    Either<&2, &1, Ss.CallWrong(Md.Says(Env.most(ev)), Md.Max(Env.most(ev)), nf, body, vs, St.ws(st), St.gs_r(st), St.pg(st), Env.fs(ev), Mch.gs(mc), Env.most(ev), oks),
      Either<&2, &1, Ss.CallMore(Md.Says(Env.most(ev)), Md.Max(Env.most(ev)), nf, body, vs, St.ws(st), St.gs_r(st), St.pg(st), Env.fs(ev), Mch.cfg(mc), Mch.gs(mc), Env.qs(ev), Env.most(ev), oks),
        Either<&2, &1, Ss.CallTrap(Md.Says(Env.most(ev)), Md.Max(Env.most(ev)), bound, nf, body, vs, St.ws(st), St.gs_r(st), St.pg(st), Env.fs(ev), Mch.cfg(mc), Mch.gs(mc), Env.qs(ev), Env.most(ev), oks),
          ExecRet(bound, nf, ev, cl, body, vs, st, mc, oks)>>>>

# CPS unpackers for tuple outputs (Bend2 matches only parameters/fields)
def with.step5(+b: Nat, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +r: Cd.Out, +mc: Mch, R: Type,
  st5: Step5R(b, ev, cl, bank, vs, st, r, mc),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> L.Le(k1, b) -> Bl.Same3(Mch.m(mc), m1) ->
    Blk(ev, r, m1, pc1, kc1) -> SI(ev, cl, bank, vs, st, m1) -> AtF(ev, cl, bank, Mch.step0(mc, ev, k1, m1), pc1) -> R) -> R:
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))) = st5
  k(k1)(m1)(pc1)(kc1)(hk1)(s3_1)(hb1)(hsi1)(at1)

def with.ret5(+b: Nat, +ev: Env, +cl: Cal, +w_out: Nt.Wd, +st: St, +mc: Mch, R: Type,
  rt: Is.RetOut5(b, Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st),
    Nt.Wds.snoc(Cal.vs(cl), w_out), Cal.cs(cl), Cal.bank(cl), Cal.pc(cl),
    Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> L.Le(k1, b) -> Bl.Same3(Mch.m(mc), m1) ->
    Ss.StateInv(Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)),
      Nt.Wds.snoc(Cal.vs(cl), w_out), Cal.cs(cl), Cal.bank(cl), m1, Env.most(ev)) ->
    Aw.At(Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), m1, U32.add(Cal.pc(cl), 4),
      U32.from_nat(Fr.Fp(Cal.sp(cl), Env.top(ev), Cal.bank(cl))),
      U32.from_nat(Fr.Alt(Cal.sp(cl), Env.top(ev), Cal.bank(cl))),
      U32.from_nat(Cal.sp(cl)), Env.two(ev), 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev)) -> R) -> R:
  (+k1, (+m1, (+hk1, (s3_1, (hsi1, at1))))) = rt
  k(k1)(m1)(hk1)(s3_1)(hsi1)(at1)

def with.call5(+b: Nat, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +ws_args: List<&2, Nt.Wd>, +st: St,
  +at_f: U32, +d0: Cd.Out, +mc: Mch, R: Type,
  co: Is.CallOut5(b, Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, ws_args, Cal.saved(cl), bank, at_f, Nv.Wds.length(vs), d0,
    Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> L.Le(1n, k1) -> L.Le(k1, b) -> Bl.Same3(Mch.m(mc), m1) ->
    Dat(Cal.push(cl, pc_c, bank, vs), m1) ->
    Blk(ev, d0, m1, U32.add(pc_c, 4), kc_a) ->
    SI(ev, Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st, m1) ->
    AtF(ev, Cal.push(cl, pc_c, bank, vs), False{}, Mch.step0(mc, ev, k1, m1), U32.add(at_f, 1)) -> R) -> R:
  (+k1, (+m1, (+pc_c, (+kc_a, (+hge1, (+hk1, (+s3_1, (hdat_c, (hb_1, (hsi_1, at_1)))))))))) = co
  k(k1)(m1)(pc_c)(kc_a)(hge1)(hk1)(s3_1)(hdat_c)(hb_1)(hsi_1)(at_1)

def with.jump5(+b: Nat, +ev: Env, +cl: Cal, +bank: Bool, +ws_args: List<&2, Nt.Wd>, +st: St, +at_f: U32, +mc: Mch, R: Type,
  jo: Is.JumpOut5(b, Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), ws_args, Cal.saved(cl), bank, at_f,
    Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)),
  k: @+k1: Nat -> @+m1: Mm.Buffers -> L.Le(1n, k1) -> L.Le(k1, b) -> Bl.Same3(Mch.m(mc), m1) ->
    SI(ev, cl, Bool.not(bank), ws_args, st, m1) ->
    AtF(ev, cl, Bool.not(bank), Mch.step0(mc, ev, k1, m1), U32.add(at_f, 1)) -> R) -> R:
  (+k1, (+m1, (+hge1, (+hk1, (+s3_1, (hsi_1, at_1)))))) = jo
  k(k1)(m1)(hge1)(hk1)(s3_1)(hsi_1)(at_1)

def iwo_step5.iwo(+b: Nat, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +o1: Cd.Out, +o2: Cd.Out, +mc: Mch,
  p: K.P2(Iwo(ev, o1), Step5R(b, ev, cl, bank, vs, st, o2, mc))) -> Iwo(ev, o1):
  (h, _) = p
  h

def iwo_step5.st(+b: Nat, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +o1: Cd.Out, +o2: Cd.Out, +mc: Mch,
  p: K.P2(Iwo(ev, o1), Step5R(b, ev, cl, bank, vs, st, o2, mc))) -> Step5R(b, ev, cl, bank, vs, st, o2, mc):
  (_, s) = p
  s

def le2.fst(+a: Nat, +b: Nat, +c: Nat, +d: Nat, p: K.P2(Li.Le(a, b), Li.Le(c, d))) -> Li.Le(a, b):
  (h, _) = p
  h

def le2.snd(+a: Nat, +b: Nat, +c: Nat, +d: Nat, p: K.P2(Li.Le(a, b), Li.Le(c, d))) -> Li.Le(c, d):
  (_, h) = p
  h

def le3.b(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat,
  p: K.P2(Li.Le(a, b), K.P2(Li.Le(c, d), Li.Le(e, f)))) -> Li.Le(c, d):
  (_, (h, _)) = p
  h

def le3.c(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat,
  p: K.P2(Li.Le(a, b), K.P2(Li.Le(c, d), Li.Le(e, f)))) -> Li.Le(e, f):
  (_, (_, h)) = p
  h

def exps_eval.len(+es: List<&2, Nt.Exp>, +ws_args: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  p: K.P2({Nv.Wds.length(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg))) ->
  {Nv.Wds.length(ws_args) == List.length(&2, Nt.Exp, es) : Nat}:
  (h, _) = p
  h

def exps_eval.ev(+es: List<&2, Nt.Exp>, +ws_args: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  p: K.P2({Nv.Wds.length(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg))) ->
  Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg):
  (_, h) = p
  h

def any_takes.lt(+ev: Env, +k: Nat, p: K.P2({Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, Li.Le(k, Env.top(ev)))) ->
  {Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}:
  (h, _) = p
  h

def any_takes.le(+ev: Env, +k: Nat, p: K.P2({Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, Li.Le(k, Env.top(ev)))) ->
  Li.Le(k, Env.top(ev)):
  (_, h) = p
  h

def po.top(+ev: Env, +o: Cd.Out, +m: Mm.Buffers, +pc: U32, +kc: U32, p: PostOut(ev, o, m, pc, kc)) -> BTop(ev, o):
  (h, _) = p
  h

def po.iwo(+ev: Env, +o: Cd.Out, +m: Mm.Buffers, +pc: U32, +kc: U32, p: PostOut(ev, o, m, pc, kc)) -> Iwo(ev, o):
  (_, (h, _)) = p
  h

def po.blk(+ev: Env, +o: Cd.Out, +m: Mm.Buffers, +pc: U32, +kc: U32, p: PostOut(ev, o, m, pc, kc)) -> Blk(ev, o, m, pc, kc):
  (_, (_, h)) = p
  h

# EnvOk & ProgEnv helpers
def dat.same3(+cl: Cal, +m: Mm.Buffers, +m1: Mm.Buffers, +s3: Bl.Same3(m, m1), hdat: Dat(cl, m)) -> Dat(cl, m1):
  Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, U32.add(Cal.pc(cl), 3)), Me.Read(m, 3, U32.add(Cal.pc(cl), 3)),
    Some{U32.from_nat(Nv.Wds.length(Cal.vs(cl)))}, Bl.same3.read(m, m1, U32.add(Cal.pc(cl), 3), s3), hdat)

def env_ok.same3(+ev: Env, +cl: Cal, +m: Mm.Buffers, +m1: Mm.Buffers, +d: Nat,
  +s3: Bl.Same3(m, m1), eo: EnvOk(ev, cl, m, d)) -> EnvOk(ev, cl, m1, d):
  (hm, (hpe, (hdat, (hvc, hd)))) = eo
  (hm, (Ss.prog_env.same3(Env.c(ev), Env.ds(ev), Env.top(ev), Env.ps(ev), Env.ls(ev), Env.ms(ev), m, m1, s3, hpe),
    (dat.same3(cl, m, m1, s3, hdat), (hvc, hd))))

def env_ok.most(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(ev, cl, m, d)) -> {Md.Has.host(Env.most(ev)) == Re.Nums.has_host(Env.n(ev)) : Bool}:
  (hm, _) = eo
  hm

def env_ok.pe(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(ev, cl, m, d)) -> Env.pe(ev, m):
  (_, (hpe, _)) = eo
  hpe

def env_ok.dat(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(ev, cl, m, d)) -> Dat(cl, m):
  (_, (_, (hdat, _))) = eo
  hdat

def env_ok.hvc(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(ev, cl, m, d)) -> Li.Le(1n+Nv.Wds.length(Cal.vs(cl)), Env.top(ev)):
  (_, (_, (_, (hvc, _)))) = eo
  hvc

def env_ok.hd_sp(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(ev, cl, m, d)) -> Li.Le(Nat.add(d, 1n+Cal.sp(cl)), 15n):
  (_, (_, (_, (_, hd)))) = eo
  hd

def env_ok.hsp(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(ev, cl, m, d)) -> Li.Le(2n+Cal.sp(cl), Nu.n16()):
  +hd = env_ok.hd_sp(ev, cl, m, d, eo)
  Li.le([d, Cal.sp(cl)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{15n}}],
    Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.k{Nu.n16()}, (hd, Unit{}), {==})

def prog_env.top1(+ev: Env, +m: Mm.Buffers, henv: Env.pe(ev, m)) -> Li.Le(1n, Env.top(ev)):
  (_, (h8, _)) = henv
  Li.le([Env.top(ev)], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (h8, Unit{}), {==})

def env_ok.top1(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(ev, cl, m, d)) -> Li.Le(1n, Env.top(ev)):
  prog_env.top1(ev, m, env_ok.pe(ev, cl, m, d, eo))

def prog_env.top4(+ev: Env, +m: Mm.Buffers, henv: Env.pe(ev, m)) -> Li.Le(4n, Env.top(ev)):
  (_, (h8, _)) = henv
  K.le.trans(4n, 8n, Env.top(ev), {==}, h8)

def env_ok.top4(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(ev, cl, m, d)) -> Li.Le(4n, Env.top(ev)):
  prog_env.top4(ev, m, env_ok.pe(ev, cl, m, d, eo))

def env_ok.bools(+ev: Env) -> Ln.Bools(Ex.Nums.ls(Env.n(ev))):
  Ln.bools.ok(Env.ls(ev))

def prog_env.inj(+ev: Env, +m: Mm.Buffers, henv: Env.pe(ev, m)) -> Ln.Inj(Ex.Nums.ls(Env.n(ev))):
  (_, (_, (_, (_, (hlok, _))))) = henv
  hlok

def env_ok.inj(+ev: Env, +cl: Cal, +m: Mm.Buffers, +d: Nat, eo: EnvOk(ev, cl, m, d)) -> Ln.Inj(Ex.Nums.ls(Env.n(ev))):
  prog_env.inj(ev, m, env_ok.pe(ev, cl, m, d, eo))

def lookup.prog_env(+ev: Env, +m: Mm.Buffers, +f: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins,
  +henv: Env.pe(ev, m), +hfind: {Nt.Fun.find(Env.fs(ev), f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}) ->
  K.P2({f0 == f : Nt.Fn}, Is.ProgBody(Env.fs(ev), Env.ds(ev), Env.top(ev), Env.n(Env.at(ev, f)), m, f, ar, body)):
  Is.prog_env.lookup(Env.c(ev), Env.ds(ev), Env.top(ev), Env.ps(ev), Env.ls(ev), Env.ms(ev), m, f, f0, ar, body, henv, hfind)

def any_takes.prog_env(+ev: Env, +m: Mm.Buffers, +k: Nat, +henv: Env.pe(ev, m),
  +hany: {Nt.Fun.any_takes(Env.fs(ev), k) == True{} : Bool}) ->
  K.P2({Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, Li.Le(k, Env.top(ev))):
  Is.prog_env.any_takes(Env.c(ev), Env.ds(ev), Env.top(ev), Env.ps(ev), Env.ls(ev), Env.ms(ev), m, k, henv, hany)

def ProgBodyKc(+body: Nt.Ins, +ar: Nat, +at_f: U32) -> U32:
  U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})))), 2n))

# to: the word before the code. It is the place of f, or the machine comes there in one turn more
def with.prog_lead(+ev: Env, +m: Mm.Buffers, +f: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins, R: Type,
  lu: K.P2({f0 == f : Nt.Fn}, Is.ProgBody(Env.fs(ev), Env.ds(ev), Env.top(ev), Env.n(Env.at(ev, f)), m, f, ar, body)),
  k: @+at_f: U32 -> Re.Place.at(Env.n(ev), f, at_f) ->
    {Nat.is_lt(ar, Nt.Fun.limit()) == True{} : Bool} ->
    {Va.Ins.is_valid(Re.Nums.has_host(Env.n(Env.at(ev, f))), body, ar, Env.fs(ev), Env.ds(ev), Nt.Fn.depth(f, Env.ds(ev))) == True{} : Bool} ->
    BTop(ev, Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})) ->
    Iwo(Env.at(ev, f), Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})) ->
    F.At(m, 3, at_f, U32.from_nat(ar)) -> @+to: U32 -> Ly.Lead(f, m, at_f, to) ->
    Blk(Env.at(ev, f), Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}}), m, U32.add(to, 1), ProgBodyKc(body, ar, to)) -> R) -> R:
  (_, (+at_f, (hpl, (hlt, (hvi, (htop, (hiw, (hfat, (+to, (hl, hb)))))))))) = lu
  k(at_f)(hpl)(hlt)(hvi)(htop)(hiw)(hfat)(to)(hl)(hb)

# but the start of a function of the runtime that the machine does not do in bulk is its place
def with.prog_body(+ev: Env, +m: Mm.Buffers, +f: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins, +no: {Ly.Fn.is_def(f) == False{} : Bool}, +nb: {Ly.Fn.is_bulk(f) == False{} : Bool}, R: Type,
  lu: K.P2({f0 == f : Nt.Fn}, Is.ProgBody(Env.fs(ev), Env.ds(ev), Env.top(ev), Env.n(Env.at(ev, f)), m, f, ar, body)),
  k: @+at_f: U32 -> Re.Place.at(Env.n(ev), f, at_f) ->
    {Nat.is_lt(ar, Nt.Fun.limit()) == True{} : Bool} ->
    {Va.Ins.is_valid(Re.Nums.has_host(Env.n(Env.at(ev, f))), body, ar, Env.fs(ev), Env.ds(ev), Nt.Fn.depth(f, Env.ds(ev))) == True{} : Bool} ->
    BTop(ev, Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})) ->
    Iwo(Env.at(ev, f), Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})) ->
    F.At(m, 3, at_f, U32.from_nat(ar)) ->
    Blk(Env.at(ev, f), Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}}), m, U32.add(at_f, 1), ProgBodyKc(body, ar, at_f)) -> R) -> R:
  with.prog_lead(ev, m, f, f0, ar, body, R, lu, +at_f => hpl => hlt => hvi => htop => hiw => hfat => +to => hl => hb =>
    k(at_f)(hpl)(hlt)(hvi)(htop)(hiw)(hfat)((%Ld.rt(f, m, at_f, to, no, nb, hl) : Blk(Env.at(ev, f), Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}}), m, U32.add(_, 1), ProgBodyKc(body, ar, _)); hb)))

def prog_body.code_ok(+ev: Env, +m: Mm.Buffers, +m1: Mm.Buffers, +f: Nt.Fn, +ar: Nat, +body: Nt.Ins,
  +at_f: U32, +ws_args: List<&2, Nt.Wd>,
  +s3: Bl.Same3(m, m1), +ear: {ar == Nv.Wds.length(ws_args) : Nat},
  +hvi: {Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), body, ar, Env.fs(ev), Env.ds(ev), Nt.Fn.depth(f, Env.ds(ev))) == True{} : Bool},
  +htop: BTop(ev, Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})),
  +hiw: Iwo(ev, Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})),
  +hb: Blk(ev, Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}}), m, U32.add(at_f, 1), ProgBodyKc(body, ar, at_f))) ->
  CodeOk(ev, body, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, ws_args, m1, U32.add(at_f, 1), ProgBodyKc(body, Nv.Wds.length(ws_args), at_f), Nt.Fn.depth(f, Env.ds(ev))):
  +n_a = Nv.Wds.length(ws_args)
  +hvi2 : {Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), body, n_a, Env.fs(ev), Env.ds(ev), Nt.Fn.depth(f, Env.ds(ev))) == True{} : Bool} =
    (%ear : {Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), body, _, Env.fs(ev), Env.ds(ev), Nt.Fn.depth(f, Env.ds(ev))) == True{} : Bool}; hvi)
  +htop2 : BTop(ev, Cd.Ins.code(body, n_a, Cd.Out{0, n_a, Nil{}})) =
    (%ear : BTop(ev, Cd.Ins.code(body, _, Cd.Out{0, _, Nil{}})); htop)
  +hiw2 : Iwo(ev, Cd.Ins.code(body, n_a, Cd.Out{0, n_a, Nil{}})) =
    (%ear : Iwo(ev, Cd.Ins.code(body, _, Cd.Out{0, _, Nil{}})); hiw)
  +hb2 : Blk(ev, Cd.Ins.code(body, n_a, Cd.Out{0, n_a, Nil{}}), m1, U32.add(at_f, 1), ProgBodyKc(body, n_a, at_f)) =
    Bl.block.same3(Ex.Out.xs(Cd.Ins.code(body, n_a, Cd.Out{0, n_a, Nil{}})), Env.n(ev), m, m1, U32.add(at_f, 1), ProgBodyKc(body, n_a, at_f), s3,
      (%ear : Blk(ev, Cd.Ins.code(body, _, Cd.Out{0, _, Nil{}}), m, U32.add(at_f, 1), ProgBodyKc(body, _, at_f)); hb))
  +hws : Li.Le(n_a, Env.top(ev)) =
    K.le.trans(n_a, Ex.Out.top(Cd.Ins.code(body, n_a, Cd.Out{0, n_a, Nil{}})), Env.top(ev),
      Is.out.top.ins_code.ge(body, n_a, Cd.Out{0, n_a, Nil{}}), htop2)
  (hvi2, (hws, (htop2, (hiw2, hb2))))

def args.bounds(+ev: Env, +ar: Nat, +body: Nt.Ins, +ws_args: List<&2, Nt.Wd>,
  +ear: {ar == Nv.Wds.length(ws_args) : Nat},
  +hlt: {Nat.is_lt(ar, Nt.Fun.limit()) == True{} : Bool},
  +htop: BTop(ev, Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}}))) ->
  K.P2(Li.Le(Nv.Wds.length(ws_args), Env.top(ev)), Li.Le(Nv.Wds.length(ws_args), Nu.n32768())):
  +har_top = K.le.trans(ar, Ex.Out.top(Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})), Env.top(ev),
    Is.out.top.ins_code.ge(body, ar, Cd.Out{0, ar, Nil{}}), htop)
  ((%ear : Li.Le(_, Env.top(ev)); har_top),
   (%ear : Li.Le(_, Nu.n32768()); Li.le([ar], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n32768()}}], Li.E.v{0n}, Li.E.k{Nu.n32768()}, (K.lt.le(ar, Nu.n32768(), hlt), Unit{}), {==})))

def test.run.eq(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +st: St,
  +xw: Nt.Wd, +yw: Nt.Wd, +res: Maybe<&2, Bool>,
  evx: {ExpRun(x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>},
  evy: {ExpRun(y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  et: {Nt.Test.run(o, xw, yw) == res : Maybe<&2, Bool>}) ->
  {TestRun(o, x, y, vs, st) == res : Maybe<&2, Bool>}:
  Equal.trans(Maybe<&2, Bool>, TestRun(o, x, y, vs, st), Nt.Exp.test.run(o, Some{xw}, Some{yw}), res,
    K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, a => b => Nt.Exp.test.run(o, a, b),
      ExpRun(x, vs, st), Some{xw}, ExpRun(y, vs, st), Some{yw}, evx, evy), et)

def top.of_test(+ev: Env, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +t: Nat, +h0: Cd.Out, +m0: Cd.Out,
  ht: BTop(ev, Cd.Exp.need(x, True{}, t,
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t),
      Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(h0), Cd.Out.count(m0), h0))))) ->
  BTop(ev, h0):
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +h1 = K.le.trans(Ex.Out.top(Cd.Exp.need(y, ok2, u, st)), Ex.Out.top(Cd.Exp.need(x, True{}, t, Cd.Exp.need(y, ok2, u, st))), Env.top(ev),
    Is.out.top.need.ge(x, True{}, t, Cd.Exp.need(y, ok2, u, st)), ht)
  +h2 = K.le.trans(Ex.Out.top(st), Ex.Out.top(Cd.Exp.need(y, ok2, u, st)), Env.top(ev), Is.out.top.need.ge(y, ok2, u, st), h1)
  %Ex.out.top.steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0) : Li.Le(_, Env.top(ev))
  h2

# Code-shape helpers for `Nt.Ins.fix`
def FixP1(+q0: Cd.Out) -> Cd.Out:
  Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)

def FixTr(+t: Nat, +q0: Cd.Out) -> Cd.Out:
  Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), FixP1(q0))

def FixM0(+u: Nat, +es: List<&2, Nt.Exp>, +t: Nat, +q0: Cd.Out) -> Cd.Out:
  Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, FixTr(t, q0))

def FixGm(+u: Nat, +es: List<&2, Nt.Exp>, +t: Nat, +q0: Cd.Out) -> Cd.Out:
  Cd.Go(Cd.Out.count(q0), FixM0(u, es, t, q0))

def FixH0(+a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +t: Nat, +q0: Cd.Out) -> Cd.Out:
  Cd.Exp.put(a, t, t, FixGm(u, es, t, q0))

def fix.oe.m_q(+u: Nat, +es: List<&2, Nt.Exp>, +t: Nat, +q0: Cd.Out) -> Is.OutExt(FixM0(u, es, t, q0), q0):
  Is.oe.trans(FixM0(u, es, t, q0), FixTr(t, q0), q0,
    Is.oe.call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, FixTr(t, q0)),
    Is.oe.trans(FixTr(t, q0), FixP1(q0), q0,
      Is.oe.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), FixP1(q0)),
      Is.oe.put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)))

def fix.oe.gm_q(+u: Nat, +es: List<&2, Nt.Exp>, +t: Nat, +q0: Cd.Out) -> Is.OutExt(FixGm(u, es, t, q0), q0):
  Is.oe.trans(FixGm(u, es, t, q0), FixM0(u, es, t, q0), q0,
    Is.oe.go(Cd.Out.count(q0), FixM0(u, es, t, q0)), fix.oe.m_q(u, es, t, q0))

def fix.oe.h_m(+a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +t: Nat, +q0: Cd.Out) ->
  Is.OutExt(FixH0(a, u, es, t, q0), FixM0(u, es, t, q0)):
  Is.oe.trans(FixH0(a, u, es, t, q0), FixGm(u, es, t, q0), FixM0(u, es, t, q0),
    Is.oe.exp(a, t, t, FixGm(u, es, t, q0)), Is.oe.go(Cd.Out.count(q0), FixM0(u, es, t, q0)))

# Outcome Combinators
def all_false.app(xs: List<&2, Bool>, +ys: List<&2, Bool>, hx: Ic.AllFalse(xs), hy: Ic.AllFalse(ys)) -> Ic.AllFalse(List.append(&2, Bool, xs, ys)):
  match xs hx:
    case Nil{} _:
      hy
    case Con{_, rest} Tuple{eb, hr}:
      (eb, all_false.app(rest, ys, hr, hy))

def open_all.app.by(w: Maybe<&2, Bool>, +gs1: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>, +oks2: List<&2, Bool>, hk: Gw.GrantsKept(gs1, gs2), h1: Ic.OpenAllTrue(w, gs1, oks1), h2: Ic.OpenAllTrue(w, gs2, oks2)) ->
  Ic.OpenAllTrue(w, gs1, List.append(&2, Bool, oks1, oks2)):
  match w h1 h2:
    case None{} _ _:
      Unit{}
    case Some{True{}} a b:
      Ss.open_all_true.app(gs1, gs2, oks1, oks2, hk, a, b)
    case Some{False{}} a b:
      all_false.app(oks1, oks2, a, b)

def open_all.app(+most: U32, +gs1: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>, +oks2: List<&2, Bool>, hk: Gw.GrantsKept(gs1, gs2),
  h1: Ic.OpenAllTrue(Md.Says(most), gs1, oks1), h2: Ic.OpenAllTrue(Md.Says(most), gs2, oks2)) -> Ic.OpenAllTrue(Md.Says(most), gs1, List.append(&2, Bool, oks1, oks2)):
  open_all.app.by(Md.Says(most), gs1, gs2, oks1, oks2, hk, h1, h2)

def out.wrong(+bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch,
  ew: {InsRun(nf, body, vs, st, ev, Nil{}) == Nt.Res.wrong{} : Nt.Res}) ->
  ExecOut(bound, nf, ev, cl, body, vs, st, mc):
  (Nil{}, Inl{(Is.open_all_true.nil(Env.most(ev), Mch.gs(mc)), ew)})

def out.more.on(+bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +k: Nat,
  +hk: L.Le(nf, k), em: {InsRun(nf, body, vs, st, ev, Nil{}) == Nt.Res.more{} : Nt.Res},
  on: Sigma<&2, &2, List<&2, U32>, vs_on => Sigma<&2, &2, Mm.Buffers, mb_on =>
    Sigma<&2, &2, Nat, b_on => Sigma<&2, &2, Md.Rest, r_on =>
      K.P2({Md.Rest.reqs(r_on) == Env.qs(ev) : Md.Bytes()}, {Sure.Steps(k, Mch.cfg(mc), Env.most(ev)) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg})>>>>) ->
  ExecOut(bound, nf, ev, cl, body, vs, st, mc):
  (+vs_on, (+mb_on, (+b_on, (+r_on, hon)))) = on
  (Nil{}, Inr{Inl{(Is.open_all_true.nil(Env.most(ev), Mch.gs(mc)), (em, (k, (vs_on, (mb_on, (b_on, (r_on, (hk, hon))))))))}})

def out.more.at(+bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +bank: Bool,
  +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +k: Nat, +m1: Mm.Buffers, +pc1: U32,
  +hk: L.Le(nf, k),
  em: {InsRun(nf, body, vs, st, ev, Nil{}) == Nt.Res.more{} : Nt.Res},
  at: AtF(ev, cl, bank, Mch.step0(mc, ev, k, m1), pc1)) ->
  ExecOut(bound, nf, ev, cl, body, vs, st, mc):
  out.more.on(bound, nf, ev, cl, body, vs, st, mc, k, hk, em,
    Is.at.cfg.on(Sure.Steps(k, Mch.cfg(mc), Env.most(ev)), m1, pc1,
      U32.from_nat(Fr.Fp(1n+Cal.sp(cl), Env.top(ev), bank)),
      U32.from_nat(Fr.Alt(1n+Cal.sp(cl), Env.top(ev), bank)),
      U32.from_nat(1n+Cal.sp(cl)), Env.two(ev), 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), at))

def out.trap(+b1: Nat, +bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch,
  +hle: L.Le(b1, bound),
  et: {InsRun(nf, body, vs, st, ev, Nil{}) == Nt.Res.trap{} : Nt.Res},
  tr: Is.TrapOut5(b1, Mch.cfg(mc), Env.qs(ev), Env.most(ev))) ->
  ExecOut(bound, nf, ev, cl, body, vs, st, mc):
  (+k, (+hk, hend)) = tr
  (Nil{}, Inr{Inr{Inl{(Is.open_all_true.nil(Env.most(ev), Mch.gs(mc)), (et, (k, (K.le.trans(k, b1, bound, hk, hle), hend))))}}})

def out.ret(+b1: Nat, +bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +w_out: Nt.Wd,
  +hle: L.Le(b1, bound),
  er: @+tail: List<&2, Bool> -> {InsRun(nf, body, vs, st, ev, tail) == Nt.Res.ret{w_out, St.nt(st, ev, tail)} : Nt.Res},
  rt: Is.RetOut5(b1, Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st),
    Nt.Wds.snoc(Cal.vs(cl), w_out), Cal.cs(cl), Cal.bank(cl), Cal.pc(cl),
    Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev))) ->
  ExecOut(bound, nf, ev, cl, body, vs, st, mc):
  (+k, (+m2, (+hk, (s3, (hsi2, at2))))) = rt
  (Nil{}, Inr{Inr{Inr{(w_out, (St.ws(st), (St.gs_r(st), (St.pg(st), (k, (m2, (Mch.gs(mc),
    ((K.le.trans(k, b1, bound, hk, hle), (Gw.grants.kept.same(Mch.gs(mc)), (Is.open_all_true.nil(Env.most(ev), Mch.gs(mc)), (s3, (hsi2, at2))))),
     er))))))))}}})

def out.lift_ex(+b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +nf2: Nat, +ev: Env, +cl: Cal,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +st: St, +st2: St, +mc: Mch, +k1: Nat, +m1: Mm.Buffers, +gs1: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(Mch.m(mc), m1),
  +hmore: L.Le(nf, Nat.add(k1, nf2)),
  +hgr1: Gw.GrantsKept(Mch.gs(mc), gs1), +ho1: Ic.OpenAllTrue(Md.Says(Env.most(ev)), Mch.gs(mc), oks1),
  erun: @+tail: List<&2, Bool> ->
    {InsRun(nf, body, vs, st, ev, List.append(&2, Bool, oks1, tail)) == InsRun(nf2, body2, vs2, st2, ev, tail) : Nt.Res},
  sub: ExecOut(b2, nf2, ev, cl, body2, vs2, st2, Mch.step(mc, ev, k1, m1, gs1))) ->
  ExecOut(bound, nf, ev, cl, body, vs, st, mc):
  match sub:
    case Tuple{+oks2, Inl{Tuple{ho2, ew}}}:
      (List.append(&2, Bool, oks1, oks2), Inl{(open_all.app(Env.most(ev), Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
        Equal.trans(Nt.Res, InsRun(nf, body, vs, st, ev, List.append(&2, Bool, oks1, oks2)),
          InsRun(nf2, body2, vs2, st2, ev, oks2), Nt.Res.wrong{}, erun(oks2), ew))})
    case Tuple{+oks2, Inr{Inl{Tuple{ho2, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, Tuple{hq, hon}}}}}}}}}}}}:
      (List.append(&2, Bool, oks1, oks2), Inr{Inl{(open_all.app(Env.most(ev), Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
        (Equal.trans(Nt.Res, InsRun(nf, body, vs, st, ev, List.append(&2, Bool, oks1, oks2)),
          InsRun(nf2, body2, vs2, st2, ev, oks2), Nt.Res.more{}, erun(oks2), em),
         (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
           (K.le.trans(nf, Nat.add(k1, nf2), Nat.add(k1, k2), hmore, Ct.le.add(k1, k1, nf2, k2, K.le.refl(k1), hk2)),
            (hq, Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, k2), Mch.cfg(mc), Env.most(ev)),
              Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), Md.Cfg.on{vs_on, mb_on, b_on, r_on},
              Hs.steps.add(k1, k2, Mch.cfg(mc), Env.most(ev)), hon))))))))))}})
    case Tuple{+oks2, Inr{Inr{Inl{Tuple{ho2, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (List.append(&2, Bool, oks1, oks2), Inr{Inr{Inl{(open_all.app(Env.most(ev), Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
        (Equal.trans(Nt.Res, InsRun(nf, body, vs, st, ev, List.append(&2, Bool, oks1, oks2)),
          InsRun(nf2, body2, vs2, st2, ev, oks2), Nt.Res.trap{}, erun(oks2), et),
         (Nat.add(k1, k2), (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
           Hs.stop.after(k1, k2, Mch.cfg(mc), Oc.Outcome.no_result{}, Env.qs(ev), Env.most(ev), hend)))))}}})
    case Tuple{+oks2, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws3, Tuple{+gs_r3, Tuple{+pg3, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr2, Tuple{ho2, Tuple{s3_2, Tuple{hsi2, at2}}}}}, er}}}}}}}}}}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      +sp0 = Cal.sp(cl)
      (oks, Inr{Inr{Inr{(w_out, (ws3, (gs_r3, (pg3, (Nat.add(k1, k2), (m2, (gs2,
        ((K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
          (Ss.grants.kept.trans(Mch.gs(mc), gs1, gs2, hgr1, hgr2),
           (open_all.app(Env.most(ev), Mch.gs(mc), gs1, oks1, oks2, hgr1, ho1, ho2),
            (same3.trans(Mch.m(mc), m1, m2, s3_2, s3_1),
             (hsi2,
              %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k1, k2), Mch.cfg(mc), Env.most(ev)),
                Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), Hs.steps.add(k1, k2, Mch.cfg(mc), Env.most(ev))) :
                Aw.At(_, m2, U32.add(Cal.pc(cl), 4), U32.from_nat(Fr.Fp(sp0, Env.top(ev), Cal.bank(cl))),
                  U32.from_nat(Fr.Alt(sp0, Env.top(ev), Cal.bank(cl))), U32.from_nat(sp0), Env.two(ev), 4294967295, gs2, Env.xs(ev), Env.qs(ev));
              at2))))),
         +tail =>
           Equal.trans(Nt.Res,
             InsRun(nf, body, vs, st, ev, List.append(&2, Bool, oks, tail)),
             InsRun(nf2, body2, vs2, st2, ev, List.append(&2, Bool, oks2, tail)),
             Nt.Res.ret{w_out, Nt.State{ws3, gs_r3, pg3, Md.Max(Env.most(ev)), tail}},
             (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, oks, tail), List.append(&2, Bool, oks1, List.append(&2, Bool, oks2, tail)), list.app.assoc(oks1, oks2, tail)) :
               {InsRun(nf, body, vs, st, ev, _) == InsRun(nf2, body2, vs2, st2, ev, List.append(&2, Bool, oks2, tail)) : Nt.Res};
              erun(List.append(&2, Bool, oks2, tail))),
             er(tail))))))))))}}})

def out.lift(+b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +nf2: Nat, +ev: Env, +cl: Cal,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +st: St, +st2: St, +mc: Mch, +k1: Nat, +m1: Mm.Buffers,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(Mch.m(mc), m1),
  +hmore: L.Le(nf, Nat.add(k1, nf2)),
  erun: @+oks: List<&2, Bool> -> {InsRun(nf, body, vs, st, ev, oks) == InsRun(nf2, body2, vs2, st2, ev, oks) : Nt.Res},
  sub: ExecOut(b2, nf2, ev, cl, body2, vs2, st2, Mch.step0(mc, ev, k1, m1))) ->
  ExecOut(bound, nf, ev, cl, body, vs, st, mc):
  out.lift_ex(b1, b2, bound, nf, nf2, ev, cl, body, body2, vs, vs2, st, st2, mc, k1, m1, Mch.gs(mc), Nil{},
    hle, hk1, s3_1, hmore, Gw.grants.kept.same(Mch.gs(mc)), Is.open_all_true.nil(Env.most(ev), Mch.gs(mc)), erun, sub)

def out.lift_grow(+b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +ev: Env, +cl: Cal,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +st: St, +st2: St, +mc: Mch, +k1: Nat, +m1: Mm.Buffers, +gs1: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +hle: L.Le(Nat.add(b1, b2), bound), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(Mch.m(mc), m1),
  +hgr1: Gw.GrantsKept(Mch.gs(mc), gs1), +ho1: Ic.OpenAllTrue(Md.Says(Env.most(ev)), Mch.gs(mc), oks1),
  erun: @+tail: List<&2, Bool> -> {InsRun(nf, body, vs, st, ev, List.append(&2, Bool, oks1, tail)) == InsRun(nf, body2, vs2, st2, ev, tail) : Nt.Res},
  sub: ExecOut(b2, nf, ev, cl, body2, vs2, st2, Mch.step(mc, ev, k1, m1, gs1))) ->
  ExecOut(bound, nf, ev, cl, body, vs, st, mc):
  out.lift_ex(b1, b2, bound, nf, nf, ev, cl, body, body2, vs, vs2, st, st2, mc, k1, m1, gs1, oks1,
    hle, hk1, s3_1, Li.le([nf, k1], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}), hgr1, ho1, erun, sub)

def out.weaken(+b1: Nat, +b2: Nat, +nf: Nat, +ev: Env, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch,
  +hle: L.Le(b1, b2), sub: ExecOut(b1, nf, ev, cl, body, vs, st, mc)) ->
  ExecOut(b2, nf, ev, cl, body, vs, st, mc):
  match sub:
    case Tuple{+oks, Inl{hw}}: (oks, Inl{hw})
    case Tuple{+oks, Inr{Inl{hm}}}: (oks, Inr{Inl{hm}})
    case Tuple{+oks, Inr{Inr{Inl{Tuple{ho, Tuple{et, Tuple{+k, Tuple{+hk, hend}}}}}}}}:
      (oks, Inr{Inr{Inl{(ho, (et, (k, (K.le.trans(k, b1, b2, hk, hle), hend))))}}})
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk, rest}, er}}}}}}}}}}}}:
      (oks, Inr{Inr{Inr{(w_out, (ws2, (gs_r2, (pg2, (k, (m2, (gs2, ((K.le.trans(k, b1, b2, hk, hle), rest), er))))))))}}})

# Into the code of f and back
# ---------------------------

def si.like(+ev: Env, +f: Nt.Fn, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +m: Mm.Buffers, h: SI(ev, cl, bank, vs, st, m)) -> SI(Env.at(ev, f), cl, bank, vs, st, m):
  (hi, rest) = h
  (Al.inv.like(Env.top(ev), Env.two(ev), Nt.State{St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), Nil{}}, vs, Cal.saved(cl), bank,
    Env.ps(ev), Env.ls(ev), Env.ms(ev), Re.Marks.at(Env.ms(ev), f), Al.like.at(Env.ms(ev), f), m, hi), rest)

def env_ok.like(+ev: Env, +f: Nt.Fn, +cl: Cal, +m: Mm.Buffers, +d: Nat, h: EnvOk(ev, cl, m, d)) -> EnvOk(Env.at(ev, f), cl, m, d):
  (hm, ((hv, (h8, (h24, (hl, (hk, (hb, (hd, hin))))))), rest)) = h
  +bs = Ls.Source.bodies(Env.c(ev))
  +eh = Re.host.at(Env.ms(ev), f)
  ((%eh : {Md.Has.host(Env.most(ev)) == _ : Bool}; hm), (((%eh : {Va.Program.is_valid(_, Rp.Source.program(~Tune.layout(), Env.c(ev)), Env.ds(ev)) == True{} : Bool}; hv), (h8, (h24, (hl, (hk, (Al.bodies.labels.like(bs, Env.ps(ev), Env.ls(ev), Env.ms(ev), Re.Marks.at(Env.ms(ev), f), hb),
    (hd, Al.source.like(Env.c(ev), f, Env.ps(ev), Env.ls(ev), Env.ms(ev), m, hin)))))))), rest))

def out.back(+b: Nat, +nf: Nat, +ev: Env, +f: Nt.Fn, +cl: Cal, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch,
  sub: ExecOut(b, nf, Env.at(ev, f), cl, body, vs, st, mc)) -> ExecOut(b, nf, ev, cl, body, vs, st, mc):
  match sub:
    case Tuple{+oks, Inl{hw}}: (oks, Inl{hw})
    case Tuple{+oks, Inr{Inl{hm}}}: (oks, Inr{Inl{hm}})
    case Tuple{+oks, Inr{Inr{Inl{ht}}}}: (oks, Inr{Inr{Inl{ht}}})
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{hk, Tuple{hg, Tuple{ho, Tuple{h3, Tuple{Tuple{hi, more}, hat}}}}}, er}}}}}}}}}}}}:
      (oks, Inr{Inr{Inr{(w_out, (ws2, (gs_r2, (pg2, (k, (m2, (gs2, ((hk, (hg, (ho, (h3, ((
        Al.inv.like(Env.top(ev), Env.two(ev), Nt.State{ws2, gs_r2, pg2, Md.Max(Env.most(ev)), Nil{}}, Nt.Wds.snoc(Cal.vs(cl), w_out), Cal.cs(cl), Cal.bank(cl),
          Env.ps(ev), Env.ls(ev), Re.Marks.at(Env.ms(ev), f), Env.ms(ev), Al.like.back(Env.ms(ev), f), m2, hi), more), hat))))), er))))))))}}})

def out.chain_call(+b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +ev: Env, +cl: Cal, +bank: Bool,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +st: St, +pc_call: U32, +mc: Mch, +k1: Nat, +m1: Mm.Buffers,
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, b_d)), bound), +hge1: L.Le(1n, k1), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(Mch.m(mc), m1),
  erun: @+oks: List<&2, Bool> ->
    {InsRun(1n+p, body, vs, st, ev, oks) ==
     Nt.Res.then(InsRun(p, body_f, vs_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))) : Nt.Res},
  sub_f: ExecOut(b_cal, p, ev, Cal.push(cl, pc_call, bank, vs), body_f, vs_args, st, Mch.step0(mc, ev, k1, m1)),
  cont_d: @+w_out: Nt.Wd -> @+st2: St -> @+k2: Nat -> @+m2: Mm.Buffers -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m1, m2) -> SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    AtF(ev, cl, bank, Mch.step(Mch.step0(mc, ev, k1, m1), ev, k2, m2, gs2), U32.add(pc_call, 4)) ->
    ExecOut(b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(Mch.step0(mc, ev, k1, m1), ev, k2, m2, gs2))) ->
  ExecOut(bound, 1n+p, ev, cl, body, vs, st, mc):
  match sub_f:
    case Tuple{+oks1, Inl{Tuple{ho1, ew}}}:
      (oks1, Inl{(ho1, Equal.trans(Nt.Res, InsRun(1n+p, body, vs, st, ev, oks1),
        Nt.Res.then(InsRun(p, body_f, vs_args, st, ev, oks1), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
        Nt.Res.wrong{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          InsRun(p, body_f, vs_args, st, ev, oks1), Nt.Res.wrong{}, ew)))})
    case Tuple{+oks1, Inr{Inl{Tuple{ho1, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, Tuple{hq, hon}}}}}}}}}}}}:
      (oks1, Inr{Inl{(ho1, (Equal.trans(Nt.Res, InsRun(1n+p, body, vs, st, ev, oks1),
        Nt.Res.then(InsRun(p, body_f, vs_args, st, ev, oks1), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
        Nt.Res.more{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          InsRun(p, body_f, vs_args, st, ev, oks1), Nt.Res.more{}, em)),
        (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
          (Ct.le.add(1n, k1, p, k2, hge1, hk2),
           (hq, Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, k2), Mch.cfg(mc), Env.most(ev)),
             Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), Md.Cfg.on{vs_on, mb_on, b_on, r_on},
             Hs.steps.add(k1, k2, Mch.cfg(mc), Env.most(ev)), hon))))))))))}})
    case Tuple{+oks1, Inr{Inr{Inl{Tuple{ho1, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (oks1, Inr{Inr{Inl{(ho1, (Equal.trans(Nt.Res, InsRun(1n+p, body, vs, st, ev, oks1),
        Nt.Res.then(InsRun(p, body_f, vs_args, st, ev, oks1), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
        Nt.Res.trap{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          InsRun(p, body_f, vs_args, st, ev, oks1), Nt.Res.trap{}, et)),
        (Nat.add(k1, k2),
          (K.le.trans(Nat.add(k1, k2), Nat.add(b1, Nat.add(b_cal, b_d)), bound,
            Li.le([k1, b1, k2, b_cal, b_d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}, (hk1, (hk2, Unit{})), {==}), hle),
           Hs.stop.after(k1, k2, Mch.cfg(mc), Oc.Outcome.no_result{}, Env.qs(ev), Env.most(ev), hend)))))}}})
    case Tuple{+oks1, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr1, Tuple{ho1, Tuple{+s3_2, Tuple{hsi2, at2}}}}}, er_f}}}}}}}}}}}}:
      +st2 : St = St{ws2, gs_r2, pg2}
      +k12 = Nat.add(k1, k2)
      sub_d = cont_d(w_out)(st2)(k2)(m2)(gs2)(s3_2)(hsi2)(at2)
      sub_d2 : ExecOut(b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(mc, ev, k12, m2, gs2)) =
        (%Equal.sym(Md.Cfg, Sure.Steps(k12, Mch.cfg(mc), Env.most(ev)), Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), Hs.steps.add(k1, k2, Mch.cfg(mc), Env.most(ev))) :
          ExecOut(b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch{_, m2, gs2}); sub_d)
      +hle_d = K.le.trans(Nat.add(Nat.add(b1, b_cal), b_d), Nat.add(b1, Nat.add(b_cal, b_d)), bound,
        Li.le([b1, b_cal, b_d], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==}), hle)
      out.lift_grow(Nat.add(b1, b_cal), b_d, bound, 1n+p, ev, cl, body, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k12, m2, gs2, oks1,
        hle_d, Ct.le.add(k1, b1, k2, b_cal, hk1, hk2), same3.trans(Mch.m(mc), m1, m2, s3_2, s3_1), hgr1, ho1,
        +tail => Equal.trans(Nt.Res, InsRun(1n+p, body, vs, st, ev, List.append(&2, Bool, oks1, tail)),
          Nt.Res.then(InsRun(p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          InsRun(1n+p, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, tail), erun(List.append(&2, Bool, oks1, tail)),
          Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
            InsRun(p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), Nt.Res.ret{w_out, St.nt(st2, ev, tail)}, er_f(tail))),
        sub_d2)

def out.chain_fix.ret_check(tb: Maybe<&2, Bool>,
  +b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +ev: Env, +cl: Cal, +bank: Bool,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins, +q0: Cd.Out,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +st: St, +st2: St, +w_out: Nt.Wd,
  +pc_call: U32, +kc_tr: U32, +mc: Mch, +k1: Nat, +k2: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +etb: {Nt.Test.run(Nt.Test.none{}, w_out, w_out) == tb : Maybe<&2, Bool>},
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound),
  +hk12: L.Le(Nat.add(k1, k2), Nat.add(b1, b_cal)), +s3_12: Bl.Same3(Mch.m(mc), m2),
  +hgr1: Gw.GrantsKept(Mch.gs(mc), gs2), +ho1: Ic.OpenAllTrue(Md.Says(Env.most(ev)), Mch.gs(mc), oks1),
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), Env.top(ev)),
  +hvs2_top: Li.Le(1n+Nv.Wds.length(Cal.vs(cl)), Env.top(ev)),
  +hsp: Li.Le(2n+Cal.sp(cl), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(Env.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(Env.n(ev))),
  hdat2: Dat(cl, m2),
  +hsi2: SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2),
  hb_tr2: Blk(ev, FixTr(Nv.Wds.length(vs), q0), m2, U32.add(pc_call, 4), kc_tr),
  at2: AtF(ev, cl, bank, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_call, 4)),
  erun: @+oks: List<&2, Bool> ->
    {InsRun(1n+p, body, vs, st, ev, oks) ==
     Nt.Res.need(InsRun(p, body_f, vs_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))) : Nt.Res},
  er_f: @+tail: List<&2, Bool> ->
    {InsRun(p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)) == Nt.Res.ret{w_out, St.nt(st2, ev, tail)} : Nt.Res},
  cont_d: @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 ->
    Bl.Same3(m2, m3) -> SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m3) -> Blk(ev, q0, m3, pc3, kc3) ->
    AtF(ev, cl, bank, Mch.step(Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2), ev, k3, m3, gs2), pc3) ->
    ExecOut(b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2), ev, k3, m3, gs2))) ->
  ExecOut(bound, 1n+p, ev, cl, body, vs, st, mc):
  match tb etb:
    case None{} enone:
      +er_f0 : {InsRun(p, body_f, vs_args, st, ev, oks1) == Nt.Res.ret{w_out, St.nt(st2, ev, Nil{})} : Nt.Res} =
        (%K.app.nil(Bool, oks1) : {InsRun(p, body_f, vs_args, st, ev, _) == Nt.Res.ret{w_out, St.nt(st2, ev, Nil{})} : Nt.Res}; er_f(Nil{}))
      (oks1, Inl{(ho1, K.trans3(Nt.Res, InsRun(1n+p, body, vs, st, ev, oks1),
        Nt.Res.need(InsRun(p, body_f, vs_args, st, ev, oks1), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
        Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, St.nt(st2, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
        Nt.Res.wrong{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          InsRun(p, body_f, vs_args, st, ev, oks1), Nt.Res.ret{w_out, St.nt(st2, ev, Nil{})}, er_f0),
        Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.need.if(z, w_out, St.nt(st2, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          Nt.Test.run(Nt.Test.none{}, w_out, w_out), None{}, enone)))})
    case Some{True{}} +etrue:
      with.ret5(4n, ev, cl, Nt.Status.none(), st2, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2),
        ExecOut(bound, 1n+p, ev, cl, body, vs, st, mc),
        Is.step.fix.none_check(Env.n(ev), Env.top(ev), St.ws(st2), St.gs_r(st2), St.pg(st2), vs, w_out,
          Cal.pc(cl), Cal.bank(cl), Cal.vs(cl), Cal.cs(cl), bank, q0, True{},
          Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), m2, U32.add(pc_call, 4), kc_tr, 4294967295,
          gs2, Env.xs(ev), Env.qs(ev), Env.most(ev), hvs_top, hvs2_top, hsp, hbool, hu, etrue, hdat2, hsi2, hb_tr2, at2),
        +k3 => +m3 => +hk3 => s3_3 => hsi3 => at3 =>
          +k12 = Nat.add(k1, k2)
          +sp0 = Cal.sp(cl)
          +hk_tot = K.le.trans(Nat.add(k12, k3), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([k12, b1, b_cal, k3, b_d], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.Two{Li.E.v{3n}, Li.E.k{4n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{4n}, Li.E.v{4n}}}}, (hk12, (hk3, Unit{})), {==}), hle)
          (oks1, Inr{Inr{Inr{(Nt.Status.none(), (St.ws(st2), (St.gs_r(st2), (St.pg(st2), (Nat.add(k12, k3), (m3, (gs2,
            ((hk_tot, (hgr1, (ho1, (same3.trans(Mch.m(mc), m2, m3, s3_3, s3_12),
              (hsi3,
               %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k12, k3), Mch.cfg(mc), Env.most(ev)),
                 Sure.Steps(k3, Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), Env.most(ev)),
                 steps.add2(k1, k2, k3, Mch.cfg(mc), Env.most(ev))) :
                 Aw.At(_, m3, U32.add(Cal.pc(cl), 4), U32.from_nat(Fr.Fp(sp0, Env.top(ev), Cal.bank(cl))),
                   U32.from_nat(Fr.Alt(sp0, Env.top(ev), Cal.bank(cl))), U32.from_nat(sp0), Env.two(ev), 4294967295, gs2, Env.xs(ev), Env.qs(ev));
               at3))))),
             +tail => K.trans3(Nt.Res, InsRun(1n+p, body, vs, st, ev, List.append(&2, Bool, oks1, tail)),
               Nt.Res.need(InsRun(p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
               Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, St.nt(st2, ev, tail), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
               Nt.Res.ret{Nt.Status.none(), St.nt(st2, ev, tail)}, erun(List.append(&2, Bool, oks1, tail)),
               Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
                 InsRun(p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), Nt.Res.ret{w_out, St.nt(st2, ev, tail)}, er_f(tail)),
               Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.need.if(z, w_out, St.nt(st2, ev, tail), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
                 Nt.Test.run(Nt.Test.none{}, w_out, w_out), Some{True{}}, etrue))))))))))}}}))
    case Some{False{}} +efalse:
      with.step5(2n, ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, q0, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2),
        ExecOut(bound, 1n+p, ev, cl, body, vs, st, mc),
        Is.step.fix.none_check(Env.n(ev), Env.top(ev), St.ws(st2), St.gs_r(st2), St.pg(st2), vs, w_out,
          Cal.pc(cl), Cal.bank(cl), Cal.vs(cl), Cal.cs(cl), bank, q0, False{},
          Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), m2, U32.add(pc_call, 4), kc_tr, 4294967295,
          gs2, Env.xs(ev), Env.qs(ev), Env.most(ev), hvs_top, hvs2_top, hsp, hbool, hu, efalse, hdat2, hsi2, hb_tr2, at2),
        +k3 => +m3 => +pc3 => +kc3 => +hk3 => +s3_3 => hb3 => hsi3 => at3 =>
          +k123 = Nat.add(Nat.add(k1, k2), k3)
          sub_d = cont_d(k3)(m3)(pc3)(kc3)(s3_3)(hsi3)(hb3)(at3)
          sub_d2 : ExecOut(b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(mc, ev, k123, m3, gs2)) =
            (%Equal.sym(Md.Cfg, Sure.Steps(k123, Mch.cfg(mc), Env.most(ev)),
              Sure.Steps(k3, Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), Env.most(ev)),
              steps.add2(k1, k2, k3, Mch.cfg(mc), Env.most(ev))) :
              ExecOut(b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch{_, m3, gs2}); sub_d)
          +hle_d = K.le.trans(Nat.add(Nat.add(Nat.add(b1, b_cal), 4n), b_d), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([b1, b_cal, b_d], [], Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{4n}}, Li.E.v{2n}},
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.v{2n}}}}, Unit{}, {==}), hle)
          out.lift_grow(Nat.add(Nat.add(b1, b_cal), 4n), b_d, bound, 1n+p, ev, cl, body, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k123, m3, gs2, oks1,
            hle_d, Ct.le.add(Nat.add(k1, k2), Nat.add(b1, b_cal), k3, 4n, hk12, K.le.trans(k3, 2n, 4n, hk3, {==})),
            same3.trans(Mch.m(mc), m2, m3, s3_3, s3_12), hgr1, ho1,
            +tail => K.trans3(Nt.Res, InsRun(1n+p, body, vs, st, ev, List.append(&2, Bool, oks1, tail)),
              Nt.Res.need(InsRun(p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
              Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w_out, w_out), w_out, St.nt(st2, ev, tail), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
              InsRun(1n+p, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, tail), erun(List.append(&2, Bool, oks1, tail)),
              Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
                InsRun(p, body_f, vs_args, st, ev, List.append(&2, Bool, oks1, tail)), Nt.Res.ret{w_out, St.nt(st2, ev, tail)}, er_f(tail)),
              Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.need.if(z, w_out, St.nt(st2, ev, tail), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
                Nt.Test.run(Nt.Test.none{}, w_out, w_out), Some{False{}}, efalse)),
            sub_d2))

def out.chain_fix(+b1: Nat, +b_cal: Nat, +b_d: Nat, +bound: Nat, +p: Nat, +ev: Env, +cl: Cal, +bank: Bool,
  +body: Nt.Ins, +body_f: Nt.Ins, +d_ins: Nt.Ins, +q0: Cd.Out,
  +vs: List<&2, Nt.Wd>, +vs_args: List<&2, Nt.Wd>, +st: St, +pc_call: U32, +kc_tr: U32, +mc: Mch, +k1: Nat, +m1: Mm.Buffers,
  +hle: L.Le(Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound),
  +hge1: L.Le(1n, k1), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(Mch.m(mc), m1),
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), Env.top(ev)),
  +hvs2_top: Li.Le(1n+Nv.Wds.length(Cal.vs(cl)), Env.top(ev)),
  +hsp: Li.Le(2n+Cal.sp(cl), Nu.n16()), +hbool: Ln.Bools(Ex.Nums.ls(Env.n(ev))), +hu: Ln.Inj(Ex.Nums.ls(Env.n(ev))),
  hdat1: Dat(cl, m1), hb_tr1: Blk(ev, FixTr(Nv.Wds.length(vs), q0), m1, U32.add(pc_call, 4), kc_tr),
  erun: @+oks: List<&2, Bool> ->
    {InsRun(1n+p, body, vs, st, ev, oks) ==
     Nt.Res.need(InsRun(p, body_f, vs_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))) : Nt.Res},
  sub_f: ExecOut(b_cal, p, ev, Cal.push(cl, pc_call, bank, vs), body_f, vs_args, st, Mch.step0(mc, ev, k1, m1)),
  cont_d: @+w_out: Nt.Wd -> @+st2: St -> @+k2: Nat -> @+k3: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m1, m2) -> Bl.Same3(m2, m3) -> SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m3) -> Blk(ev, q0, m3, pc3, kc3) ->
    AtF(ev, cl, bank, Mch.step(Mch.step(Mch.step0(mc, ev, k1, m1), ev, k2, m2, gs2), ev, k3, m3, gs2), pc3) ->
    ExecOut(b_d, 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(Mch.step(Mch.step0(mc, ev, k1, m1), ev, k2, m2, gs2), ev, k3, m3, gs2))) ->
  ExecOut(bound, 1n+p, ev, cl, body, vs, st, mc):
  match sub_f:
    case Tuple{+oks1, Inl{Tuple{ho1, ew}}}:
      (oks1, Inl{(ho1, Equal.trans(Nt.Res, InsRun(1n+p, body, vs, st, ev, oks1),
        Nt.Res.need(InsRun(p, body_f, vs_args, st, ev, oks1), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
        Nt.Res.wrong{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          InsRun(p, body_f, vs_args, st, ev, oks1), Nt.Res.wrong{}, ew)))})
    case Tuple{+oks1, Inr{Inl{Tuple{ho1, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, Tuple{hq, hon}}}}}}}}}}}}:
      (oks1, Inr{Inl{(ho1, (Equal.trans(Nt.Res, InsRun(1n+p, body, vs, st, ev, oks1),
        Nt.Res.need(InsRun(p, body_f, vs_args, st, ev, oks1), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
        Nt.Res.more{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          InsRun(p, body_f, vs_args, st, ev, oks1), Nt.Res.more{}, em)),
        (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
          (Ct.le.add(1n, k1, p, k2, hge1, hk2),
           (hq, Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, k2), Mch.cfg(mc), Env.most(ev)),
             Sure.Steps(k2, Sure.Steps(k1, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), Md.Cfg.on{vs_on, mb_on, b_on, r_on},
             Hs.steps.add(k1, k2, Mch.cfg(mc), Env.most(ev)), hon))))))))))}})
    case Tuple{+oks1, Inr{Inr{Inl{Tuple{ho1, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (oks1, Inr{Inr{Inl{(ho1, (Equal.trans(Nt.Res, InsRun(1n+p, body, vs, st, ev, oks1),
        Nt.Res.need(InsRun(p, body_f, vs_args, st, ev, oks1), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
        Nt.Res.trap{}, erun(oks1),
        Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          InsRun(p, body_f, vs_args, st, ev, oks1), Nt.Res.trap{}, et)),
        (Nat.add(k1, k2),
          (K.le.trans(Nat.add(k1, k2), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([k1, b1, k2, b_cal, b_d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
              Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.k{4n}, Li.E.v{4n}}}}, (hk1, (hk2, Unit{})), {==}), hle),
           Hs.stop.after(k1, k2, Mch.cfg(mc), Oc.Outcome.no_result{}, Env.qs(ev), Env.most(ev), hend)))))}}})
    case Tuple{+oks1, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr1, Tuple{ho1, Tuple{+s3_2, Tuple{hsi2, at2}}}}}, er_f}}}}}}}}}}}}:
      +st2 : St = St{ws2, gs_r2, pg2}
      out.chain_fix.ret_check(Nt.Test.run(Nt.Test.none{}, w_out, w_out),
        b1, b_cal, b_d, bound, p, ev, cl, bank, body, body_f, d_ins, q0, vs, vs_args, st, st2, w_out,
        pc_call, kc_tr, mc, k1, k2, m2, gs2, oks1, {==}, hle, Ct.le.add(k1, b1, k2, b_cal, hk1, hk2),
        same3.trans(Mch.m(mc), m1, m2, s3_2, s3_1), hgr1, ho1, hvs_top, hvs2_top, hsp, hbool, hu,
        dat.same3(cl, m1, m2, s3_2, hdat1), hsi2,
        Bl.block.same3(Ex.Out.xs(FixTr(Nv.Wds.length(vs), q0)), Env.n(ev), m1, m2, U32.add(pc_call, 4), kc_tr, s3_2, hb_tr1),
        at2, erun, er_f,
        +k3 => +m3 => +pc3 => +kc3 => s3_3 => hsi3 => hb3 => at3 => cont_d(w_out)(st2)(k2)(k3)(m2)(m3)(pc3)(kc3)(gs2)(s3_2)(s3_3)(hsi3)(hb3)(at3))

def exec.step_go.peel(+q0: Cd.Out, +m0: Cd.Out, +ev: Env, +cl: Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +k: Nat, +m1: Mm.Buffers,
  +hk: L.Le(k, 2n), +s3: Bl.Same3(Mch.m(mc), m1), +hsi1: SI(ev, cl, bank, vs, st, m1),
  at1: AtF(ev, cl, bank, Mch.step0(mc, ev, k, m1), Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0))),
  peel: Sigma<&2, &2, U32, kc1 => Blk(ev, q0, m1, Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), kc1)>) ->
  Step5R(2n, ev, cl, bank, vs, st, q0, mc):
  (+kc1, hbq1) = peel
  (k, (m1, (Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), (kc1, (hk, (s3, (hbq1, (hsi1, at1))))))))

def exec.step_go.of(+q0: Cd.Out, +m0: Cd.Out, +ev: Env, +cl: Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32,
  pmq: Ex.Peel(m0, q0), +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  +hb: Blk(ev, Cd.Go(Cd.Out.count(q0), m0), Mch.m(mc), pc, kc),
  jr: Ex.JumpRes(Env.n(ev), Env.top(ev), Env.two(ev), St.nt(st, ev, Nil{}), vs, Cal.saved(cl), bank,
    Ex.JumpTarget(pc, Cd.Out.count(Cd.Go(Cd.Out.count(q0), m0)), Cd.Out.count(q0)), 2n,
    Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev))) ->
  Step5R(2n, ev, cl, bank, vs, st, q0, mc):
  (+k, (+m1, (hk, (+s3, (sm, (_, (_, (hi1, at1)))))))) = jr
  +go_o = Cd.Go(Cd.Out.count(q0), m0)
  +hsi1 = Is.state_inv.of_exp(Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)),
    vs, vs, Cal.saved(cl), bank, Mch.m(mc), m1, Env.most(ev), sm, hi1, hsi)
  +hb1 = Bl.block.same3(Ex.Out.xs(go_o), Env.n(ev), Mch.m(mc), m1, pc, kc, s3, hb)
  exec.step_go.peel(q0, m0, ev, cl, bank, vs, st, mc, pc, k, m1, hk, s3, hsi1, at1,
    Ex.peel.trans(go_o, m0, q0, Ex.peel.go(Cd.Out.count(q0), m0), pmq)(Env.n(ev))(m1)(pc)(kc)(hb1))

def exec.step_go(+q0: Cd.Out, +m0: Cd.Out, +ev: Env, +cl: Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32,
  +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)), +htop: Li.Le(1n, Env.top(ev)), +hsp: Li.Le(2n+Cal.sp(cl), Nu.n16()),
  pmq: Ex.Peel(m0, q0), +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  +hb: Blk(ev, Cd.Go(Cd.Out.count(q0), m0), Mch.m(mc), pc, kc), at: AtF(ev, cl, bank, mc, pc)) ->
  Step5R(2n, ev, cl, bank, vs, st, q0, mc):
  exec.step_go.of(q0, m0, ev, cl, bank, vs, st, mc, pc, kc, pmq, hsi, hb,
    Ex.go.step(Cd.Out.count(q0), m0, Env.n(ev), Env.top(ev), Env.two(ev), St.nt(st, ev, Nil{}), vs, Cal.saved(cl), bank,
      Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev),
      Ic.state_inv.gs8(Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), vs, Cal.saved(cl), bank, Mch.m(mc), Env.most(ev), hsi),
      hvs_top, htop, hsp,
      Ic.state_inv.inv(Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), vs, Cal.saved(cl), bank, Mch.m(mc), Env.most(ev), hsi), hb, at))

def step5.to_out(+b1: Nat, +b2: Nat, +bound: Nat, +nf: Nat, +ev: Env, +cl: Cal, +bank: Bool,
  +body: Nt.Ins, +body2: Nt.Ins, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +st: St, +st2: St,
  +r: Cd.Out, +mc: Mch, +hle: L.Le(Nat.add(b1, b2), bound),
  erun: @+oks: List<&2, Bool> -> {InsRun(nf, body, vs, st, ev, oks) == InsRun(nf, body2, vs2, st2, ev, oks) : Nt.Res},
  st5: Step5R(b1, ev, cl, bank, vs2, st2, r, mc),
  go: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(Mch.m(mc), m1) -> Blk(ev, r, m1, pc1, kc1) -> SI(ev, cl, bank, vs2, st2, m1) ->
    AtF(ev, cl, bank, Mch.step0(mc, ev, k1, m1), pc1) ->
    ExecOut(b2, nf, ev, cl, body2, vs2, st2, Mch.step0(mc, ev, k1, m1))) ->
  ExecOut(bound, nf, ev, cl, body, vs, st, mc):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))) = st5
  out.lift(b1, b2, bound, nf, nf, ev, cl, body, body2, vs, vs2, st, st2, mc, k1, m1, hle, hk1, s3_1,
    Li.le([nf, k1], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}), erun,
    go(k1)(m1)(pc1)(kc1)(s3_1)(hb1)(hsi1)(at1))

# Section 3: Fuel-Independent `Nt.Ins.run` Unfoldings & `Nt.Wd` Splitters
# -----------------------------------------------------------------------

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

def ins.run.fix.none(nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins,
  +ls: List<&2, Nt.Wd>, +st: St, +ev: Env, +oks: List<&2, Bool>,
  h: {TestRun(o, x, y, ls, st) == None{} : Maybe<&2, Bool>}) ->
  {InsRun(nf, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, st, ev, oks) == Nt.Res.wrong{} : Nt.Res}:
  match nf:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(a, ls, st), w => InsRun(0n, d, Nt.Wds.snoc(ls, w), st, ev, oks), _ => Nt.Res.more{}),
        TestRun(o, x, y, ls, st), None{}, h)
    case 1n+p:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(a, ls, st), w => InsRun(1n+p, d, Nt.Wds.snoc(ls, w), st, ev, oks),
        _ => Nt.Res.words(ExpsRun(es, ls, st), +ws0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws0)),
          b => Nt.Res.need(InsRun(p, b, ws0, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Env.fs(ev)))))),
        TestRun(o, x, y, ls, st), None{}, h)

def ins.run.fix.true(nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins,
  +ls: List<&2, Nt.Wd>, +st: St, +ev: Env, +oks: List<&2, Bool>,
  h: {TestRun(o, x, y, ls, st) == Some{True{}} : Maybe<&2, Bool>}) ->
  {InsRun(nf, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, st, ev, oks) ==
   Nt.Res.word(ExpRun(a, ls, st), w => InsRun(nf, d, Nt.Wds.snoc(ls, w), st, ev, oks)) : Nt.Res}:
  match nf:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(a, ls, st), w => InsRun(0n, d, Nt.Wds.snoc(ls, w), st, ev, oks), _ => Nt.Res.more{}),
        TestRun(o, x, y, ls, st), Some{True{}}, h)
    case 1n+p:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(a, ls, st), w => InsRun(1n+p, d, Nt.Wds.snoc(ls, w), st, ev, oks),
        _ => Nt.Res.words(ExpsRun(es, ls, st), +ws0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws0)),
          b => Nt.Res.need(InsRun(p, b, ws0, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Env.fs(ev)))))),
        TestRun(o, x, y, ls, st), Some{True{}}, h)

# Generic `Nt.Wd` splitters via `Nv.wd.at.f`
def wd.split.num(w: Nt.Wd, -R: Type, -f: Nt.Wd -> R, -d: R,
  e: {Nv.wd.sees(R, Nv.wd.mask_f(Nu.n16(), R, f, _ => d)) == Nv.wd.sees(R, Nv.wd.def_f(R, _ => d)) : Nt.Wd -> R -> Type}) ->
  Either<&2, &2, Sigma<&2, &2, Nat, k => {w == Nt.Wd.num{k} : Nt.Wd}>, {f(w) == d : R}>:
  Nv.wd.at.f(Nu.n16(), R, w, f, _ => d, u => r => Either<&2, &2, Sigma<&2, &2, Nat, k => {u == Nt.Wd.num{k} : Nt.Wd}>, {r == d : R}>,
    _ => Inr{{==}}, e, +k => Inl{(k, {==})})

def wd.split.adr(w: Nt.Wd, -R: Type, -f: Nt.Wd -> R, -d: R,
  e: {Nv.wd.sees(R, Nv.wd.mask_f(15n, R, f, _ => d)) == Nv.wd.sees(R, Nv.wd.def_f(R, _ => d)) : Nt.Wd -> R -> Type}) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a => {w == Nt.Wd.adr{a} : Nt.Wd}>, {f(w) == d : R}>:
  Nv.wd.at.f(15n, R, w, f, _ => d, u => r => Either<&2, &2, Sigma<&2, &2, Nat, a => {u == Nt.Wd.adr{a} : Nt.Wd}>, {r == d : R}>,
    _ => Inr{{==}}, e, +a => Inl{(a, {==})})

def maybe.split.lift(-A: Data, +w: Nt.Wd, -g: A -> Nt.Wd, -Q: Data,
  h: Either<&2, &2, Sigma<&2, &2, A, k => {w == g(k) : Nt.Wd}>, Q>) ->
  Either<&2, &2, Sigma<&2, &2, A, k => {Some{w} == Some{g(k)} : Maybe<&2, Nt.Wd>}>, Q>:
  match h:
    case Inl{Tuple{+k, ew}}: Inl{(k, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, z => Some{z}, w, g(k), ew))}
    case Inr{er}: Inr{er}

def res.num.split(m: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res) ->
  Either<&2, &2, Sigma<&2, &2, Nat, k => {m == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}>, {Nt.Res.num(m, f) == Nt.Res.wrong{} : Nt.Res}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}: maybe.split.lift(Nat, w, k => Nt.Wd.num{k}, {Nt.Res.num(Some{w}, f) == Nt.Res.wrong{} : Nt.Res},
      wd.split.num(w, Nt.Res, x => Nt.Res.num(Some{x}, f), Nt.Res.wrong{}, {==}))

def res.byte.n(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res) ->
  Either<&2, &2, Sigma<&2, &2, Word(8n), b0 => {Nt.Wd.word{n, b} == Nt.Wd.word{8n, b0} : Nt.Wd}>,
    {Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f) == Nt.Res.wrong{} : Nt.Res}>:
  match n b:
    case 0n _: Inr{{==}}
    case 1n _: Inr{{==}}
    case 2n _: Inr{{==}}
    case 3n _: Inr{{==}}
    case 4n _: Inr{{==}}
    case 5n _: Inr{{==}}
    case 6n _: Inr{{==}}
    case 7n _: Inr{{==}}
    case 8n +b0: Inl{(b0, {==})}
    case 9n+_ _: Inr{{==}}

def res.byte.split(m: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res) ->
  Either<&2, &2, Sigma<&2, &2, Word(8n), b => {m == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}>, {Nt.Res.byte(m, f) == Nt.Res.wrong{} : Nt.Res}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}:
      maybe.split.lift(Word(8n), w, b => Nt.Wd.word{8n, b}, {Nt.Res.byte(Some{w}, f) == Nt.Res.wrong{} : Nt.Res},
        Nv.wd.at.f(8n, Nt.Res, w, x => Nt.Res.byte(Some{x}, f), _ => Nt.Res.wrong{},
          u => r => Either<&2, &2, Sigma<&2, &2, Word(8n), b => {u == Nt.Wd.word{8n, b} : Nt.Wd}>, {r == Nt.Res.wrong{} : Nt.Res}>,
          _ => Inr{{==}}, {==}, +n => +b => res.byte.n(n, b, f)))

def flat.get.split(+fm: Nt.Wd, m: Maybe<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => {m == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.get(fm, m) == None{} : Maybe<&2, Nt.Wd>}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}: maybe.split.lift(Nat, w, a => Nt.Wd.adr{a}, {Nt.Flat.get(fm, Some{w}) == None{} : Maybe<&2, Nt.Wd>},
      wd.split.adr(w, Maybe<&2, Nt.Wd>, x => Nt.Flat.get(fm, Some{x}), None{}, {==}))

def flat.set.split(+fm: Nt.Wd, m: Maybe<&2, Nt.Wd>, +ew: Nt.Wd) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => {m == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.set(fm, m, ew) == None{} : Maybe<&2, Nt.Wd>}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}: maybe.split.lift(Nat, w, a => Nt.Wd.adr{a}, {Nt.Flat.set(fm, Some{w}, ew) == None{} : Maybe<&2, Nt.Wd>},
      wd.split.adr(w, Maybe<&2, Nt.Wd>, x => Nt.Flat.set(fm, Some{x}, ew), None{}, {==}))

def wd.place.split.mx(+a0: Nat, mx: Maybe<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, off => {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>}>, {Nt.Wd.place(Some{Nt.Wd.adr{a0}}, mx) == None{} : Maybe<&2, Nt.Place>}>:
  match mx:
    case None{}: Inr{{==}}
    case Some{+w}: maybe.split.lift(Nat, w, k => Nt.Wd.num{k}, {Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{w}) == None{} : Maybe<&2, Nt.Place>},
      wd.split.num(w, Maybe<&2, Nt.Place>, x => Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{x}), None{}, {==}))

def with.split(-A: Data, -P: @-x: A -> Data, -B: Data, R: Type,
  e: Either<&2, &2, Sigma<&2, &2, A, P>, B>,
  fl: @+a: A -> P(a) -> R, fr: B -> R) -> R:
  match e:
    case Inl{Tuple{+a, p}}: fl(a)(p)
    case Inr{b}: fr(b)

def with.split2(-A: Data, -B: Data, -P: @-x: A -> @-y: B -> Data, -E: Data, R: Type,
  e: Either<&2, &2, Sigma<&2, &2, A, a => Sigma<&2, &2, B, b => P(a)(b)>>, E>,
  fl: @+a: A -> @+b: B -> P(a)(b) -> R, fr: E -> R) -> R:
  match e:
    case Inl{Tuple{+a, Tuple{+b, p}}}: fl(a)(b)(p)
    case Inr{err}: fr(err)

def wd.place.split.of(+wa: Nt.Wd, +mx: Maybe<&2, Nt.Wd>,
  ha: Either<&2, &2, Sigma<&2, &2, Nat, a0 => {wa == Nt.Wd.adr{a0} : Nt.Wd}>, {Nt.Wd.place(Some{wa}, mx) == None{} : Maybe<&2, Nt.Place>}>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => Sigma<&2, &2, Nat, off => K.P2({Some{wa} == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}, {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Nt.Wd.place(Some{wa}, mx) == None{} : Maybe<&2, Nt.Place>}>:
  match ha:
    case Inr{er}: Inr{er}
    case Inl{Tuple{+a0, +ewa}}:
      with.split(Nat, off => {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
        {Nt.Wd.place(Some{Nt.Wd.adr{a0}}, mx) == None{} : Maybe<&2, Nt.Place>},
        Either<&2, &2, Sigma<&2, &2, Nat, a1 => Sigma<&2, &2, Nat, off => K.P2({Some{wa} == Some{Nt.Wd.adr{a1}} : Maybe<&2, Nt.Wd>}, {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
          {Nt.Wd.place(Some{wa}, mx) == None{} : Maybe<&2, Nt.Place>}>,
        wd.place.split.mx(a0, mx),
        +off => emx => Inl{(a0, (off, (Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, z => Some{z}, wa, Nt.Wd.adr{a0}, ewa), emx)))},
        er => Inr{Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Some{wa}, mx), Nt.Wd.place(Some{Nt.Wd.adr{a0}}, mx), None{},
          Equal.cong(Nt.Wd, Maybe<&2, Nt.Place>, z => Nt.Wd.place(Some{z}, mx), wa, Nt.Wd.adr{a0}, ewa), er)})

def wd.place.split(ma: Maybe<&2, Nt.Wd>, +mx: Maybe<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => Sigma<&2, &2, Nat, off => K.P2({ma == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}, {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Nt.Wd.place(ma, mx) == None{} : Maybe<&2, Nt.Place>}>:
  match ma:
    case None{}: Inr{{==}}
    case Some{+wa}: wd.place.split.of(wa, mx, wd.split.adr(wa, Maybe<&2, Nt.Place>, x => Nt.Wd.place(Some{x}, mx), None{}, {==}))

def state.cell.gs.split(gs_r: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +ct: Nt.Cell, +vals: List<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, h => Sigma<&2, &2, List<&2, Nt.Wd>, gs_rest => {gs_r == Con{Nt.Wd.adr{h}, gs_rest} : List<&2, Nt.Wd>}>>,
    {Nt.State.cell(Nt.State{ws, gs_r, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>:
  match gs_r:
    case Nil{}: Inr{{==}}
    case Con{+w, +gs_rest}:
      with.split(Nat, h0 => {w == Nt.Wd.adr{h0} : Nt.Wd},
        {Nt.State.cell(Nt.State{ws, Con{w, gs_rest}, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made},
        Either<&2, &2, Sigma<&2, &2, Nat, h => Sigma<&2, &2, List<&2, Nt.Wd>, gs_r0 => {Con{w, gs_rest} == Con{Nt.Wd.adr{h}, gs_r0} : List<&2, Nt.Wd>}>>,
          {Nt.State.cell(Nt.State{ws, Con{w, gs_rest}, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>,
        wd.split.adr(w, Nt.Made, x => Nt.State.cell(Nt.State{ws, Con{x, gs_rest}, pg, max, oks}, ct, vals), Nt.Made.wrong{}, {==}),
        +h0 => ew => Inl{(h0, (gs_rest, Equal.cong(Nt.Wd, List<&2, Nt.Wd>, z => Con{z, gs_rest}, w, Nt.Wd.adr{h0}, ew)))},
        er => Inr{er})

# Section 4: Per-Instruction Handlers (Bundled Contexts)
# ------------------------------------------------------

def GoSnoc(+nf: Nat, +d_ins: Nt.Ins, +r: Cd.Out, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +mc: Mch) -> Type:
  @+w: Nt.Wd -> @+st2: St -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> @+gs1: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(Mch.m(mc), m1) -> PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w), m1, pc1, kc1) ->
    SI(ev, cl, bank, Nt.Wds.snoc(vs, w), st2, m1) -> AtF(ev, cl, bank, Mch.step(mc, ev, k1, m1, gs1), pc1) ->
    ExecOut(InsBound(nf, d_ins, Env.fs(ev)), nf, ev, cl, d_ins, Nt.Wds.snoc(vs, w), st2, Mch.step(mc, ev, k1, m1, gs1))

def GoSame(+nf: Nat, +d_ins: Nt.Ins, +r: Cd.Out, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +mc: Mch) -> Type:
  @+st2: St -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(Mch.m(mc), m1) -> PostOut(ev, Cd.Ins.code(d_ins, Nv.Wds.length(vs), r), m1, pc1, kc1) ->
    SI(ev, cl, bank, vs, st2, m1) -> AtF(ev, cl, bank, Mch.step0(mc, ev, k1, m1), pc1) ->
    ExecOut(InsBound(nf, d_ins, Env.fs(ev)), nf, ev, cl, d_ins, vs, st2, Mch.step0(mc, ev, k1, m1))

def GoCallee(+p: Nat, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +u: Nat) -> Type:
  @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    EnvOk(ev, Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev))) ->
    CodeOk(Env.at(ev, Nt.Fn.rt{u}), body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, ws_args, m1, U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev))) ->
    SI(ev, Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st, m1) ->
    AtF(ev, Cal.push(cl, pc_c, bank, vs), False{}, Mch.step0(mc, ev, k1, m1), U32.add(at_f, 1)) ->
    ExecOut(InsBound(p, body_f, Env.fs(ev)), p, ev, Cal.push(cl, pc_c, bank, vs), body_f, ws_args, st, Mch.step0(mc, ev, k1, m1))

def GoTail(+p: Nat, +ev: Env, +cl: Cal, +bank: Bool, +st: St, +mc: Mch) -> Type:
  @+ws_args: List<&2, Nt.Wd> -> @+g: Nt.Fn -> @+body_g: Nt.Ins -> @+at_g: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_g: U32 ->
    EnvOk(ev, cl, m1, Nt.Fn.depth(g, Env.ds(ev))) ->
    CodeOk(Env.at(ev, g), body_g, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, ws_args, m1, U32.add(at_g, 1), kc_g, Nt.Fn.depth(g, Env.ds(ev))) ->
    SI(ev, cl, Bool.not(bank), ws_args, st, m1) ->
    AtF(ev, cl, Bool.not(bank), Mch.step0(mc, ev, k1, m1), U32.add(at_g, 1)) ->
    ExecOut(InsBound(p, body_g, Env.fs(ev)), p, ev, cl, body_g, ws_args, st, Mch.step0(mc, ev, k1, m1))

# 4.1 exec.let
def exec.let.of(me: Maybe<&2, Nt.Wd>, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {ExpRun(e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw: Iwo(ev, Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Exp.put(e, Nv.Wds.length(vs), Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.let{e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.let{e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.let{e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.let{e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.let{e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(e, vs, st), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.let(nf, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            ExpRun(e, vs, st), None{}, enone)))
    case Some{+w} +esome:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +_tu11 = Ex.out.top.exp(e, t, t, d0)
      +h1t = le2.fst(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0)), Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0)), _tu11)
      +hdt = le2.snd(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0)), Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0)), _tu11)
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(Cd.Exp.put(e, t, t, d0)), Env.top(ev), h1t, htop_o)
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.put(e, t, t, d0)), Env.top(ev), hdt, htop_o)
      +_tu12 = Is.step.let(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank,
        e, w, d0, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
        hvs_top, htop_o, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo), hve, esome, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(Ex.Exp.budget(e), ev, cl, bank, Nt.Wds.snoc(vs, w), st, d0, d0, mc, _tu12)
      st5 = iwo_step5.st(Ex.Exp.budget(e), ev, cl, bank, Nt.Wds.snoc(vs, w), st, d0, d0, mc, _tu12)
      step5.to_out(Ex.Exp.budget(e), InsBound(nf, d_ins, Env.fs(ev)), InsBound(nf, Nt.Ins.let{e, d_ins}, Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.let{e, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w), st, st, d0, mc, K.le.refl(InsBound(nf, Nt.Ins.let{e, d_ins}, Env.fs(ev))),
        +oks => Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.let{e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(ExpRun(e, vs, st), w0 => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w0), st, ev, oks)),
          InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks),
          ins.run.let(nf, e, d_ins, vs, St.nt(st, ev, oks), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w0 => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w0), st, ev, oks)),
            ExpRun(e, vs, st), Some{w}, esome)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 =>
          go_d(w)(st)(k1)(m1)(pc1)(kc1)(Mch.gs(mc))(s3)(post.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, hvs1, htd, hiw_d, hb1))(hsi1)(at1))

# 4.2 exec.if
def exec.if.branch(res: Bool, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch,
  +evx: {ExpRun(x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {ExpRun(y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +evt: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +ht_h0: BTop(ev, Cd.Ins.code(h_ins, Nv.Wds.length(vs), Cd.Ins.code(m_ins, Nv.Wds.length(vs), r))),
  +hiw_h0: Iwo(ev, Cd.Ins.code(h_ins, Nv.Wds.length(vs), Cd.Ins.code(m_ins, Nv.Wds.length(vs), r))),
  st5: Step5R(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st,
    Bool.pick(Cd.Out, res, Cd.Ins.code(h_ins, Nv.Wds.length(vs), Cd.Ins.code(m_ins, Nv.Wds.length(vs), r)),
      Cd.Ins.code(m_ins, Nv.Wds.length(vs), r)), mc),
  go_h: GoSame(nf, h_ins, Cd.Ins.code(m_ins, Nv.Wds.length(vs), r), ev, cl, bank, vs, mc),
  go_m: GoSame(nf, m_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc):
  match res evt st5:
    case True{} +et st0:
      +t = Nv.Wds.length(vs)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      +h0 = Cd.Ins.code(h_ins, t, Cd.Ins.code(m_ins, t, r))
      +et_st = test.run.eq(o, x, y, vs, st, xw, yw, Some{True{}}, evx, evy, et)
      step5.to_out(bt, InsBound(nf, h_ins, Env.fs(ev)), InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.if{o, x, y, h_ins, m_ins}, h_ins, vs, vs, st, st, h0, mc,
        Ct.le.add(bt, bt, InsBound(nf, h_ins, Env.fs(ev)), Nat.max(InsBound(nf, h_ins, Env.fs(ev)), InsBound(nf, m_ins, Env.fs(ev))),
          K.le.refl(bt), Mx.max.l(InsBound(nf, h_ins, Env.fs(ev)), InsBound(nf, m_ins, Env.fs(ev)))),
        +oks => Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, oks),
          Nt.Res.if(TestRun(o, x, y, vs, st), _ => InsRun(nf, h_ins, vs, st, ev, oks), _ => InsRun(nf, m_ins, vs, st, ev, oks)),
          InsRun(nf, h_ins, vs, st, ev, oks),
          ins.run.if(nf, o, x, y, h_ins, m_ins, vs, St.nt(st, ev, oks), Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => InsRun(nf, h_ins, vs, st, ev, oks), _ => InsRun(nf, m_ins, vs, st, ev, oks)),
            TestRun(o, x, y, vs, st), Some{True{}}, et_st)),
        st0, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_h(st)(k1)(m1)(pc1)(kc1)(s3)((ht_h0, (hiw_h0, hb1)))(hsi1)(at1))
    case False{} +ef st0:
      +t = Nv.Wds.length(vs)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      +m0 = Cd.Ins.code(m_ins, t, r)
      +h0 = Cd.Ins.code(h_ins, t, m0)
      +ef_st = test.run.eq(o, x, y, vs, st, xw, yw, Some{False{}}, evx, evy, ef)
      +ht_m0 = K.le.trans(Ex.Out.top(m0), Ex.Out.top(h0), Env.top(ev), Is.out.top.ins_code.ge(h_ins, t, m0), ht_h0)
      +hiw_m0 = Is.iwo.drop_ins_code(h_ins, t, m0, Env.n(ev), hiw_h0)
      step5.to_out(bt, InsBound(nf, m_ins, Env.fs(ev)), InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.if{o, x, y, h_ins, m_ins}, m_ins, vs, vs, st, st, m0, mc,
        Ct.le.add(bt, bt, InsBound(nf, m_ins, Env.fs(ev)), Nat.max(InsBound(nf, h_ins, Env.fs(ev)), InsBound(nf, m_ins, Env.fs(ev))),
          K.le.refl(bt), Mx.max.r(InsBound(nf, h_ins, Env.fs(ev)), InsBound(nf, m_ins, Env.fs(ev)))),
        +oks => Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, oks),
          Nt.Res.if(TestRun(o, x, y, vs, st), _ => InsRun(nf, h_ins, vs, st, ev, oks), _ => InsRun(nf, m_ins, vs, st, ev, oks)),
          InsRun(nf, m_ins, vs, st, ev, oks),
          ins.run.if(nf, o, x, y, h_ins, m_ins, vs, St.nt(st, ev, oks), Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => InsRun(nf, h_ins, vs, st, ev, oks), _ => InsRun(nf, m_ins, vs, st, ev, oks)),
            TestRun(o, x, y, vs, st), Some{False{}}, ef_st)),
        st0, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_m(st)(k1)(m1)(pc1)(kc1)(s3)((ht_m0, (hiw_m0, hb1)))(hsi1)(at1))

def exec.if.test(mt: Maybe<&2, Bool>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emt: {Nt.Test.run(o, xw, yw) == mt : Maybe<&2, Bool>},
  +evx: {ExpRun(x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {ExpRun(y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc),
  go_h: GoSame(nf, h_ins, Cd.Ins.code(m_ins, Nv.Wds.length(vs), r), ev, cl, bank, vs, mc),
  go_m: GoSame(nf, m_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc):
  match mt emt:
    case None{} enone:
      +ew = test.run.eq(o, x, y, vs, st, xw, yw, None{}, evx, evy, enone)
      out.wrong(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, Nil{}),
          Nt.Res.if(TestRun(o, x, y, vs, st), _ => InsRun(nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nf, m_ins, vs, st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.if(nf, o, x, y, h_ins, m_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => InsRun(nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nf, m_ins, vs, st, ev, Nil{})),
            TestRun(o, x, y, vs, st), None{}, ew)))
    case Some{+res} +eres:
      +t = Nv.Wds.length(vs)
      +m0 = Cd.Ins.code(m_ins, t, r)
      +h0 = Cd.Ins.code(h_ins, t, m0)
      +_tu13 = Is.step.test(o, x, y, h0, m0, xw, yw, res, Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st),
        vs, Cal.saved(cl), bank, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
        env_ok.top1(ev, cl, Mch.m(mc), d, eo), hvs_top, htop_o, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo),
        hvo, hvx, hvy, evx, evy, eres, hiw, hsi, Is.peel.ins_code(h_ins, t, m0), hb, at)
      +hiw_h0 = iwo_step5.iwo(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st, h0, Bool.pick(Cd.Out, res, h0, m0), mc, _tu13)
      st5 = iwo_step5.st(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st, h0, Bool.pick(Cd.Out, res, h0, m0), mc, _tu13)
      exec.if.branch(res, nf, o, x, y, h_ins, m_ins, r, xw, yw, ev, cl, bank, vs, st, mc, evx, evy, eres,
        top.of_test(ev, o, x, y, t, h0, m0, htop_o), hiw_h0, st5, go_h, go_m)

def exec.if.of(mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h_ins: Nt.Ins, +m_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emx: {ExpRun(x, vs, st) == mx : Maybe<&2, Nt.Wd>}, emy: {ExpRun(y, vs, st) == my : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc),
  go_h: GoSame(nf, h_ins, Cd.Ins.code(m_ins, Nv.Wds.length(vs), r), ev, cl, bank, vs, mc),
  go_m: GoSame(nf, m_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc):
  match mx my emx emy:
    case None{} _ ex _:
      out.wrong(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, Nil{}),
          Nt.Res.if(TestRun(o, x, y, vs, st), _ => InsRun(nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nf, m_ins, vs, st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.if(nf, o, x, y, h_ins, m_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.if(Nt.Exp.test.run(o, z, ExpRun(y, vs, st)), _ => InsRun(nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nf, m_ins, vs, st, ev, Nil{})),
            ExpRun(x, vs, st), None{}, ex)))
    case Some{+xw} None{} ex ey:
      +et = K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, a => b => Nt.Exp.test.run(o, a, b),
        ExpRun(x, vs, st), Some{xw}, ExpRun(y, vs, st), None{}, ex, ey)
      out.wrong(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, st, ev, Nil{}),
          Nt.Res.if(TestRun(o, x, y, vs, st), _ => InsRun(nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nf, m_ins, vs, st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.if(nf, o, x, y, h_ins, m_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.if(z, _ => InsRun(nf, h_ins, vs, st, ev, Nil{}), _ => InsRun(nf, m_ins, vs, st, ev, Nil{})),
            TestRun(o, x, y, vs, st), None{}, et)))
    case Some{+xw} Some{+yw} ex ey:
      exec.if.test(Nt.Test.run(o, xw, yw), nf, o, x, y, h_ins, m_ins, r, xw, yw, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, ex, ey, eo, hvs_top, htop_o, hvo, hvx, hvy, hiw, hsi, hb, at, go_h, go_m)

# 4.3 exec.cell
def exec.cell.ok(ok: Bool, +nf: Nat, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +vals: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(ct, Nv.Wds.length(vals), vals) == ok : Bool},
  +evws: {ExpsRun(es, vs, St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hv: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi: SI(ev, cl, bank, vs, St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}, Mch.m(mc)),
  hb: Blk(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}, mc):
  match ok eok:
    case False{} ef:
      +st : St = St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}
      out.wrong(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(ExpsRun(es, vs, st), xs0 => Nt.Res.made(Nt.State.cell(St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
          Nt.Res.made(Nt.State.cell(St.nt(st, ev, Nil{}), ct, vals), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.cell(nf, ct, es, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Nt.State.cell(St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
            ExpsRun(es, vs, st), Some{vals}, evws),
          Equal.cong(Bool, Nt.Res, b => Nt.Res.made(Nt.State.cell.if(b, ct, vals, h, ws, gs_rest, pg, Md.Max(Env.most(ev)), Nil{}), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
            Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(ct, Nv.Wds.length(vals), vals), False{}, ef)))
    case True{} +et:
      +st : St = St{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg}
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +h12 = K.and.l(Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), Nt.Cell.fits(ct, Nv.Wds.length(vals), vals), et)
      +hfits = K.and.r(Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), Nt.Cell.fits(ct, Nv.Wds.length(vals), vals), et)
      +hgt1 = K.and.l(Nat.is_lt(1n, h), Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), h12)
      +hlen = K.and.r(Nat.is_lt(1n, h), Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())), h12)
      +_tu14 = Is.exps.runs.eval(es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vals, evws)
      +elen_v = exps_eval.len(es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, _tu14)
      +hev = exps_eval.ev(es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, _tu14)
      +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, t, d0)
      +ht_gn = K.le.trans(Ex.Out.top(gnew), Ex.Out.top(Cd.Cell.put(ct, es, t, d0)), Env.top(ev), Is.out.top.cell_fields.ge(ct, es, t, gnew), htop_o)
      +_tu15 = Is.out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, t, d0)
      +g1 = le2.fst(1n+t, Ex.Out.top(gnew), Ex.Out.top(d0), Ex.Out.top(gnew), _tu15)
      +gd = le2.snd(1n+t, Ex.Out.top(gnew), Ex.Out.top(d0), Ex.Out.top(gnew), _tu15)
      +w_out : Nt.Wd = Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}
      +st2 : St = St{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg}
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(gnew), Env.top(ev), g1, ht_gn)
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(gnew), Env.top(ev), gd, ht_gn)
      +_tu16 = Is.step.cell(ct, es, vals, Env.n(ev), Env.top(ev), ws, h, gs_rest, pg, vs, Cal.saved(cl), bank, d0,
        Mch.cfg(mc), Mch.m(mc), pc, kc, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
        hvs_top, htop_o, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo),
        hv, elen_v, hev, hgt1, hlen, hfits, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(Is.CellBudget(es), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, d0, d0, mc, _tu16)
      st5 = iwo_step5.st(Is.CellBudget(es), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, d0, d0, mc, _tu16)
      step5.to_out(Is.CellBudget(es), InsBound(nf, d_ins, Env.fs(ev)), InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.cell{ct, es, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, d0, mc, K.le.refl(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, Env.fs(ev))),
        +oks => K.trans3(Nt.Res, InsRun(nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, oks),
          Nt.Res.words(ExpsRun(es, vs, st), xs0 => Nt.Res.made(Nt.State.cell(St.nt(st, ev, oks), ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
          Nt.Res.made(Nt.State.cell(St.nt(st, ev, oks), ct, vals), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
          InsRun(nf, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, oks),
          ins.run.cell(nf, ct, es, d_ins, vs, St.nt(st, ev, oks), Env.fs(ev)),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Nt.State.cell(St.nt(st, ev, oks), ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
            ExpsRun(es, vs, st), Some{vals}, evws),
          Equal.cong(Bool, Nt.Res, b => Nt.Res.made(Nt.State.cell.if(b, ct, vals, h, ws, gs_rest, pg, Md.Max(Env.most(ev)), oks), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
            Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(ct, Nv.Wds.length(vals), vals), True{}, et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 =>
          go_d(w_out)(st2)(k1)(m1)(pc1)(kc1)(Mch.gs(mc))(s3)(post.snoc(ev, d_ins, r, vs, w_out, m1, pc1, kc1, hvs1, htd, hiw_d, hb1))(hsi1)(at1))

def exec.cell.of(mws: Maybe<&2, List<&2, Nt.Wd>>, +nf: Nat, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  +emws: {ExpsRun(es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hv: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Cell.put(ct, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(ExpsRun(es, vs, st), xs0 => Nt.Res.made(Nt.State.cell(St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.cell(nf, ct, es, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Nt.State.cell(St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
            ExpsRun(es, vs, st), None{}, enone)))
    case Some{+vals} +evws:
      with.split2(Nat, List<&2, Nt.Wd>, h => gs_rest => {St.gs_r(st) == Con{Nt.Wd.adr{h}, gs_rest} : List<&2, Nt.Wd>},
        {Nt.State.cell(St.nt(st, ev, Nil{}), ct, vals) == Nt.Made.wrong{} : Nt.Made},
        ExecOut(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc),
        state.cell.gs.split(St.gs_r(st), St.ws(st), St.pg(st), Md.Max(Env.most(ev)), Nil{}, ct, vals),
        +h => +gs_rest => +egs =>
          +est : {st == St{St.ws(st), Con{Nt.Wd.adr{h}, gs_rest}, St.pg(st)} : St} =
            Equal.trans(St, st, St{St.ws(st), St.gs_r(st), St.pg(st)}, St{St.ws(st), Con{Nt.Wd.adr{h}, gs_rest}, St.pg(st)},
              st.eta(st), Equal.cong(List<&2, Nt.Wd>, St, g => St{St.ws(st), g, St.pg(st)}, St.gs_r(st), Con{Nt.Wd.adr{h}, gs_rest}, egs))
          %Equal.sym(St, st, St{St.ws(st), Con{Nt.Wd.adr{h}, gs_rest}, St.pg(st)}, est) :
            ExecOut(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, _, mc)
          exec.cell.ok(Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(St.pg(st), Nt.Page.words())) && Nt.Cell.fits(ct, Nv.Wds.length(vals), vals),
            nf, ct, es, d_ins, r, vals, h, gs_rest, ev, cl, bank, vs, St.ws(st), St.pg(st), mc, pc, kc, d, {==},
            (%est : {ExpsRun(es, vs, _) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>}; evws),
            eo, hvs_top, htop_o, hv, hiw, (%est : SI(ev, cl, bank, vs, _, Mch.m(mc)); hsi), hb, at, go_d),
        er =>
          out.wrong(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.cell{ct, es, d_ins}, vs, st, mc,
            K.trans3(Nt.Res, InsRun(nf, Nt.Ins.cell{ct, es, d_ins}, vs, st, ev, Nil{}),
              Nt.Res.words(ExpsRun(es, vs, st), xs0 => Nt.Res.made(Nt.State.cell(St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
              Nt.Res.made(Nt.State.cell(St.nt(st, ev, Nil{}), ct, vals), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
              Nt.Res.wrong{}, ins.run.cell(nf, ct, es, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
              Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, xs0 => Nt.Res.made(Nt.State.cell(St.nt(st, ev, Nil{}), ct, xs0), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
                ExpsRun(es, vs, st), Some{vals}, evws),
              Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
                Nt.State.cell(St.nt(st, ev, Nil{}), ct, vals), Nt.Made.wrong{}, er))))

# 4.4 exec.store
def exec.store.ok(ok: Bool, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +b: Nat, +ew: Nt.Wd, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nt.Mem.has(b, St.pg(st)) && Bool.not(Nat.is_eq(b, 1n)) == ok : Bool},
  +eva: {ExpRun(a, vs, st) == Some{aw} : Maybe<&2, Nt.Wd>}, +eplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +eve: {ExpRun(e, vs, st) == Some{ew} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(ExpRun(a, vs, st), i), Nt.Wd.plus(Some{aw}, i), Some{b},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), ExpRun(a, vs, st), Some{aw}, eva), eplus)
      out.wrong(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, InsRun(nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(ExpRun(a, vs, st), i), b0 => Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
          Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
          Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b, ew), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.store(nf, a, i, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
            Nt.Wd.plus(ExpRun(a, vs, st), i), Some{b}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
            ExpRun(e, vs, st), Some{ew}, eve),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.store.if(k, b, ew, St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), Nil{}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            Nt.Mem.has(b, St.pg(st)) && Bool.not(Nat.is_eq(b, 1n)), False{}, ef)))
    case True{} +et:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(ExpRun(a, vs, st), i), Nt.Wd.plus(Some{aw}, i), Some{b},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), ExpRun(a, vs, st), Some{aw}, eva), eplus)
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +u = Cd.Exp.next(a, False{}, t)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), i, d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.need(e, True{}, u, p1)), Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, True{}, u, p1))); Is.out.top.need.ge(e, True{}, u, p1)),
        K.le.trans(Ex.Out.top(Cd.Exp.need(e, True{}, u, p1)), Ex.Out.top(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, t, r)), Env.top(ev), Is.out.top.need.ge(a, False{}, t, Cd.Exp.need(e, True{}, u, p1)), htop_o))
      +st2 = St.set_ws(st, Nt.Wds.set(St.ws(st), b, ew))
      +_tu18 = Is.step.store(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank,
        a, i, e, aw, b, ew, d0, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
        env_ok.top1(ev, cl, Mch.m(mc), d, eo), hvs_top, htop_o, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo),
        hva, hve, eva, eve, eplus, K.and.l(Nt.Mem.has(b, St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), et),
        bool.not_eq.false(b, K.and.r(Nt.Mem.has(b, St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), et)), hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu18)
      st5 = iwo_step5.st(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu18)
      step5.to_out(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), InsBound(nf, d_ins, Env.fs(ev)), InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.store{a, i, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, Env.fs(ev))),
        +oks => K.trans4(Nt.Res, InsRun(nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, oks),
          Nt.Res.adr(Nt.Wd.plus(ExpRun(a, vs, st), i), b0 => Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, oks), b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
          Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, oks), b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
          Nt.Res.state(Nt.State.store(St.nt(st, ev, oks), b, ew), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
          InsRun(nf, d_ins, vs, st2, ev, oks), ins.run.store(nf, a, i, e, d_ins, vs, St.nt(st, ev, oks), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, oks), b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
            Nt.Wd.plus(ExpRun(a, vs, st), i), Some{b}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.store(St.nt(st, ev, oks), b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
            ExpRun(e, vs, st), Some{ew}, eve),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.store.if(k, b, ew, St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), oks), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            Nt.Mem.has(b, St.pg(st)) && Bool.not(Nat.is_eq(b, 1n)), True{}, et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def exec.store.e(me: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +b: Nat, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {ExpRun(e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eva: {ExpRun(a, vs, st) == Some{aw} : Maybe<&2, Nt.Wd>}, +eplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(ExpRun(a, vs, st), i), Nt.Wd.plus(Some{aw}, i), Some{b},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), ExpRun(a, vs, st), Some{aw}, eva), eplus)
      out.wrong(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(ExpRun(a, vs, st), i), b0 => Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
          Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.store(nf, a, i, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
            Nt.Wd.plus(ExpRun(a, vs, st), i), Some{b}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
            ExpRun(e, vs, st), None{}, enone)))
    case Some{+ew} eve:
      exec.store.ok(Nt.Mem.has(b, St.pg(st)) && Bool.not(Nat.is_eq(b, 1n)), nf, a, i, e, d_ins, r, aw, b, ew, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eva, eplus, eve, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d)

def exec.store.plus(mp: Maybe<&2, Nat>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +aw: Nt.Wd, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emp: {Nt.Wd.plus(Some{aw}, i) == mp : Maybe<&2, Nat>}, +eva: {ExpRun(a, vs, st) == Some{aw} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match mp emp:
    case None{} enone:
      +ep = Equal.trans(Maybe<&2, Nat>, Nt.Wd.plus(ExpRun(a, vs, st), i), Nt.Wd.plus(Some{aw}, i), None{},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), ExpRun(a, vs, st), Some{aw}, eva), enone)
      out.wrong(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(ExpRun(a, vs, st), i), b0 => Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.store(nf, a, i, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nat>, Nt.Res, z => Nt.Res.adr(z, b0 => Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
            Nt.Wd.plus(ExpRun(a, vs, st), i), None{}, ep)))
    case Some{+b} eplus:
      exec.store.e(ExpRun(e, vs, st), nf, a, i, e, d_ins, r, aw, b, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eva, eplus, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d)

def exec.store.of(ma: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  ema: {ExpRun(a, vs, st) == ma : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc):
  match ma ema:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.store{a, i, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.store{a, i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.adr(Nt.Wd.plus(ExpRun(a, vs, st), i), b0 => Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.store(nf, a, i, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.adr(Nt.Wd.plus(z, i), b0 => Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
            ExpRun(a, vs, st), None{}, enone)))
    case Some{+aw} eva:
      exec.store.plus(Nt.Wd.plus(Some{aw}, i), nf, a, i, e, d_ins, r, aw, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eva, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d)

# 4.5 exec.set
def exec.set.of(me: Maybe<&2, Nt.Wd>, +nf: Nat, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {ExpRun(e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +hi8: {Va.Reg.is_set(i) == True{} : Bool}, +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.set{i, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.set{i, e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.set{i, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.set{i, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.set{i, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(e, vs, st), w => InsRun(nf, d_ins, vs, St.set_gs(st, Nt.Wds.set(St.gs_r(st), i, w)), ev, Nil{})),
          Nt.Res.wrong{}, ins.run.set(nf, i, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => InsRun(nf, d_ins, vs, St.set_gs(st, Nt.Wds.set(St.gs_r(st), i, w)), ev, Nil{})),
            ExpRun(e, vs, st), None{}, enone)))
    case Some{+w} +esome:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +p1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, t), d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, t, r)), Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, True{}, t, p1))); Is.out.top.need.ge(e, True{}, t, p1)), htop_o)
      +st2 = St.set_gs(st, Nt.Wds.set(St.gs_r(st), i, w))
      +_tu19 = Is.step.set(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank,
        i, e, w, d0, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
        hi8, env_ok.top1(ev, cl, Mch.m(mc), d, eo), hvs_top, htop_o, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo),
        hve, esome, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, vs, st2, d0, d0, mc, _tu19)
      st5 = iwo_step5.st(Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, vs, st2, d0, d0, mc, _tu19)
      step5.to_out(Nat.add(Ex.Exp.budget(e), 2n), InsBound(nf, d_ins, Env.fs(ev)), InsBound(nf, Nt.Ins.set{i, e, d_ins}, Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.set{i, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(InsBound(nf, Nt.Ins.set{i, e, d_ins}, Env.fs(ev))),
        +oks => Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.set{i, e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(ExpRun(e, vs, st), w0 => InsRun(nf, d_ins, vs, St.set_gs(st, Nt.Wds.set(St.gs_r(st), i, w0)), ev, oks)),
          InsRun(nf, d_ins, vs, st2, ev, oks), ins.run.set(nf, i, e, d_ins, vs, St.nt(st, ev, oks), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w0 => InsRun(nf, d_ins, vs, St.set_gs(st, Nt.Wds.set(St.gs_r(st), i, w0)), ev, oks)),
            ExpRun(e, vs, st), Some{w}, esome)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

# 4.6 exec.put
def put.place.eq(+a: Nt.Exp, +x: Nt.Exp, +vs: List<&2, Nt.Wd>, +st: St, +a0: Nat, +off: Nat, +b: Nat, +j: Nat,
  eva: {ExpRun(a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  evx: {ExpRun(x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place}) ->
  {Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)) == Some{Nt.Place{b, j}} : Maybe<&2, Nt.Place>}:
  Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), Some{Nt.Place.of(off, a0)}, Some{Nt.Place{b, j}},
    K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, u => v => Nt.Wd.place(u, v),
      ExpRun(a, vs, st), Some{Nt.Wd.adr{a0}}, ExpRun(x, vs, st), Some{Nt.Wd.num{off}}, eva, evx),
    Equal.cong(Nt.Place, Maybe<&2, Nt.Place>, p0 => Some{p0}, Nt.Place.of(off, a0), Nt.Place{b, j}, epl))

def exec.put.ok(ok: Bool, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nt.Mem.has(b, St.pg(st)) && Bool.not(Nat.is_eq(b, 1n)) == ok : Bool},
  +eva: {ExpRun(a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {ExpRun(x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +eve: {ExpRun(e, vs, st) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +eraw: {Nt.Raw.put(j, Nt.Mem.get(St.ws(st), b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      +ep = put.place.eq(a, x, vs, st, a0, off, b, j, eva, evx, epl)
      out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.put(nf, a, x, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          K.trans4(Nt.Res,
            Nt.Res.place(Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
            Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
            Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), Nt.Place{b, j}, byte), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            Nt.Res.state(Nt.State.store(St.nt(st, ev, Nil{}), b, w_new), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            Nt.Res.wrong{},
            Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
              Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), Some{Nt.Place{b, j}}, ep),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
              ExpRun(e, vs, st), Some{Nt.Wd.word{8n, byte}}, eve),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.put.of(z, St.nt(st, ev, Nil{}), b), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
              Nt.Raw.put(j, Nt.Mem.get(St.ws(st), b), byte), Some{w_new}, eraw),
            Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.store.if(k, b, w_new, St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), Nil{}), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
              Nt.Mem.has(b, St.pg(st)) && Bool.not(Nat.is_eq(b, 1n)), False{}, ef))))
    case True{} +et:
      +ep = put.place.eq(a, x, vs, st, a0, off, b, j, eva, evx, epl)
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +u = Cd.Exp.next(a, True{}, t)
      +ok2 = Cd.Exp.ok2(a, True{}, t)
      +p2 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0n, d0)
      +n2 = Cd.Exp.need(e, True{}, 1n+t, p2)
      +g1 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2)
      +nx = Cd.Exp.need(x, ok2, u, g1)
      +ht_g1 = K.le.trans(Ex.Out.top(g1), Ex.Out.top(nx), Env.top(ev), Is.out.top.need.ge(x, ok2, u, g1),
        K.le.trans(Ex.Out.top(nx), Ex.Out.top(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, t, r)), Env.top(ev), Is.out.top.need.ge(a, True{}, t, nx), htop_o))
      +ht_n2 = K.le.trans(Ex.Out.top(n2), Ex.Out.top(g1), Env.top(ev),
        K.p2.snd(Li.Le(1n+t, Ex.Out.top(g1)), Li.Le(Ex.Out.top(n2), Ex.Out.top(g1)), Is.out.top.give.ge(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2)), ht_g1)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(n2), Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0, Cd.Word32.k{0}}) : Li.Le(_, Ex.Out.top(n2)); Is.out.top.need.ge(e, True{}, 1n+t, p2)), ht_n2)
      +st2 = St.set_ws(st, Nt.Wds.set(St.ws(st), b, w_new))
      +_tu20 = Is.step.put(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank,
        a, x, e, a0, off, b, j, byte, w_new, d0, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
        env_ok.top1(ev, cl, Mch.m(mc), d, eo), hvs_top, htop_o, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo),
        hva, hvx, hve, eva, evx, eve, epl, K.and.l(Nt.Mem.has(b, St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), et),
        bool.not_eq.false(b, K.and.r(Nt.Mem.has(b, St.pg(st)), Bool.not(Nat.is_eq(b, 1n)), et)), eraw, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), ev, cl, bank, vs, st2, d0, d0, mc, _tu20)
      st5 = iwo_step5.st(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), ev, cl, bank, vs, st2, d0, d0, mc, _tu20)
      step5.to_out(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))),
        InsBound(nf, d_ins, Env.fs(ev)), InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.put{a, x, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, Env.fs(ev))),
        +oks => Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, oks),
          Nt.Res.place(Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, oks), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
          InsRun(nf, d_ins, vs, st2, ev, oks), ins.run.put(nf, a, x, e, d_ins, vs, St.nt(st, ev, oks), Env.fs(ev)),
          K.trans4(Nt.Res,
            Nt.Res.place(Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, oks), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
            Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, oks), Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
            Nt.Res.state(Nt.State.put(St.nt(st, ev, oks), Nt.Place{b, j}, byte), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            Nt.Res.state(Nt.State.store(St.nt(st, ev, oks), b, w_new), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            InsRun(nf, d_ins, vs, st2, ev, oks),
            Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, oks), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
              Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), Some{Nt.Place{b, j}}, ep),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Nt.State.put(St.nt(st, ev, oks), Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
              ExpRun(e, vs, st), Some{Nt.Wd.word{8n, byte}}, eve),
            Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.put.of(z, St.nt(st, ev, oks), b), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
              Nt.Raw.put(j, Nt.Mem.get(St.ws(st), b), byte), Some{w_new}, eraw),
            Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.store.if(k, b, w_new, St.ws(st), St.gs_r(st), St.pg(st), Md.Max(Env.most(ev)), oks), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
              Nt.Mem.has(b, St.pg(st)) && Bool.not(Nat.is_eq(b, 1n)), True{}, et))),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def exec.put.raw(mr: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n),
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emr: {Nt.Raw.put(j, Nt.Mem.get(St.ws(st), b), byte) == mr : Maybe<&2, Nt.Wd>},
  +eva: {ExpRun(a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {ExpRun(x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +eve: {ExpRun(e, vs, st) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match mr emr:
    case None{} enone:
      +ep = put.place.eq(a, x, vs, st, a0, off, b, j, eva, evx, epl)
      out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, InsRun(nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
          Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
          Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), Nt.Place{b, j}, byte), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.put(nf, a, x, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
            Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), Some{Nt.Place{b, j}}, ep),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.byte(z, by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), Nt.Place{b, j}, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
            ExpRun(e, vs, st), Some{Nt.Wd.word{8n, byte}}, eve),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.put.of(z, St.nt(st, ev, Nil{}), b), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            Nt.Raw.put(j, Nt.Mem.get(St.ws(st), b), byte), None{}, enone)))
    case Some{+w_new} eraw:
      exec.put.ok(Nt.Mem.has(b, St.pg(st)) && Bool.not(Nat.is_eq(b, 1n)), nf, a, x, e, d_ins, r, a0, off, b, j, byte, w_new,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eva, evx, epl, eve, eraw, eo, hvs_top, htop_o, hva, hvx, hve, hiw, hsi, hb, at, go_d)

def exec.put.e(pl: Nt.Place, +nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +a0: Nat, +off: Nat, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  sp: Either<&2, &2, Sigma<&2, &2, Word(8n), byte => {ExpRun(e, vs, st) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>}>,
    {Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), Nt.Place.of(off, a0), by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))) == Nt.Res.wrong{} : Nt.Res}>,
  epl: {Nt.Place.of(off, a0) == pl : Nt.Place},
  +eva: {ExpRun(a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {ExpRun(x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match pl sp epl:
    case Nt.Place{+b, +j} Inl{Tuple{+byte, eve}} epl0:
      exec.put.raw(Nt.Raw.put(j, Nt.Mem.get(St.ws(st), b), byte), nf, a, x, e, d_ins, r, a0, off, b, j, byte,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eva, evx, epl0, eve, eo, hvs_top, htop_o, hva, hvx, hve, hiw, hsi, hb, at, go_d)
    case _ Inr{er} _:
      +ep = K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, u => v => Nt.Wd.place(u, v),
        ExpRun(a, vs, st), Some{Nt.Wd.adr{a0}}, ExpRun(x, vs, st), Some{Nt.Wd.num{off}}, eva, evx)
      out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
          Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), Nt.Place.of(off, a0), by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.put(nf, a, x, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
            Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), Some{Nt.Place.of(off, a0)}, ep), er))

def exec.put.of(+nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, a0 => Sigma<&2, &2, Nat, off => K.P2({ExpRun(a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}, {ExpRun(x, vs, st) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)) == None{} : Maybe<&2, Nt.Place>}>,
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc):
  match sp:
    case Inl{Tuple{+a0, Tuple{+off, Tuple{eva, evx}}}}:
      exec.put.e(Nt.Place.of(off, a0), nf, a, x, e, d_ins, r, a0, off, ev, cl, bank, vs, st, mc, pc, kc, d,
        res.byte.split(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), Nt.Place.of(off, a0), by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
        {==}, eva, evx, eo, hvs_top, htop_o, hva, hvx, hve, hiw, hsi, hb, at, go_d)
    case Inr{ep}:
      out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.put{a, x, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.put{a, x, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.place(Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
          Nt.Res.wrong{}, ins.run.put(nf, a, x, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z => Nt.Res.place(z, p0 => Nt.Res.byte(ExpRun(e, vs, st), by => Nt.Res.state(Nt.State.put(St.nt(st, ev, Nil{}), p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))))),
            Nt.Wd.place(ExpRun(a, vs, st), ExpRun(x, vs, st)), None{}, ep)))

# 4.7 & 4.10 exec.grow / exec.flat_grow (unified over `is_flat: Bool`)
def GrowIns(is_flat: Bool, +e: Nt.Exp, +d_ins: Nt.Ins) -> Nt.Ins:
  match is_flat:
    case False{}: Nt.Ins.grow{e, d_ins}
    case True{}: Nt.Ins.flat_grow{e, d_ins}

def GrowFn(is_flat: Bool, s: Nt.State, k: Nat) -> Nt.Made:
  match is_flat:
    case False{}: Nt.State.grow(s, k)
    case True{}: Nt.State.flat.grow(s, k)

def ins.run.grow_any(is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, GrowIns(is_flat, e, d), ls, s, fs) == Nt.Res.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(GrowFn(is_flat, s, k), w => s2 => Nt.Ins.run(nf, d, Nt.Wds.snoc(ls, w), s2, fs))) : Nt.Res}:
  match is_flat:
    case False{}: ins.run.grow(nf, e, d, ls, s, fs)
    case True{}: ins.run.flat_grow(nf, e, d, ls, s, fs)

def grow.bound.le(is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +fs: List<&2, Nt.Fun>) ->
  L.Le(Nat.add(Nat.add(Ex.Exp.budget(e), Nu.n23()), InsBound(nf, d_ins, fs)), InsBound(nf, GrowIns(is_flat, e, d_ins), fs)):
  match is_flat:
    case False{}: K.le.refl(InsBound(nf, Nt.Ins.grow{e, d_ins}, fs))
    case True{}: K.le.refl(InsBound(nf, Nt.Ins.flat_grow{e, d_ins}, fs))

def exec.grow.run(+is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +xv: Nat,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch,
  +eve: {ExpRun(e, vs, st) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hvs1: Li.Le(1n+Nv.Wds.length(vs), Env.top(ev)),
  +ht_d0: BTop(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
  gst: Ce.P2T(Iwo(ev, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
    Is.GrowStep5(Nat.add(Ex.Exp.budget(e), Nu.n23()), Env.n(ev), Env.top(ev), St.gs_r(st), vs, Cal.saved(cl), bank, Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r),
      Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev),
      oks => GrowFn(is_flat, St.nt(st, ev, oks), xv))),
  go_d: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, GrowIns(is_flat, e, d_ins), Env.fs(ev)), nf, ev, cl, GrowIns(is_flat, e, d_ins), vs, st, mc):
  (+hiw_d, (+oks1, (+w_out, (+ws2, (+pg2, (+gs1, ((+hgr1, (+ho1, (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))))), emade))))))) = gst
  +st2 : St = St{ws2, St.gs_r(st), pg2}
  out.lift_grow(Nat.add(Ex.Exp.budget(e), Nu.n23()), InsBound(nf, d_ins, Env.fs(ev)), InsBound(nf, GrowIns(is_flat, e, d_ins), Env.fs(ev)),
    nf, ev, cl, GrowIns(is_flat, e, d_ins), d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st2, mc, k1, m1, gs1, oks1,
    grow.bound.le(is_flat, nf, e, d_ins, Env.fs(ev)), hk1, s3_1, hgr1, ho1,
    +tail => K.trans3(Nt.Res, InsRun(nf, GrowIns(is_flat, e, d_ins), vs, st, ev, List.append(&2, Bool, oks1, tail)),
      Nt.Res.num(ExpRun(e, vs, st), k => Nt.Res.made(GrowFn(is_flat, St.nt(st, ev, List.append(&2, Bool, oks1, tail)), k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
      Nt.Res.made(GrowFn(is_flat, St.nt(st, ev, List.append(&2, Bool, oks1, tail)), xv), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
      InsRun(nf, d_ins, Nt.Wds.snoc(vs, w_out), st2, ev, tail),
      ins.run.grow_any(is_flat, nf, e, d_ins, vs, St.nt(st, ev, List.append(&2, Bool, oks1, tail)), Env.fs(ev)),
      Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.num(z, k => Nt.Res.made(GrowFn(is_flat, St.nt(st, ev, List.append(&2, Bool, oks1, tail)), k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
        ExpRun(e, vs, st), Some{Nt.Wd.num{xv}}, eve),
      Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
        GrowFn(is_flat, St.nt(st, ev, List.append(&2, Bool, oks1, tail)), xv), Nt.Made{w_out, St.nt(st2, ev, tail)}, emade(tail))),
    go_d(w_out)(st2)(k1)(m1)(pc1)(kc1)(gs1)(s3_1)(post.snoc(ev, d_ins, r, vs, w_out, m1, pc1, kc1, hvs1, ht_d0, hiw_d, hb1))(hsi1)(at1))

def exec.grow.step(is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +xv: Nat,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  +eve: {ExpRun(e, vs, st) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool}, +hask: {Va.Exp.is_asked(Re.Nums.has_host(Env.n(ev)), e) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, GrowIns(is_flat, e, d_ins), Env.fs(ev)), nf, ev, cl, GrowIns(is_flat, e, d_ins), vs, st, mc):
  match is_flat htop_o hiw hb:
    case False{} +ht0 +hi0 hb0:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.grow{e, d_ins}, t, r)), Env.top(ev), Is.out.top.need.ge(e, False{}, t, g0), ht0)
      +_tu21 = Is.out.top.grow.ge(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +g1 = le3.b(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu21)
      +gd = le3.c(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu21)
      exec.grow.run(False{}, nf, e, d_ins, r, xv, ev, cl, bank, vs, st, mc, eve,
        K.le.trans(1n+t, Ex.Out.top(g0), Env.top(ev), g1, ht_g0), K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), Env.top(ev), gd, ht_g0),
        Is.step.grow(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank, e, xv, d0,
          Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
          env_ok.most(ev, cl, Mch.m(mc), d, eo), hask, hvs_top, ht0, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo),
          hve, eve, hi0, hsi, hb0, at), go_d)
    case True{} +ht0 +hi0 hb0:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_grow{e, d_ins}, t, r)), Env.top(ev), Is.out.top.need.ge(e, False{}, t, g0), ht0)
      +_tu22 = Is.out.top.grow.ge(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +g1 = le3.b(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu22)
      +gd = le3.c(3n+t, Ex.Out.top(g0), 1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu22)
      exec.grow.run(True{}, nf, e, d_ins, r, xv, ev, cl, bank, vs, st, mc, eve,
        K.le.trans(1n+t, Ex.Out.top(g0), Env.top(ev), g1, ht_g0), K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), Env.top(ev), gd, ht_g0),
        Is.step.flat_grow(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank, e, xv, d0,
          Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
          env_ok.most(ev, cl, Mch.m(mc), d, eo), hask, hvs_top, ht0, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo),
          hve, eve, hi0, hsi, hb0, at), go_d)

def exec.grow.of(+is_flat: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool}, +hask: {Va.Exp.is_asked(Re.Nums.has_host(Env.n(ev)), e) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(GrowIns(is_flat, e, d_ins), Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, GrowIns(is_flat, e, d_ins), Env.fs(ev)), nf, ev, cl, GrowIns(is_flat, e, d_ins), vs, st, mc):
  with.split(Nat, k => {ExpRun(e, vs, st) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>},
    {Nt.Res.num(ExpRun(e, vs, st), k => Nt.Res.made(GrowFn(is_flat, St.nt(st, ev, Nil{}), k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))) == Nt.Res.wrong{} : Nt.Res},
    ExecOut(InsBound(nf, GrowIns(is_flat, e, d_ins), Env.fs(ev)), nf, ev, cl, GrowIns(is_flat, e, d_ins), vs, st, mc),
    res.num.split(ExpRun(e, vs, st), k => Nt.Res.made(GrowFn(is_flat, St.nt(st, ev, Nil{}), k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
    +xv => +eve => exec.grow.step(is_flat, nf, e, d_ins, r, xv, ev, cl, bank, vs, st, mc, pc, kc, d, eve, eo, hvs_top, htop_o, hve, hask, hiw, hsi, hb, at, go_d),
    er =>
      out.wrong(InsBound(nf, GrowIns(is_flat, e, d_ins), Env.fs(ev)), nf, ev, cl, GrowIns(is_flat, e, d_ins), vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, GrowIns(is_flat, e, d_ins), vs, st, ev, Nil{}),
          Nt.Res.num(ExpRun(e, vs, st), k => Nt.Res.made(GrowFn(is_flat, St.nt(st, ev, Nil{}), k), w => s2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.grow_any(is_flat, nf, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)), er)))

# 4.8 exec.flat_get
def exec.flat_get.ok(ok: Bool, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +a0: Nat,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))) == ok : Bool},
  +eve: {ExpRun(e, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(nf, Nt.Ins.flat_get{e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(e, vs, st)), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
          Nt.Res.word(Nt.Flat.get.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))), Nt.Mem.get(St.ws(st), Nt.Flat.at()), a0), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
          Nt.Res.wrong{}, ins.run.flat_get(nf, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(Nt.Flat.get(Nt.Mem.get(St.ws(st), Nt.Flat.at()), z), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            ExpRun(e, vs, st), Some{Nt.Wd.adr{a0}}, eve),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.word(Nt.Flat.get.if(k, Nt.Mem.get(St.ws(st), Nt.Flat.at()), a0), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, t, r)), Env.top(ev), Is.out.top.need.ge(e, True{}, t, g0), htop_o)
      +_tu23 = Is.out.top.give.ge(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0)
      +g1 = le2.fst(1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu23)
      +gd = le2.snd(1n+t, Ex.Out.top(g0), Ex.Out.top(d0), Ex.Out.top(g0), _tu23)
      +w_out = Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(St.ws(st), Nt.Flat.at())), a0), Nt.Flat.word())
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(g0), Env.top(ev), g1, ht_g0)
      +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), Env.top(ev), gd, ht_g0)
      +_tu24 = Is.step.flat_get(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank,
        e, a0, w_out, d0, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
        hvs_top, htop_o, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo), hve, eve, et, {==}, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st, d0, d0, mc, _tu24)
      st5 = iwo_step5.st(Nat.add(Ex.Exp.budget(e), 2n), ev, cl, bank, Nt.Wds.snoc(vs, w_out), st, d0, d0, mc, _tu24)
      step5.to_out(Nat.add(Ex.Exp.budget(e), 2n), InsBound(nf, d_ins, Env.fs(ev)), InsBound(nf, Nt.Ins.flat_get{e, d_ins}, Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.flat_get{e, d_ins}, d_ins, vs, Nt.Wds.snoc(vs, w_out), st, st, d0, mc, K.le.refl(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, Env.fs(ev))),
        +oks => K.trans3(Nt.Res, InsRun(nf, Nt.Ins.flat_get{e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(e, vs, st)), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
          Nt.Res.word(Nt.Flat.get.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))), Nt.Mem.get(St.ws(st), Nt.Flat.at()), a0), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
          InsRun(nf, d_ins, Nt.Wds.snoc(vs, w_out), st, ev, oks), ins.run.flat_get(nf, e, d_ins, vs, St.nt(st, ev, oks), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(Nt.Flat.get(Nt.Mem.get(St.ws(st), Nt.Flat.at()), z), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
            ExpRun(e, vs, st), Some{Nt.Wd.adr{a0}}, eve),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.word(Nt.Flat.get.if(k, Nt.Mem.get(St.ws(st), Nt.Flat.at()), a0), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))), True{}, et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 =>
          go_d(w_out)(st)(k1)(m1)(pc1)(kc1)(Mch.gs(mc))(s3)(post.snoc(ev, d_ins, r, vs, w_out, m1, pc1, kc1, hvs1, htd, hiw_d, hb1))(hsi1)(at1))

def exec.flat_get.of(+nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc):
  with.split(Nat, a0 => {ExpRun(e, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
    {Nt.Flat.get(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(e, vs, st)) == None{} : Maybe<&2, Nt.Wd>},
    ExecOut(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc),
    flat.get.split(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(e, vs, st)),
    +a0 => eve =>
      exec.flat_get.ok(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))), nf, e, d_ins, r, a0,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eve, eo, hvs_top, htop_o, hve, hiw, hsi, hb, at, go_d),
    efg =>
      out.wrong(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_get{e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.flat_get{e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(Nt.Flat.get(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(e, vs, st)), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
          Nt.Res.wrong{}, ins.run.flat_get(nf, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})),
            Nt.Flat.get(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(e, vs, st)), None{}, efg))))

# 4.9 exec.flat_set
def exec.flat_set.ok(ok: Bool, +nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out, +a0: Nat, +ew: Nt.Wd,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))) == ok : Bool},
  +eve: {ExpRun(e, vs, st) == Some{ew} : Maybe<&2, Nt.Wd>}, +eva: {ExpRun(a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, InsRun(nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), w), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), ew), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))), Nt.Mem.get(St.ws(st), Nt.Flat.at()), a0, ew), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
          Nt.Res.wrong{}, ins.run.flat_set(nf, a, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), w), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
            ExpRun(e, vs, st), Some{ew}, eve),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), z, ew), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            ExpRun(a, vs, st), Some{Nt.Wd.adr{a0}}, eva),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(k, Nt.Mem.get(St.ws(st), Nt.Flat.at()), a0, ew), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      +u = Cd.Exp.next(a, True{}, t)
      +ok2 = Cd.Exp.ok2(a, True{}, t)
      +p1 = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0n, d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Exp.need(e, ok2, u, p1)), Env.top(ev),
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0, Cd.Word32.k{0}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, ok2, u, p1))); Is.out.top.need.ge(e, ok2, u, p1)),
        K.le.trans(Ex.Out.top(Cd.Exp.need(e, ok2, u, p1)), Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, t, r)), Env.top(ev), Is.out.top.need.ge(a, True{}, t, Cd.Exp.need(e, ok2, u, p1)), htop_o))
      +ws2 = Nt.Wds.set(St.ws(st), Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(St.ws(st), Nt.Flat.at())), a0, ew), Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))})
      +st2 = St.set_ws(st, ws2)
      +_tu25 = Is.step.flat_set(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank,
        a, e, a0, ew, d0, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
        env_ok.top1(ev, cl, Mch.m(mc), d, eo), hvs_top, htop_o, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo),
        hva, hve, eva, eve, et, hiw, hsi, hb, at)
      +hiw_d = iwo_step5.iwo(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu25)
      st5 = iwo_step5.st(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), ev, cl, bank, vs, st2, d0, d0, mc, _tu25)
      step5.to_out(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), InsBound(nf, d_ins, Env.fs(ev)), InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, Env.fs(ev)), nf, ev, cl, bank,
        Nt.Ins.flat_set{a, e, d_ins}, d_ins, vs, vs, st, st2, d0, mc, K.le.refl(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, Env.fs(ev))),
        +oks => K.trans4(Nt.Res, InsRun(nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, oks),
          Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), w), St.nt(st, ev, oks)), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), ew), St.nt(st, ev, oks)), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
          Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))), Nt.Mem.get(St.ws(st), Nt.Flat.at()), a0, ew), St.nt(st, ev, oks)), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
          InsRun(nf, d_ins, vs, st2, ev, oks), ins.run.flat_set(nf, a, e, d_ins, vs, St.nt(st, ev, oks), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), w), St.nt(st, ev, oks)), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
            ExpRun(e, vs, st), Some{ew}, eve),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), z, ew), St.nt(st, ev, oks)), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            ExpRun(a, vs, st), Some{Nt.Wd.adr{a0}}, eva),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(k, Nt.Mem.get(St.ws(st), Nt.Flat.at()), a0, ew), St.nt(st, ev, oks)), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
            Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))), True{}, et)),
        st5, +k1 => +m1 => +pc1 => +kc1 => s3 => hb1 => hsi1 => at1 => go_d(st2)(k1)(m1)(pc1)(kc1)(s3)((ht_d0, (hiw_d, hb1)))(hsi1)(at1))

def exec.flat_set.of(me: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  +eme: {ExpRun(e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool}, +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d: GoSame(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), w), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
          Nt.Res.wrong{}, ins.run.flat_set(nf, a, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), w), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
            ExpRun(e, vs, st), None{}, enone)))
    case Some{+ew} +eve:
      with.split(Nat, a0 => {ExpRun(a, vs, st) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
        {Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), ew) == None{} : Maybe<&2, Nt.Wd>},
        ExecOut(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc),
        flat.set.split(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), ew),
        +a0 => eva =>
          exec.flat_set.ok(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(St.ws(st), Nt.Flat.at()))), nf, a, e, d_ins, r, a0, ew,
            ev, cl, bank, vs, st, mc, pc, kc, d, {==}, eve, eva, eo, hvs_top, htop_o, hva, hve, hiw, hsi, hb, at, go_d),
        efs =>
          out.wrong(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.flat_set{a, e, d_ins}, vs, st, mc,
            K.trans3(Nt.Res, InsRun(nf, Nt.Ins.flat_set{a, e, d_ins}, vs, st, ev, Nil{}),
              Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), w), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
              Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), ew), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
              Nt.Res.wrong{}, ins.run.flat_set(nf, a, e, d_ins, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), w), St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev)))),
                ExpRun(e, vs, st), Some{ew}, eve),
              Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.state(Nt.State.flat.of(z, St.nt(st, ev, Nil{})), s2 => Nt.Ins.run(nf, d_ins, vs, s2, Env.fs(ev))),
                Nt.Flat.set(Nt.Mem.get(St.ws(st), Nt.Flat.at()), ExpRun(a, vs, st), ew), None{}, efs))))

# 4.11 exec.ret & 4.12 exec.trap
def exec.ret.of(me: Maybe<&2, Nt.Wd>, +nf: Nat, +e: Nt.Exp, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eme: {ExpRun(e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.ret{e}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.ret{e}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.ret{e}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(InsBound(nf, Nt.Ins.ret{e}, Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc):
  match me eme:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.ret{e}, Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.ret{e}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.ret{w, St.nt(st, ev, Nil{})}), Nt.Res.wrong{},
          ins.run.ret(nf, e, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.ret{w, St.nt(st, ev, Nil{})}), ExpRun(e, vs, st), None{}, enone)))
    case Some{+we} +eve:
      +t = Nv.Wds.length(vs)
      out.ret(Nat.add(Ex.Exp.budget(e), 2n), InsBound(nf, Nt.Ins.ret{e}, Env.fs(ev)), nf, ev, cl, Nt.Ins.ret{e}, vs, st, mc, we,
        K.le.refl(Nat.add(Ex.Exp.budget(e), 2n)),
        +tail => Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.ret{e}, vs, st, ev, tail),
          Nt.Res.word(ExpRun(e, vs, st), w => Nt.Res.ret{w, St.nt(st, ev, tail)}), Nt.Res.ret{we, St.nt(st, ev, tail)},
          ins.run.ret(nf, e, vs, St.nt(st, ev, tail), Env.fs(ev)),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => Nt.Res.ret{w, St.nt(st, ev, tail)}), ExpRun(e, vs, st), Some{we}, eve)),
        Is.ret.code5(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.pc(cl), Cal.bank(cl), Cal.vs(cl), Cal.cs(cl), bank,
          e, we, t, r, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
          K.le.refl(t), hvs_top, htop_o, env_ok.hvc(ev, cl, Mch.m(mc), d, eo), env_ok.hsp(ev, cl, Mch.m(mc), d, eo),
          env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo), hve, eve, env_ok.dat(ev, cl, Mch.m(mc), d, eo), hiw, hsi, hb, at))

def exec.trap(+nf: Nat, +r: Cd.Out, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.trap{}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc), at: AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(InsBound(nf, Nt.Ins.trap{}, Env.fs(ev)), nf, ev, cl, Nt.Ins.trap{}, vs, st, mc):
  out.trap(3n, InsBound(nf, Nt.Ins.trap{}, Env.fs(ev)), nf, ev, cl, Nt.Ins.trap{}, vs, st, mc,
    {==}, ins.run.trap(nf, vs, St.nt(st, ev, Nil{}), Env.fs(ev)),
    Is.step.trap(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank, r,
      Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev),
      env_ok.top1(ev, cl, Mch.m(mc), d, eo), env_ok.hsp(ev, cl, Mch.m(mc), d, eo), hsi, hb, at))

# 4.13 exec.call
def exec.call.arity(ok: Bool, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +evws: {ExpsRun(es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc),
  go_callee: GoCallee(p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(Mch.m(mc), m2) -> PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    AtF(ev, cl, bank, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(InsBound(1n+p, d_ins, Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Nt.Res.then(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => Nt.Res.then(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.then(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
            ExpsRun(es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Nt.Res.then(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
            Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Res.then(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
            Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +sp0 = Cal.sp(cl)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
      with.prog_lead(ev, Mch.m(mc), Nt.Fn.rt{u}, f0, ar, body_f,
        ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc),
        lookup.prog_env(ev, Mch.m(mc), Nt.Fn.rt{u}, f0, ar, body_f, env_ok.pe(ev, cl, Mch.m(mc), d, eo), hfind),
        +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => hl_f => +hb_f =>
          +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d, hd_lt)
          +hd_sp = env_ok.hd_sp(ev, cl, Mch.m(mc), d, eo)
          +hsp_call : Li.Le(3n+sp0, Nu.n16()) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.k{Nu.n16()}, (hd_le, (hd_sp, Unit{})), {==})
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), 2n+sp0), 15n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
          +hev = exps_eval.ev(es, ws_args, vs, St.ws(st), St.gs_r(st), St.pg(st), Is.exps.runs.eval(es, vs, St.ws(st), St.gs_r(st), St.pg(st), ws_args, evws))
          +ab = args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
          +hlen_ws = le2.fst(Nv.Wds.length(ws_args), Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +hlim_ws = le2.snd(Nv.Wds.length(ws_args), Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +cg = Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0)
          +hvs1 = K.le.trans(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Env.top(ev),
            le2.fst(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), cg), htop_o)
          +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Env.top(ev),
            le2.snd(1n+t, Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, t, r)), cg), htop_o)
          +hiw_d0 = Is.iwo.drop_call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, d0, Env.n(ev), hiw)
          +co0 = Is.call.put5(es, ws_args, Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Nil{}, Cal.saved(cl), bank, K.le.of_zero(Cal.sp(cl)),
            Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, d0, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
            env_ok.top1(ev, cl, Mch.m(mc), d, eo), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hsp_call,
            env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo), hves, hev, hiw, hsi, Unit{}, hb, at)
          co : Is.CallOut5(Ct.Exps.budget(es), Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, ws_args, Cal.saved(cl), bank, at_f, t, d0, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)) =
            (%number.fn.eq(Env.n(ev), Nt.Fn.rt{u}, at_f, hpl_f) : Is.CallOut5(Ct.Exps.budget(es), Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, ws_args, Cal.saved(cl), bank, _, t, d0, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)); co0)
          c2 : Is.CallOut5(Nat.add(Ct.Exps.budget(es), 2n), Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, ws_args, Cal.saved(cl), bank, to_f, t, d0, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)) =
            Ld.call(Nt.Fn.rt{u}, to_f, Ct.Exps.budget(es), Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, ws_args, Cal.saved(cl), bank, at_f, t, d0, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev),
              env_ok.top4(ev, cl, Mch.m(mc), d, eo), hlen_ws, hsp_call, hl_f, co)
          with.call5(Nat.add(Ct.Exps.budget(es), 2n), ev, cl, bank, vs, ws_args, st, to_f, d0, mc,
            ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc), c2,
            +k1 => +m1 => +pc_c => +kc_a => +hge1 => +hk1 => +s3_1 => hdat_c => hbd_1 => hsi_1 => at_1 =>
              +eo_cal : EnvOk(ev, Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev))) =
                (env_ok.most(ev, cl, Mch.m(mc), d, eo),
                 (Ss.prog_env.same3(Env.c(ev), Env.ds(ev), Env.top(ev), Env.ps(ev), Env.ls(ev), Env.ms(ev), Mch.m(mc), m1, s3_1, env_ok.pe(ev, cl, Mch.m(mc), d, eo)),
                  (hdat_c, (hvs1, hd_sp_f))))
              sub_f = out.weaken(InsBound(p, body_f, Env.fs(ev)), FnBound(p, Env.fs(ev)), p, ev, Cal.push(cl, pc_c, bank, vs), body_f, ws_args, st, Mch.step0(mc, ev, k1, m1),
                fn.bound.find(p, Env.fs(ev), Nt.Fn.rt{u}, f0, ar, body_f, hfind),
                go_callee(ws_args)(body_f)(to_f)(pc_c)(k1)(m1)(ProgBodyKc(body_f, Nv.Wds.length(ws_args), to_f))(eo_cal)(
                  prog_body.code_ok(Env.at(ev, Nt.Fn.rt{u}), Mch.m(mc), m1, Nt.Fn.rt{u}, ar, body_f, to_f, ws_args, s3_1, ear, hvi_f, htop_f, hiw_f, hb_f))(hsi_1)(at_1))
              out.chain_call(Nat.add(Ct.Exps.budget(es), 2n), FnBound(p, Env.fs(ev)), InsBound(1n+p, d_ins, Env.fs(ev)), InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Env.fs(ev)),
                p, ev, cl, bank, Nt.Ins.call{u, es, d_ins}, body_f, d_ins, vs, ws_args, st, pc_c, mc, k1, m1,
                K.le.refl(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Env.fs(ev))), hge1, hk1, s3_1,
                +oks => K.trans3(Nt.Res, InsRun(1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, oks),
                  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Nt.Res.then(InsRun(p, b, ws_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
                  Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => Nt.Res.then(InsRun(p, b, ws_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
                  Nt.Res.then(InsRun(p, body_f, ws_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
                  Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.then(InsRun(p, b, xs0, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
                    ExpsRun(es, vs, st), Some{ws_args}, evws),
                  Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Nt.Res.then(InsRun(p, b, ws_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
                    Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Res.then(InsRun(p, b, ws_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
                    Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                sub_f,
                +w_out => +st2 => +k2 => +m2 => +gs2 => +s3_2 => hsi2 => at2 =>
                  go_d(w_out)(st2)(k1)(k2)(m2)(pc_c)(kc_a)(gs2)(same3.trans(Mch.m(mc), m1, m2, s3_2, s3_1))(
                    post.snoc(ev, d_ins, r, vs, w_out, m2, U32.add(pc_c, 4), kc_a, hvs1, ht_d0, hiw_d0,
                      Bl.block.same3(Ex.Out.xs(d0), Env.n(ev), m1, m2, U32.add(pc_c, 4), kc_a, s3_2, hbd_1)))(hsi2)(at2))))

def exec.call.find(mf: Maybe<&2, Nt.Fun>, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emf: {Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}) == mf : Maybe<&2, Nt.Fun>},
  +evws: {ExpsRun(es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_callee: GoCallee(p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(Mch.m(mc), m2) -> PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    AtF(ev, cl, bank, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(InsBound(1n+p, d_ins, Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(1n+p, Nt.Ins.call{u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Nt.Res.then(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.then(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
            ExpsRun(es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Nt.Res.then(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
            Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.call.arity(Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, u, es, d_ins, r, ws_args, f0, ar, body_f,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, evws, hfind, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_d)

def exec.call.of(mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emws: {ExpsRun(es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_callee: GoCallee(p, ev, cl, bank, vs, st, mc, u),
  go_d: @+w_out: Nt.Wd -> @+st2: St -> @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(Mch.m(mc), m2) -> PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m2, U32.add(pc_c, 4), kc_a) ->
    SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m2) ->
    AtF(ev, cl, bank, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2), U32.add(pc_c, 4)) ->
    ExecOut(InsBound(1n+p, d_ins, Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2))) ->
  ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.call{u, es, d_ins}, vs, st, mc,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.then(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
          ExpsRun(es, vs, st), None{}, enone))
    case Some{+ws_args} evws:
      exec.call.find(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), p, u, es, d_ins, r, ws_args, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eo, hvs_top, htop_o, hves, hd_lt, hiw, hsi, hb, at, go_callee, go_d)

# 4.14 exec.fix
def exec.fix.true(ma: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  ema: {ExpRun(a, vs, st) == ma : Maybe<&2, Nt.Wd>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Bl.Same3(Mch.m(mc), m_t),
  +et_st: {TestRun(o, x, y, vs, st) == Some{True{}} : Maybe<&2, Bool>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +ht_h0: BTop(ev, FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_h0: Iwo(ev, FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: SI(ev, cl, bank, vs, st, m_t),
  hb_t: Blk(ev, FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: AtF(ev, cl, bank, Mch.step0(mc, ev, k_t, m_t), pc_t), go_d: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match ma ema:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(a, vs, st), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})), Nt.Res.wrong{},
          ins.run.fix.true(nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{}, et_st),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{})), ExpRun(a, vs, st), None{}, enone)))
    case Some{+wa} +eva:
      +t = Nv.Wds.length(vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +m0 = FixM0(u, es, t, q0)
      +gm = FixGm(u, es, t, q0)
      +he = Ex.out.top.exp(a, t, t, gm)
      +hvs1 = K.le.trans(1n+t, Ex.Out.top(FixH0(a, u, es, t, q0)), Env.top(ev),
        le2.fst(1n+t, Ex.Out.top(FixH0(a, u, es, t, q0)), Ex.Out.top(gm), Ex.Out.top(FixH0(a, u, es, t, q0)), he), ht_h0)
      +ht_q0 = K.le.trans(Ex.Out.top(q0), Ex.Out.top(gm), Env.top(ev), Is.oe.top(gm, q0, fix.oe.gm_q(u, es, t, q0)),
        K.le.trans(Ex.Out.top(gm), Ex.Out.top(FixH0(a, u, es, t, q0)), Env.top(ev),
          le2.snd(1n+t, Ex.Out.top(FixH0(a, u, es, t, q0)), Ex.Out.top(gm), Ex.Out.top(FixH0(a, u, es, t, q0)), he), ht_h0))
      +hsp = env_ok.hsp(ev, cl, Mch.m(mc), d, eo)
      +vs2 = Nt.Wds.snoc(vs, wa)
      +st_let =
        Is.step.let(Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Cal.saved(cl), bank,
          a, wa, gm, Sure.Steps(k_t, Mch.cfg(mc), Env.most(ev)), m_t, pc_t, kc_t, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
          hvs_top, ht_h0, hsp, env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo), hva, eva, hiw_h0, hsi_t, hb_t, at_t)
      +hiw_q0 = Is.oe.iwo(gm, q0, fix.oe.gm_q(u, es, t, q0), Env.n(ev),
        iwo_step5.iwo(Ex.Exp.budget(a), ev, cl, bank, vs2, st, gm, gm, Mch.step0(mc, ev, k_t, m_t), st_let))
      with.step5(Ex.Exp.budget(a), ev, cl, bank, vs2, st, gm, Mch.step0(mc, ev, k_t, m_t),
        ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc),
        iwo_step5.st(Ex.Exp.budget(a), ev, cl, bank, vs2, st, gm, gm, Mch.step0(mc, ev, k_t, m_t), st_let),
        +k_a => +m_a => +pc_a => +kc_a => +hk_a => +s3_a => hb_a => hsi_a => at_a =>
          with.step5(2n, ev, cl, bank, vs2, st, q0, Mch.step0(Mch.step0(mc, ev, k_t, m_t), ev, k_a, m_a),
            ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc),
            exec.step_go(q0, m0, ev, cl, bank, vs2, st, Mch.step0(Mch.step0(mc, ev, k_t, m_t), ev, k_a, m_a), pc_a, kc_a,
              snoc.valid_le(vs, wa, Env.top(ev), hvs1), env_ok.top1(ev, cl, Mch.m(mc), d, eo), hsp, Is.oe.peel(m0, q0, fix.oe.m_q(u, es, t, q0)), hsi_a, hb_a, at_a),
            +k_g => +m_g => +pc_g => +kc_g => +hk_g => +s3_g => hb_g => hsi_g => at_g =>
              +k_all = Nat.add(Nat.add(k_t, k_a), k_g)
              +s3_all = same3.trans(Mch.m(mc), m_a, m_g, s3_g, same3.trans(Mch.m(mc), m_t, m_a, s3_a, s3_t))
              +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
              +ba2 = Nat.add(Ex.Exp.budget(a), 2n)
              +b_cal = Nat.add(Nat.add(Ct.Exps.budget(es), 2n), Nat.add(FnBoundPrev(nf, Env.fs(ev)), 4n))
              +b1 = Nat.add(bt, ba2)
              +hk_all = Li.le([k_t, bt, k_a, Ex.Exp.budget(a), k_g],
                [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}, Li.Two{Li.E.v{4n}, Li.E.k{2n}}],
                Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{4n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.k{2n}}}, (hk_t, (hk_a, (hk_g, Unit{}))), {==})
              +hle = Li.le([bt, ba2, Nat.max(ba2, b_cal), InsBound(nf, d_ins, Env.fs(ev))], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}],
                Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{3n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (Mx.max.l(ba2, b_cal), Unit{}), {==})
              +at_all : AtF(ev, cl, bank, Mch.step0(mc, ev, k_all, m_g), pc_g) =
                (%Equal.sym(Md.Cfg, Sure.Steps(k_all, Mch.cfg(mc), Env.most(ev)),
                  Sure.Steps(k_g, Sure.Steps(k_a, Sure.Steps(k_t, Mch.cfg(mc), Env.most(ev)), Env.most(ev)), Env.most(ev)),
                  steps.add2(k_t, k_a, k_g, Mch.cfg(mc), Env.most(ev))) :
                  AtF(ev, cl, bank, Mch{_, m_g, Mch.gs(mc)}, pc_g); at_g)
              out.lift(b1, InsBound(nf, d_ins, Env.fs(ev)), InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, nf, ev, cl,
                Nt.Ins.fix{o, x, y, a, u, es, d_ins}, d_ins, vs, vs2, st, st, mc, k_all, m_g, hle, hk_all, s3_all,
                Li.le([nf, k_all], [], Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Unit{}, {==}),
                +oks => Equal.trans(Nt.Res, InsRun(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, oks),
                  Nt.Res.word(ExpRun(a, vs, st), w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)),
                  InsRun(nf, d_ins, vs2, st, ev, oks), ins.run.fix.true(nf, o, x, y, a, u, es, d_ins, vs, st, ev, oks, et_st),
                  Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, w => InsRun(nf, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks)), ExpRun(a, vs, st), Some{wa}, eva)),
                go_d(wa)(st)(k_all)(m_g)(pc_g)(kc_g)(Mch.gs(mc))(s3_all)(post.snoc(ev, d_ins, r, vs, wa, m_g, pc_g, kc_g, hvs1, ht_q0, hiw_q0, hb_g))(hsi_g)(at_all))))

def FixFalseGoD(+p: Nat, +d_ins: Nt.Ins, +r: Cd.Out, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +mc: Mch, +k_t: Nat) -> Type:
  @+w_out: Nt.Wd -> @+st2: St -> @+k1: Nat -> @+k2: Nat -> @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(Mch.m(mc), m3) -> PostCode(ev, d_ins, r, Nt.Wds.snoc(vs, w_out), m3, pc3, kc3) ->
    SI(ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, m3) ->
    AtF(ev, cl, bank, Mch.step(Mch.step(Mch.step(Mch.step0(mc, ev, k_t, m3), ev, k1, m3, Mch.gs(mc)), ev, k2, m3, gs2), ev, k3, m3, gs2), pc3) ->
    ExecOut(InsBound(1n+p, d_ins, Env.fs(ev)), 1n+p, ev, cl, d_ins, Nt.Wds.snoc(vs, w_out), st2,
      Mch.step(Mch.step(Mch.step(Mch.step0(mc, ev, k_t, m3), ev, k1, m3, Mch.gs(mc)), ev, k2, m3, gs2), ev, k3, m3, gs2))

def exec.fix.false.arity(ok: Bool, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Bl.Same3(Mch.m(mc), m_t),
  +ef_st: {TestRun(o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {ExpsRun(es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo_t: EnvOk(ev, cl, m_t, d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d) == True{} : Bool},
  +ht_m0: BTop(ev, FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_m0: Iwo(ev, FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: SI(ev, cl, bank, vs, st, m_t),
  hb_t: Blk(ev, FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: AtF(ev, cl, bank, Mch.step0(mc, ev, k_t, m_t), pc_t),
  go_callee: GoCallee(p, ev, cl, bank, vs, st, Mch.step0(mc, ev, k_t, m_t), u),
  go_d: FixFalseGoD(p, d_ins, r, ev, cl, bank, vs, mc, k_t)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        K.trans4(Nt.Res, InsRun(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(ExpsRun(es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => Nt.Res.need(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(a, vs, st), w => InsRun(1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}),
            _ => Nt.Res.words(ExpsRun(es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))))),
            TestRun(o, x, y, vs, st), Some{False{}}, ef_st),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
            ExpsRun(es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
            Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Res.need(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
            Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +sp0 = Cal.sp(cl)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +p1 = FixP1(q0)
      +tr = FixTr(t, q0)
      +m0 = FixM0(u, es, t, q0)
      +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
      with.prog_lead(ev, m_t, Nt.Fn.rt{u}, f0, ar, body_f,
        ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc),
        lookup.prog_env(ev, m_t, Nt.Fn.rt{u}, f0, ar, body_f, env_ok.pe(ev, cl, m_t, d, eo_t), hfind),
        +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => hl_f => +hb_f =>
          +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d, hd_lt)
          +hd_sp = env_ok.hd_sp(ev, cl, m_t, d, eo_t)
          +hsp_call : Li.Le(3n+sp0, Nu.n16()) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.k{Nu.n16()}, (hd_le, (hd_sp, Unit{})), {==})
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), 2n+sp0), 15n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (hd_sp, Unit{})), {==})
          +hev = exps_eval.ev(es, ws_args, vs, St.ws(st), St.gs_r(st), St.pg(st),
            Is.exps.runs.eval(es, vs, St.ws(st), St.gs_r(st), St.pg(st), ws_args, evws))
          +ab = args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
          +hlen_ws = le2.fst(Nv.Wds.length(ws_args), Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +hlim_ws = le2.snd(Nv.Wds.length(ws_args), Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +cg = Is.out.top.call.ge(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, t, 0n, t, tr)
          +hvs1 = K.le.trans(1n+t, Ex.Out.top(m0), Env.top(ev),
            le2.fst(1n+t, Ex.Out.top(m0), Ex.Out.top(tr), Ex.Out.top(m0), cg), ht_m0)
          +ht_q0 = K.le.trans(Ex.Out.top(q0), Ex.Out.top(m0), Env.top(ev), Is.oe.top(m0, q0, fix.oe.m_q(u, es, t, q0)), ht_m0)
          +hiw_q0 = Is.oe.iwo(m0, q0, fix.oe.m_q(u, es, t, q0), Env.n(ev), hiw_m0)
          +mc_t = Mch.step0(mc, ev, k_t, m_t)
          +co0 = Is.call.put5(es, ws_args, Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Nil{}, Cal.saved(cl), bank, K.le.of_zero(Cal.sp(cl)),
            Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, tr, Mch.cfg(mc_t), m_t, pc_t, kc_t, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
            env_ok.top1(ev, cl, m_t, d, eo_t), K.le.refl(t), hvs_top, ht_m0, hlen_ws, hlim_ws, hsp_call,
            env_ok.bools(ev), env_ok.inj(ev, cl, m_t, d, eo_t), hves, hev, hiw_m0, hsi_t, Unit{}, hb_t, at_t)
          co : Is.CallOut5(Ct.Exps.budget(es), Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, ws_args, Cal.saved(cl), bank, at_f, t, tr, Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)) =
            (%number.fn.eq(Env.n(ev), Nt.Fn.rt{u}, at_f, hpl_f) : Is.CallOut5(Ct.Exps.budget(es), Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, ws_args, Cal.saved(cl), bank, _, t, tr, Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)); co0)
          c2 : Is.CallOut5(Nat.add(Ct.Exps.budget(es), 2n), Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, ws_args, Cal.saved(cl), bank, to_f, t, tr, Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)) =
            Ld.call(Nt.Fn.rt{u}, to_f, Ct.Exps.budget(es), Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, ws_args, Cal.saved(cl), bank, at_f, t, tr, Mch.cfg(mc_t), m_t, 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev),
              env_ok.top4(ev, cl, m_t, d, eo_t), hlen_ws, hsp_call, hl_f, co)
          with.call5(Nat.add(Ct.Exps.budget(es), 2n), ev, cl, bank, vs, ws_args, st, to_f, tr, mc_t,
            ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc), c2,
            +k1 => +m1 => +pc_c => +kc_tr => +hge1 => +hk1 => +s3_1 => hdat_c => hb_tr1 => hsi_1 => at_1 =>
              +eo_cal : EnvOk(ev, Cal.push(cl, pc_c, bank, vs), m1, Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev))) =
                (env_ok.most(ev, cl, m_t, d, eo_t),
                 (Ss.prog_env.same3(Env.c(ev), Env.ds(ev), Env.top(ev), Env.ps(ev), Env.ls(ev), Env.ms(ev), m_t, m1, s3_1, env_ok.pe(ev, cl, m_t, d, eo_t)),
                  (hdat_c, (hvs1, hd_sp_f))))
              sub_f = out.weaken(InsBound(p, body_f, Env.fs(ev)), FnBound(p, Env.fs(ev)), p, ev, Cal.push(cl, pc_c, bank, vs), body_f, ws_args, st, Mch.step0(mc_t, ev, k1, m1),
                fn.bound.find(p, Env.fs(ev), Nt.Fn.rt{u}, f0, ar, body_f, hfind),
                go_callee(ws_args)(body_f)(to_f)(pc_c)(k1)(m1)(ProgBodyKc(body_f, Nv.Wds.length(ws_args), to_f))(eo_cal)(
                  prog_body.code_ok(Env.at(ev, Nt.Fn.rt{u}), m_t, m1, Nt.Fn.rt{u}, ar, body_f, to_f, ws_args, s3_1, ear, hvi_f, htop_f, hiw_f, hb_f))(hsi_1)(at_1))
              +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
              +ba2 = Nat.add(Ex.Exp.budget(a), 2n)
              +b_cf = Nat.add(Nat.add(Ct.Exps.budget(es), 2n), Nat.add(FnBound(p, Env.fs(ev)), 4n))
              +b_rem = Nat.add(Nat.max(ba2, b_cf), InsBound(1n+p, d_ins, Env.fs(ev)))
              +hle_rem = Li.le([Nat.add(Ct.Exps.budget(es), 2n), FnBound(p, Env.fs(ev)), Nat.max(ba2, b_cf), InsBound(1n+p, d_ins, Env.fs(ev))],
                [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{4n}}}, Li.E.v{2n}}],
                Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{4n}, Li.E.v{3n}}}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}},
                (Mx.max.r(ba2, b_cf), Unit{}), {==})
              sub_rem = out.chain_fix(Nat.add(Ct.Exps.budget(es), 2n), FnBound(p, Env.fs(ev)), InsBound(1n+p, d_ins, Env.fs(ev)), b_rem,
                p, ev, cl, bank, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, body_f, d_ins, q0, vs, ws_args, st, pc_c, kc_tr, mc_t, k1, m1,
                hle_rem, hge1, hk1, s3_1, hvs1, env_ok.hvc(ev, cl, m_t, d, eo_t), env_ok.hsp(ev, cl, m_t, d, eo_t),
                env_ok.bools(ev), env_ok.inj(ev, cl, m_t, d, eo_t), dat.same3(cl, m_t, m1, s3_1, env_ok.dat(ev, cl, m_t, d, eo_t)), hb_tr1,
                +oks => K.trans4(Nt.Res, InsRun(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, oks),
                  Nt.Res.words(ExpsRun(es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
                  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(p, b, ws_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
                  Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => Nt.Res.need(InsRun(p, b, ws_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
                  Nt.Res.need(InsRun(p, body_f, ws_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))),
                  Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(a, vs, st), w => InsRun(1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, oks),
                    _ => Nt.Res.words(ExpsRun(es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))))),
                    TestRun(o, x, y, vs, st), Some{False{}}, ef_st),
                  Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
                    ExpsRun(es, vs, st), Some{ws_args}, evws),
                  Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(p, b, ws_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
                    Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => Nt.Res.need(InsRun(p, b, ws_args, st, ev, oks), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
                    Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                sub_f,
                +w_out => +st2 => +k2 => +k3 => +m2 => +m3 => +pc3 => +kc3 => +gs2 => s3_2 => s3_3 => hsi3 => hb3 => at3 =>
                  go_d(w_out)(st2)(k1)(k2)(k3)(m3)(pc3)(kc3)(gs2)(
                    same3.trans(Mch.m(mc), m2, m3, s3_3, same3.trans(Mch.m(mc), m1, m2, s3_2, same3.trans(Mch.m(mc), m_t, m1, s3_1, s3_t))))(
                    post.snoc(ev, d_ins, r, vs, w_out, m3, pc3, kc3, hvs1, ht_q0, hiw_q0, hb3))(hsi3)(at3))
              out.lift(bt, b_rem, InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 1n+p, 1n+p, ev, cl,
                Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs, st, st, mc, k_t, m_t,
                K.le.refl(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev))), hk_t, s3_t,
                Li.le([k_t, p], [], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==}),
                _ => {==}, sub_rem)))

def exec.fix.false.find(mf: Maybe<&2, Nt.Fun>, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  emf: {Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}) == mf : Maybe<&2, Nt.Fun>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Bl.Same3(Mch.m(mc), m_t),
  +ef_st: {TestRun(o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {ExpsRun(es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo_t: EnvOk(ev, cl, m_t, d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d) == True{} : Bool},
  +ht_m0: BTop(ev, FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_m0: Iwo(ev, FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: SI(ev, cl, bank, vs, st, m_t),
  hb_t: Blk(ev, FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: AtF(ev, cl, bank, Mch.step0(mc, ev, k_t, m_t), pc_t),
  go_callee: GoCallee(p, ev, cl, bank, vs, st, Mch.step0(mc, ev, k_t, m_t), u),
  go_d: FixFalseGoD(p, d_ins, r, ev, cl, bank, vs, mc, k_t)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(ExpsRun(es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(a, vs, st), w => InsRun(1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}),
            _ => Nt.Res.words(ExpsRun(es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))))),
            TestRun(o, x, y, vs, st), Some{False{}}, ef_st),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
            ExpsRun(es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => Nt.Res.need(InsRun(p, b, ws_args, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))),
            Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.fix.false.arity(Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, o, x, y, a, u, es, d_ins, r, ws_args, f0, ar, body_f,
        ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d, {==}, hk_t, s3_t, ef_st, evws, hfind, eo_t, hvs_top, hves, hd_lt, ht_m0, hiw_m0, hsi_t, hb_t, at_t, go_callee, go_d)

def exec.fix.false.exps(mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +k_t: Nat, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32, +d: Nat,
  emws: {ExpsRun(es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +hk_t: L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))), +s3_t: Bl.Same3(Mch.m(mc), m_t),
  +ef_st: {TestRun(o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>},
  +eo_t: EnvOk(ev, cl, m_t, d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_lt: {Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d) == True{} : Bool},
  +ht_m0: BTop(ev, FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_m0: Iwo(ev, FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hsi_t: SI(ev, cl, bank, vs, st, m_t),
  hb_t: Blk(ev, FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t),
  at_t: AtF(ev, cl, bank, Mch.step0(mc, ev, k_t, m_t), pc_t),
  go_callee: GoCallee(p, ev, cl, bank, vs, st, Mch.step0(mc, ev, k_t, m_t), u),
  go_d: FixFalseGoD(p, d_ins, r, ev, cl, bank, vs, mc, k_t)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, ev, Nil{}),
          Nt.Res.words(ExpsRun(es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(a, vs, st), w => InsRun(1n+p, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}),
            _ => Nt.Res.words(ExpsRun(es, vs, st), +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev)))))),
            TestRun(o, x, y, vs, st), Some{False{}}, ef_st),
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), Nv.Wds.length(xs0)), b => Nt.Res.need(InsRun(p, b, xs0, st, ev, Nil{}), w => s2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), s2, Env.fs(ev))))),
            ExpsRun(es, vs, st), None{}, enone)))
    case Some{+ws_args} evws:
      exec.fix.false.find(Nt.Fun.find(Env.fs(ev), Nt.Fn.rt{u}), p, o, x, y, a, u, es, d_ins, r, ws_args,
        ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d, {==}, hk_t, s3_t, ef_st, evws, eo_t, hvs_top, hves, hd_lt, ht_m0, hiw_m0, hsi_t, hb_t, at_t, go_callee, go_d)

def GoFixFalse(+nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +d: Nat) -> Type:
  @+p: Nat -> {nf == 1n+p : Nat} -> @+k_t: Nat -> @+m_t: Mm.Buffers -> @+pc_t: U32 -> @+kc_t: U32 ->
    L.Le(k_t, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))) -> Bl.Same3(Mch.m(mc), m_t) ->
    {TestRun(o, x, y, vs, st) == Some{False{}} : Maybe<&2, Bool>} -> EnvOk(ev, cl, m_t, d) ->
    PostOut(ev, FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)), m_t, pc_t, kc_t) ->
    SI(ev, cl, bank, vs, st, m_t) -> AtF(ev, cl, bank, Mch.step0(mc, ev, k_t, m_t), pc_t) ->
    ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc)

def exec.fix.branch(res: Bool, nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +d: Nat,
  +evx: {ExpRun(x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {ExpRun(y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +evt: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +ht_h0: BTop(ev, FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  +hiw_h0: Iwo(ev, FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))),
  st5: Step5R(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), ev, cl, bank, vs, st,
    Bool.pick(Cd.Out, res, FixH0(a, u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r)),
      FixM0(u, es, Nv.Wds.length(vs), Cd.Ins.code(d_ins, 1n+Nv.Wds.length(vs), r))), mc),
  go_d_true: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc),
  go_false: GoFixFalse(nf, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, d)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match res nf evt st5 go_d_true go_false:
    case True{} +nf0 +et st0 gdt _:
      (+k_t, (+m_t, (+pc_t, (+kc_t, (+hk_t, (+s3_t, (hb_t, (hsi_t, at_t)))))))) = st0
      exec.fix.true(ExpRun(a, vs, st), nf0, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d,
        {==}, hk_t, s3_t, test.run.eq(o, x, y, vs, st, xw, yw, Some{True{}}, evx, evy, et), eo, hvs_top, hva, ht_h0, hiw_h0, hsi_t, hb_t, at_t, gdt)
    case False{} 0n +ef st0 _ _:
      (+k_t, (+m_t, (+pc_t, (_, (_, (_, (_, (_, at_t)))))))) = st0
      out.more.at(InsBound(0n, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), 0n, ev, cl, bank,
        Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc, k_t, m_t, pc_t, Li.le([k_t], [], Li.E.k{0n}, Li.E.v{0n}, Unit{}, {==}),
        Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, ExpRun(a, vs, st), w => InsRun(0n, d_ins, Nt.Wds.snoc(vs, w), st, ev, Nil{}), _ => Nt.Res.more{}),
          TestRun(o, x, y, vs, st), Some{False{}}, test.run.eq(o, x, y, vs, st, xw, yw, Some{False{}}, evx, evy, ef)), at_t)
    case False{} 1n++p +ef st0 _ gfl:
      (+k_t, (+m_t, (+pc_t, (+kc_t, (+hk_t, (+s3_t, (hb_t, (hsi_t, at_t)))))))) = st0
      +t = Nv.Wds.length(vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +m0 = FixM0(u, es, t, q0)
      +ht_m0 = K.le.trans(Ex.Out.top(m0), Ex.Out.top(FixH0(a, u, es, t, q0)), Env.top(ev), Is.oe.top(FixH0(a, u, es, t, q0), m0, fix.oe.h_m(a, u, es, t, q0)), ht_h0)
      +hiw_m0 = Is.oe.iwo(FixH0(a, u, es, t, q0), m0, fix.oe.h_m(a, u, es, t, q0), Env.n(ev), hiw_h0)
      gfl(p)({==})(k_t)(m_t)(pc_t)(kc_t)(hk_t)(s3_t)(test.run.eq(o, x, y, vs, st, xw, yw, Some{False{}}, evx, evy, ef))(
        env_ok.same3(ev, cl, Mch.m(mc), m_t, d, s3_t, eo))((ht_m0, (hiw_m0, hb_t)))(hsi_t)(at_t)

def exec.fix.test(mt: Maybe<&2, Bool>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emt: {Nt.Test.run(o, xw, yw) == mt : Maybe<&2, Bool>},
  +evx: {ExpRun(x, vs, st) == Some{xw} : Maybe<&2, Nt.Wd>}, +evy: {ExpRun(y, vs, st) == Some{yw} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool}, +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d_true: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc),
  go_false: GoFixFalse(nf, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, d)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mt emt:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        ins.run.fix.none(nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{}, test.run.eq(o, x, y, vs, st, xw, yw, None{}, evx, evy, enone)))
    case Some{+res} +eres:
      +t = Nv.Wds.length(vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +m0 = FixM0(u, es, t, q0)
      +gm = FixGm(u, es, t, q0)
      +h0 = FixH0(a, u, es, t, q0)
      +bo = Bool.pick(Cd.Out, res, h0, m0)
      +bt = Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n))
      phm = Ex.peel.trans(h0, gm, m0, Ex.peel.exp(a, t, t, gm), Ex.peel.go(Cd.Out.count(q0), m0))
      +_tu35 = Is.step.test(o, x, y, h0, m0, xw, yw, res, Env.n(ev), Env.top(ev), St.ws(st), St.gs_r(st), St.pg(st),
        vs, Cal.saved(cl), bank, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
        env_ok.top1(ev, cl, Mch.m(mc), d, eo), hvs_top, htop_o, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo),
        hvo, hvx, hvy, evx, evy, eres, hiw, hsi, phm, hb, at)
      +hiw_h0 = iwo_step5.iwo(bt, ev, cl, bank, vs, st, h0, bo, mc, _tu35)
      st5 = iwo_step5.st(bt, ev, cl, bank, vs, st, h0, bo, mc, _tu35)
      exec.fix.branch(res, nf, o, x, y, a, u, es, d_ins, r, xw, yw, ev, cl, bank, vs, st, mc, d,
        evx, evy, eres, eo, hvs_top, hva, top.of_test(ev, o, x, y, t, h0, m0, htop_o), hiw_h0, st5, go_d_true, go_false)

def exec.fix.of(mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emx: {ExpRun(x, vs, st) == mx : Maybe<&2, Nt.Wd>}, emy: {ExpRun(y, vs, st) == my : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvx: {Va.Exp.is_valid(x, Nv.Wds.length(vs)) == True{} : Bool},
  +hvy: {Va.Exp.is_valid(y, Nv.Wds.length(vs)) == True{} : Bool}, +hva: {Va.Exp.is_valid(a, Nv.Wds.length(vs)) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_d_true: GoSnoc(nf, d_ins, r, ev, cl, bank, vs, mc),
  go_false: GoFixFalse(nf, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, d)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc):
  match mx my emx emy:
    case None{} _ ex _:
      out.wrong(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        ins.run.fix.none(nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{},
          Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, ExpRun(y, vs, st)), ExpRun(x, vs, st), None{}, ex)))
    case Some{+xw} None{} ex ey:
      out.wrong(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Env.fs(ev)), nf, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc,
        ins.run.fix.none(nf, o, x, y, a, u, es, d_ins, vs, st, ev, Nil{},
          K.cong2(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, u0 => v0 => Nt.Exp.test.run(o, u0, v0),
            ExpRun(x, vs, st), Some{xw}, ExpRun(y, vs, st), None{}, ex, ey)))
    case Some{+xw} Some{+yw} ex ey:
      exec.fix.test(Nt.Test.run(o, xw, yw), nf, o, x, y, a, u, es, d_ins, r, xw, yw, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, ex, ey, eo, hvs_top, htop_o, hvo, hvx, hvy, hva, hiw, hsi, hb, at, go_d_true, go_false)

# 4.15 exec.jump
def exec.jump.arity(ok: Bool, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +evws: {ExpsRun(es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Env.fs(ev), f) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, Env.ds(ev)), d) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_callee: GoTail(p, ev, cl, bank, st, mc)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc):
  match ok eok:
    case False{} ef:
      out.wrong(InsBound(1n+p, Nt.Ins.jump{f, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(1n+p, Nt.Ins.jump{f, es}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), f), Nv.Wds.length(ws_args)), b => InsRun(p, b, ws_args, st, ev, Nil{})),
          Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => InsRun(p, b, ws_args, st, ev, Nil{})),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), f), Nv.Wds.length(xs0)), b => InsRun(p, b, xs0, st, ev, Nil{}))),
            ExpsRun(es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => InsRun(p, b, ws_args, st, ev, Nil{})),
            Nt.Fun.find(Env.fs(ev), f), Some{Nt.Fun{f0, ar, body_f}}, hfind),
          Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => InsRun(p, b, ws_args, st, ev, Nil{})),
            Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +sp0 = Cal.sp(cl)
      +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
      with.prog_lead(ev, Mch.m(mc), f, f0, ar, body_f,
        ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc),
        lookup.prog_env(ev, Mch.m(mc), f, f0, ar, body_f, env_ok.pe(ev, cl, Mch.m(mc), d, eo), hfind),
        +at_f => +hpl_f => +hlt_ar => +hvi_f => +htop_f => +hiw_f => _ => +to_f => hl_f => +hb_f =>
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(f, Env.ds(ev)), 1n+sp0), 15n) =
            Li.le([Nt.Fn.depth(f, Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}, (hd_le, (env_ok.hd_sp(ev, cl, Mch.m(mc), d, eo), Unit{})), {==})
          +hev = exps_eval.ev(es, ws_args, vs, St.ws(st), St.gs_r(st), St.pg(st),
            Is.exps.runs.eval(es, vs, St.ws(st), St.gs_r(st), St.pg(st), ws_args, evws))
          +ab = args.bounds(ev, ar, body_f, ws_args, ear, hlt_ar, htop_f)
          +hlen_ws = le2.fst(Nv.Wds.length(ws_args), Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +hlim_ws = le2.snd(Nv.Wds.length(ws_args), Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), ab)
          +jo0 = Is.jump.put5(es, ws_args, Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Nil{}, Cal.saved(cl), bank,
            Cd.Word32.fn{f}, t, r, Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
            env_ok.top1(ev, cl, Mch.m(mc), d, eo), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, env_ok.hsp(ev, cl, Mch.m(mc), d, eo),
            env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo), hves, hev, hiw, hsi, Unit{}, hb, at)
          jo : Is.JumpOut5(Ct.Exps.budget(es), Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), ws_args, Cal.saved(cl), bank, at_f, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)) =
            (%number.fn.eq(Env.n(ev), f, at_f, hpl_f) : Is.JumpOut5(Ct.Exps.budget(es), Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), ws_args, Cal.saved(cl), bank, _, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)); jo0)
          j2 : Is.JumpOut5(Nat.add(Ct.Exps.budget(es), 2n), Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), ws_args, Cal.saved(cl), bank, to_f, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)) =
            Ld.jump(f, to_f, Ct.Exps.budget(es), Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), ws_args, Cal.saved(cl), bank, at_f, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev),
              env_ok.top4(ev, cl, Mch.m(mc), d, eo), hlen_ws, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), hl_f, jo)
          with.jump5(Nat.add(Ct.Exps.budget(es), 2n), ev, cl, bank, ws_args, st, to_f, mc,
            ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc), j2,
            +k1 => +m1 => +hge1 => +hk1 => +s3_1 => hsi_1 => at_1 =>
              +eo1 : EnvOk(ev, cl, m1, Nt.Fn.depth(f, Env.ds(ev))) =
                (env_ok.most(ev, cl, Mch.m(mc), d, eo),
                 (Ss.prog_env.same3(Env.c(ev), Env.ds(ev), Env.top(ev), Env.ps(ev), Env.ls(ev), Env.ms(ev), Mch.m(mc), m1, s3_1, env_ok.pe(ev, cl, Mch.m(mc), d, eo)),
                  (dat.same3(cl, Mch.m(mc), m1, s3_1, env_ok.dat(ev, cl, Mch.m(mc), d, eo)),
                   (env_ok.hvc(ev, cl, Mch.m(mc), d, eo), hd_sp_f))))
              out.lift(Nat.add(Ct.Exps.budget(es), 2n), InsBound(p, body_f, Env.fs(ev)), InsBound(1n+p, Nt.Ins.jump{f, es}, Env.fs(ev)), 1n+p, p, ev, cl,
                Nt.Ins.jump{f, es}, body_f, vs, ws_args, st, st, mc, k1, m1,
                Ct.le.add(Nat.add(Ct.Exps.budget(es), 2n), Nat.add(Ct.Exps.budget(es), 2n), InsBound(p, body_f, Env.fs(ev)), FnBound(p, Env.fs(ev)), K.le.refl(Nat.add(Ct.Exps.budget(es), 2n)), fn.bound.find(p, Env.fs(ev), f, f0, ar, body_f, hfind)),
                hk1, s3_1, Ct.le.add(1n, k1, p, p, hge1, K.le.refl(p)),
                +oks => K.trans3(Nt.Res, InsRun(1n+p, Nt.Ins.jump{f, es}, vs, st, ev, oks),
                  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), f), Nv.Wds.length(ws_args)), b => InsRun(p, b, ws_args, st, ev, oks)),
                  Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_f), b => InsRun(p, b, ws_args, st, ev, oks)),
                  InsRun(p, body_f, ws_args, st, ev, oks),
                  Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), f), Nv.Wds.length(xs0)), b => InsRun(p, b, xs0, st, ev, oks))),
                    ExpsRun(es, vs, st), Some{ws_args}, evws),
                  Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => InsRun(p, b, ws_args, st, ev, oks)),
                    Nt.Fun.find(Env.fs(ev), f), Some{Nt.Fun{f0, ar, body_f}}, hfind),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.code(Nt.Fun.code.if(k, body_f), b => InsRun(p, b, ws_args, st, ev, oks)),
                    Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                go_callee(ws_args)(f)(body_f)(to_f)(k1)(m1)(ProgBodyKc(body_f, Nv.Wds.length(ws_args), to_f))(eo1)(
                  prog_body.code_ok(Env.at(ev, f), Mch.m(mc), m1, f, ar, body_f, to_f, ws_args, s3_1, ear, hvi_f, htop_f, hiw_f, hb_f))(hsi_1)(at_1))))

def exec.jump.find(mf: Maybe<&2, Nt.Fun>, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emf: {Nt.Fun.find(Env.fs(ev), f) == mf : Maybe<&2, Nt.Fun>},
  +evws: {ExpsRun(es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, Env.ds(ev)), d) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_callee: GoTail(p, ev, cl, bank, st, mc)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(InsBound(1n+p, Nt.Ins.jump{f, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(1n+p, Nt.Ins.jump{f, es}, vs, st, ev, Nil{}),
          Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), f), Nv.Wds.length(ws_args)), b => InsRun(p, b, ws_args, st, ev, Nil{})),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), f), Nv.Wds.length(xs0)), b => InsRun(p, b, xs0, st, ev, Nil{}))),
            ExpsRun(es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.code(Nt.Fun.code(z, Nv.Wds.length(ws_args)), b => InsRun(p, b, ws_args, st, ev, Nil{})),
            Nt.Fun.find(Env.fs(ev), f), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_f}} hfind:
      exec.jump.arity(Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, f, es, r, ws_args, f0, ar, body_f,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, evws, hfind, eo, hvs_top, htop_o, hves, hd_le, hiw, hsi, hb, at, go_callee)

def exec.jump.of(mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emws: {ExpsRun(es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hd_le: {Nat.is_le(Nt.Fn.depth(f, Env.ds(ev)), d) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.jump{f, es}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_callee: GoTail(p, ev, cl, bank, st, mc)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc):
  match mws emws:
    case None{} enone:
      out.wrong(InsBound(1n+p, Nt.Ins.jump{f, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.jump{f, es}, vs, st, mc,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Env.fs(ev), f), Nv.Wds.length(xs0)), b => InsRun(p, b, xs0, st, ev, Nil{}))),
          ExpsRun(es, vs, st), None{}, enone))
    case Some{+ws_args} evws:
      exec.jump.find(Nt.Fun.find(Env.fs(ev), f), p, f, es, r, ws_args, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eo, hvs_top, htop_o, hves, hd_le, hiw, hsi, hb, at, go_callee)

# 4.16 exec.goto
def goto.run.eq(+p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>, +st: St, +ev: Env, +oks: List<&2, Bool>,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn,
  evws: {ExpsRun(es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  eve: {ExpRun(e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>},
  efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>}) ->
  {InsRun(1n+p, Nt.Ins.goto{e, es}, vs, st, ev, oks) ==
   Nt.Res.goto(Nt.Fun.find(Env.fs(ev), g), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, oks)) : Nt.Res}:
  K.trans3(Nt.Res, InsRun(1n+p, Nt.Ins.goto{e, es}, vs, st, ev, oks),
    Nt.Res.word(ExpRun(e, vs, st), x0 => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, oks))),
    Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(wg)), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, oks)),
    Nt.Res.goto(Nt.Fun.find(Env.fs(ev), g), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, oks)),
    Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(ExpRun(e, vs, st), x0 => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), b => InsRun(p, b, xs0, st, ev, oks)))),
      ExpsRun(es, vs, st), Some{ws_args}, evws),
    Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, oks))),
      ExpRun(e, vs, st), Some{wg}, eve),
    Equal.cong(Maybe<&2, Nt.Fn>, Nt.Res, z => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), z), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, oks)),
      Nt.Wd.fn(wg), Some{g}, efn))

def exec.goto.arity(ok: Bool, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body_g: Nt.Ins,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  eok: {Nat.is_eq(ar, Nv.Wds.length(ws_args)) == ok : Bool},
  +evws: {ExpsRun(es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {ExpRun(e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>}, +efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>},
  +hfind: {Nt.Fun.find(Env.fs(ev), g) == Some{Nt.Fun{f0, ar, body_g}} : Maybe<&2, Nt.Fun>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_callee: GoTail(p, ev, cl, bank, st, mc)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match ok eok:
    case False{} +ef:
      +t = Nv.Wds.length(vs)
      +b1 = Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es))
      +_tu38 = Is.exps.runs.eval(es, vs, St.ws(st), St.gs_r(st), St.pg(st), ws_args, evws)
      +elen_ws = exps_eval.len(es, ws_args, vs, St.ws(st), St.gs_r(st), St.pg(st), _tu38)
      +hev = exps_eval.ev(es, ws_args, vs, St.ws(st), St.gs_r(st), St.pg(st), _tu38)
      with.prog_lead(ev, Mch.m(mc), g, f0, ar, body_g,
        ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc),
        lookup.prog_env(ev, Mch.m(mc), g, f0, ar, body_g, env_ok.pe(ev, cl, Mch.m(mc), d, eo), hfind),
        +at_g => +hpl_g => +hlt_ar => _ => _ => _ => +hfat_g => _ => _ => _ =>
          +_tu39 = any_takes.prog_env(ev, Mch.m(mc), List.length(&2, Nt.Exp, es), env_ok.pe(ev, cl, Mch.m(mc), d, eo), hany)
          +hlt_es = any_takes.lt(ev, List.length(&2, Nt.Exp, es), _tu39)
          +hle_es = any_takes.le(ev, List.length(&2, Nt.Exp, es), _tu39)
          +hlen_ws : Li.Le(Nv.Wds.length(ws_args), Env.top(ev)) =
            (%Equal.sym(Nat, Nv.Wds.length(ws_args), List.length(&2, Nt.Exp, es), elen_ws) : Li.Le(_, Env.top(ev)); hle_es)
          +hlim_ws : Li.Le(Nv.Wds.length(ws_args), Nu.n32768()) =
            (%Equal.sym(Nat, Nv.Wds.length(ws_args), List.length(&2, Nt.Exp, es), elen_ws) : Li.Le(_, Nu.n32768());
             Li.le([List.length(&2, Nt.Exp, es)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n32768()}}], Li.E.v{0n}, Li.E.k{Nu.n32768()}, (K.lt.le(List.length(&2, Nt.Exp, es), Nu.n32768(), hlt_es), Unit{}), {==}))
          +hne_es : {Nat.is_eq(ar, List.length(&2, Nt.Exp, es)) == False{} : Bool} = (%elen_ws : {Nat.is_eq(ar, _) == False{} : Bool}; ef)
          +et = K.trans3(Nt.Res, InsRun(1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
            Nt.Res.goto(Nt.Fun.find(Env.fs(ev), g), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, Nil{})),
            Nt.Res.goto.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_g, b => InsRun(p, b, ws_args, st, ev, Nil{})),
            Nt.Res.trap{}, goto.run.eq(p, e, es, vs, st, ev, Nil{}, ws_args, wg, g, evws, eve, efn),
            Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, Nil{})),
              Nt.Fun.find(Env.fs(ev), g), Some{Nt.Fun{f0, ar, body_g}}, hfind),
            Equal.cong(Bool, Nt.Res, k => Nt.Res.goto.if(k, body_g, b => InsRun(p, b, ws_args, st, ev, Nil{})),
              Nat.is_eq(ar, Nv.Wds.length(ws_args)), False{}, ef))
          out.trap(b1, InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
            K.le.trans(b1, Nat.add(b1, 2n), Nat.add(Nat.add(b1, 2n), FnBound(p, Env.fs(ev))), K.le.add(b1, 2n), K.le.add(Nat.add(b1, 2n), FnBound(p, Env.fs(ev)))), et,
            Is.goto.put.wrong5(es, ws_args, Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Nil{}, Cal.saved(cl), bank,
              e, wg, at_g, U32.from_nat(List.length(&2, Nt.Exp, es)), U32.from_nat(ar), t, r,
              Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
              env_ok.top1(ev, cl, Mch.m(mc), d, eo), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, env_ok.hsp(ev, cl, Mch.m(mc), d, eo),
              env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo), hve, hves, eve, hev,
              +lo => +hi => hre => wd.fn.elo(wg, Env.n(ev), g, at_g, efn, hpl_g, lo, hi, hre),
              hfat_g, u32.ne.of_nat_ne(ar, List.length(&2, Nt.Exp, es), hlt_ar, hlt_es, hne_es), hiw, hsi, Unit{}, hb, at)))
    case True{} +et:
      +t = Nv.Wds.length(vs)
      +sp0 = Cal.sp(cl)
      +b1 = Nat.add(Ex.Exp.budget(e), Ct.Exps.budget(es))
      +_tu38 = Is.exps.runs.eval(es, vs, St.ws(st), St.gs_r(st), St.pg(st), ws_args, evws)
      +elen_ws = exps_eval.len(es, ws_args, vs, St.ws(st), St.gs_r(st), St.pg(st), _tu38)
      +hev = exps_eval.ev(es, ws_args, vs, St.ws(st), St.gs_r(st), St.pg(st), _tu38)
      +ear = K.eq.nat(ar, Nv.Wds.length(ws_args), et)
      with.prog_lead(ev, Mch.m(mc), g, f0, ar, body_g,
        ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc),
        lookup.prog_env(ev, Mch.m(mc), g, f0, ar, body_g, env_ok.pe(ev, cl, Mch.m(mc), d, eo), hfind),
        +at_g => +hpl_g => +hlt_ar => +hvi_g => +htop_g => +hiw_g => +hfat_g => +to_g => hl_g => +hb_g =>
          +hd_sp_g : Li.Le(Nat.add(Nt.Fn.depth(g, Env.ds(ev)), 1n+sp0), 15n) =
            Li.le([Nt.Fn.depth(g, Env.ds(ev)), d, sp0],
              [Li.Two{Li.E.v{0n}, Li.E.k{14n}}, Li.Two{Li.E.k{14n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}}],
              Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{15n}, (fn.depth.le14(g, Env.ds(ev)), (hd14, (env_ok.hd_sp(ev, cl, Mch.m(mc), d, eo), Unit{}))), {==})
          +ear_es = Equal.trans(Nat, ar, Nv.Wds.length(ws_args), List.length(&2, Nt.Exp, es), ear, elen_ws)
          +_tu40 = args.bounds(ev, ar, body_g, ws_args, ear, hlt_ar, htop_g)
          +hlen_ws = le2.fst(Nv.Wds.length(ws_args), Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), _tu40)
          +hlim_ws = le2.snd(Nv.Wds.length(ws_args), Env.top(ev), Nv.Wds.length(ws_args), Nu.n32768(), _tu40)
          +hfat_es : F.At(Mch.m(mc), 3, at_g, U32.from_nat(List.length(&2, Nt.Exp, es))) = (%ear_es : F.At(Mch.m(mc), 3, at_g, U32.from_nat(_)); hfat_g)
          jo : Is.JumpOut5(b1, Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), ws_args, Cal.saved(cl), bank, at_g, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)) =
            Is.goto.put.ok5(es, ws_args, Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), vs, Nil{}, Cal.saved(cl), bank,
              e, wg, at_g, U32.from_nat(List.length(&2, Nt.Exp, es)), t, r,
              Mch.cfg(mc), Mch.m(mc), pc, kc, 4294967295, Mch.gs(mc), Env.xs(ev), Env.qs(ev), Env.most(ev), t,
              env_ok.top1(ev, cl, Mch.m(mc), d, eo), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, env_ok.hsp(ev, cl, Mch.m(mc), d, eo),
              env_ok.bools(ev), env_ok.inj(ev, cl, Mch.m(mc), d, eo), hve, hves, eve, hev,
              +lo => +hi => hre => wd.fn.elo(wg, Env.n(ev), g, at_g, efn, hpl_g, lo, hi, hre), hfat_es, hiw, hsi, Unit{}, hb, at)
          j2 : Is.JumpOut5(Nat.add(b1, 2n), Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), ws_args, Cal.saved(cl), bank, to_g, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev)) =
            Ld.jump(g, to_g, b1, Env.n(ev), Env.top(ev), Env.two(ev), St.ws(st), St.gs_r(st), St.pg(st), ws_args, Cal.saved(cl), bank, at_g, Mch.cfg(mc), Mch.m(mc), 4294967295, Sp.Streams{Mch.gs(mc), Env.xs(ev), Env.qs(ev)}, Env.most(ev),
              env_ok.top4(ev, cl, Mch.m(mc), d, eo), hlen_ws, env_ok.hsp(ev, cl, Mch.m(mc), d, eo), hl_g, jo)
          with.jump5(Nat.add(b1, 2n), ev, cl, bank, ws_args, st, to_g, mc,
            ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc),
            j2,
            +k1 => +m1 => +hge1 => +hk1 => +s3_1 => hsi_1 => at_1 =>
              +eo1 : EnvOk(ev, cl, m1, Nt.Fn.depth(g, Env.ds(ev))) =
                (env_ok.most(ev, cl, Mch.m(mc), d, eo),
                 (Ss.prog_env.same3(Env.c(ev), Env.ds(ev), Env.top(ev), Env.ps(ev), Env.ls(ev), Env.ms(ev), Mch.m(mc), m1, s3_1, env_ok.pe(ev, cl, Mch.m(mc), d, eo)),
                  (dat.same3(cl, Mch.m(mc), m1, s3_1, env_ok.dat(ev, cl, Mch.m(mc), d, eo)),
                   (env_ok.hvc(ev, cl, Mch.m(mc), d, eo), hd_sp_g))))
              out.lift(Nat.add(b1, 2n), InsBound(p, body_g, Env.fs(ev)), InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, p, ev, cl,
                Nt.Ins.goto{e, es}, body_g, vs, ws_args, st, st, mc, k1, m1,
                Ct.le.add(Nat.add(b1, 2n), Nat.add(b1, 2n), InsBound(p, body_g, Env.fs(ev)), FnBound(p, Env.fs(ev)), K.le.refl(Nat.add(b1, 2n)), fn.bound.find(p, Env.fs(ev), g, f0, ar, body_g, hfind)),
                hk1, s3_1, Ct.le.add(1n, k1, p, p, hge1, K.le.refl(p)),
                +oks => K.trans3(Nt.Res, InsRun(1n+p, Nt.Ins.goto{e, es}, vs, st, ev, oks),
                  Nt.Res.goto(Nt.Fun.find(Env.fs(ev), g), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, oks)),
                  Nt.Res.goto.if(Nat.is_eq(ar, Nv.Wds.length(ws_args)), body_g, b => InsRun(p, b, ws_args, st, ev, oks)),
                  InsRun(p, body_g, ws_args, st, ev, oks), goto.run.eq(p, e, es, vs, st, ev, oks, ws_args, wg, g, evws, eve, efn),
                  Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, oks)),
                    Nt.Fun.find(Env.fs(ev), g), Some{Nt.Fun{f0, ar, body_g}}, hfind),
                  Equal.cong(Bool, Nt.Res, k => Nt.Res.goto.if(k, body_g, b => InsRun(p, b, ws_args, st, ev, oks)),
                    Nat.is_eq(ar, Nv.Wds.length(ws_args)), True{}, et)),
                go_callee(ws_args)(g)(body_g)(to_g)(k1)(m1)(ProgBodyKc(body_g, Nv.Wds.length(ws_args), to_g))(eo1)(
                  prog_body.code_ok(Env.at(ev, g), Mch.m(mc), m1, g, ar, body_g, to_g, ws_args, s3_1, ear, hvi_g, htop_g, hiw_g, hb_g))(hsi_1)(at_1))))

def exec.goto.find(mf: Maybe<&2, Nt.Fun>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emf: {Nt.Fun.find(Env.fs(ev), g) == mf : Maybe<&2, Nt.Fun>},
  +evws: {ExpsRun(es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {ExpRun(e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>}, +efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_callee: GoTail(p, ev, cl, bank, st, mc)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match mf emf:
    case None{} enone:
      out.wrong(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
          Nt.Res.goto(Nt.Fun.find(Env.fs(ev), g), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, Nil{})),
          Nt.Res.wrong{}, goto.run.eq(p, e, es, vs, st, ev, Nil{}, ws_args, wg, g, evws, eve, efn),
          Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, z => Nt.Res.goto(z, Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, Nil{})),
            Nt.Fun.find(Env.fs(ev), g), None{}, enone)))
    case Some{Nt.Fun{+f0, +ar, +body_g}} hfind:
      exec.goto.arity(Nat.is_eq(ar, Nv.Wds.length(ws_args)), p, e, es, r, ws_args, wg, g, f0, ar, body_g,
        ev, cl, bank, vs, st, mc, pc, kc, d, {==}, evws, eve, efn, hfind, eo, hvs_top, htop_o, hve, hves, hany, hd14, hiw, hsi, hb, at, go_callee)

def exec.goto.fn(mg: Maybe<&2, Nt.Fn>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emg: {Nt.Wd.fn(wg) == mg : Maybe<&2, Nt.Fn>},
  +evws: {ExpsRun(es, vs, st) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {ExpRun(e, vs, st) == Some{wg} : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_callee: GoTail(p, ev, cl, bank, st, mc)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match mg emg:
    case None{} enone:
      out.wrong(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        K.trans3(Nt.Res, InsRun(1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(e, vs, st), x0 => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, Nil{}))),
          Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(wg)), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, Nil{})),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(ExpRun(e, vs, st), x0 => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), b => InsRun(p, b, xs0, st, ev, Nil{})))),
            ExpsRun(es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, Nil{}))),
            ExpRun(e, vs, st), Some{wg}, eve),
          Equal.cong(Maybe<&2, Nt.Fn>, Nt.Res, z => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), z), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, Nil{})),
            Nt.Wd.fn(wg), None{}, enone)))
    case Some{+g} efn:
      exec.goto.find(Nt.Fun.find(Env.fs(ev), g), p, e, es, r, ws_args, wg, g, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eve, efn, eo, hvs_top, htop_o, hve, hves, hany, hd14, hiw, hsi, hb, at, go_callee)

def exec.goto.of(mws: Maybe<&2, List<&2, Nt.Wd>>, me: Maybe<&2, Nt.Wd>, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ev: Env, +cl: Cal, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  emws: {ExpsRun(es, vs, st) == mws : Maybe<&2, List<&2, Nt.Wd>>}, eme: {ExpRun(e, vs, st) == me : Maybe<&2, Nt.Wd>},
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +hvs_top: Li.Le(Nv.Wds.length(vs), Env.top(ev)),
  +htop_o: BTop(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hve: {Va.Exp.is_valid(e, Nv.Wds.length(vs)) == True{} : Bool},
  +hves: {Va.Exp.all_valid(es, Nv.Wds.length(vs)) == True{} : Bool},
  +hany: {Nt.Fun.any_takes(Env.fs(ev), List.length(&2, Nt.Exp, es)) == True{} : Bool},
  +hd14: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hiw: Iwo(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r)),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  hb: Blk(ev, Cd.Ins.code(Nt.Ins.goto{e, es}, Nv.Wds.length(vs), r), Mch.m(mc), pc, kc),
  at: AtF(ev, cl, bank, mc, pc), go_callee: GoTail(p, ev, cl, bank, st, mc)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc):
  match mws me emws eme:
    case None{} _ enone _:
      out.wrong(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(ExpRun(e, vs, st), x0 => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), b => InsRun(p, b, xs0, st, ev, Nil{})))),
          ExpsRun(es, vs, st), None{}, enone))
    case Some{+ws_args} None{} evws enone:
      out.wrong(InsBound(1n+p, Nt.Ins.goto{e, es}, Env.fs(ev)), 1n+p, ev, cl, Nt.Ins.goto{e, es}, vs, st, mc,
        Equal.trans(Nt.Res, InsRun(1n+p, Nt.Ins.goto{e, es}, vs, st, ev, Nil{}),
          Nt.Res.word(ExpRun(e, vs, st), x0 => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, Nil{}))),
          Nt.Res.wrong{},
          Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(ExpRun(e, vs, st), x0 => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(xs0), b => InsRun(p, b, xs0, st, ev, Nil{})))),
            ExpsRun(es, vs, st), Some{ws_args}, evws),
          Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z => Nt.Res.word(z, x0 => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), b => InsRun(p, b, ws_args, st, ev, Nil{}))),
            ExpRun(e, vs, st), None{}, enone)))
    case Some{+ws_args} Some{+wg} evws eve:
      exec.goto.fn(Nt.Wd.fn(wg), p, e, es, r, ws_args, wg, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, evws, eve, eo, hvs_top, htop_o, hve, hves, hany, hd14, hiw, hsi, hb, at, go_callee)

# Section 5: Single-Match `exec.ins` & Top-Level `exec.fn`
# --------------------------------------------------------

# run the code of f with its own headers
def exec.sub(+p: Nat, +ev: Env, +f: Nt.Fn, +cl: Cal, +bank: Bool, +body: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +d: Nat,
  eo: EnvOk(ev, cl, Mch.m(mc), d), si: SI(ev, cl, bank, vs, st, Mch.m(mc)),
  run: @+eo2: EnvOk(Env.at(ev, f), cl, Mch.m(mc), d) -> @+si2: SI(Env.at(ev, f), cl, bank, vs, st, Mch.m(mc)) -> ExecOut(InsBound(p, body, Env.fs(ev)), p, Env.at(ev, f), cl, body, vs, st, mc)) ->
  ExecOut(InsBound(p, body, Env.fs(ev)), p, ev, cl, body, vs, st, mc):
  out.back(InsBound(p, body, Env.fs(ev)), p, ev, f, cl, body, vs, st, mc,
    run(env_ok.like(ev, f, cl, Mch.m(mc), d, eo))(si.like(ev, f, cl, bank, vs, st, Mch.m(mc), si)))

def exec.ins(nf: Nat, c: Nt.Ins, +r: Cd.Out, +ev: Env, +cl: Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: St, +mc: Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: EnvOk(ev, cl, Mch.m(mc), d), +co: CodeOk(ev, c, r, vs, Mch.m(mc), pc, kc, d),
  +hsi: SI(ev, cl, bank, vs, st, Mch.m(mc)), at: AtF(ev, cl, bank, mc, pc)) ->
  ExecOut(InsBound(nf, c, Env.fs(ev)), nf, ev, cl, c, vs, st, mc):
  match nf c co:
    case +nf0 Nt.Ins.let{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      exec.let.of(ExpRun(e, vs, st), nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hve, hvs_top, htop0, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.ins(nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Mch.step(mc, ev, k1, m1, gs1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.if{+o, +x, +y, +h_ins, +m_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), h_ins, t, fs, Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), m_ins, t, fs, Env.ds(ev), d), hvi0)
      +hvm = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), h_ins, t, fs, Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), m_ins, t, fs, Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), h_ins, t, fs, Env.ds(ev), d), v1)
      +hvh = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), h_ins, t, fs, Env.ds(ev), d), v1)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v2)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v2)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v3)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v3)
      exec.if.of(ExpRun(x, vs, st), ExpRun(y, vs, st), nf0, o, x, y, h_ins, m_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.ins(nf0, h_ins, Cd.Ins.code(m_ins, t, r), ev, cl, bank, vs, st2, Mch.step0(mc, ev, k1, m1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), (hvh, (hvs_top, po)), hsi1, at1),
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.ins(nf0, m_ins, r, ev, cl, bank, vs, st2, Mch.step0(mc, ev, k1, m1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), (hvm, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.cell{+ct, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.all_valid(es, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      exec.cell.of(ExpsRun(es, vs, st), nf0, ct, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.ins(nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Mch.step(mc, ev, k1, m1, gs1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.store{+a, +i, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, t, fs, Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, t, fs, Env.ds(ev), d), hvi0)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      exec.store.of(ExpRun(a, vs, st), nf0, a, i, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hva, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.ins(nf0, d_ins, r, ev, cl, bank, vs, st2, Mch.step0(mc, ev, k1, m1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.set{+i, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Reg.is_set(i) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, t, fs, Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Reg.is_set(i) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, t, fs, Env.ds(ev), d), hvi0)
      +hi8 = K.and.l(Va.Reg.is_set(i), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Reg.is_set(i), Va.Exp.is_valid(e, t), v1)
      exec.set.of(ExpRun(e, vs, st), nf0, i, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, hi8, eo, hvs_top, htop0, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.ins(nf0, d_ins, r, ev, cl, bank, vs, st2, Mch.step0(mc, ev, k1, m1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.put{+a, +x, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, t, fs, Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, t, fs, Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(e, t), v1)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(x, t), v2)
      +hvx = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(x, t), v2)
      exec.put.of(nf0, a, x, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        wd.place.split(ExpRun(a, vs, st), ExpRun(x, vs, st)), eo, hvs_top, htop0, hva, hvx, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.ins(nf0, d_ins, r, ev, cl, bank, vs, st2, Mch.step0(mc, ev, k1, m1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.grow{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hvq = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(Env.n(ev)), e), hvq)
      +hvd = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      exec.grow.of(False{}, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, K.and.r(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(Env.n(ev)), e), hvq), hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.ins(nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Mch.step(mc, ev, k1, m1, gs1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.flat_get{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      exec.flat_get.of(nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.ins(nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Mch.step(mc, ev, k1, m1, gs1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.flat_set{+a, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, t, fs, Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, t, fs, Env.ds(ev), d), hvi0)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      exec.flat_set.of(ExpRun(e, vs, st), nf0, a, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hva, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          exec.ins(nf0, d_ins, r, ev, cl, bank, vs, st2, Mch.step0(mc, ev, k1, m1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.flat_grow{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hvq = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(Env.n(ev)), e), hvq)
      +hvd = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      exec.grow.of(True{}, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, K.and.r(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(Env.n(ev)), e), hvq), hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          exec.ins(nf0, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w), st2, Mch.step(mc, ev, k1, m1, gs1), pc1, kc1, d,
            env_ok.same3(ev, cl, Mch.m(mc), m1, d, s3, eo), code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.ret{+e} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      exec.ret.of(ExpRun(e, vs, st), nf0, e, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hvi0, hiw0, hsi, hb0, at)
    case +nf0 Nt.Ins.trap{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, hb0}}}}:
      exec.trap(nf0, r, ev, cl, bank, vs, st, mc, pc, kc, d, eo, hsi, hb0, at)
    case 0n Nt.Ins.call{+u, +es, +d_ins} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      out.more.at(InsBound(0n, Nt.Ins.call{u, es, d_ins}, Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.call{u, es, d_ins}, vs, st, mc, 0n, Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.call{+u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), v1)
      +hcv = K.and.r(Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), v1)
      +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d), hcv)
      exec.call.of(ExpsRun(es, vs, st), p, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hd_lt, hiw0, hsi, hb0, at,
        +ws_args => +body_f => +at_f => +pc_c => +k1 => +m1 => +kc_f => eo1 => co1 => hsi_1 => at_1 =>
          exec.sub(p, ev, Nt.Fn.rt{u}, Cal.push(cl, pc_c, bank, vs), False{}, body_f, ws_args, st, Mch.step0(mc, ev, k1, m1), Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), eo1, hsi_1,
            +eo2 => +hsi2 => exec.ins(p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, Env.at(ev, Nt.Fn.rt{u}), Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st,
              Mch.step0(mc, ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), eo2, co1, hsi2, at_1)),
        +w_out => +st2 => +k1 => +k2 => +m2 => +pc_c => +kc_a => +gs2 => +s3 => pc0 => hsi2 => at2 =>
          exec.ins(1n+p, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2, Mch.step(Mch.step0(mc, ev, k1, m2), ev, k2, m2, gs2),
            U32.add(pc_c, 4), kc_a, d, env_ok.same3(ev, cl, Mch.m(mc), m2, d, s3, eo),
            code_ok.snoc(ev, d_ins, r, vs, w_out, m2, U32.add(pc_c, 4), kc_a, d, hvd, pc0), hsi2, at2))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), v1)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t), Va.Exp.all_valid(es, t), v2)
      +v4 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +hva = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +v5 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      exec.fix.of(ExpRun(x, vs, st), ExpRun(y, vs, st), 0n, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hva, hiw0, hsi, hb0, at,
        +wa => +st2 => +k_all => +m_d => +pc_d => +kc_d => +gs1 => +s3 => pc0 => hsi_d => at_d =>
          exec.ins(0n, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, wa), st2, Mch.step(mc, ev, k_all, m_d, gs1), pc_d, kc_d, d,
            env_ok.same3(ev, cl, Mch.m(mc), m_d, d, s3, eo), code_ok.snoc(ev, d_ins, r, vs, wa, m_d, pc_d, kc_d, d, hvd, pc0), hsi_d, at_d),
        +p0 => eq => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ =>
          K.zero.succ(ExecOut(InsBound(1n+p0, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+p0, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc), p0, eq))
    case 1n++p Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(Env.n(ev)), d_ins, 1n+t, fs, Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), v1)
      +hcv = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Env.ds(ev), d), v1)
      +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), d), hcv)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t), Va.Exp.all_valid(es, t), v2)
      +hves = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t), Va.Exp.all_valid(es, t), v2)
      +v4 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +hva = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +v5 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      +m0 = FixM0(u, es, t, Cd.Ins.code(d_ins, 1n+t, r))
      exec.fix.of(ExpRun(x, vs, st), ExpRun(y, vs, st), 1n+p, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hva, hiw0, hsi, hb0, at,
        +wa => +st2 => +k_all => +m_d => +pc_d => +kc_d => +gs1 => +s3 => pc0 => hsi_d => at_d =>
          exec.ins(1n+p, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, wa), st2, Mch.step(mc, ev, k_all, m_d, gs1), pc_d, kc_d, d,
            env_ok.same3(ev, cl, Mch.m(mc), m_d, d, s3, eo), code_ok.snoc(ev, d_ins, r, vs, wa, m_d, pc_d, kc_d, d, hvd, pc0), hsi_d, at_d),
        +p0 => eq => +k_t => +m_t => +pc_t => +kc_t => +hk_t => +s3_t => +ef_st => eo_t => +po_m0 => hsi_t => at_t =>
          +ep = K.succ.inj(p, p0, eq)
          +ht_m0 = po.top(ev, m0, m_t, pc_t, kc_t, po_m0)
          +hiw_m0 = po.iwo(ev, m0, m_t, pc_t, kc_t, po_m0)
          hb_t = po.blk(ev, m0, m_t, pc_t, kc_t, po_m0)
          %ep : ExecOut(InsBound(1n+_, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+_, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc)
          exec.fix.false.exps(ExpsRun(es, vs, st), p, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d,
            {==}, hk_t, s3_t, ef_st, eo_t, hvs_top, hves, hd_lt, ht_m0, hiw_m0, hsi_t, hb_t, at_t,
            +ws_args => +body_f => +at_f => +pc_c => +k1 => +m1 => +kc_f => eo1 => co1 => hsi_1 => at_1 =>
              exec.sub(p, ev, Nt.Fn.rt{u}, Cal.push(cl, pc_c, bank, vs), False{}, body_f, ws_args, st, Mch.step0(Mch.step0(mc, ev, k_t, m_t), ev, k1, m1), Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), eo1, hsi_1,
                +eo2 => +hsi2 => exec.ins(p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, Env.at(ev, Nt.Fn.rt{u}), Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st,
                  Mch.step0(Mch.step0(mc, ev, k_t, m_t), ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, Env.ds(ev)), eo2, co1, hsi2, at_1)),
            +w_out => +st2 => +k1 => +k2 => +k3 => +m3 => +pc3 => +kc3 => +gs2 => +s3 => pc0 => hsi3 => at3 =>
              exec.ins(1n+p, d_ins, r, ev, cl, bank, Nt.Wds.snoc(vs, w_out), st2,
                Mch.step(Mch.step(Mch.step(Mch.step0(mc, ev, k_t, m3), ev, k1, m3, Mch.gs(mc)), ev, k2, m3, gs2), ev, k3, m3, gs2),
                pc3, kc3, d, env_ok.same3(ev, cl, Mch.m(mc), m3, d, s3, eo),
                code_ok.snoc(ev, d_ins, r, vs, w_out, m3, pc3, kc3, d, hvd, pc0), hsi3, at3)))
    case 0n Nt.Ins.jump{+f, +es} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      out.more.at(InsBound(0n, Nt.Ins.jump{f, es}, Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.jump{f, es}, vs, st, mc, 0n, Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.jump{+f, +es} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, Env.ds(ev)), d), hvi0)
      +hd_le = K.and.r(Va.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, Env.ds(ev)), d), hvi0)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), v1)
      exec.jump.of(ExpsRun(es, vs, st), p, f, es, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hd_le, hiw0, hsi, hb0, at,
        +ws_args => +g => +body_f => +at_f => +k1 => +m1 => +kc_f => eo1 => co1 => hsi_1 => at_1 =>
          exec.sub(p, ev, g, cl, Bool.not(bank), body_f, ws_args, st, Mch.step0(mc, ev, k1, m1), Nt.Fn.depth(g, Env.ds(ev)), eo1, hsi_1,
            +eo2 => +hsi2 => exec.ins(p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, Env.at(ev, g), cl, Bool.not(bank), ws_args, st,
              Mch.step0(mc, ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(g, Env.ds(ev)), eo2, co1, hsi2, at_1)))
    case 0n Nt.Ins.goto{+e, +es} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      out.more.at(InsBound(0n, Nt.Ins.goto{e, es}, Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.goto{e, es}, vs, st, mc, 0n, Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.goto{+e, +es} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), hvi0)
      +hd14 = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), hvi0)
      +v2 = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), v1)
      +hany = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), v1)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.all_valid(es, t), v2)
      +hves = K.and.r(Va.Exp.is_valid(e, t), Va.Exp.all_valid(es, t), v2)
      exec.goto.of(ExpsRun(es, vs, st), ExpRun(e, vs, st), p, e, es, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hve, hves, hany, hd14, hiw0, hsi, hb0, at,
        +ws_args => +g => +body_g => +at_g => +k1 => +m1 => +kc_g => eo1 => co1 => hsi_1 => at_1 =>
          exec.sub(p, ev, g, cl, Bool.not(bank), body_g, ws_args, st, Mch.step0(mc, ev, k1, m1), Nt.Fn.depth(g, Env.ds(ev)), eo1, hsi_1,
            +eo2 => +hsi2 => exec.ins(p, body_g, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, Env.at(ev, g), cl, Bool.not(bank), ws_args, st,
              Mch.step0(mc, ev, k1, m1), U32.add(at_g, 1), kc_g, Nt.Fn.depth(g, Env.ds(ev)), eo2, co1, hsi2, at_1)))

# Top-Level Entry Point (`exec.fn` matching `Ss.ExecFn`)
# ------------------------------------------------------

def exec.fn(+c_src: Rp.Source, +nf: Nat) -> Ss.ExecFn(c_src, nf, FnBound(nf, Ss.Program.funs(c_src))):
  +ds => +top => +ps => +ls => +ms => +u => +at_f => +body =>
  +vs_args => +vs_caller => +bank => +pc_call =>
  +ws => +gs_r => +pg =>
  +cfg => +m => +gs => +xs => +qs => +most => +nb =>
  +hmost => +henv0 => +hpl => +hfind => +hdat => +hvc_top => +hsi0 => hat0 =>
    +ev : Env = Env{c_src, ds, top, ps, ls, xs, qs, most, ms}
    +cl : Cal = Cal{bank, pc_call, vs_caller, Nil{}}
    +ef : Env = Env.at(ev, Nt.Fn.rt{u})
    +st : St = St{ws, gs_r, pg}
    +mc : Mch = Mch{cfg, m, gs}
    +hw : {Re.Marks.has_host(ms) == True{} : Bool} = K.p2.fst({Re.Marks.has_host(ms) == True{} : Bool}, Env.pe(ev, m), henv0)
    +henv : Env.pe(ev, m) = K.p2.snd({Re.Marks.has_host(ms) == True{} : Bool}, Env.pe(ev, m), henv0)
    +htie : {Md.Has.host(most) == Re.Marks.has_host(ms) : Bool} = Equal.trans(Bool, Md.Has.host(most), True{}, Re.Marks.has_host(ms), Md.plain.host(most, hmost), Equal.sym(Bool, Re.Marks.has_host(ms), True{}, hw))
    +ar = Nv.Wds.length(vs_args)
    +etwo = Is.two.eq(top)
    +hsi : SI(ev, cl, False{}, vs_args, st, m) =
      (%Md.max.plain(most, hmost) : Ss.StateInv(Env.n(ev), top, Env.two(ev), ws, gs_r, pg, _, vs_args, [Fr.Saved{pc_call, bank, vs_caller}], False{}, m, most);
       %etwo : Ss.StateInv(Env.n(ev), top, _, ws, gs_r, pg, U32.to_nat(most), vs_args, [Fr.Saved{pc_call, bank, vs_caller}], False{}, m, most); hsi0)
    hat : AtF(ev, cl, False{}, mc, U32.add(at_f, 1)) =
      (%etwo : Aw.At(cfg, m, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, _, 4294967295, gs, xs, qs); hat0)
    with.prog_body(ev, m, Nt.Fn.rt{u}, Nt.Fn.rt{u}, ar, body, {==}, nb,
      Ss.CallOut(Some{True{}}, U32.to_nat(most), FnBound(nf, Env.fs(ev)), nf, Env.n(ev), top, U32.mul(2, U32.from_nat(top)), bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, Env.fs(ev), cfg, m, gs, xs, qs, most),
      lookup.prog_env(ev, m, Nt.Fn.rt{u}, Nt.Fn.rt{u}, ar, body, henv, hfind),
      +at_f2 => +hpl2 => _ => +hvi => +htop_f => +hiw_f => _ => +hb_f2 =>
        +eat = place.at.unique(Env.n(ev), Nt.Fn.rt{u}, at_f2, at_f, hpl2, hpl)
        +out_f = Cd.Ins.code(body, ar, Cd.Out{0, ar, Nil{}})
        +kc_f = ProgBodyKc(body, ar, at_f)
        +hb_f : Blk(ef, out_f, m, U32.add(at_f, 1), kc_f) =
          (%eat : Blk(ef, out_f, m, U32.add(_, 1), ProgBodyKc(body, ar, _)); hb_f2)
        +hvs_top = K.le.trans(ar, Ex.Out.top(out_f), top, Is.out.top.ins_code.ge(body, ar, Cd.Out{0, ar, Nil{}}), htop_f)
        +hd_sp : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 1n), 15n) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds)], [Li.Two{Li.E.v{0n}, Li.E.k{14n}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{15n}, (fn.depth.le14(Nt.Fn.rt{u}, ds), Unit{}), {==})
        res = out.weaken(InsBound(nf, body, Env.fs(ev)), FnBound(nf, Env.fs(ev)), nf, ev, cl, body, vs_args, st, mc,
          fn.bound.find(nf, Env.fs(ev), Nt.Fn.rt{u}, Nt.Fn.rt{u}, ar, body, hfind),
          exec.sub(nf, ev, Nt.Fn.rt{u}, cl, False{}, body, vs_args, st, mc, Nt.Fn.depth(Nt.Fn.rt{u}, ds), (htie, (henv, (hdat, (hvc_top, hd_sp)))), hsi,
            +eo2 => +hsi2 => exec.ins(nf, body, Cd.Out{0, ar, Nil{}}, ef, cl, False{}, vs_args, st, mc, U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, ds),
              eo2, (hvi, (hvs_top, (htop_f, (hiw_f, hb_f)))), hsi2, hat)))
        %Equal.sym(U32, U32.mul(2, U32.from_nat(top)), Env.two(ev), etwo) :
          Ss.CallOut(Some{True{}}, U32.to_nat(most), FnBound(nf, Env.fs(ev)), nf, Env.n(ev), top, _, bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, Env.fs(ev), cfg, m, gs, xs, qs, most)
        %Equal.sym(Nat, U32.to_nat(most), Md.Max(most), Md.max.plain(most, hmost)) : Ss.CallOut(Some{True{}}, _, FnBound(nf, Env.fs(ev)), nf, Env.n(ev), top, Env.two(ev), bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, Env.fs(ev), cfg, m, gs, xs, qs, most)
        %Md.plain.says(most, hmost) : Ss.CallOut(_, Md.Max(most), FnBound(nf, Env.fs(ev)), nf, Env.n(ev), top, Env.two(ev), bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, Env.fs(ev), cfg, m, gs, xs, qs, most)
        res)
