import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Book/impl.bend as Bk
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/granted.bend as Gd
import ../../../Runtime/program.bend as Rp
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../Code/proofs/made.bend as Mk
import ../impl.bend as Lk
import ./rel.bend as Re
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
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A
import ../../Machine/proofs/floats/group.bend as Gro
import ./writes.bend as Wri
import ./prog_ok.bend as Pro
import ./layout.bend as Lay
import ./terms.bend as Te
import ../../../Runtime/proofs/terms.bend as Te2
import ../../../Wasm/Link/proofs/terms.bend as Te3
import ../../Build/proofs/terms.bend as Te4

# L8 Full Instruction Simulation (`ins.bend`)
# ===========================================
#
# Instantiates `Ss.ExecFn` for all 16 `Nt.Ins` instructions, closing the SPIR-V L8
# refinement proof (`FnBound`, `exec.ins`, `exec.fn`).

# Section 1: Driver-Independent Step Budgets & Pure Helpers
# ---------------------------------------------------------

def le.of2(-d: Nat, -rest_cs: List<&2, Fr.Saved>) -> Data:
  Li.Le(Nat.add(d, 1n+Fr.length.of2(rest_cs)), 15n)

def run.of2(nf: Nat, body: Nt.Ins, vs_args: List<&2, Nt.Wd>, ws: List<&2, Nt.Wd>, gs_r: List<&2, Nt.Wd>, pg: Nat, most: U32, fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Ins.run(nf, body, vs_args, Te.of2.of2(ws, gs_r, pg, most), fs)

def le.top(-d_ins: Nt.Ins, -vs: List<&2, Nt.Wd>, -w: Nt.Wd, -r: Cd.Out, -top: Nat) -> Data:
  Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, Te.length.of3(vs, w), r)), top)

def StateInv.trie(ps: Nm.Trie<U32>, ls: Lk.Labels, +top: Nat, ws: List<&2, Nt.Wd>, gs_r: List<&2, Nt.Wd>, pg: Nat, +most: U32, vs: List<&2, Nt.Wd>, pc_call: U32, bank_caller: Bool, vs_caller: List<&2, Nt.Wd>, rest_cs: List<&2, Fr.Saved>, bank: Bool, m: Mm.Buffers) -> Data:
  Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most)

def xs.code(d_ins: Nt.Ins, vs: List<&2, Nt.Wd>, w: Nt.Wd, r: Cd.Out) -> List<&2, Cd.Instr>:
  Ex.Out.xs(Cd.Ins.code(d_ins, Te.length.of3(vs, w), r))

def at.Steps(-k1: Nat, -cfg: Md.Cfg, -most: U32, m1: Mm.Buffers, pc1: U32, +rest_cs: List<&2, Fr.Saved>, +top: Nat, +bank: Bool, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes()) -> Data:
  Aw.At(Md.Steps(k1, cfg, most), m1, pc1, U32.from_nat(Fr.Fp(1n+Fr.length.of2(rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+Fr.length.of2(rest_cs), top, bank)), U32.from_nat(1n+Fr.length.of2(rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)

def code.Out(body_f: Nt.Ins, +ws_args: List<&2, Nt.Wd>) -> Cd.Out:
  Cd.Ins.code(body_f, Te.length.of2(ws_args), Cd.Out{0, Te.length.of2(ws_args), Nil{}})

def xs.Out(body_f: Nt.Ins, ws_args: List<&2, Nt.Wd>) -> List<&2, Cd.Instr>:
  Ex.Out.xs(code.Out(body_f, ws_args))

def at.Fp(-cfg: Md.Cfg, m: Mm.Buffers, pc: U32, +rest_cs: List<&2, Fr.Saved>, +top: Nat, +bank: Bool, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes()) -> Data:
  Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(1n+Fr.length.of2(rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+Fr.length.of2(rest_cs), top, bank)), U32.from_nat(1n+Fr.length.of2(rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)

def StateInv.snoc(n: Re.Nums, +top: Nat, ws2: List<&2, Nt.Wd>, gs_r2: List<&2, Nt.Wd>, pg2: Nat, +most: U32, vs: List<&2, Nt.Wd>, w_out: Nt.Wd, pc_call_outer: U32, bank_caller: Bool, vs_caller: List<&2, Nt.Wd>, rest_cs: List<&2, Fr.Saved>, bank: Bool, m2: Mm.Buffers) -> Data:
  Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, bank, m2, most)

def Yes.all_valid(-es: List<&2, Nt.Exp>, -vs: List<&2, Nt.Wd>) -> Data:
  K.Yes(Nt.Exp.all_valid(es, List.length(&2, Nt.Wd, vs)))

def p2.At(-m: Mm.Buffers, -at_f2: U32, -ar: Nat, -out: Cd.Out, -n: Re.Nums, -kc: U32) -> Data:
  K.P2(F.At(m, 3, at_f2, U32.from_nat(ar)), Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f2, 1), kc))

def code.of3(m_ins: Nt.Ins, vs: List<&2, Nt.Wd>, r: Cd.Out) -> Cd.Out:
  Cd.Ins.code(m_ins, List.length(&2, Nt.Wd, vs), r)

def Yes.is_valid(-e: Nt.Exp, -vs: List<&2, Nt.Wd>) -> Data:
  K.Yes(Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs)))

def StateInv.Saved(n: Re.Nums, +top: Nat, ws2: List<&2, Nt.Wd>, gs_r2: List<&2, Nt.Wd>, pg2: Nat, +most: U32, vs2: List<&2, Nt.Wd>, pc_call: U32, bank_caller: Bool, vs_caller: List<&2, Nt.Wd>, rest_cs: List<&2, Fr.Saved>, bank: Bool, m1: Mm.Buffers) -> Data:
  Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), vs2, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most)

def code.of2(d_ins: Nt.Ins, vs: List<&2, Nt.Wd>, r: Cd.Out) -> Cd.Out:
  Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r)

def count.of2(d_ins: Nt.Ins, vs: List<&2, Nt.Wd>, r: Cd.Out) -> U32:
  Cd.Out.count(code.of2(d_ins, vs, r))

def Put.return(d_ins: Nt.Ins, vs: List<&2, Nt.Wd>, r: Cd.Out) -> Cd.Out:
  Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, Cd.Ins.code(d_ins, 1n+List.length(&2, Nt.Wd, vs), r))

def InsBound.go(c: Nt.Ins, +fn_b: Nat) -> Nat:
  match c:
    case Nt.Ins.let{e, d}:
      Nat.add(Ex.Exp.budget(e), InsBound.go(d, fn_b))
    case Nt.Ins.if{_, x, y, h, m}:
      Nat.add(Ex.add.budget(x, y),
        Nat.max(InsBound.go(h, fn_b), InsBound.go(m, fn_b)))
    case Nt.Ins.cell{_, es, d}:
      Nat.add(Is.CellBudget(es), InsBound.go(d, fn_b))
    case Nt.Ins.store{a, _, e, d}:
      Nat.add(Ex.add.budget2(a, e), InsBound.go(d, fn_b))
    case Nt.Ins.set{_, e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 2n), InsBound.go(d, fn_b))
    case Nt.Ins.put{a, x, e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(a), Ex.add.budget(x, e)), InsBound.go(d, fn_b))
    case Nt.Ins.grow{e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 23n), InsBound.go(d, fn_b))
    case Nt.Ins.flat_get{e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 2n), InsBound.go(d, fn_b))
    case Nt.Ins.flat_set{a, e, d}:
      Nat.add(Ex.add.budget2(a, e), InsBound.go(d, fn_b))
    case Nt.Ins.flat_grow{e, d}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 23n), InsBound.go(d, fn_b))
    case Nt.Ins.call{_, es, d}:
      Nat.add(Ct.Exps.budget(es), Nat.add(fn_b, InsBound.go(d, fn_b)))
    case Nt.Ins.fix{_, x, y, a, _, es, d}:
      Nat.add(Ex.add.budget(x, y),
        Nat.add(Nat.max(Nat.add(Ex.Exp.budget(a), 2n), Nat.add(Ct.Exps.budget(es), Nat.add(fn_b, 4n))),
          InsBound.go(d, fn_b)))
    case Nt.Ins.jump{_, es}:
      Nat.add(Ct.Exps.budget(es), fn_b)
    case Nt.Ins.goto{e, es}:
      Nat.add(Ct.add.budget(e, es), fn_b)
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

def max_fun_bound.find(gs: List<&2, Nt.Fun>, +f: Nt.Fn, +f0: Nt.Fn, +ar0: Nat, +body0: Nt.Ins, +fn_b: Nat,
  hfind: {Nt.Fun.find(gs, f) == Some{Nt.Fun{f0, ar0, body0}} : Maybe<&2, Nt.Fun>}) ->
  L.Le(InsBound.go(body0, fn_b), MaxFunBound.go(gs, fn_b)):
  match gs hfind:
    case Nil{} hf:
      K.none.some(Nt.Fun, L.Le(InsBound.go(body0, fn_b), 0n), Nt.Fun{f0, ar0, body0}, hf)
    case Con{Nt.Fun{+g, +ar, +body}, +rest} h0:
      {\{True: h02 => (+eb : {body == body0 : Nt.Ins} = Equal.cong(Nt.Fun, Nt.Ins, d => Is.Fun.body(d), Nt.Fun{g, ar, body}, Nt.Fun{f0, ar0, body0}, K.some.inj(Nt.Fun, Nt.Fun{g, ar, body}, Nt.Fun{f0, ar0, body0}, h02)); %eb : L.Le(InsBound.go(_, fn_b), Nat.max(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b))); A.max.l(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b))); \{False: h02 => K.le.trans(InsBound.go(body0, fn_b), MaxFunBound.go(rest, fn_b), Nat.max(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b)), max_fun_bound.find(rest, f, f0, ar0, body0, fn_b, h02), A.max.r(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b))); \{}}} : @hit2: Bool -> @h2: {Nt.Fun.find.if(hit2, Nt.Fun{g, ar, body}, u => Nt.Fun.find(rest, f)) == Some{Nt.Fun{f0, ar0, body0}} : Maybe<&2, Nt.Fun>} -> L.Le(InsBound.go(body0, fn_b), Nat.max(InsBound.go(body, fn_b), MaxFunBound.go(rest, fn_b)))}(Nt.Fn.is_eq(g, f), h0)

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
      A.min.r(Maybe.default(&2, Nat, List.get(&2, Nat, ds, u), 14n), 14n)
    case Nt.Fn.def{_, _, _}:
      {==}

def number.fn.eq(n: Re.Nums, +f: Nt.Fn, +at_f: U32, hpl: Re.Place.at(n, f, at_f)) ->
  {Re.Number(n, Cd.Word32.fn{f}) == at_f : U32}:
  match n hpl:
    case Re.Nums{+ps, _} h0:
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Lk.Fn.key(f), ps), Some{at_f}, h0) :
        {Maybe.default(&2, U32, _, 0) == at_f : U32}
      {==}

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
  eb: {Te.is_eq.of2(x, y) == b : Bool},
  +hx: K.Yes(N.fits(32n, x)), +hy: K.Yes(N.fits(32n, y)),
  hne: K.No(Nat.is_eq(x, y))) -> K.No(b):
  match b eb:
    case False{} _:
      {==}
    case True{} et:
      -t2 = U32.to_nat(U32.from_nat(y))
      -t1 = U32.to_nat(U32.from_nat(x))
      +eu : {U32.from_nat(x) == U32.from_nat(y) : U32} = Q.eq.of(U32.from_nat(x), U32.from_nat(y), et)
      +ex : {t1 == x : Nat} =
        %N.fits.eq(32n, x, hx) : {t1 == _ : Nat}
        %N.u32.from(x) : {t1 == U32.to_nat(_) : Nat}
        {==}
      +ey : {t2 == y : Nat} =
        %N.fits.eq(32n, y, hy) : {t2 == _ : Nat}
        %N.u32.from(y) : {t2 == U32.to_nat(_) : Nat}
        {==}
      +exy : {x == y : Nat} =
        %ex : {_ == y : Nat}
        %ey : {t1 == _ : Nat}
        %eu : {t1 == U32.to_nat(_) : Nat}
        {==}
      +et_nat : {Nat.is_eq(x, y) == b : Bool} =
        (%exy : {Nat.is_eq(x, _) == b : Bool}; K.eq.refl(x))
      K.ft(K.No(b),
        (%et_nat : {_ == False{} : Bool}; hne))

def all_true.from_is(bs: List<&2, Bool>, h: Is.AllTrue(bs)) -> Gd.AllTrue(bs):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Tuple{eb, hr}:
      (eb, all_true.from_is(rest, hr))

def open_all_true.from_is(+gs: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>,
  h: Is.OpenAllTrue(gs, oks)) -> Ss.OpenAllTrue(gs, oks):
  {\{True: h0 => all_true.from_is(oks, h0); \{False: _ => Unit{}; \{}}} : @g2: Bool -> @h2: Bool.pick(Data, g2, Is.AllTrue(oks), Unit) -> Bool.pick(Data, g2, Gd.AllTrue(oks), Unit)}(Sv.Spirv.grants(gs), h)

# Suffix dropping for Is.InstrWordsOk (needed for if/fix branch tails)
def iwo.drop_ins(+r: Cd.Out, +i: Cd.Instr, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Out.ins(r, i)), n)) -> Is.InstrWordsOk.xs(r, n):
  Is.snd.InstrOk(i, n, r, h)

def iwo.drop.on(ms: List<&2, Mk.Mark>, +z: Cd.Out, +n: Re.Nums, h: Is.InstrWordsOk(Ex.Out.xs(Mk.Marks.on(ms, z)), n)) -> Is.InstrWordsOk.xs(z, n):
  match ms h:
    case Nil{} h0:
      h0
    case Con{Mk.Mark.ins{+i}, +rest} h0:
      iwo.drop.on(rest, z, n, iwo.drop_ins(Mk.Marks.on(rest, z), i, n, h0))
    case Con{Mk.Mark.uses{+d}, +rest} h0:
      iwo.drop.on(rest, z, n, {\{Cd.Out: _ => _ => _ => h02 => h02; \{}} : @r2: Cd.Out -> @h2: Is.InstrWordsOk(Ex.Out.xs(Cd.Out.uses(r2, d)), n) -> Is.InstrWordsOk.xs(r2, n)}(Mk.Marks.on(rest, z), h0))

def iwo.drop.of(+z: Cd.Out, +n: Re.Nums, +o: Cd.Out, m: Mk.Made(z, o), h: Is.InstrWordsOk.xs(o, n)) -> Is.InstrWordsOk.xs(z, n):
  match m:
    case Tuple{+ms, +e}:
      iwo.drop.on(ms, z, n, (%Equal.sym(Cd.Out, Mk.Marks.on(ms, z), o, e) : Is.InstrWordsOk(Ex.Out.xs(_), n); h))

def iwo.drop_call(+es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  h: Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, f, d, i, t, r)), n)) -> Is.InstrWordsOk.xs(r, n):
  iwo.drop.of(r, n, Cd.Call.put(es, f, d, i, t, r), Mk.call(r, es, f, d, i, t, r, Mk.refl(r)), h)

def ExecOut(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  -c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks =>
    Either<&2, &1, Ss.CallWrong(nf, body, vs_args, ws, gs_r, pg, fs, gs, most, oks),
      Either<&2, &1, Ss.CallMore(nf, body, vs_args, ws, gs_r, pg, fs, c, gs, most, oks),
        Either<&2, &1, Ss.CallTrap(bound, nf, body, vs_args, ws, gs_r, pg, fs, c, gs, most, oks),
          (+sp0 = Fr.length.of2(rest_cs); Sigma<&2, &1, Nt.Wd, w_out => Sigma<&2, &1, List<&2, Nt.Wd>, ws2 => Sigma<&2, &1, List<&2, Nt.Wd>, gs_r2 => Sigma<&2, &1, Nat, pg2 => Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m2 => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 => Ce.P2T( K.P2(L.Le(k, bound), K.P2(Gw.GrantsKept(gs, gs2), K.P2(Ss.OpenAllTrue(gs, oks), K.P2(Bl.Same3(m, m2), K.P2(Ss.StateInv(n, top, two, ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs_caller, w_out), rest_cs, bank_caller, m2, most), Aw.At(Md.Steps(k, c, most), m2, U32.add(pc_call, 4), Fr.of6.of2(sp0, top, bank_caller), Fr.of4.of2(sp0, top, bank_caller), U32.from_nat(sp0), two, 4294967295, gs2, xs, qs)))))), @+tail: List<&2, Bool> -> {Nt.Ins.run(nf, body, vs_args, Te.State.of4(ws, gs_r, pg, most, oks, tail), fs) == Nt.Res.ret{w_out, Te.of3.of2(ws2, gs_r2, pg2, most, tail)} : Nt.Res})>>>>>>>)>>>>

def out.wrong(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  ew: {run.of2(nf, body, vs_args, ws, gs_r, pg, most, fs) == Nt.Res.wrong{} : Nt.Res}) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  (Nil{}, Inl{(Is.open_all_true.nil(gs), ew)})

def out.more.at(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +fp1: U32, +alt1: U32, +sp1: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(nf, k),
  em: {run.of2(nf, body, vs_args, ws, gs_r, pg, most, fs) == Nt.Res.more{} : Nt.Res},
  at: Aw.At(Md.Steps(k, c, most), m1, pc1, fp1, alt1, sp1, two, 4294967295, gs, xs, qs)) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  {\{Tuple: vs_on => \{Tuple: mb_on => \{Tuple: b_on => \{Tuple: r_on => hon => (Nil{}, Inr{Inl{(Is.open_all_true.nil(gs), (em, (k, (vs_on, (mb_on, (b_on, (r_on, (hk, hon))))))))}}); \{}}; \{}}; \{}}; \{}} : @on2: Sigma<&2, &2, List<&2, U32>, vs_on2 => Sigma<&2, &2, Mm.Buffers, mb_on2 => Sigma<&2, &2, Nat, b_on2 => Sigma<&2, &2, Md.Rest, r_on2 => {Md.Steps(k, c, most) == Md.Cfg.on{vs_on2, mb_on2, b_on2, r_on2} : Md.Cfg}>>>> -> ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most)}(Is.at.cfg.on(Md.Steps(k, c, most), m1, pc1, fp1, alt1, sp1, two, 4294967295, gs, xs, qs, at))

def out.trap(+b1: Nat, +bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank_caller: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(b1, bound),
  et: {run.of2(nf, body, vs_args, ws, gs_r, pg, most, fs) == Nt.Res.trap{} : Nt.Res},
  tr: Is.TrapOut5(b1, c, most)) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs_args, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  (+k, (+hk, hend)) = tr
  (Nil{}, Inr{Inr{Inl{(Is.open_all_true.nil(gs), (et, (k, (K.le.trans(k, b1, bound, hk, hle), hend))))}}})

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
    {Te.run.of2(nf, body, vs, ws, gs_r, pg, most, oks, fs) ==
     Te.run.of2(nf2, body2, vs2, ws2, gs_r2, pg2, most, oks, fs) : Nt.Res},
  sub: ExecOut(b2, nf2, n, top, two, bank_caller, pc_call, body2, vs2, vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k1, c, most), m1, gs, xs, qs, most)) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match sub:
    case Tuple{+oks, Inl{Tuple{ho, ew}}}:
      (oks, Inl{(ho, (%ew : {Te.run.of2(nf, body, vs, ws, gs_r, pg, most, oks, fs) == _ : Nt.Res}; erun(oks)))})
    case Tuple{+oks, Inr{Inl{Tuple{ho, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, hon}}}}}}}}}}}:
      (oks, Inr{Inl{(ho, (Equal.trans(Nt.Res,
        Te.run.of2(nf, body, vs, ws, gs_r, pg, most, oks, fs),
        Te.run.of2(nf2, body2, vs2, ws2, gs_r2, pg2, most, oks, fs), Nt.Res.more{}, erun(oks), em),
        (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
          (K.le.trans(nf, Nat.add(k1, nf2), Nat.add(k1, k2), hmore, Li.le.sum(k1, k1, nf2, k2, K.le.refl(k1), hk2)),
           (%hon : {Md.Steps.of2(k1, k2, c, most) == _ : Md.Cfg}; Hs.steps.add(k1, k2, c, most))))))))))}})
    case Tuple{+oks, Inr{Inr{Inl{Tuple{ho, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      (oks, Inr{Inr{Inl{(ho, (Equal.trans(Nt.Res,
        Te.run.of2(nf, body, vs, ws, gs_r, pg, most, oks, fs),
        Te.run.of2(nf2, body2, vs2, ws2, gs_r2, pg2, most, oks, fs), Nt.Res.trap{}, erun(oks), et),
        (Nat.add(k1, k2), (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Li.le.sum(k1, b1, k2, b2, hk1, hk2), hle),
          (%hend : {Md.Steps.of2(k1, k2, c, most) == _ : Md.Cfg}; Hs.steps.add(k1, k2, c, most))))))}}})
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws3, Tuple{+gs_r3, Tuple{+pg3, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr, Tuple{ho, Tuple{s3_2, Tuple{hsi2, at2}}}}}, er}}}}}}}}}}}}:
      +sp0 = Fr.length.of2(rest_cs)
      (oks, Inr{Inr{Inr{(w_out, (ws3, (gs_r3, (pg3, (Nat.add(k1, k2), (m2, (gs2,
        ((K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Li.le.sum(k1, b1, k2, b2, hk1, hk2), hle),
          (hgr, (ho, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
            (hsi2,
             %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) :
               Aw.At(_, m2, U32.add(pc_call, 4), Fr.of6.of2(sp0, top, bank_caller), Fr.of4.of2(sp0, top, bank_caller), U32.from_nat(sp0), two, 4294967295, gs2, xs, qs);
             at2))))),
         +tail => (%er(tail) : {Nt.Ins.run(nf, body, vs, Te.State.of4(ws, gs_r, pg, most, oks, tail), fs) == _ : Nt.Res}; erun(List.append(&2, Bool, oks, tail)))))))))))}}})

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
    {Nt.Ins.run(nf, body, vs, Te.State.of4(ws, gs_r, pg, most, oks1, tail), fs) ==
     Te.run.of2(nf, body2, vs2, ws2, gs_r2, pg2, most, tail, fs) : Nt.Res},
  sub: ExecOut(b2, nf, n, top, two, bank_caller, pc_call, body2, vs2, vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k1, c, most), m1, gs1, xs, qs, most)) ->
  ExecOut(bound, nf, n, top, two, bank_caller, pc_call, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match sub:
    case Tuple{+oks2, Inl{Tuple{ho2, ew}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      (oks, Inl{(Ss.open_all_true.app(gs, gs1, oks1, oks2, hgr1, ho1, ho2),
        (%ew : {Te.run.of2(nf, body, vs, ws, gs_r, pg, most, oks, fs) == _ : Nt.Res}; erun(oks2)))})
    case Tuple{+oks2, Inr{Inl{Tuple{ho2, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, hon}}}}}}}}}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      (oks, Inr{Inl{(Ss.open_all_true.app(gs, gs1, oks1, oks2, hgr1, ho1, ho2),
        (Equal.trans(Nt.Res,
          Te.run.of2(nf, body, vs, ws, gs_r, pg, most, oks, fs),
          Te.run.of2(nf, body2, vs2, ws2, gs_r2, pg2, most, oks2, fs), Nt.Res.more{}, erun(oks2), em),
         (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
           (Li.le([nf, k1, k2], [Li.F{Li.V{0n}, Li.V{2n}}], Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}, (hk2, {==})),
            (%hon : {Md.Steps.of2(k1, k2, c, most) == _ : Md.Cfg}; Hs.steps.add(k1, k2, c, most))))))))))}})
    case Tuple{+oks2, Inr{Inr{Inl{Tuple{ho2, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      (oks, Inr{Inr{Inl{(Ss.open_all_true.app(gs, gs1, oks1, oks2, hgr1, ho1, ho2),
        (Equal.trans(Nt.Res,
          Te.run.of2(nf, body, vs, ws, gs_r, pg, most, oks, fs),
          Te.run.of2(nf, body2, vs2, ws2, gs_r2, pg2, most, oks2, fs), Nt.Res.trap{}, erun(oks2), et),
         (Nat.add(k1, k2), (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Li.le.sum(k1, b1, k2, b2, hk1, hk2), hle),
           (%hend : {Md.Steps.of2(k1, k2, c, most) == _ : Md.Cfg}; Hs.steps.add(k1, k2, c, most))))))}}})
    case Tuple{+oks2, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws3, Tuple{+gs_r3, Tuple{+pg3, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr2, Tuple{ho2, Tuple{s3_2, Tuple{hsi2, at2}}}}}, er}}}}}}}}}}}}:
      +oks = List.append(&2, Bool, oks1, oks2)
      +sp0 = Fr.length.of2(rest_cs)
      (oks, Inr{Inr{Inr{(w_out, (ws3, (gs_r3, (pg3, (Nat.add(k1, k2), (m2, (gs2,
        ((K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bound, Li.le.sum(k1, b1, k2, b2, hk1, hk2), hle),
          (Ss.grants.kept.trans(gs, gs1, gs2, hgr1, hgr2),
           (Ss.open_all_true.app(gs, gs1, oks1, oks2, hgr1, ho1, ho2),
            (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
             (hsi2,
              %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) :
                Aw.At(_, m2, U32.add(pc_call, 4), Fr.of6.of2(sp0, top, bank_caller), Fr.of4.of2(sp0, top, bank_caller), U32.from_nat(sp0), two, 4294967295, gs2, xs, qs);
              at2))))),
         +tail =>
           (%er(tail) : {Nt.Ins.run(nf, body, vs, Te.State.of4(ws, gs_r, pg, most, oks, tail), fs) == _ : Nt.Res}; (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, List.append(&2, Bool, oks1, oks2), tail), List.append(&2, Bool, oks1, List.append(&2, Bool, oks2, tail)), K.app.assoc(Bool, oks1, oks2, tail)) :
               {Nt.Ins.run(nf, body, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), _}, fs) ==
                Nt.Ins.run(nf, body2, vs2, Te.State.of4(ws2, gs_r2, pg2, most, oks2, tail), fs) : Nt.Res};
              erun(List.append(&2, Bool, oks2, tail))))))))))))}}})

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
    {Nt.Ins.run(1n+p, body, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs) ==
     Nt.Res.then(Te.run.of2(p, body_f, vs_args, ws, gs_r, pg, most, oks, fs),
       w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)) : Nt.Res},
  sub_f: ExecOut(b_cal, p, n, top, two, bank, pc_call, body_f, vs_args, vs, Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, fs, Md.Steps(k1, c, most), m1, gs, xs, qs, most),
  cont_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k2: Nat -> @+m2: Mm.Buffers -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m1, m2) ->
    Ss.StateInv(n, top, two, ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, bank, m2, most) ->
    Aw.At(Md.Steps.of3(k2, k1, c, most), m2, U32.add(pc_call, 4),
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), two, 4294967295, gs2, xs, qs) ->
    ExecOut(b_d, 1n+p, n, top, two, bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps.of3(k2, k1, c, most), m2, gs2, xs, qs, most)) ->
  ExecOut(bound, 1n+p, n, top, two, bank_caller, pc_call_outer, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match sub_f:
    case Tuple{+oks1, Inl{Tuple{ho1, ew}}}:
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        Te.run.of2(p, body_f, vs_args, ws, gs_r, pg, most, oks1, fs), Nt.Res.wrong{}, ew)
      (oks1, Inl{(ho1, (%ef : {Nt.Ins.run(1n+p, body, vs, Te.of3.of2(ws, gs_r, pg, most, oks1), fs) == _ : Nt.Res}; erun(oks1)))})
    case Tuple{+oks1, Inr{Inl{Tuple{ho1, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, hon}}}}}}}}}}}:
      -t1 = Te.run.of2(p, body_f, vs_args, ws, gs_r, pg, most, oks1, fs)
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        t1, Nt.Res.more{}, em)
      (oks1, Inr{Inl{(ho1, (Equal.trans(Nt.Res, Nt.Ins.run(1n+p, body, vs, Te.of3.of2(ws, gs_r, pg, most, oks1), fs),
        Nt.Res.then(t1, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        Nt.Res.more{}, erun(oks1), ef),
        (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
          (Li.le.sum(1n, k1, p, k2, hge1, hk2),
           (%hon : {Md.Steps.of2(k1, k2, c, most) == _ : Md.Cfg}; Hs.steps.add(k1, k2, c, most))))))))))}})
    case Tuple{+oks1, Inr{Inr{Inl{Tuple{ho1, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      -t2 = Te.run.of2(p, body_f, vs_args, ws, gs_r, pg, most, oks1, fs)
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.then(z, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        t2, Nt.Res.trap{}, et)
      (oks1, Inr{Inr{Inl{(ho1, (Equal.trans(Nt.Res, Nt.Ins.run(1n+p, body, vs, Te.of3.of2(ws, gs_r, pg, most, oks1), fs),
        Nt.Res.then(t2, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        Nt.Res.trap{}, erun(oks1), ef),
        (Nat.add(k1, k2),
          (K.le.trans(Nat.add(k1, k2), Nat.add(b1, Nat.add(b_cal, b_d)), bound,
            Li.le([k1, b1, k2, b_cal, b_d], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.V{4n}}}, (hk1, (hk2, {==}))), hle),
           (%hend : {Md.Steps.of2(k1, k2, c, most) == _ : Md.Cfg}; Hs.steps.add(k1, k2, c, most))))))}}})
    case Tuple{+oks1, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr1, Tuple{ho1, Tuple{+s3_2, Tuple{hsi2, at2}}}}}, er_f}}}}}}}}}}}}:
      +k12 = Nat.add(k1, k2)
      +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
      +hk12 = Li.le.sum(k1, b1, k2, b_cal, hk1, hk2)
      sub_d = cont_d(w_out)(ws2)(gs_r2)(pg2)(k2)(m2)(gs2)(s3_2)(hsi2)(at2)
      er_d : @+tail: List<&2, Bool> ->
        {Nt.Ins.run(1n+p, body, vs, Te.State.of4(ws, gs_r, pg, most, oks1, tail), fs) ==
         Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w_out), Te.of3.of2(ws2, gs_r2, pg2, most, tail), fs) : Nt.Res} =
        +tail =>
          %er_f(tail) : {Nt.Ins.run(1n+p, body, vs, Te.State.of4(ws, gs_r, pg, most, oks1, tail), fs) == Nt.Res.then(_, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)) : Nt.Res}
          erun(List.append(&2, Bool, oks1, tail))
      +hle_d : L.Le(Nat.add(Nat.add(b1, b_cal), b_d), bound) =
        K.le.trans(Nat.add(Nat.add(b1, b_cal), b_d), Nat.add(b1, Nat.add(b_cal, b_d)), bound,
          Li.le([b1, b_cal, b_d], [], Li.p.P3(), Li.p.V(), {==}), hle)
      sub_d2 : ExecOut(b_d, 1n+p, n, top, two, bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k12, c, most), m2, gs2, xs, qs, most) =
        (%Equal.sym(Md.Cfg, Md.Steps(k12, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) :
          ExecOut(b_d, 1n+p, n, top, two, bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, _, m2, gs2, xs, qs, most);
         sub_d)
      out.lift_grow(Nat.add(b1, b_cal), b_d, bound, 1n+p, n, top, two, bank_caller, pc_call_outer,
        body, d_ins, vs, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws, ws2, gs_r, gs_r2, pg, pg2, fs,
        c, k12, m, m2, gs, gs2, oks1, xs, qs, most, hle_d, hk12, s3_12, hgr1, ho1,
        tail => er_d(tail), sub_d2)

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
  +hvs2_top: Li.Le(1n+Te.length.of2(vs_caller), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  hdat2: F.At(m2, 3, U32.add(pc_call_outer, 3), Te.from_nat.of6(vs_caller)),
  +hsi2: StateInv.snoc(n, top, ws2, gs_r2, pg2, most, vs, w_out, pc_call_outer, bank_caller, vs_caller, rest_cs, bank, m2),
  hb_tr2: Bl.Block(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), Cd.Out.count(q0), Te.Put.return(q0))), n, m2, U32.add(pc_call, 4), kc_tr),
  at2: Aw.At(Md.Steps.of3(k2, k1, c, most), m2, U32.add(pc_call, 4),
    Fr.from_nat.of23(rest_cs, top, bank),
    Fr.from_nat.of22(rest_cs, top, bank),
    Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs),
  erun: @+oks: List<&2, Bool> ->
    {Nt.Ins.run(1n+p, body, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs) ==
     Nt.Res.need(Te.run.of2(p, body_f, vs_args, ws, gs_r, pg, most, oks, fs),
       w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)) : Nt.Res},
  er_f: @+tail: List<&2, Bool> ->
    {Nt.Ins.run(p, body_f, vs_args, Te.State.of4(ws, gs_r, pg, most, oks1, tail), fs) ==
     Nt.Res.ret{w_out, Te.of3.of2(ws2, gs_r2, pg2, most, tail)} : Nt.Res},
  cont_d: @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 ->
    Bl.Same3(m2, m3) ->
    StateInv.snoc(n, top, ws2, gs_r2, pg2, most, vs, w_out, pc_call_outer, bank_caller, vs_caller, rest_cs, bank, m3) ->
    Bl.Block(Ex.Out.xs(q0), n, m3, pc3, kc3) ->
    Aw.At(Md.Steps.Steps2(k3, k2, k1, c, most), m3, pc3,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(b_d, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps.Steps2(k3, k2, k1, c, most), m3, gs2, xs, qs, most)) ->
  ExecOut(bound, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match tb etb:
    case None{} enone:
      -t3 = Te.run.of2(p, body_f, vs_args, ws, gs_r, pg, most, oks1, fs)
      -t2 = Nt.Ins.run(1n+p, body, vs, Te.of3.of2(ws, gs_r, pg, most, oks1), fs)
      -t1 = Te.of2.of2(ws2, gs_r2, pg2, most)
      +er_f0 : {t3 == Nt.Res.ret{w_out, t1} : Nt.Res} =
        (%K.app.nil(Bool, oks1) : {Nt.Ins.run(p, body_f, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), _}, fs) == Nt.Res.ret{w_out, t1} : Nt.Res}; er_f(Nil{}))
      +ew1 = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        t3,
        Nt.Res.ret{w_out, t1}, er_f0)
      +ew2 = Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.need.if(z, w_out, t1, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        Nt.Test.run(Nt.Test.none{}, w_out, w_out), tb, enone)
      (oks1, Inl{(ho1, (%ew2 : {t2 == _ : Nt.Res}; %ew1 : {t2 == _ : Nt.Res}; erun(oks1)))})
    case Some{True{}} +etrue:
      {\{Tuple: +k32 => (-t5 = Md.Steps.Steps2(k32, k2, k1, c, most); \{Tuple: +m32 => \{Tuple: hk3 => \{Tuple: s3_3 => \{Tuple: hsi3 => at3 => (+k12 = Nat.add(k1, k2); -t6 = Md.Steps.of2(k12, k32, c, most); +sp0 = Fr.length.of2(rest_cs); +two = U32.from_nat(Nat.double(top)); +hk_tot : L.Le(Nat.add(k12, k32), bound) = K.le.trans(Nat.add(k12, k32), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound, Li.le([k12, b1, b_cal, k32, b_d], [Li.f.V2(), Li.F{Li.V{3n}, Li.C{4n}}], Li.P{Li.V{0n}, Li.V{3n}}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.P{Li.C{4n}, Li.V{4n}}}}, (hk12, (hk3, {==}))), hle); +estep : {t6 == t5 : Md.Cfg} = Equal.trans(Md.Cfg, t6, Md.Steps.of3(k32, k12, c, most), t5, Hs.steps.add(k12, k32, c, most), (%Hs.steps.add(k1, k2, c, most) : {Md.Steps.of3(k32, k12, c, most) == Md.Steps(k32, _, most) : Md.Cfg}; {==})); (oks1, Inr{Inr{Inr{(Nt.Status.none(), (ws2, (gs_r2, (pg2, (Nat.add(k12, k32), (m32, (gs2, ((hk_tot, (hgr1, (ho1, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m32, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12), (hsi3, %Equal.sym(Md.Cfg, t6, t5, estep) : Aw.At(_, m32, U32.add(pc_call_outer, 4), Fr.of6.of2(sp0, top, bank_caller), Fr.of4.of2(sp0, top, bank_caller), U32.from_nat(sp0), two, 4294967295, gs2, xs, qs); at3))))), +tail2 => (-t4 = Nt.Ins.run(1n+p, body, vs, Te.State.of4(ws, gs_r, pg, most, oks1, tail2), fs); (%etrue : {t4 == Nt.Res.need.if(_, w_out, Te.of3.of2(ws2, gs_r2, pg2, most, tail2), w2 => s22 => Te2.run.snoc(p, d_ins, vs, w2, s22, fs)) : Nt.Res}; %er_f(tail2) : {t4 == Nt.Res.need(_, w2 => s22 => Te2.run.snoc(p, d_ins, vs, w2, s22, fs)) : Nt.Res}; erun(List.append(&2, Bool, oks1, tail2))))))))))))}}})); \{}}; \{}}; \{}}; \{}}); \{}} : @rt2: Is.RetOut5(4n, n, top, ws2, gs_r2, pg2, Nt.Wds.snoc(vs_caller, Nt.Status.none()), rest_cs, bank_caller, pc_call_outer, Md.Steps.of3(k2, k1, c, most), m2, 4294967295, gs2, xs, qs, most) -> ExecOut(bound, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most)}(Is.step.fix.none_check(n, top, ws2, gs_r2, pg2, vs, w_out, pc_call_outer, bank_caller, vs_caller, rest_cs, bank, q0, True{}, Md.Steps.of3(k2, k1, c, most), m2, U32.add(pc_call, 4), kc_tr, 4294967295, gs2, xs, qs, most, hvs_top, hvs2_top, hsp, hbool, hu, etrue, hdat2, hsi2, hb_tr2, at2))
    case Some{False{}} +efalse:
      +t10 = Nt.Wds.snoc(vs, w_out)
      {\{Tuple: +k33 => (-t8 = Md.Steps.Steps2(k33, k2, k1, c, most); \{Tuple: +m33 => \{Tuple: pc32 => \{Tuple: kc32 => \{Tuple: hk32 => \{Tuple: +s3_32 => \{Tuple: hb3 => \{Tuple: hsi32 => at32 => (+k122 = Nat.add(k1, k2); +k123 = Nat.add(k122, k33); -t9 = Md.Steps(k123, c, most); +two2 = U32.from_nat(Nat.double(top)); +s3_123 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m33, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_32, s3_12); +hk123 = Li.le.sum(k122, Nat.add(b1, b_cal), k33, 4n, hk12, K.le.trans(k33, 2n, 4n, hk32, {==})); +estep2 : {t9 == t8 : Md.Cfg} = Equal.trans(Md.Cfg, t9, Md.Steps.of3(k33, k122, c, most), t8, Hs.steps.add(k122, k33, c, most), (%Hs.steps.add(k1, k2, c, most) : {Md.Steps.of3(k33, k122, c, most) == Md.Steps(k33, _, most) : Md.Cfg}; {==})); sub_d = cont_d(k33)(m33)(pc32)(kc32)(s3_32)(hsi32)(hb3)(at32); sub_d2 : ExecOut(b_d, 1n+p, n, top, two2, bank_caller, pc_call_outer, d_ins, t10, vs_caller, rest_cs, ws2, gs_r2, pg2, fs, t9, m33, gs2, xs, qs, most) = (%Equal.sym(Md.Cfg, t9, t8, estep2) : ExecOut(b_d, 1n+p, n, top, two2, bank_caller, pc_call_outer, d_ins, t10, vs_caller, rest_cs, ws2, gs_r2, pg2, fs, _, m33, gs2, xs, qs, most); sub_d); +hle_d : L.Le(Nat.add(Nat.add(Nat.add(b1, b_cal), 4n), b_d), bound) = K.le.trans(Nat.add(Nat.add(Nat.add(b1, b_cal), 4n), b_d), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound, Li.le([b1, b_cal, b_d], [], Li.P{Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.C{4n}}, Li.V{2n}}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.C{4n}, Li.V{2n}}}}, {==}), hle); out.lift_grow(Nat.add(Nat.add(b1, b_cal), 4n), b_d, bound, 1n+p, n, top, two2, bank_caller, pc_call_outer, body, d_ins, vs, t10, vs_caller, rest_cs, ws, ws2, gs_r, gs_r2, pg, pg2, fs, c, k123, m, m33, gs, gs2, oks1, xs, qs, most, hle_d, hk123, s3_123, hgr1, ho1, +tail3 => (-t7 = Nt.Ins.run(1n+p, body, vs, Te.State.of4(ws, gs_r, pg, most, oks1, tail3), fs); (%efalse : {t7 == Nt.Res.need.if(_, w_out, Te.of3.of2(ws2, gs_r2, pg2, most, tail3), w3 => s23 => Te2.run.snoc(p, d_ins, vs, w3, s23, fs)) : Nt.Res}; %er_f(tail3) : {t7 == Nt.Res.need(_, w3 => s23 => Te2.run.snoc(p, d_ins, vs, w3, s23, fs)) : Nt.Res}; erun(List.append(&2, Bool, oks1, tail3)))), sub_d2)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @st32: Is.Step5(2n, n, top, ws2, gs_r2, pg2, t10, Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, bank, q0, Md.Steps.of3(k2, k1, c, most), m2, 4294967295, gs2, xs, qs, most) -> ExecOut(bound, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most)}(Is.step.fix.none_check(n, top, ws2, gs_r2, pg2, vs, w_out, pc_call_outer, bank_caller, vs_caller, rest_cs, bank, q0, False{}, Md.Steps.of3(k2, k1, c, most), m2, U32.add(pc_call, 4), kc_tr, 4294967295, gs2, xs, qs, most, hvs_top, hvs2_top, hsp, hbool, hu, efalse, hdat2, hsi2, hb_tr2, at2))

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
  +hvs2_top: Li.Le(1n+Te.length.of2(vs_caller), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  hdat1: F.At(m1, 3, U32.add(pc_call_outer, 3), Te.from_nat.of6(vs_caller)),
  hb_tr1: Bl.Block(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), Cd.Out.count(q0), Te.Put.return(q0))), n, m1, U32.add(pc_call, 4), kc_tr),
  erun: @+oks: List<&2, Bool> ->
    {Nt.Ins.run(1n+p, body, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs) ==
     Nt.Res.need(Te.run.of2(p, body_f, vs_args, ws, gs_r, pg, most, oks, fs),
       w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)) : Nt.Res},
  sub_f: ExecOut(b_cal, p, n, top, U32.from_nat(Nat.double(top)), bank, pc_call, body_f, vs_args, vs, Con{Fr.Saved{pc_call_outer, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, fs, Md.Steps(k1, c, most), m1, gs, xs, qs, most),
  cont_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k2: Nat -> @+k3: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m1, m2) -> Bl.Same3(m2, m3) ->
    StateInv.snoc(n, top, ws2, gs_r2, pg2, most, vs, w_out, pc_call_outer, bank_caller, vs_caller, rest_cs, bank, m3) ->
    Bl.Block(Ex.Out.xs(q0), n, m3, pc3, kc3) ->
    Aw.At(Md.Steps.Steps2(k3, k2, k1, c, most), m3, pc3,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(b_d, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps.Steps2(k3, k2, k1, c, most), m3, gs2, xs, qs, most)) ->
  ExecOut(bound, 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call_outer, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  match sub_f:
    case Tuple{+oks1, Inl{Tuple{ho1, ew}}}:
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        Te.run.of2(p, body_f, vs_args, ws, gs_r, pg, most, oks1, fs), Nt.Res.wrong{}, ew)
      (oks1, Inl{(ho1, (%ef : {Nt.Ins.run(1n+p, body, vs, Te.of3.of2(ws, gs_r, pg, most, oks1), fs) == _ : Nt.Res}; erun(oks1)))})
    case Tuple{+oks1, Inr{Inl{Tuple{ho1, Tuple{em, Tuple{+k2, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{+hk2, hon}}}}}}}}}}}:
      -t1 = Te.run.of2(p, body_f, vs_args, ws, gs_r, pg, most, oks1, fs)
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        t1, Nt.Res.more{}, em)
      (oks1, Inr{Inl{(ho1, (Equal.trans(Nt.Res, Nt.Ins.run(1n+p, body, vs, Te.of3.of2(ws, gs_r, pg, most, oks1), fs),
        Nt.Res.need(t1, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        Nt.Res.more{}, erun(oks1), ef),
        (Nat.add(k1, k2), (vs_on, (mb_on, (b_on, (r_on,
          (Li.le.sum(1n, k1, p, k2, hge1, hk2),
           (%hon : {Md.Steps.of2(k1, k2, c, most) == _ : Md.Cfg}; Hs.steps.add(k1, k2, c, most))))))))))}})
    case Tuple{+oks1, Inr{Inr{Inl{Tuple{ho1, Tuple{et, Tuple{+k2, Tuple{+hk2, hend}}}}}}}}:
      -t2 = Te.run.of2(p, body_f, vs_args, ws, gs_r, pg, most, oks1, fs)
      +ef = Equal.cong(Nt.Res, Nt.Res, z => Nt.Res.need(z, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        t2, Nt.Res.trap{}, et)
      (oks1, Inr{Inr{Inl{(ho1, (Equal.trans(Nt.Res, Nt.Ins.run(1n+p, body, vs, Te.of3.of2(ws, gs_r, pg, most, oks1), fs),
        Nt.Res.need(t2, w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)),
        Nt.Res.trap{}, erun(oks1), ef),
        (Nat.add(k1, k2),
          (K.le.trans(Nat.add(k1, k2), Nat.add(b1, Nat.add(b_cal, Nat.add(4n, b_d))), bound,
            Li.le([k1, b1, k2, b_cal, b_d], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.P{Li.C{4n}, Li.V{4n}}}}, (hk1, (hk2, {==}))), hle),
           (%hend : {Md.Steps.of2(k1, k2, c, most) == _ : Md.Cfg}; Hs.steps.add(k1, k2, c, most))))))}}})
    case Tuple{+oks1, Inr{Inr{Inr{Tuple{+w_out, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k2, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk2, Tuple{hgr1, Tuple{ho1, Tuple{+s3_2, Tuple{hsi2, at2}}}}}, er_f}}}}}}}}}}}}:
      +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
      +hdat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, U32.add(pc_call_outer, 3)), Me.Read(m1, 3, U32.add(pc_call_outer, 3)), Some{Te.from_nat.of6(vs_caller)}, Bl.same3.read(m1, m2, U32.add(pc_call_outer, 3), s3_2), hdat1)
      +hb_tr2 = Bl.block.same3(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), Cd.Out.count(q0), Te.Put.return(q0))), n, m1, m2, U32.add(pc_call, 4), kc_tr, s3_2, hb_tr1)
      out.chain_fix.ret_check(Nt.Test.run(Nt.Test.none{}, w_out, w_out),
        b1, b_cal, b_d, bound, p, n, top, bank_caller, pc_call_outer, body, body_f, d_ins, q0,
        vs, vs_args, vs_caller, rest_cs, bank, ws, ws2, gs_r, gs_r2, pg, pg2, w_out, fs,
        pc_call, kc_tr, c, k1, k2, m, m1, m2, gs, gs2, oks1, xs, qs, most,
        {==}, hle, Li.le.sum(k1, b1, k2, b_cal, hk1, hk2), s3_12, s3_2, hgr1, ho1,
        hvs_top, hvs2_top, hsp, hbool, hu, hdat2, hsi2, hb_tr2, at2, erun, er_f,
        k3 => m3 => pc3 => kc3 => s3_3 => hsi3 => hb3 => at3 => cont_d(w_out)(ws2)(gs_r2)(pg2)(k2)(k3)(m2)(m3)(pc3)(kc3)(gs2)(s3_2)(s3_3)(hsi3)(hb3)(at3))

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
    {Te.run.of2(nf, body, vs, ws, gs_r, pg, most, oks, fs) ==
     Te.run.of2(nf, body2, vs2, ws2, gs_r2, pg2, most, oks, fs) : Nt.Res},
  st: Is.Step5(b1, n, top, ws2, gs_r2, pg2, vs2, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, r, c, m, 4294967295, gs, xs, qs, most),
  go: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Bl.Block(Ex.Out.xs(r), n, m1, pc1, kc1) ->
    StateInv.Saved(n, top, ws2, gs_r2, pg2, most, vs2, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    Aw.At(Md.Steps(k1, c, most), m1, pc1,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(b2, nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body2, vs2, vs_caller, rest_cs, ws2, gs_r2, pg2, fs, Md.Steps(k1, c, most), m1, gs, xs, qs, most)) ->
  ExecOut(bound, nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, c, m, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hb1, (hsi1, at1)))))))) = st
  out.lift(b1, b2, bound, nf, nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call,
    body, body2, vs, vs2, vs_caller, rest_cs, ws, ws2, gs_r, gs_r2, pg, pg2, fs,
    c, k1, m, m1, gs, xs, qs, most, hle, hk1, s3_1,
    Li.le([nf, k1], [], Li.V{0n}, Li.P{Li.V{1n}, Li.V{0n}}, {==}),
    erun, go(k1)(m1)(pc1)(kc1)(s3_1)(hb1)(hsi1)(at1))

# Section 3: Per-Instruction Execution Helpers
# --------------------------------------------

def prog_env.top1(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers,
  henv: Ss.ProgEnv(c, ds, top, ps, ls, m)) -> Li.Le(1n, top):
  (_, (h8, _)) = henv
  Li.le([top], [Li.F{Li.C{8n}, Li.V{0n}}], Li.C{1n}, Li.V{0n}, (h8, {==}))

def prog_env.bools(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers,
  henv: Ss.ProgEnv(c, ds, top, ps, ls, m)) -> Ln.Bools(Ex.Nums.ls(Re.Nums.trie(ps, ls))):
  (_, (_, (_, (_, (_, ((_, (_, hb)), _)))))) = henv
  hb

def prog_env.inj(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers,
  henv: Ss.ProgEnv(c, ds, top, ps, ls, m)) -> Ln.Inj(Ex.Nums.ls(Re.Nums.trie(ps, ls))):
  (_, (_, (_, (_, (_, ((_, (hi, _)), _)))))) = henv
  hi

def hd_sp.to_hsp(+d: Nat, +sp0: Nat, h: Li.Le(Nat.add(d, 1n+sp0), 15n)) -> Li.Le(2n+sp0, 16n):
  Li.le([d, sp0], [Li.F{Li.p.P(), Li.C{15n}}], Li.P{Li.C{2n}, Li.V{1n}}, Li.C{16n}, (h, {==}))

def to_hsp.of2(d: Nat, rest_cs: List<&2, Fr.Saved>, hd_sp: le.of2(d, rest_cs)) -> Li.Le(2n+( Fr.length.of2(rest_cs)), 16n):
  hd_sp.to_hsp(d, Fr.length.of2(rest_cs), hd_sp)


def bool.not_eq.false(+b: Nat, h: K.Yes(Bool.not(Nat.is_eq(b, 1n)))) -> K.No(Nat.is_eq(b, 1n)):
  {\{False: _ => {==}; \{True: hf => K.ff(K.No(True{}), hf); \{}}} : @b2: Bool -> @h2: K.Yes(Bool.not(b2)) -> K.No(b2)}(Nat.is_eq(b, 1n), h)

def snoc.valid_le(+vs: List<&2, Nt.Wd>, +w: Nt.Wd, +top: Nat, h: Li.Le(1n+List.length(&2, Nt.Wd, vs), top)) ->
  Li.Le(Te.length.of3(vs, w), top):
  %Equal.sym(Nat, Te.length.of3(vs, w), 1n+List.length(&2, Nt.Wd, vs), Ct.snoc.len(vs, w)) : Li.Le(_, top)
  h

def dat.same3(+m: Mm.Buffers, +m1: Mm.Buffers, +pc_call: U32, +vs_caller: List<&2, Nt.Wd>,
  +s3: Bl.Same3(m, m1), hdat: F.At(m, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller))) ->
  F.At(m1, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)):
  %hdat : {Me.Read(m1, 3, U32.add(pc_call, 3)) == _ : Maybe<&2, U32>}
  Bl.same3.read(m, m1, U32.add(pc_call, 3), s3)

def top.of_test(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +t: Nat, +h0: Cd.Out, +m0: Cd.Out, +top: Nat,
  ht: Li.Le(Ex.Out.top(Cd.Exp.need(x, True{}, t,
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t),
      Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Te.ref.ok2(y, x, t)), Cd.Out.count(h0), Cd.Out.count(m0), h0)))), top)) ->
  Li.Le(Ex.Out.top(h0), top):
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +st = Te4.put.steps(o, x, t, y, ok2, u, h0, m0)
  +t1 = Cd.Exp.need(y, ok2, u, st)
  +h1 = K.le.trans(Ex.Out.top(t1), Ex.Out.top(Cd.Exp.need(x, True{}, t, t1)), top,
    Is.out.top.need.ge(x, True{}, t, t1), ht)
  +h2 = K.le.trans(Ex.Out.top(st), Ex.Out.top(t1), top, Is.out.top.need.ge(y, ok2, u, st), h1)
  %Ex.out.top.steps(Te4.steps.ref(o, x, t, y, ok2, u), Cd.Out.count(h0), Cd.Out.count(m0), h0) : Li.Le(_, top)
  h2

def ins.run.let(nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.let{e, d}, ls, s, fs) == Nt.Res.word(Nt.State.exp(s, e, ls), w => Te.run.snoc(nf, d, ls, w, s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.if(nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Nt.Res.if(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(nf, h, ls, s, fs), u => Nt.Ins.run(nf, m, ls, s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.cell(nf: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.cell{t, es, d}, ls, s, fs) == Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Te.run.snoc(nf, d, ls, w, s2, fs))) : Nt.Res}:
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
  {Nt.Ins.run(nf, Nt.Ins.grow{e, d}, ls, s, fs) == Nt.Res.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Te.run.snoc(nf, d, ls, w, s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_get(nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.flat_get{e, d}, ls, s, fs) == Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Te.run.snoc(nf, d, ls, w, s, fs)) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_set(nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.flat_set{a, e, d}, ls, s, fs) == Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Te2.of.set(s, a, ls, w), s2 => Nt.Ins.run(nf, d, ls, s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.flat_grow(nf: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.flat_grow{e, d}, ls, s, fs) == Nt.Res.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Te.run.snoc(nf, d, ls, w, s2, fs))) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def ins.run.ret(nf: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  {Nt.Ins.run(nf, Nt.Ins.ret{e}, ls, s, fs) == Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}) : Nt.Res}:
  match nf:
    case 0n: {==}
    case 1n+_: {==}

def res.num.split(m: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res) ->
  Either<&2, &2, Sigma<&2, &2, Nat, k => {m == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}>, {Nt.Res.num(m, f) == Nt.Res.wrong{} : Nt.Res}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}: {\{Inl: \{Tuple: k4 => ew => Inl{(k4, (%ew : {Some{w} == Some{_} : Maybe<&2, Nt.Wd>}; {==}))}; \{}}; \{Inr: er => Inr{er}; \{}}} : @h2: Either<&2, &2, Sigma<&2, &2, Nat, k5 => {w == Nt.Wd.num{k5} : Nt.Wd}>, {Nt.Res.num(Some{w}, f) == Nt.Res.wrong{} : Nt.Res}> -> Either<&2, &2, Sigma<&2, &2, Nat, k5 => {Some{w} == Some{Nt.Wd.num{k5}} : Maybe<&2, Nt.Wd>}>, {Nt.Res.num(Some{w}, f) == Nt.Res.wrong{} : Nt.Res}>}({\{Nt.Wd.num: k2 => Inl{(k2, {==})}; \{Nt.Wd.ptr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.ctor: _ => Inr{{==}}; \{Nt.Wd.odd: _ => Inr{{==}}; \{Nt.Wd.lab: _ => Inr{{==}}; \{Nt.Wd.rfl: Inr{{==}}; \{Nt.Wd.opq: Inr{{==}}; \{Nt.Wd.nil: Inr{{==}}; \{Nt.Wd.nat: _ => Inr{{==}}; \{Nt.Wd.word: _ => _ => Inr{{==}}; \{Nt.Wd.u32: _ => Inr{{==}}; \{Nt.Wd.fun: _ => Inr{{==}}; \{Nt.Wd.exp: _ => Inr{{==}}; \{Nt.Wd.none: Inr{{==}}; \{Nt.Wd.hdr: _ => _ => Inr{{==}}; \{Nt.Wd.fwd: _ => Inr{{==}}; \{Nt.Wd.adr: _ => Inr{{==}}; \{Nt.Wd.arr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.flat: _ => _ => Inr{{==}}; \{Nt.Wd.slot: _ => _ => Inr{{==}}; \{Nt.Wd.raw: _ => Inr{{==}}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> Either<&2, &2, Sigma<&2, &2, Nat, k3 => {w2 == Nt.Wd.num{k3} : Nt.Wd}>, {Nt.Res.num(Some{w2}, f) == Nt.Res.wrong{} : Nt.Res}>}(w))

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

def res.byte.split(m: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res) ->
  Either<&2, &2, Sigma<&2, &2, Word(8n), b => {m == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}>, {Nt.Res.byte(m, f) == Nt.Res.wrong{} : Nt.Res}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}: {\{Inl: \{Tuple: b2 => ew => Inl{(b2, (%ew : {Some{w} == Some{_} : Maybe<&2, Nt.Wd>}; {==}))}; \{}}; \{Inr: er => Inr{er}; \{}}} : @h2: Either<&2, &2, Sigma<&2, &2, Word(8n), b3 => {w == Nt.Wd.word{8n, b3} : Nt.Wd}>, {Nt.Res.byte(Some{w}, f) == Nt.Res.wrong{} : Nt.Res}> -> Either<&2, &2, Sigma<&2, &2, Word(8n), b3 => {Some{w} == Some{Nt.Wd.word{8n, b3}} : Maybe<&2, Nt.Wd>}>, {Nt.Res.byte(Some{w}, f) == Nt.Res.wrong{} : Nt.Res}>}(res.byte.wd(w, f))

def flat.get.split(+fm: Nt.Wd, m: Maybe<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => {m == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.get(fm, m) == None{} : Maybe<&2, Nt.Wd>}>:
  match m:
    case None{}: Inr{{==}}
    case Some{+w}: {\{Inl: \{Tuple: a04 => ew => Inl{(a04, (%ew : {Some{w} == Some{_} : Maybe<&2, Nt.Wd>}; {==}))}; \{}}; \{Inr: er => Inr{er}; \{}}} : @h2: Either<&2, &2, Sigma<&2, &2, Nat, a05 => {w == Nt.Wd.adr{a05} : Nt.Wd}>, {Nt.Flat.get(fm, Some{w}) == None{} : Maybe<&2, Nt.Wd>}> -> Either<&2, &2, Sigma<&2, &2, Nat, a05 => {Some{w} == Some{Nt.Wd.adr{a05}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.get(fm, Some{w}) == None{} : Maybe<&2, Nt.Wd>}>}({\{Nt.Wd.adr: a02 => Inl{(a02, {==})}; \{Nt.Wd.ptr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.ctor: _ => Inr{{==}}; \{Nt.Wd.odd: _ => Inr{{==}}; \{Nt.Wd.lab: _ => Inr{{==}}; \{Nt.Wd.rfl: Inr{{==}}; \{Nt.Wd.opq: Inr{{==}}; \{Nt.Wd.nil: Inr{{==}}; \{Nt.Wd.nat: _ => Inr{{==}}; \{Nt.Wd.word: _ => _ => Inr{{==}}; \{Nt.Wd.u32: _ => Inr{{==}}; \{Nt.Wd.fun: _ => Inr{{==}}; \{Nt.Wd.exp: _ => Inr{{==}}; \{Nt.Wd.none: Inr{{==}}; \{Nt.Wd.hdr: _ => _ => Inr{{==}}; \{Nt.Wd.fwd: _ => Inr{{==}}; \{Nt.Wd.num: _ => Inr{{==}}; \{Nt.Wd.arr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.flat: _ => _ => Inr{{==}}; \{Nt.Wd.slot: _ => _ => Inr{{==}}; \{Nt.Wd.raw: _ => Inr{{==}}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> Either<&2, &2, Sigma<&2, &2, Nat, a03 => {w2 == Nt.Wd.adr{a03} : Nt.Wd}>, {Nt.Flat.get(fm, Some{w2}) == None{} : Maybe<&2, Nt.Wd>}>}(w))

def wd.place.split(ma: Maybe<&2, Nt.Wd>, +mx: Maybe<&2, Nt.Wd>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, a0 => Sigma<&2, &2, Nat, off => K.P2({ma == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}, {mx == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Nt.Wd.place(ma, mx) == None{} : Maybe<&2, Nt.Place>}>:
  match ma:
    case None{}: Inr{{==}}
    case Some{+wa}: {\{Inr: er => Inr{er}; \{Inl: \{Tuple: +a04 => +ewa => {\{Inl: \{Tuple: off7 => emx => Inl{(a04, (off7, (Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, z2 => Some{z2}, wa, Nt.Wd.adr{a04}, ewa), emx)))}; \{}}; \{Inr: er3 => Inr{Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Some{wa}, mx), Nt.Wd.place(Some{Nt.Wd.adr{a04}}, mx), None{}, (%ewa : {Nt.Wd.place(Some{wa}, mx) == Nt.Wd.place(Some{_}, mx) : Maybe<&2, Nt.Place>}; {==}), er3)}; \{}}} : @hx2: Either<&2, &2, Sigma<&2, &2, Nat, off8 => {mx == Some{Nt.Wd.num{off8}} : Maybe<&2, Nt.Wd>}>, {Nt.Wd.place(Some{Nt.Wd.adr{a04}}, mx) == None{} : Maybe<&2, Nt.Place>}> -> Either<&2, &2, Sigma<&2, &2, Nat, a1 => Sigma<&2, &2, Nat, off8 => K.P2({Some{wa} == Some{Nt.Wd.adr{a1}} : Maybe<&2, Nt.Wd>}, {mx == Some{Nt.Wd.num{off8}} : Maybe<&2, Nt.Wd>})>>, {Nt.Wd.place(Some{wa}, mx) == None{} : Maybe<&2, Nt.Place>}>}(By.maybe(Nt.Wd, mx, mx2 => Either<&2, &2, Sigma<&2, &2, Nat, off2 => {mx2 == Some{Nt.Wd.num{off2}} : Maybe<&2, Nt.Wd>}>, {Nt.Wd.place(Some{Nt.Wd.adr{a04}}, mx2) == None{} : Maybe<&2, Nt.Place>}>, Inr{{==}}, +w => {\{Inl: \{Tuple: off5 => ew => Inl{(off5, (%ew : {Some{w} == Some{_} : Maybe<&2, Nt.Wd>}; {==}))}; \{}}; \{Inr: er2 => Inr{er2}; \{}}} : @h2: Either<&2, &2, Sigma<&2, &2, Nat, off6 => {w == Nt.Wd.num{off6} : Nt.Wd}>, {Nt.Wd.place(Some{Nt.Wd.adr{a04}}, Some{w}) == None{} : Maybe<&2, Nt.Place>}> -> Either<&2, &2, Sigma<&2, &2, Nat, off6 => {Some{w} == Some{Nt.Wd.num{off6}} : Maybe<&2, Nt.Wd>}>, {Nt.Wd.place(Some{Nt.Wd.adr{a04}}, Some{w}) == None{} : Maybe<&2, Nt.Place>}>}({\{Nt.Wd.num: off3 => Inl{(off3, {==})}; \{Nt.Wd.ptr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.ctor: _ => Inr{{==}}; \{Nt.Wd.odd: _ => Inr{{==}}; \{Nt.Wd.lab: _ => Inr{{==}}; \{Nt.Wd.rfl: Inr{{==}}; \{Nt.Wd.opq: Inr{{==}}; \{Nt.Wd.nil: Inr{{==}}; \{Nt.Wd.nat: _ => Inr{{==}}; \{Nt.Wd.word: _ => _ => Inr{{==}}; \{Nt.Wd.u32: _ => Inr{{==}}; \{Nt.Wd.fun: _ => Inr{{==}}; \{Nt.Wd.exp: _ => Inr{{==}}; \{Nt.Wd.none: Inr{{==}}; \{Nt.Wd.hdr: _ => _ => Inr{{==}}; \{Nt.Wd.fwd: _ => Inr{{==}}; \{Nt.Wd.adr: _ => Inr{{==}}; \{Nt.Wd.arr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.flat: _ => _ => Inr{{==}}; \{Nt.Wd.slot: _ => _ => Inr{{==}}; \{Nt.Wd.raw: _ => Inr{{==}}; \{}}}}}}}}}}}}}}}}}}}}}} : @w22: Nt.Wd -> Either<&2, &2, Sigma<&2, &2, Nat, off4 => {w22 == Nt.Wd.num{off4} : Nt.Wd}>, {Nt.Wd.place(Some{Nt.Wd.adr{a04}}, Some{w22}) == None{} : Maybe<&2, Nt.Place>}>}(w)))); \{}}; \{}}} : @ha2: Either<&2, &2, Sigma<&2, &2, Nat, a05 => {wa == Nt.Wd.adr{a05} : Nt.Wd}>, {Nt.Wd.place(Some{wa}, mx) == None{} : Maybe<&2, Nt.Place>}> -> Either<&2, &2, Sigma<&2, &2, Nat, a05 => Sigma<&2, &2, Nat, off10 => K.P2({Some{wa} == Some{Nt.Wd.adr{a05}} : Maybe<&2, Nt.Wd>}, {mx == Some{Nt.Wd.num{off10}} : Maybe<&2, Nt.Wd>})>>, {Nt.Wd.place(Some{wa}, mx) == None{} : Maybe<&2, Nt.Place>}>}({\{Nt.Wd.adr: a02 => Inl{(a02, {==})}; \{Nt.Wd.ptr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.ctor: _ => Inr{{==}}; \{Nt.Wd.odd: _ => Inr{{==}}; \{Nt.Wd.lab: _ => Inr{{==}}; \{Nt.Wd.rfl: Inr{{==}}; \{Nt.Wd.opq: Inr{{==}}; \{Nt.Wd.nil: Inr{{==}}; \{Nt.Wd.nat: _ => Inr{{==}}; \{Nt.Wd.word: _ => _ => Inr{{==}}; \{Nt.Wd.u32: _ => Inr{{==}}; \{Nt.Wd.fun: _ => Inr{{==}}; \{Nt.Wd.exp: _ => Inr{{==}}; \{Nt.Wd.none: Inr{{==}}; \{Nt.Wd.hdr: _ => _ => Inr{{==}}; \{Nt.Wd.fwd: _ => Inr{{==}}; \{Nt.Wd.num: _ => Inr{{==}}; \{Nt.Wd.arr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.flat: _ => _ => Inr{{==}}; \{Nt.Wd.slot: _ => _ => Inr{{==}}; \{Nt.Wd.raw: _ => Inr{{==}}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> Either<&2, &2, Sigma<&2, &2, Nat, a03 => {w2 == Nt.Wd.adr{a03} : Nt.Wd}>, {Nt.Wd.place(Some{w2}, mx) == None{} : Maybe<&2, Nt.Place>}>}(wa))

def state.cell.gs.split.of(+w: Nt.Wd, +ws: List<&2, Nt.Wd>, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +ct: Nt.Cell, +vals: List<&2, Nt.Wd>,
  h: Either<&2, &2, Sigma<&2, &2, Nat, h => {w == Nt.Wd.adr{h} : Nt.Wd}>,
    {Nt.State.cell(Nt.State{ws, Con{w, gs_rest}, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>) ->
  Either<&2, &2, Sigma<&2, &2, Nat, h => Sigma<&2, &2, List<&2, Nt.Wd>, gr => {Con{w, gs_rest} == Con{Nt.Wd.adr{h}, gr} : List<&2, Nt.Wd>}>>,
    {Nt.State.cell(Nt.State{ws, Con{w, gs_rest}, pg, max, oks}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>:
  match h:
    case Inl{Tuple{+h0, ew}}: Inl{(h0, (gs_rest, (%ew : {Con{w, gs_rest} == Con{_, gs_rest} : List<&2, Nt.Wd>}; {==})))}
    case Inr{er}: Inr{er}

# 3.1 exec.let
def exec.let.of(me: Maybe<&2, Nt.Wd>, +nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eme: {Nt.Exp.run(e, vs, ws, gs_r, pg) == me : Maybe<&2, Nt.Wd>},
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: Yes.is_valid(e, vs),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), code.of2(d_ins, vs, r))), top),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), code.of2(d_ins, vs, r))), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), code.of2(d_ins, vs, r))), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Te.length.of3(vs, w), top) ->
    le.top(d_ins, vs, w, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, w, r), n) ->
    Bl.Block(xs.code(d_ins, vs, w, r), n, m1, pc1, kc1) ->
    StateInv.snoc(n, top, ws, gs_r, pg, most, vs, w, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.let{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.let{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match me eme:
    case None{} enone:
      +t1 = Te.of2.of2(ws, gs_r, pg, most)
      out.wrong(InsBound(nf, Nt.Ins.let{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.let{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%enone : {Nt.Ins.run(nf, Nt.Ins.let{e, d_ins}, vs, t1, fs) == Nt.Res.word(_, w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), t1, fs)) : Nt.Res}; ins.run.let(nf, e, d_ins, vs, t1, fs)))
    case Some{+w} +esome:
      +t5: Nt.Ins = Nt.Ins.let{e, d_ins}
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      -t4 = Li.Le(Ex.Out.top(d0), Ex.top.put(e, t, d0))
      -t2 = Is.Step5(Ex.Exp.budget(e), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most)
      +ht = Ex.out.top.exp(e, t, t, d0)
      +hvs2 = snoc.valid_le(vs, w, top, K.le.trans(1n+t, Ex.top.put(e, t, d0), top, K.p2.fst(Li.Le(1n+t, Ex.top.put(e, t, d0)), t4, ht), htop_o))
      +htd = K.le.trans(Ex.Out.top(d0), Ex.top.put(e, t, d0), top, K.p2.snd(Li.Le(1n+t, Ex.top.put(e, t, d0)), t4, ht), htop_o)
      +st_p = Is.step.let(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, e, w, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, hvs_top, htop_o, hsp, hbool, hu, hve, esome, hiw, hsi, hb, at)
      +hiw_d = K.p2.fst(Is.InstrWordsOk.xs(d0, n), t2, st_p)
      +st = K.p2.snd(Is.InstrWordsOk.xs(d0, n), t2, st_p)
      +elen = Ct.snoc.len(vs, w)
      step5.to_out(Ex.Exp.budget(e), InsBound(nf, d_ins, fs), InsBound(nf, t5, fs), nf, n, top, bank_caller, pc_call,
        t5, d_ins, vs, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, ws, ws, gs_r, gs_r, pg, pg, fs, d0, cfg, m, gs, xs, qs, most,
        K.le.refl(InsBound(nf, t5, fs)),
        +oks =>
          (+t3 = Te.of3.of2(ws, gs_r, pg, most, oks); (%esome : {Nt.Ins.run(nf, t5, vs, t3, fs) == Nt.Res.word(_, w0 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w0), t3, fs)) : Nt.Res}; ins.run.let(nf, e, d_ins, vs, t3, fs))),
        st,
        k1 => +m1 => +pc1 => +kc1 => s3_1 => hb1 => hsi1 => at1 =>
          go_d(w)(k1)(m1)(pc1)(kc1)(s3_1)(hvs2)(%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); htd)(%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d)(%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m1, pc1, kc1); hb1)(hsi1)(at1))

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
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvo: K.Yes(Nt.Test.is_valid(o)),
  +hvx: Yes.is_valid(x, vs),
  +hvy: Yes.is_valid(y, vs),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.if{o, x, y, h_ins, m_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_h: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), code.of3(m_ins, vs, r))), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), code.of3(m_ins, vs, r))), n) ->
    Bl.Block(Ex.Out.xs(Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), code.of3(m_ins, vs, r))), n, m1, pc1, kc1) ->
    StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs, xs, qs) ->
    ExecOut(InsBound(nf, h_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, h_ins, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most),
  go_m: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(code.of3(m_ins, vs, r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(code.of3(m_ins, vs, r)), n) ->
    Bl.Block(Ex.Out.xs(code.of3(m_ins, vs, r)), n, m1, pc1, kc1) ->
    StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs, xs, qs) ->
    ExecOut(InsBound(nf, m_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, m_ins, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.if{o, x, y, h_ins, m_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.if{o, x, y, h_ins, m_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match mx my emx emy:
    case None{} _ ex _:
      +t1: Nt.Ins = Nt.Ins.if{o, x, y, h_ins, m_ins}
      out.wrong(InsBound(nf, t1, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t1, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%ex : {Nt.Ins.run(nf, t1, vs, Te.of2.of2(ws, gs_r, pg, most), fs) == Nt.Res.if(Nt.Exp.test.run(o, _, Nt.Exp.run(y, vs, ws, gs_r, pg)), u => run.of2(nf, h_ins, vs, ws, gs_r, pg, most, fs), u => run.of2(nf, m_ins, vs, ws, gs_r, pg, most, fs)) : Nt.Res}; ins.run.if(nf, o, x, y, h_ins, m_ins, vs, Te.of2.of2(ws, gs_r, pg, most), fs)))
    case Some{+xw} None{} ex ey:
      +t3: Nt.Ins = Nt.Ins.if{o, x, y, h_ins, m_ins}
      +et = Equal.trans(Maybe<&2, Bool>, Te.run.run(o, x, vs, ws, gs_r, pg, y), Nt.Exp.test.run(o, mx, my), my,
        (%ey : {Te.run.run(o, x, vs, ws, gs_r, pg, y) == Nt.Exp.test.run(o, mx, _) : Maybe<&2, Bool>}; Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), mx, ex)), {==})
      out.wrong(InsBound(nf, t3, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t3, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%et : {Nt.Ins.run(nf, t3, vs, Te.of2.of2(ws, gs_r, pg, most), fs) == Nt.Res.if(_, u => run.of2(nf, h_ins, vs, ws, gs_r, pg, most, fs), u => run.of2(nf, m_ins, vs, ws, gs_r, pg, most, fs)) : Nt.Res}; ins.run.if(nf, o, x, y, h_ins, m_ins, vs, Te.of2.of2(ws, gs_r, pg, most), fs)))
    case Some{+xw} Some{+yw} +ex +ey:
      -t11 = Nt.Exp.run(x, vs, ws, gs_r, pg)
      -t10 = Nt.Exp.run(y, vs, ws, gs_r, pg)
      +t9: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      -t8 = Nt.Exp.test.run(o, Some{xw}, Some{yw})
      -t5 = Te.run.run(o, x, vs, ws, gs_r, pg, y)
      +t4: Nt.Ins = Nt.Ins.if{o, x, y, h_ins, m_ins}
      -t7 = ExecOut(InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)
      {\{None: enone => (+ew = Equal.trans(Maybe<&2, Bool>, t5, t8, None{}, (%ey : {t5 == Nt.Exp.test.run(o, Some{xw}, _) : Maybe<&2, Bool>}; Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z3 => Nt.Exp.test.run(o, z3, t10), t11, Some{xw}, ex)), enone); out.wrong(InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, (%ew : {Nt.Ins.run(nf, t4, vs, Te.of2.of2(ws, gs_r, pg, most), fs) == Nt.Res.if(_, u3 => run.of2(nf, h_ins, vs, ws, gs_r, pg, most, fs), u3 => run.of2(nf, m_ins, vs, ws, gs_r, pg, most, fs)) : Nt.Res}; ins.run.if(nf, o, x, y, h_ins, m_ins, vs, Te.of2.of2(ws, gs_r, pg, most), fs)))); \{Some: +res => +eres => (+t = List.length(&2, Nt.Wd, vs); +m0 = Cd.Ins.code(m_ins, t, r); +h0 = Cd.Ins.code(h_ins, t, m0); -t6 = Is.Step5(Ex.add.budget(x, y), n, top, ws, gs_r, pg, vs, Con{t9, rest_cs}, bank, Bool.pick(Cd.Out, res, h0, m0), cfg, m, 4294967295, gs, xs, qs, most); +ht_h0 = top.of_test(o, x, y, t, h0, m0, top, htop_o); +st_p = Is.step.test(o, x, y, h0, m0, xw, yw, res, n, top, ws, gs_r, pg, vs, Con{t9, rest_cs}, bank, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, htop, hvs_top, htop_o, hsp, hbool, hu, hvo, hvx, hvy, ex, ey, eres, hiw, hsi, Ex.peel.of(m0, Cd.Ins.code(h_ins, t, m0), Mk.ins_code(m0, h_ins, t, m0, Mk.refl(m0))), hb, at); +hiw_h0 = K.p2.fst(Is.InstrWordsOk.xs(h0, n), t6, st_p); +st = K.p2.snd(Is.InstrWordsOk.xs(h0, n), t6, st_p); {\{True: et2 => st0 => (+t2 = List.length(&2, Nt.Wd, vs); +bt = Ex.add.budget(x, y); +m02 = Cd.Ins.code(m_ins, t2, r); +h02 = Cd.Ins.code(h_ins, t2, m02); +et_st : {t5 == Some{True{}} : Maybe<&2, Bool>} = Equal.trans(Maybe<&2, Bool>, t5, t8, Some{True{}}, (%ey : {t5 == Nt.Exp.test.run(o, Some{xw}, _) : Maybe<&2, Bool>}; Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z2 => Nt.Exp.test.run(o, z2, t10), t11, Some{xw}, ex)), et2); step5.to_out(bt, InsBound(nf, h_ins, fs), InsBound(nf, t4, fs), nf, n, top, bank_caller, pc_call, t4, h_ins, vs, vs, vs_caller, rest_cs, bank, ws, ws, gs_r, gs_r, pg, pg, fs, h02, cfg, m, gs, xs, qs, most, Li.le.sum(bt, bt, InsBound(nf, h_ins, fs), Nat.max(InsBound(nf, h_ins, fs), InsBound(nf, m_ins, fs)), K.le.refl(bt), A.max.l(InsBound(nf, h_ins, fs), InsBound(nf, m_ins, fs))), +oks => (%et_st : {Nt.Ins.run(nf, t4, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs) == Nt.Res.if(_, u2 => Te.run.of2(nf, h_ins, vs, ws, gs_r, pg, most, oks, fs), u2 => Te.run.of2(nf, m_ins, vs, ws, gs_r, pg, most, oks, fs)) : Nt.Res}; ins.run.if(nf, o, x, y, h_ins, m_ins, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs)), st0, k12 => m12 => pc12 => kc12 => s3_1 => hb1 => hsi1 => at1 => go_h(k12)(m12)(pc12)(kc12)(s3_1)(ht_h0)(hiw_h0)(hb1)(hsi1)(at1))); \{False: ef => st0 => (+t2 = List.length(&2, Nt.Wd, vs); +bt = Ex.add.budget(x, y); +m02 = Cd.Ins.code(m_ins, t2, r); +h02 = Cd.Ins.code(h_ins, t2, m02); +ef_st : {t5 == Some{False{}} : Maybe<&2, Bool>} = Equal.trans(Maybe<&2, Bool>, t5, t8, Some{False{}}, (%ey : {t5 == Nt.Exp.test.run(o, Some{xw}, _) : Maybe<&2, Bool>}; Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z2 => Nt.Exp.test.run(o, z2, t10), t11, Some{xw}, ex)), ef); +ht_m0 = K.le.trans(Ex.Out.top(m02), Ex.Out.top(h02), top, Is.out.top.ins_code.ge(h_ins, t2, m02), ht_h0); +hiw_m0 = iwo.drop.of(m02, n, Cd.Ins.code(h_ins, t2, m02), Mk.ins_code(m02, h_ins, t2, m02, Mk.refl(m02)), hiw_h0); step5.to_out(bt, InsBound(nf, m_ins, fs), InsBound(nf, t4, fs), nf, n, top, bank_caller, pc_call, t4, m_ins, vs, vs, vs_caller, rest_cs, bank, ws, ws, gs_r, gs_r, pg, pg, fs, m02, cfg, m, gs, xs, qs, most, Li.le.sum(bt, bt, InsBound(nf, m_ins, fs), Nat.max(InsBound(nf, h_ins, fs), InsBound(nf, m_ins, fs)), K.le.refl(bt), A.max.r(InsBound(nf, h_ins, fs), InsBound(nf, m_ins, fs))), +oks => (%ef_st : {Nt.Ins.run(nf, t4, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs) == Nt.Res.if(_, u2 => Te.run.of2(nf, h_ins, vs, ws, gs_r, pg, most, oks, fs), u2 => Te.run.of2(nf, m_ins, vs, ws, gs_r, pg, most, oks, fs)) : Nt.Res}; ins.run.if(nf, o, x, y, h_ins, m_ins, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs)), st0, k12 => m12 => pc12 => kc12 => s3_1 => hb1 => hsi1 => at1 => go_m(k12)(m12)(pc12)(kc12)(s3_1)(ht_m0)(hiw_m0)(hb1)(hsi1)(at1))); \{}}} : @res2: Bool -> @+evt2: {Nt.Test.run(o, xw, yw) == Some{res2} : Maybe<&2, Bool>} -> @st2: Is.Step5(Ex.add.budget(x, y), n, top, ws, gs_r, pg, vs, Con{t9, rest_cs}, bank, Bool.pick(Cd.Out, res2, Cd.Ins.code(h_ins, List.length(&2, Nt.Wd, vs), code.of3(m_ins, vs, r)), code.of3(m_ins, vs, r)), cfg, m, 4294967295, gs, xs, qs, most) -> t7}(res, eres, st)); \{}}} : @mt2: Maybe<&2, Bool> -> @emt2: {Nt.Test.run(o, xw, yw) == mt2 : Maybe<&2, Bool>} -> t7}(Nt.Test.run(o, xw, yw), {==})

def exec.cell.of(mws: Maybe<&2, List<&2, Nt.Wd>>, +nf: Nat, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  emws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), code.of2(d_ins, vs, r))), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: Yes.all_valid(es, vs),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), code.of2(d_ins, vs, r))), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), code.of2(d_ins, vs, r))), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Te.length.of3(vs, w), top) ->
    le.top(d_ins, vs, w, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, w, r), n) ->
    Bl.Block(xs.code(d_ins, vs, w, r), n, m1, pc1, kc1) ->
    StateInv.snoc(n, top, ws2, gs_r2, pg, most, vs, w, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws2, gs_r2, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.cell{ct, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match mws emws:
    case None{} enone:
      +t1 = Te.of2.of2(ws, gs_r, pg, most)
      out.wrong(InsBound(nf, Nt.Ins.cell{ct, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.cell{ct, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%enone : {Nt.Ins.run(nf, Nt.Ins.cell{ct, es, d_ins}, vs, t1, fs) == Nt.Res.words(_, xs0 => Nt.Res.made(Nt.State.cell(t1, ct, xs0), w => s2 => Te.run.snoc(nf, d_ins, vs, w, s2, fs))) : Nt.Res}; ins.run.cell(nf, ct, es, d_ins, vs, t1, fs)))
    case Some{+vals} +evws:
      +t9 = Te.fits.of3(ct, vals)
      +t8: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      +t7 = Te.of2.of2(ws, gs_r, pg, most)
      +t2: Nt.Ins = Nt.Ins.cell{ct, es, d_ins}
      {\{Inl: \{Tuple: +h4 => (+t5 = Te.is_le.words(vals, h4, pg); \{Tuple: +gs_rest3 => +egs => (-t11 = Nt.Exp.runs(es, vs, ws, Con{Nt.Wd.adr{h4}, gs_rest3}, pg); (-t10 = Is.ExpsEval(es, vals, vs, ws, Con{Nt.Wd.adr{h4}, gs_rest3}, pg); (+t6 = Te.State.adr2(ws, h4, gs_rest3, pg, most); (%Equal.sym(List<&2, Nt.Wd>, gs_r, Con{Nt.Wd.adr{h4}, gs_rest3}, egs) : ExecOut(InsBound(nf, t2, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, _, pg, fs, cfg, m, gs, xs, qs, most); +evws0 : {t11 == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>} = (%egs : {Nt.Exp.runs(es, vs, ws, _, pg) == Some{vals} : Maybe<&2, List<&2, Nt.Wd>>}; evws); +hsi0 : Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h4}, gs_rest3}, pg, U32.to_nat(most), vs, Con{t8, rest_cs}, bank, m, most) = (%egs : Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, _, pg, U32.to_nat(most), vs, Con{t8, rest_cs}, bank, m, most); hsi); {\{False: ef => (+e0 = ins.run.cell(nf, ct, es, d_ins, vs, t6, fs); +e1 = Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z2 => Nt.Res.words(z2, xs02 => Nt.Res.made(Nt.State.cell(t6, ct, xs02), w22 => s22 => Te.run.snoc(nf, d_ins, vs, w22, s22, fs))), t11, Some{vals}, evws0); +e2 = Equal.cong(Bool, Nt.Res, b => Nt.Res.made(Nt.State.cell.if(b, ct, vals, h4, ws, gs_rest3, pg, U32.to_nat(most), Nil{}), w22 => s22 => Te.run.snoc(nf, d_ins, vs, w22, s22, fs)), Nat.is_lt(1n, h4) && t5 && t9, False{}, ef); out.wrong(InsBound(nf, t2, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, Con{Nt.Wd.adr{h4}, gs_rest3}, pg, fs, cfg, m, gs, xs, qs, most, (%e2 : {Nt.Ins.run(nf, t2, vs, t6, fs) == _ : Nt.Res}; %e1 : {Nt.Ins.run(nf, t2, vs, t6, fs) == _ : Nt.Res}; e0))); \{True: +et => (+t = List.length(&2, Nt.Wd, vs); +d0 = Cd.Ins.code(d_ins, 1n+t, r); +h12 = K.and.l(Nat.is_lt(1n, h4) && t5, t9, et); +hfits = K.and.r(Nat.is_lt(1n, h4) && t5, t9, et); +hgt1 = K.and.l(Nat.is_lt(1n, h4), t5, h12); +hlen = K.and.r(Nat.is_lt(1n, h4), t5, h12); +evp = Is.exps.runs.eval(es, vs, ws, Con{Nt.Wd.adr{h4}, gs_rest3}, pg, vals, evws0); +elen_v = K.p2.fst({List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat}, t10, evp); +hev = K.p2.snd({List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat}, t10, evp); +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Te4.k.Low8(es), Te.high.of2(ct)}, t, d0); +ht_gn = K.le.trans(Ex.Out.top(gnew), Ex.Out.top(Cd.Cell.put(ct, es, t, d0)), top, Ex.out.top.le.of(gnew, Cd.Cell.fields(ct, es, t, gnew), Mk.cell_fields(gnew, ct, es, t, gnew, Mk.refl(gnew))), htop_o); +gg = Is.out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Te4.k.Low8(es), Te.high.of2(ct)}, t, d0); +w_out : Nt.Wd = Te.ptr.is_data(ct, vals, h4); +ws22 = Nt.Mem.put(vals, ws, h4); +gs_r22 : List<&2, Nt.Wd> = Con{Nt.Wd.adr{Te.add.of2(vals, h4)}, gs_rest3}; -t4 = Is.Step5(Is.CellBudget(es), n, top, ws22, gs_r22, pg, Nt.Wds.snoc(vs, w_out), Con{t8, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most); +hvs2 = snoc.valid_le(vs, w_out, top, K.le.trans(1n+t, Ex.Out.top(gnew), top, Ex.fst.top(t, gnew, d0, gg), ht_gn)); +htd = K.le.trans(Ex.Out.top(d0), Ex.Out.top(gnew), top, Ex.snd.Le(t, gnew, d0, gg), ht_gn); +st_p = Is.step.cell(ct, es, vals, n, top, ws, h4, gs_rest3, pg, vs, Con{t8, rest_cs}, bank, d0, cfg, m, pc, kc, gs, xs, qs, most, t, hvs_top, htop_o, hsp, hbool, hu, hv, elen_v, hev, hgt1, hlen, hfits, hiw, hsi0, hb, at); +hiw_d = K.p2.fst(Is.InstrWordsOk.xs(d0, n), t4, st_p); +st = K.p2.snd(Is.InstrWordsOk.xs(d0, n), t4, st_p); +elen = Ct.snoc.len(vs, w_out); step5.to_out(Is.CellBudget(es), InsBound(nf, d_ins, fs), InsBound(nf, t2, fs), nf, n, top, bank_caller, pc_call, t2, d_ins, vs, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, bank, ws, ws22, Con{Nt.Wd.adr{h4}, gs_rest3}, gs_r22, pg, pg, fs, d0, cfg, m, gs, xs, qs, most, K.le.refl(InsBound(nf, t2, fs)), +oks => (+t3: Nt.State = Nt.State{ws, Con{Nt.Wd.adr{h4}, gs_rest3}, pg, U32.to_nat(most), oks}; (%et : {Nt.Ins.run(nf, t2, vs, t3, fs) == Nt.Res.made(Nt.State.cell.if(_, ct, vals, h4, ws, gs_rest3, pg, U32.to_nat(most), oks), w22 => s22 => Te.run.snoc(nf, d_ins, vs, w22, s22, fs)) : Nt.Res}; %evws0 : {Nt.Ins.run(nf, t2, vs, t3, fs) == Nt.Res.words(_, xs02 => Nt.Res.made(Nt.State.cell(t3, ct, xs02), w22 => s22 => Te.run.snoc(nf, d_ins, vs, w22, s22, fs))) : Nt.Res}; ins.run.cell(nf, ct, es, d_ins, vs, t3, fs))), st, k12 => +m12 => +pc12 => +kc12 => s3_1 => hb1 => hsi1 => at1 => go_d(w_out)(ws22)(gs_r22)(k12)(m12)(pc12)(kc12)(s3_1)(hvs2)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); htd)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m12, pc12, kc12); hb1)(hsi1)(at1))); \{}}} : @ok2: Bool -> @eok2: {Nat.is_lt(1n, h4) && t5 && t9 == ok2 : Bool} -> ExecOut(InsBound(nf, t2, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, Con{Nt.Wd.adr{h4}, gs_rest3}, pg, fs, cfg, m, gs, xs, qs, most)}(Nat.is_lt(1n, h4) && t5 && t9, {==}))))); \{}}); \{}}; \{Inr: er => out.wrong(InsBound(nf, t2, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, (%er : {Nt.Ins.run(nf, t2, vs, t7, fs) == Nt.Res.made(_, w4 => s23 => Te.run.snoc(nf, d_ins, vs, w4, s23, fs)) : Nt.Res}; %evws : {Nt.Ins.run(nf, t2, vs, t7, fs) == Nt.Res.words(_, xs03 => Nt.Res.made(Nt.State.cell(t7, ct, xs03), w4 => s23 => Te.run.snoc(nf, d_ins, vs, w4, s23, fs))) : Nt.Res}; ins.run.cell(nf, ct, es, d_ins, vs, t7, fs))); \{}}} : @sp2: Either<&2, &2, Sigma<&2, &2, Nat, h5 => Sigma<&2, &2, List<&2, Nt.Wd>, gs_rest4 => {gs_r == Con{Nt.Wd.adr{h5}, gs_rest4} : List<&2, Nt.Wd>}>>, {Nt.State.cell(t7, ct, vals) == Nt.Made.wrong{} : Nt.Made}> -> ExecOut(InsBound(nf, t2, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)}({\{Nil: Inr{{==}}; \{Con: +w3 => +gs_rest => state.cell.gs.split.of(w3, ws, gs_rest, pg, U32.to_nat(most), Nil{}, ct, vals, {\{Nt.Wd.adr: h2 => Inl{(h2, {==})}; \{Nt.Wd.ptr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.ctor: _ => Inr{{==}}; \{Nt.Wd.odd: _ => Inr{{==}}; \{Nt.Wd.lab: _ => Inr{{==}}; \{Nt.Wd.rfl: Inr{{==}}; \{Nt.Wd.opq: Inr{{==}}; \{Nt.Wd.nil: Inr{{==}}; \{Nt.Wd.nat: _ => Inr{{==}}; \{Nt.Wd.word: _ => _ => Inr{{==}}; \{Nt.Wd.u32: _ => Inr{{==}}; \{Nt.Wd.fun: _ => Inr{{==}}; \{Nt.Wd.exp: _ => Inr{{==}}; \{Nt.Wd.none: Inr{{==}}; \{Nt.Wd.hdr: _ => _ => Inr{{==}}; \{Nt.Wd.fwd: _ => Inr{{==}}; \{Nt.Wd.num: _ => Inr{{==}}; \{Nt.Wd.arr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.flat: _ => _ => Inr{{==}}; \{Nt.Wd.slot: _ => _ => Inr{{==}}; \{Nt.Wd.raw: _ => Inr{{==}}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> Either<&2, &2, Sigma<&2, &2, Nat, h3 => {w2 == Nt.Wd.adr{h3} : Nt.Wd}>, {Nt.State.cell(Nt.State{ws, Con{w2, gs_rest}, pg, U32.to_nat(most), Nil{}}, ct, vals) == Nt.Made.wrong{} : Nt.Made}>}(w3)); \{}}} : @gs_r3: List<&2, Nt.Wd> -> Either<&2, &2, Sigma<&2, &2, Nat, h => Sigma<&2, &2, List<&2, Nt.Wd>, gs_rest2 => {gs_r3 == Con{Nt.Wd.adr{h}, gs_rest2} : List<&2, Nt.Wd>}>>, {Nt.State.cell(Te.of2.of2(ws, gs_r3, pg, most), ct, vals) == Nt.Made.wrong{} : Nt.Made}>}(gs_r))

def exec.store.of(ma: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  ema: {Nt.Exp.run(a, vs, ws, gs_r, pg) == ma : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: Yes.is_valid(a, vs),
  +hve: Yes.is_valid(e, vs),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.store{a, i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(code.of3(d_ins, vs, r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(code.of3(d_ins, vs, r)), n) ->
    Bl.Block(Ex.Out.xs(code.of3(d_ins, vs, r)), n, m1, pc1, kc1) ->
    StateInv.Saved(n, top, ws2, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.store{a, i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match ma ema:
    case None{} enone:
      +t1 = Te.of2.of2(ws, gs_r, pg, most)
      out.wrong(InsBound(nf, Nt.Ins.store{a, i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.store{a, i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%enone : {Nt.Ins.run(nf, Nt.Ins.store{a, i, e, d_ins}, vs, t1, fs) == Nt.Res.adr(Nt.Wd.plus(_, i), b0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), w => Nt.Res.state(Nt.State.store(t1, b0, w), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))) : Nt.Res}; ins.run.store(nf, a, i, e, d_ins, vs, t1, fs)))
    case Some{+aw} +eva:
      -t16 = Nt.Wd.plus(Some{aw}, i)
      +t9 = Nt.Exp.run(e, vs, ws, gs_r, pg)
      +t7 = Te.of2.of2(ws, gs_r, pg, most)
      +t14 = ins.run.store(nf, a, i, e, d_ins, vs, t7, fs)
      +t6: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      -t5 = Nt.Wd.plus(Nt.Exp.run(a, vs, ws, gs_r, pg), i)
      +t4: Nt.Ins = Nt.Ins.store{a, i, e, d_ins}
      -t11 = Nt.Ins.run(nf, t4, vs, t7, fs)
      -t8 = ExecOut(InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)
      {\{None: enone3 => (+ep = Equal.trans(Maybe<&2, Nat>, t5, t16, None{}, (%eva : {t5 == Nt.Wd.plus(_, i) : Maybe<&2, Nat>}; {==}), enone3); out.wrong(InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, (%ep : {t11 == Nt.Res.adr(_, b04 => Nt.Res.word(t9, w4 => Nt.Res.state(Nt.State.store(t7, b04, w4), s24 => Nt.Ins.run(nf, d_ins, vs, s24, fs)))) : Nt.Res}; t14))); \{Some: +b => +eplus => (+t17 = Nt.Mem.has(b, pg); {\{None: enone2 => (+ep3 : {t5 == Some{b} : Maybe<&2, Nat>} = Equal.trans(Maybe<&2, Nat>, t5, t16, Some{b}, (%eva : {t5 == Nt.Wd.plus(_, i) : Maybe<&2, Nat>}; {==}), eplus); out.wrong(InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, (%enone2 : {t11 == Nt.Res.word(_, w3 => Nt.Res.state(Nt.State.store(t7, b, w3), s23 => Nt.Ins.run(nf, d_ins, vs, s23, fs))) : Nt.Res}; %ep3 : {t11 == Nt.Res.adr(_, b03 => Nt.Res.word(t9, w3 => Nt.Res.state(Nt.State.store(t7, b03, w3), s23 => Nt.Ins.run(nf, d_ins, vs, s23, fs)))) : Nt.Res}; t14))); \{Some: +ew => +eve => (+t19 = Nt.Wds.set(ws, b, ew); {\{False: ef => (+ep2 : {t5 == Some{b} : Maybe<&2, Nat>} = Equal.trans(Maybe<&2, Nat>, t5, t16, Some{b}, (%eva : {t5 == Nt.Wd.plus(_, i) : Maybe<&2, Nat>}; {==}), eplus); +e1 = Equal.cong(Maybe<&2, Nat>, Nt.Res, z2 => Nt.Res.adr(z2, b02 => Nt.Res.word(t9, w2 => Nt.Res.state(Nt.State.store(t7, b02, w2), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)))), t5, Some{b}, ep2); +e2 = Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z2 => Nt.Res.word(z2, w2 => Nt.Res.state(Nt.State.store(t7, b, w2), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs))), t9, Some{ew}, eve); +e3 = Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.store.if(k, b, ew, ws, gs_r, pg, U32.to_nat(most), Nil{}), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)), t17 && Bool.not(Nat.is_eq(b, 1n)), False{}, ef); out.wrong(InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, (%e3 : {t11 == _ : Nt.Res}; %e2 : {t11 == _ : Nt.Res}; %e1 : {t11 == _ : Nt.Res}; t14))); \{True: +et => (+ep2 : {t5 == Some{b} : Maybe<&2, Nat>} = Equal.trans(Maybe<&2, Nat>, t5, t16, Some{b}, (%eva : {t5 == Nt.Wd.plus(_, i) : Maybe<&2, Nat>}; {==}), eplus); +t = List.length(&2, Nt.Wd, vs); +d0 = Cd.Ins.code(d_ins, t, r); -t20 = Is.InstrWordsOk.xs(d0, n); -t12 = Is.Step5(Ex.add.budget2(a, e), n, top, t19, gs_r, pg, vs, Con{t6, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most); +hhas = K.and.l(t17, Bool.not(Nat.is_eq(b, 1n)), et); +hne1 = bool.not_eq.false(b, K.and.r(t17, Bool.not(Nat.is_eq(b, 1n)), et)); +u = Cd.Exp.next(a, False{}, t); +p1 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), i, d0); +t15 = Cd.Exp.need(e, True{}, u, p1); +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(t15), top, (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}) : Li.Le(_, Ex.Out.top(t15)); Is.out.top.need.ge(e, True{}, u, p1)), K.le.trans(Ex.Out.top(t15), Ex.Out.top(Cd.Ins.code(t4, t, r)), top, Is.out.top.need.ge(a, False{}, t, t15), htop_o)); +st_p = {(+two = U32.from_nat(Nat.double(top)); +t3 = List.length(&2, Nt.Wd, vs); +u = Cd.Exp.next(a, False{}, t3); +r2 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, t3), Cd.Exp.ref(e, True{}, u), i, d0); +r1 = Cd.Exp.need(e, True{}, u, r2); +sc = Is.need.ok.two(a, False{}, t3, e, True{}, u, Ma.Op.store{}, 0, Cd.Word32.k{U32.from_nat(i)}, d0, n, t, hbool, hva, hve, hiw); +hoka = K.p2.fst(Ex.ExpOk(Is.ScrubExp(a), n), Is.p2.ScrubExp(e, n, d0), sc); +sc1 = K.p2.snd(Ex.ExpOk(Is.ScrubExp(a), n), Is.p2.ScrubExp(e, n, d0), sc); +hoke = Is.fst.ExpOk(e, n, d0, sc1); +hiw_r = Is.snd.ExpOk(e, n, d0, sc1); (hiw_r, {\{Tuple: +k1 => \{Tuple: +m1 => \{Tuple: kc1 => \{Tuple: al => \{Tuple: ah => \{Tuple: hk1 => \{Tuple: s3_1 => \{Tuple: sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: +hi1 => \{Tuple: raw => \{Tuple: rma1 => \{Tuple: rba => \{Tuple: naa => \{Tuple: hlva => \{Tuple: htu => \{Tuple: +hut_a => \{Tuple: htr1 => \{Tuple: hb1 => at1 => (+two2 = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +u2 = Cd.Exp.next(a, False{}, t2); +r22 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, t2), Cd.Exp.ref(e, True{}, u2), i, d0); +r12 = Cd.Exp.need(e, True{}, u2, r22); +pc1 = Ex.JumpTarget.need(pc, a, t2, r12); +hsi1 = Is.state_inv.of_exp(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, vs, Con{t6, rest_cs}, bank, m, m1, most, sm1, hi1, hsi); Is.step.store.step2(n, top, ws, gs_r, pg, vs, Con{t6, rest_cs}, bank, a, i, e, aw, b, ew, al, ah, d0, cfg, k1, m, m1, pc1, 4294967295, gs, xs, qs, most, hk1, s3_1, htop, hvs_top, hsp, eplus, hhas, hne1, hut_a, raw, rma1, rba, naa, hlva, hsi1, Is.exp.need.of_code(e, True{}, u2, r22, n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t6, rest_cs}, bank, ew, Md.Steps(k1, cfg, most), m1, pc1, kc1, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Con{t6, rest_cs}, bank, m1, most, hsi1), htu, hut_a, htr1, hsp, hbool, hu, hve, hoke, eve, hi1, hb1, at1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @na2: Ex.NeedRes(a, False{}, List.length(&2, Nt.Wd, vs), Cd.Exp.need(e, True{}, Te.next.of3(a, vs), Cd.Put(Ma.Op.store{}, Te.ref.of3(a, vs), Cd.Exp.ref(e, True{}, Te.next.of3(a, vs)), i, d0)), n, top, U32.from_nat(Nat.double(top)), t7, vs, Con{t6, rest_cs}, bank, aw, Ex.Exp.budget(a), cfg, m, pc, 4294967295, gs, xs, qs, most) -> t12}(Is.exp.need.of_code(a, False{}, t3, r1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t6, rest_cs}, bank, aw, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t6, rest_cs}, bank, m, most, hsi), K.le.refl(t3), hvs_top, htop_o, hsp, hbool, hu, hva, hoka, eva, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t6, rest_cs}, bank, m, most, hsi), hb, at)))) : K.P2(t20, t12)}; +bt = Ex.add.budget2(a, e); -t13 = Is.Step5(bt, n, top, t19, gs_r, pg, vs, Con{t6, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most); +hiw_d = K.p2.fst(t20, t13, st_p); +st = K.p2.snd(t20, t13, st_p); step5.to_out(bt, InsBound(nf, d_ins, fs), InsBound(nf, t4, fs), nf, n, top, bank_caller, pc_call, t4, d_ins, vs, vs, vs_caller, rest_cs, bank, ws, t19, gs_r, gs_r, pg, pg, fs, d0, cfg, m, gs, xs, qs, most, K.le.refl(InsBound(nf, t4, fs)), +oks => (+t10 = Te.of3.of2(ws, gs_r, pg, most, oks); -t18 = Nt.Ins.run(nf, t4, vs, t10, fs); (%et : {t18 == Nt.Res.state(Nt.State.store.if(_, b, ew, ws, gs_r, pg, U32.to_nat(most), oks), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)) : Nt.Res}; %eve : {t18 == Nt.Res.word(_, w2 => Nt.Res.state(Nt.State.store(t10, b, w2), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs))) : Nt.Res}; %ep2 : {t18 == Nt.Res.adr(_, b02 => Nt.Res.word(t9, w2 => Nt.Res.state(Nt.State.store(t10, b02, w2), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)))) : Nt.Res}; ins.run.store(nf, a, i, e, d_ins, vs, t10, fs))), st, k12 => m12 => pc12 => kc12 => s3_1 => hb1 => hsi1 => at1 => go_d(t19)(k12)(m12)(pc12)(kc12)(s3_1)(ht_d0)(hiw_d)(hb1)(hsi1)(at1))); \{}}} : @ok2: Bool -> @eok2: {t17 && Bool.not(Nat.is_eq(b, 1n)) == ok2 : Bool} -> t8}(t17 && Bool.not(Nat.is_eq(b, 1n)), {==})); \{}}} : @me2: Maybe<&2, Nt.Wd> -> @eme2: {t9 == me2 : Maybe<&2, Nt.Wd>} -> t8}(t9, {==})); \{}}} : @mp2: Maybe<&2, Nat> -> @emp2: {t16 == mp2 : Maybe<&2, Nat>} -> t8}(Nt.Wd.plus(ma, i), {==})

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
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: Yes.is_valid(e, vs),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.set{i, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_d: @+gs_r2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(code.of3(d_ins, vs, r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(code.of3(d_ins, vs, r)), n) ->
    Bl.Block(Ex.Out.xs(code.of3(d_ins, vs, r)), n, m1, pc1, kc1) ->
    StateInv.Saved(n, top, ws, gs_r2, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws, gs_r2, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.set{i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.set{i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match me eme:
    case None{} enone:
      out.wrong(InsBound(nf, Nt.Ins.set{i, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.set{i, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%enone : {Nt.Ins.run(nf, Nt.Ins.set{i, e, d_ins}, vs, Te.of2.of2(ws, gs_r, pg, most), fs) == Nt.Res.word(_, w => Nt.Ins.run(nf, d_ins, vs, Nt.State{ws, Nt.Wds.set(gs_r, i, w), pg, U32.to_nat(most), Nil{}}, fs)) : Nt.Res}; ins.run.set(nf, i, e, d_ins, vs, Te.of2.of2(ws, gs_r, pg, most), fs)))
    case Some{+w} +esome:
      +t5 = Nt.Wds.set(gs_r, i, w)
      +t4: Nt.Ins = Nt.Ins.set{i, e, d_ins}
      +t1: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, t, r)
      -t6 = Is.InstrWordsOk.xs(d0, n)
      +p1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, t), d0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(Cd.Ins.code(t4, t, r)), top,
        (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}) : Li.Le(_, Ex.Out.top(Cd.Exp.need(e, True{}, t, p1))); Is.out.top.need.ge(e, True{}, t, p1)), htop_o)
      +st_p = {(+two = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +r1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, t2), d0); +sc = Is.need.ok.one(e, True{}, t2, Ma.Op.set{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}, d0, n, t, hbool, hve, hiw); +hoke = Is.fst.ExpOk(e, n, d0, sc); +hiw_r = Is.snd.ExpOk(e, n, d0, sc); (hiw_r, Is.step.set.of(n, top, ws, gs_r, pg, vs, Con{t1, rest_cs}, bank, i, e, w, d0, cfg, m, pc, 4294967295, gs, xs, qs, most, hi8, htop, hvs_top, hsp, hsi, Is.exp.need.of_code(e, True{}, t2, r1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, w, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m, most, hsi), K.le.refl(t2), hvs_top, htop_o, hsp, hbool, hu, hve, hoke, esome, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m, most, hsi), hb, at)))) : K.P2(t6, Is.Step5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, t5, pg, vs, Con{t1, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most))}
      +bt = Nat.add(Ex.Exp.budget(e), 2n)
      -t3 = Is.Step5(bt, n, top, ws, t5, pg, vs, Con{t1, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most)
      +hiw_d = K.p2.fst(t6, t3, st_p)
      +st = K.p2.snd(t6, t3, st_p)
      step5.to_out(bt, InsBound(nf, d_ins, fs), InsBound(nf, t4, fs), nf, n, top, bank_caller, pc_call,
        t4, d_ins, vs, vs, vs_caller, rest_cs, bank, ws, ws, gs_r, t5, pg, pg, fs, d0, cfg, m, gs, xs, qs, most,
        K.le.refl(InsBound(nf, t4, fs)),
        +oks =>
          (%esome : {Nt.Ins.run(nf, t4, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs) == Nt.Res.word(_, w0 => Nt.Ins.run(nf, d_ins, vs, Nt.State{ws, Nt.Wds.set(gs_r, i, w0), pg, U32.to_nat(most), oks}, fs)) : Nt.Res}; ins.run.set(nf, i, e, d_ins, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs)),
        st, k1 => m1 => pc1 => kc1 => s3_1 => hb1 => hsi1 => at1 => go_d(t5)(k1)(m1)(pc1)(kc1)(s3_1)(ht_d0)(hiw_d)(hb1)(hsi1)(at1))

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
  +hva: K.Yes(Nt.Exp.is_valid(a, List.length(&2, Nt.Wd, vs))),
  +hvx: K.Yes(Nt.Exp.is_valid(x, List.length(&2, Nt.Wd, vs))),
  +hve: K.Yes(Nt.Exp.is_valid(e, List.length(&2, Nt.Wd, vs))),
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
    case Nt.Place{+b, +j} Inl{Tuple{+byte, +eve}} +epl0:
      {\{None: enone => (+ep3 : {Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)) == Some{Nt.Place{b, j}} : Maybe<&2, Nt.Place>} = Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)}, Some{Nt.Place{b, j}}, (%evx : {Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)) == Nt.Wd.place(Some{Nt.Wd.adr{a0}}, _) : Maybe<&2, Nt.Place>}; Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z3 => Nt.Wd.place(z3, Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eva)), (%epl0 : {Some{Nt.Place.of(off, a0)} == Some{_} : Maybe<&2, Nt.Place>}; {==})); out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, (%enone : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == Nt.Res.state(Nt.State.put.of(_, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b), s23 => Nt.Ins.run(nf, d_ins, vs, s23, fs)) : Nt.Res}; %eve : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == Nt.Res.byte(_, by3 => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, by3), s23 => Nt.Ins.run(nf, d_ins, vs, s23, fs))) : Nt.Res}; %ep3 : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == Nt.Res.place(_, p03 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by3 => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p03, by3), s23 => Nt.Ins.run(nf, d_ins, vs, s23, fs)))) : Nt.Res}; ins.run.put(nf, a, x, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)))); \{Some: +w_new => +eraw => {\{False: ef => (+ep2 : {Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)) == Some{Nt.Place{b, j}} : Maybe<&2, Nt.Place>} = Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)}, Some{Nt.Place{b, j}}, (%evx : {Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)) == Nt.Wd.place(Some{Nt.Wd.adr{a0}}, _) : Maybe<&2, Nt.Place>}; Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z2 => Nt.Wd.place(z2, Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eva)), (%epl0 : {Some{Nt.Place.of(off, a0)} == Some{_} : Maybe<&2, Nt.Place>}; {==})); +e1 = Equal.cong(Maybe<&2, Nt.Place>, Nt.Res, z2 => Nt.Res.place(z2, p02 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by2 => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p02, by2), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)))), Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place{b, j}}, ep2); +e2 = Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z2 => Nt.Res.byte(z2, by2 => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Place{b, j}, by2), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs))), Nt.Exp.run(e, vs, ws, gs_r, pg), Some{Nt.Wd.word{8n, byte}}, eve); +e3 = Equal.cong(Maybe<&2, Nt.Wd>, Nt.Res, z2 => Nt.Res.state(Nt.State.put.of(z2, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, b), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)), Nt.Raw.put(j, Nt.Mem.get(ws, b), byte), Some{w_new}, eraw); +e4 = Equal.cong(Bool, Nt.Res, k => Nt.Res.state(Nt.State.store.if(k, b, w_new, ws, gs_r, pg, U32.to_nat(most), Nil{}), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)), Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)), False{}, ef); out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, (%e4 : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == _ : Nt.Res}; %e3 : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == _ : Nt.Res}; %e2 : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == _ : Nt.Res}; %e1 : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == _ : Nt.Res}; ins.run.put(nf, a, x, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)))); \{True: +et => (+ep2 : {Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)) == Some{Nt.Place{b, j}} : Maybe<&2, Nt.Place>} = Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)}, Some{Nt.Place{b, j}}, (%evx : {Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)) == Nt.Wd.place(Some{Nt.Wd.adr{a0}}, _) : Maybe<&2, Nt.Place>}; Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z2 => Nt.Wd.place(z2, Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eva)), (%epl0 : {Some{Nt.Place.of(off, a0)} == Some{_} : Maybe<&2, Nt.Place>}; {==})); +t = List.length(&2, Nt.Wd, vs); +d0 = Cd.Ins.code(d_ins, t, r); +hhas = K.and.l(Nt.Mem.has(b, pg), Bool.not(Nat.is_eq(b, 1n)), et); +hne1 = bool.not_eq.false(b, K.and.r(Nt.Mem.has(b, pg), Bool.not(Nat.is_eq(b, 1n)), et)); +u = Cd.Exp.next(a, True{}, t); +ok2 = Cd.Exp.ok2(a, True{}, t); +p2 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0n, d0); +n2 = Cd.Exp.need(e, True{}, 1n+t, p2); +g1 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2); +nx = Cd.Exp.need(x, ok2, u, g1); +ht_g1 = K.le.trans(Ex.Out.top(g1), Ex.Out.top(nx), top, Is.out.top.need.ge(x, ok2, u, g1), K.le.trans(Ex.Out.top(nx), Ex.Out.top(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, t, r)), top, Is.out.top.need.ge(a, True{}, t, nx), htop_o)); +ht_n2 = K.le.trans(Ex.Out.top(n2), Ex.Out.top(g1), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(g1)), Li.Le(Ex.Out.top(n2), Ex.Out.top(g1)), Is.out.top.give.ge(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2)), ht_g1); +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(n2), top, (%Ex.out.top.ins(d0, Cd.Instr{Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0, Cd.Word32.k{0}}) : Li.Le(_, Ex.Out.top(n2)); Is.out.top.need.ge(e, True{}, 1n+t, p2)), ht_n2); +bt = Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))); +st_p = {(+two = U32.from_nat(Nat.double(top)); +t3 = List.length(&2, Nt.Wd, vs); +u = Cd.Exp.next(a, True{}, t3); +ok2 = Cd.Exp.ok2(a, True{}, t3); +ra = Cd.Exp.ref(a, True{}, t3); +rx = Cd.Exp.ref(x, ok2, u); +r4 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t3}, Cd.Exp.ref(e, True{}, 1n+t3), 0n, d0); +n2 = Cd.Exp.need(e, True{}, 1n+t3, r4); +g1 = Cd.Give(Ma.Op.add{}, ra, rx, t3, n2); +r1 = Cd.Exp.need(x, ok2, u, g1); +sc1 = {(+rx2 = Cd.Exp.ref(a, True{}, t3); +ry = Cd.Exp.ref(x, ok2, u); +ins0 : Cd.Instr = Cd.Instr{Ma.Op.add{}, rx2, ry, 0, Cd.Word32.k{U32.from_nat(t3)}}; +r2 = Cd.Out.uses(Cd.Out.ins(n2, ins0), t3); +r13 = Cd.Exp.need(x, ok2, u, r2); Is.scrub.need.ok(K.P2(Ex.ExpOk(Is.ScrubExp(x), n), Is.InstrWordsOk(Ex.Out.xs(n2), n)), True{}, a, True{}, t3, r13, n, t, hbool, hva, hiw, hi12 => (+sy = Is.scrub.need.ok(K.P2(Is.RefWordsOk(rx2, n), Is.InstrWordsOk(Ex.Out.xs(n2), n)), True{}, x, ok2, u, r2, n, t, hbool, hvx, hi12, hi2 => (+p = Is.instr_words_ok.ins(n2, ins0, n, Is.instr_words_ok.uses(Cd.Out.ins(n2, ins0), t3, n, hi2)); +hio = K.p2.fst(Is.InstrOk(ins0, n), Is.InstrWordsOk(Ex.Out.xs(n2), n), p); +hr = K.p2.snd(Is.InstrOk(ins0, n), Is.InstrWordsOk(Ex.Out.xs(n2), n), p); +hxr = K.p2.fst(Is.RefWordsOk(rx2, n), K.P2(Is.RefWordsOk(ry, n), Is.Word32Ok(Cd.Word32.k{U32.from_nat(t3)}, n)), hio); +hyr = K.p2.fst(Is.RefWordsOk(ry, n), Is.Word32Ok(Cd.Word32.k{U32.from_nat(t3)}, n), K.p2.snd(Is.RefWordsOk(rx2, n), K.P2(Is.RefWordsOk(ry, n), Is.Word32Ok(Cd.Word32.k{U32.from_nat(t3)}, n)), hio)); (hyr, (hxr, hr)))); +hoky = K.p2.fst(Ex.ExpOk(Is.ScrubExp(x), n), K.P2(Is.RefWordsOk(rx2, n), Is.InstrWordsOk(Ex.Out.xs(n2), n)), sy); +rest = K.p2.snd(Ex.ExpOk(Is.ScrubExp(x), n), K.P2(Is.RefWordsOk(rx2, n), Is.InstrWordsOk(Ex.Out.xs(n2), n)), sy); (K.p2.fst(Is.RefWordsOk(rx2, n), Is.InstrWordsOk(Ex.Out.xs(n2), n), rest), (hoky, K.p2.snd(Is.RefWordsOk(rx2, n), Is.InstrWordsOk(Ex.Out.xs(n2), n), rest)))))) : K.P2(Ex.ExpOk(Is.ScrubExp(a), n), K.P2(Ex.ExpOk(Is.ScrubExp(x), n), Is.InstrWordsOk(Ex.Out.xs(n2), n)))}; +hoka = K.p2.fst(Ex.ExpOk(Is.ScrubExp(a), n), K.P2(Ex.ExpOk(Is.ScrubExp(x), n), Is.InstrWordsOk(Ex.Out.xs(n2), n)), sc1); +sc1_r = K.p2.snd(Ex.ExpOk(Is.ScrubExp(a), n), K.P2(Ex.ExpOk(Is.ScrubExp(x), n), Is.InstrWordsOk(Ex.Out.xs(n2), n)), sc1); +hokx = K.p2.fst(Ex.ExpOk(Is.ScrubExp(x), n), Is.InstrWordsOk(Ex.Out.xs(n2), n), sc1_r); +hiw_n2 = K.p2.snd(Ex.ExpOk(Is.ScrubExp(x), n), Is.InstrWordsOk(Ex.Out.xs(n2), n), sc1_r); +sc2 = {(+ry2 = Cd.Exp.ref(e, True{}, 1n+t3); +ins02 : Cd.Instr = Cd.Instr{Ma.Op.put{}, Cd.Ref.local{t3}, ry2, 0, Cd.Word32.k{0}}; Is.scrub.need.ok(Is.InstrWordsOk(Ex.Out.xs(d0), n), True{}, e, True{}, 1n+t3, Cd.Out.ins(d0, ins02), n, t, hbool, hve, hiw_n2, hi13 => (+p2 = Is.instr_words_ok.ins(d0, ins02, n, hi13); +hio2 = K.p2.fst(Is.InstrOk(ins02, n), Is.InstrWordsOk(Ex.Out.xs(d0), n), p2); +hr2 = K.p2.snd(Is.InstrOk(ins02, n), Is.InstrWordsOk(Ex.Out.xs(d0), n), p2); (K.p2.fst(Is.RefWordsOk(ry2, n), Is.Word32Ok(Cd.Word32.k{0}, n), K.p2.snd(Is.RefWordsOk(Cd.Ref.local{t3}, n), K.P2(Is.RefWordsOk(ry2, n), Is.Word32Ok(Cd.Word32.k{0}, n)), hio2)), hr2)))) : K.P2(Ex.ExpOk(Is.ScrubExp(e), n), Is.InstrWordsOk(Ex.Out.xs(d0), n))}; +hoke = K.p2.fst(Ex.ExpOk(Is.ScrubExp(e), n), Is.InstrWordsOk(Ex.Out.xs(d0), n), sc2); +hiw_r = K.p2.snd(Ex.ExpOk(Is.ScrubExp(e), n), Is.InstrWordsOk(Ex.Out.xs(d0), n), sc2); (hiw_r, {\{Tuple: +k1 => \{Tuple: +m1 => \{Tuple: kc1 => \{Tuple: +al => \{Tuple: +ah => \{Tuple: hk1 => \{Tuple: s3_1 => \{Tuple: sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: +hi1 => \{Tuple: raw => \{Tuple: rma1 => \{Tuple: rba => \{Tuple: naa => \{Tuple: _ => \{Tuple: htu => \{Tuple: +hut_a => \{Tuple: htr1 => \{Tuple: hb1 => at1 => (+two2 = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +u2 = Cd.Exp.next(a, True{}, t2); +ok22 = Cd.Exp.ok2(a, True{}, t2); +n22 = Cd.Exp.need(e, True{}, 1n+t2, Cd.Put(Ma.Op.put{}, Cd.Ref.local{t2}, Cd.Exp.ref(e, True{}, 1n+t2), 0n, d0)); +g12 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t2), Cd.Exp.ref(x, ok22, u2), t2, n22); +r12 = Cd.Exp.need(x, ok22, u2, g12); +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(a, True{}, t2, r12)), Cd.Out.count(r12)); +hsi1 = Is.state_inv.of_exp(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, m1, most, sm1, hi1, hsi); Is.step.put.step2(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, a, x, e, a0, off, b, j, byte, w_new, al, ah, d0, cfg, k1, m, m1, pc1, 4294967295, gs, xs, qs, most, t, hk1, s3_1, htop, hsp, hbool, hu, hve, hoke, eve, epl0, hhas, hne1, eraw, hut_a, Is.wd.adr.lo(n, a0, al, ah, raw), rma1, rba, naa, hsi1, Is.exp.need.of_code(x, ok22, u2, g12, n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, Nt.Wd.num{off}, Md.Steps(k1, cfg, most), m1, pc1, kc1, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m1, most, hsi1), htu, hut_a, htr1, hsp, hbool, hu, hvx, hokx, evx, hi1, hb1, at1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @na2: Ex.NeedRes(a, True{}, List.length(&2, Nt.Wd, vs), Cd.Exp.need(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))), List.length(&2, Nt.Wd, vs), Cd.Exp.need(e, True{}, 1n+List.length(&2, Nt.Wd, vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, d0)))), n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, Nt.Wd.adr{a0}, Ex.Exp.budget(a), cfg, m, pc, 4294967295, gs, xs, qs, most) -> Is.Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most)}(Is.exp.need.of_code(a, True{}, t3, r1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, Nt.Wd.adr{a0}, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most, hsi), K.le.refl(t3), hvs_top, htop_o, hsp, hbool, hu, hva, hoka, eva, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most, hsi), hb, at)))) : K.P2(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most))}; +hiw_d = K.p2.fst(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p); +st = K.p2.snd(Is.InstrWordsOk(Ex.Out.xs(d0), n), Is.Step5(bt, n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most), st_p); step5.to_out(bt, InsBound(nf, d_ins, fs), InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, d_ins, vs, vs, vs_caller, rest_cs, bank, ws, Nt.Wds.set(ws, b, w_new), gs_r, gs_r, pg, pg, fs, d0, cfg, m, gs, xs, qs, most, K.le.refl(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs)), +oks => (%et : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) == Nt.Res.state(Nt.State.store.if(_, b, w_new, ws, gs_r, pg, U32.to_nat(most), oks), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)) : Nt.Res}; %eraw : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) == Nt.Res.state(Nt.State.put.of(_, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, b), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)) : Nt.Res}; %eve : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) == Nt.Res.byte(_, by2 => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, Nt.Place{b, j}, by2), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs))) : Nt.Res}; %ep2 : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) == Nt.Res.place(_, p02 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by2 => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, p02, by2), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)))) : Nt.Res}; ins.run.put(nf, a, x, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs)), st, k12 => m12 => pc12 => kc12 => s3_1 => hb1 => hsi1 => at1 => go_d(Nt.Wds.set(ws, b, w_new))(k12)(m12)(pc12)(kc12)(s3_1)(ht_d0)(hiw_d)(hb1)(hsi1)(at1))); \{}}} : @ok3: Bool -> @eok2: {Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)) == ok3 : Bool} -> ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)}(Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n)), {==}); \{}}} : @mr2: Maybe<&2, Nt.Wd> -> @emr2: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == mr2 : Maybe<&2, Nt.Wd>} -> ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)}(Nt.Raw.put(j, Nt.Mem.get(ws, b), byte), {==})
    case _ Inr{er} _:
      +ep = Equal.trans(Maybe<&2, Nt.Place>, Nt.Wd.place(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Nt.Exp.run(x, vs, ws, gs_r, pg)), Some{Nt.Place.of(off, a0)},
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Place>, z => Nt.Wd.place(z, Nt.Exp.run(x, vs, ws, gs_r, pg)), Nt.Exp.run(a, vs, ws, gs_r, pg), Some{Nt.Wd.adr{a0}}, eva),
        (%evx : {Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Nt.Exp.run(x, vs, ws, gs_r, pg)) == Nt.Wd.place(Some{Nt.Wd.adr{a0}}, _) : Maybe<&2, Nt.Place>}; {==}))
      out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%er : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == _ : Nt.Res}; %ep : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs) == Nt.Res.place(_, p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))) : Nt.Res}; ins.run.put(nf, a, x, e, d_ins, vs, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs)))

def exec.put.of(+nf: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, a0 => Sigma<&2, &2, Nat, off => K.P2({Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}, {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>})>>,
    {Te.place.run(a, vs, ws, gs_r, pg, x) == None{} : Maybe<&2, Nt.Place>}>,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: Yes.is_valid(a, vs),
  +hvx: Yes.is_valid(x, vs),
  +hve: Yes.is_valid(e, vs),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.put{a, x, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(code.of3(d_ins, vs, r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(code.of3(d_ins, vs, r)), n) ->
    Bl.Block(Ex.Out.xs(code.of3(d_ins, vs, r)), n, m1, pc1, kc1) ->
    StateInv.Saved(n, top, ws2, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match sp:
    case Inl{Tuple{+a0, Tuple{+off, Tuple{eva, evx}}}}:
      exec.put.e(Nt.Place.of(off, a0), nf, a, x, e, d_ins, r, a0, off, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
        res.byte.split(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(Te.of2.of2(ws, gs_r, pg, most), Nt.Place.of(off, a0), by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))),
        {==}, eva, evx, htop, hvs_top, htop_o, hsp, hbool, hu, hva, hvx, hve, hiw, hsi, hb, at, go_d)
    case Inr{ep}:
      +t1 = Te.of2.of2(ws, gs_r, pg, most)
      out.wrong(InsBound(nf, Nt.Ins.put{a, x, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.put{a, x, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%ep : {Nt.Ins.run(nf, Nt.Ins.put{a, x, e, d_ins}, vs, t1, fs) == Nt.Res.place(_, p0 => Nt.Res.byte(Nt.Exp.run(e, vs, ws, gs_r, pg), by => Nt.Res.state(Nt.State.put(t1, p0, by), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs)))) : Nt.Res}; ins.run.put(nf, a, x, e, d_ins, vs, t1, fs)))

def exec.grow.of(+nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, xv => {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>}>,
    {Nt.Res.num(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.grow(Te.of2.of2(ws, gs_r, pg, most), k), w => s2 => Te.run.snoc(nf, d_ins, vs, w, s2, fs))) == Nt.Res.wrong{} : Nt.Res}>,
  +hmost: K.Yes(U32.is_lt(most, 65536)),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: Yes.is_valid(e, vs),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+pg2: Nat -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> @+gs1: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m1) ->
    Li.Le(Te.length.of3(vs, w), top) ->
    le.top(d_ins, vs, w, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, w, r), n) ->
    Bl.Block(xs.code(d_ins, vs, w, r), n, m1, pc1, kc1) ->
    StateInv.snoc(n, top, ws2, gs_r, pg2, most, vs, w, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs1, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws2, gs_r, pg2, fs, Md.Steps(k1, cfg, most), m1, gs1, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.grow{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match sp:
    case Inl{Tuple{+xv, +eve}}:
      +t5: Nt.Ins = Nt.Ins.grow{e, d_ins}
      +t1: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(t5, t, r)), top, Is.out.top.need.ge(e, False{}, t, g0), htop_o)
      +gg = Is.out.top.grow.ge(1, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +gg2 = K.p2.snd(Li.Le(2n+(1n+t), Ex.Out.top(g0)), K.P2(Li.Le(1n+t, Ex.Out.top(g0)), Ex.le.top(d0, g0)), gg)
      +hvs_top1 = K.le.trans(1n+t, Ex.Out.top(g0), top, Ex.fst.top(t, g0, d0, gg2), ht_g0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), top, Ex.snd.Le(t, g0, d0, gg2), ht_g0)
      {\{Tuple: hiw_d => \{Tuple: +oks1 => \{Tuple: +w_out => \{Tuple: +ws22 => \{Tuple: +pg22 => \{Tuple: +gs12 => \{Tuple: \{Tuple: hgr1 => \{Tuple: ho1 => \{Tuple: +k12 => \{Tuple: +m12 => \{Tuple: +pc12 => \{Tuple: +kc12 => \{Tuple: hk1 => \{Tuple: +s3_1 => \{Tuple: hb1 => \{Tuple: hsi1 => at1 => emade => (+t2 = List.length(&2, Nt.Wd, vs); +elen = Ct.snoc.len(vs, w_out); out.lift_grow(Nat.add(Ex.Exp.budget(e), 23n), InsBound(nf, d_ins, fs), InsBound(nf, t5, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t5, d_ins, vs, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws, ws22, gs_r, gs_r, pg, pg22, fs, cfg, k12, m, m12, gs, gs12, oks1, xs, qs, most, K.le.refl(InsBound(nf, t5, fs)), hk1, s3_1, hgr1, open_all_true.from_is(gs, oks1, ho1), +tail => (+t4 = Te.State.of4(ws, gs_r, pg, most, oks1, tail); (%emade(tail) : {Nt.Ins.run(nf, t5, vs, t4, fs) == Nt.Res.made(_, w2 => s22 => Te.run.snoc(nf, d_ins, vs, w2, s22, fs)) : Nt.Res}; %eve : {Nt.Ins.run(nf, t5, vs, t4, fs) == Nt.Res.num(_, k2 => Nt.Res.made(Nt.State.grow(t4, k2), w2 => s22 => Te.run.snoc(nf, d_ins, vs, w2, s22, fs))) : Nt.Res}; ins.run.grow(nf, e, d_ins, vs, t4, fs))), go_d(w_out)(ws22)(pg22)(k12)(m12)(pc12)(kc12)(gs12)(s3_1)(snoc.valid_le(vs, w_out, top, hvs_top1))(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t2, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_d0)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t2, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t2, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m12, pc12, kc12); hb1)(hsi1)(at1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @gst2: Ce.P2T(Is.InstrWordsOk(Ex.Out.xs(code.of2(d_ins, vs, r)), n), Is.GrowStep5(Nat.add(Ex.Exp.budget(e), 23n), n, top, ws, gs_r, pg, vs, Con{t1, rest_cs}, bank, code.of2(d_ins, vs, r), cfg, m, 4294967295, gs, xs, qs, most, oks => Nt.State.grow(Te.of3.of2(ws, gs_r, pg, most, oks), xv))) -> ExecOut(InsBound(nf, t5, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t5, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)}((+two = U32.from_nat(Nat.double(top)); +t3 = List.length(&2, Nt.Wd, vs); +g0 = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, t3), t3, 1n+t3, d0); +sc = Is.need.ok.grow(1, e, t3, d0, n, t, hbool, hve, hiw); +hoke = Is.fst.ExpOk(e, n, d0, sc); +hiw_r = Is.snd.ExpOk(e, n, d0, sc); (hiw_r, {\{Tuple: +k1 => \{Tuple: +m1 => \{Tuple: +kc1 => \{Tuple: +xl => \{Tuple: +xh => \{Tuple: hk1 => \{Tuple: s3_1 => \{Tuple: sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: hi1 => \{Tuple: +rw => \{Tuple: rmx1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: htr1 => \{Tuple: +hb1 => at1 => (+sp = List.length(&2, Fr.Saved, Con{t1, rest_cs}); +fp = Fr.Fp(sp, top, bank); +two2 = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +rx = Cd.Exp.ref(e, False{}, t2); +g02 = Cd.Grow.put(1, rx, t2, 1n+t2, d0); +pc1 = Ex.JumpTarget.need(pc, e, t2, g0); +hsi1 = Is.state_inv.of_exp(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, vs, Con{t1, rest_cs}, bank, m, m1, most, sm1, hi1, hsi); +rmx_u : Ex.RefMatch(rx, n, m1, fp, U32.from_nat(xv), 0) = (%Is.wd.num.lo(n, xv, xl, xh, rw) : Ex.RefMatch(rx, n, m1, fp, _, 0); %Is.wd.num.hi(n, xv, xl, xh, rw) : Ex.RefMatch(rx, n, m1, fp, xl, _); rmx1); +ht_hi = K.le.trans(2n+1n+t2, Ex.Out.top(g02), top, K.p2.fst(Li.Le(2n+1n+t2, Ex.Out.top(g02)), K.P2(Li.Le(1n+t2, Ex.Out.top(g02)), Ex.le.top(d0, g02)), Is.out.top.grow.ge(1, rx, t2, 1n+t2, d0)), Is.out.top.le.cast(g0, g02, top, {==}, htr1)); Is.step.grow.pack(Ex.Exp.budget(e), n, top, ws, gs_r, pg, vs, Con{t1, rest_cs}, bank, xv, rx, d0, cfg, k1, m, m1, pc1, 4294967295, gs, xs, qs, most, hk1, s3_1, hsi1, Is.peel.grow(1, rx, t2, 1n+t2, d0)(n)(m1)(pc1)(kc1)(Is.block.cast.out(g0, g02, n, m1, pc1, kc1, {==}, hb1)), {\{Cd.Out: rc => rtop => rxs => hb2 => Gw.grow.mem(n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, rx, xv, 1n+t2, rc, rtop, rxs, Md.Steps(k1, cfg, most), m1, pc1, kc1, 4294967295, gs, xs, qs, most, Is.wd.num.fits32(n, xv, xl, xh, rw), Is.state_inv.gs8(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m1, most, hsi1), K.le.refl(1n+t2), ht_hi, hsp, Is.u32.lt.max_pages(most, hmost), Is.size_bound.to_hq(m1, 1, most, Is.state_inv.sb1(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m1, most, hsi1)), Is.state_inv.inv5(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m1, most, hsi1), hb2, at1, Is.xarg0.of_exp(e, xv, n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, m1, pc1, kc1, eve, rmx_u), Is.xarg1.of_exp(e, xv, n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, m1, pc1, kc1, eve, rmx_u)); \{}} : @r2: Cd.Out -> @hb2: Bl.Block(Gw.Out.xs(Cd.Grow.put(1, rx, List.length(&2, Nt.Wd, vs), 1n+t2, r2)), n, m1, pc1, kc1) -> Gw.GrowMemResult(n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, xv, Md.Steps(k1, cfg, most), m1, pc1, 4294967295, gs, xs, qs, most)}(d0, Is.block.cast.out.gw(g0, g02, n, m1, pc1, kc1, {==}, hb1)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @ne2: Ex.NeedRes(e, False{}, List.length(&2, Nt.Wd, vs), g0, n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, Con{t1, rest_cs}, bank, Nt.Wd.num{xv}, Ex.Exp.budget(e), cfg, m, pc, 4294967295, gs, xs, qs, most) -> Is.GrowStep5(Nat.add(Ex.Exp.budget(e), 23n), n, top, ws, gs_r, pg, vs, Con{t1, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most, oks3 => Nt.State.grow(Te.of3.of2(ws, gs_r, pg, most, oks3), xv))}(Is.exp.need.of_code(e, False{}, t3, g0, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, Nt.Wd.num{xv}, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m, most, hsi), K.le.refl(t3), hvs_top, htop_o, hsp, hbool, hu, hve, hoke, eve, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m, most, hsi), hb, at)))))
    case Inr{er}:
      out.wrong(InsBound(nf, Nt.Ins.grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.grow{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%er : {Nt.Ins.run(nf, Nt.Ins.grow{e, d_ins}, vs, Te.of2.of2(ws, gs_r, pg, most), fs) == _ : Nt.Res}; ins.run.grow(nf, e, d_ins, vs, Te.of2.of2(ws, gs_r, pg, most), fs)))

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
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: Yes.is_valid(e, vs),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_get{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Te.length.of3(vs, w), top) ->
    le.top(d_ins, vs, w, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, w, r), n) ->
    Bl.Block(xs.code(d_ins, vs, w, r), n, m1, pc1, kc1) ->
    StateInv.snoc(n, top, ws, gs_r, pg, most, vs, w, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_get{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match sp:
    case Inl{Tuple{+a0, +eve}}:
      -t7 = Nt.Mem.get(ws, Nt.Flat.at())
      +t6 = Te.of2.of2(ws, gs_r, pg, most)
      +t3: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      +t1: Nt.Ins = Nt.Ins.flat_get{e, d_ins}
      {\{False: ef => out.wrong(InsBound(nf, t1, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t1, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, (%ef : {Nt.Ins.run(nf, t1, vs, t6, fs) == Nt.Res.word(Nt.Flat.get.if(_, t7, a0), w2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w2), t6, fs)) : Nt.Res}; %eve : {Nt.Ins.run(nf, t1, vs, t6, fs) == Nt.Res.word(Nt.Flat.get(t7, _), w2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w2), t6, fs)) : Nt.Res}; ins.run.flat_get(nf, e, d_ins, vs, t6, fs))); \{True: +et => (+t = List.length(&2, Nt.Wd, vs); +d0 = Cd.Ins.code(d_ins, 1n+t, r); -t8 = Is.InstrWordsOk.xs(d0, n); +g0 = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0); +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(t1, t, r)), top, Is.out.top.need.ge(e, True{}, t, g0), htop_o); +gg = Is.out.top.give.ge(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, d0); +w_out = Maybe.default(&2, Nt.Wd, Nt.Wds.get(Te.ws.get(ws), a0), Nt.Flat.word()); +t9 = Nt.Wds.snoc(vs, w_out); +hvs2 = snoc.valid_le(vs, w_out, top, K.le.trans(1n+t, Ex.Out.top(g0), top, Ex.fst.top(t, g0, d0, gg), ht_g0)); +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), top, Ex.snd.Le(t, g0, d0, gg), ht_g0); +bt = Nat.add(Ex.Exp.budget(e), 2n); -t5 = Is.Step5(bt, n, top, ws, gs_r, pg, t9, Con{t3, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most); +st_p = {(+two = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +g0 = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t2), Cd.Ref.any{}, t2, d0); +sc = Is.need.ok.one.uses(e, True{}, t2, Ma.Op.flat_get{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(t2)}, t2, d0, n, t, hbool, hve, hiw); +hoke = Is.fst.ExpOk(e, n, d0, sc); +hiw_r = Is.snd.ExpOk(e, n, d0, sc); (hiw_r, Is.step.flat_get.of(n, top, ws, gs_r, pg, vs, Con{t3, rest_cs}, bank, e, a0, w_out, d0, cfg, m, pc, 4294967295, gs, xs, qs, most, hsp, et, {==}, hsi, Is.exp.need.of_code(e, True{}, t2, g0, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t3, rest_cs}, bank, Nt.Wd.adr{a0}, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t3, rest_cs}, bank, m, most, hsi), K.le.refl(t2), hvs_top, htop_o, hsp, hbool, hu, hve, hoke, eve, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t3, rest_cs}, bank, m, most, hsi), hb, at)))) : K.P2(t8, Is.Step5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, gs_r, pg, t9, Con{t3, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most))}; +hiw_d = K.p2.fst(t8, t5, st_p); +st = K.p2.snd(t8, t5, st_p); +elen = Ct.snoc.len(vs, w_out); step5.to_out(bt, InsBound(nf, d_ins, fs), InsBound(nf, t1, fs), nf, n, top, bank_caller, pc_call, t1, d_ins, vs, t9, vs_caller, rest_cs, bank, ws, ws, gs_r, gs_r, pg, pg, fs, d0, cfg, m, gs, xs, qs, most, K.le.refl(InsBound(nf, t1, fs)), +oks => (+t4 = Te.of3.of2(ws, gs_r, pg, most, oks); (%et : {Nt.Ins.run(nf, t1, vs, t4, fs) == Nt.Res.word(Nt.Flat.get.if(_, t7, a0), w2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w2), t4, fs)) : Nt.Res}; %eve : {Nt.Ins.run(nf, t1, vs, t4, fs) == Nt.Res.word(Nt.Flat.get(t7, _), w2 => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w2), t4, fs)) : Nt.Res}; ins.run.flat_get(nf, e, d_ins, vs, t4, fs))), st, k12 => +m12 => +pc12 => +kc12 => s3_1 => hb1 => hsi1 => at1 => go_d(w_out)(k12)(m12)(pc12)(kc12)(s3_1)(hvs2)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_d0)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m12, pc12, kc12); hb1)(hsi1)(at1))); \{}}} : @ok2: Bool -> @eok2: {Nt.Mem.has(a0, Te.pages.get(ws)) == ok2 : Bool} -> ExecOut(InsBound(nf, t1, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t1, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)}(Nt.Mem.has(a0, Te.pages.get(ws)), {==})
    case Inr{efg}:
      +t10 = Te.of2.of2(ws, gs_r, pg, most)
      out.wrong(InsBound(nf, Nt.Ins.flat_get{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_get{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%efg : {Nt.Ins.run(nf, Nt.Ins.flat_get{e, d_ins}, vs, t10, fs) == Nt.Res.word(_, w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), t10, fs)) : Nt.Res}; ins.run.flat_get(nf, e, d_ins, vs, t10, fs)))

def exec.flat_set.of(me: Maybe<&2, Nt.Wd>, +nf: Nat, +a: Nt.Exp, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  eme: {Nt.Exp.run(e, vs, ws, gs_r, pg) == me : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: Yes.is_valid(a, vs),
  +hve: Yes.is_valid(e, vs),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_set{a, e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_d: @+ws2: List<&2, Nt.Wd> -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Bl.Same3(m, m1) ->
    Li.Le(Ex.Out.top(code.of3(d_ins, vs, r)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(code.of3(d_ins, vs, r)), n) ->
    Bl.Block(Ex.Out.xs(code.of3(d_ins, vs, r)), n, m1, pc1, kc1) ->
    StateInv.Saved(n, top, ws2, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, vs, vs_caller, rest_cs, ws2, gs_r, pg, fs, Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_set{a, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match me eme:
    case None{} enone:
      +t1 = Te.of2.of2(ws, gs_r, pg, most)
      out.wrong(InsBound(nf, Nt.Ins.flat_set{a, e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_set{a, e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%enone : {Nt.Ins.run(nf, Nt.Ins.flat_set{a, e, d_ins}, vs, t1, fs) == Nt.Res.word(_, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(a, vs, ws, gs_r, pg), w), t1), s2 => Nt.Ins.run(nf, d_ins, vs, s2, fs))) : Nt.Res}; ins.run.flat_set(nf, a, e, d_ins, vs, t1, fs)))
    case Some{+ew} +eve:
      +t15: Ma.Op = Ma.Op.flat_set{}
      +t11 = Nt.Exp.run(a, vs, ws, gs_r, pg)
      -t7 = Nt.Mem.get(ws, Nt.Flat.at())
      +t6 = Te.of2.of2(ws, gs_r, pg, most)
      +t18 = ins.run.flat_set(nf, a, e, d_ins, vs, t6, fs)
      +t5: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      +t4: Nt.Ins = Nt.Ins.flat_set{a, e, d_ins}
      -t12 = Nt.Ins.run(nf, t4, vs, t6, fs)
      -t9 = ExecOut(InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)
      {\{Inl: \{Tuple: +a06 => +eva => {\{False: ef => out.wrong(InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, (%ef : {t12 == Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(_, t7, a06, ew), t6), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)) : Nt.Res}; %eva : {t12 == Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(t7, _, ew), t6), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)) : Nt.Res}; %eve : {t12 == Nt.Res.word(_, w22 => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(t7, t11, w22), t6), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs))) : Nt.Res}; t18)); \{True: +et => (+t = List.length(&2, Nt.Wd, vs); +d0 = Cd.Ins.code(d_ins, t, r); -t17 = Is.InstrWordsOk.xs(d0, n); -t10 = Is.Step5(Ex.add.budget2(a, e), n, top, Te.set.flat(ws, a06, ew), gs_r, pg, vs, Con{t5, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most); +u = Cd.Exp.next(a, True{}, t); +ok2 = Cd.Exp.ok2(a, True{}, t); +p1 = Cd.Put(t15, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0n, d0); +t14 = Cd.Exp.need(e, ok2, u, p1); +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(t14), top, (%Ex.out.top.ins(d0, Cd.Instr{t15, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0, Cd.Word32.k{0}}) : Li.Le(_, Ex.Out.top(t14)); Is.out.top.need.ge(e, ok2, u, p1)), K.le.trans(Ex.Out.top(t14), Ex.Out.top(Cd.Ins.code(t4, t, r)), top, Is.out.top.need.ge(a, True{}, t, t14), htop_o)); +bt = Ex.add.budget2(a, e); +ws22 = Te.set.flat(ws, a06, ew); -t13 = Is.Step5(bt, n, top, ws22, gs_r, pg, vs, Con{t5, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most); +st_p = {(+two = U32.from_nat(Nat.double(top)); +t3 = List.length(&2, Nt.Wd, vs); +u = Cd.Exp.next(a, True{}, t3); +ok2 = Cd.Exp.ok2(a, True{}, t3); +r2 = Cd.Put(t15, Cd.Exp.ref(a, True{}, t3), Cd.Exp.ref(e, ok2, u), 0n, d0); +r1 = Cd.Exp.need(e, ok2, u, r2); +sc = Is.need.ok.two(a, True{}, t3, e, ok2, u, t15, 0, Cd.Word32.k{0}, d0, n, t, hbool, hva, hve, hiw); +hoka = K.p2.fst(Ex.ExpOk(Is.ScrubExp(a), n), Is.p2.ScrubExp(e, n, d0), sc); +sc1 = K.p2.snd(Ex.ExpOk(Is.ScrubExp(a), n), Is.p2.ScrubExp(e, n, d0), sc); +hoke = Is.fst.ExpOk(e, n, d0, sc1); +hiw_r = Is.snd.ExpOk(e, n, d0, sc1); (hiw_r, {\{Tuple: +k1 => \{Tuple: +m1 => \{Tuple: kc1 => \{Tuple: +al => \{Tuple: +ah => \{Tuple: hk1 => \{Tuple: s3_1 => \{Tuple: sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: +hi1 => \{Tuple: raw => \{Tuple: rma1 => \{Tuple: rba => \{Tuple: naa => \{Tuple: _ => \{Tuple: htu => \{Tuple: +hut_a => \{Tuple: htr1 => \{Tuple: hb1 => at1 => (+two2 = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +u2 = Cd.Exp.next(a, True{}, t2); +ok22 = Cd.Exp.ok2(a, True{}, t2); +r22 = Cd.Put(t15, Cd.Exp.ref(a, True{}, t2), Cd.Exp.ref(e, ok22, u2), 0n, d0); +r12 = Cd.Exp.need(e, ok22, u2, r22); +pc1 = Ex.JumpTarget.count2(pc, a, t2, r12); +hsi1 = Is.state_inv.of_exp(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, vs, Con{t5, rest_cs}, bank, m, m1, most, sm1, hi1, hsi); Is.step.flat_set.step2(n, top, ws, gs_r, pg, vs, Con{t5, rest_cs}, bank, a, e, a06, ew, al, ah, d0, cfg, k1, m, m1, pc1, 4294967295, gs, xs, qs, most, hk1, s3_1, htop, hvs_top, hsp, et, hut_a, Is.wd.adr.lo(n, a06, al, ah, raw), rma1, rba, naa, hsi1, Is.exp.need.of_code(e, ok22, u2, r22, n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t5, rest_cs}, bank, ew, Md.Steps(k1, cfg, most), m1, pc1, kc1, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Con{t5, rest_cs}, bank, m1, most, hsi1), htu, hut_a, htr1, hsp, hbool, hu, hve, hoke, eve, hi1, hb1, at1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @na2: Ex.NeedRes(a, True{}, List.length(&2, Nt.Wd, vs), Cd.Exp.need(e, Te.ok2.of2(a, vs), Te.next.of2(a, vs), Cd.Put(t15, Te.ref.of2(a, vs), Te.ref.next(e, a, vs), 0n, d0)), n, top, U32.from_nat(Nat.double(top)), t6, vs, Con{t5, rest_cs}, bank, Nt.Wd.adr{a06}, Ex.Exp.budget(a), cfg, m, pc, 4294967295, gs, xs, qs, most) -> t10}(Is.exp.need.of_code(a, True{}, t3, r1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t5, rest_cs}, bank, Nt.Wd.adr{a06}, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t5, rest_cs}, bank, m, most, hsi), K.le.refl(t3), hvs_top, htop_o, hsp, hbool, hu, hva, hoka, eva, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t5, rest_cs}, bank, m, most, hsi), hb, at)))) : K.P2(t17, t10)}; +hiw_d = K.p2.fst(t17, t13, st_p); +st = K.p2.snd(t17, t13, st_p); step5.to_out(bt, InsBound(nf, d_ins, fs), InsBound(nf, t4, fs), nf, n, top, bank_caller, pc_call, t4, d_ins, vs, vs, vs_caller, rest_cs, bank, ws, ws22, gs_r, gs_r, pg, pg, fs, d0, cfg, m, gs, xs, qs, most, K.le.refl(InsBound(nf, t4, fs)), +oks => (+t8 = Te.of3.of2(ws, gs_r, pg, most, oks); -t16 = Nt.Ins.run(nf, t4, vs, t8, fs); (%et : {t16 == Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(_, t7, a06, ew), t8), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)) : Nt.Res}; %eva : {t16 == Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(t7, _, ew), t8), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs)) : Nt.Res}; %eve : {t16 == Nt.Res.word(_, w22 => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(t7, t11, w22), t8), s22 => Nt.Ins.run(nf, d_ins, vs, s22, fs))) : Nt.Res}; ins.run.flat_set(nf, a, e, d_ins, vs, t8, fs))), st, k12 => m12 => pc12 => kc12 => s3_1 => hb1 => hsi1 => at1 => go_d(ws22)(k12)(m12)(pc12)(kc12)(s3_1)(ht_d0)(hiw_d)(hb1)(hsi1)(at1))); \{}}} : @ok3: Bool -> @eok2: {Nt.Mem.has(a06, Te.pages.get(ws)) == ok3 : Bool} -> t9}(Nt.Mem.has(a06, Te.pages.get(ws)), {==}); \{}}; \{Inr: efs => out.wrong(InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most, (%efs : {t12 == Nt.Res.state(Nt.State.flat.of(_, t6), s23 => Nt.Ins.run(nf, d_ins, vs, s23, fs)) : Nt.Res}; %eve : {t12 == Nt.Res.word(_, w4 => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(t7, t11, w4), t6), s23 => Nt.Ins.run(nf, d_ins, vs, s23, fs))) : Nt.Res}; t18)); \{}}} : @sp2: Either<&2, &2, Sigma<&2, &2, Nat, a07 => {t11 == Some{Nt.Wd.adr{a07}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.set(t7, t11, ew) == None{} : Maybe<&2, Nt.Wd>}> -> t9}(By.maybe(Nt.Wd, t11, m2 => Either<&2, &2, Sigma<&2, &2, Nat, a0 => {m2 == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.set(t7, m2, ew) == None{} : Maybe<&2, Nt.Wd>}>, Inr{{==}}, +w2 => {\{Inl: \{Tuple: a04 => ew0 => Inl{(a04, (%ew0 : {Some{w2} == Some{_} : Maybe<&2, Nt.Wd>}; {==}))}; \{}}; \{Inr: er => Inr{er}; \{}}} : @h2: Either<&2, &2, Sigma<&2, &2, Nat, a05 => {w2 == Nt.Wd.adr{a05} : Nt.Wd}>, {Nt.Flat.set(t7, Some{w2}, ew) == None{} : Maybe<&2, Nt.Wd>}> -> Either<&2, &2, Sigma<&2, &2, Nat, a05 => {Some{w2} == Some{Nt.Wd.adr{a05}} : Maybe<&2, Nt.Wd>}>, {Nt.Flat.set(t7, Some{w2}, ew) == None{} : Maybe<&2, Nt.Wd>}>}({\{Nt.Wd.adr: a02 => Inl{(a02, {==})}; \{Nt.Wd.ptr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.ctor: _ => Inr{{==}}; \{Nt.Wd.odd: _ => Inr{{==}}; \{Nt.Wd.lab: _ => Inr{{==}}; \{Nt.Wd.rfl: Inr{{==}}; \{Nt.Wd.opq: Inr{{==}}; \{Nt.Wd.nil: Inr{{==}}; \{Nt.Wd.nat: _ => Inr{{==}}; \{Nt.Wd.word: _ => _ => Inr{{==}}; \{Nt.Wd.u32: _ => Inr{{==}}; \{Nt.Wd.fun: _ => Inr{{==}}; \{Nt.Wd.exp: _ => Inr{{==}}; \{Nt.Wd.none: Inr{{==}}; \{Nt.Wd.hdr: _ => _ => Inr{{==}}; \{Nt.Wd.fwd: _ => Inr{{==}}; \{Nt.Wd.num: _ => Inr{{==}}; \{Nt.Wd.arr: _ => _ => _ => _ => Inr{{==}}; \{Nt.Wd.flat: _ => _ => Inr{{==}}; \{Nt.Wd.slot: _ => _ => Inr{{==}}; \{Nt.Wd.raw: _ => Inr{{==}}; \{}}}}}}}}}}}}}}}}}}}}}} : @w3: Nt.Wd -> Either<&2, &2, Sigma<&2, &2, Nat, a03 => {w3 == Nt.Wd.adr{a03} : Nt.Wd}>, {Nt.Flat.set(t7, Some{w3}, ew) == None{} : Maybe<&2, Nt.Wd>}>}(w2))))

def exec.flat_grow.of(+nf: Nat, +e: Nt.Exp, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  sp: Either<&2, &2, Sigma<&2, &2, Nat, xv => {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>}>,
    {Nt.Res.num(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.flat.grow(Te.of2.of2(ws, gs_r, pg, most), k), w => s2 => Te.run.snoc(nf, d_ins, vs, w, s2, fs))) == Nt.Res.wrong{} : Nt.Res}>,
  +hmost: K.Yes(U32.is_lt(most, 65536)),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.flat_grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: Yes.is_valid(e, vs),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.flat_grow{e, d_ins}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_d: @+w: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+pg2: Nat -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> @+gs1: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m1) ->
    Li.Le(Te.length.of3(vs, w), top) ->
    le.top(d_ins, vs, w, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, w, r), n) ->
    Bl.Block(xs.code(d_ins, vs, w, r), n, m1, pc1, kc1) ->
    StateInv.snoc(n, top, ws2, gs_r, pg2, most, vs, w, pc_call, bank_caller, vs_caller, rest_cs, bank, m1) ->
    at.Steps(k1, cfg, most, m1, pc1, rest_cs, top, bank, gs1, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, ws2, gs_r, pg2, fs, Md.Steps(k1, cfg, most), m1, gs1, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.flat_grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_grow{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match sp:
    case Inl{Tuple{+xv, +eve}}:
      +t4: Nt.Ins = Nt.Ins.flat_grow{e, d_ins}
      +t1: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      +t = List.length(&2, Nt.Wd, vs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +g0 = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +ht_g0 = K.le.trans(Ex.Out.top(g0), Ex.Out.top(Cd.Ins.code(t4, t, r)), top, Is.out.top.need.ge(e, False{}, t, g0), htop_o)
      +gg = Is.out.top.grow.ge(2, Cd.Exp.ref(e, False{}, t), t, 1n+t, d0)
      +gg2 = K.p2.snd(Li.Le(2n+(1n+t), Ex.Out.top(g0)), K.P2(Li.Le(1n+t, Ex.Out.top(g0)), Ex.le.top(d0, g0)), gg)
      +hvs_top1 = K.le.trans(1n+t, Ex.Out.top(g0), top, Ex.fst.top(t, g0, d0, gg2), ht_g0)
      +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(g0), top, Ex.snd.Le(t, g0, d0, gg2), ht_g0)
      {\{Tuple: hiw_d => \{Tuple: +oks1 => \{Tuple: +w_out => \{Tuple: +ws22 => \{Tuple: +pg22 => \{Tuple: +gs12 => \{Tuple: \{Tuple: hgr1 => \{Tuple: ho1 => \{Tuple: +k12 => \{Tuple: +m12 => \{Tuple: +pc12 => \{Tuple: +kc12 => \{Tuple: hk1 => \{Tuple: +s3_1 => \{Tuple: hb1 => \{Tuple: hsi1 => at1 => emade => (+t2 = List.length(&2, Nt.Wd, vs); +elen = Ct.snoc.len(vs, w_out); out.lift_grow(Nat.add(Ex.Exp.budget(e), 23n), InsBound(nf, d_ins, fs), InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, d_ins, vs, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws, ws22, gs_r, gs_r, pg, pg22, fs, cfg, k12, m, m12, gs, gs12, oks1, xs, qs, most, K.le.refl(InsBound(nf, t4, fs)), hk1, s3_1, hgr1, open_all_true.from_is(gs, oks1, ho1), +tail => (+t5 = Te.State.of4(ws, gs_r, pg, most, oks1, tail); (%emade(tail) : {Nt.Ins.run(nf, t4, vs, t5, fs) == Nt.Res.made(_, w2 => s22 => Te.run.snoc(nf, d_ins, vs, w2, s22, fs)) : Nt.Res}; %eve : {Nt.Ins.run(nf, t4, vs, t5, fs) == Nt.Res.num(_, k2 => Nt.Res.made(Nt.State.flat.grow(t5, k2), w2 => s22 => Te.run.snoc(nf, d_ins, vs, w2, s22, fs))) : Nt.Res}; ins.run.flat_grow(nf, e, d_ins, vs, t5, fs))), go_d(w_out)(ws22)(pg22)(k12)(m12)(pc12)(kc12)(gs12)(s3_1)(snoc.valid_le(vs, w_out, top, hvs_top1))(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t2, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_d0)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t2, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_d)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t2, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m12, pc12, kc12); hb1)(hsi1)(at1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @gst2: Ce.P2T(Is.InstrWordsOk(Ex.Out.xs(code.of2(d_ins, vs, r)), n), Is.GrowStep5(Nat.add(Ex.Exp.budget(e), 23n), n, top, ws, gs_r, pg, vs, Con{t1, rest_cs}, bank, code.of2(d_ins, vs, r), cfg, m, 4294967295, gs, xs, qs, most, oks => Nt.State.flat.grow(Te.of3.of2(ws, gs_r, pg, most, oks), xv))) -> ExecOut(InsBound(nf, t4, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t4, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)}((+two = U32.from_nat(Nat.double(top)); +t3 = List.length(&2, Nt.Wd, vs); +g0 = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, t3), t3, 1n+t3, d0); +sc = Is.need.ok.grow(2, e, t3, d0, n, t, hbool, hve, hiw); +hoke = Is.fst.ExpOk(e, n, d0, sc); +hiw_r = Is.snd.ExpOk(e, n, d0, sc); (hiw_r, {\{Tuple: +k1 => \{Tuple: +m1 => \{Tuple: +kc1 => \{Tuple: +xl => \{Tuple: +xh => \{Tuple: hk1 => \{Tuple: s3_1 => \{Tuple: sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: hi1 => \{Tuple: +rw => \{Tuple: rmx1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: htr1 => \{Tuple: +hb1 => at1 => (+sp = List.length(&2, Fr.Saved, Con{t1, rest_cs}); +fp = Fr.Fp(sp, top, bank); +two2 = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +rx = Cd.Exp.ref(e, False{}, t2); +g02 = Cd.Grow.put(2, rx, t2, 1n+t2, d0); +pc1 = Ex.JumpTarget.need(pc, e, t2, g0); +hsi1 = Is.state_inv.of_exp(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, vs, Con{t1, rest_cs}, bank, m, m1, most, sm1, hi1, hsi); +rmx_u : Ex.RefMatch(rx, n, m1, fp, U32.from_nat(xv), 0) = (%Is.wd.num.lo(n, xv, xl, xh, rw) : Ex.RefMatch(rx, n, m1, fp, _, 0); %Is.wd.num.hi(n, xv, xl, xh, rw) : Ex.RefMatch(rx, n, m1, fp, xl, _); rmx1); +ht_hi = K.le.trans(2n+1n+t2, Ex.Out.top(g02), top, K.p2.fst(Li.Le(2n+1n+t2, Ex.Out.top(g02)), K.P2(Li.Le(1n+t2, Ex.Out.top(g02)), Ex.le.top(d0, g02)), Is.out.top.grow.ge(2, rx, t2, 1n+t2, d0)), Is.out.top.le.cast(g0, g02, top, {==}, htr1)); Is.step.flat_grow.pack(Ex.Exp.budget(e), n, top, ws, gs_r, pg, vs, Con{t1, rest_cs}, bank, xv, rx, d0, cfg, k1, m, m1, pc1, 4294967295, gs, xs, qs, most, hk1, s3_1, hsi1, Is.peel.grow(2, rx, t2, 1n+t2, d0)(n)(m1)(pc1)(kc1)(Is.block.cast.out(g0, g02, n, m1, pc1, kc1, {==}, hb1)), {\{Cd.Out: rc => rtop => rxs => hb2 => Gw.grow.flat(n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, rx, xv, 1n+t2, rc, rtop, rxs, Md.Steps(k1, cfg, most), m1, pc1, kc1, 4294967295, gs, xs, qs, most, Is.state_inv.pg1(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m1, most, hsi1), Is.wd.num.fits32(n, xv, xl, xh, rw), Is.state_inv.gs8(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m1, most, hsi1), K.le.refl(1n+t2), ht_hi, hsp, Is.u32.lt.max_pages(most, hmost), Is.size_bound.to_hq(m1, 2, most, Is.state_inv.sb2(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m1, most, hsi1)), Is.state_inv.inv5(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m1, most, hsi1), hb2, at1, Is.xarg0.of_exp(e, xv, n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, m1, pc1, kc1, eve, rmx_u), Is.xarg1.of_exp(e, xv, n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, m1, pc1, kc1, eve, rmx_u)); \{}} : @r2: Cd.Out -> @hb2: Bl.Block(Gw.Out.xs(Cd.Grow.put(2, rx, List.length(&2, Nt.Wd, vs), 1n+t2, r2)), n, m1, pc1, kc1) -> Gw.GrowFlatResult(n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, xv, Md.Steps(k1, cfg, most), m1, pc1, 4294967295, gs, xs, qs, most)}(d0, Is.block.cast.out.gw(g0, g02, n, m1, pc1, kc1, {==}, hb1)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @ne2: Ex.NeedRes(e, False{}, List.length(&2, Nt.Wd, vs), g0, n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, Con{t1, rest_cs}, bank, Nt.Wd.num{xv}, Ex.Exp.budget(e), cfg, m, pc, 4294967295, gs, xs, qs, most) -> Is.GrowStep5(Nat.add(Ex.Exp.budget(e), 23n), n, top, ws, gs_r, pg, vs, Con{t1, rest_cs}, bank, d0, cfg, m, 4294967295, gs, xs, qs, most, oks3 => Nt.State.flat.grow(Te.of3.of2(ws, gs_r, pg, most, oks3), xv))}(Is.exp.need.of_code(e, False{}, t3, g0, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t1, rest_cs}, bank, Nt.Wd.num{xv}, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m, most, hsi), K.le.refl(t3), hvs_top, htop_o, hsp, hbool, hu, hve, hoke, eve, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m, most, hsi), hb, at)))))
    case Inr{er}:
      out.wrong(InsBound(nf, Nt.Ins.flat_grow{e, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.flat_grow{e, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%er : {Nt.Ins.run(nf, Nt.Ins.flat_grow{e, d_ins}, vs, Te.of2.of2(ws, gs_r, pg, most), fs) == _ : Nt.Res}; ins.run.flat_grow(nf, e, d_ins, vs, Te.of2.of2(ws, gs_r, pg, most), fs)))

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
  +hvc_top: Li.Le(1n+Te.length.of2(vs_caller), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: Yes.is_valid(e, vs),
  hdat: F.At(m, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.ret{e}, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.ret{e}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs)) ->
  ExecOut(InsBound(nf, Nt.Ins.ret{e}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.ret{e}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match me eme:
    case None{} enone:
      +t1 = Te.of2.of2(ws, gs_r, pg, most)
      out.wrong(InsBound(nf, Nt.Ins.ret{e}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.ret{e}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%enone : {Nt.Ins.run(nf, Nt.Ins.ret{e}, vs, t1, fs) == Nt.Res.word(_, w => Nt.Res.ret{w, t1}) : Nt.Res}; ins.run.ret(nf, e, vs, t1, fs)))
    case Some{+we} +eve:
      +t3: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      +t = List.length(&2, Nt.Wd, vs)
      {\{Tuple: +k => \{Tuple: m2 => \{Tuple: hk => \{Tuple: s3 => \{Tuple: hsi2 => at2 => (Nil{}, Inr{Inr{Inr{(we, (ws, (gs_r, (pg, (k, (m2, (gs, ((K.le.trans(k, Nat.add(Ex.Exp.budget(e), 2n), InsBound(nf, Nt.Ins.ret{e}, fs), hk, K.le.refl(Nat.add(Ex.Exp.budget(e), 2n))), (Gw.grants.kept.same(gs), (Is.open_all_true.nil(gs), (s3, (hsi2, at2))))), +tail => (+t2 = Te.of3.of2(ws, gs_r, pg, most, tail); (%eve : {Nt.Ins.run(nf, Nt.Ins.ret{e}, vs, t2, fs) == Nt.Res.word(_, w => Nt.Res.ret{w, t2}) : Nt.Res}; ins.run.ret(nf, e, vs, t2, fs)))))))))))}}}); \{}}; \{}}; \{}}; \{}}; \{}} : @rt2: Is.RetOut5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs_caller, we), rest_cs, bank_caller, pc_call, cfg, m, 4294967295, gs, xs, qs, most) -> ExecOut(InsBound(nf, Nt.Ins.ret{e}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.ret{e}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)}((+two = U32.from_nat(Nat.double(top)); +r1 = Te4.Put.return(e, t, r); +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, K.le.refl(t), hvs_top); +hoke = K.p2.fst(Ex.ExpOk(Is.ScrubExp(e), n), Is.InstrWordsOk.xs(r, n), Is.need.ok.one(e, True{}, t, Ma.Op.return{}, Cd.Ref.any{}, 0, Cd.Word32.k{0}, r, n, t, hbool, hve, hiw)); Is.ret.code5.step(n, top, ws, gs_r, pg, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, e, we, t, r, cfg, m, pc, 4294967295, gs, xs, qs, most, hvs, hvc_top, hsp, hdat, hsi, Is.exp.need.of_code(e, True{}, t, r1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{t3, rest_cs}, bank, we, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, Is.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t3, rest_cs}, bank, m, most, hsi), K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hve, hoke, eve, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{t3, rest_cs}, bank, m, most, hsi), hb, at))))

def exec.trap(+nf: Nat, +r: Cd.Out, +n: Re.Nums, +top: Nat,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top), +hsp: Fr.le.of22(rest_cs),
  +hsi: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.trap{}, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs)) ->
  ExecOut(InsBound(nf, Nt.Ins.trap{}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.trap{}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  +t1 = Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)
  out.trap(3n, InsBound(nf, Nt.Ins.trap{}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.trap{}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
    {==}, By.nat(nf, nf2 => {Nt.Ins.run(nf2, Nt.Ins.trap{}, vs, Te.of2.of2(ws, gs_r, pg, most), fs) == Nt.Res.trap{} : Nt.Res}, {==}, _ => {==}),
    (+two = U32.from_nat(Nat.double(top)); +hb_ct : Bl.Block(Ct.Out.xs(t1), n, m, pc, kc) = (%{\{Cd.Out: _ => _ => _ => {==}; \{}} : @o2: Cd.Out -> {Ex.Out.xs(o2) == Ct.Out.xs(o2) : List<&2, Cd.Instr>}}(t1) : Bl.Block(_, n, m, pc, kc); hb); Ct.trap.step(n, top, two, Te.of2.of2(ws, gs_r, pg, most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, r, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, htop, hsp, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m, most, hsi), hb_ct, at)))

# Section 3b: Control-Flow Instruction Handlers (call, fix, jump, goto)
# ---------------------------------------------------------------------

def prog.funs.eq(c: Rp.Source) -> {Ss.Program.funs(c) == Is.Program.funs(c) : List<&2, Nt.Fun>}:
  match c:
    case Rp.Source{_, _, _}: {==}

def lookup.prog_env(+c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins,
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}) ->
  K.P2({f0 == f : Nt.Fn}, Is.ProgBody(Ss.Program.funs(c_src), ds, top, Re.Nums.trie(ps, ls), m, f, ar, body)):
  +t1 = Is.Program.funs(c_src)
  +ef = prog.funs.eq(c_src)
  +hf2 : {Nt.Fun.find(t1, f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>} =
    (%ef : {Nt.Fun.find(_, f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}; hfind)
  +lu = Is.prog_env.lookup.run(t1, ds, top, Re.Nums.trie(ps, ls), m, f, f0, ar, body, hf2, Is.prog_env.funs_props(c_src, ds, top, ps, ls, m, henv))
  %Equal.sym(List<&2, Nt.Fun>, Ss.Program.funs(c_src), t1, ef) :
    K.P2({f0 == f : Nt.Fn}, Is.ProgBody(_, ds, top, Re.Nums.trie(ps, ls), m, f, ar, body))
  lu

def with.prog_body(+all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins, R: Type,
  lu: K.P2({f0 == f : Nt.Fn}, Is.ProgBody(all_fs, ds, top, n, m, f, ar, body)),
  k: @+at_f: U32 ->
    Re.Place.at(n, f, at_f) ->
    K.Yes(Nat.is_lt(ar, Nt.Fun.limit())) ->
    K.Yes(Nt.Ins.is_valid(body, ar, all_fs, ds, Nt.Fn.depth(f, ds))) ->
    Li.Le(Ex.Out.top(Te.code.Out(body, ar)), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Te.code.Out(body, ar)), n) ->
    F.At(m, 3, at_f, U32.from_nat(ar)) ->
    Bl.Block(Ex.Out.xs(Te.code.Out(body, ar)), n, m, U32.add(at_f, 1),
      U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Te.code.Out(body, ar)))), 2n))) -> R) -> R:
  -t9 = Is.ProgBody(all_fs, ds, top, n, m, f, ar, body)
  -t4 = K.Yes(Nat.is_lt(ar, Nt.Fun.limit()))
  -t3 = K.Yes(Nt.Ins.is_valid(body, ar, all_fs, ds, Nt.Fn.depth(f, ds)))
  {\{Tuple: +at_f2 => +rest => (+out = Te.code.Out(body, ar); -t8 = Is.InstrWordsOk.xs(out, n); -t5 = Li.Le(Ex.Out.top(out), top); +kc = U32.add(U32.add(at_f2, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(out))), 2n)); -t7 = Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f2, 1), kc); -t6 = p2.At(m, at_f2, ar, out, n, kc); -t2 = K.P2(t8, t6); -t1 = K.P2(t3, K.P2(t5, t2)); +hpl_f = K.p2.fst(Re.Place.at(n, f, at_f2), K.P2(t4, t1), rest); +r2 = K.p2.snd(Re.Place.at(n, f, at_f2), K.P2(t4, t1), rest); +hlt_ar = K.p2.fst(t4, t1, r2); +r3 = K.p2.snd(t4, t1, r2); +hvi_f = K.p2.fst(t3, K.P2(t5, t2), r3); +r4 = K.p2.snd(t3, K.P2(t5, t2), r3); +htop_f = K.p2.fst(t5, t2, r4); +r5 = K.p2.snd(t5, t2, r4); +hiw_f = K.p2.fst(t8, t6, r5); +r6 = K.p2.snd(t8, t6, r5); +hfat_f = K.p2.fst(F.At(m, 3, at_f2, U32.from_nat(ar)), t7, r6); +hb_f = K.p2.snd(F.At(m, 3, at_f2, U32.from_nat(ar)), t7, r6); k(at_f2)(hpl_f)(hlt_ar)(hvi_f)(htop_f)(hiw_f)(hfat_f)(hb_f)); \{}} : @pb2: t9 -> R}(K.p2.snd({f0 == f : Nt.Fn}, t9, lu))

def exec.call.arity(ok: Bool, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  eok: {Nat.is_eq(ar, Te.length.of2(ws_args)) == ok : Bool},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: le.of2(d, rest_cs),
  +hves: Yes.all_valid(es, vs),
  +hd_lt: K.Yes(Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d)),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls)),
  +hsi: StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls), m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_callee: @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), Te.from_nat.of2(vs)) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+Fr.length.of2(rest_cs)), 15n) ->
    K.Yes(Nt.Ins.is_valid(body_f, Te.length.of2(ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds))) ->
    Li.Le(Te.length.of2(ws_args), top) ->
    Li.Le(Ex.Out.top(code.Out(body_f, ws_args)), top) ->
    Is.InstrWordsOk(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls), m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+Fr.length.of2(rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+Fr.length.of2(rest_cs), top, False{})),
      U32.from_nat(2n+Fr.length.of2(rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m2) ->
    Li.Le(Te.length.of3(vs, w_out), top) ->
    le.top(d_ins, vs, w_out, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, w_out, r), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.code(d_ins, vs, w_out, r), Re.Nums.trie(ps, ls), m2, U32.add(pc_c, 4), kc_a) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m2, most) ->
    Aw.At(Md.Steps.of3(k2, k1, cfg, most), m2, U32.add(pc_c, 4),
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps.of3(k2, k1, cfg, most), m2, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      +fs = Ss.Program.funs(c_src)
      -t1 = Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d_ins}, vs, Te.of2.of2(ws, gs_r, pg, most), fs)
      out.wrong(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, fs), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%ef : {t1 == Nt.Res.code(Nt.Fun.code.if(_, body_f), b => Nt.Res.then(run.of2(p, b, ws_args, ws, gs_r, pg, most, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))) : Nt.Res}; %hfind : {t1 == Nt.Res.code(Nt.Fun.code(_, Te.length.of2(ws_args)), b => Nt.Res.then(run.of2(p, b, ws_args, ws, gs_r, pg, most, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))) : Nt.Res}; Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Te2.code.find(fs, u, xs0), b => Nt.Res.then(run.of2(p, b, xs0, ws, gs_r, pg, most, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws)))
    case True{} +et:
      +t9 = Re.Nums.trie(ps, ls)
      +t8 = xs.Out(body_f, ws_args)
      +t5 = Ss.Program.funs(c_src)
      +t4: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      +t3: Nt.Ins = Nt.Ins.call{u, es, d_ins}
      +n : Re.Nums = t9
      +t = List.length(&2, Nt.Wd, vs)
      +t6 = Cd.Ins.code(t3, t, r)
      +sp0 = Fr.length.of2(rest_cs)
      +d0 = Cd.Ins.code(d_ins, 1n+t, r)
      +ear = K.eq.nat(ar, Te.length.of2(ws_args), et)
      with.prog_body(t5, ds, top, n, m, Nt.Fn.rt{u}, f0, ar, body_f,
        ExecOut(InsBound(1n+p, t3, t5), 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t3, vs, vs_caller, rest_cs, ws, gs_r, pg, t5, cfg, m, gs, xs, qs, most),
        lookup.prog_env(c_src, ds, top, ps, ls, m, Nt.Fn.rt{u}, f0, ar, body_f, henv, hfind),
        +at_f => hpl_f => hlt_ar => hvi_f => +htop_f => hiw_f => _ => +hb_f =>
          +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, hd_lt)
          +hsp_call : Li.Le(3n+sp0, 16n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, sp0], [Li.f.P(), Li.F{Li.p.V7(), Li.C{15n}}], Li.P{Li.C{3n}, Li.V{2n}}, Li.C{16n}, (hd_le, (hd_sp, {==})))
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+sp0), 15n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, sp0], [Li.f.P(), Li.F{Li.p.V7(), Li.C{15n}}], Li.P{Li.V{0n}, Li.P{Li.C{2n}, Li.V{2n}}}, Li.C{15n}, (hd_le, (hd_sp, {==})))
          +evp = Is.exps.runs.eval(es, vs, ws, gs_r, pg, ws_args, evws)
          +hev = K.p2.snd({Te.length.of2(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +har_top : Li.Le(ar, top) = K.le.trans(ar, Ex.Out.top(Te.code.Out(body_f, ar)), top, Is.out.top.ins_code.ge(body_f, ar, Cd.Out{0, ar, Nil{}}), htop_f)
          +hlen_ws : Li.Le(Te.length.of2(ws_args), top) = (%ear : Li.Le(_, top); har_top)
          +hlim_ws : Li.Le(Te.length.of2(ws_args), 32768n) =
            (%ear : Li.Le(_, 32768n); Li.le([ar], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (K.lt.le(ar, 32768n, hlt_ar), {==})))
          +cg = Is.out.top.call.ge(es, Te.const.fn(u), t, 0n, t, d0)
          +hvs_top1 = K.le.trans(1n+t, Ex.Out.top(t6), top,
            K.p2.fst(Li.Le(1n+t, Ex.Out.top(t6)), Li.Le(Ex.Out.top(d0), Ex.Out.top(t6)), cg), htop_o)
          +ht_d0 = K.le.trans(Ex.Out.top(d0), Ex.Out.top(t6), top,
            K.p2.snd(Li.Le(1n+t, Ex.Out.top(t6)), Li.Le(Ex.Out.top(d0), Ex.Out.top(t6)), cg), htop_o)
          +hiw_d0 = iwo.drop_call(es, Te.const.fn(u), t, 0n, t, d0, n, hiw)
          +co0 = Is.call.put5(es, ws_args, n, top, ws, gs_r, pg, vs, Nil{}, Con{t4, rest_cs}, bank,
            Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, d0, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hsp_call,
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hves, hev, hiw, hsi, Unit{}, hb, at)
          +co : Is.CallOut5(Ct.Exps.budget(es), n, top, ws, gs_r, pg, vs, ws_args, Con{t4, rest_cs}, bank, at_f, t, d0, cfg, m, 4294967295, gs, xs, qs, most) =
            (%number.fn.eq(n, Nt.Fn.rt{u}, at_f, hpl_f) : Is.CallOut5(Ct.Exps.budget(es), n, top, ws, gs_r, pg, vs, ws_args, Con{t4, rest_cs}, bank, _, t, d0, cfg, m, 4294967295, gs, xs, qs, most); co0)
          {\{Tuple: +k12 => \{Tuple: +m12 => \{Tuple: +pc_c2 => \{Tuple: +kc_a2 => \{Tuple: hge1 => \{Tuple: hk1 => \{Tuple: +s3_1 => \{Tuple: hdat_c => \{Tuple: hbd_1 => \{Tuple: hsi_1 => at_1 => (+fs2 = t5; +n2 : Re.Nums = t9; +two = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +d02 = Cd.Ins.code(d_ins, 1n+t2, r); +henv1 = Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m12, s3_1, henv); +kc_f2 = U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, t8)), 2n)); +hvi_f2 : K.Yes(Nt.Ins.is_valid(body_f, Te.length.of2(ws_args), fs2, ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds))) = (%ear : K.Yes(Nt.Ins.is_valid(body_f, _, fs2, ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds))); hvi_f); +htop_f2 : Li.Le(Ex.Out.top(code.Out(body_f, ws_args)), top) = (%ear : Li.Le(Ex.Out.top(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), top); htop_f); +hiw_f2 : Is.InstrWordsOk(t8, n2) = (%ear : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n2); hiw_f); +hb_f2 : Bl.Block(t8, n2, m12, U32.add(at_f, 1), kc_f2) = Bl.block.same3(t8, n2, m, m12, U32.add(at_f, 1), kc_f2, s3_1, (%ear : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n2, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})))), 2n))); hb_f)); +hws_top : Li.Le(Te.length.of2(ws_args), top) = K.le.trans(Te.length.of2(ws_args), Ex.Out.top(code.Out(body_f, ws_args)), top, Is.out.top.ins_code.ge(body_f, Te.length.of2(ws_args), Cd.Out{0, Te.length.of2(ws_args), Nil{}}), htop_f2); sub_f = out.weaken(InsBound(p, body_f, fs2), FnBound(p, fs2), p, n2, top, two, bank, pc_c2, body_f, ws_args, vs, Con{t4, rest_cs}, ws, gs_r, pg, fs2, Md.Steps(k12, cfg, most), m12, gs, xs, qs, most, fn.bound.find(p, fs2, Nt.Fn.rt{u}, f0, ar, body_f, hfind), go_callee(at_f)(pc_c2)(k12)(m12)(kc_f2)(henv1)(hdat_c)(hvs_top1)(hd_sp_f)(hvi_f2)(hws_top)(htop_f2)(hiw_f2)(hb_f2)(hsi_1)(at_1)); out.chain_call(Ct.Exps.budget(es), FnBound(p, fs2), InsBound(1n+p, d_ins, fs2), InsBound(1n+p, t3, fs2), p, n2, top, two, bank_caller, pc_call, t3, body_f, d_ins, vs, ws_args, vs_caller, rest_cs, bank, ws, gs_r, pg, fs2, pc_c2, cfg, k12, m, m12, gs, xs, qs, most, K.le.refl(InsBound(1n+p, t3, fs2)), hge1, hk1, s3_1, +oks => (-t7 = Nt.Ins.run(1n+p, t3, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs2); (%et : {t7 == Nt.Res.code(Nt.Fun.code.if(_, body_f), b2 => Nt.Res.then(Te.run.of2(p, b2, ws_args, ws, gs_r, pg, most, oks, fs2), w2 => s22 => Te2.run.snoc(p, d_ins, vs, w2, s22, fs2))) : Nt.Res}; %hfind : {t7 == Nt.Res.code(Nt.Fun.code(_, Te.length.of2(ws_args)), b2 => Nt.Res.then(Te.run.of2(p, b2, ws_args, ws, gs_r, pg, most, oks, fs2), w2 => s22 => Te2.run.snoc(p, d_ins, vs, w2, s22, fs2))) : Nt.Res}; Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z2 => Nt.Res.words(z2, +xs02 => Nt.Res.code(Te2.code.find(fs2, u, xs02), b2 => Nt.Res.then(Te.run.of2(p, b2, xs02, ws, gs_r, pg, most, oks, fs2), w2 => s22 => Te2.run.snoc(p, d_ins, vs, w2, s22, fs2)))), Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws))), sub_f, +w_out2 => ws22 => gs_r22 => pg22 => k22 => +m22 => gs22 => +s3_2 => hsi2 => at2 => (+elen = Ct.snoc.len(vs, w_out2); +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 3), Mm.Buffers.at(m12, 3), Mm.Buffers.at(m, 3), s3_2, s3_1); +hbd_2 = Bl.block.same3(Ex.Out.xs(d02), n2, m12, m22, U32.add(pc_c2, 4), kc_a2, s3_2, hbd_1); go_d(w_out2)(ws22)(gs_r22)(pg22)(k12)(k22)(m22)(pc_c2)(kc_a2)(gs22)(s3_12)(snoc.valid_le(vs, w_out2, top, hvs_top1))(%Equal.sym(Nat, Te.length.of3(vs, w_out2), 1n+t2, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_d0)(%Equal.sym(Nat, Te.length.of3(vs, w_out2), 1n+t2, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n2); hiw_d0)(%Equal.sym(Nat, Te.length.of3(vs, w_out2), 1n+t2, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n2, m22, U32.add(pc_c2, 4), kc_a2); hbd_2)(hsi2)(at2)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @co2: Is.CallOut5(Ct.Exps.budget(es), t9, top, ws, gs_r, pg, vs, ws_args, Con{t4, rest_cs}, bank, at_f, List.length(&2, Nt.Wd, vs), code.of2(d_ins, vs, r), cfg, m, 4294967295, gs, xs, qs, most) -> ExecOut(InsBound(1n+p, t3, t5), 1n+p, t9, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t3, vs, vs_caller, rest_cs, ws, gs_r, pg, t5, cfg, m, gs, xs, qs, most)}(co))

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
  +hd_sp: le.of2(d, rest_cs),
  +hves: Yes.all_valid(es, vs),
  +hd_lt: K.Yes(Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d)),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls)),
  +hsi: StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.call{u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls), m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_callee: @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), Te.from_nat.of2(vs)) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+Fr.length.of2(rest_cs)), 15n) ->
    K.Yes(Nt.Ins.is_valid(body_f, Te.length.of2(ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds))) ->
    Li.Le(Te.length.of2(ws_args), top) ->
    Li.Le(Ex.Out.top(code.Out(body_f, ws_args)), top) ->
    Is.InstrWordsOk(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls), m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+Fr.length.of2(rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+Fr.length.of2(rest_cs), top, False{})),
      U32.from_nat(2n+Fr.length.of2(rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+m2: Mm.Buffers -> @+pc_c: U32 -> @+kc_a: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m2) ->
    Li.Le(Te.length.of3(vs, w_out), top) ->
    le.top(d_ins, vs, w_out, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, w_out, r), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.code(d_ins, vs, w_out, r), Re.Nums.trie(ps, ls), m2, U32.add(pc_c, 4), kc_a) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m2, most) ->
    Aw.At(Md.Steps.of3(k2, k1, cfg, most), m2, U32.add(pc_c, 4),
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps.of3(k2, k1, cfg, most), m2, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mws emws:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.call{u, es, d_ins}, fs), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.call{u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Te2.code.find(fs, u, xs0), b => Nt.Res.then(run.of2(p, b, xs0, ws, gs_r, pg, most, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)))),
          Nt.Exp.runs(es, vs, ws, gs_r, pg), mws, enone))
    case Some{+ws_args} +evws:
      +t2 = Ss.Program.funs(c_src)
      +t1: Nt.Ins = Nt.Ins.call{u, es, d_ins}
      {\{None: enone2 => (+fs2 = t2; out.wrong(InsBound(1n+p, t1, fs2), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t1, vs, vs_caller, rest_cs, ws, gs_r, pg, fs2, cfg, m, gs, xs, qs, most, (%enone2 : {Nt.Ins.run(1n+p, t1, vs, Te.of2.of2(ws, gs_r, pg, most), fs2) == Nt.Res.code(Nt.Fun.code(_, Te.length.of2(ws_args)), b2 => Nt.Res.then(run.of2(p, b2, ws_args, ws, gs_r, pg, most, fs2), w2 => s22 => Te2.run.snoc(p, d_ins, vs, w2, s22, fs2))) : Nt.Res}; Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z2 => Nt.Res.words(z2, +xs02 => Nt.Res.code(Te2.code.find(fs2, u, xs02), b2 => Nt.Res.then(run.of2(p, b2, xs02, ws, gs_r, pg, most, fs2), w2 => s22 => Te2.run.snoc(p, d_ins, vs, w2, s22, fs2)))), Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws)))); \{Some: \{Nt.Fun: f0 => +ar => +body_f2 => hfind => exec.call.arity(Nat.is_eq(ar, Te.length.of2(ws_args)), p, u, es, d_ins, r, ws_args, f0, ar, body_f2, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d, {==}, evws, hfind, henv, hvs_top, htop_o, hd_sp, hves, hd_lt, hiw, hsi, hb, at, go_callee(ws_args)(body_f2), go_d); \{}}; \{}}} : @mf2: Maybe<&2, Nt.Fun> -> @emf2: {Nt.Fun.find(t2, Nt.Fn.rt{u}) == mf2 : Maybe<&2, Nt.Fun>} -> ExecOut(InsBound(1n+p, t1, t2), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t1, vs, vs_caller, rest_cs, ws, gs_r, pg, t2, cfg, m, gs, xs, qs, most)}(Nt.Fun.find(t2, Nt.Fn.rt{u}), {==})

# 3.14 exec.fix
def ins.run.fix.none(nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins,
  +ls: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>,
  h: {Te.run.run(o, x, ls, ws, gs_r, pg, y) == None{} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(nf, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, Nt.State{ws, gs_r, pg, max, oks}, fs) == Nt.Res.wrong{} : Nt.Res}:
  match nf:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, ls, ws, gs_r, pg), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Nt.State{ws, gs_r, pg, max, oks}, fs), u0 => Nt.Res.more{}),
        Te.run.run(o, x, ls, ws, gs_r, pg, y), None{}, h)
    case 1n+p:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, ls, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Nt.State{ws, gs_r, pg, max, oks}, fs),
        u0 => Nt.Res.words(Nt.Exp.runs(es, ls, ws, gs_r, pg), +ws0 => Nt.Res.code(Te2.code.find(fs, u, ws0), b => Nt.Res.need(Te3.run.State(p, b, ws0, ws, gs_r, pg, max, oks, fs), w => s2 => Te2.run.snoc(p, d, ls, w, s2, fs))))),
        Te.run.run(o, x, ls, ws, gs_r, pg, y), None{}, h)

def ins.run.fix.true(nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins,
  +ls: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>,
  h: {Te.run.run(o, x, ls, ws, gs_r, pg, y) == Some{True{}} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(nf, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, Nt.State{ws, gs_r, pg, max, oks}, fs) ==
   Nt.Res.word(Nt.Exp.run(a, ls, ws, gs_r, pg), w => Nt.Ins.run(nf, d, Nt.Wds.snoc(ls, w), Nt.State{ws, gs_r, pg, max, oks}, fs)) : Nt.Res}:
  match nf:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, ls, ws, gs_r, pg), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Nt.State{ws, gs_r, pg, max, oks}, fs), u0 => Nt.Res.more{}),
        Te.run.run(o, x, ls, ws, gs_r, pg, y), Some{True{}}, h)
    case 1n+p:
      Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, ls, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Nt.State{ws, gs_r, pg, max, oks}, fs),
        u0 => Nt.Res.words(Nt.Exp.runs(es, ls, ws, gs_r, pg), +ws0 => Nt.Res.code(Te2.code.find(fs, u, ws0), b => Nt.Res.need(Te3.run.State(p, b, ws0, ws, gs_r, pg, max, oks, fs), w => s2 => Te2.run.snoc(p, d, ls, w, s2, fs))))),
        Te.run.run(o, x, ls, ws, gs_r, pg, y), Some{True{}}, h)

def exec.fix.true.step2(+nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out, +wa: Nt.Wd,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +k_t: Nat, +m: Mm.Buffers, +m_t: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk_t: L.Le(k_t, Ex.add.budget(x, y)), +s3_t: Bl.Same3(m, m_t),
  +et_st: {Te.run.run(o, x, vs, ws, gs_r, pg, y) == Some{True{}} : Maybe<&2, Bool>},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{wa} : Maybe<&2, Nt.Wd>},
  +htop: Li.Le(1n, top), +hvs_top1: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of22(rest_cs),
  +ht_q0: Li.Le(Ex.Out.top(code.of2(d_ins, vs, r)), top),
  +hiw_q0: Is.InstrWordsOk(Ex.Out.xs(code.of2(d_ins, vs, r)), n),
  st_a: Is.Step5(Ex.Exp.budget(a), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
    Cd.Go(count.of2(d_ins, vs, r),
      Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
          Put.return(d_ins, vs, r)))),
    Md.Steps(k_t, cfg, most), m_t, 4294967295, gs, xs, qs, most),
  go_d: @+k_all: Nat -> @+m_d: Mm.Buffers -> @+pc_d: U32 -> @+kc_d: U32 ->
    Bl.Same3(m, m_d) ->
    Li.Le(Te.length.of3(vs, wa), top) ->
    le.top(d_ins, vs, wa, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, wa, r), n) ->
    Bl.Block(xs.code(d_ins, vs, wa, r), n, m_d, pc_d, kc_d) ->
    StateInv.snoc(n, top, ws, gs_r, pg, most, vs, wa, pc_call, bank_caller, vs_caller, rest_cs, bank, m_d) ->
    Aw.At(Md.Steps(k_all, cfg, most), m_d, pc_d,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k_all, cfg, most), m_d, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  (+k_a, (+m_a, (+pc_a, (+kc_a, (+hk_a, (+s3_a, (+hb_a, (+hsi_a, at_a)))))))) = st_a
  +t7 = Md.Steps.of3(k_a, k_t, cfg, most)
  +t3: Nt.Ins = Nt.Ins.fix{o, x, y, a, u, es, d_ins}
  +t2: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
  +t = List.length(&2, Nt.Wd, vs)
  +bt = Ex.add.budget(x, y)
  +q0 = Cd.Ins.code(d_ins, 1n+t, r)
  +t6 = Cd.Out.count(q0)
  +p1 = Te.Put.return(q0)
  +tr = Te.Test.eq(t, q0, p1)
  +t10 = Cd.Call.put(es, Te.const.fn(u), t, 0n, t, tr)
  +m0 = t10
  +t4 = Ex.JumpTarget(pc_a, Cd.Out.count(Cd.Go(t6, m0)), t6)
  pmq = Ex.peel.trans(m0, tr, q0, Ex.peel.of(tr, t10, Mk.call(tr, es, Te.const.fn(u), t, 0n, t, tr, Mk.refl(tr))),
    Ex.peel.trans(tr, p1, q0, Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), t6, p1),
      Ex.peel.put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)))
  +vs2 = Nt.Wds.snoc(vs, wa)
  -t8 = List.length(&2, Nt.Wd, vs2)
  -t1 = Is.Step5(2n, n, top, ws, gs_r, pg, vs2, Con{t2, rest_cs}, bank, q0, t7, m_a, 4294967295, gs, xs, qs, most)
  +elen = Ct.snoc.len(vs, wa)
  +hvs2 = snoc.valid_le(vs, wa, top, hvs_top1)
  {\{Tuple: +k0 => (-t5 = Md.Steps.Steps2(k0, k_a, k_t, cfg, most); \{Tuple: +m12 => \{Tuple: +pc1 => \{Tuple: +kc13 => \{Tuple: hk0 => \{Tuple: s32 => \{Tuple: hb => \{Tuple: hsi => at => (+k_ta = Nat.add(k_t, k_a); +k_all = Nat.add(k_ta, k0); -t9 = Md.Steps(k_all, cfg, most); +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m12, 3), Mm.Buffers.at(m_a, 3), Mm.Buffers.at(m, 3), s32, (%s3_t : {Mm.Buffers.at(m_a, 3) == _ : Maybe<&2, Mm.Buffer>}; s3_a)); +estep : {t9 == t5 : Md.Cfg} = Equal.trans(Md.Cfg, t9, Md.Steps.of3(k0, k_ta, cfg, most), t5, Hs.steps.add(k_ta, k0, cfg, most), (%Hs.steps.add(k_t, k_a, cfg, most) : {Md.Steps.of3(k0, k_ta, cfg, most) == Md.Steps(k0, _, most) : Md.Cfg}; {==})); +b1 = Nat.add(bt, Nat.add(Ex.Exp.budget(a), 2n)); +hk_all : L.Le(k_all, b1) = Li.le([k_t, bt, k_a, Ex.Exp.budget(a), k0], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}, Li.F{Li.V{4n}, Li.C{2n}}], Li.P{Li.P{Li.V{0n}, Li.V{2n}}, Li.V{4n}}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{2n}}}, (hk_t, (hk_a, (hk0, {==})))); +ba2 = Nat.add(Ex.Exp.budget(a), 2n); +b_cal = Nat.add(Ct.Exps.budget(es), Nat.add(FnBoundPrev(nf, fs), 4n)); +hle : L.Le(Nat.add(b1, InsBound(nf, d_ins, fs)), InsBound(nf, t3, fs)) = Li.le([bt, ba2, Nat.max(ba2, b_cal), InsBound(nf, d_ins, fs)], [Li.F{Li.V{1n}, Li.V{2n}}], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{3n}}, Li.P{Li.V{0n}, Li.P{Li.V{2n}, Li.V{3n}}}, (A.max.l(ba2, b_cal), {==})); +at_all : at.Steps(k_all, cfg, most, m12, pc1, rest_cs, top, bank, gs, xs, qs) = (%Equal.sym(Md.Cfg, t9, t5, estep) : Aw.At(_, m12, pc1, Fr.from_nat.of23(rest_cs, top, bank), Fr.from_nat.of22(rest_cs, top, bank), Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs); at); out.lift(b1, InsBound(nf, d_ins, fs), InsBound(nf, t3, fs), nf, nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t3, d_ins, vs, vs2, vs_caller, rest_cs, ws, ws, gs_r, gs_r, pg, pg, fs, cfg, k_all, m, m12, gs, xs, qs, most, hle, hk_all, s3_all, Li.le([nf, k_all], [], Li.V{0n}, Li.P{Li.V{1n}, Li.V{0n}}, {==}), +oks => (%eva : {Nt.Ins.run(nf, t3, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs) == Nt.Res.word(_, w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Te.of3.of2(ws, gs_r, pg, most, oks), fs)) : Nt.Res}; ins.run.fix.true(nf, o, x, y, a, u, es, d_ins, vs, ws, gs_r, pg, U32.to_nat(most), oks, fs, et_st)), go_d(k_all)(m12)(pc1)(kc13)(s3_all)(hvs2)(%Equal.sym(Nat, t8, 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_q0)(%Equal.sym(Nat, t8, 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_q0)(%Equal.sym(Nat, t8, 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m12, pc1, kc13); hb)(hsi)(at_all))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @st2: t1 -> ExecOut(InsBound(nf, t3, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t3, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)}((+two = U32.from_nat(Nat.double(top)); {\{Tuple: k => \{Tuple: +m1 => \{Tuple: hk => \{Tuple: +s3 => \{Tuple: sm => \{Tuple: _ => \{Tuple: _ => \{Tuple: hi1 => at1 => (+two2 = U32.from_nat(Nat.double(top)); +go_o = Cd.Go(t6, m0); +hsi1 = Is.state_inv.of_exp(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs2, vs2, Con{t2, rest_cs}, bank, m_a, m1, most, sm, hi1, hsi_a); +hb1 = Bl.block.same3(Ex.Out.xs(go_o), n, m_a, m1, pc_a, kc_a, s3, hb_a); pgq = Ex.peel.trans(go_o, m0, q0, Ex.peel.go(t6, m0), pmq); {\{Tuple: kc1 => hbq1 => (k, (m1, (t4, (kc1, (hk, (s3, (hbq1, (hsi1, at1)))))))); \{}} : @peeled2: Sigma<&2, &2, U32, kc12 => Bl.Block(Ex.Out.xs(q0), n, m1, t4, kc12)> -> t1}(pgq(n)(m1)(pc_a)(kc_a)(hb1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @jr2: Ex.JumpRes(n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs2, Con{t2, rest_cs}, bank, t4, 2n, t7, m_a, 4294967295, gs, xs, qs, most) -> t1}(Ex.go.step(t6, m0, n, top, two, Te.of2.of2(ws, gs_r, pg, most), vs2, Con{t2, rest_cs}, bank, t7, m_a, pc_a, kc_a, 4294967295, gs, xs, qs, most, Is.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs2, Con{t2, rest_cs}, bank, m_a, most, hsi_a), hvs2, htop, hsp, Is.state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs2, Con{t2, rest_cs}, bank, m_a, most, hsi_a), hb_a, at_a))))

def exec.fix.true(ma: Maybe<&2, Nt.Wd>, +nf: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  +cfg: Md.Cfg, +k_t: Nat, +m: Mm.Buffers, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  ema: {Nt.Exp.run(a, vs, ws, gs_r, pg) == ma : Maybe<&2, Nt.Wd>},
  +hk_t: L.Le(k_t, Ex.add.budget(x, y)), +s3_t: Bl.Same3(m, m_t),
  +et_st: {Te.run.run(o, x, vs, ws, gs_r, pg, y) == Some{True{}} : Maybe<&2, Bool>},
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: Yes.is_valid(a, vs),
  +ht_h0: Li.Le(Ex.Out.top(Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
    Cd.Go(count.of2(d_ins, vs, r),
      Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
          Put.return(d_ins, vs, r)))))), top),
  +hiw_h0: Is.InstrWordsOk(Ex.Out.xs(Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
    Cd.Go(count.of2(d_ins, vs, r),
      Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
          Put.return(d_ins, vs, r)))))), n),
  +hsi_t: StateInv.Saved(n, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m_t),
  hb_t: Bl.Block(Ex.Out.xs(Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
    Cd.Go(count.of2(d_ins, vs, r),
      Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
          Put.return(d_ins, vs, r)))))), n, m_t, pc_t, kc_t),
  at_t: Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
    Fr.from_nat.of23(rest_cs, top, bank),
    Fr.from_nat.of22(rest_cs, top, bank),
    Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_d: @+wa: Nt.Wd -> @+k_all: Nat -> @+m_d: Mm.Buffers -> @+pc_d: U32 -> @+kc_d: U32 ->
    Bl.Same3(m, m_d) ->
    Li.Le(Te.length.of3(vs, wa), top) ->
    le.top(d_ins, vs, wa, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, wa, r), n) ->
    Bl.Block(xs.code(d_ins, vs, wa, r), n, m_d, pc_d, kc_d) ->
    StateInv.snoc(n, top, ws, gs_r, pg, most, vs, wa, pc_call, bank_caller, vs_caller, rest_cs, bank, m_d) ->
    Aw.At(Md.Steps(k_all, cfg, most), m_d, pc_d,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, ws, gs_r, pg, fs, Md.Steps(k_all, cfg, most), m_d, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most):
  match ma ema:
    case None{} enone:
      +t1: Nt.Ins = Nt.Ins.fix{o, x, y, a, u, es, d_ins}
      out.wrong(InsBound(nf, t1, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t1, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%enone : {Nt.Ins.run(nf, t1, vs, Te.of2.of2(ws, gs_r, pg, most), fs) == Nt.Res.word(_, w => Nt.Ins.run(nf, d_ins, Nt.Wds.snoc(vs, w), Te.of2.of2(ws, gs_r, pg, most), fs)) : Nt.Res}; ins.run.fix.true(nf, o, x, y, a, u, es, d_ins, vs, ws, gs_r, pg, U32.to_nat(most), Nil{}, fs, et_st)))
    case Some{+wa} +eva:
      +t = List.length(&2, Nt.Wd, vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +p1 = Te.Put.return(q0)
      +t3: Cd.Instr = Cd.Instr{Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), 0, Cd.Far(Cd.Out.count(q0), p1)}
      +tr = Te.Test.eq(t, q0, p1)
      +m0 = Cd.Call.put(es, Te.const.fn(u), t, 0n, t, tr)
      +gm = Cd.Go(Cd.Out.count(q0), m0)
      -t4 = Li.Le(Ex.Out.top(gm), Ex.top.put(a, t, gm))
      -t2 = Is.Step5(Ex.Exp.budget(a), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, gm, Md.Steps(k_t, cfg, most), m_t, 4294967295, gs, xs, qs, most)
      +ht_exp = Ex.out.top.exp(a, t, t, gm)
      +hvs_top1 = K.le.trans(1n+t, Ex.top.put(a, t, gm), top, K.p2.fst(Li.Le(1n+t, Ex.top.put(a, t, gm)), t4, ht_exp), ht_h0)
      +ht_gm = K.le.trans(Ex.Out.top(gm), Ex.top.put(a, t, gm), top, K.p2.snd(Li.Le(1n+t, Ex.top.put(a, t, gm)), t4, ht_exp), ht_h0)
      +ht_m0 : Li.Le(Ex.Out.top(m0), top) = (%Ex.out.top.ins(m0, Te.Instr.go(q0, m0)) : Li.Le(_, top); ht_gm)
      +ht_tr = K.le.trans(Ex.Out.top(tr), Ex.Out.top(m0), top,
        K.p2.snd(Li.Le(1n+t, Ex.Out.top(m0)), Ex.le.top(tr, m0), Is.out.top.call.ge(es, Te.const.fn(u), t, 0n, t, tr)), ht_m0)
      +ht_p1 : Li.Le(Ex.Out.top(p1), top) = (%Ex.out.top.ins(p1, t3) : Li.Le(_, top); ht_tr)
      +ht_q0 : Li.Le(Ex.Out.top(q0), top) = (%Ex.out.top.ins(q0, Te.Instr.return()) : Li.Le(_, top); ht_p1)
      +st_p = Is.step.let(n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, a, wa, gm, Md.Steps(k_t, cfg, most), m_t, pc_t, kc_t, 4294967295, gs, xs, qs, most, t,
        hvs_top, ht_h0, hsp, hbool, hu, hva, eva, hiw_h0, hsi_t, hb_t, at_t)
      +hiw_gm = K.p2.fst(Is.InstrWordsOk.xs(gm, n), t2, st_p)
      +st_a = K.p2.snd(Is.InstrWordsOk.xs(gm, n), t2, st_p)
      +hiw_m0 = iwo.drop_ins(m0, Te.Instr.go(q0, m0), n, hiw_gm)
      +hiw_tr = iwo.drop_call(es, Te.const.fn(u), t, 0n, t, tr, n, hiw_m0)
      +hiw_p1 = iwo.drop_ins(p1, t3, n, hiw_tr)
      +hiw_q0 = iwo.drop_ins(q0, Te.Instr.return(), n, hiw_p1)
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
  +hk_t: L.Le(k_t, Ex.add.budget(x, y)), +s3_t: Bl.Same3(m, m_t),
  +ef_st: {Te.run.run(o, x, vs, ws, gs_r, pg, y) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +ear_eq: K.Yes(Nat.is_eq(ar, Te.length.of2(ws_args))),
  +ear: {ar == Te.length.of2(ws_args) : Nat},
  +hpl_f: Re.Place.at(Re.Nums.trie(ps, ls), Nt.Fn.rt{u}, at_f),
  +hvi_f: K.Yes(Nt.Ins.is_valid(body_f, ar, Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds))),
  +htop_f: Li.Le(Ex.Out.top(Te.code.Out(body_f, ar)), top),
  +hiw_f: Is.InstrWordsOk(Ex.Out.xs(Te.code.Out(body_f, ar)), Re.Nums.trie(ps, ls)),
  +hb_f: Bl.Block(Ex.Out.xs(Te.code.Out(body_f, ar)), Re.Nums.trie(ps, ls), m_t, U32.add(at_f, 1),
    U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Te.code.Out(body_f, ar)))), 2n))),
  +hvs_top1: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hvc_top: Li.Le(1n+Te.length.of2(vs_caller), top),
  +hsp: Fr.le.of22(rest_cs),
  +ht_q0: Li.Le(Ex.Out.top(code.of2(d_ins, vs, r)), top),
  +hiw_q0: Is.InstrWordsOk(Ex.Out.xs(code.of2(d_ins, vs, r)), Re.Nums.trie(ps, ls)),
  +hd_sp_f: Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+Fr.length.of2(rest_cs)), 15n),
  +henv_t: Ss.ProgEnv(c_src, ds, top, ps, ls, m_t),
  hdat_t: F.At(m_t, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  co: Is.CallOut5(Ct.Exps.budget(es), Re.Nums.trie(ps, ls), top, ws, gs_r, pg, vs, ws_args,
    Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, at_f, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
      Put.return(d_ins, vs, r)),
    Md.Steps(k_t, cfg, most), m_t, 4294967295, gs, xs, qs, most),
  go_callee: @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), Te.from_nat.of2(vs)) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+Fr.length.of2(rest_cs)), 15n) ->
    K.Yes(Nt.Ins.is_valid(body_f, Te.length.of2(ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds))) ->
    Li.Le(Te.length.of2(ws_args), top) ->
    Li.Le(Ex.Out.top(code.Out(body_f, ws_args)), top) ->
    Is.InstrWordsOk(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls), m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps.of3(k1, k_t, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+Fr.length.of2(rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+Fr.length.of2(rest_cs), top, False{})),
      U32.from_nat(2n+Fr.length.of2(rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps.of3(k1, k_t, cfg, most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m3) ->
    Li.Le(Te.length.of3(vs, w_out), top) ->
    le.top(d_ins, vs, w_out, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, w_out, r), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.code(d_ins, vs, w_out, r), Re.Nums.trie(ps, ls), m3, pc3, kc3) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m3, most) ->
    Aw.At(Md.Steps.Steps22(k3, k2, k1, k_t, cfg, most), m3, pc3,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps.Steps22(k3, k2, k1, k_t, cfg, most), m3, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  (+k1, (+m1, (+pc_c, (+kc_tr, (+hge1, (+hk1, (+s3_1, (hdat_c, (hb_tr1, (hsi_1, at_1)))))))))) = co
  +t3 = xs.Out(body_f, ws_args)
  +t1: Nt.Ins = Nt.Ins.fix{o, x, y, a, u, es, d_ins}
  +fs = Ss.Program.funs(c_src)
  +n : Re.Nums = Re.Nums.trie(ps, ls)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +q0 = Cd.Ins.code(d_ins, 1n+t, r)
  +bt = Ex.add.budget(x, y)
  +b_rem = Nat.add(Nat.max(Nat.add(Ex.Exp.budget(a), 2n), Nat.add(Ct.Exps.budget(es), Nat.add(FnBound(p, fs), 4n))), InsBound(1n+p, d_ins, fs))
  +henv1 = Ss.prog_env.same3(c_src, ds, top, ps, ls, m_t, m1, s3_1, henv_t)
  +hdat_1 = dat.same3(m_t, m1, pc_call, vs_caller, s3_1, hdat_t)
  +kc_f = U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, t3)), 2n))
  +hvi_f2 : K.Yes(Nt.Ins.is_valid(body_f, Te.length.of2(ws_args), fs, ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds))) =
    (%ear : K.Yes(Nt.Ins.is_valid(body_f, _, fs, ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds))); hvi_f)
  +htop_f2 : Li.Le(Ex.Out.top(code.Out(body_f, ws_args)), top) =
    (%ear : Li.Le(Ex.Out.top(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), top); htop_f)
  +hiw_f2 : Is.InstrWordsOk(t3, n) =
    (%ear : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n); hiw_f)
  +hb_f2 : Bl.Block(t3, n, m1, U32.add(at_f, 1), kc_f) =
    Bl.block.same3(t3, n, m_t, m1, U32.add(at_f, 1), kc_f, s3_1,
      (%ear : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n, m_t, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})))), 2n))); hb_f))
  +hws_top : Li.Le(Te.length.of2(ws_args), top) =
    K.le.trans(Te.length.of2(ws_args), Ex.Out.top(code.Out(body_f, ws_args)), top,
      Is.out.top.ins_code.ge(body_f, Te.length.of2(ws_args), Cd.Out{0, Te.length.of2(ws_args), Nil{}}), htop_f2)
  sub_f = out.weaken(InsBound(p, body_f, fs), FnBound(p, fs), p, n, top, two, bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, fs, Md.Steps.of3(k1, k_t, cfg, most), m1, gs, xs, qs, most,
    fn.bound.find(p, fs, Nt.Fn.rt{u}, f0, ar, body_f, hfind),
    go_callee(pc_c)(k1)(m1)(kc_f)(henv1)(hdat_c)(hvs_top1)(hd_sp_f)(hvi_f2)(hws_top)(htop_f2)(hiw_f2)(hb_f2)(hsi_1)(at_1))
  +ba2 = Nat.add(Ex.Exp.budget(a), 2n)
  +b_cf = Nat.add(Ct.Exps.budget(es), Nat.add(FnBound(p, fs), 4n))
  +hle_rem : L.Le(Nat.add(Ct.Exps.budget(es), Nat.add(FnBound(p, fs), Nat.add(4n, InsBound(1n+p, d_ins, fs)))), b_rem) =
    Li.le([Ct.Exps.budget(es), FnBound(p, fs), Nat.max(ba2, b_cf), InsBound(1n+p, d_ins, fs)], [Li.F{Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.C{4n}}}, Li.V{2n}}], Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.C{4n}, Li.V{3n}}}}, Li.P{Li.V{2n}, Li.V{3n}}, (A.max.r(ba2, b_cf), {==}))
  sub_rem = out.chain_fix(Ct.Exps.budget(es), FnBound(p, fs), InsBound(1n+p, d_ins, fs), b_rem,
    p, n, top, bank_caller, pc_call, t1, body_f, d_ins, q0,
    vs, ws_args, vs_caller, rest_cs, bank, ws, gs_r, pg, fs, pc_c, kc_tr, Md.Steps(k_t, cfg, most), k1, m_t, m1, gs, xs, qs, most,
    hle_rem, hge1, hk1, s3_1, hvs_top1, hvc_top, hsp,
    prog_env.bools(c_src, ds, top, ps, ls, m_t, henv_t), prog_env.inj(c_src, ds, top, ps, ls, m_t, henv_t),
    hdat_1, hb_tr1,
    +oks =>
      (-t2 = Nt.Ins.run(1n+p, t1, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs); (%ear_eq : {t2 == Nt.Res.code(Nt.Fun.code.if(_, body_f), b => Nt.Res.need(Te.run.of2(p, b, ws_args, ws, gs_r, pg, most, oks, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))) : Nt.Res}; %hfind : {t2 == Nt.Res.code(Nt.Fun.code(_, Te.length.of2(ws_args)), b => Nt.Res.need(Te.run.of2(p, b, ws_args, ws, gs_r, pg, most, oks, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))) : Nt.Res}; %evws : {t2 == Nt.Res.words(_, +xs0 => Nt.Res.code(Te2.code.find(fs, u, xs0), b => Nt.Res.need(Te.run.of2(p, b, xs0, ws, gs_r, pg, most, oks, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)))) : Nt.Res}; Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), Te.of3.of2(ws, gs_r, pg, most, oks), fs),
          u0 => Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Te2.code.find(fs, u, xs0), b => Nt.Res.need(Te.run.of2(p, b, xs0, ws, gs_r, pg, most, oks, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))))),
          Te.run.run(o, x, vs, ws, gs_r, pg, y), Some{False{}}, ef_st))),
    sub_f,
    +w_out => ws2 => gs_r2 => pg2 => k2 => k3 => +m2 => +m3 => +pc3 => +kc3 => gs2 => s3_2 => s3_3 => hsi3 => hb3 => at3 =>
      +elen = Ct.snoc.len(vs, w_out)
      +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3,
        (%s3_t : {Mm.Buffers.at(m2, 3) == _ : Maybe<&2, Mm.Buffer>}; %s3_1 : {Mm.Buffers.at(m2, 3) == _ : Maybe<&2, Mm.Buffer>}; s3_2))
      go_d(w_out)(ws2)(gs_r2)(pg2)(k1)(k2)(k3)(m3)(pc3)(kc3)(gs2)(s3_all)(snoc.valid_le(vs, w_out, top, hvs_top1))(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, elen) : Li.Le(Ex.Out.top(Cd.Ins.code(d_ins, _, r)), top); ht_q0)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, elen) : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n); hiw_q0)(%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, elen) : Bl.Block(Ex.Out.xs(Cd.Ins.code(d_ins, _, r)), n, m3, pc3, kc3); hb3)(hsi3)(at3))
  out.lift(bt, b_rem, InsBound(1n+p, t1, fs), 1n+p, 1n+p, n, top, two, bank_caller, pc_call,
    t1, t1, vs, vs, vs_caller, rest_cs, ws, ws, gs_r, gs_r, pg, pg, fs,
    cfg, k_t, m, m_t, gs, xs, qs, most, K.le.refl(InsBound(1n+p, t1, fs)), hk_t, s3_t,
    Li.le([k_t, p], [], Li.P{Li.C{1n}, Li.V{1n}}, Li.p.P(), {==}),
    oks => {==}, sub_rem)

def exec.fix.false.arity(ok: Bool, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +k_t: Nat, +m: Mm.Buffers, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  eok: {Nat.is_eq(ar, Te.length.of2(ws_args)) == ok : Bool},
  +hk_t: L.Le(k_t, Ex.add.budget(x, y)), +s3_t: Bl.Same3(m, m_t),
  +ef_st: {Te.run.run(o, x, vs, ws, gs_r, pg, y) == Some{False{}} : Maybe<&2, Bool>},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +henv_t: Ss.ProgEnv(c_src, ds, top, ps, ls, m_t),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvc_top: Li.Le(1n+Te.length.of2(vs_caller), top),
  +hd_sp: le.of2(d, rest_cs),
  +hves: Yes.all_valid(es, vs),
  +hd_lt: K.Yes(Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d)),
  +ht_m0: Li.Le(Ex.Out.top(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
      Put.return(d_ins, vs, r)))), top),
  +hiw_m0: Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
      Put.return(d_ins, vs, r)))), Re.Nums.trie(ps, ls)),
  hdat_t: F.At(m_t, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  +hsi_t: StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m_t),
  hb_t: Bl.Block(Ex.Out.xs(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
      Put.return(d_ins, vs, r)))), Re.Nums.trie(ps, ls), m_t, pc_t, kc_t),
  at_t: Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
    Fr.from_nat.of23(rest_cs, top, bank),
    Fr.from_nat.of22(rest_cs, top, bank),
    Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), Te.from_nat.of2(vs)) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+Fr.length.of2(rest_cs)), 15n) ->
    K.Yes(Nt.Ins.is_valid(body_f, Te.length.of2(ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds))) ->
    Li.Le(Te.length.of2(ws_args), top) ->
    Li.Le(Ex.Out.top(code.Out(body_f, ws_args)), top) ->
    Is.InstrWordsOk(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls), m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps.of3(k1, k_t, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+Fr.length.of2(rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+Fr.length.of2(rest_cs), top, False{})),
      U32.from_nat(2n+Fr.length.of2(rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps.of3(k1, k_t, cfg, most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m3) ->
    Li.Le(Te.length.of3(vs, w_out), top) ->
    le.top(d_ins, vs, w_out, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, w_out, r), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.code(d_ins, vs, w_out, r), Re.Nums.trie(ps, ls), m3, pc3, kc3) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m3, most) ->
    Aw.At(Md.Steps.Steps22(k3, k2, k1, k_t, cfg, most), m3, pc3,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps.Steps22(k3, k2, k1, k_t, cfg, most), m3, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      +t2: Nt.Ins = Nt.Ins.fix{o, x, y, a, u, es, d_ins}
      +fs = Ss.Program.funs(c_src)
      -t1 = Nt.Ins.run(1n+p, t2, vs, Te.of2.of2(ws, gs_r, pg, most), fs)
      out.wrong(InsBound(1n+p, t2, fs), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%ef : {t1 == Nt.Res.code(Nt.Fun.code.if(_, body_f), b => Nt.Res.need(run.of2(p, b, ws_args, ws, gs_r, pg, most, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))) : Nt.Res}; %hfind : {t1 == Nt.Res.code(Nt.Fun.code(_, Te.length.of2(ws_args)), b => Nt.Res.need(run.of2(p, b, ws_args, ws, gs_r, pg, most, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))) : Nt.Res}; %evws : {t1 == Nt.Res.words(_, +xs0 => Nt.Res.code(Te2.code.find(fs, u, xs0), b => Nt.Res.need(run.of2(p, b, xs0, ws, gs_r, pg, most, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)))) : Nt.Res}; Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), Te.of2.of2(ws, gs_r, pg, most), fs),
            u0 => Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Te2.code.find(fs, u, xs0), b => Nt.Res.need(run.of2(p, b, xs0, ws, gs_r, pg, most, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))))),
            Te.run.run(o, x, vs, ws, gs_r, pg, y), Some{ok}, ef_st)))
    case True{} +et:
      +t5 = Md.Steps(k_t, cfg, most)
      +t4: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      +n : Re.Nums = Re.Nums.trie(ps, ls)
      +t = List.length(&2, Nt.Wd, vs)
      +sp0 = Fr.length.of2(rest_cs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +p1 = Te.Put.return(q0)
      +t3: Cd.Instr = Cd.Instr{Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), 0, Cd.Far(Cd.Out.count(q0), p1)}
      +tr = Te.Test.eq(t, q0, p1)
      +m0 = Cd.Call.put(es, Te.const.fn(u), t, 0n, t, tr)
      +ear = K.eq.nat(ar, Te.length.of2(ws_args), et)
      with.prog_body(Ss.Program.funs(c_src), ds, top, n, m_t, Nt.Fn.rt{u}, f0, ar, body_f,
        ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, n, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most),
        lookup.prog_env(c_src, ds, top, ps, ls, m_t, Nt.Fn.rt{u}, f0, ar, body_f, henv_t, hfind),
        +at_f => +hpl_f => hlt_ar => hvi_f => +htop_f => hiw_f => _ => +hb_f =>
          +hd_le = K.lt.le(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, hd_lt)
          +hsp_call : Li.Le(3n+sp0, 16n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, sp0], [Li.f.P(), Li.F{Li.p.V7(), Li.C{15n}}], Li.P{Li.C{3n}, Li.V{2n}}, Li.C{16n}, (hd_le, (hd_sp, {==})))
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+sp0), 15n) =
            Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds), d, sp0], [Li.f.P(), Li.F{Li.p.V7(), Li.C{15n}}], Li.P{Li.V{0n}, Li.P{Li.C{2n}, Li.V{2n}}}, Li.C{15n}, (hd_le, (hd_sp, {==})))
          +evp = Is.exps.runs.eval(es, vs, ws, gs_r, pg, ws_args, evws)
          +hev = K.p2.snd({Te.length.of2(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +har_top : Li.Le(ar, top) = K.le.trans(ar, Ex.Out.top(Te.code.Out(body_f, ar)), top, Is.out.top.ins_code.ge(body_f, ar, Cd.Out{0, ar, Nil{}}), htop_f)
          +hlen_ws : Li.Le(Te.length.of2(ws_args), top) = (%ear : Li.Le(_, top); har_top)
          +hlim_ws : Li.Le(Te.length.of2(ws_args), 32768n) =
            (%ear : Li.Le(_, 32768n); Li.le([ar], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (K.lt.le(ar, 32768n, hlt_ar), {==})))
          +cg = Is.out.top.call.ge(es, Te.const.fn(u), t, 0n, t, tr)
          +hvs_top1 = K.le.trans(1n+t, Ex.Out.top(m0), top, Ex.fst.top(t, m0, tr, cg), ht_m0)
          +ht_tr = K.le.trans(Ex.Out.top(tr), Ex.Out.top(m0), top, Ex.snd.Le(t, m0, tr, cg), ht_m0)
          +ht_p1 : Li.Le(Ex.Out.top(p1), top) = (%Ex.out.top.ins(p1, t3) : Li.Le(_, top); ht_tr)
          +ht_q0 : Li.Le(Ex.Out.top(q0), top) = (%Ex.out.top.ins(q0, Te.Instr.return()) : Li.Le(_, top); ht_p1)
          +hiw_tr = iwo.drop_call(es, Te.const.fn(u), t, 0n, t, tr, n, hiw_m0)
          +hiw_p1 = iwo.drop_ins(p1, t3, n, hiw_tr)
          +hiw_q0 = iwo.drop_ins(q0, Te.Instr.return(), n, hiw_p1)
          +co0 = Is.call.put5(es, ws_args, n, top, ws, gs_r, pg, vs, Nil{}, Con{t4, rest_cs}, bank,
            Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}, t, t, tr, t5, m_t, pc_t, kc_t, 4294967295, gs, xs, qs, most, t,
            prog_env.top1(c_src, ds, top, ps, ls, m_t, henv_t), K.le.refl(t), hvs_top, ht_m0, hlen_ws, hlim_ws, hsp_call,
            prog_env.bools(c_src, ds, top, ps, ls, m_t, henv_t), prog_env.inj(c_src, ds, top, ps, ls, m_t, henv_t),
            hves, hev, hiw_m0, hsi_t, Unit{}, hb_t, at_t)
          +co : Is.CallOut5(Ct.Exps.budget(es), n, top, ws, gs_r, pg, vs, ws_args, Con{t4, rest_cs}, bank, at_f, t, tr, t5, m_t, 4294967295, gs, xs, qs, most) =
            (%number.fn.eq(n, Nt.Fn.rt{u}, at_f, hpl_f) : Is.CallOut5(Ct.Exps.budget(es), n, top, ws, gs_r, pg, vs, ws_args, Con{t4, rest_cs}, bank, _, t, tr, t5, m_t, 4294967295, gs, xs, qs, most); co0)
          exec.fix.false.run(p, o, x, y, a, u, es, d_ins, r, ws_args, f0, ar, body_f, at_f, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, k_t, m, m_t, gs, xs, qs, most,
            hk_t, s3_t, ef_st, evws, hfind, et, ear, hpl_f, hvi_f, htop_f, hiw_f, hb_f, hvs_top1, hvc_top, hd_sp.to_hsp(d, sp0, hd_sp), ht_q0, hiw_q0, hd_sp_f, henv_t, hdat_t, co, go_callee(at_f), go_d))

def exec.fix.false.exps(mws: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d_ins: Nt.Ins, +r: Cd.Out,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +k_t: Nat, +m: Mm.Buffers, +m_t: Mm.Buffers, +pc_t: U32, +kc_t: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  emws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == mws : Maybe<&2, List<&2, Nt.Wd>>},
  +hk_t: L.Le(k_t, Ex.add.budget(x, y)), +s3_t: Bl.Same3(m, m_t),
  +ef_st: {Te.run.run(o, x, vs, ws, gs_r, pg, y) == Some{False{}} : Maybe<&2, Bool>},
  +henv_t: Ss.ProgEnv(c_src, ds, top, ps, ls, m_t),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvc_top: Li.Le(1n+Te.length.of2(vs_caller), top),
  +hd_sp: le.of2(d, rest_cs),
  +hves: Yes.all_valid(es, vs),
  +hd_lt: K.Yes(Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d)),
  +ht_m0: Li.Le(Ex.Out.top(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
      Put.return(d_ins, vs, r)))), top),
  +hiw_m0: Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
      Put.return(d_ins, vs, r)))), Re.Nums.trie(ps, ls)),
  hdat_t: F.At(m_t, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  +hsi_t: StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m_t),
  hb_t: Bl.Block(Ex.Out.xs(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
    Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
      Put.return(d_ins, vs, r)))), Re.Nums.trie(ps, ls), m_t, pc_t, kc_t),
  at_t: Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
    Fr.from_nat.of23(rest_cs, top, bank),
    Fr.from_nat.of22(rest_cs, top, bank),
    Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  go_callee: @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+pc_c: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_c, 3), Te.from_nat.of2(vs)) ->
    Li.Le(1n+List.length(&2, Nt.Wd, vs), top) ->
    Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+Fr.length.of2(rest_cs)), 15n) ->
    K.Yes(Nt.Ins.is_valid(body_f, Te.length.of2(ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(Nt.Fn.rt{u}, ds))) ->
    Li.Le(Te.length.of2(ws_args), top) ->
    Li.Le(Ex.Out.top(code.Out(body_f, ws_args)), top) ->
    Is.InstrWordsOk(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls), m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_c, bank, vs}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}}, False{}, m1, most) ->
    Aw.At(Md.Steps.of3(k1, k_t, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(2n+Fr.length.of2(rest_cs), top, False{})),
      U32.from_nat(Fr.Alt(2n+Fr.length.of2(rest_cs), top, False{})),
      U32.from_nat(2n+Fr.length.of2(rest_cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank, pc_c, body_f, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps.of3(k1, k_t, cfg, most), m1, gs, xs, qs, most),
  go_d: @+w_out: Nt.Wd -> @+ws2: List<&2, Nt.Wd> -> @+gs_r2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+k1: Nat -> @+k2: Nat -> @+k3: Nat -> @+m3: Mm.Buffers -> @+pc3: U32 -> @+kc3: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, m3) ->
    Li.Le(Te.length.of3(vs, w_out), top) ->
    le.top(d_ins, vs, w_out, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, w_out, r), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.code(d_ins, vs, w_out, r), Re.Nums.trie(ps, ls), m3, pc3, kc3) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs, w_out), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m3, most) ->
    Aw.At(Md.Steps.Steps22(k3, k2, k1, k_t, cfg, most), m3, pc3,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs2, xs, qs) ->
    ExecOut(InsBound(1n+p, d_ins, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, ws2, gs_r2, pg2, Ss.Program.funs(c_src), Md.Steps.Steps22(k3, k2, k1, k_t, cfg, most), m3, gs2, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mws emws:
    case None{} enone:
      +t1: Nt.Ins = Nt.Ins.fix{o, x, y, a, u, es, d_ins}
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, t1, fs), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t1, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%enone : {Nt.Ins.run(1n+p, t1, vs, Te.of2.of2(ws, gs_r, pg, most), fs) == Nt.Res.words(_, +xs0 => Nt.Res.code(Te2.code.find(fs, u, xs0), b => Nt.Res.need(run.of2(p, b, xs0, ws, gs_r, pg, most, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs)))) : Nt.Res}; Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w), Te.of2.of2(ws, gs_r, pg, most), fs),
            u0 => Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs0 => Nt.Res.code(Te2.code.find(fs, u, xs0), b => Nt.Res.need(run.of2(p, b, xs0, ws, gs_r, pg, most, fs), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))))),
            Te.run.run(o, x, vs, ws, gs_r, pg, y), Some{False{}}, ef_st)))
    case Some{+ws_args} +evws:
      +t3 = Ss.Program.funs(c_src)
      +t2: Nt.Ins = Nt.Ins.fix{o, x, y, a, u, es, d_ins}
      {\{None: enone2 => (+fs2 = t3; -t4 = Nt.Ins.run(1n+p, t2, vs, Te.of2.of2(ws, gs_r, pg, most), fs2); out.wrong(InsBound(1n+p, t2, fs2), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, gs_r, pg, fs2, cfg, m, gs, xs, qs, most, (%enone2 : {t4 == Nt.Res.code(Nt.Fun.code(_, Te.length.of2(ws_args)), b2 => Nt.Res.need(run.of2(p, b2, ws_args, ws, gs_r, pg, most, fs2), w2 => s22 => Te2.run.snoc(p, d_ins, vs, w2, s22, fs2))) : Nt.Res}; %evws : {t4 == Nt.Res.words(_, +xs02 => Nt.Res.code(Te2.code.find(fs2, u, xs02), b2 => Nt.Res.need(run.of2(p, b2, xs02, ws, gs_r, pg, most, fs2), w2 => s22 => Te2.run.snoc(p, d_ins, vs, w2, s22, fs2)))) : Nt.Res}; Equal.cong(Maybe<&2, Bool>, Nt.Res, z2 => Nt.Res.fix(z2, Nt.Exp.run(a, vs, ws, gs_r, pg), w2 => Nt.Ins.run(1n+p, d_ins, Nt.Wds.snoc(vs, w2), Te.of2.of2(ws, gs_r, pg, most), fs2), u02 => Nt.Res.words(Nt.Exp.runs(es, vs, ws, gs_r, pg), +xs02 => Nt.Res.code(Te2.code.find(fs2, u, xs02), b2 => Nt.Res.need(run.of2(p, b2, xs02, ws, gs_r, pg, most, fs2), w2 => s22 => Te2.run.snoc(p, d_ins, vs, w2, s22, fs2))))), Te.run.run(o, x, vs, ws, gs_r, pg, y), Some{False{}}, ef_st)))); \{Some: \{Nt.Fun: f0 => +ar => +body_f2 => hfind => exec.fix.false.arity(Nat.is_eq(ar, Te.length.of2(ws_args)), p, o, x, y, a, u, es, d_ins, r, ws_args, f0, ar, body_f2, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, k_t, m, m_t, pc_t, kc_t, gs, xs, qs, most, d, {==}, hk_t, s3_t, ef_st, evws, hfind, henv_t, hvs_top, hvc_top, hd_sp, hves, hd_lt, ht_m0, hiw_m0, hdat_t, hsi_t, hb_t, at_t, go_callee(ws_args)(body_f2), go_d); \{}}; \{}}} : @mf2: Maybe<&2, Nt.Fun> -> @emf2: {Nt.Fun.find(t3, Nt.Fn.rt{u}) == mf2 : Maybe<&2, Nt.Fun>} -> ExecOut(InsBound(1n+p, t2, t3), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, gs_r, pg, t3, cfg, m, gs, xs, qs, most)}(Nt.Fun.find(t3, Nt.Fn.rt{u}), {==})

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
  +hvc_top: Li.Le(1n+Te.length.of2(vs_caller), top),
  +hd_sp: le.of2(d, rest_cs),
  +hva: Yes.is_valid(a, vs),
  +hves: Yes.all_valid(es, vs),
  +hd_lt: K.Yes(Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d)),
  +ht_h0: Li.Le(Ex.Out.top(Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
    Cd.Go(count.of2(d_ins, vs, r),
      Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
          Put.return(d_ins, vs, r)))))), top),
  +hiw_h0: Is.InstrWordsOk(Ex.Out.xs(Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
    Cd.Go(count.of2(d_ins, vs, r),
      Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
          Put.return(d_ins, vs, r)))))), Re.Nums.trie(ps, ls)),
  hdat: F.At(m, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  st: Is.Step5(Ex.add.budget(x, y), Re.Nums.trie(ps, ls), top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
    Bool.pick(Cd.Out, res,
      Cd.Exp.put(a, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs),
        Cd.Go(count.of2(d_ins, vs, r),
          Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
            Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
              Put.return(d_ins, vs, r))))),
      Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
        Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
          Put.return(d_ins, vs, r)))),
    cfg, m, 4294967295, gs, xs, qs, most),
  go_d_true: @+wa: Nt.Wd -> @+k_all: Nat -> @+m_d: Mm.Buffers -> @+pc_d: U32 -> @+kc_d: U32 ->
    Bl.Same3(m, m_d) ->
    Li.Le(Te.length.of3(vs, wa), top) ->
    le.top(d_ins, vs, wa, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, wa, r), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.code(d_ins, vs, wa, r), Re.Nums.trie(ps, ls), m_d, pc_d, kc_d) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_d, most) ->
    Aw.At(Md.Steps(k_all, cfg, most), m_d, pc_d,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, Ss.Program.funs(c_src)), nf, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k_all, cfg, most), m_d, gs, xs, qs, most),
  go_false: @+p: Nat -> {nf == 1n+p : Nat} ->
    @+k_t: Nat -> @+m_t: Mm.Buffers -> @+pc_t: U32 -> @+kc_t: U32 ->
    L.Le(k_t, Ex.add.budget(x, y)) -> Bl.Same3(m, m_t) ->
    {Te.run.run(o, x, vs, ws, gs_r, pg, y) == Some{False{}} : Maybe<&2, Bool>} ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m_t) ->
    Li.Le(Ex.Out.top(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
        Put.return(d_ins, vs, r)))), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
        Put.return(d_ins, vs, r)))), Re.Nums.trie(ps, ls)) ->
    F.At(m_t, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)) ->
    StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m_t) ->
    Bl.Block(Ex.Out.xs(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
        Put.return(d_ins, vs, r)))), Re.Nums.trie(ps, ls), m_t, pc_t, kc_t) ->
    Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), nf, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match res nf evt st go_d_true go_false:
    case True{} +nf0 +et st0 gdt _:
      (+k_t, (+m_t, (+pc_t, (+kc_t, (+hk_t, (+s3_t, (hb_t, (hsi_t, at_t)))))))) = st0
      -t1 = Te.run.run(o, x, vs, ws, gs_r, pg, y)
      +et_st : {t1 == Some{res} : Maybe<&2, Bool>} =
        %et : {t1 == _ : Maybe<&2, Bool>}
        %evy : {t1 == Nt.Exp.test.run(o, Some{xw}, _) : Maybe<&2, Bool>}
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, evx)
      exec.fix.true(Nt.Exp.run(a, vs, ws, gs_r, pg), nf0, o, x, y, a, u, es, d_ins, r, Re.Nums.trie(ps, ls), top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, Ss.Program.funs(c_src),
        cfg, k_t, m, m_t, pc_t, kc_t, gs, xs, qs, most, {==}, hk_t, s3_t, et_st,
        prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, to_hsp.of2(d, rest_cs, hd_sp),
        prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
        hva, ht_h0, hiw_h0, hsi_t, hb_t, at_t, gdt)
    case False{} 0n +ef st0 _ _:
      (+k_t, (+m_t, (+pc_t, (_, (_, (_, (_, (_, at_t)))))))) = st0
      -t2 = Te.run.run(o, x, vs, ws, gs_r, pg, y)
      +fs = Ss.Program.funs(c_src)
      +ef_st : {t2 == Some{res} : Maybe<&2, Bool>} =
        %ef : {t2 == _ : Maybe<&2, Bool>}
        %evy : {t2 == Nt.Exp.test.run(o, Some{xw}, _) : Maybe<&2, Bool>}
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, evx)
      out.more.at(InsBound(0n, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 0n, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call,
        Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs,
        cfg, k_t, m, m_t, pc_t, Fr.from_nat.of23(rest_cs, top, bank), Fr.from_nat.of22(rest_cs, top, bank), Fr.from_nat.of10(rest_cs),
        gs, xs, qs, most, Li.le([k_t], [], Li.C{0n}, Li.V{0n}, {==}),
        Equal.cong(Maybe<&2, Bool>, Nt.Res, z => Nt.Res.fix(z, Nt.Exp.run(a, vs, ws, gs_r, pg), w => Nt.Ins.run(0n, d_ins, Nt.Wds.snoc(vs, w), Te.of2.of2(ws, gs_r, pg, most), fs), u0 => Nt.Res.more{}),
          t2, Some{res}, ef_st), at_t)
    case False{} 1n++p +ef st0 _ gfl:
      (+k_t, (+m_t, (+pc_t, (+kc_t, (+hk_t, (+s3_t, (hb_t, (hsi_t, at_t)))))))) = st0
      -t3 = Te.run.run(o, x, vs, ws, gs_r, pg, y)
      +n : Re.Nums = Re.Nums.trie(ps, ls)
      +t = List.length(&2, Nt.Wd, vs)
      +q0 = Cd.Ins.code(d_ins, 1n+t, r)
      +p1 = Te.Put.return(q0)
      +tr = Te.Test.eq(t, q0, p1)
      +m0 = Cd.Call.put(es, Te.const.fn(u), t, 0n, t, tr)
      +gm = Cd.Go(Cd.Out.count(q0), m0)
      +ht_gm = K.le.trans(Ex.Out.top(gm), Ex.top.put(a, t, gm), top, K.p2.snd(Li.Le(1n+t, Ex.top.put(a, t, gm)), Li.Le(Ex.Out.top(gm), Ex.top.put(a, t, gm)), Ex.out.top.exp(a, t, t, gm)), ht_h0)
      +ht_m0 : Li.Le(Ex.Out.top(m0), top) = (%Ex.out.top.ins(m0, Te.Instr.go(q0, m0)) : Li.Le(_, top); ht_gm)
      +hiw_m0 = iwo.drop_ins(m0, Te.Instr.go(q0, m0), n, iwo.drop.of(gm, n, Cd.Exp.put(a, t, t, gm), Mk.exp(gm, a, t, t, gm, Mk.refl(gm)), hiw_h0))
      +ef_st : {t3 == Some{res} : Maybe<&2, Bool>} =
        %ef : {t3 == _ : Maybe<&2, Bool>}
        %evy : {t3 == Nt.Exp.test.run(o, Some{xw}, _) : Maybe<&2, Bool>}
        Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, evx)
      gfl(p)({==})(k_t)(m_t)(pc_t)(kc_t)(hk_t)(s3_t)(ef_st)(Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m_t, s3_t, henv))(ht_m0)(hiw_m0)(dat.same3(m, m_t, pc_call, vs_caller, s3_t, hdat))(hsi_t)(hb_t)(at_t)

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
  +hvc_top: Li.Le(1n+Te.length.of2(vs_caller), top),
  +hd_sp: le.of2(d, rest_cs),
  +hvo: K.Yes(Nt.Test.is_valid(o)),
  +hvx: Yes.is_valid(x, vs),
  +hvy: Yes.is_valid(y, vs),
  +hva: Yes.is_valid(a, vs),
  +hves: Yes.all_valid(es, vs),
  +hd_lt: K.Yes(Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d)),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls)),
  hdat: F.At(m, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  +hsi: StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.fix{o, x, y, a, u, es, d_ins}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls), m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_d_true: @+wa: Nt.Wd -> @+k_all: Nat -> @+m_d: Mm.Buffers -> @+pc_d: U32 -> @+kc_d: U32 ->
    Bl.Same3(m, m_d) ->
    Li.Le(Te.length.of3(vs, wa), top) ->
    le.top(d_ins, vs, wa, r, top) ->
    Is.InstrWordsOk(xs.code(d_ins, vs, wa, r), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.code(d_ins, vs, wa, r), Re.Nums.trie(ps, ls), m_d, pc_d, kc_d) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, wa), Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, m_d, most) ->
    Aw.At(Md.Steps(k_all, cfg, most), m_d, pc_d,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(nf, d_ins, Ss.Program.funs(c_src)), nf, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, d_ins, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k_all, cfg, most), m_d, gs, xs, qs, most),
  go_false: @+p: Nat -> {nf == 1n+p : Nat} ->
    @+k_t: Nat -> @+m_t: Mm.Buffers -> @+pc_t: U32 -> @+kc_t: U32 ->
    L.Le(k_t, Ex.add.budget(x, y)) -> Bl.Same3(m, m_t) ->
    {Te.run.run(o, x, vs, ws, gs_r, pg, y) == Some{False{}} : Maybe<&2, Bool>} ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m_t) ->
    Li.Le(Ex.Out.top(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
        Put.return(d_ins, vs, r)))), top) ->
    Is.InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
        Put.return(d_ins, vs, r)))), Re.Nums.trie(ps, ls)) ->
    F.At(m_t, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)) ->
    StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m_t) ->
    Bl.Block(Ex.Out.xs(Cd.Call.put(es, Te.const.fn(u), List.length(&2, Nt.Wd, vs), 0n, List.length(&2, Nt.Wd, vs),
      Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), count.of2(d_ins, vs, r),
        Put.return(d_ins, vs, r)))), Re.Nums.trie(ps, ls), m_t, pc_t, kc_t) ->
    Aw.At(Md.Steps(k_t, cfg, most), m_t, pc_t,
      Fr.from_nat.of23(rest_cs, top, bank),
      Fr.from_nat.of22(rest_cs, top, bank),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most)) ->
  ExecOut(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, Ss.Program.funs(c_src)), nf, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mx my emx emy:
    case None{} _ ex _:
      +fs = Ss.Program.funs(c_src)
      +ew = Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), mx, ex)
      out.wrong(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        ins.run.fix.none(nf, o, x, y, a, u, es, d_ins, vs, ws, gs_r, pg, U32.to_nat(most), Nil{}, fs, ew))
    case Some{+xw} None{} ex ey:
      +fs = Ss.Program.funs(c_src)
      +ew = Equal.trans(Maybe<&2, Bool>, Te.run.run(o, x, vs, ws, gs_r, pg, y), Nt.Exp.test.run(o, mx, my), my,
        (%ey : {Te.run.run(o, x, vs, ws, gs_r, pg, y) == Nt.Exp.test.run(o, mx, _) : Maybe<&2, Bool>}; Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z => Nt.Exp.test.run(o, z, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), mx, ex)), {==})
      out.wrong(InsBound(nf, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), nf, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        ins.run.fix.none(nf, o, x, y, a, u, es, d_ins, vs, ws, gs_r, pg, U32.to_nat(most), Nil{}, fs, ew))
    case Some{+xw} Some{+yw} +ex +ey:
      +t2: Nt.Ins = Nt.Ins.fix{o, x, y, a, u, es, d_ins}
      {\{None: enone => (+fs2 = Ss.Program.funs(c_src); +ew2 = Equal.trans(Maybe<&2, Bool>, Te.run.run(o, x, vs, ws, gs_r, pg, y), Nt.Exp.test.run(o, Some{xw}, Some{yw}), None{}, (%ey : {Te.run.run(o, x, vs, ws, gs_r, pg, y) == Nt.Exp.test.run(o, Some{xw}, _) : Maybe<&2, Bool>}; Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Bool>, z2 => Nt.Exp.test.run(o, z2, Nt.Exp.run(y, vs, ws, gs_r, pg)), Nt.Exp.run(x, vs, ws, gs_r, pg), Some{xw}, ex)), enone); out.wrong(InsBound(nf, t2, fs2), nf, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, gs_r, pg, fs2, cfg, m, gs, xs, qs, most, ins.run.fix.none(nf, o, x, y, a, u, es, d_ins, vs, ws, gs_r, pg, U32.to_nat(most), Nil{}, fs2, ew2))); \{Some: +res => +eres => (+n : Re.Nums = Re.Nums.trie(ps, ls); +t = List.length(&2, Nt.Wd, vs); +q0 = Cd.Ins.code(d_ins, 1n+t, r); +p1 = Te.Put.return(q0); +tr = Te.Test.eq(t, q0, p1); +m0 = Cd.Call.put(es, Te.const.fn(u), t, 0n, t, tr); +gm = Cd.Go(Cd.Out.count(q0), m0); +h0 = Cd.Exp.put(a, t, t, gm); -t1 = Is.Step5(Ex.add.budget(x, y), n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, Bool.pick(Cd.Out, res, h0, m0), cfg, m, 4294967295, gs, xs, qs, most); phm = Ex.peel.trans(h0, gm, m0, Ex.peel.exp(a, t, t, gm), Ex.peel.go(Cd.Out.count(q0), m0)); +ht_h0 = top.of_test(o, x, y, t, h0, m0, top, htop_o); +st_p = Is.step.test(o, x, y, h0, m0, xw, yw, res, n, top, ws, gs_r, pg, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop_o, to_hsp.of2(d, rest_cs, hd_sp), prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv), hvo, hvx, hvy, ex, ey, eres, hiw, hsi, phm, hb, at); +hiw_h0 = K.p2.fst(Is.InstrWordsOk.xs(h0, n), t1, st_p); +st = K.p2.snd(Is.InstrWordsOk.xs(h0, n), t1, st_p); exec.fix.branch(res, nf, o, x, y, a, u, es, d_ins, r, xw, yw, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, gs, xs, qs, most, d, ex, ey, eres, henv, hvs_top, hvc_top, hd_sp, hva, hves, hd_lt, ht_h0, hiw_h0, hdat, st, go_d_true, go_false)); \{}}} : @mt2: Maybe<&2, Bool> -> @emt2: {Nt.Test.run(o, xw, yw) == mt2 : Maybe<&2, Bool>} -> ExecOut(InsBound(nf, t2, Ss.Program.funs(c_src)), nf, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most)}(Nt.Test.run(o, xw, yw), {==})

def exec.jump.arity(ok: Bool, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +f0: Nt.Fn, +ar: Nat, +body_f: Nt.Ins,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  eok: {Nat.is_eq(ar, Te.length.of2(ws_args)) == ok : Bool},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), f) == Some{Nt.Fun{f0, ar, body_f}} : Maybe<&2, Nt.Fun>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: le.of2(d, rest_cs),
  +hves: Yes.all_valid(es, vs),
  +hd_le: K.Yes(Nat.is_le(Nt.Fn.depth(f, ds), d)),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls)),
  hdat: F.At(m, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  +hsi: StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls), m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_callee: @+at_f: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)) ->
    Li.Le(Nat.add(Nt.Fn.depth(f, ds), 1n+Fr.length.of2(rest_cs)), 15n) ->
    K.Yes(Nt.Ins.is_valid(body_f, Te.length.of2(ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(f, ds))) ->
    Li.Le(Te.length.of2(ws_args), top) ->
    Li.Le(Ex.Out.top(code.Out(body_f, ws_args)), top) ->
    Is.InstrWordsOk(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls), m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(1n+Fr.length.of2(rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+Fr.length.of2(rest_cs), top, Bool.not(bank))),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_f, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} ef:
      +fs = Ss.Program.funs(c_src)
      -t1 = Nt.Ins.run(1n+p, Nt.Ins.jump{f, es}, vs, Te.of2.of2(ws, gs_r, pg, most), fs)
      out.wrong(InsBound(1n+p, Nt.Ins.jump{f, es}, fs), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%ef : {t1 == Nt.Res.code(Nt.Fun.code.if(_, body_f), b => run.of2(p, b, ws_args, ws, gs_r, pg, most, fs)) : Nt.Res}; %hfind : {t1 == Nt.Res.code(Nt.Fun.code(_, Te.length.of2(ws_args)), b => run.of2(p, b, ws_args, ws, gs_r, pg, most, fs)) : Nt.Res}; Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Te3.code.find(fs, f, xs0), b => run.of2(p, b, xs0, ws, gs_r, pg, most, fs))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws)))
    case True{} +et:
      +t7 = Re.Nums.trie(ps, ls)
      +t6 = xs.Out(body_f, ws_args)
      +t4 = Ss.Program.funs(c_src)
      +t3: Nt.Ins = Nt.Ins.jump{f, es}
      +t2: Fr.Saved = Fr.Saved{pc_call, bank_caller, vs_caller}
      +n : Re.Nums = t7
      +two = U32.from_nat(Nat.double(top))
      +t = List.length(&2, Nt.Wd, vs)
      +sp0 = Fr.length.of2(rest_cs)
      +ear = K.eq.nat(ar, Te.length.of2(ws_args), et)
      with.prog_body(t4, ds, top, n, m, f, f0, ar, body_f,
        ExecOut(InsBound(1n+p, t3, t4), 1n+p, n, top, two, bank_caller, pc_call, t3, vs, vs_caller, rest_cs, ws, gs_r, pg, t4, cfg, m, gs, xs, qs, most),
        lookup.prog_env(c_src, ds, top, ps, ls, m, f, f0, ar, body_f, henv, hfind),
        +at_f => hpl_f => hlt_ar => hvi_f => +htop_f => hiw_f => _ => +hb_f =>
          +hd_sp_f : Li.Le(Nat.add(Nt.Fn.depth(f, ds), 1n+sp0), 15n) =
            Li.le([Nt.Fn.depth(f, ds), d, sp0], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.p.V7(), Li.C{15n}}], Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{2n}}}, Li.C{15n}, (hd_le, (hd_sp, {==})))
          +evp = Is.exps.runs.eval(es, vs, ws, gs_r, pg, ws_args, evws)
          +hev = K.p2.snd({Te.length.of2(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +har_top : Li.Le(ar, top) = K.le.trans(ar, Ex.Out.top(Te.code.Out(body_f, ar)), top, Is.out.top.ins_code.ge(body_f, ar, Cd.Out{0, ar, Nil{}}), htop_f)
          +hlen_ws : Li.Le(Te.length.of2(ws_args), top) = (%ear : Li.Le(_, top); har_top)
          +hlim_ws : Li.Le(Te.length.of2(ws_args), 32768n) =
            (%ear : Li.Le(_, 32768n); Li.le([ar], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (K.lt.le(ar, 32768n, hlt_ar), {==})))
          +jo0 = Is.jump.put5(es, ws_args, n, top, two, ws, gs_r, pg, vs, Nil{}, Con{t2, rest_cs}, bank,
            Cd.Word32.fn{f}, t, r, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hd_sp.to_hsp(d, sp0, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hves, hev, hiw, hsi, Unit{}, hb, at)
          +jo : Is.JumpOut5(Ct.Exps.budget(es), n, top, two, ws, gs_r, pg, ws_args, Con{t2, rest_cs}, bank, at_f, cfg, m, 4294967295, gs, xs, qs, most) =
            (%number.fn.eq(n, f, at_f, hpl_f) : Is.JumpOut5(Ct.Exps.budget(es), n, top, two, ws, gs_r, pg, ws_args, Con{t2, rest_cs}, bank, _, cfg, m, 4294967295, gs, xs, qs, most); jo0)
          {\{Tuple: +k12 => \{Tuple: +m12 => \{Tuple: hge1 => \{Tuple: hk1 => \{Tuple: +s3_1 => \{Tuple: hsi_1 => at_1 => (+fs2 = t4; +n2 : Re.Nums = t7; +two2 = U32.from_nat(Nat.double(top)); +henv1 = Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m12, s3_1, henv); +hdat1 = dat.same3(m, m12, pc_call, vs_caller, s3_1, hdat); +kc_f2 = U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, t6)), 2n)); +hvi_f2 : K.Yes(Nt.Ins.is_valid(body_f, Te.length.of2(ws_args), fs2, ds, Nt.Fn.depth(f, ds))) = (%ear : K.Yes(Nt.Ins.is_valid(body_f, _, fs2, ds, Nt.Fn.depth(f, ds))); hvi_f); +htop_f2 : Li.Le(Ex.Out.top(code.Out(body_f, ws_args)), top) = (%ear : Li.Le(Ex.Out.top(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), top); htop_f); +hiw_f2 : Is.InstrWordsOk(t6, n2) = (%ear : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n2); hiw_f); +hb_f2 : Bl.Block(t6, n2, m12, U32.add(at_f, 1), kc_f2) = Bl.block.same3(t6, n2, m, m12, U32.add(at_f, 1), kc_f2, s3_1, (%ear : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})), n2, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_f, _, Cd.Out{0, _, Nil{}})))), 2n))); hb_f)); +hws_top : Li.Le(Te.length.of2(ws_args), top) = K.le.trans(Te.length.of2(ws_args), Ex.Out.top(code.Out(body_f, ws_args)), top, Is.out.top.ins_code.ge(body_f, Te.length.of2(ws_args), Cd.Out{0, Te.length.of2(ws_args), Nil{}}), htop_f2); out.lift(Ct.Exps.budget(es), InsBound(p, body_f, fs2), InsBound(1n+p, t3, fs2), 1n+p, p, n2, top, two2, bank_caller, pc_call, t3, body_f, vs, ws_args, vs_caller, rest_cs, ws, ws, gs_r, gs_r, pg, pg, fs2, cfg, k12, m, m12, gs, xs, qs, most, Li.le.sum(Ct.Exps.budget(es), Ct.Exps.budget(es), InsBound(p, body_f, fs2), FnBound(p, fs2), K.le.refl(Ct.Exps.budget(es)), fn.bound.find(p, fs2, f, f0, ar, body_f, hfind)), hk1, s3_1, Li.le.sum(1n, k12, p, p, hge1, K.le.refl(p)), +oks => (-t5 = Nt.Ins.run(1n+p, t3, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs2); (%et : {t5 == Nt.Res.code(Nt.Fun.code.if(_, body_f), b2 => Te.run.of2(p, b2, ws_args, ws, gs_r, pg, most, oks, fs2)) : Nt.Res}; %hfind : {t5 == Nt.Res.code(Nt.Fun.code(_, Te.length.of2(ws_args)), b2 => Te.run.of2(p, b2, ws_args, ws, gs_r, pg, most, oks, fs2)) : Nt.Res}; Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z2 => Nt.Res.words(z2, +xs02 => Nt.Res.code(Te3.code.find(fs2, f, xs02), b2 => Te.run.of2(p, b2, xs02, ws, gs_r, pg, most, oks, fs2))), Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws))), go_callee(at_f)(k12)(m12)(kc_f2)(henv1)(hdat1)(hd_sp_f)(hvi_f2)(hws_top)(htop_f2)(hiw_f2)(hb_f2)(hsi_1)(at_1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @jo2: Is.JumpOut5(Ct.Exps.budget(es), t7, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, ws_args, Con{t2, rest_cs}, bank, at_f, cfg, m, 4294967295, gs, xs, qs, most) -> ExecOut(InsBound(1n+p, t3, t4), 1n+p, t7, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t3, vs, vs_caller, rest_cs, ws, gs_r, pg, t4, cfg, m, gs, xs, qs, most)}(jo))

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
  +hd_sp: le.of2(d, rest_cs),
  +hves: Yes.all_valid(es, vs),
  +hd_le: K.Yes(Nat.is_le(Nt.Fn.depth(f, ds), d)),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls)),
  hdat: F.At(m, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  +hsi: StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.jump{f, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls), m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_callee: @+ws_args: List<&2, Nt.Wd> -> @+body_f: Nt.Ins -> @+at_f: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_f: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)) ->
    Li.Le(Nat.add(Nt.Fn.depth(f, ds), 1n+Fr.length.of2(rest_cs)), 15n) ->
    K.Yes(Nt.Ins.is_valid(body_f, Te.length.of2(ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(f, ds))) ->
    Li.Le(Te.length.of2(ws_args), top) ->
    Li.Le(Ex.Out.top(code.Out(body_f, ws_args)), top) ->
    Is.InstrWordsOk(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.Out(body_f, ws_args), Re.Nums.trie(ps, ls), m1, U32.add(at_f, 1), kc_f) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1),
      U32.from_nat(Fr.Fp(1n+Fr.length.of2(rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+Fr.length.of2(rest_cs), top, Bool.not(bank))),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_f, Ss.Program.funs(c_src)), p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_f, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.jump{f, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mws emws:
    case None{} enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.jump{f, es}, fs), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.jump{f, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.code(Te3.code.find(fs, f, xs0), b => run.of2(p, b, xs0, ws, gs_r, pg, most, fs))),
          Nt.Exp.runs(es, vs, ws, gs_r, pg), mws, enone))
    case Some{+ws_args} +evws:
      +t2: Nt.Ins = Nt.Ins.jump{f, es}
      +t1 = Ss.Program.funs(c_src)
      {\{None: enone2 => (+fs2 = t1; out.wrong(InsBound(1n+p, t2, fs2), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, gs_r, pg, fs2, cfg, m, gs, xs, qs, most, (%enone2 : {Nt.Ins.run(1n+p, t2, vs, Te.of2.of2(ws, gs_r, pg, most), fs2) == Nt.Res.code(Nt.Fun.code(_, Te.length.of2(ws_args)), b2 => run.of2(p, b2, ws_args, ws, gs_r, pg, most, fs2)) : Nt.Res}; Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z2 => Nt.Res.words(z2, +xs02 => Nt.Res.code(Te3.code.find(fs2, f, xs02), b2 => run.of2(p, b2, xs02, ws, gs_r, pg, most, fs2))), Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws)))); \{Some: \{Nt.Fun: f0 => +ar => +body_f2 => hfind => exec.jump.arity(Nat.is_eq(ar, Te.length.of2(ws_args)), p, f, es, r, ws_args, f0, ar, body_f2, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d, {==}, evws, hfind, henv, hvs_top, htop_o, hd_sp, hves, hd_le, hiw, hdat, hsi, hb, at, go_callee(ws_args)(body_f2)); \{}}; \{}}} : @mf2: Maybe<&2, Nt.Fun> -> @emf2: {Nt.Fun.find(t1, f) == mf2 : Maybe<&2, Nt.Fun>} -> ExecOut(InsBound(1n+p, t2, t1), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t2, vs, vs_caller, rest_cs, ws, gs_r, pg, t1, cfg, m, gs, xs, qs, most)}(Nt.Fun.find(t1, f), {==})

def exec.goto.arity(ok: Bool, +p: Nat, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +r: Cd.Out,
  +ws_args: List<&2, Nt.Wd>, +wg: Nt.Wd, +g: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body_g: Nt.Ins,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  eok: {Nat.is_eq(ar, Te.length.of2(ws_args)) == ok : Bool},
  +evws: {Nt.Exp.runs(es, vs, ws, gs_r, pg) == Some{ws_args} : Maybe<&2, List<&2, Nt.Wd>>},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +efn: {Nt.Wd.fn(wg) == Some{g} : Maybe<&2, Nt.Fn>},
  +hfind: {Nt.Fun.find(Ss.Program.funs(c_src), g) == Some{Nt.Fun{f0, ar, body_g}} : Maybe<&2, Nt.Fun>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), top),
  +hd_sp: le.of2(d, rest_cs),
  +hve: Yes.is_valid(e, vs),
  +hves: Yes.all_valid(es, vs),
  +hany: K.Yes(Nt.Fun.any_takes(Ss.Program.funs(c_src), List.length(&2, Nt.Exp, es))),
  +hd14: K.Yes(Nat.is_le(Nt.Call.limit(), d)),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls)),
  hdat: F.At(m, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  +hsi: StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls), m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_callee: @+at_g: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_g: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)) ->
    Li.Le(Nat.add(Nt.Fn.depth(g, ds), 1n+Fr.length.of2(rest_cs)), 15n) ->
    K.Yes(Nt.Ins.is_valid(body_g, Te.length.of2(ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(g, ds))) ->
    Li.Le(Te.length.of2(ws_args), top) ->
    Li.Le(Ex.Out.top(code.Out(body_g, ws_args)), top) ->
    Is.InstrWordsOk(xs.Out(body_g, ws_args), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.Out(body_g, ws_args), Re.Nums.trie(ps, ls), m1, U32.add(at_g, 1), kc_g) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_g, 1),
      U32.from_nat(Fr.Fp(1n+Fr.length.of2(rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+Fr.length.of2(rest_cs), top, Bool.not(bank))),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_g, Ss.Program.funs(c_src)), p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_g, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match ok eok:
    case False{} +ef:
      +t6: Nt.Ins = Nt.Ins.goto{e, es}
      +t5 = Re.Nums.trie(ps, ls)
      -t4 = Li.Le(List.length(&2, Nt.Exp, es), top)
      +t3 = Is.Program.funs(c_src)
      -t7 = Is.FunsBodies(t3)
      -t2 = K.Yes(Nat.is_lt(List.length(&2, Nt.Exp, es), Nt.Fun.limit()))
      +fs = Ss.Program.funs(c_src)
      -t1 = Nt.Ins.run(1n+p, t6, vs, Te.of2.of2(ws, gs_r, pg, most), fs)
      +n : Re.Nums = t5
      +two = U32.from_nat(Nat.double(top))
      +t = List.length(&2, Nt.Wd, vs)
      +sp0 = Fr.length.of2(rest_cs)
      with.prog_body(fs, ds, top, n, m, g, f0, ar, body_g,
        ExecOut(InsBound(1n+p, t6, fs), 1n+p, n, top, two, bank_caller, pc_call, t6, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most),
        lookup.prog_env(c_src, ds, top, ps, ls, m, g, f0, ar, body_g, henv, hfind),
        +at_g => hpl_g => hlt_ar => _ => _ => _ => hfat_g => _ =>
          +at_b = {(+ha2 : K.Yes(Nt.Fun.any_takes(t3, List.length(&2, Nt.Exp, es))) = (%prog.funs.eq(c_src) : K.Yes(Nt.Fun.any_takes(_, List.length(&2, Nt.Exp, es))); hany); {\{Tuple: hv => \{Tuple: hloc => _ => Is.fun.any_takes.bound(t3, t3, ds, top, List.length(&2, Nt.Exp, es), hv, hloc, ha2); \{}}; \{}} : @hfp2: K.P2(K.Yes(Nt.Fun.all_valid(t3, t3, ds)), K.P2(Pro.BodiesLocalsLe(t7, top), K.P2(Ln.BodiesPlaces(t7, t5), K.P2(Ln.BodiesLabels(t7, t5), Lay.BodiesIn(t7, t5, m))))) -> K.P2(t2, t4)}(Is.prog_env.funs_props(c_src, ds, top, ps, ls, m, henv))) : K.P2(t2, t4)}
          +hlt_es = K.p2.fst(t2, t4, at_b)
          +hle_es = K.p2.snd(t2, t4, at_b)
          +evp = Is.exps.runs.eval(es, vs, ws, gs_r, pg, ws_args, evws)
          +elen_ws = K.p2.fst({Te.length.of2(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +hev = K.p2.snd({Te.length.of2(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +hlen_ws : Li.Le(Te.length.of2(ws_args), top) = (%Equal.sym(Nat, Te.length.of2(ws_args), List.length(&2, Nt.Exp, es), elen_ws) : Li.Le(_, top); hle_es)
          +hlim_ws : Li.Le(Te.length.of2(ws_args), 32768n) =
            (%Equal.sym(Nat, Te.length.of2(ws_args), List.length(&2, Nt.Exp, es), elen_ws) : Li.Le(_, 32768n);
             Li.le([List.length(&2, Nt.Exp, es)], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (K.lt.le(List.length(&2, Nt.Exp, es), 32768n, hlt_es), {==})))
          +hne_es : {Nat.is_eq(ar, List.length(&2, Nt.Exp, es)) == ok : Bool} = (%elen_ws : {Nat.is_eq(ar, _) == ok : Bool}; ef)
          +hne_u = {(+fx = N.fits.le(32n, ar, Nt.Fun.limit(), Li.le([ar], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (K.lt.le(ar, Nt.Fun.limit(), hlt_ar), {==})), {==}); +fy = N.fits.le(32n, List.length(&2, Nt.Exp, es), Nt.Fun.limit(), Li.le([List.length(&2, Nt.Exp, es)], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (K.lt.le(List.length(&2, Nt.Exp, es), Nt.Fun.limit(), hlt_es), {==})), {==}); u32.ne.of_nat_ne.if(U32.is_eq(U32.from_nat(ar), U32.from_nat(List.length(&2, Nt.Exp, es))), ar, List.length(&2, Nt.Exp, es), {==}, fx, fy, hne_es)) : K.No(U32.is_eq(U32.from_nat(ar), U32.from_nat(List.length(&2, Nt.Exp, es))))}
          +b1 = Ct.add.budget(e, es)
          +et : {t1 == Nt.Res.trap{} : Nt.Res} =
            %ef : {t1 == Nt.Res.goto.if(_, body_g, b => run.of2(p, b, ws_args, ws, gs_r, pg, most, fs)) : Nt.Res}
            %hfind : {t1 == Nt.Res.goto(_, Te.length.of2(ws_args), b => run.of2(p, b, ws_args, ws, gs_r, pg, most, fs)) : Nt.Res}
            %efn : {t1 == Nt.Res.goto(Nt.Fun.named(fs, _), Te.length.of2(ws_args), b => run.of2(p, b, ws_args, ws, gs_r, pg, most, fs)) : Nt.Res}
            %eve : {t1 == Nt.Res.word(_, x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), Te.length.of2(ws_args), b => run.of2(p, b, ws_args, ws, gs_r, pg, most, fs))) : Nt.Res}
            Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, xs0), b => run.of2(p, b, xs0, ws, gs_r, pg, most, fs)))),
                Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws)
          out.trap(b1, InsBound(1n+p, t6, fs), 1n+p, n, top, two, bank_caller, pc_call, t6, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
            K.le.add(b1, FnBound(p, fs)), et,
            Is.goto.put.wrong5(es, ws_args, n, top, two, ws, gs_r, pg, vs, Nil{}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
              e, wg, at_g, U32.from_nat(List.length(&2, Nt.Exp, es)), U32.from_nat(ar), t, r, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
              prog_env.top1(c_src, ds, top, ps, ls, m, henv), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hd_sp.to_hsp(d, sp0, hd_sp),
              prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
              hve, hves, eve, hev, lo => hi => hre => wd.fn.elo(wg, n, g, at_g, efn, hpl_g, lo, hi, hre),
              hfat_g, hne_u, hiw, hsi, Unit{}, hb, at)))
    case True{} +et:
      +t12 = Re.Nums.trie(ps, ls)
      +t11 = xs.Out(body_g, ws_args)
      +t10: Nt.Ins = Nt.Ins.goto{e, es}
      +t9 = Ss.Program.funs(c_src)
      +n : Re.Nums = t12
      +two = U32.from_nat(Nat.double(top))
      +t = List.length(&2, Nt.Wd, vs)
      +sp0 = Fr.length.of2(rest_cs)
      +ear = K.eq.nat(ar, Te.length.of2(ws_args), et)
      with.prog_body(t9, ds, top, n, m, g, f0, ar, body_g,
        ExecOut(InsBound(1n+p, t10, t9), 1n+p, n, top, two, bank_caller, pc_call, t10, vs, vs_caller, rest_cs, ws, gs_r, pg, t9, cfg, m, gs, xs, qs, most),
        lookup.prog_env(c_src, ds, top, ps, ls, m, g, f0, ar, body_g, henv, hfind),
        +at_g => hpl_g => hlt_ar => hvi_g => +htop_g => hiw_g => hfat_g => +hb_g =>
          +hd_g14 = fn.depth.le14(g, ds)
          +hd_sp_g : Li.Le(Nat.add(Nt.Fn.depth(g, ds), 1n+sp0), 15n) =
            Li.le([Nt.Fn.depth(g, ds), d, sp0], [Li.F{Li.V{0n}, Li.C{14n}}, Li.F{Li.C{14n}, Li.V{1n}}, Li.F{Li.p.V7(), Li.C{15n}}], Li.P{Li.V{0n}, Li.P{Li.C{1n}, Li.V{2n}}}, Li.C{15n}, (hd_g14, (hd14, (hd_sp, {==}))))
          +evp = Is.exps.runs.eval(es, vs, ws, gs_r, pg, ws_args, evws)
          +elen_ws = K.p2.fst({Te.length.of2(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +hev = K.p2.snd({Te.length.of2(ws_args) == List.length(&2, Nt.Exp, es) : Nat}, Is.ExpsEval(es, ws_args, vs, ws, gs_r, pg), evp)
          +ear_es = Equal.trans(Nat, ar, Te.length.of2(ws_args), List.length(&2, Nt.Exp, es), ear, elen_ws)
          +har_top : Li.Le(ar, top) = K.le.trans(ar, Ex.Out.top(Te.code.Out(body_g, ar)), top, Is.out.top.ins_code.ge(body_g, ar, Cd.Out{0, ar, Nil{}}), htop_g)
          +hlen_ws : Li.Le(Te.length.of2(ws_args), top) = (%ear : Li.Le(_, top); har_top)
          +hlim_ws : Li.Le(Te.length.of2(ws_args), 32768n) =
            (%ear : Li.Le(_, 32768n); Li.le([ar], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (K.lt.le(ar, 32768n, hlt_ar), {==})))
          +hfat_es : F.At(m, 3, at_g, U32.from_nat(List.length(&2, Nt.Exp, es))) = (%ear_es : F.At(m, 3, at_g, U32.from_nat(_)); hfat_g)
          +jo = Is.goto.put.ok5(es, ws_args, n, top, two, ws, gs_r, pg, vs, Nil{}, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank,
            e, wg, at_g, U32.from_nat(List.length(&2, Nt.Exp, es)), t, r, cfg, m, pc, kc, 4294967295, gs, xs, qs, most, t,
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), K.le.refl(t), hvs_top, htop_o, hlen_ws, hlim_ws, hd_sp.to_hsp(d, sp0, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hves, eve, hev, lo => hi => hre => wd.fn.elo(wg, n, g, at_g, efn, hpl_g, lo, hi, hre),
            hfat_es, hiw, hsi, Unit{}, hb, at)
          {\{Tuple: +k12 => \{Tuple: +m12 => \{Tuple: hge1 => \{Tuple: hk1 => \{Tuple: +s3_1 => \{Tuple: hsi_1 => at_1 => (+fs2 = t9; +n2 : Re.Nums = t12; +two2 = U32.from_nat(Nat.double(top)); +b12 = Ct.add.budget(e, es); +henv1 = Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m12, s3_1, henv); +hdat1 = dat.same3(m, m12, pc_call, vs_caller, s3_1, hdat); +kc_g2 = U32.add(U32.add(at_g, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, t11)), 2n)); +hvi_g2 : K.Yes(Nt.Ins.is_valid(body_g, Te.length.of2(ws_args), fs2, ds, Nt.Fn.depth(g, ds))) = (%ear : K.Yes(Nt.Ins.is_valid(body_g, _, fs2, ds, Nt.Fn.depth(g, ds))); hvi_g); +htop_g2 : Li.Le(Ex.Out.top(code.Out(body_g, ws_args)), top) = (%ear : Li.Le(Ex.Out.top(Cd.Ins.code(body_g, _, Cd.Out{0, _, Nil{}})), top); htop_g); +hiw_g2 : Is.InstrWordsOk(t11, n2) = (%ear : Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body_g, _, Cd.Out{0, _, Nil{}})), n2); hiw_g); +hb_g2 : Bl.Block(t11, n2, m12, U32.add(at_g, 1), kc_g2) = Bl.block.same3(t11, n2, m, m12, U32.add(at_g, 1), kc_g2, s3_1, (%ear : Bl.Block(Ex.Out.xs(Cd.Ins.code(body_g, _, Cd.Out{0, _, Nil{}})), n2, m, U32.add(at_g, 1), U32.add(U32.add(at_g, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body_g, _, Cd.Out{0, _, Nil{}})))), 2n))); hb_g)); +hws_top : Li.Le(Te.length.of2(ws_args), top) = K.le.trans(Te.length.of2(ws_args), Ex.Out.top(code.Out(body_g, ws_args)), top, Is.out.top.ins_code.ge(body_g, Te.length.of2(ws_args), Cd.Out{0, Te.length.of2(ws_args), Nil{}}), htop_g2); out.lift(b12, InsBound(p, body_g, fs2), InsBound(1n+p, t10, fs2), 1n+p, p, n2, top, two2, bank_caller, pc_call, t10, body_g, vs, ws_args, vs_caller, rest_cs, ws, ws, gs_r, gs_r, pg, pg, fs2, cfg, k12, m, m12, gs, xs, qs, most, Li.le.sum(b12, b12, InsBound(p, body_g, fs2), FnBound(p, fs2), K.le.refl(b12), fn.bound.find(p, fs2, g, f0, ar, body_g, hfind)), hk1, s3_1, Li.le.sum(1n, k12, p, p, hge1, K.le.refl(p)), +oks => (-t8 = Nt.Ins.run(1n+p, t10, vs, Te.of3.of2(ws, gs_r, pg, most, oks), fs2); (%et : {t8 == Nt.Res.goto.if(_, body_g, b2 => Te.run.of2(p, b2, ws_args, ws, gs_r, pg, most, oks, fs2)) : Nt.Res}; %hfind : {t8 == Nt.Res.goto(_, Te.length.of2(ws_args), b2 => Te.run.of2(p, b2, ws_args, ws, gs_r, pg, most, oks, fs2)) : Nt.Res}; %efn : {t8 == Nt.Res.goto(Nt.Fun.named(fs2, _), Te.length.of2(ws_args), b2 => Te.run.of2(p, b2, ws_args, ws, gs_r, pg, most, oks, fs2)) : Nt.Res}; %eve : {t8 == Nt.Res.word(_, x02 => Nt.Res.goto(Nt.Fun.named(fs2, Nt.Wd.fn(x02)), Te.length.of2(ws_args), b2 => Te.run.of2(p, b2, ws_args, ws, gs_r, pg, most, oks, fs2))) : Nt.Res}; Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z2 => Nt.Res.words(z2, +xs02 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x02 => Nt.Res.goto(Nt.Fun.named(fs2, Nt.Wd.fn(x02)), List.length(&2, Nt.Wd, xs02), b2 => Te.run.of2(p, b2, xs02, ws, gs_r, pg, most, oks, fs2)))), Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws))), go_callee(at_g)(k12)(m12)(kc_g2)(henv1)(hdat1)(hd_sp_g)(hvi_g2)(hws_top)(htop_g2)(hiw_g2)(hb_g2)(hsi_1)(at_1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @jo2: Is.JumpOut5(Ct.add.budget(e, es), t12, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, bank, at_g, cfg, m, 4294967295, gs, xs, qs, most) -> ExecOut(InsBound(1n+p, t10, t9), 1n+p, t12, top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t10, vs, vs_caller, rest_cs, ws, gs_r, pg, t9, cfg, m, gs, xs, qs, most)}(jo))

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
  +hd_sp: le.of2(d, rest_cs),
  +hve: Yes.is_valid(e, vs),
  +hves: Yes.all_valid(es, vs),
  +hany: K.Yes(Nt.Fun.any_takes(Ss.Program.funs(c_src), List.length(&2, Nt.Exp, es))),
  +hd14: K.Yes(Nat.is_le(Nt.Call.limit(), d)),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls)),
  hdat: F.At(m, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  +hsi: StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.goto{e, es}, List.length(&2, Nt.Wd, vs), r)), Re.Nums.trie(ps, ls), m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs),
  go_callee: @+ws_args: List<&2, Nt.Wd> -> @+g: Nt.Fn -> @+body_g: Nt.Ins -> @+at_g: U32 -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc_g: U32 ->
    Ss.ProgEnv(c_src, ds, top, ps, ls, m1) ->
    F.At(m1, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)) ->
    Li.Le(Nat.add(Nt.Fn.depth(g, ds), 1n+Fr.length.of2(rest_cs)), 15n) ->
    K.Yes(Nt.Ins.is_valid(body_g, Te.length.of2(ws_args), Ss.Program.funs(c_src), ds, Nt.Fn.depth(g, ds))) ->
    Li.Le(Te.length.of2(ws_args), top) ->
    Li.Le(Ex.Out.top(code.Out(body_g, ws_args)), top) ->
    Is.InstrWordsOk(xs.Out(body_g, ws_args), Re.Nums.trie(ps, ls)) ->
    Bl.Block(xs.Out(body_g, ws_args), Re.Nums.trie(ps, ls), m1, U32.add(at_g, 1), kc_g) ->
    Ss.StateInv(Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), ws_args, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, Bool.not(bank), m1, most) ->
    Aw.At(Md.Steps(k1, cfg, most), m1, U32.add(at_g, 1),
      U32.from_nat(Fr.Fp(1n+Fr.length.of2(rest_cs), top, Bool.not(bank))),
      U32.from_nat(Fr.Alt(1n+Fr.length.of2(rest_cs), top, Bool.not(bank))),
      Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) ->
    ExecOut(InsBound(p, body_g, Ss.Program.funs(c_src)), p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, body_g, ws_args, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), Md.Steps(k1, cfg, most), m1, gs, xs, qs, most)) ->
  ExecOut(InsBound(1n+p, Nt.Ins.goto{e, es}, Ss.Program.funs(c_src)), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match mws me emws eme:
    case None{} _ enone _:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.goto{e, es}, fs), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, xs0), b => run.of2(p, b, xs0, ws, gs_r, pg, most, fs)))),
          Nt.Exp.runs(es, vs, ws, gs_r, pg), mws, enone))
    case Some{+ws_args} None{} evws enone:
      +fs = Ss.Program.funs(c_src)
      out.wrong(InsBound(1n+p, Nt.Ins.goto{e, es}, fs), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, Nt.Ins.goto{e, es}, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
        (%enone : {Nt.Ins.run(1n+p, Nt.Ins.goto{e, es}, vs, Te.of2.of2(ws, gs_r, pg, most), fs) == Nt.Res.word(_, x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), Te.length.of2(ws_args), b => run.of2(p, b, ws_args, ws, gs_r, pg, most, fs))) : Nt.Res}; Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z => Nt.Res.words(z, +xs0 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x0)), List.length(&2, Nt.Wd, xs0), b => run.of2(p, b, xs0, ws, gs_r, pg, most, fs)))),
            Nt.Exp.runs(es, vs, ws, gs_r, pg), mws, evws)))
    case Some{+ws_args} Some{+wg} +evws +eve:
      +t4 = Ss.Program.funs(c_src)
      +t3: Nt.Ins = Nt.Ins.goto{e, es}
      -t1 = ExecOut(InsBound(1n+p, t3, t4), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t3, vs, vs_caller, rest_cs, ws, gs_r, pg, t4, cfg, m, gs, xs, qs, most)
      {\{None: enone3 => (+fs3 = t4; -t5 = Nt.Ins.run(1n+p, t3, vs, Te.of2.of2(ws, gs_r, pg, most), fs3); out.wrong(InsBound(1n+p, t3, fs3), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t3, vs, vs_caller, rest_cs, ws, gs_r, pg, fs3, cfg, m, gs, xs, qs, most, (%enone3 : {t5 == Nt.Res.goto(Nt.Fun.named(fs3, _), Te.length.of2(ws_args), b3 => run.of2(p, b3, ws_args, ws, gs_r, pg, most, fs3)) : Nt.Res}; %eve : {t5 == Nt.Res.word(_, x03 => Nt.Res.goto(Nt.Fun.named(fs3, Nt.Wd.fn(x03)), Te.length.of2(ws_args), b3 => run.of2(p, b3, ws_args, ws, gs_r, pg, most, fs3))) : Nt.Res}; Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z3 => Nt.Res.words(z3, +xs03 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x03 => Nt.Res.goto(Nt.Fun.named(fs3, Nt.Wd.fn(x03)), List.length(&2, Nt.Wd, xs03), b3 => run.of2(p, b3, xs03, ws, gs_r, pg, most, fs3)))), Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws)))); \{Some: +g2 => +efn => {\{None: enone2 => (+fs2 = t4; -t2 = Nt.Ins.run(1n+p, t3, vs, Te.of2.of2(ws, gs_r, pg, most), fs2); out.wrong(InsBound(1n+p, t3, fs2), 1n+p, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, t3, vs, vs_caller, rest_cs, ws, gs_r, pg, fs2, cfg, m, gs, xs, qs, most, (%enone2 : {t2 == Nt.Res.goto(_, Te.length.of2(ws_args), b2 => run.of2(p, b2, ws_args, ws, gs_r, pg, most, fs2)) : Nt.Res}; %efn : {t2 == Nt.Res.goto(Nt.Fun.named(fs2, _), Te.length.of2(ws_args), b2 => run.of2(p, b2, ws_args, ws, gs_r, pg, most, fs2)) : Nt.Res}; %eve : {t2 == Nt.Res.word(_, x02 => Nt.Res.goto(Nt.Fun.named(fs2, Nt.Wd.fn(x02)), Te.length.of2(ws_args), b2 => run.of2(p, b2, ws_args, ws, gs_r, pg, most, fs2))) : Nt.Res}; Equal.cong(Maybe<&2, List<&2, Nt.Wd>>, Nt.Res, z2 => Nt.Res.words(z2, +xs02 => Nt.Res.word(Nt.Exp.run(e, vs, ws, gs_r, pg), x02 => Nt.Res.goto(Nt.Fun.named(fs2, Nt.Wd.fn(x02)), List.length(&2, Nt.Wd, xs02), b2 => run.of2(p, b2, xs02, ws, gs_r, pg, most, fs2)))), Nt.Exp.runs(es, vs, ws, gs_r, pg), Some{ws_args}, evws)))); \{Some: \{Nt.Fun: f0 => +ar => +body_g2 => hfind => exec.goto.arity(Nat.is_eq(ar, Te.length.of2(ws_args)), p, e, es, r, ws_args, wg, g2, f0, ar, body_g2, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d, {==}, evws, eve, efn, hfind, henv, hvs_top, htop_o, hd_sp, hve, hves, hany, hd14, hiw, hdat, hsi, hb, at, go_callee(ws_args)(g2)(body_g2)); \{}}; \{}}} : @mf2: Maybe<&2, Nt.Fun> -> @emf2: {Nt.Fun.find(t4, g2) == mf2 : Maybe<&2, Nt.Fun>} -> t1}(Nt.Fun.find(t4, g2), {==}); \{}}} : @mg2: Maybe<&2, Nt.Fn> -> @emg2: {Nt.Wd.fn(wg) == mg2 : Maybe<&2, Nt.Fn>} -> t1}(Nt.Wd.fn(wg), {==})

def exec.ins(+nf: Nat, c: Nt.Ins, +r: Cd.Out,
  +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +vs: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>,
  +bank: Bool, +bank_caller: Bool, +pc_call: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +d: Nat,
  +hmost: K.Yes(U32.is_lt(most, 65536)),
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, m),
  +hdat: F.At(m, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)),
  +hvc_top: Li.Le(1n+Te.length.of2(vs_caller), top),
  +hd_sp: le.of2(d, rest_cs),
  +hvi: K.Yes(Nt.Ins.is_valid(c, List.length(&2, Nt.Wd, vs), Ss.Program.funs(c_src), ds, d)),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(code.of3(c, vs, r)), top),
  +hiw: Is.InstrWordsOk(Ex.Out.xs(code.of3(c, vs, r)), Re.Nums.trie(ps, ls)),
  +hsi: StateInv.trie(ps, ls, top, ws, gs_r, pg, most, vs, pc_call, bank_caller, vs_caller, rest_cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(code.of3(c, vs, r)), Re.Nums.trie(ps, ls), m, pc, kc),
  at: at.Fp(cfg, m, pc, rest_cs, top, bank, gs, xs, qs)) ->
  ExecOut(InsBound(nf, c, Ss.Program.funs(c_src)), nf, Re.Nums.trie(ps, ls), top, U32.from_nat(Nat.double(top)), bank_caller, pc_call, c, vs, vs_caller, rest_cs, ws, gs_r, pg, Ss.Program.funs(c_src), cfg, m, gs, xs, qs, most):
  match nf:
    case 0n:
      match c hvi htop_o hiw hb:
        case Nt.Ins.let{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.let.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 0n, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hvs_top, htop0, hiw0, hsi, hb0, at,
            +w => k1 => +m1 => pc1 => kc1 => +s3 => hvs2 => htd => hiwd => hbd => hsi1 => at1 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.if{+o, +x, +y, +h_ins, +m_ins} +hvi0 +htop0 +hiw0 hb0:
          +t2 = Nt.Test.is_valid(o)
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +t4 = Te3.of3.of2(h_ins, t, fs, ds, d)
          +t3 = Nt.Exp.is_valid(y, t)
          +t1 = Nt.Exp.is_valid(x, t)
          +v1 = K.and.l(t2 && t1 && t3 && t4, Te3.of3.of2(m_ins, t, fs, ds, d), hvi0)
          +hvm = K.and.r(t2 && t1 && t3 && t4, Te3.of3.of2(m_ins, t, fs, ds, d), hvi0)
          +v2 = K.and.l(t2 && t1 && t3, t4, v1)
          +hvh = K.and.r(t2 && t1 && t3, t4, v1)
          +v3 = K.and.l(t2 && t1, t3, v2)
          +hvy = K.and.r(t2 && t1, t3, v2)
          +hvo = K.and.l(t2, t1, v3)
          +hvx = K.and.r(t2, t1, v3)
          exec.if.of(Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg), 0n, o, x, y, h_ins, m_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hvo, hvx, hvy, hiw0, hsi, hb0, at,
            +k1 => +m1 => +pc1 => +kc1 => +s3 => hth => hiwh => hbh => hsi1 => at1 =>
              exec.ins(0n, h_ins, Cd.Ins.code(m_ins, t, r), c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvh, hvs_top, hth, hiwh, hsi1, hbh, at1),
            k1 => +m1 => pc1 => kc1 => +s3 => htm => hiwm => hbm => hsi1 => at1 =>
              exec.ins(0n, m_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvm, hvs_top, htm, hiwm, hsi1, hbm, at1))
        case Nt.Ins.cell{+ct, +es, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +hves = K.and.l(Nt.Exp.all_valid(es, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.all_valid(es, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.cell.of(Nt.Exp.runs(es, vs, ws, gs_r, pg), 0n, ct, es, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hves, hiw0, hsi, hb0, at,
            +w => ws2 => gs_r2 => k1 => +m1 => pc1 => kc1 => +s3 => hvs2 => htd => hiwd => hbd => hsi1 => at1 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r2, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.store{+a, +i, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +t6 = Nt.Exp.is_valid(e, t)
          +t5 = Nt.Exp.is_valid(a, t)
          +v1 = K.and.l(t5 && t6, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(t5 && t6, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hva = K.and.l(t5, t6, v1)
          +hve = K.and.r(t5, t6, v1)
          exec.store.of(Nt.Exp.run(a, vs, ws, gs_r, pg), 0n, a, i, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hve, hiw0, hsi, hb0, at,
            ws2 => k1 => +m1 => pc1 => kc1 => +s3 => htd => hiwd => hbd => hsi1 => at1 =>
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.set{+i, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +t7 = Nt.Exp.is_valid(e, t)
          +v1 = K.and.l(Nat.is_lt(i, 8n) && t7, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nat.is_lt(i, 8n) && t7, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hi8 = K.lt.le(i, 8n, K.and.l(Nat.is_lt(i, 8n), t7, v1))
          +hve = K.and.r(Nat.is_lt(i, 8n), t7, v1)
          exec.set.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 0n, i, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hi8, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            gs_r2 => k1 => +m1 => pc1 => kc1 => +s3 => htd => hiwd => hbd => hsi1 => at1 =>
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r2, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.put{+a, +x, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +t10 = Nt.Exp.is_valid(e, t)
          +t9 = Nt.Exp.is_valid(x, t)
          +t8 = Nt.Exp.is_valid(a, t)
          +v1 = K.and.l(t8 && t9 && t10, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(t8 && t9 && t10, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +v2 = K.and.l(t8 && t9, t10, v1)
          +hve = K.and.r(t8 && t9, t10, v1)
          +hva = K.and.l(t8, t9, v2)
          +hvx = K.and.r(t8, t9, v2)
          exec.put.of(0n, a, x, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            wd.place.split(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)),
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hvx, hve, hiw0, hsi, hb0, at,
            ws2 => k1 => +m1 => pc1 => kc1 => +s3 => htd => hiwd => hbd => hsi1 => at1 =>
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.grow{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.grow.of(0n, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            res.num.split(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.grow(Te.of2.of2(ws, gs_r, pg, most), k), w => s2 => Nt.Ins.run(0n, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            hmost, hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => ws2 => pg2 => k1 => +m1 => pc1 => kc1 => gs1 => +s3 => hvs2 => htd => hiwd => hbd => hsi1 => at1 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg2,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs1, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_get{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.flat_get.of(0n, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            flat.get.split(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)),
            hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => k1 => +m1 => pc1 => kc1 => +s3 => hvs2 => htd => hiwd => hbd => hsi1 => at1 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_set{+a, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +t12 = Nt.Exp.is_valid(e, t)
          +t11 = Nt.Exp.is_valid(a, t)
          +v1 = K.and.l(t11 && t12, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(t11 && t12, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hva = K.and.l(t11, t12, v1)
          +hve = K.and.r(t11, t12, v1)
          exec.flat_set.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 0n, a, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hve, hiw0, hsi, hb0, at,
            ws2 => k1 => +m1 => pc1 => kc1 => +s3 => htd => hiwd => hbd => hsi1 => at1 =>
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_grow{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.flat_grow.of(0n, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            res.num.split(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.flat.grow(Te.of2.of2(ws, gs_r, pg, most), k), w => s2 => Nt.Ins.run(0n, d_ins, Nt.Wds.snoc(vs, w), s2, fs))),
            hmost, hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => ws2 => pg2 => k1 => +m1 => pc1 => kc1 => gs1 => +s3 => hvs2 => htd => hiwd => hbd => hsi1 => at1 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg2,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs1, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.ret{+e} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          exec.ret.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 0n, e, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hvs_top, htop0, hvc_top, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hvi0, hdat, hiw0, hsi, hb0, at)
        case Nt.Ins.trap{} _ _ _ hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          exec.trap(0n, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), to_hsp.of2(d, rest_cs, hd_sp), hsi, hb0, at)
        case Nt.Ins.call{+u, +es, +d_ins} _ _ _ _:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +two = U32.from_nat(Nat.double(top))
          out.more.at(InsBound(0n, c, fs), 0n, n, top, two, bank_caller, pc_call,
            c, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, 0n, m, m, pc,
            Fr.from_nat.of23(rest_cs, top, bank),
            Fr.from_nat.of22(rest_cs, top, bank),
            Fr.from_nat.of10(rest_cs), gs, xs, qs, most, {==}, {==}, at)
        case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +t14 = Nt.Test.is_valid(o)
          +fs = Ss.Program.funs(c_src)
          +t18 = Te3.of2.of2(u, es, fs, ds, d)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +two = U32.from_nat(Nat.double(top))
          +t = List.length(&2, Nt.Wd, vs)
          +t17 = Nt.Exp.all_valid(es, t)
          +t16 = Nt.Exp.is_valid(a, t)
          +t15 = Nt.Exp.is_valid(y, t)
          +t13 = Nt.Exp.is_valid(x, t)
          +v1 = K.and.l(t14 && t13 && t15 && t16 && t17 && t18, Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(t14 && t13 && t15 && t16 && t17 && t18, Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +v2 = K.and.l(t14 && t13 && t15 && t16 && t17, t18, v1)
          +hcv = K.and.r(t14 && t13 && t15 && t16 && t17, t18, v1)
          +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), hcv)
          +v3 = K.and.l(t14 && t13 && t15 && t16, t17, v2)
          +hves = K.and.r(t14 && t13 && t15 && t16, t17, v2)
          +v4 = K.and.l(t14 && t13 && t15, t16, v3)
          +hva = K.and.r(t14 && t13 && t15, t16, v3)
          +v5 = K.and.l(t14 && t13, t15, v4)
          +hvy = K.and.r(t14 && t13, t15, v4)
          +hvo = K.and.l(t14, t13, v5)
          +hvx = K.and.r(t14, t13, v5)
          exec.fix.of(Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg), 0n, o, x, y, a, u, es, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
            {==}, {==}, henv, hvs_top, htop0, hvc_top, hd_sp, hvo, hvx, hvy, hva, hves, hd_lt, hiw0, hdat, hsi, hb0, at,
            +wa => k_all => +m_d => pc_d => kc_d => +s3 => hvs2 => htd => hiwd => hbd => hsi_d => at_d =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, wa), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, wa), 1n+t, Ct.snoc.len(vs, wa)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(0n, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k_all, cfg, most), m_d, pc_d, kc_d, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m_d, s3, henv), dat.same3(m, m_d, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi_d, hbd, at_d),
            +p0 => eq => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ =>
              K.ft(ExecOut(InsBound(1n+p0, c, fs), 1n+p0, n, top, two, bank_caller, pc_call, c, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most), (%eq : {Nat.is_eq(0n, 0n) == Nat.is_eq(0n, _) : Bool}; {==})))
        case Nt.Ins.jump{+f, +es} _ _ _ _:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +two = U32.from_nat(Nat.double(top))
          out.more.at(InsBound(0n, c, fs), 0n, n, top, two, bank_caller, pc_call,
            c, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, 0n, m, m, pc,
            Fr.from_nat.of23(rest_cs, top, bank),
            Fr.from_nat.of22(rest_cs, top, bank),
            Fr.from_nat.of10(rest_cs), gs, xs, qs, most, {==}, {==}, at)
        case Nt.Ins.goto{+e, +es} _ _ _ _:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +two = U32.from_nat(Nat.double(top))
          out.more.at(InsBound(0n, c, fs), 0n, n, top, two, bank_caller, pc_call,
            c, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, 0n, m, m, pc,
            Fr.from_nat.of23(rest_cs, top, bank),
            Fr.from_nat.of22(rest_cs, top, bank),
            Fr.from_nat.of10(rest_cs), gs, xs, qs, most, {==}, {==}, at)
    case 1n+p:
      match c hvi htop_o hiw hb:
        case Nt.Ins.let{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.let.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 1n+p, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hvs_top, htop0, hiw0, hsi, hb0, at,
            +w => k1 => +m1 => pc1 => kc1 => +s3 => hvs2 => htd => hiwd => hbd => hsi1 => at1 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.if{+o, +x, +y, +h_ins, +m_ins} +hvi0 +htop0 +hiw0 hb0:
          +t20 = Nt.Test.is_valid(o)
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +t22 = Te3.of3.of2(h_ins, t, fs, ds, d)
          +t21 = Nt.Exp.is_valid(y, t)
          +t19 = Nt.Exp.is_valid(x, t)
          +v1 = K.and.l(t20 && t19 && t21 && t22, Te3.of3.of2(m_ins, t, fs, ds, d), hvi0)
          +hvm = K.and.r(t20 && t19 && t21 && t22, Te3.of3.of2(m_ins, t, fs, ds, d), hvi0)
          +v2 = K.and.l(t20 && t19 && t21, t22, v1)
          +hvh = K.and.r(t20 && t19 && t21, t22, v1)
          +v3 = K.and.l(t20 && t19, t21, v2)
          +hvy = K.and.r(t20 && t19, t21, v2)
          +hvo = K.and.l(t20, t19, v3)
          +hvx = K.and.r(t20, t19, v3)
          exec.if.of(Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg), 1n+p, o, x, y, h_ins, m_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hvo, hvx, hvy, hiw0, hsi, hb0, at,
            +k1 => +m1 => +pc1 => +kc1 => +s3 => hth => hiwh => hbh => hsi1 => at1 =>
              exec.ins(1n+p, h_ins, Cd.Ins.code(m_ins, t, r), c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvh, hvs_top, hth, hiwh, hsi1, hbh, at1),
            k1 => +m1 => pc1 => kc1 => +s3 => htm => hiwm => hbm => hsi1 => at1 =>
              exec.ins(1n+p, m_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvm, hvs_top, htm, hiwm, hsi1, hbm, at1))
        case Nt.Ins.cell{+ct, +es, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +hves = K.and.l(Nt.Exp.all_valid(es, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.all_valid(es, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.cell.of(Nt.Exp.runs(es, vs, ws, gs_r, pg), 1n+p, ct, es, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hves, hiw0, hsi, hb0, at,
            +w => ws2 => gs_r2 => k1 => +m1 => pc1 => kc1 => +s3 => hvs2 => htd => hiwd => hbd => hsi1 => at1 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r2, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.store{+a, +i, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +t24 = Nt.Exp.is_valid(e, t)
          +t23 = Nt.Exp.is_valid(a, t)
          +v1 = K.and.l(t23 && t24, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(t23 && t24, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hva = K.and.l(t23, t24, v1)
          +hve = K.and.r(t23, t24, v1)
          exec.store.of(Nt.Exp.run(a, vs, ws, gs_r, pg), 1n+p, a, i, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hve, hiw0, hsi, hb0, at,
            ws2 => k1 => +m1 => pc1 => kc1 => +s3 => htd => hiwd => hbd => hsi1 => at1 =>
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.set{+i, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +t25 = Nt.Exp.is_valid(e, t)
          +v1 = K.and.l(Nat.is_lt(i, 8n) && t25, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nat.is_lt(i, 8n) && t25, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hi8 = K.lt.le(i, 8n, K.and.l(Nat.is_lt(i, 8n), t25, v1))
          +hve = K.and.r(Nat.is_lt(i, 8n), t25, v1)
          exec.set.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 1n+p, i, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hi8, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            gs_r2 => k1 => +m1 => pc1 => kc1 => +s3 => htd => hiwd => hbd => hsi1 => at1 =>
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r2, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.put{+a, +x, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +t28 = Nt.Exp.is_valid(e, t)
          +t27 = Nt.Exp.is_valid(x, t)
          +t26 = Nt.Exp.is_valid(a, t)
          +v1 = K.and.l(t26 && t27 && t28, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(t26 && t27 && t28, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +v2 = K.and.l(t26 && t27, t28, v1)
          +hve = K.and.r(t26 && t27, t28, v1)
          +hva = K.and.l(t26, t27, v2)
          +hvx = K.and.r(t26, t27, v2)
          exec.put.of(1n+p, a, x, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            wd.place.split(Nt.Exp.run(a, vs, ws, gs_r, pg), Nt.Exp.run(x, vs, ws, gs_r, pg)),
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hvx, hve, hiw0, hsi, hb0, at,
            ws2 => k1 => +m1 => pc1 => kc1 => +s3 => htd => hiwd => hbd => hsi1 => at1 =>
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.grow{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.grow.of(1n+p, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            res.num.split(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.grow(Te.of2.of2(ws, gs_r, pg, most), k), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))),
            hmost, hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => ws2 => pg2 => k1 => +m1 => pc1 => kc1 => gs1 => +s3 => hvs2 => htd => hiwd => hbd => hsi1 => at1 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg2,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs1, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_get{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.flat_get.of(1n+p, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            flat.get.split(Nt.Mem.get(ws, Nt.Flat.at()), Nt.Exp.run(e, vs, ws, gs_r, pg)),
            hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => k1 => +m1 => pc1 => kc1 => +s3 => hvs2 => htd => hiwd => hbd => hsi1 => at1 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_set{+a, +e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +t30 = Nt.Exp.is_valid(e, t)
          +t29 = Nt.Exp.is_valid(a, t)
          +v1 = K.and.l(t29 && t30, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hvd = K.and.r(t29 && t30, Te3.of3.of2(d_ins, t, fs, ds, d), hvi0)
          +hva = K.and.l(t29, t30, v1)
          +hve = K.and.r(t29, t30, v1)
          exec.flat_set.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 1n+p, a, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, prog_env.top1(c_src, ds, top, ps, ls, m, henv), hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hva, hve, hiw0, hsi, hb0, at,
            ws2 => k1 => +m1 => pc1 => kc1 => +s3 => htd => hiwd => hbd => hsi1 => at1 =>
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd, hvs_top, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.flat_grow{+e, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +t = List.length(&2, Nt.Wd, vs)
          +hve = K.and.l(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(Nt.Exp.is_valid(e, t), Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          exec.flat_grow.of(1n+p, e, d_ins, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            res.num.split(Nt.Exp.run(e, vs, ws, gs_r, pg), k => Nt.Res.made(Nt.State.flat.grow(Te.of2.of2(ws, gs_r, pg, most), k), w => s2 => Te2.run.snoc(p, d_ins, vs, w, s2, fs))),
            hmost, hvs_top, htop0, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hve, hiw0, hsi, hb0, at,
            +w => ws2 => pg2 => k1 => +m1 => pc1 => kc1 => gs1 => +s3 => hvs2 => htd => hiwd => hbd => hsi1 => at1 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r, pg2,
                Md.Steps(k1, cfg, most), m1, pc1, kc1, gs1, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m1, s3, henv), dat.same3(m, m1, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi1, hbd, at1))
        case Nt.Ins.ret{+e} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          exec.ret.of(Nt.Exp.run(e, vs, ws, gs_r, pg), 1n+p, e, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            {==}, hvs_top, htop0, hvc_top, to_hsp.of2(d, rest_cs, hd_sp),
            prog_env.bools(c_src, ds, top, ps, ls, m, henv), prog_env.inj(c_src, ds, top, ps, ls, m, henv),
            hvi0, hdat, hiw0, hsi, hb0, at)
        case Nt.Ins.trap{} _ _ _ hb0:
          +fs = Ss.Program.funs(c_src)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          exec.trap(1n+p, r, n, top, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, fs, cfg, m, pc, kc, gs, xs, qs, most,
            prog_env.top1(c_src, ds, top, ps, ls, m, henv), to_hsp.of2(d, rest_cs, hd_sp), hsi, hb0, at)
        case Nt.Ins.call{+u, +es, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +t31 = Te3.of2.of2(u, es, fs, ds, d)
          +t = List.length(&2, Nt.Wd, vs)
          +t32 = Nt.Exp.all_valid(es, t)
          +v1 = K.and.l(t32 && t31, Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(t32 && t31, Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hves = K.and.l(t32, t31, v1)
          +hcv = K.and.r(t32, t31, v1)
          +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), hcv)
          exec.call.of(Nt.Exp.runs(es, vs, ws, gs_r, pg), p, u, es, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
            {==}, henv, hvs_top, htop0, hd_sp, hves, hd_lt, hiw0, hsi, hb0, at,
            +ws_args => body_f => at_f => +pc_c => +k1 => m1 => kc_f => henv1 => hdat_c => hvs1 => hd_sp_f => hvi_f => hws_top => htop_f => hiw_f => hb_f => hsi_1 => at_1 =>
              exec.ins(p, body_f, Cd.Out{0, Te.length.of2(ws_args), Nil{}}, c_src, ds, top, ps, ls, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, False{}, bank, pc_c, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1), kc_f, gs, xs, qs, most, Nt.Fn.depth(Nt.Fn.rt{u}, ds), hmost, henv1, hdat_c, hvs1, hd_sp_f, hvi_f, hws_top, htop_f, hiw_f, hsi_1, hb_f, at_1),
            +w_out => ws2 => gs_r2 => pg2 => k1 => k2 => +m2 => pc_c => kc_a => gs2 => +s3 => hvs2 => htd => hiwd => hbd => hsi2 => at2 =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w_out), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, Ct.snoc.len(vs, w_out)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r2, pg2,
                Md.Steps.of3(k2, k1, cfg, most), m2, U32.add(pc_c, 4), kc_a, gs2, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m2, s3, henv), dat.same3(m, m2, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi2, hbd, at2))
        case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} +hvi0 +htop0 +hiw0 hb0:
          +t34 = Nt.Test.is_valid(o)
          +fs = Ss.Program.funs(c_src)
          +t38 = Te3.of2.of2(u, es, fs, ds, d)
          +n : Re.Nums = Re.Nums.trie(ps, ls)
          +two = U32.from_nat(Nat.double(top))
          +t = List.length(&2, Nt.Wd, vs)
          +t37 = Nt.Exp.all_valid(es, t)
          +t36 = Nt.Exp.is_valid(a, t)
          +t35 = Nt.Exp.is_valid(y, t)
          +t33 = Nt.Exp.is_valid(x, t)
          +v1 = K.and.l(t34 && t33 && t35 && t36 && t37 && t38, Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +hvd = K.and.r(t34 && t33 && t35 && t36 && t37 && t38, Nt.Ins.is_valid(d_ins, 1n+t, fs, ds, d), hvi0)
          +v2 = K.and.l(t34 && t33 && t35 && t36 && t37, t38, v1)
          +hcv = K.and.r(t34 && t33 && t35 && t36 && t37, t38, v1)
          +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), hcv)
          +v3 = K.and.l(t34 && t33 && t35 && t36, t37, v2)
          +hves = K.and.r(t34 && t33 && t35 && t36, t37, v2)
          +v4 = K.and.l(t34 && t33 && t35, t36, v3)
          +hva = K.and.r(t34 && t33 && t35, t36, v3)
          +v5 = K.and.l(t34 && t33, t35, v4)
          +hvy = K.and.r(t34 && t33, t35, v4)
          +hvo = K.and.l(t34, t33, v5)
          +hvx = K.and.r(t34, t33, v5)
          exec.fix.of(Nt.Exp.run(x, vs, ws, gs_r, pg), Nt.Exp.run(y, vs, ws, gs_r, pg), 1n+p, o, x, y, a, u, es, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
            {==}, {==}, henv, hvs_top, htop0, hvc_top, hd_sp, hvo, hvx, hvy, hva, hves, hd_lt, hiw0, hdat, hsi, hb0, at,
            +wa => k_all => +m_d => pc_d => kc_d => +s3 => +hvs2 => +htd => +hiwd => hbd => hsi_d => at_d =>
              +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, wa), fs, ds, d)) =
                (%Equal.sym(Nat, Te.length.of3(vs, wa), 1n+t, Ct.snoc.len(vs, wa)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
              exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, wa), vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k_all, cfg, most), m_d, pc_d, kc_d, gs, xs, qs, most, d, hmost,
                Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m_d, s3, henv), dat.same3(m, m_d, pc_call, vs_caller, s3, hdat),
                hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi_d, hbd, at_d),
            p0 => eq => +k_t => m_t => pc_t => kc_t => hk_t => s3_t => ef_st => henv_t => ht_m0 => hiw_m0 => hdat_t => hsi_t => hb_t => at_t =>
              +ep = K.succ.inj(p, p0, eq)
              %ep : ExecOut(InsBound(1n+_, c, fs), 1n+_, n, top, two, bank_caller, pc_call, c, vs, vs_caller, rest_cs, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)
              exec.fix.false.exps(Nt.Exp.runs(es, vs, ws, gs_r, pg), p, o, x, y, a, u, es, d_ins, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, k_t, m, m_t, pc_t, kc_t, gs, xs, qs, most, d,
                {==}, hk_t, s3_t, ef_st, henv_t, hvs_top, hvc_top, hd_sp, hves, hd_lt, ht_m0, hiw_m0, hdat_t, hsi_t, hb_t, at_t,
                +ws_args => body_f => at_f => pc_c => +k1 => m1 => kc_f => henv1 => hdat_c => hvs1 => hd_sp_f => hvi_f => hws_top => htop_f => hiw_f => hb_f => hsi_1 => at_1 =>
                  exec.ins(p, body_f, Cd.Out{0, Te.length.of2(ws_args), Nil{}}, c_src, ds, top, ps, ls, ws_args, vs, Con{Fr.Saved{pc_call, bank_caller, vs_caller}, rest_cs}, False{}, bank, pc_c, ws, gs_r, pg,
                    Md.Steps.of3(k1, k_t, cfg, most), m1, U32.add(at_f, 1), kc_f, gs, xs, qs, most, Nt.Fn.depth(Nt.Fn.rt{u}, ds), hmost, henv1, hdat_c, hvs1, hd_sp_f, hvi_f, hws_top, htop_f, hiw_f, hsi_1, hb_f, at_1),
                +w_out => ws2 => gs_r2 => pg2 => k1 => k2 => k3 => +m3 => pc3 => kc3 => gs2 => +s3 => hvs2 => htd => hiwd => hbd => hsi3 => at3 =>
                  +hvd2 : K.Yes(Nt.Ins.is_valid(d_ins, Te.length.of3(vs, w_out), fs, ds, d)) =
                    (%Equal.sym(Nat, Te.length.of3(vs, w_out), 1n+t, Ct.snoc.len(vs, w_out)) : K.Yes(Nt.Ins.is_valid(d_ins, _, fs, ds, d)); hvd)
                  exec.ins(1n+p, d_ins, r, c_src, ds, top, ps, ls, Nt.Wds.snoc(vs, w_out), vs_caller, rest_cs, bank, bank_caller, pc_call, ws2, gs_r2, pg2,
                    Md.Steps.Steps22(k3, k2, k1, k_t, cfg, most), m3, pc3, kc3, gs2, xs, qs, most, d, hmost,
                    Ss.prog_env.same3(c_src, ds, top, ps, ls, m, m3, s3, henv), dat.same3(m, m3, pc_call, vs_caller, s3, hdat),
                    hvc_top, hd_sp, hvd2, hvs2, htd, hiwd, hsi3, hbd, at3)))
        case Nt.Ins.jump{+f, +es} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +t39 = Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
          +t = List.length(&2, Nt.Wd, vs)
          +t40 = Nt.Exp.all_valid(es, t)
          +v1 = K.and.l(t40 && t39, Nat.is_le(Nt.Fn.depth(f, ds), d), hvi0)
          +hd_le = K.and.r(t40 && t39, Nat.is_le(Nt.Fn.depth(f, ds), d), hvi0)
          +hves = K.and.l(t40, t39, v1)
          exec.jump.of(Nt.Exp.runs(es, vs, ws, gs_r, pg), p, f, es, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
            {==}, henv, hvs_top, htop0, hd_sp, hves, hd_le, hiw0, hdat, hsi, hb0, at,
            +ws_args => body_f => at_f => k1 => m1 => kc_f => henv1 => hdat1 => hd_sp_f => hvi_f => hws_top => htop_f => hiw_f => hb_f => hsi_1 => at_1 =>
              exec.ins(p, body_f, Cd.Out{0, Te.length.of2(ws_args), Nil{}}, c_src, ds, top, ps, ls, ws_args, vs_caller, rest_cs, Bool.not(bank), bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, U32.add(at_f, 1), kc_f, gs, xs, qs, most, Nt.Fn.depth(f, ds), hmost, henv1, hdat1, hvc_top, hd_sp_f, hvi_f, hws_top, htop_f, hiw_f, hsi_1, hb_f, at_1))
        case Nt.Ins.goto{+e, +es} +hvi0 +htop0 +hiw0 hb0:
          +fs = Ss.Program.funs(c_src)
          +t43 = Te3.any_takes.of2(fs, es)
          +t = List.length(&2, Nt.Wd, vs)
          +t42 = Nt.Exp.is_valid(e, t)
          +t41 = Nt.Exp.all_valid(es, t)
          +v1 = K.and.l(t42 && t41 && t43, Nat.is_le(Nt.Call.limit(), d), hvi0)
          +hd14 = K.and.r(t42 && t41 && t43, Nat.is_le(Nt.Call.limit(), d), hvi0)
          +v2 = K.and.l(t42 && t41, t43, v1)
          +hany = K.and.r(t42 && t41, t43, v1)
          +hve = K.and.l(t42, t41, v2)
          +hves = K.and.r(t42, t41, v2)
          exec.goto.of(Nt.Exp.runs(es, vs, ws, gs_r, pg), Nt.Exp.run(e, vs, ws, gs_r, pg), p, e, es, r, c_src, ds, top, ps, ls, vs, vs_caller, rest_cs, bank, bank_caller, pc_call, ws, gs_r, pg, cfg, m, pc, kc, gs, xs, qs, most, d,
            {==}, {==}, henv, hvs_top, htop0, hd_sp, hve, hves, hany, hd14, hiw0, hdat, hsi, hb0, at,
            +ws_args => g => body_g => at_g => k1 => m1 => kc_g => henv1 => hdat1 => hd_sp_g => hvi_g => hws_top => htop_g => hiw_g => hb_g => hsi_1 => at_1 =>
              exec.ins(p, body_g, Cd.Out{0, Te.length.of2(ws_args), Nil{}}, c_src, ds, top, ps, ls, ws_args, vs_caller, rest_cs, Bool.not(bank), bank_caller, pc_call, ws, gs_r, pg,
                Md.Steps(k1, cfg, most), m1, U32.add(at_g, 1), kc_g, gs, xs, qs, most, Nt.Fn.depth(g, ds), hmost, henv1, hdat1, hvc_top, hd_sp_g, hvi_g, hws_top, htop_g, hiw_g, hsi_1, hb_g, at_1))

# Section 5: Top-Level Entry Point (`exec.fn` matching `Ss.ExecFn`)
# -----------------------------------------------------------------

def exec.fn(+c_src: Rp.Source, +nf: Nat) -> Ss.ExecFn(c_src, nf, FnBound(nf, Ss.Program.funs(c_src))):
  +ds => +top => +ps => +ls => +u => +at_f => +body =>
  +vs_args => +vs_caller => +bank => +pc_call =>
  +ws => +gs_r => +pg =>
  +cfg => +m => +gs => +xs => +qs => +most =>
  hmost => +henv => hpl => +hfind => hdat => hvc_top => hsi0 => hat0 =>
    +fs = Ss.Program.funs(c_src)
    +n : Re.Nums = Re.Nums.trie(ps, ls)
    +ar = Te.length.of2(vs_args)
    +etwo = {(+e1 : {U32.mul(2, U32.from_nat(top)) == Gro.U(Nat.mul(2n, top)) : U32} = Wri.u32.mul.nat(2n, top, {==}); +e2 : {Nat.mul(2n, top) == Nat.double(top) : Nat} = %Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)) : {Nat.add(top, Nat.add(top, 0n)) == _ : Nat}; Equal.cong(Nat, Nat, z => Nat.add(top, z), Nat.add(top, 0n), top, K.add.zero(top)); %Equal.sym(U32, U32.from_nat(Nat.double(top)), Gro.U(Nat.double(top)), N.u32.from(Nat.double(top))) : {U32.mul(2, U32.from_nat(top)) == _ : U32}; %e2 : {U32.mul(2, U32.from_nat(top)) == Gro.U(_) : U32}; e1) : {U32.mul(2, U32.from_nat(top)) == U32.from_nat(Nat.double(top)) : U32}}
    +hsi : Ss.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs_args, [Fr.Saved{pc_call, bank, vs_caller}], False{}, m, most) =
      (%etwo : Ss.StateInv(n, top, _, ws, gs_r, pg, U32.to_nat(most), vs_args, [Fr.Saved{pc_call, bank, vs_caller}], False{}, m, most); hsi0)
    hat : Aw.At(cfg, m, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs) =
      (%etwo : Aw.At(cfg, m, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, _, 4294967295, gs, xs, qs); hat0)
    with.prog_body(fs, ds, top, n, m, Nt.Fn.rt{u}, Nt.Fn.rt{u}, ar, body,
      Ss.CallOut(FnBound(nf, fs), nf, n, top, U32.mul(2, U32.from_nat(top)), bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most),
      lookup.prog_env(c_src, ds, top, ps, ls, m, Nt.Fn.rt{u}, Nt.Fn.rt{u}, ar, body, henv, hfind),
      +at_f2 => hpl2 => _ => hvi => +htop_f => hiw_f => _ => +hb_f2 =>
        +eat = {\{Re.Nums: ps2 => _ => ha0 => hb0 => K.some.inj(U32, at_f2, at_f, (%ha0 : {_ == Some{at_f} : Maybe<&2, U32>}; hb0)); \{}} : @n2: Re.Nums -> @ha2: Re.Place.at(n2, Nt.Fn.rt{u}, at_f2) -> @hb2: Re.Place.at(n2, Nt.Fn.rt{u}, at_f) -> {at_f2 == at_f : U32}}(n, hpl2, hpl)
        +out_f = Te.code.Out(body, ar)
        +kc_f = U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(out_f))), 2n))
        +hb_f : Bl.Block(Ex.Out.xs(out_f), n, m, U32.add(at_f, 1), kc_f) =
          (%eat : Bl.Block(Ex.Out.xs(out_f), n, m, U32.add(_, 1), U32.add(U32.add(_, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(out_f))), 2n))); hb_f2)
        +hvs_top = K.le.trans(ar, Ex.Out.top(out_f), top, Is.out.top.ins_code.ge(body, ar, Cd.Out{0, ar, Nil{}}), htop_f)
        +hd_sp : Li.Le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 1n), 15n) =
          Li.le([Nt.Fn.depth(Nt.Fn.rt{u}, ds)], [Li.F{Li.V{0n}, Li.C{14n}}], Li.P{Li.V{0n}, Li.C{1n}}, Li.C{15n}, (fn.depth.le14(Nt.Fn.rt{u}, ds), {==}))
        res = out.weaken(InsBound(nf, body, fs), FnBound(nf, fs), nf, n, top, U32.from_nat(Nat.double(top)), bank, pc_call, body, vs_args, vs_caller, Nil{}, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most,
          fn.bound.find(nf, fs, Nt.Fn.rt{u}, Nt.Fn.rt{u}, ar, body, hfind),
          exec.ins(nf, body, Cd.Out{0, ar, Nil{}}, c_src, ds, top, ps, ls, vs_args, vs_caller, Nil{}, False{}, bank, pc_call, ws, gs_r, pg, cfg, m, U32.add(at_f, 1), kc_f, gs, xs, qs, most, Nt.Fn.depth(Nt.Fn.rt{u}, ds),
            hmost, henv, hdat, hvc_top, hd_sp, hvi, hvs_top, htop_f, hiw_f, hsi, hb_f, hat))
        %Equal.sym(U32, U32.mul(2, U32.from_nat(top)), U32.from_nat(Nat.double(top)), etwo) :
          Ss.CallOut(FnBound(nf, fs), nf, n, top, _, bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, fs, cfg, m, gs, xs, qs, most)
        res)
