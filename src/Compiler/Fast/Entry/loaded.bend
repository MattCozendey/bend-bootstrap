import Base
import ../../../Book/impl.bend as Bk
import ../../../Wasm/impl.bend as Wa
import ../../impl.bend as Compiler
import ../../Cir/impl.bend as Cr
import ../../Machine/impl.bend as Mc
import ../../need_big.bend as N
import ../../img_small.bend as G
import ../../Cir/module_round_trip.bend as M
import ../../Cir/runs_as_cir.bend as Run
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_code_size.bend as CS
import ../../Codegen/impl.bend as C
import ../../Codegen/spec.bend as S
import ../../Codegen/proof.bend as P
import ../../Codegen/size.bend as Size
import ../../Codegen/valid.bend as V
import ./check.bend as T
import ./words.bend as Words
import ./schema.bend as ABI
import ./output.bend as Out
import ./install.bend as L
import ./isolated.bend as Iso
import ./encoded.bend as Enc
import ./link.bend as Link
import ./load.bend as Load

# Reserve half of 2^31 for the original functions and half for any
# added checks plus the vector header. Neither side needs encoded bytes.
def extra(+q: Nat, +x: Nat, +y: Nat) -> Data:
  N.Le(5n+x, Nat.add(q, y))

def allowance(plan: Maybe<List<&2, T.Check>>) -> Nat:
  match plan:
    case None{}: 0n
    case Some{tests}: 31n+M.ib(T.body(tests, Out.code()))

def budget() -> N.Le(5n+allowance(Words.plan(ABI.empty())), N.D(30n, 1n)):
  N.le_trans(5n+allowance(Words.plan(ABI.empty())), N.D(14n, 1n), N.D(30n, 1n), Unit{},
    V.d_le_d(1n, 14n, 30n, 16n, {==}))

def none(+q: Nat, +x: Nat, h: N.Le(5n, q)) -> extra(q, x, x):
  N.add_mono(5n, q, x, x, h, N.le_refl(x))

def sized(ok: Bool, +q: Nat, +h5: N.Le(5n, q), +n: U32, +ts: List<&2, T.Check>, +xs: List<&2, Wa.Wasm.Instr>,
  h: N.Le(5n+allowance(Some{ts}), q)) ->
  extra(q, M.ib(L.sized(ok, n, ts, xs)), M.ib(xs)):
  match ok:
    case True{}: none(q, M.ib(xs), h5)
    case False{}:
      N.add_mono(5n+allowance(Some{ts}), q, M.ib(xs), M.ib(xs), h, N.le_refl(M.ib(xs)))

def selected(ok: Bool, len: Maybe<&2, U32>, plan: Maybe<List<&2, T.Check>>, +q: Nat, +h5: N.Le(5n, q), +xs: List<&2, Wa.Wasm.Instr>,
  h: N.Le(5n+allowance(plan), q)) ->
  extra(q, M.ib(L.select(ok, len, plan, xs)), M.ib(xs)):
  match ok len plan:
    case True{} Some{+n} Some{+ts}: sized(U32.is_lt(n, 154), q, h5, n, ts, xs, h)
    case True{} Some{_} None{}: none(q, M.ib(xs), h5)
    case True{} None{} _: none(q, M.ib(xs), h5)
    case False{} _ _: none(q, M.ib(xs), h5)

def before(+q: Nat, +x: Nat, +y: Nat, +a: Nat, h: extra(q, x, y)) ->
  extra(q, Nat.add(a, x), Nat.add(a, y)):
  N.le_rw_r(5n+Nat.add(a, x), Nat.add(a, Nat.add(q, y)), Nat.add(q, Nat.add(a, y)), N.add_swap(a, q, y),
    N.le_rw_l(Nat.add(a, 5n+x), 5n+Nat.add(a, x), Nat.add(a, Nat.add(q, y)), N.add_swap(a, 5n, x),
      N.add_mono(a, a, 5n+x, Nat.add(q, y), N.le_refl(a), h)))

def after(+q: Nat, +x: Nat, +y: Nat, +a: Nat, h: extra(q, x, y)) ->
  extra(q, Nat.add(x, a), Nat.add(y, a)):
  %Z.add.comm(a, x) : extra(q, _, Nat.add(y, a))
  %Z.add.comm(a, y) : extra(q, Nat.add(a, x), _)
  before(q, x, y, a, h)

def prefix(+p: List<&2, Word(8n)>, +q: Nat, +h5: N.Le(5n, q), +body: List<&2, Wa.Wasm.Instr>,
  h: N.Le(5n+allowance(Words.plan(p)), q)) -> extra(q, M.ib(L.prefix(p, body)), M.ib(body)):
  selected(L.eligible(p), Wa.Wasm.length32(p), Words.plan(p), q, h5, body, h)

def expand(+q: Nat, +alloc: Wa.Wasm.Func, +n: Nat, +old: List<&2, Wa.Wasm.Instr>,
  +new: List<&2, Wa.Wasm.Instr>, +fs: List<&2, Wa.Wasm.Func>, h: extra(q, M.ib(new), M.ib(old))) ->
  extra(q, M.codes.bound(alloc <> Wa.Wasm.Func{1, n, new} <> fs), M.codes.bound(alloc <> Wa.Wasm.Func{1, n, old} <> fs)):
  +x = M.ib(new)
  +y = M.ib(old)
  +a : Nat = 12n+Nat.add(x, 1n)
  +b : Nat = 12n+Nat.add(y, 1n)
  +tail = M.codes.bound(fs)
  before(q, Nat.add(a, tail), Nat.add(b, tail), 12n+Nat.add(M.ib(M.body(alloc)), 1n),
    after(q, a, b, tail, before(q, Nat.add(x, 1n), Nat.add(y, 1n), 12n, after(q, x, y, 1n, h))))

def growth(flag: Bool, +alloc: Wa.Wasm.Func, +n: Nat, +body: List<&2, Wa.Wasm.Instr>, +fs: List<&2, Wa.Wasm.Func>,
  +q: Nat, +h5: N.Le(5n, q), h: N.Le(5n+allowance(Words.plan(ABI.empty())), q)) ->
  extra(q, M.codes.bound(L.functions(flag, alloc <> Wa.Wasm.Func{1, n, body} <> fs)),
    M.codes.bound(alloc <> Wa.Wasm.Func{1, n, body} <> fs)):
  match flag:
    case False{}: none(q, M.codes.bound(alloc <> Wa.Wasm.Func{1, n, body} <> fs), h5)
    case True{}:
      expand(q, alloc, n, body, L.prefix(ABI.empty(), body), fs, prefix(ABI.empty(), q, h5, body, h))

# As in CS.prog.with.codes.bound, keep the tighter bound before encoding.
def base(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32,
  ho: CS.OomsOk(funcs), hN: N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), N.D(20n, 1n))) ->
  N.Le(M.codes.bound(M.mod.with.fs(prog, regs, funcs, k)), N.D(30n, 1n)):
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +nf = Cr.Wasm.encode.len(Cr.Cir.Func, funcs)
  +I = M.ib(Cr.Cir.code.stmt(8, [], prog, 0n, []))
  +F = M.codes.bound(Cr.Cir.func.all(funcs, 5, U32.add(5, nf)))
  +X = N.D(29n, 1n)
  +eX = Equal.trans(Nat, N.D(20n, CS.L(1n)), N.D(20n, N.D(9n, 1n)), X,
    Equal.cong(Nat, Nat, z => N.D(20n, z), CS.L(1n), N.D(9n, 1n), {==}), N.D_add(20n, 9n, 29n, 1n, {==}))
  +hI = N.le_rw_r(I, Nat.add(CS.L(CS.NS(prog)), 0n), CS.L(CS.NS(prog)), N.add_zero(CS.L(CS.NS(prog))), CS.cb.stmt(8, [], prog, 0n, [], Unit{}))
  +hF = CS.cb.funcs(funcs, 5, U32.add(5, nf), ho)
  +hIF = N.le_rw_r(Nat.add(I, F), Nat.add(CS.L(CS.NS(prog)), CS.L(CS.NFs(funcs))), CS.L(Nat.add(CS.NS(prog), CS.NFs(funcs))),
    Equal.sym(Nat, CS.L(Nat.add(CS.NS(prog), CS.NFs(funcs))), Nat.add(CS.L(CS.NS(prog)), CS.L(CS.NFs(funcs))), CS.L.add(CS.NS(prog), CS.NFs(funcs))),
    N.add_mono(I, CS.L(CS.NS(prog)), F, CS.L(CS.NFs(funcs)), hI, hF))
  +hY = N.le_rw_r(Nat.add(I, F), N.D(20n, CS.L(1n)), X, eX,
    N.le_rw_r(Nat.add(I, F), CS.L(N.D(20n, 1n)), N.D(20n, CS.L(1n)), CS.L.D(20n, 1n),
      N.le_trans(Nat.add(I, F), CS.L(Nat.add(CS.NS(prog), CS.NFs(funcs))), CS.L(N.D(20n, 1n)), hIF, CS.L.mono(Nat.add(CS.NS(prog), CS.NFs(funcs)), N.D(20n, 1n), hN))))
  +hc = N.le_trans(1180n, N.D(11n, 1n), X, Unit{}, V.d_le_d(1n, 11n, 29n, 18n, {==}))
  N.le_trans(M.codes.bound(fs), 1180n+Nat.add(I, F), N.D(30n, 1n), CS.tot.with(I, F),
    N.le_rw_r(1180n+Nat.add(I, F), Nat.add(X, X), N.D(30n, 1n), V.d_plus_d(1n, 29n),
      N.add_mono(1180n, X, Nat.add(I, F), X, hc, hY)))

def types(+funcs: List<&2, Cr.Cir.Func>) -> List<&2, Wa.Wasm.Type>:
  Wa.Wasm.Type{0n, 1n} <> Wa.Wasm.Type{4n, 1n} <> Wa.Wasm.Type{1n, 0n} <>
    List.append(&2, Wa.Wasm.Type, Cr.Cir.func.types(funcs), Cr.Cir.func.block_types(funcs))

def helpers(+funcs: List<&2, Cr.Cir.Func>) -> List<&2, Wa.Wasm.Func>:
  Cr.Cir.fn.alloc() <> Cr.Cir.fn.make() <> Cr.Cir.fn.release() <>
    Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))

def body(prog: Cr.Cir.Stmt, regs: Nat, k: U32) -> List<&2, Wa.Wasm.Instr>:
  M.body(Cr.Cir.run(prog, regs, k))

def reserve(+q: Nat, +x: Nat, +y: Nat, +z: Nat, h: extra(q, x, y), hy: N.Le(y, q),
  e: {Nat.add(q, q) == z : Nat}) -> N.Le(5n+x, z):
  N.le_trans(5n+x, Nat.add(q, y), z, h,
    N.le_rw_r(Nat.add(q, y), Nat.add(q, q), z, e, N.add_mono(q, q, y, q, N.le_refl(q), hy)))

def sized.code(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32,
  +m: U32, +q: Nat, +z: Nat, h5: N.Le(5n, q), hbudget: N.Le(5n+allowance(Words.plan(ABI.empty())), q),
  hy: N.Le(M.codes.bound(M.mod.with.fs(prog, regs, funcs, k)), q), eq: {Nat.add(q, q) == z : Nat},
  hz: N.Le(z, U32.to_nat(m))) ->
  Enc.fits(Enc.codes(Enc.functions(M.mod.with.fs(prog, regs, funcs, k))), m):
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +new = Enc.functions(fs)
  +y = M.codes.bound(fs)
  +x = M.codes.bound(new)
  +h = growth(Iso.funcs(fs), Cr.Cir.alloc(k), 6n+regs, body(prog, regs, k), helpers(funcs),
    q, h5, hbudget)
  +r = reserve(q, x, y, z, h, hy, eq)
  N.le_trans(List.length(&2, Word(8n), Enc.codes(new)), 5n+x, U32.to_nat(m),
    V.len.vec_bound(Cr.Wasm.encode.len(Wa.Wasm.Func, new), Cr.Wasm.encode.codes(new), x, M.codes.list.len(new)),
    N.le_trans(5n+x, z, U32.to_nat(m), r, hz))

def size(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32,
  +m: U32, vm: {1n+U32.to_nat(m) == N.D(32n, 1n) : Nat},
  ho: CS.OomsOk(funcs), hN: N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), N.D(20n, 1n))) ->
  Enc.fits(Enc.codes(Enc.functions(M.mod.with.fs(prog, regs, funcs, k))), m):
  sized.code(prog, regs, funcs, k, m, N.D(30n, 1n), N.D(31n, 1n), V.le_small_d(1n, {==}, 5n, 30n, 27n, Unit{}, {==}),
    budget(), base(prog, regs, funcs, k, ho, hN), V.d_plus_d(1n, 30n), M.le.pow(31n, U32.to_nat(m), vm))

def generated(+ds: List<&2, Bk.Def>, +m: U32, vm: {1n+U32.to_nat(m) == N.D(32n, 1n) : Nat},
  info: Sigma<&2, &2,
    N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(S.Result.funcs(C.Cg.compile(ds)))), N.D(20n, 1n)), _ =>
    Sigma<&2, &2, CS.OomsOk(S.Result.funcs(C.Cg.compile(ds))), _ =>
      N.Le(List.length(&2, Cr.Cir.Func, S.Result.funcs(C.Cg.compile(ds))), 8n+U32.to_nat(8000))>>) ->
  Enc.fits(Enc.codes(Enc.functions(M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
    Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds)))))), m):
  (hN, (ho, _)) = info
  size(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(C.Cg.compile(ds)),
    Cr.Wasm.encode.len(Cr.Cir.Cell, S.Result.cells(C.Cg.compile(ds))), m, vm, ho, hN)

def module(+r: C.Cg.Result) -> Wa.Wasm.Module:
  Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), S.Result.funcs(r), S.Result.cells(r))

def initialized(+r: C.Cg.Result, pages: U32, gs: List<&2, Bool>) -> Wa.Wasm.Made:
  +cells = S.Result.cells(r)
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of(Some{Wa.Wasm.Limits{Cr.Cir.pages(Cr.Cir.input.at(k))}}, pages, gs),
    Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, L.install(module(r)))

def concrete(+prog: Cr.Cir.Stmt, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +m: U32, +w: U32, +ew: {w == 50000 : U32}, +pages: U32, +gs: List<&2, Bool>,
  +bytes: List<&2, Word(8n)>,
  +read: {Wa.Wasm.decode.module(bytes) == Some{Cr.Cir.module.with(prog, Mc.Mach.regs(), funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  +ht: Enc.fits(Enc.types(M.mod.with.ts(funcs)), m),
  +hf: Enc.fits(Enc.indices(M.mod.with.fs(prog, Mc.Mach.regs(), funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m),
  +hc: Enc.fits(Enc.codes(Enc.functions(M.mod.with.fs(prog, Mc.Mach.regs(), funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))), m),
  +hd: Enc.fits(Enc.segment(Cr.Cir.bytes(cells)), m),
  hl: M.all.locals(M.mod.with.fs(prog, Mc.Mach.regs(), funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), w),
  valid: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, Mc.Mach.regs(), funcs, cells)) == True{} : Bool}) ->
  {Wa.Wasm.instantiate(Link.main(bytes), pages, gs) ==
    Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of(Some{Wa.Wasm.Limits{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))}}, pages, gs),
      Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, L.install(Cr.Cir.module.with(prog, Mc.Mach.regs(), funcs, cells))) : Wa.Wasm.Made}:
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  Load.load(bytes, types(funcs), Cr.Cir.alloc(k), 6n+Mc.Mach.regs(), body(prog, Mc.Mach.regs(), k), helpers(funcs),
    Cr.Cir.pages(Cr.Cir.input.at(k)), Cr.Cir.bytes(cells), m, w, ew, read, ht, hf, hc, hd, hl, {==}, {==}, pages, gs, valid)

def type.bound(+ts: List<&2, Wa.Wasm.Type>, +m: U32,
  h: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))), U32.to_nat(m))) ->
  Enc.fits(Enc.types(ts), m):
  h

def index.bound(+fs: List<&2, Wa.Wasm.Func>, +m: U32,
  h: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs))), U32.to_nat(m))) ->
  Enc.fits(Enc.indices(fs), m):
  h

def bridge(+prog: Cr.Cir.Stmt, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +m: U32, +w: U32, +ew: {w == 50000 : U32}, +pages: U32, +gs: List<&2, Bool>,
  +bytes: List<&2, Word(8n)>,
  +e: {bytes == Compiler.Compiler.module.of(prog, Mc.Mach.regs(), funcs, cells) : List<&2, Word(8n)>},
  +read: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, Mc.Mach.regs(), funcs, cells))) == Some{Cr.Cir.module.with(prog, Mc.Mach.regs(), funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  +ht: Enc.fits(Enc.types(M.mod.with.ts(funcs)), m),
  +hf: Enc.fits(Enc.indices(M.mod.with.fs(prog, Mc.Mach.regs(), funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m),
  +hc: Enc.fits(Enc.codes(Enc.functions(M.mod.with.fs(prog, Mc.Mach.regs(), funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))), m),
  +hd: Enc.fits(Enc.segment(Cr.Cir.bytes(cells)), m),
  hl: M.all.locals(M.mod.with.fs(prog, Mc.Mach.regs(), funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), w),
  valid: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, Mc.Mach.regs(), funcs, cells)) == True{} : Bool}) ->
  {Wa.Wasm.instantiate(Link.main(bytes), pages, gs) ==
    Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of(Some{Wa.Wasm.Limits{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))}}, pages, gs),
      Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, L.install(Cr.Cir.module.with(prog, Mc.Mach.regs(), funcs, cells))) : Wa.Wasm.Made}:
  +raw = Cr.Wasm.encode(Cr.Cir.module.with(prog, Mc.Mach.regs(), funcs, cells))
  %Equal.sym(List<&2, Word(8n)>, bytes, raw, e) :
    {Wa.Wasm.instantiate(Link.main(_), pages, gs) ==
      Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of(Some{Wa.Wasm.Limits{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))}}, pages, gs),
        Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, L.install(Cr.Cir.module.with(prog, Mc.Mach.regs(), funcs, cells))) : Wa.Wasm.Made}
  concrete(prog, funcs, cells, m, w, ew, pages, gs, raw, read, ht, hf, hc, hd, hl, valid)

# V.cg.round.of proves section bounds internally. Expose the same
# inequalities to Load.load so only the code section needs a new proof.
def cg.of(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32,
  +hb: V.BigOk(u, T10, L, E, S16),
  +K: U32, +M: U32, +W: U32,
  +eK: {K == 67108864 : U32}, +vK: {U32.to_nat(K) == N.D(26n, 1n) : Nat},
  +vM: {1n+U32.to_nat(M) == N.D(32n, 1n) : Nat},
  +eW: {W == 50000 : U32},
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  hco: V.CompileOk(T10, L, S.Result.funcs(C.Cg.compile(ds))),
  +pages: U32, +gs: List<&2, Bool>
) -> {Wa.Wasm.instantiate(Link.main(Compiler.Compiler.reference(ds)), pages, gs) ==
       initialized(C.Cg.compile(ds), pages, gs) : Wa.Wasm.Made}:
  (_, (_, (+hlen, (+hfT10, +hts)))) = hco
  +eu = V.big_ok.u(u, T10, L, E, S16, hb)
  +eT10 = V.big_ok.eT10(u, T10, L, E, S16, hb)
  +vT10 = V.big_ok.vT10(u, T10, L, E, S16, hb)
  +hL = V.le_L_d13(u, T10, L, E, S16, hb)
  +funcs = S.Result.funcs(C.Cg.compile(ds))
  +cells = S.Result.cells(C.Cg.compile(ds))
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +wfs = M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), funcs, k)
  +hc0 : {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(K)) == True{} : Bool} =
    %Equal.sym(U32, K, 67108864, eK) : {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(_)) == True{} : Bool}
    P.cg.img.small(p, ds, rd, small)
  +hc = M.lt_le(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(K), hc0)
  +hd10_W = V.le_d10_W(u, T10, W, eT10, vT10, eW)
  +hT10_W : N.Le(U32.to_nat(T10), U32.to_nat(W)) =
    N.le_rw_l(N.D(10n, u), U32.to_nat(T10), U32.to_nat(W), Equal.sym(Nat, U32.to_nat(T10), N.D(10n, u), vT10), hd10_W)
  +hr_W : N.Le(6n+Mc.Mach.regs(), U32.to_nat(W)) =
    N.le_trans(6n+Mc.Mach.regs(), N.D(10n, u), U32.to_nat(W), V.le_mach6_d10(u, eu), hd10_W)
  +hl : M.all.locals(wfs, W) =
    (M.le.n3.W(W, eW), (hr_W, (M.le.n3.W(W, eW), (M.le.n2.W(W, eW), (M.le.n1.W(W, eW),
      V.all_locals.func_all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)), T10, W, hT10_W, hfT10))))))
  +l31 = V.le_pow_u(31n, U32.to_nat(M), u, eu, vM)
  +hlen_d14 : N.Le(List.length(&2, Cr.Cir.Func, funcs), N.D(14n, u)) =
    N.le_trans(List.length(&2, Cr.Cir.Func, funcs), 8n+N.D(13n, u), N.D(14n, u),
      N.le_trans(List.length(&2, Cr.Cir.Func, funcs), 8n+U32.to_nat(L), 8n+N.D(13n, u), hlen,
        N.add_mono(8n, 8n, U32.to_nat(L), N.D(13n, u), N.le_refl(8n), hL)),
      N.le_rw_r(8n+N.D(13n, u), Nat.add(N.D(13n, u), N.D(13n, u)), N.D(14n, u), V.d_plus_d(u, 13n),
        N.add_mono(8n, N.D(13n, u), N.D(13n, u), N.D(13n, u), V.le_small_d(u, eu, 8n, 13n, 10n, Unit{}, {==}), N.le_refl(N.D(13n, u)))))
  +hts_len : N.Le(List.length(&2, Wa.Wasm.Type, ts), N.D(16n, u)) =
    N.le_rw_l(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), List.length(&2, Wa.Wasm.Type, ts), N.D(16n, u),
      Equal.sym(Nat, List.length(&2, Wa.Wasm.Type, ts), 5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), V.len.mod_with_ts(funcs)),
      N.le_rw_r(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), Nat.add(N.D(15n, u), N.D(15n, u)), N.D(16n, u), V.d_plus_d(u, 15n),
        N.le_rw_l(Nat.add(5n, Nat.double(List.length(&2, Cr.Cir.Func, funcs))), 5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)),
          Nat.add(N.D(15n, u), N.D(15n, u)), V.v.add5.eq(Nat.double(List.length(&2, Cr.Cir.Func, funcs))),
          N.add_mono(5n, N.D(15n, u), Nat.double(List.length(&2, Cr.Cir.Func, funcs)), N.D(15n, u),
            V.le_small_d(u, eu, 5n, 15n, 12n, Unit{}, {==}),
            N.le_rw_r(Nat.double(List.length(&2, Cr.Cir.Func, funcs)), Nat.double(N.D(14n, u)), N.D(15n, u), V.v.D.succ(14n, u),
              N.double_mono(List.length(&2, Cr.Cir.Func, funcs), N.D(14n, u), hlen_d14))))))
  +hft_d21 : N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts)), N.D(21n, u)) =
    N.le_rw_r(List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts)), N.D(5n, N.D(16n, u)), N.D(21n, u),
      N.D_add(5n, 16n, 21n, u, {==}),
      N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts)), N.D(5n, List.length(&2, Wa.Wasm.Type, ts)), N.D(5n, N.D(16n, u)),
        V.len.functypes_small(ts, V.mod_with_ts.small(funcs, hts)),
        M.D_mono(5n, List.length(&2, Wa.Wasm.Type, ts), N.D(16n, u), hts_len)))
  +ht : N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))), U32.to_nat(M)) =
    N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))),
      5n+N.D(21n, u), U32.to_nat(M),
      V.len.vec_bound(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts), N.D(21n, u), hft_d21),
      N.le_trans(5n+N.D(21n, u), N.D(31n, u), U32.to_nat(M),
        N.le_trans(5n+N.D(21n, u), N.D(22n, u), N.D(31n, u),
          N.le_rw_r(5n+N.D(21n, u), Nat.add(N.D(21n, u), N.D(21n, u)), N.D(22n, u), V.d_plus_d(u, 21n),
            N.add_mono(5n, N.D(21n, u), N.D(21n, u), N.D(21n, u),
              V.le_small_d(u, eu, 5n, 21n, 18n, Unit{}, {==}), N.le_refl(N.D(21n, u)))),
          V.d_le_d(u, 22n, 31n, 9n, {==})), l31))
  +hwfs_len : N.Le(List.length(&2, Wa.Wasm.Func, wfs), N.D(15n, u)) =
    N.le_rw_l(5n+List.length(&2, Cr.Cir.Func, funcs), List.length(&2, Wa.Wasm.Func, wfs), N.D(15n, u),
      Equal.trans(Nat, 5n+List.length(&2, Cr.Cir.Func, funcs), 5n+List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))),
        List.length(&2, Wa.Wasm.Func, wfs),
        Equal.cong(Nat, Nat, v => 5n+v, List.length(&2, Cr.Cir.Func, funcs),
          List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))),
          Equal.sym(Nat, List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))),
            List.length(&2, Cr.Cir.Func, funcs), V.len.func_all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs))))),
        Equal.sym(Nat, List.length(&2, Wa.Wasm.Func, wfs), 5n+List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))),
          V.v.len.mod_with_fs(Mc.Mach.code(), Mc.Mach.regs(), funcs, k))),
      N.le_rw_r(5n+List.length(&2, Cr.Cir.Func, funcs), Nat.add(N.D(14n, u), N.D(14n, u)), N.D(15n, u), V.d_plus_d(u, 14n),
        N.le_rw_l(Nat.add(5n, List.length(&2, Cr.Cir.Func, funcs)), 5n+List.length(&2, Cr.Cir.Func, funcs),
          Nat.add(N.D(14n, u), N.D(14n, u)), V.v.add5.eq(List.length(&2, Cr.Cir.Func, funcs)),
          N.add_mono(5n, N.D(14n, u), List.length(&2, Cr.Cir.Func, funcs), N.D(14n, u),
            V.le_small_d(u, eu, 5n, 14n, 11n, Unit{}, {==}), hlen_d14))))
  +hind_d18 : N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.indices(wfs)), N.D(18n, u)) =
    N.le_rw_r(List.length(&2, Word(8n), Cr.Wasm.encode.indices(wfs)), N.D(3n, N.D(15n, u)), N.D(18n, u),
      N.D_add(3n, 15n, 18n, u, {==}),
      N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.indices(wfs)), N.D(3n, List.length(&2, Wa.Wasm.Func, wfs)), N.D(3n, N.D(15n, u)),
        V.len.indices(wfs), M.D_mono(3n, List.length(&2, Wa.Wasm.Func, wfs), N.D(15n, u), hwfs_len)))
  +h3 : N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, wfs), Cr.Wasm.encode.indices(wfs))), U32.to_nat(M)) =
    N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, wfs), Cr.Wasm.encode.indices(wfs))),
      5n+N.D(18n, u), U32.to_nat(M),
      V.len.vec_bound(Cr.Wasm.encode.len(Wa.Wasm.Func, wfs), Cr.Wasm.encode.indices(wfs), N.D(18n, u), hind_d18),
      N.le_trans(5n+N.D(18n, u), N.D(31n, u), U32.to_nat(M),
        N.le_trans(5n+N.D(18n, u), N.D(19n, u), N.D(31n, u),
          N.le_rw_r(5n+N.D(18n, u), Nat.add(N.D(18n, u), N.D(18n, u)), N.D(19n, u), V.d_plus_d(u, 18n),
            N.add_mono(5n, N.D(18n, u), N.D(18n, u), N.D(18n, u),
              V.le_small_d(u, eu, 5n, 18n, 15n, Unit{}, {==}), N.le_refl(N.D(18n, u)))),
          V.d_le_d(u, 19n, 31n, 12n, {==})), l31))
  +h11 = M.le.c11(cells, K, M, N.D(26n, 1n), N.D(31n, 1n), vK, N.D_add(5n, 26n, 31n, 1n, {==}), M.le.pow(31n, U32.to_nat(M), vM), hc)
  +h10 = generated(ds, M, vM, Size.cg.size.all.sym(ds, 524288, 8000, {==}, {==}, Size.val_B(), {==}))
  +r = C.Cg.compile(ds)
  +read = V.cg.round.of_size(p, ds, rd, small, Size.cg.with.size(ds))
  bridge(Mc.Mach.code(), funcs, cells, M, W, eW, pages, gs, Compiler.Compiler.module.cg(r),
    Run.u.cg.mod.eq(r), read, type.bound(ts, M, ht), index.bound(wfs, M, h3), h10, h11, hl, V.cg.valid.module(ds))

def cg(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +pages: U32, +gs: List<&2, Bool>) ->
  {Wa.Wasm.instantiate(Link.main(Compiler.Compiler.reference(ds)), pages, gs) ==
    initialized(C.Cg.compile(ds), pages, gs) : Wa.Wasm.Made}:
  +hb : V.BigOk(1n, 1024, 8000, 8192, 65536) =
    ({==}, ({==}, (V.val_1024(), ({==}, ({==}, (V.val_8192(), N.val_65536()))))))
  cg.of(p, ds, 1n, 1024, 8000, 8192, 65536, hb, 67108864, 4294967295, 50000, {==}, G.val_M2(), M.val_MAX(), {==},
    rd, small, V.compile.ok.sym(ds, 1n, 1024, 8000, 8192, 65536, hb), pages, gs)
