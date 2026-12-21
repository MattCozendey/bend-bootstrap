import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../shared/valid.bend as Vd
import ../impl.bend as Wa
import ../i32/impl.bend as Old
import ../spec.bend as WS
import ./run_rel.bend as R
import ./run_lists.bend as Ls
import ./run_step.bend as St
import ./run_names.bend as Nm
import ./run_host.bend as H
import ./run_invoke.bend as Iv
import ./run_main.bend as Mn

# Run: instantiation
# ==================
#
# The instance of a module of the subset (impl.bend: Wasm.instantiate) and
# its run give what the old ones give (Wasm/i32/impl.bend). Three facts of numbers
# are parameters here: the memory's size against the engine's pages (mem.le),
# the limit of its growth (mem.lim), and the active data segment's write
# (data.write).

# Modules of the subset
# ---------------------

# none, or one 32-bit memory of no maximum and a minimum below 2^32
def ok.mems(ms: List<&2, Sx.Wasm.Memtype>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}, Nil{}}:
      {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)}
    case _:
      Empty

# none, or one active data segment of memory 0 at an i32 constant
def ok.datas(ds: List<&2, Sx.Wasm.Data>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Sx.Wasm.Data{_, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{_}}, Nil{}}}}, Nil{}}:
      {x == 0 : U32}
    case _:
      Empty

# bytes as many as a U32 counts: at most 2^32 - 1
def ok.bytes(bs: List<&2, Word(8n)>) -> Type:
  &n:U32 -> {List.length(&2, Word(8n), bs) == U32.to_nat(n) : Nat}

# the old data segment, if any, of ok.bytes
def ok.seg(seg: Maybe<&2, Old.Wasm.Segment>) -> Type:
  match seg:
    case None{}:
      Unit
    case Some{Old.Wasm.Segment{_, bs}}:
      ok.bytes(bs)

# an old module whose data segment, if any, is of ok.bytes
def ok.len(o: Old.Wasm.Module) -> Type:
  match o:
    case Old.Wasm.Module{_, _, _, _, seg}:
      ok.seg(seg)

# a module of the subset: of no tables, globals, tags, element segments or
# start function
def ok.module(m: Sx.Wasm.Module) -> Data:
  match m:
    case Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Nil{}, ds, None{}, es}:
      R.Both(H.ok.types(ts), R.Both(R.ok.funcs(fs), R.Both(H.ok.exports(es), R.Both(ok.mems(ms), ok.datas(ds)))))
    case _:
      Empty

# The facts of numbers
# --------------------

# a memory of min pages, a 32-bit number of at most 2^16, fits in the old
# engine's pages when it fits in the engine's
def mem.le.T() -> Type:
  @min: Word(64n) -> @pages: Word(64n) -> @h1: {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)} ->
  @h2: {U32.is_le(Ex.Wasm.u32(min), 65536) == True{} : Bool} ->
  {U32.is_le(Ex.Wasm.u32(min), WS.Sim.pages(pages)) == Cmp.is_le(Word.cmp(64n, min, pages)) : Bool}

# the old memory's growth limit is the model's
def mem.lim.T() -> Type:
  @pages: Word(64n) -> {Old.Wasm.min(WS.Sim.pages(pages), 65536) == Ex.Wasm.limit32(pages, None{}) : U32}

# the bytes of the active data segment bs at k written to a memory of min pages, if they fit
def new.write(+min: Word(64n), +k: U32, bs: List<&2, Word(8n)>) -> Maybe<&2, Mm.Wasm.Bytes>:
  +size = Mm.Wasm.Mem.size_bytes(min)
  +wa = Mm.Wasm.Mem.wide(Ex.Wasm.w64(k))
  Mm.Wasm.Mem.write.go(bs, Mm.Wasm.Mem.write.room(Cmp.is_le(Word.cmp(80n, wa, size)), size, wa), False{}, Ex.Wasm.w64(k), Mm.Wasm.Bytes.zero{})

# the data segment's write, by the model, is the old one's, when the
# segment has at most 2^32 - 1 bytes (as the old decoder's have)
def data.write.T() -> Type:
  @min: Word(64n) -> @k: U32 -> @bs: List<&2, Word(8n)> -> @lim: U32 -> @gs: List<&2, Bool> ->
  @h1: {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)} -> @h2: {U32.is_le(Ex.Wasm.u32(min), 65536) == True{} : Bool} ->
  @n: U32 -> @hn: {List.length(&2, Word(8n), bs) == U32.to_nat(n) : Nat} ->
  {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{Ex.Wasm.u32(min), lim, gs, R.old.bytes(b)}, new.write(min, k, bs)) ==
    Old.Wasm.memory.init(Some{Old.Wasm.Segment{k, bs}}, Old.Wasm.Memory{Ex.Wasm.u32(min), lim, gs, Old.Wasm.Bytes.zero{}}) : Maybe<&2, Old.Wasm.Memory>}

# Instances
# ---------

def sub0(f: Nat) -> {Nat.sub(f, 0n) == f : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# the run of an instance, of the start function's 0 steps
def made.inst(
  +f: Nat, +i: List<&2, Word(8n)>, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +hfx: Iv.ok.fixed(fx), +hs: R.ok.store(s)
) -> {Wa.Wasm.run.made(f, Wa.Wasm.Made.instance{Wa.Wasm.Instance{fx, s, cs}, 0n}, i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.Made.instance{Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}}, i)) : Wa.Wasm.Outcome}:
  +ni: Wa.Wasm.Instance = Wa.Wasm.Instance{fx, s, cs}
  %Equal.sym(Nat, Nat.sub(f, 0n), f, sub0(f)) :
    {Wa.Wasm.run.instance(Wa.Wasm.run.is_host(ni), _, ni, i) ==
      WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.Made.instance{Old.Wasm.Instance{Iv.old.fixed(fx), R.old.mem(R.lim(fx), s), cs}}, i)) : Wa.Wasm.Outcome}
  Mn.instance.sim(f, fx, s, cs, i, hfx, hs)

# The memory
# ----------

def mod1(+ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +min: Word(64n), +ds: List<&2, Sx.Wasm.Data>, +es: List<&2, Sx.Wasm.Export>) ->
  Sx.Wasm.Module:
  Sx.Wasm.Module{ts, fs, Nil{}, [Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}], Nil{}, Nil{}, Nil{}, ds, None{}, es}

def fx1(+ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +min: Word(64n), +ds: List<&2, Sx.Wasm.Data>, +es: List<&2, Sx.Wasm.Export>,
  +pages: Word(64n), +r: Ex.Wasm.Relaxed) -> Ex.Wasm.Fixed:
  Ex.Wasm.Fixed{mod1(ts, fs, min, ds, es), Vd.Wasm.valid.canon(ts, ts, Nil{}, 0), pages, r}

def mem0(+min: Word(64n)) -> Mm.Wasm.Mem:
  Mm.Wasm.Mem{False{}, min, None{}, Mm.Wasm.Bytes.zero{}}

def omem(+min: Word(64n), +pages: Word(64n), +grows: List<&2, Bool>) -> Old.Wasm.Memory:
  Old.Wasm.Memory{Ex.Wasm.u32(min), Ex.Wasm.limit32(pages, None{}), grows, Old.Wasm.Bytes.zero{}}

# the claim of the instance of a module of one memory
def inst.goal(
  +f: Nat, +i: List<&2, Word(8n)>, +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +min: Word(64n), +ds: List<&2, Sx.Wasm.Data>,
  +es: List<&2, Sx.Wasm.Export>, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, rb: Ex.Wasm.Relaxed & List<&2, Bool>
) -> Type:
  {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.relaxed(rb, f, mod1(ts, fs, min, ds, es), [mem0(min)], pages, grows, cs), i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.made(Old.Wasm.memory.init(H.old.data(ds), omem(min, pages, grows)),
      H.old.module(mod1(ts, fs, min, ds, es)), cs), i)) : Wa.Wasm.Outcome}

# the store after the data segment, if it fit
def data.g(
  +f: Nat, +i: List<&2, Word(8n)>, +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +min: Word(64n), +bs: List<&2, Word(8n)>,
  +k: U32, +es: List<&2, Sx.Wasm.Export>, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, +r: Ex.Wasm.Relaxed, +b2: List<&2, Bool>,
  g: Maybe<&2, Mm.Wasm.Bytes>, +hfx: Iv.ok.fixed(fx1(ts, fs, min, Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{0, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}, Nil{}}}}, Nil{}}, es, pages, r))
) -> {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.stored(
      Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store,
        Maybe.map(&2, Mm.Wasm.Mem, Ex.Wasm.Store,
          m2 => Wa.Wasm.drop_data(0, Ex.Wasm.Store.with_mem(Ex.Wasm.Store{Nil{}, [mem0(min)], Nil{}, Nil{}, [bs], Nil{}, grows, b2}, 0, m2)),
          Mm.Wasm.Mem.write.done(False{}, min, None{}, g)),
        s2 => Wa.Wasm.init.datas(Nil{}, U32.inc(0), s2)),
      f, fx1(ts, fs, min, Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{0, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}, Nil{}}}}, Nil{}}, es, pages, r), None{}, cs), i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.made(
      Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{Ex.Wasm.u32(min), Ex.Wasm.limit32(pages, None{}), grows, R.old.bytes(b)}, g),
      H.old.module(mod1(ts, fs, min, Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{0, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}, Nil{}}}}, Nil{}}, es)), cs), i)) : Wa.Wasm.Outcome}:
  match g:
    case None{}:
      {==}
    case Some{b}:
      made.inst(f, i, fx1(ts, fs, min, Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{0, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}, Nil{}}}}, Nil{}}, es, pages, r),
        Wa.Wasm.drop_data(0, Ex.Wasm.Store.with_mem(Ex.Wasm.Store{Nil{}, [mem0(min)], Nil{}, Nil{}, [bs], Nil{}, grows, b2}, 0,
          Mm.Wasm.Mem{False{}, min, None{}, b})), cs, hfx, Unit{})

def data.zero(
  +f: Nat, +i: List<&2, Word(8n)>, +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +min: Word(64n), +bs: List<&2, Word(8n)>,
  k: U32, +es: List<&2, Sx.Wasm.Export>, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, +r: Ex.Wasm.Relaxed, +b2: List<&2, Bool>,
  +hfx: Iv.ok.fixed(fx1(ts, fs, min, Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{0, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}, Nil{}}}}, Nil{}}, es, pages, r)),
  hmin: {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)}, hmax: {U32.is_le(Ex.Wasm.u32(min), 65536) == True{} : Bool}, hl: ok.bytes(bs), dw: data.write.T()
) -> inst.goal(f, i, ts, fs, min, Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{0, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}, Nil{}}}}, Nil{}}, es, pages, grows, cs, (r, b2)):
  match k:
    case U32{+kw}:
      (n, hn) = hl
      +ds: List<&2, Sx.Wasm.Data> = Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{0, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{kw}}}, Nil{}}}}, Nil{}}
      %dw(min, U32{kw}, bs, Ex.Wasm.limit32(pages, None{}), grows, hmin, hmax, n, hn) :
        {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.relaxed((r, b2), f, mod1(ts, fs, min, ds, es), [mem0(min)], pages, grows, cs), i) ==
          WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.made(_, H.old.module(mod1(ts, fs, min, ds, es)), cs), i)) : Wa.Wasm.Outcome}
      data.g(f, i, ts, fs, min, bs, U32{kw}, es, pages, grows, cs, r, b2, new.write(min, U32{kw}, bs), hfx)

def data.x(
  +f: Nat, +i: List<&2, Word(8n)>, +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +min: Word(64n), +bs: List<&2, Word(8n)>,
  +x: U32, +k: U32, +es: List<&2, Sx.Wasm.Export>, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, +r: Ex.Wasm.Relaxed, +b2: List<&2, Bool>,
  hx: {x == 0 : U32}, +hts: H.ok.types(ts), +hfs: R.ok.funcs(fs), +hes: H.ok.exports(es),
  +hv: {Old.Wasm.valid.exports(H.old.exports(es), U32.from_nat(List.length(&2, Old.Wasm.Func, R.old.funcs(fs))), True{}) == True{} : Bool},
  hmin: {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)}, hmax: {U32.is_le(Ex.Wasm.u32(min), 65536) == True{} : Bool}, hl: ok.bytes(bs), dw: data.write.T()
) -> inst.goal(f, i, ts, fs, min, Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}, Nil{}}}}, Nil{}}, es, pages, grows, cs, (r, b2)):
  %Equal.sym(U32, x, 0, hx) :
    inst.goal(f, i, ts, fs, min, Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{_, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}, Nil{}}}}, Nil{}}, es, pages, grows, cs, (r, b2))
  data.zero(f, i, ts, fs, min, bs, k, es, pages, grows, cs, r, b2, (hts, (hfs, (hes, hv))), hmin, hmax, hl, dw)

# the instance of a module of one memory, of its size, with its data segment, if any
def mem.sim(
  +f: Nat, +i: List<&2, Word(8n)>, +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +min: Word(64n), ds: List<&2, Sx.Wasm.Data>,
  +es: List<&2, Sx.Wasm.Export>, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, rb: Ex.Wasm.Relaxed & List<&2, Bool>,
  +hts: H.ok.types(ts), +hfs: R.ok.funcs(fs), +hes: H.ok.exports(es),
  +hv: {Old.Wasm.valid.exports(H.old.exports(es), U32.from_nat(List.length(&2, Old.Wasm.Func, R.old.funcs(fs))), True{}) == True{} : Bool},
  hd: ok.datas(ds), hmin: {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)}, hmax: {U32.is_le(Ex.Wasm.u32(min), 65536) == True{} : Bool},
  hl: ok.seg(H.old.data(ds)), dw: data.write.T()
) -> inst.goal(f, i, ts, fs, min, ds, es, pages, grows, cs, rb):
  match ds:
    case Nil{}:
      match rb:
        case (+r, +b2):
          made.inst(f, i, fx1(ts, fs, min, Nil{}, es, pages, r), Ex.Wasm.Store{Nil{}, [mem0(min)], Nil{}, Nil{}, Nil{}, Nil{}, grows, b2}, cs,
            (hts, (hfs, (hes, hv))), Unit{})
    case Con{d, dr}:
      match d:
        case Sx.Wasm.Data{+bs, mode}:
          match mode:
            case Sx.Wasm.Mode.active{+x, off}:
              match off:
                case Con{c, offr}:
                  match c:
                    case Sx.Wasm.Instr.const{v}:
                      match v:
                        case Sx.Wasm.Value.i32{+k}:
                          match offr:
                            case Nil{}:
                              match dr:
                                case Nil{}:
                                  match rb:
                                    case (+r, +b2):
                                      data.x(f, i, ts, fs, min, bs, x, k, es, pages, grows, cs, r, b2, hd, hts, hfs, hes, hv, hmin, hmax, hl, dw)
                                case Con{d2, dr2}:
                                  match hd:
                            case Con{c2, offr2}:
                              match hd:
                        case Sx.Wasm.Value.i64{_}:
                          match hd:
                        case Sx.Wasm.Value.f32{_}:
                          match hd:
                        case Sx.Wasm.Value.f64{_}:
                          match hd:
                        case Sx.Wasm.Value.v128{_}:
                          match hd:
                        case Sx.Wasm.Value.null{_}:
                          match hd:
                        case Sx.Wasm.Value.func{_}:
                          match hd:
                        case Sx.Wasm.Value.exn{_}:
                          match hd:
                        case Sx.Wasm.Value.extern{_}:
                          match hd:
                    case Sx.Wasm.Instr.unop{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.binop{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.eqz{_}:
                      match hd:
                    case Sx.Wasm.Instr.relop{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.cvtop{_, _, _}:
                      match hd:
                    case Sx.Wasm.Instr.vec{_}:
                      match hd:
                    case Sx.Wasm.Instr.ref_null{_}:
                      match hd:
                    case Sx.Wasm.Instr.ref_is_null{}:
                      match hd:
                    case Sx.Wasm.Instr.ref_as_non_null{}:
                      match hd:
                    case Sx.Wasm.Instr.ref_func{_}:
                      match hd:
                    case Sx.Wasm.Instr.nop{}:
                      match hd:
                    case Sx.Wasm.Instr.unreachable{}:
                      match hd:
                    case Sx.Wasm.Instr.drop{}:
                      match hd:
                    case Sx.Wasm.Instr.select{_}:
                      match hd:
                    case Sx.Wasm.Instr.local_get{_}:
                      match hd:
                    case Sx.Wasm.Instr.local_set{_}:
                      match hd:
                    case Sx.Wasm.Instr.local_tee{_}:
                      match hd:
                    case Sx.Wasm.Instr.global_get{_}:
                      match hd:
                    case Sx.Wasm.Instr.global_set{_}:
                      match hd:
                    case Sx.Wasm.Instr.table_get{_}:
                      match hd:
                    case Sx.Wasm.Instr.table_set{_}:
                      match hd:
                    case Sx.Wasm.Instr.table_size{_}:
                      match hd:
                    case Sx.Wasm.Instr.table_grow{_}:
                      match hd:
                    case Sx.Wasm.Instr.table_fill{_}:
                      match hd:
                    case Sx.Wasm.Instr.table_copy{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.table_init{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.elem_drop{_}:
                      match hd:
                    case Sx.Wasm.Instr.load{_, _, _}:
                      match hd:
                    case Sx.Wasm.Instr.store{_, _, _}:
                      match hd:
                    case Sx.Wasm.Instr.vload{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.vload_lane{_, _, _}:
                      match hd:
                    case Sx.Wasm.Instr.vstore{_}:
                      match hd:
                    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
                      match hd:
                    case Sx.Wasm.Instr.memory_size{_}:
                      match hd:
                    case Sx.Wasm.Instr.memory_grow{_}:
                      match hd:
                    case Sx.Wasm.Instr.memory_fill{_}:
                      match hd:
                    case Sx.Wasm.Instr.memory_copy{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.memory_init{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.data_drop{_}:
                      match hd:
                    case Sx.Wasm.Instr.block{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.loop{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.if{_, _, _}:
                      match hd:
                    case Sx.Wasm.Instr.try_table{_, _, _}:
                      match hd:
                    case Sx.Wasm.Instr.br{_}:
                      match hd:
                    case Sx.Wasm.Instr.br_if{_}:
                      match hd:
                    case Sx.Wasm.Instr.br_table{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.br_on_null{_}:
                      match hd:
                    case Sx.Wasm.Instr.br_on_non_null{_}:
                      match hd:
                    case Sx.Wasm.Instr.return{}:
                      match hd:
                    case Sx.Wasm.Instr.call{_}:
                      match hd:
                    case Sx.Wasm.Instr.call_ref{_}:
                      match hd:
                    case Sx.Wasm.Instr.call_indirect{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.return_call{_}:
                      match hd:
                    case Sx.Wasm.Instr.return_call_ref{_}:
                      match hd:
                    case Sx.Wasm.Instr.return_call_indirect{_, _}:
                      match hd:
                    case Sx.Wasm.Instr.throw{_}:
                      match hd:
                    case Sx.Wasm.Instr.throw_ref{}:
                      match hd:
                case Nil{}:
                  match hd:
            case Sx.Wasm.Mode.passive{}:
              match hd:
            case Sx.Wasm.Mode.declarative{}:
              match hd:

# Modules of no memory
# --------------------

# a module of no memory exports none
def nomem.exports(es: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>, hes: H.ok.exports(es), +k: U32,
  +hv: {Old.Wasm.valid.exports(H.old.exports(es), k, False{}) == True{} : Bool}) ->
  {Old.Wasm.export.has_memory(H.old.exports(es), name) == False{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{e, +r}:
      match e:
        case Sx.Wasm.Export{+m, x}:
          match x:
            case Sx.Wasm.Externidx.func{+j}:
              (hx, hr) = hes
              nomem.exports(r, name, hr, k,
                H.valid.next(U32.is_lt(j, k), Old.Wasm.valid.is_new(m, H.old.exports(r)), Old.Wasm.valid.exports(H.old.exports(r), k, False{}), hv))
            case Sx.Wasm.Externidx.memory{y}:
              Ls.ft({Old.Wasm.export.has_memory(H.old.exports(Con{Sx.Wasm.Export{m, Sx.Wasm.Externidx.memory{y}}, r}), name) == False{} : Bool}, hv)
            case Sx.Wasm.Externidx.table{y}:
              (hx, hr) = hes
              match hx:
            case Sx.Wasm.Externidx.global{y}:
              (hx, hr) = hes
              match hx:
            case Sx.Wasm.Externidx.tag{y}:
              (hx, hr) = hes
              match hx:

# the old run of a module of no memory, of the old data segment od: no
# instance that the host takes, or no valid module
def nomem.od(
  +f: Nat, +i: List<&2, Word(8n)>, od: Maybe<&2, Old.Wasm.Segment>, +ots: List<&2, Old.Wasm.Type>, +ofs: List<&2, Old.Wasm.Func>,
  +oes: List<&2, Old.Wasm.Export>, +gs: List<&2, Bool>, +cs: List<&2, Nat>,
  hm: {Old.Wasm.export.has_memory(oes, Old.Wasm.name.memory()) == False{} : Bool},
  hd: {Old.Wasm.valid.data(od, False{}) == True{} : Bool}
) -> {Old.Wasm.run.made(f, Old.Wasm.instantiate.made(Old.Wasm.memory.init(od, Old.Wasm.Memory{0, 0, gs, Old.Wasm.Bytes.zero{}}),
    Old.Wasm.Module{ots, ofs, None{}, oes, od}, cs), i) == Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome}:
  match od:
    case None{}:
      %Equal.sym(Bool, Old.Wasm.export.has_memory(oes, Old.Wasm.name.memory()), False{}, hm) :
        {Old.Wasm.run.instance(Bool.and(Bool.and(_,
            Old.Wasm.func.is_type(ots, Old.Wasm.export.func(ofs, oes, Old.Wasm.name.alloc()), 1n, 1n)),
            Old.Wasm.func.is_type(ots, Old.Wasm.export.func(ofs, oes, Old.Wasm.name.run()), 2n, 1n)),
          f, Old.Wasm.Instance{Old.Wasm.Module{ots, ofs, None{}, oes, None{}}, Old.Wasm.Memory{0, 0, gs, Old.Wasm.Bytes.zero{}}, cs}, i) ==
          Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome}
      {==}
    case Some{seg}:
      Ls.ft({Old.Wasm.run.made(f, Old.Wasm.instantiate.made(Old.Wasm.memory.init(Some{seg}, Old.Wasm.Memory{0, 0, gs, Old.Wasm.Bytes.zero{}}),
        Old.Wasm.Module{ots, ofs, None{}, oes, Some{seg}}, cs), i) == Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome}, hd)

# Modules of the subset
# ---------------------

def le.sim(
  +f: Nat, +i: List<&2, Word(8n)>, +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +min: Word(64n), +ds: List<&2, Sx.Wasm.Data>,
  +es: List<&2, Sx.Wasm.Export>, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, rb: Ex.Wasm.Relaxed & List<&2, Bool>, le: Bool,
  +hts: H.ok.types(ts), +hfs: R.ok.funcs(fs), +hes: H.ok.exports(es),
  +hv: {Old.Wasm.valid.exports(H.old.exports(es), U32.from_nat(List.length(&2, Old.Wasm.Func, R.old.funcs(fs))), True{}) == True{} : Bool},
  hd: ok.datas(ds), hmin: {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)}, hmax: {U32.is_le(Ex.Wasm.u32(min), 65536) == True{} : Bool},
  hl: ok.seg(H.old.data(ds)), dw: data.write.T()
) -> {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.sized(Wa.Wasm.mems.if(le, mem0(min), u => Wa.Wasm.mems(Nil{}, pages)), f, mod1(ts, fs, min, ds, es), pages, grows, cs, rb), i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.sized(Old.Wasm.memory.of.if(le, omem(min, pages, grows)), H.old.data(ds),
      H.old.module(mod1(ts, fs, min, ds, es)), cs), i)) : Wa.Wasm.Outcome}:
  match le:
    case True{}:
      mem.sim(f, i, ts, fs, min, ds, es, pages, grows, cs, rb, hts, hfs, hes, hv, hd, hmin, hmax, hl, dw)
    case False{}:
      {==}

def acc.goal(+f: Nat, +i: List<&2, Word(8n)>, +n: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>) -> Type:
  {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.accepted(True{}, f, n, pages, grows, cs, bits), i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.accepted(True{}, H.old.module(n), WS.Sim.pages(pages), grows, cs), i)) : Wa.Wasm.Outcome}

# a module of the subset of one memory
def acc.mem(
  +f: Nat, +i: List<&2, Word(8n)>, +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +min: Word(64n), +ds: List<&2, Sx.Wasm.Data>,
  +es: List<&2, Sx.Wasm.Export>, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>,
  +hts: H.ok.types(ts), +hfs: R.ok.funcs(fs), +hes: H.ok.exports(es), hd: ok.datas(ds), +hmin: {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)},
  +ho: {Old.Wasm.valid.module(H.old.module(mod1(ts, fs, min, ds, es))) == True{} : Bool},
  hl: ok.seg(H.old.data(ds)), mle: mem.le.T(), mlim: mem.lim.T(), dw: data.write.T()
) -> acc.goal(f, i, mod1(ts, fs, min, ds, es), pages, grows, cs, bits):
  +om: Maybe<&2, Old.Wasm.Limits> = Some{Old.Wasm.Limits{Ex.Wasm.u32(min)}}
  +A = Old.Wasm.valid.memory(om)
  +B = Old.Wasm.valid.funcs(R.old.types(ts), R.old.funcs(fs), True{}, R.old.funcs(fs))
  +C = Old.Wasm.valid.exports(H.old.exports(es), U32.from_nat(List.length(&2, Old.Wasm.Func, R.old.funcs(fs))), True{})
  +D = Old.Wasm.valid.data(H.old.data(ds), True{})
  +hmax = Nm.and.l(A, B, Nm.and.l(Bool.and(A, B), C, Nm.and.l(Bool.and(Bool.and(A, B), C), D, ho)))
  +hv = Nm.and.r(Bool.and(A, B), C, Nm.and.l(Bool.and(Bool.and(A, B), C), D, ho))
  +le = Cmp.is_le(Word.cmp(64n, min, pages))
  +o = H.old.module(mod1(ts, fs, min, ds, es))
  %Equal.sym(Bool, U32.is_le(Ex.Wasm.u32(min), WS.Sim.pages(pages)), le, mle(min, pages, hmin, hmax)) :
    {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.sized(Wa.Wasm.mems.if(le, mem0(min), u => Wa.Wasm.mems(Nil{}, pages)), f, mod1(ts, fs, min, ds, es), pages, grows, cs, Wa.Wasm.relaxed(Ex.Wasm.bits(11n, bits))), i) ==
      WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.sized(Old.Wasm.memory.of.if(_,
        Old.Wasm.Memory{Ex.Wasm.u32(min), Old.Wasm.min(WS.Sim.pages(pages), 65536), grows, Old.Wasm.Bytes.zero{}}), H.old.data(ds), o, cs), i)) : Wa.Wasm.Outcome}
  %Equal.sym(U32, Old.Wasm.min(WS.Sim.pages(pages), 65536), Ex.Wasm.limit32(pages, None{}), mlim(pages)) :
    {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.sized(Wa.Wasm.mems.if(le, mem0(min), u => Wa.Wasm.mems(Nil{}, pages)), f, mod1(ts, fs, min, ds, es), pages, grows, cs, Wa.Wasm.relaxed(Ex.Wasm.bits(11n, bits))), i) ==
      WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.sized(Old.Wasm.memory.of.if(le,
        Old.Wasm.Memory{Ex.Wasm.u32(min), _, grows, Old.Wasm.Bytes.zero{}}), H.old.data(ds), o, cs), i)) : Wa.Wasm.Outcome}
  le.sim(f, i, ts, fs, min, ds, es, pages, grows, cs, Wa.Wasm.relaxed(Ex.Wasm.bits(11n, bits)), le, hts, hfs, hes, hv, hd, hmin, hmax, hl, dw)

# a module of the subset of no memory: the old run is unsupported
def acc.none(
  +f: Nat, +i: List<&2, Word(8n)>, +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +ds: List<&2, Sx.Wasm.Data>,
  +es: List<&2, Sx.Wasm.Export>, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>,
  hes: H.ok.exports(es), +ho: {Old.Wasm.valid.module(H.old.module(Sx.Wasm.Module{ts, fs, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ds, None{}, es})) == True{} : Bool}
) -> {Old.Wasm.run.made(f, Old.Wasm.instantiate.accepted(True{}, H.old.module(Sx.Wasm.Module{ts, fs, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ds, None{}, es}),
    WS.Sim.pages(pages), grows, cs), i) == Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome}:
  +A = Old.Wasm.valid.memory(None{})
  +B = Old.Wasm.valid.funcs(R.old.types(ts), R.old.funcs(fs), False{}, R.old.funcs(fs))
  +K = U32.from_nat(List.length(&2, Old.Wasm.Func, R.old.funcs(fs)))
  +C = Old.Wasm.valid.exports(H.old.exports(es), K, False{})
  +D = Old.Wasm.valid.data(H.old.data(ds), False{})
  +hC = Nm.and.r(Bool.and(A, B), C, Nm.and.l(Bool.and(Bool.and(A, B), C), D, ho))
  +hD = Nm.and.r(Bool.and(Bool.and(A, B), C), D, ho)
  nomem.od(f, i, H.old.data(ds), R.old.types(ts), R.old.funcs(fs), H.old.exports(es), grows, cs,
    nomem.exports(es, Old.Wasm.name.memory(), hes, K, hC), hD)

# the instance of a module of the subset that the engine accepts, and its
# run, give what the old ones give, when the old run is not unsupported
def acc.sim(
  +f: Nat, +i: List<&2, Word(8n)>, n: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>,
  hn: ok.module(n), +ho: {Old.Wasm.valid.module(H.old.module(n)) == True{} : Bool},
  nu: {Old.Wasm.run.made(f, Old.Wasm.instantiate.accepted(True{}, H.old.module(n), WS.Sim.pages(pages), grows, cs), i) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  hl: ok.len(H.old.module(n)), mle: mem.le.T(), mlim: mem.lim.T(), dw: data.write.T()
) -> acc.goal(f, i, n, pages, grows, cs, bits):
  match n:
    case Sx.Wasm.Module{+ts, +fs, tb, ms, gl, tg, el, +ds, st, +es}:
      match tb:
        case Con{t1, t2}:
          match hn:
        case Nil{}:
          match ms:
            case Nil{}:
              match gl:
                case Con{g1, g2}:
                  match hn:
                case Nil{}:
                  match tg:
                    case Con{g1, g2}:
                      match hn:
                    case Nil{}:
                      match el:
                        case Con{g1, g2}:
                          match hn:
                        case Nil{}:
                          match st:
                            case Some{g1}:
                              match hn:
                            case None{}:
                              (hts, h1) = hn
                              (hfs, h2) = h1
                              (hes, h3) = h2
                              (hm, hd) = h3
                              Empty.absurd(acc.goal(f, i, Sx.Wasm.Module{ts, fs, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ds, None{}, es}, pages, grows, cs, bits),
                                nu(acc.none(f, i, ts, fs, ds, es, pages, grows, cs, hes, ho)))
            case Con{mt, mr}:
              match mt:
                case Sx.Wasm.Memtype{at, lims}:
                  match at:
                    case Sx.Wasm.Addrtype.i64{}:
                      match gl:
                        case Con{g1, g2}:
                          match hn:
                        case Nil{}:
                          match tg:
                            case Con{g1, g2}:
                              match hn:
                            case Nil{}:
                              match el:
                                case Con{g1, g2}:
                                  match hn:
                                case Nil{}:
                                  match st:
                                    case Some{g1}:
                                      match hn:
                                    case None{}:
                                      (hts, h1) = hn
                                      (hfs, h2) = h1
                                      (hes, h3) = h2
                                      (hm, hd) = h3
                                      match hm:
                    case Sx.Wasm.Addrtype.i32{}:
                      match lims:
                        case Sx.Wasm.Limits{+min, max}:
                          match max:
                            case Some{mx}:
                              match gl:
                                case Con{g1, g2}:
                                  match hn:
                                case Nil{}:
                                  match tg:
                                    case Con{g1, g2}:
                                      match hn:
                                    case Nil{}:
                                      match el:
                                        case Con{g1, g2}:
                                          match hn:
                                        case Nil{}:
                                          match st:
                                            case Some{g1}:
                                              match hn:
                                            case None{}:
                                              (hts, h1) = hn
                                              (hfs, h2) = h1
                                              (hes, h3) = h2
                                              (hm, hd) = h3
                                              match hm:
                            case None{}:
                              match mr:
                                case Con{m2, mr2}:
                                  match gl:
                                    case Con{g1, g2}:
                                      match hn:
                                    case Nil{}:
                                      match tg:
                                        case Con{g1, g2}:
                                          match hn:
                                        case Nil{}:
                                          match el:
                                            case Con{g1, g2}:
                                              match hn:
                                            case Nil{}:
                                              match st:
                                                case Some{g1}:
                                                  match hn:
                                                case None{}:
                                                  (hts, h1) = hn
                                                  (hfs, h2) = h1
                                                  (hes, h3) = h2
                                                  (hm, hd) = h3
                                                  match hm:
                                case Nil{}:
                                  match gl:
                                    case Con{g1, g2}:
                                      match hn:
                                    case Nil{}:
                                      match tg:
                                        case Con{g1, g2}:
                                          match hn:
                                        case Nil{}:
                                          match el:
                                            case Con{g1, g2}:
                                              match hn:
                                            case Nil{}:
                                              match st:
                                                case Some{g1}:
                                                  match hn:
                                                case None{}:
                                                  (hts, h1) = hn
                                                  (hfs, h2) = h1
                                                  (hes, h3) = h2
                                                  (hm, hd) = h3
                                                  acc.mem(f, i, ts, fs, min, ds, es, pages, grows, cs, bits, hts, hfs, hes, hd, hm, ho, hl, mle, mlim, dw)
