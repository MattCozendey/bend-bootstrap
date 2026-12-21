import Base
import ../../Shared/shared.bend as Sd
import ../impl.bend as BkEnd
import ../Ir/impl.bend as Ir

# Backend.WasmEmit
# ================
#
# Wasm 3.0 binary emitter for target-independent Bir functions and per-def
# CompiledUnit linking. Emits the exact 3-export ABI (memory, alloc, run with
# status 0..3) verified by src/Wasm/impl.bend, plus a custom name section from
# OriginIds for flamegraphs.
#
# Fixed type indices:
#   0     : (i32) -> i32          (alloc)
#   1     : (i32, i32) -> i32     (run)
#   2 + k : (i64^k) -> i64        (Bir function of arity k)
#
# Fixed globals:
#   0 : mut i64  heap_ptr
#   1 : mut i64  heap_end
#   2 : mut i64  session_k
#   3 : mut i32  halt_status
#
# Fixed runtime function indices:
#   0 : alloc           (exported)
#   1 : run             (exported)
#   2 : rt_alloc        (i64) -> i64
#   3 : rt_inc          (i64) -> i64
#   4 : rt_dec          (i64) -> i64
#   5 : rt_reuse_fb     (i64, i64) -> i64
#   6 : rt_v128_eq      (i64, i64, i64) -> i64
#   7 : rt_hash64       (i64, i64) -> i64
#   8+: compiled user defs (CompiledUnits)

# Byte & LEB128 Helpers
# ---------------------

def Emit.b(x: U32) -> Word(8n):
  Sd.Byte.from_u32(x)

def Emit.cat(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), a, b)

def Emit.concat(xs: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      Emit.cat(h, Emit.concat(t))

def Emit.len.go(-A: Data, xs: List<&2, A>, +n: U32) -> U32:
  match xs:
    case Nil{}:
      n
    case Con{_, rest}:
      Emit.len.go(A, rest, U32.add(n, 1))

def Emit.len(-A: Data, xs: List<&2, A>) -> U32:
  Emit.len.go(A, xs, 0)

def Emit.uleb.if(last: Bool, b: U32, more: Unit -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match last:
    case True{}:
      [Emit.b(b)]
    case False{}:
      Con{Emit.b(U32.or(b, 128)), more(Unit{})}

def Emit.uleb.go(fuel: Nat, +v: U32) -> List<&2, Word(8n)>:
  match fuel:
    case 0n:
      []
    case 1n+f:
      +r = U32.shrn(v, 7n)
      Emit.uleb.if(U32.is_zero(r), U32.and(v, 127), u => Emit.uleb.go(f, r))

def Emit.uleb(v: U32) -> List<&2, Word(8n)>:
  Emit.uleb.go(5n, v)

def Emit.sleb64.done(is_zero: Bool, is_ones: Bool, +sign_bit: Bool) -> Bool:
  (is_zero && Bool.not(sign_bit)) || (is_ones && sign_bit)

# signed 64-bit LEB128 for a Word(64n) value
def Emit.sleb64.go(fuel: Nat, +w: Word(64n)) -> List<&2, Word(8n)>:
  match fuel:
    case 0n:
      []
    case 1n+f:
      +lo7 = Sd.Word.low(7n, 57n, w)
      +b = {U32{Sd.Word.pad(7n, 25n, lo7)} : U32}
      +sb = Sd.Word.msb(7n, lo7)
      +top = Sd.Word.msb(64n, w)
      +hi57 = Sd.Word.high(7n, 57n, w)
      +next = Sd.Word.cat(57n, 7n, hi57, Sd.Word.fill(7n, top))
      Emit.uleb.if(
        Emit.sleb64.done(Sd.Word.is_zero(64n, next), Sd.Word.is_ones(64n, next), sb),
        b,
        u => Emit.sleb64.go(f, next))

def Emit.sleb64(w: Word(64n)) -> List<&2, Word(8n)>:
  Emit.sleb64.go(10n, w)

def Emit.sized(+bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Emit.cat(Emit.uleb(Emit.len(Word(8n), bs)), bs)

def Emit.vec(n: U32, items: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Emit.cat(Emit.uleb(n), items)

def Emit.section(id: U32, +body: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match body:
    case Nil{}:
      []
    case Con{h, t}:
      Con{Emit.b(id), Emit.sized(Con{h, t})}

def Emit.repeat_byte(n: Nat, +b: Word(8n)) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      []
    case 1n+m:
      Con{b, Emit.repeat_byte(m, b)}

# Runtime function indices
def Emit.fn.alloc() -> U32:
  0

def Emit.fn.run() -> U32:
  1

def Emit.fn.rt_alloc() -> U32:
  2

def Emit.fn.rt_inc() -> U32:
  3

def Emit.fn.rt_dec() -> U32:
  4

def Emit.fn.rt_reuse_fb() -> U32:
  5

def Emit.fn.rt_v128_eq() -> U32:
  6

def Emit.fn.rt_hash64() -> U32:
  7

def Emit.fn.user_base() -> U32:
  8

# Bir.Expr & Bir.Stmt -> Wasm 3.0 Instructions
# --------------------------------------------

def Emit.op(op: Ir.Bir.Op) -> List<&2, Word(8n)>:
  match op:
    case Ir.Bir.Op.add{}:
      [Emit.b(124)] # i64.add
    case Ir.Bir.Op.sub{}:
      [Emit.b(125)] # i64.sub
    case Ir.Bir.Op.mul{}:
      [Emit.b(126)] # i64.mul
    case Ir.Bir.Op.and{}:
      [Emit.b(131)] # i64.and
    case Ir.Bir.Op.or{}:
      [Emit.b(132)] # i64.or
    case Ir.Bir.Op.xor{}:
      [Emit.b(133)] # i64.xor
    case Ir.Bir.Op.shl{}:
      [Emit.b(134)] # i64.shl
    case Ir.Bir.Op.shr_u{}:
      [Emit.b(136)] # i64.shr_u
    case Ir.Bir.Op.eq{}:
      [Emit.b(81), Emit.b(173)] # i64.eq; i64.extend_i32_u
    case Ir.Bir.Op.ne{}:
      [Emit.b(82), Emit.b(173)] # i64.ne; i64.extend_i32_u
    case Ir.Bir.Op.lt_u{}:
      [Emit.b(84), Emit.b(173)] # i64.lt_u; i64.extend_i32_u
    case Ir.Bir.Op.le_u{}:
      [Emit.b(88), Emit.b(173)] # i64.le_u; i64.extend_i32_u
    case Ir.Bir.Op.gt_u{}:
      [Emit.b(86), Emit.b(173)] # i64.gt_u; i64.extend_i32_u
    case Ir.Bir.Op.ge_u{}:
      [Emit.b(90), Emit.b(173)] # i64.ge_u; i64.extend_i32_u

def Emit.expr(e: Ir.Bir.Expr) -> List<&2, Word(8n)>:
  match e:
    case Ir.Bir.Expr.const64{v}:
      Con{Emit.b(66), Emit.sleb64(v)} # i64.const
    case Ir.Bir.Expr.get{r}:
      Con{Emit.b(32), Emit.uleb(U32.from_nat(r))} # local.get
    case Ir.Bir.Expr.op{op, a, b}:
      Emit.cat(Emit.expr(a), Emit.cat(Emit.expr(b), Emit.op(op)))
    case Ir.Bir.Expr.eqz{a}:
      Emit.cat(Emit.expr(a), [Emit.b(80), Emit.b(173)]) # i64.eqz; i64.extend_i32_u
    case Ir.Bir.Expr.load64{addr, off}:
      Emit.cat(Emit.expr(addr), Emit.cat([Emit.b(167), Emit.b(41), Emit.b(3)], Emit.uleb(off))) # i32.wrap_i64; i64.load
    case Ir.Bir.Expr.load32{addr, off}:
      Emit.cat(Emit.expr(addr), Emit.cat([Emit.b(167), Emit.b(53), Emit.b(2)], Emit.uleb(off))) # i32.wrap_i64; i64.load32_u
    case Ir.Bir.Expr.simd_eq{a, b, len}:
      Emit.cat(Emit.expr(a), Emit.cat(Emit.expr(b), Emit.cat(Emit.expr(len), Con{Emit.b(16), Emit.uleb(Emit.fn.rt_v128_eq())})))
    case Ir.Bir.Expr.hash64{ptr, len}:
      Emit.cat(Emit.expr(ptr), Emit.cat(Emit.expr(len), Con{Emit.b(16), Emit.uleb(Emit.fn.rt_hash64())}))

def Emit.exprs(es: List<&2, Ir.Bir.Expr>) -> List<&2, Word(8n)>:
  match es:
    case Nil{}:
      []
    case Con{h, t}:
      Emit.cat(Emit.expr(h), Emit.exprs(t))

def Emit.br_indices.go(n: Nat, +k: U32) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      []
    case 1n+m:
      Emit.cat(Emit.uleb(k), Emit.br_indices.go(m, U32.add(k, 1)))

def Emit.switch.blocks(n: Nat) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      []
    case 1n+m:
      Con{Emit.b(2), Con{Emit.b(64), Emit.switch.blocks(m)}} # block void

def Emit.stmt(s: Ir.Bir.Stmt) -> List<&2, Word(8n)>:
  match s:
    case Ir.Bir.Stmt.nop{}:
      []
    case Ir.Bir.Stmt.seq{a, b}:
      Emit.cat(Emit.stmt(a), Emit.stmt(b))
    case Ir.Bir.Stmt.set{r, val}:
      Emit.cat(Emit.expr(val), Con{Emit.b(33), Emit.uleb(U32.from_nat(r))}) # local.set
    case Ir.Bir.Stmt.store64{addr, off, val}:
      Emit.cat(Emit.expr(addr),
        Emit.cat([Emit.b(167)],
          Emit.cat(Emit.expr(val), Emit.cat([Emit.b(55), Emit.b(3)], Emit.uleb(off))))) # i64.store
    case Ir.Bir.Stmt.store32{addr, off, val}:
      Emit.cat(Emit.expr(addr),
        Emit.cat([Emit.b(167)],
          Emit.cat(Emit.expr(val), Emit.cat([Emit.b(62), Emit.b(2)], Emit.uleb(off))))) # i64.store32
    case Ir.Bir.Stmt.mem_copy{dst, src, len}:
      Emit.cat(Emit.expr(dst),
        Emit.cat([Emit.b(167)],
          Emit.cat(Emit.expr(src),
            Emit.cat([Emit.b(167)],
              Emit.cat(Emit.expr(len), [Emit.b(167), Emit.b(252), Emit.b(10), Emit.b(0), Emit.b(0)]))))) # memory.copy 0 0
    case Ir.Bir.Stmt.if{cond, yes, no}:
      Emit.cat(Emit.expr(cond),
        Emit.cat([Emit.b(167), Emit.b(4), Emit.b(64)],
          Emit.cat(Emit.stmt(yes), Con{Emit.b(5), Emit.cat(Emit.stmt(no), [Emit.b(11)])})))
    case Ir.Bir.Stmt.while{cond, body}:
      # block void; loop void; cond; i64.eqz; br_if 1; body; br 0; end; end
      Emit.cat([Emit.b(2), Emit.b(64), Emit.b(3), Emit.b(64)],
        Emit.cat(Emit.expr(cond),
          Emit.cat([Emit.b(80), Emit.b(13), Emit.b(1)],
            Emit.cat(Emit.stmt(body), [Emit.b(12), Emit.b(0), Emit.b(11), Emit.b(11)]))))
    case Ir.Bir.Stmt.switch{scrut, arms, +count, fallback}:
      +n = U32.to_nat(count)
      # outer block (exit), plus (n+1) inner blocks (0..n-1 arms + n fallback)
      Emit.cat([Emit.b(2), Emit.b(64)],
        Emit.cat(Emit.switch.blocks(1n+n),
          Emit.cat(Emit.expr(scrut),
            Emit.cat([Emit.b(167), Emit.b(14)],
              Emit.cat(Emit.uleb(count),
                Emit.cat(Emit.br_indices.go(1n+n, 0),
                  Emit.cat(Emit.stmt(arms),
                    Con{Emit.b(11), Emit.cat(Emit.stmt(fallback), [Emit.b(11)])})))))))
    case Ir.Bir.Stmt.arm{body, next, exit_depth}:
      Emit.cat(Con{Emit.b(11), Emit.cat(Emit.stmt(body), Con{Emit.b(12), Emit.uleb(exit_depth)})}, Emit.stmt(next))
    case Ir.Bir.Stmt.call{fn_idx, args, dst}:
      Emit.cat(Emit.exprs(args),
        Emit.cat(Con{Emit.b(16), Emit.uleb(fn_idx)}, Con{Emit.b(33), Emit.uleb(U32.from_nat(dst))}))
    case Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}:
      # args...; fn_ref; i32.wrap_i64; table.get 0; call_ref type_idx; local.set dst
      Emit.cat(Emit.exprs(args),
        Emit.cat(Emit.expr(fn_ref),
          Emit.cat([Emit.b(167), Emit.b(37), Emit.b(0), Emit.b(20)],
            Emit.cat(Emit.uleb(type_idx), Con{Emit.b(33), Emit.uleb(U32.from_nat(dst))}))))
    case Ir.Bir.Stmt.ret{val}:
      Emit.cat(Emit.expr(val), [Emit.b(15)]) # return
    case Ir.Bir.Stmt.halt{status}:
      # i32.const status; global.set 3; i64.const 0; return
      Emit.cat(Con{Emit.b(65), Emit.uleb(status)}, [Emit.b(36), Emit.b(3), Emit.b(66), Emit.b(0), Emit.b(15)])

# Per-Def CompiledUnit Emission
# -----------------------------

def Emit.locals_i64(n: Nat) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      [Emit.b(0)]
    case 1n+m:
      Con{Emit.b(1), Emit.cat(Emit.uleb(U32.from_nat(1n+m)), [Emit.b(126)])}

# Encode a Bir.Func into a self-contained Wasm code-section body entry
def Emit.func_body(f: Ir.Bir.Func) -> List<&2, Word(8n)>:
  match f:
    case Ir.Bir.Func{_, locals, body, _}:
      Emit.sized(Emit.cat(Emit.locals_i64(locals), Emit.cat(Emit.stmt(body), [Emit.b(66), Emit.b(0), Emit.b(11)])))

# Emit one target-agnostic CompiledUnit whose code field is pre-encoded Wasm body bytes
def Emit.unit(id: U32, body_hash: Word(64n), deps: List<&2, U32>, f: Ir.Bir.Func) -> BkEnd.CompiledUnit:
  match f:
    case Ir.Bir.Func{params, locals, body, +origin}:
      BkEnd.CompiledUnit{id, body_hash, deps, Emit.func_body(Ir.Bir.Func{params, locals, body, origin}), origin}

# Wasm 3.0 Module Linker (Incremental-Ready)
# ------------------------------------------

def Emit.functype(params: List<&2, Word(8n)>, results: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Emit.b(96), Emit.cat(Emit.sized(params), Emit.sized(results))}

def Emit.bir_types.go(k: Nat, +cur: Nat) -> List<&2, Word(8n)>:
  match k:
    case 0n:
      []
    case 1n+m:
      Emit.cat(Emit.functype(Emit.repeat_byte(cur, Emit.b(126)), [Emit.b(126)]), Emit.bir_types.go(m, 1n+cur))

# Type section: 0=(i32)->i32, 1=(i32,i32)->i32, 2..2+max_arity=(i64^k)->i64
def Emit.type_section(+max_arity: Nat) -> List<&2, Word(8n)>:
  +t0 = Emit.functype([Emit.b(127)], [Emit.b(127)])
  +t1 = Emit.functype([Emit.b(127), Emit.b(127)], [Emit.b(127)])
  Emit.section(1, Emit.vec(U32.from_nat(3n+max_arity), Emit.cat(t0, Emit.cat(t1, Emit.bir_types.go(1n+max_arity, 0n)))))

def Emit.map_uleb(xs: List<&2, U32>) -> List<&2, List<&2, Word(8n)>>:
  match xs:
    case Nil{}:
      []
    case Con{x, rest}:
      Con{Emit.uleb(x), Emit.map_uleb(rest)}

def Emit.func_section(+type_indices: List<&2, U32>) -> List<&2, Word(8n)>:
  Emit.section(3, Emit.vec(Emit.len(U32, type_indices), Emit.concat(Emit.map_uleb(type_indices))))

def Emit.table_section.if(empty: Bool, num_closures: U32) -> List<&2, Word(8n)>:
  match empty:
    case True{}:
      []
    case False{}:
      # 1 table: (ref null 4) [arity-2 closure type = (i64, i64)->i64], min=num_closures
      Emit.section(4, Emit.vec(1, Emit.cat([Emit.b(99), Emit.b(4), Emit.b(0)], Emit.uleb(num_closures))))

# Table 0: funcref table for call_ref closures (size = num_closures)
def Emit.table_section(+num_closures: U32) -> List<&2, Word(8n)>:
  Emit.table_section.if(U32.is_zero(num_closures), num_closures)

def Emit.memory_section(min_pages: U32) -> List<&2, Word(8n)>:
  Emit.section(5, Emit.vec(1, Con{Emit.b(0), Emit.uleb(min_pages)}))

def Emit.u32_to_w64(u: U32) -> Word(64n):
  match u:
    case U32{w}:
      Sd.Word.pad(32n, 32n, w)

# Globals: 0=heap_ptr (65536), 1=heap_end (min_pages*65536), 2=session_k (0), 3=halt_status (0)
def Emit.global_section(min_pages: U32) -> List<&2, Word(8n)>:
  +g0 = Emit.cat([Emit.b(126), Emit.b(1), Emit.b(66)], Emit.cat(Emit.sleb64(Emit.u32_to_w64(65536)), [Emit.b(11)]))
  +g1 = Emit.cat([Emit.b(126), Emit.b(1), Emit.b(66)],
    Emit.cat(Emit.sleb64(Emit.u32_to_w64(U32.shln(min_pages, 16n))), [Emit.b(11)]))
  +g2 = {[Emit.b(126), Emit.b(1), Emit.b(66), Emit.b(0), Emit.b(11)] : List<&2, Word(8n)>}
  +g3 = {[Emit.b(127), Emit.b(1), Emit.b(65), Emit.b(0), Emit.b(11)] : List<&2, Word(8n)>}
  Emit.section(6, Emit.vec(4, Emit.cat(g0, Emit.cat(g1, Emit.cat(g2, g3)))))

def Emit.name.memory() -> List<&2, Word(8n)>:
  [Emit.b(109), Emit.b(101), Emit.b(109), Emit.b(111), Emit.b(114), Emit.b(121)]

def Emit.name.alloc() -> List<&2, Word(8n)>:
  [Emit.b(97), Emit.b(108), Emit.b(108), Emit.b(111), Emit.b(99)]

def Emit.name.run() -> List<&2, Word(8n)>:
  [Emit.b(114), Emit.b(117), Emit.b(110)]

def Emit.export_section() -> List<&2, Word(8n)>:
  +e0 = Emit.cat(Emit.sized(Emit.name.memory()), [Emit.b(2), Emit.b(0)])
  +e1 = Emit.cat(Emit.sized(Emit.name.alloc()), [Emit.b(0), Emit.b(0)])
  +e2 = Emit.cat(Emit.sized(Emit.name.run()), [Emit.b(0), Emit.b(1)])
  Emit.section(7, Emit.vec(3, Emit.cat(e0, Emit.cat(e1, e2))))

def Emit.unit_codes(units: List<&2, BkEnd.CompiledUnit>) -> List<&2, List<&2, Word(8n)>>:
  match units:
    case Nil{}:
      []
    case Con{BkEnd.CompiledUnit{_, _, _, code, _}, rest}:
      Con{code, Emit.unit_codes(rest)}

def Emit.name.entries(xs: List<&2, List<&2, Word(8n)>>, +idx: U32) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      []
    case Con{nm, rest}:
      Emit.cat(Emit.cat(Emit.uleb(idx), Emit.sized(nm)), Emit.name.entries(rest, U32.add(idx, 1)))

# Custom "name" section (subsection 1 = function names) for bun --cpu-prof flamegraphs
def Emit.name_section(+names: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  +sec_name = Emit.sized([Emit.b(110), Emit.b(97), Emit.b(109), Emit.b(101)])
  +sub1 = {Con{Emit.b(1), Emit.sized(Emit.vec(Emit.len(List<&2, Word(8n)>, names), Emit.name.entries(names, 0)))} : List<&2, Word(8n)>}
  Emit.section(0, Emit.cat(sec_name, sub1))

def Emit.magic() -> List<&2, Word(8n)>:
  [Emit.b(0), Emit.b(97), Emit.b(115), Emit.b(109), Emit.b(1), Emit.b(0), Emit.b(0), Emit.b(0)]

# Assemble a complete Wasm 3.0 binary module from pre-encoded runtime bodies
# and pre-encoded per-def CompiledUnits (zero re-encoding of unchanged units!)
def Emit.link(
  max_arity: Nat,
  +min_pages: U32,
  type_indices: List<&2, U32>,
  rt_bodies: List<&2, List<&2, Word(8n)>>,
  units: List<&2, BkEnd.CompiledUnit>,
  names: List<&2, List<&2, Word(8n)>>
) -> List<&2, Word(8n)>:
  +all_bodies = List.append(&2, List<&2, Word(8n)>, rt_bodies, Emit.unit_codes(units))
  +code_sec = Emit.section(10, Emit.vec(Emit.len(List<&2, Word(8n)>, all_bodies), Emit.concat(all_bodies)))
  Emit.concat([
    Emit.magic(),
    Emit.type_section(max_arity),
    Emit.func_section(type_indices),
    Emit.memory_section(min_pages),
    Emit.global_section(min_pages),
    Emit.export_section(),
    code_sec,
    Emit.name_section(names)
  ])
