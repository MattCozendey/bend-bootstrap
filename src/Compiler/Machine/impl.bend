import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Cir/impl.bend as Cr

# Machine
# =======
#
# The machine, as a Cir program: Mach.code. A term is a graph of cells;
# a cell never changes after it is made. Field 0 holds its tag (bits 0 to 5:
# the kernel's order of formers, Var 0 to Rwt 18; 32 and above for the
# machine's own cells), its quantity (bits 6 and 7), its flags (VALUE, DATA,
# STATIC, KNOWN, BUILD: bits 8 to 12) and fv (bits 13 up): 1 + the highest
# free variable of its term, 0 when it has none. Field 1 counts the pointers
# to it, or links it into a list. Fields 2 to 4 hold its parts: as the
# kernel's formers do, in order; a Ref holds its def's body (0 for none), a
# Lab and a Mat their name, by the number that the image gives it.
#
# The machine runs as the Lean machine (lean, Interpreter/Machine.lean) does,
# on closed terms: a focus, and a stack of frames, which are cells. A call or
# a λ copies its code, with pointers to its arguments: a part whose free
# variables the copy does not reach is shared, not copied. A free variable
# that no binder will bind (from an open def body, or a walk with no local
# for it) is a poison cell: a Var whose fv is 0. Eval can neither bind it
# nor look into it, so the machine never shifts it, and a copy shares it.
# Each argument cell owns its term. A cell whose count drops to 0 is freed at
# once (tag FREE, on the free list), and its parts lose a pointer, in
# cascade. As cells form no cycle, every cell that can no longer be reached
# is freed so (AGENTS.md 3.9.1.4); only the image and the cache of the
# input's bytes are STATIC, never freed.

# building Cir

def M.c(n: U32) -> Cr.Cir.Expr:
  Cr.Cir.Expr.const{n}

def M.g(r: Nat) -> Cr.Cir.Expr:
  Cr.Cir.Expr.get{r}

def M.f(k: Nat, c: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.field{k, c}

def M.add(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.add{}, a, b}

def M.sub(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.sub{}, a, b}

def M.and(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.and{}, a, b}

def M.or(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.or{}, a, b}

def M.shl(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.shl{}, a, b}

def M.shr(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.shr_u{}, a, b}

def M.eq(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.eq{}, a, b}

def M.ne(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.ne{}, a, b}

def M.lt(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.lt_u{}, a, b}

def M.le(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.le_u{}, a, b}

def M.gt(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.gt_u{}, a, b}

def M.ge(a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.op{Cr.Cir.Op.ge_u{}, a, b}

def M.not(a: Cr.Cir.Expr) -> Cr.Cir.Expr:
  Cr.Cir.Expr.eqz{a}

def M.set(r: Nat, e: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.set{r, e}

def M.st(k: Nat, c: Cr.Cir.Expr, v: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.store{k, c, v}

def M.do(ss: List<&2, Cr.Cir.Stmt>) -> Cr.Cir.Stmt:
  match ss:
    case Nil{}:
      Cr.Cir.Stmt.nop{}
    case Con{s, rest}:
      Cr.Cir.Stmt.seq{s, M.do(rest)}

def M.if(c: Cr.Cir.Expr, t: Cr.Cir.Stmt, e: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.if{c, t, e}

def M.when(c: Cr.Cir.Expr, t: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.if{c, t, Cr.Cir.Stmt.nop{}}

def M.while(c: Cr.Cir.Expr, body: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.while{c, body}

def M.halt(s: U32) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.halt{s}

def M.switch.wrap(cases: List<&2, Cr.Cir.Stmt>, inner: Cr.Cir.Stmt, +rem: Nat) -> Cr.Cir.Stmt:
  match cases:
    case Nil{}:
      inner
    case Con{s, rest}:
      M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, rem}, Nat.sub(rem, 1n))

def M.switch(e: Cr.Cir.Expr, +cases: List<&2, Cr.Cir.Stmt>, other: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  +n = List.length(&2, Cr.Cir.Stmt, cases)
  Cr.Cir.Stmt.switch_end{M.switch.wrap(cases, Cr.Cir.Stmt.br_table{e, n}, n), other}

def M.fn_call(fn: U32, args: List<&2, Cr.Cir.Expr>, dsts: List<&2, Nat>, oom_zero: Bool) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}

def M.nop() -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.nop{}

# helper WASM function indices (offset by 5 inside Cir.module.with)

def FN.dec() -> U32:
  0

def FN.release_all() -> U32:
  1

def FN.copy() -> U32:
  2

def FN.unpack_pair() -> U32:
  3

def FN.walk() -> U32:
  4

def FN.free_cascade() -> U32:
  5

def FN.copy_slow() -> U32:
  6

# the helpers of a tail-modulo-cons chain: Fn.clear, Fn.fill
def FN.clear() -> U32:
  7

def FN.fill() -> U32:
  8

def FN.eval() -> U32:
  9

def FN.cg_dispatch() -> U32:
  10

# the helper function of the compiled def with id cid (1 up)
def FN.cg(+cid: U32) -> U32:
  U32.add(FN.cg_dispatch(), cid)

# the registers

def R.focus() -> Nat:
  0n

def R.mode() -> Nat:
  1n

def R.sp() -> Nat:
  2n

def R.free() -> Nat:
  3n

def R.dx() -> Nat:
  4n

def R.dr() -> Nat:
  5n

def R.aq() -> Nat:
  6n

def R.am() -> Nat:
  7n

def R.fl() -> Nat:
  8n

def R.dk() -> Nat:
  9n

def R.c() -> Nat:
  10n

def R.h() -> Nat:
  11n

def R.tag() -> Nat:
  12n

def R.x() -> Nat:
  13n

def R.y() -> Nat:
  14n

def R.z() -> Nat:
  15n

def R.q() -> Nat:
  16n

def R.n() -> Nat:
  17n

def R.fr() -> Nat:
  18n

def R.k() -> Nat:
  19n

def R.p() -> Nat:
  20n

def R.wt() -> Nat:
  21n

def R.wenv() -> Nat:
  22n

def R.wargs() -> Nat:
  23n

def R.wa() -> Nat:
  24n

def R.wx() -> Nat:
  25n

def R.wq() -> Nat:
  26n

def R.wn() -> Nat:
  27n

def R.wres() -> Nat:
  28n

def R.wok() -> Nat:
  29n

def R.wb() -> Nat:
  30n

def R.wh() -> Nat:
  31n

def R.cs() -> Nat:
  32n

def R.csrc() -> Nat:
  33n

def R.cd() -> Nat:
  34n

def R.ck() -> Nat:
  35n

def R.cnew() -> Nat:
  36n

def R.cenv() -> Nat:
  37n

def R.clen() -> Nat:
  38n

def R.cj() -> Nat:
  39n

def R.croot() -> Nat:
  40n

def R.cm() -> Nat:
  41n

def R.oc() -> Nat:
  42n

def R.ow() -> Nat:
  43n

def R.ov() -> Nat:
  44n

def R.oi() -> Nat:
  45n

def R.ii() -> Nat:
  46n

def R.ib() -> Nat:
  47n

def R.il() -> Nat:
  48n

def R.iu() -> Nat:
  49n

def R.ij() -> Nat:
  50n

def R.t1() -> Nat:
  51n

def R.t2() -> Nat:
  52n

def R.t3() -> Nat:
  53n

def R.t4() -> Nat:
  54n

def Mach.regs() -> Nat:
  56n

# the stop flag of Fn.eval
def R.stop() -> Nat:
  55n

# the native depth: how many nested evals the engine's call stack holds. It is
# field 1 of image cell 1, which no read of the image looks at
def Mach.depth.max() -> U32:
  2000

def M.depth() -> Cr.Cir.Expr:
  Cr.Cir.Expr.field{1n, Cr.Cir.Expr.const{1}}

def M.depth.add(+d: U32) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.store{1n, Cr.Cir.Expr.const{1}, Cr.Cir.Expr.op{Cr.Cir.Op.add{}, M.depth(), Cr.Cir.Expr.const{d}}}

def M.depth.sub() -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.store{1n, Cr.Cir.Expr.const{1}, Cr.Cir.Expr.op{Cr.Cir.Op.sub{}, M.depth(), Cr.Cir.Expr.const{1}}}

# the tags of the formers, in the kernel's order

def T.var() -> U32:
  0

def T.ref() -> U32:
  1

def T.ann() -> U32:
  2

def T.let() -> U32:
  3

def T.min() -> U32:
  5

def T.lam() -> U32:
  7

def T.app() -> U32:
  8

def T.tup() -> U32:
  10

def T.prj() -> U32:
  11

def T.lab() -> U32:
  13

def T.mat() -> U32:
  14

def T.efq() -> U32:
  15

def T.rfl() -> U32:
  17

def T.rwt() -> U32:
  18

def T.word() -> U32:
  19

def T.u32() -> U32:
  20

def T.nat() -> U32:
  21

def T.con() -> U32:
  22

def T.pair() -> U32:
  23

def T.rwt_pf() -> U32:
  24

# the machine's own cells: frames (the kernel's App, Let, Tup, Rwt and Min
# with a hole), the arguments and locals of a walk, and the free cells

def K.app_arg() -> U32:
  32

def K.app_val() -> U32:
  33

def K.app_fun() -> U32:
  34

def K.let_in() -> U32:
  35

def K.tup_b() -> U32:
  36

def K.tup_a() -> U32:
  37

def K.rwt() -> U32:
  38

def K.min_b() -> U32:
  39

def K.min_a() -> U32:
  40

def K.arg() -> U32:
  41

def K.free() -> U32:
  46

# the flags

def F.value() -> U32:
  256

def F.data() -> U32:
  512

def F.static() -> U32:
  1024

def F.known() -> U32:
  2048

# a new cell of a copy, whose parts are not all copied yet: while it is set,
# bits 13 to 15 say which of fields 2 to 4 are still to copy
def F.build() -> U32:
  4096

# the most that fv holds: a cell whose fv is this is never shared
def F.fv_max() -> U32:
  524287

# the cells that the image holds first (Mach.image): the labels of the names
# 0 to 9, then constant terms, the cache of the input's bytes, and a table
# by tag

def I.lab(id: U32) -> U32:
  U32.inc(id)

def I.nil() -> U32:
  18

def I.true() -> U32:
  19

def I.false() -> U32:
  20

def I.wnil() -> U32:
  21

def I.zero() -> U32:
  22

def I.lt() -> U32:
  23

def I.eq() -> U32:
  24

def I.gt() -> U32:
  25

def I.ref_main() -> U32:
  26

def I.cache() -> U32:
  27

# by tag t, the cell I.table() + t holds the mask of its pointers in field 1
# (1 for field 2, 2 for field 3), the binders above each in field 2 (2 bits
# each, field 2's lowest) and 1 in field 3 when a term of the tag is a value
# by its form
def I.table() -> U32:
  283

# the first cell of the book's defs
def I.book() -> U32:
  308

# the names that the machine knows, by number

def N.unit() -> U32:
  0

def N.nil() -> U32:
  1

def N.con() -> U32:
  2

def N.wnil() -> U32:
  3

def N.wcon() -> U32:
  4

def N.true() -> U32:
  5

def N.false() -> U32:
  6

def N.q0() -> U32:
  7

def N.q1() -> U32:
  8

def N.q2() -> U32:
  9

def N.main() -> U32:
  10

def N.u32() -> U32:
  11

def N.zero() -> U32:
  12

def N.succ() -> U32:
  13

def N.lt() -> U32:
  14

def N.eq() -> U32:
  15

def N.gt() -> U32:
  16

# the parts of a cell

def M.tag(c: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.and(M.f(0n, c), M.c(63))

def M.q(c: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.and(M.shr(M.f(0n, c), M.c(6)), M.c(3))

def M.flag(c: Cr.Cir.Expr, flag: U32) -> Cr.Cir.Expr:
  M.ne(M.and(M.f(0n, c), M.c(flag)), M.c(0))

def M.fv(c: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.shr(M.f(0n, c), M.c(13))

# the entry of the table by tag for the cell c, a term
def M.entry(k: Nat, c: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.f(k, M.add(M.c(I.table()), M.tag(c)))

# Each routine below that writes registers has its scratch list (scr): the
# registers that it may write, besides the target register that a caller
# names. A caller keeps a value across a routine only in a register outside
# that list.

# the cell in register r gains a pointer, unless it is none or one of the
# image's
def M.inc(+r: Nat) -> Cr.Cir.Stmt:
  M.when(M.ne(M.g(r), M.c(0)),
    M.when(M.not(M.flag(M.g(r), F.static())),
      M.st(1n, M.g(r), M.add(M.f(1n, M.g(r)), M.c(1)))))

# the cell in register r is free: it goes to the free list, as FREE; its
# parts lose no pointer
def M.release(+r: Nat) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.release{M.g(r)}

# the term cell in register r loses a pointer, via WASM helper FN.dec
def M.dec(+r: Nat) -> Cr.Cir.Stmt:
  M.fn_call(FN.dec(), [M.g(r)], [], False{})

# register r gets a new cell: the header h, one pointer to it, and the fields a and b
def M.make(+r: Nat, h: Cr.Cir.Expr, a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.make{r, h, M.c(1), a, b}

# a new frame on the stack: the header h, and the fields a and b
def M.push(h: Cr.Cir.Expr, a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  M.do([
    Cr.Cir.Stmt.make{R.fr(), h, M.g(R.sp()), a, b},
    M.set(R.sp(), M.g(R.fr()))])

# the top frame leaves the stack, and is free: what it held is the caller's
def M.pop() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.fr(), M.g(R.sp())),
    M.set(R.sp(), M.f(1n, M.g(R.fr()))),
    M.release(R.fr())])

# a header of the kind k, the quantity q and the flags fl
def M.header(k: U32, q: Cr.Cir.Expr, fl: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.or(M.or(M.c(k), M.shl(q, M.c(6))), fl)

# the DATA flag of a pair at the quantity q of the finished cells a and b: 512
# when b is Data, and a is Data or dead (El.Term.is_data), else 0
def M.data.of(a: Cr.Cir.Expr, b: Cr.Cir.Expr, q: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.and(M.and(M.f(0n, b), M.or(M.f(0n, a), M.sub(M.c(0), M.eq(q, M.c(0))))), M.c(F.data()))

# a when c is 1, b when c is 0: by masks, with no branch
def M.pick(+c: Cr.Cir.Expr, a: Cr.Cir.Expr, b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.or(M.and(a, M.sub(M.c(0), c)), M.and(b, M.sub(c, M.c(1))))

def M.max(+a: Cr.Cir.Expr, +b: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.pick(M.gt(a, b), a, b)

# field k (2 or 3, in register rk) of the cell in register rd gets v
def M.put(+rd: Nat, +rk: Nat, +v: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  M.if(M.eq(M.g(rk), M.c(2)), M.st(2n, M.g(rd), v), M.st(3n, M.g(rd), v))

# field k (2 or 3) of the cell c
def M.get(+c: Cr.Cir.Expr, +k: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.pick(M.eq(k, M.c(2)), M.f(2n, c), M.f(3n, c))

# the binders above field k (2 or 3) of the term cell c, by the table (field 2)
def M.bump(+c: Cr.Cir.Expr, +k: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.and(M.shr(M.entry(2n, c), M.shl(M.sub(k, M.c(2)), M.c(1))), M.c(3))

# register r gets a new poison cell: a Var whose fv is 0
def M.poison(+r: Nat) -> Cr.Cir.Stmt:
  M.make(r, M.c(T.var()), M.c(0), M.c(0))

# t2 gets the cell t1 steps down the list (by field 1) from the cell in t2
def M.nth_in(+rt1: Nat, +rt2: Nat) -> Cr.Cir.Stmt:
  M.while(M.ne(M.g(rt1), M.c(0)), M.do([
    M.set(rt2, M.f(1n, M.g(rt2))),
    M.set(rt1, M.sub(M.g(rt1), M.c(1)))]))

# the bit, among those still to copy, of field k (2 -> 8192, 3 -> 16384)
def M.todo.bit(+k: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.shl(M.c(2048), k)

# the bits of the parts that the new cell c still has to copy (bits 13..14)
def M.todo(+c: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.and(M.f(0n, c), M.c(24576))

# the first field (2 or 3) that the new cell c still has to copy
def M.todo.first(+c: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.pick(M.ne(M.and(M.f(0n, c), M.c(8192)), M.c(0)), M.c(2), M.c(3))

# the field (2 or 3) of the new cell c that its last copied part is in
def M.todo.last(+c: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.pick(M.eq(M.and(M.sub(M.entry(1n, c), M.shr(M.todo(c), M.c(13))), M.c(2)), M.c(2)), M.c(3), M.c(2))

# headers for compact value cells (dynamic and static)
def M.h.word_static() -> U32:
  1875

def M.h.word() -> U32:
  851

def M.h.u32_static() -> U32:
  1876

def M.h.u32() -> U32:
  852

def M.h.nat_static() -> U32:
  1877

def M.h.nat() -> U32:
  853

def M.h.con_data() -> U32:
  854

# Helper WASM function 5: free_cascade(c) -> () — frees c (whose rc just hit 0) and cascades
# locals: 0=c, 1=dr, 2=aq, 3=am, 4=fl, 5=dk
def Fn.dec.part(k: Nat, bit: U32) -> Cr.Cir.Stmt:
  M.when(M.ne(M.and(M.g(3n), M.c(bit)), M.c(0)), M.do([
    M.set(5n, M.f(k, M.g(2n))),
    M.when(M.not(M.flag(M.g(5n), F.static())), M.do([
      M.set(1n, M.sub(M.f(1n, M.g(5n)), M.c(1))),
      M.st(1n, M.g(5n), M.g(1n)),
      M.when(M.eq(M.g(1n), M.c(0)), M.do([
        M.st(1n, M.g(5n), M.g(4n)),
        M.set(4n, M.g(5n))]))]))]))

def Fn.free_cascade() -> Cr.Cir.Func:
  Cr.Cir.Func{1n, 6n,
    M.do([
      M.set(4n, M.g(0n)),
      M.while(M.ne(M.g(4n), M.c(0)), M.do([
        M.set(2n, M.g(4n)),
        M.set(4n, M.f(1n, M.g(2n))),
        M.set(3n, M.entry(1n, M.g(2n))),
        Fn.dec.part(2n, 1),
        Fn.dec.part(3n, 2),
        M.release(2n)]))]),
    [], []}

# Helper WASM function 0: dec(c) -> () — loop-free fast path (JIT-inlineable!)
# locals: 0=c, 1=dr
def Fn.dec() -> Cr.Cir.Func:
  Cr.Cir.Func{1n, 2n,
    M.when(M.ne(M.g(0n), M.c(0)),
      M.when(M.not(M.flag(M.g(0n), F.static())), M.do([
        M.set(1n, M.sub(M.f(1n, M.g(0n)), M.c(1))),
        M.st(1n, M.g(0n), M.g(1n)),
        M.when(M.eq(M.g(1n), M.c(0)),
          M.fn_call(FN.free_cascade(), [M.g(0n)], [], False{}))]))),
    [], []}

# Helper WASM function 1: release_all(l) -> ()
# locals: 0=l, 1=wa, 2=dx
def Fn.release_all() -> Cr.Cir.Func:
  Cr.Cir.Func{1n, 3n,
    M.while(M.ne(M.g(0n), M.c(0)), M.do([
      M.set(1n, M.g(0n)),
      M.set(0n, M.f(1n, M.g(1n))),
      M.set(2n, M.f(2n, M.g(1n))),
      M.dec(2n),
      M.release(1n)])),
    [], []}

# Helper WASM function 2: copy(src, cenv, clen) -> cell (0 on OOM)
# locals: 0=src, 1=cenv, 2=clen, 3=res, 4=cs, 5=csrc, 6=cd, 7=ck, 8=cnew, 9=cj, 10=croot, 11=cm, 12=t1, 13=t2
def Fn.copy.fv_part(k: Nat, bit: U32, shift: U32) -> Cr.Cir.Stmt:
  M.when(M.ne(M.and(M.entry(1n, M.g(8n)), M.c(bit)), M.c(0)), M.do([
    M.set(12n, M.fv(M.f(k, M.g(8n)))),
    M.set(13n, M.and(M.shr(M.entry(2n, M.g(8n)), M.c(shift)), M.c(3))),
    M.if(M.eq(M.g(12n), M.c(F.fv_max())),
      M.set(11n, M.c(F.fv_max())),
      M.when(M.gt(M.g(12n), M.g(13n)),
        M.when(M.gt(M.sub(M.g(12n), M.g(13n)), M.g(11n)),
          M.when(M.ne(M.g(11n), M.c(F.fv_max())),
            M.set(11n, M.sub(M.g(12n), M.g(13n)))))))]))

def Fn.copy.finish() -> Cr.Cir.Stmt:
  M.do([
    M.st(1n, M.g(8n), M.c(1)),
    M.set(11n, M.c(0)),
    Fn.copy.fv_part(2n, 1, 0),
    Fn.copy.fv_part(3n, 2, 2),
    M.set(12n, M.c(0)),
    M.when(M.or(M.eq(M.tag(M.g(8n)), M.c(T.tup())), M.eq(M.tag(M.g(8n)), M.c(T.con()))),
      M.set(12n, M.data.of(M.f(2n, M.g(8n)), M.f(3n, M.g(8n)), M.q(M.g(8n))))),
    M.when(M.eq(M.tag(M.g(8n)), M.c(T.con())),
      M.set(12n, M.or(M.g(12n), M.c(F.value())))),
    M.st(0n, M.g(8n), M.or(M.or(M.and(M.f(0n, M.g(8n)), M.c(255)), M.g(12n)), M.shl(M.g(11n), M.c(13))))])

def Fn.copy.part() -> Cr.Cir.Stmt:
  M.if(M.and(M.lt(M.fv(M.g(5n)), M.c(F.fv_max())), M.le(M.fv(M.g(5n)), M.g(9n))),
    M.inc(5n),
    M.if(M.eq(M.tag(M.g(5n)), M.c(T.var())),
      M.if(M.lt(M.f(2n, M.g(5n)), M.g(9n)),
        M.inc(5n),
        M.do([
          M.set(12n, M.sub(M.f(2n, M.g(5n)), M.g(9n))),
          M.if(M.lt(M.g(12n), M.g(2n)), M.do([
            M.set(13n, M.g(1n)),
            M.nth_in(12n, 13n),
            M.set(13n, M.f(2n, M.g(13n))),
            M.inc(13n)]),
            M.poison(13n)),
          M.put(8n, 7n, M.g(13n))])),
      M.do([
        Cr.Cir.Stmt.make{13n,
          M.or(M.or(M.and(M.f(0n, M.g(5n)), M.c(255)), M.c(F.build())), M.shl(M.entry(1n, M.g(5n)), M.c(13))),
          M.g(4n), M.f(2n, M.g(5n)), M.f(3n, M.g(5n))},
        M.put(8n, 7n, M.g(13n)),
        M.set(4n, M.g(13n)),
        M.set(6n, M.g(9n))])))

# Helper WASM function 6: copy_slow(src, cenv, clen) -> cell (0 on OOM)
# locals: 0=src, 1=cenv, 2=clen, 3=res, 4=cs, 5=csrc, 6=cd, 7=ck, 8=cnew, 9=cj, 10=croot, 11=cm, 12=t1, 13=t2
def Fn.copy_slow() -> Cr.Cir.Func:
  Cr.Cir.Func{3n, 14n,
    M.if(M.eq(M.tag(M.g(0n)), M.c(T.var())), M.do([
      M.set(12n, M.f(2n, M.g(0n))),
      M.if(M.lt(M.g(12n), M.g(2n)), M.do([
        M.set(13n, M.g(1n)),
        M.nth_in(12n, 13n),
        M.set(3n, M.f(2n, M.g(13n))),
        M.inc(3n)]),
        M.poison(3n))]),
    M.do([
      Cr.Cir.Stmt.make{10n, M.c(U32.or(U32.or(T.prj(), F.build()), 8192)), M.c(0), M.g(0n), M.c(0)},
      M.set(4n, M.g(10n)),
      M.set(6n, M.c(0)),
      M.while(M.ne(M.g(4n), M.c(0)), M.do([
        M.set(8n, M.g(4n)),
        M.if(M.eq(M.todo(M.g(8n)), M.c(0)), M.do([
          M.set(4n, M.f(1n, M.g(8n))),
          Fn.copy.finish(),
          M.when(M.ne(M.g(4n), M.c(0)),
            M.set(6n, M.sub(M.g(6n), M.bump(M.g(4n), M.todo.last(M.g(4n))))))]),
        M.do([
          M.set(7n, M.todo.first(M.g(8n))),
          M.st(0n, M.g(8n), M.sub(M.f(0n, M.g(8n)), M.todo.bit(M.g(7n)))),
          M.set(5n, M.get(M.g(8n), M.g(7n))),
          M.set(9n, M.add(M.g(6n), M.bump(M.g(8n), M.g(7n)))),
          Fn.copy.part()]))])),
      M.set(3n, M.f(2n, M.g(10n))),
      M.release(10n)])),
    [M.g(3n)], [0]}

# Helper WASM function 2: copy(src, cenv, clen) -> cell (0 on OOM) — loop-free fast path
# locals: 0=src, 1=cenv, 2=clen, 3=res
def Fn.copy() -> Cr.Cir.Func:
  Cr.Cir.Func{3n, 4n,
    M.if(M.eq(M.fv(M.g(0n)), M.c(0)), M.do([
      M.inc(0n),
      M.set(3n, M.g(0n))]),
    M.if(M.and(M.eq(M.tag(M.g(0n)), M.c(T.var())), M.and(M.eq(M.f(2n, M.g(0n)), M.c(0)), M.ne(M.g(2n), M.c(0)))), M.do([
      M.set(3n, M.f(2n, M.g(1n))),
      M.inc(3n)]),
      M.fn_call(FN.copy_slow(), [M.g(0n), M.g(1n), M.g(2n)], [3n], True{}))),
    [M.g(3n)], [0]}

# Helper WASM function 3: unpack_pair(src) -> (ok, wb, ra, rb)
# ok: 0 = OOM, 1 = not a pair, 2 = unpacked
# locals: 0=src, 1=ok, 2=wb, 3=ra, 4=rb, 5=t3, 6=t4
def Fn.unpack_pair() -> Cr.Cir.Func:
  +fail = M.set(1n, M.c(1))
  Cr.Cir.Func{1n, 7n,
    M.switch(M.sub(M.tag(M.g(0n)), M.c(10)), [
      # 10: T.tup
      M.do([
        M.set(2n, M.q(M.g(0n))),
        M.set(3n, M.f(2n, M.g(0n))),
        M.inc(3n),
        M.set(4n, M.f(3n, M.g(0n))),
        M.inc(4n),
        M.set(1n, M.c(2))]),
      fail, fail, fail, fail, fail, fail, fail, fail,
      # 19: T.word
      M.do([
        M.set(2n, M.c(1)),
        M.set(5n, M.f(2n, M.g(0n))),
        M.set(6n, M.f(3n, M.g(0n))),
        M.if(M.eq(M.g(5n), M.c(0)), M.do([
          M.set(3n, M.c(I.lab(N.wnil()))),
          M.set(4n, M.c(I.lab(N.unit())))]),
        M.do([
          M.set(3n, M.c(I.lab(N.wcon()))),
          M.set(5n, M.sub(M.g(5n), M.c(1))),
          M.if(M.eq(M.g(5n), M.c(0)), M.set(4n, M.c(I.wnil())),
            M.if(M.eq(M.g(5n), M.c(8)), M.set(4n, M.add(M.c(I.cache()), M.shr(M.g(6n), M.c(1)))),
              M.make(4n, M.c(M.h.word()), M.g(5n), M.shr(M.g(6n), M.c(1))))),
          M.make(5n, M.c(842), M.g(4n), M.c(I.lab(N.unit()))),
          M.make(4n, M.c(842), M.pick(M.and(M.g(6n), M.c(1)), M.c(I.true()), M.c(I.false())), M.g(5n))])),
        M.set(1n, M.c(2))]),
      # 20: T.u32
      M.do([
        M.set(2n, M.c(1)),
        M.set(3n, M.c(I.lab(N.u32()))),
        M.make(5n, M.c(M.h.word()), M.c(32), M.f(2n, M.g(0n))),
        M.make(4n, M.c(842), M.g(5n), M.c(I.lab(N.unit()))),
        M.set(1n, M.c(2))]),
      # 21: T.nat
      M.do([
        M.set(2n, M.c(1)),
        M.set(5n, M.f(2n, M.g(0n))),
        M.if(M.eq(M.g(5n), M.c(0)), M.do([
          M.set(3n, M.c(I.lab(N.zero()))),
          M.set(4n, M.c(I.lab(N.unit())))]),
        M.do([
          M.set(3n, M.c(I.lab(N.succ()))),
          M.set(5n, M.sub(M.g(5n), M.c(1))),
          M.if(M.eq(M.g(5n), M.c(0)), M.set(6n, M.c(I.zero())),
            M.make(6n, M.c(M.h.nat()), M.g(5n), M.c(0))),
          M.make(4n, M.c(842), M.g(6n), M.c(I.lab(N.unit())))])),
        M.set(1n, M.c(2))]),
      # 22: T.con
      M.do([
        M.set(2n, M.c(1)),
        M.set(3n, M.c(I.lab(N.con()))),
        M.set(5n, M.f(2n, M.g(0n))),
        M.inc(5n),
        M.set(6n, M.f(3n, M.g(0n))),
        M.inc(6n),
        M.make(4n, M.or(M.or(M.header(T.tup(), M.c(1), M.c(F.value())), M.and(M.f(0n, M.g(6n)), M.c(F.data()))),
          M.shl(M.fv(M.g(6n)), M.c(13))), M.g(6n), M.c(I.lab(N.unit()))),
        M.set(6n, M.g(4n)),
        M.make(4n, M.or(M.or(M.header(T.tup(), M.c(1), M.c(F.value())), M.data.of(M.g(5n), M.g(6n), M.c(1))),
          M.shl(M.max(M.fv(M.g(5n)), M.fv(M.g(6n))), M.c(13))), M.g(5n), M.g(6n)),
        M.set(1n, M.c(2))])],
      fail),
    [M.g(1n), M.g(2n), M.g(3n), M.g(4n)], [0, 0, 0, 0]}

# a λ, a λ-match or Efq: a node of a case tree, which takes an argument, by its tag t
def M.takes(+t: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.or(M.or(M.eq(t, M.c(T.lam())), M.eq(t, M.c(T.prj()))), M.or(M.eq(t, M.c(T.mat())), M.eq(t, M.c(T.efq()))))

# the quantity of a pair's first field, the pair's r used at q
def M.fld(+r: Cr.Cir.Expr, q: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.pick(M.eq(r, M.c(1)), q, r)

# Helper WASM function 4: walk(wt, wargs) -> (wres, wt, wargs, wenv, wn)
# wres: 0 = OOM, 1 = leaf, 2 = partial, 3 = stuck
# locals: 0=wt, 1=wargs, 2=wenv, 3=wn, 4=wres, 5=wa, 6=wx, 7=wq, 8=wok, 9=wb, 10=wh,
#         11=t1, 12=t2, 13=t3, 14=t4, 15=t5, 16=t6
def Fn.walk.lam() -> Cr.Cir.Stmt:
  M.if(M.eq(M.g(1n), M.c(0)), M.set(4n, M.c(2)), M.do([
    M.set(5n, M.g(1n)),
    M.set(7n, M.q(M.g(5n))),
    M.set(6n, M.f(2n, M.g(5n))),
    M.set(8n, M.eq(M.ne(M.q(M.g(0n)), M.c(0)), M.ne(M.g(7n), M.c(0)))),
    M.when(M.and(M.g(8n), M.eq(M.q(M.g(0n)), M.c(2))),
      M.set(8n, M.flag(M.g(6n), F.data()))),
    M.if(M.g(8n), M.do([
      M.set(1n, M.f(1n, M.g(5n))),
      M.st(1n, M.g(5n), M.g(2n)),
      M.set(2n, M.g(5n)),
      M.set(3n, M.add(M.g(3n), M.c(1))),
      M.set(0n, M.f(2n, M.g(0n)))]),
      M.set(4n, M.c(3)))]))

# fused T.con match: handles simple Con{h, t}, nested Con{h, Con{...}} (Book.read.go),
# and head-matched Con{Pat, t} (Book.read.byte, Cir.bytes.go) without allocating Tup(h, (t, ()))
def Fn.walk.prj.con() -> Cr.Cir.Stmt:
  M.do([
    M.set(11n, M.f(2n, M.g(0n))),
    M.while(M.and(M.eq(M.tag(M.g(11n)), M.c(T.mat())), M.ne(M.f(2n, M.g(11n)), M.c(N.con()))),
      M.set(11n, M.f(3n, M.f(3n, M.g(11n))))),
    M.when(M.and(M.eq(M.tag(M.g(11n)), M.c(T.mat())), M.eq(M.f(2n, M.g(11n)), M.c(N.con()))), M.do([
      M.set(12n, M.f(2n, M.f(3n, M.g(11n)))),
      M.when(M.eq(M.tag(M.g(12n)), M.c(T.prj())), M.do([
        M.set(13n, M.f(2n, M.g(12n))),
        M.set(11n, M.f(2n, M.g(6n))),
        M.set(12n, M.f(3n, M.g(6n))),
        M.when(M.and(M.eq(M.tag(M.g(13n)), M.c(T.lam())),
          M.and(M.ne(M.q(M.g(13n)), M.c(0)),
            M.or(M.ne(M.q(M.g(13n)), M.c(2)), M.flag(M.g(11n), F.data())))), M.do([
          M.set(14n, M.f(2n, M.g(13n))),
          M.when(M.eq(M.tag(M.g(14n)), M.c(T.prj())), M.do([
            M.set(14n, M.f(2n, M.g(14n))),
            M.when(M.and(M.eq(M.tag(M.g(14n)), M.c(T.lam())),
              M.and(M.ne(M.q(M.g(14n)), M.c(0)),
                M.or(M.ne(M.q(M.g(14n)), M.c(2)), M.flag(M.g(12n), F.data())))),
              M.when(M.and(M.eq(M.tag(M.f(2n, M.g(14n))), M.c(T.mat())), M.eq(M.f(2n, M.f(2n, M.g(14n))), M.c(N.unit()))), M.do([
                # Case 1: Con{h, t} -> bind both h and t directly
                M.inc(11n),
                M.inc(12n),
                M.set(1n, M.f(1n, M.g(5n))),
                M.st(1n, M.g(5n), M.g(2n)),
                M.st(2n, M.g(5n), M.g(11n)),
                Cr.Cir.Stmt.make{10n, M.f(0n, M.g(5n)), M.g(5n), M.g(12n), M.c(0)},
                M.set(2n, M.g(10n)),
                M.set(3n, M.add(M.g(3n), M.c(2))),
                M.set(0n, M.f(2n, M.f(3n, M.f(2n, M.g(14n))))),
                M.dec(6n),
                M.set(16n, M.c(1))]))),
            M.when(M.eq(M.g(16n), M.c(0)), M.do([
              # Case 2: Con{h, Pat} (e.g. Book.read.go Con{tag, Con{b, rest}}) -> bind h, push t and ()
              M.inc(11n),
              M.inc(12n),
              M.set(15n, M.f(0n, M.g(5n))),
              Cr.Cir.Stmt.make{10n, M.g(15n), M.f(1n, M.g(5n)), M.c(I.lab(N.unit())), M.c(0)},
              Cr.Cir.Stmt.make{10n, M.g(15n), M.g(10n), M.g(12n), M.c(0)},
              M.set(1n, M.g(10n)),
              M.st(1n, M.g(5n), M.g(2n)),
              M.st(2n, M.g(5n), M.g(11n)),
              M.set(2n, M.g(5n)),
              M.set(3n, M.add(M.g(3n), M.c(1))),
              M.set(0n, M.g(14n)),
              M.dec(6n),
              M.set(16n, M.c(1))]))]))])),
        M.when(M.eq(M.g(16n), M.c(0)), M.do([
          # Case 3: Con{Pat, t} (e.g. Book.read.byte, Cir.bytes.go) -> skip .Con & outer Tup(h, (t, ()))
          M.inc(11n),
          M.inc(12n),
          M.make(14n, M.or(M.or(M.header(T.tup(), M.c(1), M.c(F.value())), M.and(M.f(0n, M.g(12n)), M.c(F.data()))),
            M.shl(M.fv(M.g(12n)), M.c(13))), M.g(12n), M.c(I.lab(N.unit()))),
          Cr.Cir.Stmt.make{10n, M.f(0n, M.g(5n)), M.g(5n), M.g(11n), M.c(0)},
          M.st(2n, M.g(5n), M.g(14n)),
          M.set(1n, M.g(10n)),
          M.set(0n, M.g(13n)),
          M.dec(6n),
          M.set(16n, M.c(1))]))]))]))])

# fused T.nat match: peels any chain of Succs + optional Zero + trailing Mat ()s
def Fn.walk.prj.nat() -> Cr.Cir.Stmt:
  M.do([
    M.set(13n, M.f(2n, M.g(6n))),
    M.set(11n, M.g(0n)),
    M.set(14n, M.c(0)),
    M.set(15n, M.c(1)),
    M.while(M.eq(M.g(15n), M.c(1)),
      M.if(M.ne(M.tag(M.g(11n)), M.c(T.prj())),
        M.set(15n, M.c(0)),
      M.if(M.eq(M.g(13n), M.c(0)), M.do([
        M.set(12n, M.f(2n, M.g(11n))),
        M.while(M.and(M.eq(M.tag(M.g(12n)), M.c(T.mat())), M.ne(M.f(2n, M.g(12n)), M.c(N.zero()))),
          M.set(12n, M.f(3n, M.f(3n, M.g(12n))))),
        M.if(M.and(M.eq(M.tag(M.g(12n)), M.c(T.mat())), M.eq(M.f(2n, M.g(12n)), M.c(N.zero()))), M.do([
          M.set(11n, M.f(2n, M.f(3n, M.g(12n)))),
          M.set(14n, M.add(M.g(14n), M.c(1))),
          M.set(15n, M.c(2))]),
          M.set(15n, M.c(3)))]),
      M.do([
        M.set(12n, M.f(2n, M.g(11n))),
        M.while(M.and(M.eq(M.tag(M.g(12n)), M.c(T.mat())), M.ne(M.f(2n, M.g(12n)), M.c(N.succ()))),
          M.set(12n, M.f(3n, M.f(3n, M.g(12n))))),
        M.if(M.and(M.eq(M.tag(M.g(12n)), M.c(T.mat())), M.eq(M.f(2n, M.g(12n)), M.c(N.succ()))), M.do([
          M.set(12n, M.f(2n, M.f(3n, M.g(12n)))),
          M.if(M.eq(M.tag(M.g(12n)), M.c(T.prj())), M.do([
            M.set(11n, M.f(2n, M.g(12n))),
            M.set(13n, M.sub(M.g(13n), M.c(1))),
            M.set(14n, M.add(M.g(14n), M.c(1)))]),
            M.set(15n, M.c(3)))]),
          M.set(15n, M.c(3)))])))),
    M.if(M.eq(M.g(15n), M.c(2)), M.do([
      M.while(M.and(M.ne(M.g(14n), M.c(0)), M.and(M.eq(M.tag(M.g(11n)), M.c(T.mat())), M.eq(M.f(2n, M.g(11n)), M.c(N.unit())))), M.do([
        M.set(11n, M.f(2n, M.f(3n, M.g(11n)))),
        M.set(14n, M.sub(M.g(14n), M.c(1)))])),
      M.when(M.eq(M.g(14n), M.c(0)), M.do([
        M.set(1n, M.f(1n, M.g(5n))),
        M.dec(6n),
        M.release(5n),
        M.set(0n, M.g(11n)),
        M.set(16n, M.c(1))]))]),
    M.when(M.and(M.eq(M.g(15n), M.c(0)), M.and(M.ne(M.g(14n), M.c(0)), M.and(M.eq(M.tag(M.g(11n)), M.c(T.lam())), M.ne(M.q(M.g(11n)), M.c(0))))), M.do([
      M.set(12n, M.f(2n, M.g(11n))),
      M.while(M.and(M.ne(M.g(14n), M.c(0)), M.and(M.eq(M.tag(M.g(12n)), M.c(T.mat())), M.eq(M.f(2n, M.g(12n)), M.c(N.unit())))), M.do([
        M.set(12n, M.f(2n, M.f(3n, M.g(12n)))),
        M.set(14n, M.sub(M.g(14n), M.c(1)))])),
      M.when(M.eq(M.g(14n), M.c(0)), M.do([
        M.if(M.eq(M.g(13n), M.c(0)), M.set(11n, M.c(I.zero())),
          M.make(11n, M.c(M.h.nat()), M.g(13n), M.c(0))),
        M.set(1n, M.f(1n, M.g(5n))),
        M.st(1n, M.g(5n), M.g(2n)),
        M.st(2n, M.g(5n), M.g(11n)),
        M.set(2n, M.g(5n)),
        M.set(3n, M.add(M.g(3n), M.c(1))),
        M.set(0n, M.g(12n)),
        M.dec(6n),
        M.set(16n, M.c(1))]))])))])

# fused T.word match: WNil -> Mat () or WCon -> Prj -> Lam -> Prj -> Lam -> Mat ()
def Fn.walk.prj.word() -> Cr.Cir.Stmt:
  M.do([
    M.set(13n, M.f(2n, M.g(6n))),
    M.if(M.eq(M.g(13n), M.c(0)), M.do([
      M.set(11n, M.f(2n, M.g(0n))),
      M.while(M.and(M.eq(M.tag(M.g(11n)), M.c(T.mat())), M.ne(M.f(2n, M.g(11n)), M.c(N.wnil()))),
        M.set(11n, M.f(3n, M.f(3n, M.g(11n))))),
      M.when(M.and(M.eq(M.tag(M.g(11n)), M.c(T.mat())), M.eq(M.f(2n, M.g(11n)), M.c(N.wnil()))), M.do([
        M.set(12n, M.f(2n, M.f(3n, M.g(11n)))),
        M.when(M.and(M.eq(M.tag(M.g(12n)), M.c(T.mat())), M.eq(M.f(2n, M.g(12n)), M.c(N.unit()))), M.do([
          M.set(1n, M.f(1n, M.g(5n))),
          M.dec(6n),
          M.release(5n),
          M.set(0n, M.f(2n, M.f(3n, M.g(12n)))),
          M.set(16n, M.c(1))]))]))]),
    M.do([
      M.set(11n, M.f(2n, M.g(0n))),
      M.while(M.and(M.eq(M.tag(M.g(11n)), M.c(T.mat())), M.ne(M.f(2n, M.g(11n)), M.c(N.wcon()))),
        M.set(11n, M.f(3n, M.f(3n, M.g(11n))))),
      M.when(M.and(M.eq(M.tag(M.g(11n)), M.c(T.mat())), M.eq(M.f(2n, M.g(11n)), M.c(N.wcon()))), M.do([
        M.set(12n, M.f(2n, M.f(3n, M.g(11n)))),
        M.when(M.eq(M.tag(M.g(12n)), M.c(T.prj())), M.do([
          M.set(11n, M.f(2n, M.g(12n))),
          M.when(M.and(M.eq(M.tag(M.g(11n)), M.c(T.lam())), M.ne(M.q(M.g(11n)), M.c(0))), M.do([
            M.set(14n, M.f(2n, M.g(11n))),
            M.when(M.eq(M.tag(M.g(14n)), M.c(T.prj())), M.do([
              M.set(14n, M.f(2n, M.g(14n))),
              M.when(M.and(M.eq(M.tag(M.g(14n)), M.c(T.lam())), M.ne(M.q(M.g(14n)), M.c(0))), M.do([
                M.set(15n, M.f(2n, M.g(14n))),
                M.when(M.and(M.eq(M.tag(M.g(15n)), M.c(T.mat())), M.eq(M.f(2n, M.g(15n)), M.c(N.unit()))), M.do([
                  M.set(14n, M.f(3n, M.g(6n))),
                  M.set(12n, M.pick(M.and(M.g(14n), M.c(1)), M.c(I.true()), M.c(I.false()))),
                  M.set(13n, M.sub(M.g(13n), M.c(1))),
                  M.if(M.eq(M.g(13n), M.c(0)), M.set(11n, M.c(I.wnil())),
                    M.if(M.eq(M.g(13n), M.c(8)), M.set(11n, M.add(M.c(I.cache()), M.shr(M.g(14n), M.c(1)))),
                      M.make(11n, M.c(M.h.word()), M.g(13n), M.shr(M.g(14n), M.c(1))))),
                  M.set(1n, M.f(1n, M.g(5n))),
                  M.st(1n, M.g(5n), M.g(2n)),
                  M.st(2n, M.g(5n), M.g(12n)),
                  Cr.Cir.Stmt.make{10n, M.f(0n, M.g(5n)), M.g(5n), M.g(11n), M.c(0)},
                  M.set(2n, M.g(10n)),
                  M.set(3n, M.add(M.g(3n), M.c(2))),
                  M.set(0n, M.f(2n, M.f(3n, M.g(15n)))),
                  M.dec(6n),
                  M.set(16n, M.c(1))]))]))]))]))]))]))]))])

def Fn.walk.prj() -> Cr.Cir.Stmt:
  M.if(M.eq(M.g(1n), M.c(0)), M.set(4n, M.c(2)), M.do([
    M.set(5n, M.g(1n)),
    M.set(7n, M.q(M.g(5n))),
    M.set(6n, M.f(2n, M.g(5n))),
    M.if(M.ne(M.g(7n), M.c(0)), M.do([
      M.set(15n, M.tag(M.g(6n))),
      M.set(16n, M.c(0)),
      M.if(M.eq(M.g(15n), M.c(T.con())), Fn.walk.prj.con(),
        M.if(M.eq(M.g(15n), M.c(T.nat())), Fn.walk.prj.nat(),
          M.when(M.eq(M.g(15n), M.c(T.word())), Fn.walk.prj.word()))),
      M.when(M.eq(M.g(16n), M.c(0)), M.do([
        M.fn_call(FN.unpack_pair(), [M.g(6n)], [8n, 9n, 11n, 12n], True{}),
        M.if(M.eq(M.g(8n), M.c(2)), M.do([
          Cr.Cir.Stmt.make{10n,
            M.header(K.arg(), M.fld(M.g(9n), M.g(7n)),
              M.and(M.and(M.f(0n, M.g(5n)), M.c(F.known())), M.sub(M.c(0), M.ne(M.g(9n), M.c(0))))),
            M.g(5n), M.g(11n), M.c(0)},
          M.st(2n, M.g(5n), M.g(12n)),
          M.set(1n, M.g(10n)),
          M.set(0n, M.f(2n, M.g(0n))),
          M.dec(6n)]),
          M.set(4n, M.c(3)))]))]),
      M.set(4n, M.c(3)))]))

def Fn.walk.mat() -> Cr.Cir.Stmt:
  M.if(M.eq(M.g(1n), M.c(0)), M.set(4n, M.c(2)), M.do([
    M.set(5n, M.g(1n)),
    M.set(7n, M.q(M.g(5n))),
    M.set(6n, M.f(2n, M.g(5n))),
    M.if(M.and(M.ne(M.g(7n), M.c(0)), M.eq(M.tag(M.g(6n)), M.c(T.lab()))),
      M.if(M.eq(M.f(2n, M.g(6n)), M.f(2n, M.g(0n))), M.do([
        M.set(1n, M.f(1n, M.g(5n))),
        M.dec(6n),
        M.release(5n),
        M.set(0n, M.f(2n, M.f(3n, M.g(0n))))]),
        M.set(0n, M.f(3n, M.f(3n, M.g(0n))))),
      M.set(4n, M.c(3)))]))

def Fn.walk.app() -> Cr.Cir.Stmt:
  M.do([
    M.set(6n, M.f(3n, M.g(0n))),
    M.if(M.ne(M.tag(M.g(6n)), M.c(T.var())), M.set(4n, M.c(1)), M.do([
      M.set(10n, M.f(2n, M.g(0n))),
      M.while(M.eq(M.tag(M.g(10n)), M.c(T.app())), M.set(10n, M.f(2n, M.g(10n)))),
      M.set(8n, M.takes(M.tag(M.g(10n)))),
      M.if(M.not(M.g(8n)), M.set(4n, M.c(1)), M.do([
        M.set(11n, M.f(2n, M.g(6n))),
        M.if(M.lt(M.g(11n), M.g(3n)), M.do([
          M.set(12n, M.g(2n)),
          M.nth_in(11n, 12n),
          M.set(6n, M.f(2n, M.g(12n))),
          M.inc(6n),
          Cr.Cir.Stmt.make{5n, M.header(K.arg(), M.q(M.g(0n)), M.and(M.f(0n, M.g(12n)), M.c(F.known()))),
            M.g(1n), M.g(6n), M.c(0)}]),
        M.do([
          M.poison(6n),
          Cr.Cir.Stmt.make{5n, M.header(K.arg(), M.q(M.g(0n)), M.c(0)), M.g(1n), M.g(6n), M.c(0)}])),
        M.set(1n, M.g(5n)),
        M.set(0n, M.f(2n, M.g(0n)))]))]))])

def Fn.walk() -> Cr.Cir.Func:
  +leaf = M.set(4n, M.c(1))
  Cr.Cir.Func{2n, 17n,
    M.do([
      M.set(2n, M.c(0)),
      M.set(3n, M.c(0)),
      M.set(4n, M.c(0)),
      M.while(M.eq(M.g(4n), M.c(0)),
        M.switch(M.sub(M.tag(M.g(0n)), M.c(7)), [
          # 7: T.lam
          Fn.walk.lam(),
          # 8: T.app
          Fn.walk.app(),
          leaf, leaf,
          # 11: T.prj
          Fn.walk.prj(),
          leaf, leaf,
          # 14: T.mat
          Fn.walk.mat(),
          # 15: T.efq
          M.set(4n, M.pick(M.eq(M.g(1n), M.c(0)), M.c(2), M.c(3)))],
          leaf))]),
    [M.g(4n), M.g(0n), M.g(1n), M.g(2n), M.g(3n)], [0, 0, 0, 0, 0]}

# default empty codegen dispatcher (always returns status=4 bailout)
def Fn.cg_dispatch.empty() -> Cr.Cir.Func:
  Cr.Cir.Func{5n, 7n, M.set(5n, M.c(4)), [M.g(5n), M.g(6n)], [0, 0]}

# A tail-modulo-cons chain is a list of Con cells from root, whose last cell
# (the hole) has a placeholder tail. Each cell's DATA flag is that of the list
# that it heads: the cells down to bad (0 for none) are not DATA, the others
# are DATA.

# the walk from the first cell after bad (root if bad is 0) down to the cell to,
# that clears the DATA flag of each cell (register 0 is the cell)
def M.chain.clear(+bad: Cr.Cir.Expr, +root: Cr.Cir.Expr, +to: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  M.do([
    M.set(3n, M.pick(M.eq(bad, M.c(0)), root, M.f(3n, bad))),
    M.while(M.ne(M.g(3n), M.c(0)), M.do([
      M.st(0n, M.g(3n), M.and(M.f(0n, M.g(3n)), M.c(U32.sub(4294967295, F.data())))),
      M.if(M.eq(M.g(3n), to), M.set(3n, M.c(0)), M.set(3n, M.f(3n, M.g(3n))))]))])

# clear(bad, root, to): a cell to, not DATA, joined the chain after bad
def Fn.clear() -> Cr.Cir.Func:
  Cr.Cir.Func{3n, 4n, M.chain.clear(M.g(0n), M.g(1n), M.g(2n)), [], []}

# fill(hole, root, bad, v) -> root: v becomes the tail of the hole
def Fn.fill() -> Cr.Cir.Func:
  Cr.Cir.Func{4n, 4n,
    M.do([
      M.st(3n, M.g(0n), M.g(3n)),
      M.when(M.and(M.not(M.flag(M.g(3n), F.data())), M.ne(M.g(2n), M.g(0n))),
        M.chain.clear(M.g(2n), M.g(1n), M.g(0n)))]),
    [M.g(1n)], [0]}


# register r gets the copy of the term in register src, via WASM helper FN.copy
def M.copy(+r: Nat, +src: Nat) -> Cr.Cir.Stmt:
  M.fn_call(FN.copy(), [M.g(src), M.g(R.cenv()), M.g(R.clen())], [r], True{})

# the run goes on when c is not 0; else it ends with no result
def M.need(c: Cr.Cir.Expr, then: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  M.if(c, then, M.halt(2))

# the argument cell in register a is free; its term, which it owns, loses a pointer
def M.release.arg(+a: Nat) -> Cr.Cir.Stmt:
  M.do([
    M.set(R.dx(), M.f(2n, M.g(a))),
    M.dec(R.dx()),
    M.release(a)])

# all the argument cells of the list in register l are free, via FN.release_all
def M.release.all(+l: Nat) -> Cr.Cir.Stmt:
  M.fn_call(FN.release_all(), [M.g(l)], [], False{})

# a call (Eval.call) of the case tree in wt on the arguments in wargs
def M.call(partial: Cr.Cir.Stmt, done: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  M.do([
    M.fn_call(FN.walk(), [M.g(R.wt()), M.g(R.wargs())], [R.wres(), R.wt(), R.wargs(), R.wenv(), R.wn()], True{}),
    M.if(M.eq(M.g(R.wres()), M.c(1)), M.do([
      M.set(R.cenv(), M.g(R.wenv())),
      M.set(R.clen(), M.g(R.wn())),
      M.copy(R.n(), R.wt()),
      M.set(R.wh(), M.c(0)),
      M.while(M.ne(M.g(R.wargs()), M.c(0)), M.do([
        M.set(R.wa(), M.g(R.wargs())),
        M.set(R.wargs(), M.f(1n, M.g(R.wa()))),
        M.st(1n, M.g(R.wa()), M.g(R.wh())),
        M.set(R.wh(), M.g(R.wa()))])),
      M.while(M.ne(M.g(R.wh()), M.c(0)), M.do([
        M.set(R.wa(), M.g(R.wh())),
        M.set(R.wh(), M.f(1n, M.g(R.wa()))),
        M.push(M.header(K.app_val(), M.q(M.g(R.wa())), M.and(M.f(0n, M.g(R.wa())), M.c(F.known()))), M.f(2n, M.g(R.wa())),
          M.c(0)),
        M.release(R.wa())])),
      M.release.all(R.wenv()),
      done,
      M.set(R.focus(), M.g(R.n())),
      M.set(R.mode(), M.c(0))]),
    M.if(M.eq(M.g(R.wres()), M.c(2)), M.do([
      M.release.all(R.wargs()),
      M.release.all(R.wenv()),
      partial]),
      M.halt(2)))])

# the locals of a copy: the one term in register r, which the local takes
def M.one(+r: Nat) -> Cr.Cir.Stmt:
  M.do([
    Cr.Cir.Stmt.make{R.wa(), M.c(K.arg()), M.c(0), M.g(r), M.c(0)},
    M.set(R.cenv(), M.g(R.wa())),
    M.set(R.clen(), M.c(1))])

# native primitive IDs stored in field 3 of a T.ref cell (0 = none)

def P.u32_inc() -> U32:
  1

def P.u32_shl() -> U32:
  2

def P.u32_shr() -> U32:
  3

def P.u32_not() -> U32:
  4

def P.u32_is_zero() -> U32:
  5

def P.u32_from_nat() -> U32:
  6

def P.u32_to_nat() -> U32:
  7

def P.byte_from_u32() -> U32:
  8

def P.byte_to_u32() -> U32:
  9

def P.nat_double() -> U32:
  10

def P.bool_not() -> U32:
  11

def P.u32_add() -> U32:
  12

def P.u32_sub() -> U32:
  13

def P.u32_and() -> U32:
  14

def P.u32_or() -> U32:
  15

def P.u32_max() -> U32:
  16

def P.u32_shln() -> U32:
  17

def P.u32_shrn() -> U32:
  18

def P.u32_cmp() -> U32:
  19

def P.u32_is_eq() -> U32:
  20

def P.u32_is_ne() -> U32:
  21

def P.u32_is_lt() -> U32:
  22

def P.u32_is_le() -> U32:
  23

def P.u32_is_gt() -> U32:
  24

def P.u32_is_ge() -> U32:
  25

def P.byte_is_eq() -> U32:
  26

def P.nat_add() -> U32:
  27

def P.nat_sub() -> U32:
  28

def P.nat_is_eq() -> U32:
  29

def P.nat_is_lt() -> U32:
  30

def P.nat_is_ge() -> U32:
  31

def P.nat_max() -> U32:
  32

def P.word_to_nat() -> U32:
  33

def P.name_is_eq() -> U32:
  34

def P.bool_and() -> U32:
  35

def P.bool_or() -> U32:
  36

# the cell in register r is a pair at quantity 1
def M.pair(+r: Nat) -> Cr.Cir.Expr:
  M.eq(M.and(M.f(0n, M.g(r)), M.c(255)), M.c(U32.or(T.tup(), 64)))

# the cell c is the label of the name i
def M.is_lab(+c: Cr.Cir.Expr, i: U32) -> Cr.Cir.Expr:
  M.and(M.eq(M.tag(c), M.c(T.lab())), M.eq(M.f(2n, c), M.c(i)))

# the pair in register r ends a constructor's fields: its second is ()
def M.last(+r: Nat) -> Cr.Cir.Expr:
  M.is_lab(M.f(3n, M.g(r)), N.unit())

# the cell in register r is Bool True or False (sets dst = 1 for True, 0 for False, 2 for non-Bool)
def M.read_bool(+r: Nat, +dst: Nat) -> Cr.Cir.Stmt:
  M.if(M.eq(M.g(r), M.c(I.true())), M.set(dst, M.c(1)),
  M.if(M.eq(M.g(r), M.c(I.false())), M.set(dst, M.c(0)),
  M.if(M.pair(r),
    M.if(M.and(M.last(r), M.eq(M.tag(M.f(2n, M.g(r))), M.c(T.lab()))), M.do([
      M.set(dst, M.f(2n, M.f(2n, M.g(r)))),
      M.if(M.eq(M.g(dst), M.c(N.true())), M.set(dst, M.c(1)),
        M.if(M.eq(M.g(dst), M.c(N.false())), M.set(dst, M.c(0)), M.set(dst, M.c(2))))]),
      M.set(dst, M.c(2))),
    M.set(dst, M.c(2)))))

# fast native 1-arg primitive or 1st-arg partial application for Ref in x, arg in y
# sets R.wok() = 1 if handled (with focus/mode updated and x/y consumed)
def M.prim1() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.p(), M.and(M.f(3n, M.g(R.x())), M.c(255))),
    M.if(M.le(M.g(R.p()), M.c(11)), M.do([
      M.if(M.eq(M.tag(M.g(R.y())), M.c(T.u32())), M.do([
        M.set(R.t1(), M.f(2n, M.g(R.y()))),
        M.switch(M.sub(M.g(R.p()), M.c(1)), [
          # 1: u32_inc
          M.do([M.make(R.n(), M.c(M.h.u32()), M.add(M.g(R.t1()), M.c(1)), M.c(0)), M.set(R.wok(), M.c(1))]),
          # 2: u32_shl
          M.do([M.make(R.n(), M.c(M.h.u32()), M.shl(M.g(R.t1()), M.c(1)), M.c(0)), M.set(R.wok(), M.c(1))]),
          # 3: u32_shr
          M.do([M.make(R.n(), M.c(M.h.u32()), M.shr(M.g(R.t1()), M.c(1)), M.c(0)), M.set(R.wok(), M.c(1))]),
          # 4: u32_not
          M.do([M.make(R.n(), M.c(M.h.u32()), M.sub(M.c(4294967295), M.g(R.t1())), M.c(0)), M.set(R.wok(), M.c(1))]),
          # 5: u32_is_zero
          M.do([M.set(R.n(), M.pick(M.eq(M.g(R.t1()), M.c(0)), M.c(I.true()), M.c(I.false()))), M.set(R.wok(), M.c(1))]),
          # 6: u32_from_nat (not U32 arg)
          M.nop(),
          # 7: u32_to_nat
          M.do([
            M.if(M.eq(M.g(R.t1()), M.c(0)),
              M.set(R.n(), M.c(I.zero())),
              M.make(R.n(), M.c(M.h.nat()), M.g(R.t1()), M.c(0))),
            M.set(R.wok(), M.c(1))]),
          # 8: byte_from_u32
          M.do([M.set(R.n(), M.add(M.c(I.cache()), M.and(M.g(R.t1()), M.c(255)))), M.set(R.wok(), M.c(1))])],
          M.nop())]),
      M.if(M.eq(M.tag(M.g(R.y())), M.c(T.nat())), M.do([
        M.if(M.eq(M.g(R.p()), M.c(P.u32_from_nat())), M.do([
          M.make(R.n(), M.c(M.h.u32()), M.f(2n, M.g(R.y())), M.c(0)),
          M.set(R.wok(), M.c(1))]),
        M.when(M.and(M.eq(M.g(R.p()), M.c(P.nat_double())), M.lt(M.f(2n, M.g(R.y())), M.c(2147483648))), M.do([
          M.set(R.t1(), M.shl(M.f(2n, M.g(R.y())), M.c(1))),
          M.if(M.eq(M.g(R.t1()), M.c(0)), M.set(R.n(), M.c(I.zero())),
            M.make(R.n(), M.c(M.h.nat()), M.g(R.t1()), M.c(0))),
          M.set(R.wok(), M.c(1))])))]),
      M.if(M.and(M.eq(M.g(R.p()), M.c(P.byte_to_u32())), M.and(M.eq(M.tag(M.g(R.y())), M.c(T.word())), M.eq(M.f(2n, M.g(R.y())), M.c(8)))), M.do([
        M.make(R.n(), M.c(M.h.u32()), M.f(3n, M.g(R.y())), M.c(0)),
        M.set(R.wok(), M.c(1))]),
      M.when(M.eq(M.g(R.p()), M.c(P.bool_not())), M.do([
        M.read_bool(R.y(), R.t1()),
        M.when(M.lt(M.g(R.t1()), M.c(2)), M.do([
          M.set(R.n(), M.pick(M.g(R.t1()), M.c(I.false()), M.c(I.true()))),
          M.set(R.wok(), M.c(1))]))]))))),
      M.when(M.g(R.wok()), M.do([
        M.dec(R.y()),
        M.dec(R.x()),
        M.set(R.focus(), M.g(R.n())),
        M.set(R.mode(), M.c(1))]))]),
    M.do([
      M.set(R.t1(), M.tag(M.g(R.y()))),
      M.set(R.t2(), M.c(0)),
      M.if(M.le(M.g(R.p()), M.c(25)),
        M.set(R.t2(), M.eq(M.g(R.t1()), M.c(T.u32()))),
      M.if(M.eq(M.g(R.p()), M.c(P.byte_is_eq())),
        M.set(R.t2(), M.and(M.eq(M.g(R.t1()), M.c(T.word())), M.eq(M.f(2n, M.g(R.y())), M.c(8)))),
      M.if(M.le(M.g(R.p()), M.c(33)),
        M.set(R.t2(), M.eq(M.g(R.t1()), M.c(T.nat()))),
      M.if(M.eq(M.g(R.p()), M.c(P.name_is_eq())),
        M.set(R.t2(), M.or(M.eq(M.g(R.t1()), M.c(T.con())), M.eq(M.g(R.y()), M.c(I.nil())))),
        M.do([
          M.read_bool(R.y(), R.t3()),
          M.set(R.t2(), M.lt(M.g(R.t3()), M.c(2)))]))))),
      M.when(M.g(R.t2()), M.do([
        M.make(R.n(), M.or(M.header(T.app(), M.g(R.q()), M.c(F.value())),
          M.shl(M.max(M.fv(M.g(R.x())), M.fv(M.g(R.y()))), M.c(13))), M.g(R.x()), M.g(R.y())),
        M.set(R.focus(), M.g(R.n())),
        M.set(R.mode(), M.c(1)),
        M.set(R.wok(), M.c(1))]))]))])

# fast native 2-arg primitive for App(Ref p, z) in x, arg2 in y
# sets R.wok() = 1 if handled (with focus/mode updated and x/y consumed)
def M.prim2() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.p(), M.and(M.f(3n, M.f(2n, M.g(R.x()))), M.c(255))),
    M.set(R.z(), M.f(3n, M.g(R.x()))),
    M.if(M.and(M.eq(M.tag(M.g(R.z())), M.c(T.u32())), M.eq(M.tag(M.g(R.y())), M.c(T.u32()))), M.do([
      M.set(R.t1(), M.f(2n, M.g(R.z()))),
      M.set(R.t2(), M.f(2n, M.g(R.y()))),
      M.switch(M.sub(M.g(R.p()), M.c(12)), [
        # 12: u32_add
        M.do([M.make(R.n(), M.c(M.h.u32()), M.add(M.g(R.t1()), M.g(R.t2())), M.c(0)), M.set(R.wok(), M.c(1))]),
        # 13: u32_sub
        M.do([M.make(R.n(), M.c(M.h.u32()), M.sub(M.g(R.t1()), M.g(R.t2())), M.c(0)), M.set(R.wok(), M.c(1))]),
        # 14: u32_and
        M.do([M.make(R.n(), M.c(M.h.u32()), M.and(M.g(R.t1()), M.g(R.t2())), M.c(0)), M.set(R.wok(), M.c(1))]),
        # 15: u32_or
        M.do([M.make(R.n(), M.c(M.h.u32()), M.or(M.g(R.t1()), M.g(R.t2())), M.c(0)), M.set(R.wok(), M.c(1))]),
        # 16: u32_max
        M.do([M.make(R.n(), M.c(M.h.u32()), M.max(M.g(R.t1()), M.g(R.t2())), M.c(0)), M.set(R.wok(), M.c(1))]),
        # 17..18: shln, shrn (Nat 2nd arg)
        M.nop(), M.nop(),
        # 19: u32_cmp
        M.do([
          M.set(R.n(), M.pick(M.lt(M.g(R.t1()), M.g(R.t2())), M.c(I.lt()),
            M.pick(M.eq(M.g(R.t1()), M.g(R.t2())), M.c(I.eq()), M.c(I.gt())))),
          M.set(R.wok(), M.c(1))]),
        # 20: u32_is_eq
        M.do([M.set(R.n(), M.pick(M.eq(M.g(R.t1()), M.g(R.t2())), M.c(I.true()), M.c(I.false()))), M.set(R.wok(), M.c(1))]),
        # 21: u32_is_ne
        M.do([M.set(R.n(), M.pick(M.ne(M.g(R.t1()), M.g(R.t2())), M.c(I.true()), M.c(I.false()))), M.set(R.wok(), M.c(1))]),
        # 22: u32_is_lt
        M.do([M.set(R.n(), M.pick(M.lt(M.g(R.t1()), M.g(R.t2())), M.c(I.true()), M.c(I.false()))), M.set(R.wok(), M.c(1))]),
        # 23: u32_is_le
        M.do([M.set(R.n(), M.pick(M.le(M.g(R.t1()), M.g(R.t2())), M.c(I.true()), M.c(I.false()))), M.set(R.wok(), M.c(1))]),
        # 24: u32_is_gt
        M.do([M.set(R.n(), M.pick(M.gt(M.g(R.t1()), M.g(R.t2())), M.c(I.true()), M.c(I.false()))), M.set(R.wok(), M.c(1))]),
        # 25: u32_is_ge
        M.do([M.set(R.n(), M.pick(M.ge(M.g(R.t1()), M.g(R.t2())), M.c(I.true()), M.c(I.false()))), M.set(R.wok(), M.c(1))])],
        M.nop())]),
    M.if(M.and(M.eq(M.tag(M.g(R.z())), M.c(T.u32())), M.eq(M.tag(M.g(R.y())), M.c(T.nat()))), M.do([
      M.set(R.t1(), M.f(2n, M.g(R.z()))),
      M.set(R.t2(), M.f(2n, M.g(R.y()))),
      M.if(M.eq(M.g(R.p()), M.c(P.u32_shrn())), M.do([
        M.make(R.n(), M.c(M.h.u32()), M.pick(M.ge(M.g(R.t2()), M.c(32)), M.c(0), M.shr(M.g(R.t1()), M.g(R.t2()))), M.c(0)),
        M.set(R.wok(), M.c(1))]),
      M.when(M.eq(M.g(R.p()), M.c(P.u32_shln())), M.do([
        M.make(R.n(), M.c(M.h.u32()), M.pick(M.ge(M.g(R.t2()), M.c(32)), M.c(0), M.shl(M.g(R.t1()), M.g(R.t2()))), M.c(0)),
        M.set(R.wok(), M.c(1))])))]),
    M.if(M.and(M.eq(M.g(R.p()), M.c(P.word_to_nat())),
      M.and(M.eq(M.tag(M.g(R.z())), M.c(T.nat())),
        M.and(M.eq(M.tag(M.g(R.y())), M.c(T.word())), M.eq(M.f(2n, M.g(R.y())), M.f(2n, M.g(R.z())))))), M.do([
      M.set(R.t1(), M.f(3n, M.g(R.y()))),
      M.if(M.eq(M.g(R.t1()), M.c(0)), M.set(R.n(), M.c(I.zero())),
        M.make(R.n(), M.c(M.h.nat()), M.g(R.t1()), M.c(0))),
      M.set(R.wok(), M.c(1))]),
    M.if(M.eq(M.g(R.p()), M.c(P.name_is_eq())), M.do([
      M.set(R.t1(), M.g(R.z())),
      M.set(R.t2(), M.g(R.y())),
      M.set(R.t3(), M.c(1)),
      M.while(M.or(M.eq(M.g(R.t3()), M.c(1)), M.eq(M.g(R.t3()), M.c(4))),
        M.if(M.and(M.eq(M.tag(M.g(R.t1())), M.c(T.con())), M.eq(M.tag(M.g(R.t2())), M.c(T.con()))), M.do([
          M.set(R.k(), M.f(2n, M.g(R.t1()))),
          M.set(R.t4(), M.f(2n, M.g(R.t2()))),
          M.if(M.and(M.and(M.eq(M.tag(M.g(R.k())), M.c(T.word())), M.eq(M.f(2n, M.g(R.k())), M.c(8))),
            M.and(M.eq(M.tag(M.g(R.t4())), M.c(T.word())), M.eq(M.f(2n, M.g(R.t4())), M.c(8)))), M.do([
            M.when(M.ne(M.f(3n, M.g(R.k())), M.f(3n, M.g(R.t4()))),
              M.set(R.t3(), M.c(4))),
            M.set(R.t1(), M.f(3n, M.g(R.t1()))),
            M.set(R.t2(), M.f(3n, M.g(R.t2())))]),
            M.set(R.t3(), M.c(0)))]),
        M.if(M.and(M.eq(M.g(R.t1()), M.c(I.nil())), M.eq(M.g(R.t2()), M.c(I.nil()))),
          M.set(R.t3(), M.pick(M.eq(M.g(R.t3()), M.c(1)), M.c(3), M.c(2))),
        M.if(M.or(M.and(M.eq(M.g(R.t1()), M.c(I.nil())), M.eq(M.tag(M.g(R.t2())), M.c(T.con()))),
          M.and(M.eq(M.tag(M.g(R.t1())), M.c(T.con())), M.eq(M.g(R.t2()), M.c(I.nil())))),
          M.set(R.t3(), M.c(2)),
          M.set(R.t3(), M.c(0)))))),
      M.when(M.ge(M.g(R.t3()), M.c(2)), M.do([
        M.set(R.n(), M.pick(M.eq(M.g(R.t3()), M.c(3)), M.c(I.true()), M.c(I.false()))),
        M.set(R.wok(), M.c(1))]))]),
    M.if(M.and(M.eq(M.g(R.p()), M.c(P.byte_is_eq())),
      M.and(M.and(M.eq(M.tag(M.g(R.z())), M.c(T.word())), M.eq(M.f(2n, M.g(R.z())), M.c(8))),
        M.and(M.eq(M.tag(M.g(R.y())), M.c(T.word())), M.eq(M.f(2n, M.g(R.y())), M.c(8))))), M.do([
      M.set(R.n(), M.pick(M.eq(M.f(3n, M.g(R.z())), M.f(3n, M.g(R.y()))), M.c(I.true()), M.c(I.false()))),
      M.set(R.wok(), M.c(1))]),
    M.if(M.and(M.eq(M.tag(M.g(R.z())), M.c(T.nat())), M.eq(M.tag(M.g(R.y())), M.c(T.nat()))), M.do([
      M.set(R.t1(), M.f(2n, M.g(R.z()))),
      M.set(R.t2(), M.f(2n, M.g(R.y()))),
      M.switch(M.sub(M.g(R.p()), M.c(27)), [
        # 27: nat_add
        M.do([
          M.set(R.t3(), M.add(M.g(R.t1()), M.g(R.t2()))),
          M.when(M.ge(M.g(R.t3()), M.g(R.t1())), M.do([
            M.if(M.eq(M.g(R.t3()), M.c(0)), M.set(R.n(), M.c(I.zero())),
              M.make(R.n(), M.c(M.h.nat()), M.g(R.t3()), M.c(0))),
            M.set(R.wok(), M.c(1))]))]),
        # 28: nat_sub
        M.do([
          M.if(M.le(M.g(R.t1()), M.g(R.t2())), M.set(R.n(), M.c(I.zero())),
            M.make(R.n(), M.c(M.h.nat()), M.sub(M.g(R.t1()), M.g(R.t2())), M.c(0))),
          M.set(R.wok(), M.c(1))]),
        # 29: nat_is_eq
        M.do([M.set(R.n(), M.pick(M.eq(M.g(R.t1()), M.g(R.t2())), M.c(I.true()), M.c(I.false()))), M.set(R.wok(), M.c(1))]),
        # 30: nat_is_lt
        M.do([M.set(R.n(), M.pick(M.lt(M.g(R.t1()), M.g(R.t2())), M.c(I.true()), M.c(I.false()))), M.set(R.wok(), M.c(1))]),
        # 31: nat_is_ge
        M.do([M.set(R.n(), M.pick(M.ge(M.g(R.t1()), M.g(R.t2())), M.c(I.true()), M.c(I.false()))), M.set(R.wok(), M.c(1))]),
        # 32: nat_max
        M.do([
          M.set(R.t3(), M.max(M.g(R.t1()), M.g(R.t2()))),
          M.if(M.eq(M.g(R.t3()), M.c(0)), M.set(R.n(), M.c(I.zero())),
            M.make(R.n(), M.c(M.h.nat()), M.g(R.t3()), M.c(0))),
          M.set(R.wok(), M.c(1))])],
        M.nop())]),
    M.when(M.or(M.eq(M.g(R.p()), M.c(P.bool_and())), M.eq(M.g(R.p()), M.c(P.bool_or()))), M.do([
      M.read_bool(R.z(), R.t1()),
      M.read_bool(R.y(), R.t2()),
      M.when(M.and(M.lt(M.g(R.t1()), M.c(2)), M.lt(M.g(R.t2()), M.c(2))), M.do([
        M.set(R.t3(), M.pick(M.eq(M.g(R.p()), M.c(P.bool_and())), M.and(M.g(R.t1()), M.g(R.t2())), M.or(M.g(R.t1()), M.g(R.t2())))),
        M.set(R.n(), M.pick(M.g(R.t3()), M.c(I.true()), M.c(I.false()))),
        M.set(R.wok(), M.c(1))]))])))))))),
    M.when(M.g(R.wok()), M.do([
      M.dec(R.y()),
      M.dec(R.x()),
      M.set(R.focus(), M.g(R.n())),
      M.set(R.mode(), M.c(1))]))])

# App q f x (Eval.redex), with the quantity in q, f in x and x in y, both owned
def M.redex() -> Cr.Cir.Stmt:
  M.if(M.eq(M.tag(M.g(R.x())), M.c(T.lam())), M.do([
    M.set(R.wok(), M.eq(M.ne(M.q(M.g(R.x())), M.c(0)), M.ne(M.g(R.q()), M.c(0)))),
    M.when(M.and(M.g(R.wok()), M.eq(M.q(M.g(R.x())), M.c(2))),
      M.set(R.wok(), M.flag(M.g(R.y()), F.data()))),
    M.need(M.g(R.wok()), M.do([
      M.one(R.y()),
      M.set(R.z(), M.f(2n, M.g(R.x()))),
      M.copy(R.n(), R.z()),
      M.release.arg(R.wa()),
      M.dec(R.x()),
      M.set(R.focus(), M.g(R.n())),
      M.set(R.mode(), M.c(0))]))]),
  M.if(M.eq(M.tag(M.g(R.x())), M.c(T.prj())),
    M.need(M.ne(M.g(R.q()), M.c(0)), M.do([
      M.fn_call(FN.unpack_pair(), [M.g(R.y())], [R.wok(), R.p(), R.z(), R.k()], True{}),
      M.need(M.eq(M.g(R.wok()), M.c(2)), M.do([
        M.push(M.header(K.app_val(), M.g(R.q()), M.c(F.known())), M.g(R.k()), M.c(0)),
        M.push(M.header(K.app_val(), M.fld(M.g(R.p()), M.g(R.q())),
          M.and(M.c(F.known()), M.sub(M.c(0), M.ne(M.g(R.p()), M.c(0))))), M.g(R.z()), M.c(0)),
        M.set(R.n(), M.f(2n, M.g(R.x()))),
        M.inc(R.n()),
        M.dec(R.y()),
        M.dec(R.x()),
        M.set(R.focus(), M.g(R.n())),
        M.set(R.mode(), M.c(0))]))])),
  M.if(M.eq(M.tag(M.g(R.x())), M.c(T.mat())),
    M.need(M.and(M.ne(M.g(R.q()), M.c(0)), M.eq(M.tag(M.g(R.y())), M.c(T.lab()))),
      M.if(M.eq(M.f(2n, M.g(R.y())), M.f(2n, M.g(R.x()))), M.do([
        M.set(R.n(), M.f(2n, M.f(3n, M.g(R.x())))),
        M.inc(R.n()),
        M.dec(R.y()),
        M.dec(R.x()),
        M.set(R.focus(), M.g(R.n())),
        M.set(R.mode(), M.c(0))]),
      M.do([
        M.set(R.n(), M.f(3n, M.f(3n, M.g(R.x())))),
        M.inc(R.n()),
        M.push(M.header(K.app_val(), M.g(R.q()), M.c(F.known())), M.g(R.y()), M.c(0)),
        M.dec(R.x()),
        M.set(R.focus(), M.g(R.n())),
        M.set(R.mode(), M.c(0))]))),
  M.do([
    M.set(R.wok(), M.c(0)),
    M.when(M.ne(M.g(R.q()), M.c(0)),
      M.if(M.and(M.eq(M.tag(M.g(R.x())), M.c(T.ref())), M.ne(M.and(M.f(3n, M.g(R.x())), M.c(255)), M.c(0))),
        M.prim1(),
        M.when(M.and(M.eq(M.tag(M.g(R.x())), M.c(T.app())), M.ne(M.q(M.g(R.x())), M.c(0))),
          M.when(M.and(M.eq(M.tag(M.f(2n, M.g(R.x()))), M.c(T.ref())), M.ge(M.and(M.f(3n, M.f(2n, M.g(R.x()))), M.c(255)), M.c(12))),
            M.prim2())))),
    M.when(M.eq(M.g(R.wok()), M.c(0)), M.do([
      # check compiled Cir.Func dispatch (arity 1..4) before allocating K.arg cells
      M.set(R.cs(), M.g(R.y())),
      M.set(R.csrc(), M.c(0)),
      M.set(R.cnew(), M.c(0)),
      M.set(R.cj(), M.c(0)),
      M.set(R.cd(), M.c(1)),
      M.set(R.ck(), M.ne(M.g(R.q()), M.c(0))),
      M.set(R.wh(), M.g(R.x())),
      M.while(M.eq(M.tag(M.g(R.wh())), M.c(T.app())), M.do([
        M.set(R.cd(), M.add(M.g(R.cd()), M.c(1))),
        M.when(M.le(M.g(R.cd()), M.c(4)), M.do([
          M.set(R.cj(), M.g(R.cnew())),
          M.set(R.cnew(), M.g(R.csrc())),
          M.set(R.csrc(), M.g(R.cs())),
          M.set(R.cs(), M.f(3n, M.g(R.wh()))),
          M.set(R.ck(), M.or(M.shl(M.g(R.ck()), M.c(1)), M.ne(M.q(M.g(R.wh())), M.c(0))))])),
        M.set(R.wh(), M.f(2n, M.g(R.wh())))])),
      M.when(M.eq(M.tag(M.g(R.wh())), M.c(T.ref())), M.do([
        M.set(R.cm(), M.f(3n, M.g(R.wh()))),
        M.set(R.t1(), M.and(M.shr(M.g(R.cm()), M.c(8)), M.c(8191))),
        M.when(M.and(M.and(M.ne(M.g(R.t1()), M.c(0)), M.lt(M.depth(), M.c(Mach.depth.max()))),
          M.and(M.eq(M.g(R.cd()), M.and(M.shr(M.g(R.cm()), M.c(21)), M.c(7))),
            M.eq(M.g(R.ck()), M.and(M.shr(M.g(R.cm()), M.c(24)), M.c(63))))), M.do([
          M.inc(R.cs()),
          M.inc(R.csrc()),
          M.inc(R.cnew()),
          M.inc(R.cj()),
          M.set(R.wt(), M.f(2n, M.g(R.wh()))),
          M.dec(R.y()),
          M.dec(R.x()),
          M.fn_call(FN.cg_dispatch(), [M.g(R.t1()), M.g(R.cs()), M.g(R.csrc()), M.g(R.cnew()), M.g(R.cj())],
            [R.wok(), R.n()], True{}),
          M.switch(M.sub(M.g(R.wok()), M.c(1)), [
            # 1: VALUE
            M.do([M.set(R.focus(), M.g(R.n())), M.set(R.mode(), M.c(1))]),
            # 2: EVAL
            M.do([M.set(R.focus(), M.g(R.n())), M.set(R.mode(), M.c(0))]),
            # 3: STUCK
            M.halt(2),
            # 4: BAILOUT — rebuild wargs from owned cs..cj and run M.call
            M.do([
              M.set(R.wargs(), M.c(0)),
              M.when(M.ge(M.g(R.cd()), M.c(4)), M.do([
                M.set(R.t2(), M.and(M.shr(M.g(R.ck()), M.c(3)), M.c(1))),
                Cr.Cir.Stmt.make{R.wa(), M.header(K.arg(), M.g(R.t2()), M.and(M.c(F.known()), M.sub(M.c(0), M.g(R.t2())))),
                  M.g(R.wargs()), M.g(R.cj()), M.c(0)},
                M.set(R.wargs(), M.g(R.wa()))])),
              M.when(M.ge(M.g(R.cd()), M.c(3)), M.do([
                M.set(R.t2(), M.and(M.shr(M.g(R.ck()), M.c(2)), M.c(1))),
                Cr.Cir.Stmt.make{R.wa(), M.header(K.arg(), M.g(R.t2()), M.and(M.c(F.known()), M.sub(M.c(0), M.g(R.t2())))),
                  M.g(R.wargs()), M.g(R.cnew()), M.c(0)},
                M.set(R.wargs(), M.g(R.wa()))])),
              M.when(M.ge(M.g(R.cd()), M.c(2)), M.do([
                M.set(R.t2(), M.and(M.shr(M.g(R.ck()), M.c(1)), M.c(1))),
                Cr.Cir.Stmt.make{R.wa(), M.header(K.arg(), M.g(R.t2()), M.and(M.c(F.known()), M.sub(M.c(0), M.g(R.t2())))),
                  M.g(R.wargs()), M.g(R.csrc()), M.c(0)},
                M.set(R.wargs(), M.g(R.wa()))])),
              M.set(R.t2(), M.and(M.g(R.ck()), M.c(1))),
              Cr.Cir.Stmt.make{R.wa(), M.header(K.arg(), M.g(R.t2()), M.and(M.c(F.known()), M.sub(M.c(0), M.g(R.t2())))),
                M.g(R.wargs()), M.g(R.cs()), M.c(0)},
              M.set(R.wargs(), M.g(R.wa())),
              M.need(M.ne(M.g(R.wt()), M.c(0)), M.call(M.halt(2), M.nop()))])],
            M.halt(2))]))])),
      M.when(M.eq(M.g(R.wok()), M.c(0)), M.do([
        M.inc(R.y()),
        Cr.Cir.Stmt.make{R.wa(), M.header(K.arg(), M.g(R.q()), M.and(M.c(F.known()), M.sub(M.c(0), M.ne(M.g(R.q()), M.c(0))))),
          M.c(0), M.g(R.y()), M.c(0)},
        M.set(R.wargs(), M.g(R.wa())),
        M.set(R.wh(), M.g(R.x())),
        M.while(M.eq(M.tag(M.g(R.wh())), M.c(T.app())), M.do([
          M.set(R.t1(), M.f(3n, M.g(R.wh()))),
          M.inc(R.t1()),
          Cr.Cir.Stmt.make{R.wa(), M.header(K.arg(), M.q(M.g(R.wh())),
            M.and(M.c(F.known()), M.sub(M.c(0), M.ne(M.q(M.g(R.wh())), M.c(0))))), M.g(R.wargs()), M.g(R.t1()), M.c(0)},
          M.set(R.wargs(), M.g(R.wa())),
          M.set(R.wh(), M.f(2n, M.g(R.wh())))])),
        M.need(M.eq(M.tag(M.g(R.wh())), M.c(T.ref())), M.do([
          M.set(R.wt(), M.f(2n, M.g(R.wh()))),
          M.need(M.ne(M.g(R.wt()), M.c(0)),
            M.call(
              M.do([
                M.make(R.n(), M.or(M.header(T.app(), M.g(R.q()), M.c(F.value())),
                  M.shl(M.max(M.fv(M.g(R.x())), M.fv(M.g(R.y()))), M.c(13))), M.g(R.x()), M.g(R.y())),
                M.set(R.focus(), M.g(R.n())),
                M.set(R.mode(), M.c(1))]),
              M.do([M.dec(R.y()), M.dec(R.x())])))]))]))]))]))))

# the moves of the machine (the Lean machine's move), by the focus: in mode 0
# a term to evaluate, in mode 1 a value; a step of Eval, or a move that only
# finds the next step

# Ann x T: x, a step
def M.ev.ann() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.n(), M.f(2n, M.g(R.c()))),
    M.inc(R.n()),
    M.dec(R.c()),
    M.set(R.focus(), M.g(R.n()))])

# Ref k: the call of k on no arguments: a taking body is immediately a value;
# a closed non-taking static value returns directly in 1 step; else M.call on 0 args
def M.ev.ref() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.wt(), M.f(2n, M.g(R.c()))),
    M.need(M.ne(M.g(R.wt()), M.c(0)),
      M.if(M.takes(M.tag(M.g(R.wt()))),
        M.set(R.mode(), M.c(1)),
      M.if(M.and(M.eq(M.fv(M.g(R.wt())), M.c(0)),
        M.or(M.flag(M.g(R.wt()), F.value()), M.ne(M.entry(3n, M.g(R.wt())), M.c(0)))),
        M.do([
          M.dec(R.c()),
          M.set(R.focus(), M.g(R.wt())),
          M.set(R.mode(), M.c(1))]),
        M.do([
          M.set(R.wargs(), M.c(0)),
          M.call(M.set(R.mode(), M.c(1)), M.dec(R.c()))]))))])

# the part in field a of the focus c, to evaluate, in a frame of header h
# that holds its part in field b
def M.ev.frame(h: Cr.Cir.Expr, a: Nat, b: Nat) -> Cr.Cir.Stmt:
  M.do([
    M.set(R.x(), M.f(a, M.g(R.c()))),
    M.set(R.y(), M.f(b, M.g(R.c()))),
    M.inc(R.x()),
    M.inc(R.y()),
    M.push(h, M.g(R.y()), M.c(0)),
    M.dec(R.c()),
    M.set(R.focus(), M.g(R.x()))])

# App q f x: f, in the frame App q □ x
def M.ev.app() -> Cr.Cir.Stmt:
  M.ev.frame(M.header(K.app_arg(), M.q(M.g(R.c())), M.c(0)), 2n, 3n)

# Let q v f: v in the frame Let q □ f, when q is live; else f with v put in,
# a step
def M.ev.let() -> Cr.Cir.Stmt:
  M.if(M.ne(M.q(M.g(R.c())), M.c(0)),
    M.ev.frame(M.header(K.let_in(), M.q(M.g(R.c())), M.c(0)), 2n, 3n),
    M.do([
      M.set(R.y(), M.f(2n, M.g(R.c()))),
      M.inc(R.y()),
      M.one(R.y()),
      M.set(R.z(), M.f(3n, M.g(R.c()))),
      M.copy(R.n(), R.z()),
      M.release.arg(R.wa()),
      M.dec(R.c()),
      M.set(R.focus(), M.g(R.n()))]))

# Tup q a b, not known to be a value: a in the frame Tup q □ b, when q is
# live; else b in the frame Tup q a □
def M.ev.tup() -> Cr.Cir.Stmt:
  M.if(M.ne(M.q(M.g(R.c())), M.c(0)),
    M.ev.frame(M.header(K.tup_b(), M.q(M.g(R.c())), M.c(0)), 2n, 3n),
    M.ev.frame(M.header(K.tup_a(), M.q(M.g(R.c())), M.c(0)), 3n, 2n))

# Rwt e (RwtPf P f): e, in the frame Rwt □ P f
def M.ev.rwt() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.x(), M.f(2n, M.g(R.c()))),
    M.set(R.t1(), M.f(3n, M.g(R.c()))),
    M.set(R.y(), M.f(2n, M.g(R.t1()))),
    M.set(R.z(), M.f(3n, M.g(R.t1()))),
    M.inc(R.x()),
    M.inc(R.y()),
    M.inc(R.z()),
    M.push(M.c(K.rwt()), M.g(R.y()), M.g(R.z())),
    M.dec(R.c()),
    M.set(R.focus(), M.g(R.x()))])

# Min a b: a, in the frame Min □ b
def M.ev.min() -> Cr.Cir.Stmt:
  M.ev.frame(M.c(K.min_b()), 2n, 3n)

# mode 0: a value by its form, or flagged one, is returned; a variable, free
# in the whole term, has no step
def M.ev() -> Cr.Cir.Stmt:
  +stuck = M.halt(2)
  M.do([
    M.set(R.c(), M.g(R.focus())),
    M.set(R.tag(), M.tag(M.g(R.c()))),
    M.if(M.or(M.flag(M.g(R.c()), F.value()), M.ne(M.entry(3n, M.g(R.c())), M.c(0))),
      M.set(R.mode(), M.c(1)),
      M.switch(M.g(R.tag()), [
        stuck,      # 0: Var
        M.ev.ref(), # 1: Ref
        M.ev.ann(), # 2: Ann
        M.ev.let(), # 3: Let
        stuck,      # 4: Typ
        M.ev.min(), # 5: Min
        stuck,      # 6: All
        stuck,      # 7: Lam
        M.ev.app(), # 8: App
        stuck,      # 9: Sig
        M.ev.tup(), # 10: Tup
        stuck, stuck, stuck, stuck, stuck, stuck, stuck, # 11..17
        M.ev.rwt()], # 18: Rwt
        stuck))])

# the frame in register h, whose term is in field 2, gets the focus there and
# the header hd; its term becomes the focus, to evaluate
def M.swap(hd: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  M.do([
    M.set(R.n(), M.f(2n, M.g(R.h()))),
    M.st(0n, M.g(R.h()), hd),
    M.st(2n, M.g(R.h()), M.g(R.focus())),
    M.set(R.focus(), M.g(R.n())),
    M.set(R.mode(), M.c(0))])

# Let q □ f, with the value v: f with v put in, a step, when q may hold v
def M.ret.let() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.wok(), M.c(1)),
    M.when(M.eq(M.g(R.q()), M.c(2)), M.set(R.wok(), M.flag(M.g(R.focus()), F.data()))),
    M.need(M.g(R.wok()), M.do([
      M.set(R.z(), M.f(2n, M.g(R.h()))),
      M.pop(),
      M.one(R.focus()),
      M.copy(R.n(), R.z()),
      M.release.arg(R.wa()),
      M.dec(R.z()),
      M.set(R.focus(), M.g(R.n())),
      M.set(R.mode(), M.c(0))]))])

# Tup q a □, with the value v: pack WNil/WCon/U32/Zero/Succ/Con when exact,
# else build the value Tup q a v, DATA by its parts
def M.ret.tup() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.x(), M.f(2n, M.g(R.h()))),
    M.pop(),
    M.set(R.t4(), M.c(0)),
    M.when(M.and(M.eq(M.g(R.q()), M.c(1)), M.eq(M.tag(M.g(R.x())), M.c(T.lab()))), M.do([
      M.set(R.t3(), M.f(2n, M.g(R.x()))),
      M.switch(M.sub(M.g(R.t3()), M.c(2)), [
        # 2: N.con
        M.when(M.pair(R.focus()), M.do([
          M.set(R.t1(), M.f(2n, M.g(R.focus()))),
          M.set(R.t2(), M.f(3n, M.g(R.focus()))),
          M.when(M.pair(R.t2()), M.when(M.last(R.t2()), M.do([
            M.set(R.t2(), M.f(2n, M.g(R.t2()))),
            M.inc(R.t1()),
            M.inc(R.t2()),
            M.dec(R.x()),
            M.dec(R.focus()),
            M.make(R.focus(), M.or(M.or(M.header(T.con(), M.c(1), M.c(F.value())), M.data.of(M.g(R.t1()), M.g(R.t2()), M.c(1))),
              M.shl(M.max(M.fv(M.g(R.t1())), M.fv(M.g(R.t2()))), M.c(13))), M.g(R.t1()), M.g(R.t2())),
            M.set(R.t4(), M.c(1))
          ])))])),
        # 3: N.wnil
        M.when(M.is_lab(M.g(R.focus()), N.unit()), M.do([
          M.dec(R.x()),
          M.dec(R.focus()),
          M.set(R.focus(), M.c(I.wnil())),
          M.set(R.t4(), M.c(1))])),
        # 4: N.wcon
        M.when(M.pair(R.focus()), M.do([
          M.set(R.t1(), M.f(2n, M.g(R.focus()))),
          M.set(R.t2(), M.f(3n, M.g(R.focus()))),
          M.when(M.and(M.pair(R.t1()), M.pair(R.t2())), M.when(M.and(M.last(R.t1()), M.last(R.t2())), M.do([
            M.set(R.p(), M.f(2n, M.g(R.t1()))),
            M.set(R.k(), M.f(2n, M.g(R.t2()))),
            M.when(M.and(M.eq(M.tag(M.g(R.p())), M.c(T.lab())), M.eq(M.tag(M.g(R.k())), M.c(T.word()))), M.do([
              M.set(R.t1(), M.f(2n, M.g(R.p()))),
              M.set(R.t2(), M.f(2n, M.g(R.k()))),
              M.when(M.and(M.or(M.eq(M.g(R.t1()), M.c(N.true())), M.eq(M.g(R.t1()), M.c(N.false()))), M.lt(M.g(R.t2()), M.c(32))), M.do([
                M.set(R.p(), M.add(M.g(R.t2()), M.c(1))),
                M.set(R.k(), M.or(M.shl(M.f(3n, M.g(R.k())), M.c(1)), M.eq(M.g(R.t1()), M.c(N.true())))),
                M.dec(R.x()),
                M.dec(R.focus()),
                M.if(M.eq(M.g(R.p()), M.c(8)),
                  M.set(R.focus(), M.add(M.c(I.cache()), M.g(R.k()))),
                  M.make(R.focus(), M.c(M.h.word()), M.g(R.p()), M.g(R.k()))),
                M.set(R.t4(), M.c(1))]))]))])))])),
        # 5..10: unused
        M.nop(), M.nop(), M.nop(), M.nop(), M.nop(), M.nop(),
        # 11: N.u32
        M.when(M.pair(R.focus()), M.when(M.last(R.focus()), M.do([
          M.set(R.t1(), M.f(2n, M.g(R.focus()))),
          M.when(M.and(M.eq(M.tag(M.g(R.t1())), M.c(T.word())), M.eq(M.f(2n, M.g(R.t1())), M.c(32))), M.do([
            M.set(R.p(), M.f(3n, M.g(R.t1()))),
            M.dec(R.x()),
            M.dec(R.focus()),
            M.make(R.focus(), M.c(M.h.u32()), M.g(R.p()), M.c(0)),
            M.set(R.t4(), M.c(1))]))]))),
        # 12: N.zero
        M.when(M.is_lab(M.g(R.focus()), N.unit()), M.do([
          M.dec(R.x()),
          M.dec(R.focus()),
          M.set(R.focus(), M.c(I.zero())),
          M.set(R.t4(), M.c(1))])),
        # 13: N.succ
        M.when(M.pair(R.focus()), M.when(M.last(R.focus()), M.do([
          M.set(R.t1(), M.f(2n, M.g(R.focus()))),
          M.when(M.and(M.eq(M.tag(M.g(R.t1())), M.c(T.nat())), M.lt(M.f(2n, M.g(R.t1())), M.c(4294967295))), M.do([
            M.set(R.p(), M.add(M.f(2n, M.g(R.t1())), M.c(1))),
            M.dec(R.x()),
            M.dec(R.focus()),
            M.make(R.focus(), M.c(M.h.nat()), M.g(R.p()), M.c(0)),
            M.set(R.t4(), M.c(1))]))])))],
        M.nop())])),
    M.when(M.eq(M.g(R.t4()), M.c(0)), M.do([
      M.make(R.n(), M.or(M.or(M.header(T.tup(), M.g(R.q()), M.c(F.value())), M.data.of(M.g(R.x()), M.g(R.focus()), M.g(R.q()))),
        M.shl(M.max(M.fv(M.g(R.x())), M.fv(M.g(R.focus()))), M.c(13))), M.g(R.x()), M.g(R.focus())),
      M.set(R.focus(), M.g(R.n()))]))])

# Rwt □ P f, with the value v: f, a step, when v is Rfl
def M.ret.rwt() -> Cr.Cir.Stmt:
  M.need(M.eq(M.tag(M.g(R.focus())), M.c(T.rfl())), M.do([
    M.set(R.y(), M.f(2n, M.g(R.h()))),
    M.set(R.n(), M.f(3n, M.g(R.h()))),
    M.pop(),
    M.dec(R.y()),
    M.dec(R.focus()),
    M.set(R.focus(), M.g(R.n())),
    M.set(R.mode(), M.c(0))]))

# the name i is Q0, Q1 or Q2
def M.quan(+i: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.and(M.ge(i, M.c(N.q0())), M.le(i, M.c(N.q2())))

# the least of the quantities that the names i and j name: 2 below none, and
# 0 below all
def M.qmin(+i: Cr.Cir.Expr, +j: Cr.Cir.Expr) -> Cr.Cir.Expr:
  M.pick(M.eq(i, M.c(N.q2())), j,
    M.pick(M.eq(j, M.c(N.q2())), i,
      M.pick(M.or(M.eq(i, M.c(N.q0())), M.eq(j, M.c(N.q0()))), M.c(N.q0()), M.c(N.q1()))))

# Min a □, with the value v: the meet of a and v, a step, when both are labels
# of quantities
def M.ret.min() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.x(), M.f(2n, M.g(R.h()))),
    M.pop(),
    M.need(M.and(M.eq(M.tag(M.g(R.x())), M.c(T.lab())), M.eq(M.tag(M.g(R.focus())), M.c(T.lab()))), M.do([
      M.set(R.p(), M.f(2n, M.g(R.x()))),
      M.set(R.k(), M.f(2n, M.g(R.focus()))),
      M.need(M.and(M.quan(M.g(R.p())), M.quan(M.g(R.k()))), M.do([
        M.set(R.n(), M.add(M.qmin(M.g(R.p()), M.g(R.k())), M.c(1))),
        M.dec(R.x()),
        M.dec(R.focus()),
        M.set(R.focus(), M.g(R.n())),
        M.set(R.mode(), M.c(0))]))]))])

# a bit of a word, in register t1: True or False, with no fields; ov gains
# 1 << oi when it is True
def M.out.bit() -> Cr.Cir.Stmt:
  M.need(M.pair(R.t1()), M.need(M.last(R.t1()),
    M.need(M.eq(M.tag(M.f(2n, M.g(R.t1()))), M.c(T.lab())), M.do([
      M.set(R.t2(), M.f(2n, M.f(2n, M.g(R.t1())))),
      M.need(M.or(M.eq(M.g(R.t2()), M.c(N.true())), M.eq(M.g(R.t2()), M.c(N.false()))),
        M.when(M.eq(M.g(R.t2()), M.c(N.true())),
          M.set(R.ov(), M.or(M.g(R.ov()), M.shl(M.c(1), M.g(R.oi()))))))]))))

# the byte in register ow, its 8 bits the lowest first, into ov
def M.out.byte() -> Cr.Cir.Stmt:
  M.if(M.and(M.eq(M.tag(M.g(R.ow())), M.c(T.word())), M.eq(M.f(2n, M.g(R.ow())), M.c(8))),
    M.set(R.ov(), M.f(3n, M.g(R.ow()))),
    M.do([
      M.set(R.ov(), M.c(0)),
      M.set(R.oi(), M.c(0)),
      M.while(M.lt(M.g(R.oi()), M.c(8)),
        M.if(M.eq(M.tag(M.g(R.ow())), M.c(T.word())),
          M.need(M.eq(M.add(M.g(R.oi()), M.f(2n, M.g(R.ow()))), M.c(8)), M.do([
            M.set(R.ov(), M.or(M.g(R.ov()), M.shl(M.f(3n, M.g(R.ow())), M.g(R.oi())))),
            M.set(R.ow(), M.c(I.wnil())),
            M.set(R.oi(), M.c(8))])),
          M.need(M.pair(R.ow()), M.need(M.is_lab(M.f(2n, M.g(R.ow())), N.wcon()), M.do([
            M.set(R.ow(), M.f(3n, M.g(R.ow()))),
            M.need(M.pair(R.ow()), M.do([
              M.set(R.t1(), M.f(2n, M.g(R.ow()))),
              M.out.bit(),
              M.set(R.ow(), M.f(3n, M.g(R.ow()))),
              M.need(M.pair(R.ow()), M.need(M.last(R.ow()), M.do([
                M.set(R.ow(), M.f(2n, M.g(R.ow()))),
                M.set(R.oi(), M.add(M.g(R.oi()), M.c(1)))])))]))])))
          )),
      M.if(M.eq(M.tag(M.g(R.ow())), M.c(T.word())),
        M.need(M.eq(M.f(2n, M.g(R.ow())), M.c(0)), Cr.Cir.Stmt.nop{}),
        M.need(M.pair(R.ow()), M.need(M.is_lab(M.f(2n, M.g(R.ow())), N.wnil()), M.need(M.last(R.ow()),
          Cr.Cir.Stmt.nop{}))))]))

# the cell of a list in register oc, Con: its byte goes out, and oc gets the
# rest of the list
def M.out.con() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.oc(), M.f(3n, M.g(R.oc()))),
    M.need(M.pair(R.oc()), M.do([
      M.set(R.ow(), M.f(2n, M.g(R.oc()))),
      M.set(R.oc(), M.f(3n, M.g(R.oc()))),
      M.need(M.pair(R.oc()), M.need(M.last(R.oc()), M.do([
        M.set(R.oc(), M.f(2n, M.g(R.oc()))),
        M.out.byte(),
        Cr.Cir.Stmt.emit{M.g(R.ov())}])))]))])

# mode 1 with no frame: the run ends with the bytes of the value, when it is a
# list of bytes (Program.unbytes); else with no result
def M.out() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.oc(), M.g(R.focus())),
    M.while(M.c(1),
      M.if(M.eq(M.tag(M.g(R.oc())), M.c(T.con())), M.do([
        M.set(R.ow(), M.f(2n, M.g(R.oc()))),
        M.set(R.oc(), M.f(3n, M.g(R.oc()))),
        M.out.byte(),
        Cr.Cir.Stmt.emit{M.g(R.ov())}]),
      M.need(M.pair(R.oc()), M.need(M.eq(M.tag(M.f(2n, M.g(R.oc()))), M.c(T.lab())), M.do([
        M.set(R.ow(), M.f(2n, M.f(2n, M.g(R.oc())))),
        M.if(M.eq(M.g(R.ow()), M.c(N.nil())), M.need(M.last(R.oc()), M.halt(0)),
          M.need(M.eq(M.g(R.ow()), M.c(N.con())), M.out.con()))])))))])

def M.ret.app_arg() -> Cr.Cir.Stmt:
  M.if(M.and(M.ne(M.g(R.q()), M.c(0)), M.not(M.flag(M.g(R.h()), F.known()))),
    M.swap(M.header(K.app_fun(), M.g(R.q()), M.c(0))),
    M.do([
      M.set(R.x(), M.g(R.focus())),
      M.set(R.y(), M.f(2n, M.g(R.h()))),
      M.pop(),
      M.set(R.ij(), M.c(1))]))

# mode 1: the value v in the focus goes into the top frame
def M.ret() -> Cr.Cir.Stmt:
  M.if(M.eq(M.g(R.sp()), M.c(0)), M.out(), M.do([
    M.set(R.h(), M.g(R.sp())),
    M.set(R.tag(), M.tag(M.g(R.h()))),
    M.set(R.q(), M.q(M.g(R.h()))),
    M.set(R.ij(), M.c(0)),
    M.switch(M.sub(M.g(R.tag()), M.c(32)), [
      # 32: K.app_arg
      M.ret.app_arg(),
      # 33: K.app_val
      M.ret.app_arg(),
      # 34: K.app_fun
      M.do([
        M.set(R.x(), M.f(2n, M.g(R.h()))),
        M.set(R.y(), M.g(R.focus())),
        M.pop(),
        M.set(R.ij(), M.c(1))]),
      # 35: K.let_in
      M.ret.let(),
      # 36: K.tup_b
      M.swap(M.header(K.tup_a(), M.g(R.q()), M.c(0))),
      # 37: K.tup_a
      M.ret.tup(),
      # 38: K.rwt
      M.ret.rwt(),
      # 39: K.min_b
      M.swap(M.c(K.min_a())),
      # 40: K.min_a
      M.ret.min()],
      M.halt(2)),
    M.when(M.g(R.ij()), M.redex())]))

# the header of a pair at quantity 1, a value and Data, that no count frees
def M.h.static() -> U32:
  1866

# the same, freed by its count
def M.h.data() -> U32:
  842

# the start of the run (Program.start): main, applied at quantity 1 to the
# list of the input's bytes, built from its last, using the static byte cache
# and compact Con cells
def M.input() -> Cr.Cir.Stmt:
  M.do([
    M.set(R.il(), M.c(I.nil())),
    M.set(R.ii(), Cr.Cir.Expr.size{}),
    M.while(M.ne(M.g(R.ii()), M.c(0)), M.do([
      M.set(R.ii(), M.sub(M.g(R.ii()), M.c(1))),
      M.set(R.ib(), Cr.Cir.Expr.byte{M.g(R.ii())}),
      M.make(R.t1(), M.c(M.h.con_data()), M.add(M.c(I.cache()), M.g(R.ib())), M.g(R.il())),
      M.set(R.il(), M.g(R.t1()))])),
    M.make(R.focus(), M.c(U32.or(T.app(), 64)), M.c(I.ref_main()), M.g(R.il()))])

# a round of the machine: one move
def Mach.round() -> Cr.Cir.Stmt:
  M.if(M.eq(M.g(R.mode()), M.c(0)), M.ev(), M.ret())

# the machine: the start, then a move per round, until a halt
def Mach.code() -> Cr.Cir.Stmt:
  M.do([
    M.input(),
    M.set(R.mode(), M.c(0)),
    M.while(M.c(1), Mach.round())])

# Callable machine
# ----------------
#
# Fn.eval(term) -> (status, value): the machine's rounds as a helper function,
# on its own stack of frames (sp = 0), until the focus is a value with no frame
# left. A halt or an emit of the rounds sets the register R.stop instead, and
# every statement after it in its round is skipped: the status is then 3.

def M.has_halt(s: Cr.Cir.Stmt) -> Bool:
  match s:
    case Cr.Cir.Stmt.halt{_}:
      True{}
    case Cr.Cir.Stmt.emit{_}:
      True{}
    case Cr.Cir.Stmt.seq{a, b}:
      M.has_halt(a) || M.has_halt(b)
    case Cr.Cir.Stmt.if{_, t, e}:
      M.has_halt(t) || M.has_halt(e)
    case Cr.Cir.Stmt.while{_, b}:
      M.has_halt(b)
    case Cr.Cir.Stmt.arm{i, b, _}:
      M.has_halt(i) || M.has_halt(b)
    case Cr.Cir.Stmt.switch_end{i, o}:
      M.has_halt(i) || M.has_halt(o)
    case _:
      False{}

def M.guard(s: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  M.if(M.not(M.g(R.stop())), s, M.nop())

def M.unhalt.seq(h: Bool, a: Cr.Cir.Stmt, b: Cr.Cir.Stmt, ua: Unit -> Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match h:
    case True{}:
      Cr.Cir.Stmt.seq{ua(Unit{}), M.guard(b)}
    case False{}:
      Cr.Cir.Stmt.seq{a, b}

def M.unhalt(s: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match s:
    case Cr.Cir.Stmt.halt{_}:
      M.set(R.stop(), M.c(1))
    case Cr.Cir.Stmt.emit{_}:
      M.set(R.stop(), M.c(1))
    case Cr.Cir.Stmt.seq{+a, b}:
      M.unhalt.seq(M.has_halt(a), a, M.unhalt(b), _ => M.unhalt(a))
    case Cr.Cir.Stmt.if{c, t, e}:
      Cr.Cir.Stmt.if{c, M.unhalt(t), M.unhalt(e)}
    case Cr.Cir.Stmt.while{c, b}:
      Cr.Cir.Stmt.while{M.and(c, M.not(M.g(R.stop()))), M.unhalt(b)}
    case Cr.Cir.Stmt.arm{i, b, n}:
      Cr.Cir.Stmt.arm{M.unhalt(i), M.unhalt(b), n}
    case Cr.Cir.Stmt.switch_end{i, o}:
      Cr.Cir.Stmt.switch_end{M.unhalt(i), M.guard(M.unhalt(o))}
    case other:
      other

def Fn.eval() -> Cr.Cir.Func:
  Cr.Cir.Func{1n, 56n,
    M.do([
      M.set(R.mode(), M.c(0)),
      M.set(R.sp(), M.c(0)),
      M.set(R.stop(), M.c(0)),
      M.depth.add(1),
      M.while(M.and(M.not(M.g(R.stop())), M.not(M.and(M.eq(M.g(R.mode()), M.c(1)), M.eq(M.g(R.sp()), M.c(0))))),
        M.unhalt(Mach.round())),
      M.depth.sub()]),
    [M.pick(M.g(R.stop()), M.c(3), M.c(1)), M.g(R.focus())], [0, 0]}

def Mach.funcs.core() -> List<&2, Cr.Cir.Func>:
  [Fn.dec(), Fn.release_all(), Fn.copy(), Fn.unpack_pair(), Fn.walk(), Fn.free_cascade(), Fn.copy_slow(), Fn.clear(), Fn.fill(), Fn.eval()]

def Mach.funcs() -> List<&2, Cr.Cir.Func>:
  List.append(&2, Cr.Cir.Func, Mach.funcs.core(), [Fn.cg_dispatch.empty()])

# Image
# -----
#
# The cells that the module's memory holds from cell 1 (Mach.code's I.*):
# the labels of the names 0 to 9, constant terms, the cache of the input's
# bytes, the table by tag, then the bodies of the book's defs, each a tree of
# cells in pre-order. Each cell of the image is STATIC: no count frees it. A
# Ref holds the body of the first def of its name, as Book.get finds it, or
# 0; a Lab and a Mat hold the number of their name: the place of its first
# copy in a list of names whose first are the machine's (N.*).

# a def's name, the first cell of its body, and the cell just past its body
type Img.Def is Data:
  Img.Def{k: List<&2, Word(8n)>, at: U32, upto: U32}

# the four fields of a cell (f1 = 0), then acc
def Img.cell(f0: U32, f2: U32, f3: U32, acc: List<&2, Cr.Cir.Cell>) -> List<&2, Cr.Cir.Cell>:
  Con{Cr.Cir.Cell{f0, 0, f2, f3}, acc}

# a table cell: f0 = 0, f1 = mask, f2 = binders, f3 = former
def Img.tentry(mask: U32, binders: U32, former: U32, acc: List<&2, Cr.Cir.Cell>) -> List<&2, Cr.Cir.Cell>:
  Con{Cr.Cir.Cell{0, mask, binders, former}, acc}

def Img.quan(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      0
    case Bk.Quan.Q1{}:
      1
    case Bk.Quan.Q2{}:
      2

def Img.name.u32() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(85), Sd.Byte.from_u32(51), Sd.Byte.from_u32(50)]

def Img.name.zero() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(90), Sd.Byte.from_u32(101), Sd.Byte.from_u32(114), Sd.Byte.from_u32(111)]

def Img.name.succ() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(83), Sd.Byte.from_u32(117), Sd.Byte.from_u32(99), Sd.Byte.from_u32(99)]

def Img.name.lt() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(76), Sd.Byte.from_u32(84)]

def Img.name.eq() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(69), Sd.Byte.from_u32(81)]

def Img.name.gt() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(71), Sd.Byte.from_u32(84)]

def Img.is_unit(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{k}:
      Sd.Name.is_eq(k, Pg.Program.name.unit())
    case _:
      False{}

def Img.as_bit.of(is_t: Bool, is_f: Bool) -> Maybe<&2, U32>:
  match is_t is_f:
    case True{} _:
      Some{1}
    case False{} True{}:
      Some{0}
    case False{} False{}:
      None{}

def Img.maybe_if(-A: Data, ok: Bool, then: Unit -> Maybe<&2, A>, other: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match ok:
    case True{}:
      then(Unit{})
    case False{}:
      other(Unit{})

def Img.as_bit(t: Bk.Term) -> Maybe<&2, U32>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, u}:
      Img.maybe_if(U32, Img.is_unit(u),
        _ => Img.as_bit.of(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false())),
        _ => None{})
    case _:
      None{}

type Img.WVal is Data:
  Img.WVal{w: U32, v: U32}

def Img.as_word.join2(+bv: U32, mr: Maybe<&2, Img.WVal>) -> Maybe<&2, Img.WVal>:
  match mr:
    case Some{Img.WVal{w, v}}:
      Some{Img.WVal{U32.inc(w), U32.or(bv, U32.shln(v, 1n))}}
    case None{}:
      None{}

def Img.as_word.join(mb: Maybe<&2, U32>, more: Unit -> Maybe<&2, Img.WVal>) -> Maybe<&2, Img.WVal>:
  match mb:
    case None{}:
      None{}
    case Some{bv}:
      Img.as_word.join2(bv, more(Unit{}))

def Img.as_word.rec(b: Bk.Term, r: Bk.Term, u: Bk.Term, go: Bk.Term -> Maybe<&2, Img.WVal>) -> Maybe<&2, Img.WVal>:
  Img.maybe_if(Img.WVal, Img.is_unit(u), _ => Img.as_word.join(Img.as_bit(b), _ => go(r)), _ => None{})

def Img.as_word.pair(rest: Bk.Term, go: Bk.Term -> Maybe<&2, Img.WVal>) -> Maybe<&2, Img.WVal>:
  match rest:
    case Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, r, u}}:
      Img.as_word.rec(b, r, u, go)
    case _:
      None{}

def Img.as_word.wcon(k: List<&2, Word(8n)>, rest: Bk.Term, go: Bk.Term -> Maybe<&2, Img.WVal>) -> Maybe<&2, Img.WVal>:
  Img.maybe_if(Img.WVal, Sd.Name.is_eq(k, Pg.Program.name.wcon()), _ => Img.as_word.pair(rest, go), _ => None{})

def Img.as_word.wnil(k: List<&2, Word(8n)>, rest: Bk.Term, more: Unit -> Maybe<&2, Img.WVal>) -> Maybe<&2, Img.WVal>:
  Img.maybe_if(Img.WVal, Sd.Name.is_eq(k, Pg.Program.name.wnil()) && Img.is_unit(rest),
    _ => Some{Img.WVal{0, 0}}, more)

def Img.as_word(lim: Nat, t: Bk.Term) -> Maybe<&2, Img.WVal>:
  match lim t:
    case 0n Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, +rest}:
      Img.as_word.wnil(k, rest, u => None{})
    case 1n+p Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, +rest}:
      Img.as_word.wnil(k, rest, u => Img.as_word.wcon(k, rest, r => Img.as_word(p, r)))
    case _ _:
      None{}

def Img.as_nat.inc(m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case Some{n}:
      Some{U32.inc(n)}
    case None{}:
      None{}

def Img.as_nat.pair(rest: Bk.Term, go: Bk.Term -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match rest:
    case Bk.Term.Tup{Bk.Quan.Q1{}, r, u}:
      Img.maybe_if(U32, Img.is_unit(u), _ => Img.as_nat.inc(go(r)), _ => None{})
    case _:
      None{}

def Img.as_nat.succ(k: List<&2, Word(8n)>, rest: Bk.Term, go: Bk.Term -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  Img.maybe_if(U32, Sd.Name.is_eq(k, Img.name.succ()), _ => Img.as_nat.pair(rest, go), _ => None{})

def Img.as_nat.zero(k: List<&2, Word(8n)>, rest: Bk.Term, more: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  Img.maybe_if(U32, Sd.Name.is_eq(k, Img.name.zero()) && Img.is_unit(rest), _ => Some{0}, more)

def Img.as_nat(lim: Nat, t: Bk.Term) -> Maybe<&2, U32>:
  match lim t:
    case 0n Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, +rest}:
      Img.as_nat.zero(k, rest, u => None{})
    case 1n+p Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, +rest}:
      Img.as_nat.zero(k, rest, u => Img.as_nat.succ(k, rest, r => Img.as_nat(p, r)))
    case _ _:
      None{}

def Img.fold.u32(m: Maybe<&2, Img.WVal>) -> Maybe<&2, Cr.Cir.Cell>:
  match m:
    case Some{Img.WVal{+w, v}}:
      Bool.pick(Maybe<&2, Cr.Cir.Cell>, U32.is_eq(w, 32), Some{Cr.Cir.Cell{1876, 0, v, 0}}, None{})
    case None{}:
      None{}

def Img.fold.u32.of(rest: Bk.Term) -> Maybe<&2, Cr.Cir.Cell>:
  match rest:
    case Bk.Term.Tup{Bk.Quan.Q1{}, w, u}:
      Img.maybe_if(Cr.Cir.Cell, Img.is_unit(u), _ => Img.fold.u32(Img.as_word(32n, w)), _ => None{})
    case _:
      None{}

def Img.fold.word(m: Maybe<&2, Img.WVal>) -> Maybe<&2, Cr.Cir.Cell>:
  match m:
    case Some{Img.WVal{w, v}}:
      Some{Cr.Cir.Cell{1875, 0, w, v}}
    case None{}:
      None{}

def Img.fold.nat(m: Maybe<&2, U32>) -> Maybe<&2, Cr.Cir.Cell>:
  match m:
    case Some{n}:
      Some{Cr.Cir.Cell{1877, 0, n, 0}}
    case None{}:
      None{}

# lazy first-byte dispatch: rejects ~90% of Tup constructors in 1 byte comparison
def Img.fold.by(+b: U32, +t: Bk.Term, +k: List<&2, Word(8n)>, +rest: Bk.Term) -> Maybe<&2, Cr.Cir.Cell>:
  Img.maybe_if(Cr.Cir.Cell, U32.is_eq(b, 85),
    _ => Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Img.name.u32()), _ => Img.fold.u32.of(rest), _ => None{}),
  _ => Img.maybe_if(Cr.Cir.Cell, U32.is_eq(b, 87),
    _ => Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Pg.Program.name.wnil()) || Sd.Name.is_eq(k, Pg.Program.name.wcon()),
      _ => Img.fold.word(Img.as_word(32n, t)), _ => None{}),
  _ => Img.maybe_if(Cr.Cir.Cell, U32.is_eq(b, 90),
    _ => Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Img.name.zero()), _ => Img.fold.nat(Img.as_nat(64n, t)), _ => None{}),
  _ => Img.maybe_if(Cr.Cir.Cell, U32.is_eq(b, 83),
    _ => Img.maybe_if(Cr.Cir.Cell, Sd.Name.is_eq(k, Img.name.succ()), _ => Img.fold.nat(Img.as_nat(64n, t)), _ => None{}),
  _ => None{}))))

# fold closed U32, Word(0..32), and Nat(0..64) literals into a single static cell
def Img.fold(+t: Bk.Term) -> Maybe<&2, Cr.Cir.Cell>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Con{+b, +bs}}, +rest}:
      Img.fold.by(Sd.Byte.to_u32(b), t, Con{b, bs}, rest)
    case _:
      None{}

def Img.size.tup(m: Maybe<&2, Cr.Cir.Cell>, more: Unit -> U32) -> U32:
  match m:
    case Some{_}:
      1
    case None{}:
      more(Unit{})

# the nodes of a term, as a U32
def Img.size(+t: Bk.Term) -> U32:
  match t:
    case Bk.Term.Var{_}:
      1
    case Bk.Term.Ref{_}:
      1
    case Bk.Term.Ann{x, T}:
      U32.inc(U32.add(Img.size(x), Img.size(T)))
    case Bk.Term.Let{_, v, f}:
      U32.inc(U32.add(Img.size(v), Img.size(f)))
    case Bk.Term.Typ{q}:
      U32.inc(Img.size(q))
    case Bk.Term.Min{a, b}:
      U32.inc(U32.add(Img.size(a), Img.size(b)))
    case Bk.Term.All{_, A, B}:
      U32.inc(U32.add(Img.size(A), Img.size(B)))
    case Bk.Term.Lam{_, f}:
      U32.inc(Img.size(f))
    case Bk.Term.App{_, f, x}:
      U32.inc(U32.add(Img.size(f), Img.size(x)))
    case Bk.Term.Sig{_, A, B}:
      U32.inc(U32.add(Img.size(A), Img.size(B)))
    case Bk.Term.Tup{_, a, b}:
      Img.size.tup(Img.fold(t), u => U32.inc(U32.add(Img.size(a), Img.size(b))))
    case Bk.Term.Prj{h}:
      U32.inc(Img.size(h))
    case Bk.Term.Enu{_}:
      1
    case Bk.Term.Lab{_}:
      1
    case Bk.Term.Mat{_, h, m}:
      U32.add(2, U32.add(Img.size(h), Img.size(m)))
    case Bk.Term.Efq{}:
      1
    case Bk.Term.Eql{a, b, T}:
      U32.add(2, U32.add(Img.size(a), U32.add(Img.size(b), Img.size(T))))
    case Bk.Term.Rfl{}:
      1
    case Bk.Term.Rwt{e, P, f}:
      U32.add(2, U32.add(Img.size(e), U32.add(Img.size(P), Img.size(f))))

# fv of a part under k binders, as the cell that holds it counts it: fv_max
# stays fv_max
def Img.down(+fv: U32, +k: U32) -> U32:
  Bool.pick(U32, U32.is_eq(fv, 524287), 524287, Bool.pick(U32, U32.is_gt(fv, k), U32.sub(fv, k), 0))

# a cell's field 0: the tag t, the quantity q, the flags fl and fv
def Img.header(+t: U32, +q: U32, +fl: U32, +fv: U32) -> U32:
  U32.or(U32.or(U32.or(t, U32.shln(q, 6n)), fl), U32.shln(fv, 13n))

# STATIC, with VALUE and DATA when they hold
def Img.flags(value: Bool, data: Bool) -> U32:
  U32.or(1024, U32.or(Bool.pick(U32, value, 256, 0), Bool.pick(U32, data, 512, 0)))

def Img.ref.if(b: Bool, +at: U32, more: Unit -> U32) -> U32:
  match b:
    case True{}:
      at
    case False{}:
      more(Unit{})

# the body of the first def of the name k, or 0 when there is none
def Img.ref(es: List<&2, Img.Def>, +k: List<&2, Word(8n)>) -> U32:
  match es:
    case Nil{}:
      0
    case Con{Img.Def{+n, +at, _}, rest}:
      Img.ref.if(Sd.Name.is_eq(n, k), at, u => Img.ref(rest, k))

# the number of the name k: the place of its first copy in ks, from i
def Img.id(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +i: U32) -> U32:
  match ks:
    case Nil{}:
      i
    case Con{+n, rest}:
      Img.ref.if(Sd.Name.is_eq(n, k), i, u => Img.id(rest, k, U32.inc(i)))

# Names, by hash trie (4-way, depth 5 = 1024 buckets)
# ---------------------------------------------------

type Img.Entry is Data:
  Img.Entry{k: List<&2, Word(8n)>, v: U32}

type Img.Trie is Data:
  Img.Trie.none{}
  Img.Trie.leaf{es: List<&2, Img.Entry>}
  Img.Trie.node{c0: Img.Trie, c1: Img.Trie, c2: Img.Trie, c3: Img.Trie}

def Img.hash(k: List<&2, Word(8n)>, +h: U32) -> U32:
  match k:
    case Nil{}:
      h
    case Con{b0, Con{b1, Con{b2, Con{b3, rest}}}}:
      +w = U32.or(Sd.Byte.to_u32(b0), U32.or(U32.shln(Sd.Byte.to_u32(b1), 8n),
        U32.or(U32.shln(Sd.Byte.to_u32(b2), 16n), U32.shln(Sd.Byte.to_u32(b3), 24n))))
      Img.hash(rest, U32.add(U32.add(U32.shln(h, 5n), h), w))
    case Con{b, rest}:
      Img.hash(rest, U32.add(U32.add(U32.shln(h, 5n), h), Sd.Byte.to_u32(b)))

def Img.bucket.get.go(es: List<&2, Img.Entry>, +k: List<&2, Word(8n)>, found: Bool, +v: U32) -> Maybe<&2, U32>:
  match es found:
    case _ True{}:
      Some{v}
    case Nil{} False{}:
      None{}
    case Con{Img.Entry{ek, +nv}, rest} False{}:
      Img.bucket.get.go(rest, k, Sd.Name.is_eq(ek, k), nv)

def Img.bucket.get(es: List<&2, Img.Entry>, +k: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  Img.bucket.get.go(es, k, False{}, 0)

def Img.trie.pick2(b: Bool, a: Img.Trie, c: Img.Trie) -> Img.Trie:
  match b:
    case False{}:
      a
    case True{}:
      c

def Img.trie.pick(+b0: Bool, b1: Bool, c0: Img.Trie, c1: Img.Trie, c2: Img.Trie, c3: Img.Trie) -> Img.Trie:
  Img.trie.pick2(b1, Img.trie.pick2(b0, c0, c1), Img.trie.pick2(b0, c2, c3))

def Img.trie.set4(b0: Bool, b1: Bool, c0: Img.Trie, c1: Img.Trie, c2: Img.Trie, c3: Img.Trie, c: Img.Trie) -> Img.Trie:
  match b0 b1:
    case False{} False{}:
      Img.Trie.node{c, c1, c2, c3}
    case True{} False{}:
      Img.Trie.node{c0, c, c2, c3}
    case False{} True{}:
      Img.Trie.node{c0, c1, c, c3}
    case True{} True{}:
      Img.Trie.node{c0, c1, c2, c}

def Img.trie.at(depth: Nat, +h: U32, t: Img.Trie) -> List<&2, Img.Entry>:
  match depth t:
    case _ Img.Trie.none{}:
      Nil{}
    case _ Img.Trie.leaf{es}:
      es
    case 0n Img.Trie.node{_, _, _, _}:
      Nil{}
    case 1n+p Img.Trie.node{c0, c1, c2, c3}:
      +b0 = U32.is_ne(U32.and(h, 1), 0)
      +b1 = U32.is_ne(U32.and(h, 2), 0)
      Img.trie.at(p, U32.shrn(h, 2n), Img.trie.pick2(b1, Img.trie.pick2(b0, c0, c1), Img.trie.pick2(b0, c2, c3)))

def Img.trie.put_at(depth: Nat, +h: U32, t: Img.Trie, k: List<&2, Word(8n)>, +v: U32) -> Img.Trie:
  match depth t:
    case 0n Img.Trie.none{}:
      Img.Trie.leaf{[Img.Entry{k, v}]}
    case 0n Img.Trie.leaf{es}:
      Img.Trie.leaf{Con{Img.Entry{k, v}, es}}
    case 0n Img.Trie.node{_, _, _, _}:
      Img.Trie.leaf{[Img.Entry{k, v}]}
    case 1n+p Img.Trie.none{}:
      +b0 = U32.is_ne(U32.and(h, 1), 0)
      +b1 = U32.is_ne(U32.and(h, 2), 0)
      Img.trie.set4(b0, b1, Img.Trie.none{}, Img.Trie.none{}, Img.Trie.none{}, Img.Trie.none{},
        Img.trie.put_at(p, U32.shrn(h, 2n), Img.Trie.none{}, k, v))
    case 1n+p Img.Trie.leaf{es}:
      Img.Trie.leaf{Con{Img.Entry{k, v}, es}}
    case 1n+p Img.Trie.node{+c0, +c1, +c2, +c3}:
      +b0 = U32.is_ne(U32.and(h, 1), 0)
      +b1 = U32.is_ne(U32.and(h, 2), 0)
      Img.trie.set4(b0, b1, c0, c1, c2, c3,
        Img.trie.put_at(p, U32.shrn(h, 2n), Img.trie.pick(b0, b1, c0, c1, c2, c3), k, v))

# the value of the name k
def Img.trie.get(+k: List<&2, Word(8n)>, t: Img.Trie) -> Maybe<&2, U32>:
  Img.bucket.get(Img.trie.at(5n, Img.hash(k, 5381), t), k)

def Img.trie.add.if(r: Maybe<&2, U32>, +t: Img.Trie, +h: U32, +k: List<&2, Word(8n)>, +v: U32) -> Img.Trie:
  match r:
    case None{}:
      Img.trie.put_at(5n, h, t, k, v)
    case Some{_}:
      t

# t with the value v for the name k, unless k has one: the first stays
def Img.trie.add(+t: Img.Trie, +k: List<&2, Word(8n)>, +v: U32) -> Img.Trie:
  +h = Img.hash(k, 5381)
  Img.trie.add.if(Img.bucket.get(Img.trie.at(5n, h, t), k), t, h, k, v)

def Img.trie.find.of(r: Maybe<&2, U32>) -> U32:
  match r:
    case None{}:
      0
    case Some{v}:
      v

# the value of the name k, or 0 when it has none
def Img.trie.find(+t: Img.Trie, +k: List<&2, Word(8n)>) -> U32:
  Img.trie.find.of(Img.trie.get(k, t))

# each name of ks with the place of its first copy, from i: Img.id
def Img.ids(ks: List<&2, List<&2, Word(8n)>>, +i: U32, +t: Img.Trie) -> Img.Trie:
  match ks:
    case Nil{}:
      t
    case Con{+k, rest}:
      Img.ids(rest, U32.inc(i), Img.trie.add(t, k, i))

# each def's name with the first cell of the body of its first def: Img.ref
def Img.refs(es: List<&2, Img.Def>, +t: Img.Trie) -> Img.Trie:
  match es:
    case Nil{}:
      t
    case Con{Img.Def{+k, +at, _}, rest}:
      Img.refs(rest, Img.trie.add(t, k, at))

# Terms, in one pass
# ------------------

# what the pass gives of a term: its cells in front of acc, its first cell,
# its fv, and whether it is a value by its form alone (a former, or a pair of
# such: the image flags such a pair VALUE) and Data (El.Term.is_data)
type Img.Out is Data:
  Img.Out{cells: List<&2, Cr.Cir.Cell>, at: U32, fv: U32, value: Bool, data: Bool}

def Img.Out.cells(o: Img.Out) -> List<&2, Cr.Cir.Cell>:
  match o:
    case Img.Out{c, _, _, _, _}:
      c

def Img.Out.at(o: Img.Out) -> U32:
  match o:
    case Img.Out{_, a, _, _, _}:
      a

def Img.Out.fv(o: Img.Out) -> U32:
  match o:
    case Img.Out{_, _, f, _, _}:
      f

def Img.Out.value(o: Img.Out) -> Bool:
  match o:
    case Img.Out{_, _, _, v, _}:
      v

def Img.Out.data(o: Img.Out) -> Bool:
  match o:
    case Img.Out{_, _, _, _, d}:
      d

# a term's cell at the cell at, of the tag tg, the quantity q, the flags fl,
# the fv f and the fields f2 and f3, in front of acc
def Img.node(+at: U32, +tg: U32, +q: U32, +fl: U32, +f: U32, +f2: U32, +f3: U32, value: Bool, data: Bool,
  acc: List<&2, Cr.Cir.Cell>) -> Img.Out:
  Img.Out{Img.cell(Img.header(tg, q, fl, f), f2, f3, acc), at, f, value, data}

def Img.go.tup(m: Maybe<&2, Cr.Cir.Cell>, +upto: U32, acc: List<&2, Cr.Cir.Cell>, more: List<&2, Cr.Cir.Cell> -> Img.Out) -> Img.Out:
  match m:
    case Some{cell}:
      Img.Out{Con{cell, acc}, U32.sub(upto, 1), 0, True{}, True{}}
    case None{}:
      more(acc)

# the cells of the term t, in pre-order, that end before the cell upto, in
# front of acc. One pass, from the last cell back: a node's first cell, fv,
# VALUE and DATA come from its parts'. ids numbers the names of labels and
# λ-matches (Img.id), refs places the bodies of Refs (Img.ref), prims tags
# recognized native primitive Refs (Img.prims)
def Img.go(+t: Bk.Term, +ids: Img.Trie, +refs: Img.Trie, +prims: Img.Trie, +upto: U32, acc: List<&2, Cr.Cir.Cell>) -> Img.Out:
  match t:
    case Bk.Term.Var{+i}:
      +u = U32.from_nat(i)
      Img.node(U32.sub(upto, 1), T.var(), 0, 1024, Bool.pick(U32, U32.is_lt(u, 524286), U32.inc(u), 524287), u, 0,
        False{}, False{}, acc)
    case Bk.Term.Ref{+k}:
      Img.node(U32.sub(upto, 1), T.ref(), 0, 1024, 0, Img.trie.find(refs, k), Img.trie.find(prims, k), False{}, False{}, acc)
    case Bk.Term.Ann{+x, +y}:
      +oy = Img.go(y, ids, refs, prims, upto, acc)
      +ox = Img.go(x, ids, refs, prims, Img.Out.at(oy), Img.Out.cells(oy))
      Img.node(U32.sub(Img.Out.at(ox), 1), T.ann(), 0, 1024, U32.max(Img.Out.fv(ox), Img.Out.fv(oy)),
        Img.Out.at(ox), Img.Out.at(oy), False{}, False{}, Img.Out.cells(ox))
    case Bk.Term.Let{+q, +v, +f}:
      +of = Img.go(f, ids, refs, prims, upto, acc)
      +ov = Img.go(v, ids, refs, prims, Img.Out.at(of), Img.Out.cells(of))
      Img.node(U32.sub(Img.Out.at(ov), 1), T.let(), Img.quan(q), 1024, U32.max(Img.Out.fv(ov), Img.down(Img.Out.fv(of), 1)),
        Img.Out.at(ov), Img.Out.at(of), False{}, False{}, Img.Out.cells(ov))
    case Bk.Term.Typ{+x}:
      +ox = Img.go(x, ids, refs, prims, upto, acc)
      Img.node(U32.sub(Img.Out.at(ox), 1), 4, 0, 1024, Img.Out.fv(ox), Img.Out.at(ox), 0, True{}, False{},
        Img.Out.cells(ox))
    case Bk.Term.Min{+x, +y}:
      +oy = Img.go(y, ids, refs, prims, upto, acc)
      +ox = Img.go(x, ids, refs, prims, Img.Out.at(oy), Img.Out.cells(oy))
      Img.node(U32.sub(Img.Out.at(ox), 1), T.min(), 0, 1024, U32.max(Img.Out.fv(ox), Img.Out.fv(oy)),
        Img.Out.at(ox), Img.Out.at(oy), False{}, False{}, Img.Out.cells(ox))
    case Bk.Term.All{+q, +x, +y}:
      +oy = Img.go(y, ids, refs, prims, upto, acc)
      +ox = Img.go(x, ids, refs, prims, Img.Out.at(oy), Img.Out.cells(oy))
      Img.node(U32.sub(Img.Out.at(ox), 1), 6, Img.quan(q), 1024, U32.max(Img.Out.fv(ox), Img.down(Img.Out.fv(oy), 1)),
        Img.Out.at(ox), Img.Out.at(oy), True{}, False{}, Img.Out.cells(ox))
    case Bk.Term.Lam{+q, +f}:
      +of = Img.go(f, ids, refs, prims, upto, acc)
      Img.node(U32.sub(Img.Out.at(of), 1), T.lam(), Img.quan(q), 1024, Img.down(Img.Out.fv(of), 1), Img.Out.at(of), 0,
        True{}, False{}, Img.Out.cells(of))
    case Bk.Term.App{+q, +f, +x}:
      +ox = Img.go(x, ids, refs, prims, upto, acc)
      +of = Img.go(f, ids, refs, prims, Img.Out.at(ox), Img.Out.cells(ox))
      Img.node(U32.sub(Img.Out.at(of), 1), T.app(), Img.quan(q), 1024, U32.max(Img.Out.fv(of), Img.Out.fv(ox)),
        Img.Out.at(of), Img.Out.at(ox), False{}, False{}, Img.Out.cells(of))
    case Bk.Term.Sig{+q, +x, +y}:
      +oy = Img.go(y, ids, refs, prims, upto, acc)
      +ox = Img.go(x, ids, refs, prims, Img.Out.at(oy), Img.Out.cells(oy))
      Img.node(U32.sub(Img.Out.at(ox), 1), 9, Img.quan(q), 1024, U32.max(Img.Out.fv(ox), Img.down(Img.Out.fv(oy), 1)),
        Img.Out.at(ox), Img.Out.at(oy), True{}, False{}, Img.Out.cells(ox))
    case Bk.Term.Tup{+q, +x, +y}:
      Img.go.tup(Img.fold(t), upto, acc, a =>
        +oy = Img.go(y, ids, refs, prims, upto, a)
        +ox = Img.go(x, ids, refs, prims, Img.Out.at(oy), Img.Out.cells(oy))
        +dead = Bool.not(El.Quan.live(q))
        +v = (dead || Img.Out.value(ox)) && Img.Out.value(oy)
        +d = (dead || Img.Out.data(ox)) && Img.Out.data(oy)
        Img.node(U32.sub(Img.Out.at(ox), 1), T.tup(), Img.quan(q), Img.flags(v, d), U32.max(Img.Out.fv(ox), Img.Out.fv(oy)),
          Img.Out.at(ox), Img.Out.at(oy), v, d, Img.Out.cells(ox)))
    case Bk.Term.Prj{+h}:
      +oh = Img.go(h, ids, refs, prims, upto, acc)
      Img.node(U32.sub(Img.Out.at(oh), 1), T.prj(), 0, 1024, Img.Out.fv(oh), Img.Out.at(oh), 0, True{}, False{},
        Img.Out.cells(oh))
    case Bk.Term.Enu{_}:
      Img.node(U32.sub(upto, 1), 12, 0, 1024, 0, 0, 0, True{}, False{}, acc)
    case Bk.Term.Lab{+k}:
      Img.node(U32.sub(upto, 1), T.lab(), 0, 1536, 0, Img.trie.find(ids, k), 0, True{}, True{}, acc)
    case Bk.Term.Mat{+k, +h, +m}:
      +om = Img.go(m, ids, refs, prims, upto, acc)
      +oh = Img.go(h, ids, refs, prims, Img.Out.at(om), Img.Out.cells(om))
      +fv = U32.max(Img.Out.fv(oh), Img.Out.fv(om))
      +pat = U32.sub(Img.Out.at(oh), 1)
      +pcells = Img.cell(Img.header(T.pair(), 0, 1024, fv), Img.Out.at(oh), Img.Out.at(om), Img.Out.cells(oh))
      Img.node(U32.sub(pat, 1), T.mat(), 0, 1024, fv, Img.trie.find(ids, k), pat, True{}, False{}, pcells)
    case Bk.Term.Efq{}:
      Img.node(U32.sub(upto, 1), T.efq(), 0, 1024, 0, 0, 0, True{}, False{}, acc)
    case Bk.Term.Eql{+x, +y, +z}:
      +oz = Img.go(z, ids, refs, prims, upto, acc)
      +oy = Img.go(y, ids, refs, prims, Img.Out.at(oz), Img.Out.cells(oz))
      +pfv = U32.max(Img.Out.fv(oy), Img.Out.fv(oz))
      +pat = U32.sub(Img.Out.at(oy), 1)
      +pcells = Img.cell(Img.header(T.pair(), 0, 1024, pfv), Img.Out.at(oy), Img.Out.at(oz), Img.Out.cells(oy))
      +ox = Img.go(x, ids, refs, prims, pat, pcells)
      Img.node(U32.sub(Img.Out.at(ox), 1), 16, 0, 1024, U32.max(Img.Out.fv(ox), pfv),
        Img.Out.at(ox), pat, True{}, False{}, Img.Out.cells(ox))
    case Bk.Term.Rfl{}:
      Img.node(U32.sub(upto, 1), T.rfl(), 0, 1536, 0, 0, 0, True{}, True{}, acc)
    case Bk.Term.Rwt{+e, +p, +f}:
      +of = Img.go(f, ids, refs, prims, upto, acc)
      +op = Img.go(p, ids, refs, prims, Img.Out.at(of), Img.Out.cells(of))
      +pfv = U32.max(Img.down(Img.Out.fv(op), 2), Img.Out.fv(of))
      +pat = U32.sub(Img.Out.at(op), 1)
      +pcells = Img.cell(Img.header(T.rwt_pf(), 0, 1024, pfv), Img.Out.at(op), Img.Out.at(of), Img.Out.cells(op))
      +oe = Img.go(e, ids, refs, prims, pat, pcells)
      Img.node(U32.sub(Img.Out.at(oe), 1), T.rwt(), 0, 1024, U32.max(Img.Out.fv(oe), pfv),
        Img.Out.at(oe), pat, False{}, False{}, Img.Out.cells(oe))

def Img.names.tup(
  m: Maybe<&2, Cr.Cir.Cell>, acc: List<&2, List<&2, Word(8n)>>,
  more: List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>>
) -> List<&2, List<&2, Word(8n)>>:
  match m:
    case Some{_}:
      acc
    case None{}:
      more(acc)

# the names of the labels and λ-matches of t (skipping folded literals), then acc
def Img.names(+t: Bk.Term, acc: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Var{_}:
      acc
    case Bk.Term.Ref{_}:
      acc
    case Bk.Term.Ann{x, T}:
      Img.names(x, Img.names(T, acc))
    case Bk.Term.Let{_, v, f}:
      Img.names(v, Img.names(f, acc))
    case Bk.Term.Typ{q}:
      Img.names(q, acc)
    case Bk.Term.Min{a, b}:
      Img.names(a, Img.names(b, acc))
    case Bk.Term.All{_, A, B}:
      Img.names(A, Img.names(B, acc))
    case Bk.Term.Lam{_, f}:
      Img.names(f, acc)
    case Bk.Term.App{_, f, x}:
      Img.names(f, Img.names(x, acc))
    case Bk.Term.Sig{_, A, B}:
      Img.names(A, Img.names(B, acc))
    case Bk.Term.Tup{_, a, b}:
      Img.names.tup(Img.fold(t), acc, ac => Img.names(a, Img.names(b, ac)))
    case Bk.Term.Prj{h}:
      Img.names(h, acc)
    case Bk.Term.Enu{_}:
      acc
    case Bk.Term.Lab{k}:
      Con{k, acc}
    case Bk.Term.Mat{k, h, m}:
      Con{k, Img.names(h, Img.names(m, acc))}
    case Bk.Term.Efq{}:
      acc
    case Bk.Term.Eql{a, b, T}:
      Img.names(a, Img.names(b, Img.names(T, acc)))
    case Bk.Term.Rfl{}:
      acc
    case Bk.Term.Rwt{e, P, f}:
      Img.names(e, Img.names(P, Img.names(f, acc)))

# the names of the bodies of ds
def Img.names.defs(ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{_, _, v, _}, rest}:
      Img.names(v, Img.names.defs(rest))

# the names that the machine knows (N.*), in front of the book's
def Img.known(ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Con{Pg.Program.name.unit(), Con{Pg.Program.name.nil(), Con{Pg.Program.name.con(), Con{Pg.Program.name.wnil(),
    Con{Pg.Program.name.wcon(), Con{Pg.Program.name.true(), Con{Pg.Program.name.false(), Con{El.Quan.name(Bk.Quan.Q0{}),
    Con{El.Quan.name(Bk.Quan.Q1{}), Con{El.Quan.name(Bk.Quan.Q2{}), Con{Pg.Program.name.main(), Con{Img.name.u32(),
    Con{Img.name.zero(), Con{Img.name.succ(), Con{Img.name.lt(), Con{Img.name.eq(), Con{Img.name.gt(), ks}}}}}}}}}}}}}}}}}

# each def's name, first cell, and end cell, from the cell at
def Img.defs(ds: List<&2, Bk.Def>, +at: U32) -> List<&2, Img.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, _, v, _}, rest}:
      +upto = U32.add(at, Img.size(v))
      Con{Img.Def{k, at, upto}, Img.defs(rest, upto)}

def Img.str(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Sd.Byte.from_u32(x), Img.str(rest)}

def Img.trie.if(ok: Bool, then: Unit -> Img.Trie, other: Unit -> Img.Trie) -> Img.Trie:
  match ok:
    case True{}:
      then(Unit{})
    case False{}:
      other(Unit{})

def Img.quan_eq(a: Bk.Quan, b: Bk.Quan) -> Bool:
  match a b:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      True{}
    case _ _:
      False{}

def Img.names_eq(xs: List<&2, List<&2, Word(8n)>>, ys: List<&2, List<&2, Word(8n)>>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, xr} Con{y, yr}:
      Sd.Name.is_eq(x, y) && Img.names_eq(xr, yr)
    case _ _:
      False{}

def Img.term_eq(a: Bk.Term, b: Bk.Term) -> Bool:
  match a b:
    case Bk.Term.Var{i} Bk.Term.Var{j}:
      Nat.is_eq(i, j)
    case Bk.Term.Ref{k} Bk.Term.Ref{l}:
      Sd.Name.is_eq(k, l)
    case Bk.Term.Ann{x, T} Bk.Term.Ann{y, U}:
      Img.term_eq(x, y) && Img.term_eq(T, U)
    case Bk.Term.Let{p, v, f} Bk.Term.Let{q, w, g}:
      Img.quan_eq(p, q) && Img.term_eq(v, w) && Img.term_eq(f, g)
    case Bk.Term.Typ{x} Bk.Term.Typ{y}:
      Img.term_eq(x, y)
    case Bk.Term.Min{x, y} Bk.Term.Min{u, v}:
      Img.term_eq(x, u) && Img.term_eq(y, v)
    case Bk.Term.All{p, A, B} Bk.Term.All{q, C, D}:
      Img.quan_eq(p, q) && Img.term_eq(A, C) && Img.term_eq(B, D)
    case Bk.Term.Lam{p, f} Bk.Term.Lam{q, g}:
      Img.quan_eq(p, q) && Img.term_eq(f, g)
    case Bk.Term.App{p, f, x} Bk.Term.App{q, g, y}:
      Img.quan_eq(p, q) && Img.term_eq(f, g) && Img.term_eq(x, y)
    case Bk.Term.Sig{p, A, B} Bk.Term.Sig{q, C, D}:
      Img.quan_eq(p, q) && Img.term_eq(A, C) && Img.term_eq(B, D)
    case Bk.Term.Tup{p, x, y} Bk.Term.Tup{q, u, v}:
      Img.quan_eq(p, q) && Img.term_eq(x, u) && Img.term_eq(y, v)
    case Bk.Term.Prj{h} Bk.Term.Prj{g}:
      Img.term_eq(h, g)
    case Bk.Term.Enu{xs} Bk.Term.Enu{ys}:
      Img.names_eq(xs, ys)
    case Bk.Term.Lab{k} Bk.Term.Lab{l}:
      Sd.Name.is_eq(k, l)
    case Bk.Term.Mat{k, h, m} Bk.Term.Mat{l, g, n}:
      Sd.Name.is_eq(k, l) && Img.term_eq(h, g) && Img.term_eq(m, n)
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      True{}
    case Bk.Term.Eql{x, y, T} Bk.Term.Eql{u, v, U}:
      Img.term_eq(x, u) && Img.term_eq(y, v) && Img.term_eq(T, U)
    case Bk.Term.Rfl{} Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Rwt{e, P, f} Bk.Term.Rwt{d, Q, g}:
      Img.term_eq(e, d) && Img.term_eq(P, Q) && Img.term_eq(f, g)
    case _ _:
      False{}

def Img.bool_if(ok: Bool, then: Unit -> Bool) -> Bool:
  match ok:
    case True{}:
      then(Unit{})
    case False{}:
      False{}

def Img.has_body.of(m: Maybe<Bk.Def>, exp: Unit -> Bk.Term) -> Bool:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      Img.term_eq(v, exp(Unit{}))
    case None{}:
      False{}

# checks that the first def named k in ds (El.Book.get) has exact body exp
def Img.has_body(ds: List<&2, Bk.Def>, refs: Img.Trie, +k: List<&2, Word(8n)>, exp: Unit -> Bk.Term) -> Bool:
  Img.bool_if(U32.is_ne(Img.trie.find(refs, k), 0), _ => Img.has_body.of(El.Book.get(ds, k), exp))

def Img.prim.add_if(ok: Bool, +t: Img.Trie, +k: List<&2, Word(8n)>, +id: U32) -> Img.Trie:
  Img.trie.if(ok, _ => Img.trie.add(t, k, id), _ => t)

def Img.strip_prefix(xs: List<&2, Word(8n)>, pre: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match xs pre:
    case rest Nil{}:
      Some{rest}
    case Con{x, rs} Con{p, ps}:
      Img.maybe_if(List<&2, Word(8n)>, Sd.Byte.is_eq(p, x), _ => Img.strip_prefix(rs, ps), _ => None{})
    case _ _:
      None{}

# Expected BendTT ASTs for Base and Shared native primitives
# ----------------------------------------------------------

def Pt.v(i: Nat) -> Bk.Term:
  Bk.Term.Var{i}

def Pt.r(k: List<&2, Word(8n)>) -> Bk.Term:
  Bk.Term.Ref{k}

def Pt.l(k: List<&2, Word(8n)>) -> Bk.Term:
  Bk.Term.Lab{k}

def Pt.u() -> Bk.Term:
  Bk.Term.Lab{Pg.Program.name.unit()}

def Pt.lam(f: Bk.Term) -> Bk.Term:
  Bk.Term.Lam{Bk.Quan.Q1{}, f}

def Pt.lam0(f: Bk.Term) -> Bk.Term:
  Bk.Term.Lam{Bk.Quan.Q0{}, f}

def Pt.lam2(f: Bk.Term) -> Bk.Term:
  Bk.Term.Lam{Bk.Quan.Q2{}, f}

def Pt.app(f: Bk.Term, x: Bk.Term) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, f, x}

def Pt.app0(f: Bk.Term, x: Bk.Term) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q0{}, f, x}

def Pt.app2(f: Bk.Term, x: Bk.Term) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q2{}, f, x}

def Pt.app_2(f: Bk.Term, a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Pt.app(Pt.app(f, a), b)

def Pt.app_3(f: Bk.Term, a: Bk.Term, b: Bk.Term, c: Bk.Term) -> Bk.Term:
  Pt.app(Pt.app(Pt.app(f, a), b), c)

def Pt.tup(a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, a, b}

def Pt.c0(k: List<&2, Word(8n)>) -> Bk.Term:
  Pt.tup(Pt.l(k), Pt.u())

def Pt.c1(k: List<&2, Word(8n)>, a: Bk.Term) -> Bk.Term:
  Pt.tup(Pt.l(k), Pt.tup(a, Pt.u()))

def Pt.c2(k: List<&2, Word(8n)>, a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Pt.tup(Pt.l(k), Pt.tup(a, Pt.tup(b, Pt.u())))

def Pt.mu(h: Bk.Term) -> Bk.Term:
  Bk.Term.Mat{Pg.Program.name.unit(), h, Bk.Term.Efq{}}

def Pt.m1(k: List<&2, Word(8n)>, h: Bk.Term) -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{k, h, Bk.Term.Efq{}}}

def Pt.m2(k1: List<&2, Word(8n)>, h1: Bk.Term, k2: List<&2, Word(8n)>, h2: Bk.Term) -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{k1, h1, Bk.Term.Mat{k2, h2, Bk.Term.Efq{}}}}

def Pt.m_bool(hf: Bk.Term, ht: Bk.Term) -> Bk.Term:
  Pt.m2(Pg.Program.name.false(), Pt.mu(hf), Pg.Program.name.true(), Pt.mu(ht))

def Pt.m_nat(hz: Bk.Term, hs: Bk.Term) -> Bk.Term:
  Pt.m2(Img.name.zero(), Pt.mu(hz), Img.name.succ(), Bk.Term.Prj{Pt.lam(Pt.mu(hs))})

def Pt.m_nat2(hz: Bk.Term, hs: Bk.Term) -> Bk.Term:
  Pt.m2(Img.name.zero(), Pt.mu(hz), Img.name.succ(), Bk.Term.Prj{Pt.lam2(Pt.mu(hs))})

def Pt.m_wcon(h: Bk.Term) -> Bk.Term:
  Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Pt.lam(Bk.Term.Prj{Pt.lam(Pt.mu(h))})})

def Pt.m_wcon2(h: Bk.Term) -> Bk.Term:
  Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Pt.lam2(Bk.Term.Prj{Pt.lam2(Pt.mu(h))})})

def Pt.m_u32(h: Bk.Term) -> Bk.Term:
  Pt.m1(Img.name.u32(), Bk.Term.Prj{Pt.lam(Pt.mu(h))})

def Pt.m_u32_2(h: Bk.Term) -> Bk.Term:
  Pt.m1(Img.name.u32(), Bk.Term.Prj{Pt.lam2(Pt.mu(h))})

def Pt.nat(n: Nat) -> Bk.Term:
  match n:
    case 0n:
      Pt.c0(Img.name.zero())
    case 1n+p:
      Pt.c1(Img.name.succ(), Pt.nat(p))

def Pt.wzero(n: Nat) -> Bk.Term:
  match n:
    case 0n:
      Pt.c0(Pg.Program.name.wnil())
    case 1n+p:
      Pt.c2(Pg.Program.name.wcon(), Pt.c0(Pg.Program.name.false()), Pt.wzero(p))

def Pt.cmp_is(k: List<&2, Word(8n)>, hit: List<&2, Word(8n)>, miss: List<&2, Word(8n)>) -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{k, Pt.mu(Pt.c0(hit)), Pt.lam(Pt.lam(Pt.c0(miss)))}}

def Pt.u32_un(op: List<&2, Word(8n)>) -> Bk.Term:
  Pt.m_u32(Pt.c1(Img.name.u32(), Pt.app_2(Pt.r(op), Pt.nat(32n), Pt.v(0n))))

def Pt.u32_bin(op: List<&2, Word(8n)>) -> Bk.Term:
  Pt.m_u32(Pt.m_u32(Pt.c1(Img.name.u32(), Pt.app_3(Pt.r(op), Pt.nat(32n), Pt.v(1n), Pt.v(0n)))))

def Pt.word_bin(self_k: List<&2, Word(8n)>, bop: List<&2, Word(8n)>) -> Bk.Term:
  Pt.m_nat(Pt.lam(Pt.lam(Pt.c0(Pg.Program.name.wnil()))),
    Pt.m_wcon(Pt.m_wcon(Pt.c2(Pg.Program.name.wcon(),
      Pt.app_2(Pt.r(bop), Pt.v(3n), Pt.v(1n)),
      Pt.app_3(Pt.r(self_k), Pt.v(4n), Pt.v(2n), Pt.v(0n))))))

def Pt.rel(cmp_k: List<&2, Word(8n)>, ck: List<&2, Word(8n)>) -> Bk.Term:
  Pt.lam(Pt.lam(Pt.app(Pt.r(ck), Pt.app_2(Pt.r(cmp_k), Pt.v(1n), Pt.v(0n)))))

def Pt.u32_shn(step: List<&2, Word(8n)>, self_k: List<&2, Word(8n)>) -> Bk.Term:
  Pt.lam2(Pt.m_nat(Pt.v(0n), Pt.app(Pt.r(step), Pt.app_2(Pt.r(self_k), Pt.v(1n), Pt.v(0n)))))

def Pt.word_addsub(flag: List<&2, Word(8n)>, carry: List<&2, Word(8n)>, k_adc: List<&2, Word(8n)>,
  k_wadc: List<&2, Word(8n)>, k_word: List<&2, Word(8n)>) -> Bk.Term:
  Pt.lam(Pt.lam(Pt.lam(Bk.Term.Ann{
    Pt.app_3(Pt.app_3(Pt.r(k_adc), Pt.v(2n), Pt.v(1n), Pt.v(0n)), Pt.c0(flag), Pt.c0(k_wadc), Pt.c0(carry)),
    Pt.app(Pt.r(k_word), Pt.v(2n))})))

def Pt.adc_arm(flag: List<&2, Word(8n)>, b_arg: Bk.Term, k_adc: List<&2, Word(8n)>,
  k_wadc: List<&2, Word(8n)>, k_wcon: List<&2, Word(8n)>, k_fa: List<&2, Word(8n)>, k_word: List<&2, Word(8n)>) -> Bk.Term:
  Pt.mu(Pt.lam(Bk.Term.Ann{
    Pt.app_3(Pt.app_3(Pt.r(k_adc), Pt.v(5n), Pt.v(3n), Pt.v(1n)), Pt.c0(flag),
      Pt.c1(k_wcon, Pt.c0(k_wadc)),
      Pt.app2(Pt.app2(Pt.app(Pt.r(k_fa), Pt.v(4n)), b_arg), Pt.v(0n))),
    Pt.app(Pt.r(k_word), Pt.c1(Img.name.succ(), Pt.v(5n)))}))

def Pt.word_adc_group(+k_adc: List<&2, Word(8n)>, +k_wadc: List<&2, Word(8n)>, +k_wcon: List<&2, Word(8n)>,
  +k_fa: List<&2, Word(8n)>, +k_bnot: List<&2, Word(8n)>, +k_word: List<&2, Word(8n)>, k_tup: List<&2, Word(8n)>) -> Bk.Term:
  +arm_f = Pt.adc_arm(Pg.Program.name.false(), Pt.v(2n), k_adc, k_wadc, k_wcon, k_fa, k_word)
  +arm_t = Pt.adc_arm(Pg.Program.name.true(), Pt.app(Pt.r(k_bnot), Pt.v(2n)), k_adc, k_wadc, k_wcon, k_fa, k_word)
  +br_adc = Pt.mu(Pt.lam(Pt.lam(Pt.lam(Pt.lam(Pt.lam(
    Pt.app_2(Pt.app_3(
      Pt.m_nat2(Pt.lam(Pt.lam(Pt.lam(Pt.lam(Pt.c0(Pg.Program.name.wnil()))))),
        Pt.m_wcon2(Pt.m_wcon2(Pt.m2(Pg.Program.name.false(), arm_f, Pg.Program.name.true(), arm_t)))),
      Pt.v(4n), Pt.v(3n), Pt.v(2n)), Pt.v(1n), Pt.v(0n))))))))
  +br_con : Bk.Term = Bk.Term.Prj{Pt.m1(k_wadc, Pt.mu(Pt.mu(Pt.lam(Pt.lam(Pt.lam(Pt.lam(Pt.lam(
    Pt.app(Pt.m1(k_tup, Bk.Term.Prj{Pt.lam(Bk.Term.Prj{Pt.lam(Pt.mu(
      Pt.c2(Pg.Program.name.wcon(), Pt.v(1n), Bk.Term.Ann{
        Pt.app_3(Pt.app_3(Pt.r(k_adc), Pt.v(6n), Pt.v(5n), Pt.v(4n)), Pt.v(3n), Pt.c0(k_wadc), Pt.v(0n)),
        Pt.app(Pt.r(k_word), Pt.v(6n))})))})}), Pt.v(0n))))))))))}
  Pt.lam(Pt.lam(Pt.lam(Pt.lam(Pt.lam(
    Pt.app_2(Pt.app_3(Pt.m2(k_wadc, br_adc, k_wcon, br_con), Pt.v(0n), Pt.v(4n), Pt.v(3n)), Pt.v(2n), Pt.v(1n)))))))

def Pt.word_low(k_self: List<&2, Word(8n)>) -> Bk.Term:
  Pt.m_nat(Pt.lam(Pt.lam(Pt.c0(Pg.Program.name.wnil()))),
    Pt.lam(Pt.m_wcon(Pt.c2(Pg.Program.name.wcon(), Pt.v(1n), Pt.app_3(Pt.r(k_self), Pt.v(3n), Pt.v(2n), Pt.v(0n))))))

def Pt.word_pad(k_self: List<&2, Word(8n)>, k_wzero: List<&2, Word(8n)>) -> Bk.Term:
  Pt.m_nat(Pt.lam(Pt.lam(Pt.app(Pt.r(k_wzero), Pt.v(1n)))),
    Pt.lam(Pt.m_wcon(Pt.c2(Pg.Program.name.wcon(), Pt.v(1n), Pt.app_3(Pt.r(k_self), Pt.v(3n), Pt.v(2n), Pt.v(0n))))))

def Pt.byte_from_u32(k_wlow: List<&2, Word(8n)>) -> Bk.Term:
  Pt.m_u32(Pt.app_3(Pt.r(k_wlow), Pt.nat(8n), Pt.nat(24n), Pt.v(0n)))

def Pt.byte_to_u32(k_wpad: List<&2, Word(8n)>) -> Bk.Term:
  Pt.lam(Pt.c1(Img.name.u32(), Pt.app_3(Pt.r(k_wpad), Pt.nat(8n), Pt.nat(24n), Pt.v(0n))))

def Pt.byte_is_eq(k_ceq: List<&2, Word(8n)>, k_wcmp: List<&2, Word(8n)>) -> Bk.Term:
  Pt.lam(Pt.lam(Pt.app(Pt.r(k_ceq), Pt.app_3(Pt.r(k_wcmp), Pt.nat(8n), Pt.v(1n), Pt.v(0n)))))

def Pt.name_is_eq(k_band: List<&2, Word(8n)>, k_beq: List<&2, Word(8n)>, k_self: List<&2, Word(8n)>) -> Bk.Term:
  Pt.m2(
    Pg.Program.name.nil(), Pt.mu(Bk.Term.Prj{Bk.Term.Mat{Pg.Program.name.nil(), Pt.mu(Pt.c0(Pg.Program.name.true())),
      Pt.lam(Pt.lam(Pt.c0(Pg.Program.name.false())))}}),
    Pg.Program.name.con(), Bk.Term.Prj{Pt.lam(Bk.Term.Prj{Pt.lam(Pt.mu(
      Bk.Term.Prj{Bk.Term.Mat{Pg.Program.name.con(), Bk.Term.Prj{Pt.lam(Bk.Term.Prj{Pt.lam(Pt.mu(
        Pt.app_2(Pt.r(k_band), Pt.app_2(Pt.r(k_beq), Pt.v(3n), Pt.v(1n)), Pt.app_2(Pt.r(k_self), Pt.v(2n), Pt.v(0n)))))})},
        Pt.lam(Pt.lam(Pt.c0(Pg.Program.name.false())))}}))})})

def Img.pre.u32() -> List<&2, U32>:
  [85, 51, 50, 46]

def Img.pre.nat() -> List<&2, U32>:
  [78, 97, 116, 46]

def Img.pre.bool() -> List<&2, U32>:
  [66, 111, 111, 108, 46]

def Img.pre.word() -> List<&2, U32>:
  [87, 111, 114, 100, 46]

def Img.pre.cmp() -> List<&2, U32>:
  [67, 109, 112, 46, 105, 115, 95, 95]

def Img.pref(pre: List<&2, U32>, suf: List<&2, U32>) -> List<&2, Word(8n)>:
  Img.str(List.append(&2, U32, pre, suf))

def Img.prims.shared.on_from(
  m: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +refs: Img.Trie, +t: Img.Trie,
  +k: List<&2, Word(8n)>, s_wlow: List<&2, Word(8n)>, more: Unit -> Img.Trie
) -> Img.Trie:
  match m:
    case Some{rp}:
      +kwlow = List.append(&2, Word(8n), List.reverse(&2, Word(8n), rp), s_wlow)
      +ok = Img.bool_if(Img.has_body(ds, refs, kwlow, _ => Pt.word_low(kwlow)),
        _ => Img.has_body(ds, refs, k, _ => Pt.byte_from_u32(kwlow)))
      Img.prim.add_if(ok, t, k, P.byte_from_u32())
    case None{}:
      more(Unit{})

def Img.prims.shared.on_to(
  m: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +refs: Img.Trie, +t: Img.Trie,
  +k: List<&2, Word(8n)>, ok_wzero: Bool, k_wzero: List<&2, Word(8n)>, s_wpad: List<&2, Word(8n)>, more: Unit -> Img.Trie
) -> Img.Trie:
  match m:
    case Some{rp}:
      +kwpad = List.append(&2, Word(8n), List.reverse(&2, Word(8n), rp), s_wpad)
      +ok = Img.bool_if(ok_wzero, _ => Img.bool_if(Img.has_body(ds, refs, kwpad, _ => Pt.word_pad(kwpad, k_wzero)),
        _ => Img.has_body(ds, refs, k, _ => Pt.byte_to_u32(kwpad))))
      Img.prim.add_if(ok, t, k, P.byte_to_u32())
    case None{}:
      more(Unit{})

def Img.prims.shared.on_beq(
  m: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +refs: Img.Trie, +t: Img.Trie,
  +k: List<&2, Word(8n)>, ok_beq_deps: Bool, k_ceq: List<&2, Word(8n)>, k_wcmp: List<&2, Word(8n)>, more: Unit -> Img.Trie
) -> Img.Trie:
  match m:
    case Some{_}:
      +ok = Img.bool_if(ok_beq_deps, _ => Img.has_body(ds, refs, k, _ => Pt.byte_is_eq(k_ceq, k_wcmp)))
      Img.prim.add_if(ok, t, k, P.byte_is_eq())
    case None{}:
      more(Unit{})

def Img.prims.shared.on_neq(
  m: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +refs: Img.Trie, +t: Img.Trie,
  +k: List<&2, Word(8n)>, ok_neq_deps: Bool, k_band: List<&2, Word(8n)>, k_ceq: List<&2, Word(8n)>,
  k_wcmp: List<&2, Word(8n)>, s_beq: List<&2, Word(8n)>
) -> Img.Trie:
  match m:
    case Some{rp}:
      +kbeq = List.append(&2, Word(8n), List.reverse(&2, Word(8n), rp), s_beq)
      +ok = Img.bool_if(ok_neq_deps, _ => Img.bool_if(Img.has_body(ds, refs, kbeq, _ => Pt.byte_is_eq(k_ceq, k_wcmp)),
        _ => Img.has_body(ds, refs, k, _ => Pt.name_is_eq(k_band, kbeq, k))))
      Img.prim.add_if(ok, t, k, P.name_is_eq())
    case None{}:
      t

def Img.prims.shared(
  cur: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +refs: Img.Trie, +t: Img.Trie,
  +ok_wzero: Bool, +ok_beq_deps: Bool, +ok_neq_deps: Bool,
  +k_wzero: List<&2, Word(8n)>, +k_band: List<&2, Word(8n)>, +k_ceq: List<&2, Word(8n)>, +k_wcmp: List<&2, Word(8n)>,
  +s_wlow: List<&2, Word(8n)>, +s_wpad: List<&2, Word(8n)>, +s_beq: List<&2, Word(8n)>,
  +r_from: List<&2, Word(8n)>, +r_to: List<&2, Word(8n)>, +r_beq: List<&2, Word(8n)>, +r_neq: List<&2, Word(8n)>
) -> Img.Trie:
  match cur:
    case Nil{}:
      t
    case Con{Bk.Def{+k, _, _, _}, rest}:
      +rk = List.reverse(&2, Word(8n), k)
      +t1 = Img.prims.shared.on_from(Img.strip_prefix(rk, r_from), ds, refs, t, k, s_wlow, _ =>
        Img.prims.shared.on_to(Img.strip_prefix(rk, r_to), ds, refs, t, k, ok_wzero, k_wzero, s_wpad, _ =>
        Img.prims.shared.on_beq(Img.strip_prefix(rk, r_beq), ds, refs, t, k, ok_beq_deps, k_ceq, k_wcmp, _ =>
        Img.prims.shared.on_neq(Img.strip_prefix(rk, r_neq), ds, refs, t, k, ok_neq_deps, k_band, k_ceq, k_wcmp, s_beq))))
      Img.prims.shared(rest, ds, refs, t1, ok_wzero, ok_beq_deps, ok_neq_deps,
        k_wzero, k_band, k_ceq, k_wcmp, s_wlow, s_wpad, s_beq, r_from, r_to, r_beq, r_neq)

# build the trie of verified native primitives present in the book (exact body + transitive helpers)
def Img.prims(+ds: List<&2, Bk.Def>, +refs: Img.Trie) -> Img.Trie:
  +u = Img.pre.u32()
  +n = Img.pre.nat()
  +bl = Img.pre.bool()
  +wd = Img.pre.word()
  +cp = Img.pre.cmp()

  # Bool primitives & helpers
  +k_bnot = Img.pref(bl, [110, 111, 116])
  +k_band = Img.pref(bl, [97, 110, 100])
  +k_bor = Img.pref(bl, [111, 114])
  +k_bxor = Img.pref(bl, [120, 111, 114])
  +k_bcmp = Img.pref(bl, [99, 109, 112])
  +k_bfa = Img.pref(bl, [102, 117, 108, 108, 95, 95, 97, 100, 100])
  +k_bpick = Img.pref(bl, [112, 105, 99, 107])
  +ok_bnot = Img.has_body(ds, refs, k_bnot, _ => Pt.m_bool(Pt.c0(Pg.Program.name.true()), Pt.c0(Pg.Program.name.false())))
  +ok_band = Img.has_body(ds, refs, k_band, _ => Pt.m_bool(Pt.lam(Pt.c0(Pg.Program.name.false())), Pt.lam(Pt.v(0n))))
  +ok_bor = Img.has_body(ds, refs, k_bor, _ => Pt.m_bool(Pt.lam(Pt.v(0n)), Pt.lam(Pt.c0(Pg.Program.name.true()))))
  +ok_bxor = Img.bool_if(ok_bnot, _ => Img.has_body(ds, refs, k_bxor, _ => Pt.m_bool(Pt.lam(Pt.v(0n)), Pt.lam(Pt.app(Pt.r(k_bnot), Pt.v(0n))))))
  +ok_bcmp = Img.has_body(ds, refs, k_bcmp, _ => Pt.m_bool(
    Pt.m_bool(Pt.c0(Img.name.eq()), Pt.c0(Img.name.lt())),
    Pt.m_bool(Pt.c0(Img.name.gt()), Pt.c0(Img.name.eq()))))
  +ok_bfa = Img.bool_if(ok_bxor && ok_band && ok_bor, _ => Img.has_body(ds, refs, k_bfa, _ =>
    +ktup = Img.str([84, 117, 112, 108, 101])
    Pt.m_bool(
      Pt.lam2(Pt.lam2(Pt.c2(ktup, Pt.app_2(Pt.r(k_bxor), Pt.v(1n), Pt.v(0n)), Pt.app_2(Pt.r(k_band), Pt.v(1n), Pt.v(0n))))),
      Pt.lam2(Pt.lam2(Pt.c2(ktup, Pt.app(Pt.r(k_bnot), Pt.app_2(Pt.r(k_bxor), Pt.v(1n), Pt.v(0n))), Pt.app_2(Pt.r(k_bor), Pt.v(1n), Pt.v(0n))))))))
  +ok_bpick = Img.has_body(ds, refs, k_bpick, _ => Pt.lam0(Pt.m_bool(Pt.lam(Pt.lam(Pt.v(0n))), Pt.lam(Pt.lam(Pt.v(1n))))))

  # Cmp helpers
  +k_ceq = Img.pref(cp, [101, 113])
  +k_clt = Img.pref(cp, [108, 116])
  +k_cle = Img.pref(cp, [108, 101])
  +k_cgt = Img.pref(cp, [103, 116])
  +k_cge = Img.pref(cp, [103, 101])
  +ok_ceq = Img.has_body(ds, refs, k_ceq, _ => Pt.cmp_is(Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false()))
  +ok_clt = Img.has_body(ds, refs, k_clt, _ => Pt.cmp_is(Img.name.lt(), Pg.Program.name.true(), Pg.Program.name.false()))
  +ok_cle = Img.has_body(ds, refs, k_cle, _ => Pt.cmp_is(Img.name.gt(), Pg.Program.name.false(), Pg.Program.name.true()))
  +ok_cgt = Img.has_body(ds, refs, k_cgt, _ => Pt.cmp_is(Img.name.gt(), Pg.Program.name.true(), Pg.Program.name.false()))
  +ok_cge = Img.has_body(ds, refs, k_cge, _ => Pt.cmp_is(Img.name.lt(), Pg.Program.name.false(), Pg.Program.name.true()))

  # Nat primitives & helpers
  +k_ndbl = Img.pref(n, [100, 111, 117, 98, 108, 101])
  +k_nadd = Img.pref(n, [97, 100, 100])
  +k_nsub = Img.pref(n, [115, 117, 98])
  +k_ncmp = Img.pref(n, [99, 109, 112])
  +k_neq = Img.pref(n, [105, 115, 95, 95, 101, 113])
  +k_nlt = Img.pref(n, [105, 115, 95, 95, 108, 116])
  +k_nge = Img.pref(n, [105, 115, 95, 95, 103, 101])
  +k_nmax = Img.pref(n, [109, 97, 120])
  +ok_ndbl = Img.has_body(ds, refs, k_ndbl, _ =>
    Pt.m_nat(Pt.c0(Img.name.zero()), Pt.c1(Img.name.succ(), Pt.c1(Img.name.succ(), Pt.app(Pt.r(k_ndbl), Pt.v(0n))))))
  +ok_nadd = Img.has_body(ds, refs, k_nadd, _ =>
    Pt.m_nat(Pt.lam(Pt.v(0n)), Pt.lam(Pt.c1(Img.name.succ(), Pt.app_2(Pt.r(k_nadd), Pt.v(1n), Pt.v(0n))))))
  +ok_nsub = Img.has_body(ds, refs, k_nsub, _ =>
    Pt.m_nat2(Pt.lam(Pt.c0(Img.name.zero())), Pt.m_nat(Pt.c1(Img.name.succ(), Pt.v(0n)), Pt.app_2(Pt.r(k_nsub), Pt.v(1n), Pt.v(0n)))))
  +ok_ncmp = Img.has_body(ds, refs, k_ncmp, _ => Pt.m_nat(
    Pt.m_nat(Pt.c0(Img.name.eq()), Pt.c0(Img.name.lt())),
    Pt.m_nat(Pt.c0(Img.name.gt()), Pt.app_2(Pt.r(k_ncmp), Pt.v(1n), Pt.v(0n)))))
  +ok_neq = Img.bool_if(ok_ncmp && ok_ceq, _ => Img.has_body(ds, refs, k_neq, _ => Pt.rel(k_ncmp, k_ceq)))
  +ok_nlt = Img.bool_if(ok_ncmp && ok_clt, _ => Img.has_body(ds, refs, k_nlt, _ => Pt.rel(k_ncmp, k_clt)))
  +ok_nge = Img.bool_if(ok_ncmp && ok_cge, _ => Img.has_body(ds, refs, k_nge, _ => Pt.rel(k_ncmp, k_cge)))
  +ok_nmax = Img.has_body(ds, refs, k_nmax, _ =>
    Pt.m_nat2(Pt.lam2(Pt.v(0n)), Pt.m_nat2(Pt.c1(Img.name.succ(), Pt.v(0n)), Pt.c1(Img.name.succ(), Pt.app2(Pt.app2(Pt.r(k_nmax), Pt.v(1n)), Pt.v(0n))))))

  # Word helpers & Word.to_nat
  +k_wzero = Img.pref(wd, [122, 101, 114, 111])
  +k_wnot = Img.pref(wd, [110, 111, 116])
  +k_wand = Img.pref(wd, [97, 110, 100])
  +k_wor = Img.pref(wd, [111, 114])
  +k_wshlp = Img.pref(wd, [115, 104, 108, 46, 112, 117, 116])
  +k_wshl = Img.pref(wd, [115, 104, 108])
  +k_wshrp = Img.pref(wd, [115, 104, 114, 46, 112, 97, 100])
  +k_wshr = Img.pref(wd, [115, 104, 114])
  +k_wcmpf = Img.pref(wd, [99, 109, 112, 46, 102, 105, 110])
  +k_wcmp = Img.pref(wd, [99, 109, 112])
  +k_winc = Img.pref(wd, [105, 110, 99])
  +k_wadcg = Img.pref(wd, [97, 100, 99, 46, 103, 114, 111, 117, 112])
  +k_wadd = Img.pref(wd, [97, 100, 100])
  +k_wsub = Img.pref(wd, [115, 117, 98])
  +k_wtnat = Img.pref(wd, [116, 111, 95, 95, 110, 97, 116])
  +k_word = Img.str([87, 111, 114, 100])
  +k_wadc = Img.pref(wd, [97, 100, 99])
  +k_wadcc = Img.pref(wd, [97, 100, 99, 46, 99, 111, 110])

  +ok_wzero = Img.has_body(ds, refs, k_wzero, _ =>
    Pt.m_nat(Pt.c0(Pg.Program.name.wnil()), Pt.c2(Pg.Program.name.wcon(), Pt.c0(Pg.Program.name.false()), Pt.app(Pt.r(k_wzero), Pt.v(0n)))))
  +ok_wnot = Img.bool_if(ok_bnot, _ => Img.has_body(ds, refs, k_wnot, _ =>
    Pt.m_nat(Pt.lam(Pt.c0(Pg.Program.name.wnil())),
      Pt.m_wcon(Pt.c2(Pg.Program.name.wcon(), Pt.app(Pt.r(k_bnot), Pt.v(1n)), Pt.app_2(Pt.r(k_wnot), Pt.v(2n), Pt.v(0n)))))))
  +ok_wand = Img.bool_if(ok_band, _ => Img.has_body(ds, refs, k_wand, _ => Pt.word_bin(k_wand, k_band)))
  +ok_wor = Img.bool_if(ok_bor, _ => Img.has_body(ds, refs, k_wor, _ => Pt.word_bin(k_wor, k_bor)))
  +ok_wshlp = Img.has_body(ds, refs, k_wshlp, _ =>
    Pt.m_nat(Pt.lam(Pt.lam(Pt.c0(Pg.Program.name.wnil()))),
      Pt.lam(Pt.m_wcon(Pt.c2(Pg.Program.name.wcon(), Pt.v(2n), Pt.app_3(Pt.r(k_wshlp), Pt.v(3n), Pt.v(1n), Pt.v(0n)))))))
  +ok_wshl = Img.bool_if(ok_wshlp, _ => Img.has_body(ds, refs, k_wshl, _ =>
    Pt.m_nat(Pt.lam(Pt.c0(Pg.Program.name.wnil())),
      Pt.m_wcon(Pt.c2(Pg.Program.name.wcon(), Pt.c0(Pg.Program.name.false()), Pt.app_3(Pt.r(k_wshlp), Pt.v(2n), Pt.v(1n), Pt.v(0n)))))))
  +ok_wshrp = Img.has_body(ds, refs, k_wshrp, _ =>
    Pt.m_nat(Pt.lam(Pt.c2(Pg.Program.name.wcon(), Pt.c0(Pg.Program.name.false()), Pt.v(0n))),
      Pt.m_wcon(Pt.c2(Pg.Program.name.wcon(), Pt.v(1n), Pt.app_2(Pt.r(k_wshrp), Pt.v(2n), Pt.v(0n))))))
  +ok_wshr = Img.bool_if(ok_wshrp, _ => Img.has_body(ds, refs, k_wshr, _ =>
    Pt.m_nat(Pt.lam(Pt.c0(Pg.Program.name.wnil())),
      Pt.m_wcon(Pt.app_2(Pt.r(k_wshrp), Pt.v(2n), Pt.v(0n))))))
  +ok_wcmpf = Img.bool_if(ok_bcmp, _ => Img.has_body(ds, refs, k_wcmpf, _ =>
    Pt.lam(Pt.lam(Bk.Term.Prj{Bk.Term.Mat{Img.name.lt(), Pt.mu(Pt.c0(Img.name.lt())),
      Bk.Term.Mat{Img.name.eq(), Pt.mu(Pt.app_2(Pt.r(k_bcmp), Pt.v(1n), Pt.v(0n))),
        Bk.Term.Mat{Img.name.gt(), Pt.mu(Pt.c0(Img.name.gt())), Bk.Term.Efq{}}}}}))))
  +ok_wcmp = Img.bool_if(ok_wcmpf, _ => Img.has_body(ds, refs, k_wcmp, _ =>
    Pt.m_nat(Pt.lam(Pt.lam(Pt.c0(Img.name.eq()))),
      Pt.m_wcon(Pt.m_wcon(Pt.app_3(Pt.r(k_wcmpf), Pt.v(3n), Pt.v(1n), Pt.app_3(Pt.r(k_wcmp), Pt.v(4n), Pt.v(2n), Pt.v(0n))))))))
  +ok_winc = Img.has_body(ds, refs, k_winc, _ =>
    Pt.m_nat(Pt.lam(Pt.c0(Pg.Program.name.wnil())),
      Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Pt.m_bool(
        Bk.Term.Prj{Pt.lam(Pt.mu(Pt.c2(Pg.Program.name.wcon(), Pt.c0(Pg.Program.name.true()), Pt.v(0n))))},
        Bk.Term.Prj{Pt.lam(Pt.mu(Pt.c2(Pg.Program.name.wcon(), Pt.c0(Pg.Program.name.false()), Pt.app_2(Pt.r(k_winc), Pt.v(1n), Pt.v(0n)))))})})))
  +ok_wadcg = Img.bool_if(ok_bfa, _ => Img.has_body(ds, refs, k_wadcg, _ =>
    Pt.word_adc_group(k_wadcg, k_wadc, k_wadcc, k_bfa, k_bnot, k_word, Img.str([84, 117, 112, 108, 101]))))
  +ok_wadd = Img.bool_if(ok_wadcg, _ => Img.has_body(ds, refs, k_wadd, _ =>
    Pt.word_addsub(Pg.Program.name.false(), Pg.Program.name.false(), k_wadcg, k_wadc, k_word)))
  +ok_wsub = Img.bool_if(ok_wadcg, _ => Img.has_body(ds, refs, k_wsub, _ =>
    Pt.word_addsub(Pg.Program.name.true(), Pg.Program.name.true(), k_wadcg, k_wadc, k_word)))
  +ok_wtnat = Img.bool_if(ok_ndbl, _ => Img.has_body(ds, refs, k_wtnat, _ =>
    Pt.m_nat2(Pt.lam(Pt.c0(Img.name.zero())),
      Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Pt.m_bool(
        Bk.Term.Prj{Pt.lam(Pt.mu(Pt.app(Pt.r(k_ndbl), Pt.app_2(Pt.r(k_wtnat), Pt.v(1n), Pt.v(0n)))))},
        Bk.Term.Prj{Pt.lam(Pt.mu(Pt.c1(Img.name.succ(), Pt.app(Pt.r(k_ndbl), Pt.app_2(Pt.r(k_wtnat), Pt.v(1n), Pt.v(0n))))))})}))))

  # U32 primitives & helpers
  +k_ulit0 = Img.pref(u, [108, 105, 116, 48])
  +k_uinc = Img.pref(u, [105, 110, 99])
  +k_ushl = Img.pref(u, [115, 104, 108])
  +k_ushr = Img.pref(u, [115, 104, 114])
  +k_unot = Img.pref(u, [110, 111, 116])
  +k_uzero = Img.pref(u, [105, 115, 95, 95, 122, 101, 114, 111])
  +k_ufnat = Img.pref(u, [102, 114, 111, 109, 95, 95, 110, 97, 116])
  +k_utnat = Img.pref(u, [116, 111, 95, 95, 110, 97, 116])
  +k_uadd = Img.pref(u, [97, 100, 100])
  +k_usub = Img.pref(u, [115, 117, 98])
  +k_uand = Img.pref(u, [97, 110, 100])
  +k_uor = Img.pref(u, [111, 114])
  +k_umax = Img.pref(u, [109, 97, 120])
  +k_ushln = Img.pref(u, [115, 104, 108, 110])
  +k_ushrn = Img.pref(u, [115, 104, 114, 110])
  +k_ucmp = Img.pref(u, [99, 109, 112])
  +k_ueq = Img.pref(u, [105, 115, 95, 95, 101, 113])
  +k_une = Img.pref(u, [105, 115, 95, 95, 110, 101])
  +k_ult = Img.pref(u, [105, 115, 95, 95, 108, 116])
  +k_ule = Img.pref(u, [105, 115, 95, 95, 108, 101])
  +k_ugt = Img.pref(u, [105, 115, 95, 95, 103, 116])
  +k_uge = Img.pref(u, [105, 115, 95, 95, 103, 101])

  +ok_ulit0 = Img.has_body(ds, refs, k_ulit0, _ => Pt.c1(Img.name.u32(), Pt.wzero(32n)))
  +ok_uinc = Img.bool_if(ok_winc, _ => Img.has_body(ds, refs, k_uinc, _ => Pt.u32_un(k_winc)))
  +ok_ushl = Img.bool_if(ok_wshl, _ => Img.has_body(ds, refs, k_ushl, _ => Pt.u32_un(k_wshl)))
  +ok_ushr = Img.bool_if(ok_wshr, _ => Img.has_body(ds, refs, k_ushr, _ => Pt.u32_un(k_wshr)))
  +ok_unot = Img.bool_if(ok_wnot, _ => Img.has_body(ds, refs, k_unot, _ => Pt.u32_un(k_wnot)))
  +ok_ufnat = Img.bool_if(ok_uinc && ok_ulit0, _ => Img.has_body(ds, refs, k_ufnat, _ =>
    Pt.m_nat(Pt.r(k_ulit0), Pt.app(Pt.r(k_uinc), Pt.app(Pt.r(k_ufnat), Pt.v(0n))))))
  +ok_utnat = Img.bool_if(ok_wtnat, _ => Img.has_body(ds, refs, k_utnat, _ =>
    Pt.m_u32(Pt.app_2(Pt.r(k_wtnat), Pt.nat(32n), Pt.v(0n)))))
  +ok_uadd = Img.bool_if(ok_wadd, _ => Img.has_body(ds, refs, k_uadd, _ => Pt.u32_bin(k_wadd)))
  +ok_usub = Img.bool_if(ok_wsub, _ => Img.has_body(ds, refs, k_usub, _ => Pt.u32_bin(k_wsub)))
  +ok_uand = Img.bool_if(ok_wand, _ => Img.has_body(ds, refs, k_uand, _ => Pt.u32_bin(k_wand)))
  +ok_uor = Img.bool_if(ok_wor, _ => Img.has_body(ds, refs, k_uor, _ => Pt.u32_bin(k_wor)))
  +ok_ushln = Img.bool_if(ok_ushl, _ => Img.has_body(ds, refs, k_ushln, _ => Pt.u32_shn(k_ushl, k_ushln)))
  +ok_ushrn = Img.bool_if(ok_ushr, _ => Img.has_body(ds, refs, k_ushrn, _ => Pt.u32_shn(k_ushr, k_ushrn)))
  +ok_ucmp = Img.bool_if(ok_wcmp, _ => Img.has_body(ds, refs, k_ucmp, _ =>
    Pt.m_u32(Pt.m_u32(Pt.app_3(Pt.r(k_wcmp), Pt.nat(32n), Pt.v(1n), Pt.v(0n))))))
  +ok_ueq = Img.bool_if(ok_ucmp && ok_ceq, _ => Img.has_body(ds, refs, k_ueq, _ => Pt.rel(k_ucmp, k_ceq)))
  +ok_une = Img.bool_if(ok_ucmp && ok_ceq && ok_bnot, _ => Img.has_body(ds, refs, k_une, _ =>
    Pt.lam(Pt.lam(Pt.app(Pt.r(k_bnot), Pt.app(Pt.r(k_ceq), Pt.app_2(Pt.r(k_ucmp), Pt.v(1n), Pt.v(0n))))))))
  +ok_ult = Img.bool_if(ok_ucmp && ok_clt, _ => Img.has_body(ds, refs, k_ult, _ => Pt.rel(k_ucmp, k_clt)))
  +ok_ule = Img.bool_if(ok_ucmp && ok_cle, _ => Img.has_body(ds, refs, k_ule, _ => Pt.rel(k_ucmp, k_cle)))
  +ok_ugt = Img.bool_if(ok_ucmp && ok_cgt, _ => Img.has_body(ds, refs, k_ugt, _ => Pt.rel(k_ucmp, k_cgt)))
  +ok_uge = Img.bool_if(ok_ucmp && ok_cge, _ => Img.has_body(ds, refs, k_uge, _ => Pt.rel(k_ucmp, k_cge)))
  +ok_uzero = Img.bool_if(ok_ueq && ok_ulit0, _ => Img.has_body(ds, refs, k_uzero, _ =>
    Pt.lam(Pt.app_2(Pt.r(k_ueq), Pt.v(0n), Pt.r(k_ulit0)))))
  +ok_umax = Img.bool_if(ok_ult && ok_bpick, _ => Img.has_body(ds, refs, k_umax, _ =>
    Pt.m_u32_2(Pt.m_u32_2(Pt.app_3(Pt.app0(Pt.r(k_bpick), Pt.r(Img.name.u32())),
      Pt.app_2(Pt.r(k_ult), Pt.c1(Img.name.u32(), Pt.v(1n)), Pt.c1(Img.name.u32(), Pt.v(0n))),
      Pt.c1(Img.name.u32(), Pt.v(0n)), Pt.c1(Img.name.u32(), Pt.v(1n)))))))

  +t1 = Img.prim.add_if(ok_uinc, Img.Trie.none{}, k_uinc, P.u32_inc())
  +t2 = Img.prim.add_if(ok_ushl, t1, k_ushl, P.u32_shl())
  +t3 = Img.prim.add_if(ok_ushr, t2, k_ushr, P.u32_shr())
  +t4 = Img.prim.add_if(ok_unot, t3, k_unot, P.u32_not())
  +t5 = Img.prim.add_if(ok_uzero, t4, k_uzero, P.u32_is_zero())
  +t6 = Img.prim.add_if(ok_ufnat, t5, k_ufnat, P.u32_from_nat())
  +t7 = Img.prim.add_if(ok_utnat, t6, k_utnat, P.u32_to_nat())
  +t8 = Img.prim.add_if(ok_uadd, t7, k_uadd, P.u32_add())
  +t9 = Img.prim.add_if(ok_usub, t8, k_usub, P.u32_sub())
  +t10 = Img.prim.add_if(ok_uand, t9, k_uand, P.u32_and())
  +t11 = Img.prim.add_if(ok_uor, t10, k_uor, P.u32_or())
  +t12 = Img.prim.add_if(ok_umax, t11, k_umax, P.u32_max())
  +t13 = Img.prim.add_if(ok_ushln, t12, k_ushln, P.u32_shln())
  +t14 = Img.prim.add_if(ok_ushrn, t13, k_ushrn, P.u32_shrn())
  +t15 = Img.prim.add_if(ok_ucmp, t14, k_ucmp, P.u32_cmp())
  +t16 = Img.prim.add_if(ok_ueq, t15, k_ueq, P.u32_is_eq())
  +t17 = Img.prim.add_if(ok_une, t16, k_une, P.u32_is_ne())
  +t18 = Img.prim.add_if(ok_ult, t17, k_ult, P.u32_is_lt())
  +t19 = Img.prim.add_if(ok_ule, t18, k_ule, P.u32_is_le())
  +t20 = Img.prim.add_if(ok_ugt, t19, k_ugt, P.u32_is_gt())
  +t21 = Img.prim.add_if(ok_uge, t20, k_uge, P.u32_is_ge())
  +t22 = Img.prim.add_if(ok_nadd, t21, k_nadd, P.nat_add())
  +t23 = Img.prim.add_if(ok_nsub, t22, k_nsub, P.nat_sub())
  +t24 = Img.prim.add_if(ok_neq, t23, k_neq, P.nat_is_eq())
  +t25 = Img.prim.add_if(ok_nlt, t24, k_nlt, P.nat_is_lt())
  +t26 = Img.prim.add_if(ok_nge, t25, k_nge, P.nat_is_ge())
  +t27 = Img.prim.add_if(ok_nmax, t26, k_nmax, P.nat_max())
  +t28 = Img.prim.add_if(ok_ndbl, t27, k_ndbl, P.nat_double())
  +t29 = Img.prim.add_if(ok_wtnat, t28, k_wtnat, P.word_to_nat())
  +t30 = Img.prim.add_if(ok_bnot, t29, k_bnot, P.bool_not())
  +t31 = Img.prim.add_if(ok_band, t30, k_band, P.bool_and())
  +t32 = Img.prim.add_if(ok_bor, t31, k_bor, P.bool_or())
  +s_wlow = Img.str([95, 51, 97, 95, 87, 111, 114, 100, 46, 108, 111, 119])
  +s_wpad = Img.str([95, 51, 97, 95, 87, 111, 114, 100, 46, 112, 97, 100])
  +s_beq = Img.str([95, 51, 97, 95, 66, 121, 116, 101, 46, 105, 115, 95, 95, 101, 113])
  +r_from = List.reverse(&2, Word(8n), Img.str([95, 51, 97, 95, 66, 121, 116, 101, 46, 102, 114, 111, 109, 95, 95, 117, 51, 50]))
  +r_to = List.reverse(&2, Word(8n), Img.str([95, 51, 97, 95, 66, 121, 116, 101, 46, 116, 111, 95, 95, 117, 51, 50]))
  +r_beq = List.reverse(&2, Word(8n), s_beq)
  +r_neq = List.reverse(&2, Word(8n), Img.str([95, 51, 97, 95, 78, 97, 109, 101, 46, 105, 115, 95, 95, 101, 113]))
  +ok_beq_deps = ok_wcmp && ok_ceq
  +ok_neq_deps = ok_band && ok_beq_deps
  Img.prims.shared(ds, ds, refs, t32, ok_wzero, ok_beq_deps, ok_neq_deps,
    k_wzero, k_band, k_ceq, k_wcmp, s_wlow, s_wpad, s_beq, r_from, r_to, r_beq, r_neq)

# tail-recursive emission of def bodies in reverse order, reusing upto from Img.defs
def Img.bodies.go(
  ds: List<&2, Bk.Def>, es: List<&2, Img.Def>, +ids: Img.Trie, +refs: Img.Trie, +prims: Img.Trie, acc: List<&2, Cr.Cir.Cell>
) -> List<&2, Cr.Cir.Cell>:
  match ds es:
    case Con{Bk.Def{_, _, +v, _}, rds} Con{Img.Def{_, _, +upto}, res}:
      Img.bodies.go(rds, res, ids, refs, prims, Img.Out.cells(Img.go(v, ids, refs, prims, upto, acc)))
    case _ _:
      acc

def Img.bodies(ds: List<&2, Bk.Def>, es: List<&2, Img.Def>, +ids: Img.Trie, +refs: Img.Trie, +prims: Img.Trie) -> List<&2, Cr.Cir.Cell>:
  Img.bodies.go(List.reverse(&2, Bk.Def, ds), List.reverse(&2, Img.Def, es), ids, refs, prims, Nil{})

# the cells of the image: n labels, from the name i
def Img.labels(n: Nat, +i: U32, acc: List<&2, Cr.Cir.Cell>) -> List<&2, Cr.Cir.Cell>:
  match n:
    case 0n:
      acc
    case 1n+m:
      Img.cell(1549, i, 0, Img.labels(m, U32.inc(i), acc))

# a pair at quantity 1, a value and Data
def Img.pair(a: U32, b: U32, acc: List<&2, Cr.Cir.Cell>) -> List<&2, Cr.Cir.Cell>:
  Img.cell(1866, a, b, acc)

# n static Word(8n) byte cells, from byte i
def Img.bytes(n: Nat, +i: U32, acc: List<&2, Cr.Cir.Cell>) -> List<&2, Cr.Cir.Cell>:
  match n:
    case 0n:
      acc
    case 1n+m:
      Img.cell(1875, 8, i, Img.bytes(m, U32.inc(i), acc))

# the table by tag (I.table): mask in f1, binders in f2, former in f3 (tags 0 to 24)
def Img.table(acc: List<&2, Cr.Cir.Cell>) -> List<&2, Cr.Cir.Cell>:
  Img.tentry(0, 0, 0, Img.tentry(0, 0, 0, Img.tentry(3, 0, 0, Img.tentry(3, 4, 0,
  Img.tentry(1, 0, 1, Img.tentry(3, 0, 0, Img.tentry(3, 4, 1, Img.tentry(1, 1, 1,
  Img.tentry(3, 0, 0, Img.tentry(3, 4, 1, Img.tentry(3, 0, 0, Img.tentry(1, 0, 1,
  Img.tentry(0, 0, 1, Img.tentry(0, 0, 1, Img.tentry(2, 0, 1, Img.tentry(0, 0, 1,
  Img.tentry(3, 0, 1, Img.tentry(0, 0, 1, Img.tentry(3, 0, 0,
  Img.tentry(0, 0, 1, Img.tentry(0, 0, 1, Img.tentry(0, 0, 1, Img.tentry(3, 0, 1,
  Img.tentry(3, 0, 0, Img.tentry(3, 2, 0, acc)))))))))))))))))))))))))

# cells 1 to 307 (I.*), with main's body at the cell main, then acc
def Img.prefix(main: U32, acc: List<&2, Cr.Cir.Cell>) -> List<&2, Cr.Cir.Cell>:
  Img.labels(17n, 0,
    Img.pair(I.lab(N.nil()), I.lab(N.unit()),
    Img.pair(I.lab(N.true()), I.lab(N.unit()),
    Img.pair(I.lab(N.false()), I.lab(N.unit()),
    Img.cell(1875, 0, 0,
    Img.cell(1877, 0, 0,
    Img.pair(I.lab(N.lt()), I.lab(N.unit()),
    Img.pair(I.lab(N.eq()), I.lab(N.unit()),
    Img.pair(I.lab(N.gt()), I.lab(N.unit()),
    Img.cell(1025, main, 0,
    Img.bytes(256n, 0, Img.table(acc))))))))))))

# the cells of the image of the book ds
def Img.cells(+ds: List<&2, Bk.Def>) -> List<&2, Cr.Cir.Cell>:
  +es = Img.defs(ds, I.book())
  +ids = Img.ids(Img.known(Img.names.defs(ds)), 0, Img.Trie.none{})
  +refs = Img.refs(es, Img.Trie.none{})
  +prims = Img.prims(ds, refs)
  Img.prefix(Img.trie.find(refs, Pg.Program.name.main()), Img.bodies(ds, es, ids, refs, prims))

def Img.small.go(xs: List<&2, Word(8n)>, ok: Bool, +n: U32) -> Bool:
  match xs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, rest}}}}}}}} True{}:
      Img.small.go(rest, U32.is_lt(n, 67108856), U32.add(n, 8))
    case Con{_, rest} True{}:
      Img.small.go(rest, U32.is_lt(n, 67108863), U32.inc(n))

# the book's bytes are fewer than 2^26 from the n-th
def Img.small(xs: List<&2, Word(8n)>, +n: U32) -> Bool:
  Img.small.go(xs, True{}, n)
