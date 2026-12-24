# Link: the functions of an object (x86-64)
# =========================================
#
# Object helpers and exact size invariant (Ok -> Parts.size == size) for x86-64 objects.

import Base
import ../../shared/bytes.bend as By
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/parts.bend as P
import ./out.bend as Ot

def Bs() -> Data:
  List<&2, Word(8n)>

# Output buffer of one function
# -----------------------------

def Start(t: Ob.Tables) -> Ob.Out:
  Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, t}

def Body.out(b: Em.Body, t: Ob.Tables) -> Ob.Out:
  match b:
    case Em.Body{+ty, ls, +xs}:
      +p = Ob.Body.arity(ty)
      +m = Ob.Locals.total(p, ls)
      +peak = Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0}))
      +ctx = {Ob.Ctx{m, Ob.Spills.of(peak)} : Ob.Ctx}
      Ob.X.epilogue(Ob.Out.code(xs, ctx, 0, Ob.Out.prologue(p, ctx, Start(t))))

# Accessors
# ---------

def Obj.bs(o: Ob.Obj) -> List<&2, Ob.Body>:
  match o:
    case Ob.Obj{_, _, bs, _}:
      bs

def Obj.tabs(o: Ob.Obj) -> Ob.Tables:
  match o:
    case Ob.Obj{_, _, _, t}:
      t

def Body.t(b: Ob.Body) -> U32:
  match b:
    case Ob.Body{t, _, _}:
      t

def Body.size(b: Ob.Body) -> Nat:
  match b:
    case Ob.Body{_, m, _}:
      m

def Body.ps(b: Ob.Body) -> List<&2, Ob.Part>:
  match b:
    case Ob.Body{_, _, ps}:
      ps

def with.tabs(o: Ob.Out, -ty: U32, -k: Nat, -z: Nat, -bs: List<&2, Ob.Body>) -> {Obj.tabs(Ob.Obj.with(o, ty, k, z, bs)) == Ot.tabs(o) : Ob.Tables}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

# Lists of functions
# ------------------

# o with the functions fs
def adds(fs: List<&2, Em.Body>, o: Ob.Obj) -> Ob.Obj:
  match fs:
    case Nil{}:
      o
    case Con{f, rest}:
      adds(rest, Ob.Obj.add(f, o))

def Funs.put(ds: List<&2, Nt.Fun>) -> List<&2, Em.Body>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Em.Fun.put(d), Funs.put(rest)}

def funs(ds: List<&2, Nt.Fun>, +o: Ob.Obj) -> {Ob.Obj.funs(ds, o) == adds(Funs.put(ds), o) : Ob.Obj}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      funs(rest, Ob.Obj.add(Em.Fun.put(d), o))

# Appending parts
# ---------------

def four.app(+w: U32, +s: Bs(), +r: Bs()) -> {Ob.Four(w, P.app(s, r)) == P.app(Ob.Four(w, s), r) : Bs()}:
  {==}

def parts.app(ps: List<&2, Ob.Part>, +t: Ob.Rows, +s: Bs(), +r: Bs()) -> {Ob.Parts.bytes(ps, t, P.app(s, r)) == P.app(Ob.Parts.bytes(ps, t, s), r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{+b}, +rest}:
      parts.app(rest, t, By.Put(b, s), r)
    case Con{Ob.Part.four{+w}, +rest}:
      parts.app(rest, t, Ob.Four(w, s), r)
    case Con{Ob.Part.fn{+h, +p, +u}, +rest}:
      parts.app(rest, t, Ob.Four(Ob.Rows.fn(h, p, u, t), s), r)
    case Con{Ob.Part.kind{+p}, +rest}:
      parts.app(rest, t, Ob.Four(Ob.Rows.kind(p, t), s), r)
    case Con{Ob.Part.ctor{+p, +flags, +lo}, +rest}:
      parts.app(rest, t, Ob.Four(lo, Ob.Four(Em.Hi(Ob.Rows.kind(p, t), flags), s)), r)

# Exact byte-count invariant for Out.code and Obj.add
# ---------------------------------------------------

def jump.fn.ok(f: Nt.Fn, +o: Ob.Out, h: Ot.Ok(o)) -> Ot.Ok(Ob.Emit.jump.fn(f, o)):
  match f:
    case Nt.Fn.rt{+u}:
      Ot.pure.ok(o, Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o), 6n, Ot.pure.imm32(Ob.R.r11(), U32.from_nat(u), o), h)
    case Nt.Fn.def{+s, +k, +u}:
      +o1 = Ob.Out.bytes([65, 187], o)
      Ot.def.ok(s, k, p => Ob.Part.fn{s, p, u}, o1, Ot.pure.ok(o, o1, 2n, Ot.pure.bytes([65, 187], o), h))

def jump.ok(+f: Nt.Fn, +k0: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, h: Ot.Ok(o)) -> Ot.Ok(Ob.Emit.jump(f, k0, ctx, d, o)):
  +base = U32.sub(d, k0)
  +o1 = Ob.Copy.args.over(k0, base, ctx, o)
  +o2 = Ob.Shift.if(base, k0, ctx, o1)
  +o3 = Ob.Emit.jump.fn(f, o2)
  p12 = Ot.pure.then(o, o1, o2, Nat.mul(14n, Ot.Over.count(k0)), Nat.mul(7n, U32.to_nat(U32.min(k0, 8))), Ot.pure.copy_args_over(k0, base, ctx, o), Ot.pure.shift_if(base, k0, ctx, o1))
  Ot.pure.ok(o3, Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3), 12n, Ot.pure.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3),
    jump.fn.ok(f, o2, Ot.pure.ok(o, o2, Nat.add(Nat.mul(14n, Ot.Over.count(k0)), Nat.mul(7n, U32.to_nat(U32.min(k0, 8)))), p12, h)))

def code.ok(xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, h: Ot.Ok(o)) -> Ot.Ok(Ob.Out.code(xs, ctx, d, o)):
  match xs:
    case Nil{}:
      h
    case Con{Em.Instr.op{+op}, +rest}:
      code.ok(rest, ctx, Ob.Op.next_d(op, d), Ob.Emit.op(op, ctx, d, o), Ot.pure.ok(o, Ob.Emit.op(op, ctx, d, o), 68n, Ot.pure.op(op, ctx, d, o), h))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o)
      code.ok(rest, ctx, U32.inc(d), o2, Ot.pure.ok(o, o2, 17n, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o, 10n, +r => Ot.pure.imm(r, hi, lo, o)), h))
    case Con{Em.Instr.mask{+m}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o)
      code.ok(rest, ctx, U32.inc(d), o2, Ot.pure.ok(o, o2, 17n, Ot.pure.push_with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o, 10n, +r => Ot.pure.mask(m, r, o)), h))
    case Con{Em.Instr.i32{+x}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o)
      code.ok(rest, ctx, U32.inc(d), o2, Ot.pure.ok(o, o2, 13n, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o, 6n, +r => Ot.pure.imm32(r, x, o)), h))
    case Con{Em.Instr.ctor{+j, +flags, +lo}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o)
      code.ok(rest, ctx, U32.inc(d), o2,
        Ot.push_with.ok(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 Ot.label.ok(j, p => Ob.Part.ctor{p, flags, lo}, b0,
                   Ot.pure.ok(o, b0, 2n, Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), h)))))
    case Con{Em.Instr.kind{+j}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o)
      code.ok(rest, ctx, U32.inc(d), o2,
        Ot.push_with.ok(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o));
                 Ot.label.ok(j, p => Ob.Part.kind{p}, b0,
                   Ot.pure.ok(o, b0, 2n, Ot.pure.then(o, Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), b0, 1n, 1n, Ot.pure.rex_opt(0, 0, Ob.Reg.hi(r), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o))), h)))))
    case Con{Em.Instr.lab{+j}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      code.ok(rest, ctx, U32.inc(d), o2,
        Ot.push_with.ok(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.label(j, p => Ob.Part.kind{p}, b0);
                 Ot.pure.ok(b1, Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1), 4n, Ot.pure.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1),
                   Ot.label.ok(j, p => Ob.Part.kind{p}, b0,
                     Ot.pure.ok(o, b0, 2n, Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), h))))))
    case Con{Em.Instr.ref{+hi, +t, +j, +u}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      code.ok(rest, ctx, U32.inc(d), o2,
        Ot.push_with.ok(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, b0);
                 Ot.pure.ok(b1, Ob.Out.u32(hi, b1), 4n, Ot.pure.u32(hi, b1),
                   Ot.def.ok(t, j, p => Ob.Part.fn{t, p, u}, b0,
                     Ot.pure.ok(o, b0, 2n, Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), h))))))
    case Con{Em.Instr.get{+i}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o)
      code.ok(rest, ctx, U32.inc(d), o2, Ot.pure.ok(o, o2, 14n, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o, 7n, +r => Ot.pure.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o)), h))
    case Con{Em.Instr.set{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.ok(rest, ctx, a, Ob.Store.local(ctx, a, i, o), Ot.pure.ok(o, Ob.Store.local(ctx, a, i, o), 14n, Ot.pure.store_local(ctx, a, i, o), h))
    case Con{Em.Instr.tee{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.ok(rest, ctx, d, Ob.Store.local(ctx, a, i, o), Ot.pure.ok(o, Ob.Store.local(ctx, a, i, o), 14n, Ot.pure.store_local(ctx, a, i, o), h))
    case Con{Em.Instr.reg{+i}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o)
      code.ok(rest, ctx, U32.inc(d), o2, Ot.pure.ok(o, o2, 14n, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o, 7n, +r => Ot.pure.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o)), h))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.ok(rest, ctx, a, Ob.Store.reg(ctx, a, i, o), Ot.pure.ok(o, Ob.Store.reg(ctx, a, i, o), 14n, Ot.pure.store_reg(ctx, a, i, o), h))
    case Con{Em.Instr.load{+off}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.ok(rest, ctx, d, o2, Ot.pure.ok(o, o2, 25n, Ot.pure.load(off, ctx, a, o), h))
    case Con{Em.Instr.store{+off}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.ok(rest, ctx, a, o2, Ot.pure.ok(o, o2, 25n, Ot.pure.store(off, ctx, a, b, o), h))
    case Con{Em.Instr.load8{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.ok(rest, ctx, d, o2, Ot.pure.ok(o, o2, 22n, Ot.pure.load8(ctx, a, o), h))
    case Con{Em.Instr.store8{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.ok(rest, ctx, a, o2, Ot.pure.ok(o, o2, 21n, Ot.pure.store8(ctx, a, b, o), h))
    case Con{Em.Instr.grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([65, 255, 87, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.ok(rest, ctx, d, o2, Ot.pure.ok(o, o2, 18n, Ot.pure.grow(ctx, a, o), h))
    case Con{Em.Instr.flat_load{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.ok(rest, ctx, d, o2, Ot.pure.ok(o, o2, 25n, Ot.pure.flat_load(ctx, a, o), h))
    case Con{Em.Instr.flat_store{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.ok(rest, ctx, a, o2, Ot.pure.ok(o, o2, 25n, Ot.pure.flat_store(ctx, a, b, o), h))
    case Con{Em.Instr.flat_grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([65, 255, 87, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.ok(rest, ctx, d, o2, Ot.pure.ok(o, o2, 18n, Ot.pure.flat_grow(ctx, a, o), h))
    case Con{Em.Instr.call{+u, +k0}, +rest}:
      code.ok(rest, ctx, U32.inc(U32.sub(d, k0)), Ob.Emit.call(u, k0, ctx, d, o), Ot.pure.ok(o, Ob.Emit.call(u, k0, ctx, d, o), Ot.Call.bound(k0), Ot.pure.call(u, k0, ctx, d, o), h))
    case Con{Em.Instr.jump{+f, +k0}, +rest}:
      code.ok(rest, ctx, 0, Ob.Emit.jump(f, k0, ctx, d, o), jump.ok(f, k0, ctx, d, o, h))
    case Con{Em.Instr.goto{+t}, +rest}:
      code.ok(rest, ctx, 0, Ob.Emit.goto(t, ctx, d, o), Ot.pure.ok(o, Ob.Emit.goto(t, ctx, d, o), Ot.Goto.bound(t), Ot.pure.goto(t, ctx, d, o), h))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +ob0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)} : Ob.Out}
      +ob = Ob.Out.code(b, ctx, d0, ob0)
      code.ok(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob),
        Ot.if_join.ok(o_t, oa, ob, Ot.pure.ok(o, o_t, 10n, Ot.pure.if_test(ctx, d0, o), h), code.ok(a, ctx, d0, oa0, {==}), code.ok(b, ctx, d0, ob0, {==})))
    case Con{Em.Instr.when{+a}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      code.ok(rest, ctx, d0, Ob.Out.when.join(o_t, oa),
        Ot.when_join.ok(o_t, oa, Ot.pure.ok(o, o_t, 10n, Ot.pure.if_test(ctx, d0, o), h), code.ok(a, ctx, d0, oa0, {==})))

def body.ok(b: Em.Body, +t: Ob.Tables) -> Ot.Ok(Body.out(b, t)):
  match b:
    case Em.Body{+ty, +ls, +xs}:
      +p = Ob.Body.arity(ty)
      +m = Ob.Locals.total(p, ls)
      +peak = Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0}))
      +ctx = {Ob.Ctx{m, Ob.Spills.of(peak)} : Ob.Ctx}
      +o0 = Start(t)
      +o1 = Ob.Out.prologue(p, ctx, o0)
      +o2 = Ob.Out.code(xs, ctx, 0, o1)
      Ot.pure.ok(o2, Ob.X.epilogue(o2), 5n, Ot.pure.epilogue(o2),
        code.ok(xs, ctx, 0, o1, Ot.pure.ok(o0, o1, Nat.add(11n, Nat.mul(14n, U32.to_nat(p))), Ot.pure.prologue(p, ctx, o0), {==})))
