# flat: the labels of an object are those of its code
# ===================================================
#
# When emitting the x86-64 code of each function (Ob.Out.code), only ctor, kind, and lab
# add entries to the label table. So when the codes name only labels of xs (Only),
# the object has at most as many labels as xs has entries.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Names/impl.bend as Nm
import ../../Link/impl.bend as Lk
import ../../Link/proofs/out.bend as Ou
import ../../Link/proofs/object.bend as Oj
import ./plain.bend as Pl
import ./few_names.bend as N

# Codes
# -----

# each label that the code ps names is in xs
def Only(ps: List<&2, Em.Instr>, +xs: N.Keys()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Em.Instr.ctor{+k, _, _}, rest}:
      K.P2(N.In(xs, k), Only(rest, xs))
    case Con{Em.Instr.kind{+k}, rest}:
      K.P2(N.In(xs, k), Only(rest, xs))
    case Con{Em.Instr.lab{+k}, rest}:
      K.P2(N.In(xs, k), Only(rest, xs))
    case Con{Em.Instr.if{a, b}, rest}:
      K.P2(Only(a, xs), K.P2(Only(b, xs), Only(rest, xs)))
    case Con{Em.Instr.when{a}, rest}:
      K.P2(Only(a, xs), Only(rest, xs))
    case Con{_, rest}:
      Only(rest, xs)

def Bodies.only(es: List<&2, Em.Body>, +xs: N.Keys()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Em.Body{_, _, ps}, rest}:
      K.P2(Only(ps, xs), Bodies.only(rest, xs))

# Tables
# ------

def Tabs.ls(t: Ob.Tables) -> N.Tab():
  match t:
    case Ob.Tables{ls, _, _, _}:
      ls

def Ls(o: Ob.Out) -> N.Tab():
  Tabs.ls(Ou.tabs(o))

def same(-t: N.Tab(), -u: N.Tab(), +xs: N.Keys(), e: {u == t : N.Tab()}, g: N.Fit(t, xs)) -> N.Fit(u, xs):
  %Equal.sym(N.Tab(), u, t, e) : N.Fit(_, xs)
  g

def pure.fit(+a: Ob.Out, +b: Ob.Out, +n: Nat, +xs: N.Keys(), p: Ou.Pure(a, b, n), g: N.Fit(Ls(a), xs)) -> N.Fit(Ls(b), xs):
  (ht, _) = p
  same(Ls(a), Ls(b), xs, Equal.cong(Ob.Tables, N.Tab(), tb => Tabs.ls(tb), Ou.tabs(b), Ou.tabs(a), ht), g)

def push_with.fit.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, +xs: N.Keys(), hf: @+r: U32 -> N.Fit(Ls(f(r, o)), xs)) -> N.Fit(Ls(Ob.Push.with.if(in_reg, ctx, d, f, o)), xs):
  match in_reg:
    case True{}:
      hf(Ob.Slot.reg(d))
    case False{}:
      +o1 = f(Ob.R.r11(), o)
      pure.fit(o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), 15n, xs, Ou.pure.store_slot(ctx, d, Ob.R.r11(), o1), hf(Ob.R.r11()))

def push_with.fit(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, +xs: N.Keys(), hf: @+r: U32 -> N.Fit(Ls(f(r, o)), xs)) -> N.Fit(Ls(Ob.Push.with(ctx, d, f, o)), xs):
  push_with.fit.if(U32.is_lt(d, 8), ctx, d, f, o, xs, hf)

def label.if(a: Ob.Added, -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: Ob.Seq, +size: Nat, +ls: N.Tab(), +cs: N.Tab(), +vs: N.Tab(), +ts: N.Tab(), +xs: N.Keys(),
  h: N.Fit(N.Added.t(a), xs)) -> N.Fit(Ls(Ob.Out.part(Ob.Added.named(a, l => Ob.Tables{l, cs, vs, ts}, f), n, w, ps, size)), xs):
  match a:
    case Ob.Added{_, _}:
      h

def label.fit(+k: N.Key(), -f: Ob.Place -> Ob.Part, o: Ob.Out, +xs: N.Keys(), i: N.In(xs, k), g: N.Fit(Ls(o), xs)) -> N.Fit(Ls(Ob.Out.label(k, f, o)), xs):
  match o:
    case Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      label.if(Ob.Table.add(k, ls), f, n, w, ps, size, ls, cs, vs, ts, xs, N.add(k, ls, xs, i, g))

def def.if(a: Ob.Added, -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: Ob.Seq, +size: Nat, +t: Ob.Tables, -g: N.Tab() -> Ob.Tables, +xs: N.Keys(),
  e: @-l: N.Tab() -> {Tabs.ls(g(l)) == Tabs.ls(t) : N.Tab()}, h: N.Fit(Tabs.ls(t), xs)) -> N.Fit(Ls(Ob.Out.part(Ob.Added.named(a, g, f), n, w, ps, size)), xs):
  match a:
    case Ob.Added{+l, _}:
      same(Tabs.ls(t), Tabs.ls(g(l)), xs, e(l), h)

def def.fit(s: Nt.Side, +k: N.Key(), -f: Ob.Place -> Ob.Part, o: Ob.Out, +xs: N.Keys(), h: N.Fit(Ls(o), xs)) -> N.Fit(Ls(Ob.Out.def(s, k, f, o)), xs):
  match s o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.if(Ob.Table.add(k, cs), f, n, w, ps, size, Ob.Tables{ls, cs, vs, ts}, l => Ob.Tables{ls, l, vs, ts}, xs, l => {==}, h)
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.if(Ob.Table.add(k, vs), f, n, w, ps, size, Ob.Tables{ls, cs, vs, ts}, l => Ob.Tables{ls, cs, l, ts}, xs, l => {==}, h)
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.if(Ob.Table.add(k, ts), f, n, w, ps, size, Ob.Tables{ls, cs, vs, ts}, l => Ob.Tables{ls, cs, vs, l}, xs, l => {==}, h)

def jump.fn.fit(f: Nt.Fn, +o: Ob.Out, +xs: N.Keys(), g: N.Fit(Ls(o), xs)) -> N.Fit(Ls(Ob.Emit.jump.fn(f, o)), xs):
  match f:
    case Nt.Fn.rt{+u}:
      pure.fit(o, Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o), 6n, xs, Ou.pure.imm32(Ob.R.r11(), U32.from_nat(u), o), g)
    case Nt.Fn.def{+s, +k, +u}:
      +o1 = Ob.Out.bytes([65, 187], o)
      def.fit(s, k, p => Ob.Part.fn{s, p, u}, o1, xs, pure.fit(o, o1, 2n, xs, Ou.pure.bytes([65, 187], o), g))

def jump.fit(+f: Nt.Fn, +k: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +xs: N.Keys(), g: N.Fit(Ls(o), xs)) -> N.Fit(Ls(Ob.Emit.jump(f, k, ctx, d, o)), xs):
  +base = U32.sub(d, k)
  +o1 = Ob.Copy.args.over(k, base, ctx, o)
  +o2 = Ob.Shift.if(base, k, ctx, o1)
  +o3 = Ob.Emit.jump.fn(f, o2)
  +o4 = Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3)
  +g1 = pure.fit(o, o1, 53n, xs, Ou.pure.copy_args_over(k, base, ctx, o), g)
  +g2 = pure.fit(o1, o2, 120n, xs, Ou.pure.shift_if(base, k, ctx, o1), g1)
  pure.fit(o3, o4, 12n, xs, Ou.pure.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3), jump.fn.fit(f, o2, xs, g2))

def tables.eq(o: Ob.Out) -> {Ob.Out.tables(o) == Ou.tabs(o) : Ob.Tables}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

def code.fit(ps: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +xs: N.Keys(), h: Only(ps, xs), g: N.Fit(Ls(o), xs)) -> N.Fit(Ls(Ob.Out.code(ps, ctx, d, o)), xs):
  match ps:
    case Nil{}:
      g
    case Con{Em.Instr.op{+op}, +rest}:
      +o2 = Ob.Emit.op(op, ctx, d, o)
      code.fit(rest, ctx, Ob.Op.next_d(op, d), o2, xs, h, pure.fit(o, o2, 72n, xs, Ou.pure.op(op, ctx, d, o), g))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o)
      code.fit(rest, ctx, U32.inc(d), o2, xs, h, pure.fit(o, o2, 25n, xs, Ou.pure.push_with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o, 10n, +r => Ou.pure.imm(r, hi, lo, o)), g))
    case Con{Em.Instr.mask{+m}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o)
      code.fit(rest, ctx, U32.inc(d), o2, xs, h, pure.fit(o, o2, 25n, xs, Ou.pure.push_with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o, 10n, +r => Ou.pure.mask(m, r, o)), g))
    case Con{Em.Instr.i32{+x}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o)
      code.fit(rest, ctx, U32.inc(d), o2, xs, h, pure.fit(o, o2, 21n, xs, Ou.pure.push_with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o, 6n, +r => Ou.pure.imm32(r, x, o)), g))
    case Con{Em.Instr.ctor{+j, +flags, +lo}, +rest}:
      (i, h2) = h
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o)
      code.fit(rest, ctx, U32.inc(d), o2, xs, h2,
        push_with.fit(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o, xs,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 label.fit(j, p => Ob.Part.ctor{p, flags, lo}, b0, xs, i,
                   pure.fit(o, b0, 2n, xs, Ou.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ou.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ou.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), g)))))
    case Con{Em.Instr.kind{+j}, +rest}:
      (i, h2) = h
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o)
      code.fit(rest, ctx, U32.inc(d), o2, xs, h2,
        push_with.fit(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o, xs,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o));
                 label.fit(j, p => Ob.Part.kind{p}, b0, xs, i,
                   pure.fit(o, b0, 2n, xs, Ou.pure.then(o, Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), b0, 1n, 1n, Ou.pure.rex_opt(0, 0, Ob.Reg.hi(r), o), Ou.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o))), g)))))
    case Con{Em.Instr.lab{+j}, +rest}:
      (i, h2) = h
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      code.fit(rest, ctx, U32.inc(d), o2, xs, h2,
        push_with.fit(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, xs,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.label(j, p => Ob.Part.kind{p}, b0);
                 pure.fit(b1, Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1), 4n, xs, Ou.pure.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1),
                   label.fit(j, p => Ob.Part.kind{p}, b0, xs, i,
                     pure.fit(o, b0, 2n, xs, Ou.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ou.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ou.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), g))))))
    case Con{Em.Instr.ref{+hi, +t, +j, +u}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      code.fit(rest, ctx, U32.inc(d), o2, xs, h,
        push_with.fit(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, xs,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, b0);
                 pure.fit(b1, Ob.Out.u32(hi, b1), 4n, xs, Ou.pure.u32(hi, b1),
                   def.fit(t, j, p => Ob.Part.fn{t, p, u}, b0, xs,
                     pure.fit(o, b0, 2n, xs, Ou.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ou.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ou.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), g))))))
    case Con{Em.Instr.get{+i}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.load_rbp(r, Ob.Local.slot(i), o1), o)
      code.fit(rest, ctx, U32.inc(d), o2, xs, h, pure.fit(o, o2, 30n, xs, Ou.pure.push_with(ctx, d, r => o1 => Ob.X.load_rbp(r, Ob.Local.slot(i), o1), o, 15n, +r => Ou.pure.load_rbp(r, Ob.Local.slot(i), o)), g))
    case Con{Em.Instr.set{+i}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.local(ctx, a, i, o)
      code.fit(rest, ctx, a, o2, xs, h, pure.fit(o, o2, 30n, xs, Ou.pure.store_local(ctx, a, i, o), g))
    case Con{Em.Instr.tee{+i}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.local(ctx, a, i, o)
      code.fit(rest, ctx, d, o2, xs, h, pure.fit(o, o2, 30n, xs, Ou.pure.store_local(ctx, a, i, o), g))
    case Con{Em.Instr.reg{+i}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o)
      code.fit(rest, ctx, U32.inc(d), o2, xs, h, pure.fit(o, o2, 22n, xs, Ou.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o, 7n, +r => Ou.pure.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o)), g))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.reg(ctx, a, i, o)
      code.fit(rest, ctx, a, o2, xs, h, pure.fit(o, o2, 22n, xs, Ou.pure.store_reg(ctx, a, i, o), g))
    case Con{Em.Instr.load{+off}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fit(rest, ctx, d, o2, xs, h, pure.fit(o, o2, 41n, xs, Ou.pure.load(off, ctx, a, o), g))
    case Con{Em.Instr.store{+off}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fit(rest, ctx, a, o2, xs, h, pure.fit(o, o2, 41n, xs, Ou.pure.store(off, ctx, a, b, o), g))
    case Con{Em.Instr.load8{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fit(rest, ctx, d, o2, xs, h, pure.fit(o, o2, 38n, xs, Ou.pure.load8(ctx, a, o), g))
    case Con{Em.Instr.store8{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fit(rest, ctx, a, o2, xs, h, pure.fit(o, o2, 37n, xs, Ou.pure.store8(ctx, a, b, o), g))
    case Con{Em.Instr.grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.fit(rest, ctx, d, o2, xs, h, pure.fit(o, o2, 41n, xs, Ou.pure.grow(ctx, a, o), g))
    case Con{Em.Instr.flat_load{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fit(rest, ctx, d, o2, xs, h, pure.fit(o, o2, 41n, xs, Ou.pure.flat_load(ctx, a, o), g))
    case Con{Em.Instr.flat_store{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fit(rest, ctx, a, o2, xs, h, pure.fit(o, o2, 41n, xs, Ou.pure.flat_store(ctx, a, b, o), g))
    case Con{Em.Instr.flat_grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.fit(rest, ctx, d, o2, xs, h, pure.fit(o, o2, 41n, xs, Ou.pure.flat_grow(ctx, a, o), g))
    case Con{Em.Instr.call{+u, +k}, +rest}:
      +o2 = Ob.Emit.call(u, k, ctx, d, o)
      code.fit(rest, ctx, U32.inc(U32.sub(d, k)), o2, xs, h, pure.fit(o, o2, 245n, xs, Ou.pure.call(u, k, ctx, d, o), g))
    case Con{Em.Instr.jump{+f, +k}, +rest}:
      +o2 = Ob.Emit.jump(f, k, ctx, d, o)
      code.fit(rest, ctx, 0, o2, xs, h, jump.fit(f, k, ctx, d, o, xs, g))
    case Con{Em.Instr.goto{+t}, +rest}:
      +o2 = Ob.Emit.goto(t, ctx, d, o)
      code.fit(rest, ctx, 0, o2, xs, h, pure.fit(o, o2, 224n, xs, Ou.pure.goto(t, ctx, d, o), g))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      (ha, h2) = h
      (hb, hr) = h2
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +ob0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)} : Ob.Out}
      +ob = Ob.Out.code(b, ctx, d0, ob0)
      +oj = Ob.Out.if.join(o_t, oa, ob)
      +gt = pure.fit(o, o_t, 18n, xs, Ou.pure.if_test(ctx, d0, o), g)
      +ga = code.fit(a, ctx, d0, oa0, xs, ha, same(Ls(o_t), Ls(oa0), xs, Equal.cong(Ob.Tables, N.Tab(), tb => Tabs.ls(tb), Ob.Out.tables(o_t), Ou.tabs(o_t), tables.eq(o_t)), gt))
      +gb = code.fit(b, ctx, d0, ob0, xs, hb, same(Ls(oa), Ls(ob0), xs, Equal.cong(Ob.Tables, N.Tab(), tb => Tabs.ls(tb), Ob.Out.tables(oa), Ou.tabs(oa), tables.eq(oa)), ga))
      code.fit(rest, ctx, d, oj, xs, hr, same(Ls(ob), Ls(oj), xs, Equal.cong(Ob.Tables, N.Tab(), tb => Tabs.ls(tb), Ou.tabs(oj), Ou.tabs(ob), Ou.if_join.tabs(o_t, oa, ob)), gb))
    case Con{Em.Instr.when{+a}, +rest}:
      (ha, hr) = h
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +oj = Ob.Out.when.join(o_t, oa)
      +gt = pure.fit(o, o_t, 18n, xs, Ou.pure.if_test(ctx, d0, o), g)
      +ga = code.fit(a, ctx, d0, oa0, xs, ha, same(Ls(o_t), Ls(oa0), xs, Equal.cong(Ob.Tables, N.Tab(), tb => Tabs.ls(tb), Ob.Out.tables(o_t), Ou.tabs(o_t), tables.eq(o_t)), gt))
      code.fit(rest, ctx, d0, oj, xs, hr, same(Ls(oa), Ls(oj), xs, Equal.cong(Ob.Tables, N.Tab(), tb => Tabs.ls(tb), Ou.tabs(oj), Ou.tabs(oa), Ou.when_join.tabs(o_t, oa)), ga))

# Objects
# -------

def with.labs(o: Ob.Out, -t: U32, -n: Nat, -z: Nat, -bs: List<&2, Ob.Body>) -> {Lk.Obj.labels(Ob.Obj.with(o, t, n, z, bs)) == Ls(o) : N.Tab()}:
  match o:
    case Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}:
      {==}

def add.fit(b: Em.Body, o: Ob.Obj, +xs: N.Keys(), h: Bodies.only([b], xs), g: N.Fit(Lk.Obj.labels(o), xs)) -> N.Fit(Lk.Obj.labels(Ob.Obj.add(b, o)), xs):
  match b o:
    case Em.Body{+ty, +ls, +ps} Ob.Obj{+n, +z, +bs, Ob.Tables{+l0, +c0, +v0, +t0}}:
      (i, _) = h
      +t = {Ob.Tables{l0, c0, v0, t0} : Ob.Tables}
      +p = Ob.Body.arity(ty)
      +m = Ob.Locals.total(p, ls)
      +st = Ob.Code.depth(ps, Ob.Depth{0, 0, 0})
      +ctx = {Ob.Ctx{m, Ob.Spills.of(Ob.Depth.peak(st))} : Ob.Ctx}
      +t_out = Ob.If.u32(U32.is_lt(Ob.Depth.ps(st), 2147483648), u => ty, u => 4294967295)
      +o0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, t} : Ob.Out}
      +o1 = Ob.Out.prologue(p, ctx, o0)
      +o2 = Ob.Out.code(ps, ctx, 0, o1)
      +o3 = Ob.X.epilogue(o2)
      +g1 = pure.fit(o0, o1, 110n, xs, Ou.pure.prologue(p, ctx, o0), g)
      +g2 = code.fit(ps, ctx, 0, o1, xs, i, g1)
      +g3 = pure.fit(o2, o3, 5n, xs, Ou.pure.epilogue(o2), g2)
      same(Ls(o3), Lk.Obj.labels(Ob.Obj.with(o3, t_out, n, z, bs)), xs, with.labs(o3, t_out, n, z, bs), g3)

def adds.fit(es: List<&2, Em.Body>, +o: Ob.Obj, +xs: N.Keys(), h: Bodies.only(es, xs), g: N.Fit(Lk.Obj.labels(o), xs)) -> N.Fit(Lk.Obj.labels(Oj.adds(es, o)), xs):
  match es:
    case Nil{}:
      g
    case Con{Em.Body{+t, +ls, +ps}, +rest}:
      (i, j) = h
      +b = {Em.Body{t, ls, ps} : Em.Body}
      adds.fit(rest, Ob.Obj.add(b, o), xs, j, add.fit(b, o, xs, (i, Unit{}), g))

def of.fit(+fs: List<&2, Nt.Fun>, +xs: N.Keys(), h: Bodies.only(Oj.Funs.put(fs), xs)) -> N.Fit(Lk.Obj.labels(Ob.Obj.of(fs)), xs):
  %Equal.sym(Ob.Obj, Ob.Obj.of(fs), Oj.adds(Oj.Funs.put(fs), Ob.Obj.empty()), Oj.funs(fs, Ob.Obj.empty())) : N.Fit(Lk.Obj.labels(_), xs)
  adds.fit(Oj.Funs.put(fs), Ob.Obj.empty(), xs, h, K.le.of_zero(N.hits(xs, Nm.Trie.empty{})))

# What an object weighs
# ---------------------

def Weight.funs(w: Pl.Weight) -> Nat:
  match w:
    case Pl.Weight{f, _, _}:
      f

def Weight.labs(w: Pl.Weight) -> Nat:
  match w:
    case Pl.Weight{_, _, l}:
      l

def labs.table(o: Ob.Obj) -> {Weight.labs(Pl.Obj.weight(o)) == Pl.Table.size(Lk.Obj.labels(o)) : Nat}:
  match o:
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}}:
      {==}

# FACT: an object whose codes name only labels of xs has at most as many as xs
def labs(+fs: List<&2, Nt.Fun>, +xs: N.Keys(), h: Bodies.only(Oj.Funs.put(fs), xs)) -> N.Le(Weight.labs(Pl.Obj.weight(Ob.Obj.of(fs))), List.length(&2, N.Key(), xs)):
  +o = Ob.Obj.of(fs)
  %Equal.sym(Nat, Weight.labs(Pl.Obj.weight(o)), Pl.Table.size(Lk.Obj.labels(o)), labs.table(o)) : N.Le(_, List.length(&2, N.Key(), xs))
  N.room(Lk.Obj.labels(o), xs, of.fit(fs, xs, h))

def Funs(o: Ob.Obj) -> Nat:
  Weight.funs(Pl.Obj.weight(o))

def funs.with(o: Ob.Out, -t: U32, -n: Nat, -z: Nat, -bs: List<&2, Ob.Body>) -> {Funs(Ob.Obj.with(o, t, n, z, bs)) == 1n+n : Nat}:
  match o:
    case Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}:
      {==}

def funs.add(b: Em.Body, o: Ob.Obj) -> {Funs(Ob.Obj.add(b, o)) == 1n+Funs(o) : Nat}:
  match b o:
    case Em.Body{+t, +ls, +ps} Ob.Obj{+n, +z, +bs, Ob.Tables{+a, +c, +d, +e}}:
      +to = Ob.If.u32(U32.is_lt(Ob.Depth.ps(Ob.Code.depth(ps, Ob.Depth{0, 0, 0})), 2147483648), u => t, u => 4294967295)
      funs.with(Oj.Body.out(Em.Body{t, ls, ps}, Ob.Tables{a, c, d, e}), to, n, z, bs)

def funs.go(fs: List<&2, Nt.Fun>, +o: Ob.Obj) -> {Funs(Ob.Obj.funs(fs, o)) == Nat.add(List.length(&2, Nt.Fun, fs), Funs(o)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +k = List.length(&2, Nt.Fun, rest)
      +o2 = Ob.Obj.add(Em.Fun.put(f), o)
      Equal.trans(Nat, Funs(Ob.Obj.funs(rest, o2)), Nat.add(k, Funs(o2)), 1n+Nat.add(k, Funs(o)), funs.go(rest, o2),
        (%Equal.sym(Nat, Funs(o2), 1n+Funs(o), funs.add(Em.Fun.put(f), o)) : {Nat.add(k, _) == 1n+Nat.add(k, Funs(o)) : Nat}; K.add.succ(k, Funs(o)) : {Nat.add(k, Funs(o2)) == 1n+Nat.add(k, Funs(o)) : Nat}))

# FACT: it has as many functions as it was made of
def funs(+fs: List<&2, Nt.Fun>) -> {Funs(Ob.Obj.of(fs)) == List.length(&2, Nt.Fun, fs) : Nat}:
  Equal.trans(Nat, Funs(Ob.Obj.of(fs)), Nat.add(List.length(&2, Nt.Fun, fs), 0n), List.length(&2, Nt.Fun, fs), funs.go(fs, Ob.Obj.empty()), K.add.zero(List.length(&2, Nt.Fun, fs)))
