# The engine: an object names the homes that it lists
# ===================================================
#
# An object has tables with the names of the defs that it uses. The walk of a program goes
# through all names of these tables, and the test of the engine looks one name up in them. The
# two agree for each object that Object writes: each name of a table is found in it.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Emit/impl.bend as Em
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/proofs/out.bend as Ot
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Build/proofs/walk_homes.bend as H
import ../../../Compiler/Build/proofs/walk_names.bend as N
import ../../../Compiler/Build/proofs/walk_obj.bend as O
import ../impl.bend as En

# Tables
# ------

# each name of the table t is found in the table u
def Found(t: O.Tab(), +u: O.Tab()) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, k, _, lo, hi}:
      K.P2(H.True(O.Tab.has(u, k)), K.P2(Found(lo, u), Found(hi, u)))

def found.keep(t: O.Tab(), +u: O.Tab(), +j: N.Name(), +q: Ob.Place, h: Found(t, u)) -> Found(t, Nm.Trie.set(Ob.Place, j, Some{q}, u)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (a, r) = h
      (b, c) = r
      (O.set.keep(Sd.Name.is_eq(k, j), j, k, q, u, {==}, a), (found.keep(lo, u, j, q, b), found.keep(hi, u, j, q, c)))

def put.if(has: Bool, zero: Bool, -i: U32, -j: N.Name(), -x: Maybe<&2, Ob.Place>, -v: Maybe<&2, Ob.Place>, -lo: O.Tab(), -hi: O.Tab(), -lo2: O.Tab(), -hi2: O.Tab(), -u: O.Tab(),
  a: H.True(O.Tab.has(u, j)), b: Found(lo, u), c: Found(hi, u), d: Found(lo2, u), e: Found(hi2, u)) ->
  Found(Nm.Put.if(Ob.Place, has, zero, z => Nm.Trie.node{i, j, v, lo, hi}, z => Nm.Trie.node{i, j, x, lo2, hi}, z => Nm.Trie.node{i, j, x, lo, hi2}), u):
  match has zero:
    case True{} _:
      (a, (b, c))
    case False{} True{}:
      (a, (d, c))
    case False{} False{}:
      (a, (b, e))

# the name k, which u has, comes into t
def found.put(t: O.Tab(), +b: U32, +h: U32, +k: N.Name(), +v: Maybe<&2, Ob.Place>, +u: O.Tab(), +n: H.True(O.Tab.has(u, k)), f: Found(t, u)) -> Found(Nm.Trie.put(Ob.Place, t, b, h, k, v), u):
  match t:
    case Nm.Trie.empty{}:
      (n, (Unit{}, Unit{}))
    case Nm.Trie.node{+i, +j, +x, +lo, +hi}:
      (a, r) = f
      (l0, g0) = r
      +l = {l0 : Found(lo, u)}
      +g = {g0 : Found(hi, u)}
      put.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, x, v, lo, hi, Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, k, v), Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, k, v), u,
        a, l, g, found.put(lo, U32.shr(b), h, k, v, u, n, l), found.put(hi, U32.shr(b), h, k, v, u, n, g))

def set.new(+k: N.Name(), +q: Ob.Place, +t: O.Tab()) -> H.True(O.Tab.has(Nm.Trie.set(Ob.Place, k, Some{q}, t), k)):
  %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, Nm.Trie.set(Ob.Place, k, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, k, Some{q}, t)) : H.True(Maybe.is_some(&2, Ob.Place, _))
  {==}

def add.if(m: Maybe<&2, Ob.Place>, +k: N.Name(), +t: O.Tab(), f: Found(t, t)) -> Found(O.Added.t(Ob.Table.add.if(m, Nm.Name.hash(k), k, t)), O.Added.t(Ob.Table.add.if(m, Nm.Name.hash(k), k, t))):
  match m:
    case Some{_}:
      f
    case None{}:
      +h = Nm.Name.hash(k)
      +q = Ob.Table.free(t, h)
      found.put(t, h, h, k, Some{q}, Nm.Trie.set(Ob.Place, k, Some{q}, t), set.new(k, q, t), found.keep(t, t, k, q, f))

def add.found(+k: N.Name(), +t: O.Tab(), f: Found(t, t)) -> Found(O.Added.t(Ob.Table.add(k, t)), O.Added.t(Ob.Table.add(k, t))):
  add.if(Nm.Trie.get(Ob.Place, k, t), k, t, f)

# Codes
# -----

# one finds each def that the tables list
def Full(tb: Ob.Tables) -> Data:
  match tb:
    case Ob.Tables{_, +cs, +vs, +ts}:
      K.P2(Found(cs, cs), K.P2(Found(vs, vs), Found(ts, ts)))

def label.of(a: Ob.Added, +ls: O.Tab(), +cs: O.Tab(), +vs: O.Tab(), +ts: O.Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: Ob.Seq, +z: Nat, h: Full(Ob.Tables{ls, cs, vs, ts})) ->
  Full(Ot.tabs(Ob.Out.part(Ob.Added.named(a, ls2 => Ob.Tables{ls2, cs, vs, ts}, f), n, w, ps, z))):
  match a:
    case Ob.Added{_, _}:
      h

def label.full(o: Ob.Out, +j: N.Name(), -f: Ob.Place -> Ob.Part, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(Ob.Out.label(j, f, o))):
  match o:
    case Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      label.of(Ob.Table.add(j, ls), ls, cs, vs, ts, f, n, w, ps, z, h)

def def.of(t: Nt.Side, a: Ob.Added, +ls: O.Tab(), +cs: O.Tab(), +vs: O.Tab(), +ts: O.Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: Ob.Seq, +z: Nat, h: Full(O.Side.set(t, O.Added.t(a), Ob.Tables{ls, cs, vs, ts}))) ->
  Full(Ot.tabs(Ob.Out.part(O.Side.named(t, a, Ob.Tables{ls, cs, vs, ts}, f), n, w, ps, z))):
  match t a:
    case Nt.Side.call{} Ob.Added{_, _}:
      h
    case Nt.Side.value{} Ob.Added{_, _}:
      h
    case Nt.Side.tree{} Ob.Added{_, _}:
      h

def def.full(t: Nt.Side, o: Ob.Out, +j: N.Name(), -f: Ob.Place -> Ob.Part, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(Ob.Out.def(t, j, f, o))):
  match t o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (a, r) = h
      def.of(Nt.Side.call{}, Ob.Table.add(j, cs), ls, cs, vs, ts, f, n, w, ps, z, (add.found(j, cs, a), r))
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (a, r) = h
      (b, c) = r
      def.of(Nt.Side.value{}, Ob.Table.add(j, vs), ls, cs, vs, ts, f, n, w, ps, z, (a, (add.found(j, vs, b), c)))
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (a, r) = h
      (b, c) = r
      def.of(Nt.Side.tree{}, Ob.Table.add(j, ts), ls, cs, vs, ts, f, n, w, ps, z, (a, (b, add.found(j, ts, c))))

def tabs.full(-t: Ob.Tables, -u: Ob.Tables, e: {u == t : Ob.Tables}, h: Full(t)) -> Full(u):
  %Equal.sym(Ob.Tables, u, t, e) : Full(_)
  h

def pure.full(+a: Ob.Out, +b: Ob.Out, -m: Nat, p: Ot.Pure(a, b, m), h: Full(Ot.tabs(a))) -> Full(Ot.tabs(b)):
  tabs.full(Ot.tabs(a), Ot.tabs(b), Ot.pure.tabs(a, b, m, p), h)

def jump.fn.full(f: Nt.Fn, +o: Ob.Out, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(Ob.Emit.jump.fn(f, o))):
  match f:
    case Nt.Fn.rt{+u}:
      pure.full(o, Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o), 6n, Ot.pure.imm32(Ob.R.r11(), U32.from_nat(u), o), h)
    case Nt.Fn.def{+t, +j, +u}:
      +o1 = Ob.Out.bytes([65, 187], o)
      def.full(t, o1, j, p => Ob.Part.fn{t, p, u}, pure.full(o, o1, 2n, Ot.pure.bytes([65, 187], o), h))

def jump.full(+f: Nt.Fn, +k0: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(Ob.Emit.jump(f, k0, ctx, d, o))):
  +base = U32.sub(d, k0)
  +o1 = Ob.Copy.args.over(k0, base, ctx, o)
  +o2 = Ob.Shift.if(base, k0, ctx, o1)
  +o3 = Ob.Emit.jump.fn(f, o2)
  p12 = Ot.pure.then(o, o1, o2, Nat.mul(14n, Ot.Over.count(k0)), Nat.mul(7n, U32.to_nat(U32.min(k0, 8))), Ot.pure.copy_args_over(k0, base, ctx, o), Ot.pure.shift_if(base, k0, ctx, o1))
  pure.full(o3, Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3), 12n, Ot.pure.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3),
    jump.fn.full(f, o2, pure.full(o, o2, Nat.add(Nat.mul(14n, Ot.Over.count(k0)), Nat.mul(7n, U32.to_nat(U32.min(k0, 8)))), p12, h)))

def code.full(xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(Ob.Out.code(xs, ctx, d, o))):
  match xs:
    case Nil{}:
      h
    case Con{Em.Instr.op{+op}, +rest}:
      code.full(rest, ctx, Ob.Op.next_d(op, d), Ob.Emit.op(op, ctx, d, o), pure.full(o, Ob.Emit.op(op, ctx, d, o), 68n, Ot.pure.op(op, ctx, d, o), h))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o)
      code.full(rest, ctx, U32.inc(d), o2, pure.full(o, o2, 17n, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o, 10n, +r => Ot.pure.imm(r, hi, lo, o)), h))
    case Con{Em.Instr.mask{+m}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o)
      code.full(rest, ctx, U32.inc(d), o2, pure.full(o, o2, 17n, Ot.pure.push_with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o, 10n, +r => Ot.pure.mask(m, r, o)), h))
    case Con{Em.Instr.i32{+x}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o)
      code.full(rest, ctx, U32.inc(d), o2, pure.full(o, o2, 13n, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o, 6n, +r => Ot.pure.imm32(r, x, o)), h))
    case Con{Em.Instr.ctor{+j, +flags, +lo}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o)
      code.full(rest, ctx, U32.inc(d), o2,
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o, Full,
          +r => label.full(Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)), j, p => Ob.Part.ctor{p, flags, lo},
            pure.full(o, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)), 2n,
              Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)), 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), h))))
    case Con{Em.Instr.kind{+j}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o)
      code.full(rest, ctx, U32.inc(d), o2,
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o, Full,
          +r => label.full(Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)), j, p => Ob.Part.kind{p},
            pure.full(o, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)), 2n,
              Ot.pure.then(o, Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)), 1n, 1n, Ot.pure.rex_opt(0, 0, Ob.Reg.hi(r), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o))), h))))
    case Con{Em.Instr.lab{+j}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      code.full(rest, ctx, U32.inc(d), o2,
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, Full,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.label(j, p => Ob.Part.kind{p}, b0);
                 pure.full(b1, Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1), 4n, Ot.pure.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1),
                   label.full(b0, j, p => Ob.Part.kind{p}, pure.full(o, b0, 2n, Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), h))))))
    case Con{Em.Instr.ref{+hi, +t, +j, +u}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      code.full(rest, ctx, U32.inc(d), o2,
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, Full,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, b0);
                 pure.full(b1, Ob.Out.u32(hi, b1), 4n, Ot.pure.u32(hi, b1),
                   def.full(t, b0, j, p => Ob.Part.fn{t, p, u}, pure.full(o, b0, 2n, Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), h))))))
    case Con{Em.Instr.get{+i}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o)
      code.full(rest, ctx, U32.inc(d), o2, pure.full(o, o2, 14n, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o, 7n, +r => Ot.pure.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o)), h))
    case Con{Em.Instr.set{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.full(rest, ctx, a, Ob.Store.local(ctx, a, i, o), pure.full(o, Ob.Store.local(ctx, a, i, o), 14n, Ot.pure.store_local(ctx, a, i, o), h))
    case Con{Em.Instr.tee{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.full(rest, ctx, d, Ob.Store.local(ctx, a, i, o), pure.full(o, Ob.Store.local(ctx, a, i, o), 14n, Ot.pure.store_local(ctx, a, i, o), h))
    case Con{Em.Instr.reg{+i}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o)
      code.full(rest, ctx, U32.inc(d), o2, pure.full(o, o2, 14n, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o, 7n, +r => Ot.pure.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o)), h))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.full(rest, ctx, a, Ob.Store.reg(ctx, a, i, o), pure.full(o, Ob.Store.reg(ctx, a, i, o), 14n, Ot.pure.store_reg(ctx, a, i, o), h))
    case Con{Em.Instr.load{+off}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.full(rest, ctx, d, o2, pure.full(o, o2, 25n, Ot.pure.load(off, ctx, a, o), h))
    case Con{Em.Instr.store{+off}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.full(rest, ctx, a, o2, pure.full(o, o2, 25n, Ot.pure.store(off, ctx, a, b, o), h))
    case Con{Em.Instr.load8{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.full(rest, ctx, d, o2, pure.full(o, o2, 22n, Ot.pure.load8(ctx, a, o), h))
    case Con{Em.Instr.store8{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.full(rest, ctx, a, o2, pure.full(o, o2, 21n, Ot.pure.store8(ctx, a, b, o), h))
    case Con{Em.Instr.grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([65, 255, 87, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.full(rest, ctx, d, o2, pure.full(o, o2, 18n, Ot.pure.grow(ctx, a, o), h))
    case Con{Em.Instr.flat_load{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.full(rest, ctx, d, o2, pure.full(o, o2, 25n, Ot.pure.flat_load(ctx, a, o), h))
    case Con{Em.Instr.flat_store{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.full(rest, ctx, a, o2, pure.full(o, o2, 25n, Ot.pure.flat_store(ctx, a, b, o), h))
    case Con{Em.Instr.flat_grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([65, 255, 87, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.full(rest, ctx, d, o2, pure.full(o, o2, 18n, Ot.pure.flat_grow(ctx, a, o), h))
    case Con{Em.Instr.call{+u, +k0}, +rest}:
      code.full(rest, ctx, U32.inc(U32.sub(d, k0)), Ob.Emit.call(u, k0, ctx, d, o), pure.full(o, Ob.Emit.call(u, k0, ctx, d, o), Ot.Call.bound(k0), Ot.pure.call(u, k0, ctx, d, o), h))
    case Con{Em.Instr.jump{+f, +k0}, +rest}:
      code.full(rest, ctx, 0, Ob.Emit.jump(f, k0, ctx, d, o), jump.full(f, k0, ctx, d, o, h))
    case Con{Em.Instr.goto{+t}, +rest}:
      code.full(rest, ctx, 0, Ob.Emit.goto(t, ctx, d, o), pure.full(o, Ob.Emit.goto(t, ctx, d, o), Ot.Goto.bound(t), Ot.pure.goto(t, ctx, d, o), h))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +ob0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)} : Ob.Out}
      +ob = Ob.Out.code(b, ctx, d0, ob0)
      +oj = Ob.Out.if.join(o_t, oa, ob)
      code.full(rest, ctx, d, oj,
        tabs.full(Ot.tabs(ob), Ot.tabs(oj), Ot.if_join.tabs(o_t, oa, ob),
          code.full(b, ctx, d0, ob0,
            tabs.full(Ot.tabs(oa), Ob.Out.tables(oa), O.out.tables.eq(oa),
              code.full(a, ctx, d0, oa0,
                tabs.full(Ot.tabs(o_t), Ob.Out.tables(o_t), O.out.tables.eq(o_t), pure.full(o, o_t, 10n, Ot.pure.if_test(ctx, d0, o), h)))))))
    case Con{Em.Instr.when{+a}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +oj = Ob.Out.when.join(o_t, oa)
      code.full(rest, ctx, d0, oj,
        tabs.full(Ot.tabs(oa), Ot.tabs(oj), Ot.when_join.tabs(o_t, oa),
          code.full(a, ctx, d0, oa0,
            tabs.full(Ot.tabs(o_t), Ob.Out.tables(o_t), O.out.tables.eq(o_t), pure.full(o, o_t, 10n, Ot.pure.if_test(ctx, d0, o), h)))))

# Objects
# -------

def with.full(o: Ob.Out, -t: U32, -n: Nat, -size: Nat, -bs: List<&2, Ob.Body>, h: Full(Ot.tabs(o))) -> Full(O.Obj.tabs(Ob.Obj.with(o, t, n, size, bs))):
  match o:
    case Ob.Out{_, _, _, _, _}:
      h

def body.full(b: Em.Body, o: Ob.Obj, h: Full(O.Obj.tabs(o))) -> Full(O.Obj.tabs(Ob.Obj.add(b, o))):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +size, +bs, +tb}:
      +p = Ob.Body.arity(t)
      +m = Ob.Locals.total(p, ls)
      +peak = Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0}))
      +ctx = {Ob.Ctx{m, Ob.Spills.of(peak)} : Ob.Ctx}
      +o0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, tb} : Ob.Out}
      +o1 = Ob.Out.prologue(p, ctx, o0)
      +o2 = Ob.Out.code(xs, ctx, 0, o1)
      with.full(Ob.X.epilogue(o2), t, n, size, bs,
        pure.full(o2, Ob.X.epilogue(o2), 5n, Ot.pure.epilogue(o2),
          code.full(xs, ctx, 0, o1, pure.full(o0, o1, Nat.add(11n, Nat.mul(14n, U32.to_nat(p))), Ot.pure.prologue(p, ctx, o0), h))))

def funs.full(fs: List<&2, Nt.Fun>, +o: Ob.Obj, h: Full(O.Obj.tabs(o))) -> Full(O.Obj.tabs(Ob.Obj.funs(fs, o))):
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      funs.full(rest, Ob.Obj.add(Em.Fun.put(f), o), body.full(Em.Fun.put(f), o, h))

def of.full(+fs: List<&2, Nt.Fun>) -> Full(O.Obj.tabs(Ob.Obj.of(fs))):
  funs.full(fs, Ob.Obj.empty(), (Unit{}, (Unit{}, Unit{})))

def opt.full(o: Dr.Opt, -ks: List<&2, List<&2, Word(8n)>>) -> Full(O.Obj.tabs(Bd.Out.obj(Bd.Out.of(o, ks)))):
  match o:
    case Dr.Opt{+bs, _}:
      of.full(Sl.Home.funs(bs))

# FACT: one finds each def that the object of a def lists
def out.full(kn: Bd.Known, +s: Nt.Side, +d: Bk.Def) -> Full(O.Obj.tabs(Bd.Out.obj(Bd.Known.out(kn, s, d)))):
  match kn:
    case Bd.Known{+n, +sg, +ifs}:
      +r = Bd.Scope.of(Bd.Def.names(d), ifs)
      opt.full(Bd.Def.opt(s, n, sg, r, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(r))

# Homes
# -----

# the object o names each of the homes hs
def Names(hs: List<&2, Nt.Home>, +o: Ob.Obj) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{j, rest}:
      K.P2(H.True(En.Obj.names(o, j)), Names(rest, o))

def Side.tab(o: Ob.Obj, s: Nt.Side) -> O.Tab():
  match o s:
    case Ob.Obj{_, _, _, Ob.Tables{_, cs, _, _}} Nt.Side.call{}:
      cs
    case Ob.Obj{_, _, _, Ob.Tables{_, _, vs, _}} Nt.Side.value{}:
      vs
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, ts}} Nt.Side.tree{}:
      ts

def names.is(o: Ob.Obj, s: Nt.Side, -k: N.Name()) -> {En.Obj.names(o, Nt.Home.def{s, k}) == O.Tab.has(Side.tab(o, s), k) : Bool}:
  match o s:
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Nt.Side.call{}:
      {==}
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Nt.Side.value{}:
      {==}
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Nt.Side.tree{}:
      {==}

def table.names(t: O.Tab(), +s: Nt.Side, +r: List<&2, Nt.Home>, +o: Ob.Obj, f: Found(t, Side.tab(o, s)), n: Names(r, o)) -> Names(Ob.Table.homes(s, t, r), o):
  match t:
    case Nm.Trie.empty{}:
      n
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (a, x) = f
      (b, c) = x
      ((%Equal.sym(Bool, En.Obj.names(o, Nt.Home.def{s, k}), O.Tab.has(Side.tab(o, s), k), names.is(o, s, k)) : H.True(_); a), table.names(lo, s, Ob.Table.homes(s, hi, r), o, b, table.names(hi, s, r, o, c, n)))

def obj.names(o: Ob.Obj, h: Full(O.Obj.tabs(o))) -> Names(Ob.Obj.homes(o, Nil{}), o):
  match o:
    case Ob.Obj{+n, +size, +bs, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (a, r) = h
      (b, c) = r
      +o0 = {Ob.Obj{n, size, bs, Ob.Tables{ls, cs, vs, ts}} : Ob.Obj}
      table.names(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), o0, a,
        table.names(vs, Nt.Side.value{}, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}), o0, b, table.names(ts, Nt.Side.tree{}, Nil{}, o0, c, Unit{})))

def names.if(hit: Bool, +j: Nt.Home, -rest: List<&2, Nt.Home>, -o: Ob.Obj, +h: Nt.Home, e: {Nt.Home.is_eq(j, h) == hit : Bool}, a: H.True(En.Obj.names(o, j)), has: H.True(Bool.or(hit, Bp.Homes.has(rest, h))),
  next: H.True(Bp.Homes.has(rest, h)) -> H.True(En.Obj.names(o, h))) -> H.True(En.Obj.names(o, h)):
  match hit:
    case True{}:
      %H.home.eq(j, h, e) : H.True(En.Obj.names(o, _))
      a
    case False{}:
      next(has)

# FACT: a home of the list is a home that o names
def names.at(hs: List<&2, Nt.Home>, +o: Ob.Obj, +h: Nt.Home, n: Names(hs, o), has: H.True(Bp.Homes.has(hs, h))) -> H.True(En.Obj.names(o, h)):
  match hs:
    case Nil{}:
      K.ff(H.True(En.Obj.names(o, h)), has)
    case Con{+j, +rest}:
      (a, b) = n
      names.if(Nt.Home.is_eq(j, h), j, rest, o, h, {==}, a, has, x => names.at(rest, o, h, b, x))
