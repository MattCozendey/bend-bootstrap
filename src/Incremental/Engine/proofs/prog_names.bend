# The engine: an object finds each home that it lists
# ===================================================
#
# Obj.homes lists the names in the tables of an object, and Obj.names looks for one of them by
# its hash. The test of the engine lists the homes of an object, and asks the users of a home
# that went by their names. For the objects that Object makes the two agree: each token of a
# code keeps it so for each name k (Fair). Build/proofs/walk_obj.bend says what else a token does.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Emit/impl.bend as Em
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/proofs/out.bend as Ot
import ../../../Compiler/Build/proofs/walk_obj.bend as Wo
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as En
import ./prog_one.bend as Po

def Name() -> Data:
  List<&2, Word(8n)>

def Tab() -> Data:
  Nm.Trie<Ob.Place>

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# Bools
# -----

# one of the two
def or.case(a: Bool, -b: Bool, -g: Data, h: T(Bool.or(a, b)), l: (T(a) -> g), r: (T(b) -> g)) -> g:
  match a:
    case True{}:
      l(h)
    case False{}:
      r(h)

# a implies b
def Then(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def then.get(a: Bool, -b: Bool, h: T(Then(a, b)), x: T(a)) -> T(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(T(b), x)

def then.of(a: Bool, -b: Bool, f: (T(a) -> T(b))) -> T(Then(a, b)):
  match a:
    case True{}:
      f({==})
    case False{}:
      {==}

# Tables
# ------

# whether a node of the table has the name k
def Listed(t: Tab(), +k: Name()) -> Bool:
  match t:
    case Nm.Trie.empty{}:
      False{}
    case Nm.Trie.node{_, j, _, lo, hi}:
      Bool.or(Sd.Name.is_eq(j, k), Bool.or(Listed(lo, k), Listed(hi, k)))

def has(+t: Tab(), +k: Name()) -> Bool:
  Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, k, t))

def Fair(+t: Tab(), +k: Name()) -> Bool:
  Then(Listed(t, k), has(t, k))

def put.lo(+a: Bool, +x: Bool, -y: Bool, +z: Bool, +q: Bool, h: T(Bool.or(a, Bool.or(z, y))), f: (T(z) -> T(Bool.or(q, x)))) -> T(Bool.or(q, Bool.or(a, Bool.or(x, y)))):
  or.case(a, Bool.or(z, y), T(Bool.or(q, Bool.or(a, Bool.or(x, y)))), h, i => Po.in.r(q, Bool.or(a, Bool.or(x, y)), Po.in.l(a, Bool.or(x, y), i)),
    i => or.case(z, y, T(Bool.or(q, Bool.or(a, Bool.or(x, y)))), i,
      u => or.case(q, x, T(Bool.or(q, Bool.or(a, Bool.or(x, y)))), f(u), v => Po.in.l(q, Bool.or(a, Bool.or(x, y)), v), v => Po.in.r(q, Bool.or(a, Bool.or(x, y)), Po.in.r(a, Bool.or(x, y), Po.in.l(x, y, v)))),
      u => Po.in.r(q, Bool.or(a, Bool.or(x, y)), Po.in.r(a, Bool.or(x, y), Po.in.r(x, y, u)))))

def put.hi(+a: Bool, +x: Bool, +y: Bool, -z: Bool, +q: Bool, h: T(Bool.or(a, Bool.or(x, z))), f: (T(z) -> T(Bool.or(q, y)))) -> T(Bool.or(q, Bool.or(a, Bool.or(x, y)))):
  or.case(a, Bool.or(x, z), T(Bool.or(q, Bool.or(a, Bool.or(x, y)))), h, i => Po.in.r(q, Bool.or(a, Bool.or(x, y)), Po.in.l(a, Bool.or(x, y), i)),
    i => or.case(x, z, T(Bool.or(q, Bool.or(a, Bool.or(x, y)))), i, u => Po.in.r(q, Bool.or(a, Bool.or(x, y)), Po.in.r(a, Bool.or(x, y), Po.in.l(x, y, u))),
      u => or.case(q, y, T(Bool.or(q, Bool.or(a, Bool.or(x, y)))), f(u), v => Po.in.l(q, Bool.or(a, Bool.or(x, y)), v), v => Po.in.r(q, Bool.or(a, Bool.or(x, y)), Po.in.r(a, Bool.or(x, y), Po.in.r(x, y, v))))))

def put.if(here: Bool, zero: Bool, +i: U32, +l: Name(), +u: Maybe<&2, Ob.Place>, +v: Maybe<&2, Ob.Place>, +lo: Tab(), +hi: Tab(), +lo2: Tab(), +hi2: Tab(), +j: Name(), +k: Name(),
  e: T(Listed(Nm.Put.if(Ob.Place, here, zero, x => Nm.Trie.node{i, l, v, lo, hi}, x => Nm.Trie.node{i, l, u, lo2, hi}, x => Nm.Trie.node{i, l, u, lo, hi2}), k)), fl: (T(Listed(lo2, k)) -> T(Bool.or(Sd.Name.is_eq(j, k), Listed(lo, k)))), fh: (T(Listed(hi2, k)) -> T(Bool.or(Sd.Name.is_eq(j, k), Listed(hi, k))))) ->
  T(Bool.or(Sd.Name.is_eq(j, k), Listed(Nm.Trie.node{i, l, u, lo, hi}, k))):
  match here zero:
    case True{} _:
      Po.in.r(Sd.Name.is_eq(j, k), Listed(Nm.Trie.node{i, l, u, lo, hi}, k), e)
    case False{} True{}:
      put.lo(Sd.Name.is_eq(l, k), Listed(lo, k), Listed(hi, k), Listed(lo2, k), Sd.Name.is_eq(j, k), e, fl)
    case False{} False{}:
      put.hi(Sd.Name.is_eq(l, k), Listed(lo, k), Listed(hi, k), Listed(hi2, k), Sd.Name.is_eq(j, k), e, fh)

# a table with the name j more has no other name more
def put.listed(t: Tab(), +b: U32, +h: U32, +j: Name(), +v: Maybe<&2, Ob.Place>, +k: Name(), e: T(Listed(Nm.Trie.put(Ob.Place, t, b, h, j, v), k))) -> T(Bool.or(Sd.Name.is_eq(j, k), Listed(t, k))):
  match t:
    case Nm.Trie.empty{}:
      e
    case Nm.Trie.node{+i, +l, +u, +lo, +hi}:
      put.if(Nm.Node.has(i, l, h, j), Nm.Bit.is_zero(b), i, l, u, v, lo, hi, Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, j, v), Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, j, v), j, k, e, x => put.listed(lo, U32.shr(b), h, j, v, k, x), x => put.listed(hi, U32.shr(b), h, j, v, k, x))

def set.other(+j: Name(), +k: Name(), +v: Maybe<&2, Ob.Place>, +t: Tab(), +ne: {Sd.Name.is_eq(k, j) == False{} : Bool}, h: T(Fair(t, k)), e: T(Listed(Nm.Trie.set(Ob.Place, j, v, t), k))) -> T(has(Nm.Trie.set(Ob.Place, j, v, t), k)):
  %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, Nm.Trie.set(Ob.Place, j, v, t)), Nm.Trie.get(Ob.Place, k, t), Np.get.other(Ob.Place, k, j, v, t, ne)) : T(Maybe.is_some(&2, Ob.Place, _))
  then.get(Listed(t, k), has(t, k), h, (%Np.name.sym(k, j, ne) : T(Bool.or(_, Listed(t, k))); put.listed(t, Nm.Name.hash(j), Nm.Name.hash(j), j, v, k, e)))

def set.fair(hit: Bool, +j: Name(), +k: Name(), +q: Ob.Place, +t: Tab(), +e: {Sd.Name.is_eq(k, j) == hit : Bool}, h: T(Fair(t, k))) -> T(Fair(Nm.Trie.set(Ob.Place, j, Some{q}, t), k)):
  match hit:
    case True{}:
      then.of(Listed(Nm.Trie.set(Ob.Place, j, Some{q}, t), k), has(Nm.Trie.set(Ob.Place, j, Some{q}, t), k), x =>
        (%Equal.sym(Name(), k, j, Np.name.eq(k, j, e)) : T(has(Nm.Trie.set(Ob.Place, j, Some{q}, t), _));
         %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, j, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, j, Some{q}, t)) : T(Maybe.is_some(&2, Ob.Place, _));
         {==}))
    case False{}:
      then.of(Listed(Nm.Trie.set(Ob.Place, j, Some{q}, t), k), has(Nm.Trie.set(Ob.Place, j, Some{q}, t), k), x => set.other(j, k, Some{q}, t, e, h, x))

def add.if(m: Maybe<&2, Ob.Place>, +j: Name(), +k: Name(), +t: Tab(), h: T(Fair(t, k))) -> T(Fair(Wo.Added.t(Ob.Table.add.if(m, Nm.Name.hash(j), j, t)), k)):
  match m:
    case Some{_}:
      h
    case None{}:
      set.fair(Sd.Name.is_eq(k, j), j, k, Ob.Table.free(t, Nm.Name.hash(j)), t, {==}, h)

# LEMMA: a table with one name more
def add(+j: Name(), +k: Name(), +t: Tab(), h: T(Fair(t, k))) -> T(Fair(Wo.Added.t(Ob.Table.add(j, t)), k)):
  add.if(Nm.Trie.get(Ob.Place, j, t), j, k, t, h)

# Codes
# -----

def Side.tab(s: Nt.Side, t: Ob.Tables) -> Tab():
  match s t:
    case Nt.Side.call{} Ob.Tables{_, cs, _, _}:
      cs
    case Nt.Side.value{} Ob.Tables{_, _, vs, _}:
      vs
    case Nt.Side.tree{} Ob.Tables{_, _, _, ts}:
      ts

def Out.fair(+o: Ob.Out, +s: Nt.Side, +k: Name()) -> Bool:
  Fair(Side.tab(s, Ot.tabs(o)), k)

def label.of(a: Ob.Added, +cs: Tab(), +vs: Tab(), +ts: Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: Ob.Seq, +z: Nat, s: Nt.Side, +k: Name(), h: T(Fair(Side.tab(s, Ob.Tables{Wo.Added.t(a), cs, vs, ts}), k))) ->
  T(Out.fair(Ob.Out.part(Ob.Added.named(a, ls2 => Ob.Tables{ls2, cs, vs, ts}, f), n, w, ps, z), s, k)):
  match a s:
    case Ob.Added{_, _} Nt.Side.call{}:
      h
    case Ob.Added{_, _} Nt.Side.value{}:
      h
    case Ob.Added{_, _} Nt.Side.tree{}:
      h

def labels.any(-a: Tab(), -b: Tab(), +cs: Tab(), +vs: Tab(), +ts: Tab(), s: Nt.Side, +k: Name(), h: T(Fair(Side.tab(s, Ob.Tables{a, cs, vs, ts}), k))) -> T(Fair(Side.tab(s, Ob.Tables{b, cs, vs, ts}), k)):
  match s:
    case Nt.Side.call{}:
      h
    case Nt.Side.value{}:
      h
    case Nt.Side.tree{}:
      h

# a part that names a label
def label.fair(o: Ob.Out, +j: Name(), -f: Ob.Place -> Ob.Part, +s: Nt.Side, +k: Name(), h: T(Out.fair(o, s, k))) -> T(Out.fair(Ob.Out.label(j, f, o), s, k)):
  match o:
    case Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      label.of(Ob.Table.add(j, ls), cs, vs, ts, f, n, w, ps, z, s, k, labels.any(ls, Wo.Added.t(Ob.Table.add(j, ls)), cs, vs, ts, s, k, h))

# the table of the side t has the name j more
def side.fair(t: Nt.Side, s: Nt.Side, tb: Ob.Tables, +j: Name(), +k: Name(), h: T(Fair(Side.tab(s, tb), k))) -> T(Fair(Side.tab(s, Wo.Side.set(t, Wo.Added.t(Ob.Table.add(j, Side.tab(t, tb))), tb)), k)):
  match t s tb:
    case Nt.Side.call{} Nt.Side.call{} Ob.Tables{_, +cs, _, _}:
      add(j, k, cs, h)
    case Nt.Side.call{} Nt.Side.value{} Ob.Tables{_, _, _, _}:
      h
    case Nt.Side.call{} Nt.Side.tree{} Ob.Tables{_, _, _, _}:
      h
    case Nt.Side.value{} Nt.Side.call{} Ob.Tables{_, _, _, _}:
      h
    case Nt.Side.value{} Nt.Side.value{} Ob.Tables{_, _, +vs, _}:
      add(j, k, vs, h)
    case Nt.Side.value{} Nt.Side.tree{} Ob.Tables{_, _, _, _}:
      h
    case Nt.Side.tree{} Nt.Side.call{} Ob.Tables{_, _, _, _}:
      h
    case Nt.Side.tree{} Nt.Side.value{} Ob.Tables{_, _, _, _}:
      h
    case Nt.Side.tree{} Nt.Side.tree{} Ob.Tables{_, _, _, +ts}:
      add(j, k, ts, h)

def def.of(t: Nt.Side, a: Ob.Added, tb: Ob.Tables, -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: Ob.Seq, +z: Nat) -> {Ot.tabs(Ob.Out.part(Wo.Side.named(t, a, tb, f), n, w, ps, z)) == Wo.Side.set(t, Wo.Added.t(a), tb) : Ob.Tables}:
  match t a tb:
    case Nt.Side.call{} Ob.Added{_, _} Ob.Tables{_, _, _, _}:
      {==}
    case Nt.Side.value{} Ob.Added{_, _} Ob.Tables{_, _, _, _}:
      {==}
    case Nt.Side.tree{} Ob.Added{_, _} Ob.Tables{_, _, _, _}:
      {==}

# a part that names a function of the def j
def def.tabs(t: Nt.Side, o: Ob.Out, +j: Name(), -f: Ob.Place -> Ob.Part) -> {Ot.tabs(Ob.Out.def(t, j, f, o)) == Wo.Side.set(t, Wo.Added.t(Ob.Table.add(j, Side.tab(t, Ot.tabs(o)))), Ot.tabs(o)) : Ob.Tables}:
  match t o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.call{}, Ob.Table.add(j, cs), Ob.Tables{ls, cs, vs, ts}, f, n, w, ps, z)
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.value{}, Ob.Table.add(j, vs), Ob.Tables{ls, cs, vs, ts}, f, n, w, ps, z)
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.tree{}, Ob.Table.add(j, ts), Ob.Tables{ls, cs, vs, ts}, f, n, w, ps, z)

def tabs.fair(-t: Ob.Tables, -u: Ob.Tables, +s: Nt.Side, +k: Name(), e: {u == t : Ob.Tables}, h: T(Fair(Side.tab(s, t), k))) -> T(Fair(Side.tab(s, u), k)):
  %Equal.sym(Ob.Tables, u, t, e) : T(Fair(Side.tab(s, _), k))
  h

def pure.fair(+a: Ob.Out, +b: Ob.Out, -m: Nat, +s: Nt.Side, +k: Name(), p: Ot.Pure(a, b, m), h: T(Out.fair(a, s, k))) -> T(Out.fair(b, s, k)):
  tabs.fair(Ot.tabs(a), Ot.tabs(b), s, k, Ot.pure.tabs(a, b, m, p), h)

def def.fair(+t: Nt.Side, +o: Ob.Out, +j: Name(), -f: Ob.Place -> Ob.Part, +s: Nt.Side, +k: Name(), h: T(Out.fair(o, s, k))) -> T(Out.fair(Ob.Out.def(t, j, f, o), s, k)):
  tabs.fair(Wo.Side.set(t, Wo.Added.t(Ob.Table.add(j, Side.tab(t, Ot.tabs(o)))), Ot.tabs(o)), Ot.tabs(Ob.Out.def(t, j, f, o)), s, k, def.tabs(t, o, j, f), side.fair(t, s, Ot.tabs(o), j, k, h))

def jump.fn.fair(f: Nt.Fn, +o: Ob.Out, +s: Nt.Side, +k: Name(), h: T(Out.fair(o, s, k))) -> T(Out.fair(Ob.Emit.jump.fn(f, o), s, k)):
  match f:
    case Nt.Fn.rt{+u}:
      pure.fair(o, Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o), 6n, s, k, Ot.pure.imm32(Ob.R.r11(), U32.from_nat(u), o), h)
    case Nt.Fn.def{+t, +j, +u}:
      +o1 = Ob.Out.bytes([65, 187], o)
      def.fair(t, o1, j, p => Ob.Part.fn{t, p, u}, s, k, pure.fair(o, o1, 2n, s, k, Ot.pure.bytes([65, 187], o), h))

def jump.fair(+f: Nt.Fn, +k0: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +s: Nt.Side, +k: Name(), h: T(Out.fair(o, s, k))) -> T(Out.fair(Ob.Emit.jump(f, k0, ctx, d, o), s, k)):
  +base = U32.sub(d, k0)
  +o1 = Ob.Copy.args.over(k0, base, ctx, o)
  +o2 = Ob.Shift.if(base, k0, ctx, o1)
  +o3 = Ob.Emit.jump.fn(f, o2)
  p12 = Ot.pure.then(o, o1, o2, Nat.mul(14n, Ot.Over.count(k0)), Nat.mul(7n, U32.to_nat(U32.min(k0, 8))), Ot.pure.copy_args_over(k0, base, ctx, o), Ot.pure.shift_if(base, k0, ctx, o1))
  pure.fair(o3, Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3), 12n, s, k, Ot.pure.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3),
    jump.fn.fair(f, o2, s, k, pure.fair(o, o2, Nat.add(Nat.mul(14n, Ot.Over.count(k0)), Nat.mul(7n, U32.to_nat(U32.min(k0, 8)))), s, k, p12, h)))

def code.fair(xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +s: Nt.Side, +k: Name(), h: T(Out.fair(o, s, k))) -> T(Out.fair(Ob.Out.code(xs, ctx, d, o), s, k)):
  match xs:
    case Nil{}:
      h
    case Con{Em.Instr.op{+op}, +rest}:
      code.fair(rest, ctx, Ob.Op.next_d(op, d), Ob.Emit.op(op, ctx, d, o), s, k, pure.fair(o, Ob.Emit.op(op, ctx, d, o), 68n, s, k, Ot.pure.op(op, ctx, d, o), h))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o)
      code.fair(rest, ctx, U32.inc(d), o2, s, k, pure.fair(o, o2, 17n, s, k, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o, 10n, +r => Ot.pure.imm(r, hi, lo, o)), h))
    case Con{Em.Instr.mask{+m}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o)
      code.fair(rest, ctx, U32.inc(d), o2, s, k, pure.fair(o, o2, 17n, s, k, Ot.pure.push_with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o, 10n, +r => Ot.pure.mask(m, r, o)), h))
    case Con{Em.Instr.i32{+x}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o)
      code.fair(rest, ctx, U32.inc(d), o2, s, k, pure.fair(o, o2, 13n, s, k, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o, 6n, +r => Ot.pure.imm32(r, x, o)), h))
    case Con{Em.Instr.ctor{+j, +flags, +lo}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o)
      code.fair(rest, ctx, U32.inc(d), o2, s, k,
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o, tb => T(Fair(Side.tab(s, tb), k)),
          +r => label.fair(Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)), j, p => Ob.Part.ctor{p, flags, lo}, s, k,
            pure.fair(o, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)), 2n, s, k,
              Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)), 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), h))))
    case Con{Em.Instr.kind{+j}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o)
      code.fair(rest, ctx, U32.inc(d), o2, s, k,
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o, tb => T(Fair(Side.tab(s, tb), k)),
          +r => label.fair(Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)), j, p => Ob.Part.kind{p}, s, k,
            pure.fair(o, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)), 2n, s, k,
              Ot.pure.then(o, Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)), 1n, 1n, Ot.pure.rex_opt(0, 0, Ob.Reg.hi(r), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o))), h))))
    case Con{Em.Instr.lab{+j}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      code.fair(rest, ctx, U32.inc(d), o2, s, k,
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, tb => T(Fair(Side.tab(s, tb), k)),
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.label(j, p => Ob.Part.kind{p}, b0);
                 pure.fair(b1, Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1), 4n, s, k, Ot.pure.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1),
                   label.fair(b0, j, p => Ob.Part.kind{p}, s, k, pure.fair(o, b0, 2n, s, k, Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), h))))))
    case Con{Em.Instr.ref{+hi, +t, +j, +u}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      code.fair(rest, ctx, U32.inc(d), o2, s, k,
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, tb => T(Fair(Side.tab(s, tb), k)),
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, b0);
                 pure.fair(b1, Ob.Out.u32(hi, b1), 4n, s, k, Ot.pure.u32(hi, b1),
                   def.fair(t, b0, j, p => Ob.Part.fn{t, p, u}, s, k, pure.fair(o, b0, 2n, s, k, Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), h))))))
    case Con{Em.Instr.get{+i}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o)
      code.fair(rest, ctx, U32.inc(d), o2, s, k, pure.fair(o, o2, 14n, s, k, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o, 7n, +r => Ot.pure.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o)), h))
    case Con{Em.Instr.set{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.fair(rest, ctx, a, Ob.Store.local(ctx, a, i, o), s, k, pure.fair(o, Ob.Store.local(ctx, a, i, o), 14n, s, k, Ot.pure.store_local(ctx, a, i, o), h))
    case Con{Em.Instr.tee{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.fair(rest, ctx, d, Ob.Store.local(ctx, a, i, o), s, k, pure.fair(o, Ob.Store.local(ctx, a, i, o), 14n, s, k, Ot.pure.store_local(ctx, a, i, o), h))
    case Con{Em.Instr.reg{+i}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o)
      code.fair(rest, ctx, U32.inc(d), o2, s, k, pure.fair(o, o2, 14n, s, k, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o, 7n, +r => Ot.pure.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o)), h))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.fair(rest, ctx, a, Ob.Store.reg(ctx, a, i, o), s, k, pure.fair(o, Ob.Store.reg(ctx, a, i, o), 14n, s, k, Ot.pure.store_reg(ctx, a, i, o), h))
    case Con{Em.Instr.load{+off}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fair(rest, ctx, d, o2, s, k, pure.fair(o, o2, 25n, s, k, Ot.pure.load(off, ctx, a, o), h))
    case Con{Em.Instr.store{+off}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fair(rest, ctx, a, o2, s, k, pure.fair(o, o2, 25n, s, k, Ot.pure.store(off, ctx, a, b, o), h))
    case Con{Em.Instr.load8{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fair(rest, ctx, d, o2, s, k, pure.fair(o, o2, 22n, s, k, Ot.pure.load8(ctx, a, o), h))
    case Con{Em.Instr.store8{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fair(rest, ctx, a, o2, s, k, pure.fair(o, o2, 21n, s, k, Ot.pure.store8(ctx, a, b, o), h))
    case Con{Em.Instr.grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([65, 255, 87, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.fair(rest, ctx, d, o2, s, k, pure.fair(o, o2, 18n, s, k, Ot.pure.grow(ctx, a, o), h))
    case Con{Em.Instr.flat_load{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fair(rest, ctx, d, o2, s, k, pure.fair(o, o2, 25n, s, k, Ot.pure.flat_load(ctx, a, o), h))
    case Con{Em.Instr.flat_store{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.fair(rest, ctx, a, o2, s, k, pure.fair(o, o2, 25n, s, k, Ot.pure.flat_store(ctx, a, b, o), h))
    case Con{Em.Instr.flat_grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([65, 255, 87, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.fair(rest, ctx, d, o2, s, k, pure.fair(o, o2, 18n, s, k, Ot.pure.flat_grow(ctx, a, o), h))
    case Con{Em.Instr.call{+u, +k0}, +rest}:
      code.fair(rest, ctx, U32.inc(U32.sub(d, k0)), Ob.Emit.call(u, k0, ctx, d, o), s, k, pure.fair(o, Ob.Emit.call(u, k0, ctx, d, o), Ot.Call.bound(k0), s, k, Ot.pure.call(u, k0, ctx, d, o), h))
    case Con{Em.Instr.jump{+f, +k0}, +rest}:
      code.fair(rest, ctx, 0, Ob.Emit.jump(f, k0, ctx, d, o), s, k, jump.fair(f, k0, ctx, d, o, s, k, h))
    case Con{Em.Instr.goto{+t}, +rest}:
      code.fair(rest, ctx, 0, Ob.Emit.goto(t, ctx, d, o), s, k, pure.fair(o, Ob.Emit.goto(t, ctx, d, o), Ot.Goto.bound(t), s, k, Ot.pure.goto(t, ctx, d, o), h))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +ob0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)} : Ob.Out}
      +ob = Ob.Out.code(b, ctx, d0, ob0)
      +oj = Ob.Out.if.join(o_t, oa, ob)
      code.fair(rest, ctx, d, oj, s, k,
        tabs.fair(Ot.tabs(ob), Ot.tabs(oj), s, k, Ot.if_join.tabs(o_t, oa, ob),
          code.fair(b, ctx, d0, ob0, s, k,
            tabs.fair(Ot.tabs(oa), Ob.Out.tables(oa), s, k, Wo.out.tables.eq(oa),
              code.fair(a, ctx, d0, oa0, s, k,
                tabs.fair(Ot.tabs(o_t), Ob.Out.tables(o_t), s, k, Wo.out.tables.eq(o_t), pure.fair(o, o_t, 10n, s, k, Ot.pure.if_test(ctx, d0, o), h)))))))
    case Con{Em.Instr.when{+a}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +oj = Ob.Out.when.join(o_t, oa)
      code.fair(rest, ctx, d0, oj, s, k,
        tabs.fair(Ot.tabs(oa), Ot.tabs(oj), s, k, Ot.when_join.tabs(o_t, oa),
          code.fair(a, ctx, d0, oa0, s, k,
            tabs.fair(Ot.tabs(o_t), Ob.Out.tables(o_t), s, k, Wo.out.tables.eq(o_t), pure.fair(o, o_t, 10n, s, k, Ot.pure.if_test(ctx, d0, o), h)))))

# Objects
# -------

def Obj.fair(+o: Ob.Obj, +s: Nt.Side, +k: Name()) -> Bool:
  Fair(Side.tab(s, Wo.Obj.tabs(o)), k)

def with.fair(o: Ob.Out, -t: U32, -n: Nat, -size: Nat, -bs: List<&2, Ob.Body>, -s: Nt.Side, -k: Name(), h: T(Out.fair(o, s, k))) -> T(Obj.fair(Ob.Obj.with(o, t, n, size, bs), s, k)):
  match o:
    case Ob.Out{_, _, _, _, _}:
      h

def body.fair(b: Em.Body, o: Ob.Obj, +s: Nt.Side, +k: Name(), h: T(Obj.fair(o, s, k))) -> T(Obj.fair(Ob.Obj.add(b, o), s, k)):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +size, +bs, +tb}:
      +p = Ob.Body.arity(t)
      +m = Ob.Locals.total(p, ls)
      +peak = Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0}))
      +ctx = {Ob.Ctx{m, Ob.Spills.of(peak)} : Ob.Ctx}
      +o0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, tb} : Ob.Out}
      +o1 = Ob.Out.prologue(p, ctx, o0)
      +o2 = Ob.Out.code(xs, ctx, 0, o1)
      with.fair(Ob.X.epilogue(o2), t, n, size, bs, s, k,
        pure.fair(o2, Ob.X.epilogue(o2), 5n, s, k, Ot.pure.epilogue(o2),
          code.fair(xs, ctx, 0, o1, s, k, pure.fair(o0, o1, Nat.add(11n, Nat.mul(14n, U32.to_nat(p))), s, k, Ot.pure.prologue(p, ctx, o0), h))))

def funs.fair(fs: List<&2, Nt.Fun>, +o: Ob.Obj, +s: Nt.Side, +k: Name(), h: T(Obj.fair(o, s, k))) -> T(Obj.fair(Ob.Obj.funs(fs, o), s, k)):
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      funs.fair(rest, Ob.Obj.add(Em.Fun.put(f), o), s, k, body.fair(Em.Fun.put(f), o, s, k, h))

def none.fair(s: Nt.Side, -k: Name()) -> T(Obj.fair(Ob.Obj.empty(), s, k)):
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

# the object of some functions finds the def k, for its side s, when a table lists it
def of.fair(+fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: Name()) -> T(Obj.fair(Ob.Obj.of(fs), s, k)):
  funs.fair(fs, Ob.Obj.empty(), s, k, none.fair(s, k))

# The list of the homes
# ---------------------

def and.map(a: Bool, -b: Bool, -c: Bool, h: T(Bool.and(a, b)), f: (T(b) -> T(c))) -> T(Bool.and(a, c)):
  match a:
    case True{}:
      f(h)
    case False{}:
      K.ff(T(Bool.and(False{}, c)), h)

def side.of(h: Nt.Home) -> Nt.Side:
  match h:
    case Nt.Home.def{s, _}:
      s
    case Nt.Home.rt{}:
      Nt.Side.call{}

def name.of(h: Nt.Home) -> Name():
  match h:
    case Nt.Home.def{_, k}:
      k
    case Nt.Home.rt{}:
      Nil{}

def side.refl(s: Nt.Side) -> T(Nt.Side.is_eq(s, s)):
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def same.home(+s: Nt.Side, +j: Name(), +t: Nt.Side, +k: Name(), e: T(En.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{t, k}))) -> T(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(j, k))):
  %Po.home.eq(Nt.Home.def{s, j}, Nt.Home.def{t, k}, e) : T(Bool.and(Nt.Side.is_eq(s, side.of(_)), Sd.Name.is_eq(j, name.of(_))))
  K.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(j, j), side.refl(s), Np.name.refl(j))

# a home of the side t in the list of the table m, which is of the side s
def listed.in(m: Tab(), +s: Nt.Side, +r: List<&2, Nt.Home>, +t: Nt.Side, +k: Name(), e: T(En.Homes.are_in(Ob.Table.homes(s, m, r), Nt.Home.def{t, k}))) -> T(Bool.or(Bool.and(Nt.Side.is_eq(s, t), Listed(m, k)), En.Homes.are_in(r, Nt.Home.def{t, k}))):
  match m:
    case Nm.Trie.empty{}:
      Po.in.r(Bool.and(Nt.Side.is_eq(s, t), False{}), En.Homes.are_in(r, Nt.Home.def{t, k}), e)
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      +h = {Nt.Home.def{t, k} : Nt.Home}
      +q = Nt.Side.is_eq(s, t)
      +a = Sd.Name.is_eq(j, k)
      +l = Listed(lo, k)
      +c = Listed(hi, k)
      +all = Bool.and(q, Bool.or(a, Bool.or(l, c)))
      +out = En.Homes.are_in(r, h)
      or.case(En.Home.is_eq(Nt.Home.def{s, j}, h), En.Homes.are_in(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), h), T(Bool.or(all, out)), e,
        x => Po.in.l(all, out, and.map(q, a, Bool.or(a, Bool.or(l, c)), same.home(s, j, t, k, x), y => Po.in.l(a, Bool.or(l, c), y))),
        x => or.case(Bool.and(q, l), En.Homes.are_in(Ob.Table.homes(s, hi, r), h), T(Bool.or(all, out)), listed.in(lo, s, Ob.Table.homes(s, hi, r), t, k, x),
          y => Po.in.l(all, out, and.map(q, l, Bool.or(a, Bool.or(l, c)), y, z => Po.in.r(a, Bool.or(l, c), Po.in.l(l, c, z)))),
          y => or.case(Bool.and(q, c), out, T(Bool.or(all, out)), listed.in(hi, s, r, t, k, y),
            z => Po.in.l(all, out, and.map(q, c, Bool.or(a, Bool.or(l, c)), z, u => Po.in.r(a, Bool.or(l, c), Po.in.r(l, c, u)))), z => Po.in.r(all, out, z))))

def homes.listed(o: Ob.Obj, s: Nt.Side, +k: Name(), e: T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), Nt.Home.def{s, k}))) -> T(Listed(Side.tab(s, Wo.Obj.tabs(o)), k)):
  match o s:
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.call{}:
      +rt = Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})
      or.case(Listed(cs, k), En.Homes.are_in(Ob.Table.homes(Nt.Side.value{}, vs, rt), Nt.Home.def{Nt.Side.call{}, k}), T(Listed(cs, k)), listed.in(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, rt), Nt.Side.call{}, k, e), x => x,
        x => K.ff(T(Listed(cs, k)), listed.in(ts, Nt.Side.tree{}, Nil{}, Nt.Side.call{}, k, listed.in(vs, Nt.Side.value{}, rt, Nt.Side.call{}, k, x))))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.value{}:
      +rt = Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})
      or.case(Listed(vs, k), En.Homes.are_in(rt, Nt.Home.def{Nt.Side.value{}, k}), T(Listed(vs, k)), listed.in(vs, Nt.Side.value{}, rt, Nt.Side.value{}, k, listed.in(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, rt), Nt.Side.value{}, k, e)), x => x,
        x => K.ff(T(Listed(vs, k)), listed.in(ts, Nt.Side.tree{}, Nil{}, Nt.Side.value{}, k, x)))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.tree{}:
      +rt = Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})
      or.case(Listed(ts, k), False{}, T(Listed(ts, k)), listed.in(ts, Nt.Side.tree{}, Nil{}, Nt.Side.tree{}, k, listed.in(vs, Nt.Side.value{}, rt, Nt.Side.tree{}, k, listed.in(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, rt), Nt.Side.tree{}, k, e))), x => x, x => K.ff(T(Listed(ts, k)), x))

# no table lists the runtime
def table.no.rt(m: Tab(), +s: Nt.Side, +r: List<&2, Nt.Home>, e: T(En.Homes.are_in(Ob.Table.homes(s, m, r), Nt.Home.rt{}))) -> T(En.Homes.are_in(r, Nt.Home.rt{})):
  match m:
    case Nm.Trie.empty{}:
      e
    case Nm.Trie.node{_, _, _, +lo, +hi}:
      table.no.rt(hi, s, r, table.no.rt(lo, s, Ob.Table.homes(s, hi, r), e))

def homes.no.rt(o: Ob.Obj, -g: Data, e: T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), Nt.Home.rt{}))) -> g:
  match o:
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}}:
      +rt = Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})
      K.ff(g, table.no.rt(ts, Nt.Side.tree{}, Nil{}, table.no.rt(vs, Nt.Side.value{}, rt, table.no.rt(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, rt), e))))

def names.if(o: Ob.Obj, s: Nt.Side, +k: Name(), h: T(has(Side.tab(s, Wo.Obj.tabs(o)), k))) -> T(En.Obj.names(o, Nt.Home.def{s, k})):
  match o s:
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Nt.Side.call{}:
      h
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Nt.Side.value{}:
      h
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Nt.Side.tree{}:
      h

# FACT: the object of some functions names each home that it lists
def names.found(+fs: List<&2, Nt.Fun>, j: Nt.Home, e: T(En.Homes.are_in(Ob.Obj.homes(Ob.Obj.of(fs), Nil{}), j))) -> T(En.Obj.names(Ob.Obj.of(fs), j)):
  match j:
    case Nt.Home.rt{}:
      homes.no.rt(Ob.Obj.of(fs), T(En.Obj.names(Ob.Obj.of(fs), Nt.Home.rt{})), e)
    case Nt.Home.def{+s, +k}:
      +o = Ob.Obj.of(fs)
      +t = Side.tab(s, Wo.Obj.tabs(o))
      names.if(o, s, k, then.get(Listed(t, k), has(t, k), of.fair(fs, s, k), homes.listed(o, s, k, e)))
