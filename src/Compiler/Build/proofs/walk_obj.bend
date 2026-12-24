# Build: an object has each home that its functions name
# ======================================================
#
# Object writes x86-64 code directly into an Out buffer. Each instruction that names a
# function puts its def into a table of the object, where it stays; and the homes of the
# object are the names of these tables.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Link/impl.bend as Lk
import ../../Link/proofs/out.bend as Ot
import ../program.bend as Bp
import ./kit.bend as K
import ./walk_homes.bend as H
import ./walk_ends.bend as E
import ./walk_names.bend as N
import ./walk_ins.bend as I

def or.assoc(a: Bool, -b: Bool, -c: Bool, h: H.True(Bool.or(Bool.or(a, b), c))) -> H.True(Bool.or(a, Bool.or(b, c))):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# Tables
# ------

def Tab() -> Data:
  Nm.Trie<Ob.Place>

def Tab.has(t: Tab(), +k: N.Name()) -> Bool:
  Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, k, t))

# the table of the side s has the def k
def Tables.has(t: Ob.Tables, s: Nt.Side, +k: N.Name()) -> Bool:
  match t s:
    case Ob.Tables{_, cs, _, _} Nt.Side.call{}:
      Tab.has(cs, k)
    case Ob.Tables{_, _, vs, _} Nt.Side.value{}:
      Tab.has(vs, k)
    case Ob.Tables{_, _, _, ts} Nt.Side.tree{}:
      Tab.has(ts, k)

def Added.t(a: Ob.Added) -> Tab():
  match a:
    case Ob.Added{t, _}:
      t

def set.keep(hit: Bool, +j: N.Name(), +k: N.Name(), +q: Ob.Place, +t: Tab(), e: {Sd.Name.is_eq(k, j) == hit : Bool}, h: H.True(Tab.has(t, k))) -> H.True(Tab.has(Nm.Trie.set(Ob.Place, j, Some{q}, t), k)):
  match hit:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, e)) : H.True(Tab.has(Nm.Trie.set(Ob.Place, j, Some{q}, t), _))
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, j, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, j, Some{q}, t)) : H.True(Maybe.is_some(&2, Ob.Place, _))
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Nm.Trie.get(Ob.Place, k, t), Np.get.other(Ob.Place, k, j, Some{q}, t, e)) : H.True(Maybe.is_some(&2, Ob.Place, _))
      h

def add.keep.if(m: Maybe<&2, Ob.Place>, +j: N.Name(), +k: N.Name(), +t: Tab(), h: H.True(Tab.has(t, k))) -> H.True(Tab.has(Added.t(Ob.Table.add.if(m, Nm.Name.hash(j), j, t)), k)):
  match m:
    case Some{_}:
      h
    case None{}:
      set.keep(Sd.Name.is_eq(k, j), j, k, Ob.Table.free(t, Nm.Name.hash(j)), t, {==}, h)

# a name stays in a table, and one that is added is there
def add.keep(+j: N.Name(), +k: N.Name(), +t: Tab(), h: H.True(Tab.has(t, k))) -> H.True(Tab.has(Added.t(Ob.Table.add(j, t)), k)):
  add.keep.if(Nm.Trie.get(Ob.Place, j, t), j, k, t, h)

def add.new.if(m: Maybe<&2, Ob.Place>, +k: N.Name(), +t: Tab(), e: {Nm.Trie.get(Ob.Place, k, t) == m : Maybe<&2, Ob.Place>}) -> H.True(Tab.has(Added.t(Ob.Table.add.if(m, Nm.Name.hash(k), k, t)), k)):
  match m:
    case Some{+p}:
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, t), Some{p}, e) : H.True(Maybe.is_some(&2, Ob.Place, _))
      {==}
    case None{}:
      +q = Ob.Table.free(t, Nm.Name.hash(k))
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, Nm.Trie.set(Ob.Place, k, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, k, Some{q}, t)) : H.True(Maybe.is_some(&2, Ob.Place, _))
      {==}

def add.new(+k: N.Name(), +t: Tab()) -> H.True(Tab.has(Added.t(Ob.Table.add(k, t)), k)):
  add.new.if(Nm.Trie.get(Ob.Place, k, t), k, t, {==})

# Parts
# -----

# the tables of o have the def k, for its side s
def Out.has(o: Ob.Out, +s: Nt.Side, +k: N.Name()) -> Bool:
  Tables.has(Ot.tabs(o), s, k)

def label.of(a: Ob.Added, +cs: Tab(), +vs: Tab(), +ts: Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: Ob.Seq, +z: Nat, s: Nt.Side, +k: N.Name(), h: H.True(Tables.has(Ob.Tables{Added.t(a), cs, vs, ts}, s, k))) ->
  H.True(Out.has(Ob.Out.part(Ob.Added.named(a, ls2 => Ob.Tables{ls2, cs, vs, ts}, f), n, w, ps, z), s, k)):
  match a s:
    case Ob.Added{_, _} Nt.Side.call{}:
      h
    case Ob.Added{_, _} Nt.Side.value{}:
      h
    case Ob.Added{_, _} Nt.Side.tree{}:
      h

def labels.any(-a: Tab(), -b: Tab(), +cs: Tab(), +vs: Tab(), +ts: Tab(), s: Nt.Side, +k: N.Name(), h: H.True(Tables.has(Ob.Tables{a, cs, vs, ts}, s, k))) -> H.True(Tables.has(Ob.Tables{b, cs, vs, ts}, s, k)):
  match s:
    case Nt.Side.call{}:
      h
    case Nt.Side.value{}:
      h
    case Nt.Side.tree{}:
      h

# a part that names a label
def label.keep(o: Ob.Out, +j: N.Name(), -f: Ob.Place -> Ob.Part, +s: Nt.Side, +k: N.Name(), h: H.True(Out.has(o, s, k))) -> H.True(Out.has(Ob.Out.label(j, f, o), s, k)):
  match o:
    case Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      label.of(Ob.Table.add(j, ls), cs, vs, ts, f, n, w, ps, z, s, k, labels.any(ls, Added.t(Ob.Table.add(j, ls)), cs, vs, ts, s, k, h))

def Side.set(t: Nt.Side, a: Tab(), tb: Ob.Tables) -> Ob.Tables:
  match t tb:
    case Nt.Side.call{} Ob.Tables{ls, _, vs, ts}:
      Ob.Tables{ls, a, vs, ts}
    case Nt.Side.value{} Ob.Tables{ls, cs, _, ts}:
      Ob.Tables{ls, cs, a, ts}
    case Nt.Side.tree{} Ob.Tables{ls, cs, vs, _}:
      Ob.Tables{ls, cs, vs, a}

# what Ob.Tables.def does with a, the table of the side t with one name more
def Side.named(t: Nt.Side, a: Ob.Added, tb: Ob.Tables, f: Ob.Place -> Ob.Part) -> Ob.Named:
  match t tb:
    case Nt.Side.call{} Ob.Tables{ls, _, vs, ts}:
      Ob.Added.named(a, cs2 => Ob.Tables{ls, cs2, vs, ts}, f)
    case Nt.Side.value{} Ob.Tables{ls, cs, _, ts}:
      Ob.Added.named(a, vs2 => Ob.Tables{ls, cs, vs2, ts}, f)
    case Nt.Side.tree{} Ob.Tables{ls, cs, vs, _}:
      Ob.Added.named(a, ts2 => Ob.Tables{ls, cs, vs, ts2}, f)

def def.of(t: Nt.Side, s: Nt.Side, a: Ob.Added, +ls: Tab(), +cs: Tab(), +vs: Tab(), +ts: Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: Ob.Seq, +z: Nat, +k: N.Name(), h: H.True(Tables.has(Side.set(t, Added.t(a), Ob.Tables{ls, cs, vs, ts}), s, k))) ->
  H.True(Out.has(Ob.Out.part(Side.named(t, a, Ob.Tables{ls, cs, vs, ts}, f), n, w, ps, z), s, k)):
  match t s a:
    case Nt.Side.call{} Nt.Side.call{} Ob.Added{_, _}:
      h
    case Nt.Side.call{} Nt.Side.value{} Ob.Added{_, _}:
      h
    case Nt.Side.call{} Nt.Side.tree{} Ob.Added{_, _}:
      h
    case Nt.Side.value{} Nt.Side.call{} Ob.Added{_, _}:
      h
    case Nt.Side.value{} Nt.Side.value{} Ob.Added{_, _}:
      h
    case Nt.Side.value{} Nt.Side.tree{} Ob.Added{_, _}:
      h
    case Nt.Side.tree{} Nt.Side.call{} Ob.Added{_, _}:
      h
    case Nt.Side.tree{} Nt.Side.value{} Ob.Added{_, _}:
      h
    case Nt.Side.tree{} Nt.Side.tree{} Ob.Added{_, _}:
      h

# a part that names a function of the def j, or of the def k itself
def def.keep(t: Nt.Side, s: Nt.Side, o: Ob.Out, +j: N.Name(), -f: Ob.Place -> Ob.Part, +k: N.Name(), h: H.True(Out.has(o, s, k))) -> H.True(Out.has(Ob.Out.def(t, j, f, o), s, k)):
  match t s o:
    case Nt.Side.call{} Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.call{}, Nt.Side.call{}, Ob.Table.add(j, cs), ls, cs, vs, ts, f, n, w, ps, z, k, add.keep(j, k, cs, h))
    case Nt.Side.call{} Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.call{}, Nt.Side.value{}, Ob.Table.add(j, cs), ls, cs, vs, ts, f, n, w, ps, z, k, h)
    case Nt.Side.call{} Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.call{}, Nt.Side.tree{}, Ob.Table.add(j, cs), ls, cs, vs, ts, f, n, w, ps, z, k, h)
    case Nt.Side.value{} Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.value{}, Nt.Side.call{}, Ob.Table.add(j, vs), ls, cs, vs, ts, f, n, w, ps, z, k, h)
    case Nt.Side.value{} Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.value{}, Nt.Side.value{}, Ob.Table.add(j, vs), ls, cs, vs, ts, f, n, w, ps, z, k, add.keep(j, k, vs, h))
    case Nt.Side.value{} Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.value{}, Nt.Side.tree{}, Ob.Table.add(j, vs), ls, cs, vs, ts, f, n, w, ps, z, k, h)
    case Nt.Side.tree{} Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.tree{}, Nt.Side.call{}, Ob.Table.add(j, ts), ls, cs, vs, ts, f, n, w, ps, z, k, h)
    case Nt.Side.tree{} Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.tree{}, Nt.Side.value{}, Ob.Table.add(j, ts), ls, cs, vs, ts, f, n, w, ps, z, k, h)
    case Nt.Side.tree{} Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.tree{}, Nt.Side.tree{}, Ob.Table.add(j, ts), ls, cs, vs, ts, f, n, w, ps, z, k, add.keep(j, k, ts, h))

def def.new(s: Nt.Side, o: Ob.Out, -f: Ob.Place -> Ob.Part, +k: N.Name()) -> H.True(Out.has(Ob.Out.def(s, k, f, o), s, k)):
  match s o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.call{}, Nt.Side.call{}, Ob.Table.add(k, cs), ls, cs, vs, ts, f, n, w, ps, z, k, add.new(k, cs))
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.value{}, Nt.Side.value{}, Ob.Table.add(k, vs), ls, cs, vs, ts, f, n, w, ps, z, k, add.new(k, vs))
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.tree{}, Nt.Side.tree{}, Ob.Table.add(k, ts), ls, cs, vs, ts, f, n, w, ps, z, k, add.new(k, ts))

def tabs.has(-t: Ob.Tables, -u: Ob.Tables, +s: Nt.Side, +k: N.Name(), e: {u == t : Ob.Tables}, h: H.True(Tables.has(t, s, k))) -> H.True(Tables.has(u, s, k)):
  %Equal.sym(Ob.Tables, u, t, e) : H.True(Tables.has(_, s, k))
  h

def pure.keep(+a: Ob.Out, +b: Ob.Out, -m: Nat, +s: Nt.Side, +k: N.Name(), p: Ot.Pure(a, b, m), h: H.True(Out.has(a, s, k))) -> H.True(Out.has(b, s, k)):
  tabs.has(Ot.tabs(a), Ot.tabs(b), s, k, Ot.pure.tabs(a, b, m, p), h)

def side.of(h: Nt.Home) -> Nt.Side:
  match h:
    case Nt.Home.def{s, _}:
      s
    case Nt.Home.rt{}:
      Nt.Side.call{}

def name.of(h: Nt.Home) -> N.Name():
  match h:
    case Nt.Home.def{_, k}:
      k
    case Nt.Home.rt{}:
      Nil{}

def fn.same(+t: Nt.Side, +j: N.Name(), -f: Ob.Place -> Ob.Part, +o: Ob.Out, +s: Nt.Side, +k: N.Name(), e: {Nt.Home.def{t, j} == Nt.Home.def{s, k} : Nt.Home}) -> H.True(Out.has(Ob.Out.def(t, j, f, o), s, k)):
  %e : H.True(Out.has(Ob.Out.def(t, j, f, o), side.of(_), name.of(_)))
  def.new(t, o, f, j)

# a part that names the def {t, j}, when this is the home def{s, k}
def fn.new(+t: Nt.Side, +j: N.Name(), -f: Ob.Place -> Ob.Part, +o: Ob.Out, +s: Nt.Side, +k: N.Name(), e: H.True(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}))) -> H.True(Out.has(Ob.Out.def(t, j, f, o), s, k)):
  fn.same(t, j, f, o, s, k, H.home.eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}, e))

# Codes
# -----

def step.pure(+a: Ob.Out, +b: Ob.Out, -m: Nat, +rest: Bool, +s: Nt.Side, +k: N.Name(), p: Ot.Pure(a, b, m), h: H.True(Bool.or(rest, Out.has(a, s, k)))) -> H.True(Bool.or(rest, Out.has(b, s, k))):
  N.or.map(rest, Out.has(a, s, k), rest, Out.has(b, s, k), h, q => q, q => pure.keep(a, b, m, s, k, p, q))

def jump.fn.has(f: Nt.Fn, +o: Ob.Out, +s: Nt.Side, +k: N.Name(), h: H.True(Bool.or(N.Fn.is(f, s, k), Out.has(o, s, k)))) -> H.True(Out.has(Ob.Emit.jump.fn(f, o), s, k)):
  match f:
    case Nt.Fn.rt{+u}:
      pure.keep(o, Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o), 6n, s, k, Ot.pure.imm32(Ob.R.r11(), U32.from_nat(u), o), h)
    case Nt.Fn.def{+t, +j, +u}:
      +o1 = Ob.Out.bytes([65, 187], o)
      N.or.case(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Out.has(o, s, k), H.True(Out.has(Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, o1), s, k)), h,
        q => fn.new(t, j, p => Ob.Part.fn{t, p, u}, o1, s, k, q),
        q => def.keep(t, s, o1, j, p => Ob.Part.fn{t, p, u}, k, pure.keep(o, o1, 2n, s, k, Ot.pure.bytes([65, 187], o), q)))

def jump.has(+f: Nt.Fn, +k0: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +s: Nt.Side, +k: N.Name(), h: H.True(Bool.or(N.Fn.is(f, s, k), Out.has(o, s, k)))) -> H.True(Out.has(Ob.Emit.jump(f, k0, ctx, d, o), s, k)):
  +base = U32.sub(d, k0)
  +o1 = Ob.Copy.args.over(k0, base, ctx, o)
  +o2 = Ob.Shift.if(base, k0, ctx, o1)
  +o3 = Ob.Emit.jump.fn(f, o2)
  p12 = Ot.pure.then(o, o1, o2, Nat.mul(14n, Ot.Over.count(k0)), Nat.mul(7n, U32.to_nat(U32.min(k0, 8))), Ot.pure.copy_args_over(k0, base, ctx, o), Ot.pure.shift_if(base, k0, ctx, o1))
  pure.keep(o3, Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3), 12n, s, k, Ot.pure.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3),
    jump.fn.has(f, o2, s, k, step.pure(o, o2, Nat.add(Nat.mul(14n, Ot.Over.count(k0)), Nat.mul(7n, U32.to_nat(U32.min(k0, 8)))), N.Fn.is(f, s, k), s, k, p12, h)))

def out.tables.eq(o: Ob.Out) -> {Ob.Out.tables(o) == Ot.tabs(o) : Ob.Tables}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

# the tables have what a code names, and what they had
def code.out(xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +s: Nt.Side, +k: N.Name(), h: H.True(Bool.or(N.Code.has(xs, s, k), Out.has(o, s, k)))) -> H.True(Out.has(Ob.Out.code(xs, ctx, d, o), s, k)):
  match xs:
    case Nil{}:
      h
    case Con{Em.Instr.op{+op}, +rest}:
      code.out(rest, ctx, Ob.Op.next_d(op, d), Ob.Emit.op(op, ctx, d, o), s, k, step.pure(o, Ob.Emit.op(op, ctx, d, o), 68n, N.Code.has(rest, s, k), s, k, Ot.pure.op(op, ctx, d, o), h))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      code.out(rest, ctx, U32.inc(d), Ob.Push.with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o), s, k,
        step.pure(o, Ob.Push.with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o), 17n, N.Code.has(rest, s, k), s, k, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o, 10n, +r => Ot.pure.imm(r, hi, lo, o)), h))
    case Con{Em.Instr.mask{+m}, +rest}:
      code.out(rest, ctx, U32.inc(d), Ob.Push.with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o), s, k,
        step.pure(o, Ob.Push.with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o), 17n, N.Code.has(rest, s, k), s, k, Ot.pure.push_with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o, 10n, +r => Ot.pure.mask(m, r, o)), h))
    case Con{Em.Instr.i32{+x}, +rest}:
      code.out(rest, ctx, U32.inc(d), Ob.Push.with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o), s, k,
        step.pure(o, Ob.Push.with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o), 13n, N.Code.has(rest, s, k), s, k, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o, 6n, +r => Ot.pure.imm32(r, x, o)), h))
    case Con{Em.Instr.ctor{+j, +flags, +lo}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o)
      code.out(rest, ctx, U32.inc(d), o2, s, k, N.or.map(N.Code.has(rest, s, k), Out.has(o, s, k), N.Code.has(rest, s, k), Out.has(o2, s, k), h, q => q, q =>
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o, tb => H.True(Tables.has(tb, s, k)),
          +r => label.keep(Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)), j, p => Ob.Part.ctor{p, flags, lo}, s, k,
            pure.keep(o, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)), 2n, s, k,
              Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)), 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), q)))))
    case Con{Em.Instr.kind{+j}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o)
      code.out(rest, ctx, U32.inc(d), o2, s, k, N.or.map(N.Code.has(rest, s, k), Out.has(o, s, k), N.Code.has(rest, s, k), Out.has(o2, s, k), h, q => q, q =>
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o, tb => H.True(Tables.has(tb, s, k)),
          +r => label.keep(Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)), j, p => Ob.Part.kind{p}, s, k,
            pure.keep(o, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)), 2n, s, k,
              Ot.pure.then(o, Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)), 1n, 1n, Ot.pure.rex_opt(0, 0, Ob.Reg.hi(r), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o))), q)))))
    case Con{Em.Instr.lab{+j}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      code.out(rest, ctx, U32.inc(d), o2, s, k, N.or.map(N.Code.has(rest, s, k), Out.has(o, s, k), N.Code.has(rest, s, k), Out.has(o2, s, k), h, q => q, q =>
        Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, tb => H.True(Tables.has(tb, s, k)),
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.label(j, p => Ob.Part.kind{p}, b0);
                 pure.keep(b1, Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1), 4n, s, k, Ot.pure.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1),
                   label.keep(b0, j, p => Ob.Part.kind{p}, s, k, pure.keep(o, b0, 2n, s, k, Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), q)))))))
    case Con{Em.Instr.ref{+hi, +t, +j, +u}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      code.out(rest, ctx, U32.inc(d), o2, s, k,
        N.or.case(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Bool.or(N.Code.has(rest, s, k), Out.has(o, s, k)), H.True(Bool.or(N.Code.has(rest, s, k), Out.has(o2, s, k))),
          or.assoc(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), N.Code.has(rest, s, k), Out.has(o, s, k), h),
          q => H.or.r(N.Code.has(rest, s, k), Out.has(o2, s, k),
            Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, tb => H.True(Tables.has(tb, s, k)),
              +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                     +b1 = Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, b0);
                     pure.keep(b1, Ob.Out.u32(hi, b1), 4n, s, k, Ot.pure.u32(hi, b1), fn.new(t, j, p => Ob.Part.fn{t, p, u}, b0, s, k, q))))),
          q => N.or.map(N.Code.has(rest, s, k), Out.has(o, s, k), N.Code.has(rest, s, k), Out.has(o2, s, k), q, z => z, z =>
            Ot.push_with.tabs(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, tb => H.True(Tables.has(tb, s, k)),
              +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                     +b1 = Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, b0);
                     pure.keep(b1, Ob.Out.u32(hi, b1), 4n, s, k, Ot.pure.u32(hi, b1),
                       def.keep(t, s, b0, j, p => Ob.Part.fn{t, p, u}, k, pure.keep(o, b0, 2n, s, k, Ot.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ot.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ot.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))), z))))))))
    case Con{Em.Instr.get{+i}, +rest}:
      code.out(rest, ctx, U32.inc(d), Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o), s, k,
        step.pure(o, Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o), 14n, N.Code.has(rest, s, k), s, k, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o, 7n, +r => Ot.pure.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o)), h))
    case Con{Em.Instr.set{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.out(rest, ctx, a, Ob.Store.local(ctx, a, i, o), s, k, step.pure(o, Ob.Store.local(ctx, a, i, o), 14n, N.Code.has(rest, s, k), s, k, Ot.pure.store_local(ctx, a, i, o), h))
    case Con{Em.Instr.tee{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.out(rest, ctx, d, Ob.Store.local(ctx, a, i, o), s, k, step.pure(o, Ob.Store.local(ctx, a, i, o), 14n, N.Code.has(rest, s, k), s, k, Ot.pure.store_local(ctx, a, i, o), h))
    case Con{Em.Instr.reg{+i}, +rest}:
      code.out(rest, ctx, U32.inc(d), Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o), s, k,
        step.pure(o, Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o), 14n, N.Code.has(rest, s, k), s, k, Ot.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o, 7n, +r => Ot.pure.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o)), h))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.out(rest, ctx, a, Ob.Store.reg(ctx, a, i, o), s, k, step.pure(o, Ob.Store.reg(ctx, a, i, o), 14n, N.Code.has(rest, s, k), s, k, Ot.pure.store_reg(ctx, a, i, o), h))
    case Con{Em.Instr.load{+off}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.out(rest, ctx, d, o2, s, k, step.pure(o, o2, 25n, N.Code.has(rest, s, k), s, k, Ot.pure.load(off, ctx, a, o), h))
    case Con{Em.Instr.store{+off}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.out(rest, ctx, a, o2, s, k, step.pure(o, o2, 25n, N.Code.has(rest, s, k), s, k, Ot.pure.store(off, ctx, a, b, o), h))
    case Con{Em.Instr.load8{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.out(rest, ctx, d, o2, s, k, step.pure(o, o2, 22n, N.Code.has(rest, s, k), s, k, Ot.pure.load8(ctx, a, o), h))
    case Con{Em.Instr.store8{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.out(rest, ctx, a, o2, s, k, step.pure(o, o2, 21n, N.Code.has(rest, s, k), s, k, Ot.pure.store8(ctx, a, b, o), h))
    case Con{Em.Instr.grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([65, 255, 87, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.out(rest, ctx, d, o2, s, k, step.pure(o, o2, 18n, N.Code.has(rest, s, k), s, k, Ot.pure.grow(ctx, a, o), h))
    case Con{Em.Instr.flat_load{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.out(rest, ctx, d, o2, s, k, step.pure(o, o2, 25n, N.Code.has(rest, s, k), s, k, Ot.pure.flat_load(ctx, a, o), h))
    case Con{Em.Instr.flat_store{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.out(rest, ctx, a, o2, s, k, step.pure(o, o2, 25n, N.Code.has(rest, s, k), s, k, Ot.pure.flat_store(ctx, a, b, o), h))
    case Con{Em.Instr.flat_grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([65, 255, 87, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.out(rest, ctx, d, o2, s, k, step.pure(o, o2, 18n, N.Code.has(rest, s, k), s, k, Ot.pure.flat_grow(ctx, a, o), h))
    case Con{Em.Instr.call{+u, +k0}, +rest}:
      code.out(rest, ctx, U32.inc(U32.sub(d, k0)), Ob.Emit.call(u, k0, ctx, d, o), s, k, step.pure(o, Ob.Emit.call(u, k0, ctx, d, o), Ot.Call.bound(k0), N.Code.has(rest, s, k), s, k, Ot.pure.call(u, k0, ctx, d, o), h))
    case Con{Em.Instr.jump{+f, +k0}, +rest}:
      +o2 = Ob.Emit.jump(f, k0, ctx, d, o)
      code.out(rest, ctx, 0, o2, s, k,
        N.or.case(N.Fn.is(f, s, k), Bool.or(N.Code.has(rest, s, k), Out.has(o, s, k)), H.True(Bool.or(N.Code.has(rest, s, k), Out.has(o2, s, k))),
          or.assoc(N.Fn.is(f, s, k), N.Code.has(rest, s, k), Out.has(o, s, k), h),
          q => H.or.r(N.Code.has(rest, s, k), Out.has(o2, s, k), jump.has(f, k0, ctx, d, o, s, k, H.or.l(N.Fn.is(f, s, k), Out.has(o, s, k), q))),
          q => N.or.map(N.Code.has(rest, s, k), Out.has(o, s, k), N.Code.has(rest, s, k), Out.has(o2, s, k), q, z => z, z => jump.has(f, k0, ctx, d, o, s, k, H.or.r(N.Fn.is(f, s, k), Out.has(o, s, k), z)))))
    case Con{Em.Instr.goto{+t}, +rest}:
      code.out(rest, ctx, 0, Ob.Emit.goto(t, ctx, d, o), s, k, step.pure(o, Ob.Emit.goto(t, ctx, d, o), Ot.Goto.bound(t), N.Code.has(rest, s, k), s, k, Ot.pure.goto(t, ctx, d, o), h))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +ob0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)} : Ob.Out}
      +ob = Ob.Out.code(b, ctx, d0, ob0)
      +oj = Ob.Out.if.join(o_t, oa, ob)
      code.out(rest, ctx, d, oj, s, k,
        N.or.case(N.Code.has(a, s, k), Bool.or(Bool.or(N.Code.has(b, s, k), N.Code.has(rest, s, k)), Out.has(o, s, k)), H.True(Bool.or(N.Code.has(rest, s, k), Out.has(oj, s, k))),
          or.assoc(N.Code.has(a, s, k), Bool.or(N.Code.has(b, s, k), N.Code.has(rest, s, k)), Out.has(o, s, k), h),
          q => H.or.r(N.Code.has(rest, s, k), Out.has(oj, s, k),
            tabs.has(Ot.tabs(ob), Ot.tabs(oj), s, k, Ot.if_join.tabs(o_t, oa, ob),
              code.out(b, ctx, d0, ob0, s, k, H.or.r(N.Code.has(b, s, k), Out.has(ob0, s, k),
                tabs.has(Ot.tabs(oa), Ob.Out.tables(oa), s, k, out.tables.eq(oa), code.out(a, ctx, d0, oa0, s, k, H.or.l(N.Code.has(a, s, k), Out.has(oa0, s, k), q))))))),
          q => N.or.case(N.Code.has(b, s, k), Bool.or(N.Code.has(rest, s, k), Out.has(o, s, k)), H.True(Bool.or(N.Code.has(rest, s, k), Out.has(oj, s, k))),
            or.assoc(N.Code.has(b, s, k), N.Code.has(rest, s, k), Out.has(o, s, k), q),
            z => H.or.r(N.Code.has(rest, s, k), Out.has(oj, s, k),
              tabs.has(Ot.tabs(ob), Ot.tabs(oj), s, k, Ot.if_join.tabs(o_t, oa, ob), code.out(b, ctx, d0, ob0, s, k, H.or.l(N.Code.has(b, s, k), Out.has(ob0, s, k), z)))),
            z => N.or.map(N.Code.has(rest, s, k), Out.has(o, s, k), N.Code.has(rest, s, k), Out.has(oj, s, k), z, w => w, w =>
              tabs.has(Ot.tabs(ob), Ot.tabs(oj), s, k, Ot.if_join.tabs(o_t, oa, ob),
                code.out(b, ctx, d0, ob0, s, k, H.or.r(N.Code.has(b, s, k), Out.has(ob0, s, k),
                  tabs.has(Ot.tabs(oa), Ob.Out.tables(oa), s, k, out.tables.eq(oa),
                    code.out(a, ctx, d0, oa0, s, k, H.or.r(N.Code.has(a, s, k), Out.has(oa0, s, k),
                      tabs.has(Ot.tabs(o_t), Ob.Out.tables(o_t), s, k, out.tables.eq(o_t), pure.keep(o, o_t, 10n, s, k, Ot.pure.if_test(ctx, d0, o), w))))))))))))
    case Con{Em.Instr.when{+a}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +oj = Ob.Out.when.join(o_t, oa)
      code.out(rest, ctx, d0, oj, s, k,
        N.or.map(N.Code.has(rest, s, k), Out.has(o, s, k), N.Code.has(rest, s, k), Out.has(oj, s, k), h, w => w, w =>
          tabs.has(Ot.tabs(oa), Ot.tabs(oj), s, k, Ot.when_join.tabs(o_t, oa),
            code.out(a, ctx, d0, oa0, s, k, H.or.r(N.Code.has(a, s, k), Out.has(oa0, s, k),
              tabs.has(Ot.tabs(o_t), Ob.Out.tables(o_t), s, k, out.tables.eq(o_t), pure.keep(o, o_t, 10n, s, k, Ot.pure.if_test(ctx, d0, o), w)))))))

# Objects
# -------

def Obj.tabs(o: Ob.Obj) -> Ob.Tables:
  match o:
    case Ob.Obj{_, _, _, t}:
      t

def Obj.has(o: Ob.Obj, +s: Nt.Side, +k: N.Name()) -> Bool:
  Tables.has(Obj.tabs(o), s, k)

def with.has(o: Ob.Out, -t: U32, -n: Nat, -size: Nat, -bs: List<&2, Ob.Body>, -s: Nt.Side, -k: N.Name(), h: H.True(Out.has(o, s, k))) -> H.True(Obj.has(Ob.Obj.with(o, t, n, size, bs), s, k)):
  match o:
    case Ob.Out{_, _, _, _, _}:
      h

# an object with a function more
def add.has(b: Em.Body, o: Ob.Obj, +s: Nt.Side, +k: N.Name(), h: H.True(Bool.or(N.Code.has(I.Body.xs(b), s, k), Obj.has(o, s, k)))) -> H.True(Obj.has(Ob.Obj.add(b, o), s, k)):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +size, +bs, +tb}:
      +p = Ob.Body.arity(t)
      +m = Ob.Locals.total(p, ls)
      +peak = Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0}))
      +ctx = {Ob.Ctx{m, Ob.Spills.of(peak)} : Ob.Ctx}
      +o0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, tb} : Ob.Out}
      +o1 = Ob.Out.prologue(p, ctx, o0)
      +o2 = Ob.Out.code(xs, ctx, 0, o1)
      with.has(Ob.X.epilogue(o2), t, n, size, bs, s, k,
        pure.keep(o2, Ob.X.epilogue(o2), 5n, s, k, Ot.pure.epilogue(o2),
          code.out(xs, ctx, 0, o1, s, k, step.pure(o0, o1, Nat.add(11n, Nat.mul(14n, U32.to_nat(p))), N.Code.has(xs, s, k), s, k, Ot.pure.prologue(p, ctx, o0), h))))

# f is written first, then rest
def funs.step(+f: Nt.Fun, +rest: List<&2, Nt.Fun>, +o: Ob.Obj, +s: Nt.Side, +k: N.Name(), h: H.True(Bool.or(Bool.or(N.Fun.has(f, s, k), N.Funs.has(rest, s, k)), Obj.has(o, s, k)))) -> H.True(Bool.or(N.Funs.has(rest, s, k), Obj.has(Ob.Obj.add(Em.Fun.put(f), o), s, k))):
  +new = Obj.has(Ob.Obj.add(Em.Fun.put(f), o), s, k)
  +xs = N.Code.has(I.Body.xs(Em.Fun.put(f)), s, k)
  N.or.case(N.Fun.has(f, s, k), Bool.or(N.Funs.has(rest, s, k), Obj.has(o, s, k)), H.True(Bool.or(N.Funs.has(rest, s, k), new)), or.assoc(N.Fun.has(f, s, k), N.Funs.has(rest, s, k), Obj.has(o, s, k), h),
    q => H.or.r(N.Funs.has(rest, s, k), new, add.has(Em.Fun.put(f), o, s, k, H.or.l(xs, Obj.has(o, s, k), I.fun.has(f, s, k, q)))),
    q => N.or.map(N.Funs.has(rest, s, k), Obj.has(o, s, k), N.Funs.has(rest, s, k), new, q, z => z, z => add.has(Em.Fun.put(f), o, s, k, H.or.r(xs, Obj.has(o, s, k), z))))

# FACT: an object names what its functions name, and what it named before
def funs.has(fs: List<&2, Nt.Fun>, +o: Ob.Obj, +s: Nt.Side, +k: N.Name(), h: H.True(Bool.or(N.Funs.has(fs, s, k), Obj.has(o, s, k)))) -> H.True(Obj.has(Ob.Obj.funs(fs, o), s, k)):
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      funs.has(rest, Ob.Obj.add(Em.Fun.put(f), o), s, k, funs.step(f, rest, o, s, k, h))

# what an object names stays when a function comes to it
def add.keeps(+b: Em.Body, +o: Ob.Obj, +s: Nt.Side, +k: N.Name(), h: H.True(Obj.has(o, s, k))) -> H.True(Obj.has(Ob.Obj.add(b, o), s, k)):
  add.has(b, o, s, k, H.or.r(N.Code.has(I.Body.xs(b), s, k), Obj.has(o, s, k), h))

def with.start(+rt: Ob.Obj, +fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: N.Name(), h: H.True(N.Funs.has(fs, s, k))) -> H.True(Obj.has(Lk.Runtime.with(rt, fs), s, k)):
  +o0 = Ob.Obj.funs(fs, rt)
  +o1 = Ob.Obj.add(Md.Export.alloc(), o0)
  +o2 = Ob.Obj.add(Md.Export.run(), o1)
  +o3 = Ob.Obj.add(Md.Export.save(), o2)
  add.keeps(Md.Export.load(), o3, s, k, add.keeps(Md.Export.save(), o2, s, k, add.keeps(Md.Export.run(), o1, s, k, add.keeps(Md.Export.alloc(), o0, s, k, funs.has(fs, rt, s, k, H.or.l(N.Funs.has(fs, s, k), Obj.has(rt, s, k), h))))))

# Homes
# -----

# what is in r stays
def homes.keep(+s: Nt.Side, t: Tab(), +r: List<&2, Nt.Home>, +g: Nt.Home, h: H.True(Bp.Homes.has(r, g))) -> H.True(Bp.Homes.has(Ob.Table.homes(s, t, r), g)):
  match t:
    case Nm.Trie.empty{}:
      h
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      H.or.r(Nt.Home.is_eq(Nt.Home.def{s, j}, g), Bp.Homes.has(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), g), homes.keep(s, lo, Ob.Table.homes(s, hi, r), g, homes.keep(s, hi, r, g, h)))

def same.home(+s: Nt.Side, +j: N.Name(), +k: N.Name(), e: {Sd.Name.is_eq(j, k) == True{} : Bool}) -> H.True(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k})):
  %Np.name.eq(j, k, e) : H.True(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, _}))
  H.home.refl(Nt.Home.def{s, j})

# a name with a place is there, wherever its node is
def homes.find(+s: Nt.Side, t: Tab(), +r: List<&2, Nt.Home>, +b: U32, +h: U32, +k: N.Name(), e: H.True(Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, t, b, h, k)))) -> H.True(Bp.Homes.has(Ob.Table.homes(s, t, r), Nt.Home.def{s, k})):
  match t:
    case Nm.Trie.empty{}:
      K.ff(H.True(Bp.Homes.has(r, Nt.Home.def{s, k})), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      +g = {Nt.Home.def{s, k} : Nt.Home}
      +hr = Ob.Table.homes(s, hi, r)
      +x = Nt.Home.is_eq(Nt.Home.def{s, j}, g)
      E.find.if(Ob.Place, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(Ob.Place, lo, U32.shr(b), h, k), Nm.Trie.find(Ob.Place, hi, U32.shr(b), h, k), H.True(Bp.Homes.has(Ob.Table.homes(s, Nm.Trie.node{i, j, v, lo, hi}, r), g)), e,
        a => H.or.l(x, Bp.Homes.has(Ob.Table.homes(s, lo, hr), g), same.home(s, j, k, Np.same.t(U32.is_eq(i, h), j, k, a))),
        a => H.or.r(x, Bp.Homes.has(Ob.Table.homes(s, lo, hr), g), homes.find(s, lo, hr, U32.shr(b), h, k, a)),
        a => H.or.r(x, Bp.Homes.has(Ob.Table.homes(s, lo, hr), g), homes.keep(s, lo, hr, g, homes.find(s, hi, r, U32.shr(b), h, k, a))))

def homes.get(+s: Nt.Side, +t: Tab(), +r: List<&2, Nt.Home>, +k: N.Name(), e: H.True(Tab.has(t, k))) -> H.True(Bp.Homes.has(Ob.Table.homes(s, t, r), Nt.Home.def{s, k})):
  homes.find(s, t, r, Nm.Name.hash(k), Nm.Name.hash(k), k, e)

# FACT: the homes of an object are the ones that its tables have
def obj.homes(o: Ob.Obj, s: Nt.Side, +k: N.Name(), h: H.True(Obj.has(o, s, k))) -> H.True(Bp.Homes.has(Ob.Obj.homes(o, Nil{}), Nt.Home.def{s, k})):
  match o s:
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.call{}:
      homes.get(Nt.Side.call{}, cs, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), k, h)
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.value{}:
      homes.keep(Nt.Side.call{}, cs, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), Nt.Home.def{Nt.Side.value{}, k}, homes.get(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}), k, h))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.tree{}:
      homes.keep(Nt.Side.call{}, cs, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), Nt.Home.def{Nt.Side.tree{}, k}, homes.keep(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}), Nt.Home.def{Nt.Side.tree{}, k}, homes.get(Nt.Side.tree{}, ts, Nil{}, k, h)))
