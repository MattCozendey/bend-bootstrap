# Object: at most how many bytes and labels a code has (x86-64)
# =============================================================
#
# Code.size gives a fast, layout-independent upper bound on emitted x86-64 bytes, and
# Code.labs counts how often it names a label: the table of labels gets at most so many more.

import Base
import ../../shared/wasm/kit.bend as Kt
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Link/proofs/out.bend as Ou
import ../../Link/proofs/object.bend as Oj
import ./kit.bend as K

# Tables
# ------

# how many names are in t
def Trie.count(-V: Data, t: Nm.Trie<V>) -> Nat:
  match t:
    case Nm.Trie.empty{}:
      0n
    case Nm.Trie.node{_, _, _, lo, hi}:
      1n+Nat.add(Trie.count(V, lo), Trie.count(V, hi))

def Tabs.labs(t: Ob.Tables) -> Nat:
  match t:
    case Ob.Tables{ls, _, _, _}:
      Trie.count(Ob.Place, ls)

# how many labels are in the table of o
def Labs(o: Ob.Out) -> Nat:
  Tabs.labs(Ou.tabs(o))

def le.mono.l(+a: Nat, +b: Nat, +c: Nat, h: Ou.Le(a, b)) -> Ou.Le(Nat.add(a, c), Nat.add(b, c)):
  Ou.le.mono.l(a, b, c, h)

def put.if(-V: Data, has: Bool, zero: Bool, -here: Unit -> Nm.Trie<V>, -lo: Unit -> Nm.Trie<V>, -hi: Unit -> Nm.Trie<V>, -n: Nat, a: Ou.Le(Trie.count(V, here(Unit{})), n), b: Ou.Le(Trie.count(V, lo(Unit{})), n),
  c: Ou.Le(Trie.count(V, hi(Unit{})), n)) -> Ou.Le(Trie.count(V, Nm.Put.if(V, has, zero, here, lo, hi)), n):
  match has zero:
    case True{} _:
      a
    case False{} True{}:
      b
    case False{} False{}:
      c

# a table with one more name
def put.count(-V: Data, t: Nm.Trie<V>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>) -> Ou.Le(Trie.count(V, Nm.Trie.put(V, t, b, h, k, v)), 1n+Trie.count(V, t)):
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      +n = Trie.count(V, lo)
      +m = Trie.count(V, hi)
      put.if(V, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), x => Nm.Trie.node{i, j, v, lo, hi}, x => Nm.Trie.node{i, j, u, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), hi}, x => Nm.Trie.node{i, j, u, lo, Nm.Trie.put(V, hi, U32.shr(b), h, k, v)}, 1n+(1n+Nat.add(n, m)),
        Kt.le.succ(1n+Nat.add(n, m), 1n+Nat.add(n, m), Kt.le.refl(1n+Nat.add(n, m))),
        le.mono.l(Trie.count(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v)), 1n+n, m, put.count(V, lo, U32.shr(b), h, k, v)),
        (%Kt.add.succ(n, m) : Ou.Le(Nat.add(n, Trie.count(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v))), _); Kt.le.mono(n, Trie.count(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v)), 1n+m, put.count(V, hi, U32.shr(b), h, k, v))))

def Added.table(a: Ob.Added) -> Nm.Trie<Ob.Place>:
  match a:
    case Ob.Added{t, _}:
      t

def add.if(p: Maybe<&2, Ob.Place>, +k: List<&2, Word(8n)>, +t: Nm.Trie<Ob.Place>) -> Ou.Le(Trie.count(Ob.Place, Added.table(Ob.Table.add.if(p, Nm.Name.hash(k), k, t))), 1n+Trie.count(Ob.Place, t)):
  match p:
    case Some{_}:
      Kt.le.succ(Trie.count(Ob.Place, t), Trie.count(Ob.Place, t), Kt.le.refl(Trie.count(Ob.Place, t)))
    case None{}:
      put.count(Ob.Place, t, Nm.Name.hash(k), Nm.Name.hash(k), k, Some{Ob.Table.free(t, Nm.Name.hash(k))})

def add.count(+k: List<&2, Word(8n)>, +t: Nm.Trie<Ob.Place>) -> Ou.Le(Trie.count(Ob.Place, Added.table(Ob.Table.add(k, t))), 1n+Trie.count(Ob.Place, t)):
  add.if(Nm.Trie.get(Ob.Place, k, t), k, t)

# Steps
# -----

# b has at most n more bytes and at most m more labels than a
def More(-a: Ob.Out, -b: Ob.Out, -n: Nat, -m: Nat) -> Data:
  K.P2(Ou.Le(Ou.size(b), Nat.add(n, Ou.size(a))), Ou.Le(Labs(b), Nat.add(m, Labs(a))))

def swap(+n: Nat, +m: Nat, +a: Nat) -> {Nat.add(m, Nat.add(n, a)) == Nat.add(Nat.add(n, m), a) : Nat}:
  Ou.swap(n, m, a)

def more.none(+o: Ob.Out) -> More(o, o, 0n, 0n):
  (Kt.le.refl(Ou.size(o)), Kt.le.refl(Labs(o)))

def more.weaken(+a: Ob.Out, +b: Ob.Out, +n: Nat, +n2: Nat, +m: Nat, p: More(a, b, n, m), h: Ou.Le(n, n2)) -> More(a, b, n2, m):
  (p1, p2) = p
  (Kt.le.trans(Ou.size(b), Nat.add(n, Ou.size(a)), Nat.add(n2, Ou.size(a)), p1, le.mono.l(n, n2, Ou.size(a), h)), p2)

def more.next(+a: Ob.Out, +b: Ob.Out, +c: Ob.Out, +n: Nat, +x: Nat, +m: Nat, +y: Nat, p: More(a, b, n, x), q: More(b, c, m, y)) -> More(a, c, Nat.add(n, m), Nat.add(x, y)):
  (p1, p2) = p
  (q1, q2) = q
  (Kt.le.trans(Ou.size(c), Nat.add(m, Ou.size(b)), Nat.add(Nat.add(n, m), Ou.size(a)), q1,
    (%swap(n, m, Ou.size(a)) : Ou.Le(Nat.add(m, Ou.size(b)), _); Kt.le.mono(m, Ou.size(b), Nat.add(n, Ou.size(a)), p1))),
   Kt.le.trans(Labs(c), Nat.add(y, Labs(b)), Nat.add(Nat.add(x, y), Labs(a)), q2,
    (%swap(x, y, Labs(a)) : Ou.Le(Nat.add(y, Labs(b)), _); Kt.le.mono(y, Labs(b), Nat.add(x, Labs(a)), p2))))

def pure.more(+a: Ob.Out, +b: Ob.Out, +n: Nat, p: Ou.Pure(a, b, n)) -> More(a, b, n, 0n):
  (ht, (_, hs)) = p
  (hs, (%Equal.sym(Ob.Tables, Ou.tabs(b), Ou.tabs(a), ht) : Ou.Le(Tabs.labs(_), Labs(a)); Kt.le.refl(Labs(a))))

def push_with.more.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, +n: Nat, +m: Nat, hf: @+r: U32 -> More(o, f(r, o), n, m)) -> More(o, Ob.Push.with.if(in_reg, ctx, d, f, o), Nat.add(n, 7n), m):
  match in_reg:
    case True{}:
      more.weaken(o, f(Ob.Slot.reg(d), o), n, Nat.add(n, 7n), m, hf(Ob.Slot.reg(d)), (%Kt.add.zero(n) : Ou.Le(_, Nat.add(n, 7n)); Kt.le.mono(n, 0n, 7n, {==})))
    case False{}:
      +o1 = f(Ob.R.r11(), o)
      %Kt.add.zero(m) : More(o, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), Nat.add(n, 7n), _)
      more.next(o, o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), n, m, 7n, 0n, hf(Ob.R.r11()), pure.more(o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), 7n, Ou.pure.store_slot(ctx, d, Ob.R.r11(), o1)))

def push_with.more(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out, +n: Nat, +m: Nat, hf: @+r: U32 -> More(o, f(r, o), n, m)) -> More(o, Ob.Push.with(ctx, d, f, o), Nat.add(n, 7n), m):
  push_with.more.if(U32.is_lt(d, 8), ctx, d, f, o, n, m, hf)

# Names
# -----

def label.if(a: Ob.Added, -f: Ob.Place -> Ob.Part, +c: Nat, hf: @-p: Ob.Place -> {Ob.Part.size(f(p)) == c : Nat}, +n: Nat, +w: U32, +ps: Ob.Seq, +size: Nat, +ls: Nm.Trie<Ob.Place>, +cs: Nm.Trie<Ob.Place>, +vs: Nm.Trie<Ob.Place>, +ts: Nm.Trie<Ob.Place>,
  h: Ou.Le(Trie.count(Ob.Place, Added.table(a)), 1n+Trie.count(Ob.Place, ls))) ->
  More(Ob.Out{n, w, ps, size, Ob.Tables{ls, cs, vs, ts}}, Ob.Out.part(Ob.Added.named(a, l => Ob.Tables{l, cs, vs, ts}, f), n, w, ps, size), c, 1n):
  match a:
    case Ob.Added{+t, +p}:
      ((%Equal.sym(Nat, Ob.Part.size(f(p)), c, hf(p)) : Ou.Le(Nat.add(_, size), Nat.add(c, size)); Kt.le.refl(Nat.add(c, size))), h)

def label.more(+k: List<&2, Word(8n)>, -f: Ob.Place -> Ob.Part, +c: Nat, hf: @-p: Ob.Place -> {Ob.Part.size(f(p)) == c : Nat}, o: Ob.Out) -> More(o, Ob.Out.label(k, f, o), c, 1n):
  match o:
    case Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      label.if(Ob.Table.add(k, ls), f, c, hf, n, w, ps, size, ls, cs, vs, ts, add.count(k, ls))

def def.if(a: Ob.Added, -f: Ob.Place -> Ob.Part, +c: Nat, hf: @-p: Ob.Place -> {Ob.Part.size(f(p)) == c : Nat}, +n: Nat, +w: U32, +ps: Ob.Seq, +size: Nat, +t: Ob.Tables, -g: Nm.Trie<Ob.Place> -> Ob.Tables,
  h: @-l: Nm.Trie<Ob.Place> -> {Tabs.labs(g(l)) == Tabs.labs(t) : Nat}) -> More(Ob.Out{n, w, ps, size, t}, Ob.Out.part(Ob.Added.named(a, g, f), n, w, ps, size), c, 0n):
  match a:
    case Ob.Added{+l, +p}:
      ((%Equal.sym(Nat, Ob.Part.size(f(p)), c, hf(p)) : Ou.Le(Nat.add(_, size), Nat.add(c, size)); Kt.le.refl(Nat.add(c, size))),
       (%Equal.sym(Nat, Tabs.labs(g(l)), Tabs.labs(t), h(l)) : Ou.Le(_, Tabs.labs(t)); Kt.le.refl(Tabs.labs(t))))

def def.more(s: Nt.Side, +k: List<&2, Word(8n)>, -f: Ob.Place -> Ob.Part, +c: Nat, hf: @-p: Ob.Place -> {Ob.Part.size(f(p)) == c : Nat}, o: Ob.Out) -> More(o, Ob.Out.def(s, k, f, o), c, 0n):
  match s o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.if(Ob.Table.add(k, cs), f, c, hf, n, w, ps, size, Ob.Tables{ls, cs, vs, ts}, l => Ob.Tables{ls, l, vs, ts}, l => {==})
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.if(Ob.Table.add(k, vs), f, c, hf, n, w, ps, size, Ob.Tables{ls, cs, vs, ts}, l => Ob.Tables{ls, cs, l, ts}, l => {==})
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.if(Ob.Table.add(k, ts), f, c, hf, n, w, ps, size, Ob.Tables{ls, cs, vs, ts}, l => Ob.Tables{ls, cs, vs, l}, l => {==})

# Jumps
# -----

def Jump.bound(+k: U32) -> Nat:
  Nat.add(18n, Nat.add(Nat.mul(14n, Ou.Over.count(k)), Nat.mul(7n, U32.to_nat(U32.min(k, 8)))))

def jump.fn.more(f: Nt.Fn, +o: Ob.Out) -> More(o, Ob.Emit.jump.fn(f, o), 6n, 0n):
  match f:
    case Nt.Fn.rt{+u}:
      pure.more(o, Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o), 6n, Ou.pure.imm32(Ob.R.r11(), U32.from_nat(u), o))
    case Nt.Fn.def{+s, +k, +u}:
      +o1 = Ob.Out.bytes([65, 187], o)
      more.next(o, o1, Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o1), 2n, 0n, 4n, 0n,
        pure.more(o, o1, 2n, Ou.pure.bytes([65, 187], o)), def.more(s, k, p => Ob.Part.fn{s, p, u}, 4n, p => {==}, o1))

def jump.more(+f: Nt.Fn, +k: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> More(o, Ob.Emit.jump(f, k, ctx, d, o), Jump.bound(k), 0n):
  +base = U32.sub(d, k)
  +m1 = Nat.mul(14n, Ou.Over.count(k))
  +m2 = Nat.mul(7n, U32.to_nat(U32.min(k, 8)))
  +o1 = Ob.Copy.args.over(k, base, ctx, o)
  +o2 = Ob.Shift.if(base, k, ctx, o1)
  +o3 = Ob.Emit.jump.fn(f, o2)
  +o4 = Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3)
  p12 = Ou.pure.then(o, o1, o2, m1, m2, Ou.pure.copy_args_over(k, base, ctx, o), Ou.pure.shift_if(base, k, ctx, o1))
  p_all = more.next(o, o2, o4, Nat.add(m1, m2), 0n, 18n, 0n,
    pure.more(o, o2, Nat.add(m1, m2), p12),
    more.next(o2, o3, o4, 6n, 0n, 12n, 0n, jump.fn.more(f, o2), pure.more(o3, o4, 12n, Ou.pure.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3))))
  %Kt.add.comm(Nat.add(m1, m2), 18n) : More(o, o4, _, 0n)
  p_all

# Code
# ----

# upper bound on how many bytes the code xs is (layout-independent)
def Code.size(xs: List<&2, Em.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Em.Instr.op{_}, rest}:
      68n+Code.size(rest)
    case Con{Em.Instr.i64{_, _}, rest}:
      17n+Code.size(rest)
    case Con{Em.Instr.mask{_}, rest}:
      17n+Code.size(rest)
    case Con{Em.Instr.i32{_}, rest}:
      13n+Code.size(rest)
    case Con{Em.Instr.ctor{_, _, _}, rest}:
      17n+Code.size(rest)
    case Con{Em.Instr.kind{_}, rest}:
      13n+Code.size(rest)
    case Con{Em.Instr.lab{_}, rest}:
      17n+Code.size(rest)
    case Con{Em.Instr.ref{_, _, _, _}, rest}:
      17n+Code.size(rest)
    case Con{Em.Instr.get{_}, rest}:
      14n+Code.size(rest)
    case Con{Em.Instr.set{_}, rest}:
      14n+Code.size(rest)
    case Con{Em.Instr.tee{_}, rest}:
      14n+Code.size(rest)
    case Con{Em.Instr.reg{_}, rest}:
      14n+Code.size(rest)
    case Con{Em.Instr.reg_set{_}, rest}:
      14n+Code.size(rest)
    case Con{Em.Instr.load{_}, rest}:
      25n+Code.size(rest)
    case Con{Em.Instr.store{_}, rest}:
      25n+Code.size(rest)
    case Con{Em.Instr.load8{}, rest}:
      22n+Code.size(rest)
    case Con{Em.Instr.store8{}, rest}:
      21n+Code.size(rest)
    case Con{Em.Instr.grow{}, rest}:
      18n+Code.size(rest)
    case Con{Em.Instr.flat_load{}, rest}:
      25n+Code.size(rest)
    case Con{Em.Instr.flat_store{}, rest}:
      25n+Code.size(rest)
    case Con{Em.Instr.flat_grow{}, rest}:
      18n+Code.size(rest)
    case Con{Em.Instr.call{_, k}, rest}:
      Nat.add(Ou.Call.bound(k), Code.size(rest))
    case Con{Em.Instr.jump{_, k}, rest}:
      Nat.add(Jump.bound(k), Code.size(rest))
    case Con{Em.Instr.goto{t}, rest}:
      Nat.add(Ou.Goto.bound(t), Code.size(rest))
    case Con{Em.Instr.if{a, b}, rest}:
      21n+Nat.add(Code.size(a), Nat.add(Code.size(b), Code.size(rest)))
    case Con{Em.Instr.when{a}, rest}:
      16n+Nat.add(Code.size(a), Code.size(rest))

# how often it names a label
def Code.labs(xs: List<&2, Em.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Em.Instr.if{a, b}, rest}:
      Nat.add(Code.labs(a), Nat.add(Code.labs(b), Code.labs(rest)))
    case Con{Em.Instr.ctor{_, _, _}, rest}:
      1n+Code.labs(rest)
    case Con{Em.Instr.kind{_}, rest}:
      1n+Code.labs(rest)
    case Con{Em.Instr.lab{_}, rest}:
      1n+Code.labs(rest)
    case Con{Em.Instr.when{a}, rest}:
      Nat.add(Code.labs(a), Code.labs(rest))
    case Con{_, rest}:
      Code.labs(rest)

def tables.eq(o: Ob.Out) -> {Ob.Out.tables(o) == Ou.tabs(o) : Ob.Tables}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

def if.more(+o: Ob.Out, +o_t: Ob.Out, +oa: Ob.Out, +ob: Ob.Out, +sa: Nat, +sb: Nat, +la: Nat, +lb: Nat,
  ht: More(o, o_t, 10n, 0n),
  ha: More(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}, oa, sa, la),
  hb: More(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)}, ob, sb, lb)) ->
  More(o, Ob.Out.if.join(o_t, oa, ob), 21n+Nat.add(sa, sb), Nat.add(la, lb)):
  (ht1, ht2) = ht
  (ha1, ha2) = ha
  (hb1, hb2) = hb
  +s_a = {(%Kt.add.zero(sa) : Ou.Le(Ou.size(oa), _); ha1) : Ou.Le(Ou.size(oa), sa)}
  +s_b = {(%Kt.add.zero(sb) : Ou.Le(Ou.size(ob), _); hb1) : Ou.Le(Ou.size(ob), sb)}
  +s_ab = {Ou.le.two(Ou.size(oa), sa, Ou.size(ob), sb, s_a, s_b) : Ou.Le(Nat.add(Ou.size(oa), Ou.size(ob)), Nat.add(sa, sb))}
  +s_tab = {Ou.le.two(Ou.size(o_t), 10n+Ou.size(o), Nat.add(Ou.size(oa), Ou.size(ob)), Nat.add(sa, sb), ht1, s_ab) : Ou.Le(Nat.add(Ou.size(o_t), Nat.add(Ou.size(oa), Ou.size(ob))), Nat.add(10n+Ou.size(o), Nat.add(sa, sb)))}
  +s_all = {Kt.le.trans(Ou.size(Ob.Out.if.join(o_t, oa, ob)), 11n+Nat.add(Ou.size(o_t), Nat.add(Ou.size(oa), Ou.size(ob))), 11n+Nat.add(10n+Ou.size(o), Nat.add(sa, sb)), Ou.if_join.size(o_t, oa, ob), Kt.le.mono(11n, Nat.add(Ou.size(o_t), Nat.add(Ou.size(oa), Ou.size(ob))), Nat.add(10n+Ou.size(o), Nat.add(sa, sb)), s_tab)) : Ou.Le(Ou.size(Ob.Out.if.join(o_t, oa, ob)), 21n+Nat.add(Ou.size(o), Nat.add(sa, sb)))}
  +s_fin = {(%Kt.add.comm(Ou.size(o), Nat.add(sa, sb)) : Ou.Le(Ou.size(Ob.Out.if.join(o_t, oa, ob)), 21n+_); s_all) : Ou.Le(Ou.size(Ob.Out.if.join(o_t, oa, ob)), Nat.add(21n+Nat.add(sa, sb), Ou.size(o)))}
  +l_a = {(%tables.eq(o_t) : Ou.Le(Labs(oa), Nat.add(la, Tabs.labs(_))); ha2) : Ou.Le(Labs(oa), Nat.add(la, Labs(o_t)))}
  +l_a2 = {Kt.le.trans(Labs(oa), Nat.add(la, Labs(o_t)), Nat.add(la, Labs(o)), l_a, Kt.le.mono(la, Labs(o_t), Labs(o), ht2)) : Ou.Le(Labs(oa), Nat.add(la, Labs(o)))}
  +l_b = {(%tables.eq(oa) : Ou.Le(Labs(ob), Nat.add(lb, Tabs.labs(_))); hb2) : Ou.Le(Labs(ob), Nat.add(lb, Labs(oa)))}
  +l_b2 = {Kt.le.trans(Labs(ob), Nat.add(lb, Labs(oa)), Nat.add(Nat.add(la, lb), Labs(o)), l_b, (%swap(la, lb, Labs(o)) : Ou.Le(Nat.add(lb, Labs(oa)), _); Kt.le.mono(lb, Labs(oa), Nat.add(la, Labs(o)), l_a2))) : Ou.Le(Labs(ob), Nat.add(Nat.add(la, lb), Labs(o)))}
  +l_fin = {(%Equal.sym(Ob.Tables, Ou.tabs(Ob.Out.if.join(o_t, oa, ob)), Ou.tabs(ob), Ou.if_join.tabs(o_t, oa, ob)) : Ou.Le(Tabs.labs(_), Nat.add(Nat.add(la, lb), Labs(o))); l_b2) : Ou.Le(Labs(Ob.Out.if.join(o_t, oa, ob)), Nat.add(Nat.add(la, lb), Labs(o)))}
  (s_fin, l_fin)

def when.more(+o: Ob.Out, +o_t: Ob.Out, +oa: Ob.Out, +sa: Nat, +la: Nat,
  ht: More(o, o_t, 10n, 0n),
  ha: More(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}, oa, sa, la)) ->
  More(o, Ob.Out.when.join(o_t, oa), 16n+sa, la):
  (ht1, ht2) = ht
  (ha1, ha2) = ha
  +s_a = {(%Kt.add.zero(sa) : Ou.Le(Ou.size(oa), _); ha1) : Ou.Le(Ou.size(oa), sa)}
  +s_ta = {Ou.le.two(Ou.size(o_t), 10n+Ou.size(o), Ou.size(oa), sa, ht1, s_a) : Ou.Le(Nat.add(Ou.size(o_t), Ou.size(oa)), Nat.add(10n+Ou.size(o), sa))}
  +s_all = {Kt.le.trans(Ou.size(Ob.Out.when.join(o_t, oa)), 6n+Nat.add(Ou.size(o_t), Ou.size(oa)), 6n+Nat.add(10n+Ou.size(o), sa), Ou.when_join.size(o_t, oa), Kt.le.mono(6n, Nat.add(Ou.size(o_t), Ou.size(oa)), Nat.add(10n+Ou.size(o), sa), s_ta)) : Ou.Le(Ou.size(Ob.Out.when.join(o_t, oa)), 16n+Nat.add(Ou.size(o), sa))}
  +s_fin = {(%Kt.add.comm(Ou.size(o), sa) : Ou.Le(Ou.size(Ob.Out.when.join(o_t, oa)), 16n+_); s_all) : Ou.Le(Ou.size(Ob.Out.when.join(o_t, oa)), Nat.add(16n+sa, Ou.size(o)))}
  +l_a = {(%tables.eq(o_t) : Ou.Le(Labs(oa), Nat.add(la, Tabs.labs(_))); ha2) : Ou.Le(Labs(oa), Nat.add(la, Labs(o_t)))}
  +l_a2 = {Kt.le.trans(Labs(oa), Nat.add(la, Labs(o_t)), Nat.add(la, Labs(o)), l_a, Kt.le.mono(la, Labs(o_t), Labs(o), ht2)) : Ou.Le(Labs(oa), Nat.add(la, Labs(o)))}
  +l_fin = {(%Equal.sym(Ob.Tables, Ou.tabs(Ob.Out.when.join(o_t, oa)), Ou.tabs(oa), Ou.when_join.tabs(o_t, oa)) : Ou.Le(Tabs.labs(_), Nat.add(la, Labs(o))); l_a2) : Ou.Le(Labs(Ob.Out.when.join(o_t, oa)), Nat.add(la, Labs(o)))}
  (s_fin, l_fin)

# FACT: the code xs has at most Code.size(xs) bytes and Code.labs(xs) labels
def code.more(xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> More(o, Ob.Out.code(xs, ctx, d, o), Code.size(xs), Code.labs(xs)):
  match xs:
    case Nil{}:
      more.none(o)
    case Con{Em.Instr.op{+op}, +rest}:
      +o2 = Ob.Emit.op(op, ctx, d, o)
      more.next(o, o2, Ob.Out.code(rest, ctx, Ob.Op.next_d(op, d), o2), 68n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 68n, Ou.pure.op(op, ctx, d, o)), code.more(rest, ctx, Ob.Op.next_d(op, d), o2))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o)
      more.next(o, o2, Ob.Out.code(rest, ctx, U32.inc(d), o2), 17n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 17n, Ou.pure.push_with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o, 10n, +r => Ou.pure.imm(r, hi, lo, o))), code.more(rest, ctx, U32.inc(d), o2))
    case Con{Em.Instr.mask{+m}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o)
      more.next(o, o2, Ob.Out.code(rest, ctx, U32.inc(d), o2), 17n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 17n, Ou.pure.push_with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o, 10n, +r => Ou.pure.mask(m, r, o))), code.more(rest, ctx, U32.inc(d), o2))
    case Con{Em.Instr.i32{+x}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o)
      more.next(o, o2, Ob.Out.code(rest, ctx, U32.inc(d), o2), 13n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 13n, Ou.pure.push_with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o, 6n, +r => Ou.pure.imm32(r, x, o))), code.more(rest, ctx, U32.inc(d), o2))
    case Con{Em.Instr.ctor{+j, +flags, +lo}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o)
      more.next(o, o2, Ob.Out.code(rest, ctx, U32.inc(d), o2), 17n, 1n, Code.size(rest), Code.labs(rest),
        push_with.more(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o, 10n, 1n,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 more.next(o, b0, Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, b0), 2n, 0n, 8n, 1n,
                   pure.more(o, b0, 2n, Ou.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ou.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ou.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)))),
                   label.more(j, p => Ob.Part.ctor{p, flags, lo}, 8n, p => {==}, b0)))),
        code.more(rest, ctx, U32.inc(d), o2))
    case Con{Em.Instr.kind{+j}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o)
      more.next(o, o2, Ob.Out.code(rest, ctx, U32.inc(d), o2), 13n, 1n, Code.size(rest), Code.labs(rest),
        push_with.more(ctx, d, +r => o1 => Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o, 6n, 1n,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o));
                 more.next(o, b0, Ob.Out.label(j, p => Ob.Part.kind{p}, b0), 2n, 0n, 4n, 1n,
                   pure.more(o, b0, 2n, Ou.pure.then(o, Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), b0, 1n, 1n, Ou.pure.rex_opt(0, 0, Ob.Reg.hi(r), o), Ou.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o)))),
                   label.more(j, p => Ob.Part.kind{p}, 4n, p => {==}, b0)))),
        code.more(rest, ctx, U32.inc(d), o2))
    case Con{Em.Instr.lab{+j}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      more.next(o, o2, Ob.Out.code(rest, ctx, U32.inc(d), o2), 17n, 1n, Code.size(rest), Code.labs(rest),
        push_with.more(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(j, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, 10n, 1n,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.label(j, p => Ob.Part.kind{p}, b0);
                 more.next(o, b0, Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1), 2n, 0n, 8n, 1n,
                   pure.more(o, b0, 2n, Ou.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ou.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ou.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)))),
                   more.next(b0, b1, Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1), 4n, 1n, 4n, 0n,
                     label.more(j, p => Ob.Part.kind{p}, 4n, p => {==}, b0),
                     pure.more(b1, Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1), 4n, Ou.pure.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), b1)))))),
        code.more(rest, ctx, U32.inc(d), o2))
    case Con{Em.Instr.ref{+hi, +t, +j, +u}, +rest}:
      +o2 = Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)
      more.next(o, o2, Ob.Out.code(rest, ctx, U32.inc(d), o2), 17n, 0n, Code.size(rest), Code.labs(rest),
        push_with.more(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o, 10n, 0n,
          +r => (+b0 = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o));
                 +b1 = Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, b0);
                 more.next(o, b0, Ob.Out.u32(hi, b1), 2n, 0n, 8n, 0n,
                   pure.more(o, b0, 2n, Ou.pure.then(o, Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), b0, 1n, 1n, Ou.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o), Ou.pure.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o)))),
                   more.next(b0, b1, Ob.Out.u32(hi, b1), 4n, 0n, 4n, 0n,
                     def.more(t, j, p => Ob.Part.fn{t, p, u}, 4n, p => {==}, b0),
                     pure.more(b1, Ob.Out.u32(hi, b1), 4n, Ou.pure.u32(hi, b1)))))),
        code.more(rest, ctx, U32.inc(d), o2))
    case Con{Em.Instr.get{+i}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o)
      more.next(o, o2, Ob.Out.code(rest, ctx, U32.inc(d), o2), 14n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 14n, Ou.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o1), o, 7n, +r => Ou.pure.load_base(r, Ob.R.rbp(), Ob.Local.disp(i), o))), code.more(rest, ctx, U32.inc(d), o2))
    case Con{Em.Instr.set{+i}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.local(ctx, a, i, o)
      more.next(o, o2, Ob.Out.code(rest, ctx, a, o2), 14n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 14n, Ou.pure.store_local(ctx, a, i, o)), code.more(rest, ctx, a, o2))
    case Con{Em.Instr.tee{+i}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.local(ctx, a, i, o)
      more.next(o, o2, Ob.Out.code(rest, ctx, d, o2), 14n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 14n, Ou.pure.store_local(ctx, a, i, o)), code.more(rest, ctx, d, o2))
    case Con{Em.Instr.reg{+i}, +rest}:
      +o2 = Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o)
      more.next(o, o2, Ob.Out.code(rest, ctx, U32.inc(d), o2), 14n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 14n, Ou.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o, 7n, +r => Ou.pure.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o))), code.more(rest, ctx, U32.inc(d), o2))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.reg(ctx, a, i, o)
      more.next(o, o2, Ob.Out.code(rest, ctx, a, o2), 14n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 14n, Ou.pure.store_reg(ctx, a, i, o)), code.more(rest, ctx, a, o2))
    case Con{Em.Instr.load{+off}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      more.next(o, o2, Ob.Out.code(rest, ctx, d, o2), 25n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 25n, Ou.pure.load(off, ctx, a, o)), code.more(rest, ctx, d, o2))
    case Con{Em.Instr.store{+off}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      more.next(o, o2, Ob.Out.code(rest, ctx, a, o2), 25n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 25n, Ou.pure.store(off, ctx, a, b, o)), code.more(rest, ctx, a, o2))
    case Con{Em.Instr.load8{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      more.next(o, o2, Ob.Out.code(rest, ctx, d, o2), 22n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 22n, Ou.pure.load8(ctx, a, o)), code.more(rest, ctx, d, o2))
    case Con{Em.Instr.store8{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      more.next(o, o2, Ob.Out.code(rest, ctx, a, o2), 21n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 21n, Ou.pure.store8(ctx, a, b, o)), code.more(rest, ctx, a, o2))
    case Con{Em.Instr.grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([65, 255, 87, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      more.next(o, o2, Ob.Out.code(rest, ctx, d, o2), 18n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 18n, Ou.pure.grow(ctx, a, o)), code.more(rest, ctx, d, o2))
    case Con{Em.Instr.flat_load{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      more.next(o, o2, Ob.Out.code(rest, ctx, d, o2), 25n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 25n, Ou.pure.flat_load(ctx, a, o)), code.more(rest, ctx, d, o2))
    case Con{Em.Instr.flat_store{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o2 = Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      more.next(o, o2, Ob.Out.code(rest, ctx, a, o2), 25n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 25n, Ou.pure.flat_store(ctx, a, b, o)), code.more(rest, ctx, a, o2))
    case Con{Em.Instr.flat_grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o2 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([65, 255, 87, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      more.next(o, o2, Ob.Out.code(rest, ctx, d, o2), 18n, 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, 18n, Ou.pure.flat_grow(ctx, a, o)), code.more(rest, ctx, d, o2))
    case Con{Em.Instr.call{+u, +k}, +rest}:
      +o2 = Ob.Emit.call(u, k, ctx, d, o)
      more.next(o, o2, Ob.Out.code(rest, ctx, U32.inc(U32.sub(d, k)), o2), Ou.Call.bound(k), 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, Ou.Call.bound(k), Ou.pure.call(u, k, ctx, d, o)), code.more(rest, ctx, U32.inc(U32.sub(d, k)), o2))
    case Con{Em.Instr.jump{+f, +k}, +rest}:
      +o2 = Ob.Emit.jump(f, k, ctx, d, o)
      more.next(o, o2, Ob.Out.code(rest, ctx, 0, o2), Jump.bound(k), 0n, Code.size(rest), Code.labs(rest), jump.more(f, k, ctx, d, o), code.more(rest, ctx, 0, o2))
    case Con{Em.Instr.goto{+t}, +rest}:
      +o2 = Ob.Emit.goto(t, ctx, d, o)
      more.next(o, o2, Ob.Out.code(rest, ctx, 0, o2), Ou.Goto.bound(t), 0n, Code.size(rest), Code.labs(rest), pure.more(o, o2, Ou.Goto.bound(t), Ou.pure.goto(t, ctx, d, o)), code.more(rest, ctx, 0, o2))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +ob0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)} : Ob.Out}
      +ob = Ob.Out.code(b, ctx, d0, ob0)
      +oj = Ob.Out.if.join(o_t, oa, ob)
      %Kt.add.assoc(Code.size(a), Code.size(b), Code.size(rest)) : More(o, Ob.Out.code(rest, ctx, d, oj), 21n+_, Nat.add(Code.labs(a), Nat.add(Code.labs(b), Code.labs(rest))))
      %Kt.add.assoc(Code.labs(a), Code.labs(b), Code.labs(rest)) : More(o, Ob.Out.code(rest, ctx, d, oj), Nat.add(21n+Nat.add(Code.size(a), Code.size(b)), Code.size(rest)), _)
      more.next(o, oj, Ob.Out.code(rest, ctx, d, oj), 21n+Nat.add(Code.size(a), Code.size(b)), Nat.add(Code.labs(a), Code.labs(b)), Code.size(rest), Code.labs(rest),
        if.more(o, o_t, oa, ob, Code.size(a), Code.size(b), Code.labs(a), Code.labs(b),
          pure.more(o, o_t, 10n, Ou.pure.if_test(ctx, d0, o)), code.more(a, ctx, d0, oa0), code.more(b, ctx, d0, ob0)),
        code.more(rest, ctx, d, oj))
    case Con{Em.Instr.when{+a}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +oj = Ob.Out.when.join(o_t, oa)
      more.next(o, oj, Ob.Out.code(rest, ctx, d0, oj), 16n+Code.size(a), Code.labs(a), Code.size(rest), Code.labs(rest),
        when.more(o, o_t, oa, Code.size(a), Code.labs(a), pure.more(o, o_t, 10n, Ou.pure.if_test(ctx, d0, o)), code.more(a, ctx, d0, oa0)),
        code.more(rest, ctx, d0, oj))

# Functions
# ---------

# upper bound on how many bytes the code of the function b is, with prologue and epilogue
def Fun.size(b: Em.Body) -> Nat:
  match b:
    case Em.Body{t, _, xs}:
      Nat.add(Nat.add(11n, Nat.mul(14n, U32.to_nat(Ob.Body.arity(t)))), Nat.add(Code.size(xs), 5n))

def Fun.labs(b: Em.Body) -> Nat:
  match b:
    case Em.Body{_, _, xs}:
      Code.labs(xs)

# what Obj.add writes for a function
def Fun.out(b: Em.Body, t: Ob.Tables) -> Ob.Out:
  Oj.Body.out(b, t)

def fun.more(b: Em.Body, +t: Ob.Tables) -> More(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, t}, Fun.out(b, t), Fun.size(b), Fun.labs(b)):
  match b:
    case Em.Body{+ty, +ls, +xs}:
      +p = Ob.Body.arity(ty)
      +m = Ob.Locals.total(p, ls)
      +peak = Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{0, 0}))
      +ctx = {Ob.Ctx{m, Ob.Spills.of(peak)} : Ob.Ctx}
      +o = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, t} : Ob.Out}
      +o1 = Ob.Out.prologue(p, ctx, o)
      +o2 = Ob.Out.code(xs, ctx, 0, o1)
      more.next(o, o1, Ob.X.epilogue(o2), Nat.add(11n, Nat.mul(14n, U32.to_nat(p))), 0n, Nat.add(Code.size(xs), 5n), Code.labs(xs),
        pure.more(o, o1, Nat.add(11n, Nat.mul(14n, U32.to_nat(p))), Ou.pure.prologue(p, ctx, o)),
        (%Kt.add.zero(Code.labs(xs)) : More(o1, Ob.X.epilogue(o2), Nat.add(Code.size(xs), 5n), _);
          more.next(o1, o2, Ob.X.epilogue(o2), Code.size(xs), Code.labs(xs), 5n, 0n, code.more(xs, ctx, 0, o1), pure.more(o2, Ob.X.epilogue(o2), 5n, Ou.pure.epilogue(o2)))))

# FACT: at most how many bytes a function is
def fun.size(+b: Em.Body, +t: Ob.Tables) -> Ou.Le(Ou.size(Fun.out(b, t)), Fun.size(b)):
  %Kt.add.zero(Fun.size(b)) : Ou.Le(Ou.size(Fun.out(b, t)), _)
  K.p2.fst(Ou.Le(Ou.size(Fun.out(b, t)), Nat.add(Fun.size(b), 0n)), Ou.Le(Labs(Fun.out(b, t)), Nat.add(Fun.labs(b), Tabs.labs(t))), fun.more(b, t))

# FACT: and at most how many labels are in the table after it
def fun.labs(+b: Em.Body, +t: Ob.Tables) -> Ou.Le(Labs(Fun.out(b, t)), Nat.add(Fun.labs(b), Tabs.labs(t))):
  K.p2.snd(Ou.Le(Ou.size(Fun.out(b, t)), Nat.add(Fun.size(b), 0n)), Ou.Le(Labs(Fun.out(b, t)), Nat.add(Fun.labs(b), Tabs.labs(t))), fun.more(b, t))
