# The engine: an object finds each home that it lists
# ===================================================
#
# Obj.homes lists the names in the tables of an object, and Obj.names looks for one of them by
# its hash. The test of the engine lists the homes of an object, and asks the users of a home
# that went by their names. For the objects that Object makes the two agree: each token of a
# code keeps it so for each name k (Fair). Compiler/Wasm/Build/proofs/walk_obj.bend says what else a token does.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Emit/impl.bend as Em
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/proofs/toks.bend as To
import ../../../Compiler/Wasm/Link/proofs/out.bend as Ot
import ../../../Compiler/Wasm/Build/proofs/walk_obj.bend as Wo
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./prog_one.bend as Po
import ../../../Shared/proofs/split.bend as By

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

# a table with the name j more has no other name more
def put.listed(t: Tab(), +b: U32, +h: U32, +j: Name(), +v: Maybe<&2, Ob.Place>, +k: Name(), e: T(Listed(Nm.Trie.put(Ob.Place, t, b, h, j, v), k))) -> T(Bool.or(Sd.Name.is_eq(j, k), Listed(t, k))):
  match t:
    case Nm.Trie.empty{}:
      e
    case Nm.Trie.node{+i, +l, +u, +lo, +hi}:
      {\{True: _ => e2 => Po.in.r(Sd.Name.is_eq(j, k), Listed(Nm.Trie.node{i, l, u, lo, hi}, k), e2); \{False: \{True: e2 => put.lo(Sd.Name.is_eq(l, k), Listed(lo, k), Listed(hi, k), Listed(Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, j, v), k), Sd.Name.is_eq(j, k), e2, x => put.listed(lo, U32.shr(b), h, j, v, k, x)); \{False: e2 => put.hi(Sd.Name.is_eq(l, k), Listed(lo, k), Listed(hi, k), Listed(Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, j, v), k), Sd.Name.is_eq(j, k), e2, x => put.listed(hi, U32.shr(b), h, j, v, k, x)); \{}}}; \{}}} : @here2: Bool -> @zero2: Bool -> @e2: T(Listed(Nm.Put.if(Ob.Place, here2, zero2, x2 => Nm.Trie.node{i, l, v, lo, hi}, x2 => Nm.Trie.node{i, l, u, Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, j, v), hi}, x2 => Nm.Trie.node{i, l, u, lo, Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, j, v)}), k)) -> T(Bool.or(Sd.Name.is_eq(j, k), Listed(Nm.Trie.node{i, l, u, lo, hi}, k)))}(Nm.Node.has(i, l, h, j), Nm.Bit.is_zero(b), e)

def set.fair(hit: Bool, +j: Name(), +k: Name(), +q: Ob.Place, +t: Tab(), +e: {Sd.Name.is_eq(k, j) == hit : Bool}, h: T(Fair(t, k))) -> T(Fair(Nm.Trie.set(Ob.Place, j, Some{q}, t), k)):
  match hit:
    case True{}:
      then.of(Listed(Nm.Trie.set(Ob.Place, j, Some{q}, t), k), has(Nm.Trie.set(Ob.Place, j, Some{q}, t), k), x =>
        (%Equal.sym(Name(), k, j, Np.name.eq(k, j, e)) : T(has(Nm.Trie.set(Ob.Place, j, Some{q}, t), _));
         %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, j, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, j, Some{q}, t)) : T(Maybe.is_some(&2, Ob.Place, _));
         {==}))
    case False{}:
      then.of(Listed(Nm.Trie.set(Ob.Place, j, Some{q}, t), k), has(Nm.Trie.set(Ob.Place, j, Some{q}, t), k), x => (%Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Nm.Trie.get(Ob.Place, k, t), Np.get.other(Ob.Place, k, j, Some{q}, t, e)) : T(Maybe.is_some(&2, Ob.Place, _)); then.get(Listed(t, k), has(t, k), h, (%Np.name.sym(k, j, e) : T(Bool.or(_, Listed(t, k))); put.listed(t, Nm.Name.hash(j), Nm.Name.hash(j), j, Some{q}, k, x)))))

# LEMMA: a table with one name more
def add(+j: Name(), +k: Name(), +t: Tab(), +h: T(Fair(t, k))) -> T(Fair(Wo.Added.t(Ob.Table.add(j, t)), k)):
  %Np.get.find(Ob.Place, j, t) : T(Fair(Wo.Added.t(Ob.Table.add.if(_, Nm.Name.hash(j), j, t)), k))
  By.maybe(Ob.Place, Nm.Trie.get(Ob.Place, j, t), m => T(Fair(Wo.Added.t(Ob.Table.add.if(m, Nm.Name.hash(j), j, t)), k)), set.fair(Sd.Name.is_eq(k, j), j, k, Ob.Table.free(t, Nm.Name.hash(j)), t, {==}, h), _ => h)

# Tokens
# ------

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

# a part that names a label
def label.fair(o: Ob.Out, +j: Name(), -f: Ob.Place -> Ob.Part, +s: Nt.Side, +k: Name(), h: T(Out.fair(o, s, k))) -> T(Out.fair(Ob.Out.label(j, f, o), s, k)):
  match o:
    case Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      {\{Ob.Added: _ => _ => \{Nt.Side.call: h2 => h2; \{Nt.Side.value: h2 => h2; \{Nt.Side.tree: h2 => h2; \{}}}}; \{}} : @a2: Ob.Added -> @s2: Nt.Side -> @h2: T(Fair(Side.tab(s2, Ob.Tables{Wo.Added.t(a2), cs, vs, ts}), k)) -> T(Out.fair(Ob.Out.part(Ob.Added.named(a2, ls2 => Ob.Tables{ls2, cs, vs, ts}, f), n, w, ps, z), s2, k))}(Ob.Table.add(j, ls), s, {\{Nt.Side.call: h3 => h3; \{Nt.Side.value: h3 => h3; \{Nt.Side.tree: h3 => h3; \{}}}} : @s3: Nt.Side -> @h3: T(Fair(Side.tab(s3, Ob.Tables{ls, cs, vs, ts}), k)) -> T(Fair(Side.tab(s3, Ob.Tables{Wo.Added.t(Ob.Table.add(j, ls)), cs, vs, ts}), k))}(s, h))

def def.of(t: Nt.Side, a: Ob.Added, tb: Ob.Tables, -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat) -> {Ot.tabs(Ob.Out.part(Wo.Side.named(t, a, tb, f), n, w, ps, z)) == Wo.Side.set(t, Wo.Added.t(a), tb) : Ob.Tables}:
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
      def.of(t, Ob.Table.add(j, cs), Ob.Tables{ls, cs, vs, ts}, f, n, w, ps, z)
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(t, Ob.Table.add(j, vs), Ob.Tables{ls, cs, vs, ts}, f, n, w, ps, z)
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(t, Ob.Table.add(j, ts), Ob.Tables{ls, cs, vs, ts}, f, n, w, ps, z)

def tabs.fair(-t: Ob.Tables, -u: Ob.Tables, +s: Nt.Side, +k: Name(), e: {u == t : Ob.Tables}, h: T(Fair(Side.tab(s, t), k))) -> T(Fair(Side.tab(s, u), k)):
  %Equal.sym(Ob.Tables, u, t, e) : T(Fair(Side.tab(s, _), k))
  h

def def.fair(+t: Nt.Side, +o: Ob.Out, +j: Name(), -f: Ob.Place -> Ob.Part, +s: Nt.Side, +k: Name(), h: T(Out.fair(o, s, k))) -> T(Out.fair(Ob.Out.def(t, j, f, o), s, k)):
  tabs.fair(Wo.Side.set(t, Wo.Added.t(Ob.Table.add(j, Side.tab(t, Ot.tabs(o)))), Ot.tabs(o)), Ot.tabs(Ob.Out.def(t, j, f, o)), s, k, def.tabs(t, o, j, f), {\{Nt.Side.call: \{Nt.Side.call: \{Ob.Tables: _ => +cs => _ => _ => h2 => add(j, k, cs, h2); \{}}; \{Nt.Side.value: \{Ob.Tables: _ => _ => _ => _ => h2 => h2; \{}}; \{Nt.Side.tree: \{Ob.Tables: _ => _ => _ => _ => h2 => h2; \{}}; \{}}}}; \{Nt.Side.value: \{Nt.Side.call: \{Ob.Tables: _ => _ => _ => _ => h2 => h2; \{}}; \{Nt.Side.value: \{Ob.Tables: _ => _ => +vs => _ => h2 => add(j, k, vs, h2); \{}}; \{Nt.Side.tree: \{Ob.Tables: _ => _ => _ => _ => h2 => h2; \{}}; \{}}}}; \{Nt.Side.tree: \{Nt.Side.call: \{Ob.Tables: _ => _ => _ => _ => h2 => h2; \{}}; \{Nt.Side.value: \{Ob.Tables: _ => _ => _ => _ => h2 => h2; \{}}; \{Nt.Side.tree: \{Ob.Tables: _ => _ => _ => +ts => h2 => add(j, k, ts, h2); \{}}; \{}}}}; \{}}}} : @t2: Nt.Side -> @s2: Nt.Side -> @tb2: Ob.Tables -> @h2: T(Fair(Side.tab(s2, tb2), k)) -> T(Fair(Side.tab(s2, Wo.Side.set(t2, Wo.Added.t(Ob.Table.add(j, Side.tab(t2, tb2))), tb2)), k))}(t, s, Ot.tabs(o), h))

def tok.fair(t: To.Tok, +o: Ob.Out, +s: Nt.Side, +k: Name(), h: T(Out.fair(o, s, k))) -> T(Out.fair(To.Tok.out(t, o), s, k)):
  match t:
    case To.Tok.byte{+b}:
      tabs.fair(Ot.tabs(o), Ot.tabs(Ob.Out.byte(b, o)), s, k, Wo.byte.tabs(b, o), h)
    case To.Tok.uleb{+x}:
      tabs.fair(Ot.tabs(o), Ot.tabs(Ob.Out.uleb(x, o)), s, k, Wo.uleb.go.tabs(5n, x, o), h)
    case To.Tok.sleb{+hi, +lo}:
      tabs.fair(Ot.tabs(o), Ot.tabs(Ob.Out.sleb(hi, lo, o)), s, k, Wo.sleb.go.tabs(10n, hi, lo, o), h)
    case To.Tok.high{+hi}:
      tabs.fair(Ot.tabs(o), Ot.tabs(Ob.Out.high(hi, o)), s, k, Wo.high.tabs(hi, o), h)
    case To.Tok.fn{+t0, +j, +u}:
      def.fair(t0, o, j, p => Ob.Part.fn{t0, p, u}, s, k, h)
    case To.Tok.kind{+j}:
      label.fair(o, j, p => Ob.Part.kind{p}, s, k, h)
    case To.Tok.fn_low{+t0, +j, +u}:
      def.fair(t0, o, j, p => Ob.Part.fn_low{t0, p, u}, s, k, h)
    case To.Tok.kind_low{+j}:
      label.fair(o, j, p => Ob.Part.kind_low{p}, s, k, h)
    case To.Tok.ctor{+j, +flags, +lo}:
      label.fair(o, j, p => Ob.Part.ctor{p, flags, lo}, s, k, h)

def toks.fair(ts: List<&2, To.Tok>, +o: Ob.Out, +s: Nt.Side, +k: Name(), h: T(Out.fair(o, s, k))) -> T(Out.fair(To.Toks.out(ts, o), s, k)):
  match ts:
    case Nil{}:
      h
    case Con{+t, +rest}:
      toks.fair(rest, To.Tok.out(t, o), s, k, tok.fair(t, o, s, k, h))

# Objects
# -------

def Obj.fair(+o: Ob.Obj, +s: Nt.Side, +k: Name()) -> Bool:
  Fair(Side.tab(s, Wo.Obj.tabs(o)), k)

def funs.fair(fs: List<&2, Nt.Fun>, +o: Ob.Obj, +s: Nt.Side, +k: Name(), +h: T(Obj.fair(o, s, k))) -> T(Obj.fair(Ob.Obj.funs(fs, o), s, k)):
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      funs.fair(rest, Ob.Obj.add(Em.Fun.put(f), o), s, k, {\{Em.Body: +t => +ls => +xs => \{Ob.Obj: +n => +size => +bs => +tb => +h3 => (+o0 = {Ob.Out{0n, 0, Nil{}, 0n, tb} : Ob.Out}; +o1 = Ob.Out.locals(ls, o0); {\{Ob.Out: _ => _ => _ => _ => _ => h2 => h2; \{}} : @o2: Ob.Out -> @h2: T(Out.fair(o2, s, k)) -> T(Obj.fair(Ob.Obj.with(o2, t, n, size, bs), s, k))}(Ob.Out.byte(11, Ob.Out.code(xs, o1)), tok.fair(To.Tok.byte{11}, Ob.Out.code(xs, o1), s, k, (%To.out(xs, Nil{}, o1) : T(Out.fair(_, s, k)); toks.fair(To.toks(xs, Nil{}), o1, s, k, By.maybe(U32, ls, ls2 => T(Out.fair(Ob.Out.locals(ls2, o0), s, k)), tok.fair(To.Tok.byte{0}, o0, s, k, h3), +n2 => tok.fair(To.Tok.byte{126}, Ob.Out.uleb(n2, Ob.Out.byte(1, o0)), s, k, tok.fair(To.Tok.uleb{n2}, Ob.Out.byte(1, o0), s, k, tok.fair(To.Tok.byte{1}, o0, s, k, h3))))))))); \{}}; \{}} : @b2: Em.Body -> @o3: Ob.Obj -> @+h3: T(Obj.fair(o3, s, k)) -> T(Obj.fair(Ob.Obj.add(b2, o3), s, k))}(Em.Fun.put(f), o, h))

# The list of the homes
# ---------------------

def and.map(a: Bool, -b: Bool, -c: Bool, h: T(Bool.and(a, b)), f: (T(b) -> T(c))) -> T(Bool.and(a, c)):
  match a:
    case True{}:
      f(h)
    case False{}:
      K.ff(T(Bool.and(a, c)), h)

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
        x => Po.in.l(all, out, and.map(q, a, Bool.or(a, Bool.or(l, c)), (%Po.home.eq(Nt.Home.def{s, j}, Nt.Home.def{t, k}, x) : T(Bool.and(Nt.Side.is_eq(s, {\{Nt.Home.def: s2 => _ => s2; \{Nt.Home.rt: Nt.Side.call{}; \{}}} : @h2: Nt.Home -> Nt.Side}(_)), Sd.Name.is_eq(j, {\{Nt.Home.def: _ => k2 => k2; \{Nt.Home.rt: Nil{}; \{}}} : @h3: Nt.Home -> Name()}(_)))); K.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(j, j), {\{Nt.Side.call: {==}; \{Nt.Side.value: {==}; \{Nt.Side.tree: {==}; \{}}}} : @s3: Nt.Side -> T(Nt.Side.is_eq(s3, s3))}(s), Np.name.refl(j))), y => Po.in.l(a, Bool.or(l, c), y))),
        x => or.case(Bool.and(q, l), En.Homes.are_in(Ob.Table.homes(s, hi, r), h), T(Bool.or(all, out)), listed.in(lo, s, Ob.Table.homes(s, hi, r), t, k, x),
          y => Po.in.l(all, out, and.map(q, l, Bool.or(a, Bool.or(l, c)), y, z => Po.in.r(a, Bool.or(l, c), Po.in.l(l, c, z)))),
          y => or.case(Bool.and(q, c), out, T(Bool.or(all, out)), listed.in(hi, s, r, t, k, y),
            z => Po.in.l(all, out, and.map(q, c, Bool.or(a, Bool.or(l, c)), z, u => Po.in.r(a, Bool.or(l, c), Po.in.r(l, c, u)))), z => Po.in.r(all, out, z))))

def homes.listed(o: Ob.Obj, s: Nt.Side, +k: Name(), e: T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), Nt.Home.def{s, k}))) -> T(Listed(Side.tab(s, Wo.Obj.tabs(o)), k)):
  match o s:
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.call{}:
      +rt = Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})
      or.case(Listed(cs, k), En.Homes.are_in(Ob.Table.homes(Nt.Side.value{}, vs, rt), Nt.Home.def{s, k}), T(Listed(cs, k)), listed.in(cs, s, Ob.Table.homes(Nt.Side.value{}, vs, rt), s, k, e), x => x,
        x => K.ff(T(Listed(cs, k)), listed.in(ts, Nt.Side.tree{}, Nil{}, s, k, listed.in(vs, Nt.Side.value{}, rt, s, k, x))))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.value{}:
      +rt = Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})
      or.case(Listed(vs, k), En.Homes.are_in(rt, Nt.Home.def{s, k}), T(Listed(vs, k)), listed.in(vs, s, rt, s, k, listed.in(cs, Nt.Side.call{}, Ob.Table.homes(s, vs, rt), s, k, e)), x => x,
        x => K.ff(T(Listed(vs, k)), listed.in(ts, Nt.Side.tree{}, Nil{}, s, k, x)))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.tree{}:
      +rt = Ob.Table.homes(s, ts, Nil{})
      or.case(Listed(ts, k), False{}, T(Listed(ts, k)), listed.in(ts, s, Nil{}, s, k, listed.in(vs, Nt.Side.value{}, rt, s, k, listed.in(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, rt), s, k, e))), x => x, x => K.ff(T(Listed(ts, k)), x))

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

# FACT: the object of some functions names each home that it lists
def names.found(+fs: List<&2, Nt.Fun>, j: Nt.Home, e: T(En.Homes.are_in(Ob.Obj.homes(Ob.Obj.of(fs), Nil{}), j))) -> T(En.Obj.names(Ob.Obj.of(fs), j)):
  match j:
    case Nt.Home.rt{}:
      homes.no.rt(Ob.Obj.of(fs), T(En.Obj.names(Ob.Obj.of(fs), j)), e)
    case Nt.Home.def{+s, +k}:
      +o = Ob.Obj.of(fs)
      +t = Side.tab(s, Wo.Obj.tabs(o))
      {\{Ob.Obj: _ => _ => _ => \{Ob.Tables: _ => _ => _ => _ => \{Nt.Side.call: h2 => h2; \{Nt.Side.value: h2 => h2; \{Nt.Side.tree: h2 => h2; \{}}}}; \{}}; \{}} : @o2: Ob.Obj -> @s3: Nt.Side -> @h2: T(has(Side.tab(s3, Wo.Obj.tabs(o2)), k)) -> T(En.Obj.names(o2, Nt.Home.def{s3, k}))}(o, s, then.get(Listed(t, k), has(t, k), funs.fair(fs, Ob.Obj.empty(), s, k, {\{Nt.Side.call: {==}; \{Nt.Side.value: {==}; \{Nt.Side.tree: {==}; \{}}}} : @s2: Nt.Side -> T(Obj.fair(Ob.Obj.empty(), s2, k))}(s)), homes.listed(o, s, k, e)))
