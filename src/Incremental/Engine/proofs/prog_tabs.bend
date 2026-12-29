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
import ../../../Targets/Wasm/Emit/impl.bend as Em
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/proofs/toks.bend as To
import ../../../Targets/Wasm/Link/proofs/out.bend as Ot
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/shared/proofs/walk_homes.bend as H
import ../../../Targets/Wasm/Build/proofs/walk_obj.bend as O
import ../impl.bend as En
import ../../../Shared/proofs/bools.bend as Boo
import ../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk

# Tables
# ------

# each name of the table t is found in the table u
def Found(t: O.Tab(), +u: O.Tab()) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, k, _, lo, hi}:
      K.P2(Boo.True(O.Tab.has(u, k)), K.P2(Found(lo, u), Found(hi, u)))

def found.keep(t: O.Tab(), +u: O.Tab(), +j: Fun.Name(), +q: Ob.Place, h: Found(t, u)) -> Found(t, Nm.Trie.set(Ob.Place, j, Some{q}, u)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (a, r) = h
      (b, c) = r
      (O.set.keep(Sd.Name.is_eq(k, j), j, k, q, u, {==}, a), (found.keep(lo, u, j, q, b), found.keep(hi, u, j, q, c)))

def put.if(has: Bool, zero: Bool, -i: U32, -j: Fun.Name(), -x: Maybe<&2, Ob.Place>, -v: Maybe<&2, Ob.Place>, -lo: O.Tab(), -hi: O.Tab(), -lo2: O.Tab(), -hi2: O.Tab(), -u: O.Tab(),
  a: Boo.True(O.Tab.has(u, j)), b: Found(lo, u), c: Found(hi, u), d: Found(lo2, u), e: Found(hi2, u)) ->
  Found(Nm.Put.if(Ob.Place, has, zero, z => Nm.Trie.node{i, j, v, lo, hi}, z => Nm.Trie.node{i, j, x, lo2, hi}, z => Nm.Trie.node{i, j, x, lo, hi2}), u):
  match has zero:
    case True{} _:
      (a, (b, c))
    case False{} True{}:
      (a, (d, c))
    case False{} False{}:
      (a, (b, e))

# the name k, which u has, comes into t
def found.put(t: O.Tab(), +b: U32, +h: U32, +k: Fun.Name(), +v: Maybe<&2, Ob.Place>, +u: O.Tab(), +n: Boo.True(O.Tab.has(u, k)), f: Found(t, u)) -> Found(Nm.Trie.put(Ob.Place, t, b, h, k, v), u):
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

def set.new(+k: Fun.Name(), +q: Ob.Place, +t: O.Tab()) -> Boo.True(O.Tab.has(Nm.Trie.set(Ob.Place, k, Some{q}, t), k)):
  %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, Nm.Trie.set(Ob.Place, k, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, k, Some{q}, t)) : Boo.True(Maybe.is_some(&2, Ob.Place, _))
  {==}

def add.if(m: Maybe<&2, Ob.Place>, +k: Fun.Name(), +t: O.Tab(), f: Found(t, t)) -> Found(O.Added.t(Ob.Table.add.if(m, Nm.Name.hash(k), k, t)), O.Added.t(Ob.Table.add.if(m, Nm.Name.hash(k), k, t))):
  match m:
    case Some{_}:
      f
    case None{}:
      +h = Nm.Name.hash(k)
      +q = Ob.Table.free(t, h)
      found.put(t, h, h, k, Some{q}, Nm.Trie.set(Ob.Place, k, Some{q}, t), set.new(k, q, t), found.keep(t, t, k, q, f))

def add.found(+k: Fun.Name(), +t: O.Tab(), f: Found(t, t)) -> Found(O.Added.t(Ob.Table.add(k, t)), O.Added.t(Ob.Table.add(k, t))):
  %Np.get.find(Ob.Place, k, t) : Found(O.Added.t(Ob.Table.add.if(_, Nm.Name.hash(k), k, t)), O.Added.t(Ob.Table.add.if(_, Nm.Name.hash(k), k, t)))
  add.if(Nm.Trie.get(Ob.Place, k, t), k, t, f)

# Codes
# -----

# one finds each def that the tables list
def Full(tb: Ob.Tables) -> Data:
  match tb:
    case Ob.Tables{_, +cs, +vs, +ts}:
      K.P2(Found(cs, cs), K.P2(Found(vs, vs), Found(ts, ts)))

def label.of(a: Ob.Added, +ls: O.Tab(), +cs: O.Tab(), +vs: O.Tab(), +ts: O.Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, h: Full(Ob.Tables{ls, cs, vs, ts})) ->
  Full(Ot.tabs(Ob.Out.part(Ob.Added.named(a, ls2 => Ob.Tables{ls2, cs, vs, ts}, f), n, w, ps, z))):
  match a:
    case Ob.Added{_, _}:
      h

def label.full(o: Ob.Out, +j: Fun.Name(), -f: Ob.Place -> Ob.Part, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(Ob.Out.label(j, f, o))):
  match o:
    case Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      label.of(Ob.Table.add(j, ls), ls, cs, vs, ts, f, n, w, ps, z, h)

def def.of(t: Nt.Side, a: Ob.Added, +ls: O.Tab(), +cs: O.Tab(), +vs: O.Tab(), +ts: O.Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, h: Full(O.Side.set(t, O.Added.t(a), Ob.Tables{ls, cs, vs, ts}))) ->
  Full(Ot.tabs(Ob.Out.part(O.Side.named(t, a, Ob.Tables{ls, cs, vs, ts}, f), n, w, ps, z))):
  match t a:
    case Nt.Side.call{} Ob.Added{_, _}:
      h
    case Nt.Side.value{} Ob.Added{_, _}:
      h
    case Nt.Side.tree{} Ob.Added{_, _}:
      h

def def.full(t: Nt.Side, o: Ob.Out, +j: Fun.Name(), -f: Ob.Place -> Ob.Part, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(Ob.Out.def(t, j, f, o))):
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

def tok.full(t: To.Tok, +o: Ob.Out, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(To.Tok.out(t, o))):
  match t:
    case To.Tok.byte{+b}:
      tabs.full(Ot.tabs(o), Ot.tabs(Ob.Out.byte(b, o)), O.byte.tabs(b, o), h)
    case To.Tok.uleb{+x}:
      tabs.full(Ot.tabs(o), Ot.tabs(Ob.Out.uleb(x, o)), O.uleb.go.tabs(5n, x, o), h)
    case To.Tok.sleb{+hi, +lo}:
      tabs.full(Ot.tabs(o), Ot.tabs(Ob.Out.sleb(hi, lo, o)), O.sleb.go.tabs(10n, hi, lo, o), h)
    case To.Tok.high{+hi}:
      tabs.full(Ot.tabs(o), Ot.tabs(Ob.Out.high(hi, o)), O.high.tabs(hi, o), h)
    case To.Tok.fn{+t0, +j, +u}:
      def.full(t0, o, j, p => Ob.Part.fn{t0, p, u}, h)
    case To.Tok.kind{+j}:
      label.full(o, j, p => Ob.Part.kind{p}, h)
    case To.Tok.fn_low{+t0, +j, +u}:
      def.full(t0, o, j, p => Ob.Part.fn_low{t0, p, u}, h)
    case To.Tok.kind_low{+j}:
      label.full(o, j, p => Ob.Part.kind_low{p}, h)
    case To.Tok.ctor{+j, +flags, +lo}:
      label.full(o, j, p => Ob.Part.ctor{p, flags, lo}, h)

def toks.full(ts: List<&2, To.Tok>, +o: Ob.Out, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(To.Toks.out(ts, o))):
  match ts:
    case Nil{}:
      h
    case Con{+t, +rest}:
      toks.full(rest, To.Tok.out(t, o), tok.full(t, o, h))

def code.full(+xs: List<&2, Em.Instr>, +o: Ob.Out, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(Ob.Out.code(xs, o))):
  %To.out(xs, Nil{}, o) : Full(Ot.tabs(_))
  toks.full(To.toks(xs, Nil{}), o, h)

# Objects
# -------

def with.full(o: Ob.Out, -t: U32, -n: Nat, -size: Nat, -bs: List<&2, Ob.Body>, h: Full(Ot.tabs(o))) -> Full(O.Obj.tabs(Ob.Obj.with(o, t, n, size, bs))):
  match o:
    case Ob.Out{_, _, _, _, _}:
      h

def locals.full(ls: Maybe<&2, U32>, +o: Ob.Out, h: Full(Ot.tabs(o))) -> Full(Ot.tabs(Ob.Out.locals(ls, o))):
  match ls:
    case None{}:
      tok.full(To.Tok.byte{0}, o, h)
    case Some{+n}:
      tok.full(To.Tok.byte{126}, Ob.Out.uleb(n, Ob.Out.byte(1, o)), tok.full(To.Tok.uleb{n}, Ob.Out.byte(1, o), tok.full(To.Tok.byte{1}, o, h)))

def body.full(b: Em.Body, o: Ob.Obj, h: Full(O.Obj.tabs(o))) -> Full(O.Obj.tabs(Ob.Obj.add(b, o))):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +size, +bs, +tb}:
      +o0 = {Ob.Out{0n, 0, Nil{}, 0n, tb} : Ob.Out}
      +o1 = Ob.Out.locals(ls, o0)
      with.full(Ob.Out.byte(11, Ob.Out.code(xs, o1)), t, n, size, bs, tok.full(To.Tok.byte{11}, Ob.Out.code(xs, o1), code.full(xs, o1, locals.full(ls, o0, h))))

def funs.full(fs: List<&2, Nt.Fun>, +o: Ob.Obj, h: Full(O.Obj.tabs(o))) -> Full(O.Obj.tabs(Ob.Obj.funs(fs, o))):
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      funs.full(rest, Ob.Obj.add(Em.Fun.put(f), o), body.full(Em.Fun.put(f), o, h))

def of.full(+fs: List<&2, Nt.Fun>) -> Full(O.Obj.tabs(Ob.Obj.of(fs))):
  funs.full(fs, Ob.Obj.empty(), (Unit{}, (Unit{}, Unit{})))

def opt.full(o: Dr.Opt, -ks: List<&2, List<&2, Word(8n)>>) -> Full(O.Obj.tabs(Wk.Out.obj(Ob.Obj, Wk.Out.of(~Ob.Obj, ~Ob.Obj.of, o, ks)))):
  match o:
    case Dr.Opt{+bs, _}:
      of.full(Sl.Home.funs(bs))

# FACT: one finds each def that the object of a def lists
def out.full(kn: Bd.Known, +s: Nt.Side, +d: Bk.Def) -> Full(O.Obj.tabs(Wk.Out.obj(Ob.Obj, Bui.Known.out(kn, s, d)))):
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      +r = Bd.Scope.of(Bd.Def.names(d), ifs)
      opt.full(Bd.Def.opt(s, n, fd, sg, r, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(r))

# Homes
# -----

# the object o names each of the homes hs
def Names(hs: List<&2, Nt.Home>, +o: Ob.Obj) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{j, rest}:
      K.P2(Boo.True(En.Obj.names(o, j)), Names(rest, o))

def Side.tab(o: Ob.Obj, s: Nt.Side) -> O.Tab():
  match o s:
    case Ob.Obj{_, _, _, Ob.Tables{_, cs, _, _}} Nt.Side.call{}:
      cs
    case Ob.Obj{_, _, _, Ob.Tables{_, _, vs, _}} Nt.Side.value{}:
      vs
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, ts}} Nt.Side.tree{}:
      ts

def names.is(o: Ob.Obj, s: Nt.Side, -k: Fun.Name()) -> {En.Obj.names(o, Nt.Home.def{s, k}) == O.Tab.has(Side.tab(o, s), k) : Bool}:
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
      ((%Equal.sym(Bool, En.Obj.names(o, Nt.Home.def{s, k}), O.Tab.has(Side.tab(o, s), k), names.is(o, s, k)) : Boo.True(_); a), table.names(lo, s, Ob.Table.homes(s, hi, r), o, b, table.names(hi, s, r, o, c, n)))

def obj.names(o: Ob.Obj, h: Full(O.Obj.tabs(o))) -> Names(Ob.Obj.homes(o, Nil{}), o):
  match o:
    case Ob.Obj{+n, +size, +bs, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (a, r) = h
      (b, c) = r
      +o0 = {Ob.Obj{n, size, bs, Ob.Tables{ls, cs, vs, ts}} : Ob.Obj}
      table.names(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), o0, a,
        table.names(vs, Nt.Side.value{}, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}), o0, b, table.names(ts, Nt.Side.tree{}, Nil{}, o0, c, Unit{})))

def names.if(hit: Bool, +j: Nt.Home, -rest: List<&2, Nt.Home>, -o: Ob.Obj, +h: Nt.Home, e: {Nt.Home.is_eq(j, h) == hit : Bool}, a: Boo.True(En.Obj.names(o, j)), has: Boo.True(Bool.or(hit, Bp.Homes.has(rest, h))),
  next: Boo.True(Bp.Homes.has(rest, h)) -> Boo.True(En.Obj.names(o, h))) -> Boo.True(En.Obj.names(o, h)):
  match hit:
    case True{}:
      %H.home.eq(j, h, e) : Boo.True(En.Obj.names(o, _))
      a
    case False{}:
      next(has)

# FACT: a home of the list is a home that o names
def names.at(hs: List<&2, Nt.Home>, +o: Ob.Obj, +h: Nt.Home, n: Names(hs, o), has: Boo.True(Bp.Homes.has(hs, h))) -> Boo.True(En.Obj.names(o, h)):
  match hs:
    case Nil{}:
      K.ff(Boo.True(En.Obj.names(o, h)), has)
    case Con{+j, +rest}:
      (a, b) = n
      names.if(Nt.Home.is_eq(j, h), j, rest, o, h, {==}, a, has, x => names.at(rest, o, h, b, x))
