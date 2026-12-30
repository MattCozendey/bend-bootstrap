# The engine: an object names the homes that it lists
# ===================================================
#
# An object has tables with the names of the defs that it uses. The walk of a program goes
# through all names of these tables, and the test of the engine looks one name up in them. The
# two agree for each object that Object writes: each name of a table is found in it.

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Targets/Wasm/Emit/impl.bend as Em
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/proofs/toks.bend as To
import ../../../Targets/Wasm/Link/proofs/out.bend as Ot
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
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
    case Ob.Tables{_, +cs, +vs, +ts}: K.P2(Found(cs, cs), K.P2(Found(vs, vs), Found(ts, ts)))

def side.full(t: Nt.Side, +j: Fun.Name(), tb: Ob.Tables, h: Full(tb)) -> Full(O.Side.set(t, O.Added.t(Ob.Table.add(j, O.Side.tab(t, tb))), tb)):
  match t tb:
    case Nt.Side.call{} Ob.Tables{_, +cs, _, _}:
      (a, r) = h
      (add.found(j, cs, a), r)
    case Nt.Side.value{} Ob.Tables{_, _, +vs, _}:
      (a, r) = h
      (b, c) = r
      (a, (add.found(j, vs, b), c))
    case Nt.Side.tree{} Ob.Tables{_, _, _, +ts}:
      (a, r) = h
      (b, c) = r
      (a, (b, add.found(j, ts, c)))

def of.full(+fs: List<&2, Nt.Fun>) -> Full(O.Obj.tabs(Ob.Obj.of(fs))):
  O.tabs.funs(~(tb => Full(tb)), ~(+ls => +cs => +vs => +ts => +nm => x => x), ~(+t0 => +nm => +tb => x => side.full(t0, nm, tb, x)), fs, Ob.Obj.empty(), (Unit{}, (Unit{}, Unit{})))

def opt.full(o: Dr.Opt, -ks: List<&2, List<&2, Word(8n)>>) -> Full(O.Obj.tabs(Wk.Out.obj(Ob.Obj, Wk.Out.of(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, o, ks)))):
  match o:
    case Dr.Opt{+bs, _}:
      of.full(Sl.Home.funs(~Tune.limits(), bs))

# FACT: one finds each def that the object of a def lists
def out.full(kn: Bd.Known, +s: Nt.Side, +d: Bk.Def) -> Full(O.Obj.tabs(Wk.Out.obj(Ob.Obj, Bui.Known.out(kn, s, d)))):
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      +r = Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs)
      opt.full(Bd.Def.opt(~Tune.limits(), s, n, fd, sg, r, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(r))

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
      %Same.home.eq(j, h, e) : Boo.True(En.Obj.names(o, _))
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
