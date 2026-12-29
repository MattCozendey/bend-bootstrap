# Build: an object has each home that its functions name
# ======================================================
#
# Object writes a code as tokens (Link/proofs/toks.bend). A token that names a function puts
# its def into a table of the object, where it stays; and the homes of the object are the
# names of these tables.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../shared/leb.bend as Lb
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/flo.bend as Fo
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Link/impl.bend as Lk
import ../../Link/proofs/toks.bend as To
import ../../Link/proofs/out.bend as Ot
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_ends.bend as E
import ./walk_names.bend as N
import ./walk_ins.bend as I
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../../../Shared/proofs/bools.bend as Boo

# Tokens
# ------

def Toks() -> Data:
  List<&2, To.Tok>

def Toks.has(ts: List<&2, To.Tok>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{To.Tok.fn{t, j, _}, rest}:
      Bool.or(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Toks.has(rest, s, k))
    case Con{To.Tok.fn_low{t, j, _}, rest}:
      Bool.or(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Toks.has(rest, s, k))
    case Con{_, rest}:
      Toks.has(rest, s, k)

def or.assoc(a: Bool, -b: Bool, -c: Bool, h: Boo.True(Bool.or(Bool.or(a, b), c))) -> Boo.True(Bool.or(a, Bool.or(b, c))):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def mask.has(m: Em.Mask, +ts: Toks(), +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Toks.has(ts, s, k))) -> Boo.True(Toks.has(To.toks.mask(m, ts), s, k)):
  match m:
    case Em.Mask.none{}:
      h
    case Em.Mask.aligned{}:
      h
    case Em.Mask.high{}:
      h
    case Em.Mask.no_data{}:
      h
    case Em.Mask.no_u{}:
      h

def flo.has(js: List<&2, Fo.Is>, -t: U32, -ts: Toks(), -s: Nt.Side, -k: Fun.Name(), h: Boo.True(Toks.has(ts, s, k))) -> Boo.True(Toks.has(To.toks.flo(js, t, ts), s, k)):
  match js:
    case Nil{}:
      h
    case Con{Fo.Is.op{_}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.wrap{}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.from{}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.bits{}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.wide{}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.and{}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.less{}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.pick{}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.set{}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.tee{}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.get{}, rest}:
      flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.num{_, _}, rest}:
      flo.has(rest, t, ts, s, k, h)

def fn.has(f: Nt.Fn, +ts: Toks(), +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(Fun.Fn.is(f, s, k), Toks.has(ts, s, k)))) -> Boo.True(Toks.has(To.toks.fn(f, ts), s, k)):
  match f:
    case Nt.Fn.def{_, _, _}:
      h
    case Nt.Fn.rt{_}:
      h

# the tokens of a code name what the code names
def toks.has(xs: List<&2, Em.Instr>, +ts: Toks(), +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(N.Code.has(xs, s, k), Toks.has(ts, s, k)))) -> Boo.True(Toks.has(To.toks(xs, ts), s, k)):
  match xs:
    case Nil{}:
      h
    case Con{Em.Instr.op{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.i64{_, _}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.ctor{_, _, _}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.kind{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.lab{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.i32{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.get{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.set{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.tee{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.reg{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.reg_set{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.load{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.store{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.load8{}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.store8{}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.grow{}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.call{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.br{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.goto{_}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.mask{+m}, +rest}:
      mask.has(m, To.toks(rest, ts), s, k, toks.has(rest, ts, s, k, h))
    case Con{Em.Instr.ref{_, +t, +j, _}, +rest}:
      Boo.or.map(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Bool.or(N.Code.has(rest, s, k), Toks.has(ts, s, k)), Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Toks.has(To.toks(rest, ts), s, k), or.assoc(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), N.Code.has(rest, s, k), Toks.has(ts, s, k), h), q => q, q => toks.has(rest, ts, s, k, q))
    case Con{Em.Instr.jump{+f}, +rest}:
      fn.has(f, To.toks(rest, ts), s, k, Boo.or.map(Fun.Fn.is(f, s, k), Bool.or(N.Code.has(rest, s, k), Toks.has(ts, s, k)), Fun.Fn.is(f, s, k), Toks.has(To.toks(rest, ts), s, k), or.assoc(Fun.Fn.is(f, s, k), N.Code.has(rest, s, k), Toks.has(ts, s, k), h), q => q, q => toks.has(rest, ts, s, k, q)))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      toks.has(a, To.B(5, To.toks(b, To.B(11, To.toks(rest, ts)))), s, k, Boo.or.map(N.Code.has(a, s, k), Bool.or(Bool.or(N.Code.has(b, s, k), N.Code.has(rest, s, k)), Toks.has(ts, s, k)), N.Code.has(a, s, k), Toks.has(To.toks(b, To.B(11, To.toks(rest, ts))), s, k), or.assoc(N.Code.has(a, s, k), Bool.or(N.Code.has(b, s, k), N.Code.has(rest, s, k)), Toks.has(ts, s, k), h), z => z, q => toks.has(b, To.B(11, To.toks(rest, ts)), s, k, Boo.or.map(N.Code.has(b, s, k), Bool.or(N.Code.has(rest, s, k), Toks.has(ts, s, k)), N.Code.has(b, s, k), Toks.has(To.toks(rest, ts), s, k), or.assoc(N.Code.has(b, s, k), N.Code.has(rest, s, k), Toks.has(ts, s, k), q), z => z, z => toks.has(rest, ts, s, k, z)))))
    case Con{Em.Instr.loop{+a}, +rest}:
      toks.has(a, To.B(11, To.toks(rest, ts)), s, k, Boo.or.map(N.Code.has(a, s, k), Bool.or(N.Code.has(rest, s, k), Toks.has(ts, s, k)), N.Code.has(a, s, k), Toks.has(To.toks(rest, ts), s, k), or.assoc(N.Code.has(a, s, k), N.Code.has(rest, s, k), Toks.has(ts, s, k), h), z => z, q => toks.has(rest, ts, s, k, q)))
    case Con{Em.Instr.when{+a}, +rest}:
      toks.has(a, To.B(11, To.toks(rest, ts)), s, k, Boo.or.r(N.Code.has(a, s, k), Toks.has(To.toks(rest, ts), s, k), toks.has(rest, ts, s, k, h)))
    case Con{Em.Instr.flat_load{}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.flat_store{}, +rest}:
      toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.flo{+o, +t}, +rest}:
      flo.has(Fo.Flo.code(o), t, To.toks(rest, ts), s, k, toks.has(rest, ts, s, k, h))
    case Con{Em.Instr.flat_grow{}, +rest}:
      toks.has(rest, ts, s, k, h)

# Tables
# ------

def Tab() -> Data:
  Nm.Trie<Ob.Place>

def Tab.has(t: Tab(), +k: Fun.Name()) -> Bool:
  Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, k, t))

# the table of the side s has the def k
def Tables.has(t: Ob.Tables, s: Nt.Side, +k: Fun.Name()) -> Bool:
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

def set.keep(hit: Bool, +j: Fun.Name(), +k: Fun.Name(), +q: Ob.Place, +t: Tab(), e: {Sd.Name.is_eq(k, j) == hit : Bool}, h: Boo.True(Tab.has(t, k))) -> Boo.True(Tab.has(Nm.Trie.set(Ob.Place, j, Some{q}, t), k)):
  match hit:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, e)) : Boo.True(Tab.has(Nm.Trie.set(Ob.Place, j, Some{q}, t), _))
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, j, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, j, Some{q}, t)) : Boo.True(Maybe.is_some(&2, Ob.Place, _))
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Nm.Trie.get(Ob.Place, k, t), Np.get.other(Ob.Place, k, j, Some{q}, t, e)) : Boo.True(Maybe.is_some(&2, Ob.Place, _))
      h

def add.keep.if(m: Maybe<&2, Ob.Place>, +j: Fun.Name(), +k: Fun.Name(), +t: Tab(), h: Boo.True(Tab.has(t, k))) -> Boo.True(Tab.has(Added.t(Ob.Table.add.if(m, Nm.Name.hash(j), j, t)), k)):
  match m:
    case Some{_}:
      h
    case None{}:
      set.keep(Sd.Name.is_eq(k, j), j, k, Ob.Table.free(t, Nm.Name.hash(j)), t, {==}, h)

# a name stays in a table, and one that is added is there
def add.keep(+j: Fun.Name(), +k: Fun.Name(), +t: Tab(), h: Boo.True(Tab.has(t, k))) -> Boo.True(Tab.has(Added.t(Ob.Table.add(j, t)), k)):
  %Np.get.find(Ob.Place, j, t) : Boo.True(Tab.has(Added.t(Ob.Table.add.if(_, Nm.Name.hash(j), j, t)), k))
  add.keep.if(Nm.Trie.get(Ob.Place, j, t), j, k, t, h)

def add.new.if(m: Maybe<&2, Ob.Place>, +k: Fun.Name(), +t: Tab(), e: {Nm.Trie.get(Ob.Place, k, t) == m : Maybe<&2, Ob.Place>}) -> Boo.True(Tab.has(Added.t(Ob.Table.add.if(m, Nm.Name.hash(k), k, t)), k)):
  match m:
    case Some{+p}:
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, t), Some{p}, e) : Boo.True(Maybe.is_some(&2, Ob.Place, _))
      {==}
    case None{}:
      +q = Ob.Table.free(t, Nm.Name.hash(k))
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, Nm.Trie.set(Ob.Place, k, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, k, Some{q}, t)) : Boo.True(Maybe.is_some(&2, Ob.Place, _))
      {==}

def add.new(+k: Fun.Name(), +t: Tab()) -> Boo.True(Tab.has(Added.t(Ob.Table.add(k, t)), k)):
  %Np.get.find(Ob.Place, k, t) : Boo.True(Tab.has(Added.t(Ob.Table.add.if(_, Nm.Name.hash(k), k, t)), k))
  add.new.if(Nm.Trie.get(Ob.Place, k, t), k, t, {==})

# Parts
# -----

# the tables of o have the def k, for its side s
def Out.has(o: Ob.Out, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  Tables.has(Ot.tabs(o), s, k)

def label.of(a: Ob.Added, +cs: Tab(), +vs: Tab(), +ts: Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, s: Nt.Side, +k: Fun.Name(), h: Boo.True(Tables.has(Ob.Tables{Added.t(a), cs, vs, ts}, s, k))) ->
  Boo.True(Out.has(Ob.Out.part(Ob.Added.named(a, ls2 => Ob.Tables{ls2, cs, vs, ts}, f), n, w, ps, z), s, k)):
  match a s:
    case Ob.Added{_, _} Nt.Side.call{}:
      h
    case Ob.Added{_, _} Nt.Side.value{}:
      h
    case Ob.Added{_, _} Nt.Side.tree{}:
      h

def labels.any(-a: Tab(), -b: Tab(), +cs: Tab(), +vs: Tab(), +ts: Tab(), s: Nt.Side, +k: Fun.Name(), h: Boo.True(Tables.has(Ob.Tables{a, cs, vs, ts}, s, k))) -> Boo.True(Tables.has(Ob.Tables{b, cs, vs, ts}, s, k)):
  match s:
    case Nt.Side.call{}:
      h
    case Nt.Side.value{}:
      h
    case Nt.Side.tree{}:
      h

# a part that names a label
def label.keep(o: Ob.Out, +j: Fun.Name(), -f: Ob.Place -> Ob.Part, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Out.has(o, s, k))) -> Boo.True(Out.has(Ob.Out.label(j, f, o), s, k)):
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

def def.of(t: Nt.Side, s: Nt.Side, a: Ob.Added, +ls: Tab(), +cs: Tab(), +vs: Tab(), +ts: Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, +k: Fun.Name(), h: Boo.True(Tables.has(Side.set(t, Added.t(a), Ob.Tables{ls, cs, vs, ts}), s, k))) ->
  Boo.True(Out.has(Ob.Out.part(Side.named(t, a, Ob.Tables{ls, cs, vs, ts}, f), n, w, ps, z), s, k)):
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
def def.keep(t: Nt.Side, s: Nt.Side, o: Ob.Out, +j: Fun.Name(), -f: Ob.Place -> Ob.Part, +k: Fun.Name(), h: Boo.True(Out.has(o, s, k))) -> Boo.True(Out.has(Ob.Out.def(t, j, f, o), s, k)):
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

def def.new(s: Nt.Side, o: Ob.Out, -f: Ob.Place -> Ob.Part, +k: Fun.Name()) -> Boo.True(Out.has(Ob.Out.def(s, k, f, o), s, k)):
  match s o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.call{}, Nt.Side.call{}, Ob.Table.add(k, cs), ls, cs, vs, ts, f, n, w, ps, z, k, add.new(k, cs))
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.value{}, Nt.Side.value{}, Ob.Table.add(k, vs), ls, cs, vs, ts, f, n, w, ps, z, k, add.new(k, vs))
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.of(Nt.Side.tree{}, Nt.Side.tree{}, Ob.Table.add(k, ts), ls, cs, vs, ts, f, n, w, ps, z, k, add.new(k, ts))

# Bytes
# -----
#
# Bytes and numbers change no table.

def byte.tabs(+b: U32, o: Ob.Out) -> {Ot.tabs(Ob.Out.byte(b, o)) == Ot.tabs(o) : Ob.Tables}:
  match o:
    case Ob.Out{0n, _, _, _, _}:
      {==}
    case Ob.Out{1n, _, _, _, _}:
      {==}
    case Ob.Out{2n, _, _, _, _}:
      {==}
    case Ob.Out{3n+_, _, _, _, _}:
      {==}

def leb.tabs(last: Bool, +x: U32, more: Ob.Out -> Ob.Out, +o: Ob.Out, f: @+u: Ob.Out -> {Ot.tabs(more(u)) == Ot.tabs(u) : Ob.Tables}) -> {Ot.tabs(Ob.Out.leb.if(last, x, more, o)) == Ot.tabs(o) : Ob.Tables}:
  match last:
    case True{}:
      byte.tabs(x, o)
    case False{}:
      %byte.tabs(Lb.Leb.more(x), o) : {Ot.tabs(more(Ob.Out.byte(Lb.Leb.more(x), o))) == _ : Ob.Tables}
      f(Ob.Out.byte(Lb.Leb.more(x), o))

def uleb.go.tabs(n: Nat, +x: U32, +o: Ob.Out) -> {Ot.tabs(Ob.Out.uleb.go(n, x, o)) == Ot.tabs(o) : Ob.Tables}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Ot.uleb.if(p, U32.is_lt(x, 128), x, o) : {Ot.tabs(_) == Ot.tabs(o) : Ob.Tables}
      leb.tabs(U32.is_lt(x, 128), x, u => Ob.Out.uleb.go(p, U32.shrn(x, 7n), u), o, +u => uleb.go.tabs(p, U32.shrn(x, 7n), u))

def sleb.go.tabs(n: Nat, +hi: U32, +lo: U32, +o: Ob.Out) -> {Ot.tabs(Ob.Out.sleb.go(n, hi, lo, o)) == Ot.tabs(o) : Ob.Tables}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Ot.sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, o) : {Ot.tabs(_) == Ot.tabs(o) : Ob.Tables}
      leb.tabs(Bool.and(U32.is_zero(hi), U32.is_lt(lo, 64)), lo, u => Ob.Out.sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), u), o, +u => sleb.go.tabs(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), u))

def high.tabs(+hi: U32, +o: Ob.Out) -> {Ot.tabs(Ob.Out.high(hi, o)) == Ot.tabs(o) : Ob.Tables}:
  %byte.tabs(128, o) : {Ot.tabs(Ob.Out.high(hi, o)) == _ : Ob.Tables}
  sleb.go.tabs(5n, 0, U32.shrn(hi, 3n), Ob.Out.byte(128, o))

def tabs.has(-t: Ob.Tables, -u: Ob.Tables, +s: Nt.Side, +k: Fun.Name(), e: {u == t : Ob.Tables}, h: Boo.True(Tables.has(t, s, k))) -> Boo.True(Tables.has(u, s, k)):
  %Equal.sym(Ob.Tables, u, t, e) : Boo.True(Tables.has(_, s, k))
  h

# Codes
# -----

# a token keeps what is there
def tok.keep(t: To.Tok, +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Out.has(o, s, k))) -> Boo.True(Out.has(To.Tok.out(t, o), s, k)):
  match t:
    case To.Tok.byte{+b}:
      tabs.has(Ot.tabs(o), Ot.tabs(Ob.Out.byte(b, o)), s, k, byte.tabs(b, o), h)
    case To.Tok.uleb{+x}:
      tabs.has(Ot.tabs(o), Ot.tabs(Ob.Out.uleb(x, o)), s, k, uleb.go.tabs(5n, x, o), h)
    case To.Tok.sleb{+hi, +lo}:
      tabs.has(Ot.tabs(o), Ot.tabs(Ob.Out.sleb(hi, lo, o)), s, k, sleb.go.tabs(10n, hi, lo, o), h)
    case To.Tok.high{+hi}:
      tabs.has(Ot.tabs(o), Ot.tabs(Ob.Out.high(hi, o)), s, k, high.tabs(hi, o), h)
    case To.Tok.fn{+t0, +j, +u}:
      def.keep(t0, s, o, j, p => Ob.Part.fn{t0, p, u}, k, h)
    case To.Tok.kind{+j}:
      label.keep(o, j, p => Ob.Part.kind{p}, s, k, h)
    case To.Tok.fn_low{+t0, +j, +u}:
      def.keep(t0, s, o, j, p => Ob.Part.fn_low{t0, p, u}, k, h)
    case To.Tok.kind_low{+j}:
      label.keep(o, j, p => Ob.Part.kind_low{p}, s, k, h)
    case To.Tok.ctor{+j, +flags, +lo}:
      label.keep(o, j, p => Ob.Part.ctor{p, flags, lo}, s, k, h)

def side.of(h: Nt.Home) -> Nt.Side:
  match h:
    case Nt.Home.def{s, _}:
      s
    case Nt.Home.rt{}:
      Nt.Side.call{}

def name.of(h: Nt.Home) -> Fun.Name():
  match h:
    case Nt.Home.def{_, k}:
      k
    case Nt.Home.rt{}:
      Nil{}

def fn.same(+t: Nt.Side, +j: Fun.Name(), -f: Ob.Place -> Ob.Part, +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), e: {Nt.Home.def{t, j} == Nt.Home.def{s, k} : Nt.Home}) -> Boo.True(Out.has(Ob.Out.def(t, j, f, o), s, k)):
  %e : Boo.True(Out.has(Ob.Out.def(t, j, f, o), side.of(_), name.of(_)))
  def.new(t, o, f, j)

# a part that names the def {t, j}, when this is the home def{s, k}
def fn.new(+t: Nt.Side, +j: Fun.Name(), -f: Ob.Place -> Ob.Part, +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), e: Boo.True(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}))) -> Boo.True(Out.has(Ob.Out.def(t, j, f, o), s, k)):
  fn.same(t, j, f, o, s, k, H.home.eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}, e))

def toks.out(ts: List<&2, To.Tok>, +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(Toks.has(ts, s, k), Out.has(o, s, k)))) -> Boo.True(Out.has(To.Toks.out(ts, o), s, k)):
  match ts:
    case Nil{}:
      h
    case Con{To.Tok.byte{+b}, +rest}:
      toks.out(rest, To.Tok.out(To.Tok.byte{b}, o), s, k, Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(To.Tok.out(To.Tok.byte{b}, o), s, k), h, q => q, q => tok.keep(To.Tok.byte{b}, o, s, k, q)))
    case Con{To.Tok.uleb{+x}, +rest}:
      toks.out(rest, To.Tok.out(To.Tok.uleb{x}, o), s, k, Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(To.Tok.out(To.Tok.uleb{x}, o), s, k), h, q => q, q => tok.keep(To.Tok.uleb{x}, o, s, k, q)))
    case Con{To.Tok.sleb{+hi, +lo}, +rest}:
      toks.out(rest, To.Tok.out(To.Tok.sleb{hi, lo}, o), s, k, Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(To.Tok.out(To.Tok.sleb{hi, lo}, o), s, k), h, q => q, q => tok.keep(To.Tok.sleb{hi, lo}, o, s, k, q)))
    case Con{To.Tok.high{+hi}, +rest}:
      toks.out(rest, To.Tok.out(To.Tok.high{hi}, o), s, k, Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(To.Tok.out(To.Tok.high{hi}, o), s, k), h, q => q, q => tok.keep(To.Tok.high{hi}, o, s, k, q)))
    case Con{To.Tok.kind{+j}, +rest}:
      toks.out(rest, To.Tok.out(To.Tok.kind{j}, o), s, k, Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(To.Tok.out(To.Tok.kind{j}, o), s, k), h, q => q, q => tok.keep(To.Tok.kind{j}, o, s, k, q)))
    case Con{To.Tok.kind_low{+j}, +rest}:
      toks.out(rest, To.Tok.out(To.Tok.kind_low{j}, o), s, k, Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(To.Tok.out(To.Tok.kind_low{j}, o), s, k), h, q => q, q => tok.keep(To.Tok.kind_low{j}, o, s, k, q)))
    case Con{To.Tok.ctor{+j, +flags, +lo}, +rest}:
      toks.out(rest, To.Tok.out(To.Tok.ctor{j, flags, lo}, o), s, k, Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(To.Tok.out(To.Tok.ctor{j, flags, lo}, o), s, k), h, q => q, q => tok.keep(To.Tok.ctor{j, flags, lo}, o, s, k, q)))
    case Con{To.Tok.fn{+t, +j, +u}, +rest}:
      toks.out(rest, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, o), s, k, Boo.or.case(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Bool.or(Toks.has(rest, s, k), Out.has(o, s, k)), Boo.True(Bool.or(Toks.has(rest, s, k), Out.has(Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, o), s, k))), or.assoc(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Toks.has(rest, s, k), Out.has(o, s, k), h),
        q => Boo.or.r(Toks.has(rest, s, k), Out.has(Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, o), s, k), fn.new(t, j, p => Ob.Part.fn{t, p, u}, o, s, k, q)),
        q => Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, o), s, k), q, z => z, z => def.keep(t, s, o, j, p => Ob.Part.fn{t, p, u}, k, z))))
    case Con{To.Tok.fn_low{+t, +j, +u}, +rest}:
      toks.out(rest, Ob.Out.def(t, j, p => Ob.Part.fn_low{t, p, u}, o), s, k, Boo.or.case(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Bool.or(Toks.has(rest, s, k), Out.has(o, s, k)), Boo.True(Bool.or(Toks.has(rest, s, k), Out.has(Ob.Out.def(t, j, p => Ob.Part.fn_low{t, p, u}, o), s, k))), or.assoc(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Toks.has(rest, s, k), Out.has(o, s, k), h),
        q => Boo.or.r(Toks.has(rest, s, k), Out.has(Ob.Out.def(t, j, p => Ob.Part.fn_low{t, p, u}, o), s, k), fn.new(t, j, p => Ob.Part.fn_low{t, p, u}, o, s, k, q)),
        q => Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(Ob.Out.def(t, j, p => Ob.Part.fn_low{t, p, u}, o), s, k), q, z => z, z => def.keep(t, s, o, j, p => Ob.Part.fn_low{t, p, u}, k, z))))

# the tables have what a code names, and what they had
def code.out(+xs: List<&2, Em.Instr>, +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(N.Code.has(xs, s, k), Out.has(o, s, k)))) -> Boo.True(Out.has(Ob.Out.code(xs, o), s, k)):
  %To.out(xs, Nil{}, o) : Boo.True(Out.has(_, s, k))
  toks.out(To.toks(xs, Nil{}), o, s, k, Boo.or.map(N.Code.has(xs, s, k), Out.has(o, s, k), Toks.has(To.toks(xs, Nil{}), s, k), Out.has(o, s, k), h, q => toks.has(xs, Nil{}, s, k, Boo.or.l(N.Code.has(xs, s, k), False{}, q)), q => q))

# Objects
# -------

def Obj.tabs(o: Ob.Obj) -> Ob.Tables:
  match o:
    case Ob.Obj{_, _, _, t}:
      t

def Obj.has(o: Ob.Obj, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  Tables.has(Obj.tabs(o), s, k)

def with.has(o: Ob.Out, -t: U32, -n: Nat, -size: Nat, -bs: List<&2, Ob.Body>, -s: Nt.Side, -k: Fun.Name(), h: Boo.True(Out.has(o, s, k))) -> Boo.True(Obj.has(Ob.Obj.with(o, t, n, size, bs), s, k)):
  match o:
    case Ob.Out{_, _, _, _, _}:
      h

def locals.keep(ls: Maybe<&2, U32>, +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Out.has(o, s, k))) -> Boo.True(Out.has(Ob.Out.locals(ls, o), s, k)):
  match ls:
    case None{}:
      tok.keep(To.Tok.byte{0}, o, s, k, h)
    case Some{+n}:
      tok.keep(To.Tok.byte{126}, Ob.Out.uleb(n, Ob.Out.byte(1, o)), s, k, tok.keep(To.Tok.uleb{n}, Ob.Out.byte(1, o), s, k, tok.keep(To.Tok.byte{1}, o, s, k, h)))

# an object with a function more
def add.has(b: Em.Body, o: Ob.Obj, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(N.Code.has(I.Body.xs(b), s, k), Obj.has(o, s, k)))) -> Boo.True(Obj.has(Ob.Obj.add(b, o), s, k)):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +size, +bs, +tb}:
      +o0 = {Ob.Out{0n, 0, Nil{}, 0n, tb} : Ob.Out}
      +o1 = Ob.Out.locals(ls, o0)
      with.has(Ob.Out.byte(11, Ob.Out.code(xs, o1)), t, n, size, bs, s, k, tok.keep(To.Tok.byte{11}, Ob.Out.code(xs, o1), s, k,
        code.out(xs, o1, s, k, Boo.or.map(N.Code.has(xs, s, k), Tables.has(tb, s, k), N.Code.has(xs, s, k), Out.has(o1, s, k), h, q => q, q => locals.keep(ls, o0, s, k, q)))))

# f is written first, then rest
def funs.step(+f: Nt.Fun, +rest: List<&2, Nt.Fun>, +o: Ob.Obj, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(Bool.or(Fun.Fun.has(f, s, k), Fun.Funs.has(rest, s, k)), Obj.has(o, s, k))), no: {Fun.Fun.is(f, s, k) == False{} : Bool}) -> Boo.True(Bool.or(Fun.Funs.has(rest, s, k), Obj.has(Ob.Obj.add(Em.Fun.put(f), o), s, k))):
  +new = Obj.has(Ob.Obj.add(Em.Fun.put(f), o), s, k)
  +xs = N.Code.has(I.Body.xs(Em.Fun.put(f)), s, k)
  Boo.or.case(Fun.Fun.has(f, s, k), Bool.or(Fun.Funs.has(rest, s, k), Obj.has(o, s, k)), Boo.True(Bool.or(Fun.Funs.has(rest, s, k), new)), or.assoc(Fun.Fun.has(f, s, k), Fun.Funs.has(rest, s, k), Obj.has(o, s, k), h),
    q => Boo.or.r(Fun.Funs.has(rest, s, k), new, add.has(Em.Fun.put(f), o, s, k, Boo.or.l(xs, Obj.has(o, s, k), I.fun.has(f, s, k, no, q)))),
    q => Boo.or.map(Fun.Funs.has(rest, s, k), Obj.has(o, s, k), Fun.Funs.has(rest, s, k), new, q, z => z, z => add.has(Em.Fun.put(f), o, s, k, Boo.or.r(xs, Obj.has(o, s, k), z))))

# FACT: an object names what its functions name, but for themselves, and what it named before
def funs.has(fs: List<&2, Nt.Fun>, +o: Ob.Obj, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(Fun.Funs.has(fs, s, k), Obj.has(o, s, k))), no: Fun.Funs.apart(fs, s, k)) -> Boo.True(Obj.has(Ob.Obj.funs(fs, o), s, k)):
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      (n, no2) = no
      funs.has(rest, Ob.Obj.add(Em.Fun.put(f), o), s, k, funs.step(f, rest, o, s, k, h, n), no2)

# what an object names stays when a function comes to it
def add.keeps(+b: Em.Body, +o: Ob.Obj, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Obj.has(o, s, k))) -> Boo.True(Obj.has(Ob.Obj.add(b, o), s, k)):
  add.has(b, o, s, k, Boo.or.r(N.Code.has(I.Body.xs(b), s, k), Obj.has(o, s, k), h))

def with.start(+rt: Ob.Obj, +fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Funs.has(fs, s, k)), no: Fun.Funs.apart(fs, s, k)) -> Boo.True(Obj.has(Lk.Runtime.with(rt, fs), s, k)):
  +o0 = Ob.Obj.funs(fs, rt)
  +o1 = Ob.Obj.add(Md.Export.alloc(), o0)
  +o2 = Ob.Obj.add(Md.Export.run(), o1)
  +o3 = Ob.Obj.add(Md.Export.save(), o2)
  add.keeps(Md.Export.load(), o3, s, k, add.keeps(Md.Export.save(), o2, s, k, add.keeps(Md.Export.run(), o1, s, k, add.keeps(Md.Export.alloc(), o0, s, k, funs.has(fs, rt, s, k, Boo.or.l(Fun.Funs.has(fs, s, k), Obj.has(rt, s, k), h), no)))))

# Homes
# -----

# what is in r stays
def homes.keep(+s: Nt.Side, t: Tab(), +r: List<&2, Nt.Home>, +g: Nt.Home, h: Boo.True(Bp.Homes.has(r, g))) -> Boo.True(Bp.Homes.has(Ob.Table.homes(s, t, r), g)):
  match t:
    case Nm.Trie.empty{}:
      h
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      Boo.or.r(Nt.Home.is_eq(Nt.Home.def{s, j}, g), Bp.Homes.has(Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), g), homes.keep(s, lo, Ob.Table.homes(s, hi, r), g, homes.keep(s, hi, r, g, h)))

def same.home(+s: Nt.Side, +j: Fun.Name(), +k: Fun.Name(), e: {Sd.Name.is_eq(j, k) == True{} : Bool}) -> Boo.True(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k})):
  %Np.name.eq(j, k, e) : Boo.True(Nt.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, _}))
  H.home.refl(Nt.Home.def{s, j})

# a name with a place is there, wherever its node is
def homes.find(+s: Nt.Side, t: Tab(), +r: List<&2, Nt.Home>, +b: U32, +h: U32, +k: Fun.Name(), e: Boo.True(Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, t, b, h, k)))) -> Boo.True(Bp.Homes.has(Ob.Table.homes(s, t, r), Nt.Home.def{s, k})):
  match t:
    case Nm.Trie.empty{}:
      K.ff(Boo.True(Bp.Homes.has(r, Nt.Home.def{s, k})), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      +g = {Nt.Home.def{s, k} : Nt.Home}
      +hr = Ob.Table.homes(s, hi, r)
      +x = Nt.Home.is_eq(Nt.Home.def{s, j}, g)
      E.find.if(Ob.Place, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(Ob.Place, lo, U32.shr(b), h, k), Nm.Trie.find(Ob.Place, hi, U32.shr(b), h, k), Boo.True(Bp.Homes.has(Ob.Table.homes(s, Nm.Trie.node{i, j, v, lo, hi}, r), g)), e,
        a => Boo.or.l(x, Bp.Homes.has(Ob.Table.homes(s, lo, hr), g), same.home(s, j, k, Np.same.t(U32.is_eq(i, h), j, k, a))),
        a => Boo.or.r(x, Bp.Homes.has(Ob.Table.homes(s, lo, hr), g), homes.find(s, lo, hr, U32.shr(b), h, k, a)),
        a => Boo.or.r(x, Bp.Homes.has(Ob.Table.homes(s, lo, hr), g), homes.keep(s, lo, hr, g, homes.find(s, hi, r, U32.shr(b), h, k, a))))

def homes.get(+s: Nt.Side, +t: Tab(), +r: List<&2, Nt.Home>, +k: Fun.Name(), e: Boo.True(Tab.has(t, k))) -> Boo.True(Bp.Homes.has(Ob.Table.homes(s, t, r), Nt.Home.def{s, k})):
  homes.find(s, t, r, Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Ob.Place, m => Boo.True(Maybe.is_some(&2, Ob.Place, m)), k, t, e))

# FACT: the homes of an object are the ones that its tables have
def obj.homes(o: Ob.Obj, s: Nt.Side, +k: Fun.Name(), h: Boo.True(Obj.has(o, s, k))) -> Boo.True(Bp.Homes.has(Ob.Obj.homes(o, Nil{}), Nt.Home.def{s, k})):
  match o s:
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.call{}:
      homes.get(Nt.Side.call{}, cs, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), k, h)
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.value{}:
      homes.keep(Nt.Side.call{}, cs, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), Nt.Home.def{Nt.Side.value{}, k}, homes.get(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}), k, h))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Side.tree{}:
      homes.keep(Nt.Side.call{}, cs, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), Nt.Home.def{Nt.Side.tree{}, k}, homes.keep(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}), Nt.Home.def{Nt.Side.tree{}, k}, homes.get(Nt.Side.tree{}, ts, Nil{}, k, h)))
