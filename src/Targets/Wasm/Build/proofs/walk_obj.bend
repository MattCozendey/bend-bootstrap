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
    case Em.Mask.none{}: h
    case Em.Mask.aligned{}: h
    case Em.Mask.high{}: h
    case Em.Mask.no_data{}: h
    case Em.Mask.no_u{}: h

def flo.has(js: List<&2, Fo.Is>, -t: U32, -ts: Toks(), -s: Nt.Side, -k: Fun.Name(), h: Boo.True(Toks.has(ts, s, k))) -> Boo.True(Toks.has(To.toks.flo(js, t, ts), s, k)):
  match js:
    case Nil{}: h
    case Con{Fo.Is.op{_}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.wrap{}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.from{}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.bits{}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.wide{}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.and{}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.less{}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.pick{}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.set{}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.tee{}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.get{}, rest}: flo.has(rest, t, ts, s, k, h)
    case Con{Fo.Is.num{_, _}, rest}: flo.has(rest, t, ts, s, k, h)

def fn.has(f: Nt.Fn, +ts: Toks(), +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(Fun.Fn.is(f, s, k), Toks.has(ts, s, k)))) -> Boo.True(Toks.has(To.toks.fn(f, ts), s, k)):
  match f:
    case Nt.Fn.def{_, _, _}: h
    case Nt.Fn.rt{_}: h

def or.lift(+a: Bool, +b: Bool, -c: Bool, -d: Bool, h: Boo.True(Bool.or(Bool.or(a, b), c)), f: Boo.True(Bool.or(b, c)) -> Boo.True(d)) -> Boo.True(Bool.or(a, d)):
  Boo.or.map(a, Bool.or(b, c), a, d, or.assoc(a, b, c, h), q => q, f)

# the tokens of a code name what the code names
def toks.has(xs: List<&2, Em.Instr>, +ts: Toks(), +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(N.Code.has(xs, s, k), Toks.has(ts, s, k)))) -> Boo.True(Toks.has(To.toks(xs, ts), s, k)):
  match xs:
    case Nil{}: h
    case Con{Em.Instr.op{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.i64{_, _}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.ctor{_, _, _}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.kind{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.lab{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.i32{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.get{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.set{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.tee{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.reg{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.reg_set{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.load{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.store{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.load8{}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.store8{}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.grow{}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.call{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.br{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.goto{_}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.mask{+m}, +rest}: mask.has(m, To.toks(rest, ts), s, k, toks.has(rest, ts, s, k, h))
    case Con{Em.Instr.ref{_, +t, +j, _}, +rest}:
      or.lift(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), N.Code.has(rest, s, k), Toks.has(ts, s, k), Toks.has(To.toks(rest, ts), s, k), h, q => toks.has(rest, ts, s, k, q))
    case Con{Em.Instr.jump{+f}, +rest}:
      fn.has(f, To.toks(rest, ts), s, k, or.lift(Fun.Fn.is(f, s, k), N.Code.has(rest, s, k), Toks.has(ts, s, k), Toks.has(To.toks(rest, ts), s, k), h, q => toks.has(rest, ts, s, k, q)))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      toks.has(a, To.B(5, To.toks(b, To.B(11, To.toks(rest, ts)))), s, k,
        or.lift(N.Code.has(a, s, k), Bool.or(N.Code.has(b, s, k), N.Code.has(rest, s, k)), Toks.has(ts, s, k), Toks.has(To.toks(b, To.B(11, To.toks(rest, ts))), s, k), h,
          q => toks.has(b, To.B(11, To.toks(rest, ts)), s, k, or.lift(N.Code.has(b, s, k), N.Code.has(rest, s, k), Toks.has(ts, s, k), Toks.has(To.toks(rest, ts), s, k), q, z => toks.has(rest, ts, s, k, z)))))
    case Con{Em.Instr.loop{+a}, +rest}:
      toks.has(a, To.B(11, To.toks(rest, ts)), s, k, or.lift(N.Code.has(a, s, k), N.Code.has(rest, s, k), Toks.has(ts, s, k), Toks.has(To.toks(rest, ts), s, k), h, q => toks.has(rest, ts, s, k, q)))
    case Con{Em.Instr.when{+a}, +rest}:
      toks.has(a, To.B(11, To.toks(rest, ts)), s, k, Boo.or.r(N.Code.has(a, s, k), Toks.has(To.toks(rest, ts), s, k), toks.has(rest, ts, s, k, h)))
    case Con{Em.Instr.flat_load{}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.flat_store{}, +rest}: toks.has(rest, ts, s, k, h)
    case Con{Em.Instr.flo{+o, +t}, +rest}: flo.has(Fo.Flo.code(o), t, To.toks(rest, ts), s, k, toks.has(rest, ts, s, k, h))
    case Con{Em.Instr.flat_grow{}, +rest}: toks.has(rest, ts, s, k, h)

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

def Side.tab(t: Nt.Side, tb: Ob.Tables) -> Tab():
  match t tb:
    case Nt.Side.call{} Ob.Tables{_, cs, _, _}: cs
    case Nt.Side.value{} Ob.Tables{_, _, vs, _}: vs
    case Nt.Side.tree{} Ob.Tables{_, _, _, ts}: ts

def Side.set(t: Nt.Side, a: Tab(), tb: Ob.Tables) -> Ob.Tables:
  match t tb:
    case Nt.Side.call{} Ob.Tables{ls, _, vs, ts}: Ob.Tables{ls, a, vs, ts}
    case Nt.Side.value{} Ob.Tables{ls, cs, _, ts}: Ob.Tables{ls, cs, a, ts}
    case Nt.Side.tree{} Ob.Tables{ls, cs, vs, _}: Ob.Tables{ls, cs, vs, a}

# what Ob.Tables.def does with a, the table of the side t with one name more
def Side.named(t: Nt.Side, a: Ob.Added, tb: Ob.Tables, f: Ob.Place -> Ob.Part) -> Ob.Named:
  match t tb:
    case Nt.Side.call{} Ob.Tables{ls, _, vs, ts}: Ob.Added.named(a, cs2 => Ob.Tables{ls, cs2, vs, ts}, f)
    case Nt.Side.value{} Ob.Tables{ls, cs, _, ts}: Ob.Added.named(a, vs2 => Ob.Tables{ls, cs, vs2, ts}, f)
    case Nt.Side.tree{} Ob.Tables{ls, cs, vs, _}: Ob.Added.named(a, ts2 => Ob.Tables{ls, cs, vs, ts2}, f)

# Bytes
# -----
#
# Bytes and numbers change no table.

def byte.tabs(+b: U32, o: Ob.Out) -> {Ot.tabs(Ob.Out.byte(b, o)) == Ot.tabs(o) : Ob.Tables}:
  match o:
    case Ob.Out{0n, _, _, _, _}: {==}
    case Ob.Out{1n, _, _, _, _}: {==}
    case Ob.Out{2n, _, _, _, _}: {==}
    case Ob.Out{3n+_, _, _, _, _}: {==}

def leb.tabs(last: Bool, +x: U32, more: Ob.Out -> Ob.Out, +o: Ob.Out, f: @+u: Ob.Out -> {Ot.tabs(more(u)) == Ot.tabs(u) : Ob.Tables}) -> {Ot.tabs(Ob.Out.leb.if(last, x, more, o)) == Ot.tabs(o) : Ob.Tables}:
  match last:
    case True{}: byte.tabs(x, o)
    case False{}:
      %byte.tabs(Lb.Leb.more(x), o) : {Ot.tabs(more(Ob.Out.byte(Lb.Leb.more(x), o))) == _ : Ob.Tables}
      f(Ob.Out.byte(Lb.Leb.more(x), o))

def uleb.go.tabs(n: Nat, +x: U32, +o: Ob.Out) -> {Ot.tabs(Ob.Out.uleb.go(n, x, o)) == Ot.tabs(o) : Ob.Tables}:
  match n:
    case 0n: {==}
    case 1n+(+p):
      %Ot.uleb.if(p, U32.is_lt(x, 128), x, o) : {Ot.tabs(_) == Ot.tabs(o) : Ob.Tables}
      leb.tabs(U32.is_lt(x, 128), x, u => Ob.Out.uleb.go(p, U32.shrn(x, 7n), u), o, +u => uleb.go.tabs(p, U32.shrn(x, 7n), u))

def sleb.go.tabs(n: Nat, +hi: U32, +lo: U32, +o: Ob.Out) -> {Ot.tabs(Ob.Out.sleb.go(n, hi, lo, o)) == Ot.tabs(o) : Ob.Tables}:
  match n:
    case 0n: {==}
    case 1n+(+p):
      %Ot.sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, o) : {Ot.tabs(_) == Ot.tabs(o) : Ob.Tables}
      leb.tabs(Bool.and(U32.is_zero(hi), U32.is_lt(lo, 64)), lo, u => Ob.Out.sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), u), o, +u => sleb.go.tabs(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), u))

def high.tabs(+hi: U32, +o: Ob.Out) -> {Ot.tabs(Ob.Out.high(hi, o)) == Ot.tabs(o) : Ob.Tables}:
  %byte.tabs(128, o) : {Ot.tabs(Ob.Out.high(hi, o)) == _ : Ob.Tables}
  sleb.go.tabs(5n, 0, U32.shrn(hi, 3n), Ob.Out.byte(128, o))

def locals.tabs(ls: Maybe<&2, U32>, +o: Ob.Out) -> {Ot.tabs(Ob.Out.locals(ls, o)) == Ot.tabs(o) : Ob.Tables}:
  match ls:
    case None{}: byte.tabs(0, o)
    case Some{+n}:
      %byte.tabs(1, o) : {Ot.tabs(Ob.Out.byte(126, Ob.Out.uleb(n, Ob.Out.byte(1, o)))) == _ : Ob.Tables}
      %uleb.go.tabs(5n, n, Ob.Out.byte(1, o)) : {Ot.tabs(Ob.Out.byte(126, Ob.Out.uleb(n, Ob.Out.byte(1, o)))) == _ : Ob.Tables}
      byte.tabs(126, Ob.Out.uleb(n, Ob.Out.byte(1, o)))

# Table invariants across tokens, codes, bodies, and funs
# -------------------------------------------------------

def Obj.tabs(o: Ob.Obj) -> Ob.Tables:
  match o:
    case Ob.Obj{_, _, _, t}: t

def tabs.eq(-P: Ob.Tables -> Type, -t: Ob.Tables, -u: Ob.Tables, e: {u == t : Ob.Tables}, h: P(t)) -> P(u):
  %Equal.sym(Ob.Tables, u, t, e) : P(_)
  h

def tabs.label.of(-P: Ob.Tables -> Type, a: Ob.Added, +cs: Tab(), +vs: Tab(), +ts: Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, h: P(Ob.Tables{Added.t(a), cs, vs, ts})) ->
  P(Ot.tabs(Ob.Out.part(Ob.Added.named(a, ls2 => Ob.Tables{ls2, cs, vs, ts}, f), n, w, ps, z))):
  match a:
    case Ob.Added{_, _}: h

def tabs.def.of(-P: Ob.Tables -> Type, t: Nt.Side, a: Ob.Added, +ls: Tab(), +cs: Tab(), +vs: Tab(), +ts: Tab(), -f: Ob.Place -> Ob.Part, +n: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, h: P(Side.set(t, Added.t(a), Ob.Tables{ls, cs, vs, ts}))) ->
  P(Ot.tabs(Ob.Out.part(Side.named(t, a, Ob.Tables{ls, cs, vs, ts}, f), n, w, ps, z))):
  match t a:
    case Nt.Side.call{} Ob.Added{_, _}: h
    case Nt.Side.value{} Ob.Added{_, _}: h
    case Nt.Side.tree{} Ob.Added{_, _}: h

def tabs.label(-P: Ob.Tables -> Type, o: Ob.Out, +j: Fun.Name(), -f: Ob.Place -> Ob.Part,
  on_lab: @+ls: Tab() -> @+cs: Tab() -> @+vs: Tab() -> @+ts: Tab() -> @+nm: Fun.Name() -> P(Ob.Tables{ls, cs, vs, ts}) -> P(Ob.Tables{Added.t(Ob.Table.add(nm, ls)), cs, vs, ts}),
  h: P(Ot.tabs(o))) -> P(Ot.tabs(Ob.Out.label(j, f, o))):
  match o:
    case Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      tabs.label.of(P, Ob.Table.add(j, ls), cs, vs, ts, f, n, w, ps, z, on_lab(ls, cs, vs, ts, j, h))

def tabs.def(-P: Ob.Tables -> Type, t: Nt.Side, o: Ob.Out, +j: Fun.Name(), -f: Ob.Place -> Ob.Part,
  on_def: @+t0: Nt.Side -> @+nm: Fun.Name() -> @+tb: Ob.Tables -> P(tb) -> P(Side.set(t0, Added.t(Ob.Table.add(nm, Side.tab(t0, tb))), tb)),
  h: P(Ot.tabs(o))) -> P(Ot.tabs(Ob.Out.def(t, j, f, o))):
  match t o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      tabs.def.of(P, Nt.Side.call{}, Ob.Table.add(j, cs), ls, cs, vs, ts, f, n, w, ps, z, on_def(Nt.Side.call{}, j, Ob.Tables{ls, cs, vs, ts}, h))
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      tabs.def.of(P, Nt.Side.value{}, Ob.Table.add(j, vs), ls, cs, vs, ts, f, n, w, ps, z, on_def(Nt.Side.value{}, j, Ob.Tables{ls, cs, vs, ts}, h))
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      tabs.def.of(P, Nt.Side.tree{}, Ob.Table.add(j, ts), ls, cs, vs, ts, f, n, w, ps, z, on_def(Nt.Side.tree{}, j, Ob.Tables{ls, cs, vs, ts}, h))

def tabs.tok(-P: Ob.Tables -> Type, t: To.Tok, +o: Ob.Out,
  on_lab: @+ls: Tab() -> @+cs: Tab() -> @+vs: Tab() -> @+ts: Tab() -> @+nm: Fun.Name() -> P(Ob.Tables{ls, cs, vs, ts}) -> P(Ob.Tables{Added.t(Ob.Table.add(nm, ls)), cs, vs, ts}),
  on_def: @+t0: Nt.Side -> @+nm: Fun.Name() -> @+tb: Ob.Tables -> P(tb) -> P(Side.set(t0, Added.t(Ob.Table.add(nm, Side.tab(t0, tb))), tb)),
  h: P(Ot.tabs(o))) -> P(Ot.tabs(To.Tok.out(t, o))):
  match t:
    case To.Tok.byte{+b}: tabs.eq(P, Ot.tabs(o), Ot.tabs(Ob.Out.byte(b, o)), byte.tabs(b, o), h)
    case To.Tok.uleb{+x}: tabs.eq(P, Ot.tabs(o), Ot.tabs(Ob.Out.uleb(x, o)), uleb.go.tabs(5n, x, o), h)
    case To.Tok.sleb{+hi, +lo}: tabs.eq(P, Ot.tabs(o), Ot.tabs(Ob.Out.sleb(hi, lo, o)), sleb.go.tabs(10n, hi, lo, o), h)
    case To.Tok.high{+hi}: tabs.eq(P, Ot.tabs(o), Ot.tabs(Ob.Out.high(hi, o)), high.tabs(hi, o), h)
    case To.Tok.fn{+t0, +j, +u}: tabs.def(P, t0, o, j, p => Ob.Part.fn{t0, p, u}, on_def, h)
    case To.Tok.kind{+j}: tabs.label(P, o, j, p => Ob.Part.kind{p}, on_lab, h)
    case To.Tok.fn_low{+t0, +j, +u}: tabs.def(P, t0, o, j, p => Ob.Part.fn_low{t0, p, u}, on_def, h)
    case To.Tok.kind_low{+j}: tabs.label(P, o, j, p => Ob.Part.kind_low{p}, on_lab, h)
    case To.Tok.ctor{+j, +flags, +lo}: tabs.label(P, o, j, p => Ob.Part.ctor{p, flags, lo}, on_lab, h)

def tabs.toks(~P: Ob.Tables -> Type,
  ~on_lab: @+ls: Tab() -> @+cs: Tab() -> @+vs: Tab() -> @+ts0: Tab() -> @+nm: Fun.Name() -> P(Ob.Tables{ls, cs, vs, ts0}) -> P(Ob.Tables{Added.t(Ob.Table.add(nm, ls)), cs, vs, ts0}),
  ~on_def: @+t0: Nt.Side -> @+nm: Fun.Name() -> @+tb: Ob.Tables -> P(tb) -> P(Side.set(t0, Added.t(Ob.Table.add(nm, Side.tab(t0, tb))), tb)),
  ts: List<&2, To.Tok>, +o: Ob.Out, h: P(Ot.tabs(o))) -> P(Ot.tabs(To.Toks.out(ts, o))):
  match ts:
    case Nil{}: h
    case Con{+t, +rest}: tabs.toks(~P, ~on_lab, ~on_def, rest, To.Tok.out(t, o), tabs.tok(P, t, o, on_lab, on_def, h))

def tabs.code(~P: Ob.Tables -> Type,
  ~on_lab: @+ls: Tab() -> @+cs: Tab() -> @+vs: Tab() -> @+ts0: Tab() -> @+nm: Fun.Name() -> P(Ob.Tables{ls, cs, vs, ts0}) -> P(Ob.Tables{Added.t(Ob.Table.add(nm, ls)), cs, vs, ts0}),
  ~on_def: @+t0: Nt.Side -> @+nm: Fun.Name() -> @+tb: Ob.Tables -> P(tb) -> P(Side.set(t0, Added.t(Ob.Table.add(nm, Side.tab(t0, tb))), tb)),
  +xs: List<&2, Em.Instr>, +o: Ob.Out, h: P(Ot.tabs(o))) -> P(Ot.tabs(Ob.Out.code(xs, o))):
  %To.out(xs, Nil{}, o) : P(Ot.tabs(_))
  tabs.toks(~P, ~on_lab, ~on_def, To.toks(xs, Nil{}), o, h)

def tabs.with(-P: Ob.Tables -> Type, o: Ob.Out, -t: U32, -n: Nat, -size: Nat, -bs: List<&2, Ob.Body>, h: P(Ot.tabs(o))) -> P(Obj.tabs(Ob.Obj.with(o, t, n, size, bs))):
  match o:
    case Ob.Out{_, _, _, _, _}: h

def tabs.body(~P: Ob.Tables -> Type,
  ~on_lab: @+ls: Tab() -> @+cs: Tab() -> @+vs: Tab() -> @+ts0: Tab() -> @+nm: Fun.Name() -> P(Ob.Tables{ls, cs, vs, ts0}) -> P(Ob.Tables{Added.t(Ob.Table.add(nm, ls)), cs, vs, ts0}),
  ~on_def: @+t0: Nt.Side -> @+nm: Fun.Name() -> @+tb: Ob.Tables -> P(tb) -> P(Side.set(t0, Added.t(Ob.Table.add(nm, Side.tab(t0, tb))), tb)),
  b: Em.Body, o: Ob.Obj, h: P(Obj.tabs(o))) -> P(Obj.tabs(Ob.Obj.add(b, o))):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +size, +bs, +tb}:
      +o0 = {Ob.Out{0n, 0, Nil{}, 0n, tb} : Ob.Out}
      +o1 = Ob.Out.locals(ls, o0)
      tabs.with(P, Ob.Out.byte(11, Ob.Out.code(xs, o1)), t, n, size, bs,
        tabs.eq(P, Ot.tabs(Ob.Out.code(xs, o1)), Ot.tabs(Ob.Out.byte(11, Ob.Out.code(xs, o1))), byte.tabs(11, Ob.Out.code(xs, o1)),
          tabs.code(~P, ~on_lab, ~on_def, xs, o1, tabs.eq(P, tb, Ot.tabs(o1), locals.tabs(ls, o0), h))))

def tabs.funs(~P: Ob.Tables -> Type,
  ~on_lab: @+ls: Tab() -> @+cs: Tab() -> @+vs: Tab() -> @+ts0: Tab() -> @+nm: Fun.Name() -> P(Ob.Tables{ls, cs, vs, ts0}) -> P(Ob.Tables{Added.t(Ob.Table.add(nm, ls)), cs, vs, ts0}),
  ~on_def: @+t0: Nt.Side -> @+nm: Fun.Name() -> @+tb: Ob.Tables -> P(tb) -> P(Side.set(t0, Added.t(Ob.Table.add(nm, Side.tab(t0, tb))), tb)),
  fs: List<&2, Nt.Fun>, +o: Ob.Obj, h: P(Obj.tabs(o))) -> P(Obj.tabs(Ob.Obj.funs(fs, o))):
  match fs:
    case Nil{}: h
    case Con{+f, +rest}: tabs.funs(~P, ~on_lab, ~on_def, rest, Ob.Obj.add(Em.Fun.put(f), o), tabs.body(~P, ~on_lab, ~on_def, Em.Fun.put(f), o, h))

# Codes
# -----

def side.keep(t: Nt.Side, s: Nt.Side, +j: Fun.Name(), tb: Ob.Tables, +k: Fun.Name(), h: Boo.True(Tables.has(tb, s, k))) -> Boo.True(Tables.has(Side.set(t, Added.t(Ob.Table.add(j, Side.tab(t, tb))), tb), s, k)):
  match t s tb:
    case Nt.Side.call{} Nt.Side.call{} Ob.Tables{_, +cs, _, _}: add.keep(j, k, cs, h)
    case Nt.Side.call{} Nt.Side.value{} Ob.Tables{_, _, _, _}: h
    case Nt.Side.call{} Nt.Side.tree{} Ob.Tables{_, _, _, _}: h
    case Nt.Side.value{} Nt.Side.call{} Ob.Tables{_, _, _, _}: h
    case Nt.Side.value{} Nt.Side.value{} Ob.Tables{_, _, +vs, _}: add.keep(j, k, vs, h)
    case Nt.Side.value{} Nt.Side.tree{} Ob.Tables{_, _, _, _}: h
    case Nt.Side.tree{} Nt.Side.call{} Ob.Tables{_, _, _, _}: h
    case Nt.Side.tree{} Nt.Side.value{} Ob.Tables{_, _, _, _}: h
    case Nt.Side.tree{} Nt.Side.tree{} Ob.Tables{_, _, _, +ts}: add.keep(j, k, ts, h)

def labels.any(-a: Tab(), -b: Tab(), +cs: Tab(), +vs: Tab(), +ts: Tab(), s: Nt.Side, +k: Fun.Name(), h: Boo.True(Tables.has(Ob.Tables{a, cs, vs, ts}, s, k))) -> Boo.True(Tables.has(Ob.Tables{b, cs, vs, ts}, s, k)):
  match s:
    case Nt.Side.call{}: h
    case Nt.Side.value{}: h
    case Nt.Side.tree{}: h

def def.keep(+t: Nt.Side, +s: Nt.Side, +o: Ob.Out, +j: Fun.Name(), -f: Ob.Place -> Ob.Part, +k: Fun.Name(), h: Boo.True(Out.has(o, s, k))) -> Boo.True(Out.has(Ob.Out.def(t, j, f, o), s, k)):
  tabs.def(tb => Boo.True(Tables.has(tb, s, k)), t, o, j, f, +t0 => +nm => +tb => x => side.keep(t0, s, nm, tb, k, x), h)

def def.new(s: Nt.Side, o: Ob.Out, -f: Ob.Place -> Ob.Part, +k: Fun.Name()) -> Boo.True(Out.has(Ob.Out.def(s, k, f, o), s, k)):
  match s o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      tabs.def.of(tb => Boo.True(Tables.has(tb, Nt.Side.call{}, k)), Nt.Side.call{}, Ob.Table.add(k, cs), ls, cs, vs, ts, f, n, w, ps, z, add.new(k, cs))
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      tabs.def.of(tb => Boo.True(Tables.has(tb, Nt.Side.value{}, k)), Nt.Side.value{}, Ob.Table.add(k, vs), ls, cs, vs, ts, f, n, w, ps, z, add.new(k, vs))
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      tabs.def.of(tb => Boo.True(Tables.has(tb, Nt.Side.tree{}, k)), Nt.Side.tree{}, Ob.Table.add(k, ts), ls, cs, vs, ts, f, n, w, ps, z, add.new(k, ts))

# a token keeps what is there
def tok.keep(+t: To.Tok, +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Out.has(o, s, k))) -> Boo.True(Out.has(To.Tok.out(t, o), s, k)):
  tabs.tok(tb => Boo.True(Tables.has(tb, s, k)), t, o,
    +ls => +cs => +vs => +ts => +nm => x => labels.any(ls, Added.t(Ob.Table.add(nm, ls)), cs, vs, ts, s, k, x),
    +t0 => +nm => +tb => x => side.keep(t0, s, nm, tb, k, x), h)

def side.of(h: Nt.Home) -> Nt.Side:
  match h:
    case Nt.Home.def{s, _}: s
    case Nt.Home.rt{}: Nt.Side.call{}

def name.of(h: Nt.Home) -> Fun.Name():
  match h:
    case Nt.Home.def{_, k}: k
    case Nt.Home.rt{}: Nil{}

def fn.new(+t: Nt.Side, +j: Fun.Name(), -f: Ob.Place -> Ob.Part, +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), e: Boo.True(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}))) -> Boo.True(Out.has(Ob.Out.def(t, j, f, o), s, k)):
  %H.home.eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}, e) : Boo.True(Out.has(Ob.Out.def(t, j, f, o), side.of(_), name.of(_)))
  def.new(t, o, f, j)

def step.fn(+t: Nt.Side, +j: Fun.Name(), -f: Ob.Place -> Ob.Part, +rest: Toks(), +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(Bool.or(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Toks.has(rest, s, k)), Out.has(o, s, k)))) -> Boo.True(Bool.or(Toks.has(rest, s, k), Out.has(Ob.Out.def(t, j, f, o), s, k))):
  Boo.or.case(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Bool.or(Toks.has(rest, s, k), Out.has(o, s, k)), Boo.True(Bool.or(Toks.has(rest, s, k), Out.has(Ob.Out.def(t, j, f, o), s, k))), or.assoc(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Toks.has(rest, s, k), Out.has(o, s, k), h),
    q => Boo.or.r(Toks.has(rest, s, k), Out.has(Ob.Out.def(t, j, f, o), s, k), fn.new(t, j, f, o, s, k, q)),
    q => Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(Ob.Out.def(t, j, f, o), s, k), q, z => z, z => def.keep(t, s, o, j, f, k, z)))

def step.other(+t: To.Tok, +rest: Toks(), +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(Toks.has(rest, s, k), Out.has(o, s, k)))) -> Boo.True(Bool.or(Toks.has(rest, s, k), Out.has(To.Tok.out(t, o), s, k))):
  Boo.or.map(Toks.has(rest, s, k), Out.has(o, s, k), Toks.has(rest, s, k), Out.has(To.Tok.out(t, o), s, k), h, q => q, q => tok.keep(t, o, s, k, q))

def toks.out(ts: List<&2, To.Tok>, +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(Toks.has(ts, s, k), Out.has(o, s, k)))) -> Boo.True(Out.has(To.Toks.out(ts, o), s, k)):
  match ts:
    case Nil{}: h
    case Con{To.Tok.byte{+b}, +rest}: toks.out(rest, To.Tok.out(To.Tok.byte{b}, o), s, k, step.other(To.Tok.byte{b}, rest, o, s, k, h))
    case Con{To.Tok.uleb{+x}, +rest}: toks.out(rest, To.Tok.out(To.Tok.uleb{x}, o), s, k, step.other(To.Tok.uleb{x}, rest, o, s, k, h))
    case Con{To.Tok.sleb{+hi, +lo}, +rest}: toks.out(rest, To.Tok.out(To.Tok.sleb{hi, lo}, o), s, k, step.other(To.Tok.sleb{hi, lo}, rest, o, s, k, h))
    case Con{To.Tok.high{+hi}, +rest}: toks.out(rest, To.Tok.out(To.Tok.high{hi}, o), s, k, step.other(To.Tok.high{hi}, rest, o, s, k, h))
    case Con{To.Tok.kind{+j}, +rest}: toks.out(rest, To.Tok.out(To.Tok.kind{j}, o), s, k, step.other(To.Tok.kind{j}, rest, o, s, k, h))
    case Con{To.Tok.kind_low{+j}, +rest}: toks.out(rest, To.Tok.out(To.Tok.kind_low{j}, o), s, k, step.other(To.Tok.kind_low{j}, rest, o, s, k, h))
    case Con{To.Tok.ctor{+j, +flags, +lo}, +rest}: toks.out(rest, To.Tok.out(To.Tok.ctor{j, flags, lo}, o), s, k, step.other(To.Tok.ctor{j, flags, lo}, rest, o, s, k, h))
    case Con{To.Tok.fn{+t, +j, +u}, +rest}: toks.out(rest, Ob.Out.def(t, j, p => Ob.Part.fn{t, p, u}, o), s, k, step.fn(t, j, p => Ob.Part.fn{t, p, u}, rest, o, s, k, h))
    case Con{To.Tok.fn_low{+t, +j, +u}, +rest}: toks.out(rest, Ob.Out.def(t, j, p => Ob.Part.fn_low{t, p, u}, o), s, k, step.fn(t, j, p => Ob.Part.fn_low{t, p, u}, rest, o, s, k, h))

# the tables have what a code names, and what they had
def code.out(+xs: List<&2, Em.Instr>, +o: Ob.Out, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(N.Code.has(xs, s, k), Out.has(o, s, k)))) -> Boo.True(Out.has(Ob.Out.code(xs, o), s, k)):
  %To.out(xs, Nil{}, o) : Boo.True(Out.has(_, s, k))
  toks.out(To.toks(xs, Nil{}), o, s, k, Boo.or.map(N.Code.has(xs, s, k), Out.has(o, s, k), Toks.has(To.toks(xs, Nil{}), s, k), Out.has(o, s, k), h, q => toks.has(xs, Nil{}, s, k, Boo.or.l(N.Code.has(xs, s, k), False{}, q)), q => q))

# Objects
# -------

def Obj.has(o: Ob.Obj, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  Tables.has(Obj.tabs(o), s, k)

# an object with a function more
def add.has(b: Em.Body, o: Ob.Obj, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(N.Code.has(I.Body.xs(b), s, k), Obj.has(o, s, k)))) -> Boo.True(Obj.has(Ob.Obj.add(b, o), s, k)):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +size, +bs, +tb}:
      +o0 = {Ob.Out{0n, 0, Nil{}, 0n, tb} : Ob.Out}
      +o1 = Ob.Out.locals(ls, o0)
      tabs.with(tb2 => Boo.True(Tables.has(tb2, s, k)), Ob.Out.byte(11, Ob.Out.code(xs, o1)), t, n, size, bs,
        tabs.eq(tb2 => Boo.True(Tables.has(tb2, s, k)), Ot.tabs(Ob.Out.code(xs, o1)), Ot.tabs(Ob.Out.byte(11, Ob.Out.code(xs, o1))), byte.tabs(11, Ob.Out.code(xs, o1)),
          code.out(xs, o1, s, k, Boo.or.map(N.Code.has(xs, s, k), Tables.has(tb, s, k), N.Code.has(xs, s, k), Out.has(o1, s, k), h, q => q, q => tabs.eq(tb2 => Boo.True(Tables.has(tb2, s, k)), tb, Ot.tabs(o1), locals.tabs(ls, o0), q)))))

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
