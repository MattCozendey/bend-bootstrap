# Link: an object has the names of its code
# =========================================
#
# While Object writes a code, it puts each label that the code names in the table of the
# object (it), and it never takes one away (keep). So the table of the whole object has the
# labels of each of its functions (Codes).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../shared/leb.bend as Lb
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ./table.bend as Tb
import ./out.bend as Ou
import ./toks.bend as Tk

# Tables
# ------

# the table t has the name k
def In(-t: Tb.Tab(), +k: Tb.Key()) -> Data:
  {Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, k, t)) == True{} : Bool}

def Added.t(a: Ob.Added) -> Tb.Tab():
  match a:
    case Ob.Added{t, _}:
      t

def is.some(m: Maybe<&2, Ob.Place>, +j: Tb.Key(), +t: Tb.Tab(), e: {Nm.Trie.get(Ob.Place, j, t) == m : Maybe<&2, Ob.Place>}) -> In(Added.t(Ob.Table.add.if(m, Nm.Name.hash(j), j, t)), j):
  match m:
    case Some{+p}:
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, j, t), Some{p}, e) : {Maybe.is_some(&2, Ob.Place, _) == True{} : Bool}
      {==}
    case None{}:
      +q = Ob.Table.free(t, Nm.Name.hash(j))
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, j, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, j, Some{q}, t)) : {Maybe.is_some(&2, Ob.Place, _) == True{} : Bool}
      {==}

# a table has the name that one adds
def add.it(+j: Tb.Key(), +t: Tb.Tab()) -> In(Added.t(Ob.Table.add(j, t)), j):
  %Np.get.find(Ob.Place, j, t) : In(Added.t(Ob.Table.add.if(_, Nm.Name.hash(j), j, t)), j)
  is.some(Nm.Trie.get(Ob.Place, j, t), j, t, {==})

def set.keep(b: Bool, +j: Tb.Key(), +t: Tb.Tab(), +q: Ob.Place, +k: Tb.Key(), e: {Sd.Name.is_eq(k, j) == b : Bool}, h: In(t, k)) -> In(Nm.Trie.set(Ob.Place, j, Some{q}, t), k):
  match b:
    case True{}:
      %Equal.sym(Tb.Key(), k, j, Np.name.eq(k, j, e)) : In(Nm.Trie.set(Ob.Place, j, Some{q}, t), _)
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, j, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, j, Some{q}, t)) : {Maybe.is_some(&2, Ob.Place, _) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, k, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Nm.Trie.get(Ob.Place, k, t), Np.get.other(Ob.Place, k, j, Some{q}, t, e)) : {Maybe.is_some(&2, Ob.Place, _) == True{} : Bool}
      h

def add.keep.if(m: Maybe<&2, Ob.Place>, +j: Tb.Key(), +t: Tb.Tab(), +k: Tb.Key(), h: In(t, k)) -> In(Added.t(Ob.Table.add.if(m, Nm.Name.hash(j), j, t)), k):
  match m:
    case Some{_}:
      h
    case None{}:
      set.keep(Sd.Name.is_eq(k, j), j, t, Ob.Table.free(t, Nm.Name.hash(j)), k, {==}, h)

# and those that it had
def add.keep(+j: Tb.Key(), +t: Tb.Tab(), +k: Tb.Key(), h: In(t, k)) -> In(Added.t(Ob.Table.add(j, t)), k):
  %Np.get.find(Ob.Place, j, t) : In(Added.t(Ob.Table.add.if(_, Nm.Name.hash(j), j, t)), k)
  add.keep.if(Nm.Trie.get(Ob.Place, j, t), j, t, k, h)

# Tokens
# ------

def labs(t: Ob.Tables) -> Tb.Tab():
  match t:
    case Ob.Tables{ls, _, _, _}:
      ls

# the labels of an object that is being made
def Ls(o: Ob.Out) -> Tb.Tab():
  match o:
    case Ob.Out{_, _, _, _, t}:
      labs(t)

def out.byte(-b: U32, o: Ob.Out) -> {Ls(Ob.Out.byte(b, o)) == Ls(o) : Tb.Tab()}:
  match o:
    case Ob.Out{0n, _, _, _, _}:
      {==}
    case Ob.Out{1n, _, _, _, _}:
      {==}
    case Ob.Out{2n, _, _, _, _}:
      {==}
    case Ob.Out{3n+_, _, _, _, _}:
      {==}

def out.leb.if(last: Bool, +x: U32, -more: Ob.Out -> Ob.Out, +o: Ob.Out, h: {Ls(more(Ob.Out.byte(Lb.Leb.more(x), o))) == Ls(Ob.Out.byte(Lb.Leb.more(x), o)) : Tb.Tab()}) -> {Ls(Ob.Out.leb.if(last, x, u => more(u), o)) == Ls(o) : Tb.Tab()}:
  match last:
    case True{}:
      out.byte(x, o)
    case False{}:
      Equal.trans(Tb.Tab(), Ls(more(Ob.Out.byte(Lb.Leb.more(x), o))), Ls(Ob.Out.byte(Lb.Leb.more(x), o)), Ls(o), h, out.byte(Lb.Leb.more(x), o))

def out.uleb.go(n: Nat, +x: U32, +o: Ob.Out) -> {Ls(Ob.Out.uleb.go(n, x, o)) == Ls(o) : Tb.Tab()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Ou.uleb.if(p, U32.is_lt(x, 128), x, o) : {Ls(_) == Ls(o) : Tb.Tab()}
      out.leb.if(U32.is_lt(x, 128), x, u => Ob.Out.uleb.go(p, U32.shrn(x, 7n), u), o, out.uleb.go(p, U32.shrn(x, 7n), Ob.Out.byte(Lb.Leb.more(x), o)))

def out.sleb.go(n: Nat, +hi: U32, +lo: U32, +o: Ob.Out) -> {Ls(Ob.Out.sleb.go(n, hi, lo, o)) == Ls(o) : Tb.Tab()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Ou.sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, o) : {Ls(_) == Ls(o) : Tb.Tab()}
      out.leb.if(U32.is_zero(hi) && U32.is_lt(lo, 64), lo, u => Ob.Out.sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), u), o, out.sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), Ob.Out.byte(Lb.Leb.more(lo), o)))

def out.high(+hi: U32, +o: Ob.Out) -> {Ls(Ob.Out.high(hi, o)) == Ls(o) : Tb.Tab()}:
  Equal.trans(Tb.Tab(), Ls(Ob.Out.high(hi, o)), Ls(Ob.Out.byte(128, o)), Ls(o), out.sleb.go(5n, 0, U32.shrn(hi, 3n), Ob.Out.byte(128, o)), out.byte(128, o))

def out.named(a: Ob.Added, -n: Nat, -w: U32, -ps: List<&2, Ob.Part>, -z: Nat, -cs: Tb.Tab(), -vs: Tb.Tab(), -ts: Tb.Tab(), -f: Ob.Place -> Ob.Part) -> {Ls(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, p => f(p)), n, w, ps, z)) == Added.t(a) : Tb.Tab()}:
  match a:
    case Ob.Added{_, _}:
      {==}

# a part that names the label k adds it
def out.label(+k: Tb.Key(), -f: Ob.Place -> Ob.Part, o: Ob.Out) -> {Ls(Ob.Out.label(k, p => f(p), o)) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}:
  match o:
    case Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      out.named(Ob.Table.add(k, ls), n, w, ps, z, cs, vs, ts, f)

def out.call(a: Ob.Added, -n: Nat, -w: U32, -ps: List<&2, Ob.Part>, -z: Nat, -ls: Tb.Tab(), -vs: Tb.Tab(), -ts: Tb.Tab(), -f: Ob.Place -> Ob.Part) -> {Ls(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, x, vs, ts}, p => f(p)), n, w, ps, z)) == ls : Tb.Tab()}:
  match a:
    case Ob.Added{_, _}:
      {==}

def out.value(a: Ob.Added, -n: Nat, -w: U32, -ps: List<&2, Ob.Part>, -z: Nat, -ls: Tb.Tab(), -cs: Tb.Tab(), -ts: Tb.Tab(), -f: Ob.Place -> Ob.Part) -> {Ls(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, x, ts}, p => f(p)), n, w, ps, z)) == ls : Tb.Tab()}:
  match a:
    case Ob.Added{_, _}:
      {==}

def out.tree(a: Ob.Added, -n: Nat, -w: U32, -ps: List<&2, Ob.Part>, -z: Nat, -ls: Tb.Tab(), -cs: Tb.Tab(), -vs: Tb.Tab(), -f: Ob.Place -> Ob.Part) -> {Ls(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, vs, x}, p => f(p)), n, w, ps, z)) == ls : Tb.Tab()}:
  match a:
    case Ob.Added{_, _}:
      {==}

# one that names a def adds no label
def out.def(s: Nt.Side, +k: Tb.Key(), -f: Ob.Place -> Ob.Part, o: Ob.Out) -> {Ls(Ob.Out.def(s, k, p => f(p), o)) == Ls(o) : Tb.Tab()}:
  match s o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      out.call(Ob.Table.add(k, cs), n, w, ps, z, ls, vs, ts, f)
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      out.value(Ob.Table.add(k, vs), n, w, ps, z, ls, cs, ts, f)
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      out.tree(Ob.Table.add(k, ts), n, w, ps, z, ls, cs, vs, f)

def same(-t: Tb.Tab(), -u: Tb.Tab(), +k: Tb.Key(), e: {u == t : Tb.Tab()}, h: In(t, k)) -> In(u, k):
  %Equal.sym(Tb.Tab(), u, t, e) : In(_, k)
  h

# the names that o had
def tok.keep(t: Tk.Tok, +o: Ob.Out, +k: Tb.Key(), h: In(Ls(o), k)) -> In(Ls(Tk.Tok.out(t, o)), k):
  match t:
    case Tk.Tok.byte{+b}:
      same(Ls(o), Ls(Ob.Out.byte(b, o)), k, out.byte(b, o), h)
    case Tk.Tok.uleb{+x}:
      same(Ls(o), Ls(Ob.Out.uleb(x, o)), k, out.uleb.go(5n, x, o), h)
    case Tk.Tok.sleb{+hi, +lo}:
      same(Ls(o), Ls(Ob.Out.sleb(hi, lo, o)), k, out.sleb.go(10n, hi, lo, o), h)
    case Tk.Tok.high{+hi}:
      same(Ls(o), Ls(Ob.Out.high(hi, o)), k, out.high(hi, o), h)
    case Tk.Tok.fn{+s, +j, +u}:
      same(Ls(o), Ls(Ob.Out.def(s, j, p => Ob.Part.fn{s, p, u}, o)), k, out.def(s, j, p => Ob.Part.fn{s, p, u}, o), h)
    case Tk.Tok.fn_low{+s, +j, +u}:
      same(Ls(o), Ls(Ob.Out.def(s, j, p => Ob.Part.fn_low{s, p, u}, o)), k, out.def(s, j, p => Ob.Part.fn_low{s, p, u}, o), h)
    case Tk.Tok.kind{+j}:
      same(Added.t(Ob.Table.add(j, Ls(o))), Ls(Ob.Out.label(j, p => Ob.Part.kind{p}, o)), k, out.label(j, p => Ob.Part.kind{p}, o), add.keep(j, Ls(o), k, h))
    case Tk.Tok.kind_low{+j}:
      same(Added.t(Ob.Table.add(j, Ls(o))), Ls(Ob.Out.label(j, p => Ob.Part.kind_low{p}, o)), k, out.label(j, p => Ob.Part.kind_low{p}, o), add.keep(j, Ls(o), k, h))
    case Tk.Tok.ctor{+j, +flags, +lo}:
      same(Added.t(Ob.Table.add(j, Ls(o))), Ls(Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, o)), k, out.label(j, p => Ob.Part.ctor{p, flags, lo}, o), add.keep(j, Ls(o), k, h))

# the table u has the label of t, if t names one
def Tok.in(t: Tk.Tok, +u: Tb.Tab()) -> Data:
  match t:
    case Tk.Tok.kind{+k}:
      In(u, k)
    case Tk.Tok.kind_low{+k}:
      In(u, k)
    case Tk.Tok.ctor{+k, _, _}:
      In(u, k)
    case _:
      Unit

def tok.it(t: Tk.Tok, +o: Ob.Out) -> Tok.in(t, Ls(Tk.Tok.out(t, o))):
  match t:
    case Tk.Tok.byte{_}:
      Unit{}
    case Tk.Tok.uleb{_}:
      Unit{}
    case Tk.Tok.sleb{_, _}:
      Unit{}
    case Tk.Tok.high{_}:
      Unit{}
    case Tk.Tok.fn{_, _, _}:
      Unit{}
    case Tk.Tok.fn_low{_, _, _}:
      Unit{}
    case Tk.Tok.kind{+j}:
      same(Added.t(Ob.Table.add(j, Ls(o))), Ls(Ob.Out.label(j, p => Ob.Part.kind{p}, o)), j, out.label(j, p => Ob.Part.kind{p}, o), add.it(j, Ls(o)))
    case Tk.Tok.kind_low{+j}:
      same(Added.t(Ob.Table.add(j, Ls(o))), Ls(Ob.Out.label(j, p => Ob.Part.kind_low{p}, o)), j, out.label(j, p => Ob.Part.kind_low{p}, o), add.it(j, Ls(o)))
    case Tk.Tok.ctor{+j, +flags, +lo}:
      same(Added.t(Ob.Table.add(j, Ls(o))), Ls(Ob.Out.label(j, p => Ob.Part.ctor{p, flags, lo}, o)), j, out.label(j, p => Ob.Part.ctor{p, flags, lo}, o), add.it(j, Ls(o)))

# Lists of tokens
# ---------------

def toks.keep(ts: List<&2, Tk.Tok>, +o: Ob.Out, +k: Tb.Key(), h: In(Ls(o), k)) -> In(Ls(Tk.Toks.out(ts, o)), k):
  match ts:
    case Nil{}:
      h
    case Con{+t, +rest}:
      toks.keep(rest, Tk.Tok.out(t, o), k, tok.keep(t, o, k, h))

def Toks.in(ts: List<&2, Tk.Tok>, +u: Tb.Tab()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Tok.in(t, u), Toks.in(rest, u))

# the label of t is still there after the tokens ts
def tok.later(t: Tk.Tok, +ts: List<&2, Tk.Tok>, +o: Ob.Out, h: Tok.in(t, Ls(o))) -> Tok.in(t, Ls(Tk.Toks.out(ts, o))):
  match t:
    case Tk.Tok.byte{_}:
      Unit{}
    case Tk.Tok.uleb{_}:
      Unit{}
    case Tk.Tok.sleb{_, _}:
      Unit{}
    case Tk.Tok.high{_}:
      Unit{}
    case Tk.Tok.fn{_, _, _}:
      Unit{}
    case Tk.Tok.fn_low{_, _, _}:
      Unit{}
    case Tk.Tok.kind{+j}:
      toks.keep(ts, o, j, h)
    case Tk.Tok.kind_low{+j}:
      toks.keep(ts, o, j, h)
    case Tk.Tok.ctor{+j, _, _}:
      toks.keep(ts, o, j, h)

def toks.it(ts: List<&2, Tk.Tok>, +o: Ob.Out) -> Toks.in(ts, Ls(Tk.Toks.out(ts, o))):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      (tok.later(t, rest, Tk.Tok.out(t, o), tok.it(t, o)), toks.it(rest, Tk.Tok.out(t, o)))
