# flat: the names of the labels of an object
# ==========================================
#
# When the codes of an object name only labels of xs (few_object.bend), each name in its table
# of labels is one of xs (Keys): a new label puts its own name in the table.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Names/impl.bend as Nm
import ../../Link/impl.bend as Lk
import ../../Link/proofs/toks.bend as Tk
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/labels_out.bend as Lo
import ../../Link/proofs/labels_obj.bend as La
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/few_names.bend as N
import ./few_object.bend as Fb
import ../../../../Compiler/Flat/proofs/few_flat.bend as F
import ../../../../Compiler/Flat/proofs/few_code.bend as C
import ../../../../Compiler/Flat/proofs/few_defs.bend as D
import ../../../../Compiler/Flat/proofs/few_terms.bend as T
import ./few.bend as Fe
import ../../../../Compiler/Flat/proofs/few_sums.bend as M
import ../../../../Shared/shared.bend as Sd
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./few_names.bend as Few
import ./few_select.bend as Few1

# Tables
# ------

# each name of the table t is in xs
def Keys(t: Few.Tab(), +xs: N.Keys()) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, +k, _, lo, hi}:
      K.P2(N.In(xs, k), K.P2(Keys(lo, xs), Keys(hi, xs)))

def keys.same(-t: Few.Tab(), -u: Few.Tab(), +xs: N.Keys(), e: {u == t : Few.Tab()}, g: Keys(t, xs)) -> Keys(u, xs):
  %Equal.sym(Few.Tab(), u, t, e) : Keys(_, xs)
  g

def keys.if(has: Bool, zero: Bool, +i: U32, +j: N.Key(), +u: Maybe<&2, Ob.Place>, +lo: Few.Tab(), +hi: Few.Tab(), +b: U32, +h: U32, +k: N.Key(), +v: Maybe<&2, Ob.Place>, +xs: N.Keys(), gj: N.In(xs, j), glo: Keys(lo, xs), ghi: Keys(hi, xs),
  rlo: Keys(Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, k, v), xs), rhi: Keys(Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, k, v), xs)) ->
  Keys(Nm.Put.if(Ob.Place, has, zero, x => Nm.Trie.node{i, j, v, lo, hi}, x => Nm.Trie.node{i, j, u, Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, k, v), hi}, x => Nm.Trie.node{i, j, u, lo, Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, k, v)}), xs):
  match has zero:
    case True{} _:
      (gj, (glo, ghi))
    case False{} True{}:
      (gj, (rlo, ghi))
    case False{} False{}:
      (gj, (glo, rhi))

# FACT: a name of xs put in the table keeps it so
def keys.put(t: Few.Tab(), +b: U32, +h: U32, +k: N.Key(), +v: Maybe<&2, Ob.Place>, +xs: N.Keys(), +hk: N.In(xs, k), +g: Keys(t, xs)) -> Keys(Nm.Trie.put(Ob.Place, t, b, h, k, v), xs):
  match t:
    case Nm.Trie.empty{}:
      (hk, (Unit{}, Unit{}))
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      +gj = {K.p2.fst(N.In(xs, j), K.P2(Keys(lo, xs), Keys(hi, xs)), g) : N.In(xs, j)}
      +r = {K.p2.snd(N.In(xs, j), K.P2(Keys(lo, xs), Keys(hi, xs)), g) : K.P2(Keys(lo, xs), Keys(hi, xs))}
      +glo = {K.p2.fst(Keys(lo, xs), Keys(hi, xs), r) : Keys(lo, xs)}
      +ghi = {K.p2.snd(Keys(lo, xs), Keys(hi, xs), r) : Keys(hi, xs)}
      keys.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, lo, hi, b, h, k, v, xs, gj, glo, ghi, keys.put(lo, U32.shr(b), h, k, v, xs, hk, glo), keys.put(hi, U32.shr(b), h, k, v, xs, hk, ghi))

def keys.add.if(p: Maybe<&2, Ob.Place>, +k: N.Key(), +t: Few.Tab(), +xs: N.Keys(), h: N.In(xs, k), g: Keys(t, xs)) -> Keys(Lo.Added.t(Ob.Table.add.if(p, Nm.Name.hash(k), k, t)), xs):
  match p:
    case Some{_}:
      g
    case None{}:
      keys.put(t, Nm.Name.hash(k), Nm.Name.hash(k), k, Some{Ob.Table.free(t, Nm.Name.hash(k))}, xs, h, g)

def keys.add(+k: N.Key(), +t: Few.Tab(), +xs: N.Keys(), h: N.In(xs, k), g: Keys(t, xs)) -> Keys(Lo.Added.t(Ob.Table.add(k, t)), xs):
  keys.add.if(Nm.Trie.find(Ob.Place, t, Nm.Name.hash(k), Nm.Name.hash(k), k), k, t, xs, h, g)

# Codes
# -----

def toks.keys(ts: List<&2, Tk.Tok>, +o: Ob.Out, +xs: N.Keys(), h: Fb.Toks.only(ts, xs), g: Keys(Lo.Ls(o), xs)) -> Keys(Lo.Ls(Tk.Toks.out(ts, o)), xs):
  match ts:
    case Nil{}:
      g
    case Con{Tk.Tok.byte{+b}, +rest}:
      +o2 = Ob.Out.byte(b, o)
      toks.keys(rest, o2, xs, h, keys.same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.byte(b, o), g))
    case Con{Tk.Tok.uleb{+x}, +rest}:
      +o2 = Ob.Out.uleb(x, o)
      toks.keys(rest, o2, xs, h, keys.same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.uleb.go(5n, x, o), g))
    case Con{Tk.Tok.sleb{+hi, +lo}, +rest}:
      +o2 = Ob.Out.sleb(hi, lo, o)
      toks.keys(rest, o2, xs, h, keys.same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.sleb.go(10n, hi, lo, o), g))
    case Con{Tk.Tok.high{+hi}, +rest}:
      +o2 = Ob.Out.high(hi, o)
      toks.keys(rest, o2, xs, h, keys.same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.high(hi, o), g))
    case Con{Tk.Tok.fn{+s, +k, +u}, +rest}:
      +o2 = Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o)
      toks.keys(rest, o2, xs, h, keys.same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.def(s, k, p => Ob.Part.fn{s, p, u}, o), g))
    case Con{Tk.Tok.fn_low{+s, +k, +u}, +rest}:
      +o2 = Ob.Out.def(s, k, p => Ob.Part.fn_low{s, p, u}, o)
      toks.keys(rest, o2, xs, h, keys.same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.def(s, k, p => Ob.Part.fn_low{s, p, u}, o), g))
    case Con{Tk.Tok.kind{+k}, +rest}:
      (i, j) = h
      +o2 = Ob.Out.label(k, p => Ob.Part.kind{p}, o)
      toks.keys(rest, o2, xs, j, keys.same(Lo.Added.t(Ob.Table.add(k, Lo.Ls(o))), Lo.Ls(o2), xs, Lo.out.label(k, p => Ob.Part.kind{p}, o), keys.add(k, Lo.Ls(o), xs, i, g)))
    case Con{Tk.Tok.kind_low{+k}, +rest}:
      (i, j) = h
      +o2 = Ob.Out.label(k, p => Ob.Part.kind_low{p}, o)
      toks.keys(rest, o2, xs, j, keys.same(Lo.Added.t(Ob.Table.add(k, Lo.Ls(o))), Lo.Ls(o2), xs, Lo.out.label(k, p => Ob.Part.kind_low{p}, o), keys.add(k, Lo.Ls(o), xs, i, g)))
    case Con{Tk.Tok.ctor{+k, +flags, +lo}, +rest}:
      (i, j) = h
      +o2 = Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, o)
      toks.keys(rest, o2, xs, j, keys.same(Lo.Added.t(Ob.Table.add(k, Lo.Ls(o))), Lo.Ls(o2), xs, Lo.out.label(k, p => Ob.Part.ctor{p, flags, lo}, o), keys.add(k, Lo.Ls(o), xs, i, g)))

# Objects
# -------

def add.keys(b: Em.Body, +o: Ob.Obj, +xs: N.Keys(), h: Fb.Bodies.only([b], xs), g: Keys(Lk.Obj.labels(o), xs)) -> Keys(Lk.Obj.labels(Ob.Obj.add(b, o)), xs):
  match b:
    case Em.Body{+t, +ls, +ps}:
      (i, _) = h
      +f = {Em.Body{t, ls, ps} : Em.Body}
      +s = Oj.Start(Oj.Obj.tabs(o))
      +ts = Tk.toks(ps, Tk.B(11, Nil{}))
      keys.same(Lo.Ls(Tk.Toks.out(Oj.toks.fn(f), s)), Lk.Obj.labels(Ob.Obj.add(f, o)), xs, La.add.out(f, o),
        toks.keys(Oj.toks.fn(f), s, xs, Fb.locals.only(ls, ts, xs, Fb.toks.only(ps, Tk.B(11, Nil{}), xs, i, Unit{})), keys.same(Lk.Obj.labels(o), Lo.Ls(s), xs, La.start.labs(o), g)))

def adds.keys(es: List<&2, Em.Body>, +o: Ob.Obj, +xs: N.Keys(), h: Fb.Bodies.only(es, xs), g: Keys(Lk.Obj.labels(o), xs)) -> Keys(Lk.Obj.labels(Oj.adds(es, o)), xs):
  match es:
    case Nil{}:
      g
    case Con{Em.Body{+t, +ls, +ps}, +rest}:
      (i, j) = h
      +b = {Em.Body{t, ls, ps} : Em.Body}
      adds.keys(rest, Ob.Obj.add(b, o), xs, j, add.keys(b, o, xs, (i, Unit{}), g))

def of.keys(+fs: List<&2, Nt.Fun>, +xs: N.Keys(), h: Fb.Bodies.only(Oj.Funs.put(fs), xs)) -> Keys(Lk.Obj.labels(Ob.Obj.of(fs)), xs):
  %Equal.sym(Ob.Obj, Ob.Obj.of(fs), Oj.adds(Oj.Funs.put(fs), Ob.Obj.empty()), Oj.funs(fs, Ob.Obj.empty())) : Keys(Lk.Obj.labels(_), xs)
  adds.keys(Oj.Funs.put(fs), Ob.Obj.empty(), xs, h, Unit{})

# More names
# ----------

def in.sub.if(b: Bool, +x: N.Key(), +rest: N.Keys(), +ys: N.Keys(), +k: N.Key(), e: {Sd.Name.is_eq(x, k) == b : Bool}, h: {Bool.or(b, N.has(rest, k)) == True{} : Bool}, hx: N.In(ys, x), ih: N.In(rest, k) -> N.In(ys, k)) -> N.In(ys, k):
  match b:
    case True{}:
      %Np.name.eq(x, k, e) : N.In(ys, _)
      hx
    case False{}:
      ih(h)

# FACT: a name of xs is in ys, when each name of xs is
def in.sub(xs: N.Keys(), +ys: N.Keys(), +k: N.Key(), s: N.Sub(xs, ys), h: N.In(xs, k)) -> N.In(ys, k):
  match xs:
    case Nil{}:
      K.ff(N.In(ys, k), h)
    case Con{+x, +rest}:
      (+a, +b) = s
      in.sub.if(Sd.Name.is_eq(x, k), x, rest, ys, k, {==}, h, a, q => in.sub(rest, ys, k, b, q))

# FACT: so the names of a table stay in ys
def keys.sub(t: Few.Tab(), +xs: N.Keys(), +ys: N.Keys(), +s: N.Sub(xs, ys), +g: Keys(t, xs)) -> Keys(t, ys):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{+i, +k, +u, +lo, +hi}:
      +gk = {K.p2.fst(N.In(xs, k), K.P2(Keys(lo, xs), Keys(hi, xs)), g) : N.In(xs, k)}
      +r = {K.p2.snd(N.In(xs, k), K.P2(Keys(lo, xs), Keys(hi, xs)), g) : K.P2(Keys(lo, xs), Keys(hi, xs))}
      (in.sub(xs, ys, k, s, gk), (keys.sub(lo, xs, ys, s, K.p2.fst(Keys(lo, xs), Keys(hi, xs), r)), keys.sub(hi, xs, ys, s, K.p2.snd(Keys(lo, xs), Keys(hi, xs), r))))

# Q0 and Q1 are names of the body
def quans.sub(+v: Bk.Term) -> N.Sub(Fe.Quans(), Fe.Names(v)):
  +q0 = Cd.Name.quan(True{})
  +q1 = Cd.Name.quan(False{})
  +r = {Con{q1, M.Term.names(v, Nil{})} : N.Keys()}
  (N.in.first(q0, r), (N.in.more(q0, r, q1, N.in.first(q1, M.Term.names(v, Nil{}))), Unit{}))

# Defs
# ----

# the labels of the object of the blocks bs
def Lab(+bs: C.Bks()) -> Few.Tab():
  Lk.Obj.labels(Ob.Obj.of(Sl.Blocks.each(bs)))

def obj.keys(+bs: C.Bks(), +xs: N.Keys(), +ys: N.Keys(), +m: Nat, h: C.Few(bs, xs, m), s: N.Sub(xs, ys)) -> Keys(Lab(bs), ys):
  (i, _) = h
  keys.sub(Lab(bs), xs, ys, s, of.keys(Sl.Blocks.each(bs), xs, Few1.funs(bs, xs, i)))

# the names of the labels of the three objects of the def c are in xs
def Three(+ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +c: Cd.Def, +xs: N.Keys()) -> Data:
  K.P2(Keys(Lab(Fa.Def.call(ns, ds, c)), xs), K.P2(Keys(Lab(Fa.Def.value(ds, c)), xs), Keys(Lab(Fa.Def.tree(nt, c)), xs)))

def fun.keys(-g: Nat, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: N.Key(), +v: Bk.Term, +ds: List<&2, Bool>) -> Three(ns, nt, ds, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v), Fe.Names(v)):
  +d = Nv.Term.is_dead_fun(v)
  +c = Fe.Body(sg, k, v, [Nv.Pend.arg{False{}}])
  +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], c} : Cd.Code}
  +f = F.Code.funs(c)
  +b = Fe.body(sg, k, v, [Nv.Pend.arg{False{}}])
  (obj.keys(Fa.Def.call(ns, ds, Cd.Def.fun{k, d, w}), Fe.Quans(), Fe.Names(v), 1n, D.call(ns, ds, k, d, w, Fe.Quans(), D.quans(ds, Fe.Quans(), ({==}, {==}))), quans.sub(v)),
    (obj.keys(Fa.Def.value(ds, Cd.Def.fun{k, d, w}), Fe.Quans(), Fe.Names(v), List.length(&2, Bool, ds), Fe.value(ds, k, d, w), quans.sub(v)),
      obj.keys(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Fe.Names(v), Fe.Names(v), 4n+f, D.tree(nt, k, d, w, Fe.Names(v), Fe.names.quans(v), K.p2.fst(F.Code.only(c, Fe.Names(v)), {Nat.is_le(1n+Nat.add(f, f), 2n+T.Cap(v)) == True{} : Bool}, b)), N.sub.refl(Fe.Names(v)))))

def run.keys(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: N.Key(), +v: Bk.Term) -> Three(ns, nt, Nil{}, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v), Fe.Names(v)):
  +c = Fe.Body(sg, k, v, Nil{})
  +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], c} : Cd.Code}
  +f = F.Code.funs(c)
  (obj.keys(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, w}), Fe.Names(v), Fe.Names(v), 1n+f, Fe.run.only(sg, ns, k, v), N.sub.refl(Fe.Names(v))), (Unit{}, Unit{}))

# FACT: the labels of each object of a def are names of its body, or Q0 and Q1
def keys.any(takes: Bool, a: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: N.Key(), +v: Bk.Term) -> Three(ns, nt, Fc.Def.args(takes, v), Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v), Fe.Names(v)):
  match takes a:
    case True{} Some{1n+(+m)}:
      fun.keys(Nat.min(1n+m, Nv.Sig.limit()), sg, ns, nt, k, v, Fc.Def.args(True{}, v))
    case True{} Some{0n}:
      fun.keys(1n, sg, ns, nt, k, v, Fc.Def.args(True{}, v))
    case True{} None{}:
      fun.keys(1n, sg, ns, nt, k, v, Fc.Def.args(True{}, v))
    case False{} _:
      run.keys(sg, ns, nt, k, v)

# Long names
# ----------
#
# The names of a body are Q0, Q1, the empty name, those of Bool and of a tree (Fixed), and
# its names that are not empty (Long.names). Each of these has 24 nodes at least.

def Fixed() -> N.Keys():
  [Cd.Name.quan(True{}), Cd.Name.quan(False{}), Nil{}, Nt.Name.bool(True{}), Nt.Name.bool(False{}), Sl.Name.leaf(), Sl.Name.node()]

def Cat(pre: N.Keys(), r: N.Keys()) -> N.Keys():
  match pre:
    case Nil{}:
      r
    case Con{x, p}:
      Con{x, Cat(p, r)}

def Long.mat(k: N.Key(), r: N.Keys()) -> N.Keys():
  match k:
    case Nil{}:
      r
    case Con{b, rest}:
      Con{Con{b, rest}, r}

def Long.names(t: Bk.Term, r: N.Keys()) -> N.Keys():
  match t:
    case Bk.Term.Ann{x, _}:
      Long.names(x, r)
    case Bk.Term.Let{_, v, f}:
      Long.names(v, Long.names(f, r))
    case Bk.Term.Min{a, b}:
      Long.names(a, Long.names(b, r))
    case Bk.Term.Lam{_, b}:
      Long.names(b, r)
    case Bk.Term.App{_, f, x}:
      Long.names(f, Long.names(x, r))
    case Bk.Term.Tup{_, a, b}:
      Long.names(a, Long.names(b, r))
    case Bk.Term.Prj{h}:
      Long.names(h, r)
    case Bk.Term.Mat{k, h, m}:
      Long.mat(k, Long.names(h, Long.names(m, r)))
    case Bk.Term.Lab{k}:
      Long.mat(k, r)
    case Bk.Term.Rwt{e, _, f}:
      Long.names(e, Long.names(f, r))
    case _:
      r

def Cost(xs: N.Keys()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, rest}:
      Nat.add(24n, Cost(rest))

# Lists
# -----

def in.app(pre: N.Keys(), +r: N.Keys(), +y: N.Key(), h: N.In(r, y)) -> N.In(Cat(pre, r), y):
  match pre:
    case Nil{}:
      h
    case Con{+x, +p}:
      N.in.more(x, Cat(p, r), y, in.app(p, r, y, h))

def in.ins.if(b: Bool, +x: N.Key(), +p: N.Keys(), +r: N.Keys(), +k: N.Key(), +y: N.Key(), h: {Bool.or(b, N.has(Cat(p, r), y)) == True{} : Bool}, ih: N.In(Cat(p, r), y) -> N.In(Cat(p, Con{k, r}), y)) -> {Bool.or(b, N.has(Cat(p, Con{k, r}), y)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih(h)

def in.ins(pre: N.Keys(), +r: N.Keys(), +k: N.Key(), +y: N.Key(), h: N.In(Cat(pre, r), y)) -> N.In(Cat(pre, Con{k, r}), y):
  match pre:
    case Nil{}:
      N.in.more(k, r, y, h)
    case Con{+x, +p}:
      in.ins.if(Sd.Name.is_eq(x, y), x, p, r, k, y, h, q => in.ins(p, r, k, y, q))

def sub.ins(xs: N.Keys(), +pre: N.Keys(), +r: N.Keys(), +k: N.Key(), h: N.Sub(xs, Cat(pre, r))) -> N.Sub(xs, Cat(pre, Con{k, r})):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, b) = h
      (in.ins(pre, r, k, x, a), sub.ins(rest, pre, r, k, b))

def Pre(r: N.Keys()) -> N.Keys():
  Cat(Fixed(), r)

def lab.sub(k: N.Key(), +r: N.Keys(), +r2: N.Keys(), h: N.Sub(r, Pre(r2))) -> N.Sub(Con{k, r}, Pre(Long.mat(k, r2))):
  match k:
    case Nil{}:
      ({==}, h)
    case Con{+c, +rest}:
      (in.app(Fixed(), Con{Con{c, rest}, r2}, Con{c, rest}, N.in.first(Con{c, rest}, r2)), sub.ins(r, Fixed(), r2, Con{c, rest}, h))

def mat.sub(k: N.Key(), +r: N.Keys(), +r2: N.Keys(), h: N.Sub(r, Pre(r2))) -> N.Sub(M.Mat.names(k, r), Pre(Long.mat(k, r2))):
  match k:
    case Nil{}:
      ({==}, h)
    case Con{+c, +rest}:
      +j = {Con{c, rest} : N.Key()}
      +g = {sub.ins(r, Fixed(), r2, j, h) : N.Sub(r, Pre(Con{j, r2}))}
      (in.app(Fixed(), Con{j, r2}, j, N.in.first(j, r2)), ({==}, ({==}, ({==}, ({==}, g)))))

# FACT: each name of t is in Fixed or its long names
def names.sub(t: Bk.Term, +r: N.Keys(), +r2: N.Keys(), h: N.Sub(r, Pre(r2))) -> N.Sub(M.Term.names(t, r), Pre(Long.names(t, r2))):
  match t:
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Lab{+k}:
      lab.sub(k, r, r2, h)
    case Bk.Term.Ann{+x, _}:
      names.sub(x, r, r2, h)
    case Bk.Term.Lam{_, +x}:
      names.sub(x, r, r2, h)
    case Bk.Term.Prj{+x}:
      names.sub(x, r, r2, h)
    case Bk.Term.Let{_, +v, +f}:
      names.sub(v, M.Term.names(f, r), Long.names(f, r2), names.sub(f, r, r2, h))
    case Bk.Term.Min{+a, +b}:
      names.sub(a, M.Term.names(b, r), Long.names(b, r2), names.sub(b, r, r2, h))
    case Bk.Term.App{_, +f, +x}:
      names.sub(f, M.Term.names(x, r), Long.names(x, r2), names.sub(x, r, r2, h))
    case Bk.Term.Tup{_, +a, +b}:
      names.sub(a, M.Term.names(b, r), Long.names(b, r2), names.sub(b, r, r2, h))
    case Bk.Term.Rwt{+x, _, +y}:
      names.sub(x, M.Term.names(y, r), Long.names(y, r2), names.sub(y, r, r2, h))
    case Bk.Term.Mat{+k, +x, +y}:
      +m1 = M.Term.names(y, r)
      +n1 = Long.names(y, r2)
      mat.sub(k, M.Term.names(x, m1), Long.names(x, n1), names.sub(x, m1, n1, names.sub(y, r, r2, h)))

# FACT: so the names of a body are in Fixed and its long names
def body.sub(+v: Bk.Term) -> N.Sub(Fe.Names(v), Pre(Long.names(v, Nil{}))):
  ({==}, ({==}, names.sub(v, Nil{}, Nil{}, Unit{})))

# Nodes
# -----

def name.big(+l: Nat) -> {Nat.is_le(19n, Nat.add(l, Nat.mul(71n, 1n+l))) == True{} : Bool}:
  L.lin([l, Nat.mul(52n, 1n+l)], L.C{19n}, L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}}}}}}}}}}}}}}}}}}}}, [], Unit{}, {==})

def Room24(+t: Bk.Term, +r: N.Keys()) -> Data:
  {Nat.is_le(3n+Cost(Long.names(t, r)), Nat.add(M.Size(t), Cost(r))) == True{} : Bool}

def lab.room24(k: N.Key(), +r: N.Keys()) -> Room24(Bk.Term.Lab{k}, r):
  match k:
    case Nil{}:
      M.room.one(M.Size(Bk.Term.Lab{Nil{}}), Cost(r), M.size.least(Bk.Term.Lab{Nil{}}))
    case Con{+c, +rest}:
      +l = List.length(&2, Word(8n), rest)
      +w = Nat.add(l, Nat.mul(71n, 1n+l))
      L.lin([w, Cost(r)], L.P{L.C{27n}, L.V{1n}}, L.P{L.P{L.C{8n}, L.V{0n}}, L.V{1n}}, [L.F{L.C{19n}, L.V{0n}}], (name.big(l), Unit{}), {==})

def mat.room24(k: N.Key(), +m2: N.Keys(), +a: Nat, +c1: Nat, +b: Nat, +cr: Nat, h: {Nat.is_le(3n+Cost(m2), Nat.add(a, c1)) == True{} : Bool}, g: {Nat.is_le(3n+c1, Nat.add(b, cr)) == True{} : Bool}) ->
  {Nat.is_le(3n+Cost(Long.mat(k, m2)), Nat.add(Nat.add(6n, Nat.add(Pg.Form.size.name(k), Nat.add(a, b))), cr)) == True{} : Bool}:
  match k:
    case Nil{}:
      L.lin([Cost(m2), a, c1, b, cr], L.P{L.C{3n}, L.V{0n}}, L.P{L.P{L.C{9n}, L.P{L.V{1n}, L.V{3n}}}, L.V{4n}}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.P{L.C{3n}, L.V{2n}}, L.P{L.V{3n}, L.V{4n}}}], (h, (g, Unit{})), {==})
    case Con{+c, +rest}:
      +l = List.length(&2, Word(8n), rest)
      +w = Nat.add(l, Nat.mul(71n, 1n+l))
      L.lin([Cost(m2), a, c1, b, cr, w], L.P{L.C{27n}, L.V{0n}}, L.P{L.P{L.C{10n}, L.P{L.V{5n}, L.P{L.V{1n}, L.V{3n}}}}, L.V{4n}}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.P{L.C{3n}, L.V{2n}}, L.P{L.V{3n}, L.V{4n}}}, L.F{L.C{19n}, L.V{5n}}], (h, (g, (name.big(l), Unit{}))), {==})

def room24(t: Bk.Term, +r: N.Keys()) -> Room24(t, r):
  match t:
    case Bk.Term.Var{+i}:
      M.room.one(M.Size(Bk.Term.Var{i}), Cost(r), M.size.least(Bk.Term.Var{i}))
    case Bk.Term.Ref{+k}:
      M.room.one(M.Size(Bk.Term.Ref{k}), Cost(r), M.size.least(Bk.Term.Ref{k}))
    case Bk.Term.Efq{}:
      M.room.one(M.Size(Bk.Term.Efq{}), Cost(r), M.size.least(Bk.Term.Efq{}))
    case Bk.Term.Rfl{}:
      M.room.one(M.Size(Bk.Term.Rfl{}), Cost(r), M.size.least(Bk.Term.Rfl{}))
    case Bk.Term.Typ{+q}:
      M.room.one(M.Size(Bk.Term.Typ{q}), Cost(r), M.size.least(Bk.Term.Typ{q}))
    case Bk.Term.Enu{+ks}:
      M.room.one(M.Size(Bk.Term.Enu{ks}), Cost(r), M.size.least(Bk.Term.Enu{ks}))
    case Bk.Term.All{+a, +b, +c}:
      M.room.one(M.Size(Bk.Term.All{a, b, c}), Cost(r), M.size.least(Bk.Term.All{a, b, c}))
    case Bk.Term.Sig{+a, +b, +c}:
      M.room.one(M.Size(Bk.Term.Sig{a, b, c}), Cost(r), M.size.least(Bk.Term.Sig{a, b, c}))
    case Bk.Term.Eql{+a, +b, +c}:
      M.room.one(M.Size(Bk.Term.Eql{a, b, c}), Cost(r), M.size.least(Bk.Term.Eql{a, b, c}))
    case Bk.Term.Lab{+k}:
      lab.room24(k, r)
    case Bk.Term.Ann{+x, +U}:
      +a = M.Size(x)
      +b = M.Size(U)
      +l = Cost(Long.names(x, r))
      +s = Cost(r)
      L.lin([a, b, l, s], L.P{L.C{3n}, L.V{2n}}, L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}, [L.F{L.P{L.C{3n}, L.V{2n}}, L.P{L.V{0n}, L.V{3n}}}], (room24(x, r), Unit{}), {==})
    case Bk.Term.Lam{_, +x}:
      M.room.up(8n, 3n+Cost(Long.names(x, r)), M.Size(x), Cost(r), room24(x, r))
    case Bk.Term.Prj{+x}:
      M.room.up(4n, 3n+Cost(Long.names(x, r)), M.Size(x), Cost(r), room24(x, r))
    case Bk.Term.Let{_, +v, +f}:
      +m = Long.names(f, r)
      M.room.two(9n, Cost(Long.names(v, m)), M.Size(v), Cost(m), M.Size(f), Cost(r), room24(v, m), room24(f, r))
    case Bk.Term.Min{+a, +b}:
      +m = Long.names(b, r)
      M.room.two(5n, Cost(Long.names(a, m)), M.Size(a), Cost(m), M.Size(b), Cost(r), room24(a, m), room24(b, r))
    case Bk.Term.App{_, +f, +x}:
      +m = Long.names(x, r)
      M.room.two(9n, Cost(Long.names(f, m)), M.Size(f), Cost(m), M.Size(x), Cost(r), room24(f, m), room24(x, r))
    case Bk.Term.Tup{_, +a, +b}:
      +m = Long.names(b, r)
      M.room.two(9n, Cost(Long.names(a, m)), M.Size(a), Cost(m), M.Size(b), Cost(r), room24(a, m), room24(b, r))
    case Bk.Term.Rwt{+x, +U, +y}:
      +m1 = Long.names(y, r)
      +a = M.Size(x)
      +b = M.Size(U)
      +c = M.Size(y)
      +l = Cost(Long.names(x, m1))
      +m = Cost(m1)
      +s = Cost(r)
      L.lin([a, b, c, l, m, s], L.P{L.C{3n}, L.V{3n}}, L.P{L.P{L.C{6n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{5n}}, [L.F{L.P{L.C{3n}, L.V{3n}}, L.P{L.V{0n}, L.V{4n}}}, L.F{L.P{L.C{3n}, L.V{4n}}, L.P{L.V{2n}, L.V{5n}}}], (room24(x, m1), (room24(y, r), Unit{})), {==})
    case Bk.Term.Mat{+k, +x, +y}:
      +m1 = Long.names(y, r)
      mat.room24(k, Long.names(x, m1), M.Size(x), Cost(m1), M.Size(y), Cost(r), room24(x, m1), room24(y, r))

# FACT: a body has 24 nodes for each of its long names
def long.cost(+v: Bk.Term) -> {Nat.is_le(3n+Cost(Long.names(v, Nil{})), M.Size(v)) == True{} : Bool}:
  %K.add.zero(M.Size(v)) : {Nat.is_le(3n+Cost(Long.names(v, Nil{})), _) == True{} : Bool}
  room24(v, Nil{})
