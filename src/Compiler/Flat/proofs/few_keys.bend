# flat: the names of the labels of an object
# ==========================================
#
# When the codes of an object name only labels of xs (few_object.bend), each name in its table
# of labels is one of xs (Keys): a new label puts its own name in the table.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Names/impl.bend as Nm
import ../../Link/impl.bend as Lk
import ../../Link/proofs/toks.bend as Tk
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/labels_out.bend as Lo
import ../../Link/proofs/labels_obj.bend as La
import ../../../Book/impl.bend as Bk
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Select/impl.bend as Sl
import ../impl.bend as Fa
import ./few_names.bend as N
import ./few_object.bend as Fb
import ./few_select.bend as S
import ./few_flat.bend as F
import ./few_code.bend as C
import ./few_defs.bend as D
import ./few_terms.bend as T
import ./few.bend as Fe
import ./few_sums.bend as M
import ../../../Shared/shared.bend as Sd

# Tables
# ------

# each name of the table t is in xs
def Keys(t: N.Tab(), +xs: N.Keys()) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, +k, _, lo, hi}:
      K.P2(N.In(xs, k), K.P2(Keys(lo, xs), Keys(hi, xs)))

def keys.same(-t: N.Tab(), -u: N.Tab(), +xs: N.Keys(), e: {u == t : N.Tab()}, g: Keys(t, xs)) -> Keys(u, xs):
  %Equal.sym(N.Tab(), u, t, e) : Keys(_, xs)
  g

def keys.if(has: Bool, zero: Bool, +i: U32, +j: N.Key(), +u: Maybe<&2, Ob.Place>, +lo: N.Tab(), +hi: N.Tab(), +b: U32, +h: U32, +k: N.Key(), +v: Maybe<&2, Ob.Place>, +xs: N.Keys(), gj: N.In(xs, j), glo: Keys(lo, xs), ghi: Keys(hi, xs),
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
def keys.put(t: N.Tab(), +b: U32, +h: U32, +k: N.Key(), +v: Maybe<&2, Ob.Place>, +xs: N.Keys(), +hk: N.In(xs, k), +g: Keys(t, xs)) -> Keys(Nm.Trie.put(Ob.Place, t, b, h, k, v), xs):
  match t:
    case Nm.Trie.empty{}:
      (hk, (Unit{}, Unit{}))
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      +gj = {K.p2.fst(N.In(xs, j), K.P2(Keys(lo, xs), Keys(hi, xs)), g) : N.In(xs, j)}
      +r = {K.p2.snd(N.In(xs, j), K.P2(Keys(lo, xs), Keys(hi, xs)), g) : K.P2(Keys(lo, xs), Keys(hi, xs))}
      +glo = {K.p2.fst(Keys(lo, xs), Keys(hi, xs), r) : Keys(lo, xs)}
      +ghi = {K.p2.snd(Keys(lo, xs), Keys(hi, xs), r) : Keys(hi, xs)}
      keys.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, lo, hi, b, h, k, v, xs, gj, glo, ghi, keys.put(lo, U32.shr(b), h, k, v, xs, hk, glo), keys.put(hi, U32.shr(b), h, k, v, xs, hk, ghi))

def keys.add.if(p: Maybe<&2, Ob.Place>, +k: N.Key(), +t: N.Tab(), +xs: N.Keys(), h: N.In(xs, k), g: Keys(t, xs)) -> Keys(Lo.Added.t(Ob.Table.add.if(p, Nm.Name.hash(k), k, t)), xs):
  match p:
    case Some{_}:
      g
    case None{}:
      keys.put(t, Nm.Name.hash(k), Nm.Name.hash(k), k, Some{Ob.Table.free(t, Nm.Name.hash(k))}, xs, h, g)

def keys.add(+k: N.Key(), +t: N.Tab(), +xs: N.Keys(), h: N.In(xs, k), g: Keys(t, xs)) -> Keys(Lo.Added.t(Ob.Table.add(k, t)), xs):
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
def keys.sub(t: N.Tab(), +xs: N.Keys(), +ys: N.Keys(), +s: N.Sub(xs, ys), +g: Keys(t, xs)) -> Keys(t, ys):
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
def Lab(+bs: C.Bks()) -> N.Tab():
  Lk.Obj.labels(Ob.Obj.of(Sl.Blocks.each(bs)))

def obj.keys(+bs: C.Bks(), +xs: N.Keys(), +ys: N.Keys(), +m: Nat, h: C.Few(bs, xs, m), s: N.Sub(xs, ys)) -> Keys(Lab(bs), ys):
  (i, _) = h
  keys.sub(Lab(bs), xs, ys, s, of.keys(Sl.Blocks.each(bs), xs, S.funs(bs, xs, i)))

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
