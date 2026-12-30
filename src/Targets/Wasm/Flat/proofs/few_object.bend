# flat: the labels of an object are those of its code
# ===================================================
#
# An object writes the code of each function as tokens (Link/proofs/toks.bend), and a token
# that names a label puts it in the table. So when the codes name only labels of xs (Only),
# the object has at most as many labels as xs has entries.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Names/impl.bend as Nm
import ../../Link/impl.bend as Lk
import ../../Link/proofs/toks.bend as Tk
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/labels_out.bend as Lo
import ../../Link/proofs/labels_obj.bend as La
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/few_names.bend as N
import ./few_names.bend as Few
import ./plain.bend as Pla

# Codes
# -----

# each label that the code ps names is in xs
def Only(ps: List<&2, Em.Instr>, +xs: N.Keys()) -> Data:
  match ps:
    case Nil{}: Unit
    case Con{Em.Instr.ctor{+k, _, _}, rest}: K.P2(N.In(xs, k), Only(rest, xs))
    case Con{Em.Instr.kind{+k}, rest}: K.P2(N.In(xs, k), Only(rest, xs))
    case Con{Em.Instr.lab{+k}, rest}: K.P2(N.In(xs, k), Only(rest, xs))
    case Con{Em.Instr.if{a, b}, rest}: K.P2(Only(a, xs), K.P2(Only(b, xs), Only(rest, xs)))
    case Con{Em.Instr.when{a}, rest}: K.P2(Only(a, xs), Only(rest, xs))
    case Con{Em.Instr.loop{a}, rest}: K.P2(Only(a, xs), Only(rest, xs))
    case Con{_, rest}: Only(rest, xs)

def Bodies.only(es: List<&2, Em.Body>, +xs: N.Keys()) -> Data:
  match es:
    case Nil{}: Unit
    case Con{Em.Body{_, _, ps}, rest}: K.P2(Only(ps, xs), Bodies.only(rest, xs))

# Tokens
# ------

def Toks.only(ts: List<&2, Tk.Tok>, +xs: N.Keys()) -> Data:
  match ts:
    case Nil{}: Unit
    case Con{Tk.Tok.kind{+k}, rest}: K.P2(N.In(xs, k), Toks.only(rest, xs))
    case Con{Tk.Tok.kind_low{+k}, rest}: K.P2(N.In(xs, k), Toks.only(rest, xs))
    case Con{Tk.Tok.ctor{+k, _, _}, rest}: K.P2(N.In(xs, k), Toks.only(rest, xs))
    case Con{_, rest}: Toks.only(rest, xs)

def plain.tok(t: Tk.Tok, -ts: List<&2, Tk.Tok>, -xs: N.Keys(), hp: {Tk.Tok.is_plain(t) == True{} : Bool}, g: Toks.only(ts, xs)) -> Toks.only(Con{t, ts}, xs):
  match t:
    case Tk.Tok.byte{_}: g
    case Tk.Tok.uleb{_}: g
    case Tk.Tok.sleb{_, _}: g
    case Tk.Tok.high{_}: g
    case Tk.Tok.fn{_, _, _}: K.ff(Toks.only(ts, xs), hp)
    case Tk.Tok.kind{+k}: K.ff(K.P2(N.In(xs, k), Toks.only(ts, xs)), hp)
    case Tk.Tok.fn_low{_, _, _}: K.ff(Toks.only(ts, xs), hp)
    case Tk.Tok.kind_low{+k}: K.ff(K.P2(N.In(xs, k), Toks.only(ts, xs)), hp)
    case Tk.Tok.ctor{+k, _, _}: K.ff(K.P2(N.In(xs, k), Toks.only(ts, xs)), hp)

def plain.only(as: List<&2, Tk.Tok>, +bs: List<&2, Tk.Tok>, +xs: N.Keys(), +hp: {Tk.Toks.plain(as) == True{} : Bool}, g: Toks.only(bs, xs)) -> Toks.only(List.append(&2, Tk.Tok, as, bs), xs):
  match as:
    case Nil{}: g
    case Con{+t, +rest}:
      plain.tok(t, List.append(&2, Tk.Tok, rest, bs), xs, K.and.l(Tk.Tok.is_plain(t), Tk.Toks.plain(rest), hp),
        plain.only(rest, bs, xs, K.and.r(Tk.Tok.is_plain(t), Tk.Toks.plain(rest), hp), g))

def jump.only(f: Nt.Fn, -ts: List<&2, Tk.Tok>, -xs: N.Keys(), g: Toks.only(ts, xs)) -> Toks.only(Tk.toks.fn(f, ts), xs):
  match f:
    case Nt.Fn.def{_, _, _}: g
    case Nt.Fn.rt{_}: g

def pair.only(-A: Data, -B: Data, -C: Data, h: K.P2(A, B), f: B -> C) -> K.P2(A, C):
  (i, j) = h
  (i, f(j))

def Only.P(xs: N.Keys(), ps: List<&2, Em.Instr>) -> Type:
  @+ts: List<&2, Tk.Tok> -> Only(ps, xs) -> Toks.only(ts, xs) -> Toks.only(Tk.toks(ps, ts), xs)

def only.nil(+xs: N.Keys()) -> Only.P(xs, Nil{}):
  +ts => _ => g => g

def only.if.go(+xs: N.Keys(), +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +ts: List<&2, Tk.Tok>,
  ia: Only.P(xs, a), ib: Only.P(xs, b), ir: Only.P(xs, rest), h: Only(Con{Em.Instr.if{a, b}, rest}, xs), g: Toks.only(ts, xs)) -> Toks.only(Tk.toks(Con{Em.Instr.if{a, b}, rest}, ts), xs):
  (i, h2) = h
  (j, k) = h2
  +t2 = Tk.B(11, Tk.toks(rest, ts))
  ia(Tk.B(5, Tk.toks(b, t2)), i, ib(t2, j, ir(ts, k, g)))

def only.if(+xs: N.Keys(), +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>,
  ia: Only.P(xs, a), ib: Only.P(xs, b), ir: Only.P(xs, rest)) -> Only.P(xs, Con{Em.Instr.if{a, b}, rest}):
  +ts => h => g => only.if.go(xs, a, b, rest, ts, ia, ib, ir, h, g)

def only.blk(+xs: N.Keys(), +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +ts: List<&2, Tk.Tok>,
  ia: Only.P(xs, a), ir: Only.P(xs, rest), h: K.P2(Only(a, xs), Only(rest, xs)), g: Toks.only(ts, xs)) -> Toks.only(Tk.toks(a, Tk.B(11, Tk.toks(rest, ts))), xs):
  (i, k) = h
  ia(Tk.B(11, Tk.toks(rest, ts)), i, ir(ts, k, g))

def only.when(+xs: N.Keys(), +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>,
  ia: Only.P(xs, a), ir: Only.P(xs, rest)) -> Only.P(xs, Con{Em.Instr.when{a}, rest}):
  +ts => h => g => only.blk(xs, a, rest, ts, ia, ir, h, g)

def only.loop(+xs: N.Keys(), +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>,
  ia: Only.P(xs, a), ir: Only.P(xs, rest)) -> Only.P(xs, Con{Em.Instr.loop{a}, rest}):
  +ts => h => g => only.blk(xs, a, rest, ts, ia, ir, h, g)

def only.other(+xs: N.Keys(), +x: Em.Instr, +rest: List<&2, Em.Instr>, hb: {Tk.Instr.is_blk(x) == False{} : Bool},
  ir: Only.P(xs, rest)) -> Only.P(xs, Con{x, rest}):
  +ts => h => g =>
    Tk.Instr.plain(x, Data, z => Only(Con{z, rest}, xs), _ => Only(rest, xs),
      z => O => Only.P(xs, rest) -> O -> Toks.only(ts, xs) -> Toks.only(Tk.toks(Con{z, rest}, ts), xs), hb,
      +z => +as => hp => eq => ir0 => h0 => g0 => (%Equal.sym(List<&2, Tk.Tok>, Tk.toks(Con{z, rest}, ts), List.append(&2, Tk.Tok, as, Tk.toks(rest, ts)), eq(rest, ts)) : Toks.only(_, xs); plain.only(as, Tk.toks(rest, ts), xs, hp, ir0(ts, h0, g0))),
      {==},
      +k => +_ => +_ => ir0 => h0 => g0 => pair.only(N.In(xs, k), Only(rest, xs), Toks.only(Tk.toks(rest, ts), xs), h0, j => ir0(ts, j, g0)),
      +k => ir0 => h0 => g0 => pair.only(N.In(xs, k), Only(rest, xs), Toks.only(Tk.toks(rest, ts), xs), h0, j => ir0(ts, j, g0)),
      +k => ir0 => h0 => g0 => pair.only(N.In(xs, k), Only(rest, xs), Toks.only(Tk.toks(rest, ts), xs), h0, j => ir0(ts, j, g0)),
      +_ => +_ => +_ => +_ => ir0 => h0 => g0 => ir0(ts, h0, g0),
      +f => ir0 => h0 => g0 => jump.only(f, Tk.toks(rest, ts), xs, ir0(ts, h0, g0)))(ir, h, g)

def toks.only(ps: List<&2, Em.Instr>, +ts: List<&2, Tk.Tok>, +xs: N.Keys(), h: Only(ps, xs), g: Toks.only(ts, xs)) -> Toks.only(Tk.toks(ps, ts), xs):
  Tk.Code.ind(~N.Keys(), ~Only.P, ~only.nil, ~only.if, ~only.when, ~only.loop, ~only.other, xs, ps, ts, h, g)

def locals.only(ls: Maybe<&2, U32>, -ts: List<&2, Tk.Tok>, -xs: N.Keys(), g: Toks.only(ts, xs)) -> Toks.only(Oj.toks.locals(ls, ts), xs):
  match ls:
    case None{}: g
    case Some{_}: g

# Tables
# ------

def same(-t: Few.Tab(), -u: Few.Tab(), +xs: N.Keys(), e: {u == t : Few.Tab()}, g: Few.Fit(t, xs)) -> Few.Fit(u, xs):
  %Equal.sym(Few.Tab(), u, t, e) : Few.Fit(_, xs)
  g

def fit.lab(+k: N.Key(), -f: Ob.Place -> Ob.Part, +o: Ob.Out, +xs: N.Keys(), i: N.In(xs, k), g: Few.Fit(Lo.Ls(o), xs)) -> Few.Fit(Lo.Ls(Ob.Out.label(k, f, o)), xs):
  same(Lo.Added.t(Ob.Table.add(k, Lo.Ls(o))), Lo.Ls(Ob.Out.label(k, f, o)), xs, Lo.out.label(k, f, o), Few.add(k, Lo.Ls(o), xs, i, g))

def toks.fit(ts: List<&2, Tk.Tok>, +o: Ob.Out, +xs: N.Keys(), h: Toks.only(ts, xs), g: Few.Fit(Lo.Ls(o), xs)) -> Few.Fit(Lo.Ls(Tk.Toks.out(ts, o)), xs):
  match ts:
    case Nil{}: g
    case Con{Tk.Tok.byte{+b}, +rest}: toks.fit(rest, Ob.Out.byte(b, o), xs, h, same(Lo.Ls(o), Lo.Ls(Ob.Out.byte(b, o)), xs, Lo.out.byte(b, o), g))
    case Con{Tk.Tok.uleb{+x}, +rest}: toks.fit(rest, Ob.Out.uleb(x, o), xs, h, same(Lo.Ls(o), Lo.Ls(Ob.Out.uleb(x, o)), xs, Lo.out.uleb.go(5n, x, o), g))
    case Con{Tk.Tok.sleb{+hi, +lo}, +rest}: toks.fit(rest, Ob.Out.sleb(hi, lo, o), xs, h, same(Lo.Ls(o), Lo.Ls(Ob.Out.sleb(hi, lo, o)), xs, Lo.out.sleb.go(10n, hi, lo, o), g))
    case Con{Tk.Tok.high{+hi}, +rest}: toks.fit(rest, Ob.Out.high(hi, o), xs, h, same(Lo.Ls(o), Lo.Ls(Ob.Out.high(hi, o)), xs, Lo.out.high(hi, o), g))
    case Con{Tk.Tok.fn{+s, +k, +u}, +rest}:
      +o2 = Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o)
      toks.fit(rest, o2, xs, h, same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.def(s, k, p => Ob.Part.fn{s, p, u}, o), g))
    case Con{Tk.Tok.fn_low{+s, +k, +u}, +rest}:
      +o2 = Ob.Out.def(s, k, p => Ob.Part.fn_low{s, p, u}, o)
      toks.fit(rest, o2, xs, h, same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.def(s, k, p => Ob.Part.fn_low{s, p, u}, o), g))
    case Con{Tk.Tok.kind{+k}, +rest}:
      (i, j) = h
      toks.fit(rest, Ob.Out.label(k, p => Ob.Part.kind{p}, o), xs, j, fit.lab(k, p => Ob.Part.kind{p}, o, xs, i, g))
    case Con{Tk.Tok.kind_low{+k}, +rest}:
      (i, j) = h
      toks.fit(rest, Ob.Out.label(k, p => Ob.Part.kind_low{p}, o), xs, j, fit.lab(k, p => Ob.Part.kind_low{p}, o, xs, i, g))
    case Con{Tk.Tok.ctor{+k, +flags, +lo}, +rest}:
      (i, j) = h
      toks.fit(rest, Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, o), xs, j, fit.lab(k, p => Ob.Part.ctor{p, flags, lo}, o, xs, i, g))

# Objects
# -------

def add.fit(b: Em.Body, +o: Ob.Obj, +xs: N.Keys(), h: Bodies.only([b], xs), g: Few.Fit(Lk.Obj.labels(o), xs)) -> Few.Fit(Lk.Obj.labels(Ob.Obj.add(b, o)), xs):
  match b:
    case Em.Body{+t, +ls, +ps}:
      (i, _) = h
      +f = {Em.Body{t, ls, ps} : Em.Body}
      +s = Oj.Start(Oj.Obj.tabs(o))
      +ts = Tk.toks(ps, Tk.B(11, Nil{}))
      same(Lo.Ls(Tk.Toks.out(Oj.toks.fn(f), s)), Lk.Obj.labels(Ob.Obj.add(f, o)), xs, La.add.out(f, o),
        toks.fit(Oj.toks.fn(f), s, xs, locals.only(ls, ts, xs, toks.only(ps, Tk.B(11, Nil{}), xs, i, Unit{})), same(Lk.Obj.labels(o), Lo.Ls(s), xs, La.start.labs(o), g)))

def adds.fit(es: List<&2, Em.Body>, +o: Ob.Obj, +xs: N.Keys(), h: Bodies.only(es, xs), g: Few.Fit(Lk.Obj.labels(o), xs)) -> Few.Fit(Lk.Obj.labels(Oj.adds(es, o)), xs):
  match es:
    case Nil{}: g
    case Con{Em.Body{+t, +ls, +ps}, +rest}:
      (i, j) = h
      +b = {Em.Body{t, ls, ps} : Em.Body}
      adds.fit(rest, Ob.Obj.add(b, o), xs, j, add.fit(b, o, xs, (i, Unit{}), g))

def of.fit(+fs: List<&2, Nt.Fun>, +xs: N.Keys(), h: Bodies.only(Oj.Funs.put(fs), xs)) -> Few.Fit(Lk.Obj.labels(Ob.Obj.of(fs)), xs):
  %Equal.sym(Ob.Obj, Ob.Obj.of(fs), Oj.adds(Oj.Funs.put(fs), Ob.Obj.empty()), Oj.funs(fs, Ob.Obj.empty())) : Few.Fit(Lk.Obj.labels(_), xs)
  adds.fit(Oj.Funs.put(fs), Ob.Obj.empty(), xs, h, K.le.of_zero(Few.hits(xs, Nm.Trie.empty{})))

# What an object weighs
# ---------------------

def Weight.funs(w: Pl.Weight) -> Nat:
  match w:
    case Pl.Weight{f, _, _}: f

def Weight.labs(w: Pl.Weight) -> Nat:
  match w:
    case Pl.Weight{_, _, l}: l

def labs.table(o: Ob.Obj) -> {Weight.labs(Pla.Obj.weight(o)) == Pla.Table.size(Lk.Obj.labels(o)) : Nat}:
  match o:
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}}: {==}

# FACT: an object whose codes name only labels of xs has at most as many as xs
def labs(+fs: List<&2, Nt.Fun>, +xs: N.Keys(), h: Bodies.only(Oj.Funs.put(fs), xs)) -> {Nat.is_le(Weight.labs(Pla.Obj.weight(Ob.Obj.of(fs))), List.length(&2, N.Key(), xs)) == True{} : Bool}:
  +o = Ob.Obj.of(fs)
  %Equal.sym(Nat, Weight.labs(Pla.Obj.weight(o)), Pla.Table.size(Lk.Obj.labels(o)), labs.table(o)) : {Nat.is_le(_, List.length(&2, N.Key(), xs)) == True{} : Bool}
  Few.room(Lk.Obj.labels(o), xs, of.fit(fs, xs, h))

def Funs(o: Ob.Obj) -> Nat:
  Weight.funs(Pla.Obj.weight(o))

def funs.with(o: Ob.Out, -t: U32, -n: Nat, -z: Nat, -bs: List<&2, Ob.Body>) -> {Funs(Ob.Obj.with(o, t, n, z, bs)) == 1n+n : Nat}:
  match o:
    case Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}: {==}

def funs.add(b: Em.Body, o: Ob.Obj) -> {Funs(Ob.Obj.add(b, o)) == 1n+Funs(o) : Nat}:
  match b o:
    case Em.Body{+t, +ls, +ps} Ob.Obj{+n, +z, +bs, Ob.Tables{+a, +c, +d, +e}}:
      funs.with(Ob.Out.byte(11, Ob.Out.code(ps, Ob.Out.locals(ls, Ob.Out{0n, 0, Nil{}, 0n, Ob.Tables{a, c, d, e}}))), t, n, z, bs)

def funs.go(fs: List<&2, Nt.Fun>, +o: Ob.Obj) -> {Funs(Ob.Obj.funs(fs, o)) == Nat.add(List.length(&2, Nt.Fun, fs), Funs(o)) : Nat}:
  match fs:
    case Nil{}: {==}
    case Con{+f, +rest}:
      +k = List.length(&2, Nt.Fun, rest)
      +o2 = Ob.Obj.add(Em.Fun.put(f), o)
      Equal.trans(Nat, Funs(Ob.Obj.funs(rest, o2)), Nat.add(k, Funs(o2)), 1n+Nat.add(k, Funs(o)), funs.go(rest, o2),
        (%Equal.sym(Nat, Funs(o2), 1n+Funs(o), funs.add(Em.Fun.put(f), o)) : {Nat.add(k, _) == 1n+Nat.add(k, Funs(o)) : Nat}; K.add.succ(k, Funs(o)) : {Nat.add(k, Funs(o2)) == 1n+Nat.add(k, Funs(o)) : Nat}))

# FACT: it has as many functions as it was made of
def funs(+fs: List<&2, Nt.Fun>) -> {Funs(Ob.Obj.of(fs)) == List.length(&2, Nt.Fun, fs) : Nat}:
  Equal.trans(Nat, Funs(Ob.Obj.of(fs)), Nat.add(List.length(&2, Nt.Fun, fs), 0n), List.length(&2, Nt.Fun, fs), funs.go(fs, Ob.Obj.empty()), K.add.zero(List.length(&2, Nt.Fun, fs)))
