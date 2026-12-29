# flat: the labels of an object are those of its code
# ===================================================
#
# An object writes the code of each function as tokens (Link/proofs/toks.bend), and a token
# that names a label puts it in the table. So when the codes name only labels of xs (Only),
# the object has at most as many labels as xs has entries.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/flo.bend as Fo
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
    case Nil{}:
      Unit
    case Con{Em.Instr.ctor{+k, _, _}, rest}:
      K.P2(N.In(xs, k), Only(rest, xs))
    case Con{Em.Instr.kind{+k}, rest}:
      K.P2(N.In(xs, k), Only(rest, xs))
    case Con{Em.Instr.lab{+k}, rest}:
      K.P2(N.In(xs, k), Only(rest, xs))
    case Con{Em.Instr.if{a, b}, rest}:
      K.P2(Only(a, xs), K.P2(Only(b, xs), Only(rest, xs)))
    case Con{Em.Instr.when{a}, rest}:
      K.P2(Only(a, xs), Only(rest, xs))
    case Con{Em.Instr.loop{a}, rest}:
      K.P2(Only(a, xs), Only(rest, xs))
    case Con{_, rest}:
      Only(rest, xs)

def Bodies.only(es: List<&2, Em.Body>, +xs: N.Keys()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Em.Body{_, _, ps}, rest}:
      K.P2(Only(ps, xs), Bodies.only(rest, xs))

# Tokens
# ------

def Toks.only(ts: List<&2, Tk.Tok>, +xs: N.Keys()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{Tk.Tok.kind{+k}, rest}:
      K.P2(N.In(xs, k), Toks.only(rest, xs))
    case Con{Tk.Tok.kind_low{+k}, rest}:
      K.P2(N.In(xs, k), Toks.only(rest, xs))
    case Con{Tk.Tok.ctor{+k, _, _}, rest}:
      K.P2(N.In(xs, k), Toks.only(rest, xs))
    case Con{_, rest}:
      Toks.only(rest, xs)

def mask.only(m: Em.Mask, -ts: List<&2, Tk.Tok>, -xs: N.Keys(), g: Toks.only(ts, xs)) -> Toks.only(Tk.toks.mask(m, ts), xs):
  match m:
    case Em.Mask.none{}:
      g
    case Em.Mask.aligned{}:
      g
    case Em.Mask.high{}:
      g
    case Em.Mask.no_data{}:
      g
    case Em.Mask.no_u{}:
      g

def flo.only(js: List<&2, Fo.Is>, -t: U32, -ts: List<&2, Tk.Tok>, -xs: N.Keys(), g: Toks.only(ts, xs)) -> Toks.only(Tk.toks.flo(js, t, ts), xs):
  match js:
    case Nil{}:
      g
    case Con{Fo.Is.op{_}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.wrap{}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.from{}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.bits{}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.wide{}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.and{}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.less{}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.pick{}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.set{}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.tee{}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.get{}, rest}:
      flo.only(rest, t, ts, xs, g)
    case Con{Fo.Is.num{_, _}, rest}:
      flo.only(rest, t, ts, xs, g)

def jump.only(f: Nt.Fn, -ts: List<&2, Tk.Tok>, -xs: N.Keys(), g: Toks.only(ts, xs)) -> Toks.only(Tk.toks.fn(f, ts), xs):
  match f:
    case Nt.Fn.def{_, _, _}:
      g
    case Nt.Fn.rt{_}:
      g

def toks.only(ps: List<&2, Em.Instr>, +ts: List<&2, Tk.Tok>, +xs: N.Keys(), h: Only(ps, xs), g: Toks.only(ts, xs)) -> Toks.only(Tk.toks(ps, ts), xs):
  match ps:
    case Nil{}:
      g
    case Con{Em.Instr.op{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.i64{_, _}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.mask{+m}, +rest}:
      mask.only(m, Tk.toks(rest, ts), xs, toks.only(rest, ts, xs, h, g))
    case Con{Em.Instr.ctor{+k, _, _}, +rest}:
      (i, j) = h
      (i, toks.only(rest, ts, xs, j, g))
    case Con{Em.Instr.kind{+k}, +rest}:
      (i, j) = h
      (i, toks.only(rest, ts, xs, j, g))
    case Con{Em.Instr.lab{+k}, +rest}:
      (i, j) = h
      (i, toks.only(rest, ts, xs, j, g))
    case Con{Em.Instr.ref{_, _, _, _}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.i32{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.get{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.set{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.tee{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.reg{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.reg_set{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.load{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.store{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.load8{}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.store8{}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.grow{}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.call{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.br{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.jump{+f}, +rest}:
      jump.only(f, Tk.toks(rest, ts), xs, toks.only(rest, ts, xs, h, g))
    case Con{Em.Instr.goto{_}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.if{+a, +b}, +rest}:
      (i, h2) = h
      (j, k) = h2
      +t2 = Tk.B(11, Tk.toks(rest, ts))
      toks.only(a, Tk.B(5, Tk.toks(b, t2)), xs, i, toks.only(b, t2, xs, j, toks.only(rest, ts, xs, k, g)))
    case Con{Em.Instr.when{+a}, +rest}:
      (i, k) = h
      toks.only(a, Tk.B(11, Tk.toks(rest, ts)), xs, i, toks.only(rest, ts, xs, k, g))
    case Con{Em.Instr.loop{+a}, +rest}:
      (i, k) = h
      toks.only(a, Tk.B(11, Tk.toks(rest, ts)), xs, i, toks.only(rest, ts, xs, k, g))
    case Con{Em.Instr.flo{+o, +t}, +rest}:
      flo.only(Fo.Flo.code(o), t, Tk.toks(rest, ts), xs, toks.only(rest, ts, xs, h, g))
    case Con{Em.Instr.flat_grow{}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.flat_store{}, +rest}:
      toks.only(rest, ts, xs, h, g)
    case Con{Em.Instr.flat_load{}, +rest}:
      toks.only(rest, ts, xs, h, g)

def locals.only(ls: Maybe<&2, U32>, -ts: List<&2, Tk.Tok>, -xs: N.Keys(), g: Toks.only(ts, xs)) -> Toks.only(Oj.toks.locals(ls, ts), xs):
  match ls:
    case None{}:
      g
    case Some{_}:
      g

# Tables
# ------

def same(-t: Few.Tab(), -u: Few.Tab(), +xs: N.Keys(), e: {u == t : Few.Tab()}, g: Few.Fit(t, xs)) -> Few.Fit(u, xs):
  %Equal.sym(Few.Tab(), u, t, e) : Few.Fit(_, xs)
  g

def toks.fit(ts: List<&2, Tk.Tok>, +o: Ob.Out, +xs: N.Keys(), h: Toks.only(ts, xs), g: Few.Fit(Lo.Ls(o), xs)) -> Few.Fit(Lo.Ls(Tk.Toks.out(ts, o)), xs):
  match ts:
    case Nil{}:
      g
    case Con{Tk.Tok.byte{+b}, +rest}:
      +o2 = Ob.Out.byte(b, o)
      toks.fit(rest, o2, xs, h, same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.byte(b, o), g))
    case Con{Tk.Tok.uleb{+x}, +rest}:
      +o2 = Ob.Out.uleb(x, o)
      toks.fit(rest, o2, xs, h, same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.uleb.go(5n, x, o), g))
    case Con{Tk.Tok.sleb{+hi, +lo}, +rest}:
      +o2 = Ob.Out.sleb(hi, lo, o)
      toks.fit(rest, o2, xs, h, same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.sleb.go(10n, hi, lo, o), g))
    case Con{Tk.Tok.high{+hi}, +rest}:
      +o2 = Ob.Out.high(hi, o)
      toks.fit(rest, o2, xs, h, same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.high(hi, o), g))
    case Con{Tk.Tok.fn{+s, +k, +u}, +rest}:
      +o2 = Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o)
      toks.fit(rest, o2, xs, h, same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.def(s, k, p => Ob.Part.fn{s, p, u}, o), g))
    case Con{Tk.Tok.fn_low{+s, +k, +u}, +rest}:
      +o2 = Ob.Out.def(s, k, p => Ob.Part.fn_low{s, p, u}, o)
      toks.fit(rest, o2, xs, h, same(Lo.Ls(o), Lo.Ls(o2), xs, Lo.out.def(s, k, p => Ob.Part.fn_low{s, p, u}, o), g))
    case Con{Tk.Tok.kind{+k}, +rest}:
      (i, j) = h
      +o2 = Ob.Out.label(k, p => Ob.Part.kind{p}, o)
      toks.fit(rest, o2, xs, j, same(Lo.Added.t(Ob.Table.add(k, Lo.Ls(o))), Lo.Ls(o2), xs, Lo.out.label(k, p => Ob.Part.kind{p}, o), Few.add(k, Lo.Ls(o), xs, i, g)))
    case Con{Tk.Tok.kind_low{+k}, +rest}:
      (i, j) = h
      +o2 = Ob.Out.label(k, p => Ob.Part.kind_low{p}, o)
      toks.fit(rest, o2, xs, j, same(Lo.Added.t(Ob.Table.add(k, Lo.Ls(o))), Lo.Ls(o2), xs, Lo.out.label(k, p => Ob.Part.kind_low{p}, o), Few.add(k, Lo.Ls(o), xs, i, g)))
    case Con{Tk.Tok.ctor{+k, +flags, +lo}, +rest}:
      (i, j) = h
      +o2 = Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, o)
      toks.fit(rest, o2, xs, j, same(Lo.Added.t(Ob.Table.add(k, Lo.Ls(o))), Lo.Ls(o2), xs, Lo.out.label(k, p => Ob.Part.ctor{p, flags, lo}, o), Few.add(k, Lo.Ls(o), xs, i, g)))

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
    case Nil{}:
      g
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
    case Pl.Weight{f, _, _}:
      f

def Weight.labs(w: Pl.Weight) -> Nat:
  match w:
    case Pl.Weight{_, _, l}:
      l

def labs.table(o: Ob.Obj) -> {Weight.labs(Pla.Obj.weight(o)) == Pla.Table.size(Lk.Obj.labels(o)) : Nat}:
  match o:
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}}:
      {==}

# FACT: an object whose codes name only labels of xs has at most as many as xs
def labs(+fs: List<&2, Nt.Fun>, +xs: N.Keys(), h: Bodies.only(Oj.Funs.put(fs), xs)) -> {Nat.is_le(Weight.labs(Pla.Obj.weight(Ob.Obj.of(fs))), List.length(&2, N.Key(), xs)) == True{} : Bool}:
  +o = Ob.Obj.of(fs)
  %Equal.sym(Nat, Weight.labs(Pla.Obj.weight(o)), Pla.Table.size(Lk.Obj.labels(o)), labs.table(o)) : {Nat.is_le(_, List.length(&2, N.Key(), xs)) == True{} : Bool}
  Few.room(Lk.Obj.labels(o), xs, of.fit(fs, xs, h))

def Funs(o: Ob.Obj) -> Nat:
  Weight.funs(Pla.Obj.weight(o))

def funs.with(o: Ob.Out, -t: U32, -n: Nat, -z: Nat, -bs: List<&2, Ob.Body>) -> {Funs(Ob.Obj.with(o, t, n, z, bs)) == 1n+n : Nat}:
  match o:
    case Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}:
      {==}

def funs.add(b: Em.Body, o: Ob.Obj) -> {Funs(Ob.Obj.add(b, o)) == 1n+Funs(o) : Nat}:
  match b o:
    case Em.Body{+t, +ls, +ps} Ob.Obj{+n, +z, +bs, Ob.Tables{+a, +c, +d, +e}}:
      funs.with(Ob.Out.byte(11, Ob.Out.code(ps, Ob.Out.locals(ls, Ob.Out{0n, 0, Nil{}, 0n, Ob.Tables{a, c, d, e}}))), t, n, z, bs)

def funs.go(fs: List<&2, Nt.Fun>, +o: Ob.Obj) -> {Funs(Ob.Obj.funs(fs, o)) == Nat.add(List.length(&2, Nt.Fun, fs), Funs(o)) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +k = List.length(&2, Nt.Fun, rest)
      +o2 = Ob.Obj.add(Em.Fun.put(f), o)
      Equal.trans(Nat, Funs(Ob.Obj.funs(rest, o2)), Nat.add(k, Funs(o2)), 1n+Nat.add(k, Funs(o)), funs.go(rest, o2),
        (%Equal.sym(Nat, Funs(o2), 1n+Funs(o), funs.add(Em.Fun.put(f), o)) : {Nat.add(k, _) == 1n+Nat.add(k, Funs(o)) : Nat}; K.add.succ(k, Funs(o)) : {Nat.add(k, Funs(o2)) == 1n+Nat.add(k, Funs(o)) : Nat}))

# FACT: it has as many functions as it was made of
def funs(+fs: List<&2, Nt.Fun>) -> {Funs(Ob.Obj.of(fs)) == List.length(&2, Nt.Fun, fs) : Nat}:
  Equal.trans(Nat, Funs(Ob.Obj.of(fs)), Nat.add(List.length(&2, Nt.Fun, fs), 0n), List.length(&2, Nt.Fun, fs), funs.go(fs, Ob.Obj.empty()), K.add.zero(List.length(&2, Nt.Fun, fs)))
