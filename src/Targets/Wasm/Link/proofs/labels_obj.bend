# Link: the object of some functions has the labels of their codes
# ================================================================
#
# From the tokens of a code (labels_out.bend) to the code (names), and from one function to
# all functions of an object (adds.it), also of that of the runtime.

import Base
import ../../Emit/impl.bend as Em
import ../../shared/flo.bend as Fo
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ./table.bend as Tb
import ./toks.bend as Tk
import ./object.bend as Oj
import ./bodies.bend as Bo
import ./labels_out.bend as Lo

# Codes
# -----

# the table u has each label that the code xs names
def Names(xs: List<&2, Em.Instr>, +u: Tb.Tab()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Em.Instr.ctor{+k, _, _}, rest}:
      K.P2(Lo.In(u, k), Names(rest, u))
    case Con{Em.Instr.kind{+k}, rest}:
      K.P2(Lo.In(u, k), Names(rest, u))
    case Con{Em.Instr.lab{+k}, rest}:
      K.P2(Lo.In(u, k), Names(rest, u))
    case Con{Em.Instr.if{a, b}, rest}:
      K.P2(Names(a, u), K.P2(Names(b, u), Names(rest, u)))
    case Con{Em.Instr.when{a}, rest}:
      K.P2(Names(a, u), Names(rest, u))
    case Con{Em.Instr.loop{a}, rest}:
      K.P2(Names(a, u), Names(rest, u))
    case Con{_, rest}:
      Names(rest, u)

def mask(m: Em.Mask, -ts: List<&2, Tk.Tok>, -u: Tb.Tab(), h: Lo.Toks.in(Tk.toks.mask(m, ts), u)) -> Lo.Toks.in(ts, u):
  match m:
    case Em.Mask.none{}:
      (_, r) = h
      r
    case Em.Mask.aligned{}:
      (_, r) = h
      r
    case Em.Mask.high{}:
      (_, a) = h
      (_, b) = a
      (_, c) = b
      (_, d) = c
      (_, r) = d
      r
    case Em.Mask.no_data{}:
      (_, a) = h
      (_, b) = a
      (_, c) = b
      (_, d) = c
      (_, e) = d
      (_, r) = e
      r
    case Em.Mask.no_u{}:
      (_, a) = h
      (_, b) = a
      (_, c) = b
      (_, d) = c
      (_, e) = d
      (_, r) = e
      r

def flo(js: List<&2, Fo.Is>, -t: U32, -ts: List<&2, Tk.Tok>, -u: Tb.Tab(), h: Lo.Toks.in(Tk.toks.flo(js, t, ts), u)) -> Lo.Toks.in(ts, u):
  match js:
    case Nil{}:
      h
    case Con{Fo.Is.op{_}, rest}:
      (_, r) = h
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.wrap{}, rest}:
      (_, r) = h
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.from{}, rest}:
      (_, r) = h
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.bits{}, rest}:
      (_, r) = h
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.wide{}, rest}:
      (_, r) = h
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.and{}, rest}:
      (_, r) = h
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.less{}, rest}:
      (_, r) = h
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.pick{}, rest}:
      (_, r) = h
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.set{}, rest}:
      (_, a) = h
      (_, r) = a
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.tee{}, rest}:
      (_, a) = h
      (_, r) = a
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.get{}, rest}:
      (_, a) = h
      (_, r) = a
      flo(rest, t, ts, u, r)
    case Con{Fo.Is.num{_, _}, rest}:
      (_, a) = h
      (_, r) = a
      flo(rest, t, ts, u, r)

def fn(f: Nt.Fn, -ts: List<&2, Tk.Tok>, -u: Tb.Tab(), h: Lo.Toks.in(Tk.toks.fn(f, ts), u)) -> Lo.Toks.in(ts, u):
  match f:
    case Nt.Fn.def{_, _, _}:
      (_, r) = h
      r
    case Nt.Fn.rt{_}:
      (_, r) = h
      r

def tail(-t: Tk.Tok, -ts: List<&2, Tk.Tok>, -u: Tb.Tab(), h: Lo.Toks.in(Con{t, ts}, u)) -> Lo.Toks.in(ts, u):
  (_, r) = h
  r

# what comes after the tokens of a code
def later(xs: List<&2, Em.Instr>, +ts: List<&2, Tk.Tok>, +u: Tb.Tab(), h: Lo.Toks.in(Tk.toks(xs, ts), u)) -> Lo.Toks.in(ts, u):
  match xs:
    case Nil{}:
      h
    case Con{Em.Instr.op{_}, +rest}:
      (_, r) = h
      later(rest, ts, u, r)
    case Con{Em.Instr.i64{_, _}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.mask{+m}, +rest}:
      (_, a) = h
      later(rest, ts, u, mask(m, Tk.toks(rest, ts), u, a))
    case Con{Em.Instr.ctor{_, _, _}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.kind{_}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.lab{_}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      later(rest, ts, u, r)
    case Con{Em.Instr.ref{_, _, _, _}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      later(rest, ts, u, r)
    case Con{Em.Instr.i32{_}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.get{_}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.set{_}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.tee{_}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.reg{_}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.reg_set{_}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.load{_}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      later(rest, ts, u, r)
    case Con{Em.Instr.store{_}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      later(rest, ts, u, r)
    case Con{Em.Instr.load8{}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      later(rest, ts, u, r)
    case Con{Em.Instr.store8{}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      later(rest, ts, u, r)
    case Con{Em.Instr.grow{}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.call{_}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.br{_}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.jump{+f}, +rest}:
      (_, a) = h
      later(rest, ts, u, fn(f, Tk.toks(rest, ts), u, a))
    case Con{Em.Instr.goto{_}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      later(rest, ts, u, r)
    case Con{Em.Instr.if{+a, +b}, +rest}:
      (_, h1) = h
      (_, h2) = h1
      later(rest, ts, u, tail(Tk.Tok.byte{11}, Tk.toks(rest, ts), u, later(b, Tk.B(11, Tk.toks(rest, ts)), u, tail(Tk.Tok.byte{5}, Tk.toks(b, Tk.B(11, Tk.toks(rest, ts))), u, later(a, Tk.B(5, Tk.toks(b, Tk.B(11, Tk.toks(rest, ts)))), u, h2)))))
    case Con{Em.Instr.when{+a}, +rest}:
      (_, h1) = h
      (_, h2) = h1
      later(rest, ts, u, tail(Tk.Tok.byte{11}, Tk.toks(rest, ts), u, later(a, Tk.B(11, Tk.toks(rest, ts)), u, h2)))
    case Con{Em.Instr.loop{+a}, +rest}:
      (_, h1) = h
      (_, h2) = h1
      later(rest, ts, u, tail(Tk.Tok.byte{11}, Tk.toks(rest, ts), u, later(a, Tk.B(11, Tk.toks(rest, ts)), u, h2)))
    case Con{Em.Instr.flo{+o, +t}, +rest}:
      later(rest, ts, u, flo(Fo.Flo.code(o), t, Tk.toks(rest, ts), u, h))
    case Con{Em.Instr.flat_grow{}, +rest}:
      (_, a) = h
      (_, r) = a
      later(rest, ts, u, r)
    case Con{Em.Instr.flat_store{}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, c) = b
      (_, r) = c
      later(rest, ts, u, r)
    case Con{Em.Instr.flat_load{}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, c) = b
      (_, r) = c
      later(rest, ts, u, r)

# the labels of a code are those of its tokens
def names(xs: List<&2, Em.Instr>, +ts: List<&2, Tk.Tok>, +u: Tb.Tab(), +h: Lo.Toks.in(Tk.toks(xs, ts), u)) -> Names(xs, u):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Em.Instr.op{_}, +rest}:
      (_, r) = h
      names(rest, ts, u, r)
    case Con{Em.Instr.i64{_, _}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.mask{+m}, +rest}:
      (_, a) = h
      names(rest, ts, u, mask(m, Tk.toks(rest, ts), u, a))
    case Con{Em.Instr.ctor{_, _, _}, +rest}:
      (_, a) = h
      (i, r) = a
      (i, names(rest, ts, u, r))
    case Con{Em.Instr.kind{_}, +rest}:
      (_, a) = h
      (i, r) = a
      (i, names(rest, ts, u, r))
    case Con{Em.Instr.lab{_}, +rest}:
      (_, a) = h
      (i, b) = a
      (_, r) = b
      (i, names(rest, ts, u, r))
    case Con{Em.Instr.ref{_, _, _, _}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      names(rest, ts, u, r)
    case Con{Em.Instr.i32{_}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.get{_}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.set{_}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.tee{_}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.reg{_}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.reg_set{_}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.load{_}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      names(rest, ts, u, r)
    case Con{Em.Instr.store{_}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      names(rest, ts, u, r)
    case Con{Em.Instr.load8{}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      names(rest, ts, u, r)
    case Con{Em.Instr.store8{}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      names(rest, ts, u, r)
    case Con{Em.Instr.grow{}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.call{_}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.br{_}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.jump{+f}, +rest}:
      (_, a) = h
      names(rest, ts, u, fn(f, Tk.toks(rest, ts), u, a))
    case Con{Em.Instr.goto{_}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      names(rest, ts, u, r)
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +t1 = Tk.B(11, Tk.toks(rest, ts))
      +t2 = Tk.B(5, Tk.toks(b, t1))
      +t3 = Tk.toks(a, t2)
      +h2 = {tail(Tk.Tok.byte{126}, t3, u, tail(Tk.Tok.byte{4}, Tk.B(126, t3), u, h)) : Lo.Toks.in(t3, u)}
      +h4 = {tail(Tk.Tok.byte{5}, Tk.toks(b, t1), u, later(a, t2, u, h2)) : Lo.Toks.in(Tk.toks(b, t1), u)}
      (names(a, t2, u, h2), (names(b, t1, u, h4), names(rest, ts, u, tail(Tk.Tok.byte{11}, Tk.toks(rest, ts), u, later(b, t1, u, h4)))))
    case Con{Em.Instr.when{+a}, +rest}:
      +t1 = Tk.B(11, Tk.toks(rest, ts))
      +t3 = Tk.toks(a, t1)
      +h2 = {tail(Tk.Tok.byte{64}, t3, u, tail(Tk.Tok.byte{4}, Tk.B(64, t3), u, h)) : Lo.Toks.in(t3, u)}
      (names(a, t1, u, h2), names(rest, ts, u, tail(Tk.Tok.byte{11}, Tk.toks(rest, ts), u, later(a, t1, u, h2))))
    case Con{Em.Instr.loop{+a}, +rest}:
      +t1 = Tk.B(11, Tk.toks(rest, ts))
      +t3 = Tk.toks(a, t1)
      +h2 = {tail(Tk.Tok.byte{126}, t3, u, tail(Tk.Tok.byte{3}, Tk.B(126, t3), u, h)) : Lo.Toks.in(t3, u)}
      (names(a, t1, u, h2), names(rest, ts, u, tail(Tk.Tok.byte{11}, Tk.toks(rest, ts), u, later(a, t1, u, h2))))
    case Con{Em.Instr.flo{+o, +t}, +rest}:
      names(rest, ts, u, flo(Fo.Flo.code(o), t, Tk.toks(rest, ts), u, h))
    case Con{Em.Instr.flat_grow{}, +rest}:
      (_, a) = h
      (_, r) = a
      names(rest, ts, u, r)
    case Con{Em.Instr.flat_store{}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, c) = b
      (_, r) = c
      names(rest, ts, u, r)
    case Con{Em.Instr.flat_load{}, +rest}:
      (_, a) = h
      (_, b) = a
      (_, c) = b
      (_, r) = c
      names(rest, ts, u, r)

def locals(ls: Maybe<&2, U32>, -ts: List<&2, Tk.Tok>, -u: Tb.Tab(), h: Lo.Toks.in(Oj.toks.locals(ls, ts), u)) -> Lo.Toks.in(ts, u):
  match ls:
    case None{}:
      (_, r) = h
      r
    case Some{_}:
      (_, a) = h
      (_, b) = a
      (_, r) = b
      r

# those of the code of a function
def body(b: Em.Body, +u: Tb.Tab(), h: Lo.Toks.in(Oj.toks.fn(b), u)) -> Names(Bo.Body.xs(b), u):
  match b:
    case Em.Body{_, +ls, +xs}:
      +ts = Tk.B(11, Nil{})
      names(xs, ts, u, locals(ls, Tk.toks(xs, ts), u, h))

# Objects
# -------

def with.labs(o: Ob.Out, -t: U32, -n: Nat, -z: Nat, -bs: List<&2, Ob.Body>) -> {Lk.Obj.labels(Ob.Obj.with(o, t, n, z, bs)) == Lo.Ls(o) : Tb.Tab()}:
  match o:
    case Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}:
      {==}

# what one more function does with the labels of an object
def add.out(b: Em.Body, o: Ob.Obj) -> {Lk.Obj.labels(Ob.Obj.add(b, o)) == Lo.Ls(Tk.Toks.out(Oj.toks.fn(b), Oj.Start(Oj.Obj.tabs(o)))) : Tb.Tab()}:
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +z, +bs, +tb}:
      +f = {Em.Body{t, ls, xs} : Em.Body}
      +a = Tk.Toks.out(Oj.toks.fn(f), Oj.Start(tb))
      +c = Oj.Body.out(f, Oj.Start(tb))
      Equal.trans(Tb.Tab(), Lk.Obj.labels(Ob.Obj.with(c, t, n, z, bs)), Lo.Ls(c), Lo.Ls(a), with.labs(c, t, n, z, bs), Equal.cong(Ob.Out, Tb.Tab(), x => Lo.Ls(x), c, a, Equal.sym(Ob.Out, a, c, Oj.out.fn(f, Oj.Start(tb)))))

def start.labs(o: Ob.Obj) -> {Lo.Ls(Oj.Start(Oj.Obj.tabs(o))) == Lk.Obj.labels(o) : Tb.Tab()}:
  match o:
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}}:
      {==}

def add.keep(+b: Em.Body, +o: Ob.Obj, +k: Tb.Key(), h: Lo.In(Lk.Obj.labels(o), k)) -> Lo.In(Lk.Obj.labels(Ob.Obj.add(b, o)), k):
  +s = Oj.Start(Oj.Obj.tabs(o))
  +ts = Oj.toks.fn(b)
  Lo.same(Lo.Ls(Tk.Toks.out(ts, s)), Lk.Obj.labels(Ob.Obj.add(b, o)), k, add.out(b, o), Lo.toks.keep(ts, s, k, Lo.same(Lk.Obj.labels(o), Lo.Ls(s), k, start.labs(o), h)))

def add.it(+b: Em.Body, +o: Ob.Obj) -> Lo.Toks.in(Oj.toks.fn(b), Lk.Obj.labels(Ob.Obj.add(b, o))):
  +s = Oj.Start(Oj.Obj.tabs(o))
  +ts = Oj.toks.fn(b)
  %Equal.sym(Tb.Tab(), Lk.Obj.labels(Ob.Obj.add(b, o)), Lo.Ls(Tk.Toks.out(ts, s)), add.out(b, o)) : Lo.Toks.in(ts, _)
  Lo.toks.it(ts, s)

def adds.keep(es: List<&2, Em.Body>, +o: Ob.Obj, +k: Tb.Key(), h: Lo.In(Lk.Obj.labels(o), k)) -> Lo.In(Lk.Obj.labels(Oj.adds(es, o)), k):
  match es:
    case Nil{}:
      h
    case Con{+b, +rest}:
      adds.keep(rest, Ob.Obj.add(b, o), k, add.keep(b, o, k, h))

def tok.adds(t: Tk.Tok, +es: List<&2, Em.Body>, +o: Ob.Obj, h: Lo.Tok.in(t, Lk.Obj.labels(o))) -> Lo.Tok.in(t, Lk.Obj.labels(Oj.adds(es, o))):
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
      adds.keep(es, o, j, h)
    case Tk.Tok.kind_low{+j}:
      adds.keep(es, o, j, h)
    case Tk.Tok.ctor{+j, _, _}:
      adds.keep(es, o, j, h)

def toks.adds(ts: List<&2, Tk.Tok>, +es: List<&2, Em.Body>, +o: Ob.Obj, h: Lo.Toks.in(ts, Lk.Obj.labels(o))) -> Lo.Toks.in(ts, Lk.Obj.labels(Oj.adds(es, o))):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      (a, b) = h
      (tok.adds(t, es, o, a), toks.adds(rest, es, o, b))

# the table u has the labels of the functions es
def Codes(es: List<&2, Em.Body>, +u: Tb.Tab()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Names(Bo.Body.xs(b), u), Codes(rest, u))

# also when more functions come after them
def adds.it(es: List<&2, Em.Body>, +more: List<&2, Em.Body>, +o: Ob.Obj) -> Codes(es, Lk.Obj.labels(Oj.adds(more, Oj.adds(es, o)))):
  match es:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      +o1 = Ob.Obj.add(b, o)
      +o2 = Oj.adds(rest, o1)
      (body(b, Lk.Obj.labels(Oj.adds(more, o2)), toks.adds(Oj.toks.fn(b), more, o2, toks.adds(Oj.toks.fn(b), rest, o1, add.it(b, o)))), adds.it(rest, more, o1))

# Programs
# --------

# FACT: the object of a home has the labels of its functions
def home(+fs: List<&2, Nt.Fun>) -> Codes(Oj.Funs.put(fs), Lk.Obj.labels(Ob.Obj.of(fs))):
  %Equal.sym(Ob.Obj, Ob.Obj.of(fs), Oj.adds(Oj.Funs.put(fs), Ob.Obj.empty()), Oj.funs(fs, Ob.Obj.empty())) : Codes(Oj.Funs.put(fs), Lk.Obj.labels(_))
  adds.it(Oj.Funs.put(fs), Nil{}, Ob.Obj.empty())

def adds.app(xs: List<&2, Em.Body>, +ys: List<&2, Em.Body>, +o: Ob.Obj) -> {Oj.adds(List.append(&2, Em.Body, xs, ys), o) == Oj.adds(ys, Oj.adds(xs, o)) : Ob.Obj}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      adds.app(rest, ys, Ob.Obj.add(b, o))

# what Lk.Runtime.with puts after the functions that start the program
def Exports() -> List<&2, Em.Body>:
  [Md.Export.alloc(), Md.Export.run(), Md.Export.save(), Md.Export.load()]

# FACT: the object of the runtime has the labels of the functions that start the program
def starts(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>) -> Codes(Oj.Funs.put(ss), Lk.Obj.labels(Lk.Runtime.with(Ob.Obj.of(rs), ss))):
  %Equal.sym(Ob.Obj, Ob.Obj.funs(ss, Ob.Obj.of(rs)), Oj.adds(Oj.Funs.put(ss), Ob.Obj.of(rs)), Oj.funs(ss, Ob.Obj.of(rs))) : Codes(Oj.Funs.put(ss), Lk.Obj.labels(Oj.adds(Exports(), _)))
  adds.it(Oj.Funs.put(ss), Exports(), Ob.Obj.of(rs))

# FACT: and those of the functions of the runtime
def helpers(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>) -> Codes(Oj.Funs.put(rs), Lk.Obj.labels(Lk.Runtime.with(Ob.Obj.of(rs), ss))):
  +gs = Oj.Funs.put(rs)
  +hs = Oj.Funs.put(ss)
  +o = Ob.Obj.empty()
  %Equal.sym(Ob.Obj, Ob.Obj.funs(ss, Ob.Obj.of(rs)), Oj.adds(hs, Ob.Obj.of(rs)), Oj.funs(ss, Ob.Obj.of(rs))) : Codes(gs, Lk.Obj.labels(Oj.adds(Exports(), _)))
  %Equal.sym(Ob.Obj, Ob.Obj.of(rs), Oj.adds(gs, o), Oj.funs(rs, o)) : Codes(gs, Lk.Obj.labels(Oj.adds(Exports(), Oj.adds(hs, _))))
  %adds.app(hs, Exports(), Oj.adds(gs, o)) : Codes(gs, Lk.Obj.labels(_))
  adds.it(gs, List.append(&2, Em.Body, hs, Exports()), o)
