# Link: the object of some functions has the labels of their codes
# ================================================================
#
# From the tokens of a code (labels_out.bend) to the code (names), and from one function to
# all functions of an object (adds.it), also of that of the runtime.

import Base
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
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
    case Nil{}: Unit
    case Con{Em.Instr.ctor{+k, _, _}, rest}: K.P2(Lo.In(u, k), Names(rest, u))
    case Con{Em.Instr.kind{+k}, rest}: K.P2(Lo.In(u, k), Names(rest, u))
    case Con{Em.Instr.lab{+k}, rest}: K.P2(Lo.In(u, k), Names(rest, u))
    case Con{Em.Instr.if{a, b}, rest}: K.P2(Names(a, u), K.P2(Names(b, u), Names(rest, u)))
    case Con{Em.Instr.when{a}, rest}: K.P2(Names(a, u), Names(rest, u))
    case Con{Em.Instr.loop{a}, rest}: K.P2(Names(a, u), Names(rest, u))
    case Con{_, rest}: Names(rest, u)

def plain.tok(t: Tk.Tok, -ts: List<&2, Tk.Tok>, -u: Tb.Tab(), hp: {Tk.Tok.is_plain(t) == True{} : Bool}, h: Lo.Toks.in(Con{t, ts}, u)) -> Lo.Toks.in(ts, u):
  match t:
    case Tk.Tok.byte{_}: (_, r) = h; r
    case Tk.Tok.uleb{_}: (_, r) = h; r
    case Tk.Tok.sleb{_, _}: (_, r) = h; r
    case Tk.Tok.high{_}: (_, r) = h; r
    case Tk.Tok.fn{_, _, _}: K.ff(Lo.Toks.in(ts, u), hp)
    case Tk.Tok.kind{_}: K.ff(Lo.Toks.in(ts, u), hp)
    case Tk.Tok.fn_low{_, _, _}: K.ff(Lo.Toks.in(ts, u), hp)
    case Tk.Tok.kind_low{_}: K.ff(Lo.Toks.in(ts, u), hp)
    case Tk.Tok.ctor{_, _, _}: K.ff(Lo.Toks.in(ts, u), hp)

def plain.drop(as: List<&2, Tk.Tok>, +bs: List<&2, Tk.Tok>, +u: Tb.Tab(), +hp: {Tk.Toks.plain(as) == True{} : Bool}, h: Lo.Toks.in(List.append(&2, Tk.Tok, as, bs), u)) -> Lo.Toks.in(bs, u):
  match as:
    case Nil{}: h
    case Con{+t, +rest}:
      plain.drop(rest, bs, u, K.and.r(Tk.Tok.is_plain(t), Tk.Toks.plain(rest), hp),
        plain.tok(t, List.append(&2, Tk.Tok, rest, bs), u, K.and.l(Tk.Tok.is_plain(t), Tk.Toks.plain(rest), hp), h))

def fn(f: Nt.Fn, -ts: List<&2, Tk.Tok>, -u: Tb.Tab(), h: Lo.Toks.in(Tk.toks.fn(f, ts), u)) -> Lo.Toks.in(ts, u):
  match f:
    case Nt.Fn.def{_, _, _}: (_, r) = h; r
    case Nt.Fn.rt{_}: (_, r) = h; r

def pair.l(-A: Data, -B: Data, -C: Data, a: A, bc: K.P2(B, C)) -> K.P2(K.P2(A, B), C):
  (b, c) = bc
  ((a, b), c)

def step.k(-A: Data, -B: Data, -C: Data, -D: Data, h: K.P2(Unit, K.P2(A, B)), f: B -> K.P2(C, D)) -> K.P2(K.P2(A, C), D):
  (_, a) = h
  (i, r) = a
  pair.l(A, C, D, i, f(r))

def step.lab(-A: Data, -B: Data, -C: Data, -D: Data, h: K.P2(Unit, K.P2(A, K.P2(Unit, B))), f: B -> K.P2(C, D)) -> K.P2(K.P2(A, C), D):
  (_, a) = h
  (i, b) = a
  (_, r) = b
  pair.l(A, C, D, i, f(r))

def step.u3(-B: Data, -C: Data, h: K.P2(Unit, K.P2(Unit, K.P2(Unit, B))), f: B -> C) -> C:
  (_, a) = h
  (_, b) = a
  (_, r) = b
  f(r)

def step.u1(-B: Data, -C: Data, h: K.P2(Unit, B), f: B -> C) -> C:
  (_, r) = h
  f(r)

def step.cont(-Na: Data, -Nr: Data, -R: Data, -Tr: Data, a: K.P2(Na, K.P2(Unit, Tr)), fr: Tr -> K.P2(Nr, R)) -> K.P2(K.P2(Na, Nr), R):
  (na, h4) = a
  (_, r) = h4
  pair.l(Na, Nr, R, na, fr(r))

def step.if(-Na: Data, -Nb: Data, -Nr: Data, -R: Data, -Ta: Data, -Tb0: Data, -Tr: Data, h: K.P2(Unit, K.P2(Unit, Ta)),
  fa: Ta -> K.P2(Na, K.P2(Unit, Tb0)), fb: Tb0 -> K.P2(Nb, K.P2(Unit, Tr)), fr: Tr -> K.P2(Nr, R)) -> K.P2(K.P2(Na, K.P2(Nb, Nr)), R):
  (_, h1) = h
  (_, h2) = h1
  step.cont(Na, K.P2(Nb, Nr), R, Tb0, fa(h2), q => step.cont(Nb, Nr, R, Tr, fb(q), fr))

def step.blk(-Na: Data, -Nr: Data, -R: Data, -Ta: Data, -Tr: Data, h: K.P2(Unit, K.P2(Unit, Ta)),
  fa: Ta -> K.P2(Na, K.P2(Unit, Tr)), fr: Tr -> K.P2(Nr, R)) -> K.P2(K.P2(Na, Nr), R):
  (_, h1) = h
  (_, h2) = h1
  step.cont(Na, Nr, R, Tr, fa(h2), fr)

def Both.P(u: Tb.Tab(), xs: List<&2, Em.Instr>) -> Type:
  @+ts: List<&2, Tk.Tok> -> Lo.Toks.in(Tk.toks(xs, ts), u) -> K.P2(Names(xs, u), Lo.Toks.in(ts, u))

def both.nil(+u: Tb.Tab()) -> Both.P(u, Nil{}):
  +ts => h => (Unit{}, h)

def both.if(+u: Tb.Tab(), +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>,
  ia: Both.P(u, a), ib: Both.P(u, b), ir: Both.P(u, rest)) -> Both.P(u, Con{Em.Instr.if{a, b}, rest}):
  +ts => h =>
    step.if(Names(a, u), Names(b, u), Names(rest, u), Lo.Toks.in(ts, u),
      Lo.Toks.in(Tk.toks(a, Tk.B(5, Tk.toks(b, Tk.B(11, Tk.toks(rest, ts))))), u),
      Lo.Toks.in(Tk.toks(b, Tk.B(11, Tk.toks(rest, ts))), u),
      Lo.Toks.in(Tk.toks(rest, ts), u), h,
      ia(Tk.B(5, Tk.toks(b, Tk.B(11, Tk.toks(rest, ts))))),
      ib(Tk.B(11, Tk.toks(rest, ts))),
      ir(ts))

def both.when(+u: Tb.Tab(), +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>,
  ia: Both.P(u, a), ir: Both.P(u, rest)) -> Both.P(u, Con{Em.Instr.when{a}, rest}):
  +ts => h =>
    step.blk(Names(a, u), Names(rest, u), Lo.Toks.in(ts, u),
      Lo.Toks.in(Tk.toks(a, Tk.B(11, Tk.toks(rest, ts))), u),
      Lo.Toks.in(Tk.toks(rest, ts), u), h,
      ia(Tk.B(11, Tk.toks(rest, ts))),
      ir(ts))

def both.loop(+u: Tb.Tab(), +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>,
  ia: Both.P(u, a), ir: Both.P(u, rest)) -> Both.P(u, Con{Em.Instr.loop{a}, rest}):
  +ts => h =>
    step.blk(Names(a, u), Names(rest, u), Lo.Toks.in(ts, u),
      Lo.Toks.in(Tk.toks(a, Tk.B(11, Tk.toks(rest, ts))), u),
      Lo.Toks.in(Tk.toks(rest, ts), u), h,
      ia(Tk.B(11, Tk.toks(rest, ts))),
      ir(ts))

def both.other(+u: Tb.Tab(), +x: Em.Instr, +rest: List<&2, Em.Instr>, hb: {Tk.Instr.is_blk(x) == False{} : Bool},
  ir: Both.P(u, rest)) -> Both.P(u, Con{x, rest}):
  +ts => h =>
    Tk.Instr.plain(x, Data, z => Names(Con{z, rest}, u), _ => Names(rest, u),
      z => N => Both.P(u, rest) -> Lo.Toks.in(Tk.toks(Con{z, rest}, ts), u) -> K.P2(N, Lo.Toks.in(ts, u)), hb,
      +z => +as => hp => eq => ir0 => h0 => ir0(ts, plain.drop(as, Tk.toks(rest, ts), u, hp, (%eq(rest, ts) : Lo.Toks.in(_, u); h0 : Lo.Toks.in(List.append(&2, Tk.Tok, as, Tk.toks(rest, ts)), u)))),
      {==},
      +k => +_ => +_ => ir0 => h0 => step.k(Lo.In(u, k), Lo.Toks.in(Tk.toks(rest, ts), u), Names(rest, u), Lo.Toks.in(ts, u), h0, ir0(ts)),
      +k => ir0 => h0 => step.k(Lo.In(u, k), Lo.Toks.in(Tk.toks(rest, ts), u), Names(rest, u), Lo.Toks.in(ts, u), h0, ir0(ts)),
      +k => ir0 => h0 => step.lab(Lo.In(u, k), Lo.Toks.in(Tk.toks(rest, ts), u), Names(rest, u), Lo.Toks.in(ts, u), h0, ir0(ts)),
      +_ => +_ => +_ => +_ => ir0 => h0 => step.u3(Lo.Toks.in(Tk.toks(rest, ts), u), K.P2(Names(rest, u), Lo.Toks.in(ts, u)), h0, ir0(ts)),
      +f => ir0 => h0 => step.u1(Lo.Toks.in(Tk.toks.fn(f, Tk.toks(rest, ts)), u), K.P2(Names(rest, u), Lo.Toks.in(ts, u)), h0, a => ir0(ts, fn(f, Tk.toks(rest, ts), u, a))))(ir, h)

# both the names of xs and what comes after its tokens
def both(xs: List<&2, Em.Instr>, +ts: List<&2, Tk.Tok>, +u: Tb.Tab(), h: Lo.Toks.in(Tk.toks(xs, ts), u)) -> K.P2(Names(xs, u), Lo.Toks.in(ts, u)):
  Tk.Code.ind(~Tb.Tab(), ~Both.P, ~both.nil, ~both.if, ~both.when, ~both.loop, ~both.other, u, xs, ts, h)

# what comes after the tokens of a code
def later(+xs: List<&2, Em.Instr>, +ts: List<&2, Tk.Tok>, +u: Tb.Tab(), h: Lo.Toks.in(Tk.toks(xs, ts), u)) -> Lo.Toks.in(ts, u):
  K.p2.snd(Names(xs, u), Lo.Toks.in(ts, u), both(xs, ts, u, h))

# the labels of a code are those of its tokens
def names(+xs: List<&2, Em.Instr>, +ts: List<&2, Tk.Tok>, +u: Tb.Tab(), h: Lo.Toks.in(Tk.toks(xs, ts), u)) -> Names(xs, u):
  K.p2.fst(Names(xs, u), Lo.Toks.in(ts, u), both(xs, ts, u, h))

def locals(ls: Maybe<&2, U32>, -ts: List<&2, Tk.Tok>, -u: Tb.Tab(), h: Lo.Toks.in(Oj.toks.locals(ls, ts), u)) -> Lo.Toks.in(ts, u):
  match ls:
    case None{}: (_, r) = h; r
    case Some{_}: (_, a) = h; (_, b) = a; (_, r) = b; r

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
    case Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}: {==}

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
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}}: {==}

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
    case Nil{}: h
    case Con{+b, +rest}: adds.keep(rest, Ob.Obj.add(b, o), k, add.keep(b, o, k, h))

def tok.adds(t: Tk.Tok, +es: List<&2, Em.Body>, +o: Ob.Obj, h: Lo.Tok.in(t, Lk.Obj.labels(o))) -> Lo.Tok.in(t, Lk.Obj.labels(Oj.adds(es, o))):
  match t:
    case Tk.Tok.byte{_}: Unit{}
    case Tk.Tok.uleb{_}: Unit{}
    case Tk.Tok.sleb{_, _}: Unit{}
    case Tk.Tok.high{_}: Unit{}
    case Tk.Tok.fn{_, _, _}: Unit{}
    case Tk.Tok.fn_low{_, _, _}: Unit{}
    case Tk.Tok.kind{+j}: adds.keep(es, o, j, h)
    case Tk.Tok.kind_low{+j}: adds.keep(es, o, j, h)
    case Tk.Tok.ctor{+j, _, _}: adds.keep(es, o, j, h)

def toks.adds(ts: List<&2, Tk.Tok>, +es: List<&2, Em.Body>, +o: Ob.Obj, h: Lo.Toks.in(ts, Lk.Obj.labels(o))) -> Lo.Toks.in(ts, Lk.Obj.labels(Oj.adds(es, o))):
  match ts:
    case Nil{}: Unit{}
    case Con{+t, +rest}:
      (a, b) = h
      (tok.adds(t, es, o, a), toks.adds(rest, es, o, b))

# the table u has the labels of the functions es
def Codes(es: List<&2, Em.Body>, +u: Tb.Tab()) -> Data:
  match es:
    case Nil{}: Unit
    case Con{b, rest}: K.P2(Names(Bo.Body.xs(b), u), Codes(rest, u))

# also when more functions come after them
def adds.it(es: List<&2, Em.Body>, +more: List<&2, Em.Body>, +o: Ob.Obj) -> Codes(es, Lk.Obj.labels(Oj.adds(more, Oj.adds(es, o)))):
  match es:
    case Nil{}: Unit{}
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
    case Nil{}: {==}
    case Con{+b, +rest}: adds.app(rest, ys, Ob.Obj.add(b, o))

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
