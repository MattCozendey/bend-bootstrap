# Drive: the calls of primitives in the whole code
# ================================================
#
# When our solver finds a book, Build compiles it with Cd.Def.whole on each def (Build/proofs/whole.bend). A run of the
# whole code is the whole of the run of the code (W.step.whole, on fine states). The arguments and results of the
# primitives are data of pairs of Q1 (D.K.ctor), which the whole leaves as they are; so K gives for a primitive's call in
# the whole code what it gives in the code (./call_prim.bend's Calls).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/proofs/whole.bend as W
import ../../Code/proofs/kinds.bend as Kc
import ../../Code/proofs/run.bend as Rc
import ../../Code/proofs/fine.bend as Fi
import ../../Code/proofs/book.bend as Bo
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/lin.bend as Li
import ../../Prims/spec.bend as Ps
import ../../Native/impl.bend as Nt
import ../../../Shared/proofs/kit.bend as Kw
import ./den.bend as D
import ./call_on.bend as O
import ./call_num.bend as Nu

# Values that are whole
# ---------------------

# v has no pair of Q2, also in the code that it holds
def Whole(v: Cd.Val) -> Data:
  {W.Val.all(v) == v : Cd.Val}

def con.hd(v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.con{a, _}:
      a
    case v0:
      v0

def con.tl(v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.con{_, b}:
      b
    case v0:
      v0

def con.l(-a: Cd.Val, -b: Cd.Val, h: Whole(Cd.Val.con{a, b})) -> Whole(a):
  Equal.cong(Cd.Val, Cd.Val, con.hd, Cd.Val.con{W.Val.all(a), W.Val.all(b)}, Cd.Val.con{a, b}, h)

def con.r(-a: Cd.Val, -b: Cd.Val, h: Whole(Cd.Val.con{a, b})) -> Whole(b):
  Equal.cong(Cd.Val, Cd.Val, con.tl, Cd.Val.con{W.Val.all(a), W.Val.all(b)}, Cd.Val.con{a, b}, h)

def con.whole(+a: Cd.Val, +b: Cd.Val, ha: Whole(a), hb: Whole(b)) -> Whole(Cd.Val.con{a, b}):
  %Equal.sym(Cd.Val, W.Val.all(a), a, ha) : {Cd.Val.con{_, W.Val.all(b)} == Cd.Val.con{a, b} : Cd.Val}
  %Equal.sym(Cd.Val, W.Val.all(b), b, hb) : {Cd.Val.con{a, _} == Cd.Val.con{a, b} : Cd.Val}
  {==}

def row.whole(xs: Cd.Val, +h: Whole(xs)) -> Whole(D.K.row(xs)):
  match xs:
    case Cd.Val.con{+a, +b}:
      %Equal.sym(Cd.Val, W.Val.all(a), a, con.l(a, b, h)) : {Cd.Val.tup{Bk.Quan.Q1{}, _, W.Val.all(D.K.row(b))} == Cd.Val.tup{Bk.Quan.Q1{}, a, D.K.row(b)} : Cd.Val}
      %Equal.sym(Cd.Val, W.Val.all(D.K.row(b)), D.K.row(b), row.whole(b, con.r(a, b, h))) : {Cd.Val.tup{Bk.Quan.Q1{}, a, _} == Cd.Val.tup{Bk.Quan.Q1{}, a, D.K.row(b)} : Cd.Val}
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

def ctor.whole(+k: List<&2, Word(8n)>, +xs: Cd.Val, h: Whole(xs)) -> Whole(D.K.ctor(k, xs)):
  %Equal.sym(Cd.Val, W.Val.all(D.K.row(xs)), D.K.row(xs), row.whole(xs, h)) : {Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{k}, _} == Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{k}, D.K.row(xs)} : Cd.Val}
  {==}

def bool.whole(+b: Bool) -> Whole(D.K.bool(b)):
  ctor.whole(Nt.Name.bool(b), Cd.Val.nil{}, {==})

def nat.whole(n: Nat) -> Whole(D.K.nat(n)):
  match n:
    case 0n:
      ctor.whole(Nt.Name.zero(), Cd.Val.nil{}, {==})
    case 1n+(+p):
      ctor.whole(Nt.Name.succ(), D.K.one(D.K.nat(p)), con.whole(D.K.nat(p), Cd.Val.nil{}, nat.whole(p), {==}))

def word.whole(n: Nat, w: Word(n)) -> Whole(D.K.word(n, w)):
  match n w:
    case 0n _:
      ctor.whole(Pg.Program.name.wnil(), Cd.Val.nil{}, {==})
    case 1n+(+p) WCon{+b, +w2}:
      ctor.whole(Pg.Program.name.wcon(), Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(p, w2))},
        con.whole(D.K.bool(b), D.K.one(D.K.word(p, w2)), bool.whole(b), con.whole(D.K.word(p, w2), Cd.Val.nil{}, word.whole(p, w2), {==})))

def u32.whole(x: U32) -> Whole(D.K.u32(x)):
  match x:
    case U32{+w}:
      ctor.whole(Nt.Name.u32(), D.K.one(D.K.word(32n, w)), con.whole(D.K.word(32n, w), Cd.Val.nil{}, word.whole(32n, w), {==}))

def pair.whole(+a: Cd.Val, +b: Cd.Val, ha: Whole(a), hb: Whole(b)) -> Whole(Nu.Pair.of(a, b)):
  ctor.whole(Nt.Name.tuple(), Cd.Val.con{a, Cd.Val.con{b, Cd.Val.nil{}}}, con.whole(a, Cd.Val.con{b, Cd.Val.nil{}}, ha, con.whole(b, Cd.Val.nil{}, hb, {==})))

def cmp.whole(+c: Cmp) -> Whole(Nu.Cmp.val(c)):
  ctor.whole(Ps.Name.cmp(c), Cd.Val.nil{}, {==})

# a list of live arguments
def li.whole(+x: Cd.Val, +r: Cd.Val, hx: Whole(x), hr: Whole(r)) -> Whole(Cd.Val.con{Cd.Val.lab{Cd.Name.quan(False{})}, Cd.Val.con{x, r}}):
  con.whole(Cd.Val.lab{Cd.Name.quan(False{})}, Cd.Val.con{x, r}, {==}, con.whole(x, r, hx, hr))

def nil.whole() -> Whole(Cd.Val.nil{}):
  {==}

# The whole code
# --------------

def Def.may(m: Maybe<&2, Cd.Def>) -> Maybe<&2, Cd.Def>:
  match m:
    case Some{d}:
      Some{Cd.Def.whole(d)}
    case None{}:
      None{}

def name.whole(d: Cd.Def) -> {Cd.Def.name(Cd.Def.whole(d)) == Cd.Def.name(d) : List<&2, Word(8n)>}:
  match d:
    case Cd.Def.fun{_, _, _}:
      {==}
    case Cd.Def.run{_, _}:
      {==}

def find.at(b: Bool, +d: Cd.Def, rest: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, rec: {Cd.Def.find(W.Defs.whole(rest), k) == Def.may(Cd.Def.find(rest, k)) : Maybe<&2, Cd.Def>}) ->
  {Cd.Def.find.if(b, Cd.Def.whole(d), u => Cd.Def.find(W.Defs.whole(rest), k)) == Def.may(Cd.Def.find.if(b, d, u => Cd.Def.find(rest, k))) : Maybe<&2, Cd.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      rec

# the def k of the whole code is the whole of the def k
def find.whole(kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>) -> {Cd.Def.find(W.Defs.whole(kd), k) == Def.may(Cd.Def.find(kd, k)) : Maybe<&2, Cd.Def>}:
  match kd:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Cd.Def.name(Cd.Def.whole(d)), Cd.Def.name(d), name.whole(d)) : {Cd.Def.find.if(Sd.Name.is_eq(_, k), Cd.Def.whole(d), u => Cd.Def.find(W.Defs.whole(rest), k)) == Def.may(Cd.Def.find(Con{d, rest}, k)) : Maybe<&2, Cd.Def>}
      find.at(Sd.Name.is_eq(Cd.Def.name(d), k), d, rest, k, find.whole(rest, k))

# the call of the whole of a def on whole arguments and frames is the whole of its call
def call.whole(m: Maybe<&2, Cd.Def>, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, hx: Whole(xs), hf: {W.Frames.whole(kf) == kf : List<&2, Cd.Frame>}) ->
  {Cd.Step.call(Def.may(m), xs, kf) == W.Step.whole(Cd.Step.call(m, xs, kf)) : Cd.Step}:
  match m:
    case Some{Cd.Def.fun{+k, +b, +c}}:
      %Equal.sym(Cd.Val, W.Val.all(xs), xs, hx) : {Cd.Step.next{Cd.State{Cd.Code.whole(c), Cd.Val.con{xs, Cd.Val.nil{}}, kf}} == Cd.Step.next{Cd.State{Cd.Code.whole(c), Cd.Val.con{_, Cd.Val.nil{}}, W.Frames.whole(kf)}} : Cd.Step}
      %Equal.sym(List<&2, Cd.Frame>, W.Frames.whole(kf), kf, hf) : {Cd.Step.next{Cd.State{Cd.Code.whole(c), Cd.Val.con{xs, Cd.Val.nil{}}, kf}} == Cd.Step.next{Cd.State{Cd.Code.whole(c), Cd.Val.con{xs, Cd.Val.nil{}}, _}} : Cd.Step}
      {==}
    case Some{Cd.Def.run{_, _}}:
      {==}
    case None{}:
      {==}

# a run of the whole code from the whole of a place whose kinds hold is the whole of the run (Build/proofs/whole.bend's run.go)
def run.whole(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +p: Kc.Dfs(kd, kd), +w: Kc.Wp(s, kd)) ->
  {Cd.State.run(n, W.Defs.whole(kd), W.Step.whole(s)) == W.Step.whole(Cd.State.run(n, kd, s)) : Cd.Step}:
  match n s:
    case 0n _:
      {==}
    case 1n+m Cd.Step.next{+t}:
      %Equal.sym(Cd.Step, Cd.State.step(W.Defs.whole(kd), W.State.whole(t)), W.Step.whole(Cd.State.step(kd, t)), W.step.whole(kd, t, Fi.ws.fine(kd, t, w))) : {Cd.State.run(m, W.Defs.whole(kd), _) == W.Step.whole(Cd.State.run(m, kd, Cd.State.step(kd, t))) : Cd.Step}
      run.whole(m, kd, Cd.State.step(kd, t), p, Rc.step.wp(kd, t, p, w))
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}

def snoc.all(vs: Cd.Val, +v: Cd.Val) -> {W.Val.all(Cd.Val.snoc(vs, v)) == Cd.Val.snoc(W.Val.all(vs), W.Val.all(v)) : Cd.Val}:
  match vs:
    case Cd.Val.con{+a, +b}:
      %Equal.sym(Cd.Val, W.Val.all(Cd.Val.snoc(b, v)), Cd.Val.snoc(W.Val.all(b), W.Val.all(v)), snoc.all(b, v)) : {Cd.Val.con{W.Val.all(a), _} == Cd.Val.con{W.Val.all(a), Cd.Val.snoc(W.Val.all(b), W.Val.all(v))} : Cd.Val}
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

def ret.whole(+v: Cd.Val, fs: List<&2, Cd.Frame>) -> {W.Step.whole(Cd.Step.ret(v, fs)) == Cd.Step.ret(W.Val.all(v), W.Frames.whole(fs)) : Cd.Step}:
  match fs:
    case Nil{}:
      {==}
    case Con{Cd.Frame{+f, +vs}, +rest}:
      %Equal.sym(Cd.Val, W.Val.all(Cd.Val.snoc(vs, v)), Cd.Val.snoc(W.Val.all(vs), W.Val.all(v)), snoc.all(vs, v)) : {Cd.Step.next{Cd.State{Cd.Code.whole(f), _, W.Frames.whole(rest)}} == Cd.Step.next{Cd.State{Cd.Code.whole(f), Cd.Val.snoc(W.Val.all(vs), W.Val.all(v)), W.Frames.whole(rest)}} : Cd.Step}
      {==}

def lwords.all(b: Cd.Val, +n: Nat, +r: Nat) -> {Sp.List.words(W.Val.all(b), n, r) == Sp.List.words(b, n, r) : Nat}:
  match b:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def ewords.all(a: Cd.Val, +n: Nat, +r: Nat) -> {Sp.Entry.words(W.Val.all(a), n, r) == Sp.Entry.words(a, n, r) : Nat}:
  match a:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# the whole of a value holds as many words
def vwords.all(v: Cd.Val, +env: Bool) -> {Sp.Val.words(W.Val.all(v), env) == Sp.Val.words(v, env) : Nat}:
  match v env:
    case Cd.Val.tup{_, +a, +b} _:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(a), False{}), Sp.Val.words(a, False{}), vwords.all(a, False{})) : {2n+Nat.add(_, Sp.Val.words(W.Val.all(b), False{})) == 2n+Nat.add(Sp.Val.words(a, False{}), Sp.Val.words(b, False{})) : Nat}
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(b), False{}), Sp.Val.words(b, False{}), vwords.all(b, False{})) : {2n+Nat.add(Sp.Val.words(a, False{}), _) == 2n+Nat.add(Sp.Val.words(a, False{}), Sp.Val.words(b, False{})) : Nat}
      {==}
    case Cd.Val.fun{_, _, +vs} _:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(vs), True{}), Sp.Val.words(vs, True{}), vwords.all(vs, True{})) : {Sp.Cell.words(_) == Sp.Cell.words(Sp.Val.words(vs, True{})) : Nat}
      {==}
    case Cd.Val.exp{_, +vs} _:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(vs), True{}), Sp.Val.words(vs, True{}), vwords.all(vs, True{})) : {Sp.Cell.words(_) == Sp.Cell.words(Sp.Val.words(vs, True{})) : Nat}
      {==}
    case Cd.Val.pap{_, _, +vs} _:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(vs), False{}), Sp.Val.words(vs, False{}), vwords.all(vs, False{})) : {Sp.List.words(W.Val.all(vs), 0n, _) == Sp.List.words(vs, 0n, Sp.Val.words(vs, False{})) : Nat}
      lwords.all(vs, 0n, Sp.Val.words(vs, False{}))
    case Cd.Val.con{+a, +b} True{}:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(a), False{}), Sp.Val.words(a, False{}), vwords.all(a, False{})) : {Sp.Entry.words(W.Val.all(a), _, Sp.Val.words(W.Val.all(b), True{})) == Sp.Entry.words(a, Sp.Val.words(a, False{}), Sp.Val.words(b, True{})) : Nat}
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(b), True{}), Sp.Val.words(b, True{}), vwords.all(b, True{})) : {Sp.Entry.words(W.Val.all(a), Sp.Val.words(a, False{}), _) == Sp.Entry.words(a, Sp.Val.words(a, False{}), Sp.Val.words(b, True{})) : Nat}
      ewords.all(a, Sp.Val.words(a, False{}), Sp.Val.words(b, True{}))
    case Cd.Val.con{+a, +b} False{}:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(a), False{}), Sp.Val.words(a, False{}), vwords.all(a, False{})) : {Sp.List.words(W.Val.all(b), _, Sp.Val.words(W.Val.all(b), False{})) == Sp.List.words(b, Sp.Val.words(a, False{}), Sp.Val.words(b, False{})) : Nat}
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(b), False{}), Sp.Val.words(b, False{}), vwords.all(b, False{})) : {Sp.List.words(W.Val.all(b), Sp.Val.words(a, False{}), _) == Sp.List.words(b, Sp.Val.words(a, False{}), Sp.Val.words(b, False{})) : Nat}
      lwords.all(b, Sp.Val.words(a, False{}), Sp.Val.words(b, False{}))
    case Cd.Val.lab{_} _:
      {==}
    case Cd.Val.rfl{} _:
      {==}
    case Cd.Val.opq{} _:
      {==}
    case Cd.Val.nil{} _:
      {==}

def fwords.whole(fs: List<&2, Cd.Frame>) -> {Sp.Frames.words(W.Frames.whole(fs)) == Sp.Frames.words(fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Cd.Frame{_, +vs}, +rest}:
      %Equal.sym(Nat, Sp.Val.words(W.Val.all(vs), True{}), Sp.Val.words(vs, True{}), vwords.all(vs, True{})) : {2n+Nat.add(_, Sp.Frames.words(W.Frames.whole(rest))) == 2n+Nat.add(Sp.Val.words(vs, True{}), Sp.Frames.words(rest)) : Nat}
      %Equal.sym(Nat, Sp.Frames.words(W.Frames.whole(rest)), Sp.Frames.words(rest), fwords.whole(rest)) : {2n+Nat.add(Sp.Val.words(vs, True{}), _) == 2n+Nat.add(Sp.Val.words(vs, True{}), Sp.Frames.words(rest)) : Nat}
      {==}

def Step.nx(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.next{_}:
      True{}
    case _:
      False{}

# the place that a run comes to has the kinds
def wp.run(m: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +p: Kc.Dfs(kd, kd), +w: Kc.Wp(s, kd), -t: Cd.State, e: {Cd.State.run(m, kd, s) == Cd.Step.next{t} : Cd.Step}) -> Kc.Ws(t, kd):
  match m s:
    case 0n +s0:
      (%e : Kc.Wp(_, kd); w)
    case 1n+m0 Cd.Step.next{+t0}:
      wp.run(m0, kd, Cd.State.step(kd, t0), p, Rc.step.wp(kd, t0, p, w), t, e)
    case 1n+_ Cd.Step.done{+v}:
      Kw.ff(Kc.Ws(t, kd), Equal.cong(Cd.Step, Bool, Step.nx, Cd.Step.done{v}, Cd.Step.next{t}, e))
    case 1n+_ Cd.Step.stuck{}:
      Kw.ff(Kc.Ws(t, kd), Equal.cong(Cd.Step, Bool, Step.nx, Cd.Step.stuck{}, Cd.Step.next{t}, e))
    case 1n+_ Cd.Step.wrong{}:
      Kw.ff(Kc.Ws(t, kd), Equal.cong(Cd.Step, Bool, Step.nx, Cd.Step.wrong{}, Cd.Step.next{t}, e))

# where K gets from s to v for the frames kf, it gets from the whole of s to the whole of v for the whole of kf, holding as many words
def gets.whole(+kd: List<&2, Cd.Def>, +s: Cd.Step, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +p: Kc.Dfs(kd, kd), +w: Kc.Wp(s, kd), g: O.Gets(kd, s, v, kf)) ->
  O.Gets(W.Defs.whole(kd), W.Step.whole(s), W.Val.all(v), W.Frames.whole(kf)):
  (+m, (+t, (+e, (+st, (+u, (+ew, +le)))))) = g
  +wt = {wp.run(m, kd, s, p, w, t, e) : Kc.Ws(t, kd)}
  (m, (W.State.whole(t), (
    Equal.trans(Cd.Step, Cd.State.run(m, W.Defs.whole(kd), W.Step.whole(s)), W.Step.whole(Cd.State.run(m, kd, s)), Cd.Step.next{W.State.whole(t)}, run.whole(m, kd, s, p, w), Equal.cong(Cd.Step, Cd.Step, W.Step.whole, Cd.State.run(m, kd, s), Cd.Step.next{t}, e)),
    (Equal.trans(Cd.Step, Cd.State.step(W.Defs.whole(kd), W.State.whole(t)), W.Step.whole(Cd.State.step(kd, t)), Cd.Step.ret(W.Val.all(v), W.Frames.whole(kf)), W.step.whole(kd, t, Fi.ws.fine(kd, t, wt)),
      Equal.trans(Cd.Step, W.Step.whole(Cd.State.step(kd, t)), W.Step.whole(Cd.Step.ret(v, kf)), Cd.Step.ret(W.Val.all(v), W.Frames.whole(kf)), Equal.cong(Cd.Step, Cd.Step, W.Step.whole, Cd.State.step(kd, t), Cd.Step.ret(v, kf), st), ret.whole(v, kf))),
     (u, (Equal.trans(Maybe<&2, Nat>, Sp.State.words(W.Defs.whole(kd), W.State.whole(t)), Sp.State.words(kd, t), Some{u}, W.words.whole(kd, t), ew),
       (%Equal.sym(Nat, Sp.Val.words(W.Val.all(v), False{}), Sp.Val.words(v, False{}), vwords.all(v, False{})) : Li.Le(Nat.add(_, Sp.Frames.words(W.Frames.whole(kf))), u);
        (%Equal.sym(Nat, Sp.Frames.words(W.Frames.whole(kf)), Sp.Frames.words(kf), fwords.whole(kf)) : Li.Le(Nat.add(Sp.Val.words(v, False{}), _), u); le))))))))

# Calls of primitives
# -------------------

# K gives r for the call of k on the live arguments xs, in the whole code of ds
def Calls.w(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +xs: Cd.Val, +r: Cd.Val) -> Data:
  O.Gets(W.Defs.whole(Nv.Book.code(ds)), Cd.Step.call(Cd.Def.find(W.Defs.whole(Nv.Book.code(ds)), k), xs, kf), r, kf)

# FACT: a call that gives r in the code gives r in the whole code, where its arguments, r and the frames are whole
def calls.whole(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +xs: Cd.Val, +r: Cd.Val, hx: Whole(xs), hr: Whole(r), +hf: {W.Frames.whole(kf) == kf : List<&2, Cd.Frame>},
  +w: Kc.Wp(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf), Nv.Book.code(ds)), c: O.Gets(Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf), r, kf)) -> Calls.w(ds, k, kf, xs, r):
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(W.Defs.whole(Nv.Book.code(ds)), k), Def.may(Cd.Def.find(Nv.Book.code(ds), k)), find.whole(Nv.Book.code(ds), k)) : O.Gets(W.Defs.whole(Nv.Book.code(ds)), Cd.Step.call(_, xs, kf), r, kf)
  %Equal.sym(Cd.Step, Cd.Step.call(Def.may(Cd.Def.find(Nv.Book.code(ds), k)), xs, kf), W.Step.whole(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf)), call.whole(Cd.Def.find(Nv.Book.code(ds), k), xs, kf, hx, hf)) : O.Gets(W.Defs.whole(Nv.Book.code(ds)), _, r, kf)
  %hr : O.Gets(W.Defs.whole(Nv.Book.code(ds)), W.Step.whole(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf)), _, kf)
  %hf : O.Gets(W.Defs.whole(Nv.Book.code(ds)), W.Step.whole(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf)), W.Val.all(r), _)
  gets.whole(Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf), r, kf, Bo.book.k(ds), w, c)
