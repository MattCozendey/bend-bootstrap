# Naive: terms that are a constant, and terms that have to run
# ============================================================

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./pend.bend as Pd
import ./raw.bend as Rw
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Sz
import ./words.bend as Wd
import ./peak.bend as Pk
import ../spec.bend as Sp

# Terms that have to run
# ----------------------

# the raw code of o makes a thunk of its code
def RT(-o: Nv.Out) -> Data:
  {Cd.Code.exp{Nv.Out.code(o), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}} == N.rw(o) : Cd.Code}

def rt.ann(x: Nv.Out) -> RT(Nv.Ann.out(x)):
  match x:
    case Nv.Out{_, _, _, _, _}:
      {==}

def rt.dead(has: Bool, -sf: List<&2, Bool>, -cf: Cd.Code, -sv: List<&2, Bool>, -rv: Cd.Code) -> RT(Nv.Let.dead(has, sf, cf, sv, rv)):
  match has:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.let(q: Bk.Quan, v: Nv.Out, f: Nv.Out) -> RT(Nv.Let.out(q, v, f)):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      rt.dead(Nv.Mask.head(sf), sf, cf, sv, rv)
    case Bk.Quan.Q1{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Bk.Quan.Q2{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def rt.min(a: Nv.Out, b: Nv.Out) -> RT(Nv.Min.out(a, b)):
  match a b:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def rt.rwt(a: Nv.Out, b: Nv.Out) -> RT(Nv.Rwt.out(a, b)):
  match a b:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

def rt.app(o: Nv.Call, f: Nv.Out, x: Nv.Out, -dead: Bool) -> RT(Nv.App.out(None{}, o, dead, Nil{}, f, x)):
  match o f x:
    case Nv.Call.arg{_, _} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Nv.Call.run{} Nv.Out{_, _, _, _, Nv.Spine.none{}} Nv.Out{_, _, _, _, _}:
      {==}
    case Nv.Call.run{} Nv.Out{_, _, _, _, Nv.Spine.of{_, _, 0n}} Nv.Out{_, _, _, _, _}:
      {==}
    case Nv.Call.run{} Nv.Out{_, _, _, _, Nv.Spine.of{_, _, 1n+_}} Nv.Out{_, _, _, _, _}:
      {==}

# The machine builds a constant
# -----------------------------

# the nodes of the term of the constant v
def dsz(v: Cd.Val) -> Nat:
  match v:
    case Cd.Val.tup{_, a, b}:
      1n+Nat.add(dsz(a), dsz(b))
    case v0:
      1n+Wd.w(v0)

def dsz.b(v: Cd.Val) -> Li.Le(Nat.add(Nat.mul(2n, Wd.w(v)), 5n), Nat.mul(5n, dsz(v))):
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      Li.lin([Wd.w(a), Wd.w(b), dsz(a), dsz(b)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, {==}, (dsz.b(a), dsz.b(b), {==}))
    case Cd.Val.lab{+y0}:
      Li.lin([Wd.w(Cd.Val.lab{y0})], Nil{}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})
    case Cd.Val.rfl{}:
      Li.lin([Wd.w(Cd.Val.rfl{})], Nil{}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})
    case Cd.Val.opq{}:
      Li.lin([Wd.w(Cd.Val.opq{})], Nil{}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})
    case Cd.Val.fun{+y0, +y1, +y2}:
      Li.lin([Wd.w(Cd.Val.fun{y0, y1, y2})], Nil{}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})
    case Cd.Val.exp{+y0, +y1}:
      Li.lin([Wd.w(Cd.Val.exp{y0, y1})], Nil{}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})
    case Cd.Val.pap{+y0, +y1, +y2}:
      Li.lin([Wd.w(Cd.Val.pap{y0, y1, y2})], Nil{}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})
    case Cd.Val.nil{}:
      Li.lin([Wd.w(Cd.Val.nil{})], Nil{}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})
    case Cd.Val.con{+y0, +y1}:
      Li.lin([Wd.w(Cd.Val.con{y0, y1})], Nil{}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})

def lit.k(v: Cd.Val, +kd: List<&2, Cd.Def>, +E: Cd.Val, +fs: List<&2, Cd.Frame>) -> Pk.KB(kd, N.St(Cd.Code.lit{v}, E, fs), Cd.Step.ret(v, fs), Nat.add(Nat.mul(5n, dsz(v)), Nat.mul(2n, Sp.Frames.words(fs)))):
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      +F1 = {Con{Cd.Frame{Cd.Code.push{Cd.Code.pair_b(q), [Cd.Atom.loc{0n}], Cd.Code.lit{b}}, Cd.Val.nil{}}, fs} : List<&2, Cd.Frame>}
      +F2 = {Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(a)}, fs} : List<&2, Cd.Frame>}
      +s0 = N.St(Cd.Code.lit{Cd.Val.tup{q, a, b}}, E, fs)
      +s1 = N.St(Cd.Code.lit{a}, Cd.Val.nil{}, F1)
      +s2 = Cd.Step.ret(a, F1)
      +s3 = N.St(Cd.Code.lit{b}, P.en1(a), F2)
      +s4 = Cd.Step.ret(b, F2)
      +s5 = Cd.Step.ret(Cd.Val.tup{q, a, b}, fs)
      +w = K.rw(Cd.Val.tup{q, a, b}, fs)
      +B = Nat.add(Nat.mul(5n, 1n+Nat.add(dsz(a), dsz(b))), Nat.mul(2n, Sp.Frames.words(fs)))
      +hw = {Li.lin([Wd.w(a), Wd.w(b), dsz(a), dsz(b), Sp.Frames.words(fs)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, {==}, (dsz.b(a), dsz.b(b), {==})) : Pk.Hw(w, B)}
      Pk.kb.trans(kd, s0, s1, s5, B, (w, (0n, {==}), hw), Pk.kb.trans(kd, s1, s2, s5, B, Pk.kb.mono(kd, s1, s2, Nat.add(Nat.mul(5n, dsz(a)), Nat.mul(2n, Sp.Frames.words(F1))), B, Li.lin([dsz(a), dsz(b), Sp.Frames.words(fs)], Nil{}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, {==}, {==}), lit.k(a, kd, Cd.Val.nil{}, F1)),
        Pk.kb.pre(kd, s2, s3, s5, B, (1n, {==}), Pk.kb.trans(kd, s3, s4, s5, B, Pk.kb.mono(kd, s3, s4, Nat.add(Nat.mul(5n, dsz(b)), Nat.mul(2n, Sp.Frames.words(F2))), B, Li.lin([Wd.ew(P.en1(a)), Wd.w(a), dsz(a), dsz(b), Sp.Frames.words(fs)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{3n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, {==}, (Wd.ew.one(a), dsz.b(a), {==})), lit.k(b, kd, P.en1(a), F2)), (w, (1n, {==}), hw)))))
    case Cd.Val.lab{+y0}:
      (K.rw(Cd.Val.lab{y0}, fs), (0n, {==}), Li.lin([Wd.w(Cd.Val.lab{y0}), Sp.Frames.words(fs)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==}))
    case Cd.Val.rfl{}:
      (K.rw(Cd.Val.rfl{}, fs), (0n, {==}), Li.lin([Wd.w(Cd.Val.rfl{}), Sp.Frames.words(fs)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==}))
    case Cd.Val.opq{}:
      (K.rw(Cd.Val.opq{}, fs), (0n, {==}), Li.lin([Wd.w(Cd.Val.opq{}), Sp.Frames.words(fs)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==}))
    case Cd.Val.fun{+y0, +y1, +y2}:
      (K.rw(Cd.Val.fun{y0, y1, y2}, fs), (0n, {==}), Li.lin([Wd.w(Cd.Val.fun{y0, y1, y2}), Sp.Frames.words(fs)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==}))
    case Cd.Val.exp{+y0, +y1}:
      (K.rw(Cd.Val.exp{y0, y1}, fs), (0n, {==}), Li.lin([Wd.w(Cd.Val.exp{y0, y1}), Sp.Frames.words(fs)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==}))
    case Cd.Val.pap{+y0, +y1, +y2}:
      (K.rw(Cd.Val.pap{y0, y1, y2}, fs), (0n, {==}), Li.lin([Wd.w(Cd.Val.pap{y0, y1, y2}), Sp.Frames.words(fs)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==}))
    case Cd.Val.nil{}:
      (K.rw(Cd.Val.nil{}, fs), (0n, {==}), Li.lin([Wd.w(Cd.Val.nil{}), Sp.Frames.words(fs)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==}))
    case Cd.Val.con{+y0, +y1}:
      (K.rw(Cd.Val.con{y0, y1}, fs), (0n, {==}), Li.lin([Wd.w(Cd.Val.con{y0, y1}), Sp.Frames.words(fs)], Nil{}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, {==}))

# Codes that are no constant
# --------------------------

def NC(-o: Nv.Out) -> Data:
  {Nv.Code.const(N.rw(o)) == None{} : Maybe<&2, Cd.Val>}

def nc.rt(-o: Nv.Out, h: RT(o)) -> NC(o):
  %h : {Nv.Code.const(_) == None{} : Maybe<&2, Cd.Val>}
  {==}

def nc.ops(ops: List<&2, Nv.Op>, -c: Cd.Code, h: {Nv.Code.const(c) == None{} : Maybe<&2, Cd.Val>}) -> {Nv.Code.const(Nv.Ops.code(ops, c)) == None{} : Maybe<&2, Cd.Val>}:
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, +rest}:
      nc.ops(rest, Cd.Code.open{a, c}, {==})
    case Con{Nv.Op.con{+a, +b}, +rest}:
      nc.ops(rest, Cd.Code.con{a, b, c}, {==})
    case Con{Nv.Op.unpair{+a}, +rest}:
      nc.ops(rest, Cd.Code.unpair{a, c}, {==})

def nc.wait(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code) -> {Nv.Code.const(Nv.Code.wait.of(o, a, b, f, c)) == None{} : Maybe<&2, Cd.Val>}:
  match o:
    case Nv.Ops{+ops, +x, +n}:
      nc.ops(ops, Cd.Code.push{f, [x], Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)}, {==})

def nc.var(i: Nat, t: Maybe<&2, Bool>) -> NC(Nv.Var.out(i, t)):
  match t:
    case Some{False{}}:
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

def nc.ref(-k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>) -> NC(Nv.Ref.out(k, g)):
  match g:
    case Some{Nv.Sig.fun{_}}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case None{}:
      {==}

def nc.lam(b: Nv.Out, -q: Bk.Quan) -> NC(Nv.Lam.out(None{}, Nil{}, q, b)):
  match b:
    case Nv.Out{_, _, _, _, _}:
      {==}

def nc.prj(b: Nv.Out) -> NC(Nv.Prj.out(None{}, Nil{}, b)):
  match b:
    case Nv.Out{_, _, _, _, _}:
      {==}

def nc.mat(a: Nv.Out, b: Nv.Out, -o: Nv.Mode, -k: List<&2, Word(8n)>) -> NC(Nv.Mat.out(None{}, Nil{}, o, k, a, b)):
  match a b:
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}

# Constants
# ---------

def mget(m: Maybe<&2, Cd.Val>) -> Cd.Val:
  match m:
    case Some{x}:
      x
    case None{}:
      Cd.Val.nil{}

def is_so(m: Maybe<&2, Cd.Val>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def so.eq(-a: Cd.Val, -b: Cd.Val, e: {Some{a} == Some{b} : Maybe<&2, Cd.Val>}) -> {a == b : Cd.Val}:
  Equal.cong(Maybe<&2, Cd.Val>, Cd.Val, m => mget(m), Some{a}, Some{b}, e)

def so.no(-X: Type, -m: Maybe<&2, Cd.Val>, -b: Cd.Val, h: {m == None{} : Maybe<&2, Cd.Val>}, e: {m == Some{b} : Maybe<&2, Cd.Val>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, Cd.Val>, Bool, z => is_so(z), None{}, Some{b}, Equal.trans(Maybe<&2, Cd.Val>, None{}, m, Some{b}, Equal.sym(Maybe<&2, Cd.Val>, m, None{}, h), e)))

# a constant pair is the constant of its raw code
def ct.of(c: Maybe<&2, Cd.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, -ca: Cd.Code, +ra: Cd.Code, +sb: List<&2, Bool>, -cb: Cd.Code, +rb: Cd.Code, -x: Cd.Val, h: {Nv.Code.const(N.rw(Nv.Tup.out.of(c, q, sa, ca, ra, sb, cb, rb))) == Some{x} : Maybe<&2, Cd.Val>}) -> {c == Some{x} : Maybe<&2, Cd.Val>}:
  match c:
    case Some{+y}:
      h
    case None{}:
      so.no({None{} == Some{x} : Maybe<&2, Cd.Val>}, Nv.Code.const(Nv.Code.wait(sb, sa, Nv.Code.then(Cd.Code.pair_b(q), rb), ra)), x, nc.wait(Nv.Ops.trim(sb, sa, Nv.Atom.e(), 1n, Nil{}), sb, sa, Nv.Code.then(Cd.Code.pair_b(q), rb), ra), h)

def ct.out(a: Nv.Out, b: Nv.Out, +q: Bk.Quan, -x: Cd.Val, h: {Nv.Code.const(N.rw(Nv.Tup.out(q, a, b))) == Some{x} : Maybe<&2, Cd.Val>}) -> {Nv.Tup.const(q, Nv.Code.const(N.rw(a)), Nv.Code.const(N.rw(b))) == Some{x} : Maybe<&2, Cd.Val>}:
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      ct.of(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb, x, h)

# the constant x is the value of g, which has run, and g has a term of its size
def CN(-g: Gh.G, -sg: Nm.Trie<Nv.Sig>, -x: Cd.Val) -> Data:
  K.P2({Gh.val(sg, g) == x : Cd.Val}, K.P2({Gh.full(g) == True{} : Bool}, Li.Le(dsz(x), Sz.sz(Gh.tm(g)))))

def ct.pair(+q: Bk.Quan, -sg: Nm.Trie<Nv.Sig>, +ga: Gh.G, +gb: Gh.G, +xa: Cd.Val, +xb: Cd.Val, -x: Cd.Val, ha: CN(ga, sg, xa), hb: CN(gb, sg, xb), +e: {Cd.Val.tup{q, xa, xb} == x : Cd.Val}) -> CN(Gh.G.tup{q, ga, gb}, sg, x):
  (ea, fa, da) = ha
  (eb, fb, db) = hb
  ((%e : {Cd.Val.tup{q, Gh.val(sg, ga), Gh.val(sg, gb)} == _ : Cd.Val}; (%ea : {Cd.Val.tup{q, Gh.val(sg, ga), Gh.val(sg, gb)} == Cd.Val.tup{q, _, xb} : Cd.Val}; (%eb : {Cd.Val.tup{q, Gh.val(sg, ga), Gh.val(sg, gb)} == Cd.Val.tup{q, Gh.val(sg, ga), _} : Cd.Val}; {==}
        : {Cd.Val.tup{q, Gh.val(sg, ga), Gh.val(sg, gb)} == Cd.Val.tup{q, Gh.val(sg, ga), xb} : Cd.Val})
      : {Cd.Val.tup{q, Gh.val(sg, ga), Gh.val(sg, gb)} == Cd.Val.tup{q, xa, xb} : Cd.Val})
    : {Cd.Val.tup{q, Gh.val(sg, ga), Gh.val(sg, gb)} == x : Cd.Val}),
   K.and.i(Bool.or(Cd.Quan.is_dead(q), Gh.full(ga)), Gh.full(gb), Bo.or.r(Cd.Quan.is_dead(q), Gh.full(ga), fa), fb),
   (%e : Li.Le(dsz(_), Sz.sz(Gh.tm(Gh.G.tup{q, ga, gb}))); Sz.le.add2(dsz(xa), Sz.sz(Gh.tm(ga)), dsz(xb), Sz.sz(Gh.tm(gb)), da, db) : Li.Le(dsz(x), Sz.sz(Gh.tm(Gh.G.tup{q, ga, gb})))))

def ct.tup(q: Bk.Quan, ma: Maybe<&2, Cd.Val>, mb: Maybe<&2, Cd.Val>, -sg: Nm.Trie<Nv.Sig>, +ga: Gh.G, +gb: Gh.G, -x: Cd.Val, e: {Nv.Tup.const(q, ma, mb) == Some{x} : Maybe<&2, Cd.Val>},
  ha: @+y: Cd.Val -> @h: {ma == Some{y} : Maybe<&2, Cd.Val>} -> CN(ga, sg, y), hb: @+y: Cd.Val -> @h: {mb == Some{y} : Maybe<&2, Cd.Val>} -> CN(gb, sg, y)) -> CN(Gh.G.tup{q, ga, gb}, sg, x):
  match q ma mb:
    case Bk.Quan.Q0{} Some{_} Some{_}:
      so.no(CN(Gh.G.tup{Bk.Quan.Q0{}, ga, gb}, sg, x), None{}, x, {==}, e)
    case Bk.Quan.Q0{} Some{_} None{}:
      so.no(CN(Gh.G.tup{Bk.Quan.Q0{}, ga, gb}, sg, x), None{}, x, {==}, e)
    case Bk.Quan.Q0{} None{} _:
      so.no(CN(Gh.G.tup{Bk.Quan.Q0{}, ga, gb}, sg, x), None{}, x, {==}, e)
    case Bk.Quan.Q1{} Some{+xa} Some{+xb}:
      ct.pair(Bk.Quan.Q1{}, sg, ga, gb, xa, xb, x, ha(xa, {==}), hb(xb, {==}), so.eq(Cd.Val.tup{Bk.Quan.Q1{}, xa, xb}, x, e))
    case Bk.Quan.Q2{} Some{+xa} Some{+xb}:
      ct.pair(Bk.Quan.Q2{}, sg, ga, gb, xa, xb, x, ha(xa, {==}), hb(xb, {==}), so.eq(Cd.Val.tup{Bk.Quan.Q2{}, xa, xb}, x, e))
    case Bk.Quan.Q1{} None{} _:
      so.no(CN(Gh.G.tup{Bk.Quan.Q1{}, ga, gb}, sg, x), None{}, x, {==}, e)
    case Bk.Quan.Q2{} None{} _:
      so.no(CN(Gh.G.tup{Bk.Quan.Q2{}, ga, gb}, sg, x), None{}, x, {==}, e)
    case Bk.Quan.Q1{} Some{_} None{}:
      so.no(CN(Gh.G.tup{Bk.Quan.Q1{}, ga, gb}, sg, x), None{}, x, {==}, e)
    case Bk.Quan.Q2{} Some{_} None{}:
      so.no(CN(Gh.G.tup{Bk.Quan.Q2{}, ga, gb}, sg, x), None{}, x, {==}, e)

# a term whose raw code is the constant x has this value
def ct.raw(u: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +x: Cd.Val, +h: {Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), u, es, None{}, Nil{}))) == Some{x} : Maybe<&2, Cd.Val>}) -> CN(Rw.RAW(ds, u, es), Nv.Sigs.of(ds), x):
  match u:
    case Bk.Term.Lab{+k}:
      (so.eq(Cd.Val.lab{k}, x, h), {==}, (%so.eq(Cd.Val.lab{k}, x, h) : Li.Le(dsz(_), 1n); {==} : Li.Le(dsz(x), 1n)))
    case Bk.Term.Rfl{}:
      (so.eq(Cd.Val.rfl{}, x, h), {==}, (%so.eq(Cd.Val.rfl{}, x, h) : Li.Le(dsz(_), 1n); {==} : Li.Le(dsz(x), 1n)))
    case Bk.Term.Tup{+q, +a, +b}:
      +oa = Pd.OU(Nv.Sigs.of(ds), a, es, None{}, Nil{})
      +ob = Pd.OU(Nv.Sigs.of(ds), b, es, None{}, Nil{})
      ct.tup(q, Nv.Code.const(N.rw(oa)), Nv.Code.const(N.rw(ob)), Nv.Sigs.of(ds), Rw.RAW(ds, a, es), Rw.RAW(ds, b, es), x, ct.out(oa, ob, q, x, h), y => e => ct.raw(a, ds, es, y, e), y => e => ct.raw(b, ds, es, y, e))
    case Bk.Term.Var{+i}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Var{i}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Var{i}, es, None{}, Nil{}))), x, nc.var(i, List.get(&2, Bool, Gh.tns(es), i)), h)
    case Bk.Term.Ref{+k}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Ref{k}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ref{k}, es, None{}, Nil{}))), x, nc.ref(k, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds))), h)
    case Bk.Term.Ann{+y, +T}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Ann{y, T}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ann{y, T}, es, None{}, Nil{}))), x, nc.rt(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Ann{y, T}, es, None{}, Nil{}), rt.ann(Pd.OU(Nv.Sigs.of(ds), y, es, None{}, Nil{}))), h)
    case Bk.Term.Let{+q, +v, +f}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Let{q, v, f}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Let{q, v, f}, es, None{}, Nil{}))), x, nc.rt(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Let{q, v, f}, es, None{}, Nil{}), rt.let(q, Pd.OU(Nv.Sigs.of(ds), v, es, None{}, Nil{}), Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{}))), h)
    case Bk.Term.Min{+a, +b}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Min{a, b}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Min{a, b}, es, None{}, Nil{}))), x, nc.rt(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Min{a, b}, es, None{}, Nil{}), rt.min(Pd.OU(Nv.Sigs.of(ds), a, es, None{}, Nil{}), Pd.OU(Nv.Sigs.of(ds), b, es, None{}, Nil{}))), h)
    case Bk.Term.Rwt{+e, +P0, +f}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Rwt{e, P0, f}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Rwt{e, P0, f}, es, None{}, Nil{}))), x, nc.rt(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Rwt{e, P0, f}, es, None{}, Nil{}), rt.rwt(Pd.OU(Nv.Sigs.of(ds), e, es, None{}, Nil{}), Pd.OU(Nv.Sigs.of(ds), f, es, None{}, Nil{}))), h)
    case Bk.Term.App{+q, +f, +y}:
      +c = Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(False{}, Cd.Quan.is_dead(q)), y, Gh.tns(es))
      +o = Pd.OU(Nv.Sigs.of(ds), Bk.Term.App{q, f, y}, es, None{}, Nil{})
      so.no(CN(Rw.RAW(ds, Bk.Term.App{q, f, y}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(o)), x, nc.rt(o, rt.app(c, Nv.Term.out(Nv.Sigs.of(ds), f, Gh.tns(es), Nv.Call.in_tree(c, None{}), Some{El.Term.takes(El.Term.head(f))}, Nv.Call.args(c, Nil{})), Pd.OU(Nv.Sigs.of(ds), y, es, None{}, Nil{}), Cd.Quan.is_dead(q))), h)
    case Bk.Term.Lam{+q, +b}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Lam{q, b}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Lam{q, b}, es, None{}, Nil{}))), x, nc.lam(Nv.Term.out(Nv.Sigs.of(ds), b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), L.arg0()), Gh.tns(es)}, None{}, None{}, Nv.Lam.rest(L.arg0())), q), h)
    case Bk.Term.Prj{+f}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Prj{f}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Prj{f}, es, None{}, Nil{}))), x, nc.prj(Nv.Term.out(Nv.Sigs.of(ds), f, Gh.tns(es), None{}, None{}, Nv.Prj.rest(L.arg0()))), h)
    case Bk.Term.Mat{+k, +a, +m}:
      +o = Nv.Mat.mode(L.arg0(), Nv.Mat.fields(a))
      so.no(CN(Rw.RAW(ds, Bk.Term.Mat{k, a, m}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Mat{k, a, m}, es, None{}, Nil{}))), x, nc.mat(Nv.Term.out(Nv.Sigs.of(ds), a, Gh.tns(es), None{}, None{}, Nv.Mat.hit(o, L.arg0())), Nv.Term.out(Nv.Sigs.of(ds), m, Gh.tns(es), None{}, None{}, Nv.Mat.miss(o, L.arg0())), o, k), h)
    case Bk.Term.Efq{}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Efq{}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Efq{}, es, None{}, Nil{}))), x, {==}, h)
    case Bk.Term.Typ{+z0}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Typ{z0}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Typ{z0}, es, None{}, Nil{}))), x, {==}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      so.no(CN(Rw.RAW(ds, Bk.Term.All{z0, z1, z2}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.All{z0, z1, z2}, es, None{}, Nil{}))), x, {==}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Sig{z0, z1, z2}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Sig{z0, z1, z2}, es, None{}, Nil{}))), x, {==}, h)
    case Bk.Term.Enu{+z0}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Enu{z0}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Enu{z0}, es, None{}, Nil{}))), x, {==}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      so.no(CN(Rw.RAW(ds, Bk.Term.Eql{z0, z1, z2}, es), Nv.Sigs.of(ds), x), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), Bk.Term.Eql{z0, z1, z2}, es, None{}, Nil{}))), x, {==}, h)

# the constant of a pair
def tup.cn(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +es: Gh.G, +x: Cd.Val, e: {Nv.Tup.const(q, Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), a, es, None{}, Nil{}))), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), b, es, None{}, Nil{})))) == Some{x} : Maybe<&2, Cd.Val>}) ->
  CN(Gh.G.tup{q, Rw.RAW(ds, a, es), Rw.RAW(ds, b, es)}, Nv.Sigs.of(ds), x):
  ct.tup(q, Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), a, es, None{}, Nil{}))), Nv.Code.const(N.rw(Pd.OU(Nv.Sigs.of(ds), b, es, None{}, Nil{}))), Nv.Sigs.of(ds), Rw.RAW(ds, a, es), Rw.RAW(ds, b, es), x, e, y => g => ct.raw(a, ds, es, y, g), y => g => ct.raw(b, ds, es, y, g))
