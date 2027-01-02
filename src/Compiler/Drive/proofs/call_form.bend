# Calls: a call whose other arguments are constants
# =================================================
#
# What Dr.St.sized does with a call that has a shape (Fc.Shape.of) is right: the operations of the
# shape give what K gives for the call.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/nodes.bend as N
import ../../Native/impl.bend as Nt
import ../../Prims/impl.bend as Pm
import ../../Prims/spec.bend as Ps
import ../../Build/impl.bend as Bd
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/proofs/sized.bend as Z
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_st.bend as St
import ./code_sym.bend as Sy
import ./name_eq.bend as Q
import ./val_num.bend as Vn
import ./call_num.bend as Nu
import ./call_prim.bend as Pr
import ./call_arith.bend as Ar
import ./call_held.bend as He
import ./call_words.bend as Wo
import ./call_does.bend as Do
import ./call_ret.bend as Re
import ./trie_kit.bend as Tk2
import ../../../Shared/f32.bend as F32
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A1
import ../../Build/proofs/prims.bend as Pri
import ../../../Book/impl.bend as Imp
import ./tab_view.bend as Tab
import ./tab_ix.bend as Tab2
import ../../Names/impl.bend as Im

# Numbers
# -------

# the symbols ss stand for the numbers zs
def con.nat(+n: Nat, v: Word(n), w: Word(n)) -> Cd.Val:
  Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.nil{}}}}

def fix.nullary() -> Fc.Par:
  Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}

def whole.book(x: R.Cx) -> Im.Trie<Imp.Def>:
  Pri.Defs.whole(D.Env.book(R.Cx.env(x)))

def holds.book(x: R.Cx) -> Ps.Holds(Pri.Defs.whole(D.Env.book(R.Cx.env(x))), D.Env.book(R.Cx.env(x))):
  Pri.whole.holds(D.Env.book(R.Cx.env(x)))

def Nums(+t: Dr.Tab, ss: List<&2, Dr.Sym>, -x: R.Cx, -r: D.Rho(), zs: List<&2, Nt.Number>) -> Data:
  match ss zs:
    case Nil{} Nil{}:
      Unit
    case Con{s, ss2} Con{z, zs2}:
      K1.P2(Do.Num(t, s, x, r, z), Nums(t, ss2, x, r, zs2))
    case _ _:
      Empty

# the list of the numbers zs
def vals(zs: List<&2, Nt.Number>) -> Cd.Val:
  match zs:
    case Nil{}:
      Cd.Val.nil{}
    case Con{z, rest}:
      Cd.Val.con{D.K.num(z), vals(rest)}

# in the table t they look like these numbers
def Lits(+t: Dr.Tab, ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>) -> Data:
  match ss zs:
    case Nil{} Nil{}:
      Unit
    case Con{s, ss2} Con{z, zs2}:
      K1.P2(Do.Lit(Dr.Tab.look(t, s), z), Lits(t, ss2, zs2))
    case _ _:
      Empty

def nums.keep(ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +m: Maybe<&2, Fl.Val>, +t: Dr.Tab, +p: Nt.Prim, +s1: Dr.Sym, +s2: Dr.Sym, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), ns: Nums(t, ss, x, r, zs)) ->
  Lits(Do.Named.tab(Dr.Prim.named.of(m, t, p, s1, s2)), ss, zs):
  match ss zs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+s, +ss2} Con{+z, +zs2}:
      (n1, n2) = ns
      (Do.prim.keeps(m, t, p, s1, s2, s, x, env, r, h, z, n1), nums.keep(ss2, zs2, m, t, p, s1, s2, x, env, r, h, n2))
    case Nil{} Con{_, _}:
      ns
    case Con{_, _} Nil{}:
      ns

def nums.grow(ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, -t: Dr.Tab, -t2: Dr.Tab, +x: R.Cx, +r: D.Rho(), +r2: D.Rho(), +g: R.Grown(r, r2), ns: Nums(t, ss, x, r, zs), ls: Lits(t2, ss, zs)) -> Nums(t2, ss, x, r2, zs):
  match ss zs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+s, +ss2} Con{+z, +zs2}:
      (n1, n2) = ns
      (d, _) = n1
      (l, ls2) = ls
      ((T.sym.grow(R.Cx.defs(x), r, r2, g, s, D.K.num(z), d), l), nums.grow(ss2, zs2, t, t2, x, r, r2, g, n2, ls2))
    case Nil{} Con{_, _}:
      ns
    case Con{_, _} Nil{}:
      ns

# A chain of operations
# ---------------------

def Named.sym(m: Dr.Named) -> Dr.Sym:
  match m:
    case Dr.Named{s, _}:
      s

# the operation p on the names of a and b gives z a name; the names ss stay
def step(+p: Nt.Prim, next: Dr.Sym -> Dr.Tab -> Dr.Named, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number, +n1: Do.Num(t, s1, x, r, a), +n2: Do.Num(t, s2, x, r, b),
  +e: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}, fw: R.Few(z, x, D.Rho.length(r)), +ss: List<&2, Dr.Sym>, +zs: List<&2, Nt.Number>, +ns: Nums(t, ss, x, r, zs), -v: Cd.Val,
  k: @+s: Dr.Sym -> @+t2: Dr.Tab -> @+r2: D.Rho() -> @+h2: R.TabOk(t2, x, env, r2) -> @+nz: Do.Num(t2, s, x, r2, z) -> @+n3: Nums(t2, ss, x, r2, zs) -> A.Makes(next(s, t2), x, env, r2, v)) -> A.Makes(Dr.Named.with(Dr.Prim.named(t, p, s1, s2), next), x, env, r, v):
  +l1 = Dr.Tab.look(t, s1)
  +l2 = Dr.Tab.look(t, s2)
  +m = Dr.Prim.fold(p, l1, l2)
  +f = {Do.prim.fold(l1, l2, p, a, b, z, e, Do.num.lit(t, s1, x, r, a, n1), Do.num.lit(t, s2, x, r, b, n2)) : Do.Folded(m, z)}
  {\{Dr.Named: +s3 => +t22 => \{Tuple: +r22 => \{Tuple: +g => \{Tuple: tb => dz => lz2 => ls2 => Do.makes.trans(next(s3, t22), x, env, r, r22, g, v, k(s3, t22, r22, tb, (dz, lz2), nums.grow(ss, zs, t, t22, x, r, r22, g, ns, ls2))); \{}}; \{}}; \{}}; \{}} : @nd2: Dr.Named -> @mk2: A.Makes(nd2, x, env, r, D.K.num(z)) -> @lz2: Do.Lit(Dr.Tab.look(Do.Named.tab(nd2), Named.sym(nd2)), z) -> @ls2: Lits(Do.Named.tab(nd2), ss, zs) -> A.Makes(Dr.Named.with(nd2, next), x, env, r, v)}(Dr.Prim.named.of(m, t, p, s1, s2), Do.prim.few(m, t, x, env, r, h, p, s1, s2, a, b, z, Do.num.den(t, s1, x, r, a, n1), Do.num.den(t, s2, x, r, b, n2), e, f, fw), {\{Some: _ => _ => f2 => f2; \{None: \{Dr.Tab: +es => +j => n => f2 => (+e2 = {Dr.Ent{None{}, Dr.Node.prim{p, s1, s2}, Dr.Sort.num{Nt.Prim.num(p)}, None{}} : Dr.Ent}; %Equal.sym(Dr.Ent, Dr.Tab.at(Dr.Tab{Dr.Ix.set(es, j, e2), 1n+j, n}, j), e2, (%Equal.sym(Bool, Nat.is_lt(j, 1n+j), True{}, A1.lt.next(j)) : {Tab.Entry(Dr.Ix.at(_, Dr.Ix.set(es, j, e2), j, 1n+j)) == e2 : Dr.Ent}; %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(Dr.Ix.set(es, j, e2), j), Some{e2}, Tab2.set.at(es, j, e2)) : {Tab.Entry(_) == e2 : Dr.Ent}; {==})) : Do.Lit(Dr.Look.of(j, _), z); Unit{}); \{}}; \{}}} : @m2: Maybe<&2, Fl.Val> -> @t3: Dr.Tab -> @f2: Do.Folded(m2, z) -> Do.Lit(Dr.Tab.look(Do.Named.tab(Dr.Prim.named.of(m2, t3, p, s1, s2)), Named.sym(Dr.Prim.named.of(m2, t3, p, s1, s2))), z)}(m, t, f), nums.keep(ss, zs, m, t, p, s1, s2, x, env, r, h, ns))

# the last one
def last(+p: Nt.Prim, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number, +n1: Do.Num(t, s1, x, r, a), +n2: Do.Num(t, s2, x, r, b),
  +e: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}, fw: R.Few(z, x, D.Rho.length(r))) -> A.Makes(Dr.Prim.named(t, p, s1, s2), x, env, r, D.K.num(z)):
  +l1 = Dr.Tab.look(t, s1)
  +l2 = Dr.Tab.look(t, s2)
  Do.prim.few(Dr.Prim.fold(p, l1, l2), t, x, env, r, h, p, s1, s2, a, b, z, Do.num.den(t, s1, x, r, a, n1), Do.num.den(t, s2, x, r, b, n2), e, Do.prim.fold(l1, l2, p, a, b, z, e, Do.num.lit(t, s1, x, r, a, n1), Do.num.lit(t, s2, x, r, b, n2)), fw)

# Words as U32s
# -------------

def Up(+n: Nat, w: Word(n)) -> Nt.Number:
  Nt.Number.u32{U32{Sd.Word.resize(n, 32n, w)}}

def up(+n: Nat, +w: Word(n), +y: Nt.Number) -> {Nt.Prim.run(Nt.Prim.word_u32{n}, Nt.Number.word{n, w}, y) == Some{Up(n, w)} : Maybe<&2, Nt.Number>}:
  Vn.number.if(Nat.is_eq(n, n), Up(n, w), K1.eq.refl(n))

def Low(+n: Nat, c: Word(32n)) -> Nt.Number:
  Nt.Number.word{n, Sd.Word.resize(32n, n, c)}

def low(+n: Nat, +l: K1.Yes(Nat.is_le(n, 32n)), +c: Word(32n), +y: Nt.Number) -> {Nt.Prim.run(Nt.Prim.u32_fit{n}, Nt.Number.u32{U32{c}}, y) == Some{Low(n, c)} : Maybe<&2, Nt.Number>}:
  Vn.number.if(Nat.is_le(n, 32n), Low(n, c), l)

# the first one of the names that stay
def first(-t: Dr.Tab, -s: Dr.Sym, -x: R.Cx, -r: D.Rho(), -z: Nt.Number, h: Nums(t, [s], x, r, [z])) -> Do.Num(t, s, x, r, z):
  (a, _) = h
  a

# the bits of the quotient and the remainder of x by b
def Split(+v: Word(32n), +b: U32) -> Cd.Val:
  Nu.Pair.of(D.K.num(Nt.Number.word{32n, F32.Float32.bits(U32.div(U32{v}, b))}), D.K.num(Nt.Number.u32{U32.mod(U32{v}, b)}))

# The step of the optimizer
# -------------------------

def two.right(ss: List<&2, Dr.Sym>, +p: Nt.Prim, +n: Nat, +l: K1.Yes(Nat.is_le(n, 32n)), +v: Word(n), +w: Word(n), +c: Word(32n), +e: {Nt.Prim.run(p, Up(n, v), Up(n, w)) == Some{Nt.Number.u32{U32{c}}} : Maybe<&2, Nt.Number>}, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, Nt.Number.word{n, w}]), +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +gv: He.Gave(x, n0, D.K.num(Low(n, c)), gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{p, n}, t, ss)), x, env):
  match ss:
    case Con{+s1, Con{+s2, Nil{}}}:
      (+n1, m1) = ns
      (+n2, _) = m1
      Re.ret.ok(Dr.Form.named(Fc.Form.two{p, n}, t, s1, s2), run, fs, t, o, x, env, r, n0, h, D.K.num(Low(n, c)), (+a = {Nt.Number.word{n, v} : Nt.Number}; +b = {Nt.Number.word{n, w} : Nt.Number}; +k = {Nt.Number.u32{U32{c}} : Nt.Number}; +V = D.K.num(Low(n, c)); step(Nt.Prim.word_u32{n}, s3 => t2 => Dr.Named.with(Dr.Prim.named(t2, Nt.Prim.word_u32{n}, s2, s2), s4 => t3 => Dr.Named.with(Dr.Prim.named(t3, p, s3, s4), +s5 => t4 => Dr.Prim.named(t4, Nt.Prim.u32_fit{n}, s5, s5))), t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n0, h), s1, s1, a, a, Up(n, v), n1, n1, up(n, v, a), Unit{}, [s2], [b], (n2, Unit{}), V, s3 => t2 => r2 => h2 => m3 => k2 => step(Nt.Prim.word_u32{n}, s4 => t3 => Dr.Named.with(Dr.Prim.named(t3, p, s3, s4), +s5 => t4 => Dr.Prim.named(t4, Nt.Prim.u32_fit{n}, s5, s5)), t2, x, env, r2, h2, s2, s2, b, b, Up(n, w), first(t2, s2, x, r2, b, k2), first(t2, s2, x, r2, b, k2), up(n, w, b), Unit{}, [s3], [Up(n, v)], (m3, Unit{}), V, s4 => t3 => r3 => h3 => m4 => k3 => step(p, +s5 => t4 => Dr.Prim.named(t4, Nt.Prim.u32_fit{n}, s5, s5), t3, x, env, r3, h3, s3, s4, Up(n, v), Up(n, w), k, first(t3, s3, x, r3, Up(n, v), k3), m4, e, Unit{}, Nil{}, Nil{}, Unit{}, V, s5 => t4 => r4 => h4 => m5 => k4 => last(Nt.Prim.u32_fit{n}, t4, x, env, r4, h4, s5, s5, k, k, Low(n, c), m5, m5, low(n, l, c, k), Unit{}))))), gs, sb, gv)
    case Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{p, n}, t, ss)), x, env), ns)
    case Con{+s1, Nil{}}:
      (_, m1) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{p, n}, t, [s1])), x, env), m1)
    case Con{_, Con{_, Con{_, _}}}:
      (_, m1) = ns
      (_, m2) = m1
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{p, n}, t, ss)), x, env), m2)

def one.right(ss: List<&2, Dr.Sym>, +p: Nt.Prim, +n: Nat, +l: K1.Yes(Nat.is_le(n, 32n)), +v: Word(n), +c: Word(32n), +e: {Nt.Prim.run(p, Up(n, v), Up(n, v)) == Some{Nt.Number.u32{U32{c}}} : Maybe<&2, Nt.Number>}, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}]), +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +gv: He.Gave(x, n0, D.K.num(Low(n, c)), gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{p, n}, t, ss)), x, env):
  match ss:
    case Con{+s1, Nil{}}:
      (+n1, _) = ns
      Re.ret.ok(Dr.Form.named(Fc.Form.one{p, n}, t, s1, s1), run, fs, t, o, x, env, r, n0, h, D.K.num(Low(n, c)), (+a = {Nt.Number.word{n, v} : Nt.Number}; +k = {Nt.Number.u32{U32{c}} : Nt.Number}; +V = D.K.num(Low(n, c)); step(Nt.Prim.word_u32{n}, +s3 => t2 => Dr.Named.with(Dr.Prim.named(t2, p, s3, s3), +s5 => t4 => Dr.Prim.named(t4, Nt.Prim.u32_fit{n}, s5, s5)), t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n0, h), s1, s1, a, a, Up(n, v), n1, n1, up(n, v, a), Unit{}, Nil{}, Nil{}, Unit{}, V, s3 => t2 => r2 => h2 => m3 => k2 => step(p, +s5 => t4 => Dr.Prim.named(t4, Nt.Prim.u32_fit{n}, s5, s5), t2, x, env, r2, h2, s3, s3, Up(n, v), Up(n, v), k, m3, m3, e, Unit{}, Nil{}, Nil{}, Unit{}, V, s5 => t4 => r4 => h4 => m5 => k4 => last(Nt.Prim.u32_fit{n}, t4, x, env, r4, h4, s5, s5, k, k, Low(n, c), m5, m5, low(n, l, c, k), Unit{})))), gs, sb, gv)
    case Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{p, n}, t, ss)), x, env), ns)
    case Con{_, Con{_, _}}:
      (_, m1) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{p, n}, t, ss)), x, env), m1)

def size.right(ss: List<&2, Dr.Sym>, +n: Nat, +m: Nat, +l: K1.Yes(Nat.is_le(m, 32n)), +v: Word(n), +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}]), +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +gv: He.Gave(x, n0, D.K.num(Low(m, Sd.Word.resize(n, 32n, v))), gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, m}, t, ss)), x, env):
  match ss:
    case Con{+s1, Nil{}}:
      (+n1, _) = ns
      Re.ret.ok(Dr.Form.named(Fc.Form.size{n, m}, t, s1, s1), run, fs, t, o, x, env, r, n0, h, D.K.num(Low(m, Sd.Word.resize(n, 32n, v))), (+a = {Nt.Number.word{n, v} : Nt.Number}; +c = {Sd.Word.resize(n, 32n, v) : Word(32n)}; step(Nt.Prim.word_u32{n}, +s3 => t2 => Dr.Prim.named(t2, Nt.Prim.u32_fit{m}, s3, s3), t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n0, h), s1, s1, a, a, Up(n, v), n1, n1, up(n, v, a), Unit{}, Nil{}, Nil{}, Unit{}, D.K.num(Low(m, c)), s3 => t2 => r2 => h2 => m3 => k2 => last(Nt.Prim.u32_fit{m}, t2, x, env, r2, h2, s3, s3, Up(n, v), Up(n, v), Low(m, c), m3, m3, low(m, l, c, Up(n, v)), Unit{}))), gs, sb, gv)
    case Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, m}, t, ss)), x, env), ns)
    case Con{_, Con{_, _}}:
      (_, m1) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, m}, t, ss)), x, env), m1)

def by.right(ss: List<&2, Dr.Sym>, +a: Nat, +n: Nat, +V: Cd.Val, +e: {Nu.Does.val(Fc.Does.divmod{}, Nt.Number.nat{a}, Nt.Number.nat{n}) == Some{V} : Maybe<&2, Cd.Val>}, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), ns: Nums(t, ss, x, r, [Nt.Number.nat{a}]), +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +gv: He.Gave(x, n0, V, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{n}, t, ss)), x, env):
  match ss:
    case Con{+s1, Nil{}}:
      (+n1, _) = ns
      Re.ret.ok(Dr.Form.named(Fc.Form.by{n}, t, s1, s1), run, fs, t, o, x, env, r, n0, h, V, Do.divmod.ok(t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n0, h), s1, Dr.Sym.imm{Fl.Val.nat{n}}, Nt.Number.nat{a}, Nt.Number.nat{n}, n1, ({==}, {==}), V, e, Re.big.gave(x, n0, V, gs, gv)), gs, sb, gv)
    case Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{n}, t, ss)), x, env), ns)
    case Con{_, Con{_, _}}:
      (_, m1) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{n}, t, ss)), x, env), m1)

def split.right(ss: List<&2, Dr.Sym>, +b: U32, +v: Word(32n), +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), ns: Nums(t, ss, x, r, [Nt.Number.word{32n, v}]), +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +gv: He.Gave(x, n0, Split(Sd.Word.resize(32n, 32n, v), b), gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, ss)), x, env):
  match ss:
    case Con{+s1, Nil{}}:
      (+n1, _) = ns
      +t1: Nt.Prim = Nt.Prim.u32_mod{}
      Re.ret.ok(Dr.Form.named(Fc.Form.split{b}, t, s1, s1), run, fs, t, o, x, env, r, n0, h, Split(Sd.Word.resize(32n, 32n, v), b), (+a = {Nt.Number.word{32n, v} : Nt.Number}; +c = {Sd.Word.resize(32n, 32n, v) : Word(32n)}; +u = {Nt.Number.u32{b} : Nt.Number}; +i = {Dr.Sym.imm{Fl.Val.u32{b}} : Dr.Sym}; +d = {Nt.Number.u32{U32.div(U32{c}, b)} : Nt.Number}; +m = {Nt.Number.u32{U32.mod(U32{c}, b)} : Nt.Number}; +w = {Nt.Number.word{32n, F32.Float32.bits(U32.div(U32{c}, b))} : Nt.Number}; +V = Split(c, b); step(Nt.Prim.word_u32{32n}, +s3 => t2 => Dr.Named.with(Dr.Prim.named(t2, Nt.Prim.u32_div{}, s3, i), +s4 => t3 => Dr.Named.with(Dr.Prim.named(t3, Nt.Prim.u32_word{}, s4, s4), s5 => t4 => Dr.Named.with(Dr.Prim.named(t4, t1, s3, i), s6 => t5 => Dr.Ctor.named(t5, Nt.Name.tuple(), [s5, s6])))), t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n0, h), s1, s1, a, a, Up(32n, v), n1, n1, up(32n, v, a), Unit{}, Nil{}, Nil{}, Unit{}, V, s3 => t2 => r2 => h2 => m3 => k2 => step(Nt.Prim.u32_div{}, +s4 => t3 => Dr.Named.with(Dr.Prim.named(t3, Nt.Prim.u32_word{}, s4, s4), s5 => t4 => Dr.Named.with(Dr.Prim.named(t4, t1, s3, i), s6 => t5 => Dr.Ctor.named(t5, Nt.Name.tuple(), [s5, s6]))), t2, x, env, r2, h2, s3, i, Up(32n, v), u, d, m3, ({==}, {==}), {==}, Unit{}, [s3], [Up(32n, v)], (m3, Unit{}), V, s4 => t3 => r3 => h3 => m4 => k3 => step(Nt.Prim.u32_word{}, s5 => t4 => Dr.Named.with(Dr.Prim.named(t4, t1, s3, i), s6 => t5 => Dr.Ctor.named(t5, Nt.Name.tuple(), [s5, s6])), t3, x, env, r3, h3, s4, s4, d, d, w, m4, m4, {\{U32: _ => {==}; \{}} : @u2: U32 -> {Nt.Prim.run(Nt.Prim.u32_word{}, Nt.Number.u32{u2}, d) == Some{Nt.Number.word{32n, F32.Float32.bits(u2)}} : Maybe<&2, Nt.Number>}}(U32.div(U32{c}, b)), Unit{}, [s3], [Up(32n, v)], k3, V, s5 => t4 => r4 => h4 => m5 => k4 => Do.pair.next(Dr.Prim.named(t4, t1, s3, i), x, env, r4, s5, w, m, Do.num.den(t4, s5, x, r4, w, m5), last(t1, t4, x, env, r4, h4, s3, i, Up(32n, v), u, m, first(t4, s3, x, r4, Up(32n, v), k4), ({==}, {==}), {==}, Unit{})))))), gs, sb, gv)
    case Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, ss)), x, env), ns)
    case Con{_, Con{_, _}}:
      (_, m1) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, ss)), x, env), m1)

# The call in K
# -------------

# the arguments of a call: the constants that ps says, and the values ws in between
def Fill(+kd: List<&2, Cd.Def>, ps: List<&2, Fc.Par>, ws: Cd.Val) -> Maybe<&2, Cd.Val>:
  match ps ws:
    case Nil{} Cd.Val.nil{}:
      Some{ws}
    case Con{Fc.Par.fix{v}, ps2} ws0:
      Cd.Atom.vals.con(D.Imm.den(kd, v), Fill(kd, ps2, ws0))
    case Con{Fc.Par.num{_}, ps2} Cd.Val.con{u, ws2}:
      Cd.Atom.vals.con(Some{u}, Fill(kd, ps2, ws2))
    case _ _:
      None{}

# the live arguments vs
def alive(vs: Cd.Val) -> Cd.Val:
  match vs:
    case Cd.Val.con{a, b}:
      N.ar(False{}, a, alive(b))
    case _:
      Cd.Val.nil{}

# K calls k with these arguments
def At(-ps: List<&2, Fc.Par>, -ws: Cd.Val, -x: R.Cx, -n0: Nat, -k: List<&2, Word(8n)>, -gs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Cd.Val, vs => K1.P2({Fill(R.Cx.defs(x), ps, ws) == Some{vs} : Maybe<&2, Cd.Val>}, {R.Cx.at(x, n0) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), alive(vs), gs) : Cd.Step})>

def gave.of(+x: R.Cx, +n0: Nat, +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, -ps: List<&2, Fc.Par>, -ws: Cd.Val, +us: Cd.Val, +V: Cd.Val, at: At(ps, ws, x, n0, k, gs), ef: {Fill(R.Cx.defs(x), ps, ws) == Some{us} : Maybe<&2, Cd.Val>},
  c: Pr.Calls(D.Env.book(R.Cx.env(x)), k, gs, alive(us), V)) -> He.Gave(x, n0, V, gs):
  (+vs, b1) = at
  (e1, e2) = b1
  +q = {K1.some.inj(Cd.Val, vs, us, (%e1 : {_ == Some{us} : Maybe<&2, Cd.Val>}; ef)) : {vs == us : Cd.Val}}
  He.gave(x, n0, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), alive(us), gs), V, gs, (%q : {R.Cx.at(x, n0) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), alive(_), gs) : Cd.Step}; e2), c)

def s.word_mul_go(+n: Nat, +l: K1.Yes(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_mul_go{}), +kz: K1.Yes(Nu.Kinds([Nt.Num.word{n}, Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.word{n, Word.zero(n)}}], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env):
  -t3 = Fc.Par.word(n)
  -t2: Fc.Par = Fc.Par.fix{Fl.Val.word{n, Word.zero(n)}}
  -t1 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env)
  Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(n), t3, t3, t2], vals(ys), x, n0, k, gs) -> t1,
    y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z, y2]) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(n), t3, t3, t2], vals([z, y2]), x, n0, k, gs) -> t1, v => Vn.word.use(n, y2, g2, z => @ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(n), t3, t3, t2], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> t1,
      w => ns => at => two.right(ss, Nt.Prim.u32_mul{}, n, l, v, w, Word.mul(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.mul(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.mul(n, v, w), Z.mul.of(32n, n, v, w, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.nat(n), t3, t3, t2], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.con{D.K.word(n, Word.zero(n)), Cd.Val.nil{}}}}}}, D.K.word(n, Word.mul(n, v, w)), at, {==}, Pr.k.word_mul_go(D.Env.book(R.Cx.env(x)), k, gs, hp, n, n, v, w, Word.zero(n))))))))(ns, at)

def s.word_inc(+n: Nat, +l: K1.Yes(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_inc{}), +kz: K1.Yes(Nu.Kinds([Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_inc{}, n}, t, ss)), x, env):
  +t2 = D.Env.book(R.Cx.env(x))
  -t1 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_inc{}, n}, t, ss)), x, env)
  Ar.one(zs, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> t1,
    y1 => g1 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals([z]), x, n0, k, gs) -> t1,
      v => ns => at => one.right(ss, Nt.Prim.u32_inc{}, n, l, v, Word.inc(32n, Sd.Word.resize(n, 32n, v)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.inc(32n, Sd.Word.resize(n, 32n, v))), Word.inc(n, v), Z.of1(32n, n, x => Word.inc(32n, x), x => Word.inc(n, x), v, l, Z.inc(32n, n, Sd.Word.resize(n, 32n, v), l))) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.nil{}}}, D.K.word(n, Word.inc(n, v)), at, {==}, Pr.two(Pm.Prim.word_inc{}, t2, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, Word.inc(n, v)), D.K.nat(n), D.K.word(n, v), D.K.word(n, Word.inc(n, v)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, Word.inc(n, v)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, Word.inc(n, v)), Ps.word_inc(t2, whole.book(x), holds.book(x), k, Pri.is.whole(t2, k, Pm.Prim.word_inc{}, hp), Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, n, v)))))))(ns, at)

def s.word_shl(+n: Nat, +l: K1.Yes(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_shl{}), +kz: K1.Yes(Nu.Kinds([Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_shl{}, n}, t, ss)), x, env):
  +t2 = D.Env.book(R.Cx.env(x))
  -t1 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_shl{}, n}, t, ss)), x, env)
  Ar.one(zs, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> t1,
    y1 => g1 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals([z]), x, n0, k, gs) -> t1,
      v => ns => at => one.right(ss, Nt.Prim.u32_shl{}, n, l, v, Word.shl(32n, Sd.Word.resize(n, 32n, v)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.shl(32n, Sd.Word.resize(n, 32n, v))), Word.shl(n, v), Z.of1(32n, n, x => Word.shl(32n, x), x => Word.shl(n, x), v, l, Z.shl(32n, n, Sd.Word.resize(n, 32n, v), l))) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.nil{}}}, D.K.word(n, Word.shl(n, v)), at, {==}, Pr.two(Pm.Prim.word_shl{}, t2, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, Word.shl(n, v)), D.K.nat(n), D.K.word(n, v), D.K.word(n, Word.shl(n, v)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, Word.shl(n, v)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, Word.shl(n, v)), Ps.word_shl(t2, whole.book(x), holds.book(x), k, Pri.is.whole(t2, k, Pm.Prim.word_shl{}, hp), Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, n, v)))))))(ns, at)

def s.word_shr(+n: Nat, +l: K1.Yes(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_shr{}), +kz: K1.Yes(Nu.Kinds([Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_shr{}, n}, t, ss)), x, env):
  +t2 = D.Env.book(R.Cx.env(x))
  -t1 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_shr{}, n}, t, ss)), x, env)
  Ar.one(zs, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> t1,
    y1 => g1 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals([z]), x, n0, k, gs) -> t1,
      v => ns => at => one.right(ss, Nt.Prim.u32_shr{}, n, l, v, Word.shr(32n, Sd.Word.resize(n, 32n, v)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.shr(32n, Sd.Word.resize(n, 32n, v))), Word.shr(n, v), Z.shr(32n, n, v, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.nil{}}}, D.K.word(n, Word.shr(n, v)), at, {==}, Pr.two(Pm.Prim.word_shr{}, t2, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, Word.shr(n, v)), D.K.nat(n), D.K.word(n, v), D.K.word(n, Word.shr(n, v)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, Word.shr(n, v)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, Word.shr(n, v)), Ps.word_shr(t2, whole.book(x), holds.book(x), k, Pri.is.whole(t2, k, Pm.Prim.word_shr{}, hp), Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, n, v)))))))(ns, at)

def s.word_pad(+n: Nat, +m: Nat, +l: K1.Yes(Nat.is_le(Nat.add(n, m), 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_pad{}), +kz: K1.Yes(Nu.Kinds([Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, Nat.add(n, m)}, t, ss)), x, env):
  +t3 = D.Env.book(R.Cx.env(x))
  -t1 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, Nat.add(n, m)}, t, ss)), x, env)
  Ar.one(zs, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> t1,
    y1 => g1 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(n)], vals([z]), x, n0, k, gs) -> t1,
      v => ns => at => (-t2 = Sd.Word.resize(32n, Nat.add(n, m), Sd.Word.resize(n, 32n, v)); size.right(ss, n, Nat.add(n, m), l, v, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(Nat.add(n, m)), t2, Sd.Word.pad(n, m, v), (%W.resize.pad(n, m, v) : {t2 == _ : Word(Nat.add(n, m))}; Z.cut.to(32n, n, Nat.add(n, m), v, l))) : He.Gave(x, n0, D.K.word(Nat.add(n, m), _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(n)], vals([Nt.Number.word{n, v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.nat(m), Cd.Val.con{D.K.word(n, v), Cd.Val.nil{}}}}, D.K.word(Nat.add(n, m), Sd.Word.pad(n, m, v)), at, {==}, Pr.three(Pm.Prim.word_pad{}, t3, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.nat(m), Ps.T.word(n, v), Ps.T.word(Nat.add(n, m), Sd.Word.pad(n, m, v)), D.K.nat(n), D.K.nat(m), D.K.word(n, v), D.K.word(Nat.add(n, m), Sd.Word.pad(n, m, v)), Nu.val.nat(n), Nu.val.nat(m), Nu.val.word(n, v), Nu.val.word(Nat.add(n, m), Sd.Word.pad(n, m, v)), Nu.dat.nat(n), Nu.dat.nat(m), Nu.dat.word(n, v), Nu.dat.word(Nat.add(n, m), Sd.Word.pad(n, m, v)), Ps.word_pad(t3, whole.book(x), holds.book(x), k, Pri.is.whole(t3, k, Pm.Prim.word_pad{}, hp), n, m, v))))))))(ns, at)

def s.word_low(+n: Nat, +m: Nat, +l: K1.Yes(Nat.is_le(Nat.add(n, m), 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_low{}), +kz: K1.Yes(Nu.Kinds([Nt.Num.word{Nat.add(n, m)}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(Nat.add(n, m))], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{Nat.add(n, m), n}, t, ss)), x, env):
  +t4 = D.Env.book(R.Cx.env(x))
  -t3 = Fc.Par.word(Nat.add(n, m))
  -t1 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{Nat.add(n, m), n}, t, ss)), x, env)
  Ar.one(zs, Nt.Num.word{Nat.add(n, m)}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(m), t3], vals(ys), x, n0, k, gs) -> t1,
    y1 => g1 => Vn.word.use(Nat.add(n, m), y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(m), t3], vals([z]), x, n0, k, gs) -> t1,
      v => ns => at => (-t2 = Sd.Word.resize(32n, n, Sd.Word.resize(Nat.add(n, m), 32n, v)); size.right(ss, Nat.add(n, m), n, A1.le.left(n, m, 32n, l), v, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), t2, Sd.Word.low(n, m, v), (%W.resize.low(n, m, v) : {t2 == _ : Word(n)}; Z.cut.to(32n, Nat.add(n, m), n, v, A1.le.left(n, m, 32n, l)))) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.nat(m), t3], vals([Nt.Number.word{Nat.add(n, m), v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.nat(m), Cd.Val.con{D.K.word(Nat.add(n, m), v), Cd.Val.nil{}}}}, D.K.word(n, Sd.Word.low(n, m, v)), at, {==}, Pr.three(Pm.Prim.word_low{}, t4, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.nat(m), Ps.T.word(Nat.add(n, m), v), Ps.T.word(n, Sd.Word.low(n, m, v)), D.K.nat(n), D.K.nat(m), D.K.word(Nat.add(n, m), v), D.K.word(n, Sd.Word.low(n, m, v)), Nu.val.nat(n), Nu.val.nat(m), Nu.val.word(Nat.add(n, m), v), Nu.val.word(n, Sd.Word.low(n, m, v)), Nu.dat.nat(n), Nu.dat.nat(m), Nu.dat.word(Nat.add(n, m), v), Nu.dat.word(n, Sd.Word.low(n, m, v)), Ps.word_low(t4, whole.book(x), holds.book(x), k, Pri.is.whole(t4, k, Pm.Prim.word_low{}, hp), n, m, v))))))))(ns, at)

def s.nat_divmod_go(+m: Nat, ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.nat_divmod_go{}), +kz: K1.Yes(Nu.Kinds([Nt.Num.nat{}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.num{Nt.Num.nat{}}, Fc.Par.nat(m), Fc.Par.nat(0n), Fc.Par.nat(0n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{1n+m}, t, ss)), x, env):
  -t2 = Fc.Par.nat(0n)
  -t1 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{1n+m}, t, ss)), x, env)
  Ar.one(zs, Nt.Num.nat{}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.num{Nt.Num.nat{}}, Fc.Par.nat(m), t2, t2], vals(ys), x, n0, k, gs) -> t1,
    y1 => g1 => Vn.nat.use(y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.num{Nt.Num.nat{}}, Fc.Par.nat(m), t2, t2], vals([z]), x, n0, k, gs) -> t1,
      a => ns => at => by.right(ss, a, 1n+m, Nu.of.nat(a, m), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, gave.of(x, n0, k, gs, [Fc.Par.num{Nt.Num.nat{}}, Fc.Par.nat(m), t2, t2], vals([Nt.Number.nat{a}]), Cd.Val.con{D.K.nat(a), Cd.Val.con{D.K.nat(m), Cd.Val.con{D.K.nat(0n), Cd.Val.con{D.K.nat(0n), Cd.Val.nil{}}}}}, Nu.of.nat(a, m), at, {==}, Pr.k.nat_divmod_go(D.Env.book(R.Cx.env(x)), k, gs, hp, a, m)))))(ns, at)

def s.u32_divmod_go(+b: U32, +l: K1.Yes(Bool.not(U32.is_zero(b))), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.u32_divmod_go{}), +kz: K1.Yes(Nu.Kinds([Nt.Num.word{32n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(32n), Fc.Par.word(32n), Fc.Par.fix{Fl.Val.u32{b}}], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, ss)), x, env):
  +t2 = D.Env.book(R.Cx.env(x))
  -t1 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, ss)), x, env)
  Ar.one(zs, Nt.Num.word{32n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(32n), Fc.Par.word(32n), Fc.Par.fix{Fl.Val.u32{b}}], vals(ys), x, n0, k, gs) -> t1,
    y1 => g1 => Vn.word.use(32n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(32n), Fc.Par.word(32n), Fc.Par.fix{Fl.Val.u32{b}}], vals([z]), x, n0, k, gs) -> t1,
      v => ns => at => split.right(ss, b, v, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, v), v, Z.same(32n, v)) : He.Gave(x, n0, Split(_, b), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(32n), Fc.Par.word(32n), Fc.Par.fix{Fl.Val.u32{b}}], vals([Nt.Number.word{32n, v}]), Cd.Val.con{D.K.nat(32n), Cd.Val.con{D.K.word(32n, v), Cd.Val.con{D.K.u32(b), Cd.Val.nil{}}}}, Split(v, b), at, {==}, Pr.three(Pm.Prim.u32_divmod_go{}, t2, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(32n), Ps.T.word(32n, v), Ps.T.u32(b), Ps.T.both(Ps.T.word(32n, F32.Float32.bits(U32.div(U32{v}, b))), Ps.T.u32(U32.mod(U32{v}, b))), D.K.nat(32n), D.K.word(32n, v), D.K.u32(b), Nu.Pair.of(D.K.word(32n, F32.Float32.bits(U32.div(U32{v}, b))), D.K.u32(U32.mod(U32{v}, b))), Nu.val.nat(32n), Nu.val.word(32n, v), Nu.val.u32(b), (-t1 = Sp.Val.of(Ps.T.both(Ps.T.word(32n, F32.Float32.bits(U32.div(U32{v}, b))), Ps.T.u32(U32.mod(U32{v}, b)))); %Nu.val.word(32n, F32.Float32.bits(U32.div(U32{v}, b))) : {t1 == Nu.Pair.of(_, D.K.u32(U32.mod(U32{v}, b))) : Cd.Val}; %Nu.val.u32(U32.mod(U32{v}, b)) : {t1 == Nu.Pair.of(Sp.Val.of(Ps.T.word(32n, F32.Float32.bits(U32.div(U32{v}, b)))), _) : Cd.Val}; {==}), Nu.dat.nat(32n), Nu.dat.word(32n, v), Nu.dat.u32(b), Nu.dat.parts(F32.Float32.bits(U32.div(U32{v}, b)), U32.mod(U32{v}, b)), Ps.u32_divmod_go(t2, whole.book(x), holds.book(x), k, Pri.is.whole(t2, k, Pm.Prim.u32_divmod_go{}, hp), v, b, By.bool(U32.is_zero(b), b2 => @h2: K1.Yes(Bool.not(b2)) -> K1.No(b2), h2 => K1.ff(K1.No(True{}), h2), h2 => {==})(l))))))))(ns, at)
# what a shape promises: the names of its form stand for what K gives for the call
def Claim(h: Maybe<&2, Fc.Shape>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>) -> Type:
  match h:
    case Some{Fc.Shape{+ps, +g}}:
      @+ss: List<&2, Dr.Sym> -> @+zs: List<&2, Nt.Number> -> @+kz: K1.Yes(Nu.Kinds(Fc.Pars.nums(ps), zs)) -> @+ns: Nums(t, ss, x, r, zs) -> @+at: At(ps, vals(zs), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(g, t, ss)), x, env)
    case None{}:
      Unit

def when.ok(c: Bool, +sh: Fc.Shape, -run: Dr.Run, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n0: Nat, -k: List<&2, Word(8n)>, -gs: List<&2, Cd.Frame>,
  f: @+l: K1.Yes(c) -> Claim(Some{sh}, run, fs, t, o, x, env, r, n0, k, gs)) -> Claim(Fc.Shape.when(c, sh), run, fs, t, o, x, env, r, n0, k, gs):
  match c:
    case True{}:
      f({==})
    case False{}:
      Unit{}

# LEMMA: each shape of a primitive keeps its promise
def table(p: Pm.Prim, +n: Nat, +m: Nat, +b: Bool, +u: U32, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, p)) -> Claim(Fc.Shape.of(p, n, m, b, u), run, fs, t, o, x, env, r, n0, k, gs):
  match p:
    case Pm.Prim.flt{_}:
      Unit{}
    case Pm.Prim.nat_add{}:
      Unit{}
    case Pm.Prim.nat_sub{}:
      Unit{}
    case Pm.Prim.nat_mul{}:
      Unit{}
    case Pm.Prim.nat_double{}:
      Unit{}
    case Pm.Prim.nat_cmp{}:
      Unit{}
    case Pm.Prim.nat_is_eq{}:
      Unit{}
    case Pm.Prim.nat_is_ne{}:
      Unit{}
    case Pm.Prim.nat_is_lt{}:
      Unit{}
    case Pm.Prim.nat_is_le{}:
      Unit{}
    case Pm.Prim.nat_is_gt{}:
      Unit{}
    case Pm.Prim.nat_is_ge{}:
      Unit{}
    case Pm.Prim.nat_min{}:
      Unit{}
    case Pm.Prim.nat_max{}:
      Unit{}
    case Pm.Prim.word_cmp{}:
      Unit{}
    case Pm.Prim.word_to_nat{}:
      Unit{}
    case Pm.Prim.u32_add{}:
      Unit{}
    case Pm.Prim.u32_sub{}:
      Unit{}
    case Pm.Prim.u32_mul{}:
      Unit{}
    case Pm.Prim.u32_and{}:
      Unit{}
    case Pm.Prim.u32_or{}:
      Unit{}
    case Pm.Prim.u32_xor{}:
      Unit{}
    case Pm.Prim.u32_not{}:
      Unit{}
    case Pm.Prim.u32_inc{}:
      Unit{}
    case Pm.Prim.u32_shl{}:
      Unit{}
    case Pm.Prim.u32_shr{}:
      Unit{}
    case Pm.Prim.u32_shln{}:
      Unit{}
    case Pm.Prim.u32_shrn{}:
      Unit{}
    case Pm.Prim.u32_cmp{}:
      Unit{}
    case Pm.Prim.u32_is_eq{}:
      Unit{}
    case Pm.Prim.u32_is_ne{}:
      Unit{}
    case Pm.Prim.u32_is_lt{}:
      Unit{}
    case Pm.Prim.u32_is_le{}:
      Unit{}
    case Pm.Prim.u32_is_gt{}:
      Unit{}
    case Pm.Prim.u32_is_ge{}:
      Unit{}
    case Pm.Prim.u32_is_zero{}:
      Unit{}
    case Pm.Prim.u32_min{}:
      Unit{}
    case Pm.Prim.u32_max{}:
      Unit{}
    case Pm.Prim.u32_to_nat{}:
      Unit{}
    case Pm.Prim.u32_popcount{}:
      Unit{}
    case Pm.Prim.u32_ctz{}:
      Unit{}
    case Pm.Prim.u32_log2{}:
      Unit{}
    case Pm.Prim.u32_from_nat{}:
      Unit{}
    case Pm.Prim.byte_is_eq{}:
      Unit{}
    case Pm.Prim.byte_from_u32{}:
      Unit{}
    case Pm.Prim.byte_to_u32{}:
      Unit{}
    case Pm.Prim.bool_not{}:
      Unit{}
    case Pm.Prim.bool_and{}:
      Unit{}
    case Pm.Prim.bool_or{}:
      Unit{}
    case Pm.Prim.bool_xor{}:
      Unit{}
    case Pm.Prim.bool_cmp{}:
      Unit{}
    case Pm.Prim.bool_full_add{}:
      Unit{}
    case Pm.Prim.bool_pick{}:
      Unit{}
    case Pm.Prim.cmp_is_eq{}:
      Unit{}
    case Pm.Prim.cmp_is_lt{}:
      Unit{}
    case Pm.Prim.cmp_is_le{}:
      Unit{}
    case Pm.Prim.cmp_is_gt{}:
      Unit{}
    case Pm.Prim.cmp_is_ge{}:
      Unit{}
    case Pm.Prim.word_zero{}:
      Unit{}
    case Pm.Prim.word_not{}:
      +t2 = D.Env.book(R.Cx.env(x))
      when.ok(Nat.is_le(n, 32n), Fc.Shape.one(Nt.Prim.u32_not{}, n), run, fs, t, o, x, env, r, n0, k, gs, +l => ss => zs => kz => ns => at => (-t1 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_not{}, n}, t, ss)), x, env); Ar.one(zs, Nt.Num.word{n}, kz, ys9 => @ns11: Nums(t, ss, x, r, ys9) -> @at11: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(ys9), x, n0, k, gs) -> t1, y19 => g19 => Vn.word.use(n, y19, g19, z9 => @ns11: Nums(t, ss, x, r, [z9]) -> @at11: At([Fc.Par.nat(n), Fc.Par.word(n)], vals([z9]), x, n0, k, gs) -> t1, v9 => ns11 => at11 => one.right(ss, Nt.Prim.u32_not{}, n, l, v9, Word.not(32n, Sd.Word.resize(n, 32n, v9)), {==}, run, fs, t, o, x, env, r, n0, h, ns11, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.not(32n, Sd.Word.resize(n, 32n, v9))), Word.not(n, v9), Z.of1(32n, n, x => Word.not(32n, x), x => Word.not(n, x), v9, l, Z.not(32n, n, Sd.Word.resize(n, 32n, v9), l))) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v9}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v9), Cd.Val.nil{}}}, D.K.word(n, Word.not(n, v9)), at11, {==}, Pr.two(Pm.Prim.word_not{}, t2, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v9), Ps.T.word(n, Word.not(n, v9)), D.K.nat(n), D.K.word(n, v9), D.K.word(n, Word.not(n, v9)), Nu.val.nat(n), Nu.val.word(n, v9), Nu.val.word(n, Word.not(n, v9)), Nu.dat.nat(n), Nu.dat.word(n, v9), Nu.dat.word(n, Word.not(n, v9)), Ps.word_not(t2, whole.book(x), holds.book(x), k, Pri.is.whole(t2, k, Pm.Prim.word_not{}, hp), Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, n, v9)))))))(ns, at)))
    case Pm.Prim.word_and{}:
      +t5 = D.Env.book(R.Cx.env(x))
      -t4 = Fc.Par.word(n)
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_and{}, n), run, fs, t, o, x, env, r, n0, k, gs, +l => ss => zs => kz => ns => at => (-t3 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_and{}, n}, t, ss)), x, env); Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns3: Nums(t, ss, x, r, ys) -> @at3: At([Fc.Par.nat(n), t4, t4], vals(ys), x, n0, k, gs) -> t3, y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns3: Nums(t, ss, x, r, [z, y2]) -> @at3: At([Fc.Par.nat(n), t4, t4], vals([z, y2]), x, n0, k, gs) -> t3, v => Vn.word.use(n, y2, g2, z => @ns3: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at3: At([Fc.Par.nat(n), t4, t4], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> t3, w => ns3 => at3 => two.right(ss, Nt.Prim.u32_and{}, n, l, v, w, Word.and(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns3, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.and(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.and(n, v, w), Z.of2(32n, n, x => y => Word.and(32n, x, y), x => y => Word.and(n, x, y), v, w, l, Z.and(32n, n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w), l))) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), t4, t4], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), con.nat(n, v, w), D.K.word(n, Word.and(n, v, w)), at3, {==}, Pr.three(Pm.Prim.word_and{}, t5, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, w), Ps.T.word(n, Word.and(n, v, w)), D.K.nat(n), D.K.word(n, v), D.K.word(n, w), D.K.word(n, Word.and(n, v, w)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, w), Nu.val.word(n, Word.and(n, v, w)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, w), Nu.dat.word(n, Word.and(n, v, w)), Ps.word_and(t5, whole.book(x), holds.book(x), k, Pri.is.whole(t5, k, Pm.Prim.word_and{}, hp), Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, n, v, w))))))))(ns, at)))
    case Pm.Prim.word_or{}:
      +t8 = D.Env.book(R.Cx.env(x))
      -t7 = Fc.Par.word(n)
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_or{}, n), run, fs, t, o, x, env, r, n0, k, gs, +l => ss => zs => kz => ns => at => (-t6 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_or{}, n}, t, ss)), x, env); Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys2 => @ns4: Nums(t, ss, x, r, ys2) -> @at4: At([Fc.Par.nat(n), t7, t7], vals(ys2), x, n0, k, gs) -> t6, y12 => y22 => g12 => g22 => Vn.word.use(n, y12, g12, z2 => @ns4: Nums(t, ss, x, r, [z2, y22]) -> @at4: At([Fc.Par.nat(n), t7, t7], vals([z2, y22]), x, n0, k, gs) -> t6, v2 => Vn.word.use(n, y22, g22, z2 => @ns4: Nums(t, ss, x, r, [Nt.Number.word{n, v2}, z2]) -> @at4: At([Fc.Par.nat(n), t7, t7], vals([Nt.Number.word{n, v2}, z2]), x, n0, k, gs) -> t6, w2 => ns4 => at4 => two.right(ss, Nt.Prim.u32_or{}, n, l, v2, w2, Word.or(32n, Sd.Word.resize(n, 32n, v2), Sd.Word.resize(n, 32n, w2)), {==}, run, fs, t, o, x, env, r, n0, h, ns4, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.or(32n, Sd.Word.resize(n, 32n, v2), Sd.Word.resize(n, 32n, w2))), Word.or(n, v2, w2), Z.of2(32n, n, x => y => Word.or(32n, x, y), x => y => Word.or(n, x, y), v2, w2, l, Z.or(32n, n, Sd.Word.resize(n, 32n, v2), Sd.Word.resize(n, 32n, w2), l))) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), t7, t7], vals([Nt.Number.word{n, v2}, Nt.Number.word{n, w2}]), con.nat(n, v2, w2), D.K.word(n, Word.or(n, v2, w2)), at4, {==}, Pr.three(Pm.Prim.word_or{}, t8, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v2), Ps.T.word(n, w2), Ps.T.word(n, Word.or(n, v2, w2)), D.K.nat(n), D.K.word(n, v2), D.K.word(n, w2), D.K.word(n, Word.or(n, v2, w2)), Nu.val.nat(n), Nu.val.word(n, v2), Nu.val.word(n, w2), Nu.val.word(n, Word.or(n, v2, w2)), Nu.dat.nat(n), Nu.dat.word(n, v2), Nu.dat.word(n, w2), Nu.dat.word(n, Word.or(n, v2, w2)), Ps.word_or(t8, whole.book(x), holds.book(x), k, Pri.is.whole(t8, k, Pm.Prim.word_or{}, hp), Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, n, v2, w2))))))))(ns, at)))
    case Pm.Prim.word_xor{}:
      +t11 = D.Env.book(R.Cx.env(x))
      -t10 = Fc.Par.word(n)
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_xor{}, n), run, fs, t, o, x, env, r, n0, k, gs, +l => ss => zs => kz => ns => at => (-t9 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_xor{}, n}, t, ss)), x, env); Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys3 => @ns5: Nums(t, ss, x, r, ys3) -> @at5: At([Fc.Par.nat(n), t10, t10], vals(ys3), x, n0, k, gs) -> t9, y13 => y23 => g13 => g23 => Vn.word.use(n, y13, g13, z3 => @ns5: Nums(t, ss, x, r, [z3, y23]) -> @at5: At([Fc.Par.nat(n), t10, t10], vals([z3, y23]), x, n0, k, gs) -> t9, v3 => Vn.word.use(n, y23, g23, z3 => @ns5: Nums(t, ss, x, r, [Nt.Number.word{n, v3}, z3]) -> @at5: At([Fc.Par.nat(n), t10, t10], vals([Nt.Number.word{n, v3}, z3]), x, n0, k, gs) -> t9, w3 => ns5 => at5 => two.right(ss, Nt.Prim.u32_xor{}, n, l, v3, w3, Word.xor(32n, Sd.Word.resize(n, 32n, v3), Sd.Word.resize(n, 32n, w3)), {==}, run, fs, t, o, x, env, r, n0, h, ns5, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.xor(32n, Sd.Word.resize(n, 32n, v3), Sd.Word.resize(n, 32n, w3))), Word.xor(n, v3, w3), Z.of2(32n, n, x => y => Word.xor(32n, x, y), x => y => Word.xor(n, x, y), v3, w3, l, Z.xor(32n, n, Sd.Word.resize(n, 32n, v3), Sd.Word.resize(n, 32n, w3), l))) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), t10, t10], vals([Nt.Number.word{n, v3}, Nt.Number.word{n, w3}]), con.nat(n, v3, w3), D.K.word(n, Word.xor(n, v3, w3)), at5, {==}, Pr.three(Pm.Prim.word_xor{}, t11, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v3), Ps.T.word(n, w3), Ps.T.word(n, Word.xor(n, v3, w3)), D.K.nat(n), D.K.word(n, v3), D.K.word(n, w3), D.K.word(n, Word.xor(n, v3, w3)), Nu.val.nat(n), Nu.val.word(n, v3), Nu.val.word(n, w3), Nu.val.word(n, Word.xor(n, v3, w3)), Nu.dat.nat(n), Nu.dat.word(n, v3), Nu.dat.word(n, w3), Nu.dat.word(n, Word.xor(n, v3, w3)), Ps.word_xor(t11, whole.book(x), holds.book(x), k, Pri.is.whole(t11, k, Pm.Prim.word_xor{}, hp), Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, n, v3, w3))))))))(ns, at)))
    case Pm.Prim.word_shl_put{}:
      Unit{}
    case Pm.Prim.word_shl{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape.one(Nt.Prim.u32_shl{}, n), run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_shl(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_shr_pad{}:
      Unit{}
    case Pm.Prim.word_shr{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape.one(Nt.Prim.u32_shr{}, n), run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_shr(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_cmp_fin{}:
      Unit{}
    case Pm.Prim.word_inc{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape.one(Nt.Prim.u32_inc{}, n), run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_inc(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_adc{}:
      +t14 = Fc.Par.word(n)
      +t13: Fc.Par = Fc.Par.fix{Fl.Val.bool(True{})}
      +t12: Fc.Par = Fc.Par.fix{Fl.Val.bool(False{})}
      By.bool(b, b2 => Claim(Fc.Shape.of(Pm.Prim.word_adc{}, n, m, b2, u), run, fs, t, o, x, env, r, n0, k, gs), when.ok(Nat.is_le(n, 32n), Fc.Shape{[Fc.Par.nat(n), t14, t14, t13, fix.nullary(), t13], Fc.Form.two{Nt.Prim.u32_sub{}, n}}, run, fs, t, o, x, env, r, n0, k, gs, +l2 => ss2 => zs2 => kz2 => ns2 => at2 => (-t15 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_sub{}, n}, t, ss2)), x, env); Ar.two(zs2, Nt.Num.word{n}, Nt.Num.word{n}, kz2, ys8 => @ns10: Nums(t, ss2, x, r, ys8) -> @at10: At([Fc.Par.nat(n), t14, t14, t13, fix.nullary(), t13], vals(ys8), x, n0, k, gs) -> t15, y18 => y28 => g18 => g28 => Vn.word.use(n, y18, g18, z8 => @ns10: Nums(t, ss2, x, r, [z8, y28]) -> @at10: At([Fc.Par.nat(n), t14, t14, t13, fix.nullary(), t13], vals([z8, y28]), x, n0, k, gs) -> t15, v8 => Vn.word.use(n, y28, g28, z8 => @ns10: Nums(t, ss2, x, r, [Nt.Number.word{n, v8}, z8]) -> @at10: At([Fc.Par.nat(n), t14, t14, t13, fix.nullary(), t13], vals([Nt.Number.word{n, v8}, z8]), x, n0, k, gs) -> t15, w8 => ns10 => at10 => two.right(ss2, Nt.Prim.u32_sub{}, n, l2, v8, w8, Word.sub(32n, Sd.Word.resize(n, 32n, v8), Sd.Word.resize(n, 32n, w8)), {==}, run, fs, t, o, x, env, r, n0, h, ns10, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.sub(32n, Sd.Word.resize(n, 32n, v8), Sd.Word.resize(n, 32n, w8))), Word.sub(n, v8, w8), Z.sub.of(32n, n, v8, w8, l2)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), t14, t14, t13, fix.nullary(), t13], vals([Nt.Number.word{n, v8}, Nt.Number.word{n, w8}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v8), Cd.Val.con{D.K.word(n, w8), Cd.Val.con{D.K.bool(True{}), Cd.Val.con{D.K.ctor(Pm.Name.adc(), Cd.Val.nil{}), Cd.Val.con{D.K.bool(True{}), Cd.Val.nil{}}}}}}}, D.K.word(n, Word.sub(n, v8, w8)), at10, {==}, Pr.k.word_adc(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v8, w8, True{}, True{})))))))(ns2, at2))), when.ok(Nat.is_le(n, 32n), Fc.Shape{[Fc.Par.nat(n), t14, t14, t12, fix.nullary(), t12], Fc.Form.two{Nt.Prim.u32_add{}, n}}, run, fs, t, o, x, env, r, n0, k, gs, +l2 => ss2 => zs2 => kz2 => ns2 => at2 => (-t16 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_add{}, n}, t, ss2)), x, env); Ar.two(zs2, Nt.Num.word{n}, Nt.Num.word{n}, kz2, ys7 => @ns9: Nums(t, ss2, x, r, ys7) -> @at9: At([Fc.Par.nat(n), t14, t14, t12, fix.nullary(), t12], vals(ys7), x, n0, k, gs) -> t16, y17 => y27 => g17 => g27 => Vn.word.use(n, y17, g17, z7 => @ns9: Nums(t, ss2, x, r, [z7, y27]) -> @at9: At([Fc.Par.nat(n), t14, t14, t12, fix.nullary(), t12], vals([z7, y27]), x, n0, k, gs) -> t16, v7 => Vn.word.use(n, y27, g27, z7 => @ns9: Nums(t, ss2, x, r, [Nt.Number.word{n, v7}, z7]) -> @at9: At([Fc.Par.nat(n), t14, t14, t12, fix.nullary(), t12], vals([Nt.Number.word{n, v7}, z7]), x, n0, k, gs) -> t16, w7 => ns9 => at9 => two.right(ss2, Nt.Prim.u32_add{}, n, l2, v7, w7, Word.add(32n, Sd.Word.resize(n, 32n, v7), Sd.Word.resize(n, 32n, w7)), {==}, run, fs, t, o, x, env, r, n0, h, ns9, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.add(32n, Sd.Word.resize(n, 32n, v7), Sd.Word.resize(n, 32n, w7))), Word.add(n, v7, w7), Z.add.of(32n, n, v7, w7, l2)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), t14, t14, t12, fix.nullary(), t12], vals([Nt.Number.word{n, v7}, Nt.Number.word{n, w7}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v7), Cd.Val.con{D.K.word(n, w7), Cd.Val.con{D.K.bool(False{}), Cd.Val.con{D.K.ctor(Pm.Name.adc(), Cd.Val.nil{}), Cd.Val.con{D.K.bool(False{}), Cd.Val.nil{}}}}}}}, D.K.word(n, Word.add(n, v7, w7)), at9, {==}, Pr.k.word_adc(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v7, w7, False{}, False{})))))))(ns2, at2))))
    case Pm.Prim.word_add{}:
      +t19 = D.Env.book(R.Cx.env(x))
      -t18 = Fc.Par.word(n)
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_add{}, n), run, fs, t, o, x, env, r, n0, k, gs, +l => ss => zs => kz => ns => at => (-t17 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_add{}, n}, t, ss)), x, env); Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys4 => @ns6: Nums(t, ss, x, r, ys4) -> @at6: At([Fc.Par.nat(n), t18, t18], vals(ys4), x, n0, k, gs) -> t17, y14 => y24 => g14 => g24 => Vn.word.use(n, y14, g14, z4 => @ns6: Nums(t, ss, x, r, [z4, y24]) -> @at6: At([Fc.Par.nat(n), t18, t18], vals([z4, y24]), x, n0, k, gs) -> t17, v4 => Vn.word.use(n, y24, g24, z4 => @ns6: Nums(t, ss, x, r, [Nt.Number.word{n, v4}, z4]) -> @at6: At([Fc.Par.nat(n), t18, t18], vals([Nt.Number.word{n, v4}, z4]), x, n0, k, gs) -> t17, w4 => ns6 => at6 => two.right(ss, Nt.Prim.u32_add{}, n, l, v4, w4, Word.add(32n, Sd.Word.resize(n, 32n, v4), Sd.Word.resize(n, 32n, w4)), {==}, run, fs, t, o, x, env, r, n0, h, ns6, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.add(32n, Sd.Word.resize(n, 32n, v4), Sd.Word.resize(n, 32n, w4))), Word.add(n, v4, w4), Z.add.of(32n, n, v4, w4, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), t18, t18], vals([Nt.Number.word{n, v4}, Nt.Number.word{n, w4}]), con.nat(n, v4, w4), D.K.word(n, Word.add(n, v4, w4)), at6, {==}, Pr.three(Pm.Prim.word_add{}, t19, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v4), Ps.T.word(n, w4), Ps.T.word(n, Word.add(n, v4, w4)), D.K.nat(n), D.K.word(n, v4), D.K.word(n, w4), D.K.word(n, Word.add(n, v4, w4)), Nu.val.nat(n), Nu.val.word(n, v4), Nu.val.word(n, w4), Nu.val.word(n, Word.add(n, v4, w4)), Nu.dat.nat(n), Nu.dat.word(n, v4), Nu.dat.word(n, w4), Nu.dat.word(n, Word.add(n, v4, w4)), Ps.word_add(t19, whole.book(x), holds.book(x), k, Pri.is.whole(t19, k, Pm.Prim.word_add{}, hp), Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, n, v4, w4))))))))(ns, at)))
    case Pm.Prim.word_sub{}:
      +t22 = D.Env.book(R.Cx.env(x))
      -t21 = Fc.Par.word(n)
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_sub{}, n), run, fs, t, o, x, env, r, n0, k, gs, +l => ss => zs => kz => ns => at => (-t20 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_sub{}, n}, t, ss)), x, env); Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys5 => @ns7: Nums(t, ss, x, r, ys5) -> @at7: At([Fc.Par.nat(n), t21, t21], vals(ys5), x, n0, k, gs) -> t20, y15 => y25 => g15 => g25 => Vn.word.use(n, y15, g15, z5 => @ns7: Nums(t, ss, x, r, [z5, y25]) -> @at7: At([Fc.Par.nat(n), t21, t21], vals([z5, y25]), x, n0, k, gs) -> t20, v5 => Vn.word.use(n, y25, g25, z5 => @ns7: Nums(t, ss, x, r, [Nt.Number.word{n, v5}, z5]) -> @at7: At([Fc.Par.nat(n), t21, t21], vals([Nt.Number.word{n, v5}, z5]), x, n0, k, gs) -> t20, w5 => ns7 => at7 => two.right(ss, Nt.Prim.u32_sub{}, n, l, v5, w5, Word.sub(32n, Sd.Word.resize(n, 32n, v5), Sd.Word.resize(n, 32n, w5)), {==}, run, fs, t, o, x, env, r, n0, h, ns7, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.sub(32n, Sd.Word.resize(n, 32n, v5), Sd.Word.resize(n, 32n, w5))), Word.sub(n, v5, w5), Z.sub.of(32n, n, v5, w5, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), t21, t21], vals([Nt.Number.word{n, v5}, Nt.Number.word{n, w5}]), con.nat(n, v5, w5), D.K.word(n, Word.sub(n, v5, w5)), at7, {==}, Pr.three(Pm.Prim.word_sub{}, t22, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v5), Ps.T.word(n, w5), Ps.T.word(n, Word.sub(n, v5, w5)), D.K.nat(n), D.K.word(n, v5), D.K.word(n, w5), D.K.word(n, Word.sub(n, v5, w5)), Nu.val.nat(n), Nu.val.word(n, v5), Nu.val.word(n, w5), Nu.val.word(n, Word.sub(n, v5, w5)), Nu.dat.nat(n), Nu.dat.word(n, v5), Nu.dat.word(n, w5), Nu.dat.word(n, Word.sub(n, v5, w5)), Ps.word_sub(t22, whole.book(x), holds.book(x), k, Pri.is.whole(t22, k, Pm.Prim.word_sub{}, hp), Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, n, v5, w5))))))))(ns, at)))
    case Pm.Prim.word_mul_go{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape{[Fc.Par.nat(n), Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.word{n, Word.zero(n)}}], Fc.Form.two{Nt.Prim.u32_mul{}, n}}, run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_mul_go(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_mul{}:
      +t25 = D.Env.book(R.Cx.env(x))
      -t24 = Fc.Par.word(n)
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_mul{}, n), run, fs, t, o, x, env, r, n0, k, gs, +l => ss => zs => kz => ns => at => (-t23 = A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env); Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys6 => @ns8: Nums(t, ss, x, r, ys6) -> @at8: At([Fc.Par.nat(n), t24, t24], vals(ys6), x, n0, k, gs) -> t23, y16 => y26 => g16 => g26 => Vn.word.use(n, y16, g16, z6 => @ns8: Nums(t, ss, x, r, [z6, y26]) -> @at8: At([Fc.Par.nat(n), t24, t24], vals([z6, y26]), x, n0, k, gs) -> t23, v6 => Vn.word.use(n, y26, g26, z6 => @ns8: Nums(t, ss, x, r, [Nt.Number.word{n, v6}, z6]) -> @at8: At([Fc.Par.nat(n), t24, t24], vals([Nt.Number.word{n, v6}, z6]), x, n0, k, gs) -> t23, w6 => ns8 => at8 => two.right(ss, Nt.Prim.u32_mul{}, n, l, v6, w6, Word.mul(32n, Sd.Word.resize(n, 32n, v6), Sd.Word.resize(n, 32n, w6)), {==}, run, fs, t, o, x, env, r, n0, h, ns8, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.mul(32n, Sd.Word.resize(n, 32n, v6), Sd.Word.resize(n, 32n, w6))), Word.mul(n, v6, w6), Z.mul.of(32n, n, v6, w6, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), t24, t24], vals([Nt.Number.word{n, v6}, Nt.Number.word{n, w6}]), con.nat(n, v6, w6), D.K.word(n, Word.mul(n, v6, w6)), at8, {==}, Pr.three(Pm.Prim.word_mul{}, t25, k, gs, hp, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v6), Ps.T.word(n, w6), Ps.T.word(n, Word.mul(n, v6, w6)), D.K.nat(n), D.K.word(n, v6), D.K.word(n, w6), D.K.word(n, Word.mul(n, v6, w6)), Nu.val.nat(n), Nu.val.word(n, v6), Nu.val.word(n, w6), Nu.val.word(n, Word.mul(n, v6, w6)), Nu.dat.nat(n), Nu.dat.word(n, v6), Nu.dat.word(n, w6), Nu.dat.word(n, Word.mul(n, v6, w6)), Ps.word_mul(t25, whole.book(x), holds.book(x), k, Pri.is.whole(t25, k, Pm.Prim.word_mul{}, hp), Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, Imp.Quan.Q1{}, {==}, n, v6, w6))))))))(ns, at)))
    case Pm.Prim.word_low{}:
      when.ok(Nat.is_le(Nat.add(n, m), 32n), Fc.Shape{[Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(Nat.add(n, m))], Fc.Form.size{Nat.add(n, m), n}}, run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_low(n, m, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_pad{}:
      when.ok(Nat.is_le(Nat.add(n, m), 32n), Fc.Shape{[Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(n)], Fc.Form.size{n, Nat.add(n, m)}}, run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_pad(n, m, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.u32_lit0{}:
      Unit{}
    case Pm.Prim.u32_lit1{}:
      Unit{}
    case Pm.Prim.u32_lit_5{}:
      Unit{}
    case Pm.Prim.u32_lit_3{}:
      Unit{}
    case Pm.Prim.u32_lit_f{}:
      Unit{}
    case Pm.Prim.u32_lit_01{}:
      Unit{}
    case Pm.Prim.bool_to_u32{}:
      Unit{}
    case Pm.Prim.u32_log2_go{}:
      Unit{}
    case Pm.Prim.word_shl_out_con{}:
      Unit{}
    case Pm.Prim.word_shl_out{}:
      Unit{}
    case Pm.Prim.u32_divmod_go_fin{}:
      Unit{}
    case Pm.Prim.u32_divmod_go_shl{}:
      Unit{}
    case Pm.Prim.u32_divmod_go_rec{}:
      Unit{}
    case Pm.Prim.u32_divmod_go{}:
      when.ok(Bool.not(U32.is_zero(u)), Fc.Shape{[Fc.Par.nat(32n), Fc.Par.word(32n), Fc.Par.fix{Fl.Val.u32{u}}], Fc.Form.split{u}}, run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.u32_divmod_go(u, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.u32_div_fin{}:
      Unit{}
    case Pm.Prim.u32_div_if{}:
      Unit{}
    case Pm.Prim.u32_div{}:
      Unit{}
    case Pm.Prim.u32_mod_fin{}:
      Unit{}
    case Pm.Prim.u32_mod_if{}:
      Unit{}
    case Pm.Prim.u32_mod{}:
      Unit{}
    case Pm.Prim.nat_divmod_go{}:
      ss => zs => kz => ns => at => s.nat_divmod_go(m, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at)
    case Pm.Prim.nat_divmod{}:
      Unit{}

# a def that is the form of p0 is recognized as p0
def form.get(a: Maybe<&2, Fc.Arith>, d: Pm.Prim) -> Pm.Prim:
  match a:
    case Some{Fc.Arith.form{p}}:
      p
    case _:
      d

# whether a is a form
def form.yes(a: Maybe<&2, Fc.Arith>) -> Bool:
  match a:
    case Some{Fc.Arith.form{_}}:
      True{}
    case _:
      False{}

def form.inj(+p: Pm.Prim, +p0: Pm.Prim, e: {Some{Fc.Arith.form{p}} == Some{Fc.Arith.form{p0}} : Maybe<&2, Fc.Arith>}) -> {p == p0 : Pm.Prim}:
  %e : {form.get(Some{Fc.Arith.form{p}}, p0) == form.get(_, p0) : Pm.Prim}
  {==}

def form.is(p: Pm.Prim, +p0: Pm.Prim, e: {Fc.Arith.of(p) == Some{Fc.Arith.form{p0}} : Maybe<&2, Fc.Arith>}) -> {p == p0 : Pm.Prim}:
  match p:
    case Pm.Prim.flt{+f}:
      K1.ff({p == p0 : Pm.Prim}, (%By.maybe(F32.Flo, Fc.Flt.flo(f), m => K1.No(form.yes(Fc.Arith.flo(m))), {==}, +o => By.bool(F32.Flo.is_two(o), two => K1.No(form.yes(Fc.Arith.flo.of(two, o))), {==}, {==})) : {_ == True{} : Bool}; %e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_add{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_sub{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_mul{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_double{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_cmp{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_is_eq{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_is_ne{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_is_lt{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_is_le{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_is_gt{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_is_ge{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_min{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_max{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.word_cmp{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.word_to_nat{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_add{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_sub{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_mul{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_and{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_or{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_xor{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_not{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_inc{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_shl{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_shr{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_shln{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_shrn{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_cmp{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_is_eq{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_is_ne{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_is_lt{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_is_le{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_is_gt{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_is_ge{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_is_zero{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_min{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_max{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_to_nat{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_popcount{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_ctz{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_log2{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_from_nat{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.byte_is_eq{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.byte_from_u32{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.byte_to_u32{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.bool_not{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.bool_and{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.bool_or{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.bool_xor{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.bool_cmp{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.bool_full_add{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.bool_pick{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.cmp_is_eq{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.cmp_is_lt{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.cmp_is_le{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.cmp_is_gt{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.cmp_is_ge{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.word_zero{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.word_not{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_and{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_or{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_xor{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_shl_put{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.word_shl{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_shr_pad{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.word_shr{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_cmp_fin{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.word_inc{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_adc{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_add{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_sub{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_mul_go{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_mul{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_low{}:
      form.inj(p, p0, e)
    case Pm.Prim.word_pad{}:
      form.inj(p, p0, e)
    case Pm.Prim.u32_lit0{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_lit1{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_lit_5{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_lit_3{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_lit_f{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_lit_01{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.bool_to_u32{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_log2_go{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.word_shl_out_con{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.word_shl_out{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_divmod_go_fin{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_divmod_go_shl{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_divmod_go_rec{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_divmod_go{}:
      form.inj(p, p0, e)
    case Pm.Prim.u32_div_fin{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_div_if{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_div{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_mod_fin{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_mod_if{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.u32_mod{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))
    case Pm.Prim.nat_divmod_go{}:
      form.inj(p, p0, e)
    case Pm.Prim.nat_divmod{}:
      K1.ff({p == p0 : Pm.Prim}, (%e : {form.yes(Fc.Arith.of(p)) == form.yes(_) : Bool}; {==}))

# the words of a list with fewer of its values
def entry.mono(a: Cd.Val, +n: Nat, +i: Nat, +j: Nat, h: Ki.Le(i, j)) -> Ki.Le(Sp.Entry.words(a, n, i), Sp.Entry.words(a, n, j)):
  match a:
    case Cd.Val.nil{}:
      h
    case Cd.Val.tup{_, _, _}:
      K1.le.mono(n, i, j, h)
    case Cd.Val.lab{_}:
      K1.le.mono(n, i, j, h)
    case Cd.Val.rfl{}:
      K1.le.mono(n, i, j, h)
    case Cd.Val.opq{}:
      K1.le.mono(n, i, j, h)
    case Cd.Val.fun{_, _, _}:
      K1.le.mono(n, i, j, h)
    case Cd.Val.exp{_, _}:
      K1.le.mono(n, i, j, h)
    case Cd.Val.pap{_, _, _}:
      K1.le.mono(n, i, j, h)
    case Cd.Val.con{_, _}:
      K1.le.mono(n, i, j, h)

# what the arguments vs are, when ys are those that are numbers
def Seen(-ps: List<&2, Fc.Par>, -ys: List<&2, Dr.Sym>, -x: R.Cx, -r: D.Rho(), -vs: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, ws => K1.P3(R.is.defs2(x, r, ys, ws), {Fill(R.Cx.defs(x), ps, ws) == Some{vs} : Maybe<&2, Cd.Val>}, Ki.Le(Wo.all(ws), Wo.all(vs)))>

def seen(ps: List<&2, Fc.Par>, ss: List<&2, Dr.Sym>, +ys: List<&2, Dr.Sym>, +x: R.Cx, +r: D.Rho(), +vs: Cd.Val, e: {Dr.Pars.fit(ps, ss) == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>}, d: R.is.defs2(x, r, ss, vs)) -> Seen(ps, ys, x, r, vs):
  match ps ss:
    case Nil{} Nil{}:
      %K1.some.inj(List<&2, Dr.Sym>, ps, ys, e) : Seen(ps, _, x, r, vs)
      Sy.is.use(Cd.Val.nil{}, z => Seen(ps, ps, x, r, z), vs, d, (Cd.Val.nil{}, ({==}, ({==}, K1.le.refl(Wo.all(Cd.Val.nil{}))))))
    case Con{Fc.Par.fix{+v}, +ps2} Con{+s, +ss2}:
      -t2 = Dr.Pars.fit(ps2, ss2)
      -t1 = K1.P2({s == Dr.Sym.imm{v} : Dr.Sym}, {t2 == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>})
      +q = {By.bool.of(Dr.Sym.is_eq(s, Dr.Sym.imm{v}), b => @e2: {Dr.Pars.then(b, u => t2) == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>} -> t1, eb => e2 => (Q.sym.eq(s, Dr.Sym.imm{v}, eb), e2), eb => e2 => K1.none.some(List<&2, Dr.Sym>, t1, ys, e2))(e) : t1}
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, s), R.den.defs(x, r, ss2), z => Seen(ps, ys, x, r, z), vs, d,
        +u => +us => du => dus => {\{Tuple: +ws => \{Tuple: dw => \{Tuple: f => l => (ws, (dw, (Sy.con.mk(D.Imm.den(R.Cx.defs(x), v), Fill(R.Cx.defs(x), ps2, ws), u, us, (%K1.p2.fst({s == Dr.Sym.imm{v} : Dr.Sym}, {t2 == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>}, q) : R.Is(D.Sym.den(R.Cx.defs(x), r, _), u); du), f), K1.le.trans(Wo.all(ws), Wo.all(us), Wo.all(Cd.Val.con{u, us}), l, Wo.all.rest(u, us))))); \{}}; \{}}; \{}} : @h3: Seen(ps2, ys, x, r, us) -> Seen(Con{Fc.Par.fix{v}, ps2}, ys, x, r, Cd.Val.con{u, us})}(seen(ps2, ss2, ys, x, r, us, K1.p2.snd({s == Dr.Sym.imm{v} : Dr.Sym}, {t2 == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>}, q), dus)))
    case Con{Fc.Par.num{+t}, +ps2} Con{+s, +ss2}:
      Ki.sig.use(List<&2, Dr.Sym>, y2 => K1.P2({Dr.Pars.fit(ps2, ss2) == Some{y2} : Maybe<&2, List<&2, Dr.Sym>>}, {ys == Con{s, y2} : List<&2, Dr.Sym>}), Seen(ps, ys, x, r, vs), By.maybe(List<&2, Dr.Sym>, Dr.Pars.fit(ps2, ss2), m => @e3: {Dr.Pars.con(s, m) == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>} -> Sigma<&2, &2, List<&2, Dr.Sym>, y22 => K1.P2({m == Some{y22} : Maybe<&2, List<&2, Dr.Sym>>}, {ys == Con{s, y22} : List<&2, Dr.Sym>})>, e3 => K1.none.some(List<&2, Dr.Sym>, Sigma<&2, &2, List<&2, Dr.Sym>, y22 => K1.P2({None{} == Some{y22} : Maybe<&2, List<&2, Dr.Sym>>}, {ys == Con{s, y22} : List<&2, Dr.Sym>})>, ys, e3), +y22 => e3 => (y22, ({==}, Equal.sym(List<&2, Dr.Sym>, Con{s, y22}, ys, K1.some.inj(List<&2, Dr.Sym>, Con{s, y22}, ys, e3)))))(e),
        +y2 => q => K1.both({Dr.Pars.fit(ps2, ss2) == Some{y2} : Maybe<&2, List<&2, Dr.Sym>>}, {ys == Con{s, y2} : List<&2, Dr.Sym>}, Seen(ps, ys, x, r, vs), q, q1 => q2 => (%Equal.sym(List<&2, Dr.Sym>, ys, Con{s, y2}, q2) : Seen(ps, _, x, r, vs);
            Sy.con.use(D.Sym.den(R.Cx.defs(x), r, s), R.den.defs(x, r, ss2), z => Seen(ps, Con{s, y2}, x, r, z), vs, d,
              +u => +us => du => dus => {\{Tuple: +ws2 => \{Tuple: dw2 => \{Tuple: f2 => l2 => (Cd.Val.con{u, ws2}, (Sy.con.mk(D.Sym.den(R.Cx.defs(x), r, s), R.den.defs(x, r, y2), u, ws2, du, dw2), (Sy.con.mk(Some{u}, Fill(R.Cx.defs(x), ps2, ws2), u, us, {==}, f2), entry.mono(u, Wo.one(u), Wo.all(ws2), Wo.all(us), l2)))); \{}}; \{}}; \{}} : @h4: Seen(ps2, y2, x, r, us) -> Seen(Con{Fc.Par.num{t}, ps2}, Con{s, y2}, x, r, Cd.Val.con{u, us})}(seen(ps2, ss2, y2, x, r, us, q1, dus))))))
    case Nil{} Con{_, _}:
      K1.none.some(List<&2, Dr.Sym>, Seen(ps, ys, x, r, vs), ys, e)
    case Con{Fc.Par.fix{+v}, +ps2} Nil{}:
      K1.none.some(List<&2, Dr.Sym>, Seen(ps, ys, x, r, vs), ys, e)
    case Con{Fc.Par.num{+t}, +ps2} Nil{}:
      K1.none.some(List<&2, Dr.Sym>, Seen(ps, ys, x, r, vs), ys, e)
