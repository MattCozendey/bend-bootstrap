# Calls: a call whose other arguments are constants
# =================================================
#
# What Dr.St.sized does with a call that has a shape (Fc.Shape.of) is right: the operations of the
# shape give what K gives for the call.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/nodes.bend as N
import ../../Naive/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Prims/impl.bend as Pm
import ../../Prims/spec.bend as Ps
import ../../Build/impl.bend as Bd
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/sized.bend as Z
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
import ../../../Shared/f32.bend as F32

# Numbers
# -------

# the symbols ss stand for the numbers zs
def Nums(+t: Dr.Tab, ss: List<&2, Dr.Sym>, -x: R.Cx, -r: D.Rho(), zs: List<&2, Nt.Number>) -> Data:
  match ss zs:
    case Nil{} Nil{}:
      Unit
    case Con{s, ss2} Con{z, zs2}:
      R.P2(Do.Num(t, s, x, r, z), Nums(t, ss2, x, r, zs2))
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
      R.P2(Do.Lit(Dr.Tab.look(t, s), z), Lits(t, ss2, zs2))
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

def sub.same(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub.same(p)

# the name of the number z looks like it
def new.lit(m: Maybe<&2, Fl.Val>, t: Dr.Tab, +p: Nt.Prim, +s1: Dr.Sym, +s2: Dr.Sym, +z: Nt.Number, f: Do.Folded(m, z)) ->
  Do.Lit(Dr.Tab.look(Do.Named.tab(Dr.Prim.named.of(m, t, p, s1, s2)), Named.sym(Dr.Prim.named.of(m, t, p, s1, s2))), z):
  match m t:
    case Some{+v} _:
      f
    case None{} Dr.Tab{+es, +j, +n}:
      +e = {Dr.Ent{None{}, Dr.Node.prim{p, s1, s2}, Dr.Sort.num{Nt.Prim.num(p)}, None{}} : Dr.Ent}
      %Equal.sym(Nat, Nat.sub(j, j), 0n, sub.same(j)) : Do.Lit(Dr.Look.of(j, Maybe.default(&2, Dr.Ent, List.get(&2, Dr.Ent, Con{e, es}, _), Dr.Ent.none())), z)
      Unit{}

def step.of(nd: Dr.Named, next: Dr.Sym -> Dr.Tab -> Dr.Named, -t: Dr.Tab, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +z: Nt.Number, mk: A.Makes(nd, x, env, r, D.K.num(z)), lz: Do.Lit(Dr.Tab.look(Do.Named.tab(nd), Named.sym(nd)), z),
  +ss: List<&2, Dr.Sym>, +zs: List<&2, Nt.Number>, ns: Nums(t, ss, x, r, zs), ls: Lits(Do.Named.tab(nd), ss, zs), -v: Cd.Val,
  k: @+s: Dr.Sym -> @+t2: Dr.Tab -> @+r2: D.Rho() -> @+h2: R.TabOk(t2, x, env, r2) -> @+nz: Do.Num(t2, s, x, r2, z) -> @+n3: Nums(t2, ss, x, r2, zs) -> A.Makes(next(s, t2), x, env, r2, v)) -> A.Makes(Dr.Named.with(nd, next), x, env, r, v):
  match nd:
    case Dr.Named{+s, +t2}:
      (+r2, b1) = mk
      (+g, b2) = b1
      (tb, dz) = b2
      Do.makes.trans(next(s, t2), x, env, r, r2, g, v, k(s, t2, r2, tb, (dz, lz), nums.grow(ss, zs, t, t2, x, r, r2, g, ns, ls)))

# the operation p on the names of a and b gives z a name; the names ss stay
def step(+p: Nt.Prim, next: Dr.Sym -> Dr.Tab -> Dr.Named, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number, +n1: Do.Num(t, s1, x, r, a), +n2: Do.Num(t, s2, x, r, b),
  +e: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}, fw: R.Few(z, x, D.Rho.length(r)), +ss: List<&2, Dr.Sym>, +zs: List<&2, Nt.Number>, +ns: Nums(t, ss, x, r, zs), -v: Cd.Val,
  k: @+s: Dr.Sym -> @+t2: Dr.Tab -> @+r2: D.Rho() -> @+h2: R.TabOk(t2, x, env, r2) -> @+nz: Do.Num(t2, s, x, r2, z) -> @+n3: Nums(t2, ss, x, r2, zs) -> A.Makes(next(s, t2), x, env, r2, v)) -> A.Makes(Dr.Named.with(Dr.Prim.named(t, p, s1, s2), next), x, env, r, v):
  +l1 = Dr.Tab.look(t, s1)
  +l2 = Dr.Tab.look(t, s2)
  +m = Dr.Prim.fold(p, l1, l2)
  +f = {Do.prim.fold(l1, l2, p, a, b, z, e, Do.num.lit(t, s1, x, r, a, n1), Do.num.lit(t, s2, x, r, b, n2)) : Do.Folded(m, z)}
  step.of(Dr.Prim.named.of(m, t, p, s1, s2), next, t, x, env, r, z, Do.prim.few(m, t, x, env, r, h, p, s1, s2, a, b, z, Do.num.den(t, s1, x, r, a, n1), Do.num.den(t, s2, x, r, b, n2), e, f, fw), new.lit(m, t, p, s1, s2, z, f),
    ss, zs, ns, nums.keep(ss, zs, m, t, p, s1, s2, x, env, r, h, ns), v, k)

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
  Vn.number.if(Nat.is_eq(n, n), Up(n, w), Vn.nat.same(n))

def Low(+n: Nat, c: Word(32n)) -> Nt.Number:
  Nt.Number.word{n, Sd.Word.resize(32n, n, c)}

def low(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), +c: Word(32n), +y: Nt.Number) -> {Nt.Prim.run(Nt.Prim.u32_fit{n}, Nt.Number.u32{U32{c}}, y) == Some{Low(n, c)} : Maybe<&2, Nt.Number>}:
  Vn.number.if(Nat.is_le(n, 32n), Low(n, c), l)

# the first one of the names that stay
def first(-t: Dr.Tab, -s: Dr.Sym, -x: R.Cx, -r: D.Rho(), -z: Nt.Number, h: Nums(t, [s], x, r, [z])) -> Do.Num(t, s, x, r, z):
  (a, _) = h
  a

# The names of a form
# -------------------

def two.ok(+p: Nt.Prim, +n: Nat, +l: R.True(Nat.is_le(n, 32n)), +v: Word(n), +w: Word(n), +c: Word(32n), +e: {Nt.Prim.run(p, Up(n, v), Up(n, w)) == Some{Nt.Number.u32{U32{c}}} : Maybe<&2, Nt.Number>},
  +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s1: Dr.Sym, +s2: Dr.Sym, +n1: Do.Num(t, s1, x, r, Nt.Number.word{n, v}), +n2: Do.Num(t, s2, x, r, Nt.Number.word{n, w})) ->
  A.Makes(Dr.Form.named(Fc.Form.two{p, n}, t, s1, s2), x, env, r, D.K.num(Low(n, c))):
  +a = {Nt.Number.word{n, v} : Nt.Number}
  +b = {Nt.Number.word{n, w} : Nt.Number}
  +k = {Nt.Number.u32{U32{c}} : Nt.Number}
  +V = D.K.num(Low(n, c))
  step(Nt.Prim.word_u32{n}, s3 => t2 => Dr.Named.with(Dr.Prim.named(t2, Nt.Prim.word_u32{n}, s2, s2), s4 => t3 => Dr.Named.with(Dr.Prim.named(t3, p, s3, s4), +s5 => t4 => Dr.Prim.named(t4, Nt.Prim.u32_fit{n}, s5, s5))), t, x, env, r, h, s1, s1, a, a, Up(n, v), n1, n1, up(n, v, a), Unit{}, [s2], [b], (n2, Unit{}), V,
    s3 => t2 => r2 => h2 => m3 => k2 => step(Nt.Prim.word_u32{n}, s4 => t3 => Dr.Named.with(Dr.Prim.named(t3, p, s3, s4), +s5 => t4 => Dr.Prim.named(t4, Nt.Prim.u32_fit{n}, s5, s5)), t2, x, env, r2, h2, s2, s2, b, b, Up(n, w), first(t2, s2, x, r2, b, k2), first(t2, s2, x, r2, b, k2), up(n, w, b), Unit{}, [s3], [Up(n, v)], (m3, Unit{}), V,
      s4 => t3 => r3 => h3 => m4 => k3 => step(p, +s5 => t4 => Dr.Prim.named(t4, Nt.Prim.u32_fit{n}, s5, s5), t3, x, env, r3, h3, s3, s4, Up(n, v), Up(n, w), k, first(t3, s3, x, r3, Up(n, v), k3), m4, e, Unit{}, Nil{}, Nil{}, Unit{}, V,
        s5 => t4 => r4 => h4 => m5 => k4 => last(Nt.Prim.u32_fit{n}, t4, x, env, r4, h4, s5, s5, k, k, Low(n, c), m5, m5, low(n, l, c, k), Unit{}))))

def one.ok(+p: Nt.Prim, +n: Nat, +l: R.True(Nat.is_le(n, 32n)), +v: Word(n), +c: Word(32n), +e: {Nt.Prim.run(p, Up(n, v), Up(n, v)) == Some{Nt.Number.u32{U32{c}}} : Maybe<&2, Nt.Number>},
  +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s1: Dr.Sym, +n1: Do.Num(t, s1, x, r, Nt.Number.word{n, v})) -> A.Makes(Dr.Form.named(Fc.Form.one{p, n}, t, s1, s1), x, env, r, D.K.num(Low(n, c))):
  +a = {Nt.Number.word{n, v} : Nt.Number}
  +k = {Nt.Number.u32{U32{c}} : Nt.Number}
  +V = D.K.num(Low(n, c))
  step(Nt.Prim.word_u32{n}, +s3 => t2 => Dr.Named.with(Dr.Prim.named(t2, p, s3, s3), +s5 => t4 => Dr.Prim.named(t4, Nt.Prim.u32_fit{n}, s5, s5)), t, x, env, r, h, s1, s1, a, a, Up(n, v), n1, n1, up(n, v, a), Unit{}, Nil{}, Nil{}, Unit{}, V,
    s3 => t2 => r2 => h2 => m3 => k2 => step(p, +s5 => t4 => Dr.Prim.named(t4, Nt.Prim.u32_fit{n}, s5, s5), t2, x, env, r2, h2, s3, s3, Up(n, v), Up(n, v), k, m3, m3, e, Unit{}, Nil{}, Nil{}, Unit{}, V,
      s5 => t4 => r4 => h4 => m5 => k4 => last(Nt.Prim.u32_fit{n}, t4, x, env, r4, h4, s5, s5, k, k, Low(n, c), m5, m5, low(n, l, c, k), Unit{})))

def size.ok(+n: Nat, +m: Nat, +l: R.True(Nat.is_le(m, 32n)), +v: Word(n), +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s1: Dr.Sym, +n1: Do.Num(t, s1, x, r, Nt.Number.word{n, v})) ->
  A.Makes(Dr.Form.named(Fc.Form.size{n, m}, t, s1, s1), x, env, r, D.K.num(Low(m, Sd.Word.resize(n, 32n, v)))):
  +a = {Nt.Number.word{n, v} : Nt.Number}
  +c = {Sd.Word.resize(n, 32n, v) : Word(32n)}
  step(Nt.Prim.word_u32{n}, +s3 => t2 => Dr.Prim.named(t2, Nt.Prim.u32_fit{m}, s3, s3), t, x, env, r, h, s1, s1, a, a, Up(n, v), n1, n1, up(n, v, a), Unit{}, Nil{}, Nil{}, Unit{}, D.K.num(Low(m, c)),
    s3 => t2 => r2 => h2 => m3 => k2 => last(Nt.Prim.u32_fit{m}, t2, x, env, r2, h2, s3, s3, Up(n, v), Up(n, v), Low(m, c), m3, m3, low(m, l, c, Up(n, v)), Unit{}))

def word.of(u: U32, +y: Nt.Number) -> {Nt.Prim.run(Nt.Prim.u32_word{}, Nt.Number.u32{u}, y) == Some{Nt.Number.word{32n, Ps.Bits(u)}} : Maybe<&2, Nt.Number>}:
  match u:
    case U32{_}:
      {==}

# the bits of the quotient and the remainder of x by b
def Split(+v: Word(32n), +b: U32) -> Cd.Val:
  Nu.Pair.of(D.K.num(Nt.Number.word{32n, Ps.Bits(U32.div(U32{v}, b))}), D.K.num(Nt.Number.u32{U32.mod(U32{v}, b)}))

def split.ok(+b: U32, +v: Word(32n), +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s1: Dr.Sym, +n1: Do.Num(t, s1, x, r, Nt.Number.word{32n, v})) ->
  A.Makes(Dr.Form.named(Fc.Form.split{b}, t, s1, s1), x, env, r, Split(Sd.Word.resize(32n, 32n, v), b)):
  +a = {Nt.Number.word{32n, v} : Nt.Number}
  +c = {Sd.Word.resize(32n, 32n, v) : Word(32n)}
  +u = {Nt.Number.u32{b} : Nt.Number}
  +i = {Dr.Sym.imm{Fl.Val.u32{b}} : Dr.Sym}
  +d = {Nt.Number.u32{U32.div(U32{c}, b)} : Nt.Number}
  +m = {Nt.Number.u32{U32.mod(U32{c}, b)} : Nt.Number}
  +w = {Nt.Number.word{32n, Ps.Bits(U32.div(U32{c}, b))} : Nt.Number}
  +V = Split(c, b)
  step(Nt.Prim.word_u32{32n}, +s3 => t2 => Dr.Named.with(Dr.Prim.named(t2, Nt.Prim.u32_div{}, s3, i), +s4 => t3 => Dr.Named.with(Dr.Prim.named(t3, Nt.Prim.u32_word{}, s4, s4), s5 => t4 => Dr.Named.with(Dr.Prim.named(t4, Nt.Prim.u32_mod{}, s3, i), s6 => t5 => Dr.Ctor.named(t5, Nt.Name.tuple(), [s5, s6])))),
    t, x, env, r, h, s1, s1, a, a, Up(32n, v), n1, n1, up(32n, v, a), Unit{}, Nil{}, Nil{}, Unit{}, V,
    s3 => t2 => r2 => h2 => m3 => k2 => step(Nt.Prim.u32_div{}, +s4 => t3 => Dr.Named.with(Dr.Prim.named(t3, Nt.Prim.u32_word{}, s4, s4), s5 => t4 => Dr.Named.with(Dr.Prim.named(t4, Nt.Prim.u32_mod{}, s3, i), s6 => t5 => Dr.Ctor.named(t5, Nt.Name.tuple(), [s5, s6]))),
      t2, x, env, r2, h2, s3, i, Up(32n, v), u, d, m3, ({==}, {==}), {==}, Unit{}, [s3], [Up(32n, v)], (m3, Unit{}), V,
      s4 => t3 => r3 => h3 => m4 => k3 => step(Nt.Prim.u32_word{}, s5 => t4 => Dr.Named.with(Dr.Prim.named(t4, Nt.Prim.u32_mod{}, s3, i), s6 => t5 => Dr.Ctor.named(t5, Nt.Name.tuple(), [s5, s6])),
        t3, x, env, r3, h3, s4, s4, d, d, w, m4, m4, word.of(U32.div(U32{c}, b), d), Unit{}, [s3], [Up(32n, v)], k3, V,
        s5 => t4 => r4 => h4 => m5 => k4 => Do.pair.next(Dr.Prim.named(t4, Nt.Prim.u32_mod{}, s3, i), x, env, r4, s5, w, m, Do.num.den(t4, s5, x, r4, w, m5),
          last(Nt.Prim.u32_mod{}, t4, x, env, r4, h4, s3, i, Up(32n, v), u, m, first(t4, s3, x, r4, Up(32n, v), k4), ({==}, {==}), {==}, Unit{})))))

# The step of the optimizer
# -------------------------

def two.right(ss: List<&2, Dr.Sym>, +p: Nt.Prim, +n: Nat, +l: R.True(Nat.is_le(n, 32n)), +v: Word(n), +w: Word(n), +c: Word(32n), +e: {Nt.Prim.run(p, Up(n, v), Up(n, w)) == Some{Nt.Number.u32{U32{c}}} : Maybe<&2, Nt.Number>}, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, Nt.Number.word{n, w}]), +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +gv: He.Gave(x, n0, D.K.num(Low(n, c)), gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{p, n}, t, ss)), x, env):
  match ss:
    case Con{+s1, Con{+s2, Nil{}}}:
      (+n1, m1) = ns
      (+n2, _) = m1
      Re.ret.ok(Dr.Form.named(Fc.Form.two{p, n}, t, s1, s2), run, fs, t, o, x, env, r, n0, h, D.K.num(Low(n, c)), two.ok(p, n, l, v, w, c, e, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n0, h), s1, s2, n1, n2), gs, sb, gv)
    case Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{p, n}, t, Nil{})), x, env), ns)
    case Con{+s1, Nil{}}:
      (_, m1) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{p, n}, t, [s1])), x, env), m1)
    case Con{+s1, Con{+s2, Con{+s3, +ss3}}}:
      (_, m1) = ns
      (_, m2) = m1
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{p, n}, t, Con{s1, Con{s2, Con{s3, ss3}}})), x, env), m2)

def one.right(ss: List<&2, Dr.Sym>, +p: Nt.Prim, +n: Nat, +l: R.True(Nat.is_le(n, 32n)), +v: Word(n), +c: Word(32n), +e: {Nt.Prim.run(p, Up(n, v), Up(n, v)) == Some{Nt.Number.u32{U32{c}}} : Maybe<&2, Nt.Number>}, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}]), +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +gv: He.Gave(x, n0, D.K.num(Low(n, c)), gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{p, n}, t, ss)), x, env):
  match ss:
    case Con{+s1, Nil{}}:
      (+n1, _) = ns
      Re.ret.ok(Dr.Form.named(Fc.Form.one{p, n}, t, s1, s1), run, fs, t, o, x, env, r, n0, h, D.K.num(Low(n, c)), one.ok(p, n, l, v, c, e, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n0, h), s1, n1), gs, sb, gv)
    case Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{p, n}, t, Nil{})), x, env), ns)
    case Con{+s1, Con{+s2, +ss2}}:
      (_, m1) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{p, n}, t, Con{s1, Con{s2, ss2}})), x, env), m1)

def size.right(ss: List<&2, Dr.Sym>, +n: Nat, +m: Nat, +l: R.True(Nat.is_le(m, 32n)), +v: Word(n), +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}]), +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +gv: He.Gave(x, n0, D.K.num(Low(m, Sd.Word.resize(n, 32n, v))), gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, m}, t, ss)), x, env):
  match ss:
    case Con{+s1, Nil{}}:
      (+n1, _) = ns
      Re.ret.ok(Dr.Form.named(Fc.Form.size{n, m}, t, s1, s1), run, fs, t, o, x, env, r, n0, h, D.K.num(Low(m, Sd.Word.resize(n, 32n, v))), size.ok(n, m, l, v, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n0, h), s1, n1), gs, sb, gv)
    case Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, m}, t, Nil{})), x, env), ns)
    case Con{+s1, Con{+s2, +ss2}}:
      (_, m1) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, m}, t, Con{s1, Con{s2, ss2}})), x, env), m1)

def by.right(ss: List<&2, Dr.Sym>, +a: Nat, +n: Nat, +V: Cd.Val, +e: {Nu.Does.val(Fc.Does.divmod{}, Nt.Number.nat{a}, Nt.Number.nat{n}) == Some{V} : Maybe<&2, Cd.Val>}, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), ns: Nums(t, ss, x, r, [Nt.Number.nat{a}]), +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +gv: He.Gave(x, n0, V, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{n}, t, ss)), x, env):
  match ss:
    case Con{+s1, Nil{}}:
      (+n1, _) = ns
      Re.ret.ok(Dr.Form.named(Fc.Form.by{n}, t, s1, s1), run, fs, t, o, x, env, r, n0, h, V, Do.divmod.ok(t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n0, h), s1, Dr.Sym.imm{Fl.Val.nat{n}}, Nt.Number.nat{a}, Nt.Number.nat{n}, n1, ({==}, {==}), V, e, Re.big.gave(x, n0, V, gs, gv)), gs, sb, gv)
    case Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{n}, t, Nil{})), x, env), ns)
    case Con{+s1, Con{+s2, +ss2}}:
      (_, m1) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{n}, t, Con{s1, Con{s2, ss2}})), x, env), m1)

def split.right(ss: List<&2, Dr.Sym>, +b: U32, +v: Word(32n), +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), ns: Nums(t, ss, x, r, [Nt.Number.word{32n, v}]), +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +gv: He.Gave(x, n0, Split(Sd.Word.resize(32n, 32n, v), b), gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, ss)), x, env):
  match ss:
    case Con{+s1, Nil{}}:
      (+n1, _) = ns
      Re.ret.ok(Dr.Form.named(Fc.Form.split{b}, t, s1, s1), run, fs, t, o, x, env, r, n0, h, Split(Sd.Word.resize(32n, 32n, v), b), split.ok(b, v, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n0, h), s1, n1), gs, sb, gv)
    case Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, Nil{})), x, env), ns)
    case Con{+s1, Con{+s2, +ss2}}:
      (_, m1) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, Con{s1, Con{s2, ss2}})), x, env), m1)

# The call in K
# -------------

# the arguments of a call: the constants that ps says, and the values ws in between
def Fill(+kd: List<&2, Cd.Def>, ps: List<&2, Fc.Par>, ws: Cd.Val) -> Maybe<&2, Cd.Val>:
  match ps ws:
    case Nil{} Cd.Val.nil{}:
      Some{Cd.Val.nil{}}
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
  Sigma<&2, &2, Cd.Val, vs => R.P2({Fill(R.Cx.defs(x), ps, ws) == Some{vs} : Maybe<&2, Cd.Val>}, {R.Cx.at(x, n0) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), alive(vs), gs) : Cd.Step})>

def gave.of(+x: R.Cx, +n0: Nat, +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, -ps: List<&2, Fc.Par>, -ws: Cd.Val, +us: Cd.Val, +V: Cd.Val, at: At(ps, ws, x, n0, k, gs), ef: {Fill(R.Cx.defs(x), ps, ws) == Some{us} : Maybe<&2, Cd.Val>},
  c: Pr.Calls(D.Env.book(R.Cx.env(x)), k, gs, alive(us), V)) -> He.Gave(x, n0, V, gs):
  (+vs, b1) = at
  (e1, e2) = b1
  +q = {Ki.some.inj(Cd.Val, vs, us, Equal.trans(Maybe<&2, Cd.Val>, Some{vs}, Fill(R.Cx.defs(x), ps, ws), Some{us}, Equal.sym(Maybe<&2, Cd.Val>, Fill(R.Cx.defs(x), ps, ws), Some{vs}, e1), ef)) : {vs == us : Cd.Val}}
  He.gave(x, n0, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), alive(us), gs), V, gs, (%q : {R.Cx.at(x, n0) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), alive(_), gs) : Cd.Step}; e2), c)

# The primitives
# --------------

def s.word_and(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_and{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}, Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_and{}, n}, t, ss)), x, env):
  Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_and{}, n}, t, ss)), x, env),
    y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z, y2]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([z, y2]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_and{}, n}, t, ss)), x, env), v => Vn.word.use(n, y2, g2, z => @ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_and{}, n}, t, ss)), x, env),
      w => ns => at => two.right(ss, Nt.Prim.u32_and{}, n, l, v, w, Word.and(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.and(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.and(n, v, w), Z.and.of(32n, n, v, w, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.nil{}}}}, D.K.word(n, Word.and(n, v, w)), at, {==}, Pr.k.word_and(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v, w)))))))(ns, at)

def s.word_or(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_or{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}, Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_or{}, n}, t, ss)), x, env):
  Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_or{}, n}, t, ss)), x, env),
    y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z, y2]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([z, y2]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_or{}, n}, t, ss)), x, env), v => Vn.word.use(n, y2, g2, z => @ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_or{}, n}, t, ss)), x, env),
      w => ns => at => two.right(ss, Nt.Prim.u32_or{}, n, l, v, w, Word.or(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.or(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.or(n, v, w), Z.or.of(32n, n, v, w, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.nil{}}}}, D.K.word(n, Word.or(n, v, w)), at, {==}, Pr.k.word_or(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v, w)))))))(ns, at)

def s.word_xor(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_xor{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}, Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_xor{}, n}, t, ss)), x, env):
  Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_xor{}, n}, t, ss)), x, env),
    y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z, y2]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([z, y2]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_xor{}, n}, t, ss)), x, env), v => Vn.word.use(n, y2, g2, z => @ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_xor{}, n}, t, ss)), x, env),
      w => ns => at => two.right(ss, Nt.Prim.u32_xor{}, n, l, v, w, Word.xor(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.xor(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.xor(n, v, w), Z.xor.of(32n, n, v, w, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.nil{}}}}, D.K.word(n, Word.xor(n, v, w)), at, {==}, Pr.k.word_xor(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v, w)))))))(ns, at)

def s.word_add(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_add{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}, Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_add{}, n}, t, ss)), x, env):
  Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_add{}, n}, t, ss)), x, env),
    y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z, y2]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([z, y2]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_add{}, n}, t, ss)), x, env), v => Vn.word.use(n, y2, g2, z => @ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_add{}, n}, t, ss)), x, env),
      w => ns => at => two.right(ss, Nt.Prim.u32_add{}, n, l, v, w, Word.add(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.add(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.add(n, v, w), Z.add.of(32n, n, v, w, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.nil{}}}}, D.K.word(n, Word.add(n, v, w)), at, {==}, Pr.k.word_add(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v, w)))))))(ns, at)

def s.word_sub(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_sub{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}, Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_sub{}, n}, t, ss)), x, env):
  Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_sub{}, n}, t, ss)), x, env),
    y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z, y2]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([z, y2]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_sub{}, n}, t, ss)), x, env), v => Vn.word.use(n, y2, g2, z => @ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_sub{}, n}, t, ss)), x, env),
      w => ns => at => two.right(ss, Nt.Prim.u32_sub{}, n, l, v, w, Word.sub(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.sub(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.sub(n, v, w), Z.sub.of(32n, n, v, w, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.nil{}}}}, D.K.word(n, Word.sub(n, v, w)), at, {==}, Pr.k.word_sub(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v, w)))))))(ns, at)

def s.word_mul(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_mul{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}, Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env):
  Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env),
    y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z, y2]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([z, y2]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env), v => Vn.word.use(n, y2, g2, z => @ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env),
      w => ns => at => two.right(ss, Nt.Prim.u32_mul{}, n, l, v, w, Word.mul(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.mul(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.mul(n, v, w), Z.mul.of(32n, n, v, w, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.nil{}}}}, D.K.word(n, Word.mul(n, v, w)), at, {==}, Pr.k.word_mul(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v, w)))))))(ns, at)

def s.word_adc_add(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_adc{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}, Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(False{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(False{})}], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_add{}, n}, t, ss)), x, env):
  Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(False{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(False{})}], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_add{}, n}, t, ss)), x, env),
    y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z, y2]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(False{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(False{})}], vals([z, y2]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_add{}, n}, t, ss)), x, env), v => Vn.word.use(n, y2, g2, z => @ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(False{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(False{})}], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_add{}, n}, t, ss)), x, env),
      w => ns => at => two.right(ss, Nt.Prim.u32_add{}, n, l, v, w, Word.add(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.add(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.add(n, v, w), Z.add.of(32n, n, v, w, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(False{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(False{})}], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.con{D.K.bool(False{}), Cd.Val.con{D.K.ctor(Pm.Name.adc(), Cd.Val.nil{}), Cd.Val.con{D.K.bool(False{}), Cd.Val.nil{}}}}}}}, D.K.word(n, Word.add(n, v, w)), at, {==}, Pr.k.word_adc(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v, w, False{}, False{})))))))(ns, at)

def s.word_adc_sub(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_adc{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}, Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(True{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(True{})}], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_sub{}, n}, t, ss)), x, env):
  Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(True{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(True{})}], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_sub{}, n}, t, ss)), x, env),
    y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z, y2]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(True{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(True{})}], vals([z, y2]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_sub{}, n}, t, ss)), x, env), v => Vn.word.use(n, y2, g2, z => @ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(True{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(True{})}], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_sub{}, n}, t, ss)), x, env),
      w => ns => at => two.right(ss, Nt.Prim.u32_sub{}, n, l, v, w, Word.sub(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.sub(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.sub(n, v, w), Z.sub.of(32n, n, v, w, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(True{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(True{})}], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.con{D.K.bool(True{}), Cd.Val.con{D.K.ctor(Pm.Name.adc(), Cd.Val.nil{}), Cd.Val.con{D.K.bool(True{}), Cd.Val.nil{}}}}}}}, D.K.word(n, Word.sub(n, v, w)), at, {==}, Pr.k.word_adc(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v, w, True{}, True{})))))))(ns, at)

def s.word_mul_go(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_mul_go{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}, Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.word{n, Word.zero(n)}}], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env):
  Ar.two(zs, Nt.Num.word{n}, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.word{n, Word.zero(n)}}], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env),
    y1 => y2 => g1 => g2 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z, y2]) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.word{n, Word.zero(n)}}], vals([z, y2]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env), v => Vn.word.use(n, y2, g2, z => @ns: Nums(t, ss, x, r, [Nt.Number.word{n, v}, z]) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.word{n, Word.zero(n)}}], vals([Nt.Number.word{n, v}, z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.two{Nt.Prim.u32_mul{}, n}, t, ss)), x, env),
      w => ns => at => two.right(ss, Nt.Prim.u32_mul{}, n, l, v, w, Word.mul(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.mul(32n, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, w))), Word.mul(n, v, w), Z.mul.of(32n, n, v, w, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.word{n, Word.zero(n)}}], vals([Nt.Number.word{n, v}, Nt.Number.word{n, w}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.con{D.K.word(n, w), Cd.Val.con{D.K.word(n, Word.zero(n)), Cd.Val.nil{}}}}}}, D.K.word(n, Word.mul(n, v, w)), at, {==}, Pr.k.word_mul_go(D.Env.book(R.Cx.env(x)), k, gs, hp, n, n, v, w, Word.zero(n))))))))(ns, at)

def s.word_not(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_not{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_not{}, n}, t, ss)), x, env):
  Ar.one(zs, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_not{}, n}, t, ss)), x, env),
    y1 => g1 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals([z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_not{}, n}, t, ss)), x, env),
      v => ns => at => one.right(ss, Nt.Prim.u32_not{}, n, l, v, Word.not(32n, Sd.Word.resize(n, 32n, v)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.not(32n, Sd.Word.resize(n, 32n, v))), Word.not(n, v), Z.not.of(32n, n, v, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.nil{}}}, D.K.word(n, Word.not(n, v)), at, {==}, Pr.k.word_not(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v))))))(ns, at)

def s.word_inc(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_inc{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_inc{}, n}, t, ss)), x, env):
  Ar.one(zs, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_inc{}, n}, t, ss)), x, env),
    y1 => g1 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals([z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_inc{}, n}, t, ss)), x, env),
      v => ns => at => one.right(ss, Nt.Prim.u32_inc{}, n, l, v, Word.inc(32n, Sd.Word.resize(n, 32n, v)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.inc(32n, Sd.Word.resize(n, 32n, v))), Word.inc(n, v), Z.inc.of(32n, n, v, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.nil{}}}, D.K.word(n, Word.inc(n, v)), at, {==}, Pr.k.word_inc(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v))))))(ns, at)

def s.word_shl(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_shl{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_shl{}, n}, t, ss)), x, env):
  Ar.one(zs, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_shl{}, n}, t, ss)), x, env),
    y1 => g1 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals([z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_shl{}, n}, t, ss)), x, env),
      v => ns => at => one.right(ss, Nt.Prim.u32_shl{}, n, l, v, Word.shl(32n, Sd.Word.resize(n, 32n, v)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.shl(32n, Sd.Word.resize(n, 32n, v))), Word.shl(n, v), Z.shl.of(32n, n, v, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.nil{}}}, D.K.word(n, Word.shl(n, v)), at, {==}, Pr.k.word_shl(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v))))))(ns, at)

def s.word_shr(+n: Nat, +l: R.True(Nat.is_le(n, 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_shr{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_shr{}, n}, t, ss)), x, env):
  Ar.one(zs, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_shr{}, n}, t, ss)), x, env),
    y1 => g1 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.word(n)], vals([z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.one{Nt.Prim.u32_shr{}, n}, t, ss)), x, env),
      v => ns => at => one.right(ss, Nt.Prim.u32_shr{}, n, l, v, Word.shr(32n, Sd.Word.resize(n, 32n, v)), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Word.shr(32n, Sd.Word.resize(n, 32n, v))), Word.shr(n, v), Z.shr(32n, n, v, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.word(n)], vals([Nt.Number.word{n, v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.word(n, v), Cd.Val.nil{}}}, D.K.word(n, Word.shr(n, v)), at, {==}, Pr.k.word_shr(D.Env.book(R.Cx.env(x)), k, gs, hp, n, v))))))(ns, at)

def s.word_pad(+n: Nat, +m: Nat, +l: R.True(Nat.is_le(Nat.add(n, m), 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_pad{}), +kz: R.True(Nu.Kinds([Nt.Num.word{n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, Nat.add(n, m)}, t, ss)), x, env):
  Ar.one(zs, Nt.Num.word{n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, Nat.add(n, m)}, t, ss)), x, env),
    y1 => g1 => Vn.word.use(n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(n)], vals([z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{n, Nat.add(n, m)}, t, ss)), x, env),
      v => ns => at => size.right(ss, n, Nat.add(n, m), l, v, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(Nat.add(n, m)), Sd.Word.resize(32n, Nat.add(n, m), Sd.Word.resize(n, 32n, v)), Sd.Word.pad(n, m, v), Z.pad.of(32n, n, m, v, l)) : He.Gave(x, n0, D.K.word(Nat.add(n, m), _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(n)], vals([Nt.Number.word{n, v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.nat(m), Cd.Val.con{D.K.word(n, v), Cd.Val.nil{}}}}, D.K.word(Nat.add(n, m), Sd.Word.pad(n, m, v)), at, {==}, Pr.k.word_pad(D.Env.book(R.Cx.env(x)), k, gs, hp, n, m, v))))))(ns, at)

def s.word_low(+n: Nat, +m: Nat, +l: R.True(Nat.is_le(Nat.add(n, m), 32n)), ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_low{}), +kz: R.True(Nu.Kinds([Nt.Num.word{Nat.add(n, m)}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(Nat.add(n, m))], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{Nat.add(n, m), n}, t, ss)), x, env):
  Ar.one(zs, Nt.Num.word{Nat.add(n, m)}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(Nat.add(n, m))], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{Nat.add(n, m), n}, t, ss)), x, env),
    y1 => g1 => Vn.word.use(Nat.add(n, m), y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(Nat.add(n, m))], vals([z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.size{Nat.add(n, m), n}, t, ss)), x, env),
      v => ns => at => size.right(ss, Nat.add(n, m), n, Z.le.sum(n, m, 32n, l), v, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(n), Sd.Word.resize(32n, n, Sd.Word.resize(Nat.add(n, m), 32n, v)), Sd.Word.low(n, m, v), Z.low.of(32n, n, m, v, l)) : He.Gave(x, n0, D.K.word(n, _), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(n), Fc.Par.nat(m), Fc.Par.word(Nat.add(n, m))], vals([Nt.Number.word{Nat.add(n, m), v}]), Cd.Val.con{D.K.nat(n), Cd.Val.con{D.K.nat(m), Cd.Val.con{D.K.word(Nat.add(n, m), v), Cd.Val.nil{}}}}, D.K.word(n, Sd.Word.low(n, m, v)), at, {==}, Pr.k.word_low(D.Env.book(R.Cx.env(x)), k, gs, hp, n, m, v))))))(ns, at)

def s.nat_divmod_go(+m: Nat, ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.nat_divmod_go{}), +kz: R.True(Nu.Kinds([Nt.Num.nat{}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.num{Nt.Num.nat{}}, Fc.Par.nat(m), Fc.Par.nat(0n), Fc.Par.nat(0n)], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{1n+m}, t, ss)), x, env):
  Ar.one(zs, Nt.Num.nat{}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.num{Nt.Num.nat{}}, Fc.Par.nat(m), Fc.Par.nat(0n), Fc.Par.nat(0n)], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{1n+m}, t, ss)), x, env),
    y1 => g1 => Vn.nat.use(y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.num{Nt.Num.nat{}}, Fc.Par.nat(m), Fc.Par.nat(0n), Fc.Par.nat(0n)], vals([z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.by{1n+m}, t, ss)), x, env),
      a => ns => at => by.right(ss, a, 1n+m, Nu.Pair.of(D.K.nat(Nat.div(a, 1n+m)), D.K.nat(Nat.mod(a, 1n+m))), {==}, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, gave.of(x, n0, k, gs, [Fc.Par.num{Nt.Num.nat{}}, Fc.Par.nat(m), Fc.Par.nat(0n), Fc.Par.nat(0n)], vals([Nt.Number.nat{a}]), Cd.Val.con{D.K.nat(a), Cd.Val.con{D.K.nat(m), Cd.Val.con{D.K.nat(0n), Cd.Val.con{D.K.nat(0n), Cd.Val.nil{}}}}}, Nu.Pair.of(D.K.nat(Nat.div(a, 1n+m)), D.K.nat(Nat.mod(a, 1n+m))), at, {==}, Pr.k.nat_divmod_go(D.Env.book(R.Cx.env(x)), k, gs, hp, a, m)))))(ns, at)

def not.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def s.u32_divmod_go(+b: U32, +l: {Bool.not(U32.is_zero(b)) == True{} : Bool}, ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.u32_divmod_go{}), +kz: R.True(Nu.Kinds([Nt.Num.word{32n}], zs)), ns: Nums(t, ss, x, r, zs), at: At([Fc.Par.nat(32n), Fc.Par.word(32n), Fc.Par.fix{Fl.Val.u32{b}}], vals(zs), x, n0, k, gs)) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, ss)), x, env):
  Ar.one(zs, Nt.Num.word{32n}, kz, ys => @ns: Nums(t, ss, x, r, ys) -> @at: At([Fc.Par.nat(32n), Fc.Par.word(32n), Fc.Par.fix{Fl.Val.u32{b}}], vals(ys), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, ss)), x, env),
    y1 => g1 => Vn.word.use(32n, y1, g1, z => @ns: Nums(t, ss, x, r, [z]) -> @at: At([Fc.Par.nat(32n), Fc.Par.word(32n), Fc.Par.fix{Fl.Val.u32{b}}], vals([z]), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(Fc.Form.split{b}, t, ss)), x, env),
      v => ns => at => split.right(ss, b, v, run, fs, t, o, x, env, r, n0, h, ns, gs, sb, (%Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, v), v, Z.same(32n, v)) : He.Gave(x, n0, Split(_, b), gs); gave.of(x, n0, k, gs, [Fc.Par.nat(32n), Fc.Par.word(32n), Fc.Par.fix{Fl.Val.u32{b}}], vals([Nt.Number.word{32n, v}]), Cd.Val.con{D.K.nat(32n), Cd.Val.con{D.K.word(32n, v), Cd.Val.con{D.K.u32(b), Cd.Val.nil{}}}}, Split(v, b), at, {==}, Pr.k.u32_divmod_go(D.Env.book(R.Cx.env(x)), k, gs, hp, v, b, not.true(U32.is_zero(b), l)))))))(ns, at)
# what a shape promises: the names of its form stand for what K gives for the call
def Claim(h: Maybe<&2, Fc.Shape>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>) -> Type:
  match h:
    case Some{Fc.Shape{+ps, +g}}:
      @+ss: List<&2, Dr.Sym> -> @+zs: List<&2, Nt.Number> -> @+kz: R.True(Nu.Kinds(Fc.Pars.nums(ps), zs)) -> @+ns: Nums(t, ss, x, r, zs) -> @+at: At(ps, vals(zs), x, n0, k, gs) -> A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Form.args(g, t, ss)), x, env)
    case None{}:
      Unit

def when.ok(c: Bool, +sh: Fc.Shape, -run: Dr.Run, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n0: Nat, -k: List<&2, Word(8n)>, -gs: List<&2, Cd.Frame>,
  f: @+l: {c == True{} : Bool} -> Claim(Some{sh}, run, fs, t, o, x, env, r, n0, k, gs)) -> Claim(Fc.Shape.when(c, sh), run, fs, t, o, x, env, r, n0, k, gs):
  match c:
    case True{}:
      f({==})
    case False{}:
      Unit{}

# the two sums of Word.adc
def adc.table(b: Bool, +n: Nat, +m: Nat, +u: U32, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n0: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n0), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +sb: St.Below(fs, x, r, gs), +hp: Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, Pm.Prim.word_adc{})) -> Claim(Fc.Shape.of(Pm.Prim.word_adc{}, n, m, b, u), run, fs, t, o, x, env, r, n0, k, gs):
  match b:
    case True{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape{[Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(True{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(True{})}], Fc.Form.two{Nt.Prim.u32_sub{}, n}}, run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_adc_sub(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case False{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape{[Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.bool(False{})}, Fc.Par.fix{Fl.Val.nullary(Pm.Name.adc())}, Fc.Par.fix{Fl.Val.bool(False{})}], Fc.Form.two{Nt.Prim.u32_add{}, n}}, run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_adc_add(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))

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
      when.ok(Nat.is_le(n, 32n), Fc.Shape.one(Nt.Prim.u32_not{}, n), run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_not(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_and{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_and{}, n), run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_and(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_or{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_or{}, n), run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_or(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_xor{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_xor{}, n), run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_xor(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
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
      adc.table(b, n, m, u, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp)
    case Pm.Prim.word_add{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_add{}, n), run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_add(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_sub{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_sub{}, n), run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_sub(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_mul_go{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape{[Fc.Par.nat(n), Fc.Par.nat(n), Fc.Par.word(n), Fc.Par.word(n), Fc.Par.fix{Fl.Val.word{n, Word.zero(n)}}], Fc.Form.two{Nt.Prim.u32_mul{}, n}}, run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_mul_go(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
    case Pm.Prim.word_mul{}:
      when.ok(Nat.is_le(n, 32n), Fc.Shape.two(Nt.Prim.u32_mul{}, n), run, fs, t, o, x, env, r, n0, k, gs, l => ss => zs => kz => ns => at => s.word_mul(n, l, ss, zs, run, fs, t, o, x, env, r, n0, h, k, gs, sb, hp, kz, ns, at))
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
  Equal.cong(Maybe<&2, Fc.Arith>, Pm.Prim, a => form.get(a, p0), Some{Fc.Arith.form{p}}, Some{Fc.Arith.form{p0}}, e)

def flo.of.no(two: Bool, -o: F32.Flo) -> {form.yes(Fc.Arith.flo.of(two, o)) == False{} : Bool}:
  match two:
    case True{}:
      {==}
    case False{}:
      {==}

def flo.no(m: Maybe<&2, F32.Flo>) -> {form.yes(Fc.Arith.flo(m)) == False{} : Bool}:
  match m:
    case Some{+o}:
      flo.of.no(F32.Flo.is_two(o), o)
    case None{}:
      {==}

def form.is(p: Pm.Prim, +p0: Pm.Prim, e: {Fc.Arith.of(p) == Some{Fc.Arith.form{p0}} : Maybe<&2, Fc.Arith>}) -> {p == p0 : Pm.Prim}:
  match p:
    case Pm.Prim.flt{+f}:
      K.ff({Pm.Prim.flt{f} == p0 : Pm.Prim}, Equal.trans(Bool, False{}, form.yes(Fc.Arith.flo(Fc.Flt.flo(f))), True{}, Equal.sym(Bool, form.yes(Fc.Arith.flo(Fc.Flt.flo(f))), False{}, flo.no(Fc.Flt.flo(f))), Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.flt{f}), Some{Fc.Arith.form{p0}}, e)))
    case Pm.Prim.nat_add{}:
      K.ff({Pm.Prim.nat_add{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_add{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_sub{}:
      K.ff({Pm.Prim.nat_sub{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_sub{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_mul{}:
      K.ff({Pm.Prim.nat_mul{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_mul{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_double{}:
      K.ff({Pm.Prim.nat_double{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_double{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_cmp{}:
      K.ff({Pm.Prim.nat_cmp{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_cmp{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_is_eq{}:
      K.ff({Pm.Prim.nat_is_eq{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_is_eq{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_is_ne{}:
      K.ff({Pm.Prim.nat_is_ne{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_is_ne{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_is_lt{}:
      K.ff({Pm.Prim.nat_is_lt{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_is_lt{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_is_le{}:
      K.ff({Pm.Prim.nat_is_le{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_is_le{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_is_gt{}:
      K.ff({Pm.Prim.nat_is_gt{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_is_gt{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_is_ge{}:
      K.ff({Pm.Prim.nat_is_ge{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_is_ge{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_min{}:
      K.ff({Pm.Prim.nat_min{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_min{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_max{}:
      K.ff({Pm.Prim.nat_max{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_max{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.word_cmp{}:
      K.ff({Pm.Prim.word_cmp{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.word_cmp{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.word_to_nat{}:
      K.ff({Pm.Prim.word_to_nat{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.word_to_nat{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_add{}:
      K.ff({Pm.Prim.u32_add{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_add{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_sub{}:
      K.ff({Pm.Prim.u32_sub{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_sub{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_mul{}:
      K.ff({Pm.Prim.u32_mul{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_mul{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_and{}:
      K.ff({Pm.Prim.u32_and{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_and{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_or{}:
      K.ff({Pm.Prim.u32_or{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_or{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_xor{}:
      K.ff({Pm.Prim.u32_xor{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_xor{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_not{}:
      K.ff({Pm.Prim.u32_not{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_not{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_inc{}:
      K.ff({Pm.Prim.u32_inc{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_inc{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_shl{}:
      K.ff({Pm.Prim.u32_shl{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_shl{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_shr{}:
      K.ff({Pm.Prim.u32_shr{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_shr{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_shln{}:
      K.ff({Pm.Prim.u32_shln{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_shln{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_shrn{}:
      K.ff({Pm.Prim.u32_shrn{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_shrn{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_cmp{}:
      K.ff({Pm.Prim.u32_cmp{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_cmp{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_is_eq{}:
      K.ff({Pm.Prim.u32_is_eq{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_is_eq{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_is_ne{}:
      K.ff({Pm.Prim.u32_is_ne{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_is_ne{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_is_lt{}:
      K.ff({Pm.Prim.u32_is_lt{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_is_lt{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_is_le{}:
      K.ff({Pm.Prim.u32_is_le{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_is_le{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_is_gt{}:
      K.ff({Pm.Prim.u32_is_gt{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_is_gt{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_is_ge{}:
      K.ff({Pm.Prim.u32_is_ge{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_is_ge{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_is_zero{}:
      K.ff({Pm.Prim.u32_is_zero{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_is_zero{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_min{}:
      K.ff({Pm.Prim.u32_min{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_min{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_max{}:
      K.ff({Pm.Prim.u32_max{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_max{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_to_nat{}:
      K.ff({Pm.Prim.u32_to_nat{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_to_nat{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_popcount{}:
      K.ff({Pm.Prim.u32_popcount{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_popcount{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_ctz{}:
      K.ff({Pm.Prim.u32_ctz{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_ctz{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_log2{}:
      K.ff({Pm.Prim.u32_log2{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_log2{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_from_nat{}:
      K.ff({Pm.Prim.u32_from_nat{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_from_nat{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.byte_is_eq{}:
      K.ff({Pm.Prim.byte_is_eq{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.byte_is_eq{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.byte_from_u32{}:
      K.ff({Pm.Prim.byte_from_u32{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.byte_from_u32{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.byte_to_u32{}:
      K.ff({Pm.Prim.byte_to_u32{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.byte_to_u32{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.bool_not{}:
      K.ff({Pm.Prim.bool_not{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.bool_not{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.bool_and{}:
      K.ff({Pm.Prim.bool_and{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.bool_and{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.bool_or{}:
      K.ff({Pm.Prim.bool_or{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.bool_or{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.bool_xor{}:
      K.ff({Pm.Prim.bool_xor{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.bool_xor{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.bool_cmp{}:
      K.ff({Pm.Prim.bool_cmp{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.bool_cmp{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.bool_full_add{}:
      K.ff({Pm.Prim.bool_full_add{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.bool_full_add{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.bool_pick{}:
      K.ff({Pm.Prim.bool_pick{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.bool_pick{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.cmp_is_eq{}:
      K.ff({Pm.Prim.cmp_is_eq{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.cmp_is_eq{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.cmp_is_lt{}:
      K.ff({Pm.Prim.cmp_is_lt{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.cmp_is_lt{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.cmp_is_le{}:
      K.ff({Pm.Prim.cmp_is_le{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.cmp_is_le{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.cmp_is_gt{}:
      K.ff({Pm.Prim.cmp_is_gt{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.cmp_is_gt{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.cmp_is_ge{}:
      K.ff({Pm.Prim.cmp_is_ge{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.cmp_is_ge{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.word_zero{}:
      K.ff({Pm.Prim.word_zero{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.word_zero{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.word_not{}:
      form.inj(Pm.Prim.word_not{}, p0, e)
    case Pm.Prim.word_and{}:
      form.inj(Pm.Prim.word_and{}, p0, e)
    case Pm.Prim.word_or{}:
      form.inj(Pm.Prim.word_or{}, p0, e)
    case Pm.Prim.word_xor{}:
      form.inj(Pm.Prim.word_xor{}, p0, e)
    case Pm.Prim.word_shl_put{}:
      K.ff({Pm.Prim.word_shl_put{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.word_shl_put{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.word_shl{}:
      form.inj(Pm.Prim.word_shl{}, p0, e)
    case Pm.Prim.word_shr_pad{}:
      K.ff({Pm.Prim.word_shr_pad{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.word_shr_pad{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.word_shr{}:
      form.inj(Pm.Prim.word_shr{}, p0, e)
    case Pm.Prim.word_cmp_fin{}:
      K.ff({Pm.Prim.word_cmp_fin{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.word_cmp_fin{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.word_inc{}:
      form.inj(Pm.Prim.word_inc{}, p0, e)
    case Pm.Prim.word_adc{}:
      form.inj(Pm.Prim.word_adc{}, p0, e)
    case Pm.Prim.word_add{}:
      form.inj(Pm.Prim.word_add{}, p0, e)
    case Pm.Prim.word_sub{}:
      form.inj(Pm.Prim.word_sub{}, p0, e)
    case Pm.Prim.word_mul_go{}:
      form.inj(Pm.Prim.word_mul_go{}, p0, e)
    case Pm.Prim.word_mul{}:
      form.inj(Pm.Prim.word_mul{}, p0, e)
    case Pm.Prim.word_low{}:
      form.inj(Pm.Prim.word_low{}, p0, e)
    case Pm.Prim.word_pad{}:
      form.inj(Pm.Prim.word_pad{}, p0, e)
    case Pm.Prim.u32_lit0{}:
      K.ff({Pm.Prim.u32_lit0{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_lit0{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_lit1{}:
      K.ff({Pm.Prim.u32_lit1{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_lit1{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_lit_5{}:
      K.ff({Pm.Prim.u32_lit_5{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_lit_5{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_lit_3{}:
      K.ff({Pm.Prim.u32_lit_3{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_lit_3{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_lit_f{}:
      K.ff({Pm.Prim.u32_lit_f{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_lit_f{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_lit_01{}:
      K.ff({Pm.Prim.u32_lit_01{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_lit_01{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.bool_to_u32{}:
      K.ff({Pm.Prim.bool_to_u32{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.bool_to_u32{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_log2_go{}:
      K.ff({Pm.Prim.u32_log2_go{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_log2_go{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.word_shl_out_con{}:
      K.ff({Pm.Prim.word_shl_out_con{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.word_shl_out_con{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.word_shl_out{}:
      K.ff({Pm.Prim.word_shl_out{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.word_shl_out{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_divmod_go_fin{}:
      K.ff({Pm.Prim.u32_divmod_go_fin{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_divmod_go_fin{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_divmod_go_shl{}:
      K.ff({Pm.Prim.u32_divmod_go_shl{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_divmod_go_shl{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_divmod_go_rec{}:
      K.ff({Pm.Prim.u32_divmod_go_rec{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_divmod_go_rec{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_divmod_go{}:
      form.inj(Pm.Prim.u32_divmod_go{}, p0, e)
    case Pm.Prim.u32_div_fin{}:
      K.ff({Pm.Prim.u32_div_fin{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_div_fin{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_div_if{}:
      K.ff({Pm.Prim.u32_div_if{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_div_if{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_div{}:
      K.ff({Pm.Prim.u32_div{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_div{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_mod_fin{}:
      K.ff({Pm.Prim.u32_mod_fin{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_mod_fin{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_mod_if{}:
      K.ff({Pm.Prim.u32_mod_if{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_mod_if{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.u32_mod{}:
      K.ff({Pm.Prim.u32_mod{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.u32_mod{}), Some{Fc.Arith.form{p0}}, e))
    case Pm.Prim.nat_divmod_go{}:
      form.inj(Pm.Prim.nat_divmod_go{}, p0, e)
    case Pm.Prim.nat_divmod{}:
      K.ff({Pm.Prim.nat_divmod{} == p0 : Pm.Prim}, Equal.cong(Maybe<&2, Fc.Arith>, Bool, a => form.yes(a), Fc.Arith.of(Pm.Prim.nat_divmod{}), Some{Fc.Arith.form{p0}}, e))

# Finding the numbers
# -------------------

def pars.then(b: Bool, +s: Dr.Sym, +v: Fl.Val, +rest: Maybe<&2, List<&2, Dr.Sym>>, +ys: List<&2, Dr.Sym>, eb: {Dr.Sym.is_eq(s, Dr.Sym.imm{v}) == b : Bool}, e: {Dr.Pars.then(b, u => rest) == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>}) ->
  R.P2({s == Dr.Sym.imm{v} : Dr.Sym}, {rest == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>}):
  match b:
    case True{}:
      (Q.sym.eq(s, Dr.Sym.imm{v}, eb), e)
    case False{}:
      Ki.none.some(List<&2, Dr.Sym>, R.P2({s == Dr.Sym.imm{v} : Dr.Sym}, {rest == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>}), ys, e)

def pars.con(m: Maybe<&2, List<&2, Dr.Sym>>, +s: Dr.Sym, +ys: List<&2, Dr.Sym>, e: {Dr.Pars.con(s, m) == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>}) ->
  Sigma<&2, &2, List<&2, Dr.Sym>, y2 => R.P2({m == Some{y2} : Maybe<&2, List<&2, Dr.Sym>>}, {ys == Con{s, y2} : List<&2, Dr.Sym>})>:
  match m:
    case Some{+y2}:
      (y2, ({==}, Equal.sym(List<&2, Dr.Sym>, Con{s, y2}, ys, Ki.some.inj(List<&2, Dr.Sym>, Con{s, y2}, ys, e))))
    case None{}:
      Ki.none.some(List<&2, Dr.Sym>, Sigma<&2, &2, List<&2, Dr.Sym>, y2 => R.P2({None{} == Some{y2} : Maybe<&2, List<&2, Dr.Sym>>}, {ys == Con{s, y2} : List<&2, Dr.Sym>})>, ys, e)

def entry.more(+n: Nat, +i: Nat, +j: Nat, h: Ki.Le(i, j)) -> Ki.Le(1n+Nat.add(n, i), 1n+Nat.add(n, j)):
  Li.lin([n, i, j], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))

# the words of a list with fewer of its values
def entry.mono(a: Cd.Val, +n: Nat, +i: Nat, +j: Nat, h: Ki.Le(i, j)) -> Ki.Le(Sp.Entry.words(a, n, i), Sp.Entry.words(a, n, j)):
  match a:
    case Cd.Val.nil{}:
      h
    case Cd.Val.tup{_, _, _}:
      entry.more(n, i, j, h)
    case Cd.Val.lab{_}:
      entry.more(n, i, j, h)
    case Cd.Val.rfl{}:
      entry.more(n, i, j, h)
    case Cd.Val.opq{}:
      entry.more(n, i, j, h)
    case Cd.Val.fun{_, _, _}:
      entry.more(n, i, j, h)
    case Cd.Val.exp{_, _}:
      entry.more(n, i, j, h)
    case Cd.Val.pap{_, _, _}:
      entry.more(n, i, j, h)
    case Cd.Val.con{_, _}:
      entry.more(n, i, j, h)

# what the arguments vs are, when ys are those that are numbers
def Seen(-ps: List<&2, Fc.Par>, -ys: List<&2, Dr.Sym>, -x: R.Cx, -r: D.Rho(), -vs: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, ws => R.P3(R.Is(D.Syms.den(R.Cx.defs(x), r, ys), ws), {Fill(R.Cx.defs(x), ps, ws) == Some{vs} : Maybe<&2, Cd.Val>}, Ki.Le(Wo.all(ws), Wo.all(vs)))>

def seen.fix(+ps: List<&2, Fc.Par>, +ys: List<&2, Dr.Sym>, +x: R.Cx, +r: D.Rho(), +v: Fl.Val, +u: Cd.Val, +us: Cd.Val, +du: R.Is(D.Imm.den(R.Cx.defs(x), v), u), h: Seen(ps, ys, x, r, us)) -> Seen(Con{Fc.Par.fix{v}, ps}, ys, x, r, Cd.Val.con{u, us}):
  (+ws, h1) = h
  (dw, h2) = h1
  (f, l) = h2
  (ws, (dw, (Sy.con.mk(D.Imm.den(R.Cx.defs(x), v), Fill(R.Cx.defs(x), ps, ws), u, us, du, f), Ki.le.trans(Wo.all(ws), Wo.all(us), Wo.all(Cd.Val.con{u, us}), l, Wo.all.rest(u, us)))))

def seen.num(+t: Nt.Num, +ps: List<&2, Fc.Par>, +s: Dr.Sym, +ys: List<&2, Dr.Sym>, +x: R.Cx, +r: D.Rho(), +u: Cd.Val, +us: Cd.Val, +du: R.Is(D.Sym.den(R.Cx.defs(x), r, s), u), h: Seen(ps, ys, x, r, us)) -> Seen(Con{Fc.Par.num{t}, ps}, Con{s, ys}, x, r, Cd.Val.con{u, us}):
  (+ws, h1) = h
  (dw, h2) = h1
  (f, l) = h2
  (Cd.Val.con{u, ws}, (Sy.con.mk(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, ys), u, ws, du, dw), (Sy.con.mk(Some{u}, Fill(R.Cx.defs(x), ps, ws), u, us, {==}, f), entry.mono(u, Wo.one(u), Wo.all(ws), Wo.all(us), l))))

def seen(ps: List<&2, Fc.Par>, ss: List<&2, Dr.Sym>, +ys: List<&2, Dr.Sym>, +x: R.Cx, +r: D.Rho(), +vs: Cd.Val, e: {Dr.Pars.fit(ps, ss) == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>}, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs)) -> Seen(ps, ys, x, r, vs):
  match ps ss:
    case Nil{} Nil{}:
      %Ki.some.inj(List<&2, Dr.Sym>, Nil{}, ys, e) : Seen(Nil{}, _, x, r, vs)
      Sy.is.use(Cd.Val.nil{}, z => Seen(Nil{}, Nil{}, x, r, z), vs, d, (Cd.Val.nil{}, ({==}, ({==}, Ki.le.refl(Wo.all(Cd.Val.nil{}))))))
    case Con{Fc.Par.fix{+v}, +ps2} Con{+s, +ss2}:
      +q = {pars.then(Dr.Sym.is_eq(s, Dr.Sym.imm{v}), s, v, Dr.Pars.fit(ps2, ss2), ys, {==}, e) : R.P2({s == Dr.Sym.imm{v} : Dr.Sym}, {Dr.Pars.fit(ps2, ss2) == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>})}
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, ss2), z => Seen(Con{Fc.Par.fix{v}, ps2}, ys, x, r, z), vs, d,
        u => us => du => dus => seen.fix(ps2, ys, x, r, v, u, us, (%Ki.fst({s == Dr.Sym.imm{v} : Dr.Sym}, {Dr.Pars.fit(ps2, ss2) == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>}, q) : R.Is(D.Sym.den(R.Cx.defs(x), r, _), u); du),
          seen(ps2, ss2, ys, x, r, us, Ki.snd({s == Dr.Sym.imm{v} : Dr.Sym}, {Dr.Pars.fit(ps2, ss2) == Some{ys} : Maybe<&2, List<&2, Dr.Sym>>}, q), dus)))
    case Con{Fc.Par.num{+t}, +ps2} Con{+s, +ss2}:
      Ki.sig.use(List<&2, Dr.Sym>, y2 => R.P2({Dr.Pars.fit(ps2, ss2) == Some{y2} : Maybe<&2, List<&2, Dr.Sym>>}, {ys == Con{s, y2} : List<&2, Dr.Sym>}), Seen(Con{Fc.Par.num{t}, ps2}, ys, x, r, vs), pars.con(Dr.Pars.fit(ps2, ss2), s, ys, e),
        +y2 => q => Ki.p2.use({Dr.Pars.fit(ps2, ss2) == Some{y2} : Maybe<&2, List<&2, Dr.Sym>>}, {ys == Con{s, y2} : List<&2, Dr.Sym>}, Seen(Con{Fc.Par.num{t}, ps2}, ys, x, r, vs), q,
          q1 => q2 => (%Equal.sym(List<&2, Dr.Sym>, ys, Con{s, y2}, q2) : Seen(Con{Fc.Par.num{t}, ps2}, _, x, r, vs);
            Sy.con.use(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, ss2), z => Seen(Con{Fc.Par.num{t}, ps2}, Con{s, y2}, x, r, z), vs, d,
              u => us => du => dus => seen.num(t, ps2, s, y2, x, r, u, us, du, seen(ps2, ss2, y2, x, r, us, q1, dus))))))
    case Nil{} Con{_, _}:
      Ki.none.some(List<&2, Dr.Sym>, Seen(Nil{}, ys, x, r, vs), ys, e)
    case Con{Fc.Par.fix{+v}, +ps2} Nil{}:
      Ki.none.some(List<&2, Dr.Sym>, Seen(Con{Fc.Par.fix{v}, ps2}, ys, x, r, vs), ys, e)
    case Con{Fc.Par.num{+t}, +ps2} Nil{}:
      Ki.none.some(List<&2, Dr.Sym>, Seen(Con{Fc.Par.num{t}, ps2}, ys, x, r, vs), ys, e)
