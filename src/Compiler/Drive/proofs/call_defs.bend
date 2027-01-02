# Calls: what is known of a def, and what K finds
# ================================================
#
# The code that K finds for a name and what Build knows of it (D.Info.of) come from
# the body of the first def of this name (found).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Prims/impl.bend as Pm
import ../../Build/impl.bend as Bd
import ../../Build/proofs/whole.bend as Bw
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ./den.bend as D
import ./info_spec.bend as Is
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

# The first def of a name
# -----------------------

# the def k of the body v, without what only the kernel needs
def core(k: List<&2, Word(8n)>, v: Bk.Term) -> Bk.Def:
  Bk.Def{k, Bk.Term.Efq{}, v, False{}}

def code.of(ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>, v2: Bk.Term) -> Cd.Def:
  Nv.Def.code(Nv.Sigs.of(ds), core(k, v2))


def core.of(m: Maybe<Bk.Term>, k: List<&2, Word(8n)>) -> Maybe<&2, Bk.Def>:
  match m:
    case Some{v}:
      Some{core(k, v)}
    case None{}:
      m

# Build's def of the name k has the body that Eval finds
def get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Te.get.of(k, ds) == core.of(Gh.bod(El.Book.get(ds, k)), k) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      -t1 = Nm.Trie.set(Bk.Def, n, Some{core(n, v)}, Bd.Defs.of(rest))
      By.bool.of(Sd.Name.is_eq(n, k), b => {Nm.Trie.get(Bk.Def, k, t1) == core.of(Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v, o}, El.Book.get(rest, k))), k) : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(n, k, e) : {Nm.Trie.get(Bk.Def, _, t1) == Some{core(_, v)} : Maybe<&2, Bk.Def>}; Np.get.same(Bk.Def, n, Some{core(n, v)}, Bd.Defs.of(rest))), e => (%get(rest, k) : {Nm.Trie.get(Bk.Def, k, t1) == _ : Maybe<&2, Bk.Def>}; Np.get.other(Bk.Def, k, n, Some{core(n, v)}, Bd.Defs.of(rest), Np.name.sym(n, k, e))))

# What is known, and what K finds
# -------------------------------

# the code of the def k of the body v
def code(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Cd.Def:
  Bd.Def.code(Bw.Book.found(ds), Nv.Sigs.of(ds), core(k, v))

# what Build knows of it
def info(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Fc.Info:
  Fc.Def.info(core(k, v), u => code(ds, k, v), Pm.Prims.at(Bd.Defs.of(ds), k))

type Found<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>> is Data:
  # the book has no such def
  Found.none{f: {Cd.Def.find(Bw.Book.made(ds), k) == None{} : Maybe<&2, Cd.Def>}, i: {D.Info.of(ds, k) == None{} : Maybe<&2, Fc.Info>}}
  # the first one has the body v
  Found.def{v: Bk.Term, b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, f: {Cd.Def.find(Bw.Book.made(ds), k) == Some{code(ds, k, v)} : Maybe<&2, Cd.Def>},
    i: {D.Info.of(ds, k) == Some{info(ds, k, v)} : Maybe<&2, Fc.Info>}}

# K's def k is the naive one, whole when our solver found the book
def find.dfm(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) ->
  {Bw.find.made2(ds, k) == Bw.Maybe.with(Bw.Book.found(ds), Sg.dfm(Gh.bod(El.Book.get(ds, k)), Nv.Sigs.of(ds), k)) : Maybe<&2, Cd.Def>}:
  +fd = Bw.Book.found(ds)
  +sg = Nv.Sigs.of(ds)
  %Sg.find.code(ds, sg, k) : {Bw.find.made2(ds, k) == Bw.Maybe.with(fd, _) : Maybe<&2, Cd.Def>}
  Bw.find.made(ds, k)

def found(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Found<ds, k>:
  {\{None: e2 => f3 => g2 => Found.none{f3, (%g2 : {D.Info.made(Te.get.of(k, ds), ds) == D.Info.made(_, ds) : Maybe<&2, Fc.Info>}; {==})}; \{Some: +v => e2 => f3 => g2 => (+w = {Bw.Def.with(Bw.Book.found(ds), code.of(ds, k, v)) : Cd.Def}; +f2 = {Equal.trans(Maybe<&2, Cd.Def>, Bw.find.made2(ds, k), Some{w}, Some{code(ds, k, v)}, f3, (%Equal.sym(Cd.Def, code(ds, k, v), w, Bw.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), core(k, v))) : {Some{w} == Some{_} : Maybe<&2, Cd.Def>}; {==})) : {Bw.find.made2(ds, k) == Some{code(ds, k, v)} : Maybe<&2, Cd.Def>}}; Found.def{v, e2, f2, (%g2 : {D.Info.made(Te.get.of(k, ds), ds) == D.Info.made(_, ds) : Maybe<&2, Fc.Info>}; {==})}); \{}}} : @m2: Maybe<Bk.Term> -> @+e2: {Gh.bod(El.Book.get(ds, k)) == m2 : Maybe<Bk.Term>} -> @+f3: {Bw.find.made2(ds, k) == Bw.Maybe.with(Bw.Book.found(ds), Sg.dfm(m2, Nv.Sigs.of(ds), k)) : Maybe<&2, Cd.Def>} -> @+g2: {Te.get.of(k, ds) == core.of(m2, k) : Maybe<&2, Bk.Def>} -> Found<ds, k>}(Gh.bod(El.Book.get(ds, k)), {==}, find.dfm(ds, k), get(ds, k))

# What can go in place of a call
# ------------------------------

def is_def(m: Maybe<&2, Fc.Body>) -> Bool:
  match m:
    case Some{Fc.Body{_, _}}:
      True{}
    case _:
      False{}

def def.of(m: Maybe<&2, Fc.Body>, c: Cd.Def) -> Cd.Def:
  match m:
    case Some{Fc.Body{_, d}}:
      d
    case _:
      c

def body.code(m: Maybe<&2, Fl.Val>, b: Bool, +copy: Bool, r: Unit -> Bool, +c: Cd.Def, -z: Nat, -d: Cd.Def, h: {Fc.Body.const(m, u => Fc.Body.pick(b, copy, r, y => c)) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}) -> {c == d : Cd.Def}:
  match m b:
    case Some{+x} _:
      K1.ff({c == d : Cd.Def}, (%h : {is_def(Some{Fc.Body.val{x}}) == is_def(_) : Bool}; {==}))
    case None{} True{}:
      By.bool(copy, copy2 => @h3: {Fc.Body.of(copy2, c) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>} -> {c == d : Cd.Def}, h3 => (%h3 : {def.of(Some{Fc.Body{1n+Fc.Body.limit(), c}}, c) == def.of(_, c) : Cd.Def}; {==}), h3 => By.bool(Nat.is_le(Fc.Def.size(c), Fc.Body.limit()), ok => @h2: {Fc.Body.fit(ok, Fc.Def.size(c), c) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>} -> {c == d : Cd.Def}, h2 => (%h2 : {def.of(Some{Fc.Body{Fc.Def.size(c), c}}, c) == def.of(_, c) : Cd.Def}; {==}), h2 => K1.ff({c == d : Cd.Def}, (%h2 : {is_def(None{}) == is_def(_) : Bool}; {==})))(h3))(h)
    case None{} False{}:
      +q = r(Unit{})
      K1.ff({c == d : Cd.Def}, (%By.bool(q, r2 => K1.No(is_def(Fc.Body.rec.if(r2, y2 => c))), By.bool(Nat.is_le(Fc.Def.size(c), Fc.Body.rec.limit()), ok2 => K1.No(is_def(Fc.Body.rec.fit(ok2, Fc.Def.size(c), c))), {==}, {==}), {==}) : {_ == True{} : Bool}; %h : {is_def(Fc.Body.rec.if(q, y => c)) == is_def(_) : Bool}; {==}))

# The bodies of defs that call themselves
# ---------------------------------------

def is_rec(m: Maybe<&2, Fc.Body>) -> Bool:
  match m:
    case Some{Fc.Body.rec{_, _}}:
      True{}
    case _:
      False{}

def rec.of(m: Maybe<&2, Fc.Body>, c: Cd.Def) -> Cd.Def:
  match m:
    case Some{Fc.Body.rec{_, d}}:
      d
    case _:
      c

def body.rec(m: Maybe<&2, Fl.Val>, b: Bool, +copy: Bool, r: Unit -> Bool, +c: Cd.Def, -z: Nat, -d: Cd.Def, h: {Fc.Body.const(m, u => Fc.Body.pick(b, copy, r, y => c)) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}) -> {c == d : Cd.Def}:
  match m b:
    case Some{+x} _:
      K1.ff({c == d : Cd.Def}, (%h : {is_rec(Some{Fc.Body.val{x}}) == is_rec(_) : Bool}; {==}))
    case None{} True{}:
      K1.ff({c == d : Cd.Def}, (%By.bool(copy, copy2 => K1.No(is_rec(Fc.Body.of(copy2, c))), {==}, By.bool(Nat.is_le(Fc.Def.size(c), Fc.Body.limit()), ok => K1.No(is_rec(Fc.Body.fit(ok, Fc.Def.size(c), c))), {==}, {==})) : {_ == b : Bool}; %h : {is_rec(Fc.Body.of(copy, c)) == is_rec(_) : Bool}; {==}))
    case None{} False{}:
      By.bool(r(Unit{}), r2 => @h3: {Fc.Body.rec.if(r2, y => c) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>} -> {c == d : Cd.Def}, h3 => By.bool(Nat.is_le(Fc.Def.size(c), Fc.Body.rec.limit()), ok2 => @h2: {Fc.Body.rec.fit(ok2, Fc.Def.size(c), c) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>} -> {c == d : Cd.Def}, h2 => (%h2 : {rec.of(Some{Fc.Body.rec{Fc.Def.size(c), c}}, c) == rec.of(_, c) : Cd.Def}; {==}), h2 => K1.ff({c == d : Cd.Def}, (%h2 : {is_rec(None{}) == is_rec(_) : Bool}; {==})))(h3), h3 => K1.ff({c == d : Cd.Def}, (%h3 : {is_rec(None{}) == is_rec(_) : Bool}; {==})))(h)

# Face's test for a def that calls itself, as Def.body asks it
def Rec(+v: Bk.Term, +k: List<&2, Word(8n)>) -> Unit -> Bool:
  u => Bool.and(Nat.is_lt(0n, Fc.Term.left(v, Nil{}, Fc.Term.rec.limit())), Fc.Term.has(v, k))

def info.inj(+i: Fc.Info, -j: Fc.Info, e: {Some{i} == Some{j} : Maybe<&2, Fc.Info>}) -> {i == j : Fc.Info}:
  Equal.cong(Maybe<&2, Fc.Info>, Fc.Info, m => By.maybe(Fc.Info, m, m2 => Fc.Info, i, j2 => j2), Some{i}, Some{j}, e)

def info.no(-X: Type, -i: Fc.Info, e: {None{} == Some{i} : Maybe<&2, Fc.Info>}) -> X:
  K1.ff(X, Equal.cong(Maybe<&2, Fc.Info>, Bool, m => By.maybe(Fc.Info, m, m2 => Bool, False{}, _ => True{}), None{}, Some{i}, e))

def info.code.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, -z: Nat, -d: Cd.Def, b: {Is.Info.body(i) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}, f: Found<ds, k>) ->
  {Bw.find.made2(ds, k) == Some{d} : Maybe<&2, Cd.Def>}:
  match f:
    case Found.none{_, e}:
      info.no({Bw.find.made2(ds, k) == Some{d} : Maybe<&2, Cd.Def>}, i, (%e : {_ == Some{i} : Maybe<&2, Fc.Info>}; h))
    case Found.def{+v, _, g, e}:
      +j = info(ds, k, v)
      +ij = {info.inj(j, i, (%e : {_ == Some{i} : Maybe<&2, Fc.Info>}; h)) : {j == i : Fc.Info}}
      %body.code(Fc.Term.const(v, False{}), Bool.or(Fc.Copy.is(k), Nat.is_lt(0n, Fc.Term.left(v, k, Fc.Term.limit()))), Fc.Copy.is(k), Rec(v, k), code(ds, k, v), z, d,
          (%Equal.sym(Fc.Info, j, i, ij) : {Is.Info.body(_) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}; b : {Is.Info.body(j) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>})) : {Bw.find.made2(ds, k) == Some{_} : Maybe<&2, Cd.Def>}
      g

# LAW: a def that can go in place of its calls is the one that K has
def Is.info.code(ds, k, i, h, z, d, b):
  info.code.of(ds, k, i, h, z, d, b, found(ds, k))

# The arguments
# -------------

def is_fun(d: Cd.Def) -> Bool:
  match d:
    case Cd.Def.fun{_, _, _}:
      True{}
    case Cd.Def.run{_, _}:
      False{}

def code.inj(+x: Cd.Def, -y: Cd.Def, e: {Some{x} == Some{y} : Maybe<&2, Cd.Def>}) -> {x == y : Cd.Def}:
  Equal.cong(Maybe<&2, Cd.Def>, Cd.Def, m => By.maybe(Cd.Def, m, m2 => Cd.Def, x, x2 => x2), Some{x}, Some{y}, e)

# the list xs starts with d
def Starts(-xs: List<&2, Bool>, -d: Bool) -> Data:
  Sigma<&2, &2, List<&2, Bool>, rest => {xs == Con{d, rest} : List<&2, Bool>}>

# FACT 1a: when K's def k is a function, the arguments that Build knows of it start with the
# dead flag that K's def has
def fun.flags(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +d: Bool, +c: Cd.Code, +h: {Bw.find.made2(ds, k) == Some{Cd.Def.fun{j, d, c}} : Maybe<&2, Cd.Def>}) ->
  K1.P2({j == k : List<&2, Word(8n)>}, Starts(D.args.of(ds, k), d)):
  -t3 = K1.P2({j == k : List<&2, Word(8n)>}, Starts(D.args.of(ds, k), d))
  +t2 = Nv.Sigs.of(ds)
  -t1: Cd.Def = Cd.Def.fun{j, d, c}
  {\{Found.none: e => _ => K1.ff(t3, Equal.cong(Maybe<&2, Cd.Def>, Bool, m => By.maybe(Cd.Def, m, m2 => Bool, False{}, _ => True{}), None{}, Some{t1}, (%e : {_ == Some{t1} : Maybe<&2, Cd.Def>}; h))); \{Found.def: +v => _ => e => g => (+t7 = Nv.Term.is_dead_fun(v); (+t6 = Nv.Term.arity(v); (-t4 = Nv.Def.code.of(Nv.Sig.of(True{}, t6), t2, k, v); (%Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{info(ds, k, v)}, g) : K1.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Info.args(_), d)); +ec = {code.inj(code(ds, k, v), t1, (%e : {_ == Some{t1} : Maybe<&2, Cd.Def>}; h)) : {code(ds, k, v) == t1 : Cd.Def}}; +n0 = {code.of(ds, k, v) : Cd.Def}; {\{Tuple: +c0 => e0 => (-t5: Cd.Def = Cd.Def.fun{j, d, c0}; By.bool(Nv.Term.is_fun(v), b => @+h2: {Nv.Def.code.of(Nv.Sig.of(b, t6), t2, k, v) == t5 : Cd.Def} -> K1.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Def.args(b, v), d)), +h2 => (+x = {Cd.Def.fun{k, t7, Gh.dcode(t2, k, v)} : Cd.Def}; +e2 = {Equal.trans(Cd.Def, x, t4, t5, Equal.sym(Cd.Def, t4, x, Sg.of.fun(t6, t2, k, v)), h2) : {x == t5 : Cd.Def}}; (Equal.sym(List<&2, Word(8n)>, k, j, (%e2 : {Cd.Def.name(x) == Cd.Def.name(_) : List<&2, Word(8n)>}; {==})), (%Equal.cong(Cd.Def, Bool, z => {\{Cd.Def.fun: _ => x2 => _ => x2; \{Cd.Def.run: _ => _ => d; \{}}} : @d2: Cd.Def -> Bool}(z), x, t5, e2) : Starts(Fc.Def.args(True{}, v), _); {\{Some: \{Con: _ => rest => (Fc.Flags.take(Nat.sub(Nv.Sig.limit(), 1n), rest), {==}); \{Nil: (Nil{}, {==}); \{}}}; \{None: (Nil{}, {==}); \{}}} : @r2: Maybe<&2, List<&2, Bool>> -> Starts(Fc.Flags.first(t7, r2), t7)}(Fc.Term.flags(v)) : Starts(Fc.Def.args(True{}, v), d)))), h2 => K1.ff(K1.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Def.args(False{}, v), d)), (%h2 : {is_fun(Nv.Def.code.of(Nv.Sig.of(False{}, t6), t2, k, v)) == is_fun(_) : Bool}; {==})))(e0)); \{}} : @p2: Sigma<&2, &2, Cd.Code, c02 => {code.of(ds, k, v) == Cd.Def.fun{j, d, c02} : Cd.Def}> -> K1.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Def.args(Nv.Term.is_fun(v), v), d))}(Bw.with.fun(Bw.Book.found(ds), n0, j, d, c, (%Bw.code.with(Bw.Book.found(ds), t2, core(k, v)) : {_ == t1 : Cd.Def}; ec))))))); \{}}} : @f2: Found<ds, k> -> t3}(found(ds, k))

# FACT 1a: Build knows of no arguments of a def that is no function
def run.flags(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +c: Cd.Code, +h: {Bw.find.made2(ds, k) == Some{Cd.Def.run{j, c}} : Maybe<&2, Cd.Def>}) -> {D.args.of(ds, k) == Nil{} : List<&2, Bool>}:
  {\{Found.none: _ => g => (%Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), None{}, g) : {Fc.Info.args(_) == Nil{} : List<&2, Bool>}; {==}); \{Found.def: +v => _ => e => g => (%Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{info(ds, k, v)}, g) : {Fc.Info.args(_) == Nil{} : List<&2, Bool>}; +ec = {code.inj(code(ds, k, v), Cd.Def.run{j, c}, (%e : {_ == Some{Cd.Def.run{j, c}} : Maybe<&2, Cd.Def>}; h)) : {code(ds, k, v) == Cd.Def.run{j, c} : Cd.Def}}; +n0 = {code.of(ds, k, v) : Cd.Def}; {\{Tuple: c0 => e0 => By.bool(Nv.Term.is_fun(v), b => @h2: {Nv.Def.code.of(Nv.Sig.of(b, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v) == Cd.Def.run{j, c0} : Cd.Def} -> {Fc.Def.args(b, v) == Nil{} : List<&2, Bool>}, h2 => K1.ft({Fc.Def.args(True{}, v) == Nil{} : List<&2, Bool>}, (%Sg.of.fun(Nv.Term.arity(v), Nv.Sigs.of(ds), k, v) : {is_fun(_) == False{} : Bool}; %h2 : {is_fun(Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v)) == is_fun(_) : Bool}; {==})), h2 => {==})(e0); \{}} : @p2: Sigma<&2, &2, Cd.Code, c02 => {code.of(ds, k, v) == Cd.Def.run{j, c02} : Cd.Def}> -> {Fc.Def.args(Nv.Term.is_fun(v), v) == Nil{} : List<&2, Bool>}}(Bw.with.run(Bw.Book.found(ds), n0, j, c, (%Bw.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), core(k, v)) : {_ == Cd.Def.run{j, c} : Cd.Def}; ec)))); \{}}} : @f2: Found<ds, k> -> {D.args.of(ds, k) == Nil{} : List<&2, Bool>}}(found(ds, k))
