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
import ../../Naive/proofs/kit.bend as K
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

# The first def of a name
# -----------------------

# the def k of the body v, without what only the kernel needs
def core(k: List<&2, Word(8n)>, v: Bk.Term) -> Bk.Def:
  Bk.Def{k, Bk.Term.Efq{}, v, False{}}

def core.of(m: Maybe<Bk.Term>, k: List<&2, Word(8n)>) -> Maybe<&2, Bk.Def>:
  match m:
    case Some{v}:
      Some{core(k, v)}
    case None{}:
      m

# Build's def of the name k has the body that Eval finds
def get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == core.of(Gh.bod(El.Book.get(ds, k)), k) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool.of(Sd.Name.is_eq(n, k), b => {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, n, Some{core(n, v)}, Bd.Defs.of(rest))) == core.of(Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v, o}, El.Book.get(rest, k))), k) : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(n, k, e) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, n, Some{core(n, v)}, Bd.Defs.of(rest))) == Some{core(_, v)} : Maybe<&2, Bk.Def>}; Np.get.same(Bk.Def, n, Some{core(n, v)}, Bd.Defs.of(rest))), +e => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, n, Some{core(n, v)}, Bd.Defs.of(rest))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), core.of(Gh.bod(El.Book.get(rest, k)), k), Np.get.other(Bk.Def, k, n, Some{core(n, v)}, Bd.Defs.of(rest), Np.name.sym(n, k, e)), get(rest, k)))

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
  {Cd.Def.find(Bw.Book.made(ds), k) == Bw.Maybe.with(Bw.Book.found(ds), Sg.dfm(Gh.bod(El.Book.get(ds, k)), Nv.Sigs.of(ds), k)) : Maybe<&2, Cd.Def>}:
  +fd = Bw.Book.found(ds)
  +sg = Nv.Sigs.of(ds)
  Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Bw.Maybe.with(fd, Cd.Def.find(Nv.Book.code(ds), k)), Bw.Maybe.with(fd, Sg.dfm(Gh.bod(El.Book.get(ds, k)), sg, k)), Bw.find.made(ds, k),
    Equal.cong(Maybe<&2, Cd.Def>, Maybe<&2, Cd.Def>, m => Bw.Maybe.with(fd, m), Cd.Def.find(Nv.Book.code(ds), k), Sg.dfm(Gh.bod(El.Book.get(ds, k)), sg, k), Sg.find.code(ds, sg, k)))

def found(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Found<ds, k>:
  {\{None: +e2 => +f3 => +g2 => Found.none{f3, Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Fc.Info>, z => D.Info.made(z, ds), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, g2)}; \{Some: +v => +e2 => +f3 => +g2 => (+w = {Bw.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), core(k, v))) : Cd.Def}; +f2 = {Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{w}, Some{code(ds, k, v)}, f3, Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, z => Some{z}, w, code(ds, k, v), Equal.sym(Cd.Def, code(ds, k, v), w, Bw.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), core(k, v))))) : {Cd.Def.find(Bw.Book.made(ds), k) == Some{code(ds, k, v)} : Maybe<&2, Cd.Def>}}; Found.def{v, e2, f2, Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Fc.Info>, z => D.Info.made(z, ds), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{core(k, v)}, g2)}); \{}}} : @m2: Maybe<Bk.Term> -> @+e2: {Gh.bod(El.Book.get(ds, k)) == m2 : Maybe<Bk.Term>} -> @+f3: {Cd.Def.find(Bw.Book.made(ds), k) == Bw.Maybe.with(Bw.Book.found(ds), Sg.dfm(m2, Nv.Sigs.of(ds), k)) : Maybe<&2, Cd.Def>} -> @+g2: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == core.of(m2, k) : Maybe<&2, Bk.Def>} -> Found<ds, k>}(Gh.bod(El.Book.get(ds, k)), {==}, find.dfm(ds, k), get(ds, k))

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
      K.ff({c == d : Cd.Def}, Equal.cong(Maybe<&2, Fc.Body>, Bool, m0 => is_def(m0), Some{Fc.Body.val{x}}, Some{Fc.Body{z, d}}, h))
    case None{} True{}:
      By.bool(copy, copy2 => @h3: {Fc.Body.of(copy2, c) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>} -> {c == d : Cd.Def}, h3 => Equal.cong(Maybe<&2, Fc.Body>, Cd.Def, m3 => def.of(m3, c), Some{Fc.Body{1n+Fc.Body.limit(), c}}, Some{Fc.Body{z, d}}, h3), h3 => By.bool(Nat.is_le(Fc.Def.size(c), Fc.Body.limit()), ok => @h2: {Fc.Body.fit(ok, Fc.Def.size(c), c) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>} -> {c == d : Cd.Def}, h2 => Equal.cong(Maybe<&2, Fc.Body>, Cd.Def, m2 => def.of(m2, c), Some{Fc.Body{Fc.Def.size(c), c}}, Some{Fc.Body{z, d}}, h2), h2 => K.ff({c == d : Cd.Def}, Equal.cong(Maybe<&2, Fc.Body>, Bool, m2 => is_def(m2), None{}, Some{Fc.Body{z, d}}, h2)))(h3))(h)
    case None{} False{}:
      +q = r(Unit{})
      K.ff({c == d : Cd.Def}, Equal.trans(Bool, b, is_def(Fc.Body.rec.if(q, y => c)), True{}, Equal.sym(Bool, is_def(Fc.Body.rec.if(q, y => c)), b, By.bool(q, r2 => {is_def(Fc.Body.rec.if(r2, y2 => c)) == False{} : Bool}, By.bool(Nat.is_le(Fc.Def.size(c), Fc.Body.rec.limit()), ok2 => {is_def(Fc.Body.rec.fit(ok2, Fc.Def.size(c), c)) == False{} : Bool}, {==}, {==}), {==})),
        Equal.cong(Maybe<&2, Fc.Body>, Bool, m0 => is_def(m0), Fc.Body.rec.if(q, y => c), Some{Fc.Body{z, d}}, h)))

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
      K.ff({c == d : Cd.Def}, Equal.cong(Maybe<&2, Fc.Body>, Bool, m0 => is_rec(m0), Some{Fc.Body.val{x}}, Some{Fc.Body.rec{z, d}}, h))
    case None{} True{}:
      K.ff({c == d : Cd.Def}, Equal.trans(Bool, False{}, is_rec(Fc.Body.of(copy, c)), b, Equal.sym(Bool, is_rec(Fc.Body.of(copy, c)), False{}, By.bool(copy, copy2 => {is_rec(Fc.Body.of(copy2, c)) == False{} : Bool}, {==}, By.bool(Nat.is_le(Fc.Def.size(c), Fc.Body.limit()), ok => {is_rec(Fc.Body.fit(ok, Fc.Def.size(c), c)) == False{} : Bool}, {==}, {==}))),
        Equal.cong(Maybe<&2, Fc.Body>, Bool, m0 => is_rec(m0), Fc.Body.of(copy, c), Some{Fc.Body.rec{z, d}}, h)))
    case None{} False{}:
      By.bool(r(Unit{}), r2 => @h3: {Fc.Body.rec.if(r2, y => c) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>} -> {c == d : Cd.Def}, h3 => By.bool(Nat.is_le(Fc.Def.size(c), Fc.Body.rec.limit()), ok2 => @h2: {Fc.Body.rec.fit(ok2, Fc.Def.size(c), c) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>} -> {c == d : Cd.Def}, h2 => Equal.cong(Maybe<&2, Fc.Body>, Cd.Def, m2 => rec.of(m2, c), Some{Fc.Body.rec{Fc.Def.size(c), c}}, Some{Fc.Body.rec{z, d}}, h2), h2 => K.ff({c == d : Cd.Def}, Equal.cong(Maybe<&2, Fc.Body>, Bool, m2 => is_rec(m2), None{}, Some{Fc.Body.rec{z, d}}, h2)))(h3), h3 => K.ff({c == d : Cd.Def}, Equal.cong(Maybe<&2, Fc.Body>, Bool, m3 => is_rec(m3), None{}, Some{Fc.Body.rec{z, d}}, h3)))(h)

# Face's test for a def that calls itself, as Def.body asks it
def Rec(+v: Bk.Term, +k: List<&2, Word(8n)>) -> Unit -> Bool:
  u => Bool.and(Nat.is_lt(0n, Fc.Term.left(v, Nil{}, Fc.Term.rec.limit())), Fc.Term.has(v, k))

def info.inj(+i: Fc.Info, -j: Fc.Info, e: {Some{i} == Some{j} : Maybe<&2, Fc.Info>}) -> {i == j : Fc.Info}:
  Equal.cong(Maybe<&2, Fc.Info>, Fc.Info, m => By.maybe(Fc.Info, m, m2 => Fc.Info, i, j2 => j2), Some{i}, Some{j}, e)

def info.no(-X: Type, -i: Fc.Info, e: {None{} == Some{i} : Maybe<&2, Fc.Info>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, Fc.Info>, Bool, m => By.maybe(Fc.Info, m, m2 => Bool, False{}, _ => True{}), None{}, Some{i}, e))

def info.code.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, -z: Nat, -d: Cd.Def, b: {Is.Info.body(i) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}, f: Found<ds, k>) ->
  {Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}:
  match f:
    case Found.none{_, e}:
      info.no({Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}, i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), None{}, e), h))
    case Found.def{+v, _, g, e}:
      +j = info(ds, k, v)
      +ij = {info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{j}, e), h)) : {j == i : Fc.Info}}
      Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{code(ds, k, v)}, Some{d}, g,
        Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, c => Some{c}, code(ds, k, v), d, body.code(Fc.Term.const(v, False{}), Bool.or(Fc.Copy.is(k), Nat.is_lt(0n, Fc.Term.left(v, k, Fc.Term.limit()))), Fc.Copy.is(k), Rec(v, k), code(ds, k, v), z, d,
          (%Equal.sym(Fc.Info, j, i, ij) : {Is.Info.body(_) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}; b : {Is.Info.body(j) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}))))

# LAW: a def that can go in place of its calls is the one that K has
def Is.info.code(ds, k, i, h, z, d, b):
  info.code.of(ds, k, i, h, z, d, b, found(ds, k))

# the same for a def that calls itself, whose body goes only in place of a call that knows all
# its arguments
def info.rec(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, -z: Nat, -d: Cd.Def, b: {Is.Info.body(i) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}) ->
  {Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}:
  {\{Found.none: _ => e => info.no({Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}, i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), None{}, e), h)); \{Found.def: +v => _ => g => e => (+j = info(ds, k, v); +ij = {info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{j}, e), h)) : {j == i : Fc.Info}}; Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{code(ds, k, v)}, Some{d}, g, Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, c => Some{c}, code(ds, k, v), d, body.rec(Fc.Term.const(v, False{}), Bool.or(Fc.Copy.is(k), Nat.is_lt(0n, Fc.Term.left(v, k, Fc.Term.limit()))), Fc.Copy.is(k), Rec(v, k), code(ds, k, v), z, d, (%Equal.sym(Fc.Info, j, i, ij) : {Is.Info.body(_) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}; b : {Is.Info.body(j) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}))))); \{}}} : @f2: Found<ds, k> -> {Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}}(found(ds, k))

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
def fun.flags(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +d: Bool, +c: Cd.Code, +h: {Cd.Def.find(Bw.Book.made(ds), k) == Some{Cd.Def.fun{j, d, c}} : Maybe<&2, Cd.Def>}) ->
  K.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Info.args(D.Info.of(ds, k)), d)):
  {\{Found.none: e => _ => K.ff(K.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Info.args(D.Info.of(ds, k)), d)), Equal.cong(Maybe<&2, Cd.Def>, Bool, m => By.maybe(Cd.Def, m, m2 => Bool, False{}, _ => True{}), None{}, Some{Cd.Def.fun{j, d, c}}, Equal.trans(Maybe<&2, Cd.Def>, None{}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{j, d, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), None{}, e), h))); \{Found.def: +v => _ => e => g => (%Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{info(ds, k, v)}, g) : K.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Info.args(_), d)); +ec = {code.inj(code(ds, k, v), Cd.Def.fun{j, d, c}, Equal.trans(Maybe<&2, Cd.Def>, Some{code(ds, k, v)}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{j, d, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{code(ds, k, v)}, e), h)) : {code(ds, k, v) == Cd.Def.fun{j, d, c} : Cd.Def}}; +n0 = {Nv.Def.code(Nv.Sigs.of(ds), core(k, v)) : Cd.Def}; {\{Tuple: +c0 => e0 => By.bool(Nv.Term.is_fun(v), b => @+h2: {Nv.Def.code.of(Nv.Sig.of(b, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v) == Cd.Def.fun{j, d, c0} : Cd.Def} -> K.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Def.args(b, v), d)), +h2 => (+x = {Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(Nv.Sigs.of(ds), k, v)} : Cd.Def}; +e2 = {Equal.trans(Cd.Def, x, Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v), Cd.Def.fun{j, d, c0}, Equal.sym(Cd.Def, Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v), x, Sg.of.fun(Nv.Term.arity(v), Nv.Sigs.of(ds), k, v)), h2) : {x == Cd.Def.fun{j, d, c0} : Cd.Def}}; (Equal.sym(List<&2, Word(8n)>, k, j, Equal.cong(Cd.Def, List<&2, Word(8n)>, z => Cd.Def.name(z), x, Cd.Def.fun{j, d, c0}, e2)), (%Equal.cong(Cd.Def, Bool, z => {\{Cd.Def.fun: _ => x2 => _ => x2; \{Cd.Def.run: _ => _ => d; \{}}} : @d2: Cd.Def -> Bool}(z), x, Cd.Def.fun{j, d, c0}, e2) : Starts(Fc.Def.args(True{}, v), _); {\{Some: \{Con: _ => +rest => (Fc.Flags.take(Nat.sub(Nv.Sig.limit(), 1n), rest), {==}); \{Nil: (Nil{}, {==}); \{}}}; \{None: (Nil{}, {==}); \{}}} : @r2: Maybe<&2, List<&2, Bool>> -> Starts(Fc.Flags.first(Nv.Term.is_dead_fun(v), r2), Nv.Term.is_dead_fun(v))}(Fc.Term.flags(v)) : Starts(Fc.Def.args(True{}, v), d)))), +h2 => K.ff(K.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Def.args(False{}, v), d)), Equal.cong(Cd.Def, Bool, z => is_fun(z), Nv.Def.code.of(Nv.Sig.of(False{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v), Cd.Def.fun{j, d, c0}, h2)))(e0); \{}} : @p2: Sigma<&2, &2, Cd.Code, c02 => {Nv.Def.code(Nv.Sigs.of(ds), core(k, v)) == Cd.Def.fun{j, d, c02} : Cd.Def}> -> K.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Def.args(Nv.Term.is_fun(v), v), d))}(Bw.with.fun(Bw.Book.found(ds), n0, j, d, c, Equal.trans(Cd.Def, Bw.Def.with(Bw.Book.found(ds), n0), code(ds, k, v), Cd.Def.fun{j, d, c}, Equal.sym(Cd.Def, code(ds, k, v), Bw.Def.with(Bw.Book.found(ds), n0), Bw.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), core(k, v))), ec)))); \{}}} : @f2: Found<ds, k> -> K.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Info.args(D.Info.of(ds, k)), d))}(found(ds, k))

# FACT 1a: Build knows of no arguments of a def that is no function
def run.flags(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +c: Cd.Code, +h: {Cd.Def.find(Bw.Book.made(ds), k) == Some{Cd.Def.run{j, c}} : Maybe<&2, Cd.Def>}) -> {Fc.Info.args(D.Info.of(ds, k)) == Nil{} : List<&2, Bool>}:
  {\{Found.none: _ => g => (%Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), None{}, g) : {Fc.Info.args(_) == Nil{} : List<&2, Bool>}; {==}); \{Found.def: +v => _ => e => g => (%Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{info(ds, k, v)}, g) : {Fc.Info.args(_) == Nil{} : List<&2, Bool>}; +ec = {code.inj(code(ds, k, v), Cd.Def.run{j, c}, Equal.trans(Maybe<&2, Cd.Def>, Some{code(ds, k, v)}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.run{j, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{code(ds, k, v)}, e), h)) : {code(ds, k, v) == Cd.Def.run{j, c} : Cd.Def}}; +n0 = {Nv.Def.code(Nv.Sigs.of(ds), core(k, v)) : Cd.Def}; {\{Tuple: +c0 => e0 => By.bool(Nv.Term.is_fun(v), b => @h2: {Nv.Def.code.of(Nv.Sig.of(b, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v) == Cd.Def.run{j, c0} : Cd.Def} -> {Fc.Def.args(b, v) == Nil{} : List<&2, Bool>}, h2 => K.ft({Fc.Def.args(True{}, v) == Nil{} : List<&2, Bool>}, Equal.trans(Bool, True{}, is_fun(Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v)), False{}, Equal.sym(Bool, is_fun(Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v)), True{}, Equal.cong(Cd.Def, Bool, z => is_fun(z), Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v), Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(Nv.Sigs.of(ds), k, v)}, Sg.of.fun(Nv.Term.arity(v), Nv.Sigs.of(ds), k, v))), Equal.cong(Cd.Def, Bool, z => is_fun(z), Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v), Cd.Def.run{j, c0}, h2))), h2 => {==})(e0); \{}} : @p2: Sigma<&2, &2, Cd.Code, c02 => {Nv.Def.code(Nv.Sigs.of(ds), core(k, v)) == Cd.Def.run{j, c02} : Cd.Def}> -> {Fc.Def.args(Nv.Term.is_fun(v), v) == Nil{} : List<&2, Bool>}}(Bw.with.run(Bw.Book.found(ds), n0, j, c, Equal.trans(Cd.Def, Bw.Def.with(Bw.Book.found(ds), n0), code(ds, k, v), Cd.Def.run{j, c}, Equal.sym(Cd.Def, code(ds, k, v), Bw.Def.with(Bw.Book.found(ds), n0), Bw.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), core(k, v))), ec)))); \{}}} : @f2: Found<ds, k> -> {Fc.Info.args(D.Info.of(ds, k)) == Nil{} : List<&2, Bool>}}(found(ds, k))
