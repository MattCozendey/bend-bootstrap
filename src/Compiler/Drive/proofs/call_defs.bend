# Calls: what is known of a def, and what K finds
# ================================================
#
# The code that K finds for a name and what Build knows of it (D.Info.of) come from
# the body of the first def of this name (found).

import Base
import ../../shared.bend as Cfg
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
      None{}

def get.if(b: Bool, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +k: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>, r: Maybe<Bk.Def>, +e: {Sd.Name.is_eq(n, k) == b : Bool}, h: {Nm.Trie.get(Bk.Def, k, t) == core.of(Gh.bod(r), k) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, n, Some{core(n, v)}, t)) == core.of(Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v, o}, r)), k) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Np.name.eq(n, k, e) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, n, Some{core(n, v)}, t)) == Some{core(_, v)} : Maybe<&2, Bk.Def>}
      Np.get.same(Bk.Def, n, Some{core(n, v)}, t)
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, n, Some{core(n, v)}, t)), Nm.Trie.get(Bk.Def, k, t), core.of(Gh.bod(r), k), Np.get.other(Bk.Def, k, n, Some{core(n, v)}, t, Np.name.sym(n, k, e)), h)

# Build's def of the name k has the body that Eval finds
def get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == core.of(Gh.bod(El.Book.get(ds, k)), k) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      get.if(Sd.Name.is_eq(n, k), n, T, v, o, k, Bd.Defs.of(rest), El.Book.get(rest, k), {==}, get(rest, k))

# What is known, and what K finds
# -------------------------------

# the code of the def k of the body v
def code(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Cd.Def:
  Bd.Def.code(Bw.Book.found(ds), Nv.Sigs.of(ds), core(k, v))

# what Build knows of it
def info(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Fc.Info:
  Fc.Def.info(~limits, core(k, v), u => code(ds, k, v), Pm.Prims.at(Bd.Defs.of(ds), k))

def info.lookup(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m: Maybe<&2, Bk.Def>, h: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}) ->
  {D.Info.of(~limits, ds, k) == D.Info.made(~limits, m, ds) : Maybe<&2, Fc.Info>}:
  Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Fc.Info>, z => D.Info.made(~limits, z, ds), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), m, h)

def args.made(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, +ds: List<&2, Bk.Def>) ->
  {D.Args.made(m) == Fc.Info.args(D.Info.made(~limits, m, ds)) : List<&2, Bool>}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, _, _}}:
      {==}

def args.of(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) ->
  {D.Args.of(ds, k) == Fc.Info.args(D.Info.of(~limits, ds, k)) : List<&2, Bool>}:
  args.made(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), ds)

def args.info(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}) ->
  {D.Args.of(ds, k) == Fc.Info.args(Some{i}) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, D.Args.of(ds, k), Fc.Info.args(D.Info.of(~limits, ds, k)), Fc.Info.args(Some{i}), args.of(~limits, ds, k), Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, z => Fc.Info.args(z), D.Info.of(~limits, ds, k), Some{i}, h))

type Found<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>> is Data:
  # the book has no such def
  Found.none{f: {Cd.Def.find(Bw.Book.made(ds), k) == None{} : Maybe<&2, Cd.Def>}, i: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}}
  # the first one has the body v
  Found.def{v: Bk.Term, b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, f: {Cd.Def.find(Bw.Book.made(ds), k) == Some{code(ds, k, v)} : Maybe<&2, Cd.Def>},
    i: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{core(k, v)} : Maybe<&2, Bk.Def>}}

def found.of(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}, +f: {Cd.Def.find(Bw.Book.made(ds), k) == Bw.Maybe.with(Bw.Book.found(ds), Sg.dfm(m, Nv.Sigs.of(ds), k)) : Maybe<&2, Cd.Def>},
  +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == core.of(m, k) : Maybe<&2, Bk.Def>}) -> Found<ds, k>:
  match m:
    case None{}:
      Found.none{f, g}
    case Some{+v}:
      +w = {Bw.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), core(k, v))) : Cd.Def}
      +f2 = {Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{w}, Some{code(ds, k, v)}, f,
        Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, z => Some{z}, w, code(ds, k, v), Equal.sym(Cd.Def, code(ds, k, v), w, Bw.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), core(k, v))))) : {Cd.Def.find(Bw.Book.made(ds), k) == Some{code(ds, k, v)} : Maybe<&2, Cd.Def>}}
      Found.def{v, e, f2, g}

# K's def k is the naive one, whole when our solver found the book
def find.dfm(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) ->
  {Cd.Def.find(Bw.Book.made(ds), k) == Bw.Maybe.with(Bw.Book.found(ds), Sg.dfm(Gh.bod(El.Book.get(ds, k)), Nv.Sigs.of(ds), k)) : Maybe<&2, Cd.Def>}:
  +fd = Bw.Book.found(ds)
  +sg = Nv.Sigs.of(ds)
  Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Bw.Maybe.with(fd, Cd.Def.find(Nv.Book.code(ds), k)), Bw.Maybe.with(fd, Sg.dfm(Gh.bod(El.Book.get(ds, k)), sg, k)), Bw.find.made(ds, k),
    Equal.cong(Maybe<&2, Cd.Def>, Maybe<&2, Cd.Def>, m => Bw.Maybe.with(fd, m), Cd.Def.find(Nv.Book.code(ds), k), Sg.dfm(Gh.bod(El.Book.get(ds, k)), sg, k), Sg.find.code(ds, sg, k)))

def found(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Found<ds, k>:
  found.of(Gh.bod(El.Book.get(ds, k)), ds, k, {==}, find.dfm(ds, k), get(ds, k))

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

def fit.code(ok: Bool, -y: Nat, +c: Cd.Def, -z: Nat, -d: Cd.Def, h: {Fc.Body.fit(ok, y, c) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}) -> {c == d : Cd.Def}:
  match ok:
    case True{}:
      Equal.cong(Maybe<&2, Fc.Body>, Cd.Def, m => def.of(m, c), Some{Fc.Body{y, c}}, Some{Fc.Body{z, d}}, h)
    case False{}:
      K.ff({c == d : Cd.Def}, Equal.cong(Maybe<&2, Fc.Body>, Bool, m => is_def(m), None{}, Some{Fc.Body{z, d}}, h))

def of.code(~limits: Cfg.Limits, copy: Bool, +c: Cd.Def, -z: Nat, -d: Cd.Def, h: {Fc.Body.of(~limits, copy, c) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}) -> {c == d : Cd.Def}:
  match copy:
    case True{}:
      Equal.cong(Maybe<&2, Fc.Body>, Cd.Def, m => def.of(m, c), Some{Fc.Body{1n+Cfg.limit(~Fc.Body.limit(limits)), c}}, Some{Fc.Body{z, d}}, h)
    case False{}:
      fit.code(Nat.is_le(Fc.Def.size(c), Cfg.limit(~Fc.Body.limit(limits))), Fc.Def.size(c), c, z, d, h)

# a body of a def that calls itself is no other body
def rec.fit.not_def(ok: Bool, -y: Nat, -c: Cd.Def) -> {is_def(Fc.Body.rec.fit(ok, y, c)) == False{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def rec.not_def(~limits: Cfg.Limits, r: Bool, +c: Cd.Def) -> {is_def(Fc.Body.rec.if(~limits, r, y => c)) == False{} : Bool}:
  match r:
    case True{}:
      rec.fit.not_def(Nat.is_le(Fc.Def.size(c), Cfg.limit(~Fc.Body.rec.limit(limits))), Fc.Def.size(c), c)
    case False{}:
      {==}

def body.code(~limits: Cfg.Limits, m: Maybe<&2, Fl.Val>, b: Bool, +copy: Bool, r: Unit -> Bool, +c: Cd.Def, -z: Nat, -d: Cd.Def, h: {Fc.Body.const(m, u => Fc.Body.pick(~limits, b, copy, r, y => c)) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}) -> {c == d : Cd.Def}:
  match m b:
    case Some{+x} _:
      K.ff({c == d : Cd.Def}, Equal.cong(Maybe<&2, Fc.Body>, Bool, m0 => is_def(m0), Some{Fc.Body.val{x}}, Some{Fc.Body{z, d}}, h))
    case None{} True{}:
      of.code(~limits, copy, c, z, d, h)
    case None{} False{}:
      +q = r(Unit{})
      K.ff({c == d : Cd.Def}, Equal.trans(Bool, False{}, is_def(Fc.Body.rec.if(~limits, q, y => c)), True{}, Equal.sym(Bool, is_def(Fc.Body.rec.if(~limits, q, y => c)), False{}, rec.not_def(~limits, q, c)),
        Equal.cong(Maybe<&2, Fc.Body>, Bool, m0 => is_def(m0), Fc.Body.rec.if(~limits, q, y => c), Some{Fc.Body{z, d}}, h)))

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

def fit.not_rec(ok: Bool, -y: Nat, -c: Cd.Def) -> {is_rec(Fc.Body.fit(ok, y, c)) == False{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def of.not_rec(~limits: Cfg.Limits, copy: Bool, +c: Cd.Def) -> {is_rec(Fc.Body.of(~limits, copy, c)) == False{} : Bool}:
  match copy:
    case True{}:
      {==}
    case False{}:
      fit.not_rec(Nat.is_le(Fc.Def.size(c), Cfg.limit(~Fc.Body.limit(limits))), Fc.Def.size(c), c)

def rec.fit.code(ok: Bool, -y: Nat, +c: Cd.Def, -z: Nat, -d: Cd.Def, h: {Fc.Body.rec.fit(ok, y, c) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}) -> {c == d : Cd.Def}:
  match ok:
    case True{}:
      Equal.cong(Maybe<&2, Fc.Body>, Cd.Def, m => rec.of(m, c), Some{Fc.Body.rec{y, c}}, Some{Fc.Body.rec{z, d}}, h)
    case False{}:
      K.ff({c == d : Cd.Def}, Equal.cong(Maybe<&2, Fc.Body>, Bool, m => is_rec(m), None{}, Some{Fc.Body.rec{z, d}}, h))

def rec.if.code(~limits: Cfg.Limits, r: Bool, +c: Cd.Def, -z: Nat, -d: Cd.Def, h: {Fc.Body.rec.if(~limits, r, y => c) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}) -> {c == d : Cd.Def}:
  match r:
    case True{}:
      rec.fit.code(Nat.is_le(Fc.Def.size(c), Cfg.limit(~Fc.Body.rec.limit(limits))), Fc.Def.size(c), c, z, d, h)
    case False{}:
      K.ff({c == d : Cd.Def}, Equal.cong(Maybe<&2, Fc.Body>, Bool, m => is_rec(m), None{}, Some{Fc.Body.rec{z, d}}, h))

def body.rec(~limits: Cfg.Limits, m: Maybe<&2, Fl.Val>, b: Bool, +copy: Bool, r: Unit -> Bool, +c: Cd.Def, -z: Nat, -d: Cd.Def, h: {Fc.Body.const(m, u => Fc.Body.pick(~limits, b, copy, r, y => c)) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}) -> {c == d : Cd.Def}:
  match m b:
    case Some{+x} _:
      K.ff({c == d : Cd.Def}, Equal.cong(Maybe<&2, Fc.Body>, Bool, m0 => is_rec(m0), Some{Fc.Body.val{x}}, Some{Fc.Body.rec{z, d}}, h))
    case None{} True{}:
      K.ff({c == d : Cd.Def}, Equal.trans(Bool, False{}, is_rec(Fc.Body.of(~limits, copy, c)), True{}, Equal.sym(Bool, is_rec(Fc.Body.of(~limits, copy, c)), False{}, of.not_rec(~limits, copy, c)),
        Equal.cong(Maybe<&2, Fc.Body>, Bool, m0 => is_rec(m0), Fc.Body.of(~limits, copy, c), Some{Fc.Body.rec{z, d}}, h)))
    case None{} False{}:
      rec.if.code(~limits, r(Unit{}), c, z, d, h)

# Face's test for a def that calls itself, as Def.body asks it
def Rec(~limits: Cfg.Limits, +v: Bk.Term, +k: List<&2, Word(8n)>) -> Unit -> Bool:
  u => Bool.and(Nat.is_lt(0n, Fc.Term.left(v, Nil{}, Cfg.limit(~Fc.Term.rec.limit(limits)))), Fc.Term.has(v, k))

def info.is(m: Maybe<&2, Fc.Info>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def info.get(m: Maybe<&2, Fc.Info>, i: Fc.Info) -> Fc.Info:
  match m:
    case Some{j}:
      j
    case None{}:
      i

def info.inj(+i: Fc.Info, -j: Fc.Info, e: {Some{i} == Some{j} : Maybe<&2, Fc.Info>}) -> {i == j : Fc.Info}:
  Equal.cong(Maybe<&2, Fc.Info>, Fc.Info, m => info.get(m, i), Some{i}, Some{j}, e)

def info.no(-X: Type, -i: Fc.Info, e: {None{} == Some{i} : Maybe<&2, Fc.Info>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, Fc.Info>, Bool, m => info.is(m), None{}, Some{i}, e))

def info.code.of(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, -z: Nat, -d: Cd.Def, b: {Is.Info.body(i) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}, f: Found<ds, k>) ->
  {Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}:
  match f:
    case Found.none{_, e}:
      info.no({Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}, i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(~limits, ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), None{}, info.lookup(~limits, ds, k, None{}, e)), h))
    case Found.def{+v, _, g, e}:
      +j = info(~limits, ds, k, v)
      +ij = {info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(~limits, ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), Some{j}, info.lookup(~limits, ds, k, Some{core(k, v)}, e)), h)) : {j == i : Fc.Info}}
      Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{code(ds, k, v)}, Some{d}, g,
        Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, c => Some{c}, code(ds, k, v), d, body.code(~limits, Fc.Term.const(v, False{}), Bool.or(Fc.Copy.is(k), Nat.is_lt(0n, Fc.Term.left(v, k, Cfg.limit(~Fc.Term.limit(limits))))), Fc.Copy.is(k), Rec(~limits, v, k), code(ds, k, v), z, d,
          (%Equal.sym(Fc.Info, j, i, ij) : {Is.Info.body(_) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}; b : {Is.Info.body(j) == Some{Fc.Body{z, d}} : Maybe<&2, Fc.Body>}))))

# LAW: a def that can go in place of its calls is the one that K has
def Is.info.code(limits, ds, k, i, h, z, d, b):
  info.code.of(~limits, ds, k, i, h, z, d, b, found(ds, k))

def info.rec.of(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, -z: Nat, -d: Cd.Def, b: {Is.Info.body(i) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}, f: Found<ds, k>) ->
  {Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}:
  match f:
    case Found.none{_, e}:
      info.no({Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}, i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(~limits, ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), None{}, info.lookup(~limits, ds, k, None{}, e)), h))
    case Found.def{+v, _, g, e}:
      +j = info(~limits, ds, k, v)
      +ij = {info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(~limits, ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), Some{j}, info.lookup(~limits, ds, k, Some{core(k, v)}, e)), h)) : {j == i : Fc.Info}}
      Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{code(ds, k, v)}, Some{d}, g,
        Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, c => Some{c}, code(ds, k, v), d, body.rec(~limits, Fc.Term.const(v, False{}), Bool.or(Fc.Copy.is(k), Nat.is_lt(0n, Fc.Term.left(v, k, Cfg.limit(~Fc.Term.limit(limits))))), Fc.Copy.is(k), Rec(~limits, v, k), code(ds, k, v), z, d,
          (%Equal.sym(Fc.Info, j, i, ij) : {Is.Info.body(_) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}; b : {Is.Info.body(j) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}))))

# the same for a def that calls itself, whose body goes only in place of a call that knows all
# its arguments
def info.rec(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, -z: Nat, -d: Cd.Def, b: {Is.Info.body(i) == Some{Fc.Body.rec{z, d}} : Maybe<&2, Fc.Body>}) ->
  {Cd.Def.find(Bw.Book.made(ds), k) == Some{d} : Maybe<&2, Cd.Def>}:
  info.rec.of(~limits, ds, k, i, h, z, d, b, found(ds, k))

# The arguments
# -------------

def is_fun(d: Cd.Def) -> Bool:
  match d:
    case Cd.Def.fun{_, _, _}:
      True{}
    case Cd.Def.run{_, _}:
      False{}

def dead(d: Cd.Def, e: Bool) -> Bool:
  match d:
    case Cd.Def.fun{_, x, _}:
      x
    case Cd.Def.run{_, _}:
      e

def cget(m: Maybe<&2, Cd.Def>, d: Cd.Def) -> Cd.Def:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def csome(m: Maybe<&2, Cd.Def>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def code.inj(+x: Cd.Def, -y: Cd.Def, e: {Some{x} == Some{y} : Maybe<&2, Cd.Def>}) -> {x == y : Cd.Def}:
  Equal.cong(Maybe<&2, Cd.Def>, Cd.Def, m => cget(m, x), Some{x}, Some{y}, e)

def code.no(-X: Type, -y: Cd.Def, e: {None{} == Some{y} : Maybe<&2, Cd.Def>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, Cd.Def>, Bool, m => csome(m), None{}, Some{y}, e))

# the list xs starts with d
def Starts(-xs: List<&2, Bool>, -d: Bool) -> Data:
  Sigma<&2, &2, List<&2, Bool>, rest => {xs == Con{d, rest} : List<&2, Bool>}>

def first.starts(+d: Bool, r: Maybe<&2, List<&2, Bool>>) -> Starts(Fc.Flags.first(d, r), d):
  match r:
    case Some{Con{_, +rest}}:
      (Fc.Flags.take(Nat.sub(Nv.Sig.limit(), 1n), rest), {==})
    case Some{Nil{}}:
      (Nil{}, {==})
    case None{}:
      (Nil{}, {==})

def flags.of(b: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +j: List<&2, Word(8n)>, +d: Bool, +c: Cd.Code, +h: {Nv.Def.code.of(Nv.Sig.of(b, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v) == Cd.Def.fun{j, d, c} : Cd.Def}) ->
  K.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Def.args(b, v), d)):
  match b:
    case True{}:
      +x = {Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(Nv.Sigs.of(ds), k, v)} : Cd.Def}
      +e = {Equal.trans(Cd.Def, x, Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v), Cd.Def.fun{j, d, c}, Equal.sym(Cd.Def, Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v), x, Sg.of.fun(Nv.Term.arity(v), Nv.Sigs.of(ds), k, v)), h) : {x == Cd.Def.fun{j, d, c} : Cd.Def}}
      (Equal.sym(List<&2, Word(8n)>, k, j, Equal.cong(Cd.Def, List<&2, Word(8n)>, z => Cd.Def.name(z), x, Cd.Def.fun{j, d, c}, e)),
        (%Equal.cong(Cd.Def, Bool, z => dead(z, d), x, Cd.Def.fun{j, d, c}, e) : Starts(Fc.Def.args(True{}, v), _); first.starts(Nv.Term.is_dead_fun(v), Fc.Term.flags(v)) : Starts(Fc.Def.args(True{}, v), d)))
    case False{}:
      K.ff(K.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Def.args(False{}, v), d)), Equal.cong(Cd.Def, Bool, z => is_fun(z), Nv.Def.code.of(Nv.Sig.of(False{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v), Cd.Def.fun{j, d, c}, h))

def fun.via(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +j: List<&2, Word(8n)>, +d: Bool,
  p: Sigma<&2, &2, Cd.Code, c0 => {Nv.Def.code(Nv.Sigs.of(ds), core(k, v)) == Cd.Def.fun{j, d, c0} : Cd.Def}>) -> K.P2({j == k : List<&2, Word(8n)>}, Starts(Fc.Def.args(Nv.Term.is_fun(v), v), d)):
  (+c0, e0) = p
  flags.of(Nv.Term.is_fun(v), ds, k, v, j, d, c0, e0)

def fun.found(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +d: Bool, +c: Cd.Code, +h: {Cd.Def.find(Bw.Book.made(ds), k) == Some{Cd.Def.fun{j, d, c}} : Maybe<&2, Cd.Def>}, f: Found<ds, k>) ->
  K.P2({j == k : List<&2, Word(8n)>}, Starts(D.Args.of(ds, k), d)):
  match f:
    case Found.none{e, _}:
      code.no(K.P2({j == k : List<&2, Word(8n)>}, Starts(D.Args.of(ds, k), d)), Cd.Def.fun{j, d, c}, Equal.trans(Maybe<&2, Cd.Def>, None{}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{j, d, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), None{}, e), h))
    case Found.def{+v, _, e, g}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{core(k, v)}, g) : K.P2({j == k : List<&2, Word(8n)>}, Starts(D.Args.made(_), d))
      +ec = {code.inj(code(ds, k, v), Cd.Def.fun{j, d, c}, Equal.trans(Maybe<&2, Cd.Def>, Some{code(ds, k, v)}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{j, d, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{code(ds, k, v)}, e), h)) : {code(ds, k, v) == Cd.Def.fun{j, d, c} : Cd.Def}}
      +n0 = {Nv.Def.code(Nv.Sigs.of(ds), core(k, v)) : Cd.Def}
      fun.via(ds, k, v, j, d, Bw.with.fun(Bw.Book.found(ds), n0, j, d, c, Equal.trans(Cd.Def, Bw.Def.with(Bw.Book.found(ds), n0), code(ds, k, v), Cd.Def.fun{j, d, c}, Equal.sym(Cd.Def, code(ds, k, v), Bw.Def.with(Bw.Book.found(ds), n0), Bw.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), core(k, v))), ec)))

# FACT 1a: when K's def k is a function, the arguments that Build knows of it start with the
# dead flag that K's def has
def fun.flags(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +d: Bool, +c: Cd.Code, +h: {Cd.Def.find(Bw.Book.made(ds), k) == Some{Cd.Def.fun{j, d, c}} : Maybe<&2, Cd.Def>}) ->
  K.P2({j == k : List<&2, Word(8n)>}, Starts(D.Args.of(ds, k), d)):
  fun.found(ds, k, j, d, c, h, found(ds, k))

def run.of(b: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +j: List<&2, Word(8n)>, +c: Cd.Code, h: {Nv.Def.code.of(Nv.Sig.of(b, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v) == Cd.Def.run{j, c} : Cd.Def}) -> {Fc.Def.args(b, v) == Nil{} : List<&2, Bool>}:
  match b:
    case True{}:
      K.ft({Fc.Def.args(True{}, v) == Nil{} : List<&2, Bool>}, Equal.trans(Bool, True{}, is_fun(Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v)), False{},
        Equal.sym(Bool, is_fun(Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v)), True{}, Equal.cong(Cd.Def, Bool, z => is_fun(z), Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v), Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(Nv.Sigs.of(ds), k, v)}, Sg.of.fun(Nv.Term.arity(v), Nv.Sigs.of(ds), k, v))),
        Equal.cong(Cd.Def, Bool, z => is_fun(z), Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v), Cd.Def.run{j, c}, h)))
    case False{}:
      {==}

def run.via(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +j: List<&2, Word(8n)>,
  p: Sigma<&2, &2, Cd.Code, c0 => {Nv.Def.code(Nv.Sigs.of(ds), core(k, v)) == Cd.Def.run{j, c0} : Cd.Def}>) -> {Fc.Def.args(Nv.Term.is_fun(v), v) == Nil{} : List<&2, Bool>}:
  (+c0, e0) = p
  run.of(Nv.Term.is_fun(v), ds, k, v, j, c0, e0)

def run.found(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +c: Cd.Code, +h: {Cd.Def.find(Bw.Book.made(ds), k) == Some{Cd.Def.run{j, c}} : Maybe<&2, Cd.Def>}, f: Found<ds, k>) -> {D.Args.of(ds, k) == Nil{} : List<&2, Bool>}:
  match f:
    case Found.none{_, g}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, g) : {D.Args.made(_) == Nil{} : List<&2, Bool>}
      {==}
    case Found.def{+v, _, e, g}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{core(k, v)}, g) : {D.Args.made(_) == Nil{} : List<&2, Bool>}
      +ec = {code.inj(code(ds, k, v), Cd.Def.run{j, c}, Equal.trans(Maybe<&2, Cd.Def>, Some{code(ds, k, v)}, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.run{j, c}}, Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{code(ds, k, v)}, e), h)) : {code(ds, k, v) == Cd.Def.run{j, c} : Cd.Def}}
      +n0 = {Nv.Def.code(Nv.Sigs.of(ds), core(k, v)) : Cd.Def}
      run.via(ds, k, v, j, Bw.with.run(Bw.Book.found(ds), n0, j, c, Equal.trans(Cd.Def, Bw.Def.with(Bw.Book.found(ds), n0), code(ds, k, v), Cd.Def.run{j, c}, Equal.sym(Cd.Def, code(ds, k, v), Bw.Def.with(Bw.Book.found(ds), n0), Bw.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), core(k, v))), ec)))

# FACT 1a: Build knows of no arguments of a def that is no function
def run.flags(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +c: Cd.Code, +h: {Cd.Def.find(Bw.Book.made(ds), k) == Some{Cd.Def.run{j, c}} : Maybe<&2, Cd.Def>}) -> {D.Args.of(ds, k) == Nil{} : List<&2, Bool>}:
  run.found(ds, k, j, c, h, found(ds, k))
