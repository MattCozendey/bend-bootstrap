import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../protocol.bend as P
import ./turns.bend as L
import ./bytewise.bend as R

# Tokens and the stack
# ====================
#
# What any reader needs that keeps the stack of Bk.Book.read in its own form.

def Items() -> Data:
  List<&2, Bk.Item>

# A token looks only at the top
# -----------------------------

# P holds of the stack st when it holds of the empty one, and of each kind of item on top
def top(-P: List<&2, Bk.Item> -> Type, st: List<&2, Bk.Item>, nil: P(Nil{}),
  on.quan: @+q: Bk.Quan -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.quan{q}, rest}),
  on.nat: @+n: Nat -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.nat{n}, rest}),
  on.name: @+k: List<&2, Word(8n)> -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.name{k}, rest}),
  on.names: @+ks: List<&2, List<&2, Word(8n)>> -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.names{ks}, rest}),
  on.bool: @+b: Bool -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.bool{b}, rest}),
  on.term: @+t: Bk.Term -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.term{t}, rest}),
  on.def: @+d: Bk.Def -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.def{d}, rest}),
  on.defs: @+ds: List<&2, Bk.Def> -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.defs{ds}, rest})) -> P(st):
  match st:
    case Nil{}:
      nil
    case Con{Bk.Item.quan{+x}, +rest}:
      on.quan(x)(rest)
    case Con{Bk.Item.nat{+x}, +rest}:
      on.nat(x)(rest)
    case Con{Bk.Item.name{+x}, +rest}:
      on.name(x)(rest)
    case Con{Bk.Item.names{+x}, +rest}:
      on.names(x)(rest)
    case Con{Bk.Item.bool{+x}, +rest}:
      on.bool(x)(rest)
    case Con{Bk.Item.term{+x}, +rest}:
      on.term(x)(rest)
    case Con{Bk.Item.def{+x}, +rest}:
      on.def(x)(rest)
    case Con{Bk.Item.defs{+x}, +rest}:
      on.defs(x)(rest)

# r2 is r with the items more below
def Below(r: Maybe<List<&2, Bk.Item>>, -r2: Maybe<List<&2, Bk.Item>>, -more: Items()) -> Data:
  match r:
    case Some{st}:
      {r2 == Some{K.app(Bk.Item, st, more)} : Maybe<List<&2, Bk.Item>>}
    case None{}:
      Unit

def succ_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.succ(st), Bk.Book.read.succ(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.succ(s), Bk.Book.read.succ(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def byte_below(st: Items(), -b: Word(8n), -more: Items()) -> Below(Bk.Book.read.byte(st, b), Bk.Book.read.byte(K.app(Bk.Item, st, more), b), more):
  top(s => Below(Bk.Book.read.byte(s, b), Bk.Book.read.byte(K.app(Bk.Item, s, more), b), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def names_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.names(st), Bk.Book.read.names(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.names(s), Bk.Book.read.names(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.names(Con{Bk.Item.name{x1}, s}), Bk.Book.read.names(Con{Bk.Item.name{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def defs_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.defs(st), Bk.Book.read.defs(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.defs(s), Bk.Book.read.defs(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.defs(Con{Bk.Item.def{x1}, s}), Bk.Book.read.defs(Con{Bk.Item.def{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}), _ => _ => Unit{})

def def_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.def(st), Bk.Book.read.def(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.def(s), Bk.Book.read.def(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.def(Con{Bk.Item.bool{x1}, s}), Bk.Book.read.def(Con{Bk.Item.bool{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 =>
      top(s => Below(Bk.Book.read.def(Con{Bk.Item.bool{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.def(Con{Bk.Item.bool{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 =>
        top(s => Below(Bk.Book.read.def(Con{Bk.Item.bool{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.term{x3}, s}}}), Bk.Book.read.def(Con{Bk.Item.bool{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.term{x3}, K.app(Bk.Item, s, more)}}}), more), s3, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x4 => s4 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def var_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.var(st), Bk.Book.read.var(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.var(s), Bk.Book.read.var(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def ref_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.ref(st), Bk.Book.read.ref(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.ref(s), Bk.Book.read.ref(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def ann_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.ann(st), Bk.Book.read.ann(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.ann(s), Bk.Book.read.ann(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.ann(Con{Bk.Item.term{x1}, s}), Bk.Book.read.ann(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def let_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.let(st), Bk.Book.read.let(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.let(s), Bk.Book.read.let(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.let(Con{Bk.Item.term{x1}, s}), Bk.Book.read.let(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 =>
      top(s => Below(Bk.Book.read.let(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.let(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def typ_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.typ(st), Bk.Book.read.typ(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.typ(s), Bk.Book.read.typ(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{})

def min_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.min(st), Bk.Book.read.min(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.min(s), Bk.Book.read.min(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.min(Con{Bk.Item.term{x1}, s}), Bk.Book.read.min(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def all_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.all(st), Bk.Book.read.all(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.all(s), Bk.Book.read.all(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.all(Con{Bk.Item.term{x1}, s}), Bk.Book.read.all(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 =>
      top(s => Below(Bk.Book.read.all(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.all(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def lam_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.lam(st), Bk.Book.read.lam(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.lam(s), Bk.Book.read.lam(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.lam(Con{Bk.Item.term{x1}, s}), Bk.Book.read.lam(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def app_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.app(st), Bk.Book.read.app(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.app(s), Bk.Book.read.app(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.app(Con{Bk.Item.term{x1}, s}), Bk.Book.read.app(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 =>
      top(s => Below(Bk.Book.read.app(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.app(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def sig_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.sig(st), Bk.Book.read.sig(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.sig(s), Bk.Book.read.sig(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.sig(Con{Bk.Item.term{x1}, s}), Bk.Book.read.sig(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 =>
      top(s => Below(Bk.Book.read.sig(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.sig(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def tup_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.tup(st), Bk.Book.read.tup(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.tup(s), Bk.Book.read.tup(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.tup(Con{Bk.Item.term{x1}, s}), Bk.Book.read.tup(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 =>
      top(s => Below(Bk.Book.read.tup(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.tup(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def prj_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.prj(st), Bk.Book.read.prj(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.prj(s), Bk.Book.read.prj(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{})

def enu_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.enu(st), Bk.Book.read.enu(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.enu(s), Bk.Book.read.enu(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def lab_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.lab(st), Bk.Book.read.lab(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.lab(s), Bk.Book.read.lab(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def mat_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.mat(st), Bk.Book.read.mat(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.mat(s), Bk.Book.read.mat(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.mat(Con{Bk.Item.term{x1}, s}), Bk.Book.read.mat(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 =>
      top(s => Below(Bk.Book.read.mat(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.mat(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def eql_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.eql(st), Bk.Book.read.eql(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.eql(s), Bk.Book.read.eql(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.eql(Con{Bk.Item.term{x1}, s}), Bk.Book.read.eql(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 =>
      top(s => Below(Bk.Book.read.eql(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.eql(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def rwt_below(st: Items(), -more: Items()) -> Below(Bk.Book.read.rwt(st), Bk.Book.read.rwt(K.app(Bk.Item, st, more)), more):
  top(s => Below(Bk.Book.read.rwt(s), Bk.Book.read.rwt(K.app(Bk.Item, s, more)), more), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 =>
    top(s => Below(Bk.Book.read.rwt(Con{Bk.Item.term{x1}, s}), Bk.Book.read.rwt(Con{Bk.Item.term{x1}, K.app(Bk.Item, s, more)}), more), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 =>
      top(s => Below(Bk.Book.read.rwt(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Bk.Book.read.rwt(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, K.app(Bk.Item, s, more)}}), more), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def token32_below(n: Nat, st: Items(), -more: Items()) -> Below(Bk.Book.read.token32(n, st), Bk.Book.read.token32(n, K.app(Bk.Item, st, more)), more):
  match n:
    case 0n:
      rwt_below(st, more)
    case 1n+_:
      Unit{}

def token24_below(n: Nat, st: Items(), -more: Items()) -> Below(Bk.Book.read.token24(n, st), Bk.Book.read.token24(n, K.app(Bk.Item, st, more)), more):
  match n:
    case 0n:
      tup_below(st, more)
    case 1n:
      prj_below(st, more)
    case 2n:
      enu_below(st, more)
    case 3n:
      lab_below(st, more)
    case 4n:
      mat_below(st, more)
    case 5n:
      {==}
    case 6n:
      eql_below(st, more)
    case 7n:
      {==}
    case 8n+p:
      token32_below(p, st, more)

def token16_below(n: Nat, st: Items(), -more: Items()) -> Below(Bk.Book.read.token16(n, st), Bk.Book.read.token16(n, K.app(Bk.Item, st, more)), more):
  match n:
    case 0n:
      ann_below(st, more)
    case 1n:
      let_below(st, more)
    case 2n:
      typ_below(st, more)
    case 3n:
      min_below(st, more)
    case 4n:
      all_below(st, more)
    case 5n:
      lam_below(st, more)
    case 6n:
      app_below(st, more)
    case 7n:
      sig_below(st, more)
    case 8n+p:
      token24_below(p, st, more)

def token8_below(n: Nat, st: Items(), -more: Items()) -> Below(Bk.Book.read.token8(n, st), Bk.Book.read.token8(n, K.app(Bk.Item, st, more)), more):
  match n:
    case 0n:
      names_below(st, more)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      defs_below(st, more)
    case 5n:
      def_below(st, more)
    case 6n:
      var_below(st, more)
    case 7n:
      ref_below(st, more)
    case 8n+p:
      token16_below(p, st, more)

def token_below(n: Nat, st: Items(), -b: Word(8n), -more: Items()) -> Below(Bk.Book.read.token(n, st, b), Bk.Book.read.token(n, K.app(Bk.Item, st, more), b), more):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      succ_below(st, more)
    case 5n:
      {==}
    case 6n:
      byte_below(st, b, more)
    case 7n:
      {==}
    case 8n+p:
      token8_below(p, st, more)

# what a token makes of its parts, it makes of them on top of any stack
def token_on(+n: Nat, +us: Items(), -b: Word(8n), -vs: Items(), -more: Items(), e: {Bk.Book.read.token(n, us, b) == Some{vs} : Maybe<List<&2, Bk.Item>>}) ->
  {Bk.Book.read.token(n, K.app(Bk.Item, us, more), b) == Some{K.app(Bk.Item, vs, more)} : Maybe<List<&2, Bk.Item>>}:
  (%e : Below(_, Bk.Book.read.token(n, K.app(Bk.Item, us, more), b), more); token_below(n, us, b, more))

# From ./bytewise.bend to any reader
# ----------------------------------
#
# Means(r, x): the reader r is as far as the reader x of ./bytewise.bend. When this holds at the start, stays with each piece,
# and gives the same book at the end, r has Law.Reader.

def Bytewise(ps: List<&2, P.Bytes()>) -> R.Reader:
  L.Fed(~R.Reader, ~R.Reader.start(), ~R.Reader.take, ps)

def fed(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~Means: A -> R.Reader -> Type, ~begins: Means(start, R.Reader.start()), ~takes: @r: A -> @x: R.Reader -> @+p: P.Bytes() -> Means(r, x) -> Means(take(r, p), R.Reader.take(x, p)), ps: List<&2, P.Bytes()>) ->
  Means(L.Fed(~A, ~start, ~take, ps), Bytewise(ps)):
  match ps:
    case Nil{}:
      begins
    case Con{+p, +before}:
      takes(L.Fed(~A, ~start, ~take, before), Bytewise(before), p, fed(~A, ~start, ~take, ~Means, ~begins, ~takes, before))

def law_from(~A: Type, ~start: A, ~take: A -> P.Bytes() -> A, ~done: A -> Maybe<List<&2, Bk.Def>>, ~Means: A -> R.Reader -> Type, ~begins: Means(start, R.Reader.start()), ~takes: @r: A -> @x: R.Reader -> @+p: P.Bytes() -> Means(r, x) -> Means(take(r, p), R.Reader.take(x, p)),
  ~ends: @r: A -> @x: R.Reader -> Means(r, x) -> {done(r) == R.Reader.done(x) : Maybe<List<&2, Bk.Def>>}) -> L.Law.Reader(~A, ~start, ~take, ~done):
  +ps => Equal.trans(Maybe<List<&2, Bk.Def>>, done(L.Fed(~A, ~start, ~take, ps)), R.Reader.done(Bytewise(ps)), Bk.Book.read(L.Joined(ps)),
    ends(L.Fed(~A, ~start, ~take, ps), Bytewise(ps), fed(~A, ~start, ~take, ~Means, ~begins, ~takes, ps)), R.law_reader()(ps))
