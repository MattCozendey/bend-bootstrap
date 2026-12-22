# Programs: the words that a block asks for
# =========================================
#
# The optimizer keeps only blocks that ask for at most Dr.Room.limit() words. A plain block
# asks for a bounded number, and for four words for each node of its def.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proof.bend as Fp
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/spec.bend as Ps
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ./rel.bend as R
import ./val_kit.bend as K
import ./code_kit.bend as Ki
import ./call_defs.bend as Cf
import ./prog_land.bend as A
import ./prog_opt.bend as O
import ./prog_part.bend as T
import ./prog_whole.bend as W

# Lists of blocks
# ---------------

# the blocks cs ask for at most m words each
def Low(-cs: List<&2, Fl.Block>, -m: Nat) -> Data:
  Ki.Le(Fs.Blocks.room(cs), m)

def zero.le(m: Nat) -> Ki.Le(0n, m):
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def max.left(a: Nat, b: Nat, m: Nat, h: Ki.Le(Nat.max(a, b), m)) -> Ki.Le(a, m):
  match a b m:
    case 0n _ m0:
      zero.le(m0)
    case 1n+p 0n _:
      h
    case 1n+(+p) 1n+(+q) 0n:
      K.ff(Ki.Le(1n+p, 0n), h)
    case 1n+p 1n+q 1n+r:
      max.left(p, q, r, h)

def max.right(a: Nat, b: Nat, m: Nat, h: Ki.Le(Nat.max(a, b), m)) -> Ki.Le(b, m):
  match a b m:
    case 0n _ _:
      h
    case 1n+_ 0n m0:
      zero.le(m0)
    case 1n+(+p) 1n+(+q) 0n:
      K.ff(Ki.Le(1n+q, 0n), h)
    case 1n+p 1n+q 1n+r:
      max.right(p, q, r, h)

def low.con(+b: Fl.Block, +rest: List<&2, Fl.Block>, +m: Nat, h: Ki.Le(Fs.Block.room(b), m), g: Low(rest, m)) -> Low(Con{b, rest}, m):
  Fp.max.le(Fs.Block.room(b), Fs.Blocks.room(rest), m, h, g)

def low.append(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +m: Nat, +h: Low(as, m), g: Low(bs, m)) -> Low(List.append(&2, Fl.Block, as, bs), m):
  match as:
    case Nil{}:
      g
    case Con{+b, +rest}:
      low.con(b, List.append(&2, Fl.Block, rest, bs), m, max.left(Fs.Block.room(b), Fs.Blocks.room(rest), m, h), low.append(rest, bs, m, max.right(Fs.Block.room(b), Fs.Blocks.room(rest), m, h), g))

# The optimizer
# -------------

# the limit is a large number: so the lemmas are about any limit
def rev.low(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +lim: U32, +m: Nat, +l: Ki.Le(U32.to_nat(lim), m), +f: R.True(Pl.Blocks.fit(bs, lim)), g: Low(r, m)) -> Low(Fa.Blocks.rev(bs, r), m):
  match bs:
    case Nil{}:
      g
    case Con{+b, +rest}:
      rev.low(rest, Con{b, r}, lim, m, l, K.and.r(Fl.Block.fits(b, lim), Pl.Blocks.fit(rest, lim), f),
        low.con(b, r, m, Ki.le.trans(Fs.Block.room(b), U32.to_nat(lim), m, Fs.a_block_asks_for_what_it_fits_in(b, lim, K.and.l(Fl.Block.fits(b, lim), Pl.Blocks.fit(rest, lim), f)), l), g))

def fit.same(bs: List<&2, Fl.Block>) -> {Dr.Blocks.fit(bs) == Pl.Blocks.fit(bs, Dr.Room.limit()) : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Bool, Bool, z => Bool.and(Fl.Block.fits(b, Dr.Room.limit()), z), Dr.Blocks.fit(rest), Pl.Blocks.fit(rest, Dr.Room.limit()), fit.same(rest))

def kept.low(fit: Bool, +bs: List<&2, Fl.Block>, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, +lim: U32, +m: Nat, l: Ki.Le(U32.to_nat(lim), m), s: {Dr.Blocks.fit(bs) == Pl.Blocks.fit(bs, lim) : Bool}, e: {Dr.Blocks.fit(bs) == fit : Bool}, k: Low(flat(Unit{}), m)) ->
  Low(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat)), m):
  match fit:
    case False{}:
      k
    case True{}:
      rev.low(bs, Nil{}, lim, m, l, (%s : R.True(_); e), zero.le(m))

def opt.low(r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), k: Low(flat(Unit{}), m)) -> Low(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), m):
  match r:
    case Dr.Blocks{Some{+bs}, _, Dr.Chooser{_, lg}}:
      kept.low(Dr.Blocks.fit(bs), bs, lg, flat, Dr.Room.limit(), m, l, fit.same(bs), {==}, k)
    case Dr.Blocks{None{}, _, _}:
      k

def call.low(n: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def, +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), k: Low(Fa.Def.call(ns, Dr.Info.ds(i), d), m)) -> Low(Bp.Opt.blocks(Dr.Call.opt(n, ns, i, d)), m):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Call.opt(1n+p, ns, i, d), Dr.Blocks.opt(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.of(1n+p, Fc.Def.size(d)), Dr.Acts.of(Fc.Def.size(d))), u => Fa.Def.call(ns, Dr.Info.ds(i), d)), O.call.eq(p, ns, i, d)) : Low(Bp.Opt.blocks(_), m)
      opt.low(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.of(1n+p, Fc.Def.size(d)), Dr.Acts.of(Fc.Def.size(d))), u => Fa.Def.call(ns, Dr.Info.ds(i), d), m, l, k)

def value.low(n: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def, +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), k: Low(Fa.Def.value(Dr.Info.ds(i), d), m)) -> Low(Bp.Opt.blocks(Dr.Value.opt(n, ns, i, d)), m):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Value.opt(1n+p, ns, i, d), Dr.Blocks.opt(Dr.Def.values(d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.of(1n+p, Fc.Def.size(d)), Dr.Acts.of(Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), O.value.eq(p, ns, i, d)) : Low(Bp.Opt.blocks(_), m)
      opt.low(Dr.Def.values(d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.of(1n+p, Fc.Def.size(d)), Dr.Acts.of(Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d), m, l, k)

# The objects of a def
# --------------------

def plain.low(+s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def, +m: Nat, b: Ki.Le(Pl.Room.bound(d), m)) -> Low(Pl.Plain.blocks(s, sg, ns, d), m):
  Ki.le.trans(Fs.Blocks.room(Pl.Plain.blocks(s, sg, ns, d)), Pl.Room.bound(d), m, Ps.room(s, sg, ns, d), b)

# m: what the plain blocks may ask for, and at least the limit
def side.low(s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: T.Body.at(ds, k, v), +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), b: Ki.Le(Pl.Room.bound(Cf.core(k, v)), m)) -> Low(Bp.Def.blocks(Bd.Known.of(n, ds), s, Cf.core(k, v)), m):
  match s:
    case Nt.Side.call{}:
      call.low(n, A.Known.infos(T.Own.at(ds, k, v), T.Names.at(k, v), ds), T.Info.at(ds, k, v), Cf.code(ds, k, v), m, l,
        (%Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(ds, k, v)), Pl.Def.args(Cf.core(k, v)), T.args.same(ds, k, v, g)) : Low(Fa.Def.call(A.Known.infos(T.Own.at(ds, k, v), T.Names.at(k, v), ds), _, Cf.code(ds, k, v)), m);
          plain.low(Nt.Side.call{}, Nv.Sigs.of(ds), A.Known.infos(T.Own.at(ds, k, v), T.Names.at(k, v), ds), Cf.core(k, v), m, b)))
    case Nt.Side.value{}:
      value.low(n, A.Known.infos(T.Own.at(ds, k, v), T.Names.at(k, v), ds), T.Info.at(ds, k, v), Cf.code(ds, k, v), m, l,
        (%Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(ds, k, v)), Pl.Def.args(Cf.core(k, v)), T.args.same(ds, k, v, g)) : Low(Fa.Def.value(_, Cf.code(ds, k, v)), m);
          plain.low(Nt.Side.value{}, Nv.Sigs.of(ds), A.Known.infos(T.Own.at(ds, k, v), T.Names.at(k, v), ds), Cf.core(k, v), m, b)))
    case Nt.Side.tree{}:
      plain.low(Nt.Side.tree{}, Nv.Sigs.of(ds), A.Known.infos(None{}, T.Names.at(k, v), ds), Cf.core(k, v), m, b)

# Sizes
# -----

# each term has three nodes or more in its data form
def term.least(t: Bk.Term) -> Ki.Le(3n, Pg.Form.size.term(t)):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def add.three(n: Nat) -> {Nat.add(n, 3n) == 3n+n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, m => 1n+m, Nat.add(p, 3n), 3n+p, add.three(p))

# the nodes of a def with a type of s nodes and a body of v nodes, whose name has n; r: those of
# the other defs
def Con.size(+n: Nat, +s: Nat, +v: Nat, +r: Nat) -> Nat:
  5n+Nat.add(Pg.Form.size.ctor(4n, 3n+Nat.add(n, Nat.add(s, v))), r)

def con.less(+n: Nat, +s: Nat, +v: Nat, +r: Nat, h: Ki.Le(3n, s)) -> Ki.Le(Nat.sub(Con.size(n, 3n, v, 3n), 3n), Con.size(n, s, v, r)):
  %Equal.sym(Nat, Nat.add(Nat.add(n, Nat.add(3n, v)), 3n), 3n+Nat.add(n, Nat.add(3n, v)), add.three(Nat.add(n, Nat.add(3n, v)))) : Ki.Le(12n+_, Con.size(n, s, v, r))
  Ki.le.trans(Nat.add(n, Nat.add(3n, v)), Nat.add(n, Nat.add(s, v)), Nat.add(Nat.add(n, Nat.add(s, v)), r), Ki.le.plus(n, n, Nat.add(3n, v), Nat.add(s, v), Ki.le.refl(n), Ki.le.plus(3n, s, v, v, h, Ki.le.refl(v))),
    W.le.before(Nat.add(n, Nat.add(s, v)), r))

# a def without its type is not larger than its book
def nodes.if(hit: Bool, +j: List<&2, Word(8n)>, +S: Bk.Term, +w: Bk.Term, -o: Bool, -q: Maybe<Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +r: Nat, +c: {Sd.Name.is_eq(j, k) == hit : Bool}, e: {Gh.bod(El.Book.get.if(hit, Bk.Def{j, S, w, o}, q)) == Some{v} : Maybe<Bk.Term>},
  h: {Gh.bod(q) == Some{v} : Maybe<Bk.Term>} -> Ki.Le(Pl.Def.nodes(Cf.core(k, v)), r)) -> Ki.Le(Pl.Def.nodes(Cf.core(k, v)), Con.size(Pg.Form.size.name(j), Pg.Form.size.term(S), Pg.Form.size.term(w), r)):
  match hit:
    case True{}:
      %K.name.eq(j, k, c) : Ki.Le(Pl.Def.nodes(Cf.core(_, v)), Con.size(Pg.Form.size.name(j), Pg.Form.size.term(S), Pg.Form.size.term(w), r))
      %Equal.cong(Maybe<Bk.Term>, Bk.Term, z => W.term.or(z, v), Some{w}, Some{v}, e) : Ki.Le(Pl.Def.nodes(Cf.core(j, _)), Con.size(Pg.Form.size.name(j), Pg.Form.size.term(S), Pg.Form.size.term(w), r))
      con.less(Pg.Form.size.name(j), Pg.Form.size.term(S), Pg.Form.size.term(w), r, term.least(S))
    case False{}:
      Ki.le.trans(Pl.Def.nodes(Cf.core(k, v)), r, Con.size(Pg.Form.size.name(j), Pg.Form.size.term(S), Pg.Form.size.term(w), r), h(e), Ki.le.after(5n+Pg.Form.size.ctor(4n, 3n+Nat.add(Pg.Form.size.name(j), Nat.add(Pg.Form.size.term(S), Pg.Form.size.term(w)))), r))

def nodes.le(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> Ki.Le(Pl.Def.nodes(Cf.core(k, v)), Pg.Form.size.defs(ds)):
  match ds:
    case Nil{}:
      W.none.term(Ki.Le(Pl.Def.nodes(Cf.core(k, v)), 3n), v, e)
    case Con{Bk.Def{+j, +S, +w, +o}, +rest}:
      nodes.if(Sd.Name.is_eq(j, k), j, S, w, o, El.Book.get(rest, k), k, v, Pg.Form.size.defs(rest), {==}, e, z => nodes.le(rest, k, v, z))

# The limit of a program
# ----------------------

# at most how many words a block of the book ds asks for. Its first number stays as it is
# written: a comparison that looks into it takes long
def Most(+ds: List<&2, Bk.Def>) -> Nat:
  Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))

def four.le(+a: Nat, +b: Nat, +h: Ki.Le(a, b)) -> Ki.Le(Nat.mul(4n, a), Nat.mul(4n, b)):
  Ki.le.plus(a, b, Nat.mul(3n, a), Nat.mul(3n, b), h, Ki.le.plus(a, b, Nat.mul(2n, a), Nat.mul(2n, b), h, Ki.le.plus(a, b, Nat.mul(1n, a), Nat.mul(1n, b), h, Ki.le.plus(a, b, 0n, 0n, h, {==}))))

def limit.le(+ds: List<&2, Bk.Def>) -> Ki.Le(U32.to_nat(Dr.Room.limit()), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))):
  %{{==} : {262144 == Dr.Room.limit() : U32}} : Ki.Le(U32.to_nat(_), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))))
  W.le.before(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))

def bound.le(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> Ki.Le(Nat.add(U32.to_nat(4096), Nat.mul(4n, Pl.Def.nodes(Cf.core(k, v)))), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))):
  Ki.le.plus(U32.to_nat(4096), U32.to_nat(262144), Nat.mul(4n, Pl.Def.nodes(Cf.core(k, v))), Nat.mul(4n, Pg.Form.size.defs(ds)), Fp.u32.le(4096, 262144, {==}), four.le(Pl.Def.nodes(Cf.core(k, v)), Pg.Form.size.defs(ds), nodes.le(ds, k, v, e)))
