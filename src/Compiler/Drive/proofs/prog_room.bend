# Programs: the words that a block asks for
# =========================================
#
# The optimizer keeps only blocks that ask for at most Dr.Room.limit() words. A plain block
# asks for a bounded number, and for four words for each node of its def.

import Base
import ../../shared.bend as Cfg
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
import ../../Flat/proofs/room.bend as Pr
import ../../Flat/proofs/whole_plain.bend as Wp
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../../Build/proofs/whole.bend as Bw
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

def call.low(~limits: Cfg.Limits, n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), k: Low(Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d), m)) -> Low(Bp.Opt.blocks(Dr.Call.opt(~limits, n, ns, i, d)), m):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Call.opt(~limits, 1n+p, ns, i, d), Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d)), O.call.eq(~limits, p, ns, i, d)) : Low(Bp.Opt.blocks(_), m)
      opt.low(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d), m, l, k)

def value.low(~limits: Cfg.Limits, n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), k: Low(Fa.Def.value(Dr.Info.ds(i), d), m)) -> Low(Bp.Opt.blocks(Dr.Value.opt(~limits, n, ns, i, d)), m):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Value.opt(~limits, 1n+p, ns, i, d), Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), O.value.eq(~limits, p, ns, i, d)) : Low(Bp.Opt.blocks(_), m)
      opt.low(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d), m, l, k)

# The objects of a def
# --------------------

def plain.low.with(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def, +m: Nat, b: Ki.Le(Pl.Room.bound(d), m)) -> Low(Wp.Blocks(fd, s, sg, ns, d), m):
  Ki.le.trans(Fs.Blocks.room(Wp.Blocks(fd, s, sg, ns, d)), Pl.Room.bound(d), m, Wp.room(fd, s, sg, ns, d), b)

# m: what the plain blocks may ask for, and at least the limit
def side.low(~limits: Cfg.Limits, s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +g: T.Body.at(ds, k, v), +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), b: Ki.Le(Pl.Room.bound(Cf.core(k, v)), m)) -> Low(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, Cf.core(k, v)), m):
  match s:
    case Nt.Side.call{}:
      call.low(~limits, n, T.Infos.at(~limits, ds, k, v), T.Info.at(~limits, ds, k, v), Cf.code(ds, k, v), m, l,
        (%Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(~limits, ds, k, v)), Pl.Def.args(Cf.core(k, v)), T.args.same(~limits, ds, k, v, g)) : Low(Fa.Def.call(A.Known.infos(~limits, T.Own.at(~limits, ds, k, v), T.Names.at(k, v), ds), _, Cf.code(ds, k, v)), m);
          (%Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), T.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : Low(Fa.Def.call(A.Known.infos(~limits, T.Own.at(~limits, ds, k, v), T.Names.at(k, v), ds), Pl.Def.args(Cf.core(k, v)), _), m);
            plain.low.with(Bw.Book.found(ds), Nt.Side.call{}, Nv.Sigs.of(ds), A.Known.infos(~limits, T.Own.at(~limits, ds, k, v), T.Names.at(k, v), ds), Cf.core(k, v), m, b))))
    case Nt.Side.value{}:
      value.low(~limits, n, T.Infos.at(~limits, ds, k, v), T.Info.at(~limits, ds, k, v), Cf.code(ds, k, v), m, l,
        (%Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(~limits, ds, k, v)), Pl.Def.args(Cf.core(k, v)), T.args.same(~limits, ds, k, v, g)) : Low(Fa.Def.value(_, Cf.code(ds, k, v)), m);
          (%Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), T.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : Low(Fa.Def.value(Pl.Def.args(Cf.core(k, v)), _), m);
            plain.low.with(Bw.Book.found(ds), Nt.Side.value{}, Nv.Sigs.of(ds), A.Known.infos(~limits, T.Own.at(~limits, ds, k, v), T.Names.at(k, v), ds), Cf.core(k, v), m, b))))
    case Nt.Side.tree{}:
      %Equal.sym(Cd.Def, Cf.code(ds, k, v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))), T.code.with(Bw.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) :
        Low(Fa.Def.tree(A.Known.infos(~limits, None{}, T.Names.at(k, v), ds), _), m)
      plain.low.with(Bw.Book.found(ds), Nt.Side.tree{}, Nv.Sigs.of(ds), A.Known.infos(~limits, None{}, T.Names.at(k, v), ds), Cf.core(k, v), m, b)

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
#
# The large number stays as the law has it, in all places: a comparison that looks into it
# takes long. low.eq changes the blocks alone.

def low.eq(-a: List<&2, Fl.Block>, -b: List<&2, Fl.Block>, -m: Nat, e: {a == b : List<&2, Fl.Block>}, h: Low(a, m)) -> Low(b, m):
  %e : Low(_, m)
  h

def low.nil(+m: Nat) -> Low(Nil{}, m):
  zero.le(m)

def four.le(+a: Nat, +b: Nat, +h: Ki.Le(a, b)) -> Ki.Le(Nat.mul(4n, a), Nat.mul(4n, b)):
  Ki.le.plus(a, b, Nat.mul(3n, a), Nat.mul(3n, b), h, Ki.le.plus(a, b, Nat.mul(2n, a), Nat.mul(2n, b), h, Ki.le.plus(a, b, Nat.mul(1n, a), Nat.mul(1n, b), h, Ki.le.plus(a, b, 0n, 0n, h, {==}))))

def limit.le(+ds: List<&2, Bk.Def>) -> Ki.Le(U32.to_nat(Dr.Room.limit()), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))):
  %{{==} : {262144 == Dr.Room.limit() : U32}} : Ki.Le(U32.to_nat(_), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))))
  W.le.before(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))

def bound.eq(+d: Bk.Def) -> {Nat.add(U32.to_nat(4096), Nat.mul(4n, Pl.Def.nodes(d))) == Pl.Room.bound(d) : Nat}:
  {==}

def bound.le(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> Ki.Le(Pl.Room.bound(Cf.core(k, v)), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))):
  %bound.eq(Cf.core(k, v)) : Ki.Le(_, Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))))
  Ki.le.plus(U32.to_nat(4096), U32.to_nat(262144), Nat.mul(4n, Pl.Def.nodes(Cf.core(k, v))), Nat.mul(4n, Pg.Form.size.defs(ds)), Fp.u32.le(4096, 262144, {==}), four.le(Pl.Def.nodes(Cf.core(k, v)), Pg.Form.size.defs(ds), nodes.le(ds, k, v, e)))

# The parts and the start
# -----------------------

def home.of(~limits: Cfg.Limits, q: Maybe<Bk.Term>, +s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>},
  b: @+v: Bk.Term -> {q == Some{v} : Maybe<Bk.Term>} -> Ki.Le(Pl.Room.bound(Cf.core(k, v)), m)) -> Low(W.Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), m):
  match q:
    case Some{+v}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, g) : Low(W.Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)), m)
      side.low(~limits, s, n, ds, k, v, g, m, l, b(v, {==}))
    case None{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, g) : Low(W.Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)), m)
      zero.le(m)

# an object of the book asks for no more than its program may
def home.low(~limits: Cfg.Limits, h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> Low(W.Home.blocks(~limits, h, n, ds), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))):
  match h:
    case Nt.Home.def{+s, +k}:
      home.of(~limits, Gh.bod(El.Book.get(ds, k)), s, n, ds, k, Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), limit.le(ds), Cf.get(ds, k), v => e => bound.le(ds, k, v, e))
    case Nt.Home.rt{}:
      low.eq(Nil{}, W.Home.blocks(~limits, Nt.Home.rt{}, n, ds), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), {==}, low.nil(Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))))

def part.low(~limits: Cfg.Limits, q: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +kn: Bd.Known, +ps: List<&2, Fs.Part>, +m: Nat, a: Low(W.Side.blocks(~limits, q, s, kn), m), b: Low(Fs.Parts.blocks(ps), m)) -> Low(Fs.Parts.blocks(Bp.Part.con(~limits, q, Nt.Home.def{s, k}, s, kn, ps)), m):
  match q:
    case Some{+d}:
      low.append(Bp.Def.blocks(~limits, kn, s, d), Fs.Parts.blocks(ps), m, a, b)
    case None{}:
      b

def parts.low(~limits: Cfg.Limits, hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> Low(Fs.Parts.blocks(W.Parts.of(~limits, hs, n, ds)), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))):
  match hs:
    case Nil{}:
      low.eq(Nil{}, Fs.Parts.blocks(W.Parts.of(~limits, Nil{}, n, ds)), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), {==}, low.nil(Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))))
    case Con{Nt.Home.rt{}, +rest}:
      low.eq(Fs.Parts.blocks(W.Parts.of(~limits, rest, n, ds)), Fs.Parts.blocks(W.Parts.of(~limits, Con{Nt.Home.rt{}, rest}, n, ds)), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), {==}, parts.low(~limits, rest, n, ds))
    case Con{Nt.Home.def{+s, +k}, +rest}:
      low.eq(Fs.Parts.blocks(Bp.Part.con(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nt.Home.def{s, k}, s, Bd.Known.of(~limits, n, ds), W.Parts.of(~limits, rest, n, ds))), Fs.Parts.blocks(W.Parts.of(~limits, Con{Nt.Home.def{s, k}, rest}, n, ds)), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), {==},
        part.low(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, Bd.Known.of(~limits, n, ds), W.Parts.of(~limits, rest, n, ds), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))),
          low.eq(W.Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), W.Side.blocks(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, Bd.Known.of(~limits, n, ds)), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), {==}, home.low(~limits, Nt.Home.def{s, k}, n, ds)), parts.low(~limits, rest, n, ds)))

def start.low(g: Maybe<&2, Nv.Sig>, -ns: Nm.Trie<Fc.Info>, -ds: List<&2, Bk.Def>) -> Low(W.Start.of(g, ns), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))):
  match g:
    case None{}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case Some{Nv.Sig.fun{_}}:
      {==}

# The law
# -------

def low.out(-a: List<&2, Fl.Block>, -b: List<&2, Fl.Block>, -m: Nat, e: {a == b : List<&2, Fl.Block>}, h: Low(a, m)) -> {Nat.is_le(Fs.Blocks.room(b), m) == True{} : Bool}:
  %e : Low(_, m)
  h

# the blocks of the runtime come first
def all.low(+st: List<&2, Fl.Block>, +ps: List<&2, Fl.Block>, +m: Nat, a: Low(Fl.Rt.blocks(), m), b: Low(Fl.Rt.lists(), m), c: Low(st, m), d: Low(ps, m)) ->
  Low(List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, ps)})), m):
  low.append(Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, ps)}), m, a,
    low.append(Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, ps)}, m, b, low.con(Fl.Rt.thunk(), List.append(&2, Fl.Block, st, ps), m, zero.le(m), low.append(st, ps, m, c, d))))

def Bp.prog.room(limits, n, ds, hs, ok):
  +st = W.Start.of(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(~limits, ds))
  +ps = Fs.Parts.blocks(W.Parts.of(~limits, hs, n, ds))
  low.out(List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, ps)})), Fs.Prog.blocks(Bp.Book.prog(~limits, n, ds, hs)), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), {==},
    all.low(st, ps, Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), {==}, {==}, start.low(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(~limits, ds), ds), parts.low(~limits, hs, n, ds)))
