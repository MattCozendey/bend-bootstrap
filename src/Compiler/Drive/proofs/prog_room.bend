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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L
import ../../Flat/proofs/room.bend as Roo
import ./terms.bend as Te
import ../../Wasm/Flat/proofs/terms.bend as Te2

# Lists of blocks
# ---------------

# the blocks cs ask for at most m words each
def Low(-cs: List<&2, Fl.Block>, -m: Nat) -> Data:
  Ki.Le(Fs.Blocks.room(cs), m)

def low.con(+b: Fl.Block, +rest: List<&2, Fl.Block>, +m: Nat, h: Ki.Le(Fs.Block.room(b), m), g: Low(rest, m)) -> Low(Con{b, rest}, m):
  Fp.max.le(Fs.Block.room(b), Fs.Blocks.room(rest), m, h, g)

def low.append(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +m: Nat, +h: Low(as, m), g: Low(bs, m)) -> Low(Te.append.of2(as, bs), m):
  match as:
    case Nil{}:
      g
    case Con{+b, +rest}:
      low.con(b, Te.append.of2(rest, bs), m, K1.most_l(Fs.Block.room(b), Fs.Blocks.room(rest), m, h), low.append(rest, bs, m, K1.most_r(Fs.Block.room(b), Fs.Blocks.room(rest), m, h), g))

# The optimizer
# -------------

# the limit is a large number: so the lemmas are about any limit
def rev.low(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +lim: U32, +m: Nat, +l: Ki.Le(U32.to_nat(lim), m), +f: K1.Yes(Pl.Blocks.fit(bs, lim)), g: Low(r, m)) -> Low(Fa.Blocks.rev(bs, r), m):
  match bs:
    case Nil{}:
      g
    case Con{+b, +rest}:
      rev.low(rest, Con{b, r}, lim, m, l, K1.and.r(Fl.Block.fits(b, lim), Pl.Blocks.fit(rest, lim), f),
        low.con(b, r, m, K1.le.trans(Fs.Block.room(b), U32.to_nat(lim), m, Fs.a_block_asks_for_what_it_fits_in(b, lim, K1.and.l(Fl.Block.fits(b, lim), Pl.Blocks.fit(rest, lim), f)), l), g))

def fit.same(bs: List<&2, Fl.Block>) -> {Dr.Blocks.fit(bs) == Pl.Blocks.fit(bs, Dr.Room.limit()) : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Bool, Bool, z => Bool.and(Fl.Block.fits(b, Dr.Room.limit()), z), Dr.Blocks.fit(rest), Pl.Blocks.fit(rest, Dr.Room.limit()), fit.same(rest))

def opt.low(r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), k: Low(flat(Unit{}), m)) -> Low(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), m):
  match r:
    case Dr.Blocks{Some{+bs}, _, Dr.Chooser{_, lg}}:
      By.bool.of(Dr.Blocks.fit(bs), fit => Low(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat)), m), e => rev.low(bs, Nil{}, Dr.Room.limit(), m, l, (%fit.same(bs) : K1.Yes(_); e), K1.le.of_zero(m)), e => k)
    case Dr.Blocks{None{}, _, _}:
      k

def call.low(n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), k: Low(Te.call.defs(ns, i, d), m)) -> Low(Bp.Opt.blocks(Dr.Call.opt(n, ns, i, d)), m):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Call.opt(1n+p, ns, i, d), Te.opt.calls(d, i, ns, p), O.call.eq(p, ns, i, d)) : Low(Bp.Opt.blocks(_), m)
      opt.low(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Te.of.size(p, d), Dr.Acts.of(Fc.Def.size(d))), u => Te.call.defs(ns, i, d), m, l, k)

def value.low(n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), k: Low(Te.value.ds(i, d), m)) -> Low(Bp.Opt.blocks(Dr.Value.opt(n, ns, i, d)), m):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Value.opt(1n+p, ns, i, d), Dr.Blocks.opt(Te.values.Ctx(d, i, ns, p), u => Te.value.ds(i, d)), O.value.eq(p, ns, i, d)) : Low(Bp.Opt.blocks(_), m)
      opt.low(Te.values.Ctx(d, i, ns, p), u => Te.value.ds(i, d), m, l, k)

# The objects of a def
# --------------------

def plain.low.with(+fd: Bool, +s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +d: Bk.Def, +m: Nat, b: Ki.Le(Pl.Room.bound(d), m)) -> Low(Wp.Blocks(fd, s, sg, ns, d), m):
  K1.le.trans(Fs.Blocks.room(Wp.Blocks(fd, s, sg, ns, d)), Pl.Room.bound(d), m, Roo.blocks.room(Wp.Blocks(fd, s, sg, ns, d), Pl.Room.bound(d), Wp.plain.low(fd, s, sg, ns, d, Pl.Room.bound(d), Roo.bound.le(d))), b)

# the nodes of a def with a type of s nodes and a body of v nodes, whose name has n; r: those of
# the other defs
def Con.size(+n: Nat, +s: Nat, +v: Nat, +r: Nat) -> Nat:
  5n+Nat.add(Pg.Form.size.ctor(4n, 3n+Nat.add(n, Nat.add(s, v))), r)

def con.less(+n: Nat, +s: Nat, +v: Nat, +r: Nat, h: Ki.Le(3n, s)) -> Ki.Le(Nat.sub(Con.size(n, 3n, v, 3n), 3n), Con.size(n, s, v, r)):
  %Equal.sym(Nat, Nat.add(Nat.add(n, Nat.add(3n, v)), 3n), 3n+Nat.add(n, Nat.add(3n, v)), K1.add.comm(Nat.add(n, Nat.add(3n, v)), 3n)) : Ki.Le(12n+_, Con.size(n, s, v, r))
  K1.le.trans(Nat.add(n, Nat.add(3n, v)), Nat.add(n, Nat.add(s, v)), Nat.add(Nat.add(n, Nat.add(s, v)), r), L.le.sum(n, n, Nat.add(3n, v), Nat.add(s, v), K1.le.refl(n), L.le.sum(3n, s, v, v, h, K1.le.refl(v))), K1.le.add(Nat.add(n, Nat.add(s, v)), r))

def nodes.le(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> Ki.Le(Pl.Def.nodes(Cf.core(k, v)), Pg.Form.size.defs(ds)):
  match ds:
    case Nil{}:
      W.none.term(Ki.Le(Pl.Def.nodes(Cf.core(k, v)), 3n), v, e)
    case Con{Bk.Def{+j, +S, +w, +o}, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), hit => @e2: {Gh.bod(El.Book.get.if(hit, Bk.Def{j, S, w, o}, El.Book.get(rest, k))) == Some{v} : Maybe<Bk.Term>} -> Ki.Le(Pl.Def.nodes(Cf.core(k, v)), Con.size(Pg.Form.size.name(j), Pg.Form.size.term(S), Pg.Form.size.term(w), Pg.Form.size.defs(rest))), +c => e2 => (%K.name.eq(j, k, c) : Ki.Le(Pl.Def.nodes(Cf.core(_, v)), Con.size(Pg.Form.size.name(j), Pg.Form.size.term(S), Pg.Form.size.term(w), Pg.Form.size.defs(rest))); %e2 : Ki.Le(Pl.Def.nodes(Cf.core(j, W.term.or(_, v))), Con.size(Pg.Form.size.name(j), Pg.Form.size.term(S), Pg.Form.size.term(w), Pg.Form.size.defs(rest))); con.less(Pg.Form.size.name(j), Pg.Form.size.term(S), Pg.Form.size.term(w), Pg.Form.size.defs(rest), {\{Bk.Term.Var: _ => {==}; \{Bk.Term.Ref: _ => {==}; \{Bk.Term.Ann: _ => _ => {==}; \{Bk.Term.Let: _ => _ => _ => {==}; \{Bk.Term.Typ: _ => {==}; \{Bk.Term.Min: _ => _ => {==}; \{Bk.Term.All: _ => _ => _ => {==}; \{Bk.Term.Lam: _ => _ => {==}; \{Bk.Term.App: _ => _ => _ => {==}; \{Bk.Term.Sig: _ => _ => _ => {==}; \{Bk.Term.Tup: _ => _ => _ => {==}; \{Bk.Term.Prj: _ => {==}; \{Bk.Term.Enu: _ => {==}; \{Bk.Term.Lab: _ => {==}; \{Bk.Term.Mat: _ => _ => _ => {==}; \{Bk.Term.Efq: {==}; \{Bk.Term.Eql: _ => _ => _ => {==}; \{Bk.Term.Rfl: {==}; \{Bk.Term.Rwt: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}} : @t2: Bk.Term -> Ki.Le(3n, Pg.Form.size.term(t2))}(S))), c => e2 => K1.le.trans(Pl.Def.nodes(Cf.core(k, v)), Pg.Form.size.defs(rest), Con.size(Pg.Form.size.name(j), Pg.Form.size.term(S), Pg.Form.size.term(w), Pg.Form.size.defs(rest)), nodes.le(rest, k, v, e2), L.le.up(5n+Pg.Form.size.ctor(4n, 3n+Nat.add(Pg.Form.size.name(j), Te2.add.term(S, w))), Pg.Form.size.defs(rest))))(e)

# The limit of a program
# ----------------------
#
# The large number stays as the law has it, in all places: a comparison that looks into it
# takes long. low.eq changes the blocks alone.

def low.eq(-a: List<&2, Fl.Block>, -b: List<&2, Fl.Block>, -m: Nat, e: {a == b : List<&2, Fl.Block>}, h: Low(a, m)) -> Low(b, m):
  %e : Low(_, m)
  h

def low.nil(+m: Nat) -> Low(Nil{}, m):
  K1.le.of_zero(m)

def four.le(+a: Nat, +b: Nat, +h: Ki.Le(a, b)) -> Ki.Le(Nat.mul(4n, a), Nat.mul(4n, b)):
  L.le.sum(a, b, Nat.mul(3n, a), Nat.mul(3n, b), h, L.le.sum(a, b, Nat.mul(2n, a), Nat.mul(2n, b), h, L.le.sum(a, b, Nat.mul(1n, a), Nat.mul(1n, b), h, L.le.sum(a, b, 0n, 0n, h, {==}))))

# The parts and the start
# -----------------------

def home.of(q: Maybe<Bk.Term>, +s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m: Nat, l: Ki.Le(U32.to_nat(Dr.Room.limit()), m), +g: {Te.get.of(k, ds) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>},
  b: @+v: Bk.Term -> {q == Some{v} : Maybe<Bk.Term>} -> Ki.Le(Pl.Room.bound(Cf.core(k, v)), m)) -> Low(W.blocks.def(s, k, n, ds), m):
  match q:
    case Some{+v}:
      +t7 = T.Info.at(ds, k, v)
      +t6 = T.infos.at(ds, k, v)
      -t5 = Pl.Def.args(Cf.core(k, v))
      +t3 = Cf.code(ds, k, v)
      +t1 = Bw.Book.found(ds)
      -t4 = Wp.Def.with(t1, Cf.code.of(ds, k, v))
      +t2 = T.code.with(t1, Nv.Sigs.of(ds), Cf.core(k, v))
      %Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), Some{Cf.core(k, v)}, g) : Low(W.Side.blocks(_, s, Bd.Known.of(n, ds)), m)
      {\{Nt.Side.call: call.low(n, T.Infos.at(ds, k, v), t7, t3, m, l, (%Equal.sym(List<&2, Bool>, Dr.Info.ds(t7), t5, T.args.same(ds, k, v, g)) : Low(Fa.Def.call(t6, _, t3), m); (%Equal.sym(Cd.Def, t3, t4, t2) : Low(Fa.Def.call(t6, t5, _), m); plain.low.with(t1, Nt.Side.call{}, Nv.Sigs.of(ds), t6, Cf.core(k, v), m, b(v, {==}))))); \{Nt.Side.value: value.low(n, T.Infos.at(ds, k, v), t7, t3, m, l, (%Equal.sym(List<&2, Bool>, Dr.Info.ds(t7), t5, T.args.same(ds, k, v, g)) : Low(Fa.Def.value(_, t3), m); (%Equal.sym(Cd.Def, t3, t4, t2) : Low(Fa.Def.value(t5, _), m); plain.low.with(t1, Nt.Side.value{}, Nv.Sigs.of(ds), t6, Cf.core(k, v), m, b(v, {==}))))); \{Nt.Side.tree: (%Equal.sym(Cd.Def, t3, t4, t2) : Low(Fa.Def.tree(A.Known.infos(None{}, T.Names.at(k, v), ds), _), m); plain.low.with(t1, Nt.Side.tree{}, Nv.Sigs.of(ds), A.Known.infos(None{}, T.Names.at(k, v), ds), Cf.core(k, v), m, b(v, {==}))); \{}}}} : @s2: Nt.Side -> Low(Bp.Def.blocks(Bd.Known.of(n, ds), s2, Cf.core(k, v)), m)}(s)
    case None{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), q, g) : Low(W.Side.blocks(_, s, Bd.Known.of(n, ds)), m)
      K1.le.of_zero(m)

def parts.low(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> Low(W.blocks.of(hs, n, ds), Te.add.of2(ds)):
  match hs:
    case Nil{}:
      low.eq(hs, W.blocks.of(hs, n, ds), Te.add.of2(ds), {==}, low.nil(Te.add.of2(ds)))
    case Con{Nt.Home.rt{}, +rest}:
      low.eq(W.blocks.of(rest, n, ds), W.blocks.of(hs, n, ds), Te.add.of2(ds), {==}, parts.low(rest, n, ds))
    case Con{Nt.Home.def{+s, +k}, +rest}:
      +t1 = Bd.Known.of(n, ds)
      low.eq(Fs.Parts.blocks(Bp.Part.con(Te.get.of(k, ds), Nt.Home.def{s, k}, s, t1, W.Parts.of(rest, n, ds))), W.blocks.of(hs, n, ds), Te.add.of2(ds), {==},
        By.maybe(Bk.Def, Te.get.of(k, ds), q => @a: Low(W.Side.blocks(q, s, t1), Te.add.of2(ds)) -> Low(Fs.Parts.blocks(Bp.Part.con(q, Nt.Home.def{s, k}, s, t1, W.Parts.of(rest, n, ds))), Te.add.of2(ds)), a => parts.low(rest, n, ds), d => a => low.append(Bp.Def.blocks(t1, s, d), W.blocks.of(rest, n, ds), Te.add.of2(ds), a, parts.low(rest, n, ds)))(low.eq(W.blocks.def(s, k, n, ds), W.Side.blocks(Te.get.of(k, ds), s, t1), Te.add.of2(ds), {==}, {\{Nt.Home.def: s2 => +k2 => home.of(Gh.bod(El.Book.get(ds, k2)), s2, n, ds, k2, Te.add.of2(ds), (%{{==} : {262144 == Dr.Room.limit() : U32}} : Ki.Le(U32.to_nat(_), Te.add.of2(ds)); K1.le.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds)))), Cf.get(ds, k2), +v => e => (%{{==} : {Nat.add(U32.to_nat(4096), Nat.mul(4n, Pl.Def.nodes(Cf.core(k2, v)))) == Pl.Room.bound(Cf.core(k2, v)) : Nat}} : Ki.Le(_, Te.add.of2(ds)); L.le.sum(U32.to_nat(4096), U32.to_nat(262144), Nat.mul(4n, Pl.Def.nodes(Cf.core(k2, v))), Nat.mul(4n, Pg.Form.size.defs(ds)), Fp.u32.le(4096, 262144, {==}), four.le(Pl.Def.nodes(Cf.core(k2, v)), Pg.Form.size.defs(ds), nodes.le(ds, k2, v, e))))); \{Nt.Home.rt: low.eq(Nil{}, W.Home.blocks(Nt.Home.rt{}, n, ds), Te.add.of2(ds), {==}, low.nil(Te.add.of2(ds))); \{}}} : @h2: Nt.Home -> Low(W.Home.blocks(h2, n, ds), Te.add.of2(ds))}(Nt.Home.def{s, k}))))

def start.low(g: Maybe<&2, Nv.Sig>, -ns: Nm.Trie<Fc.Info>, -ds: List<&2, Bk.Def>) -> Low(W.Start.of(g, ns), Te.add.of2(ds)):
  match g:
    case None{}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case Some{Nv.Sig.fun{_}}:
      {==}

# The law
# -------

def low.out(-a: List<&2, Fl.Block>, -b: List<&2, Fl.Block>, -m: Nat, e: {a == b : List<&2, Fl.Block>}, h: Low(a, m)) -> K1.Yes(Nat.is_le(Fs.Blocks.room(b), m)):
  %e : Low(_, m)
  h

# the blocks of the runtime come first
def all.low(+st: List<&2, Fl.Block>, +ps: List<&2, Fl.Block>, +m: Nat, a: Low(Fl.Rt.blocks(), m), b: Low(Fl.Rt.lists(), m), c: Low(st, m), d: Low(ps, m)) ->
  Low(List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), Te.append.of2(st, ps)})), m):
  +t1 = Te.append.of2(st, ps)
  low.append(Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), t1}), m, a,
    low.append(Fl.Rt.lists(), Con{Fl.Rt.thunk(), t1}, m, b, low.con(Fl.Rt.thunk(), t1, m, K1.le.of_zero(m), low.append(st, ps, m, c, d))))

def Bp.prog.room(n, ds, hs, ok):
  +st = W.Start.of(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(ds))
  +ps = Fs.Parts.blocks(W.Parts.of(hs, n, ds))
  low.out(List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, ps)})), Fs.Prog.blocks(Bp.Book.prog(n, ds, hs)), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), {==},
    all.low(st, ps, Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), {==}, {==}, start.low(Nm.Trie.get(Nv.Sig, W.Main(), Nv.Sigs.of(ds)), W.Start.infos(ds), ds), parts.low(hs, n, ds)))
