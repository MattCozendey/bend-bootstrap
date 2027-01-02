# The compile server: a group of defs that nobody touches
# =======================================================
#
# ks are the names of a group of defs that use no others. Each request that keeps them keeps
# the objects of the group in the engine (run.keeps), and a compile makes no object that is
# there. So the list of the sides that it made has none that the program had before (told).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../../../Incremental/impl.bend as Inc
import ../../../Incremental/Engine/impl.bend as En
import ../../../Incremental/Engine/proofs/sets.bend as St
import ../../../Incremental/Engine/proofs/moves.bend as Mv
import ../../../Incremental/Engine/proofs/again.bend as Ag
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/law_compile.bend as Lc
import ../../../Incremental/Engine/proofs/law_steps.bend as Ls
import ../../../Incremental/Engine/proofs/tab_history.bend as Hi
import ../../../Incremental/Engine/proofs/tab_types.bend as Ty
import ../../../Incremental/Engine/proofs/group.bend as Gr
import ../../../Incremental/Engine/proofs/group_move.bend as Gm
import ../../../Incremental/Engine/proofs/group_work.bend as Gw
import ../impl.bend as Sv
import ../share.bend as Sh
import ./share.bend as Ss
import ../spec.bend as Sp
import ./parts.bend as P
import ./client.bend as C
import ./after.bend as A
import ./last.bend as Z
import ./logs.bend as Lg
import ./asked.bend as Q
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The group
# ---------

def have.is(ks: Sp.Names(), +k: List<&2, Word(8n)>) -> {Sp.Names.have(ks, k) == En.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.cong(Bool, Bool, x => Bool.or(Sd.Name.is_eq(j, k), x), Sp.Names.have(rest, k), En.Names.has(rest, k), have.is(rest, k))

def in.of(+ks: Sp.Names(), +k: List<&2, Word(8n)>, h: Yes(Sp.Names.have(ks, k))) -> St.In(ks, k):
  %have.is(ks, k) : Yes(_)
  h

def sub.of(js: Sp.Names(), +ks: Sp.Names(), +h: Yes(Sp.Names.are_in(js, ks))) -> St.Sub(js, ks):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (in.of(ks, j, K.and.l(Sp.Names.have(ks, j), Sp.Names.are_in(rest, ks), h)), sub.of(rest, ks, K.and.r(Sp.Names.have(ks, j), Sp.Names.are_in(rest, ks), h)))

def Defs(ds: Sp.Book()) -> Nm.Trie<Bk.Def>:
  Bd.Defs.of(ds)

def or.not(a: Bool, -b: Bool, h: Yes(Bool.or(Bool.not(a), b)), g: Yes(a)) -> Yes(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(Yes(b), g)

# a def of the group uses names of the group
def apart.at(ds: Sp.Book(), +ks: Sp.Names(), +k: List<&2, Word(8n)>, +a: Yes(Sp.Book.is_apart(ds, ks)), +i: Yes(Sp.Names.have(ks, k))) -> St.Sub(En.Def.names(Nm.Trie.get(Bk.Def, k, Defs(ds))), ks):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      +x = Bool.or(Bool.not(Sp.Names.have(ks, Bd.Def.name(d))), Sp.Names.are_in(Bd.Def.names(d), ks))
      By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), k), b => St.Sub(En.Def.names(Nm.Trie.get(Bk.Def, k, Defs(Con{d, rest}))), ks), +e => (%Np.name.eq(Bd.Def.name(d), k, e) : St.Sub(En.Def.names(Nm.Trie.get(Bk.Def, _, Defs(Con{d, rest}))), ks); %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Defs(Con{d, rest})), Some{Bd.Def.core(d)}, Np.get.same(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, Defs(rest))) : St.Sub(En.Def.names(_), ks); %Equal.sym(Sp.Names(), En.Def.names(Some{Bd.Def.core(d)}), Bd.Def.names(d), {\{Bk.Def: _ => _ => _ => _ => {==}; \{}} : @d2: Bk.Def -> {En.Def.names(Some{Bd.Def.core(d2)}) == Bd.Def.names(d2) : Sp.Names()}}(d)) : St.Sub(_, ks); sub.of(Bd.Def.names(d), ks, or.not(Sp.Names.have(ks, Bd.Def.name(d)), Sp.Names.are_in(Bd.Def.names(d), ks), K.and.l(x, Sp.Book.is_apart(rest, ks), a), (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d), k, Np.name.eq(Bd.Def.name(d), k, e)) : Yes(Sp.Names.have(ks, _)); i)))), +e => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Defs(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Defs(rest)), Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{Bd.Def.core(d)}, Defs(rest), Np.name.sym(Bd.Def.name(d), k, e))) : St.Sub(En.Def.names(_), ks); apart.at(rest, ks, k, K.and.r(x, Sp.Book.is_apart(rest, ks), a), i)))

# FACT: such a group is closed
def closed.of(js: Sp.Names(), +ks: Sp.Names(), +ds: Sp.Book(), +a: Yes(Sp.Book.is_apart(ds, ks)), s: St.Sub(js, ks)) -> Gr.Closed(js, ks, Defs(ds)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (i, r) = s
      (apart.at(ds, ks, j, a, (%Equal.sym(Bool, Sp.Names.have(ks, j), En.Names.has(ks, j), have.is(ks, j)) : Yes(_); i)), closed.of(rest, ks, ds, a, r))

# the engine has the defs of the book
def closed.run(js: Sp.Names(), +ks: Sp.Names(), +h: Op.Ops(), +n: Op.Seed, c: Gr.Closed(js, ks, Defs(Op.book(h)))) -> Gr.Closed(js, ks, En.Engine.defs(Op.run(h, n))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, r) = c
      ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, En.Engine.defs(Op.run(h, n))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(h))), La.the_defs(n, h, Op.book(h), Ls.same.refl(Op.book(h)), j)) : St.Sub(En.Def.names(_), ks); a), closed.run(rest, ks, h, n, r))

# a book that keeps the group
def closed.keeps(js: Sp.Names(), +ks: Sp.Names(), +ds: Sp.Book(), +es: Sp.Book(), c: Gr.Closed(js, ks, Defs(ds)), b: Sp.Book.keeps(js, ds, es)) -> Gr.Closed(js, ks, Defs(es)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, r) = c
      (e, f) = b
      ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Defs(es)), Nm.Trie.get(Bk.Def, j, Defs(ds)), e) : St.Sub(En.Def.names(_), ks); a), closed.keeps(rest, ks, ds, es, r, f))

# a move to such a book
def stay.of(js: Sp.Names(), +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, b: Sp.Book.keeps(js, Op.book(h), Op.book(Con{Op.Op.move{m}, h}))) -> Gm.Stay(js, En.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (e, f) = b
      +g = {Con{Op.Op.move{m}, h} : Op.Ops()}
      (Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Mv.Move.defs(m, Op.run(h, n))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(g))), Nm.Trie.get(Bk.Def, j, En.Engine.defs(Op.run(h, n))), La.the_defs(n, g, Op.book(g), Ls.same.refl(Op.book(g)), j),
        Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Defs(Op.book(g))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(h))), Nm.Trie.get(Bk.Def, j, En.Engine.defs(Op.run(h, n))), e, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, En.Engine.defs(Op.run(h, n))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(h))), La.the_defs(n, h, Op.book(h), Ls.same.refl(Op.book(h)), j)))),
        stay.of(rest, h, n, m, f))

# Requests that keep the group
# ----------------------------

def F(b: Bool) -> Data:
  {b == False{} : Bool}

# a side of the group that the engine has after the operations h
def Side(+h: Op.Ops(), +n: Op.Seed, +ks: Sp.Names(), +s: Nt.Side, +k: List<&2, Word(8n)>) -> Data:
  K.P2(St.In(ks, k), Gw.Present(Op.run(h, n), s, k))

# a book that keeps the group keeps what our solver says
def keeps.found(js: Sp.Names(), +ds: Sp.Book(), +es: Sp.Book(), b: Sp.Book.keeps(js, ds, es)) -> {Sp.Book.found(es) == Sp.Book.found(ds) : Bool}:
  match js:
    case Nil{}:
      b
    case Con{_, +rest}:
      (_, f) = b
      keeps.found(rest, ds, es, f)

def move.keeps(+m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(Op.book(h))), b: Sp.Book.keeps(ks, Op.book(h), Op.book(Con{Op.Op.move{m}, h})), +s: Nt.Side, +k: List<&2, Word(8n)>, p: Side(h, n, ks, s, k)) -> Gw.Present(Mv.Move.run(m, Op.run(h, n)), s, k):
  (+i, q) = p
  +b2 = b
  Gw.present.move(h, n, m, ks, closed.run(ks, ks, h, n, cl), stay.of(ks, h, n, m, b2), (+g = {Con{Op.Op.move{m}, h} : Op.Ops()}; +fh = Bd.Known.found(En.Engine.known(Op.run(h, n))); %Equal.trans(Bool, Ag.Fd(m, Op.run(h, n)), Sp.Book.found(Op.book(g)), fh, Ty.found.fresh(g, n, 0n, Op.book(g), Ls.same.refl(Op.book(g))), Equal.trans(Bool, Sp.Book.found(Op.book(g)), Sp.Book.found(Op.book(h)), fh, keeps.found(ks, Op.book(h), Op.book(Con{Op.Op.move{m}, h}), b2), Equal.sym(Bool, fh, Sp.Book.found(Op.book(h)), Ty.found.fresh(h, n, 0n, Op.book(h), Ls.same.refl(Op.book(h)))))) : {Nt.Bool.is_eq(Ag.Fd(m, Op.run(h, n)), _) == True{} : Bool}; By.bool(Ag.Fd(m, Op.run(h, n)), a2 => {Nt.Bool.is_eq(a2, a2) == True{} : Bool}, {==}, {==})), k, i, s, q)

def side.has(-h: Op.Ops(), -n: Op.Seed, -ks: Sp.Names(), -s: Nt.Side, -k: List<&2, Word(8n)>, p: Side(h, n, ks, s, k)) -> Gw.Present(Op.run(h, n), s, k):
  (_, q) = p
  q

def takes.is(es: List<&2, Bk.Def>) -> {Sp.Book.takes(es) == Sv.Defs.upserts(es) : List<&2, Inc.DefDelta>}:
  match es:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.cong(List<&2, Inc.DefDelta>, List<&2, Inc.DefDelta>, x => Con{Inc.DefDelta.upsert{d}, x}, Sp.Book.takes(rest), Sv.Defs.upserts(rest), takes.is(rest))

# the engine after a compile
def compile.engine(+h: Op.Ops(), +n: Op.Seed, +rev: U32, +ps: P.Patches(), +sv: Sv.Server) -> {Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), sv) == Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))) : En.Engine}:
  Equal.trans(En.Engine, Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), sv), Lg.Compiled.engine(En.Engine.compile(Op.run(h, n))), Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))),
    Q.compiled.engine(En.Engine.compile(Op.run(h, n)), ps, rev, sv), {\{En.Compiled: _ => _ => _ => {==}; \{}} : @c2: En.Compiled -> {Lg.Compiled.engine(c2) == Gw.Compiled.engine(c2) : En.Engine}}(En.Engine.compile(Op.run(h, n))))

# FACT: any command that keeps the group keeps its sides
def step.keeps(k: Sv.Cmd, +rev: U32, +ps: P.Patches(), +h: Op.Ops(), +n: Op.Seed, +us: Tn.Turns(), +kept: La.Kept(n, h, us), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(Op.book(h))), no: F(Sp.Cmd.is_halt(k)), b: Sp.Book.keeps(ks, Op.book(h), Sp.Cmd.book(k, Op.book(h))), +s: Nt.Side, +j: List<&2, Word(8n)>, p: Side(h, n, ks, s, j)) ->
  Gw.Present(Q.Turn.engine(Sv.Server.step(Sv.Server{Op.run(h, n), rev, ps}, k), Sv.Server{Op.run(h, n), rev, ps}), s, j):
  match k:
    case Sv.Cmd.load{+q}:
      {\{Some: +es => e2 => move.keeps(Mv.Move.load{es}, h, n, ks, cl, e2, s, j, p); \{None: e2 => side.has(h, n, ks, s, j, p); \{}}} : @b2: Maybe<Sp.Book()> -> @e2: Sp.Book.keeps(ks, Op.book(h), Sp.Book.loaded(b2, Op.book(h))) -> Gw.Present(Q.Turn.engine(Sv.Server.load(b2, Op.run(h, n), rev, ps), Sv.Server{Op.run(h, n), rev, ps}), s, j)}(Sh.Read.share(Bk.Book.read(q)), (%Equal.sym(Maybe<List<&2, Bk.Def>>, Sh.Read.share(Bk.Book.read(q)), Bk.Book.read(q), Ss.share.same(Bk.Book.read(q))) : Sp.Book.keeps(ks, Op.book(h), Sp.Book.loaded(_, Op.book(h))); b))
    case Sv.Cmd.upsert{+q}:
      {\{Some: +es2 => e3 => move.keeps(Mv.Move.edit{Sv.Defs.upserts(es2)}, h, n, ks, cl, (%takes.is(es2) : Sp.Book.keeps(ks, Op.book(h), Inc.Book.apply_deltas(Op.book(h), _)); e3), s, j, p); \{None: e3 => side.has(h, n, ks, s, j, p); \{}}} : @b3: Maybe<Sp.Book()> -> @e3: Sp.Book.keeps(ks, Op.book(h), Sp.Book.upserted(b3, Op.book(h))) -> Gw.Present(Q.Turn.engine(Sv.Server.upsert(b3, Op.run(h, n), rev, ps), Sv.Server{Op.run(h, n), rev, ps}), s, j)}(Sh.Read.share(Bk.Book.read(q)), (%Equal.sym(Maybe<List<&2, Bk.Def>>, Sh.Read.share(Bk.Book.read(q)), Bk.Book.read(q), Ss.share.same(Bk.Book.read(q))) : Sp.Book.keeps(ks, Op.book(h), Sp.Book.upserted(_, Op.book(h))); b))
    case Sv.Cmd.remove{+k0}:
      move.keeps(Mv.Move.edit{[Inc.DefDelta.remove{k0}]}, h, n, ks, cl, b, s, j, p)
    case Sv.Cmd.compile{}:
      %Equal.sym(En.Engine, Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), Sv.Server{Op.run(h, n), rev, ps}), Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))), compile.engine(h, n, rev, ps, Sv.Server{Op.run(h, n), rev, ps})) : Gw.Present(_, s, j)
      {\{Tuple: +as => \{Tuple: +la => \{Tuple: +pl => \{Tuple: e => _ => (%Equal.sym(En.Engine, Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))), Gw.Ended(Op.run(Op.asks(as, h), n), la, pl), e) : Gw.Present(_, s, j); Gw.present.ended(Op.run(Op.asks(as, h), n), la, pl, s, j, Gw.present.asks(as, h, n, s, j, side.has(h, n, ks, s, j, p)))); \{}}; \{}}; \{}}; \{}} : @a2: Gw.After(Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))), n, h, Op.book(h)) -> Gw.Present(Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))), s, j)}(Gw.compile.after(n, h, Op.book(h), us, Ls.same.refl(Op.book(h)), kept))
    case Sv.Cmd.next{}:
      %Equal.sym(En.Engine, Q.Turn.engine(Sv.Server.cut(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(h, n), rev), Sv.Server{Op.run(h, n), rev, ps}), Op.run(h, n), Q.cut.engine(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(h, n), rev, Sv.Server{Op.run(h, n), rev, ps})) : Gw.Present(_, s, j)
      side.has(h, n, ks, s, j, p)
    case Sv.Cmd.log{_, _}:
      side.has(h, n, ks, s, j, p)
    case Sv.Cmd.work{}:
      side.has(h, n, ks, s, j, p)
    case Sv.Cmd.halt{}:
      K.ft(Gw.Present(Op.run(h, n), s, j), no)
    case Sv.Cmd.bad{}:
      side.has(h, n, ks, s, j, p)

# FACT: any requests that keep the group keep its sides
def run.keeps(qs: A.List.of(), +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), b: Sp.Requests.keep(qs, ks, ds), +s: Nt.Side, +j: List<&2, Word(8n)>, +i: St.In(ks, j), p: Gw.Present(Q.Server.engine(sv), s, j)) ->
  Gw.Present(Q.Server.engine(Z.Run(qs, sv)), s, j):
  match qs:
    case Nil{}:
      p
    case Con{+q, +rest}:
      (+no, x) = b
      (+here, more) = x
      +c = Sv.Cmd.read(q)
      run.keeps(rest, Z.Turn.server(Sv.Server.step(sv, c), sv), n, Sp.Cmd.book(c, ds), room, Q.server.goes(sv, c, n, ds, room, g, no), ks, closed.keeps(ks, ks, ds, Sp.Cmd.book(c, ds), cl, here), more, s, j, i, {\{Sv.Server: +st => +rev => +ps => \{Tuple: +h => \{Tuple: +us => \{Tuple: +e => \{Tuple: +kept => eb0 => p2 => (+eb = {eb0 : {Op.book(h) == ds : Sp.Book()}}; %Equal.sym(En.Engine, st, Op.run(h, n), e) : Gw.Present(Q.Turn.engine(Sv.Server.step(Sv.Server{_, rev, ps}, c), Sv.Server{_, rev, ps}), s, j); +q2 = Equal.sym(Sp.Book(), Op.book(h), ds, eb); step.keeps(c, rev, ps, h, n, us, kept, ks, (%q2 : Gr.Closed(ks, ks, Defs(_)); cl), no, (%q2 : Sp.Book.keeps(ks, _, Sp.Cmd.book(c, _)); here), s, j, (i, (%e : Gw.Present(_, s, j); p2)))); \{}}; \{}}; \{}}; \{}}; \{}} : @sv2: Sv.Server -> @g2: Q.Goes(Q.Server.engine(sv2), n, ds) -> @p2: Gw.Present(Q.Server.engine(sv2), s, j) -> Gw.Present(Q.Turn.engine(Sv.Server.step(sv2, c), sv2), s, j)}(sv, g, p))

# What a compile makes
# --------------------

# whether the program that kn says of the book ds has the side s of a def k of the group
def Had(+ks: Sp.Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>) -> Bool:
  Bool.and(Sp.Names.have(ks, k), Sp.Program.has(Nt.Home.def{s, k}, rt, kn, ds))

# none of the homes hs is one
def New(hs: List<&2, Nt.Home>, +ks: Sp.Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book()) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{Nt.Home.def{+s, +k}, rest}:
      K.P2(F(Had(ks, rt, kn, ds, s, k)), New(rest, ks, rt, kn, ds))
    case Con{Nt.Home.rt{}, rest}:
      New(rest, ks, rt, kn, ds)

def asks.new(as: List<&2, Nt.Home>, +qs: A.List.of(), +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +kp: Sp.Requests.keep(qs, ks, ds), +had: La.Had(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), Q.Server.engine(sv)),
  +h: Op.Ops(), +e2: {Q.Server.engine(Z.Run(qs, sv)) == Op.run(h, n) : En.Engine}, idle: {Gw.Now(Op.run(h, n)) == Nil{} : List<&2, Nt.Home>}) -> New(Gw.Now(Op.run(Op.asks(as, h), n)), ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds):
  match as:
    case Nil{}:
      %Equal.sym(List<&2, Nt.Home>, Gw.Now(Op.run(h, n)), as, idle) : New(_, ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds)
      Unit{}
    case Con{Nt.Home.rt{}, +rest}:
      asks.new(rest, qs, sv, n, ds, room, g, ks, cl, kp, had, h, e2, idle)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      +st = Op.run(Op.asks(rest, h), n)
      +rt = Op.Seed.runtime(n)
      +ih = {asks.new(rest, qs, sv, n, ds, room, g, ks, cl, kp, had, h, e2, idle) : New(Gw.Now(st), ks, rt, Op.Fresh(Op.Seed.fuel(n), ds), ds)}
      Hi.made.case(x => New(Gw.Now(x), ks, rt, Op.Fresh(Op.Seed.fuel(n), ds), ds), s, k, st, ih,
        +o => f => +z => (%Equal.sym(List<&2, Nt.Home>, Gw.Now(En.Engine.keep(o, s, k, st)), Con{Nt.Home.def{s, k}, Gw.Now(st)}, Gw.now.keep(o, s, k, st)) : New(_, ks, rt, Op.Fresh(Op.Seed.fuel(n), ds), ds);
          (By.bool(Had(ks, rt, Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k), b => @e: {Had(ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k) == b : Bool} -> F(b), +e => Gw.absent(F(True{}), Op.run(Op.asks(rest, h), n), s, k, z, Gw.present.asks(rest, h, n, s, k, (%e2 : Gw.Present(_, s, k); (+h2 = {Nt.Home.def{s, k} : Nt.Home}; run.keeps(qs, sv, n, ds, room, g, ks, cl, kp, s, k, in.of(ks, k, K.and.l(Sp.Names.have(ks, k), Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds), e)), Lg.has.object(n, Op.Seed.fuel(n), ds, h2, Gw.Present(Q.Server.engine(sv), s, k), K.and.r(Sp.Names.have(ks, k), Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds), e), +o2 => x2 => (o2, Gw.had.at(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), h2, o2, x2, Q.Server.engine(sv), had)))))))), e => {==})({==}), ih)))

# Between compiles
# ----------------

# the engine has made nothing since the last compile ended
def Idle(+st: En.Engine) -> Data:
  {Gw.Now(st) == Nil{} : List<&2, Nt.Home>}

def move.idle(+m: Mv.Move, +st: En.Engine, z: Idle(st)) -> Idle(Mv.Move.run(m, st)):
  Equal.trans(List<&2, Nt.Home>, Gw.Now(Mv.Move.run(m, st)), Gw.Now(st), Nil{}, Gw.now.move(m, st), z)

def after.idle(+st1: En.Engine, +h: Op.Ops(), +n: Op.Seed, +ds: Sp.Book(), a: Gw.After(st1, n, h, ds)) -> Idle(st1):
  (+as, x) = a
  (+la, y) = x
  (+pl, z) = y
  (e, _) = z
  %Equal.sym(En.Engine, st1, Gw.Ended(Op.run(Op.asks(as, h), n), la, pl), e) : Idle(_)
  Gw.now.ended(Op.run(Op.asks(as, h), n), la, pl)

def server.idle(sv: Sv.Server, +k: Sv.Cmd, +n: Op.Seed, +ds: Sp.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds), no: F(Sp.Cmd.is_halt(k)), z: Idle(Q.Server.engine(sv))) -> Idle(Q.Turn.engine(Sv.Server.step(sv, k), sv)):
  match sv:
    case Sv.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (+e, w) = y
      (+kept, _) = w
      %Equal.sym(En.Engine, st, Op.run(h, n), e) : Idle(Q.Turn.engine(Sv.Server.step(Sv.Server{_, rev, ps}, k), Sv.Server{_, rev, ps}))
      {\{Sv.Cmd.load: +q => no2 => {\{Some: +es => move.idle(Mv.Move.load{es}, Op.run(h, n), (%e : Idle(_); z)); \{None: (%e : Idle(_); z); \{}}} : @b2: Maybe<Sp.Book()> -> Idle(Q.Turn.engine(Sv.Server.load(b2, Op.run(h, n), rev, ps), Sv.Server{Op.run(h, n), rev, ps}))}(Sh.Read.share(Bk.Book.read(q))); \{Sv.Cmd.upsert: +q => no2 => {\{Some: +es2 => move.idle(Mv.Move.edit{Sv.Defs.upserts(es2)}, Op.run(h, n), (%e : Idle(_); z)); \{None: (%e : Idle(_); z); \{}}} : @b3: Maybe<Sp.Book()> -> Idle(Q.Turn.engine(Sv.Server.upsert(b3, Op.run(h, n), rev, ps), Sv.Server{Op.run(h, n), rev, ps}))}(Sh.Read.share(Bk.Book.read(q))); \{Sv.Cmd.remove: +k0 => no2 => move.idle(Mv.Move.edit{[Inc.DefDelta.remove{k0}]}, Op.run(h, n), (%e : Idle(_); z)); \{Sv.Cmd.compile: no2 => (%Equal.sym(En.Engine, Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), Sv.Server{Op.run(h, n), rev, ps}), Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))), compile.engine(h, n, rev, ps, Sv.Server{Op.run(h, n), rev, ps})) : Idle(_); after.idle(Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))), h, n, Op.book(h), Gw.compile.after(n, h, Op.book(h), us, Ls.same.refl(Op.book(h)), kept))); \{Sv.Cmd.next: no2 => (%Equal.sym(En.Engine, Q.Turn.engine(Sv.Server.cut(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(h, n), rev), Sv.Server{Op.run(h, n), rev, ps}), Op.run(h, n), Q.cut.engine(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(h, n), rev, Sv.Server{Op.run(h, n), rev, ps})) : Idle(_); (%e : Idle(_); z)); \{Sv.Cmd.log: _ => _ => no2 => (%e : Idle(_); z); \{Sv.Cmd.work: no2 => (%e : Idle(_); z); \{Sv.Cmd.halt: no2 => K.ft(Idle(Op.run(h, n)), no2); \{Sv.Cmd.bad: no2 => (%e : Idle(_); z); \{}}}}}}}}}} : @k2: Sv.Cmd -> @no2: F(Sp.Cmd.is_halt(k2)) -> Idle(Q.Turn.engine(Sv.Server.step(Sv.Server{Op.run(h, n), rev, ps}, k2), Sv.Server{Op.run(h, n), rev, ps}))}(k, no)

def run.idle(qs: A.List.of(), +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +on: F(Sp.Requests.have_halt(qs)), z: Idle(Q.Server.engine(sv))) -> Idle(Q.Server.engine(Z.Run(qs, sv))):
  match qs:
    case Nil{}:
      z
    case Con{+q, +rest}:
      +c = Sv.Cmd.read(q)
      +no = {A.or.no.l(Sp.Cmd.is_halt(c), Sp.Requests.have_halt(rest), on) : F(Sp.Cmd.is_halt(c))}
      run.idle(rest, Z.Turn.server(Sv.Server.step(sv, c), sv), n, Sp.Cmd.book(c, ds), room, Q.server.goes(sv, c, n, ds, room, g, no), A.or.no.r(Sp.Cmd.is_halt(c), Sp.Requests.have_halt(rest), on), server.idle(sv, c, n, ds, g, no, z))

def keep.on(qs: A.List.of(), +ks: Sp.Names(), +ds: Sp.Book(), b: Sp.Requests.keep(qs, ks, ds)) -> F(Sp.Requests.have_halt(qs)):
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      (no, x) = b
      (_, more) = x
      Q.or.no(Sp.Cmd.is_halt(Sv.Cmd.read(q)), Sp.Requests.have_halt(rest), no, keep.on(rest, ks, Sp.Cmd.book(Sv.Cmd.read(q), ds), more))

def is.new(hs: List<&2, Nt.Home>, +es: Nm.Trie<En.Entry>, +r: List<&2, Sv.Made>, +ks: Sp.Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book(), q: New(hs, ks, rt, kn, ds), +w: Yes(Sp.Work.is_new(r, ks, rt, kn, ds))) -> Yes(Sp.Work.is_new(Sv.Homes.made(hs, es, r), ks, rt, kn, ds)):
  match hs:
    case Nil{}:
      w
    case Con{Nt.Home.rt{}, +rest}:
      is.new(rest, es, r, ks, rt, kn, ds, q, w)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (a, more) = q
      +o = En.Entry.out(Nm.Trie.get(En.Entry, k, es), s)
      is.new(rest, es, Con{Sv.Made.of(s, k, o), r}, ks, rt, kn, ds, more,
        (%Equal.sym(Bool, Sp.Work.is_new(Con{Sv.Made.of(s, k, o), r}, ks, rt, kn, ds), Bool.and(Bool.not(Had(ks, rt, kn, ds, s, k)), Sp.Work.is_new(r, ks, rt, kn, ds)), {\{Some: \{Bui.Out: \{Ob.Obj: _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}; \{None: {==}; \{}}} : @o2: Maybe<&2, Bui.Out> -> {Sp.Work.is_new(Con{Sv.Made.of(s, k, o2), r}, ks, rt, kn, ds) == Bool.and(Bool.not(Had(ks, rt, kn, ds, s, k)), Sp.Work.is_new(r, ks, rt, kn, ds)) : Bool}}(o)) : Yes(_);
         %Equal.sym(Bool, Had(ks, rt, kn, ds, s, k), False{}, a) : Yes(Bool.and(Bool.not(_), Sp.Work.is_new(r, ks, rt, kn, ds))); w))

# Two compiles
# ------------

def Compiled(+sv: Sv.Server) -> Sv.Server:
  Z.Turn.server(Sv.Server.step(sv, Sv.Cmd.compile{}), sv)

# the engine of a server after a compile of the book ds
def After(+sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book()) -> Data:
  Sigma<&2, &2, Op.Ops(), h => K.P2({Q.Server.engine(sv) == Op.run(h, n) : En.Engine}, Gw.After(Q.Server.engine(Compiled(sv)), n, h, ds))>

def compiled.after(sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds)) -> After(sv, n, ds):
  match sv:
    case Sv.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (+e, w) = y
      (+kept, eb) = w
      (h, (e, (%eb : Gw.After(Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(st), ps, rev), sv), n, h, _);
        %Equal.sym(En.Engine, st, Op.run(h, n), e) : Gw.After(Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(_), ps, rev), Sv.Server{_, rev, ps}), n, h, Op.book(h));
        %Equal.sym(En.Engine, Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), Sv.Server{Op.run(h, n), rev, ps}), Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))), compile.engine(h, n, rev, ps, Sv.Server{Op.run(h, n), rev, ps})) : Gw.After(_, n, h, Op.book(h));
        Gw.compile.after(n, h, Op.book(h), us, Ls.same.refl(Op.book(h)), kept))))

# the requests before the last one
def First(before: A.List.of(), edits: A.List.of()) -> A.List.of():
  List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])})

# what the law says of the reply l
def Told(+l: Sp.Bytes(), +n: Op.Seed, +ks: Sp.Names(), +b: Sp.Book()) -> Data:
  Sigma<&2, &2, List<&2, Sv.Made>, ms => Sigma<&2, &2, {l == Sv.Reply.put(Sv.Reply.made{ms}) : Sp.Bytes()}, _ => {Sp.Work.is_new(ms, ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), b), b) == True{} : Bool}>>

# FACT: any requests but a halt, then C, then requests that keep the group, then C and W
def told(+before: A.List.of(), +edits: A.List.of(), +t: Nat, +sv: Sv.Server, +n: Op.Seed, +room: Lc.Room(n), +on: F(Sp.Requests.have_halt(before)), +ks: Sp.Names(), +ap: Yes(Sp.Book.is_apart(Sp.Requests.book(before, Nil{}), ks)), +kp: Sp.Requests.keep(edits, ks, Sp.Requests.book(before, Nil{})),
  +g0: Q.Goes(Q.Server.engine(sv), n, Nil{}), +z0: Idle(Q.Server.engine(sv))) ->
  Told(Sp.Replies.last(A.Answers(Sp.Requests.again(before, edits), Nat.add(Z.Len(Sp.Requests.again(before, edits)), t), sv)), n, ks, Sp.Requests.book(before, Nil{})):
  +b = Sp.Requests.book(before, Nil{})
  +sb = Z.Run(before, sv)
  +gb = {Q.run.goes(before, sv, n, Nil{}, room, g0, on) : Q.Goes(Q.Server.engine(sb), n, b)}
  +s1 = Compiled(sb)
  +g1 = {Q.server.goes(sb, Sv.Cmd.compile{}, n, b, room, gb, {==}) : Q.Goes(Q.Server.engine(s1), n, b)}
  +zb = {run.idle(before, sv, n, Nil{}, room, g0, on, z0) : Idle(Q.Server.engine(sb))}
  +z1 = {server.idle(sb, Sv.Cmd.compile{}, n, b, gb, {==}, zb) : Idle(Q.Server.engine(s1))}
  +ne = {keep.on(edits, ks, b, kp) : F(Sp.Requests.have_halt(edits))}
  +s2 = Z.Run(edits, s1)
  +g2 = {Q.run.goes(edits, s1, n, b, room, g1, ne) : Q.Goes(Q.Server.engine(s2), n, Sp.Requests.book(edits, b))}
  +z2 = {run.idle(edits, s1, n, b, room, g1, ne, z1) : Idle(Q.Server.engine(s2))}
  +s3 = Compiled(s2)
  +ms = Sv.Engine.made(Q.Server.engine(s3))
  +xs = First(before, edits)
  +lw = {{\{Tuple: +h2 => \{Tuple: +e2 => \{Tuple: +as2 => \{Tuple: +la2 => \{Tuple: +pl2 => \{Tuple: e3 => _ => (%Equal.sym(En.Engine, Q.Server.engine(Compiled(Z.Run(edits, s1))), Gw.Ended(Op.run(Op.asks(as2, h2), n), la2, pl2), e3) : New(Gw.Was(_), ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), b), b); %Equal.sym(List<&2, Nt.Home>, Gw.Was(Gw.Ended(Op.run(Op.asks(as2, h2), n), la2, pl2)), Gw.Now(Op.run(Op.asks(as2, h2), n)), Gw.was.ended(Op.run(Op.asks(as2, h2), n), la2, pl2)) : New(_, ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), b), b); asks.new(as2, edits, s1, n, b, room, g1, ks, closed.of(ks, ks, b, ap, St.sub.refl(ks)), kp, {\{Tuple: +h => \{Tuple: _ => \{Tuple: +as => \{Tuple: +la => \{Tuple: +pl => \{Tuple: e => d => (%Equal.sym(En.Engine, Q.Server.engine(Compiled(sb)), Gw.Ended(Op.run(Op.asks(as, h), n), la, pl), e) : La.Had(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), b), _); Gw.had.ended(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), b), Op.run(Op.asks(as, h), n), la, pl, d)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @a2: After(sb, n, b) -> La.Had(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), b), Q.Server.engine(Compiled(sb)))}(compiled.after(sb, n, b, gb)), h2, e2, (%e2 : Idle(_); z2))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @a3: After(Z.Run(edits, s1), n, Sp.Requests.book(edits, b)) -> New(Gw.Was(Q.Server.engine(Compiled(Z.Run(edits, s1)))), ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), b), b)}(compiled.after(s2, n, Sp.Requests.book(edits, b), g2)) : New(Gw.Was(Q.Server.engine(s3)), ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), b), b)}
  %Equal.trans(A.List.of(), List.append(&2, Sp.Bytes(), First(before, edits), [Sp.Work()]), List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()]), [Sp.Work()])}), Sp.Requests.again(before, edits), K.app.assoc(Sp.Bytes(), before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, [Sp.Work()]), Equal.cong(A.List.of(), A.List.of(), x => List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), x}), List.append(&2, Sp.Bytes(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()]), [Sp.Work()]), List.append(&2, Sp.Bytes(), edits, [Sp.Compile(), Sp.Work()]), K.app.assoc(Sp.Bytes(), edits, [Sp.Compile()], [Sp.Work()]))) : Told(Sp.Replies.last(A.Answers(_, Nat.add(Z.Len(_), t), sv)), n, ks, b)
  %Equal.sym(Sp.Bytes(), Sp.Replies.last(A.Answers(List.append(&2, Sp.Bytes(), xs, [Sp.Work()]), Nat.add(Z.Len(List.append(&2, Sp.Bytes(), xs, [Sp.Work()])), t), sv)), C.Turn.bytes(Sv.Server.step(Z.Run(xs, sv), Sv.Cmd.read(Sp.Work()))),
      Q.last.reply(xs, Sp.Work(), t, sv, Q.app.on(before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, on, Q.app.on(edits, [Sp.Compile()], ne, {==})))) : Told(_, n, ks, b)
  %Equal.sym(Sv.Server, Z.Run(xs, sv), s3, (%Equal.sym(Sv.Server, Z.Run(First(before, edits), sv), Z.Run(Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, Z.Run(before, sv)), Q.run.app(before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, sv)) : {_ == Compiled(Z.Run(edits, Compiled(Z.Run(before, sv)))) : Sv.Server}; Q.run.app(edits, [Sp.Compile()], Compiled(Z.Run(before, sv))))) : Told(C.Turn.bytes(Sv.Server.step(_, Sv.Cmd.read(Sp.Work()))), n, ks, b)
  %Equal.sym(Sv.Cmd, Sv.Cmd.read(Sp.Work()), Sv.Cmd.work{}, {==}) : Told(C.Turn.bytes(Sv.Server.step(s3, _)), n, ks, b)
  %{\{Sv.Server: _ => _ => _ => {==}; \{}} : @sv2: Sv.Server -> {Sv.Reply.put(Sv.Reply.made{Sv.Engine.made(Q.Server.engine(sv2))}) == C.Turn.bytes(Sv.Server.step(sv2, Sv.Cmd.work{})) : Sp.Bytes()}}(s3) : Told(_, n, ks, b)
  (ms, ({==}, is.new(Gw.Was(Q.Server.engine(s3)), En.Engine.entries(Q.Server.engine(s3)), Nil{}, ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), b), b, lw, {==})))
