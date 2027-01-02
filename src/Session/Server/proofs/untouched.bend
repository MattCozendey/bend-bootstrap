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
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Incremental/Engine/proofs/terms.bend as Te

# The group
# ---------

def have.is(ks: Sp.Names(), +k: List<&2, Word(8n)>) -> {Sp.Names.have(ks, k) == Sd.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.cong(Bool, Bool, x => Bool.or(Sd.Name.is_eq(j, k), x), Sp.Names.have(rest, k), Sd.Names.has(rest, k), have.is(rest, k))
def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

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

def core.names(d: Bk.Def) -> {En.Def.names(Some{Bd.Def.core(d)}) == Bd.Def.names(d) : Sp.Names()}:
  match d:
    case Bk.Def{_, _, _, _}:
      {==}

def apart.if(b: Bool, +d: Bk.Def, +rest: Sp.Book(), +ks: Sp.Names(), +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool}, h: Yes(Bool.or(Bool.not(Sp.Names.have(ks, Bd.Def.name(d))), Sp.Names.are_in(Bd.Def.names(d), ks))), i: Yes(Sp.Names.have(ks, k)), more: St.Sub(En.Def.names(Nm.Trie.get(Bk.Def, k, Defs(rest))), ks)) ->
  St.Sub(En.Def.names(Nm.Trie.get(Bk.Def, k, Defs(Con{d, rest}))), ks):
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : St.Sub(En.Def.names(Nm.Trie.get(Bk.Def, _, Defs(Con{d, rest}))), ks)
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Defs(Con{d, rest})), Some{Bd.Def.core(d)}, Np.get.same(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, Defs(rest))) : St.Sub(En.Def.names(_), ks)
      %Equal.sym(Sp.Names(), En.Def.names(Some{Bd.Def.core(d)}), Bd.Def.names(d), core.names(d)) : St.Sub(_, ks)
      sub.of(Bd.Def.names(d), ks, or.not(Sp.Names.have(ks, Bd.Def.name(d)), Sp.Names.are_in(Bd.Def.names(d), ks), h, (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d), k, Np.name.eq(Bd.Def.name(d), k, e)) : Yes(Sp.Names.have(ks, _)); i)))
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Defs(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Defs(rest)), Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{Bd.Def.core(d)}, Defs(rest), Np.name.sym(Bd.Def.name(d), k, e))) : St.Sub(En.Def.names(_), ks)
      more

# a def of the group uses names of the group
def apart.at(ds: Sp.Book(), +ks: Sp.Names(), +k: List<&2, Word(8n)>, +a: Yes(Sp.Book.is_apart(ds, ks)), +i: Yes(Sp.Names.have(ks, k))) -> St.Sub(En.Def.names(Nm.Trie.get(Bk.Def, k, Defs(ds))), ks):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      +x = Bool.or(Bool.not(Sp.Names.have(ks, Bd.Def.name(d))), Sp.Names.are_in(Bd.Def.names(d), ks))
      apart.if(Sd.Name.is_eq(Bd.Def.name(d), k), d, rest, ks, k, {==}, K.and.l(x, Sp.Book.is_apart(rest, ks), a), i, apart.at(rest, ks, k, K.and.r(x, Sp.Book.is_apart(rest, ks), a), i))

def have.of(+ks: Sp.Names(), +k: List<&2, Word(8n)>, h: St.In(ks, k)) -> Yes(Sp.Names.have(ks, k)):
  %Equal.sym(Bool, Sp.Names.have(ks, k), Sd.Names.has(ks, k), have.is(ks, k)) : Yes(_)
  h

# FACT: such a group is closed
def closed.of(js: Sp.Names(), +ks: Sp.Names(), +ds: Sp.Book(), +a: Yes(Sp.Book.is_apart(ds, ks)), s: St.Sub(js, ks)) -> Gr.Closed(js, ks, Defs(ds)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (i, r) = s
      (apart.at(ds, ks, j, a, have.of(ks, j, i)), closed.of(rest, ks, ds, a, r))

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

def is_eq.refl(a: Bool) -> {Sd.Bool.is_eq(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def is_eq.of(+a: Bool, -b: Bool, e: {a == b : Bool}) -> {Sd.Bool.is_eq(a, b) == True{} : Bool}:
  %e : {Sd.Bool.is_eq(a, _) == True{} : Bool}
  is_eq.refl(a)

# so the engine's move keeps it too
def same.of(+m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, f: {Sp.Book.found(Op.book(Con{Op.Op.move{m}, h})) == Sp.Book.found(Op.book(h)) : Bool}) -> {Ag.Same(m, Op.run(h, n)) == True{} : Bool}:
  +g = {Con{Op.Op.move{m}, h} : Op.Ops()}
  +fh = Bd.Known.found(En.Engine.known(Op.run(h, n)))
  is_eq.of(Ag.Fd(m, Op.run(h, n)), fh,
    Equal.trans(Bool, Ag.Fd(m, Op.run(h, n)), Sp.Book.found(Op.book(g)), fh, Ty.found.fresh(g, n, 0n, Op.book(g), Ls.same.refl(Op.book(g))),
      Equal.trans(Bool, Sp.Book.found(Op.book(g)), Sp.Book.found(Op.book(h)), fh, f, Equal.sym(Bool, fh, Sp.Book.found(Op.book(h)), Ty.found.fresh(h, n, 0n, Op.book(h), Ls.same.refl(Op.book(h)))))))

def move.keeps(+m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(Op.book(h))), b: Sp.Book.keeps(ks, Op.book(h), Op.book(Con{Op.Op.move{m}, h})), +s: Nt.Side, +k: List<&2, Word(8n)>, p: Side(h, n, ks, s, k)) -> Gw.Present(Mv.Move.run(m, Op.run(h, n)), s, k):
  (+i, q) = p
  +b2 = b
  Gw.present.move(h, n, m, ks, closed.run(ks, ks, h, n, cl), stay.of(ks, h, n, m, b2), same.of(m, h, n, keeps.found(ks, Op.book(h), Op.book(Con{Op.Op.move{m}, h}), b2)), k, i, s, q)

def side.has(-h: Op.Ops(), -n: Op.Seed, -ks: Sp.Names(), -s: Nt.Side, -k: List<&2, Word(8n)>, p: Side(h, n, ks, s, k)) -> Gw.Present(Op.run(h, n), s, k):
  (_, q) = p
  q

def takes.is(es: List<&2, Bk.Def>) -> {Sp.Book.takes(es) == Sv.Defs.upserts(es) : List<&2, Inc.DefDelta>}:
  match es:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.cong(List<&2, Inc.DefDelta>, List<&2, Inc.DefDelta>, x => Con{Inc.DefDelta.upsert{d}, x}, Sp.Book.takes(rest), Sv.Defs.upserts(rest), takes.is(rest))

def engines.same(c: En.Compiled) -> {Lg.Compiled.engine(c) == Gw.Compiled.engine(c) : En.Engine}:
  match c:
    case En.Compiled{_, _, _}:
      {==}

# the engine after a compile
def compile.engine(+h: Op.Ops(), +n: Op.Seed, +rev: U32, +ps: P.Patches(), +sv: Sv.Server) -> {Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), sv) == Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))) : En.Engine}:
  Equal.trans(En.Engine, Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), sv), Lg.Compiled.engine(En.Engine.compile(Op.run(h, n))), Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))),
    Q.compiled.engine(En.Engine.compile(Op.run(h, n)), ps, rev, sv), engines.same(En.Engine.compile(Op.run(h, n))))

def after.keeps(+st1: En.Engine, +h: Op.Ops(), +n: Op.Seed, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, a: Gw.After(st1, n, h, ds), p: Gw.Present(Op.run(h, n), s, k)) -> Gw.Present(st1, s, k):
  (+as, x) = a
  (+la, y) = x
  (+pl, z) = y
  (e, _) = z
  %Equal.sym(En.Engine, st1, Gw.Ended(Op.run(Op.asks(as, h), n), la, pl), e) : Gw.Present(_, s, k)
  Gw.present.ended(Op.run(Op.asks(as, h), n), la, pl, s, k, Gw.present.asks(as, h, n, s, k, p))

def upsert.keeps(b: Maybe<Sp.Book()>, +rev: U32, +ps: P.Patches(), +sv: Sv.Server, +h: Op.Ops(), +n: Op.Seed, +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(Op.book(h))), e: Sp.Book.keeps(ks, Op.book(h), Sp.Book.upserted(b, Op.book(h))), +s: Nt.Side, +k: List<&2, Word(8n)>, p: Side(h, n, ks, s, k)) ->
  Gw.Present(Q.Turn.engine(Sv.Server.upsert(b, Op.run(h, n), rev, ps), sv), s, k):
  match b:
    case Some{+es}:
      move.keeps(Mv.Move.edit{Sv.Defs.upserts(es)}, h, n, ks, cl, (%takes.is(es) : Sp.Book.keeps(ks, Op.book(h), Inc.Book.apply_deltas(Op.book(h), _)); e), s, k, p)
    case None{}:
      side.has(h, n, ks, s, k, p)

def load.keeps(b: Maybe<Sp.Book()>, +rev: U32, +ps: P.Patches(), +sv: Sv.Server, +h: Op.Ops(), +n: Op.Seed, +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(Op.book(h))), e: Sp.Book.keeps(ks, Op.book(h), Sp.Book.loaded(b, Op.book(h))), +s: Nt.Side, +k: List<&2, Word(8n)>, p: Side(h, n, ks, s, k)) ->
  Gw.Present(Q.Turn.engine(Sv.Server.load(b, Op.run(h, n), rev, ps), sv), s, k):
  match b:
    case Some{+es}:
      move.keeps(Mv.Move.load{es}, h, n, ks, cl, e, s, k, p)
    case None{}:
      side.has(h, n, ks, s, k, p)

# Requests that keep the group
# ----------------------------

def F(b: Bool) -> Data:
  {b == False{} : Bool}

# FACT: any command that keeps the group keeps its sides
def step.keeps(k: Sv.Cmd, +rev: U32, +ps: P.Patches(), +h: Op.Ops(), +n: Op.Seed, +us: Tn.Turns(), +kept: La.Kept(n, h, us), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(Op.book(h))), no: F(Sp.Cmd.is_halt(k)), b: Sp.Book.keeps(ks, Op.book(h), Sp.Cmd.book(k, Op.book(h))), +s: Nt.Side, +j: List<&2, Word(8n)>, p: Side(h, n, ks, s, j)) ->
  Gw.Present(Q.Turn.engine(Sv.Server.step(Sv.Server{Op.run(h, n), rev, ps}, k), Sv.Server{Op.run(h, n), rev, ps}), s, j):
  match k:
    case Sv.Cmd.load{+q}:
      load.keeps(Sh.Read.share(Bk.Book.read(q)), rev, ps, Sv.Server{Op.run(h, n), rev, ps}, h, n, ks, cl, (%Equal.sym(Maybe<List<&2, Bk.Def>>, Sh.Read.share(Bk.Book.read(q)), Bk.Book.read(q), Ss.share.same(Bk.Book.read(q))) : Sp.Book.keeps(ks, Op.book(h), Sp.Book.loaded(_, Op.book(h))); b), s, j, p)
    case Sv.Cmd.upsert{+q}:
      upsert.keeps(Sh.Read.share(Bk.Book.read(q)), rev, ps, Sv.Server{Op.run(h, n), rev, ps}, h, n, ks, cl, (%Equal.sym(Maybe<List<&2, Bk.Def>>, Sh.Read.share(Bk.Book.read(q)), Bk.Book.read(q), Ss.share.same(Bk.Book.read(q))) : Sp.Book.keeps(ks, Op.book(h), Sp.Book.upserted(_, Op.book(h))); b), s, j, p)
    case Sv.Cmd.remove{+k0}:
      move.keeps(Mv.Move.edit{[Inc.DefDelta.remove{k0}]}, h, n, ks, cl, b, s, j, p)
    case Sv.Cmd.compile{}:
      %Equal.sym(En.Engine, Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), Sv.Server{Op.run(h, n), rev, ps}), Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))), compile.engine(h, n, rev, ps, Sv.Server{Op.run(h, n), rev, ps})) : Gw.Present(_, s, j)
      after.keeps(Gw.Compiled.engine(En.Engine.compile(Op.run(h, n))), h, n, Op.book(h), s, j, Gw.compile.after(n, h, Op.book(h), us, Ls.same.refl(Op.book(h)), kept), side.has(h, n, ks, s, j, p))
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

# the same for any server
def server.keeps(sv: Sv.Server, +k: Sv.Cmd, +n: Op.Seed, +ds: Sp.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), no: F(Sp.Cmd.is_halt(k)), b: Sp.Book.keeps(ks, ds, Sp.Cmd.book(k, ds)), +s: Nt.Side, +j: List<&2, Word(8n)>, +i: St.In(ks, j), p: Gw.Present(Q.Server.engine(sv), s, j)) ->
  Gw.Present(Q.Turn.engine(Sv.Server.step(sv, k), sv), s, j):
  match sv:
    case Sv.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (+e, z) = y
      (+kept, eb0) = z
      +eb = {eb0 : {Op.book(h) == ds : Sp.Book()}}
      %Equal.sym(En.Engine, st, Op.run(h, n), e) : Gw.Present(Q.Turn.engine(Sv.Server.step(Sv.Server{_, rev, ps}, k), Sv.Server{_, rev, ps}), s, j)
      +q = Equal.sym(Sp.Book(), Op.book(h), ds, eb)
      step.keeps(k, rev, ps, h, n, us, kept, ks, (%q : Gr.Closed(ks, ks, Defs(_)); cl), no, (%q : Sp.Book.keeps(ks, _, Sp.Cmd.book(k, _)); b), s, j, (i, (%e : Gw.Present(_, s, j); p)))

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
      run.keeps(rest, Z.Turn.server(Sv.Server.step(sv, c), sv), n, Sp.Cmd.book(c, ds), room, Q.server.goes(sv, c, n, ds, room, g, no), ks, closed.keeps(ks, ks, ds, Sp.Cmd.book(c, ds), cl, here), more, s, j, i, server.keeps(sv, c, n, ds, g, ks, cl, no, here, s, j, i, p))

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

def had.prog(+ks: Sp.Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: Yes(Had(ks, rt, kn, ds, s, k))) -> {Sp.Program.has(Nt.Home.def{s, k}, rt, kn, ds) == True{} : Bool}:
  K.and.r(Sp.Names.have(ks, k), Sp.Program.has(Nt.Home.def{s, k}, rt, kn, ds), e)

# what Had says, for a variable kn: else Bend walks the program of the book
def had.name(+ks: Sp.Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: Yes(Had(ks, rt, kn, ds, s, k))) -> {Sp.Names.have(ks, k) == True{} : Bool}:
  K.and.l(Sp.Names.have(ks, k), Sp.Program.has(Nt.Home.def{s, k}, rt, kn, ds), e)

# a side that the first program had is there after the requests qs. sv: the server after the
# first compile
def still(+qs: A.List.of(), +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +b: Sp.Requests.keep(qs, ks, ds), +had: La.Had(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), Q.Server.engine(sv)), +s: Nt.Side, +k: List<&2, Word(8n)>,
  +e: Yes(Had(ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k))) -> Gw.Present(Q.Server.engine(Z.Run(qs, sv)), s, k):
  +h = {Nt.Home.def{s, k} : Nt.Home}
  run.keeps(qs, sv, n, ds, room, g, ks, cl, b, s, k, in.of(ks, k, had.name(ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k, e)),
    Lg.has.object(n, Op.Seed.fuel(n), ds, h, Gw.Present(Q.Server.engine(sv), s, k), had.prog(ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k, e), +o => x => (o, Gw.had.at(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), h, o, x, Q.Server.engine(sv), had))))

# so it is not made. st2: the engine then; as: what it was asked for since
def new.side(b: Bool, +qs: A.List.of(), +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +kp: Sp.Requests.keep(qs, ks, ds), +had: La.Had(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), Q.Server.engine(sv)),
  +h: Op.Ops(), +e2: {Q.Server.engine(Z.Run(qs, sv)) == Op.run(h, n) : En.Engine}, +as: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +z: {En.Entry.out(Ag.Entry.at(Op.run(Op.asks(as, h), n), k), s) == None{} : Maybe<&2, Bui.Out>}, e: {Had(ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k) == b : Bool}) -> F(b):
  match b:
    case False{}:
      {==}
    case True{}:
      Gw.absent(F(b), Op.run(Op.asks(as, h), n), s, k, z, Gw.present.asks(as, h, n, s, k, (%e2 : Gw.Present(_, s, k); still(qs, sv, n, ds, room, g, ks, cl, kp, had, s, k, e))))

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
          (new.side(Had(ks, rt, Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k), qs, sv, n, ds, room, g, ks, cl, kp, had, h, e2, rest, s, k, z, {==}), ih)))

# Between compiles
# ----------------

# the engine has made nothing since the last compile ended
def Idle(+st: En.Engine) -> Data:
  {Gw.Now(st) == Nil{} : List<&2, Nt.Home>}

def move.idle(+m: Mv.Move, +st: En.Engine, z: Idle(st)) -> Idle(Mv.Move.run(m, st)):
  %z : {Gw.Now(Mv.Move.run(m, st)) == _ : List<&2, Nt.Home>}
  {==}

def after.idle(+st1: En.Engine, +h: Op.Ops(), +n: Op.Seed, +ds: Sp.Book(), a: Gw.After(st1, n, h, ds)) -> Idle(st1):
  (+as, x) = a
  (+la, y) = x
  (+pl, z) = y
  (e, _) = z
  %Equal.sym(En.Engine, st1, Gw.Ended(Op.run(Op.asks(as, h), n), la, pl), e) : Idle(_)
  Gw.now.ended(Op.run(Op.asks(as, h), n), la, pl)

def server.idle(sv: Sv.Server, +k: Sv.Cmd, +n: Op.Seed, +ds: Sp.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds), no: K.No(Sp.Cmd.is_halt(k)), z: Idle(Q.Server.engine(sv))) -> Idle(Q.Turn.engine(Sv.Server.step(sv, k), sv)):
  match sv:
    case Sv.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (+e, w) = y
      (+kept, _) = w
      +t2 = Gw.Compiled.engine(Op.compile.run(h, n))
      +t1: Sv.Server = Sv.Server{Op.run(h, n), rev, ps}
      %Equal.sym(En.Engine, st, Op.run(h, n), e) : Idle(Q.Turn.engine(Sv.Server.step(Sv.Server{_, rev, ps}, k), Sv.Server{_, rev, ps}))
      {\{Sv.Cmd.load: q => no2 => {\{Some: es => move.idle(Mv.Move.load{es}, Op.run(h, n), (%e : Idle(_); z)); \{None: (%e : Idle(_); z); \{}}} : @b2: Maybe<Sp.Book()> -> Idle(Q.Turn.engine(Sv.Server.load(b2, Op.run(h, n), rev, ps), t1))}(Sh.Read.share(Bk.Book.read(q))); \{Sv.Cmd.upsert: q => no2 => {\{Some: es2 => move.idle(Mv.Move.edit{Sv.Defs.upserts(es2)}, Op.run(h, n), (%e : Idle(_); z)); \{None: (%e : Idle(_); z); \{}}} : @b3: Maybe<Sp.Book()> -> Idle(Q.Turn.engine(Sv.Server.upsert(b3, Op.run(h, n), rev, ps), t1))}(Sh.Read.share(Bk.Book.read(q))); \{Sv.Cmd.remove: k0 => no2 => move.idle(Mv.Move.edit{[Inc.DefDelta.remove{k0}]}, Op.run(h, n), (%e : Idle(_); z)); \{Sv.Cmd.compile: no2 => (%Equal.sym(En.Engine, Q.Turn.engine(Sv.Server.compiled(Op.compile.run(h, n), ps, rev), t1), t2, compile.engine(h, n, rev, ps, t1)) : Idle(_); after.idle(t2, h, n, Op.book(h), Gw.compile.after(n, h, Op.book(h), us, Ls.same.refl(Op.book(h)), kept))); \{Sv.Cmd.next: no2 => (%Equal.sym(En.Engine, Q.Turn.engine(Sv.Server.cut(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(h, n), rev), t1), Op.run(h, n), Q.cut.engine(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(h, n), rev, t1)) : Idle(_); (%e : Idle(_); z)); \{Sv.Cmd.log: _ => _ => no2 => (%e : Idle(_); z); \{Sv.Cmd.work: no2 => (%e : Idle(_); z); \{Sv.Cmd.halt: no2 => K.ft(Idle(Op.run(h, n)), no2); \{Sv.Cmd.bad: no2 => (%e : Idle(_); z); \{}}}}}}}}}} : @k2: Sv.Cmd -> @no2: K.No(Sp.Cmd.is_halt(k2)) -> Idle(Q.Turn.engine(Sv.Server.step(t1, k2), t1))}(k, no)

def run.idle(qs: A.List.of(), +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +on: K.No(Sp.Requests.have_halt(qs)), z: Idle(Q.Server.engine(sv))) -> Idle(Q.Server.engine(Z.Run(qs, sv))):
  match qs:
    case Nil{}:
      z
    case Con{+q, +rest}:
      +c = Sv.Cmd.read(q)
      +no = {K.or.l(Sp.Cmd.is_halt(c), Sp.Requests.have_halt(rest), on) : K.No(Sp.Cmd.is_halt(c))}
      run.idle(rest, Z.Turn.server(Sv.Server.step(sv, c), sv), n, Sp.Cmd.book(c, ds), room, Q.server.goes(sv, c, n, ds, room, g, no), K.or.r(Sp.Cmd.is_halt(c), Sp.Requests.have_halt(rest), on), server.idle(sv, c, n, ds, g, no, z))

def keep.on(qs: A.List.of(), +ks: Sp.Names(), +ds: Sp.Book(), b: Sp.Requests.keep(qs, ks, ds)) -> K.No(Sp.Requests.have_halt(qs)):
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      (no, x) = b
      (_, more) = x
      Bo.or.no(Sp.Cmd.is_halt(Sv.Cmd.read(q)), Sp.Requests.have_halt(rest), no, keep.on(rest, ks, Sp.Cmd.book(Sv.Cmd.read(q), ds), more))

# The report
# ----------

def made.of(o: Maybe<&2, Bui.Out>, +s: Nt.Side, +k: List<&2, Word(8n)>, +r: List<&2, Sv.Made>, +ks: Sp.Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book()) ->
  {Sp.Work.is_new(Con{Sv.Made.of(s, k, o), r}, ks, rt, kn, ds) == Bool.and(Bool.not(Had(ks, rt, kn, ds, s, k)), Sp.Work.is_new(r, ks, rt, kn, ds)) : Bool}:
  match o:
    case Some{Bui.Out{Ob.Obj{_, _, _, _}, _, _}}:
      {==}
    case None{}:
      {==}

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
        (%Equal.sym(Bool, Sp.Work.is_new(Con{Sv.Made.of(s, k, o), r}, ks, rt, kn, ds), Bool.and(Bool.not(Had(ks, rt, kn, ds, s, k)), Sp.Work.is_new(r, ks, rt, kn, ds)), made.of(o, s, k, r, ks, rt, kn, ds)) : Yes(_);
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
        %Equal.sym(En.Engine, Q.Turn.engine(Sv.Server.compiled(Op.compile.run(h, n), ps, rev), Sv.Server{Op.run(h, n), rev, ps}), Gw.Compiled.engine(Op.compile.run(h, n)), compile.engine(h, n, rev, ps, Sv.Server{Op.run(h, n), rev, ps})) : Gw.After(_, n, h, Op.book(h));
        Gw.compile.after(n, h, Op.book(h), us, Ls.same.refl(Op.book(h)), kept))))

# the requests before the last one
def First(before: A.List.of(), edits: A.List.of()) -> A.List.of():
  List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])})

# what the law says of the reply l
def Told(+l: Sp.Bytes(), +n: Op.Seed, +ks: Sp.Names(), +b: Sp.Book()) -> Data:
  Sigma<&2, &2, List<&2, Sv.Made>, ms => Sigma<&2, &2, {l == Sv.Reply.put(Sv.Reply.made{ms}) : Sp.Bytes()}, _ => K.Yes(Sp.Work.is_new(ms, ks, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), b), b))>>

# FACT: any requests but a halt, then C, then requests that keep the group, then C and W
def told(+before: A.List.of(), +edits: A.List.of(), +t: Nat, +sv: Sv.Server, +n: Op.Seed, +room: Lc.Room(n), +on: K.No(Sp.Requests.have_halt(before)), +ks: Sp.Names(), +ap: K.Yes(Sp.Book.is_apart(Sp.Requests.book(before, Nil{}), ks)), +kp: Sp.Requests.keep(edits, ks, Sp.Requests.book(before, Nil{})),
  +g0: Q.Goes(Q.Server.engine(sv), n, Nil{}), +z0: Idle(Q.Server.engine(sv))) ->
  Told(Sp.Replies.last(A.Answers(Sp.Requests.again(before, edits), Nat.add(Sd.Names.len(Sp.Requests.again(before, edits)), t), sv)), n, ks, Sp.Requests.book(before, Nil{})):
  -t11 = Sv.Cmd.read(Sp.Work())
  +t7 = Z.Run(before, sv)
  +t4 = Op.Seed.runtime(n)
  -t1 = List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()]), [Sp.Work()])})
  +b = Sp.Requests.book(before, Nil{})
  +t10 = La.homes.runtime(n, b)
  +t6 = Sp.Requests.book(edits, b)
  +t2 = Op.Fresh(Op.Seed.fuel(n), b)
  +sb = t7
  +gb = {Q.run.goes(before, sv, n, Nil{}, room, g0, on) : Q.Goes(Q.Server.engine(sb), n, b)}
  +s1 = Compiled(sb)
  +t8 = Z.Run(edits, s1)
  +g1 = {Q.server.goes(sb, Sv.Cmd.compile{}, n, b, room, gb, {==}) : Q.Goes(Q.Server.engine(s1), n, b)}
  +zb = {run.idle(before, sv, n, Nil{}, room, g0, on, z0) : Idle(Q.Server.engine(sb))}
  +z1 = {server.idle(sb, Sv.Cmd.compile{}, n, b, gb, {==}, zb) : Idle(Q.Server.engine(s1))}
  +ne = {keep.on(edits, ks, b, kp) : K.No(Sp.Requests.have_halt(edits))}
  +s2 = t8
  +g2 = {Q.run.goes(edits, s1, n, b, room, g1, ne) : Q.Goes(Q.Server.engine(s2), n, t6)}
  +z2 = {run.idle(edits, s1, n, b, room, g1, ne, z1) : Idle(Q.Server.engine(s2))}
  +s3 = Compiled(s2)
  +t5 = Q.Server.engine(s3)
  +ms = Sv.Engine.made(t5)
  +xs = First(before, edits)
  -t9 = List.append(&2, Sp.Bytes(), xs, [Sp.Work()])
  +lw = {{\{Tuple: +h2 => \{Tuple: +e2 => \{Tuple: +as2 => (+t3 = Op.run(Op.asks(as2, h2), n); \{Tuple: +la2 => \{Tuple: +pl2 => \{Tuple: e3 => _ => (%Equal.sym(En.Engine, Q.Server.engine(Compiled(t8)), Gw.Ended(t3, la2, pl2), e3) : New(Gw.Was(_), ks, t4, t2, b); %Equal.sym(List<&2, Nt.Home>, Gw.Was(Gw.Ended(t3, la2, pl2)), Gw.Now(t3), Gw.was.ended(t3, la2, pl2)) : New(_, ks, t4, t2, b); asks.new(as2, edits, s1, n, b, room, g1, ks, closed.of(ks, ks, b, ap, St.sub.refl(ks)), kp, {\{Tuple: +h => \{Tuple: _ => \{Tuple: +as => \{Tuple: +la => \{Tuple: +pl => \{Tuple: e => d => (%Equal.sym(En.Engine, Q.Server.engine(Compiled(sb)), Gw.Ended(Op.run(Op.asks(as, h), n), la, pl), e) : La.Had(t10, _); Gw.had.ended(t10, Op.run(Op.asks(as, h), n), la, pl, d)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @a2: After(sb, n, b) -> La.Had(t10, Q.Server.engine(Compiled(sb)))}(compiled.after(sb, n, b, gb)), h2, e2, (%e2 : Idle(_); z2))); \{}}; \{}}; \{}}); \{}}; \{}}; \{}} : @a3: After(t8, n, t6) -> New(Gw.Was(Q.Server.engine(Compiled(t8))), ks, t4, t2, b)}(compiled.after(s2, n, t6, g2)) : New(Gw.Was(t5), ks, t4, t2, b)}
  %Equal.trans(A.List.of(), List.append(&2, Sp.Bytes(), First(before, edits), [Sp.Work()]), t1, Sp.Requests.again(before, edits), K.app.assoc(Sp.Bytes(), before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, [Sp.Work()]), (%K.app.assoc(Sp.Bytes(), edits, [Sp.Compile()], [Sp.Work()]) : {t1 == List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), _}) : A.List.of()}; {==})) : Told(Sp.Replies.last(A.Answers(_, Nat.add(Sd.Names.len(_), t), sv)), n, ks, b)
  %Equal.sym(Sp.Bytes(), Sp.Replies.last(A.Answers(t9, Nat.add(Sd.Names.len(t9), t), sv)), C.Turn.bytes(Sv.Server.step(Z.Run(xs, sv), t11)),
      Q.last.reply(xs, Sp.Work(), t, sv, Q.app.on(before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, on, Q.app.on(edits, [Sp.Compile()], ne, {==})))) : Told(_, n, ks, b)
  %Equal.sym(Sv.Server, Z.Run(xs, sv), s3, (%Equal.sym(Sv.Server, Z.Run(First(before, edits), sv), Z.Run(Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, t7), Q.run.app(before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, sv)) : {_ == Compiled(Z.Run(edits, Compiled(t7))) : Sv.Server}; Q.run.app(edits, [Sp.Compile()], Compiled(t7)))) : Told(C.Turn.bytes(Sv.Server.step(_, t11)), n, ks, b)
  %Equal.sym(Sv.Cmd, t11, Sv.Cmd.work{}, {==}) : Told(C.Turn.bytes(Sv.Server.step(s3, _)), n, ks, b)
  %{\{Sv.Server: _ => _ => _ => {==}; \{}} : @sv2: Sv.Server -> {Sv.Reply.put(Sv.Reply.made{Sv.Engine.made(Q.Server.engine(sv2))}) == C.Turn.bytes(Sv.Server.step(sv2, Sv.Cmd.work{})) : Sp.Bytes()}}(s3) : Told(_, n, ks, b)
  (ms, ({==}, is.new(Gw.Was(t5), En.Engine.entries(t5), Nil{}, ks, t4, t2, b, lw, {==})))
