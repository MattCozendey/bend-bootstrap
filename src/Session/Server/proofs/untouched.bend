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
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Incremental/Engine/impl.bend as En
import ../../../Incremental/Engine/core.bend as Co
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
import ../core.bend as Sc
import ../share.bend as Sh
import ./share.bend as Ss
import ../spec.bend as Sp
import ./parts.bend as P
import ./client.bend as C
import ./after.bend as A
import ./last.bend as Z
import ./logs.bend as Lg
import ./asked.bend as Q
import ../../../Targets/shared/walk.bend as Wk
import ../../../Incremental/Engine/proofs/wasm_after.bend as Wf
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Targets/Wasm/Build/impl.bend as Bui

def Yes(b: Bool) -> Data: {b == True{} : Bool}

# The group
# ---------

def have.is(ks: Sp.Names(), +k: List<&2, Word(8n)>) -> {Sp.Names.have(ks, k) == Co.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}: {==}
    case Con{+j, +rest}: Equal.cong(Bool, Bool, x => Bool.or(Sd.Name.is_eq(j, k), x), Sp.Names.have(rest, k), Co.Names.has(rest, k), have.is(rest, k))

def in.of(+ks: Sp.Names(), +k: List<&2, Word(8n)>, h: Yes(Sp.Names.have(ks, k))) -> St.In(ks, k):
  %have.is(ks, k) : Yes(_)
  h

def sub.of(js: Sp.Names(), +ks: Sp.Names(), +h: Yes(Sp.Names.are_in(js, ks))) -> St.Sub(js, ks):
  match js:
    case Nil{}: Unit{}
    case Con{+j, +rest}: (in.of(ks, j, K.and.l(Sp.Names.have(ks, j), Sp.Names.are_in(rest, ks), h)), sub.of(rest, ks, K.and.r(Sp.Names.have(ks, j), Sp.Names.are_in(rest, ks), h)))

def Defs(ds: Sp.Book()) -> Nm.Trie<Bk.Def>: Bd.Defs.of(ds)

def core.names(d: Bk.Def) -> {Co.Def.names(Some{Bd.Def.core(d)}) == Bd.Def.names(d) : Sp.Names()}:
  match d:
    case Bk.Def{_, _, _, _}: {==}

def or.not(a: Bool, -b: Bool, h: Yes(Bool.or(Bool.not(a), b)), g: Yes(a)) -> Yes(b):
  match a:
    case True{}: h
    case False{}: K.ff(Yes(b), g)

def apart.if(b: Bool, +d: Bk.Def, +rest: Sp.Book(), +ks: Sp.Names(), +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool}, h: Yes(Bool.or(Bool.not(Sp.Names.have(ks, Bd.Def.name(d))), Sp.Names.are_in(Bd.Def.names(d), ks))), i: Yes(Sp.Names.have(ks, k)), more: St.Sub(Co.Def.names(Nm.Trie.get(Bk.Def, k, Defs(rest))), ks)) ->
  St.Sub(Co.Def.names(Nm.Trie.get(Bk.Def, k, Defs(Con{d, rest}))), ks):
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : St.Sub(Co.Def.names(Nm.Trie.get(Bk.Def, _, Defs(Con{d, rest}))), ks)
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Defs(Con{d, rest})), Some{Bd.Def.core(d)}, Np.get.same(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, Defs(rest))) : St.Sub(Co.Def.names(_), ks)
      %Equal.sym(Sp.Names(), Co.Def.names(Some{Bd.Def.core(d)}), Bd.Def.names(d), core.names(d)) : St.Sub(_, ks)
      sub.of(Bd.Def.names(d), ks, or.not(Sp.Names.have(ks, Bd.Def.name(d)), Sp.Names.are_in(Bd.Def.names(d), ks), h, (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d), k, Np.name.eq(Bd.Def.name(d), k, e)) : Yes(Sp.Names.have(ks, _)); i)))
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Defs(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Defs(rest)), Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{Bd.Def.core(d)}, Defs(rest), Np.name.sym(Bd.Def.name(d), k, e))) : St.Sub(Co.Def.names(_), ks)
      more

# a def of the group uses names of the group
def apart.at(ds: Sp.Book(), +ks: Sp.Names(), +k: List<&2, Word(8n)>, +a: Yes(Sp.Book.is_apart(ds, ks)), +i: Yes(Sp.Names.have(ks, k))) -> St.Sub(Co.Def.names(Nm.Trie.get(Bk.Def, k, Defs(ds))), ks):
  match ds:
    case Nil{}: Unit{}
    case Con{+d, +rest}:
      +x = Bool.or(Bool.not(Sp.Names.have(ks, Bd.Def.name(d))), Sp.Names.are_in(Bd.Def.names(d), ks))
      apart.if(Sd.Name.is_eq(Bd.Def.name(d), k), d, rest, ks, k, {==}, K.and.l(x, Sp.Book.is_apart(rest, ks), a), i, apart.at(rest, ks, k, K.and.r(x, Sp.Book.is_apart(rest, ks), a), i))

def have.of(+ks: Sp.Names(), +k: List<&2, Word(8n)>, h: St.In(ks, k)) -> Yes(Sp.Names.have(ks, k)):
  %Equal.sym(Bool, Sp.Names.have(ks, k), Co.Names.has(ks, k), have.is(ks, k)) : Yes(_)
  h

# FACT: such a group is closed
def closed.of(js: Sp.Names(), +ks: Sp.Names(), +ds: Sp.Book(), +a: Yes(Sp.Book.is_apart(ds, ks)), s: St.Sub(js, ks)) -> Gr.Closed(js, ks, Defs(ds)):
  match js:
    case Nil{}: Unit{}
    case Con{+j, +rest}:
      (i, r) = s
      (apart.at(ds, ks, j, a, have.of(ks, j, i)), closed.of(rest, ks, ds, a, r))

# the engine has the defs of the book
def closed.run(js: Sp.Names(), +ks: Sp.Names(), +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, c: Gr.Closed(js, ks, Defs(Op.book(Ob.Obj, Lk.Linked, h)))) -> Gr.Closed(js, ks, En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))):
  match js:
    case Nil{}: Unit{}
    case Con{+j, +rest}:
      (a, r) = c
      ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(Ob.Obj, Lk.Linked, h))), La.the_defs(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, n, h, Op.book(Ob.Obj, Lk.Linked, h), Ls.same.refl(Op.book(Ob.Obj, Lk.Linked, h)), j)) : St.Sub(Co.Def.names(_), ks); a), closed.run(rest, ks, h, n, r))

# a book that keeps the group
def closed.keeps(js: Sp.Names(), +ks: Sp.Names(), +ds: Sp.Book(), +es: Sp.Book(), c: Gr.Closed(js, ks, Defs(ds)), b: Sp.Book.keeps(js, ds, es)) -> Gr.Closed(js, ks, Defs(es)):
  match js:
    case Nil{}: Unit{}
    case Con{+j, +rest}:
      (a, r) = c
      (e, f) = b
      ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Defs(es)), Nm.Trie.get(Bk.Def, j, Defs(ds)), e) : St.Sub(Co.Def.names(_), ks); a), closed.keeps(rest, ks, ds, es, r, f))

# a move to such a book
def stay.of(js: Sp.Names(), +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, b: Sp.Book.keeps(js, Op.book(Ob.Obj, Lk.Linked, h), Op.book(Ob.Obj, Lk.Linked, Con{Op.Op.move{m}, h}))) -> Gm.Stay(js, En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))):
  match js:
    case Nil{}: Unit{}
    case Con{+j, +rest}:
      (e, f) = b
      +g = {Con{Op.Op.move{m}, h} : Op.Ops(Ob.Obj, Lk.Linked)}
      (Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(Ob.Obj, Lk.Linked, g))), Nm.Trie.get(Bk.Def, j, En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), La.the_defs(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, n, g, Op.book(Ob.Obj, Lk.Linked, g), Ls.same.refl(Op.book(Ob.Obj, Lk.Linked, g)), j),
        Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Defs(Op.book(Ob.Obj, Lk.Linked, g))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(Ob.Obj, Lk.Linked, h))), Nm.Trie.get(Bk.Def, j, En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), e, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, En.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(Ob.Obj, Lk.Linked, h))), La.the_defs(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, n, h, Op.book(Ob.Obj, Lk.Linked, h), Ls.same.refl(Op.book(Ob.Obj, Lk.Linked, h)), j)))),
        stay.of(rest, h, n, m, f))

# Requests that keep the group
# ----------------------------

def F(b: Bool) -> Data: {b == False{} : Bool}

# a side of the group that the engine has after the operations h
def Side(+h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +ks: Sp.Names(), +s: Nt.Side, +k: List<&2, Word(8n)>) -> Data:
  K.P2(St.In(ks, k), Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), s, k))

# a book that keeps the group keeps what our solver says
def keeps.found(js: Sp.Names(), +ds: Sp.Book(), +es: Sp.Book(), b: Sp.Book.keeps(js, ds, es)) -> {Sp.Book.found(es) == Sp.Book.found(ds) : Bool}:
  match js:
    case Nil{}: b
    case Con{+j, +rest}:
      (_, f) = b
      keeps.found(rest, ds, es, f)

def is_eq.refl(a: Bool) -> {Nt.Bool.is_eq(a, a) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def is_eq.of(+a: Bool, -b: Bool, e: {a == b : Bool}) -> {Nt.Bool.is_eq(a, b) == True{} : Bool}:
  %e : {Nt.Bool.is_eq(a, _) == True{} : Bool}
  is_eq.refl(a)

# so the engine's move keeps it too
def same.of(+m: Mv.Move, +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, f: {Sp.Book.found(Op.book(Ob.Obj, Lk.Linked, Con{Op.Op.move{m}, h})) == Sp.Book.found(Op.book(Ob.Obj, Lk.Linked, h)) : Bool}) -> {Ag.Same(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)) == True{} : Bool}:
  +g = {Con{Op.Op.move{m}, h} : Op.Ops(Ob.Obj, Lk.Linked)}
  +fh = Bd.Known.found(En.Engine.known(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)))
  is_eq.of(Ag.Fd(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), fh, Equal.trans(Bool, Ag.Fd(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), Sp.Book.found(Op.book(Ob.Obj, Lk.Linked, g)), fh, Ty.found.fresh(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n, 0n, Op.book(Ob.Obj, Lk.Linked, g), Ls.same.refl(Op.book(Ob.Obj, Lk.Linked, g))),
      Equal.trans(Bool, Sp.Book.found(Op.book(Ob.Obj, Lk.Linked, g)), Sp.Book.found(Op.book(Ob.Obj, Lk.Linked, h)), fh, f, Equal.sym(Bool, fh, Sp.Book.found(Op.book(Ob.Obj, Lk.Linked, h)), Ty.found.fresh(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n, 0n, Op.book(Ob.Obj, Lk.Linked, h), Ls.same.refl(Op.book(Ob.Obj, Lk.Linked, h)))))))

def move.keeps(+m: Mv.Move, +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(Op.book(Ob.Obj, Lk.Linked, h))), b: Sp.Book.keeps(ks, Op.book(Ob.Obj, Lk.Linked, h), Op.book(Ob.Obj, Lk.Linked, Con{Op.Op.move{m}, h})), +s: Nt.Side, +k: List<&2, Word(8n)>, p: Side(h, n, ks, s, k)) -> Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), s, k):
  (+i, q) = p
  +b2 = b
  Gw.present.move(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n, m, ks, closed.run(ks, ks, h, n, cl), stay.of(ks, h, n, m, b2), same.of(m, h, n, keeps.found(ks, Op.book(Ob.Obj, Lk.Linked, h), Op.book(Ob.Obj, Lk.Linked, Con{Op.Op.move{m}, h}), b2)), k, i, s, q)

def side.has(-h: Op.Ops(Ob.Obj, Lk.Linked), -n: Op.Seed<Ob.Obj>, -ks: Sp.Names(), -s: Nt.Side, -k: List<&2, Word(8n)>, p: Side(h, n, ks, s, k)) -> Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), s, k):
  (_, q) = p
  q

def after.keeps(+st1: En.Engine, +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, a: Gw.After(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, st1, n, h, ds), p: Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), s, k)) -> Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, st1, s, k):
  (+as, x) = a
  (+la, y) = x
  (+pl, z) = y
  (e, _) = z
  %Equal.sym(En.Engine, st1, Gw.Ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), la, pl), e) : Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, _, s, k)
  Gw.present.ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), la, pl, s, k, Gw.present.asks(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, as, h, n, s, k, p))

# the engine after a compile
def compile.engine(+h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +rev: U32, +ps: P.Pending(), +sv: Sc.Server<En.Engine, Lk.Patch>) -> {Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ps, rev), sv) == Wf.Compiled.engine(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))) : En.Engine}:
  Q.compiled.engine(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ps, rev, sv)

# FACT: any command that keeps the group keeps its sides
def step.keeps(k: Sc.Cmd, +rev: U32, +ps: P.Pending(), +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +us: Tn.Turns(Ob.Obj, Ob.Obj), +kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(Op.book(Ob.Obj, Lk.Linked, h))), no: F(Sp.Cmd.is_halt(k)), b: Sp.Book.keeps(ks, Op.book(Ob.Obj, Lk.Linked, h), Sp.Cmd.book(k, Op.book(Ob.Obj, Lk.Linked, h))), +s: Nt.Side, +j: List<&2, Word(8n)>, +p: Side(h, n, ks, s, j)) ->
  Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Q.Turn.engine(Sv.Server.step(Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}, k), Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}), s, j):
  Q.step.engine(st2 => ds2 => Sp.Book.keeps(ks, Op.book(Ob.Obj, Lk.Linked, h), ds2) -> Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, st2, s, j), k, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps, Op.book(Ob.Obj, Lk.Linked, h), no, _ => side.has(h, n, ks, s, j, p), +m => b2 => move.keeps(m, h, n, ks, cl, (%Equal.sym(Sp.Book(), Op.book(Ob.Obj, Lk.Linked, Con{Op.Op.move{m}, h}), Q.Move.book(m, Op.book(Ob.Obj, Lk.Linked, h)), Q.move.book.is(Ob.Obj, Lk.Linked, m, h)) : Sp.Book.keeps(ks, Op.book(Ob.Obj, Lk.Linked, h), _); b2), s, j, p), _ => (after.keeps(Wf.Compiled.engine(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), h, n, Op.book(Ob.Obj, Lk.Linked, h), s, j, Wf.compile.after(n, h, Op.book(Ob.Obj, Lk.Linked, h), us, Ls.same.refl(Op.book(Ob.Obj, Lk.Linked, h)), kept), side.has(h, n, ks, s, j, p))))(b)

# the same for any server
def server.keeps(sv: Sc.Server<En.Engine, Lk.Patch>, +k: Sc.Cmd, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), no: F(Sp.Cmd.is_halt(k)), b: Sp.Book.keeps(ks, ds, Sp.Cmd.book(k, ds)), +s: Nt.Side, +j: List<&2, Word(8n)>, +i: St.In(ks, j), p: Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(sv), s, j)) ->
  Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Q.Turn.engine(Sv.Server.step(sv, k), sv), s, j):
  match sv:
    case Sc.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (+e, z) = y
      (+kept, eb0) = z
      +eb = {eb0 : {Op.book(Ob.Obj, Lk.Linked, h) == ds : Sp.Book()}}
      %Equal.sym(En.Engine, st, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), e) : Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Q.Turn.engine(Sv.Server.step(Sc.Server{_, rev, ps}, k), Sc.Server{_, rev, ps}), s, j)
      +q = Equal.sym(Sp.Book(), Op.book(Ob.Obj, Lk.Linked, h), ds, eb)
      step.keeps(k, rev, ps, h, n, us, kept, ks, (%q : Gr.Closed(ks, ks, Defs(_)); cl), no, (%q : Sp.Book.keeps(ks, _, Sp.Cmd.book(k, _)); b), s, j, (i, (%e : Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, _, s, j); p)))

# FACT: any requests that keep the group keep its sides
def run.keeps(qs: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), b: Sp.Requests.keep(qs, ks, ds), +s: Nt.Side, +j: List<&2, Word(8n)>, +i: St.In(ks, j), p: Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(sv), s, j)) ->
  Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(Z.Run(qs, sv)), s, j):
  match qs:
    case Nil{}: p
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
    case Nil{}: Unit
    case Con{Nt.Home.def{+s, +k}, rest}: K.P2(F(Had(ks, rt, kn, ds, s, k)), New(rest, ks, rt, kn, ds))
    case Con{Nt.Home.rt{}, rest}: New(rest, ks, rt, kn, ds)

# what Had says, for a variable kn: else Bend walks the program of the book
def had.name(+ks: Sp.Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: Yes(Had(ks, rt, kn, ds, s, k))) -> {Sp.Names.have(ks, k) == True{} : Bool}:
  K.and.l(Sp.Names.have(ks, k), Sp.Program.has(Nt.Home.def{s, k}, rt, kn, ds), e)

def had.prog(+ks: Sp.Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: Yes(Had(ks, rt, kn, ds, s, k))) -> {Sp.Program.has(Nt.Home.def{s, k}, rt, kn, ds) == True{} : Bool}:
  K.and.r(Sp.Names.have(ks, k), Sp.Program.has(Nt.Home.def{s, k}, rt, kn, ds), e)

# a side that the first program had is there after the requests qs. sv: the server after the
# first compile
def still(+qs: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +b: Sp.Requests.keep(qs, ks, ds), +had: La.Had(Ob.Obj, Ob.Obj, Lk.Linked, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Q.Server.engine(sv)), +s: Nt.Side, +k: List<&2, Word(8n)>,
  +e: Yes(Had(ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k))) -> Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(Z.Run(qs, sv)), s, k):
  +h = {Nt.Home.def{s, k} : Nt.Home}
  run.keeps(qs, sv, n, ds, room, g, ks, cl, b, s, k, in.of(ks, k, had.name(ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k, e)), Lg.has.object(n, Op.Seed.fuel(Ob.Obj, n), ds, h, Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(sv), s, k), had.prog(ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k, e), +o => x => (o, Gw.had.at(Ob.Obj, Ob.Obj, Lk.Linked, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), h, o, x, Q.Server.engine(sv), had))))

# so it is not made. st2: the engine then; as: what it was asked for since
def new.side(b: Bool, +qs: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +kp: Sp.Requests.keep(qs, ks, ds), +had: La.Had(Ob.Obj, Ob.Obj, Lk.Linked, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Q.Server.engine(sv)),
  +h: Op.Ops(Ob.Obj, Lk.Linked), +e2: {Q.Server.engine(Z.Run(qs, sv)) == Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n) : En.Engine}, +as: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +z: {En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}, e: {Had(ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k) == b : Bool}) -> F(b):
  match b:
    case False{}: {==}
    case True{}: Gw.absent(Ob.Obj, Ob.Obj, Lk.Linked, F(True{}), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), s, k, z, Gw.present.asks(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, as, h, n, s, k, (%e2 : Gw.Present(Ob.Obj, Ob.Obj, Lk.Linked, _, s, k); still(qs, sv, n, ds, room, g, ks, cl, kp, had, s, k, e))))

def asks.new(as: List<&2, Nt.Home>, +qs: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +kp: Sp.Requests.keep(qs, ks, ds), +had: La.Had(Ob.Obj, Ob.Obj, Lk.Linked, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Q.Server.engine(sv)),
  +h: Op.Ops(Ob.Obj, Lk.Linked), +e2: {Q.Server.engine(Z.Run(qs, sv)) == Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n) : En.Engine}, idle: {Gw.Now(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)) == Nil{} : List<&2, Nt.Home>}) -> New(Gw.Now(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n)), ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds):
  match as:
    case Nil{}:
      %Equal.sym(List<&2, Nt.Home>, Gw.Now(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), Nil{}, idle) : New(_, ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds)
      Unit{}
    case Con{Nt.Home.rt{}, +rest}:
      asks.new(rest, qs, sv, n, ds, room, g, ks, cl, kp, had, h, e2, idle)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      +st = Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, rest, h), n)
      +rt = Op.Seed.runtime(Ob.Obj, n)
      +ih = {asks.new(rest, qs, sv, n, ds, room, g, ks, cl, kp, had, h, e2, idle) : New(Gw.Now(Ob.Obj, Ob.Obj, Lk.Linked, st), ks, rt, Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds)}
      Hi.made.case(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, x => New(Gw.Now(Ob.Obj, Ob.Obj, Lk.Linked, x), ks, rt, Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds), s, k, st, ih, +o => f => +z => (%Equal.sym(List<&2, Nt.Home>, Gw.Now(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.keep(o, s, k, st)), Con{Nt.Home.def{s, k}, Gw.Now(Ob.Obj, Ob.Obj, Lk.Linked, st)}, Gw.now.keep(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, o, s, k, st)) : New(_, ks, rt, Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds);
          (new.side(Had(ks, rt, Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k), qs, sv, n, ds, room, g, ks, cl, kp, had, h, e2, rest, s, k, z, {==}), ih)))

# Between compiles
# ----------------

# the engine has made nothing since the last compile ended
def Idle(-R: Data, -O: Data, -L: Data, +st: Co.Engine<R, O, L>) -> Data: {Gw.Now(R, O, L, st) == Nil{} : List<&2, Nt.Home>}

def move.idle(+m: Mv.Move, +st: En.Engine, z: Idle(Ob.Obj, Ob.Obj, Lk.Linked, st)) -> Idle(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, m, st)):
  Equal.trans(List<&2, Nt.Home>, Gw.Now(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, m, st)), Gw.Now(Ob.Obj, Ob.Obj, Lk.Linked, st), Nil{}, Gw.now.move(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, m, st), z)

def after.idle(+st1: En.Engine, +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), a: Gw.After(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, st1, n, h, ds)) -> Idle(Ob.Obj, Ob.Obj, Lk.Linked, st1):
  (+as, x) = a
  (+la, y) = x
  (+pl, z) = y
  (e, _) = z
  %Equal.sym(En.Engine, st1, Gw.Ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), la, pl), e) : Idle(Ob.Obj, Ob.Obj, Lk.Linked, _)
  Gw.now.ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), la, pl)

def step.idle(k: Sc.Cmd, +rev: U32, +ps: P.Pending(), +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +us: Tn.Turns(Ob.Obj, Ob.Obj), +kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), no: F(Sp.Cmd.is_halt(k)), +z: Idle(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))) -> Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Turn.engine(Sv.Server.step(Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}, k), Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps})):
  Q.step.engine(st2 => _ => Idle(Ob.Obj, Ob.Obj, Lk.Linked, st2), k, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps, Op.book(Ob.Obj, Lk.Linked, h), no, z, +m => move.idle(m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), z), (after.idle(Wf.Compiled.engine(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), h, n, Op.book(Ob.Obj, Lk.Linked, h), Wf.compile.after(n, h, Op.book(Ob.Obj, Lk.Linked, h), us, Ls.same.refl(Op.book(Ob.Obj, Lk.Linked, h)), kept))))

def server.idle(sv: Sc.Server<En.Engine, Lk.Patch>, +k: Sc.Cmd, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds), no: F(Sp.Cmd.is_halt(k)), z: Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(sv))) -> Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Turn.engine(Sv.Server.step(sv, k), sv)):
  match sv:
    case Sc.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (+e, w) = y
      (+kept, _) = w
      %Equal.sym(En.Engine, st, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), e) : Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Turn.engine(Sv.Server.step(Sc.Server{_, rev, ps}, k), Sc.Server{_, rev, ps}))
      step.idle(k, rev, ps, h, n, us, kept, no, (%e : Idle(Ob.Obj, Ob.Obj, Lk.Linked, _); z))

def run.idle(qs: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +on: F(Sp.Requests.have_halt(qs)), z: Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(sv))) -> Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(Z.Run(qs, sv))):
  match qs:
    case Nil{}: z
    case Con{+q, +rest}:
      +c = Sv.Cmd.read(q)
      +no = {Bo.or.f.l(Sp.Cmd.is_halt(c), Sp.Requests.have_halt(rest), on) : F(Sp.Cmd.is_halt(c))}
      run.idle(rest, Z.Turn.server(Sv.Server.step(sv, c), sv), n, Sp.Cmd.book(c, ds), room, Q.server.goes(sv, c, n, ds, room, g, no), Bo.or.f.r(Sp.Cmd.is_halt(c), Sp.Requests.have_halt(rest), on), server.idle(sv, c, n, ds, g, no, z))

def keep.on(qs: A.List.of(), +ks: Sp.Names(), +ds: Sp.Book(), b: Sp.Requests.keep(qs, ks, ds)) -> F(Sp.Requests.have_halt(qs)):
  match qs:
    case Nil{}: {==}
    case Con{+q, +rest}:
      (no, x) = b
      (_, more) = x
      Bo.or.f.i(Sp.Cmd.is_halt(Sv.Cmd.read(q)), Sp.Requests.have_halt(rest), no, keep.on(rest, ks, Sp.Cmd.book(Sv.Cmd.read(q), ds), more))

# The report
# ----------

def made.of(o: Maybe<&2, Wk.Out<Ob.Obj>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +r: List<&2, Sv.Made>, +ks: Sp.Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book()) ->
  {Sp.Work.is_new(Con{Sv.Made.of(s, k, o), r}, ks, rt, kn, ds) == Bool.and(Bool.not(Had(ks, rt, kn, ds, s, k)), Sp.Work.is_new(r, ks, rt, kn, ds)) : Bool}:
  match o:
    case Some{Wk.Out{Ob.Obj{_, _, _, _}, _, _}}: {==}
    case None{}: {==}

def is.new(hs: List<&2, Nt.Home>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +r: List<&2, Sv.Made>, +ks: Sp.Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book(), q: New(hs, ks, rt, kn, ds), +w: Yes(Sp.Work.is_new(r, ks, rt, kn, ds))) -> Yes(Sp.Work.is_new(Sv.Homes.made(hs, es, r), ks, rt, kn, ds)):
  match hs:
    case Nil{}:
      w
    case Con{Nt.Home.rt{}, +rest}:
      is.new(rest, es, r, ks, rt, kn, ds, q, w)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (a, more) = q
      +o = En.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), s)
      is.new(rest, es, Con{Sv.Made.of(s, k, o), r}, ks, rt, kn, ds, more, (%Equal.sym(Bool, Sp.Work.is_new(Con{Sv.Made.of(s, k, o), r}, ks, rt, kn, ds), Bool.and(Bool.not(Had(ks, rt, kn, ds, s, k)), Sp.Work.is_new(r, ks, rt, kn, ds)), made.of(o, s, k, r, ks, rt, kn, ds)) : Yes(_);
         %Equal.sym(Bool, Had(ks, rt, kn, ds, s, k), False{}, a) : Yes(Bool.and(Bool.not(_), Sp.Work.is_new(r, ks, rt, kn, ds))); w))

# Two compiles
# ------------

def Compiled(+sv: Sc.Server<En.Engine, Lk.Patch>) -> Sc.Server<En.Engine, Lk.Patch>:
  Z.Turn.server(Sv.Server.step(sv, Sc.Cmd.compile{}), sv)

# the engine of a server after a compile of the book ds
def After(+sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book()) -> Data:
  Sigma<&2, &2, Op.Ops(Ob.Obj, Lk.Linked), h => K.P2({Q.Server.engine(sv) == Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n) : En.Engine}, Gw.After(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, Q.Server.engine(Compiled(sv)), n, h, ds))>

def compiled.after(sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds)) -> After(sv, n, ds):
  match sv:
    case Sc.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (+e, w) = y
      (+kept, eb) = w
      (h, (e, (%eb : Gw.After(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(st), ps, rev), Sc.Server{st, rev, ps}), n, h, _);
        %Equal.sym(En.Engine, st, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), e) : Gw.After(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(_), ps, rev), Sc.Server{_, rev, ps}), n, h, Op.book(Ob.Obj, Lk.Linked, h));
        %Equal.sym(En.Engine, Q.Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ps, rev), Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}), Wf.Compiled.engine(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), compile.engine(h, n, rev, ps, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps})) : Gw.After(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, _, n, h, Op.book(Ob.Obj, Lk.Linked, h));
        Wf.compile.after(n, h, Op.book(Ob.Obj, Lk.Linked, h), us, Ls.same.refl(Op.book(Ob.Obj, Lk.Linked, h)), kept))))

# it has the objects of the whole program
def after.had(+st1: En.Engine, +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), a: Gw.After(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, st1, n, h, ds)) -> La.Had(Ob.Obj, Ob.Obj, Lk.Linked, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), st1):
  (+as, x) = a
  (+la, y) = x
  (+pl, z) = y
  (e, d) = z
  %Equal.sym(En.Engine, st1, Gw.Ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), la, pl), e) : La.Had(Ob.Obj, Ob.Obj, Lk.Linked, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), _)
  Gw.had.ended(Ob.Obj, Ob.Obj, Lk.Linked, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), la, pl, d)

def first.had(+sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), a: After(sv, n, ds)) -> La.Had(Ob.Obj, Ob.Obj, Lk.Linked, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Q.Server.engine(Compiled(sv))):
  (+h, x) = a
  (_, b) = x
  after.had(Q.Server.engine(Compiled(sv)), h, n, ds, b)

# st1: the engine after the second compile, h: the operations before it
def after.new(+st1: En.Engine, +h: Op.Ops(Ob.Obj, Lk.Linked), -es: Sp.Book(), +qs: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +kp: Sp.Requests.keep(qs, ks, ds), +had: La.Had(Ob.Obj, Ob.Obj, Lk.Linked, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Q.Server.engine(sv)),
  +e2: {Q.Server.engine(Z.Run(qs, sv)) == Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n) : En.Engine}, z: Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(Z.Run(qs, sv))), a: Gw.After(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, st1, n, h, es)) -> New(Gw.Was(Ob.Obj, Ob.Obj, Lk.Linked, st1), ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds):
  (+as, x) = a
  (+la, y) = x
  (+pl, w) = y
  (e, _) = w
  %Equal.sym(En.Engine, st1, Gw.Ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), la, pl), e) : New(Gw.Was(Ob.Obj, Ob.Obj, Lk.Linked, _), ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds)
  %Equal.sym(List<&2, Nt.Home>, Gw.Was(Ob.Obj, Ob.Obj, Lk.Linked, Gw.Ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), la, pl)), Gw.Now(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n)), Gw.was.ended(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Op.asks(Ob.Obj, Lk.Linked, as, h), n), la, pl)) : New(_, ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds)
  asks.new(as, qs, sv, n, ds, room, g, ks, cl, kp, had, h, e2, (%e2 : Idle(Ob.Obj, Ob.Obj, Lk.Linked, _); z))

def second.new(+qs: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), -es: Sp.Book(), +room: Lc.Room(n), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: Sp.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +kp: Sp.Requests.keep(qs, ks, ds), +had: La.Had(Ob.Obj, Ob.Obj, Lk.Linked, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Q.Server.engine(sv)), z: Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(Z.Run(qs, sv))),
  a: After(Z.Run(qs, sv), n, es)) -> New(Gw.Was(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(Compiled(Z.Run(qs, sv)))), ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds):
  (+h, x) = a
  (e, b) = x
  after.new(Q.Server.engine(Compiled(Z.Run(qs, sv))), h, es, qs, sv, n, ds, room, g, ks, cl, kp, had, e, z, b)

def read.work() -> {Sv.Cmd.read(Sp.Work()) == Sc.Cmd.work{} : Sc.Cmd}:
  {==}

def reply.work(sv: Sc.Server<En.Engine, Lk.Patch>) -> {Sv.Reply.put(Sc.Reply.made{Sv.Engine.made(Q.Server.engine(sv))}) == C.Turn.bytes(Sv.Server.step(sv, Sc.Cmd.work{})) : Sp.Bytes()}:
  match sv:
    case Sc.Server{_, _, _}:
      {==}

# the requests before the last one
def First(before: A.List.of(), edits: A.List.of()) -> A.List.of():
  List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])})

def again.is(+before: A.List.of(), +edits: A.List.of()) -> {List.append(&2, Sp.Bytes(), First(before, edits), [Sp.Work()]) == Sp.Requests.again(before, edits) : A.List.of()}:
  Equal.trans(A.List.of(), List.append(&2, Sp.Bytes(), First(before, edits), [Sp.Work()]), List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()]), [Sp.Work()])}), Sp.Requests.again(before, edits),
    K.app.assoc(Sp.Bytes(), before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, [Sp.Work()]),
    Equal.cong(A.List.of(), A.List.of(), x => List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), x}), List.append(&2, Sp.Bytes(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()]), [Sp.Work()]), List.append(&2, Sp.Bytes(), edits, [Sp.Compile(), Sp.Work()]), K.app.assoc(Sp.Bytes(), edits, [Sp.Compile()], [Sp.Work()])))

# the server then
def first.run(+before: A.List.of(), +edits: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>) -> {Z.Run(First(before, edits), sv) == Compiled(Z.Run(edits, Compiled(Z.Run(before, sv)))) : Sc.Server<En.Engine, Lk.Patch>}:
  %Equal.sym(Sc.Server<En.Engine, Lk.Patch>, Z.Run(First(before, edits), sv), Z.Run(Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, Z.Run(before, sv)), Q.run.app(before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, sv)) : {_ == Compiled(Z.Run(edits, Compiled(Z.Run(before, sv)))) : Sc.Server<En.Engine, Lk.Patch>}
  Q.run.app(edits, [Sp.Compile()], Compiled(Z.Run(before, sv)))

# no halt among them
def first.on(+before: A.List.of(), +edits: A.List.of(), +on: F(Sp.Requests.have_halt(before)), +ne: F(Sp.Requests.have_halt(edits))) -> F(Sp.Requests.have_halt(First(before, edits))):
  Q.app.on(before, Con{Sp.Compile(), List.append(&2, Sp.Bytes(), edits, [Sp.Compile()])}, on, Q.app.on(edits, [Sp.Compile()], ne, {==}))

# the server and its book after the first compile
def compiled.goes(+sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +room: Lc.Room(n), g: Q.Goes(Q.Server.engine(sv), n, ds)) -> Q.Goes(Q.Server.engine(Compiled(sv)), n, ds):
  Q.server.goes(sv, Sc.Cmd.compile{}, n, ds, room, g, {==})

# what the law says of the reply l
def Told(+l: Sp.Bytes(), +n: Op.Seed<Ob.Obj>, +ks: Sp.Names(), +b: Sp.Book()) -> Data:
  Sigma<&2, &2, List<&2, Sv.Made>, ms => Sigma<&2, &2, {l == Sv.Reply.put(Sc.Reply.made{ms}) : Sp.Bytes()}, _ => {Sp.Work.is_new(ms, ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), b), b) == True{} : Bool}>>

# FACT: any requests but a halt, then C, then requests that keep the group, then C and W
def told(+before: A.List.of(), +edits: A.List.of(), +t: Nat, +sv: Sc.Server<En.Engine, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +room: Lc.Room(n), +on: F(Sp.Requests.have_halt(before)), +ks: Sp.Names(), +ap: Yes(Sp.Book.is_apart(Sp.Requests.book(before, Nil{}), ks)), +kp: Sp.Requests.keep(edits, ks, Sp.Requests.book(before, Nil{})),
  +g0: Q.Goes(Q.Server.engine(sv), n, Nil{}), +z0: Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(sv))) ->
  Told(Sp.Replies.last(A.Answers(Sp.Requests.again(before, edits), Nat.add(Z.Len(Sp.Requests.again(before, edits)), t), sv)), n, ks, Sp.Requests.book(before, Nil{})):
  +b = Sp.Requests.book(before, Nil{})
  +sb = Z.Run(before, sv)
  +gb = {Q.run.goes(before, sv, n, Nil{}, room, g0, on) : Q.Goes(Q.Server.engine(sb), n, b)}
  +s1 = Compiled(sb)
  +g1 = {compiled.goes(sb, n, b, room, gb) : Q.Goes(Q.Server.engine(s1), n, b)}
  +zb = {run.idle(before, sv, n, Nil{}, room, g0, on, z0) : Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(sb))}
  +z1 = {server.idle(sb, Sc.Cmd.compile{}, n, b, gb, {==}, zb) : Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(s1))}
  +ne = {keep.on(edits, ks, b, kp) : F(Sp.Requests.have_halt(edits))}
  +s2 = Z.Run(edits, s1)
  +g2 = {Q.run.goes(edits, s1, n, b, room, g1, ne) : Q.Goes(Q.Server.engine(s2), n, Sp.Requests.book(edits, b))}
  +z2 = {run.idle(edits, s1, n, b, room, g1, ne, z1) : Idle(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(s2))}
  +s3 = Compiled(s2)
  +ms = Sv.Engine.made(Q.Server.engine(s3))
  +xs = First(before, edits)
  +lw = {second.new(edits, s1, n, b, Sp.Requests.book(edits, b), room, g1, ks, closed.of(ks, ks, b, ap, St.sub.refl(ks)), kp, first.had(sb, n, b, compiled.after(sb, n, b, gb)), z2, compiled.after(s2, n, Sp.Requests.book(edits, b), g2)) : New(Gw.Was(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(s3)), ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), b), b)}
  %again.is(before, edits) : Told(Sp.Replies.last(A.Answers(_, Nat.add(Z.Len(_), t), sv)), n, ks, b)
  %Equal.sym(Sp.Bytes(), Sp.Replies.last(A.Answers(List.append(&2, Sp.Bytes(), xs, [Sp.Work()]), Nat.add(Z.Len(List.append(&2, Sp.Bytes(), xs, [Sp.Work()])), t), sv)), C.Turn.bytes(Sv.Server.step(Z.Run(xs, sv), Sv.Cmd.read(Sp.Work()))),
      Q.last.reply(xs, Sp.Work(), t, sv, first.on(before, edits, on, ne))) : Told(_, n, ks, b)
  %Equal.sym(Sc.Server<En.Engine, Lk.Patch>, Z.Run(xs, sv), s3, first.run(before, edits, sv)) : Told(C.Turn.bytes(Sv.Server.step(_, Sv.Cmd.read(Sp.Work()))), n, ks, b)
  %Equal.sym(Sc.Cmd, Sv.Cmd.read(Sp.Work()), Sc.Cmd.work{}, read.work()) : Told(C.Turn.bytes(Sv.Server.step(s3, _)), n, ks, b)
  %reply.work(s3) : Told(_, n, ks, b)
  (ms, ({==}, is.new(Gw.Was(Ob.Obj, Ob.Obj, Lk.Linked, Q.Server.engine(s3)), En.Engine.entries(Q.Server.engine(s3)), Nil{}, ks, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), b), b, lw, {==})))
