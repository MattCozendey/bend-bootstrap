# The SPIR-V compile server: a group of defs that nobody touches
# ==============================================================
#
# What untouched.bend says of the WASM server, for the SPIR-V one.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Incremental/impl.bend as Inc
import ../../../Incremental/Engine/core.bend as Co
import ../../../Incremental/Engine/steps.bend as Is
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Incremental/Engine/proofs/moves.bend as Mv
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/law_steps.bend as Ls
import ../../../Incremental/Engine/proofs/facts_spirv.bend as Fs
import ../../../Incremental/Engine/proofs/spirv_after.bend as Wf
import ../../../Targets/Spirv/tuning.bend as Tune
import ../../../Targets/Spirv/Build/impl.bend as C
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../core.bend as Sc
import ../share.bend as Sh
import ../contract.bend as G
import ../spirv.bend as Ss
import ./share.bend as Sh2
import ./spirv_words.bend as W
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Targets/shared/walk.bend as Wk
import ../../../Incremental/Engine/proofs/sets.bend as St
import ../../../Incremental/Engine/proofs/again.bend as Ag
import ../../../Incremental/Engine/proofs/tab_history.bend as Hi
import ../../../Incremental/Engine/proofs/tab_types.bend as Ty
import ../../../Incremental/Engine/proofs/group.bend as Gr
import ../../../Incremental/Engine/proofs/group_move.bend as Gm
import ../../../Incremental/Engine/proofs/group_work.bend as Gw
import ./logs_spirv.bend as Lg
import ./asked_spirv.bend as Q

def Yes(b: Bool) -> Data: {b == True{} : Bool}

def have.is(ks: G.Names(), +k: List<&2, Word(8n)>) -> {G.Names.have(ks, k) == Co.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}: {==}
    case Con{+j, +rest}: Equal.cong(Bool, Bool, x => Bool.or(Sd.Name.is_eq(j, k), x), G.Names.have(rest, k), Co.Names.has(rest, k), have.is(rest, k))

def in.of(+ks: G.Names(), +k: List<&2, Word(8n)>, h: Yes(G.Names.have(ks, k))) -> St.In(ks, k):
  %have.is(ks, k) : Yes(_)
  h

def sub.of(js: G.Names(), +ks: G.Names(), +h: Yes(G.Names.are_in(js, ks))) -> St.Sub(js, ks):
  match js:
    case Nil{}: Unit{}
    case Con{+j, +rest}: (in.of(ks, j, K.and.l(G.Names.have(ks, j), G.Names.are_in(rest, ks), h)), sub.of(rest, ks, K.and.r(G.Names.have(ks, j), G.Names.are_in(rest, ks), h)))

def Defs(ds: G.Book()) -> Nm.Trie<Bk.Def>: Bd.Defs.of(ds)

def core.names(d: Bk.Def) -> {Co.Def.names(Some{Bd.Def.core(d)}) == Bd.Def.names(d) : G.Names()}:
  match d:
    case Bk.Def{_, _, _, _}: {==}

def or.not(a: Bool, -b: Bool, h: Yes(Bool.or(Bool.not(a), b)), g: Yes(a)) -> Yes(b):
  match a:
    case True{}: h
    case False{}: K.ff(Yes(b), g)

def apart.if(b: Bool, +d: Bk.Def, +rest: G.Book(), +ks: G.Names(), +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool}, h: Yes(Bool.or(Bool.not(G.Names.have(ks, Bd.Def.name(d))), G.Names.are_in(Bd.Def.names(d), ks))), i: Yes(G.Names.have(ks, k)), more: St.Sub(Co.Def.names(Nm.Trie.get(Bk.Def, k, Defs(rest))), ks)) ->
  St.Sub(Co.Def.names(Nm.Trie.get(Bk.Def, k, Defs(Con{d, rest}))), ks):
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : St.Sub(Co.Def.names(Nm.Trie.get(Bk.Def, _, Defs(Con{d, rest}))), ks)
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Defs(Con{d, rest})), Some{Bd.Def.core(d)}, Np.get.same(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, Defs(rest))) : St.Sub(Co.Def.names(_), ks)
      %Equal.sym(G.Names(), Co.Def.names(Some{Bd.Def.core(d)}), Bd.Def.names(d), core.names(d)) : St.Sub(_, ks)
      sub.of(Bd.Def.names(d), ks, or.not(G.Names.have(ks, Bd.Def.name(d)), G.Names.are_in(Bd.Def.names(d), ks), h, (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d), k, Np.name.eq(Bd.Def.name(d), k, e)) : Yes(G.Names.have(ks, _)); i)))
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Defs(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Defs(rest)), Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{Bd.Def.core(d)}, Defs(rest), Np.name.sym(Bd.Def.name(d), k, e))) : St.Sub(Co.Def.names(_), ks)
      more

def apart.at(ds: G.Book(), +ks: G.Names(), +k: List<&2, Word(8n)>, +a: Yes(G.Book.is_apart(ds, ks)), +i: Yes(G.Names.have(ks, k))) -> St.Sub(Co.Def.names(Nm.Trie.get(Bk.Def, k, Defs(ds))), ks):
  match ds:
    case Nil{}: Unit{}
    case Con{+d, +rest}:
      +x = Bool.or(Bool.not(G.Names.have(ks, Bd.Def.name(d))), G.Names.are_in(Bd.Def.names(d), ks))
      apart.if(Sd.Name.is_eq(Bd.Def.name(d), k), d, rest, ks, k, {==}, K.and.l(x, G.Book.is_apart(rest, ks), a), i, apart.at(rest, ks, k, K.and.r(x, G.Book.is_apart(rest, ks), a), i))

def have.of(+ks: G.Names(), +k: List<&2, Word(8n)>, h: St.In(ks, k)) -> Yes(G.Names.have(ks, k)):
  %Equal.sym(Bool, G.Names.have(ks, k), Co.Names.has(ks, k), have.is(ks, k)) : Yes(_)
  h

def closed.of(js: G.Names(), +ks: G.Names(), +ds: G.Book(), +a: Yes(G.Book.is_apart(ds, ks)), s: St.Sub(js, ks)) -> Gr.Closed(js, ks, Defs(ds)):
  match js:
    case Nil{}: Unit{}
    case Con{+j, +rest}:
      (i, r) = s
      (apart.at(ds, ks, j, a, have.of(ks, j, i)), closed.of(rest, ks, ds, a, r))

def closed.run(js: G.Names(), +ks: G.Names(), +h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, c: Gr.Closed(js, ks, Defs(Op.book(Es.Obj(), Ed.Linked, h)))) -> Gr.Closed(js, ks, Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))):
  match js:
    case Nil{}: Unit{}
    case Con{+j, +rest}:
      (a, r) = c
      ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(Es.Obj(), Ed.Linked, h))), La.the_defs(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, n, h, Op.book(Es.Obj(), Ed.Linked, h), Ls.same.refl(Op.book(Es.Obj(), Ed.Linked, h)), j)) : St.Sub(Co.Def.names(_), ks); a), closed.run(rest, ks, h, n, r))

def closed.keeps(js: G.Names(), +ks: G.Names(), +ds: G.Book(), +es: G.Book(), c: Gr.Closed(js, ks, Defs(ds)), b: G.Book.keeps(js, ds, es)) -> Gr.Closed(js, ks, Defs(es)):
  match js:
    case Nil{}: Unit{}
    case Con{+j, +rest}:
      (a, r) = c
      (e, f) = b
      ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Defs(es)), Nm.Trie.get(Bk.Def, j, Defs(ds)), e) : St.Sub(Co.Def.names(_), ks); a), closed.keeps(rest, ks, ds, es, r, f))

def stay.of(js: G.Names(), +h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, +m: Mv.Move, b: G.Book.keeps(js, Op.book(Es.Obj(), Ed.Linked, h), Op.book(Es.Obj(), Ed.Linked, Con{Op.Op.move{m}, h}))) -> Gm.Stay(js, Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)), Mv.Move.defs(Ed.Runtime, Es.Obj(), Ed.Linked, m, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))):
  match js:
    case Nil{}: Unit{}
    case Con{+j, +rest}:
      (e, f) = b
      +g = {Con{Op.Op.move{m}, h} : Op.Ops(Es.Obj(), Ed.Linked)}
      (Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Mv.Move.defs(Ed.Runtime, Es.Obj(), Ed.Linked, m, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(Es.Obj(), Ed.Linked, g))), Nm.Trie.get(Bk.Def, j, Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))), La.the_defs(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, n, g, Op.book(Es.Obj(), Ed.Linked, g), Ls.same.refl(Op.book(Es.Obj(), Ed.Linked, g)), j),
        Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Defs(Op.book(Es.Obj(), Ed.Linked, g))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(Es.Obj(), Ed.Linked, h))), Nm.Trie.get(Bk.Def, j, Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))), e, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))), Nm.Trie.get(Bk.Def, j, Defs(Op.book(Es.Obj(), Ed.Linked, h))), La.the_defs(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, n, h, Op.book(Es.Obj(), Ed.Linked, h), Ls.same.refl(Op.book(Es.Obj(), Ed.Linked, h)), j)))),
        stay.of(rest, h, n, m, f))

def F(b: Bool) -> Data: {b == False{} : Bool}

def Side(+h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, +ks: G.Names(), +s: Nt.Side, +k: List<&2, Word(8n)>) -> Data:
  K.P2(St.In(ks, k), Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), s, k))

def keeps.found(js: G.Names(), +ds: G.Book(), +es: G.Book(), b: G.Book.keeps(js, ds, es)) -> {G.Book.found(es) == G.Book.found(ds) : Bool}:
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

def same.of(+m: Mv.Move, +h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, f: {G.Book.found(Op.book(Es.Obj(), Ed.Linked, Con{Op.Op.move{m}, h})) == G.Book.found(Op.book(Es.Obj(), Ed.Linked, h)) : Bool}) -> {Ag.Same(Ed.Runtime, Es.Obj(), Ed.Linked, m, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)) == True{} : Bool}:
  +g = {Con{Op.Op.move{m}, h} : Op.Ops(Es.Obj(), Ed.Linked)}
  +fh = Bd.Known.found(Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)))
  is_eq.of(Ag.Fd(Ed.Runtime, Es.Obj(), Ed.Linked, m, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)), fh, Equal.trans(Bool, Ag.Fd(Ed.Runtime, Es.Obj(), Ed.Linked, m, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)), G.Book.found(Op.book(Es.Obj(), Ed.Linked, g)), fh, Ty.found.fresh(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n, 0n, Op.book(Es.Obj(), Ed.Linked, g), Ls.same.refl(Op.book(Es.Obj(), Ed.Linked, g))),
      Equal.trans(Bool, G.Book.found(Op.book(Es.Obj(), Ed.Linked, g)), G.Book.found(Op.book(Es.Obj(), Ed.Linked, h)), fh, f, Equal.sym(Bool, fh, G.Book.found(Op.book(Es.Obj(), Ed.Linked, h)), Ty.found.fresh(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n, 0n, Op.book(Es.Obj(), Ed.Linked, h), Ls.same.refl(Op.book(Es.Obj(), Ed.Linked, h)))))))

def move.keeps(+m: Mv.Move, +h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, +ks: G.Names(), +cl: Gr.Closed(ks, ks, Defs(Op.book(Es.Obj(), Ed.Linked, h))), b: G.Book.keeps(ks, Op.book(Es.Obj(), Ed.Linked, h), Op.book(Es.Obj(), Ed.Linked, Con{Op.Op.move{m}, h})), +s: Nt.Side, +k: List<&2, Word(8n)>, p: Side(h, n, ks, s, k)) -> Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)), s, k):
  (+i, q) = p
  +b2 = b
  Gw.present.move(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n, m, ks, closed.run(ks, ks, h, n, cl), stay.of(ks, h, n, m, b2), same.of(m, h, n, keeps.found(ks, Op.book(Es.Obj(), Ed.Linked, h), Op.book(Es.Obj(), Ed.Linked, Con{Op.Op.move{m}, h}), b2)), k, i, s, q)

def side.has(-h: Op.Ops(Es.Obj(), Ed.Linked), -n: Op.Seed<Ed.Runtime>, -ks: G.Names(), -s: Nt.Side, -k: List<&2, Word(8n)>, p: Side(h, n, ks, s, k)) -> Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), s, k):
  (_, q) = p
  q

def after.keeps(+st1: Es.Engine(), +h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, a: Gw.After(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, st1, n, h, ds), p: Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), s, k)) -> Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, st1, s, k):
  (+as, x) = a
  (+la, y) = x
  (+pl, z) = y
  (e, _) = z
  %Equal.sym(Es.Engine(), st1, Gw.Ended(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), la, pl), e) : Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, _, s, k)
  Gw.present.ended(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), la, pl, s, k, Gw.present.asks(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, as, h, n, s, k, p))

def compile.engine(+h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, +rev: U32, +ps: W.Pending(), +sv: W.Server()) -> {Q.Turn.engine(Ss.Server.compiled(Es.Engine.compile(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)), ps, rev), sv) == Wf.Compiled.engine(Es.Engine.compile(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))) : Es.Engine()}:
  Q.compiled.engine(Es.Engine.compile(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)), ps, rev, sv)

def step.keeps(k: Sc.Cmd, +rev: U32, +ps: W.Pending(), +h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, +us: Tn.Turns(Ed.Runtime, Es.Obj()), +kept: La.Kept(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, n, h, us), +ks: G.Names(), +cl: Gr.Closed(ks, ks, Defs(Op.book(Es.Obj(), Ed.Linked, h))), no: F(G.Cmd.is_halt(k)), b: G.Book.keeps(ks, Op.book(Es.Obj(), Ed.Linked, h), G.Cmd.book(k, Op.book(Es.Obj(), Ed.Linked, h))), +s: Nt.Side, +j: List<&2, Word(8n)>, +p: Side(h, n, ks, s, j)) ->
  Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Turn.engine(Ss.Server.step(Sc.Server{Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps}, k), Sc.Server{Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps}), s, j):
  Q.step.engine(st2 => ds2 => G.Book.keeps(ks, Op.book(Es.Obj(), Ed.Linked, h), ds2) -> Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, st2, s, j), k, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps, Op.book(Es.Obj(), Ed.Linked, h), no, _ => side.has(h, n, ks, s, j, p), +m => b2 => move.keeps(m, h, n, ks, cl, (%Equal.sym(G.Book(), Op.book(Es.Obj(), Ed.Linked, Con{Op.Op.move{m}, h}), Q.Move.book(m, Op.book(Es.Obj(), Ed.Linked, h)), Q.move.book.is(Es.Obj(), Ed.Linked, m, h)) : G.Book.keeps(ks, Op.book(Es.Obj(), Ed.Linked, h), _); b2), s, j, p), _ => (after.keeps(Wf.Compiled.engine(Es.Engine.compile(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))), h, n, Op.book(Es.Obj(), Ed.Linked, h), s, j, Wf.compile.after(n, h, Op.book(Es.Obj(), Ed.Linked, h), us, Ls.same.refl(Op.book(Es.Obj(), Ed.Linked, h)), kept), side.has(h, n, ks, s, j, p))))(b)

def server.keeps(sv: W.Server(), +k: Sc.Cmd, +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: G.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), no: F(G.Cmd.is_halt(k)), b: G.Book.keeps(ks, ds, G.Cmd.book(k, ds)), +s: Nt.Side, +j: List<&2, Word(8n)>, +i: St.In(ks, j), p: Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(sv), s, j)) ->
  Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Turn.engine(Ss.Server.step(sv, k), sv), s, j):
  match sv:
    case Sc.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (+e, z) = y
      (+kept, eb0) = z
      +eb = {eb0 : {Op.book(Es.Obj(), Ed.Linked, h) == ds : G.Book()}}
      %Equal.sym(Es.Engine(), st, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), e) : Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Turn.engine(Ss.Server.step(Sc.Server{_, rev, ps}, k), Sc.Server{_, rev, ps}), s, j)
      +q = Equal.sym(G.Book(), Op.book(Es.Obj(), Ed.Linked, h), ds, eb)
      step.keeps(k, rev, ps, h, n, us, kept, ks, (%q : Gr.Closed(ks, ks, Defs(_)); cl), no, (%q : G.Book.keeps(ks, _, G.Cmd.book(k, _)); b), s, j, (i, (%e : Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, _, s, j); p)))

def run.keeps(qs: W.List.of(), +sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: G.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), b: G.Requests.keep(qs, ks, ds), +s: Nt.Side, +j: List<&2, Word(8n)>, +i: St.In(ks, j), p: Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(sv), s, j)) ->
  Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(W.Run(qs, sv)), s, j):
  match qs:
    case Nil{}: p
    case Con{+q, +rest}:
      (+no, x) = b
      (+here, more) = x
      +c = Sc.Cmd.read(q)
      run.keeps(rest, W.Turn.server(Ss.Server.step(sv, c), sv), n, G.Cmd.book(c, ds), Q.server.goes(sv, c, n, ds, g, no), ks, closed.keeps(ks, ks, ds, G.Cmd.book(c, ds), cl, here), more, s, j, i, server.keeps(sv, c, n, ds, g, ks, cl, no, here, s, j, i, p))

def Had(+ks: G.Names(), +rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>) -> Bool:
  Bool.and(G.Names.have(ks, k), W.Program.has(Nt.Home.def{s, k}, rt, kn, ds))

def New(hs: List<&2, Nt.Home>, +ks: G.Names(), +rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book()) -> Data:
  match hs:
    case Nil{}: Unit
    case Con{Nt.Home.def{+s, +k}, rest}: K.P2(F(Had(ks, rt, kn, ds, s, k)), New(rest, ks, rt, kn, ds))
    case Con{Nt.Home.rt{}, rest}: New(rest, ks, rt, kn, ds)

def had.name(+ks: G.Names(), +rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: Yes(Had(ks, rt, kn, ds, s, k))) -> {G.Names.have(ks, k) == True{} : Bool}:
  K.and.l(G.Names.have(ks, k), W.Program.has(Nt.Home.def{s, k}, rt, kn, ds), e)

def had.prog(+ks: G.Names(), +rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: Yes(Had(ks, rt, kn, ds, s, k))) -> {W.Program.has(Nt.Home.def{s, k}, rt, kn, ds) == True{} : Bool}:
  K.and.r(G.Names.have(ks, k), W.Program.has(Nt.Home.def{s, k}, rt, kn, ds), e)

def still(+qs: W.List.of(), +sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: G.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +b: G.Requests.keep(qs, ks, ds), +had: La.Had(Ed.Runtime, Es.Obj(), Ed.Linked, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Q.Server.engine(sv)), +s: Nt.Side, +k: List<&2, Word(8n)>,
  +e: Yes(Had(ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k))) -> Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(W.Run(qs, sv)), s, k):
  +h = {Nt.Home.def{s, k} : Nt.Home}
  run.keeps(qs, sv, n, ds, g, ks, cl, b, s, k, in.of(ks, k, had.name(ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k, e)), Lg.has.object(n, Op.Seed.fuel(Ed.Runtime, n), ds, h, Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(sv), s, k), had.prog(ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k, e), +o => x => (o, Gw.had.at(Ed.Runtime, Es.Obj(), Ed.Linked, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), h, o, x, Q.Server.engine(sv), had))))

def new.side(b: Bool, +qs: W.List.of(), +sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: G.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +kp: G.Requests.keep(qs, ks, ds), +had: La.Had(Ed.Runtime, Es.Obj(), Ed.Linked, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Q.Server.engine(sv)),
  +h: Op.Ops(Es.Obj(), Ed.Linked), +e2: {Q.Server.engine(W.Run(qs, sv)) == Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n) : Es.Engine()}, +as: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +z: {Co.Entry.out(Es.Obj(), Ag.Entry.at(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), k), s) == None{} : Maybe<&2, Wk.Out<Es.Obj()>>}, e: {Had(ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k) == b : Bool}) -> F(b):
  match b:
    case False{}: {==}
    case True{}: Gw.absent(Ed.Runtime, Es.Obj(), Ed.Linked, F(True{}), Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), s, k, z, Gw.present.asks(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, as, h, n, s, k, (%e2 : Gw.Present(Ed.Runtime, Es.Obj(), Ed.Linked, _, s, k); still(qs, sv, n, ds, g, ks, cl, kp, had, s, k, e))))

def asks.new(as: List<&2, Nt.Home>, +qs: W.List.of(), +sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: G.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +kp: G.Requests.keep(qs, ks, ds), +had: La.Had(Ed.Runtime, Es.Obj(), Ed.Linked, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Q.Server.engine(sv)),
  +h: Op.Ops(Es.Obj(), Ed.Linked), +e2: {Q.Server.engine(W.Run(qs, sv)) == Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n) : Es.Engine()}, idle: {Gw.Now(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)) == Nil{} : List<&2, Nt.Home>}) -> New(Gw.Now(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n)), ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds):
  match as:
    case Nil{}:
      %Equal.sym(List<&2, Nt.Home>, Gw.Now(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)), Nil{}, idle) : New(_, ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds)
      Unit{}
    case Con{Nt.Home.rt{}, +rest}:
      asks.new(rest, qs, sv, n, ds, g, ks, cl, kp, had, h, e2, idle)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      +st = Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, rest, h), n)
      +rt = Op.Seed.runtime(Ed.Runtime, n)
      +ih = {asks.new(rest, qs, sv, n, ds, g, ks, cl, kp, had, h, e2, idle) : New(Gw.Now(Ed.Runtime, Es.Obj(), Ed.Linked, st), ks, rt, Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds)}
      Hi.made.case(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, x => New(Gw.Now(Ed.Runtime, Es.Obj(), Ed.Linked, x), ks, rt, Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds), s, k, st, ih, +o => f => +z => (%Equal.sym(List<&2, Nt.Home>, Gw.Now(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.keep(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Bodies.homes, o, s, k, st)), Con{Nt.Home.def{s, k}, Gw.Now(Ed.Runtime, Es.Obj(), Ed.Linked, st)}, Gw.now.keep(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Bodies.homes, o, s, k, st)) : New(_, ks, rt, Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds);
          (new.side(Had(ks, rt, Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k), qs, sv, n, ds, g, ks, cl, kp, had, h, e2, rest, s, k, z, {==}), ih)))

def Idle(-R: Data, -O: Data, -L: Data, +st: Co.Engine<R, O, L>) -> Data: {Gw.Now(R, O, L, st) == Nil{} : List<&2, Nt.Home>}

def move.idle(+m: Mv.Move, +st: Es.Engine(), z: Idle(Ed.Runtime, Es.Obj(), Ed.Linked, st)) -> Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, st)):
  Equal.trans(List<&2, Nt.Home>, Gw.Now(Ed.Runtime, Es.Obj(), Ed.Linked, Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, st)), Gw.Now(Ed.Runtime, Es.Obj(), Ed.Linked, st), Nil{}, Gw.now.move(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, st), z)

def after.idle(+st1: Es.Engine(), +h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), a: Gw.After(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, st1, n, h, ds)) -> Idle(Ed.Runtime, Es.Obj(), Ed.Linked, st1):
  (+as, x) = a
  (+la, y) = x
  (+pl, z) = y
  (e, _) = z
  %Equal.sym(Es.Engine(), st1, Gw.Ended(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), la, pl), e) : Idle(Ed.Runtime, Es.Obj(), Ed.Linked, _)
  Gw.now.ended(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), la, pl)

def step.idle(k: Sc.Cmd, +rev: U32, +ps: W.Pending(), +h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, +us: Tn.Turns(Ed.Runtime, Es.Obj()), +kept: La.Kept(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, n, h, us), no: F(G.Cmd.is_halt(k)), +z: Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))) -> Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Turn.engine(Ss.Server.step(Sc.Server{Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps}, k), Sc.Server{Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps})):
  Q.step.engine(st2 => _ => Idle(Ed.Runtime, Es.Obj(), Ed.Linked, st2), k, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps, Op.book(Es.Obj(), Ed.Linked, h), no, z, +m => move.idle(m, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), z), (after.idle(Wf.Compiled.engine(Es.Engine.compile(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))), h, n, Op.book(Es.Obj(), Ed.Linked, h), Wf.compile.after(n, h, Op.book(Es.Obj(), Ed.Linked, h), us, Ls.same.refl(Op.book(Es.Obj(), Ed.Linked, h)), kept))))

def server.idle(sv: W.Server(), +k: Sc.Cmd, +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds), no: F(G.Cmd.is_halt(k)), z: Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(sv))) -> Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Turn.engine(Ss.Server.step(sv, k), sv)):
  match sv:
    case Sc.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (+e, w) = y
      (+kept, _) = w
      %Equal.sym(Es.Engine(), st, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), e) : Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Turn.engine(Ss.Server.step(Sc.Server{_, rev, ps}, k), Sc.Server{_, rev, ps}))
      step.idle(k, rev, ps, h, n, us, kept, no, (%e : Idle(Ed.Runtime, Es.Obj(), Ed.Linked, _); z))

def run.idle(qs: W.List.of(), +sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +g: Q.Goes(Q.Server.engine(sv), n, ds), +on: F(G.Requests.have_halt(qs)), z: Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(sv))) -> Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(W.Run(qs, sv))):
  match qs:
    case Nil{}: z
    case Con{+q, +rest}:
      +c = Sc.Cmd.read(q)
      +no = {Bo.or.f.l(G.Cmd.is_halt(c), G.Requests.have_halt(rest), on) : F(G.Cmd.is_halt(c))}
      run.idle(rest, W.Turn.server(Ss.Server.step(sv, c), sv), n, G.Cmd.book(c, ds), Q.server.goes(sv, c, n, ds, g, no), Bo.or.f.r(G.Cmd.is_halt(c), G.Requests.have_halt(rest), on), server.idle(sv, c, n, ds, g, no, z))

def keep.on(qs: W.List.of(), +ks: G.Names(), +ds: G.Book(), b: G.Requests.keep(qs, ks, ds)) -> F(G.Requests.have_halt(qs)):
  match qs:
    case Nil{}: {==}
    case Con{+q, +rest}:
      (no, x) = b
      (_, more) = x
      Bo.or.f.i(G.Cmd.is_halt(Sc.Cmd.read(q)), G.Requests.have_halt(rest), no, keep.on(rest, ks, G.Cmd.book(Sc.Cmd.read(q), ds), more))

def made.of(o: Maybe<&2, Wk.Out<Es.Obj()>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +r: List<&2, Sc.Made>, +ks: G.Names(), +rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book()) ->
  {W.Work.is_new(Con{W.Made.of(s, k, o), r}, ks, rt, kn, ds) == Bool.and(Bool.not(Had(ks, rt, kn, ds, s, k)), W.Work.is_new(r, ks, rt, kn, ds)) : Bool}:
  match o:
    case Some{Wk.Out{_, _, _}}: {==}
    case None{}: {==}

def is.new(hs: List<&2, Nt.Home>, +es: Nm.Trie<Co.Entry<Es.Obj()>>, +r: List<&2, Sc.Made>, +ks: G.Names(), +rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book(), q: New(hs, ks, rt, kn, ds), +w: Yes(W.Work.is_new(r, ks, rt, kn, ds))) -> Yes(W.Work.is_new(W.Homes.made(hs, es, r), ks, rt, kn, ds)):
  match hs:
    case Nil{}:
      w
    case Con{Nt.Home.rt{}, +rest}:
      is.new(rest, es, r, ks, rt, kn, ds, q, w)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      (a, more) = q
      +o = Co.Entry.out(Es.Obj(), Nm.Trie.get(Co.Entry<Es.Obj()>, k, es), s)
      is.new(rest, es, Con{W.Made.of(s, k, o), r}, ks, rt, kn, ds, more, (%Equal.sym(Bool, W.Work.is_new(Con{W.Made.of(s, k, o), r}, ks, rt, kn, ds), Bool.and(Bool.not(Had(ks, rt, kn, ds, s, k)), W.Work.is_new(r, ks, rt, kn, ds)), made.of(o, s, k, r, ks, rt, kn, ds)) : Yes(_);
         %Equal.sym(Bool, Had(ks, rt, kn, ds, s, k), False{}, a) : Yes(Bool.and(Bool.not(_), W.Work.is_new(r, ks, rt, kn, ds))); w))

def Compiled(+sv: W.Server()) -> W.Server():
  W.Turn.server(Ss.Server.step(sv, Sc.Cmd.compile{}), sv)

def After(+sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book()) -> Data:
  Sigma<&2, &2, Op.Ops(Es.Obj(), Ed.Linked), h => K.P2({Q.Server.engine(sv) == Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n) : Es.Engine()}, Gw.After(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, Q.Server.engine(Compiled(sv)), n, h, ds))>

def compiled.after(sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds)) -> After(sv, n, ds):
  match sv:
    case Sc.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (+e, w) = y
      (+kept, eb) = w
      (h, (e, (%eb : Gw.After(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, Q.Turn.engine(Ss.Server.compiled(Es.Engine.compile(st), ps, rev), Sc.Server{st, rev, ps}), n, h, _);
        %Equal.sym(Es.Engine(), st, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), e) : Gw.After(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, Q.Turn.engine(Ss.Server.compiled(Es.Engine.compile(_), ps, rev), Sc.Server{_, rev, ps}), n, h, Op.book(Es.Obj(), Ed.Linked, h));
        %Equal.sym(Es.Engine(), Q.Turn.engine(Ss.Server.compiled(Es.Engine.compile(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)), ps, rev), Sc.Server{Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps}), Wf.Compiled.engine(Es.Engine.compile(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n))), compile.engine(h, n, rev, ps, Sc.Server{Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps})) : Gw.After(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, _, n, h, Op.book(Es.Obj(), Ed.Linked, h));
        Wf.compile.after(n, h, Op.book(Es.Obj(), Ed.Linked, h), us, Ls.same.refl(Op.book(Es.Obj(), Ed.Linked, h)), kept))))

def after.had(+st1: Es.Engine(), +h: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), a: Gw.After(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, st1, n, h, ds)) -> La.Had(Ed.Runtime, Es.Obj(), Ed.Linked, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), st1):
  (+as, x) = a
  (+la, y) = x
  (+pl, z) = y
  (e, d) = z
  %Equal.sym(Es.Engine(), st1, Gw.Ended(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), la, pl), e) : La.Had(Ed.Runtime, Es.Obj(), Ed.Linked, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), _)
  Gw.had.ended(Ed.Runtime, Es.Obj(), Ed.Linked, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), la, pl, d)

def first.had(+sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), a: After(sv, n, ds)) -> La.Had(Ed.Runtime, Es.Obj(), Ed.Linked, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Q.Server.engine(Compiled(sv))):
  (+h, x) = a
  (_, b) = x
  after.had(Q.Server.engine(Compiled(sv)), h, n, ds, b)

def after.new(+st1: Es.Engine(), +h: Op.Ops(Es.Obj(), Ed.Linked), -es: G.Book(), +qs: W.List.of(), +sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: G.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +kp: G.Requests.keep(qs, ks, ds), +had: La.Had(Ed.Runtime, Es.Obj(), Ed.Linked, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Q.Server.engine(sv)),
  +e2: {Q.Server.engine(W.Run(qs, sv)) == Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n) : Es.Engine()}, z: Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(W.Run(qs, sv))), a: Gw.After(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, st1, n, h, es)) -> New(Gw.Was(Ed.Runtime, Es.Obj(), Ed.Linked, st1), ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds):
  (+as, x) = a
  (+la, y) = x
  (+pl, w) = y
  (e, _) = w
  %Equal.sym(Es.Engine(), st1, Gw.Ended(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), la, pl), e) : New(Gw.Was(Ed.Runtime, Es.Obj(), Ed.Linked, _), ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds)
  %Equal.sym(List<&2, Nt.Home>, Gw.Was(Ed.Runtime, Es.Obj(), Ed.Linked, Gw.Ended(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), la, pl)), Gw.Now(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n)), Gw.was.ended(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Op.asks(Es.Obj(), Ed.Linked, as, h), n), la, pl)) : New(_, ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds)
  asks.new(as, qs, sv, n, ds, g, ks, cl, kp, had, h, e2, (%e2 : Idle(Ed.Runtime, Es.Obj(), Ed.Linked, _); z))

def second.new(+qs: W.List.of(), +sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), -es: G.Book(), +g: Q.Goes(Q.Server.engine(sv), n, ds), +ks: G.Names(), +cl: Gr.Closed(ks, ks, Defs(ds)), +kp: G.Requests.keep(qs, ks, ds), +had: La.Had(Ed.Runtime, Es.Obj(), Ed.Linked, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Q.Server.engine(sv)), z: Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(W.Run(qs, sv))),
  a: After(W.Run(qs, sv), n, es)) -> New(Gw.Was(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(Compiled(W.Run(qs, sv)))), ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds):
  (+h, x) = a
  (e, b) = x
  after.new(Q.Server.engine(Compiled(W.Run(qs, sv))), h, es, qs, sv, n, ds, g, ks, cl, kp, had, e, z, b)

def read.work() -> {Sc.Cmd.read(G.Work()) == Sc.Cmd.work{} : Sc.Cmd}:
  {==}

def reply.work(sv: W.Server()) -> {W.Reply.put(Sc.Reply.made{Ss.Engine.made(Q.Server.engine(sv))}) == W.Turn.bytes(Ss.Server.step(sv, Sc.Cmd.work{})) : G.Bytes()}:
  match sv:
    case Sc.Server{_, _, _}:
      {==}

def First(before: W.List.of(), edits: W.List.of()) -> W.List.of():
  List.append(&2, G.Bytes(), before, Con{G.Compile(), List.append(&2, G.Bytes(), edits, [G.Compile()])})

def again.is(+before: W.List.of(), +edits: W.List.of()) -> {List.append(&2, G.Bytes(), First(before, edits), [G.Work()]) == G.Requests.again(before, edits) : W.List.of()}:
  Equal.trans(W.List.of(), List.append(&2, G.Bytes(), First(before, edits), [G.Work()]), List.append(&2, G.Bytes(), before, Con{G.Compile(), List.append(&2, G.Bytes(), List.append(&2, G.Bytes(), edits, [G.Compile()]), [G.Work()])}), G.Requests.again(before, edits),
    K.app.assoc(G.Bytes(), before, Con{G.Compile(), List.append(&2, G.Bytes(), edits, [G.Compile()])}, [G.Work()]),
    Equal.cong(W.List.of(), W.List.of(), x => List.append(&2, G.Bytes(), before, Con{G.Compile(), x}), List.append(&2, G.Bytes(), List.append(&2, G.Bytes(), edits, [G.Compile()]), [G.Work()]), List.append(&2, G.Bytes(), edits, [G.Compile(), G.Work()]), K.app.assoc(G.Bytes(), edits, [G.Compile()], [G.Work()])))

def first.run(+before: W.List.of(), +edits: W.List.of(), +sv: W.Server()) -> {W.Run(First(before, edits), sv) == Compiled(W.Run(edits, Compiled(W.Run(before, sv)))) : W.Server()}:
  %Equal.sym(W.Server(), W.Run(First(before, edits), sv), W.Run(Con{G.Compile(), List.append(&2, G.Bytes(), edits, [G.Compile()])}, W.Run(before, sv)), Q.run.app(before, Con{G.Compile(), List.append(&2, G.Bytes(), edits, [G.Compile()])}, sv)) : {_ == Compiled(W.Run(edits, Compiled(W.Run(before, sv)))) : W.Server()}
  Q.run.app(edits, [G.Compile()], Compiled(W.Run(before, sv)))

def first.on(+before: W.List.of(), +edits: W.List.of(), +on: F(G.Requests.have_halt(before)), +ne: F(G.Requests.have_halt(edits))) -> F(G.Requests.have_halt(First(before, edits))):
  Q.app.on(before, Con{G.Compile(), List.append(&2, G.Bytes(), edits, [G.Compile()])}, on, Q.app.on(edits, [G.Compile()], ne, {==}))

def compiled.goes(+sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), g: Q.Goes(Q.Server.engine(sv), n, ds)) -> Q.Goes(Q.Server.engine(Compiled(sv)), n, ds):
  Q.server.goes(sv, Sc.Cmd.compile{}, n, ds, g, {==})

def Told(+l: G.Bytes(), +n: Op.Seed<Ed.Runtime>, +ks: G.Names(), +b: G.Book()) -> Data:
  Sigma<&2, &2, List<&2, Sc.Made>, ms => Sigma<&2, &2, {l == W.Reply.put(Sc.Reply.made{ms}) : G.Bytes()}, _ => {W.Work.is_new(ms, ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), b), b) == True{} : Bool}>>

def told(+before: W.List.of(), +edits: W.List.of(), +t: Nat, +sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +on: F(G.Requests.have_halt(before)), +ks: G.Names(), +ap: Yes(G.Book.is_apart(G.Requests.book(before, Nil{}), ks)), +kp: G.Requests.keep(edits, ks, G.Requests.book(before, Nil{})),
  +g0: Q.Goes(Q.Server.engine(sv), n, Nil{}), +z0: Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(sv))) ->
  Told(G.Replies.last(W.Answers(G.Requests.again(before, edits), Nat.add(W.Len(G.Requests.again(before, edits)), t), sv)), n, ks, G.Requests.book(before, Nil{})):
  +b = G.Requests.book(before, Nil{})
  +sb = W.Run(before, sv)
  +gb = {Q.run.goes(before, sv, n, Nil{}, g0, on) : Q.Goes(Q.Server.engine(sb), n, b)}
  +s1 = Compiled(sb)
  +g1 = {compiled.goes(sb, n, b, gb) : Q.Goes(Q.Server.engine(s1), n, b)}
  +zb = {run.idle(before, sv, n, Nil{}, g0, on, z0) : Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(sb))}
  +z1 = {server.idle(sb, Sc.Cmd.compile{}, n, b, gb, {==}, zb) : Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(s1))}
  +ne = {keep.on(edits, ks, b, kp) : F(G.Requests.have_halt(edits))}
  +s2 = W.Run(edits, s1)
  +g2 = {Q.run.goes(edits, s1, n, b, g1, ne) : Q.Goes(Q.Server.engine(s2), n, G.Requests.book(edits, b))}
  +z2 = {run.idle(edits, s1, n, b, g1, ne, z1) : Idle(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(s2))}
  +s3 = Compiled(s2)
  +ms = Ss.Engine.made(Q.Server.engine(s3))
  +xs = First(before, edits)
  +lw = {second.new(edits, s1, n, b, G.Requests.book(edits, b), g1, ks, closed.of(ks, ks, b, ap, St.sub.refl(ks)), kp, first.had(sb, n, b, compiled.after(sb, n, b, gb)), z2, compiled.after(s2, n, G.Requests.book(edits, b), g2)) : New(Gw.Was(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(s3)), ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), b), b)}
  %again.is(before, edits) : Told(G.Replies.last(W.Answers(_, Nat.add(W.Len(_), t), sv)), n, ks, b)
  %Equal.sym(G.Bytes(), G.Replies.last(W.Answers(List.append(&2, G.Bytes(), xs, [G.Work()]), Nat.add(W.Len(List.append(&2, G.Bytes(), xs, [G.Work()])), t), sv)), W.Turn.bytes(Ss.Server.step(W.Run(xs, sv), Sc.Cmd.read(G.Work()))),
      Q.last.reply(xs, G.Work(), t, sv, first.on(before, edits, on, ne))) : Told(_, n, ks, b)
  %Equal.sym(W.Server(), W.Run(xs, sv), s3, first.run(before, edits, sv)) : Told(W.Turn.bytes(Ss.Server.step(_, Sc.Cmd.read(G.Work()))), n, ks, b)
  %Equal.sym(Sc.Cmd, Sc.Cmd.read(G.Work()), Sc.Cmd.work{}, read.work()) : Told(W.Turn.bytes(Ss.Server.step(s3, _)), n, ks, b)
  %reply.work(s3) : Told(_, n, ks, b)
  (ms, ({==}, is.new(Gw.Was(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(s3)), Co.Engine.entries(Ed.Runtime, Es.Obj(), Ed.Linked, Q.Server.engine(s3)), Nil{}, ks, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), b), b, lw, {==})))
