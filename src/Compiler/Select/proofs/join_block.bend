# selection: a joined block goes as the block
# =========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./join_spec.bend as Js
import ./join_env.bend as E
import ./join_sym.bend as Y
import ./join_got.bend as G
import ./join_run.bend as Rn
import ./join_last.bend as La
import ./join_end.bend as En
import ./join_base.bend as Ba
import ./walk_val.bend as W
import ./walk_wrong.bend as Wr
import ./walk_flow.bend as Wf
import ./join_walk.bend as Wk
import ./join_facts.bend as Fa
import ./join_after.bend as Af
import ./join_next.bend as Ne
import ./join_code.bend as Co

# A size
# ------

# what follows the values of a block does not count
def snoc.end(j: Fl.Val, +x: Fl.Val, hl: {Nat.is_eq(0n, Fl.Val.length(j)) == True{} : Bool}) -> {Fl.Val.con{x, Fl.Val.nil{}} == Fl.Val.snoc(j, x) : Fl.Val}:
  match j:
    case Fl.Val.con{_, _}:
      K.ff({Fl.Val.con{x, Fl.Val.nil{}} == Fl.Val.snoc(j, x) : Fl.Val}, hl)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def bind.same(m: E.Mv(), +c: Fl.Code, +v0: Fl.Val, +v1: Fl.Val, +j: Fl.Val, +F: Y.Frs(), +hl: {Nat.is_eq(0n, Fl.Val.length(j)) == True{} : Bool}) -> {Fl.Step.bind(m, c, Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.nil{}}}, F) == Fl.Step.bind(m, c, Fl.Val.con{v0, Fl.Val.con{v1, j}}, F) : Fl.Step}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      %snoc.end(j, x, hl) : {Fl.Step.next{Fl.State{c, Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{x, Fl.Val.nil{}}}}, F}} == Fl.Step.next{Fl.State{c, Fl.Val.con{v0, Fl.Val.con{v1, _}}, F}} : Fl.Step}
      {==}

def if.same(b: Bool, +bs: Rn.Bs(), +a: Fl.State, +d: Fl.State, h: {Fl.State.step.of(bs, a) == Fl.State.step.of(bs, d) : Fl.Step}) -> {Fl.State.step.if(b, bs, a) == Fl.State.step.if(b, bs, d) : Fl.Step}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def size.same(+p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +f: Nt.Fn, +u: Nat, +k: Nt.Fn, +c1: Fl.Code, +v0: Fl.Val, +v1: Fl.Val, +j: Fl.Val, +F: Y.Frs(), +hl: {Nat.is_eq(0n, Fl.Val.length(j)) == True{} : Bool}) -> {Fl.State.step(Js.Raw(p), Fl.State{Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.nil{}}}, F}) == Fl.State.step(Js.Raw(p), Fl.State{Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F}) : Fl.Step}:
  if.same(Fl.Val.is_term(v1), Js.Raw(p), Fl.State{Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.nil{}}}, F}, Fl.State{Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F}, bind.same(Fl.Val.norm(v1), Sl.Code.only(2n, Sl.Name.leaf(), 1n, Sl.Code.both(2n, Fl.Atom.imm{Fl.Val.u32{1}}, 4n), Sl.Code.only(2n, Sl.Name.node(), 2n, Fl.Code.push{Nt.Home.fn(h, u), [Sl.Loc(4n), Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(0n), Sl.Loc(3n)]}}, Fl.Code.stuck{})), v0, v1, j, F, hl))

def wrong.like(+p: Fs.Prog, +a: Fl.State, +d: Fl.State, +s: {Fl.State.step(Js.Raw(p), a) == Fl.State.step(Js.Raw(p), d) : Fl.Step}, w: Rn.Wrong(p, Fl.Step.next{a})) -> Rn.Wrong(p, Fl.Step.next{d}):
  match w:
    case Tuple{+m, h}:
      Af.like.wrong(m, p, a, d, s, h)

def size.end(+p: Fs.Prog, +ok: En.Ok(p), +v0: Fl.Val, +v1: Fl.Val, +x: Fl.Val, +F: Y.Frs(), +s: Fl.Step, +t1: E.T(Fl.Val.is_term(v1)), +t2: E.T(Fl.Val.is_term(x)), c: Wk.Comes(Js.Raw(p), s, W.Both(v1, x), F)) -> Rn.Seg(p, s, Ba.At(Sl.Code.both(1n, Sl.Loc(2n), 3n), Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{x, Fl.Val.nil{}}}}, F)):
  match c:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+k, Tuple{+e2, Tuple{+a, Tuple{+r, +q}}}}}:
      Af.runs(k, p, s, Ba.At(Sl.Code.both(1n, Sl.Loc(2n), 3n), Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{x, Fl.Val.nil{}}}}, F), (%Equal.sym(Fl.Step, Fl.State.run(k, Js.Raw(p), s), Fl.Step.next{Fl.State{Fl.Code.ret{a}, e2, F}}, r) : Rn.Seg(p, _, Ba.At(Sl.Code.both(1n, Sl.Loc(2n), 3n), Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{x, Fl.Val.nil{}}}}, F));
        Rn.new.do(p, Ba.At(Fl.Code.ret{a}, e2, F), Fl.State{Sl.Code.both(1n, Sl.Loc(2n), 3n), Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{x, Fl.Val.nil{}}}}, F}, {==}, K.and.i(Fl.Val.is_term(v1), Fl.Val.is_term(x) && True{}, t1, K.and.i(Fl.Val.is_term(x), True{}, t2, {==})),
          La.ret(p, ok, e2, Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{x, Fl.Val.con{W.Both(v1, x), Fl.Val.nil{}}}}}, F, a, Sl.Loc(3n), (%Equal.sym(E.Mv(), Fl.Atom.val(e2, a), Some{W.Both(v1, x)}, q) : E.Hold(_, Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{x, Fl.Val.con{W.Both(v1, x), Fl.Val.nil{}}}}}, Sl.Loc(3n)); {==})))))

def size.of(m: E.Mv(), +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +f: Nt.Fn, +u: Nat, +k: Nt.Fn, +c1: Fl.Code, +v0: Fl.Val, +v1: Fl.Val, +j: Fl.Val, +F: Y.Frs(), +hl: {Nat.is_eq(0n, Fl.Val.length(j)) == True{} : Bool}, +fd1: Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)), +t1: E.T(Fl.Val.is_term(v1)), +qs: {Fl.Val.size(v1) == m : E.Mv()}, base: Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F), Ba.At(c1, Fl.Val.con{v0, Fl.Val.con{v1, j}}, F))) -> Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F), Fl.Step.found(m, Sl.Code.both(1n, Sl.Loc(2n), 3n), c1, Fl.Val.con{v0, Fl.Val.con{v1, j}}, F)):
  match m:
    case None{}:
      base
    case Some{+x}:
      %snoc.end(j, x, hl) : Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F), Ba.At(Sl.Code.both(1n, Sl.Loc(2n), 3n), Fl.Val.con{v0, Fl.Val.con{v1, _}}, F))
      Af.like(p, Fl.State{Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.nil{}}}, F}, Fl.State{Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F}, Ba.At(Sl.Code.both(1n, Sl.Loc(2n), 3n), Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.con{x, Fl.Val.nil{}}}}, F), size.same(p, ok, h, f, u, k, c1, v0, v1, j, F, hl), {==},
        size.end(p, ok, v0, v1, x, F, Wk.sz.st(f, Nt.Home.fn(h, u), v1, v0, F), t1, Ne.is.u32(x, Ne.size.go(v1, x, Wk.size.of(Fl.Val.depth(v1), x, qs))), Wk.size(v1, Js.Raw(p), f, Nt.Home.fn(h, u), k, v0, F, x, fd1, fd2, qs)))

def size.or(b: Bool, +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +f: Nt.Fn, +u: Nat, +k: Nt.Fn, +c1: Fl.Code, +v0: Fl.Val, +v1: Fl.Val, +j: Fl.Val, +F: Y.Frs(), +hl: {Nat.is_eq(0n, Fl.Val.length(j)) == True{} : Bool}, +fd1: Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)), +hb: {Fl.Val.is_term(v1) == b : Bool}, base: Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F), Ba.At(c1, Fl.Val.con{v0, Fl.Val.con{v1, j}}, F))) -> Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, Fl.Val.con{v0, Fl.Val.con{v1, j}}, F)):
  match b:
    case True{}:
      Rn.new.do(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F), Fl.State{Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, Fl.Val.con{v0, Fl.Val.con{v1, j}}, F}, {==}, hb, size.of(Fl.Val.size(v1), p, ok, h, f, u, k, c1, v0, v1, j, F, hl, fd1, fd2, hb, {==}, base))
    case False{}:
      Inl{wrong.like(p, Fl.State{Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, Fl.Val.nil{}}}, F}, Fl.State{Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F}, size.same(p, ok, h, f, u, k, c1, v0, v1, j, F, hl), Wr.size.array(v1, Js.Raw(p), f, Nt.Home.fn(h, u), f, v0, F, hb))}

def size.at(+p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +f: Nt.Fn, +u: Nat, +k: Nt.Fn, +c1: Fl.Code, +v0: Fl.Val, +v1: Fl.Val, +j: Fl.Val, +F: Y.Frs(), +hl: {Nat.is_eq(0n, Fl.Val.length(j)) == True{} : Bool}, +fd1: Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)), base: Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F), Ba.At(c1, Fl.Val.con{v0, Fl.Val.con{v1, j}}, F))) -> Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), Fl.Val.con{v0, Fl.Val.con{v1, j}}, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, Fl.Val.con{v0, Fl.Val.con{v1, j}}, F)):
  size.or(Fl.Val.is_term(v1), p, ok, h, f, u, k, c1, v0, v1, j, F, hl, fd1, fd2, {==}, base)

def two.args(vs: Fl.Val, +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +f: Nt.Fn, +u: Nat, +k: Nt.Fn, +c1: Fl.Code, +F: Y.Frs(), +fd1: Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), +fd2: Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)), hl: {Nat.is_eq(2n, Fl.Val.length(vs)) == True{} : Bool}, base: Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(c1, vs, F))) -> Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)):
  match vs:
    case Fl.Val.con{+v0, Fl.Val.con{+v1, +j}}:
      size.at(p, ok, h, f, u, k, c1, v0, v1, j, F, hl, fd1, fd2, base)
    case Fl.Val.lab{_}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.rfl{}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.opq{}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.tup{_, _, _}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.ctor{_, _}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.nat{_}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.u32{_}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.word{_, _}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.odd{_}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.fun{_, _}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.exp{_, _}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.nil{}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.lab{_}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.rfl{}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.opq{}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.tup{_, _, _}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.ctor{_, _}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.nat{_}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.u32{_}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.word{_, _}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.odd{_}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.fun{_, _}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.exp{_, _}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)
    case Fl.Val.con{+v0, Fl.Val.nil{}}:
      K.ff(Rn.Seg(p, Ba.At(Sl.Code.size(f, Nt.Home.fn(h, u)), vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F)), hl)

# A block
# -------

def Bl.code(b: Maybe<&2, Fl.Block>) -> Fl.Code:
  match b:
    case Some{Fl.Block{_, _, _, c}}:
      c
    case None{}:
      Fl.Code.stuck{}

def Bl.args(b: Maybe<&2, Fl.Block>) -> Nat:
  match b:
    case Some{Fl.Block{_, _, n, _}}:
      n
    case None{}:
      0n

def walk(x: Sl.Walk, +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +c1: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), +r: Fa.Found(p, f, w, n, c), +l: {n == Fl.Val.length(vs) : Nat}, +fa: Fa.Facts(x, p, h, f), base: Rn.Seg(p, Ba.At(c, vs, F), Ba.At(c1, vs, F))) ->
  Rn.Seg(p, Ba.At(c, vs, F), Ba.At(Sl.Walk.code(x, c1), vs, F)):
  match x:
    case Sl.Walk.size{+u, +k}:
      +fd1 = {K.p2.fst(Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)), fa) : Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u)))}
      +ec = {(%fd1 : {Bl.code(_) == c : Fl.Code}; %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Js.Raw(p), f), Some{Fl.Block{f, w, n, c}}, r) : {Bl.code(_) == c : Fl.Code}; {==}) : {Sl.Code.size(f, Nt.Home.fn(h, u)) == c : Fl.Code}}
      +en = {(%fd1 : {Bl.args(_) == n : Nat}; %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Js.Raw(p), f), Some{Fl.Block{f, w, n, c}}, r) : {Bl.args(_) == n : Nat}; {==}) : {2n == n : Nat}}
      %ec : Rn.Seg(p, Ba.At(_, vs, F), Ba.At(Fl.Code.len{Sl.Loc(1n), Sl.Code.both(1n, Sl.Loc(2n), 3n), c1}, vs, F))
      two.args(vs, p, ok, h, f, u, k, c1, F, fd1, K.p2.snd(Fa.Found(p, f, Fl.Way.run{}, 2n, Sl.Code.size(f, Nt.Home.fn(h, u))), Fa.Found(p, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Sl.Code.sized(k)), fa), (%l : {Nat.is_eq(2n, _) == True{} : Bool}; %en : {Nat.is_eq(2n, _) == True{} : Bool}; {==}),
        (%Equal.sym(Fl.Code, Sl.Code.size(f, Nt.Home.fn(h, u)), c, ec) : Rn.Seg(p, Ba.At(_, vs, F), Ba.At(c1, vs, F)); base))
    case Sl.Walk.get{_, _}:
      base
    case Sl.Walk.set{_, _}:
      base
    case Sl.Walk.new{_, _}:
      base
    case Sl.Walk.none{}:
      base

# LAW: a joined block goes as the block
def block(+p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +home: Js.In(p, h, all), +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), +r: Fa.Found(p, f, w, n, c), +l: {n == Fl.Val.length(vs) : Nat}) ->
  Rn.Seg(p, Ba.At(c, vs, F), Ba.At(Rn.Block.joined(h, all, f, w, n, c), vs, F)):
  +t = Sl.Walk.guess(n, Sl.Code.frames(Sl.Walk.depth(), c, Nil{}), all)
  walk(Sl.Walk.of(h, all, Fl.Block{f, w, n, c}), p, ok, h, f, w, n, c, Sl.Code.join(Sl.Join.limit(), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, h, all), vs, F, r, l, Fa.if.facts(Sl.Walk.is(t, h, all, Fl.Block{f, w, n, c}), t, p, ok, h, all, home, f, w, n, c, r, {==}),
    Co.code(Sl.Join.limit(), c, p, ok, h, all, home, F, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, vs, vs, F, (Equal.sym(Nat, n, Fl.Val.length(vs), l), (Y.envs.locs(n, vs, Fl.Val.nil{}, 0n, {==}, l), (Unit{}, {==})))))
