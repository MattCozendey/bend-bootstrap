# selection: a joined turn goes as the turn
# ========================================

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/max.bend as Mx
import ../../../Shared/proofs/kit.bend as K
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
import ./walk_wrong.bend as Wr
import ./walk_flow.bend as Wf
import ./join_after.bend as Af
import ./join_block.bend as Bl

# One stretch
# -----------

def hold.go(m: E.Mv(), +g: Fl.Val, +a: Fl.Atom, q: {Fl.Atom.val(g, a) == m : E.Mv()}) -> E.Hold(m, g, a):
  match m:
    case Some{_}:
      q
    case None{}:
      Unit{}

def hold(+g: Fl.Val, +a: Fl.Atom) -> E.Hold(Fl.Atom.val(g, a), g, a):
  hold.go(Fl.Atom.val(g, a), g, a, {==})

# the same state goes the same with the joined blocks
def same(~limits: Cfg.Limits, c: Fl.Code, +p: Fs.Prog, +ok: En.Ok(p), +e: Fl.Val, +F: Y.Frs()) -> Rn.Seg(~limits, p, Ba.At(c, e, F), Ba.At(c, e, F)):
  match c:
    case Fl.Code.op{+o, +c}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.op{o, c}, e, F}, Fl.State{Fl.Code.op{o, c}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.op{o, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.push{+f, +l, +c}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.push{f, l, c}, e, F}, Fl.State{Fl.Code.push{f, l, c}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.push{f, l, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.open{+a, +c}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.open{a, c}, e, F}, Fl.State{Fl.Code.open{a, c}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.open{a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.split{+q, +a, +c}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.split{q, a, c}, e, F}, Fl.State{Fl.Code.split{q, a, c}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.split{q, a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.unpair{+a, +c}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.unpair{a, c}, e, F}, Fl.State{Fl.Code.unpair{a, c}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.unpair{a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.pair{+q, +a, +c}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.pair{q, a, c}, e, F}, Fl.State{Fl.Code.pair{q, a, c}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.pair{q, a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.data{+a, +c}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.data{a, c}, e, F}, Fl.State{Fl.Code.data{a, c}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.data{a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.rfl{+a, +c}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.rfl{a, c}, e, F}, Fl.State{Fl.Code.rfl{a, c}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.rfl{a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.mat{+a, +k, +c, +d}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.mat{a, k, c, d}, e, F}, Fl.State{Fl.Code.mat{a, k, c, d}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.mat{a, k, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.norm{+a, +c}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.norm{a, c}, e, F}, Fl.State{Fl.Code.norm{a, c}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.norm{a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.arm{+a, +k, +r, +c, +o, +d}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F}, Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.more{+a, +c, +d}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.more{a, c, d}, e, F}, Fl.State{Fl.Code.more{a, c, d}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.more{a, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.num{+t, +a, +c, +d}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.num{t, a, c, d}, e, F}, Fl.State{Fl.Code.num{t, a, c, d}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.num{t, a, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.test{+r, +a, +b, +c, +d}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.test{r, a, b, c, d}, e, F}, Fl.State{Fl.Code.test{r, a, b, c, d}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.test{r, a, b, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.len{+a, +c, +d}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.len{a, c, d}, e, F}, Fl.State{Fl.Code.len{a, c, d}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.len{a, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.at{+a, +b, +b2, +c, +d}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.at{a, b, b2, c, d}, e, F}, Fl.State{Fl.Code.at{a, b, b2, c, d}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.at{a, b, b2, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.put{a, b, b2, x, c, d}, e, F}, Fl.State{Fl.Code.put{a, b, b2, x, c, d}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.put{a, b, b2, x, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.stuck{}:
      Rn.last.do(~limits, p, Fl.State{Fl.Code.stuck{}, e, F}, Fl.State{Fl.Code.stuck{}, e, F}, {==}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.stuck{}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.ret{+a}:
      La.ret(~limits, p, ok, e, e, F, a, a, hold(e, a))
    case Fl.Code.eval{+a}:
      La.eval(~limits, p, ok, e, e, F, a, a, hold(e, a))
    case Fl.Code.app{+d, +a, +b}:
      La.app(~limits, p, ok, d, e, e, F, a, a, b, b, hold(e, a), hold(e, b))
    case Fl.Code.apply{+d, +a, +b}:
      La.apply(~limits, p, ok, d, e, e, F, a, a, b, b, hold(e, a), hold(e, b))
    case Fl.Code.min{+a, +b}:
      La.min(~limits, p, ok, e, e, F, a, a, b, b, hold(e, a), hold(e, b))
    case Fl.Code.jump{+f, +l}:
      La.jump(~limits, p, ok, f, e, e, F, l, l, E.vals.self(l, e, e, E.ext.refl(e)))

def same.step(~limits: Cfg.Limits, s: Fl.Step, +p: Fs.Prog, +ok: En.Ok(p)) -> Rn.Seg(~limits, p, s, s):
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +F}}:
      same(~limits, c, p, ok, e, F)
    case Fl.Step.done{+v}:
      Inr{(0n, (0n, (Inl{{==}}, ({==}, (Unit{}, {==})))))}
    case Fl.Step.stuck{}:
      Rn.seg.stuck(~limits, p)
    case Fl.Step.wrong{}:
      Rn.seg.wrong(~limits, p, Fl.Step.wrong{})

def at(~limits: Cfg.Limits, b: Fl.Block, +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +vs: Fl.Val, +F: Y.Frs(), +s: Fl.Step, +t: Fl.Step, en: Rn.At(~limits, p, h, all, b, vs, F, s, t)) -> Rn.Seg(~limits, p, s, t):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      match en:
        case Tuple{home, Tuple{r, Tuple{l, Tuple{a, d}}}}:
          %Equal.sym(Fl.Step, s, Ba.At(c, vs, F), a) : Rn.Seg(~limits, p, _, t)
          %Equal.sym(Fl.Step, t, Ba.At(Rn.Block.joined(~limits, h, all, f, w, n, c), vs, F), d) : Rn.Seg(~limits, p, Ba.At(c, vs, F), _)
          Bl.block(~limits, p, ok, h, all, home, f, w, n, c, vs, F, r, l)

def stretch(~limits: Cfg.Limits, +p: Fs.Prog, +ok: En.Ok(p), +s: Fl.Step, +t: Fl.Step, r: Rn.R(~limits, p, s, t)) -> Rn.Seg(~limits, p, s, t):
  match r:
    case Inl{e}:
      %e : Rn.Seg(~limits, p, s, _)
      same.step(~limits, s, p, ok)
    case Inr{Tuple{+h, Tuple{+all, Tuple{+b, Tuple{+vs, Tuple{+F, en}}}}}}:
      at(~limits, b, p, ok, h, all, vs, F, s, t, en)

# A run
# -----

def done.words(b: Nat, +bs: Rn.Bs(), +v: Fl.Val) -> {0n == Fs.Run.words(b, bs, Fl.Step.done{v}) : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def stuck.words(b: Nat, +bs: Rn.Bs()) -> {0n == Fs.Run.words(b, bs, Fl.Step.stuck{}) : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def wrong.words(b: Nat, +bs: Rn.Bs()) -> {0n == Fs.Run.words(b, bs, Fl.Step.wrong{}) : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the words of a run in two parts
def words.add(a: Nat, +b: Nat, +bs: Rn.Bs(), s: Fl.Step) -> {Fs.Run.words(Nat.add(a, b), bs, s) == Nat.max(Fs.Run.words(a, bs, s), Fs.Run.words(b, bs, Fl.State.run(a, bs, s))) : Nat}:
  match a s:
    case 0n Fl.Step.next{_}:
      {==}
    case 1n++m Fl.Step.next{+u}:
      %Equal.sym(Nat, Fs.Run.words(Nat.add(m, b), bs, Fl.State.step(bs, u)), Nat.max(Fs.Run.words(m, bs, Fl.State.step(bs, u)), Fs.Run.words(b, bs, Fl.State.run(m, bs, Fl.State.step(bs, u)))), words.add(m, b, bs, Fl.State.step(bs, u))) :
        {Nat.max(Fs.State.words(u), _) == Nat.max(Nat.max(Fs.State.words(u), Fs.Run.words(m, bs, Fl.State.step(bs, u))), Fs.Run.words(b, bs, Fl.State.run(m, bs, Fl.State.step(bs, u)))) : Nat}
      Mx.max.assoc(Fs.State.words(u), Fs.Run.words(m, bs, Fl.State.step(bs, u)), Fs.Run.words(b, bs, Fl.State.run(m, bs, Fl.State.step(bs, u))))
    case 0n Fl.Step.done{_}:
      {==}
    case 0n Fl.Step.stuck{}:
      {==}
    case 0n Fl.Step.wrong{}:
      {==}
    case 1n++m Fl.Step.done{+v}:
      done.words(b, bs, v)
    case 1n++m Fl.Step.stuck{}:
      stuck.words(b, bs)
    case 1n++m Fl.Step.wrong{}:
      wrong.words(b, bs)

def zero.le(a: Nat) -> E.T(Nat.is_le(0n, a)):
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def Goal(~limits: Cfg.Limits, +p: Fs.Prog, +n: Nat, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt(Rn.Wrong(p, s), Hp.Ex(Nat, +a => Hp.Ex(Nat, +b => K.P2(Js.Ends(Fl.State.run(Nat.add(n, a), Js.Raw(p), s), Fl.State.run(Nat.add(n, b), Js.Mid(~limits, p), t)), E.T(Nat.is_le(Fs.Run.words(Nat.add(n, b), Js.Mid(~limits, p), t), Fs.Run.words(Nat.add(n, a), Js.Raw(p), s)))))))

def ends.same(s: Fl.Step) -> Js.Ends(s, s):
  match s:
    case Fl.Step.next{_}:
      Unit{}
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.wrong{}:
      Unit{}

def ends.at(~limits: Cfg.Limits, b: Fl.Block, +p: Fs.Prog, +h: Nt.Home, +all: Rn.Bs(), +vs: Fl.Val, +F: Y.Frs(), +s: Fl.Step, +t: Fl.Step, en: Rn.At(~limits, p, h, all, b, vs, F, s, t)) -> Js.Ends(s, t):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      match en:
        case Tuple{home, Tuple{r, Tuple{l, Tuple{a, d}}}}:
          %Equal.sym(Fl.Step, s, Ba.At(c, vs, F), a) : Js.Ends(_, t)
          %Equal.sym(Fl.Step, t, Ba.At(Rn.Block.joined(~limits, h, all, f, w, n, c), vs, F), d) : Js.Ends(Ba.At(c, vs, F), _)
          Unit{}

def ends(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +t: Fl.Step, r: Rn.R(~limits, p, s, t)) -> Js.Ends(s, t):
  match r:
    case Inl{e}:
      %e : Js.Ends(s, _)
      ends.same(s)
    case Inr{Tuple{+h, Tuple{+all, Tuple{+b, Tuple{+vs, Tuple{+F, en}}}}}}:
      ends.at(~limits, b, p, h, all, vs, F, s, t, en)

def zero.run(+bs: Rn.Bs(), s: Fl.Step) -> {s == Fl.State.run(0n, bs, s) : Fl.Step}:
  match s:
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def zero.words(+bs: Rn.Bs(), s: Fl.Step) -> {0n == Fs.Run.words(0n, bs, s) : Nat}:
  match s:
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

# (1+i) + (m+a) steps are 1+m + (i+a)
def count(+i: Nat, +m: Nat, +a: Nat) -> {Nat.add(1n+i, Nat.add(m, a)) == Nat.add(1n+m, Nat.add(i, a)) : Nat}:
  %K.add.swap(m, i, a) : {1n+Nat.add(i, Nat.add(m, a)) == 1n+_ : Nat}
  {==}

def joint(~limits: Cfg.Limits, +p: Fs.Prog, +m: Nat, +i: Nat, +j: Nat, +a: Nat, +b: Nat, +s: Fl.Step, +t: Fl.Step, +l: Rn.Less(~limits, p, i, s, j, t),
  +en: Js.Ends(Fl.State.run(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s)), Fl.State.run(Nat.add(m, b), Js.Mid(~limits, p), Fl.State.run(1n+j, Js.Mid(~limits, p), t))),
  +le: E.T(Nat.is_le(Fs.Run.words(Nat.add(m, b), Js.Mid(~limits, p), Fl.State.run(1n+j, Js.Mid(~limits, p), t)), Fs.Run.words(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s))))) -> Goal(~limits, p, 1n+m, s, t):
  Inr{(Nat.add(i, a), (Nat.add(j, b), (
    (%count(i, m, a) : Js.Ends(Fl.State.run(_, Js.Raw(p), s), Fl.State.run(Nat.add(1n+m, Nat.add(j, b)), Js.Mid(~limits, p), t)); %count(j, m, b) : Js.Ends(Fl.State.run(Nat.add(1n+i, Nat.add(m, a)), Js.Raw(p), s), Fl.State.run(_, Js.Mid(~limits, p), t));
      %Equal.sym(Fl.Step, Fl.State.run(Nat.add(1n+i, Nat.add(m, a)), Js.Raw(p), s), Fl.State.run(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s)), Wf.run.add(1n+i, Nat.add(m, a), Js.Raw(p), s)) : Js.Ends(_, Fl.State.run(Nat.add(1n+j, Nat.add(m, b)), Js.Mid(~limits, p), t));
      %Equal.sym(Fl.Step, Fl.State.run(Nat.add(1n+j, Nat.add(m, b)), Js.Mid(~limits, p), t), Fl.State.run(Nat.add(m, b), Js.Mid(~limits, p), Fl.State.run(1n+j, Js.Mid(~limits, p), t)), Wf.run.add(1n+j, Nat.add(m, b), Js.Mid(~limits, p), t)) : Js.Ends(Fl.State.run(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s)), _); en),
    (%count(i, m, a) : E.T(Nat.is_le(Fs.Run.words(Nat.add(1n+m, Nat.add(j, b)), Js.Mid(~limits, p), t), Fs.Run.words(_, Js.Raw(p), s))); %count(j, m, b) : E.T(Nat.is_le(Fs.Run.words(_, Js.Mid(~limits, p), t), Fs.Run.words(Nat.add(1n+i, Nat.add(m, a)), Js.Raw(p), s)));
      %Equal.sym(Nat, Fs.Run.words(Nat.add(1n+i, Nat.add(m, a)), Js.Raw(p), s), Nat.max(Fs.Run.words(1n+i, Js.Raw(p), s), Fs.Run.words(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s))), words.add(1n+i, Nat.add(m, a), Js.Raw(p), s)) : E.T(Nat.is_le(Fs.Run.words(Nat.add(1n+j, Nat.add(m, b)), Js.Mid(~limits, p), t), _));
      %Equal.sym(Nat, Fs.Run.words(Nat.add(1n+j, Nat.add(m, b)), Js.Mid(~limits, p), t), Nat.max(Fs.Run.words(1n+j, Js.Mid(~limits, p), t), Fs.Run.words(Nat.add(m, b), Js.Mid(~limits, p), Fl.State.run(1n+j, Js.Mid(~limits, p), t))), words.add(1n+j, Nat.add(m, b), Js.Mid(~limits, p), t)) : E.T(Nat.is_le(_, Nat.max(Fs.Run.words(1n+i, Js.Raw(p), s), Fs.Run.words(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s)))));
      Rn.max.both(Fs.Run.words(1n+j, Js.Mid(~limits, p), t), Fs.Run.words(Nat.add(m, b), Js.Mid(~limits, p), Fl.State.run(1n+j, Js.Mid(~limits, p), t)), Fs.Run.words(1n+i, Js.Raw(p), s), Fs.Run.words(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s)), l, le)))))}

def rest(~limits: Cfg.Limits, +p: Fs.Prog, +m: Nat, +s: Fl.Step, +t: Fl.Step, +i: Nat, +j: Nat, +l: Rn.Less(~limits, p, i, s, j, t), g: Goal(~limits, p, m, Fl.State.run(1n+i, Js.Raw(p), s), Fl.State.run(1n+j, Js.Mid(~limits, p), t))) -> Goal(~limits, p, 1n+m, s, t):
  match g:
    case Inl{w}:
      Inl{Wr.wrong.run(1n+i, Js.Raw(p), s, Fl.State.run(1n+i, Js.Raw(p), s), {==}, w)}
    case Inr{Tuple{+a, Tuple{+b, Tuple{+en, +le}}}}:
      joint(~limits, p, m, i, j, a, b, s, t, l, en, le)

def step(~limits: Cfg.Limits, +p: Fs.Prog, +m: Nat, +s: Fl.Step, +t: Fl.Step, k: Rn.Seg(~limits, p, s, t), go: @+s1: Fl.Step -> @+t1: Fl.Step -> @r: Rn.R(~limits, p, s1, t1) -> Goal(~limits, p, m, s1, t1)) -> Goal(~limits, p, 1n+m, s, t):
  match k:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, Tuple{+l, _}}}}}:
      rest(~limits, p, m, s, t, i, j, l, go(Fl.State.run(1n+i, Js.Raw(p), s), Fl.State.run(1n+j, Js.Mid(~limits, p), t), r))

def goes(~limits: Cfg.Limits, n: Nat, +p: Fs.Prog, +ok: En.Ok(p), +s: Fl.Step, +t: Fl.Step, r: Rn.R(~limits, p, s, t)) -> Goal(~limits, p, n, s, t):
  match n:
    case 0n:
      Inr{(0n, (0n, ((%zero.run(Js.Raw(p), s) : Js.Ends(_, Fl.State.run(0n, Js.Mid(~limits, p), t)); %zero.run(Js.Mid(~limits, p), t) : Js.Ends(s, _); ends(~limits, p, s, t, r)), (%zero.words(Js.Mid(~limits, p), t) : E.T(Nat.is_le(_, Fs.Run.words(0n, Js.Raw(p), s))); zero.le(Fs.Run.words(0n, Js.Raw(p), s))))))}
    case 1n++m:
      step(~limits, p, m, s, t, stretch(~limits, p, ok, s, t, r), +s1 => +t1 => r1 => goes(~limits, m, p, ok, s1, t1, r1))

# LAW: a joined turn goes as the turn
def Js.a_joined_turn_goes_the_same(limits, p, ok, k, i, n):
  goes(~limits, n, p, ok, Fl.Step.next{Fs.Turn.start(k, i)}, Fl.Step.next{Fs.Turn.start(k, i)}, Inl{{==}})
