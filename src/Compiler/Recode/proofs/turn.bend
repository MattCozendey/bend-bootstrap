# recode: a turn of the new blocks goes as the turn of the old ones
# =================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Select/impl.bend as Sl
import ../impl.bend as Rc
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./twin.bend as Js
import ../../Select/proofs/join_spec.bend as Jp
import ./walk.bend as Wk
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../../Select/proofs/join_got.bend as G
import ./run.bend as Rn
import ./last.bend as La
import ./end.bend as En
import ../../Select/proofs/walk_wrong.bend as Wr
import ../../Select/proofs/walk_flow.bend as Wf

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
def At(+c: Fl.Code, +e: Fl.Val, +F: Y.Frs()) -> Fl.Step:
  Fl.Step.next{Fl.State{c, e, F}}

def same(c: Fl.Code, +p: Js.Twin, +ok: En.Ok(p), +e: Fl.Val, +F: Y.Frs()) -> Rn.Seg(p, At(c, e, F), At(c, e, F)):
  match c:
    case Fl.Code.op{+o, +c}:
      Rn.last.do(p, Fl.State{Fl.Code.op{o, c}, e, F}, Fl.State{Fl.Code.op{o, c}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.op{o, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.push{+f, +l, +c}:
      Rn.last.do(p, Fl.State{Fl.Code.push{f, l, c}, e, F}, Fl.State{Fl.Code.push{f, l, c}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.push{f, l, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.open{+a, +c}:
      Rn.last.do(p, Fl.State{Fl.Code.open{a, c}, e, F}, Fl.State{Fl.Code.open{a, c}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.open{a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.split{+q, +a, +c}:
      Rn.last.do(p, Fl.State{Fl.Code.split{q, a, c}, e, F}, Fl.State{Fl.Code.split{q, a, c}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.split{q, a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.unpair{+a, +c}:
      Rn.last.do(p, Fl.State{Fl.Code.unpair{a, c}, e, F}, Fl.State{Fl.Code.unpair{a, c}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.unpair{a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.pair{+q, +a, +c}:
      Rn.last.do(p, Fl.State{Fl.Code.pair{q, a, c}, e, F}, Fl.State{Fl.Code.pair{q, a, c}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.pair{q, a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.data{+a, +c}:
      Rn.last.do(p, Fl.State{Fl.Code.data{a, c}, e, F}, Fl.State{Fl.Code.data{a, c}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.data{a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.rfl{+a, +c}:
      Rn.last.do(p, Fl.State{Fl.Code.rfl{a, c}, e, F}, Fl.State{Fl.Code.rfl{a, c}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.rfl{a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.mat{+a, +k, +c, +d}:
      Rn.last.do(p, Fl.State{Fl.Code.mat{a, k, c, d}, e, F}, Fl.State{Fl.Code.mat{a, k, c, d}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.mat{a, k, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.norm{+a, +c}:
      Rn.last.do(p, Fl.State{Fl.Code.norm{a, c}, e, F}, Fl.State{Fl.Code.norm{a, c}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.norm{a, c}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.arm{+a, +k, +r, +c, +o, +d}:
      Rn.last.do(p, Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F}, Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.more{+a, +c, +d}:
      Rn.last.do(p, Fl.State{Fl.Code.more{a, c, d}, e, F}, Fl.State{Fl.Code.more{a, c, d}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.more{a, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.num{+t, +a, +c, +d}:
      Rn.last.do(p, Fl.State{Fl.Code.num{t, a, c, d}, e, F}, Fl.State{Fl.Code.num{t, a, c, d}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.num{t, a, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.test{+r, +a, +b, +c, +d}:
      Rn.last.do(p, Fl.State{Fl.Code.test{r, a, b, c, d}, e, F}, Fl.State{Fl.Code.test{r, a, b, c, d}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.test{r, a, b, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.len{+a, +c, +d}:
      Rn.last.do(p, Fl.State{Fl.Code.len{a, c, d}, e, F}, Fl.State{Fl.Code.len{a, c, d}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.len{a, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.at{+a, +b, +b2, +c, +d}:
      Rn.last.do(p, Fl.State{Fl.Code.at{a, b, b2, c, d}, e, F}, Fl.State{Fl.Code.at{a, b, b2, c, d}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.at{a, b, b2, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      Rn.last.do(p, Fl.State{Fl.Code.put{a, b, b2, x, c, d}, e, F}, Fl.State{Fl.Code.put{a, b, b2, x, c, d}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.put{a, b, b2, x, c, d}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.stuck{}:
      Rn.last.do(p, Fl.State{Fl.Code.stuck{}, e, F}, Fl.State{Fl.Code.stuck{}, e, F}, K.le.refl(Fs.State.words(Fl.State{Fl.Code.stuck{}, e, F})), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.ret{+a}:
      La.ret(p, ok, e, e, F, a, a, hold(e, a))
    case Fl.Code.eval{+a}:
      La.eval(p, ok, e, e, F, a, a, hold(e, a))
    case Fl.Code.app{+d, +a, +b}:
      La.app(p, ok, d, e, e, F, a, a, b, b, hold(e, a), hold(e, b))
    case Fl.Code.apply{+d, +a, +b}:
      La.apply(p, ok, d, e, e, F, a, a, b, b, hold(e, a), hold(e, b))
    case Fl.Code.min{+a, +b}:
      La.min(p, ok, e, e, F, a, a, b, b, hold(e, a), hold(e, b))
    case Fl.Code.jump{+f, +l}:
      La.jump(p, ok, f, e, e, F, l, l, E.vals.self(l, e, e, E.ext.refl(e)))

def same.step(s: Fl.Step, +p: Js.Twin, +ok: En.Ok(p)) -> Rn.Seg(p, s, s):
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +F}}:
      same(c, p, ok, e, F)
    case Fl.Step.done{+v}:
      Inr{(0n, (0n, (Inl{{==}}, {==})))}
    case Fl.Step.stuck{}:
      Rn.seg.stuck(p)
    case Fl.Step.wrong{}:
      Rn.seg.wrong(p, Fl.Step.wrong{})

def at(+c: Fl.Code, +d: Fl.Code, +p: Js.Twin, +ok: En.Ok(p), +vs: Fl.Val, +F: Y.Frs(), +s: Fl.Step, +t: Fl.Step, en: Rn.At(c, d, vs, F, s, t)) -> Rn.Seg(p, s, t):
  match en:
    case Tuple{g, Tuple{a, b}}:
      %Equal.sym(Fl.Step, s, At(c, vs, F), a) : Rn.Seg(p, _, t)
      %Equal.sym(Fl.Step, t, At(d, vs, F), b) : Rn.Seg(p, At(c, vs, F), _)
      Wk.block(p, ok, c, d, vs, F, g)

def stretch(+p: Js.Twin, +ok: En.Ok(p), +s: Fl.Step, +t: Fl.Step, r: Rn.R(p, s, t)) -> Rn.Seg(p, s, t):
  match r:
    case Inl{e}:
      %e : Rn.Seg(p, s, _)
      same.step(s, p, ok)
    case Inr{Tuple{+c, Tuple{+d, Tuple{+vs, Tuple{+F, en}}}}}:
      at(c, d, p, ok, vs, F, s, t, en)

# A run
# -----

def max.assoc(a: Nat, b: Nat, c: Nat) -> {Nat.max(a, Nat.max(b, c)) == Nat.max(Nat.max(a, b), c) : Nat}:
  match a b c:
    case 1n+x 1n+y 1n+z:
      %Equal.sym(Nat, Nat.max(x, Nat.max(y, z)), Nat.max(Nat.max(x, y), z), max.assoc(x, y, z)) : {1n+_ == 1n+Nat.max(Nat.max(x, y), z) : Nat}
      {==}
    case 0n +y +z:
      {==}
    case 1n+x 0n +z:
      {==}
    case 1n+x 1n+y 0n:
      {==}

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
      max.assoc(Fs.State.words(u), Fs.Run.words(m, bs, Fl.State.step(bs, u)), Fs.Run.words(b, bs, Fl.State.run(m, bs, Fl.State.step(bs, u))))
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

def Goal(+p: Js.Twin, +n: Nat, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt(Rn.Wrong(p, s), Hp.Ex(Nat, +a => Hp.Ex(Nat, +b => K.P2(Jp.Ends(Fl.State.run(Nat.add(n, a), Js.Raw(p), s), Fl.State.run(Nat.add(n, b), Js.Mid(p), t)), E.T(Nat.is_le(Fs.Run.words(Nat.add(n, b), Js.Mid(p), t), Fs.Run.words(Nat.add(n, a), Js.Raw(p), s)))))))

def ends.same(s: Fl.Step) -> Jp.Ends(s, s):
  match s:
    case Fl.Step.next{_}:
      Unit{}
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.wrong{}:
      Unit{}

def ends.at(+c: Fl.Code, +d: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), +s: Fl.Step, +t: Fl.Step, en: Rn.At(c, d, vs, F, s, t)) -> Jp.Ends(s, t):
  match en:
    case Tuple{_, Tuple{a, b}}:
      %Equal.sym(Fl.Step, s, At(c, vs, F), a) : Jp.Ends(_, t)
      %Equal.sym(Fl.Step, t, At(d, vs, F), b) : Jp.Ends(At(c, vs, F), _)
      Unit{}

def ends(+p: Js.Twin, +s: Fl.Step, +t: Fl.Step, r: Rn.R(p, s, t)) -> Jp.Ends(s, t):
  match r:
    case Inl{e}:
      %e : Jp.Ends(s, _)
      ends.same(s)
    case Inr{Tuple{+c, Tuple{+d, Tuple{+vs, Tuple{+F, en}}}}}:
      ends.at(c, d, vs, F, s, t, en)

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

def joint(+p: Js.Twin, +m: Nat, +i: Nat, +j: Nat, +a: Nat, +b: Nat, +s: Fl.Step, +t: Fl.Step, +l: Rn.Less(p, i, s, j, t),
  +en: Jp.Ends(Fl.State.run(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s)), Fl.State.run(Nat.add(m, b), Js.Mid(p), Fl.State.run(1n+j, Js.Mid(p), t))),
  +le: E.T(Nat.is_le(Fs.Run.words(Nat.add(m, b), Js.Mid(p), Fl.State.run(1n+j, Js.Mid(p), t)), Fs.Run.words(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s))))) -> Goal(p, 1n+m, s, t):
  Inr{(Nat.add(i, a), (Nat.add(j, b), (
    (%count(i, m, a) : Jp.Ends(Fl.State.run(_, Js.Raw(p), s), Fl.State.run(Nat.add(1n+m, Nat.add(j, b)), Js.Mid(p), t)); %count(j, m, b) : Jp.Ends(Fl.State.run(Nat.add(1n+i, Nat.add(m, a)), Js.Raw(p), s), Fl.State.run(_, Js.Mid(p), t));
      %Equal.sym(Fl.Step, Fl.State.run(Nat.add(1n+i, Nat.add(m, a)), Js.Raw(p), s), Fl.State.run(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s)), Wf.run.add(1n+i, Nat.add(m, a), Js.Raw(p), s)) : Jp.Ends(_, Fl.State.run(Nat.add(1n+j, Nat.add(m, b)), Js.Mid(p), t));
      %Equal.sym(Fl.Step, Fl.State.run(Nat.add(1n+j, Nat.add(m, b)), Js.Mid(p), t), Fl.State.run(Nat.add(m, b), Js.Mid(p), Fl.State.run(1n+j, Js.Mid(p), t)), Wf.run.add(1n+j, Nat.add(m, b), Js.Mid(p), t)) : Jp.Ends(Fl.State.run(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s)), _); en),
    (%count(i, m, a) : E.T(Nat.is_le(Fs.Run.words(Nat.add(1n+m, Nat.add(j, b)), Js.Mid(p), t), Fs.Run.words(_, Js.Raw(p), s))); %count(j, m, b) : E.T(Nat.is_le(Fs.Run.words(_, Js.Mid(p), t), Fs.Run.words(Nat.add(1n+i, Nat.add(m, a)), Js.Raw(p), s)));
      %Equal.sym(Nat, Fs.Run.words(Nat.add(1n+i, Nat.add(m, a)), Js.Raw(p), s), Nat.max(Fs.Run.words(1n+i, Js.Raw(p), s), Fs.Run.words(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s))), words.add(1n+i, Nat.add(m, a), Js.Raw(p), s)) : E.T(Nat.is_le(Fs.Run.words(Nat.add(1n+j, Nat.add(m, b)), Js.Mid(p), t), _));
      %Equal.sym(Nat, Fs.Run.words(Nat.add(1n+j, Nat.add(m, b)), Js.Mid(p), t), Nat.max(Fs.Run.words(1n+j, Js.Mid(p), t), Fs.Run.words(Nat.add(m, b), Js.Mid(p), Fl.State.run(1n+j, Js.Mid(p), t))), words.add(1n+j, Nat.add(m, b), Js.Mid(p), t)) : E.T(Nat.is_le(_, Nat.max(Fs.Run.words(1n+i, Js.Raw(p), s), Fs.Run.words(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s)))));
      Rn.max.both(Fs.Run.words(1n+j, Js.Mid(p), t), Fs.Run.words(Nat.add(m, b), Js.Mid(p), Fl.State.run(1n+j, Js.Mid(p), t)), Fs.Run.words(1n+i, Js.Raw(p), s), Fs.Run.words(Nat.add(m, a), Js.Raw(p), Fl.State.run(1n+i, Js.Raw(p), s)), l, le)))))}

def rest(+p: Js.Twin, +m: Nat, +s: Fl.Step, +t: Fl.Step, +i: Nat, +j: Nat, +l: Rn.Less(p, i, s, j, t), g: Goal(p, m, Fl.State.run(1n+i, Js.Raw(p), s), Fl.State.run(1n+j, Js.Mid(p), t))) -> Goal(p, 1n+m, s, t):
  match g:
    case Inl{w}:
      Inl{Wr.wrong.run(1n+i, Js.Raw(p), s, Fl.State.run(1n+i, Js.Raw(p), s), {==}, w)}
    case Inr{Tuple{+a, Tuple{+b, Tuple{+en, +le}}}}:
      joint(p, m, i, j, a, b, s, t, l, en, le)

def step(+p: Js.Twin, +m: Nat, +s: Fl.Step, +t: Fl.Step, k: Rn.Seg(p, s, t), go: @+s1: Fl.Step -> @+t1: Fl.Step -> @r: Rn.R(p, s1, t1) -> Goal(p, m, s1, t1)) -> Goal(p, 1n+m, s, t):
  match k:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, +l}}}}:
      rest(p, m, s, t, i, j, l, go(Fl.State.run(1n+i, Js.Raw(p), s), Fl.State.run(1n+j, Js.Mid(p), t), r))

def goes(n: Nat, +p: Js.Twin, +ok: En.Ok(p), +s: Fl.Step, +t: Fl.Step, r: Rn.R(p, s, t)) -> Goal(p, n, s, t):
  match n:
    case 0n:
      Inr{(0n, (0n, ((%zero.run(Js.Raw(p), s) : Jp.Ends(_, Fl.State.run(0n, Js.Mid(p), t)); %zero.run(Js.Mid(p), t) : Jp.Ends(s, _); ends(p, s, t, r)), (%zero.words(Js.Mid(p), t) : E.T(Nat.is_le(_, Fs.Run.words(0n, Js.Raw(p), s))); zero.le(Fs.Run.words(0n, Js.Raw(p), s))))))}
    case 1n++m:
      step(p, m, s, t, stretch(p, ok, s, t, r), +s1 => +t1 => r1 => goes(m, p, ok, s1, t1, r1))

def turn(+p: Js.Twin, +ok: En.Ok(p), +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +n: Nat) -> Goal(p, n, Fl.Step.next{Fs.Turn.start(k, i)}, Fl.Step.next{Fs.Turn.start(k, i)}):
  goes(n, p, ok, Fl.Step.next{Fs.Turn.start(k, i)}, Fl.Step.next{Fs.Turn.start(k, i)}, Inl{{==}})
