# selection: a joined turn goes as the turn
# ========================================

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
import ./walk_wrong.bend as Wr
import ./walk_flow.bend as Wf
import ./join_after.bend as Af
import ./join_block.bend as Bl
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ./join_facts.bend as Joi
import ./join_code.bend as Joi2

# One stretch
# -----------

def hold(+g: Fl.Val, +a: Fl.Atom) -> E.Hold(Fl.Atom.val(g, a), g, a):
  {\{Some: _ => q2 => q2; \{None: q2 => Unit{}; \{}}} : @m2: E.Mv() -> @q2: {Fl.Atom.val(g, a) == m2 : E.Mv()} -> E.Hold(m2, g, a)}(Fl.Atom.val(g, a), {==})

# the same state goes the same with the joined blocks
def same(c: Fl.Code, +p: Fs.Prog, +ok: En.Ok(p), +e: Fl.Val, +F: Y.Frs()) -> Rn.Seg(p, Ba.At(c, e, F), Ba.At(c, e, F)):
  match c:
    case Fl.Code.op{+o, +c}:
      +t1: Fl.State = Fl.State{Fl.Code.op{o, c}, e, F}
      Rn.last.do(p, t1, t1, K.le.refl(Fs.State.words(t1)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.push{+f, +l, +c}:
      +t2: Fl.State = Fl.State{Fl.Code.push{f, l, c}, e, F}
      Rn.last.do(p, t2, t2, K.le.refl(Fs.State.words(t2)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.open{+a, +c}:
      +t3: Fl.State = Fl.State{Fl.Code.open{a, c}, e, F}
      Rn.last.do(p, t3, t3, K.le.refl(Fs.State.words(t3)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.split{+q, +a, +c}:
      +t4: Fl.State = Fl.State{Fl.Code.split{q, a, c}, e, F}
      Rn.last.do(p, t4, t4, K.le.refl(Fs.State.words(t4)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.unpair{+a, +c}:
      +t5: Fl.State = Fl.State{Fl.Code.unpair{a, c}, e, F}
      Rn.last.do(p, t5, t5, K.le.refl(Fs.State.words(t5)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.pair{+q, +a, +c}:
      +t6: Fl.State = Fl.State{Fl.Code.pair{q, a, c}, e, F}
      Rn.last.do(p, t6, t6, K.le.refl(Fs.State.words(t6)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.data{+a, +c}:
      +t7: Fl.State = Fl.State{Fl.Code.data{a, c}, e, F}
      Rn.last.do(p, t7, t7, K.le.refl(Fs.State.words(t7)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.rfl{+a, +c}:
      +t8: Fl.State = Fl.State{Fl.Code.rfl{a, c}, e, F}
      Rn.last.do(p, t8, t8, K.le.refl(Fs.State.words(t8)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.mat{+a, +k, +c, +d}:
      +t9: Fl.State = Fl.State{Fl.Code.mat{a, k, c, d}, e, F}
      Rn.last.do(p, t9, t9, K.le.refl(Fs.State.words(t9)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.norm{+a, +c}:
      +t10: Fl.State = Fl.State{Fl.Code.norm{a, c}, e, F}
      Rn.last.do(p, t10, t10, K.le.refl(Fs.State.words(t10)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.arm{+a, +k, +r, +c, +o, +d}:
      +t11: Fl.State = Fl.State{Fl.Code.arm{a, k, r, c, o, d}, e, F}
      Rn.last.do(p, t11, t11, K.le.refl(Fs.State.words(t11)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.more{+a, +c, +d}:
      +t12: Fl.State = Fl.State{Fl.Code.more{a, c, d}, e, F}
      Rn.last.do(p, t12, t12, K.le.refl(Fs.State.words(t12)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.num{+t, +a, +c, +d}:
      +t13: Fl.State = Fl.State{Fl.Code.num{t, a, c, d}, e, F}
      Rn.last.do(p, t13, t13, K.le.refl(Fs.State.words(t13)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.test{+r, +a, +b, +c, +d}:
      +t14: Fl.State = Fl.State{Fl.Code.test{r, a, b, c, d}, e, F}
      Rn.last.do(p, t14, t14, K.le.refl(Fs.State.words(t14)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.len{+a, +c, +d}:
      +t15: Fl.State = Fl.State{Fl.Code.len{a, c, d}, e, F}
      Rn.last.do(p, t15, t15, K.le.refl(Fs.State.words(t15)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.at{+a, +b, +b2, +c, +d}:
      +t16: Fl.State = Fl.State{Fl.Code.at{a, b, b2, c, d}, e, F}
      Rn.last.do(p, t16, t16, K.le.refl(Fs.State.words(t16)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      +t17: Fl.State = Fl.State{Fl.Code.put{a, b, b2, x, c, d}, e, F}
      Rn.last.do(p, t17, t17, K.le.refl(Fs.State.words(t17)), f0 => f0, Inr{Inl{{==}}})
    case Fl.Code.stuck{}:
      Rn.last.do(p, Fl.State{c, e, F}, Fl.State{c, e, F}, K.le.refl(Fs.State.words(Fl.State{c, e, F})), f0 => f0, Inr{Inl{{==}}})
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

def same.step(s: Fl.Step, +p: Fs.Prog, +ok: En.Ok(p)) -> Rn.Seg(p, s, s):
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +F}}:
      same(c, p, ok, e, F)
    case Fl.Step.done{_}:
      Inr{(0n, (0n, (Inl{{==}}, {==})))}
    case Fl.Step.stuck{}:
      Rn.seg.stuck(p)
    case Fl.Step.wrong{}:
      Rn.seg.wrong(p, s)

def stretch(+p: Fs.Prog, +ok: En.Ok(p), +s: Fl.Step, +t: Fl.Step, r: Rn.R(p, s, t)) -> Rn.Seg(p, s, t):
  match r:
    case Inl{e}:
      %e : Rn.Seg(p, s, _)
      same.step(s, p, ok)
    case Inr{Tuple{+h, Tuple{+all, Tuple{+b, Tuple{+vs, Tuple{+F, en}}}}}}:
      {\{Fl.Block: +f => +w => +n => +c => \{Tuple: home => \{Tuple: r2 => \{Tuple: l => \{Tuple: a => d => (%Equal.sym(Fl.Step, s, Ba.At(c, vs, F), a) : Rn.Seg(p, _, t); %Equal.sym(Fl.Step, t, Ba.At(Rn.Block.joined(h, all, f, w, n, c), vs, F), d) : Rn.Seg(p, Ba.At(c, vs, F), _); Bl.block(p, ok, h, all, home, f, w, n, c, vs, F, r2, l)); \{}}; \{}}; \{}}; \{}}; \{}} : @b2: Fl.Block -> @en2: Rn.At(p, h, all, b2, vs, F, s, t) -> Rn.Seg(p, s, t)}(b, en)

# A run
# -----

# the words of a run in two parts
def words.add(a: Nat, +b: Nat, +bs: Rn.Bs(), s: Fl.Step) -> {Fs.Run.words(Nat.add(a, b), bs, s) == Nat.max(Fs.Run.words(a, bs, s), Fs.Run.words(b, bs, Fl.State.run(a, bs, s))) : Nat}:
  match a s:
    case 0n _:
      {==}
    case 1n++m Fl.Step.next{+u}:
      +t1 = Fl.State.step(bs, u)
      +t4 = Fl.State.run(m, bs, t1)
      -t3 = Nat.max(Fs.Run.words(m, bs, t1), Fs.Run.words(b, bs, t4))
      -t2 = Nat.max(Nat.max(Fs.State.words(u), Fs.Run.words(m, bs, t1)), Fs.Run.words(b, bs, t4))
      %Equal.sym(Nat, Fs.Run.words(Nat.add(m, b), bs, t1), t3, words.add(m, b, bs, t1)) :
        {Nat.max(Fs.State.words(u), _) == t2 : Nat}
      Equal.sym(Nat, t2, Nat.max(Fs.State.words(u), t3), A1.max.assoc(Fs.State.words(u), Fs.Run.words(m, bs, t1), Fs.Run.words(b, bs, t4)))
    case 1n++m Fl.Step.done{+v}:
      By.nat(b, b2 => {0n == Fs.Run.words(b2, bs, Fl.Step.done{v}) : Nat}, {==}, _ => {==})
    case 1n++m Fl.Step.stuck{}:
      By.nat(b, b3 => {0n == Fs.Run.words(b3, bs, Fl.Step.stuck{}) : Nat}, {==}, _ => {==})
    case 1n++m Fl.Step.wrong{}:
      By.nat(b, b4 => {0n == Fs.Run.words(b4, bs, Fl.Step.wrong{}) : Nat}, {==}, _ => {==})

def Goal(+p: Fs.Prog, +n: Nat, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt(Rn.Wrong(p, s), Hp.Ex(Nat, +a => Hp.Ex(Nat, +b => K.P2(Js.Ends(Fl.State.run(Nat.add(n, a), Js.Raw(p), s), Fl.State.run(Nat.add(n, b), Js.Mid(p), t)), K.Yes(Nat.is_le(Fs.Run.words(Nat.add(n, b), Js.Mid(p), t), Fs.Run.words(Nat.add(n, a), Js.Raw(p), s)))))))

def ends(+p: Fs.Prog, +s: Fl.Step, +t: Fl.Step, r: Rn.R(p, s, t)) -> Js.Ends(s, t):
  match r:
    case Inl{e}:
      %e : Js.Ends(s, _)
      {\{Fl.Step.next: _ => Unit{}; \{Fl.Step.done: _ => {==}; \{Fl.Step.stuck: Unit{}; \{Fl.Step.wrong: Unit{}; \{}}}}} : @s2: Fl.Step -> Js.Ends(s2, s2)}(s)
    case Inr{Tuple{+h, Tuple{+all, Tuple{+b, Tuple{+vs, Tuple{+F, en}}}}}}:
      {\{Fl.Block: f => w => n => +c => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: a => d => (%Equal.sym(Fl.Step, s, Ba.At(c, vs, F), a) : Js.Ends(_, t); %Equal.sym(Fl.Step, t, Ba.At(Rn.Block.joined(h, all, f, w, n, c), vs, F), d) : Js.Ends(Ba.At(c, vs, F), _); Unit{}); \{}}; \{}}; \{}}; \{}}; \{}} : @b2: Fl.Block -> @en2: Rn.At(p, h, all, b2, vs, F, s, t) -> Js.Ends(s, t)}(b, en)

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

# (1+i) + (m+a) steps are 1+m + (i+a)

def goes(n: Nat, +p: Fs.Prog, +ok: En.Ok(p), +s: Fl.Step, +t: Fl.Step, r: Rn.R(p, s, t)) -> Goal(p, n, s, t):
  match n:
    case 0n:
      Inr{(0n, (0n, ((%zero.run(Js.Raw(p), s) : Js.Ends(_, Fl.State.run(0n, Js.Mid(p), t)); %zero.run(Js.Mid(p), t) : Js.Ends(s, _); ends(p, s, t, r)), (%{\{Fl.Step.next: _ => {==}; \{Fl.Step.done: _ => {==}; \{Fl.Step.stuck: {==}; \{Fl.Step.wrong: {==}; \{}}}}} : @s2: Fl.Step -> {0n == Fs.Run.words(0n, Js.Mid(p), s2) : Nat}}(t) : K.Yes(Nat.is_le(_, Fs.Run.words(0n, Js.Raw(p), s))); By.nat(Fs.Run.words(0n, Js.Raw(p), s), a => K.Yes(Nat.is_le(0n, a)), {==}, _ => {==})))))}
    case 1n++m:
      {\{Inl: w2189 => Inl{w2189}; \{Inr: \{Tuple: +i => (+t1 = Fl.State.run(1n+i, Js.Raw(p), s); \{Tuple: +j => (+t2 = Fl.State.run(1n+j, Js.Mid(p), t); \{Tuple: r2 => l => {\{Inl: w => Inl{Wr.wrong.run(1n+i, Js.Raw(p), s, t1, {==}, w)}; \{Inr: \{Tuple: +a2 => (-t6 = Fl.State.run(Nat.add(m, a2), Js.Raw(p), t1); (-t4 = Nat.add(1n+i, Nat.add(m, a2)); (-t3 = Nat.max(Fs.Run.words(1n+i, Js.Raw(p), s), Fs.Run.words(Nat.add(m, a2), Js.Raw(p), t1)); \{Tuple: +b => (-t5 = Nat.add(1n+j, Nat.add(m, b)); \{Tuple: en => le => Inr{(Nat.add(i, a2), (Nat.add(j, b), ( (%K.count(i, m, a2) : Js.Ends(Fl.State.run(_, Js.Raw(p), s), Fl.State.run(Nat.add(1n+m, Nat.add(j, b)), Js.Mid(p), t)); %K.count(j, m, b) : Js.Ends(Fl.State.run(t4, Js.Raw(p), s), Fl.State.run(_, Js.Mid(p), t)); %Equal.sym(Fl.Step, Fl.State.run(t4, Js.Raw(p), s), t6, Wf.run.add(1n+i, Nat.add(m, a2), Js.Raw(p), s)) : Js.Ends(_, Fl.State.run(t5, Js.Mid(p), t)); %Equal.sym(Fl.Step, Fl.State.run(t5, Js.Mid(p), t), Fl.State.run(Nat.add(m, b), Js.Mid(p), t2), Wf.run.add(1n+j, Nat.add(m, b), Js.Mid(p), t)) : Js.Ends(t6, _); en), (%K.count(i, m, a2) : K.Yes(Nat.is_le(Fs.Run.words(Nat.add(1n+m, Nat.add(j, b)), Js.Mid(p), t), Fs.Run.words(_, Js.Raw(p), s))); %K.count(j, m, b) : K.Yes(Nat.is_le(Fs.Run.words(_, Js.Mid(p), t), Fs.Run.words(t4, Js.Raw(p), s))); %Equal.sym(Nat, Fs.Run.words(t4, Js.Raw(p), s), t3, words.add(1n+i, Nat.add(m, a2), Js.Raw(p), s)) : K.Yes(Nat.is_le(Fs.Run.words(t5, Js.Mid(p), t), _)); %Equal.sym(Nat, Fs.Run.words(t5, Js.Mid(p), t), Nat.max(Fs.Run.words(1n+j, Js.Mid(p), t), Fs.Run.words(Nat.add(m, b), Js.Mid(p), t2)), words.add(1n+j, Nat.add(m, b), Js.Mid(p), t)) : K.Yes(Nat.is_le(_, t3)); Rn.max.both(Fs.Run.words(1n+j, Js.Mid(p), t), Fs.Run.words(Nat.add(m, b), Js.Mid(p), t2), Fs.Run.words(1n+i, Js.Raw(p), s), Fs.Run.words(Nat.add(m, a2), Js.Raw(p), t1), l, le)))))}; \{}}); \{}}))); \{}}; \{}}} : @g2: Goal(p, m, t1, t2) -> Goal(p, 1n+m, s, t)}(goes(m, p, ok, t1, t2, r2)); \{}}); \{}}); \{}}; \{}}} : @k2: Rn.Seg(p, s, t) -> Goal(p, 1n+m, s, t)}(stretch(p, ok, s, t, r))

# LAW: a joined turn goes as the turn
def Js.a_joined_turn_goes_the_same(p, ok, k, i, n):
  goes(n, p, ok, Fl.Step.next{Fs.Turn.start(k, i)}, Fl.Step.next{Fs.Turn.start(k, i)}, Inl{{==}})
