# Drive: the facts of a run of K do not name where a block starts
# ===============================================================
#
# R.Cx also says where the block at hand starts: after nb steps, on the frames kf, with a
# plain version or not (pl). What K does and held is the same for another block.

import Base
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Naive/spec.bend as Sp
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ../../../Shared/proofs/split.bend as By

# Words
# -----

def held.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -n: Nat, -c: Nat, -v: Nat, h: R.Held(R.Cx{E, s0, w0, nb, kf, pl}, n, c, v)) ->
  R.Held(R.Cx{E, s0, w0, nb2, kf2, pl2}, n, c, v):
  match h:
    case Tuple{+first, Tuple{+u, Tuple{a, b}}}:
      (first, (u, (By.bool(first, first2 => @h2: R.Held.at(first2, R.Cx{E, s0, w0, nb, kf, pl}, n, u) -> R.Held.at(first2, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, u), h2 => h2, h2 => h2)(a), b)))

def gets.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -n: Nat, -p: Cd.Step, -c: Nat, -v: Nat, h: N.Gets(R.Cx{E, s0, w0, nb, kf, pl}, n, p, c, v)) ->
  N.Gets(R.Cx{E, s0, w0, nb2, kf2, pl2}, n, p, c, v):
  match h:
    case Tuple{+m, Tuple{a, Tuple{b, d}}}:
      (m, (a, (b, held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, m, c, v, d))))

# Starts
# ------

def place.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -l: D.Fit, -t: Dr.Tpl, +n: Nat, +env: Fl.Val, +gs: List<&2, Cd.Frame>, h: N.Place(l, t, R.Cx{E, s0, w0, nb, kf, pl}, n, env, gs)) ->
  N.Place(l, t, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, env, gs):
  match h:
    case Tuple{a, Tuple{b, Tuple{+ys, Tuple{d, e}}}}:
      (a, (held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, 4n, D.Tpl.words(t, E, env, gs), b), (ys, (d, held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, 5n, R.Gives(ys, gs), e)))))

def enters.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, +g: Nt.Fn, -w: Fl.Way, -n: Nat, -q: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, h: N.Enters(g, w, R.Cx{E, s0, w0, nb, kf, pl}, n, q, env, fs)) ->
  N.Enters(g, w, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, q, env, fs):
  match h:
    case Tuple{+t, Tuple{+m, Tuple{+gs, Tuple{a, Tuple{b, d}}}}}:
      (t, (m, (gs, (a, (b, {\{Tuple: a2 => \{Tuple: b2 => \{Tuple: d2 => e => (a2, (b2, (place.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, D.Fn.gets(E, g), t, m, env, gs, d2), {\{Fl.Way.run: \{Nt.Fn.def: \{Nt.Side.call: _ => \{Zero: h2 => held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, m, 4n, R.Step.size(Cd.State.run(m, D.Env.defs(E), s0)), h2); \{Succ: _ => h2 => Unit{}; \{}}}; \{Nt.Side.value: _ => _ => h2 => Unit{}; \{Nt.Side.tree: _ => _ => h2 => Unit{}; \{}}}}; \{Nt.Fn.rt: _ => h2 => Unit{}; \{}}}; \{Fl.Way.fun: _ => _ => h2 => held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, m, 4n, R.Step.size(Cd.State.run(m, D.Env.defs(E), s0)), h2); \{Fl.Way.frame: _ => h2 => Unit{}; \{Fl.Way.exp: _ => h2 => Unit{}; \{}}}}} : @w2: Fl.Way -> @f2: Nt.Fn -> @h2: N.Called(w2, f2, R.Cx{E, s0, w0, nb, kf, pl}, m) -> N.Called(w2, f2, R.Cx{E, s0, w0, nb2, kf2, pl2}, m)}(R.Tpl.way(t), g, e)))); \{}}; \{}}; \{}} : @h3: N.Begins(g, t, R.Cx{E, s0, w0, nb, kf, pl}, m, env, fs, gs) -> N.Begins(g, t, R.Cx{E, s0, w0, nb2, kf2, pl2}, m, env, fs, gs)}(d))))))

def end.move(e: Fl.State, -E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -n: Nat, -q: Nat, h: N.End.right(e, R.Cx{E, s0, w0, nb, kf, pl}, n, q)) -> N.End.right(e, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, q):
  match e:
    case Fl.State{Fl.Code.ret{_}, _, +fs}:
      match h:
        case Tuple{+v, Tuple{a, Tuple{+b, d}}}:
          (v, (a, (b, By.bool(b, b2 => @h2: R.Data.if(b2, N.Rets(R.Cx{E, s0, w0, nb, kf, pl}, n, v, fs), N.Pops(fs, R.Cx{E, s0, w0, nb, kf, pl}, n, q, v)) -> R.Data.if(b2, N.Rets(R.Cx{E, s0, w0, nb2, kf2, pl2}, n, v, fs), N.Pops(fs, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, q, v)), h2 => {\{Tuple: +u2 => \{Tuple: +gs2 => \{Tuple: +g2 => \{Tuple: a2 => \{Tuple: b3 => \{Tuple: d2 => e2 => (u2, (gs2, (g2, (a2, (b3, (d2, gets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, Cd.Step.ret(u2, gs2), 4n, R.Hands(u2, gs2), e2))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h3: N.Rets(R.Cx{E, s0, w0, nb, kf, pl}, n, v, fs) -> N.Rets(R.Cx{E, s0, w0, nb2, kf2, pl2}, n, v, fs)}(h2), h2 => {\{Con: \{Fl.Frame: +g3 => +vs2 => +rest => h4 => enters.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, g3, Fl.Way.frame{}, n, q, Fl.Val.con{v, vs2}, rest, h4); \{}}; \{Nil: h4 => h4; \{}}} : @fs2: List<&2, Fl.Frame> -> @h4: N.Pops(fs2, R.Cx{E, s0, w0, nb, kf, pl}, n, q, v) -> N.Pops(fs2, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, q, v)}(fs, h2))(d))))
    case Fl.State{Fl.Code.eval{_}, _, _}:
      match h:
        case Tuple{+u, Tuple{+gs, Tuple{a, Tuple{b, d}}}}:
          (u, (gs, (a, (b, gets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, Cd.Step.eval(u, gs), 0n, R.Hands(u, gs), d)))))
    case Fl.State{Fl.Code.app{+z, _, _}, _, _}:
      match h:
        case Tuple{+u, Tuple{+v, Tuple{+gs, Tuple{a, Tuple{b, Tuple{c, d}}}}}}:
          (u, (v, (gs, (a, (b, (c, gets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, Cd.Step.app(D.Env.defs(E), z, u, v, gs), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs)), d)))))))
    case Fl.State{Fl.Code.apply{+z, _, _}, _, _}:
      match h:
        case Tuple{+u, Tuple{+v, Tuple{+gs, Tuple{a, Tuple{b, Tuple{c, Tuple{c2, d}}}}}}}:
          (u, (v, (gs, (a, (b, (c, (c2, gets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, Cd.Step.apply(D.Env.defs(E), z, u, v, gs), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs)), d))))))))
    case Fl.State{Fl.Code.min{_, _}, _, _}:
      match h:
        case Tuple{+u, Tuple{+v, Tuple{+gs, Tuple{a, Tuple{b, Tuple{c, d}}}}}}:
          (u, (v, (gs, (a, (b, (c, gets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, Cd.Step.min(u, v, gs), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs)), d)))))))
    case Fl.State{Fl.Code.jump{+g, _}, _, +fs}:
      match h:
        case Tuple{+vs, Tuple{a, b}}:
          (vs, (a, enters.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, g, Fl.Way.run{}, n, q, vs, fs, b)))
    case Fl.State{Fl.Code.op{_, _}, _, _}:
      h
    case Fl.State{Fl.Code.push{_, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.open{_, _}, _, _}:
      h
    case Fl.State{Fl.Code.split{_, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.pair{_, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.unpair{_, _}, _, _}:
      h
    case Fl.State{Fl.Code.data{_, _}, _, _}:
      h
    case Fl.State{Fl.Code.rfl{_, _}, _, _}:
      h
    case Fl.State{Fl.Code.mat{_, _, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.norm{_, _}, _, _}:
      h
    case Fl.State{Fl.Code.arm{_, _, _, _, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.more{_, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.num{_, _, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.test{_, _, _, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.len{_, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.at{_, _, _, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.put{_, _, _, _, _, _}, _, _}:
      h
    case Fl.State{Fl.Code.stuck{}, _, _}:
      h

# what the program does from a state on, beside the same run of K
def runs.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, +p: Fs.Prog, -n: Nat, -q: Nat, +s: Fl.State, h: N.Runs(p, R.Cx{E, s0, w0, nb, kf, pl}, n, q, s)) -> N.Runs(p, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, q, s):
  match h:
    case Tuple{+j, Tuple{+e, Tuple{a, Tuple{b, d}}}}:
      (j, (e, (a, ({\{Tuple: +n2 => a2 => (n2, held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n2, 8n, Fs.Run.words(j, Fs.Prog.blocks(p), Fl.Step.next{s}), a2)); \{}} : @h2: R.Ever(R.Cx{E, s0, w0, nb, kf, pl}, Fs.Run.words(j, Fs.Prog.blocks(p), Fl.Step.next{s})) -> R.Ever(R.Cx{E, s0, w0, nb2, kf2, pl2}, Fs.Run.words(j, Fs.Prog.blocks(p), Fl.Step.next{s}))}(b), end.move(e, E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, q, d)))))
