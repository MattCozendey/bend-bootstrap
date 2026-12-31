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

# Words
# -----

def at.move(first: Bool, -E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -n: Nat, -u: Nat, h: R.Held.at(first, R.Cx{E, s0, w0, nb, kf, pl}, n, u)) ->
  R.Held.at(first, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, u):
  match first:
    case True{}:
      h
    case False{}:
      h

def held.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -n: Nat, -c: Nat, -v: Nat, h: R.Held(R.Cx{E, s0, w0, nb, kf, pl}, n, c, v)) ->
  R.Held(R.Cx{E, s0, w0, nb2, kf2, pl2}, n, c, v):
  match h:
    case Tuple{+first, Tuple{+u, Tuple{a, b}}}:
      (first, (u, (at.move(first, E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, u, a), b)))

def ever.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -v: Nat, h: R.Ever(R.Cx{E, s0, w0, nb, kf, pl}, v)) -> R.Ever(R.Cx{E, s0, w0, nb2, kf2, pl2}, v):
  match h:
    case Tuple{+n, a}:
      (n, held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, 8n, v, a))

def gets.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -n: Nat, -p: Cd.Step, -c: Nat, -v: Nat, h: N.Gets(R.Cx{E, s0, w0, nb, kf, pl}, n, p, c, v)) ->
  N.Gets(R.Cx{E, s0, w0, nb2, kf2, pl2}, n, p, c, v):
  match h:
    case Tuple{+m, Tuple{a, Tuple{b, d}}}:
      (m, (a, (b, held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, m, c, v, d))))

def had.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -p: Cd.Step, -gs: List<&2, Cd.Frame>, h: R.Had(R.Cx{E, s0, w0, nb, kf, pl}, p, gs)) -> R.Had(R.Cx{E, s0, w0, nb2, kf2, pl2}, p, gs):
  h

def made.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -gs: List<&2, Cd.Frame>, h: R.Made(R.Cx{E, s0, w0, nb, kf, pl}, gs)) -> R.Made(R.Cx{E, s0, w0, nb2, kf2, pl2}, gs):
  h

# Starts
# ------

def place.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -l: D.Fit, -t: Dr.Tpl, +n: Nat, +env: Fl.Val, +gs: List<&2, Cd.Frame>, h: N.Place(l, t, R.Cx{E, s0, w0, nb, kf, pl}, n, env, gs)) ->
  N.Place(l, t, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, env, gs):
  match h:
    case Tuple{a, Tuple{b, Tuple{+ys, Tuple{d, e}}}}:
      (a, (held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, 4n, D.Tpl.words(t, E, env, gs), b), (ys, (d, held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, 5n, R.Gives(ys, gs), e)))))

def called.move(w: Fl.Way, f: Nt.Fn, -E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, +n: Nat, h: N.Called(w, f, R.Cx{E, s0, w0, nb, kf, pl}, n)) -> N.Called(w, f, R.Cx{E, s0, w0, nb2, kf2, pl2}, n):
  match w f:
    case Fl.Way.run{} Nt.Fn.def{Nt.Side.call{}, _, 0n}:
      held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, 4n, R.Step.size(Cd.State.run(n, D.Env.defs(E), s0)), h)
    case Fl.Way.run{} Nt.Fn.def{Nt.Side.call{}, _, 1n+_}:
      Unit{}
    case Fl.Way.run{} Nt.Fn.def{Nt.Side.value{}, _, _}:
      Unit{}
    case Fl.Way.run{} Nt.Fn.def{Nt.Side.tree{}, _, _}:
      Unit{}
    case Fl.Way.run{} Nt.Fn.rt{_}:
      Unit{}
    case Fl.Way.fun{_} _:
      held.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, 4n, R.Step.size(Cd.State.run(n, D.Env.defs(E), s0)), h)
    case Fl.Way.frame{} _:
      Unit{}
    case Fl.Way.exp{} _:
      Unit{}

def begins.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, +f: Nt.Fn, +t: Dr.Tpl, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +gs: List<&2, Cd.Frame>, h: N.Begins(f, t, R.Cx{E, s0, w0, nb, kf, pl}, n, env, fs, gs)) ->
  N.Begins(f, t, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, env, fs, gs):
  match h:
    case Tuple{a, Tuple{b, Tuple{d, e}}}:
      (a, (b, (place.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, D.Fn.gets(E, f), t, n, env, gs, d), called.move(R.Tpl.way(t), f, E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, e))))

def enters.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, +g: Nt.Fn, -w: Fl.Way, -n: Nat, -q: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, h: N.Enters(g, w, R.Cx{E, s0, w0, nb, kf, pl}, n, q, env, fs)) ->
  N.Enters(g, w, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, q, env, fs):
  match h:
    case Tuple{+t, Tuple{+m, Tuple{+gs, Tuple{a, Tuple{b, d}}}}}:
      (t, (m, (gs, (a, (b, begins.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, g, t, m, env, fs, gs, d))))))

# Ends
# ----

def rets.move(-E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -n: Nat, -v: Fl.Val, -fs: List<&2, Fl.Frame>, h: N.Rets(R.Cx{E, s0, w0, nb, kf, pl}, n, v, fs)) -> N.Rets(R.Cx{E, s0, w0, nb2, kf2, pl2}, n, v, fs):
  match h:
    case Tuple{+u, Tuple{+gs, Tuple{+g, Tuple{a, Tuple{b, Tuple{d, e}}}}}}:
      (u, (gs, (g, (a, (b, (d, gets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, Cd.Step.ret(u, gs), 4n, R.Hands(u, gs), e)))))))

def pops.move(fs: List<&2, Fl.Frame>, -E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -n: Nat, -q: Nat, +v: Fl.Val, h: N.Pops(fs, R.Cx{E, s0, w0, nb, kf, pl}, n, q, v)) -> N.Pops(fs, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, q, v):
  match fs:
    case Con{Fl.Frame{+g, +vs}, +rest}:
      enters.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, g, Fl.Way.frame{}, n, q, Fl.Val.con{v, vs}, rest, h)
    case Nil{}:
      h

def ret.move(b: Bool, +fs: List<&2, Fl.Frame>, -E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -n: Nat, -q: Nat, +v: Fl.Val, h: R.Data.if(b, N.Rets(R.Cx{E, s0, w0, nb, kf, pl}, n, v, fs), N.Pops(fs, R.Cx{E, s0, w0, nb, kf, pl}, n, q, v))) ->
  R.Data.if(b, N.Rets(R.Cx{E, s0, w0, nb2, kf2, pl2}, n, v, fs), N.Pops(fs, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, q, v)):
  match b:
    case True{}:
      rets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, v, fs, h)
    case False{}:
      pops.move(fs, E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, q, v, h)

def end.move(e: Fl.State, -E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -nb2: Nat, -kf: List<&2, Cd.Frame>, -kf2: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, -n: Nat, -q: Nat, h: N.End.right(e, R.Cx{E, s0, w0, nb, kf, pl}, n, q)) -> N.End.right(e, R.Cx{E, s0, w0, nb2, kf2, pl2}, n, q):
  match e:
    case Fl.State{Fl.Code.ret{_}, +env, +fs}:
      match h:
        case Tuple{+v, Tuple{a, Tuple{+b, d}}}:
          (v, (a, (b, ret.move(b, fs, E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, q, v, d))))
    case Fl.State{Fl.Code.eval{_}, +env, +fs}:
      match h:
        case Tuple{+u, Tuple{+gs, Tuple{a, Tuple{b, d}}}}:
          (u, (gs, (a, (b, gets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, Cd.Step.eval(u, gs), 0n, R.Hands(u, gs), d)))))
    case Fl.State{Fl.Code.app{+z, _, _}, +env, +fs}:
      match h:
        case Tuple{+u, Tuple{+v, Tuple{+gs, Tuple{a, Tuple{b, Tuple{c, Tuple{d, d2}}}}}}}:
          (u, (v, (gs, (a, (b, (c, (gets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, Cd.Step.app(D.Env.defs(E), z, u, v, gs), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs)), d), had.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, Cd.Step.app(D.Env.defs(E), z, u, v, gs), gs, d2))))))))
    case Fl.State{Fl.Code.apply{+z, _, _}, +env, +fs}:
      match h:
        case Tuple{+u, Tuple{+v, Tuple{+gs, Tuple{a, Tuple{b, Tuple{c, Tuple{c2, Tuple{d, d2}}}}}}}}:
          (u, (v, (gs, (a, (b, (c, (c2, (gets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, Cd.Step.apply(D.Env.defs(E), z, u, v, gs), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs)), d), made.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, gs, d2)))))))))
    case Fl.State{Fl.Code.min{_, _}, +env, +fs}:
      match h:
        case Tuple{+u, Tuple{+v, Tuple{+gs, Tuple{a, Tuple{b, Tuple{c, Tuple{d, d2}}}}}}}:
          (u, (v, (gs, (a, (b, (c, (gets.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, Cd.Step.min(u, v, gs), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs)), d), made.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, gs, d2))))))))
    case Fl.State{Fl.Code.jump{+g, _}, +env, +fs}:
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
    case Tuple{+j, Tuple{+e, Tuple{a, Tuple{Tuple{b, i}, d}}}}:
      (j, (e, (a, ((ever.move(E, s0, w0, nb, nb2, kf, kf2, pl, pl2, Fs.Run.words(j, Fs.Prog.blocks(p), Fl.Step.next{s}), b), i), end.move(e, E, s0, w0, nb, nb2, kf, kf2, pl, pl2, n, q, d)))))
