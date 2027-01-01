# flat: codes that want a stored pair
# ===================================
#
# Flat splits a pair with the instruction `pair`, which wants two values in memory, when the
# code takes the first one apart (Fa.Code.needs_pair). A constructor that is stored in
# another way has a label there: then this code is stuck, so K is stuck too.

import Base
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Kt
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/run_steps.bend as Rs
import ../impl.bend as Fa

# Runs that go on
# ---------------

def fine.use(ok: Bool, +bs: List<&2, Fl.Block>, +s: Fl.State, +j: Nat, +e: Fl.State, -G: Type, r: {Fl.State.run(j, bs, Fl.State.step.if(ok, bs, s)) == Fl.Step.next{e} : Fl.Step}, f: @+r: {Fl.State.run(j, bs, Fl.State.step.of(bs, s)) == Fl.Step.next{e} : Fl.Step} -> G) -> G:
  match ok:
    case True{}:
      f(r)
    case False{}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)

def with.use(v: Maybe<&2, Fl.Val>, -h: Fl.Val -> Fl.Step, +bs: List<&2, Fl.Block>, +j: Nat, +e: Fl.State, -G: Type, r: {Fl.State.run(j, bs, Fl.Step.with(v, h)) == Fl.Step.next{e} : Fl.Step}, f: @+w: Fl.Val -> @+r: {Fl.State.run(j, bs, h(w)) == Fl.Step.next{e} : Fl.Step} -> G) -> G:
  match v:
    case Some{+w}:
      f(w)(r)
    case None{}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)

def open.use(v: Fl.Val, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +bs: List<&2, Fl.Block>, +j: Nat, +e: Fl.State, -G: Type, r: {Fl.State.run(j, bs, Fl.Step.open(v, c, env, fs)) == Fl.Step.next{e} : Fl.Step},
  f: @+a: Fl.Val -> @+b: Fl.Val -> @+r: {Fl.State.run(j, bs, Fl.Step.next{Fl.State{c, Fl.Val.snoc(Fl.Val.snoc(env, a), b), fs}}) == Fl.Step.next{e} : Fl.Step} -> G) -> G:
  match v:
    case Fl.Val.con{+a, +b}:
      f(a)(b)(r)
    case Fl.Val.lab{_}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.rfl{}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.opq{}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.tup{_, _, _}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.ctor{_, _}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.nat{_}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.u32{_}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.word{_, _}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.odd{_}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.fun{_, _}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.exp{_, _}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)
    case Fl.Val.nil{}:
      Kt.no.next(G, j, bs, Fl.Step.wrong{}, {==}, e, r)

# Labels
# ------

def loc.val(a: Fl.Atom, +i: Nat, +env: Fl.Val, -k: List<&2, Word(8n)>, h: R.True(Fa.Atom.is_loc(a, i)), e: {Fl.Val.at(env, i) == Some{Fl.Val.lab{k}} : Maybe<&2, Fl.Val>}) -> {Fl.Atom.val(env, a) == Some{Fl.Val.lab{k}} : Maybe<&2, Fl.Val>}:
  match a:
    case Fl.Atom.loc{+j}:
      %Equal.sym(Nat, j, i, Rs.nat.eq(j, i, h)) : {Fl.Val.at(env, _) == Some{Fl.Val.lab{k}} : Maybe<&2, Fl.Val>}
      e
    case Fl.Atom.imm{+v}:
      Tk.ff({Some{v} == Some{Fl.Val.lab{k}} : Maybe<&2, Fl.Val>}, h)

# the state s is the end of the run
def end.stuck(-G: Type, +s: Fl.State, +e: Fl.State, -x: R.Cx, -n: Nat, -q: Nat, r: {Fl.Step.next{s} == Fl.Step.next{e} : Fl.Step}, g: N.End.right(e, x, n, q), f: @h: N.End.right(s, x, n, q) -> G) -> G:
  f((%Equal.sym(Fl.State, s, e, Kt.next.inj(s, e, r)) : N.End.right(_, x, n, q); g))

# the instruction that starts the code is stuck
def ask.stuck(-G: Type, j: Nat, +v: Maybe<&2, Fl.Val>, -h: Fl.Val -> Fl.Step, +ok: Bool, +s: Fl.State, +e: Fl.State, +bs: List<&2, Fl.Block>, -k: List<&2, Word(8n)>, -x: R.Cx, -n: Nat, -q: Nat, a: {v == Some{Fl.Val.lab{k}} : Maybe<&2, Fl.Val>}, b: {h(Fl.Val.lab{k}) == Fl.Step.stuck{} : Fl.Step},
  st: {Fl.State.step(bs, s) == Fl.State.step.if(ok, bs, s) : Fl.Step}, sf: {Fl.State.step.of(bs, s) == Fl.Step.with(v, h) : Fl.Step}, r: {Fl.State.run(j, bs, Fl.Step.next{s}) == Fl.Step.next{e} : Fl.Step}, g: N.End.right(e, x, n, q), f: @h: N.End.right(s, x, n, q) -> G) -> G:
  match j:
    case 0n:
      end.stuck(G, s, e, x, n, q, r, g, f)
    case 1n+(+i):
      fine.use(ok, bs, s, i, e, G, (%st : {Fl.State.run(i, bs, _) == Fl.Step.next{e} : Fl.Step}; r), r2 =>
        Kt.no.next(G, i, bs, Fl.Step.stuck{}, {==}, e, (%b : {Fl.State.run(i, bs, _) == Fl.Step.next{e} : Fl.Step};
          (%a : {Fl.State.run(i, bs, Fl.Step.with(_, h)) == Fl.Step.next{e} : Fl.Step}; (%sf : {Fl.State.run(i, bs, _) == Fl.Step.next{e} : Fl.Step}; r2) : {Fl.State.run(i, bs, Fl.Step.with(Some{Fl.Val.lab{k}}, h)) == Fl.Step.next{e} : Fl.Step}))))

# LEMMA: the code d wants a pair at the level i, where the block has a label
def needs.stuck(d: Fl.Code, j: Nat, m: Nat, +i: Nat, +bs: List<&2, Fl.Block>, +env: Fl.Val, +fs: List<&2, Fl.Frame>, -x: R.Cx, -n: Nat, -q: Nat, +k: List<&2, Word(8n)>, +e: Fl.State, +a: {Fl.Val.at(env, i) == Some{Fl.Val.lab{k}} : Maybe<&2, Fl.Val>}, +w: R.True(Fa.Code.needs_pair(d, i, m)),
  +r: {Fl.State.run(j, bs, Fl.Step.next{Fl.State{d, env, fs}}) == Fl.Step.next{e} : Fl.Step}, +g: N.End.right(e, x, n, q)) -> N.Halts(x, fs):
  match d j m:
    case Fl.Code.op{+o, +c} 0n _:
      end.stuck(N.Halts(x, fs), Fl.State{Fl.Code.op{o, c}, env, fs}, e, x, n, q, r, g, h => Tk.snd({Fl.State.step(Nil{}, Fl.State{Fl.Code.op{o, c}, env, fs}) == Fl.Step.stuck{} : Fl.Step}, N.Halts(x, fs), h))
    case Fl.Code.op{+o, +c} 1n+(+j2) 1n+(+m2):
      fine.use(Fl.Op.is_fine(o, env), bs, Fl.State{Fl.Code.op{o, c}, env, fs}, j2, e, N.Halts(x, fs), r, r2 =>
        with.use(Fl.Op.run(o, env), v => Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, v), fs}}, bs, j2, e, N.Halts(x, fs), r2, v => r3 =>
          needs.stuck(c, j2, m2, i, bs, Fl.Val.snoc(env, v), fs, x, n, q, k, e, Tk.at.grow(env, Fl.Val.snoc(env, v), i, Fl.Val.lab{k}, Tk.snoc.more(env, v), a), w, r3, g)))
    case Fl.Code.op{+o, +c} 1n+_ 0n:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.open{+b, +c} 0n _:
      end.stuck(N.Halts(x, fs), Fl.State{Fl.Code.open{b, c}, env, fs}, e, x, n, q, r, g, h => Tk.snd({Fl.State.step(Nil{}, Fl.State{Fl.Code.open{b, c}, env, fs}) == Fl.Step.stuck{} : Fl.Step}, N.Halts(x, fs), h))
    case Fl.Code.open{+b, +c} 1n+(+j2) 1n+(+m2):
      with.use(Fl.Atom.val(env, b), v => Fl.Step.open(v, c, env, fs), bs, j2, e, N.Halts(x, fs), r, v => r2 =>
        open.use(v, c, env, fs, bs, j2, e, N.Halts(x, fs), r2, y => z => r3 =>
          needs.stuck(c, j2, m2, i, bs, Fl.Val.snoc(Fl.Val.snoc(env, y), z), fs, x, n, q, k, e,
            Tk.at.grow(Fl.Val.snoc(env, y), Fl.Val.snoc(Fl.Val.snoc(env, y), z), i, Fl.Val.lab{k}, Tk.snoc.more(Fl.Val.snoc(env, y), z), Tk.at.grow(env, Fl.Val.snoc(env, y), i, Fl.Val.lab{k}, Tk.snoc.more(env, y), a)), w, r3, g)))
    case Fl.Code.open{+b, +c} 1n+_ 0n:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.split{+z, +b, +c} +j0 _:
      ask.stuck(N.Halts(x, fs), j0, Fl.Atom.val(env, b), v => Fl.Step.split(z, Fl.Val.two(v), c, env, fs), Fl.Atom.is_term(env, b), Fl.State{Fl.Code.split{z, b, c}, env, fs}, e, bs, k, x, n, q, loc.val(b, i, env, k, w, a), {==}, {==}, {==}, r, g, h => Tk.snd({Fl.State.step(Nil{}, Fl.State{Fl.Code.split{z, b, c}, env, fs}) == Fl.Step.stuck{} : Fl.Step}, N.Halts(x, fs), h))
    case Fl.Code.pair{+z, +b, +c} +j0 _:
      ask.stuck(N.Halts(x, fs), j0, Fl.Atom.val(env, b), v => Fl.Step.split(z, Fl.Val.pair(v), c, env, fs), Fl.Atom.is_term(env, b), Fl.State{Fl.Code.pair{z, b, c}, env, fs}, e, bs, k, x, n, q, loc.val(b, i, env, k, w, a), {==}, {==}, {==}, r, g, h => Tk.snd({Fl.State.step(Nil{}, Fl.State{Fl.Code.pair{z, b, c}, env, fs}) == Fl.Step.stuck{} : Fl.Step}, N.Halts(x, fs), h))
    case Fl.Code.unpair{+b, +c} +j0 _:
      ask.stuck(N.Halts(x, fs), j0, Fl.Atom.val(env, b), v => Fl.Step.unpair(Fl.Val.two(v), c, env, fs), Fl.Atom.is_term(env, b), Fl.State{Fl.Code.unpair{b, c}, env, fs}, e, bs, k, x, n, q, loc.val(b, i, env, k, w, a), {==}, {==}, {==}, r, g, h => Tk.snd({Fl.State.step(Nil{}, Fl.State{Fl.Code.unpair{b, c}, env, fs}) == Fl.Step.stuck{} : Fl.Step}, N.Halts(x, fs), h))
    case Fl.Code.norm{+b, +c} +j0 _:
      ask.stuck(N.Halts(x, fs), j0, Fl.Atom.val(env, b), v => Fl.Step.bind(Fl.Val.norm(v), c, env, fs), Fl.Atom.is_term(env, b), Fl.State{Fl.Code.norm{b, c}, env, fs}, e, bs, k, x, n, q, loc.val(b, i, env, k, w, a), {==}, {==}, {==}, r, g, h => Tk.snd({Fl.State.step(Nil{}, Fl.State{Fl.Code.norm{b, c}, env, fs}) == Fl.Step.stuck{} : Fl.Step}, N.Halts(x, fs), h))
    case Fl.Code.push{_, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.data{_, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.rfl{_, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.mat{_, _, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.arm{_, _, _, _, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.more{_, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.num{_, _, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.test{_, _, _, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.len{_, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.at{_, _, _, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.put{_, _, _, _, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.ret{_} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.eval{_} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.app{_, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.apply{_, _, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.jump{_, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.min{_, _} _ _:
      Tk.ff(N.Halts(x, fs), w)
    case Fl.Code.stuck{} _ _:
      Tk.ff(N.Halts(x, fs), w)
