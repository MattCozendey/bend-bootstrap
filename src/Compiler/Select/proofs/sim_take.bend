# selection: the words that a function of the runtime gets, and the frame that it makes
# ==================================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So

# Words
# -----

# the first word of ws holds z, and the others hold zs
def take(h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, ws: List<&2, Nt.Wd>, -g: List<&2, Nt.Wd> -> Data, all: Ss.Here.all(h, Gc.Tree.con{z, zs}, ws), go: @+w: Nt.Wd -> @+more: List<&2, Nt.Wd> -> Ss.Here.holds(h, z, w) -> Ss.Here.all(h, zs, more) -> g(Con{w, more})) -> g(ws):
  match h ws all:
    case Ss.Here{_, _, _, _, _} Con{+w, +more} Tuple{a, b}:
      go(w, more, a, b)
    case Ss.Here{_, _, _, _, _} Nil{} b:
      Empty.absurd(g(Nil{}), b)

def take.end(h: Ss.Here, ws: List<&2, Nt.Wd>, -g: List<&2, Nt.Wd> -> Data, all: Ss.Here.all(h, Gc.Tree.nil{}, ws), go: g(Nil{})) -> g(ws):
  match h ws all:
    case Ss.Here{_, _, _, _, _} Nil{} _:
      go
    case Ss.Here{_, _, _, _, _} Con{+w, +more} b:
      Empty.absurd(g(Con{w, more}), b)

def two(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>, -g: List<&2, Nt.Wd> -> Data, +all: Ss.Here.all(h, Re.Pair.trees(z1, z2), ws),
  go: @+w1: Nt.Wd -> @+w2: Nt.Wd -> Ss.Here.holds(h, z1, w1) -> Ss.Here.holds(h, z2, w2) -> g([w1, w2])) -> g(ws):
  take(h, z1, Gc.Tree.con{z2, Gc.Tree.nil{}}, ws, g, all, +w1 => +m1 => a1 => r1 => take(h, z2, Gc.Tree.nil{}, m1, m => g(Con{w1, m}), r1, +w2 => +m2 => a2 => r2 => take.end(h, m2, m => g(Con{w1, Con{w2, m}}), r2, go(w1, w2, a1, a2))))

def three(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +z3: Gc.Tree, +ws: List<&2, Nt.Wd>, -g: List<&2, Nt.Wd> -> Data, +all: Ss.Here.all(h, Gc.Tree.con{z1, Re.Pair.trees(z2, z3)}, ws),
  go: @+w1: Nt.Wd -> @+w2: Nt.Wd -> @+w3: Nt.Wd -> Ss.Here.holds(h, z1, w1) -> Ss.Here.holds(h, z2, w2) -> Ss.Here.holds(h, z3, w3) -> g([w1, w2, w3])) -> g(ws):
  take(h, z1, Re.Pair.trees(z2, z3), ws, g, all, +w1 => +m1 => a1 => r1 => two(h, z2, z3, m1, m => g(Con{w1, m}), r1, +w2 => +w3 => a2 => a3 => go(w1, w2, w3, a1, a2, a3)))

def four(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +z3: Gc.Tree, +z4: Gc.Tree, +ws: List<&2, Nt.Wd>, -g: List<&2, Nt.Wd> -> Data, +all: Ss.Here.all(h, Gc.Tree.con{z1, Gc.Tree.con{z2, Re.Pair.trees(z3, z4)}}, ws),
  go: @+w1: Nt.Wd -> @+w2: Nt.Wd -> @+w3: Nt.Wd -> @+w4: Nt.Wd -> Ss.Here.holds(h, z1, w1) -> Ss.Here.holds(h, z2, w2) -> Ss.Here.holds(h, z3, w3) -> Ss.Here.holds(h, z4, w4) -> g([w1, w2, w3, w4])) -> g(ws):
  take(h, z1, Gc.Tree.con{z2, Re.Pair.trees(z3, z4)}, ws, g, all, +w1 => +m1 => a1 => r1 => three(h, z2, z3, z4, m1, m => g(Con{w1, m}), r1, +w2 => +w3 => +w4 => a2 => a3 => a4 => go(w1, w2, w3, w4, a1, a2, a3, a4)))

# the word of the value v
def word.is(+h: Ss.Here, +v: Fl.Val, -g: Nt.Wd -> Data, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), go: @+i: Sv.Ad -> Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)) -> g(Sv.Val.word(v, i)), +a: Sv.Ad, +e: {w == Sv.Val.word(v, a) : Nt.Wd}) -> g(w):
  %Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), e) : g(_)
  go(a, (%e : Ss.Here.holds(h, Re.Tree.of(v), _); holds))

def word.of(+h: Ss.Here, +v: Fl.Val, -g: Nt.Wd -> Data, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), go: @+i: Sv.Ad -> Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)) -> g(Sv.Val.word(v, i)), e: Hp.Ex(Sv.Ad, a => {w == Sv.Val.word(v, a) : Nt.Wd})) -> g(w):
  match e:
    case Tuple{+a, q}:
      word.is(h, v, g, w, holds, go, a, q)

def word(+h: Ss.Here, +v: Fl.Val, -g: Nt.Wd -> Data, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), go: @+i: Sv.Ad -> Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)) -> g(Sv.Val.word(v, i))) -> g(w):
  word.of(h, v, g, w, holds, go, Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

# the word of a leaf
def leaf(+h: Ss.Here, +u: Nt.Wd, -g: Nt.Wd -> Data, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.leaf{u}, w), go: g(u)) -> g(w):
  %Equal.sym(Nt.Wd, w, u, Sv.leaf.word(h, u, w, holds)) : g(_)
  go

# A frame
# -------

# the code c goes on with the word of a new cell
def cell.any(+x: Ss.Fix, +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ys: List<&2, Nt.Wd>, -zs: Gc.Tree, -p: Nt.Res -> Data, +exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ys} : Maybe<&2, List<&2, Nt.Wd>>}, made: Sh.Made.here(x, h, t, ys, zs),
  go: @+w: Nt.Wd -> @+j: Ss.Here -> Ss.Here.live(x, j) -> Ss.Here.after(List.length(&2, Nt.Wd, ys), h, j) -> Ss.Here.holds(j, Gc.Tree.cell{t, Nt.Cell.is_data(t, ys), zs}, w) -> p(Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(j), Ss.Fix.fs(x)))) -> p(Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match made:
    case Tuple{+w, Tuple{+j, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      %Equal.sym(Nt.Res, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(j), Ss.Fix.fs(x)), Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), Ss.Fix.fs(x), ys, w, Ss.Here.state(j), exps, g)) : p(_)
      go(w, j, live, after, holds)

# LAW: the function f waits for a value, and keeps v; the code c goes on with the frame w
def frame(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +f: Nt.Fn, +k: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +fs: List<&2, Fl.Frame>, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +v: Fl.Val, +ea: Nt.Exp, +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), -p: Nt.Res -> Data,
  go: @+w: Nt.Wd -> @+j: Ss.Here -> Ss.Here.live(x, j) -> Ss.Here.after(3n, h, j) -> Ss.Here.holds(j, Re.Frames.tree(Con{Fl.Frame{f, Fl.Val.con{v, Fl.Val.nil{}}}, fs}), w) -> p(Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(j), Ss.Fix.fs(x)))) -> p(Nt.Ins.run(n, Rt.Frame(f, k, ea, c), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  cell.any(x, n, Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{3n, f}), k, ea], c, ls, h, [Nt.Wd.hdr{3n, f}, wk, Sv.Val.word(v, i)], Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}}, p,
    Sc.exps.con(h, Rt.W(Nt.Wd.hdr{3n, f}), [k, ea], ls, Nt.Wd.hdr{3n, f}, [wk, Sv.Val.word(v, i)], Se.exp.imm(h, Nt.Wd.hdr{3n, f}, ls), Sc.exps.con(h, k, [ea], ls, wk, [Sv.Val.word(v, i)], gk, Sc.exps.one(h, ea, ls, Sv.Val.word(v, i), g))),
    Sh.cell(x, fine, h, live, Nt.Cell.frame{}, [Nt.Wd.hdr{3n, f}, wk, Sv.Val.word(v, i)], Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}},
      Sa.all.con(h, Gc.Tree.leaf{Nt.Wd.hdr{3n, f}}, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}}, Nt.Wd.hdr{3n, f}, [wk, Sv.Val.word(v, i)], Sp.leaf.here(h, Nt.Wd.hdr{3n, f}, {==}), So.all.two(h, Re.Frames.tree(fs), Re.Tree.of(v), wk, Sv.Val.word(v, i), hk, holds)),
      So.frame.shape(3n, f, [wk, Sv.Val.word(v, i)], 3n, {==}, {==}, {==}, {==}), room), go)
