# selection: the node of an array
# ===============================
#
# The constructor ANode of two values comes from Rt.node: a cell, or a flat array.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_node.bend as Nd
import ../../../Shared/proofs/split.bend as By

# Words
# -----

def held.whole(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, h: Ss.T(Nd.Is.whole(Gc.Tree.leaf{w}))) -> Ss.T(Nd.Is.whole(Re.Held.tree(n, w, t, f, xs))):
  match n:
    case 0n:
      h
    case 1n+_:
      {==}

# LAW: the tree of a value is no array that a word says
def tree.whole(v: Fl.Val) -> Ss.T(Nd.Is.whole(Re.Tree.of(v))):
  match v:
    case Fl.Val.con{+a, +b}:
      match b:
        case Fl.Val.nil{}:
          tree.whole(a)
        case Fl.Val.con{_, _}:
          {==}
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
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => Ss.T(Nd.Is.whole(Re.Ctor.tree(n, k, Fl.Val.is_data(v), Re.Val.tree(vs, True{})))), {==}, _ => {==})
    case Fl.Val.fun{+f, +vs}:
      held.whole(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==})
    case Fl.Val.exp{+f, +vs}:
      held.whole(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==})
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}

# Names
# -----

def Is.of(+t: Sl.Tree, +k: List<&2, Word(8n)>, +n: Nat) -> Data:
  match t:
    case Sl.Tree.leaf{}:
      Gc.And({k == Sl.Name.leaf() : List<&2, Word(8n)>}, {n == 1n : Nat})
    case Sl.Tree.node{}:
      Gc.And({k == Sl.Name.node() : List<&2, Word(8n)>}, {n == 2n : Nat})
    case Sl.Tree.none{}:
      Unit

# what Tree.of says is so
def of(+k: List<&2, Word(8n)>, n: Nat) -> Is.of(Sl.Tree.of(k, n), k, n):
  match n:
    case 0n:
      Unit{}
    case 1n:
      By.bool.of(Nm.Name.same(k, Sl.Name.leaf()), b => Is.of(Sl.Tree.if(b, Sl.Tree.leaf{}), k, 1n), e => (Np.same.eq(k, Sl.Name.leaf(), e), {==}), e => Unit{})
    case 2n:
      By.bool.of(Nm.Name.same(k, Sl.Name.node()), b2 => Is.of(Sl.Tree.if(b2, Sl.Tree.node{}), k, 2n), e2 => (Np.same.eq(k, Sl.Name.node(), e2), {==}), e2 => Unit{})
    case 3n+_:
      Unit{}

# The node
# --------

def Node.val(+u: Fl.Val, +v: Fl.Val) -> Fl.Val:
  Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}

def Code(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>) -> Nt.Ins:
  Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))

# the instruction c, for the operation that makes v
def Goal(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +c: Nt.Ins) -> Data:
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x)))

def two.good(+u: Fl.Val, +v: Fl.Val, t1: Ss.T(Fl.Val.is_term(u)), g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), t2: Ss.T(Fl.Val.is_term(v)), g2: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) ->
  Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(Fl.Val.con{v, Fl.Val.nil{}}, Re.Place.fields{}), K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), t1, g1),
    K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), t2, g2), {==}))

# LAW: the call of Rt.node is the operation
def node(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val,
  w1: Sn.Atom.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u), w2: Sn.Atom.word(Sp.Pt{env, k, m, ls, h, e, fs}, b, v), +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Goal(x, n, d, env, k, m, ls, h, e, fs, Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Code(x, n, d, env, k, m, ls, h, e, fs)}):
  match w1 w2:
    case Tuple{Tuple{+w, Tuple{g1, +h1}}, +o1} Tuple{Tuple{+y, Tuple{g2, +h2}}, +o2}:
      By.nat(n, n2 => @ih2: (@+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n2, d, q)) -> Goal(x, n2, d, env, k, m, ls, h, e, fs, Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Code(x, n2, d, env, k, m, ls, h, e, fs)}), ih2 => Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Node.val(u, v)), fs}}, Nt.Ins.run(0n, Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Code(x, 0n, d, env, k, m, ls, h, e, fs)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==}), +p => ih2 => {\{Inl: \{Tuple: r2 => l => Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Node.val(u, v)), fs}}, Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Code(x, 1n+p, d, env, k, m, ls, h, e, fs)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.call(p, Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Code(x, 1n+p, d, env, k, m, ls, h, e, fs), ls, Ss.Here.state(h), Ss.Fix.fs(x), [w, y], Nt.Res.more{}, Sc.exps.con(h, Sl.Atom.exp(env, a), [Sl.Atom.exp(env, b)], ls, w, [y], g1, Sc.exps.one(h, Sl.Atom.exp(env, b), ls, y, g2)), r2), l); \{}}; \{Inr: \{Tuple: +w3 => \{Tuple: +i => \{Tuple: r => \{Tuple: live => \{Tuple: after => holds => Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Node.val(u, v)), fs}}, Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Code(x, 1n+p, d, env, k, m, ls, h, e, fs), ls, h, Ss.Fix.fs(x), [w, y], w3, i, Sc.exps.con(h, Sl.Atom.exp(env, a), [Sl.Atom.exp(env, b)], ls, w, [y], g1, Sc.exps.one(h, Sl.Atom.exp(env, b), ls, y, g2)), r, Sa.bind.point(x, 1n+p, d, 2n, room, env, k, m, ls, h, e, fs, at, Node.val(u, v), i, live, after, w3, (%Equal.cong(Bool, Gc.Tree, d2 => Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, d2, Nd.Node.trees(Re.Tree.of(u), Re.Tree.of(v))}, Nt.Wd.all_data([w, y]), Fl.Val.is_data.go(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Sa.all.data(h, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, [w, y], two.good(u, v, t1, o1, t2, o2), Nd.both(h, w, y, Re.Tree.of(u), Re.Tree.of(v), h1, h2))) : Ss.Here.holds(i, _, w3); holds), two.good(u, v, t1, o1, t2, o2), ih2)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @g3: Nd.Ends(x, 2n, h, Nd.Node.tree(w, y, Re.Tree.of(u), Re.Tree.of(v)), p, Ss.Helper.run(x, p, Sl.Rt.node(), [w, y], h)) -> Goal(x, 1n+p, d, env, k, m, ls, h, e, fs, Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Code(x, 1n+p, d, env, k, m, ls, h, e, fs)})}(Nd.node(x, fine, h, Sa.at.live(x, Nat.add(2n, room), env, k, m, ls, h, e, fs, at), Sa.at.room(x, 2n, room, env, k, m, ls, h, e, fs, at, {==}), w, y, Re.Tree.of(u), Re.Tree.of(v), tree.whole(u), tree.whole(v), h1, h2, p)))(ih)
