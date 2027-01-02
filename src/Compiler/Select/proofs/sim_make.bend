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
import ./rt_kit.bend as Srt_kit
import ./terms.bend as Te

# Words
# -----

def held.whole(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, h: K.Yes(Nd.Is.whole(Gc.Tree.leaf{w}))) -> K.Yes(Nd.Is.whole(Re.Held.tree(n, w, t, f, xs))):
  match n:
    case 0n:
      h
    case 1n+_:
      {==}

# LAW: the tree of a value is no array that a word says
def tree.whole(v: Fl.Val) -> K.Yes(Nd.Is.whole(Re.Tree.of(v))):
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
      By.nat(Fl.Val.length(vs), n => K.Yes(Nd.Is.whole(Re.tree.is_data(n, k, v, vs))), {==}, _ => {==})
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
      By.bool.of(Te.same.leaf(k), b => Is.of(Sl.Tree.if(b, Sl.Tree.leaf{}), k, 1n), e => (Np.same.eq(k, Sl.Name.leaf(), e), {==}), e => Unit{})
    case 2n:
      By.bool.of(Te.same.node(k), b2 => Is.of(Sl.Tree.if(b2, Sl.Tree.node{}), k, 2n), e2 => (Np.same.eq(k, Sl.Name.node(), e2), {==}), e2 => Unit{})
    case 3n+_:
      Unit{}

# The node
# --------

def Node.val(+u: Fl.Val, +v: Fl.Val) -> Fl.Val:
  Fl.Val.ctor{Sl.Name.node(), Te.con.con(u, v)}

def Code(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>) -> Nt.Ins:
  Sn.code.gen(d, env, m, k)

# the instruction c, for the operation that makes v
def Goal(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +c: Nt.Ins) -> Data:
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Te.next.State(d, e, v, fs), Ss.run.fs(n, c, ls, h, x))

def two.good(+u: Fl.Val, +v: Fl.Val, t1: K.Yes(Fl.Val.is_term(u)), g1: K.Yes(Re.is_good.value(u)), t2: K.Yes(Fl.Val.is_term(v)), g2: K.Yes(Re.is_good.value(v))) ->
  K.Yes(Re.Val.is_good(Te.con.con(u, v), Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(u) && Re.is_good.value(u), Re.is_good.con(v), K.and.i(Fl.Val.is_term(u), Re.is_good.value(u), t1, g1),
    K.and.i(Fl.Val.is_term(v) && Re.is_good.value(v), True{}, K.and.i(Fl.Val.is_term(v), Re.is_good.value(v), t2, g2), {==}))

# LAW: the call of Rt.node is the operation
def node(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val,
  w1: Sn.Atom.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u), w2: Sn.Atom.word(Sp.Pt{env, k, m, ls, h, e, fs}, b, v), +t1: K.Yes(Fl.Val.is_term(u)), +t2: K.Yes(Fl.Val.is_term(v)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Goal(x, n, d, env, k, m, ls, h, e, fs, Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Code(x, n, d, env, k, m, ls, h, e, fs)}):
  match w1 w2:
    case Tuple{Tuple{+w, Tuple{g1, +h1}}, +o1} Tuple{Tuple{+y, Tuple{g2, +h2}}, +o2}:
      -t6: Fl.Step = Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Node.val(u, v)), fs}}
      +t5 = Sl.Atom.exp(env, a)
      +t3 = Sl.Atom.exp(env, b)
      By.nat(n, n2 => @ih2: (@+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n2, d, q)) -> Goal(x, n2, d, env, k, m, ls, h, e, fs, Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), [t5, t3], Code(x, n2, d, env, k, m, ls, h, e, fs)}), ih2 => Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, t6, Nt.Ins.run(0n, Nt.Ins.call{Sl.Rt.node(), [t5, t3], Code(x, 0n, d, env, k, m, ls, h, e, fs)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==}), +p => ih2 => (+t4 = Code(x, 1n+p, d, env, k, m, ls, h, e, fs); {\{Inl: \{Tuple: r2 => l => Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, t6, Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.node(), [t5, t3], t4}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.call(p, Sl.Rt.node(), [t5, t3], t4, ls, Ss.Here.state(h), Ss.Fix.fs(x), [w, y], Nt.Res.more{}, Srt_kit.exps.con(h, t5, [t3], ls, w, [y], g1, Sc.exps.one(h, t3, ls, y, g2)), r2), l); \{}}; \{Inr: \{Tuple: +w3 => \{Tuple: +i => \{Tuple: r => \{Tuple: live => \{Tuple: after => holds => Sc.call.ret(x, Sn.Code.steps(x), 1n, p, t6, Sl.Rt.node(), [t5, t3], t4, ls, h, Ss.Fix.fs(x), [w, y], w3, i, Srt_kit.exps.con(h, t5, [t3], ls, w, [y], g1, Sc.exps.one(h, t3, ls, y, g2)), r, Sa.bind.point(x, 1n+p, d, 2n, room, env, k, m, ls, h, e, fs, at, Node.val(u, v), i, live, after, w3, (%Sa.all.data(h, Te.con.con(u, v), [w, y], two.good(u, v, t1, o1, t2, o2), Srt_kit.all.two(h, Re.Tree.of(u), Re.Tree.of(v), w, y, h1, h2)) : Ss.Here.holds(i, Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, _, Nd.Node.trees(Re.Tree.of(u), Re.Tree.of(v))}, w3); holds), two.good(u, v, t1, o1, t2, o2), ih2)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @g3: Nd.Ends(x, 2n, h, Nd.Node.tree(w, y, Re.Tree.of(u), Re.Tree.of(v)), p, Ss.Helper.run(x, p, Sl.Rt.node(), [w, y], h)) -> Goal(x, 1n+p, d, env, k, m, ls, h, e, fs, Node.val(u, v), Nt.Ins.call{Sl.Rt.node(), [t5, t3], t4})}(Nd.node(x, fine, h, Sa.at.live(x, Nat.add(2n, room), env, k, m, ls, h, e, fs, at), Sa.at.room(x, 2n, room, env, k, m, ls, h, e, fs, at, {==}), w, y, Re.Tree.of(u), Re.Tree.of(v), tree.whole(u), tree.whole(v), h1, h2, p))))(ih)
