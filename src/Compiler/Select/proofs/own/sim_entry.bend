# sim_entry.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_env.bend as SeQ
import ../../../Flow/impl.bend as Fl
import ../rel.bend as Re
import ../../impl.bend as Sl
import ../sim_open.bend as Op
import ../../../../Shared/proofs/kit.bend as K
import ../sim_pt.bend as Sp
import ../../../Flow/proofs/view.bend as Vf
import ../../../Native/proofs/view.bend as Nv
import ../sim_entry.bend as Me9
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_pt.bend as SpQ
import ./sim_heap.bend as ShQ
import ./sim_arm.bend as SmQ
import ./sim_open.bend as OpQ

def Head(+own9: Ow.Own, +h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(List<&2, Nt.Wd>, more => Gc.And({ws == Con{w, more} : List<&2, Nt.Wd>}, Gc.And(SsQ.Here.holds(own9, h, z, w), SsQ.Here.all(own9, h, zs, more)))))

def head(+own9: Ow.Own, h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, ws: List<&2, Nt.Wd>, all: SsQ.Here.all(own9, h, Gc.Tree.con{z, zs}, ws)) -> Head(own9, h, z, zs, ws):
  match h ws all:
    case Ss.Here{_, _, _, _, _} Con{+w, +more} Tuple{a, b}:
      (w, (more, ({==}, (a, b))))
    case Ss.Here{+m, +r, +g, +new, +old} Nil{} b:
      Empty.absurd(Head(own9, Ss.Here{m, r, g, new, old}, z, zs, Nil{}), b)

def end(+own9: Ow.Own, h: Ss.Here, ws: List<&2, Nt.Wd>, all: SsQ.Here.all(own9, h, Gc.Tree.nil{}, ws)) -> {ws == Nil{} : List<&2, Nt.Wd>}:
  match h ws all:
    case Ss.Here{_, _, _, _, _} Nil{} _:
      {==}
    case Ss.Here{_, _, _, _, _} Con{+w, +more} b:
      Empty.absurd({Con{w, more} == Nil{} : List<&2, Nt.Wd>}, b)

def Each(+own9: Ow.Own, vs: Fl.Val, es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match vs es:
    case Fl.Val.con{+u, rest} Con{x, more}:
      Gc.And(SeQ.Exp.holds(own9, x, Re.Tree.of(u), ls, h), Each(own9, rest, more, ls, h))
    case Fl.Val.nil{} Nil{}:
      Unit
    case _ _:
      Empty

def rel.with.Goal(own9: Ow.Own, u: Fl.Val) -> Type:
  @+es1: List<&2, Nt.Exp> -> @+e1: Fl.Val -> @+env1: Sl.Env -> @+ls1: List<&2, Nt.Wd> -> @+h1: Ss.Here -> SeQ.Env.rel(own9, e1, env1, 0n, ls1, h1) -> @+ge1: Ss.T(Re.Val.is_good(e1, Re.Place.held{})) -> Each(own9, u, es1, ls1, h1) -> SeQ.Env.rel(own9, Fl.Val.append(e1, u), Sl.Env.with(es1, env1), 0n, ls1, h1)

def rel.with.nil(+own9: Ow.Own, +ok: Ss.T(Re.Val.is_good(Fl.Val.nil{}, Re.Place.held{})), +es: List<&2, Nt.Exp>, +e0: Fl.Val, +env0: Sl.Env, +ls: List<&2, Nt.Wd>, +h: Ss.Here, rel: SeQ.Env.rel(own9, e0, env0, 0n, ls, h), +ge: Ss.T(Re.Val.is_good(e0, Re.Place.held{})), each: Each(own9, Fl.Val.nil{}, es, ls, h)) -> SeQ.Env.rel(own9, Fl.Val.append(e0, Fl.Val.nil{}), Sl.Env.with(es, env0), 0n, ls, h):
  match es each:
    case Nil{} _:
      %Equal.sym(Fl.Val, Fl.Val.append(e0, Fl.Val.nil{}), e0, Op.append.nil(e0, ge)) : SeQ.Env.rel(own9, _, env0, 0n, ls, h)
      rel
    case Con{+x, +more} r:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.append(e0, Fl.Val.nil{}), Sl.Env.with(Con{x, more}, env0), 0n, ls, h), r)

def rel.with.con(+own9: Ow.Own, +u: Fl.Val, +rest: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, rest}, Re.Place.held{})),
  ih: @+c1: Ow.Own -> @+h1: Ss.T(Re.Val.is_good(rest, Re.Place.held{})) -> rel.with.Goal(c1, rest),
  +es: List<&2, Nt.Exp>, +e0: Fl.Val, +env0: Sl.Env, +ls: List<&2, Nt.Wd>, +h: Ss.Here, rel: SeQ.Env.rel(own9, e0, env0, 0n, ls, h), +ge: Ss.T(Re.Val.is_good(e0, Re.Place.held{})), each: Each(own9, Fl.Val.con{u, rest}, es, ls, h)) -> SeQ.Env.rel(own9, Fl.Val.append(e0, Fl.Val.con{u, rest}), Sl.Env.with(es, env0), 0n, ls, h):
  match es each:
    case Con{+x, +more} Tuple{+one, r}:
      %Op.append.snoc(e0, u, rest) : SeQ.Env.rel(own9, _, Sl.Env.with(more, Sl.Env.snoc(env0, x)), 0n, ls, h)
      ih(own9, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), good), more, Fl.Val.snoc(e0, u), Sl.Env.snoc(env0, x), ls, h, SeQ.rel.more(own9, e0, env0, x, u, 0n, ls, h, rel, one), Sp.good.snoc(e0, u, ge, K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), good)), r)
    case Nil{} r:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.append(e0, Fl.Val.con{u, rest}), Sl.Env.with(Nil{}, env0), 0n, ls, h), r)

def rel.with(+own9: Ow.Own, vs: Fl.Val, es: List<&2, Nt.Exp>, +e0: Fl.Val, +env0: Sl.Env, +ls: List<&2, Nt.Wd>, +h: Ss.Here, rel: SeQ.Env.rel(own9, e0, env0, 0n, ls, h), +ge: Ss.T(Re.Val.is_good(e0, Re.Place.held{})), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), each: Each(own9, vs, es, ls, h)) -> SeQ.Env.rel(own9, Fl.Val.append(e0, vs), Sl.Env.with(es, env0), 0n, ls, h):
  Vf.val.list.rec(~Ow.Own, ~(_ => u => Re.Val.is_good(u, Re.Place.held{})),
    ~rel.with.Goal,
    ~(+_ => {==}),
    ~rel.with.nil, ~rel.with.con,
    vs, own9, good)(es, e0, env0, ls, h, rel, ge, each)

def rel.of(+own9: Ow.Own, +vs: Fl.Val, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), each: Each(own9, vs, es, ls, h)) -> SeQ.Env.rel(own9, vs, Sl.Env.of(es), 0n, ls, h):
  rel.with(own9, vs, es, Fl.Val.nil{}, Sl.Env{0n, Nil{}}, ls, h, {==}, {==}, good, each)

def Locs(+own9: Ow.Own, +vs: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Gc.And(Each(own9, vs, Sl.Exp.locs(Fl.Val.length(vs), i, Nil{}), ls, h), Gc.And(SeQ.Exp.holds(own9, Nt.Exp.loc{Nat.add(Fl.Val.length(vs), i)}, zk, ls, h), {Nv.Wds.length(ws) == 1n+Fl.Val.length(vs) : Nat}))

def locs.last(+own9: Ow.Own, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +e: {Me9.Wds.drop(ls, i) == ws : List<&2, Nt.Wd>}, all: Head(own9, h, zk, Gc.Tree.nil{}, ws)) -> Locs(own9, Fl.Val.nil{}, i, ls, h, zk, ws):
  match all:
    case Tuple{+w, Tuple{+more, Tuple{+q, Tuple{hw, hs}}}}:
      (Unit{}, ((w, (Me9.drop.get(ls, i, w, more, Equal.trans(List<&2, Nt.Wd>, Me9.Wds.drop(ls, i), ws, Con{w, more}, e, q)), hw)),
        (%Equal.sym(List<&2, Nt.Wd>, ws, Con{w, more}, q) : {Nv.Wds.length(_) == 1n : Nat}; %Equal.sym(List<&2, Nt.Wd>, more, Nil{}, end(own9, h, more, hs)) : {1n+Nv.Wds.length(_) == 1n : Nat}; {==})))

def locs.step(+own9: Ow.Own, +u: Fl.Val, +rest: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +more: List<&2, Nt.Wd>, +e: {Me9.Wds.drop(ls, i) == Con{w, more} : List<&2, Nt.Wd>}, q: {ws == Con{w, more} : List<&2, Nt.Wd>}, hw: SsQ.Here.holds(own9, h, Re.Tree.of(u), w), next: Locs(own9, rest, 1n+i, ls, h, zk, more)) ->
  Locs(own9, Fl.Val.con{u, rest}, i, ls, h, zk, ws):
  match next:
    case Tuple{each, Tuple{hk, len}}:
      (((w, (Me9.drop.get(ls, i, w, more, e), hw)), each), ((%K.add.succ(Fl.Val.length(rest), i) : SeQ.Exp.holds(own9, Nt.Exp.loc{_}, zk, ls, h); hk),
        (%Equal.sym(List<&2, Nt.Wd>, ws, Con{w, more}, q) : {Nv.Wds.length(_) == 2n+Fl.Val.length(rest) : Nat}; Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(more), 1n+Fl.Val.length(rest), len))))

def locs.con(+own9: Ow.Own, +u: Fl.Val, +rest: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +e: {Me9.Wds.drop(ls, i) == ws : List<&2, Nt.Wd>}, all: Head(own9, h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(rest, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ws),
  next: @+more: List<&2, Nt.Wd> -> {Me9.Wds.drop(ls, 1n+i) == more : List<&2, Nt.Wd>} -> SsQ.Here.all(own9, h, Re.Trees.append(Re.Val.tree(rest, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), more) -> Locs(own9, rest, 1n+i, ls, h, zk, more)) -> Locs(own9, Fl.Val.con{u, rest}, i, ls, h, zk, ws):
  match all:
    case Tuple{+w, Tuple{+more, Tuple{+q, Tuple{hw, hs}}}}:
      locs.step(own9, u, rest, i, ls, h, zk, ws, w, more, Equal.trans(List<&2, Nt.Wd>, Me9.Wds.drop(ls, i), ws, Con{w, more}, e, q), q, hw,
        next(more, Me9.drop.next(ls, i, w, more, Equal.trans(List<&2, Nt.Wd>, Me9.Wds.drop(ls, i), ws, Con{w, more}, e, q)), hs))

def locs.each(+own9: Ow.Own, vs: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +e: {Me9.Wds.drop(ls, i) == ws : List<&2, Nt.Wd>}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: SsQ.Here.all(own9, h, Re.Trees.append(Re.Val.tree(vs, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ws)) -> Locs(own9, vs, i, ls, h, zk, ws):
  Vf.val.list.rec(~Ow.Own, ~(_ => u => Re.Val.is_good(u, Re.Place.held{})),
    ~(+own9 => u => @+i1: Nat -> @+ls1: List<&2, Nt.Wd> -> @+h1: Ss.Here -> @+zk1: Gc.Tree -> @+ws1: List<&2, Nt.Wd> -> @+e1: {Me9.Wds.drop(ls1, i1) == ws1 : List<&2, Nt.Wd>} -> SsQ.Here.all(own9, h1, Re.Trees.append(Re.Val.tree(u, True{}), Gc.Tree.con{zk1, Gc.Tree.nil{}}), ws1) -> Locs(own9, u, i1, ls1, h1, zk1, ws1)),
    ~(+_ => {==}),
    ~(+own9 => +_ => +i1 => +ls1 => +h1 => +zk1 => +ws1 => +e1 => all1 => locs.last(own9, i1, ls1, h1, zk1, ws1, e1, head(own9, h1, zk1, Gc.Tree.nil{}, ws1, all1))),
    ~(+own9 => +u => +rest => +g0 => ih => +i1 => +ls1 => +h1 => +zk1 => +ws1 => +e1 => all1 => locs.con(own9, u, rest, i1, ls1, h1, zk1, ws1, e1, head(own9, h1, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(rest, True{}), Gc.Tree.con{zk1, Gc.Tree.nil{}}), ws1, all1),
      +more => e2 => hs => ih(own9, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), g0), 1n+i1, ls1, h1, zk1, more, e2, hs))),
    vs, own9, good)(i, ls, h, zk, ws, e, all)

def loads.each.Goal(own9: Ow.Own, u: Fl.Val) -> Type:
  @+l1: Nat -> @+i1: Nat -> @+ls1: List<&2, Nt.Wd> -> @+h1: Ss.Here -> @+w1: Nt.Wd -> @+t1: Nt.Cell -> @+d1: Bool -> @+zs1: Gc.Tree -> @+g1: {Nt.Wds.get(ls1, l1) == Some{w1} : Maybe<&2, Nt.Wd>} -> @+s1: {Ah.Cell.is_solid(t1) == True{} : Bool} -> @+hl1: SsQ.Here.holds(own9, h1, Gc.Tree.cell{t1, d1, zs1}, w1) -> @+e1: {Me9.Trees.drop(zs1, i1) == Re.Val.tree(u, True{}) : Gc.Tree} -> Each(own9, u, Sl.Exp.loads(Fl.Val.length(u), l1, i1), ls1, h1)

def loads.each.cons(+own9: Ow.Own, +u: Fl.Val, +rest: Fl.Val, +g0: {Re.Val.is_good(Fl.Val.con{u, rest}, Re.Place.held{}) == True{} : Bool},
  ih: @+c1: Ow.Own -> @+h1: {Re.Val.is_good(rest, Re.Place.held{}) == True{} : Bool} -> loads.each.Goal(c1, rest)) ->
  loads.each.Goal(own9, Fl.Val.con{u, rest}):
  +l1 => +i1 => +ls1 => +h1 => +w1 => +t1 => +d1 => +zs1 => +g1 => +s1 => +hl1 => +e1 =>
    ((w1, (t1, (d1, (zs1, (g1, (s1, (hl1, Me9.tree.get(zs1, i1, Re.Tree.of(u), Re.Val.tree(rest, True{}), e1)))))))),
      ih(own9, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), g0), l1, 1n+i1, ls1, h1, w1, t1, d1, zs1, g1, s1, hl1, Equal.cong(Gc.Tree, Gc.Tree, y => Me9.Trees.rest(y), Me9.Trees.drop(zs1, i1), Gc.Tree.con{Re.Tree.of(u), Re.Val.tree(rest, True{})}, e1)))

def loads.each(+own9: Ow.Own, vs: Fl.Val, +l: Nat, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, +holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, w),
  +e: {Me9.Trees.drop(zs, i) == Re.Val.tree(vs, True{}) : Gc.Tree}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> Each(own9, vs, Sl.Exp.loads(Fl.Val.length(vs), l, i), ls, h):
  Vf.val.list.rec(~Ow.Own, ~(_ => u => Re.Val.is_good(u, Re.Place.held{})),
    ~loads.each.Goal,
    ~(+_ => {==}),
    ~(+_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => Unit{}),
    ~loads.each.cons,
    vs, own9, good)(l, i, ls, h, w, t, d, zs, g, solid, holds, e)

def fun.each(+own9: Ow.Own, vs: Fl.Val, +f: Nt.Fn, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +g: {Nt.Wds.get(ls, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f, vs}), w), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) ->
  Each(own9, vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h):
  Vf.val.list_elim(vs, u => Re.Val.is_good(u, Re.Place.held{}),
    u => SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f, u}), w) -> Each(own9, u, Sl.Exp.loads(Fl.Val.length(u), 0n, 1n), ls, h),
    good, {==}, _ => _ => Unit{},
    u => rest => g0 => h0 => loads.each(own9, Fl.Val.con{u, rest}, 0n, 1n, ls, h, w, Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(rest), f}}, Re.Val.tree(Fl.Val.con{u, rest}, True{})}, g, {==}, h0, {==}, g0))(holds)

def exp.each(+own9: Ow.Own, vs: Fl.Val, +f: Nt.Fn, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +g: {Nt.Wds.get(ls, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), w), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) ->
  Each(own9, vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), ls, h):
  Vf.val.list_elim(vs, u => Re.Val.is_good(u, Re.Place.held{}),
    u => SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.exp{f, u}), w) -> Each(own9, u, Sl.Exp.loads(Fl.Val.length(u), 0n, 1n), ls, h),
    good, {==}, _ => _ => Unit{},
    u => rest => g0 => h0 => loads.each(own9, Fl.Val.con{u, rest}, 0n, 1n, ls, h, w, Nt.Cell.exp{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(rest), f}}, Re.Val.tree(Fl.Val.con{u, rest}, True{})}, g, {==}, h0, {==}, g0))(holds)

def run.point(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), each: Locs(own9, vs, 0n, ws, h, Re.Frames.tree(fs), ws)) -> SpQ.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Exp.locs(Fl.Val.length(vs), 0n, Nil{})), Nt.Exp.loc{Fl.Val.length(vs)}, 1n+Fl.Val.length(vs), ws, h, vs, fs}, room):
  match each:
    case Tuple{each, Tuple{hk, len}}:
      (live, (space, (len, (rel.of(own9, vs, Sl.Exp.locs(Fl.Val.length(vs), 0n, Nil{}), ws, h, good, each), ((%K.add.zero(Fl.Val.length(vs)) : SeQ.Exp.holds(own9, Nt.Exp.loc{_}, Re.Frames.tree(fs), ws, h); hk), (good, gf))))))

def Two(+own9: Ow.Own, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Wd, y => Gc.And({ws == [w, y] : List<&2, Nt.Wd>}, Gc.And(SsQ.Here.holds(own9, h, z1, w), SsQ.Here.holds(own9, h, z2, y)))))

def two.of(+own9: Ow.Own, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +more: List<&2, Nt.Wd>, q: {ws == Con{w, more} : List<&2, Nt.Wd>}, a: SsQ.Here.holds(own9, h, z1, w), b: Head(own9, h, z2, Gc.Tree.nil{}, more)) -> Two(own9, h, z1, z2, ws):
  match b:
    case Tuple{+y, Tuple{+rest, Tuple{q2, Tuple{hy, no}}}}:
      (w, (y, (Me9.two.eq(ws, w, y, more, rest, q, q2, end(own9, h, rest, no)), (a, hy))))

def two(+own9: Ow.Own, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Head(own9, h, z1, Gc.Tree.con{z2, Gc.Tree.nil{}}, ws)) -> Two(own9, h, z1, z2, ws):
  match i:
    case Tuple{+w, Tuple{+more, Tuple{q, Tuple{a, b}}}}:
      two.of(own9, h, z1, z2, ws, w, more, q, a, head(own9, h, z2, Gc.Tree.nil{}, more, b))

def exp.point(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), i: Two(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs), ws)) -> SpQ.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n)), Nt.Exp.loc{1n}, 2n, ws, h, vs, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{q, Tuple{a, b}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : SpQ.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n)), Nt.Exp.loc{1n}, 2n, _, h, vs, fs}, room)
      (live, (space, ({==}, (rel.of(own9, vs, Sl.Exp.loads(Fl.Val.length(vs), 0n, 1n), [w, y], h, good, exp.each(own9, vs, f, [w, y], h, w, {==}, a, good)), ((y, ({==}, b)), (good, gf))))))

def frame.point.of(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +v: Fl.Val, +hs: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{})), a: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +b: SsQ.Here.holds(own9, h, Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), y)) ->
  SpQ.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, [w, y], h, Fl.Val.con{v, hs}, fs}, room):
  (live, (space, ({==}, (rel.of(own9, Fl.Val.con{v, hs}, Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n), [w, y], h, good,
      ((w, ({==}, a)), loads.each(own9, hs, 1n, 2n, [w, y], h, y, Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(hs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(hs, True{})}}, {==}, {==}, b, {==}, K.and.r(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(hs, Re.Place.held{}), good)))),
    ((y, (Nt.Cell.frame{}, (False{}, (Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(hs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(hs, True{})}}, ({==}, ({==}, (b, {==}))))))), (good, gf))))))

def frame.point(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +v: Fl.Val, +hs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{})), i: Two(own9, h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws)) -> SpQ.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, ws, h, Fl.Val.con{v, hs}, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{q, Tuple{a, b}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : SpQ.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(hs), Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, _, h, Fl.Val.con{v, hs}, fs}, room)
      frame.point.of(own9, x, room, h, live, space, fs, gf, f, v, hs, w, y, good, a, b)

def Flag(+own9: Ow.Own, +d: Bool, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, k0 => Hp.Ex(List<&2, Nt.Wd>, more => Gc.And({ws == Con{k0, more} : List<&2, Nt.Wd>}, Gc.And({2n+Nv.Wds.length(ws) == Sl.Fun.words(d) : Nat}, SsQ.Here.holds(own9, h, zk, k0)))))

def flag.live(+own9: Ow.Own, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Head(own9, h, zk, Gc.Tree.nil{}, ws)) -> Flag(own9, False{}, h, zk, ws):
  match i:
    case Tuple{+k0, Tuple{+more, Tuple{+q, Tuple{a, b}}}}:
      (k0, (more, (q, ((%Equal.sym(List<&2, Nt.Wd>, ws, Con{k0, more}, q) : {2n+Nv.Wds.length(_) == 3n : Nat}; %Equal.sym(List<&2, Nt.Wd>, more, Nil{}, end(own9, h, more, b)) : {3n+Nv.Wds.length(_) == 3n : Nat}; {==}), a))))

def flag.dead(+own9: Ow.Own, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Two(own9, h, zk, Gc.Tree.leaf{Nt.Wd.nil{}}, ws)) -> Flag(own9, True{}, h, zk, ws):
  match i:
    case Tuple{+k0, Tuple{+y, Tuple{+q, Tuple{a, _}}}}:
      (k0, ([y], (q, ((%Equal.sym(List<&2, Nt.Wd>, ws, [k0, y], q) : {2n+Nv.Wds.length(_) == 4n : Nat}; {==}), a))))

def flag(+own9: Ow.Own, d: Bool, +h: Ss.Here, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, all: SsQ.Here.all(own9, h, Re.Flag.trees(d, zk), ws)) -> Flag(own9, d, h, zk, ws):
  match d:
    case False{}:
      flag.live(own9, h, zk, ws, head(own9, h, zk, Gc.Tree.nil{}, ws, all))
    case True{}:
      flag.dead(own9, h, zk, ws, two(own9, h, zk, Gc.Tree.leaf{Nt.Wd.nil{}}, ws, head(own9, h, zk, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.nil{}}, Gc.Tree.nil{}}, ws, all)))

def Three(+own9: Ow.Own, +d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Wd, y => Hp.Ex(Nt.Wd, k0 => Hp.Ex(List<&2, Nt.Wd>, more => Gc.And({ws == Con{w, Con{y, Con{k0, more}}} : List<&2, Nt.Wd>}, Gc.And({Nv.Wds.length(Con{w, Con{y, Con{k0, more}}}) == Sl.Fun.words(d) : Nat},
    Gc.And(SsQ.Here.holds(own9, h, z1, w), Gc.And(SsQ.Here.holds(own9, h, z2, y), SsQ.Here.holds(own9, h, zk, k0)))))))))

def three.last(+own9: Ow.Own, +d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +more1: List<&2, Nt.Wd>, q1: {ws == Con{w, more1} : List<&2, Nt.Wd>}, a: SsQ.Here.holds(own9, h, z1, w), +y: Nt.Wd, +more2: List<&2, Nt.Wd>, q2: {more1 == Con{y, more2} : List<&2, Nt.Wd>}, b: SsQ.Here.holds(own9, h, z2, y),
  i: Flag(own9, d, h, zk, more2)) -> Three(own9, d, h, z1, z2, zk, ws):
  match i:
    case Tuple{+k0, Tuple{+more, Tuple{+q3, Tuple{len, c}}}}:
      (w, (y, (k0, (more, ((%q3 : {ws == Con{w, Con{y, _}} : List<&2, Nt.Wd>}; %q2 : {ws == Con{w, _} : List<&2, Nt.Wd>}; q1), ((%q3 : {2n+Nv.Wds.length(_) == Sl.Fun.words(d) : Nat}; len), (a, (b, c))))))))

def three.more(+own9: Ow.Own, +d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +more1: List<&2, Nt.Wd>, q1: {ws == Con{w, more1} : List<&2, Nt.Wd>}, a: SsQ.Here.holds(own9, h, z1, w), i: Head(own9, h, z2, Re.Flag.trees(d, zk), more1)) -> Three(own9, d, h, z1, z2, zk, ws):
  match i:
    case Tuple{+y, Tuple{+more2, Tuple{q2, Tuple{b, r}}}}:
      three.last(own9, d, h, z1, z2, zk, ws, w, more1, q1, a, y, more2, q2, b, flag(own9, d, h, zk, more2, r))

def three(+own9: Ow.Own, +d: Bool, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +zk: Gc.Tree, +ws: List<&2, Nt.Wd>, i: Head(own9, h, z1, Gc.Tree.con{z2, Re.Flag.trees(d, zk)}, ws)) -> Three(own9, d, h, z1, z2, zk, ws):
  match i:
    case Tuple{+w, Tuple{+more1, Tuple{q1, Tuple{a, r}}}}:
      three.more(own9, d, h, z1, z2, zk, ws, w, more1, q1, a, head(own9, h, z2, Re.Flag.trees(d, zk), more1, r))

def fun.point.of(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +d: Bool, +f: Nt.Fn, +u: Fl.Val, +cs: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +k0: Nt.Wd, +more: List<&2, Nt.Wd>, len: {Nv.Wds.length(Con{w, Con{y, Con{k0, more}}}) == Sl.Fun.words(d) : Nat}, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, cs}, Re.Place.held{})), +a: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f, cs}), w),
  b: SsQ.Here.holds(own9, h, Re.Tree.of(u), y), c: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), k0)) -> SpQ.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), Con{w, Con{y, Con{k0, more}}}, h, Fl.Val.con{u, cs}, fs}, room):
  (live, (space, (len, (rel.of(own9, Fl.Val.con{u, cs}, Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n), Con{w, Con{y, Con{k0, more}}}, h, good,
      ((y, ({==}, b)), fun.each(own9, cs, f, Con{w, Con{y, Con{k0, more}}}, h, w, {==}, a, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(cs, Re.Place.held{}), good)))), ((k0, ({==}, c)), (good, gf))))))

def fun.point(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +d: Bool, +f: Nt.Fn, +u: Fl.Val, +cs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, cs}, Re.Place.held{})), i: Three(own9, d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws)) -> SpQ.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), ws, h, Fl.Val.con{u, cs}, fs}, room):
  match i:
    case Tuple{+w, Tuple{+y, Tuple{+k0, Tuple{+more, Tuple{q, Tuple{len, Tuple{a, Tuple{b, c}}}}}}}}:
      %Equal.sym(List<&2, Nt.Wd>, ws, Con{w, Con{y, Con{k0, more}}}, q) : SpQ.At(own9, x, Sp.Pt{Sl.Env.of(Sl.Held.env(1n+Fl.Val.length(cs), Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d), _, h, Fl.Val.con{u, cs}, fs}, room)
      fun.point.of(own9, x, room, h, live, space, fs, gf, d, f, u, cs, w, y, k0, more, len, good, a, b, c)

def start(+own9: Ow.Own, w: Fl.Way, vs: Fl.Val, +x: Ss.Fix, +room: Nat, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), space: Ss.Here.room(h, room), +fs: List<&2, Fl.Frame>, gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), suits: Ss.T(Ss.Way.suits(w, vs)), all: SsQ.Here.all(own9, h, Re.Block.trees(w, f, vs, fs), ws)) -> SpQ.At(own9, x, Sp.Pt{Me9.Way.env(w, Fl.Val.length(vs)), Me9.Way.frame(w, Fl.Val.length(vs)), Me9.Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room):
  match w vs:
    case Fl.Way.run{} +vs0:
      run.point(own9, x, room, h, live, space, fs, gf, vs0, ws, good, locs.each(own9, vs0, 0n, ws, h, Re.Frames.tree(fs), ws, {==}, good, all))
    case Fl.Way.exp{} +vs0:
      exp.point(own9, x, room, h, live, space, fs, gf, f, vs0, ws, good, two(own9, h, Re.Tree.of(Fl.Val.exp{f, vs0}), Re.Frames.tree(fs), ws, head(own9, h, Re.Tree.of(Fl.Val.exp{f, vs0}), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, ws, all)))
    case Fl.Way.fun{+d} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.fun{d}, u),
        u => @+g0: Ss.T(Re.Val.is_good(u, Re.Place.held{})) -> SsQ.Here.all(own9, h, Re.Block.trees(Fl.Way.fun{d}, f, u, fs), ws) -> SpQ.At(own9, x, Sp.Pt{Me9.Way.env(Fl.Way.fun{d}, Fl.Val.length(u)), Me9.Way.frame(Fl.Way.fun{d}, Fl.Val.length(u)), Me9.Way.words(Fl.Way.fun{d}, Fl.Val.length(u)), ws, h, u, fs}, room),
        suits, {==},
        u => cs => _ => g0 => a0 => fun.point(own9, x, room, h, live, space, fs, gf, d, f, u, cs, ws, g0, three(own9, d, h, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs), ws, head(own9, h, Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d, Re.Frames.tree(fs))}, ws, a0))))(good, all)
    case Fl.Way.frame{} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.frame{}, u),
        u => @+g0: Ss.T(Re.Val.is_good(u, Re.Place.held{})) -> SsQ.Here.all(own9, h, Re.Block.trees(Fl.Way.frame{}, f, u, fs), ws) -> SpQ.At(own9, x, Sp.Pt{Me9.Way.env(Fl.Way.frame{}, Fl.Val.length(u)), Me9.Way.frame(Fl.Way.frame{}, Fl.Val.length(u)), Me9.Way.words(Fl.Way.frame{}, Fl.Val.length(u)), ws, h, u, fs}, room),
        suits, {==},
        v => hs => _ => g0 => a0 => frame.point(own9, x, room, h, live, space, fs, gf, f, v, hs, ws, g0, two(own9, h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws, head(own9, h, Re.Tree.of(v), Gc.Tree.con{Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), Gc.Tree.nil{}}, ws, a0))))(good, all)
