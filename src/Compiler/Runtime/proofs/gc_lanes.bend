import Base
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Gc
import ./gc_heap.bend as Hp
import ./gc_kept.bend as K
import ./arr_spec.bend as A
import ./gc_pause.bend as M
import ./gc_list.bend as Li

def State.end(s: Nt.State) -> Nat:
  match s:
    case Nt.State{_, _, pages, _, _}:
      Nat.mul(pages, Nt.Page.words())

def Lanes.words(ls: List<&2, M.Lane>) -> List<&2, Nt.Wd>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{M.Lane{ws, _, _}, rest}:
      List.append(&2, Nt.Wd, ws, Lanes.words(rest))

def Apart(+a: Nat, +n: Nat, +b: Nat, +m: Nat) -> Data:
  Gc.Alt({n == 0n : Nat}, Gc.Alt({m == 0n : Nat},
    Gc.Alt(Gc.Le(Nat.add(a, n), b), Gc.Le(Nat.add(b, m), a))))

def Clear.cells(+a: Nat, +n: Nat, ps: List<&2, Gc.Spot>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{b, m}, rest}:
      Gc.And(Apart(a, n, b, m), Clear.cells(a, n, rest))

def Clear.lanes(+a: Nat, +n: Nat, ls: List<&2, M.Lane>) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{M.Lane{_, m, b}, rest}:
      Gc.And(Apart(a, n, b, m), Clear.lanes(a, n, rest))

def Rooms(+lo: Nat, +hi: Nat, +ps: List<&2, Gc.Spot>, before: List<&2, M.Lane>, after: List<&2, M.Lane>) -> Data:
  match before after:
    case Nil{} Nil{}:
      Unit
    case Con{M.Lane{ws, +n, _}, xs} Con{M.Lane{vs, m, +a}, +ys}:
      Gc.And({List.length(&2, Nt.Wd, ws) == List.length(&2, Nt.Wd, vs) : Nat},
        Gc.And({n == m : Nat}, Gc.And(Gc.Le(lo, a), Gc.And(Gc.Le(Nat.add(a, n), hi),
          Gc.And(Clear.cells(a, n, ps), Gc.And(Clear.lanes(a, n, ys), Rooms(lo, hi, ps, xs, ys)))))))
    case _ _:
      Empty

def Kept(+y: Rt.Layout, +s: Nt.State, +q: Gc.Lim, +xs: Gc.Tree, +a: Nat, +ds: List<&2, A.Blk>,
  +ls: List<&2, M.Lane>, +zs: Gc.Tree, +bs: List<&2, A.Blk>, e: M.Resume) -> Data:
  match e:
    case M.Resume.alone{end}:
      K.End.is(y, end, xs, a, q, s, ds)
    case M.Resume.together{+t, +more}:
      Hp.Ex(List<&2, Gc.Spot>, ps => Hp.Ex(Gc.Tree, us =>
        Gc.And({Gc.State.max(t) == Gc.State.max(s) : Nat},
          Gc.And(Gc.Le(State.end(t), Nat.mul(Gc.State.max(s), Nt.Page.words())),
            Gc.And(Gc.Spots.fit(ps, Rt.Layout.start(y), State.end(t)),
              Gc.And(Gc.Holds.all(us, Gc.State.mem(t), ps, Nil{}, Lanes.words(more)),
                Gc.And(K.Flat.kept(Nt.Mem.get(Gc.State.mem(t), Nt.Flat.at()), Gc.State.max(s), bs, zs, us),
                  Rooms(Rt.Layout.start(y), State.end(t), ps, ls, more))))))))

def Saved(+k: Nat, +s: Nt.State, +saved: Nt.Wd, +workers: List<&2, M.Lane>, +other: Gc.Tree, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ds: List<&2, A.Blk>) -> Data:
  Gc.And({M.Frame.others(Gc.State.mem(s), saved) == Some{workers} : Maybe<&2, List<&2, M.Lane>>},
    Gc.And(Gc.Le(List.length(&2, M.Lane, workers), k),
      Gc.And(Gc.Holds.all(other, Gc.State.mem(s), new, old, Lanes.words(workers)), K.Valid(other, ds))))

def Entered(+t: Nt.State, base: Nt.Wd, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +a: Nat, +workers: List<&2, M.Lane>, +xs: Gc.Tree, +other: Gc.Tree,
  ls: List<&2, M.Lane>, +zs: Gc.Tree) -> Data:
  match base ls:
    case Nt.Wd.none{} Con{M.Lane{vs, m, _}, Nil{}}:
      Gc.And({vs == ws : List<&2, Nt.Wd>}, Gc.And({m == a : Nat}, {zs == xs : Gc.Tree}))
    case Nt.Wd.adr{+i} Con{M.Lane{vs, m, _}, rest}:
      Gc.And({Nt.Mem.get(Gc.State.mem(t), i) == Nt.Wd.hdr{0n, f} : Nt.Wd},
        Gc.And({Nt.Mem.get(Gc.State.mem(t), 1n+i) == Nt.Wd.num{a} : Nt.Wd},
          Gc.And({vs == ws : List<&2, Nt.Wd>}, Gc.And({m == a : Nat},
            Gc.And({rest == workers : List<&2, M.Lane>}, {zs == Li.Tree.app(xs, other) : Gc.Tree})))))
    case _ _:
      Empty

def a_stop_has_live_roots(~Emit: Rt.Layout -> Nat -> M.GroupCode) -> Type:
  @+y: Rt.Layout ->
  @+fine: Gc.Layout.fine(y) ->
  @+fs: List<&2, Nt.Fun> ->
  @+s: Nt.State ->
  @+r: Gc.Regs ->
  @+new: List<&2, Gc.Spot> ->
  @+old: List<&2, Gc.Spot> ->
  @+heap: Gc.Heap(y, s, r, new, old) ->
  @+ds: List<&2, A.Blk> ->
  @+flat: A.Flat.is(Nt.Mem.get(Gc.State.mem(s), Nt.Flat.at()), ds, Gc.State.max(s)) ->
  @+ws: List<&2, Nt.Wd> ->
  @few: Gc.Le(List.length(&2, Nt.Wd, ws), Gc.Roots.most()) ->
  @+xs: Gc.Tree ->
  @+holds: Gc.Holds.all(xs, Gc.State.mem(s), new, old, ws) ->
  @+valid: K.Valid(xs, ds) ->
  @+a: Nat ->
  @small: Gc.Le(a, U32.to_nat(Gc.Ask.most())) ->
  @+f: Nt.Fn ->
  @+q: Gc.Lim ->
  @+fits: Gc.Lim.fits(y, q, s, r) ->
  @+asks: Gc.Lim.asks(q, xs, a) ->
  @+k: Nat ->
  @+linked: Gc.Funs.in(M.Runtime.funs(y, 1n+k, Emit(y, 1n+k)), fs) ->
  @+saved: Nt.Wd ->
  @+workers: List<&2, M.Lane> ->
  @+other: Gc.Tree ->
  @+ready: Saved(k, s, saved, workers, other, new, old, ds) ->
  @+turns: List<&2, Nat> ->
  @+order: List<&2, Nat> ->
  Exists(Nt.State, t =>
  Exists(List<&2, M.Lane>, ls =>
  Exists(Nt.Wd, base =>
  Exists(List<&2, Gc.Spot>, ps =>
  Exists(List<&2, A.Blk>, bs =>
  Exists(Gc.Tree, zs =>
  {M.Run.pause(Emit(y, 1n+k), fs, s, ws, a, f, saved, 1n+k, turns, order) == Some{M.Stop{t, ls, base}} : Maybe<&2, M.Stop>} &
    Entered(t, base, f, ws, a, workers, xs, other, ls, zs) &
    {bs == ds : List<&2, A.Blk>} &
    {Gc.State.max(t) == Gc.State.max(s) : Nat} &
    Gc.Spots.fit(ps, Rt.Layout.start(y), State.end(t)) &
    A.Flat.is(Nt.Mem.get(Gc.State.mem(t), Nt.Flat.at()), bs, Gc.State.max(t)) &
    Gc.Holds.all(zs, Gc.State.mem(t), ps, Nil{}, Lanes.words(ls)) &
    K.Valid(zs, bs)))))))

def collection_keeps_live_values(~Emit: Rt.Layout -> Nat -> M.GroupCode) -> Type:
  @+y: Rt.Layout ->
  @+fine: Gc.Layout.fine(y) ->
  @+fs: List<&2, Nt.Fun> ->
  @+s: Nt.State ->
  @+r: Gc.Regs ->
  @+new: List<&2, Gc.Spot> ->
  @+old: List<&2, Gc.Spot> ->
  @+heap: Gc.Heap(y, s, r, new, old) ->
  @+ds: List<&2, A.Blk> ->
  @+flat: A.Flat.is(Nt.Mem.get(Gc.State.mem(s), Nt.Flat.at()), ds, Gc.State.max(s)) ->
  @+ws: List<&2, Nt.Wd> ->
  @few: Gc.Le(List.length(&2, Nt.Wd, ws), Gc.Roots.most()) ->
  @+xs: Gc.Tree ->
  @+holds: Gc.Holds.all(xs, Gc.State.mem(s), new, old, ws) ->
  @+valid: K.Valid(xs, ds) ->
  @+a: Nat ->
  @small: Gc.Le(a, U32.to_nat(Gc.Ask.most())) ->
  @+f: Nt.Fn ->
  @+q: Gc.Lim ->
  @+fits: Gc.Lim.fits(y, q, s, r) ->
  @+asks: Gc.Lim.asks(q, xs, a) ->
  @+k: Nat ->
  @+linked: Gc.Funs.in(M.Runtime.funs(y, 1n+k, Emit(y, 1n+k)), fs) ->
  @+saved: Nt.Wd ->
  @+workers: List<&2, M.Lane> ->
  @+other: Gc.Tree ->
  @+ready: Saved(k, s, saved, workers, other, new, old, ds) ->
  @+turns: List<&2, Nat> ->
  @+order: List<&2, Nat> ->
  @+t: Nt.State ->
  @+ls: List<&2, M.Lane> ->
  @+base: Nt.Wd ->
  @stopped: {M.Run.pause(Emit(y, 1n+k), fs, s, ws, a, f, saved, 1n+k, turns, order) == Some{M.Stop{t, ls, base}} : Maybe<&2, M.Stop>} ->
  @+ps: List<&2, Gc.Spot> ->
  @+spots: Gc.Spots.fit(ps, Rt.Layout.start(y), State.end(t)) ->
  @+bs: List<&2, A.Blk> ->
  @+arrays: A.Flat.is(Nt.Mem.get(Gc.State.mem(t), Nt.Flat.at()), bs, Gc.State.max(t)) ->
  @+zs: Gc.Tree ->
  @+roots: Gc.Holds.all(zs, Gc.State.mem(t), ps, Nil{}, Lanes.words(ls)) ->
  @+live: K.Valid(zs, bs) ->
  @+moves: List<&2, Nat> ->
  Exists(M.Resume, e =>
  Exists(Nat, enough =>
  Kept(y, s, q, xs, a, ds, ls, zs, bs, e) &
    (@+p: Nat -> Gc.Le(enough, p) ->
      M.Run.collect(p, Emit(y, 1n+k), fs, M.Stop{t, ls, base}, a, f, 1n+k, moves, e))))
