# roles: the words of a call at a site
# ====================================
#
# At a site (Ma.Site.jump) an offer gets the words of the call, and after them the function of the call, the name and the mask of the frame on top, and
# the function of its cut. The last word of the call is this frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Gl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./slots_table.bend as T
import ./offer_fields.bend as Of
import ./offer_levels.bend as Lv
import ./offer_open.bend as Op
import ./state.bend as Sa

def app.is(ws: T.Mem(), +xs: T.Mem()) -> {Gl.app(ws, xs) == List.append(&2, Nt.Wd, ws, xs) : T.Mem()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.cong(T.Mem(), T.Mem(), ys => Con{w, ys}, Gl.app(rest, xs), List.append(&2, Nt.Wd, rest, xs), app.is(rest, xs))

def app.len(ws: T.Mem(), +xs: T.Mem()) -> {Nv.Wds.length(List.append(&2, Nt.Wd, ws, xs)) == Nat.add(Nv.Wds.length(ws), Nv.Wds.length(xs)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(List.append(&2, Nt.Wd, rest, xs)), Nat.add(Nv.Wds.length(rest), Nv.Wds.length(xs)), app.len(rest, xs))

def app.old(ws: T.Mem(), i: Nat, +xs: T.Mem(), +w: Nt.Wd, h: Of.Is(ws, i, w)) -> Of.Is(List.append(&2, Nt.Wd, ws, xs), i, w):
  match ws i h:
    case Con{_, _} 0n h:
      h
    case Con{_, +rest} 1n+(+j) h:
      app.old(rest, j, xs, w, h)
    case Nil{} _ h:
      Empty.absurd(Of.Is(xs, i, w), K.ff(Empty, Equal.cong(Maybe<&2, Nt.Wd>, Bool, m => Maybe.is_some(&2, Nt.Wd, m), None{}, Some{w}, h)))

def app.new(+ws: T.Mem(), +n: Nat, +en: {Nv.Wds.length(ws) == n : Nat}, +xs: T.Mem(), +i: Nat, +w: Nt.Wd, h: Of.Is(xs, i, w)) -> Of.Is(List.append(&2, Nt.Wd, ws, xs), Nat.add(i, n), w):
  %app.is(ws, xs) : {Nt.Wds.get(_, Nat.add(i, n)) == Some{w} : Maybe<&2, Nt.Wd>}
  Equal.trans(Maybe<&2, Nt.Wd>, Nt.Wds.get(Gl.app(ws, xs), Nat.add(i, n)), Nt.Wds.get(xs, i), Some{w}, Gl.local(ws, n, i, xs, en), h)

# The frame
# ---------

# the last word k of ws holds the tree a
def Last(+ws: T.Mem(), +a: Gc.Tree, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots()) -> Data:
  Hp.Ex(Nt.Wd, k => Gc.And(Of.Is(ws, Nat.sub(Nv.Wds.length(ws), 1n), k), Ah.Holds(a, m, new, old, k)))

def last.next(+w: Nt.Wd, +v: Nt.Wd, +more: T.Mem(), +a: Gc.Tree, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), h: Last(Con{v, more}, a, m, new, old)) -> Last(Con{w, Con{v, more}}, a, m, new, old):
  (+k, (e, b)) = h
  (k, ((%K.sub.zero(Nv.Wds.length(more)) : Of.Is(Con{v, more}, _, k); e), b))

def last.tail(ws: T.Mem(), +w: Nt.Wd, +a: Gc.Tree, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), h: Last(ws, a, m, new, old)) -> Last(Con{w, ws}, a, m, new, old):
  match ws h:
    case Nil{} Tuple{+k, Tuple{e, _}}:
      Empty.absurd(Last([w], a, m, new, old), K.ff(Empty, Equal.cong(Maybe<&2, Nt.Wd>, Bool, x => Maybe.is_some(&2, Nt.Wd, x), None{}, Some{k}, e)))
    case Con{+v, +more} h:
      last.next(w, v, more, a, m, new, old, h)

def one.last(ws: T.Mem(), +a: Gc.Tree, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), h: Ah.Holds.all(Gc.Tree.con{a, Gc.Tree.nil{}}, m, new, old, ws)) -> Last(ws, a, m, new, old):
  match ws h:
    case Con{+k, Nil{}} Tuple{b, _}:
      (k, ({==}, b))
    case Con{_, Con{_, _}} Tuple{_, h}:
      match h:
    case Nil{} h:
      match h:

def all.last(xs: Gc.Tree, ws: T.Mem(), +a: Gc.Tree, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), h: Ah.Holds.all(Re.Trees.append(xs, Gc.Tree.con{a, Gc.Tree.nil{}}), m, new, old, ws)) -> Last(ws, a, m, new, old):
  match xs ws h:
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{_, h}:
      last.tail(more, w, a, m, new, old, all.last(rest, more, a, m, new, old, h))
    case Gc.Tree.con{+x, +rest} Nil{} h:
      match h:
    case Gc.Tree.nil{} +ws h:
      one.last(ws, a, m, new, old, h)
    case Gc.Tree.leaf{_} +ws h:
      one.last(ws, a, m, new, old, h)
    case Gc.Tree.cell{_, _, _} +ws h:
      one.last(ws, a, m, new, old, h)

def con.last(+f: Nt.Fn, vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: T.Mem(), +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), s: {Ss.Val.is_con(vs) == True{} : Bool}, h: Ah.Holds.all(Re.Block.trees(Fl.Way.fun{False{}}, f, vs, fs), m, new, old, ws)) -> Last(ws, Re.Frames.tree(fs), m, new, old):
  match vs s h:
    case Fl.Val.con{+x, +cs} _ h:
      all.last(Gc.Tree.con{Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(x), Gc.Tree.nil{}}}, ws, Re.Frames.tree(fs), m, new, old, h)
    case Fl.Val.lab{_} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.rfl{} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.opq{} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.tup{_, _, _} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.ctor{_, _} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.nat{_} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.u32{_} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.word{_, _} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.odd{_} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.fun{_, _} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.exp{_, _} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)
    case Fl.Val.nil{} s _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), s)

def block.last(w: Fl.Way, +f: Nt.Fn, +vs: Fl.Val, +fs0: List<&2, Fl.Frame>, +fs: List<&2, Fl.Frame>, +ws: T.Mem(), +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), ends: Ss.T(Sa.Call.ends_with_frames(Ss.Call.block{f, w, vs, fs0})), s: {Ss.Way.suits(w, vs) == True{} : Bool}, h: Ah.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws)) ->
  Last(ws, Re.Frames.tree(fs), m, new, old):
  match w ends s h:
    case Fl.Way.run{} _ _ h:
      all.last(Re.Val.tree(vs, True{}), ws, Re.Frames.tree(fs), m, new, old, h)
    case Fl.Way.exp{} _ _ h:
      all.last(Gc.Tree.con{Re.Tree.of(Fl.Val.exp{f, vs}), Gc.Tree.nil{}}, ws, Re.Frames.tree(fs), m, new, old, h)
    case Fl.Way.fun{False{}} _ s h:
      con.last(f, vs, fs, ws, m, new, old, s, h)
    case Fl.Way.fun{True{}} e _ _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), e)
    case Fl.Way.frame{} e _ _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), e)

# FACT: the last word of the call is its frames
def frame.last(e: Ss.Call, +fs: List<&2, Fl.Frame>, +ws: T.Mem(), +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), ends: Ss.T(Sa.Call.ends_with_frames(e)), good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, fs))), h: Ah.Holds.all(Ss.Call.trees(Sa.Call.on(e, fs)), m, new, old, ws)) -> Last(ws, Re.Frames.tree(fs), m, new, old):
  match e ends good h:
    case Ss.Call.done{_} n _ _:
      K.ff(Last(ws, Re.Frames.tree(fs), m, new, old), n)
    case Ss.Call.block{+f, +w, +vs, +fs0} ends good h:
      block.last(w, f, vs, fs0, fs, ws, m, new, old, ends, K.and.l(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good)), h)
    case Ss.Call.eval{+v, _} _ _ h:
      all.last(Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}, ws, Re.Frames.tree(fs), m, new, old, h)
    case Ss.Call.apply{_, +f, +p, _} _ _ h:
      all.last(Gc.Tree.con{Re.Tree.of(f), Gc.Tree.con{Re.Tree.of(p), Gc.Tree.nil{}}}, ws, Re.Frames.tree(fs), m, new, old, h)
    case Ss.Call.call{_, +q, +f, +x, _} _ _ h:
      all.last(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.lab{q}}, Gc.Tree.con{Re.Tree.of(f), Gc.Tree.con{Re.Tree.of(x), Gc.Tree.nil{}}}}, ws, Re.Frames.tree(fs), m, new, old, h)

# The words of the offer
# ----------------------

def More(+n: Nat, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +g: Nt.Fn) -> T.Mem():
  [Nt.Wd.hdr{2n+n, f}, name, mask, Nt.Wd.fun{g}]

def last.at(+ws: T.Mem(), +n: Nat, +en: {Nv.Wds.length(ws) == n : Nat}, +k: Nt.Wd, h: Of.Is(ws, Nat.sub(Nv.Wds.length(ws), 1n), k)) -> Of.Is(ws, Nat.sub(n, 1n), k):
  %en : Of.Is(ws, Nat.sub(_, 1n), k)
  h

# FACT: these are the locals of Fun.offer
def call.has(+ws: T.Mem(), +n: Nat, +en: {Nv.Wds.length(ws) == n : Nat}, +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +g: Nt.Fn, +h: Of.Is(ws, Nat.sub(Nv.Wds.length(ws), 1n), k)) -> Op.Call.has(Op.Call{ws, k, f, name, mask, g}, n, List.append(&2, Nt.Wd, ws, More(n, f, name, mask, g))):
  +xs = More(n, f, name, mask, g)
  (en, ((%app.is(ws, xs) : Gl.Gets(_, 0n, ws); Gl.gets.app(ws, xs)), (app.old(ws, Nat.sub(n, 1n), xs, k, last.at(ws, n, en, k, h)),
    (app.new(ws, n, en, xs, 0n, Nt.Wd.hdr{2n+n, f}, {==}), (app.new(ws, n, en, xs, 1n, name, {==}), (app.new(ws, n, en, xs, 2n, mask, {==}), app.new(ws, n, en, xs, 3n, Nt.Wd.fun{g}, {==})))))))

def words.len(+ws: T.Mem(), +n: Nat, +en: {Nv.Wds.length(ws) == n : Nat}, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +g: Nt.Fn) -> {Nv.Wds.length(List.append(&2, Nt.Wd, ws, More(n, f, name, mask, g))) == 4n+n : Nat}:
  Equal.trans(Nat, Nv.Wds.length(List.append(&2, Nt.Wd, ws, More(n, f, name, mask, g))), Nat.add(Nv.Wds.length(ws), 4n), 4n+n, app.len(ws, More(n, f, name, mask, g)), (%Equal.sym(Nat, Nv.Wds.length(ws), n, en) : {Nat.add(_, 4n) == 4n+n : Nat}; K.add.comm(n, 4n)))
