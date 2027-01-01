# roles: a call with other frames
# ===============================
#
# Between two steps the call of a main has other frames than while it runs: that of a join, too. Its function, how many words it has and whether
# its values are good do not come from the frames.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./offer_levels.bend as Lv
import ./state.bend as Sa

# How many words
# --------------

def append.count(xs: Gc.Tree, +a: Gc.Tree, +b: Gc.Tree) -> {Gc.Tree.count(Re.Trees.append(xs, Gc.Tree.con{a, Gc.Tree.nil{}})) == Gc.Tree.count(Re.Trees.append(xs, Gc.Tree.con{b, Gc.Tree.nil{}})) : Nat}:
  match xs:
    case Gc.Tree.nil{}:
      {==}
    case Gc.Tree.con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Re.Trees.append(rest, Gc.Tree.con{a, Gc.Tree.nil{}})), Gc.Tree.count(Re.Trees.append(rest, Gc.Tree.con{b, Gc.Tree.nil{}})), append.count(rest, a, b))
    case Gc.Tree.leaf{_}:
      {==}
    case Gc.Tree.cell{_, _, _}:
      {==}

def suits.of(+a: Bool, +b: Bool, +f: Bool, h: {Bool.and(Bool.and(a, b), f) == True{} : Bool}) -> {a == True{} : Bool}:
  K.and.l(a, b, K.and.l(Bool.and(a, b), f, h))

# a value that is a list
def con.is(vs: Fl.Val, h: {Ss.Val.is_con(vs) == True{} : Bool}) -> Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {vs == Fl.Val.con{a, b} : Fl.Val})):
  match vs h:
    case Fl.Val.con{+a, +b} _:
      (a, (b, {==}))
    case Fl.Val.lab{+k} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.lab{k} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.rfl{} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.rfl{} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.opq{} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.opq{} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.tup{+q, +x, +z} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.tup{q, x, z} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.ctor{+k, +x} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.ctor{k, x} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.nat{+n} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.nat{n} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.u32{+n} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.u32{n} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.word{+n, +x} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.word{n, x} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.odd{+k} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.odd{k} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.fun{+k, +x} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.fun{k, x} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.exp{+k, +x} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.exp{k, x} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))
    case Fl.Val.nil{} h:
      Empty.absurd(Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {Fl.Val.nil{} == Fl.Val.con{a, b} : Fl.Val})), K.ff(Empty, h))

def fun.count(d: Bool, +f: Nt.Fn, +a: Fl.Val, +b: Fl.Val, +fs: List<&2, Fl.Frame>, +gs: List<&2, Fl.Frame>) -> {Gc.Tree.count(Re.Block.trees(Fl.Way.fun{d}, f, Fl.Val.con{a, b}, fs)) == Gc.Tree.count(Re.Block.trees(Fl.Way.fun{d}, f, Fl.Val.con{a, b}, gs)) : Nat}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def fun.con(+d: Bool, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +gs: List<&2, Fl.Frame>, h: Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {vs == Fl.Val.con{a, b} : Fl.Val}))) -> {Gc.Tree.count(Re.Block.trees(Fl.Way.fun{d}, f, vs, fs)) == Gc.Tree.count(Re.Block.trees(Fl.Way.fun{d}, f, vs, gs)) : Nat}:
  (+a, (+b, +e)) = h
  %Equal.sym(Fl.Val, vs, Fl.Val.con{a, b}, e) : {Gc.Tree.count(Re.Block.trees(Fl.Way.fun{d}, f, _, fs)) == Gc.Tree.count(Re.Block.trees(Fl.Way.fun{d}, f, _, gs)) : Nat}
  fun.count(d, f, a, b, fs, gs)

def frame.con(+f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +gs: List<&2, Fl.Frame>, h: Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {vs == Fl.Val.con{a, b} : Fl.Val}))) -> {Gc.Tree.count(Re.Block.trees(Fl.Way.frame{}, f, vs, fs)) == Gc.Tree.count(Re.Block.trees(Fl.Way.frame{}, f, vs, gs)) : Nat}:
  (+a, (+b, +e)) = h
  %Equal.sym(Fl.Val, vs, Fl.Val.con{a, b}, e) : {Gc.Tree.count(Re.Block.trees(Fl.Way.frame{}, f, _, fs)) == Gc.Tree.count(Re.Block.trees(Fl.Way.frame{}, f, _, gs)) : Nat}
  {==}

def block.count(w: Fl.Way, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +gs: List<&2, Fl.Frame>, h: {Ss.Way.suits(w, vs) == True{} : Bool}) -> {Gc.Tree.count(Re.Block.trees(w, f, vs, fs)) == Gc.Tree.count(Re.Block.trees(w, f, vs, gs)) : Nat}:
  match w h:
    case Fl.Way.run{} _:
      append.count(Re.Val.tree(vs, True{}), Re.Frames.tree(fs), Re.Frames.tree(gs))
    case Fl.Way.exp{} _:
      {==}
    case Fl.Way.fun{+d} h:
      fun.con(d, f, vs, fs, gs, con.is(vs, h))
    case Fl.Way.frame{} h:
      frame.con(f, vs, fs, gs, con.is(vs, h))

# FACT: a call has so many words with any frames
def on.count(e: Ss.Call, +fs: List<&2, Fl.Frame>, +gs: List<&2, Fl.Frame>, good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, fs)))) -> {Gc.Tree.count(Ss.Call.trees(Sa.Call.on(e, fs))) == Gc.Tree.count(Ss.Call.trees(Sa.Call.on(e, gs))) : Nat}:
  match e good:
    case Ss.Call.done{_} _:
      {==}
    case Ss.Call.block{+f, +w, +vs, _} good:
      block.count(w, f, vs, fs, gs, suits.of(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good))
    case Ss.Call.eval{_, _} _:
      {==}
    case Ss.Call.apply{_, _, _, _} _:
      {==}
    case Ss.Call.call{_, _, _, _, _} _:
      {==}

def own.count(e: Ss.Call, +fs: List<&2, Fl.Frame>, good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, fs)))) -> {Gc.Tree.count(Ss.Call.trees(Sa.Call.on(e, fs))) == Gc.Tree.count(Ss.Call.trees(e)) : Nat}:
  match e good:
    case Ss.Call.done{_} _:
      {==}
    case Ss.Call.block{+f, +w, +vs, +gs} good:
      block.count(w, f, vs, fs, gs, suits.of(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good))
    case Ss.Call.eval{_, _} _:
      {==}
    case Ss.Call.apply{_, _, _, _} _:
      {==}
    case Ss.Call.call{_, _, _, _, _} _:
      {==}

# FACT: as many words as trees
def all.count(xs: Gc.Tree, ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +new: Lv.Spots(), +old: Lv.Spots(), h: Ah.Holds.all(xs, m, new, old, ws)) -> {Gc.Tree.count(xs) == Nv.Wds.length(ws) : Nat}:
  match xs ws h:
    case Gc.Tree.nil{} Nil{} _:
      {==}
    case Gc.Tree.con{_, +rest} Con{_, +more} Tuple{_, h}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(rest), Nv.Wds.length(more), all.count(rest, more, m, new, old, h))
    case Gc.Tree.nil{} Con{_, _} h:
      match h:
    case Gc.Tree.con{_, _} Nil{} h:
      match h:
    case Gc.Tree.leaf{_} _ h:
      match h:
    case Gc.Tree.cell{_, _, _} _ h:
      match h:

# Good values
# -----------

def last.good(+a: Bool, +f: Bool, +g: Bool, +h: {Bool.and(a, f) == True{} : Bool}, +k: {g == True{} : Bool}) -> {Bool.and(a, g) == True{} : Bool}:
  K.and.i(a, g, K.and.l(a, f, h), k)

# FACT: the call is good with any good frames
def on.good(e: Ss.Call, +fs: List<&2, Fl.Frame>, +gs: List<&2, Fl.Frame>, +more: {Re.Frames.are_good(gs) == True{} : Bool}, good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, fs)))) -> Ss.T(Ss.Call.is_good(Sa.Call.on(e, gs))):
  match e good:
    case Ss.Call.done{_} good:
      good
    case Ss.Call.block{_, +w, +vs, _} +good:
      last.good(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), Re.Frames.are_good(gs), good, more)
    case Ss.Call.eval{+v, _} +good:
      last.good(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), Re.Frames.are_good(gs), good, more)
    case Ss.Call.apply{_, +v, +p, _} +good:
      last.good(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}), Re.Frames.are_good(fs), Re.Frames.are_good(gs), good, more)
    case Ss.Call.call{_, _, +v, +p, _} +good:
      last.good(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}), Re.Frames.are_good(fs), Re.Frames.are_good(gs), good, more)

# FACT: a call whose last word has its frames has good frames
def on.frames(e: Ss.Call, +fs: List<&2, Fl.Frame>, ends: Ss.T(Sa.Call.ends_with_frames(e)), good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, fs)))) -> {Re.Frames.are_good(fs) == True{} : Bool}:
  match e ends good:
    case Ss.Call.done{_} n _:
      K.ff({Re.Frames.are_good(fs) == True{} : Bool}, n)
    case Ss.Call.block{_, +w, +vs, _} _ good:
      K.and.r(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good)
    case Ss.Call.eval{+v, _} _ good:
      K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), good)
    case Ss.Call.apply{_, +v, +p, _} _ good:
      K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}), Re.Frames.are_good(fs), good)
    case Ss.Call.call{_, _, +v, +p, _} _ good:
      K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}), Re.Frames.are_good(fs), good)
