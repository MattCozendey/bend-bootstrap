# The frames after a collection
# =============================
#
# The machine watches frames of the call that a lane makes: each is the frame that lies some frames below the first one (Watched.at of lanes_now.bend). A collection moves them all, by the same steps (Went of
# ../../../../Compiler/Runtime/proofs/gc_went.bend), so each is again as many frames below the first one.
#
# FACT down.call: the word i frames below that of the call goes where the steps say

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Blks() -> Data:
  List<&2, A.Blk>

# No array stands for a frame
# ---------------------------

def Is.other(t: Gc.Tree) -> Bool:
  match t:
    case Gc.Tree.cell{Nt.Cell.frame{}, _, _}:
      False{}
    case _:
      True{}

def cell.no(-G: Type, k: Nat, +t: A.Sh, +s: Nat, +es: List<&2, A.Row()>, +d: Bool, +xs: Gc.Tree, e: {Gc.Tree.cell{Nt.Cell.frame{}, d, xs} == A.Els.tree(t, k, s, es) : Gc.Tree}) -> G:
  match k:
    case 0n:
      K.ff(G, Equal.cong(Gc.Tree, Bool, x => Is.other(x), Gc.Tree.cell{Nt.Cell.frame{}, d, xs}, A.Els.tree(t, 0n, s, es), e))
    case 1n+(+p):
      K.ff(G, Equal.cong(Gc.Tree, Bool, x => Is.other(x), Gc.Tree.cell{Nt.Cell.frame{}, d, xs}, A.Els.tree(t, 1n+p, s, es), e))

def arr.no(-G: Type, +ds: Blks(), +a: Nat, +s: Nat, +k: Nat, +d: Bool, +xs: Gc.Tree, h: A.Arr(ds, a, s, k, Gc.Tree.cell{Nt.Cell.frame{}, d, xs})) -> G:
  (+t, (+es, (_, (_, (_, e))))) = h
  cell.no(G, k, t, s, es, d, xs, e)

# what stands for a frame with the words xs
def Kids(+ds: Blks(), +d: Bool, +xs: Gc.Tree, +y: Gc.Tree) -> Data:
  Hp.Ex(Gc.Tree, ys => Gc.And({y == Gc.Tree.cell{Nt.Cell.frame{}, d, ys} : Gc.Tree}, A.Rep(ds, xs, ys)))

def kids(+ds: Blks(), +d: Bool, +xs: Gc.Tree, y: Gc.Tree, h: A.Rep(ds, Gc.Tree.cell{Nt.Cell.frame{}, d, xs}, y)) -> Kids(ds, d, xs, y):
  match y h:
    case Gc.Tree.cell{+u, +e, +ys} Tuple{t, Tuple{f, r}}:
      (ys, ((%t : {Gc.Tree.cell{_, e, ys} == Gc.Tree.cell{Nt.Cell.frame{}, d, ys} : Gc.Tree}; %f : {Gc.Tree.cell{Nt.Cell.frame{}, _, ys} == Gc.Tree.cell{Nt.Cell.frame{}, d, ys} : Gc.Tree}; {==}), r))
    case Gc.Tree.leaf{+w} g:
      Ah.rep.cell.leaf(ds, Nt.Cell.frame{}, d, xs, u => Kids(ds, d, xs, Gc.Tree.leaf{u}), w, g, +a => +s => +k => +u => r => arr.no(Kids(ds, d, xs, Gc.Tree.leaf{Nt.Wd.arr{a, s, k, u}}), ds, a, s, k, d, xs, r))
    case Gc.Tree.nil{} g:
      match g:
    case Gc.Tree.con{_, _} g:
      match g:

# The steps
# ---------

def Points(+w: Nt.Wd) -> Data:
  Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Bool, o => {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}))))

def step.points(s: Gw.Step, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool) -> Points(Gw.Step.word(s, Nt.Wd.ptr{t, d, a, o})):
  match s:
    case Gw.Step{+lo, +hi, +f}:
      (t, (d, (Gw.Place.to(Gw.Place.in(lo, hi, a), a, Nt.Mem.get(f, a)), (o, {==}))))

# a pointer goes to a pointer
def steps.points(ss: Gw.Steps(), +w: Nt.Wd, h: Points(w)) -> Points(Gw.Steps.word(ss, w)):
  match ss h:
    case Nil{} g:
      g
    case Con{+s, +rest} Tuple{+t, Tuple{+d, Tuple{+a, Tuple{+o, +e}}}}:
      steps.points(rest, Gw.Step.word(s, w), (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Points(Gw.Step.word(s, _)); step.points(s, t, d, a, o)))

def next.is(+m: Words(), +w: Nt.Wd, h: Points(w)) -> {N.Frame.next(m, w) == Nt.Mem.get(m, 1n+Sm.ptr.adr(w)) : Nt.Wd}:
  (+t, (+d, (+a, (+o, +e)))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {N.Frame.next(m, _) == Nt.Mem.get(m, 1n+Sm.ptr.adr(_)) : Nt.Wd}
  {==}

def steps.none(ss: Gw.Steps()) -> {Gw.Steps.word(ss, Nt.Wd.none{}) == Nt.Wd.none{} : Nt.Wd}:
  match ss:
    case Nil{}:
      {==}
    case Con{Gw.Step{_, _, _}, +rest}:
      steps.none(rest)

def down.none(i: Nat, +m: Words()) -> {N.Frame.down(i, m, Nt.Wd.none{}) == Nt.Wd.none{} : Nt.Wd}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      down.none(p, m)

# What a lane sees of a frame
# ---------------------------

# the tree y is seen from p, whatever the space
def Seen(+m: Words(), +ks: Spots(), +y: Gc.Tree, +p: Gc.At) -> Data:
  Hp.Ex(Spots(), new => Hp.Ex(Spots(), old => Sh.Sees.at(y, m, new, old, ks, p)))

# such a frame: the word is a pointer, and the words of the frame are seen, or they are those at the bottom
def Opened(+m: Words(), +ks: Spots(), +ys: Gc.Tree, +w: Nt.Wd) -> Data:
  Gc.And(Points(w), Gc.Alt(Seen(m, ks, ys, Gc.At.list{Sm.ptr.adr(w)}), Gc.Holds.leaves(ys, m, Sm.ptr.adr(w))))

def Where(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ys: Gc.Tree, +u: Nt.Cell, +a: Nat) -> Data:
  +n = Gc.Tree.count(ys)
  Gc.Alt(Gc.And(Gc.Spots.has(new, a, n), Sh.Sees.at(ys, m, new, old, ks, Gc.At.list{a})), Gc.Alt(Gc.And(Gc.Spots.has(old, a, n), Sh.Sees.at(ys, m, Nil{}, Gc.Spots.gen(old, a), ks, Gc.At.list{a})),
    Gc.Alt(Gc.And(Gc.Spots.has(ks, a, n), Gc.And(Sh.Yes(Sh.Tree.is_bare(ys)), Sh.Sees.at(ys, m, Nil{}, Nil{}, ks, Gc.At.list{a}))), Gc.And({u == Nt.Cell.frame{} : Nt.Cell}, Gc.And({a == Rt.Bottom.frame() : Nat}, Gc.And({n == 2n : Nat}, Gc.Holds.leaves(ys, m, a)))))))

def spot.of(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ys: Gc.Tree, +u: Nt.Cell, +a: Nat, h: Where(m, new, old, ks, ys, u, a)) -> Gc.Alt(Seen(m, ks, ys, Gc.At.list{a}), Gc.Holds.leaves(ys, m, a)):
  match h:
    case Inl{Tuple{_, g}}:
      Inl{(new, (old, g))}
    case Inr{Inl{Tuple{_, g}}}:
      Inl{(Nil{}, (Gc.Spots.gen(old, a), g))}
    case Inr{Inr{Inl{Tuple{_, Tuple{_, g}}}}}:
      Inl{(Nil{}, (Nil{}, g))}
    case Inr{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, g}}}}}}:
      Inr{g}

def opened.at(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +t: Nt.Cell, +d: Bool, +ys: Gc.Tree, w: Nt.Wd, h: Sh.Sees.at(Gc.Tree.cell{t, d, ys}, m, new, old, ks, Gc.At.word{w})) -> Opened(m, ks, ys, w):
  Nv.wd.at.f(0n, Data, w,
    u => Sh.Sees.at(Gc.Tree.cell{t, d, ys}, m, new, old, ks, Gc.At.word{u}), _ => Empty,
    u => Q => Q -> Opened(m, ks, ys, u),
    +u => e0 => Empty.absurd(Opened(m, ks, ys, u), e0),
    {==},
    +u => +e => +a => +o => \{Tuple: p => \{Tuple: q => \{Tuple: size => \{Tuple: some => wh => ((u, (e, (a, (o, {==})))), spot.of(m, new, old, ks, ys, u, a, wh)); \{}}; \{}}; \{}}; \{}})(h)

def opened(+m: Words(), +ks: Spots(), +t: Nt.Cell, +d: Bool, +ys: Gc.Tree, +w: Nt.Wd, h: Seen(m, ks, Gc.Tree.cell{t, d, ys}, Gc.At.word{w})) -> Opened(m, ks, ys, w):
  (+new, (+old, g)) = h
  opened.at(m, new, old, ks, t, d, ys, w, g)

# The frame below
# ---------------

# the tree y stands for the frames fs, it is seen from w in m, and its words went to v in n
def Goes(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, +y: Gc.Tree) -> Data:
  Gc.And(A.Rep(ds, Re.Frames.tree(fs), y), Gc.And(Seen(m, ks, y, Gc.At.word{w}), Gw.Went.at(y, ss, m, Gc.At.word{w}, n, Gc.At.word{v})))

def Went(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd) -> Data:
  Hp.Ex(Gc.Tree, y => Goes(ds, fs, ss, m, ks, w, n, v, y))

# the tree of a frame of any kind
def Frame.kids(fs: S.Frames()) -> Gc.Tree:
  match fs:
    case Nil{}:
      Re.Pair.trees(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.leaf{Nt.Wd.none{}})
    case Con{Fl.Frame{f, +vs}, rest}:
      Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(rest), Re.Val.tree(vs, True{})}}

def frame.is(fs: S.Frames()) -> {Re.Frames.tree(fs) == Gc.Tree.cell{Nt.Cell.frame{}, False{}, Frame.kids(fs)} : Gc.Tree}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

def went.word.of(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, +y: Gc.Tree, k: Kids(ds, False{}, Frame.kids(fs), y), g: Gw.Went.at(y, ss, m, Gc.At.word{w}, n, Gc.At.word{v})) -> {Gw.Steps.word(ss, w) == v : Nt.Wd}:
  (+ys, (+e, _)) = k
  L.fst({Gw.Steps.word(ss, w) == v : Nt.Wd}, Gw.Went.at(ys, ss, m, Gc.At.list{Sm.ptr.adr(w)}, n, Gc.At.list{Sm.ptr.adr(v)}), (%e : Gw.Went.at(_, ss, m, Gc.At.word{w}, n, Gc.At.word{v}); g))

# FACT: the word of a frame goes where the steps say
def went.word(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, +y: Gc.Tree, +r: A.Rep(ds, Re.Frames.tree(fs), y), g: Gw.Went.at(y, ss, m, Gc.At.word{w}, n, Gc.At.word{v})) -> {Gw.Steps.word(ss, w) == v : Nt.Wd}:
  went.word.of(ds, fs, ss, m, w, n, v, y, kids(ds, False{}, Frame.kids(fs), y, (%frame.is(fs) : A.Rep(ds, _, y); r)), g)

# what is below it
def Below(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd) -> Data:
  Went(ds, fs, ss, m, ks, N.Frame.next(m, w), n, N.Frame.next(n, v))

def seen.next(+m: Words(), +ks: Spots(), +x: Gc.Tree, +y: Gc.Tree, +more: Gc.Tree, +a: Nat, h: Seen(m, ks, Gc.Tree.con{x, Gc.Tree.con{y, more}}, Gc.At.list{a})) -> Seen(m, ks, y, Gc.At.word{Nt.Mem.get(m, 1n+a)}):
  (+new, (+old, (_, (g, _)))) = h
  (new, (old, g))

# the bottom has no frame in it
def leaves.no(-G: Type, +m: Words(), +a: Nat, x: Gc.Tree, +d: Bool, +ys: Gc.Tree, +more: Gc.Tree, h: Gc.Holds.leaves(Gc.Tree.con{x, Gc.Tree.con{Gc.Tree.cell{Nt.Cell.frame{}, d, ys}, more}}, m, a)) -> G:
  match x h:
    case Gc.Tree.leaf{_} Tuple{_, Tuple{_, e}}:
      match e:
    case Gc.Tree.nil{} e:
      match e:
    case Gc.Tree.con{_, _} e:
      match e:
    case Gc.Tree.cell{_, _, _} e:
      match e:

def below.leaves(+ds: Blks(), +rest: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, +x: Gc.Tree, +y: Gc.Tree, +more: Gc.Tree, +a: Nat, k: Kids(ds, False{}, Frame.kids(rest), y), h: Gc.Holds.leaves(Gc.Tree.con{x, Gc.Tree.con{y, more}}, m, a)) -> Below(ds, rest, ss, m, ks, w, n, v):
  (+ys, (+e, _)) = k
  leaves.no(Below(ds, rest, ss, m, ks, w, n, v), m, a, x, False{}, ys, more, (%e : Gc.Holds.leaves(Gc.Tree.con{x, Gc.Tree.con{_, more}}, m, a); h))

def below.seen(+ds: Blks(), +rest: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, +x: Gc.Tree, +y: Gc.Tree, +more: Gc.Tree, +r: A.Rep(ds, Re.Frames.tree(rest), y), +pw: Points(w), +pv: Points(v), +g: Gw.Went.at(y, ss, m, Gc.At.word{Nt.Mem.get(m, 1n+Sm.ptr.adr(w))}, n, Gc.At.word{Nt.Mem.get(n, 1n+Sm.ptr.adr(v))}),
  o: Gc.Alt(Seen(m, ks, Gc.Tree.con{x, Gc.Tree.con{y, more}}, Gc.At.list{Sm.ptr.adr(w)}), Gc.Holds.leaves(Gc.Tree.con{x, Gc.Tree.con{y, more}}, m, Sm.ptr.adr(w)))) -> Below(ds, rest, ss, m, ks, w, n, v):
  match o:
    case Inr{h}:
      below.leaves(ds, rest, ss, m, ks, w, n, v, x, y, more, Sm.ptr.adr(w), kids(ds, False{}, Frame.kids(rest), y, (%frame.is(rest) : A.Rep(ds, _, y); r)), h)
    case Inl{h}:
      (y, (r, ((%Equal.sym(Nt.Wd, N.Frame.next(m, w), Nt.Mem.get(m, 1n+Sm.ptr.adr(w)), next.is(m, w, pw)) : Seen(m, ks, y, Gc.At.word{_}); seen.next(m, ks, x, y, more, Sm.ptr.adr(w), h)),
        (%Equal.sym(Nt.Wd, N.Frame.next(m, w), Nt.Mem.get(m, 1n+Sm.ptr.adr(w)), next.is(m, w, pw)) : Gw.Went.at(y, ss, m, Gc.At.word{_}, n, Gc.At.word{N.Frame.next(n, v)});
         %Equal.sym(Nt.Wd, N.Frame.next(n, v), Nt.Mem.get(n, 1n+Sm.ptr.adr(v)), next.is(n, v, pv)) : Gw.Went.at(y, ss, m, Gc.At.word{Nt.Mem.get(m, 1n+Sm.ptr.adr(w))}, n, Gc.At.word{_}); g))))

def below.words(+ds: Blks(), +rest: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, +l: Gc.Tree, +cs: Gc.Tree, ys: Gc.Tree, r: A.Rep(ds, Gc.Tree.con{l, Gc.Tree.con{Re.Frames.tree(rest), cs}}, ys), +e: {Gw.Steps.word(ss, w) == v : Nt.Wd}, g: Gw.Went.at(ys, ss, m, Gc.At.list{Sm.ptr.adr(w)}, n, Gc.At.list{Sm.ptr.adr(v)}), o: Opened(m, ks, ys, w)) -> Below(ds, rest, ss, m, ks, w, n, v):
  match ys r g o:
    case Gc.Tree.con{+x, Gc.Tree.con{+y, +more}} Tuple{_, Tuple{+ry, _}} Tuple{_, Tuple{+gy, _}} Tuple{+pw, oo}:
      below.seen(ds, rest, ss, m, ks, w, n, v, x, y, more, ry, pw, (%e : Points(_); steps.points(ss, w, pw)), gy, oo)
    case Gc.Tree.con{_, Gc.Tree.nil{}} Tuple{_, z} _ _:
      match z:
    case Gc.Tree.con{_, Gc.Tree.leaf{_}} Tuple{_, z} _ _:
      match z:
    case Gc.Tree.con{_, Gc.Tree.cell{_, _, _}} Tuple{_, z} _ _:
      match z:
    case Gc.Tree.nil{} z _ _:
      match z:
    case Gc.Tree.leaf{_} z _ _:
      match z:
    case Gc.Tree.cell{_, _, _} z _ _:
      match z:

def below.of(+ds: Blks(), f: Fl.Frame, +rest: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, +y: Gc.Tree, k: Kids(ds, False{}, Frame.kids(Con{f, rest}), y), +s: Seen(m, ks, y, Gc.At.word{w}), +g: Gw.Went.at(y, ss, m, Gc.At.word{w}, n, Gc.At.word{v})) -> Below(ds, rest, ss, m, ks, w, n, v):
  match f k:
    case Fl.Frame{+f0, +vs} Tuple{+ys, Tuple{+e, +r}}:
      +g0 = {(%e : Gw.Went.at(_, ss, m, Gc.At.word{w}, n, Gc.At.word{v}); g) : Gc.And({Gw.Steps.word(ss, w) == v : Nt.Wd}, Gw.Went.at(ys, ss, m, Gc.At.list{Sm.ptr.adr(w)}, n, Gc.At.list{Sm.ptr.adr(v)}))}
      below.words(ds, rest, ss, m, ks, w, n, v, Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f0}}, Re.Val.tree(vs, True{}), ys, r, L.fst({Gw.Steps.word(ss, w) == v : Nt.Wd}, Gw.Went.at(ys, ss, m, Gc.At.list{Sm.ptr.adr(w)}, n, Gc.At.list{Sm.ptr.adr(v)}), g0),
        L.snd({Gw.Steps.word(ss, w) == v : Nt.Wd}, Gw.Went.at(ys, ss, m, Gc.At.list{Sm.ptr.adr(w)}, n, Gc.At.list{Sm.ptr.adr(v)}), g0), opened(m, ks, Nt.Cell.frame{}, False{}, ys, w, (%e : Seen(m, ks, _, Gc.At.word{w}); s)))

# LEMMA: the frame below a frame went with it
def below(+ds: Blks(), +f: Fl.Frame, +rest: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, h: Went(ds, Con{f, rest}, ss, m, ks, w, n, v)) -> Below(ds, rest, ss, m, ks, w, n, v):
  (+y, (r, (s, g))) = h
  below.of(ds, f, rest, ss, m, ks, w, n, v, y, kids(ds, False{}, Frame.kids(Con{f, rest}), y, (%frame.is(Con{f, rest}) : A.Rep(ds, _, y); r)), s, g)

def here(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, h: Went(ds, fs, ss, m, ks, w, n, v)) -> {Gw.Steps.word(ss, w) == v : Nt.Wd}:
  (+y, (r, (_, g))) = h
  went.word(ds, fs, ss, m, w, n, v, y, r, g)

# LEMMA: and each one further down
def down(i: Nat, fs: S.Frames(), +ds: Blks(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, le: Gc.Le(i, List.length(&2, Fl.Frame, fs)), h: Went(ds, fs, ss, m, ks, w, n, v)) -> {Gw.Steps.word(ss, N.Frame.down(i, m, w)) == N.Frame.down(i, n, v) : Nt.Wd}:
  match i fs le:
    case 0n +fs0 _:
      here(ds, fs0, ss, m, ks, w, n, v, h)
    case 1n+p Con{+f, +rest} l:
      down(p, rest, ds, ss, m, ks, N.Frame.next(m, w), n, N.Frame.next(n, v), l, below(ds, f, rest, ss, m, ks, w, n, v, h))
    case 1n+p Nil{} l:
      K.ff({Gw.Steps.word(ss, N.Frame.down(1n+p, m, w)) == N.Frame.down(1n+p, n, v) : Nt.Wd}, l)

# The frames of a call
# --------------------

# what is known of the roots of a collection, for one list of trees zs: ys stands for them, the words ws hold it, and they went to vs
def Row(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +zs: Gc.Tree, +ys: Gc.Tree, +ws: Words(), +n: Words(), +vs: Words()) -> Data:
  Gc.And(A.Rep(ds, zs, ys), Gc.And(Lc.Sees.all(ys, m, new, old, ks, ws), Lc.Went.all(ys, ss, m, ws, n, vs)))

# the first one, and the others
def Cut(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +z: Gc.Tree, +zs: Gc.Tree, +ws: Words(), +n: Words(), +vs: Words()) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Words(), ws1 => Hp.Ex(Nt.Wd, v => Hp.Ex(Words(), vs1 => Hp.Ex(Gc.Tree, y => Hp.Ex(Gc.Tree, ys => Gc.And(Gc.And({ws == Con{w, ws1} : Words()}, {vs == Con{v, vs1} : Words()}),
    Gc.And(Gc.And(A.Rep(ds, z, y), Gc.And(Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w}), Gw.Went.at(y, ss, m, Gc.At.word{w}, n, Gc.At.word{v}))), Row(ds, fs, ss, m, new, old, ks, zs, ys, ws1, n, vs1)))))))))

def cut(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +z: Gc.Tree, +zs: Gc.Tree, ys: Gc.Tree, ws: Words(), +n: Words(), vs: Words(), r: A.Rep(ds, Gc.Tree.con{z, zs}, ys), s: Lc.Sees.all(ys, m, new, old, ks, ws), g: Lc.Went.all(ys, ss, m, ws, n, vs)) -> Cut(ds, fs, ss, m, new, old, ks, z, zs, ws, n, vs):
  match ys ws vs r s g:
    case Gc.Tree.con{+y, +ys1} Con{+w, +ws1} Con{+v, +vs1} Tuple{r0, r1} Tuple{s0, s1} Tuple{g0, g1}:
      (w, (ws1, (v, (vs1, (y, (ys1, (({==}, {==}), ((r0, (s0, g0)), (r1, (s1, g1))))))))))
    case Gc.Tree.con{_, _} Nil{} _ _ e _:
      match e:
    case Gc.Tree.con{_, _} Con{_, _} Nil{} _ _ e:
      match e:
    case Gc.Tree.nil{} _ _ e _ _:
      match e:
    case Gc.Tree.leaf{_} _ _ e _ _:
      match e:
    case Gc.Tree.cell{_, _, _} _ _ e _ _:
      match e:

def cut.row(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +z: Gc.Tree, +zs: Gc.Tree, +ys: Gc.Tree, +ws: Words(), +n: Words(), +vs: Words(), h: Row(ds, fs, ss, m, new, old, ks, Gc.Tree.con{z, zs}, ys, ws, n, vs)) -> Cut(ds, fs, ss, m, new, old, ks, z, zs, ws, n, vs):
  (r, (s, g)) = h
  cut(ds, fs, ss, m, new, old, ks, z, zs, ys, ws, n, vs, r, s, g)

def nil.words(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), ys: Gc.Tree, ws: Words(), +n: Words(), vs: Words(), r: A.Rep(ds, Gc.Tree.nil{}, ys), s: Lc.Sees.all(ys, m, new, old, ks, ws), g: Lc.Went.all(ys, ss, m, ws, n, vs)) -> Gc.And({ws == Nil{} : Words()}, {vs == Nil{} : Words()}):
  match ys ws vs r s g:
    case Gc.Tree.nil{} Nil{} Nil{} _ _ _:
      ({==}, {==})
    case Gc.Tree.nil{} Con{_, _} _ _ e _:
      match e:
    case Gc.Tree.nil{} Nil{} Con{_, _} _ _ e:
      match e:
    case Gc.Tree.con{_, _} _ _ e _ _:
      match e:
    case Gc.Tree.leaf{_} _ _ e _ _:
      match e:
    case Gc.Tree.cell{_, _, _} _ _ e _ _:
      match e:

def nil.row(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ys: Gc.Tree, +ws: Words(), +n: Words(), +vs: Words(), h: Row(ds, fs, ss, m, new, old, ks, Gc.Tree.nil{}, ys, ws, n, vs)) -> Gc.And({ws == Nil{} : Words()}, {vs == Nil{} : Words()}):
  (r, (s, g)) = h
  nil.words(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, r, s, g)

# the frames are the last one of the words
def went.move(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, +w1: Nt.Wd, +v1: Nt.Wd, +e: {w == w1 : Nt.Wd}, +f: {v == v1 : Nt.Wd}, h: Went(ds, fs, ss, m, ks, w, n, v)) -> Went(ds, fs, ss, m, ks, w1, n, v1):
  %e : Went(ds, fs, ss, m, ks, _, n, v1)
  %f : Went(ds, fs, ss, m, ks, w, n, _)
  h

def last.eq(+ws: Words(), +w: Nt.Wd, +ws1: Words(), +w0: Nt.Wd, +e: {ws == Con{w, ws1} : Words()}, +z: {ws1 == Nil{} : Words()}) -> {w == N.Words.last(ws, w0) : Nt.Wd}:
  %Equal.sym(Words(), ws, Con{w, ws1}, e) : {w == N.Words.last(_, w0) : Nt.Wd}
  %Equal.sym(Words(), ws1, Nil{}, z) : {w == N.Words.last(_, w) : Nt.Wd}
  {==}

def last.end(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), +w0: Nt.Wd, +v0: Nt.Wd, +w: Nt.Wd, +ws1: Words(), +v: Nt.Wd, +vs1: Words(), +e: {ws == Con{w, ws1} : Words()}, +f: {vs == Con{v, vs1} : Words()}, h: Went(ds, fs, ss, m, ks, w, n, v), z: Gc.And({ws1 == Nil{} : Words()}, {vs1 == Nil{} : Words()})) -> Went(ds, fs, ss, m, ks, N.Words.last(ws, w0), n, N.Words.last(vs, v0)):
  (z1, z2) = z
  went.move(ds, fs, ss, m, ks, w, n, v, N.Words.last(ws, w0), N.Words.last(vs, v0), last.eq(ws, w, ws1, w0, e, z1), last.eq(vs, v, vs1, v0, f, z2), h)

def last.one(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), +w0: Nt.Wd, +v0: Nt.Wd, h: Cut(ds, fs, ss, m, new, old, ks, Re.Frames.tree(fs), Gc.Tree.nil{}, ws, n, vs)) -> Went(ds, fs, ss, m, ks, N.Words.last(ws, w0), n, N.Words.last(vs, v0)):
  match h:
    case Tuple{+w, Tuple{+ws1, Tuple{+v, Tuple{+vs1, Tuple{+y, Tuple{+ys, Tuple{Tuple{+e, +f}, Tuple{Tuple{+r, Tuple{+sy, +gy}}, +more}}}}}}}}:
      last.end(ds, fs, ss, m, new, old, ks, ws, n, vs, w0, v0, w, ws1, v, vs1, e, f, (y, (r, ((new, (old, sy)), gy))), nil.row(ds, fs, ss, m, new, old, ks, ys, ws1, n, vs1, more))

def last.next(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +rest: Gc.Tree, +x: Gc.Tree, +ws: Words(), +n: Words(), +vs: Words(), +w0: Nt.Wd, +v0: Nt.Wd, h: Cut(ds, fs, ss, m, new, old, ks, x, rest, ws, n, vs), ih: @+ys: Gc.Tree -> @+ws1: Words() -> @+vs1: Words() -> @+w: Nt.Wd -> @+v: Nt.Wd -> Row(ds, fs, ss, m, new, old, ks, rest, ys, ws1, n, vs1) -> Went(ds, fs, ss, m, ks, N.Words.last(ws1, w), n, N.Words.last(vs1, v))) -> Went(ds, fs, ss, m, ks, N.Words.last(ws, w0), n, N.Words.last(vs, v0)):
  match h:
    case Tuple{+w, Tuple{+ws1, Tuple{+v, Tuple{+vs1, Tuple{+y, Tuple{+ys, Tuple{Tuple{+e, +f}, Tuple{Tuple{+r, Tuple{+sy, +gy}}, +more}}}}}}}}:
      %Equal.sym(Words(), ws, Con{w, ws1}, e) : Went(ds, fs, ss, m, ks, N.Words.last(_, w0), n, N.Words.last(vs, v0))
      %Equal.sym(Words(), vs, Con{v, vs1}, f) : Went(ds, fs, ss, m, ks, N.Words.last(ws1, w), n, N.Words.last(_, v0))
      ih(ys)(ws1)(vs1)(w)(v)(more)

def last(xs: Gc.Tree, +ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +ys: Gc.Tree, +ws: Words(), +vs: Words(), +w0: Nt.Wd, +v0: Nt.Wd, h: Row(ds, fs, ss, m, new, old, ks, Re.Trees.append(xs, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}), ys, ws, n, vs)) -> Went(ds, fs, ss, m, ks, N.Words.last(ws, w0), n, N.Words.last(vs, v0)):
  match xs h:
    case Gc.Tree.con{+x, +rest} g:
      last.next(ds, fs, ss, m, new, old, ks, Re.Trees.append(rest, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}), x, ws, n, vs, w0, v0, cut.row(ds, fs, ss, m, new, old, ks, x, Re.Trees.append(rest, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}), ys, ws, n, vs, g),
        +y1 => +ws1 => +vs1 => +w => +v => k => last(rest, ds, fs, ss, m, new, old, ks, n, y1, ws1, vs1, w, v, k))
    case Gc.Tree.nil{} g:
      last.one(ds, fs, ss, m, new, old, ks, ws, n, vs, w0, v0, cut.row(ds, fs, ss, m, new, old, ks, Re.Frames.tree(fs), Gc.Tree.nil{}, ys, ws, n, vs, g))
    case Gc.Tree.leaf{_} g:
      last.one(ds, fs, ss, m, new, old, ks, ws, n, vs, w0, v0, cut.row(ds, fs, ss, m, new, old, ks, Re.Frames.tree(fs), Gc.Tree.nil{}, ys, ws, n, vs, g))
    case Gc.Tree.cell{_, _, _} g:
      last.one(ds, fs, ss, m, new, old, ks, ws, n, vs, w0, v0, cut.row(ds, fs, ss, m, new, old, ks, Re.Frames.tree(fs), Gc.Tree.nil{}, ys, ws, n, vs, g))

# or the last but one
def near.eq(+ws: Words(), +a: Nt.Wd, +ws1: Words(), +b: Nt.Wd, +ws2: Words(), +w: Nt.Wd, +ws3: Words(), +c: Nt.Wd, +ws4: Words(), +w0: Nt.Wd, +e1: {ws == Con{a, ws1} : Words()}, +e2: {ws1 == Con{b, ws2} : Words()}, +e3: {ws2 == Con{w, ws3} : Words()}, +e4: {ws3 == Con{c, ws4} : Words()}, +e5: {ws4 == Nil{} : Words()}) -> {w == N.Words.near(ws, w0) : Nt.Wd}:
  %Equal.sym(Words(), ws, Con{a, ws1}, e1) : {w == N.Words.near(_, w0) : Nt.Wd}
  %Equal.sym(Words(), ws1, Con{b, ws2}, e2) : {w == N.Words.near(Con{a, _}, w0) : Nt.Wd}
  %Equal.sym(Words(), ws2, Con{w, ws3}, e3) : {w == N.Words.near(Con{a, Con{b, _}}, w0) : Nt.Wd}
  %Equal.sym(Words(), ws3, Con{c, ws4}, e4) : {w == N.Words.near(Con{a, Con{b, Con{w, _}}}, w0) : Nt.Wd}
  %Equal.sym(Words(), ws4, Nil{}, e5) : {w == N.Words.near(Con{a, Con{b, Con{w, Con{c, _}}}}, w0) : Nt.Wd}
  {==}

def near.e(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), +w0: Nt.Wd, +v0: Nt.Wd, +a: Nt.Wd, +ws1: Words(), +b: Nt.Wd, +ws2: Words(), +w: Nt.Wd, +ws3: Words(), +c: Nt.Wd, +ws4: Words(), +a2: Nt.Wd, +vs1: Words(), +b2: Nt.Wd, +vs2: Words(), +v: Nt.Wd, +vs3: Words(), +c2: Nt.Wd, +vs4: Words(),
  +e1: {ws == Con{a, ws1} : Words()}, +e2: {ws1 == Con{b, ws2} : Words()}, +e3: {ws2 == Con{w, ws3} : Words()}, +e4: {ws3 == Con{c, ws4} : Words()}, +f1: {vs == Con{a2, vs1} : Words()}, +f2: {vs1 == Con{b2, vs2} : Words()}, +f3: {vs2 == Con{v, vs3} : Words()}, +f4: {vs3 == Con{c2, vs4} : Words()},
  h: Went(ds, fs, ss, m, ks, w, n, v), z: Gc.And({ws4 == Nil{} : Words()}, {vs4 == Nil{} : Words()})) -> Went(ds, fs, ss, m, ks, N.Words.near(ws, w0), n, N.Words.near(vs, v0)):
  (z1, z2) = z
  went.move(ds, fs, ss, m, ks, w, n, v, N.Words.near(ws, w0), N.Words.near(vs, v0), near.eq(ws, a, ws1, b, ws2, w, ws3, c, ws4, w0, e1, e2, e3, e4, z1), near.eq(vs, a2, vs1, b2, vs2, v, vs3, c2, vs4, v0, f1, f2, f3, f4, z2), h)

def near.d(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), +w0: Nt.Wd, +v0: Nt.Wd, +x2: Gc.Tree, +x4: Gc.Tree, +a1: Nt.Wd, +ws1: Words(), +b1: Nt.Wd, +vs1: Words(), +e1: {ws == Con{a1, ws1} : Words()}, +f1: {vs == Con{b1, vs1} : Words()}, +a2: Nt.Wd, +ws2: Words(), +b2: Nt.Wd, +vs2: Words(), +e2: {ws1 == Con{a2, ws2} : Words()}, +f2: {vs1 == Con{b2, vs2} : Words()}, +a3: Nt.Wd, +ws3: Words(), +b3: Nt.Wd, +vs3: Words(), +e3: {ws2 == Con{a3, ws3} : Words()}, +f3: {vs2 == Con{b3, vs3} : Words()}, +went: Went(ds, fs, ss, m, ks, a3, n, b3), h: Cut(ds, fs, ss, m, new, old, ks, x4, Gc.Tree.nil{}, ws3, n, vs3)) -> Went(ds, fs, ss, m, ks, N.Words.near(ws, w0), n, N.Words.near(vs, v0)):
  match h:
    case Tuple{+a4, Tuple{+ws4, Tuple{+b4, Tuple{+vs4, Tuple{+y, Tuple{+ys, Tuple{Tuple{+e4, +f4}, Tuple{Tuple{+r, Tuple{+sy, +gy}}, +more}}}}}}}}:
      near.e(ds, fs, ss, m, new, old, ks, ws, n, vs, w0, v0, a1, ws1, a2, ws2, a3, ws3, a4, ws4, b1, vs1, b2, vs2, b3, vs3, b4, vs4, e1, e2, e3, e4, f1, f2, f3, f4, went, nil.row(ds, fs, ss, m, new, old, ks, ys, ws4, n, vs4, more))

def near.c(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), +w0: Nt.Wd, +v0: Nt.Wd, +x2: Gc.Tree, +x4: Gc.Tree, +a1: Nt.Wd, +ws1: Words(), +b1: Nt.Wd, +vs1: Words(), +e1: {ws == Con{a1, ws1} : Words()}, +f1: {vs == Con{b1, vs1} : Words()}, +a2: Nt.Wd, +ws2: Words(), +b2: Nt.Wd, +vs2: Words(), +e2: {ws1 == Con{a2, ws2} : Words()}, +f2: {vs1 == Con{b2, vs2} : Words()}, h: Cut(ds, fs, ss, m, new, old, ks, Re.Frames.tree(fs), Gc.Tree.con{x4, Gc.Tree.nil{}}, ws2, n, vs2)) -> Went(ds, fs, ss, m, ks, N.Words.near(ws, w0), n, N.Words.near(vs, v0)):
  match h:
    case Tuple{+a3, Tuple{+ws3, Tuple{+b3, Tuple{+vs3, Tuple{+y, Tuple{+ys, Tuple{Tuple{+e3, +f3}, Tuple{Tuple{+r, Tuple{+sy, +gy}}, +more}}}}}}}}:
      near.d(ds, fs, ss, m, new, old, ks, ws, n, vs, w0, v0, x2, x4, a1, ws1, b1, vs1, e1, f1, a2, ws2, b2, vs2, e2, f2, a3, ws3, b3, vs3, e3, f3, (y, (r, ((new, (old, sy)), gy))), cut.row(ds, fs, ss, m, new, old, ks, x4, Gc.Tree.nil{}, ys, ws3, n, vs3, more))

def near.b(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), +w0: Nt.Wd, +v0: Nt.Wd, +x2: Gc.Tree, +x4: Gc.Tree, +a1: Nt.Wd, +ws1: Words(), +b1: Nt.Wd, +vs1: Words(), +e1: {ws == Con{a1, ws1} : Words()}, +f1: {vs == Con{b1, vs1} : Words()}, h: Cut(ds, fs, ss, m, new, old, ks, x2, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{x4, Gc.Tree.nil{}}}, ws1, n, vs1)) -> Went(ds, fs, ss, m, ks, N.Words.near(ws, w0), n, N.Words.near(vs, v0)):
  match h:
    case Tuple{+a2, Tuple{+ws2, Tuple{+b2, Tuple{+vs2, Tuple{+y, Tuple{+ys, Tuple{Tuple{+e2, +f2}, Tuple{Tuple{+r, Tuple{+sy, +gy}}, +more}}}}}}}}:
      near.c(ds, fs, ss, m, new, old, ks, ws, n, vs, w0, v0, x2, x4, a1, ws1, b1, vs1, e1, f1, a2, ws2, b2, vs2, e2, f2, cut.row(ds, fs, ss, m, new, old, ks, Re.Frames.tree(fs), Gc.Tree.con{x4, Gc.Tree.nil{}}, ys, ws2, n, vs2, more))

def near(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), +w0: Nt.Wd, +v0: Nt.Wd, +x2: Gc.Tree, +x4: Gc.Tree, +x1: Gc.Tree, h: Cut(ds, fs, ss, m, new, old, ks, x1, Gc.Tree.con{x2, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{x4, Gc.Tree.nil{}}}}, ws, n, vs)) -> Went(ds, fs, ss, m, ks, N.Words.near(ws, w0), n, N.Words.near(vs, v0)):
  match h:
    case Tuple{+a1, Tuple{+ws1, Tuple{+b1, Tuple{+vs1, Tuple{+y, Tuple{+ys, Tuple{Tuple{+e1, +f1}, Tuple{Tuple{+r, Tuple{+sy, +gy}}, +more}}}}}}}}:
      near.b(ds, fs, ss, m, new, old, ks, ws, n, vs, w0, v0, x2, x4, a1, ws1, b1, vs1, e1, f1, cut.row(ds, fs, ss, m, new, old, ks, x2, Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{x4, Gc.Tree.nil{}}}, ys, ws1, n, vs1, more))

# The word of a call
# ------------------

# the word w goes to v, and what is below it too; or there is none
def Moved(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd) -> Data:
  Gc.Alt(Went(ds, fs, ss, m, ks, w, n, v), Gc.And({w == Nt.Wd.none{} : Nt.Wd}, {v == Nt.Wd.none{} : Nt.Wd}))

def none.last(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), h: Gc.And({ws == Nil{} : Words()}, {vs == Nil{} : Words()})) -> Moved(ds, fs, ss, m, ks, N.Words.last(ws, Nt.Wd.none{}), n, N.Words.last(vs, Nt.Wd.none{})):
  (e, f) = h
  %Equal.sym(Words(), ws, Nil{}, e) : Moved(ds, fs, ss, m, ks, N.Words.last(_, Nt.Wd.none{}), n, N.Words.last(vs, Nt.Wd.none{}))
  %Equal.sym(Words(), vs, Nil{}, f) : Moved(ds, fs, ss, m, ks, Nt.Wd.none{}, n, N.Words.last(_, Nt.Wd.none{}))
  Inr{({==}, {==})}

def none.near(+ds: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), h: Gc.And({ws == Nil{} : Words()}, {vs == Nil{} : Words()})) -> Moved(ds, fs, ss, m, ks, N.Words.near(ws, Nt.Wd.none{}), n, N.Words.near(vs, Nt.Wd.none{})):
  (e, f) = h
  %Equal.sym(Words(), ws, Nil{}, e) : Moved(ds, fs, ss, m, ks, N.Words.near(_, Nt.Wd.none{}), n, N.Words.near(vs, Nt.Wd.none{}))
  %Equal.sym(Words(), vs, Nil{}, f) : Moved(ds, fs, ss, m, ks, Nt.Wd.none{}, n, N.Words.near(_, Nt.Wd.none{}))
  Inr{({==}, {==})}

def call.block(+f: Nt.Fn, w: Fl.Way, x: Fl.Val, +fs: S.Frames(), +ds: Blks(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), +ys: Gc.Tree, h: Row(ds, S.Call.frames(Ss.Call.block{f, w, x, fs}), ss, m, new, old, ks, Ss.Call.trees(Ss.Call.block{f, w, x, fs}), ys, ws, n, vs)) -> Moved(ds, S.Call.frames(Ss.Call.block{f, w, x, fs}), ss, m, ks, N.Call.word(Ss.Call.block{f, w, x, fs}, ws), n, N.Call.word(Ss.Call.block{f, w, x, fs}, vs)):
  match w x h:
    case Fl.Way.run{} +x0 g:
      Inl{last(Re.Val.tree(x0, True{}), ds, fs, ss, m, new, old, ks, n, ys, ws, vs, Nt.Wd.none{}, Nt.Wd.none{}, g)}
    case Fl.Way.exp{} +x0 g:
      Inl{last(Gc.Tree.con{Re.Tree.of(Fl.Val.exp{f, x0}), Gc.Tree.nil{}}, ds, fs, ss, m, new, old, ks, n, ys, ws, vs, Nt.Wd.none{}, Nt.Wd.none{}, g)}
    case Fl.Way.fun{False{}} Fl.Val.con{+x0, +cs} g:
      Inl{last(Gc.Tree.con{Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(x0), Gc.Tree.nil{}}}, ds, fs, ss, m, new, old, ks, n, ys, ws, vs, Nt.Wd.none{}, Nt.Wd.none{}, g)}
    case Fl.Way.fun{True{}} Fl.Val.con{+x0, +cs} g:
      Inl{near(ds, fs, ss, m, new, old, ks, ws, n, vs, Nt.Wd.none{}, Nt.Wd.none{}, Re.Tree.of(x0), Gc.Tree.leaf{Nt.Wd.nil{}}, Re.Tree.of(Fl.Val.fun{f, cs}), cut.row(ds, fs, ss, m, new, old, ks, Re.Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Re.Tree.of(x0), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.nil{}}, Gc.Tree.nil{}}}}, ys, ws, n, vs, g))}
    case Fl.Way.frame{} Fl.Val.con{+x0, +hs} g:
      Inl{last(Gc.Tree.con{Re.Tree.of(x0), Gc.Tree.nil{}}, ds, Con{Fl.Frame{f, hs}, fs}, ss, m, new, old, ks, n, ys, ws, vs, Nt.Wd.none{}, Nt.Wd.none{}, g)}
    case Fl.Way.fun{False{}} Fl.Val.lab{+x0} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.lab{+x0} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.lab{+x0} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.rfl{} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.rfl{} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.rfl{} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.opq{} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.opq{} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.opq{} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.tup{+x0, +x1, +x2} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.tup{+x0, +x1, +x2} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.tup{+x0, +x1, +x2} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.ctor{+x0, +x1} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.ctor{+x0, +x1} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.ctor{+x0, +x1} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.nat{+x0} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.nat{+x0} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.nat{+x0} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.u32{+x0} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.u32{+x0} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.u32{+x0} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.word{+x0, +x1} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.word{+x0, +x1} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.word{+x0, +x1} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.odd{+x0} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.odd{+x0} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.odd{+x0} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.fun{+x0, +x1} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.fun{+x0, +x1} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.fun{+x0, +x1} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.exp{+x0, +x1} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.exp{+x0, +x1} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.exp{+x0, +x1} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{False{}} Fl.Val.nil{} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.fun{True{}} Fl.Val.nil{} g:
      none.near(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))
    case Fl.Way.frame{} Fl.Val.nil{} g:
      none.last(ds, fs, ss, m, ks, ws, n, vs, nil.row(ds, fs, ss, m, new, old, ks, ys, ws, n, vs, g))

# LEMMA: the word of the call
def call(c: Ss.Call, +ds: Blks(), +ss: Gw.Steps(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +n: Words(), +vs: Words(), +ys: Gc.Tree, h: Row(ds, S.Call.frames(c), ss, m, new, old, ks, Ss.Call.trees(c), ys, ws, n, vs)) -> Moved(ds, S.Call.frames(c), ss, m, ks, N.Call.word(c, ws), n, N.Call.word(c, vs)):
  match c h:
    case Ss.Call.done{+v} g:
      Inl{last(Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}, ds, Nil{}, ss, m, new, old, ks, n, ys, ws, vs, Nt.Wd.none{}, Nt.Wd.none{}, g)}
    case Ss.Call.block{+f, +w, +x, +fs} g:
      call.block(f, w, x, fs, ds, ss, m, new, old, ks, ws, n, vs, ys, g)
    case Ss.Call.eval{+v, +fs} g:
      Inl{last(Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}, ds, fs, ss, m, new, old, ks, n, ys, ws, vs, Nt.Wd.none{}, Nt.Wd.none{}, g)}
    case Ss.Call.apply{_, +f, +p, +fs} g:
      Inl{last(Gc.Tree.con{Re.Tree.of(f), Gc.Tree.con{Re.Tree.of(p), Gc.Tree.nil{}}}, ds, fs, ss, m, new, old, ks, n, ys, ws, vs, Nt.Wd.none{}, Nt.Wd.none{}, g)}
    case Ss.Call.call{_, +q, +f, +x, +fs} g:
      Inl{last(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.lab{q}}, Gc.Tree.con{Re.Tree.of(f), Gc.Tree.con{Re.Tree.of(x), Gc.Tree.nil{}}}}, ds, fs, ss, m, new, old, ks, n, ys, ws, vs, Nt.Wd.none{}, Nt.Wd.none{}, g)}

# LEMMA: the word i frames below that of the call goes where the steps say
def moved.down(+i: Nat, +fs: S.Frames(), +ds: Blks(), +ss: Gw.Steps(), +m: Words(), +ks: Spots(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, +le: Gc.Le(i, List.length(&2, Fl.Frame, fs)), h: Moved(ds, fs, ss, m, ks, w, n, v)) -> {Gw.Steps.word(ss, N.Frame.down(i, m, w)) == N.Frame.down(i, n, v) : Nt.Wd}:
  match h:
    case Inl{g}:
      down(i, fs, ds, ss, m, ks, w, n, v, le, g)
    case Inr{Tuple{+e, +f}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.none{}, e) : {Gw.Steps.word(ss, N.Frame.down(i, m, _)) == N.Frame.down(i, n, v) : Nt.Wd}
      %Equal.sym(Nt.Wd, v, Nt.Wd.none{}, f) : {Gw.Steps.word(ss, N.Frame.down(i, m, Nt.Wd.none{})) == N.Frame.down(i, n, _) : Nt.Wd}
      %Equal.sym(Nt.Wd, N.Frame.down(i, m, Nt.Wd.none{}), Nt.Wd.none{}, down.none(i, m)) : {Gw.Steps.word(ss, _) == N.Frame.down(i, n, Nt.Wd.none{}) : Nt.Wd}
      %Equal.sym(Nt.Wd, N.Frame.down(i, n, Nt.Wd.none{}), Nt.Wd.none{}, down.none(i, n)) : {Gw.Steps.word(ss, Nt.Wd.none{}) == _ : Nt.Wd}
      steps.none(ss)
