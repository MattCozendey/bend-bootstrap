# The word of the frames that wait, in the code of a block
# ========================================================
#
# At each point of a block one word points to the frames that wait: the last frame that the code made, or the one that the call had. Topped: this word, and how many frames there are. Track: from the word of the next call down there are the
# frames that the run made, at the addresses as from the first one on, and then the word that was there before. The lemmas of ./noted carry both; news makes the text of ./lanes_last.bend of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ../../../../Compiler/Runtime/proofs/lane_marked.bend as Mk
import ../../../../Compiler/Runtime/proofs/lane_marked_own.bend as Mw
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_last.bend as La
import ./lane_frames.bend as Fr
import ./lane_cells.bend as Ce

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Fms() -> Data:
  List<&2, Fl.Frame>

def Len(fs: Fms()) -> Nat:
  List.length(&2, Fl.Frame, fs)

# the word of the frames that wait, and their number
type Top is Data:
  Top{w: Nt.Wd, n: Nat}

def Top.word(t: Top) -> Nt.Wd:
  match t:
    case Top{w, _}:
      w

def Top.len(t: Top) -> Nat:
  match t:
    case Top{_, n}:
      n

def Here.mem(h: Ss.Here) -> Words():
  match h:
    case Ss.Here{m, _, _, _, _}:
      m

def Is.lane(o: Ow.Own) -> Data:
  match o:
    case Ow.Own.all{}:
      Empty
    case Ow.Own.lane{_, _, _, _, _, _, _, _, _, _}:
      Unit

# the word is a local, or the next frame of the one in a local
def Local(+k: Nt.Exp, +ls: Words(), +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, i => Gc.And({k == Nt.Exp.loc{i} : Nt.Exp}, {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}))

def Under(+o: Ow.Own, +k: Nt.Exp, +ls: Words(), +h: Ss.Here, +fs: Fms(), +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Nt.Wd, v => Hp.Ex(Fl.Frame, f => Gc.And({k == Nt.Exp.load{Nt.Exp.loc{i}, 1n} : Nt.Exp}, Gc.And({Nt.Wds.get(ls, i) == Some{v} : Maybe<&2, Nt.Wd>},
    Gc.And(SsQ.Here.holds(o, h, Re.Frames.tree(Con{f, fs}), v), {N.Frame.next(Here.mem(h), v) == w : Nt.Wd}))))))

def Exp.at(+o: Ow.Own, +k: Nt.Exp, +ls: Words(), +h: Ss.Here, +fs: Fms(), +w: Nt.Wd) -> Data:
  Gc.Alt(Local(k, ls, w), Under(o, k, ls, h, fs, w))

def Topped(+o: Ow.Own, +t: Top, +k: Nt.Exp, +ls: Words(), +h: Ss.Here, +fs: Fms()) -> Data:
  Gc.And(Is.lane(o), Gc.And(Exp.at(o, k, ls, h, fs, Top.word(t)), {Len(fs) == Top.len(t) : Nat}))

# A frame stays
# -------------

def one.of(+k: Gc.Tree, +m: Words(), +ks: Spots(), +n: Words(), +w: Nt.Wd, b: Fr.Below(k, m, ks, n, w)) -> {N.Frame.next(n, w) == N.Frame.next(m, w) : Nt.Wd}:
  (_, (_, (_, (_, (_, (_, (_, e))))))) = b
  e

def one.stays(y: Gc.Tree, +p: Nat, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +w: Nt.Wd, c: Fr.Chain(1n+p, y), s: Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w})) ->
  {N.Frame.next(n, w) == N.Frame.next(m, w) : Nt.Wd}:
  match y c s:
    case Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} Tuple{_, Tuple{_, Tuple{+fk, _}}} s0:
      one.of(k, m, ks, n, w, Fr.below(t, d, p, a, k, rest, m, new, old, ks, n, new2, old2, keeps, ss, w, s0, fk))
    case Gc.Tree.nil{} e _:
      match e:
    case Gc.Tree.leaf{_} e _:
      match e:
    case Gc.Tree.con{_, _} e _:
      match e:
    case Gc.Tree.cell{_, _, Gc.Tree.nil{}} e _:
      match e:
    case Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} e _:
      match e:
    case Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} e _:
      match e:
    case Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} e _:
      match e:
    case Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} e _:
      match e:
    case Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} e _:
      match e:

def chained.stays(+p: Nat, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +w: Nt.Wd, h: Ce.Chained(1n+p, m, new, old, ks, w)) -> {N.Frame.next(n, w) == N.Frame.next(m, w) : Nt.Wd}:
  (+y, (c, s)) = h
  one.stays(y, p, m, new, old, ks, n, new2, old2, keeps, ss, w, c, s)

# LEMMA
def next.stays(o: Ow.Own, il: Is.lane(o), +a: Nat, h: Ss.Here, i: Ss.Here, after: SsQ.Here.after(o, a, h, i), +f: Fl.Frame, +fs: Fms(), +w: Nt.Wd, holds: SsQ.Here.holds(o, h, Re.Frames.tree(Con{f, fs}), w)) -> {N.Frame.next(Here.mem(i), w) == N.Frame.next(Here.mem(h), w) : Nt.Wd}:
  match o il h i after:
    case Ow.Own.all{} e +h0 +i0 _:
      Empty.absurd({N.Frame.next(Here.mem(i0), w) == N.Frame.next(Here.mem(h0), w) : Nt.Wd}, e)
    case Ow.Own.lane{+q, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} _ Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +r2, +g2, +new2, +old2} Tuple{Tuple{Tuple{+keeps, Tuple{Tuple{+ss, _}, _}}, _}, _}:
      chained.stays(Len(fs), m, new, old, ks, n, new2, old2, keeps, ss, w, Ce.chained(Con{f, fs}, m, new, old, ks, w, Mw.plain(Re.Frames.tree(Con{f, fs}), m, new, old, ks, dp, wb, w, holds)))

# The word at the next point
# --------------------------

def exp.local(+o: Ow.Own, +il: Is.lane(o), +k: Nt.Exp, +ls: Words(), +h: Ss.Here, +fs: Fms(), +w: Nt.Wd, +a: Nat, +i: Ss.Here, +after: SsQ.Here.after(o, a, h, i), +x: Nt.Wd, e: Exp.at(o, k, ls, h, fs, w)) -> Exp.at(o, k, Nt.Wds.snoc(ls, x), i, fs, w):
  match e:
    case Inl{Tuple{+l, Tuple{q, g}}}:
      Inl{(l, (q, Se.get.snoc(ls, l, x, w, g)))}
    case Inr{Tuple{+l, Tuple{+v, Tuple{+f, Tuple{q, Tuple{g, Tuple{+c, n}}}}}}}:
      Inr{(l, (v, (f, (q, (Se.get.snoc(ls, l, x, v, g), (ShQ.keep(o, a, h, i, after, Re.Frames.tree(Con{f, fs}), v, c), Equal.trans(Nt.Wd, N.Frame.next(Here.mem(i), v), N.Frame.next(Here.mem(h), v), w, next.stays(o, il, a, h, i, after, f, fs, v, c), n)))))))}

def topped.local(+o: Ow.Own, +t: Top, +k: Nt.Exp, +ls: Words(), +h: Ss.Here, +fs: Fms(), +a: Nat, +i: Ss.Here, +after: SsQ.Here.after(o, a, h, i), +x: Nt.Wd, p: Topped(o, t, k, ls, h, fs)) -> Topped(o, t, k, Nt.Wds.snoc(ls, x), i, fs):
  (+il, (e, l)) = p
  (il, (exp.local(o, il, k, ls, h, fs, Top.word(t), a, i, after, x, e), l))

# its value
# ---------

def adr.get(ok: Bool, +m: Words(), +a: Nat, +w: Nt.Wd, e: {Nt.Mem.load.if(ok, m, a) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Mem.get(m, a) == w : Nt.Wd}:
  match ok:
    case True{}:
      K.some.inj(Nt.Wd, Nt.Mem.get(m, a), w, e)
    case False{}:
      K.none.some(Nt.Wd, {Nt.Mem.get(m, a) == w : Nt.Wd}, w, e)

def load.ptr(+m: Words(), +pages: Nat, +v: Nt.Wd, +t: Nt.Cell, +d: Bool, +w: Nt.Wd, e: {Nt.Mem.load(m, pages, v, 1n) == Some{w} : Maybe<&2, Nt.Wd>}, p: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {v == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> {N.Frame.next(m, v) == w : Nt.Wd}:
  (+a, (+u, +q)) = p
  %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, d, a, u}, q) : {N.Frame.next(m, _) == w : Nt.Wd}
  adr.get(Nt.Mem.has(1n+a, pages), m, 1n+a, w, (%q : {Nt.Mem.load(m, pages, _, 1n) == Some{w} : Maybe<&2, Nt.Wd>}; e))

def exp.value(+o: Ow.Own, +k: Nt.Exp, +ls: Words(), h: Ss.Here, +fs: Fms(), +w: Nt.Wd, +v: Nt.Wd, e: Exp.at(o, k, ls, h, fs, w), +g: {Nt.State.exp(SsQ.Here.state(o, h), k, ls) == Some{v} : Maybe<&2, Nt.Wd>}) -> {v == w : Nt.Wd}:
  match h e:
    case Ss.Here{+m, +r, +j, +new, +old} Inl{Tuple{+l, Tuple{+p, q}}}:
      K.some.inj(Nt.Wd, v, w, Equal.trans(Maybe<&2, Nt.Wd>, Some{v}, Nt.Wds.get(ls, l), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, l), Some{v}, (%p : {Nt.State.exp(Ow.state(o, m, r, j), _, ls) == Some{v} : Maybe<&2, Nt.Wd>}; g)), q))
    case Ss.Here{+m, +r, +j, +new, +old} Inr{Tuple{+l, Tuple{+u, Tuple{Fl.Frame{+f, +vs}, Tuple{+p, Tuple{+q, Tuple{+c, n}}}}}}}:
      Equal.trans(Nt.Wd, v, N.Frame.next(m, u), w, Equal.sym(Nt.Wd, N.Frame.next(m, u), v, load.ptr(m, Hp.Eng.pages(j), u, Nt.Cell.frame{}, False{}, v, (%q : {Nt.Exp.load.run(m, Hp.Eng.pages(j), _, 1n) == Some{v} : Maybe<&2, Nt.Wd>}; (%p : {Nt.State.exp(Ow.state(o, m, r, j), _, ls) == Some{v} : Maybe<&2, Nt.Wd>}; g)),
        Ow.pointer(o, Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}}, m, new, old, u, Ow.solid(o, Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}}, m, new, old, u, {==}, c)))), n)

def topped.value(+o: Ow.Own, +t: Top, +k: Nt.Exp, +ls: Words(), +h: Ss.Here, +fs: Fms(), +v: Nt.Wd, p: Topped(o, t, k, ls, h, fs), +g: {Nt.State.exp(SsQ.Here.state(o, h), k, ls) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Top{v, Len(fs)} == t : Top}:
  match t p:
    case Top{+w, +n} Tuple{_, Tuple{e, l}}:
      %l : {Top{v, Len(fs)} == Top{w, _} : Top}
      Equal.cong(Nt.Wd, Top, u => Top{u, Len(fs)}, v, w, exp.value(o, k, ls, h, fs, w, v, e, g))

# A new frame
# -----------

def Made.next(r: Nt.Made) -> Nt.Wd:
  match r:
    case Nt.Made{w, Nt.State{m, _, _, _, _}}:
      N.Frame.next(m, w)
    case Nt.Made.wrong{}:
      Nt.Wd.none{}

def Is.made(r: Nt.Made) -> Bool:
  match r:
    case Nt.Made{_, _}:
      True{}
    case Nt.Made.wrong{}:
      False{}

def cell.if(ok: Bool, +h0: Nt.Wd, +wk: Nt.Wd, +rest: Words(), +a: Nat, +m: Words(), +gs: Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +w: Nt.Wd, +s: Nt.State, e: {Nt.State.cell.if(ok, Nt.Cell.frame{}, Con{h0, Con{wk, rest}}, a, m, gs, pages, max, oks) == Nt.Made{w, s} : Nt.Made}) -> {Made.next(Nt.Made{w, s}) == wk : Nt.Wd}:
  match ok:
    case True{}:
      %e : {Made.next(_) == wk : Nt.Wd}
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(rest, Nt.Wds.set(Nt.Wds.set(m, a, h0), 1n+a, wk), 2n+a), 1n+a), Nt.Mem.get(Nt.Wds.set(Nt.Wds.set(m, a, h0), 1n+a, wk), 1n+a), wk, M.get.low(rest, Nt.Wds.set(Nt.Wds.set(m, a, h0), 1n+a, wk), 2n+a, 1n+a, K.le.refl(2n+a)), M.get.same(Nt.Wds.set(m, a, h0), 1n+a, wk))
    case False{}:
      K.ft({Made.next(Nt.Made{w, s}) == wk : Nt.Wd}, Equal.sym(Bool, False{}, True{}, Equal.cong(Nt.Made, Bool, r => Is.made(r), Nt.Made.wrong{}, Nt.Made{w, s}, e)))

# LEMMA: the second word of a new frame is the frame that waited before
def cell.next(+o: Ow.Own, h: Ss.Here, i: Ss.Here, +h0: Nt.Wd, +wk: Nt.Wd, +rest: Words(), +w: Nt.Wd, e: {Nt.State.cell(SsQ.Here.state(o, h), Nt.Cell.frame{}, Con{h0, Con{wk, rest}}) == Nt.Made{w, SsQ.Here.state(o, i)} : Nt.Made}) -> {N.Frame.next(Here.mem(i), w) == wk : Nt.Wd}:
  match h i:
    case Ss.Here{+m, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, +g, +new, +old} Ss.Here{+n, +r2, +g2, +new2, +old2}:
      cell.if(Nat.is_lt(Nt.Flat.at(), hp) && Nat.is_le(Nat.add(2n+List.length(&2, Nt.Wd, rest), hp), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())) && Nt.Cell.fits(Nt.Cell.frame{}, 2n+List.length(&2, Nt.Wd, rest), Con{h0, Con{wk, rest}}), h0, wk, rest, hp, m, List.append(&2, Nt.Wd, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], Ow.us(o)), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g), w, Ow.state(o, n, r2, g2), e)

# Each address is of a frame
# --------------------------

def Track(as: List<&2, Nat>, +m: Words(), +v: Nt.Wd, +w: Nt.Wd, +l: Nat, +n: Nat) -> Data:
  match as:
    case Nil{}:
      Gc.And({v == w : Nt.Wd}, {l == n : Nat})
    case Con{+a, rest}:
      Hp.Ex(Nt.Wd, u => Gc.And({Ck.Adr(u, 0n) == a : Nat}, Gc.And({N.Frame.next(m, u) == w : Nt.Wd}, Track(rest, m, v, u, l, 1n+n))))

def Num(as: List<&2, Nat>) -> Nat:
  List.length(&2, Nat, as)

def track.len(as: List<&2, Nat>, +m: Words(), +v: Nt.Wd, +w: Nt.Wd, +l: Nat, +n: Nat, h: Track(as, m, v, w, l, n)) -> {l == Nat.add(Num(as), n) : Nat}:
  match as h:
    case Nil{} Tuple{_, e}:
      e
    case Con{+a, +rest} Tuple{+u, Tuple{_, Tuple{_, t}}}:
      Equal.trans(Nat, l, Nat.add(Num(rest), 1n+n), 1n+Nat.add(Num(rest), n), track.len(rest, m, v, u, l, 1n+n, t), K.add.succ(Num(rest), n))

def down.last(k: Nat, +m: Words(), +v: Nt.Wd) -> {N.Frame.down(k, m, N.Frame.next(m, v)) == N.Frame.next(m, N.Frame.down(k, m, v)) : Nt.Wd}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      down.last(p, m, N.Frame.next(m, v))

def track.down(as: List<&2, Nat>, +m: Words(), +v: Nt.Wd, +w: Nt.Wd, +l: Nat, +n: Nat, h: Track(as, m, v, w, l, n)) -> {N.Frame.down(Num(as), m, v) == w : Nt.Wd}:
  match as h:
    case Nil{} Tuple{e, _}:
      e
    case Con{+a, +rest} Tuple{+u, Tuple{_, Tuple{x, t}}}:
      Equal.trans(Nt.Wd, N.Frame.down(Num(rest), m, N.Frame.next(m, v)), N.Frame.next(m, N.Frame.down(Num(rest), m, v)), w, down.last(Num(rest), m, v),
        (%Equal.sym(Nt.Wd, N.Frame.down(Num(rest), m, v), u, track.down(rest, m, v, u, l, 1n+n, t)) : {N.Frame.next(m, _) == w : Nt.Wd}; x))

def Split(+js: Fms(), +n: Nat) -> Data:
  Hp.Ex(Fl.Frame, f => Hp.Ex(Fms(), fs => Gc.And(N.On(js, Con{f, fs}), {Len(fs) == n : Nat})))

def split.more(+j: Fl.Frame, +js: Fms(), +n: Nat, h: Split(js, n)) -> Split(Con{j, js}, n):
  (+f, (+fs, ((+us, e), l))) = h
  (f, (fs, ((Con{j, us}, Equal.cong(Fms(), Fms(), x => Con{j, x}, js, List.append(&2, Fl.Frame, us, Con{f, fs}), e)), l)))

def split.zero(js: Fms(), +n: Nat, +e: {Len(js) == 1n+n : Nat}) -> Split(js, n):
  match js:
    case Con{+f, +fs}:
      (f, (fs, ((Nil{}, {==}), Ce.less(Len(fs), n, e))))
    case Nil{}:
      Ce.zero.no(Split(Nil{}, n), n, e)

def split(k: Nat, js: Fms(), +n: Nat, +e: {Len(js) == Nat.add(k, 1n+n) : Nat}) -> Split(js, n):
  match k js:
    case 0n +js0:
      split.zero(js0, n, e)
    case 1n+(+p) Con{+j, +rest}:
      split.more(j, rest, n, split(p, rest, n, Ce.less(Len(rest), Nat.add(p, 1n+n), e)))
    case 1n+(+p) Nil{}:
      Ce.zero.no(Split(Nil{}, n), Nat.add(p, 1n+n), e)

def sub.back(+k: Nat, +b: Nat) -> {Nat.sub(Nat.add(k, b), b) == k : Nat}:
  %K.add.comm(b, k) : {Nat.sub(_, b) == k : Nat}
  K.sub.add(b, k)

def news.at(+a: Nat, +rest: List<&2, Nat>, +d: Ss.Call, +m: Words(), +v: Nt.Wd, +u: Nt.Wd, +n: Nat, +k: Nat, +le: Gc.Le(k, n), +ea: {Ck.Adr(u, 0n) == a : Nat}, +t: Track(rest, m, v, u, Len(S.Call.frames(d)), 1n+n), h: Split(S.Call.frames(d), n), ih: @+j: Nat -> Gc.Le(j, 1n+n) -> La.News(rest, d, m, v, j)) -> La.News(Con{a, rest}, d, m, v, k):
  (+f, (+fs, (o, +l))) = h
  +q = {track.len(rest, m, v, u, Len(S.Call.frames(d)), 1n+n, t) : {Len(S.Call.frames(d)) == Nat.add(Num(rest), 1n+n) : Nat}}
  +z = {(%Equal.sym(Nat, Len(fs), n, l) : {Nat.sub(Len(S.Call.frames(d)), 1n+_) == Num(rest) : Nat}; %Equal.sym(Nat, Len(S.Call.frames(d)), Nat.add(Num(rest), 1n+n), q) : {Nat.sub(_, 1n+n) == Num(rest) : Nat}; sub.back(Num(rest), 1n+n)) : {Nat.sub(Len(S.Call.frames(d)), 1n+Len(fs)) == Num(rest) : Nat}}
  (f, (fs, (o, ((%Equal.sym(Nat, Len(fs), n, l) : Gc.Le(k, _); le), ((%Equal.sym(Nat, Nat.sub(Len(S.Call.frames(d)), 1n+Len(fs)), Num(rest), z) : {Ck.Adr(N.Frame.down(_, m, v), 0n) == a : Nat};
    %Equal.sym(Nt.Wd, N.Frame.down(Num(rest), m, v), u, track.down(rest, m, v, u, Len(S.Call.frames(d)), 1n+n, t)) : {Ck.Adr(_, 0n) == a : Nat}; ea), (%Equal.sym(Nat, Len(fs), n, l) : La.News(rest, d, m, v, 1n+_); ih(1n+n)(K.le.refl(1n+n))))))))

# FACT: the frames that the run made are frames of the next call, in their order
def news(as: List<&2, Nat>, +d: Ss.Call, +m: Words(), +v: Nt.Wd, +w: Nt.Wd, +n: Nat, +k: Nat, +le: Gc.Le(k, n), h: Track(as, m, v, w, Len(S.Call.frames(d)), n)) -> La.News(as, d, m, v, k):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{+a, +rest} Tuple{+u, Tuple{+ea, Tuple{_, +t}}}:
      news.at(a, rest, d, m, v, u, n, k, le, ea, t, split(Num(rest), S.Call.frames(d), n, track.len(rest, m, v, u, Len(S.Call.frames(d)), 1n+n, t)), +j => +l => news(rest, d, m, v, u, 1n+n, j, l, t))

# What the ends of a block ask
# ----------------------------

# k has the word v of the frames fs, and this is the top t
def Held(+o: Ow.Own, +t: Top, +k: Nt.Exp, +fs: Fms(), +ls: Words(), +h: Ss.Here) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(SsQ.Here.state(o, h), k, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Gc.And(SsQ.Here.holds(o, h, Re.Frames.tree(fs), v), {Top{v, Len(fs)} == t : Top})))

def held(+o: Ow.Own, +t: Top, +k: Nt.Exp, +fs: Fms(), +ls: Words(), +h: Ss.Here, p: Topped(o, t, k, ls, h, fs), e: SeQ.Evals(o, k, Re.Frames.tree(fs), ls, h)) -> Held(o, t, k, fs, ls, h):
  (+v, (+g, c)) = e
  (v, (g, (c, topped.value(o, t, k, ls, h, fs, v, p, g))))

# a frame that was just made is the top
def topped.new(+o: Ow.Own, +t: Top, +k: Nt.Exp, +ls: Words(), +h: Ss.Here, +f: Fl.Frame, +fs: Fms(), +i: Nat, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, p: Topped(o, t, k, ls, h, fs)) -> Topped(o, Top{w, 1n+Top.len(t)}, Nt.Exp.loc{i}, ls, h, Con{f, fs}):
  (il, (_, l)) = p
  (il, (Inl{(i, ({==}, g))}, Equal.cong(Nat, Nat, n => 1n+n, Len(fs), Top.len(t), l)))

def track.none(+m: Words(), +v: Nt.Wd, +l: Nat, +t: Top, e: {Top{v, l} == t : Top}) -> Track(Nil{}, m, v, Top.word(t), l, Top.len(t)):
  %e : Track(Nil{}, m, v, Top.word(_), l, Top.len(_))
  ({==}, {==})

def last.append(ws: Words(), +wk: Nt.Wd, +v: Nt.Wd) -> {N.Words.last(List.append(&2, Nt.Wd, ws, [wk]), v) == wk : Nt.Wd}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      last.append(rest, wk, w)

# a cell that is no frame is not noted
def log.not(t: Nt.Cell, +w: Nt.Wd, +r: Nt.Res, no: {Mk.is_frame(t) == False{} : Bool}) -> {Lg.Log(t, w, r) == r : Nt.Res}:
  match t:
    case Nt.Cell.frame{}:
      K.ft({Lg.Log(Nt.Cell.frame{}, w, r) == r : Nt.Res}, no)
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
