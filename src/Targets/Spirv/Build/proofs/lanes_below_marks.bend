import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/bittree.bend as Bt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../group.bend as Gb
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../impl.bend as Bui
import ../../../../Compiler/Native/proofs/same.bend as Same
import ./lane_named_both.bend as Nb
import ./lane_named_bridge.bend as Br
import ./lanes_flag_fork.bend as Ff
import ./lanes_front.bend as Fr
import ./lanes_bodies.bend as Lb
import ./lanes_homes.bend as Lh
import ./lanes_marks.bend as M
import ./lanes_names.bend as Na
import ./lanes_program.bend as Pr
import ./lanes_walk.bend as Wk
import ./lanes_words.bend as Lw
import ./lanes_flag_quiet.bend as Fq

# The flag 2 in the headers that one body writes
# ==============================================
#
# The program has a mark for each header in the code of a body (./lanes_program.bend). LEMMA marks: for the block a of the frame f, all marks of the body f say the flag 2 for the same list of names: that of Marks(a) of ./lanes_walk.bend, or none,
# when the compiler makes no use of f.


def Gs() -> Data:
  List<&2, Nc.Rejoin>

# the body c has a header of g with the flag 2 as b says
def Mark.in(ms: Lr.Marks(), +c: Nt.Fn, +g: Nt.Fn, +b: Bool) -> Data:
  match ms:
    case Nil{}:
      Empty
    case Con{Lr.Mark{+d, +f, _, +x}, rest}:
      Gc.Alt(Gc.And(Gc.And({d == c : Nt.Fn}, {f == g : Nt.Fn}), {x == b : Bool}), Mark.in(rest, c, g, b))
    case Con{Lr.Mark.at{_}, rest}:
      Mark.in(rest, c, g, b)
    case Con{Lr.Mark.lane{}, rest}:
      Mark.in(rest, c, g, b)

def bits(a: Bool, b: Bool, c: Bool, d: Bool, h: {Lr.Bits(a, b) == Lr.Bits(c, d) : U32}) -> {b == d : Bool}:
  match a b c d:
    case _ True{} _ True{}:
      {==}
    case _ False{} _ False{}:
      {==}
    case True{} True{} True{} False{}:
      K.ft({True{} == False{} : Bool}, Equal.cong(U32, Bool, z => U32.is_eq(z, 3), 3, 1, h))
    case True{} True{} False{} False{}:
      K.ft({True{} == False{} : Bool}, Equal.cong(U32, Bool, z => U32.is_eq(z, 3), 3, 0, h))
    case False{} True{} True{} False{}:
      K.ft({True{} == False{} : Bool}, Equal.cong(U32, Bool, z => U32.is_eq(z, 2), 2, 1, h))
    case False{} True{} False{} False{}:
      K.ft({True{} == False{} : Bool}, Equal.cong(U32, Bool, z => U32.is_eq(z, 2), 2, 0, h))
    case True{} False{} True{} True{}:
      K.ft({False{} == True{} : Bool}, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 1, 3, h))
    case True{} False{} False{} True{}:
      K.ft({False{} == True{} : Bool}, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 1, 2, h))
    case False{} False{} True{} True{}:
      K.ft({False{} == True{} : Bool}, Equal.cong(U32, Bool, z => U32.is_eq(z, 0), 0, 3, h))
    case False{} False{} False{} True{}:
      K.ft({False{} == True{} : Bool}, Equal.cong(U32, Bool, z => U32.is_eq(z, 0), 0, 2, h))

def agree.here(+d: Nt.Fn, +f: Nt.Fn, +a: Bool, +x: Bool, +c: Nt.Fn, +g: Nt.Fn, +b: Bool, +t: Lb.Forks(), +u: Gb.Loud(), +gs: Gs(), +ed: {d == c : Nt.Fn}, +ef: {f == g : Nt.Fn}, +ex: {x == b : Bool}, h: Either<&2, &2, {Nt.Fn.is_eq(d, c) == False{} : Bool}, {Lr.Bits(a, x) == Lb.Flags(t, u, gs, f) : U32}>) ->
  {b == Gb.Rejoins.has(gs, g) : Bool}:
  match h:
    case Inl{no}:
      K.ft({b == Gb.Rejoins.has(gs, g) : Bool}, Equal.trans(Bool, True{}, Nt.Fn.is_eq(c, c), False{}, Equal.sym(Bool, Nt.Fn.is_eq(c, c), True{}, Sa.fn.refl(c)), (%ed : {Nt.Fn.is_eq(_, c) == False{} : Bool}; no)))
    case Inr{q}:
      %ex : {_ == Gb.Rejoins.has(gs, g) : Bool}
      %ef : {x == Gb.Rejoins.has(gs, _) : Bool}
      bits(a, x, Lb.Fork(t, u, f), Gb.Rejoins.has(gs, f), q)

def agree(ms: Lr.Marks(), +c: Nt.Fn, +g: Nt.Fn, +b: Bool, +t: Lb.Forks(), +u: Gb.Loud(), +gs: Gs(), h: Lb.Agrees(ms, c, t, u, gs), i: Mark.in(ms, c, g, b)) -> {b == Gb.Rejoins.has(gs, g) : Bool}:
  match ms h i:
    case Nil{} _ i0:
      Empty.absurd({b == Gb.Rejoins.has(gs, g) : Bool}, i0)
    case Con{Lr.Mark.at{_}, +rest} h0 i0:
      agree(rest, c, g, b, t, u, gs, h0, i0)
    case Con{Lr.Mark.lane{}, +rest} h0 i0:
      agree(rest, c, g, b, t, u, gs, h0, i0)
    case Con{Lr.Mark{+d, +f, +a, +x}, +rest} Tuple{h1, _} Inl{Tuple{Tuple{ed, ef}, ex}}:
      agree.here(d, f, a, x, c, g, b, t, u, gs, ed, ef, ex, h1)
    case Con{Lr.Mark{_, _, _, _}, +rest} Tuple{_, h2} Inr{i0}:
      agree(rest, c, g, b, t, u, gs, h2, i0)

# The homes
# ---------

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Is(+c: Nt.Fn, +h: Nt.Home) -> Data:
  T(Nt.Home.is_eq(Bp.Fn.home(c), h))

def St(+st: Pr.Blocks()) -> Data:
  T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()))

def last.own(+y: Rt.Layout, +st: Pr.Blocks(), +s: St(st)) -> T(Lb.Bodies.are_of(Ff.Last(y, st), Nt.Home.rt{})):
  Lh.plain.of(Rl.Runtime.funs(y), Bui.Funs.bodies(Sl.Blocks.sel(st), Nil{}), Nt.Home.rt{}, Fr.runtime.of(y), Lh.plain.of(Sl.Blocks.sel(st), Nil{}, Nt.Home.rt{}, Lh.if.of(Sl.Blocks.are_open(st), st, Nt.Home.rt{}, Lh.blocks.of(st, Nt.Home.rt{}, Fs.Prog.start(), s)), {==}))

def rt.not(+g: Nt.Home, n: T(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})))) -> {Nt.Home.is_eq(Nt.Home.rt{}, g) == False{} : Bool}:
  Lb.ne.sym(Nt.Home.is_eq(Nt.Home.rt{}, g), Nt.Home.rt{}, g, {==}, K.not.t(Nt.Home.is_eq(g, Nt.Home.rt{}), n))

def or.both(a: Bool, b: Bool, +h: {a == False{} : Bool}, +k: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case True{} _:
      K.ft({Bool.or(True{}, b) == False{} : Bool}, h)
    case False{} True{}:
      K.ft({Bool.or(False{}, True{}) == False{} : Bool}, k)

# a home that no part has is none of the homes
def have.of(ps: List<&2, Fs.Part>, +y: Rt.Layout, +st: Pr.Blocks(), +g: Nt.Home, +n: {Fs.Parts.has(ps, g) == False{} : Bool}, +r: {Nt.Home.is_eq(Nt.Home.rt{}, g) == False{} : Bool}) -> {Lb.Homes.have(Pr.Homes(ps, y, st), g) == False{} : Bool}:
  match ps:
    case Nil{}:
      or.both(Nt.Home.is_eq(Nt.Home.rt{}, g), False{}, r, {==})
    case Con{Fs.Part{+h, +bs}, +rest}:
      +p = Lb.or.false(Nt.Home.is_eq(h, g), Fs.Parts.has(rest, g), n)
      or.both(Nt.Home.is_eq(h, g), Lb.Homes.have(Pr.Homes(rest, y, st), g), K.p2.fst({Nt.Home.is_eq(h, g) == False{} : Bool}, {Fs.Parts.has(rest, g) == False{} : Bool}, p),
        have.of(rest, y, st, g, K.p2.snd({Nt.Home.is_eq(h, g) == False{} : Bool}, {Fs.Parts.has(rest, g) == False{} : Bool}, p), r))

def own(+bs: Pr.Blocks(), +h: Nt.Home, +o: T(Fs.Blocks.are_of(bs, h, 0n))) -> T(Lb.Bodies.are_of(Gb.Funs.bodies(Lh.Funs.both(bs)), h)):
  Lh.home.own(bs, h, Lh.blocks.of(bs, h, 0n, o))

# LEMMA: each home is there once, with its own bodies
def once(ps: List<&2, Fs.Part>, +y: Rt.Layout, +st: Pr.Blocks(), +n: T(Fs.Parts.are_named(ps)), +s: St(st)) -> T(Lb.Homes.are_once(Pr.Homes(ps, y, st))):
  match ps:
    case Nil{}:
      K.and.i(Lb.Bodies.are_of(Ff.Last(y, st), Nt.Home.rt{}), True{}, last.own(y, st, s), {==})
    case Con{Fs.Part{+h, +bs}, +rest}:
      +hs = Pr.Homes(rest, y, st)
      K.and.i(Lb.Bodies.are_of(Gb.Funs.bodies(Lh.Funs.both(bs)), h), Bool.and(Bool.not(Lb.Homes.have(hs, h)), Lb.Homes.are_once(hs)), own(bs, h, Jb.named.of(h, bs, rest, n)),
        K.and.i(Bool.not(Lb.Homes.have(hs, h)), Lb.Homes.are_once(hs), Lh.not.i(Lb.Homes.have(hs, h), have.of(rest, y, st, h, Jb.named.new(h, bs, rest, n), rt.not(h, Jb.named.rt(h, bs, rest, n)))), once(rest, y, st, Jb.named.rest(h, bs, rest, n), s)))

def in.more(+d: Nt.Fn, +f: Nt.Fn, +a: Bool, +x: Bool, +ms: Lr.Marks(), +ns: Lr.Marks(), +c: Nt.Fn, +g: Nt.Fn, +b: Bool, h: Gc.Alt(Mark.in(ms, c, g, b), Mark.in(ns, c, g, b))) -> Gc.Alt(Mark.in(Con{Lr.Mark{d, f, a, x}, ms}, c, g, b), Mark.in(ns, c, g, b)):
  match h:
    case Inl{i}:
      Inl{Inr{i}}
    case Inr{i}:
      Inr{i}

def in.and(ms: Lr.Marks(), +ns: Lr.Marks(), +c: Nt.Fn, +g: Nt.Fn, +b: Bool, h: Mark.in(Lb.And(ms, ns), c, g, b)) -> Gc.Alt(Mark.in(ms, c, g, b), Mark.in(ns, c, g, b)):
  match ms h:
    case Nil{} h0:
      Inr{h0}
    case Con{Lr.Mark.at{_}, +rest} h0:
      in.and(rest, ns, c, g, b, h0)
    case Con{Lr.Mark.lane{}, +rest} h0:
      in.and(rest, ns, c, g, b, h0)
    case Con{Lr.Mark{+d, +f, +a, +x}, +rest} Inl{i}:
      Inl{Inl{i}}
    case Con{Lr.Mark{+d, +f, +a, +x}, +rest} Inr{i}:
      in.more(d, f, a, x, rest, ns, c, g, b, in.and(rest, ns, c, g, b, i))

def others.no(ms: Lr.Marks(), +c: Nt.Fn, +g: Nt.Fn, +b: Bool, o: Lb.Others(ms, c), i: Mark.in(ms, c, g, b)) -> Empty:
  match ms o i:
    case Nil{} _ i0:
      i0
    case Con{Lr.Mark.at{_}, +rest} o0 i0:
      others.no(rest, c, g, b, o0, i0)
    case Con{Lr.Mark.lane{}, +rest} o0 i0:
      others.no(rest, c, g, b, o0, i0)
    case Con{Lr.Mark{+d, +f, +a, +x}, +rest} Tuple{no, _} Inl{Tuple{Tuple{ed, _}, _}}:
      K.ft(Empty, Equal.trans(Bool, True{}, Nt.Fn.is_eq(c, c), False{}, Equal.sym(Bool, Nt.Fn.is_eq(c, c), True{}, Sa.fn.refl(c)), (%ed : {Nt.Fn.is_eq(_, c) == False{} : Bool}; no)))
    case Con{Lr.Mark{_, _, _, _}, +rest} Tuple{_, o0} Inr{i0}:
      others.no(rest, c, g, b, o0, i0)

# The table of one home
# ---------------------

def Tab(+bs: Pr.Blocks()) -> M.Tree():
  M.Table(Lh.Tables(bs))

def block.or(+x: Fl.Block, +rest: Pr.Blocks(), +h: Nt.Home, +b: Fl.Block, +o: T(Lh.Blocks.are_of(Con{x, rest}, h)), i: Gc.Alt({x == b : Fl.Block}, Fq.In(rest, b)), k: Fq.In(rest, b) -> T(Lh.Of(Jb.Name.of(b), h))) -> T(Lh.Of(Jb.Name.of(b), h)):
  match i:
    case Inl{e}:
      %e : T(Lh.Of(Jb.Name.of(_), h))
      K.and.l(Lh.Of(Jb.Name.of(x), h), Lh.Blocks.are_of(rest, h), o)
    case Inr{j}:
      k(j)

def block.is(bs: Pr.Blocks(), +h: Nt.Home, +b: Fl.Block, +o: T(Lh.Blocks.are_of(bs, h)), i: Fq.In(bs, b)) -> T(Lh.Of(Jb.Name.of(b), h)):
  match bs i:
    case Nil{} i0:
      Empty.absurd(T(Lh.Of(Jb.Name.of(b), h)), i0)
    case Con{+x, +rest} i0:
      block.or(x, rest, h, b, o, i0, j => block.is(rest, h, b, K.and.r(Lh.Of(Jb.Name.of(x), h), Lh.Blocks.are_of(rest, h), o), j))

def either(+bs: Pr.Blocks(), +h: Nt.Home, +b: Fl.Block, +o: T(Lh.Blocks.are_of(bs, h)), i: Gc.Alt(Fq.In(bs, b), Fq.In(Lh.Added(bs), b))) -> T(Lh.Of(Jb.Name.of(b), h)):
  match i:
    case Inl{j}:
      block.is(bs, h, b, o, j)
    case Inr{j}:
      block.is(Lh.Added(bs), h, b, Lh.news.of(bs, Gb.Blocks.hoists(bs), h, o), j)

# a name in the table of a home is one of this home
def tab.is(+bs: Pr.Blocks(), +h: Nt.Home, +c: Nt.Fn, +o: T(Lh.Blocks.are_of(bs, h)), w: Hp.Ex(Fk.Entry, y => M.Of(Lh.Tables(bs), c, y))) -> Is(c, h):
  (+y, (+xs, (+k, (+d, (+ys, (q, _)))))) = w
  +b = {Fl.Block{c, Fl.Way.frame{}, k, d} : Fl.Block}
  either(bs, h, b, o, Fq.in.or(bs, Lh.Added(bs), b, (%Equal.sym(Pr.Blocks(), Lh.Tables(bs), Na.On(xs, Con{b, ys}), q) : Fq.In(_, b); Fq.in.at(xs, b, ys))))

def Here(+bs: Pr.Blocks(), +c: Nt.Fn) -> Data:
  {M.Fork(Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{}), c) == True{} : Bool}

# what comes out: one part whose table has the name c, and its list says the flag
def Out(+ps: List<&2, Fs.Part>, +c: Nt.Fn, +g: Nt.Fn, +b: Bool) -> Data:
  Hp.Ex(Nt.Home, h => Hp.Ex(Pr.Blocks(), bs => Gc.And(Fq.Part(ps, h, bs), Gc.And(Here(bs, c), {b == Gb.Rejoins.has(Fk.Frames.first(Tab(bs), c), g) : Bool}))))

def out.part(p: Fs.Part, +ps: List<&2, Fs.Part>, +h: Nt.Home, +bs: Pr.Blocks(), i: Fq.Part(ps, h, bs)) -> Fq.Part(Con{p, ps}, h, bs):
  match p:
    case Fs.Part{_, _}:
      Inr{i}

def out.more(+p: Fs.Part, +ps: List<&2, Fs.Part>, +c: Nt.Fn, +g: Nt.Fn, +b: Bool, o: Out(ps, c, g, b)) -> Out(Con{p, ps}, c, g, b):
  (+h, (+bs, (i, r))) = o
  (h, (bs, (out.part(p, ps, h, bs, i), r)))

# a name in the table of some part has a home that one of them has
def Some.home(+ps: List<&2, Fs.Part>, +c: Nt.Fn) -> Data:
  Hp.Ex(Nt.Home, h => Gc.And(Is(c, h), T(Fs.Parts.has(ps, h))))

def or.l(a: Bool, b: Bool, h: T(a)) -> T(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(T(Bool.or(False{}, b)), h)

def or.r(a: Bool, b: Bool, h: T(b)) -> T(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def some.more(+g: Nt.Home, +bs: Pr.Blocks(), +ps: List<&2, Fs.Part>, +c: Nt.Fn, h: Some.home(ps, c)) -> Some.home(Con{Fs.Part{g, bs}, ps}, c):
  (+k, (i, a)) = h
  (k, (i, or.r(Nt.Home.is_eq(g, k), Fs.Parts.has(ps, k), a)))

def home.same(h: Nt.Home) -> T(Nt.Home.is_eq(h, h)):
  Same.home.refl(h)

def some.home(ps: List<&2, Fs.Part>, +c: Nt.Fn, +n: T(Fs.Parts.are_named(ps)), h: Ff.Homes.have(ps, c)) -> Some.home(ps, c):
  match ps h:
    case Nil{} h0:
      Empty.absurd(Some.home(Nil{}, c), h0)
    case Con{Fs.Part{+g, +bs}, +rest} Inl{x}:
      (g, (tab.is(bs, g, c, Lh.blocks.of(bs, g, 0n, Jb.named.of(g, bs, rest, n)), M.flag()(Lh.Tables(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{}), c, x)), or.l(Nt.Home.is_eq(g, g), Fs.Parts.has(rest, g), home.same(g))))
    case Con{Fs.Part{+g, +bs}, +rest} Inr{x}:
      some.more(g, bs, rest, c, some.home(rest, c, Jb.named.rest(g, bs, rest, n), x))

def ne.has(z: Bool, +ps: List<&2, Fs.Part>, +g: Nt.Home, +k: Nt.Home, +no: {Fs.Parts.has(ps, g) == False{} : Bool}, +yes: T(Fs.Parts.has(ps, k)), +q: {Nt.Home.is_eq(g, k) == z : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Fs.Parts.has(ps, k), False{}, Equal.sym(Bool, Fs.Parts.has(ps, k), True{}, yes), (%Same.home.eq(g, k, q) : {Fs.Parts.has(ps, _) == False{} : Bool}; no)))

# the marks of the first home, when a later part has the name
def first.no(+g: Nt.Home, +bs: Pr.Blocks(), +rest: List<&2, Fs.Part>, +c: Nt.Fn, +f: Nt.Fn, +b: Bool, +n: T(Fs.Parts.are_named(Con{Fs.Part{g, bs}, rest})), h: Some.home(rest, c), i: Mark.in(Lw.Bodies.marks(Gb.Funs.bodies(Lh.Funs.both(bs)), Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})), c, f, b)) -> Empty:
  (+k, (+ic, +a)) = h
  +cs = Gb.Funs.bodies(Lh.Funs.both(bs))
  others.no(Lw.Bodies.marks(cs, Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})), c, f, b,
    Lb.home.others(cs, c, Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{}), Lb.not.in(cs, g, c, k, own(bs, g, Jb.named.of(g, bs, rest, n)), ic, ne.has(Nt.Home.is_eq(g, k), rest, g, k, Jb.named.new(g, bs, rest, n), a, {==}))), i)

def first.or(+y: Rt.Layout, +st: Pr.Blocks(), +g: Nt.Home, +bs: Pr.Blocks(), +rest: List<&2, Fs.Part>, +c: Nt.Fn, +f: Nt.Fn, +b: Bool, +n: T(Fs.Parts.are_named(Con{Fs.Part{g, bs}, rest})), +s: St(st), +x: Here(bs, c),
  i: Gc.Alt(Mark.in(Lw.Bodies.marks(Gb.Funs.bodies(Lh.Funs.both(bs)), Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})), c, f, b), Mark.in(Pr.Marks(y, st, rest), c, f, b))) -> Out(Con{Fs.Part{g, bs}, rest}, c, f, b):
  match i:
    case Inl{j}:
      (g, (bs, (Inl{({==}, {==})}, (x, agree(Lw.Bodies.marks(Gb.Funs.bodies(Lh.Funs.both(bs)), Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})), c, f, b, Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{}), Fk.Frames.first(Tab(bs), c), Lb.home.agrees(Gb.Funs.bodies(Lh.Funs.both(bs)), c, Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})), j)))))
    case Inr{j}:
      Empty.absurd(Out(Con{Fs.Part{g, bs}, rest}, c, f, b), others.no(Pr.Marks(y, st, rest), c, f, b,
        Lb.homes.others(Pr.Homes(rest, y, st), c, g, once(rest, y, st, Jb.named.rest(g, bs, rest, n), s), tab.is(bs, g, c, Lh.blocks.of(bs, g, 0n, Jb.named.of(g, bs, rest, n)), M.flag()(Lh.Tables(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{}), c, x)), have.of(rest, y, st, g, Jb.named.new(g, bs, rest, n), rt.not(g, Jb.named.rt(g, bs, rest, n)))), j))

def later.or(+y: Rt.Layout, +st: Pr.Blocks(), +g: Nt.Home, +bs: Pr.Blocks(), +rest: List<&2, Fs.Part>, +c: Nt.Fn, +f: Nt.Fn, +b: Bool, +n: T(Fs.Parts.are_named(Con{Fs.Part{g, bs}, rest})), +w: Some.home(rest, c),
  i: Gc.Alt(Mark.in(Lw.Bodies.marks(Gb.Funs.bodies(Lh.Funs.both(bs)), Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})), c, f, b), Mark.in(Pr.Marks(y, st, rest), c, f, b)), k: Mark.in(Pr.Marks(y, st, rest), c, f, b) -> Out(rest, c, f, b)) -> Out(Con{Fs.Part{g, bs}, rest}, c, f, b):
  match i:
    case Inl{j}:
      Empty.absurd(Out(Con{Fs.Part{g, bs}, rest}, c, f, b), first.no(g, bs, rest, c, f, b, n, w, j))
    case Inr{j}:
      out.more(Fs.Part{g, bs}, rest, c, f, b, k(j))

# LEMMA: a mark of a body whose name is in the table of a part
def one(ps: List<&2, Fs.Part>, +y: Rt.Layout, +st: Pr.Blocks(), +c: Nt.Fn, +f: Nt.Fn, +b: Bool, +n: T(Fs.Parts.are_named(ps)), +s: St(st), h: Ff.Homes.have(ps, c), i: Mark.in(Pr.Marks(y, st, ps), c, f, b)) -> Out(ps, c, f, b):
  match ps h:
    case Nil{} h0:
      Empty.absurd(Out(Nil{}, c, f, b), h0)
    case Con{Fs.Part{+g, +bs}, +rest} Inl{x}:
      first.or(y, st, g, bs, rest, c, f, b, n, s, x, in.and(Lw.Bodies.marks(Gb.Funs.bodies(Lh.Funs.both(bs)), Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})), Pr.Marks(y, st, rest), c, f, b, i))
    case Con{Fs.Part{+g, +bs}, +rest} Inr{+x}:
      later.or(y, st, g, bs, rest, c, f, b, n, some.home(rest, c, Jb.named.rest(g, bs, rest, n), x), in.and(Lw.Bodies.marks(Gb.Funs.bodies(Lh.Funs.both(bs)), Tab(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})), Pr.Marks(y, st, rest), c, f, b, i), j => one(rest, y, st, c, f, b, Jb.named.rest(g, bs, rest, n), s, x, j))

# The names of the block
# ----------------------

def same.old(+st: Fq.Bs(), +ps: Fq.Pts(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +nb: {Fi.Name.of(b) == f : Nt.Fn}, +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +e: {Fl.Block.find(Fq.Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>}, m: Fq.In(Fq.Whole(st, ps), b)) -> {b == a : Fl.Block}:
  K.some.inj(Fl.Block, b, a, Equal.trans(Maybe<&2, Fl.Block>, Some{b}, Fl.Block.find(Fq.Whole(st, ps), f), Some{a}, Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fq.Whole(st, ps), f), Some{b},
    (%nb : {Fl.Block.find(Fq.Whole(st, ps), _) == Some{b} : Maybe<&2, Fl.Block>}; Fq.once.at(Fq.Whole(st, ps), b, Na.whole.apart(st, ps, s, n), Fq.split(Fq.Whole(st, ps), b, m)))), e))

def same.or(+st: Fq.Bs(), +ps: Fq.Pts(), +h: Nt.Home, +bs: Fq.Bs(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +nb: {Fi.Name.of(b) == f : Nt.Fn}, +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +i: Fq.Part(ps, h, bs),
  +e: {Fl.Block.find(Fq.Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>}, m: Gc.Alt(Fq.In(bs, b), Fq.In(Lh.Added(bs), b)), ro: Gc.And(Nb.Own(h), Na.Yes(Fs.Blocks.are_of(bs, h, 0n)))) -> {b == a : Fl.Block}:
  match m:
    case Inl{x}:
      same.old(st, ps, f, a, b, nb, s, n, e, Fq.in.right(Fi.Prog.rt(), Na.On(st, Fs.Parts.blocks(ps)), b, Fq.in.right(st, Fs.Parts.blocks(ps), b, Fq.part.in(ps, h, bs, i, b, x))))
    case Inr{+x}:
      (+r, +o) = ro
      Empty.absurd({b == a : Fl.Block}, Fq.new.if(st, ps, h, bs, f, a, b, nb, s, n, r, o, i, e, x, Br.tested(bs)))

def first.is(+t: M.Tree(), +f: Nt.Fn, +z: Fk.Entry, +ws: Gs(), +q: {Fk.Frames.at(t, f) == Some{z} : Maybe<&2, Fk.Entry>}, +e: {Fk.Entry.first(Some{z}) == ws : Gs()}) -> {Fk.Frames.first(t, f) == ws : Gs()}:
  %Equal.sym(Maybe<&2, Fk.Entry>, Fk.Frames.at(t, f), Some{z}, q) : {Fk.Entry.first(_) == ws : Gs()}
  e

# the list of the table is that of the block of the program
def names.of(+st: Fq.Bs(), +ps: Fq.Pts(), +h: Nt.Home, +bs: Fq.Bs(), +f: Nt.Fn, +a: Fl.Block, +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +i: Fq.Part(ps, h, bs), +e: {Fl.Block.find(Fq.Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>},
  +y: Fk.Entry, +at: {Fk.Frames.at(Tab(bs), f) == Some{y} : Maybe<&2, Fk.Entry>}, w: M.Of(Lh.Tables(bs), f, y)) -> {Fk.Frames.first(Tab(bs), f) == Wk.Marks(a) : Gs()}:
  (+xs, (+k, (+c, (+ys, (q, (ey, _)))))) = w
  +b = {Fl.Block{f, Fl.Way.frame{}, k, c} : Fl.Block}
  %(same.or(st, ps, h, bs, f, a, b, {==}, s, n, i, e, Fq.in.or(bs, Lh.Added(bs), b, (%Equal.sym(Fq.Bs(), Lh.Tables(bs), Na.On(xs, Con{b, ys}), q) : Fq.In(_, b); Fq.in.at(xs, b, ys))), Fq.part.own(ps, h, bs, n, i)) : {b == a : Fl.Block}) : {Fk.Frames.first(Tab(bs), f) == Wk.Marks(_) : Gs()}
  first.is(Tab(bs), f, y, Wk.Marks(b), at, Equal.cong(Fk.Entry, Gs(), x => Fk.Entry.first(Some{x}), y, Fk.Entry{b, Wk.Marks(b)}, ey))

def table.names(+st: Fq.Bs(), +ps: Fq.Pts(), +h: Nt.Home, +bs: Fq.Bs(), +f: Nt.Fn, +a: Fl.Block, +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +i: Fq.Part(ps, h, bs), +e: {Fl.Block.find(Fq.Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>},
  w: Hp.Ex(Fk.Entry, y => {Fk.Frames.at(Tab(bs), f) == Some{y} : Maybe<&2, Fk.Entry>})) -> {Fk.Frames.first(Tab(bs), f) == Wk.Marks(a) : Gs()}:
  (+y, +at) = w
  names.of(st, ps, h, bs, f, a, s, n, i, e, y, at, M.table()(Lh.Tables(bs), f, y, at))

def marks.of(+st: Fq.Bs(), +ps: Fq.Pts(), +c: Nt.Fn, +f: Nt.Fn, +b: Bool, +a: Fl.Block, +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +e: {Fl.Block.find(Fq.Whole(st, ps), c) == Some{a} : Maybe<&2, Fl.Block>}, o: Out(ps, c, f, b)) -> {b == Gb.Rejoins.has(Wk.Marks(a), f) : Bool}:
  (+h, (+bs, (+i, (+x, +q)))) = o
  +u = Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})
  %(table.names(st, ps, h, bs, c, a, s, n, i, e, M.entry.of(Fk.Frames.at(Tab(bs), c), K.and.l(Gb.Entry.is_some(Fk.Frames.at(Tab(bs), c)), Gb.Loud.is(Bt.BitTree.get32(Nt.Fn, u, U32.from_nat(Sl.Fn.num(c))), c), x))) : {Fk.Frames.first(Tab(bs), c) == Wk.Marks(a) : Gs()}) : {b == Gb.Rejoins.has(_, f) : Bool}
  q

# LEMMA: a header that the body c writes for a frame of f has the flag 2 when the block of c marks f. c is a name that some body marks with the flag 1
def marks(+y: Rt.Layout, +st: Fq.Bs(), +ps: Fq.Pts(), +c: Nt.Fn, +f: Nt.Fn, +b: Bool, +a: Fl.Block, +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +e: {Fl.Block.find(Fq.Whole(st, ps), c) == Some{a} : Maybe<&2, Fl.Block>}, +k: Ff.Forks(Pr.Marks(y, st, ps), c), i: Mark.in(Pr.Marks(y, st, ps), c, f, b)) ->
  {b == Gb.Rejoins.has(Wk.Marks(a), f) : Bool}:
  marks.of(st, ps, c, f, b, a, s, n, e, one(ps, y, st, c, f, b, n, s, Ff.homes(ps, y, st, c, k), i))
