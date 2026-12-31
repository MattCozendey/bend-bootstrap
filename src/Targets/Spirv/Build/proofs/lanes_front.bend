# The list of bodies that the linker of a program for many lanes gets
# ====================================================================
#
# Two passes of ../group.bend put an instruction in front of a body: Bodies.left for a block of a def that has a new version, and Bodies.bulk
# for two functions of the runtime. All the other words are those that the marks of the program give.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Drive/proofs/prog_whole.bend as W
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lab
import ../../../shared/proofs/made.bend as Md
import ../../../shared/proofs/walk_prog.bend as P
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/layout.bend as Ly
import ../group.bend as Bg
import ../impl.bend as Bui
import ./walk_prog.bend as Wp
import ./lanes_bodies.bend as Lb
import ./lanes_homes.bend as Lh
import ./lanes_walked.bend as Lw
import ./lanes_source.bend as Ls
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Machine/impl.bend as Ma

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bs() -> Data:
  List<&2, Cd.Body>

def Body.fn(b: Cd.Body) -> Nt.Fn:
  match b:
    case Cd.Body{f, _, _, _}:
      f

# The relation
# ------------

# c is the body b as the linker gets it: that of a def as it is or with Words.left, that of the runtime as Bulk.of gives it
def Front(+b: Cd.Body, +c: Cd.Body) -> Data:
  Either<&2, &2, K.P2(T(Ly.Fn.is_def(Body.fn(b))), Sigma<&2, &2, Bool, q => {c == Bg.Body.left(q, b) : Cd.Body}>), K.P2({Ly.Fn.is_def(Body.fn(b)) == False{} : Bool}, {c == Bg.Bulk.of(b) : Cd.Body})>

def Fronts(bs: Bs(), cs: Bs()) -> Data:
  match bs cs:
    case Nil{} Nil{}:
      Unit
    case Con{+b, bs1} Con{+c, cs1}:
      K.P2(Front(b, c), Fronts(bs1, cs1))
    case _ _:
      Empty

# Bodies
# ------

def left.stays(q: Bool, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +top: Nat, +n: U32, +ws: List<&2, Cd.Word32>) ->
  {Bg.Bulk.of(Bg.Body.left(q, Cd.Body{Nt.Fn.def{s, k, u}, top, n, ws})) == Bg.Body.left(q, Cd.Body{Nt.Fn.def{s, k, u}, top, n, ws}) : Cd.Body}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def not.rt(h: Nt.Home, +i: Nat, o: T(Lh.Of(Nt.Fn.rt{i}, h)), r: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> Empty:
  match h:
    case Nt.Home.rt{}:
      K.ff(Empty, r)
    case Nt.Home.def{_, _}:
      K.ff(Empty, o)

def body.def(f: Nt.Fn, +q: Bool, +top: Nat, +n: U32, +ws: List<&2, Cd.Word32>, +h: Nt.Home, o: T(Lh.Of(f, h)), r: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) ->
  Front(Cd.Body{f, top, n, ws}, Bg.Bulk.of(Bg.Body.left(q, Cd.Body{f, top, n, ws}))):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      Inl{({==}, (q, left.stays(q, s, k, u, top, n, ws)))}
    case Nt.Fn.rt{+i}:
      Empty.absurd(Front(Cd.Body{Nt.Fn.rt{i}, top, n, ws}, Bg.Bulk.of(Bg.Body.left(q, Cd.Body{Nt.Fn.rt{i}, top, n, ws}))), not.rt(h, i, o, r))

def body.rt(f: Nt.Fn, +top: Nat, +n: U32, +ws: List<&2, Cd.Word32>, o: T(Lh.Of(f, Nt.Home.rt{}))) -> Front(Cd.Body{f, top, n, ws}, Bg.Bulk.of(Cd.Body{f, top, n, ws})):
  match f:
    case Nt.Fn.rt{+i}:
      Inr{({==}, {==})}
    case Nt.Fn.def{+s, +k, +u}:
      K.ff(Front(Cd.Body{Nt.Fn.def{s, k, u}, top, n, ws}, Bg.Bulk.of(Cd.Body{Nt.Fn.def{s, k, u}, top, n, ws})), o)

# the bodies bs of a home that is not the runtime, and then xs
def home(bs: Bs(), +t: Bg.Loud(), +xs: Bs(), +ys: Bs(), +h: Nt.Home, +o: T(Lb.Bodies.are_of(bs, h)), +r: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), z: Fronts(xs, Bg.Bodies.bulk(ys))) ->
  Fronts(List.append(&2, Cd.Body, bs, xs), Bg.Bodies.bulk(List.append(&2, Cd.Body, Bg.Bodies.left(bs, t), ys))):
  match bs:
    case Nil{}:
      z
    case Con{Cd.Body{+f, +top, +n, +ws}, +rest}:
      (body.def(f, Bg.Loud.is(Bt.BitTree.get32(Nt.Fn, t, U32.from_nat(Sl.Fn.num(f))), f), top, n, ws, h, K.and.l(Lh.Of(f, h), Lb.Bodies.are_of(rest, h), o), r),
        home(rest, t, xs, ys, h, K.and.r(Lh.Of(f, h), Lb.Bodies.are_of(rest, h), o), r, z))

def runtime(bs: Bs(), +o: T(Lb.Bodies.are_of(bs, Nt.Home.rt{}))) -> Fronts(bs, Bg.Bodies.bulk(bs)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+f, +top, +n, +ws}, +rest}:
      (body.rt(f, top, n, ws, K.and.l(Lh.Of(f, Nt.Home.rt{}), Lb.Bodies.are_of(rest, Nt.Home.rt{}), o)), runtime(rest, K.and.r(Lh.Of(f, Nt.Home.rt{}), Lb.Bodies.are_of(rest, Nt.Home.rt{}), o)))

# flags change no name
def flags.of(bs: Bs(), +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud(), +h: Nt.Home, +o: T(Lb.Bodies.are_of(bs, h))) -> T(Lb.Bodies.are_of(Bg.Bodies.flags(bs, t, u), h)):
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, _, _, _}, +rest}:
      K.and.i(Lh.Of(f, h), Lb.Bodies.are_of(Bg.Bodies.flags(rest, t, u), h), K.and.l(Lh.Of(f, h), Lb.Bodies.are_of(rest, h), o), flags.of(rest, t, u, h, K.and.r(Lh.Of(f, h), Lb.Bodies.are_of(rest, h), o)))

# LEMMA: the objects of the parts ps, and then rs of the runtime
def parts(ps: List<&2, Fs.Part>, +rs: Bs(), +n: T(Fs.Parts.are_named(ps)), +o: T(Lb.Bodies.are_of(rs, Nt.Home.rt{}))) -> Fronts(Lh.Parts.flags(ps, rs), Bg.Bodies.bulk(Lw.Parts.objs(ps, rs))):
  match ps:
    case Nil{}:
      runtime(rs, o)
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = Sl.Home.blocks(~Tune.limits(), bs)
      +all = Lh.Tables(cs)
      home(Bg.Obj.of.in(cs, Lh.Added(cs)), Bg.Blocks.left(cs, Bg.Blocks.hoists(cs), Bt.BitTree.none{}), Lh.Parts.flags(rest, rs), Lw.Parts.objs(rest, rs), h,
        flags.of(Bg.Funs.bodies(Lh.Funs.both(cs)), Fk.Frames.index(all, Bt.BitTree.none{}), Bg.Blocks.loud(all, Bt.BitTree.none{}), h, Lh.home.own(cs, h, Lh.home.blocks(bs, h, 0n, Jb.named.of(h, bs, rest, n)))),
        Jb.named.rt(h, bs, rest, n), parts(rest, rs, Jb.named.rest(h, bs, rest, n), o))

# The runtime and the start
# -------------------------

def fn.of(f: Nt.Fn, +h: Nt.Home, +u: Nat, o: T(Nt.Fn.is_eq(f, Nt.Home.fn(h, u)))) -> T(Lh.Of(f, h)):
  %Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), Same.fn.eq(f, Nt.Home.fn(h, u), o)) : T(Lh.Of(_, h))
  Lh.home.fn(h, u)

def funs.of(fs: List<&2, Nt.Fun>, +h: Nt.Home, +u: Nat, +o: T(Nt.Fun.are_of(fs, h, u))) -> T(Lh.Funs.are_of(fs, h)):
  match fs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, _, _}, +rest}:
      K.and.i(Lh.Of(f, h), Lh.Funs.are_of(rest, h), fn.of(f, h, u, K.and.l(Nt.Fn.is_eq(f, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), o)),
        funs.of(rest, h, 1n+u, K.and.r(Nt.Fn.is_eq(f, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), o)))

# FACT: the functions of the runtime for many lanes are of the runtime
def runtime.of(+y: Rt.Layout) -> T(Lh.Funs.are_of(Rl.Runtime.funs(y), Nt.Home.rt{})):
  {==}

def start.of(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +r: T(Lh.Funs.are_of(rt, Nt.Home.rt{}))) -> T(Lb.Bodies.are_of(Wp.Start.of(rt, Lw.Start(n, ds)), Nt.Home.rt{})):
  +kn = Bd.Known.of(~Tune.limits(), n, ds)
  %P.start.same(~Tune.limits(), kn) : T(Lb.Bodies.are_of(Bui.Funs.bodies(rt, Bui.Funs.bodies(_, Nil{})), Nt.Home.rt{}))
  Lh.plain.of(rt, Bui.Funs.bodies(Bd.Start.funs(kn), Nil{}), Nt.Home.rt{}, r, Lh.plain.of(Bd.Start.funs(kn), Nil{}, Nt.Home.rt{}, funs.of(Bd.Start.funs(kn), Nt.Home.rt{}, Fs.Prog.start(), Md.start.named(kn)), {==}))

# The program
# -----------

# the bodies of the homes hs, of the runtime rt and of the start, each without flags
def Plain(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> List<&2, Lb.Home>:
  Lh.Homes.of(Lw.Homes.parts(hs, n, ds), Wp.Start.of(rt, Lw.Start(n, ds)))

# the numbers of the program with the homes hs
def Nums(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +pl: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn) -> Re.Nums:
  Re.Nums{pl, ls, Con{Re.Mark.at{x}, Lb.Homes.marks(Plain(rt, n, ds, hs))}}

# LAW: the linker gets the bodies of a program of the book, each with the words that the marks of this program give, and some with one instruction in front
def Linked(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +pl: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs => K.P2(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs),
    Fronts(Ly.Bodies.at(Nums(rt, n, ds, hs, pl, ls, x), Lb.Homes.plain(Plain(rt, n, ds, hs))), Bg.Bodies.bulk(Bg.Book.bodies(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))))>

def linked.of(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +pl: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn, +r: T(Lh.Funs.are_of(rt, Nt.Home.rt{})), w: Lw.Walked(rt, n, ds)) -> Linked(rt, n, ds, pl, ls, x):
  (+hs, (+ok, +e)) = w
  +kn = Bd.Known.of(~Tune.limits(), n, ds)
  +ps = Lw.Homes.parts(hs, n, ds)
  +rs = Wp.Start.of(rt, Lw.Start(n, ds))
  +m = {W.parts.named(~Tune.limits(), hs, n, ds, K.and.l(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(~Tune.limits(), n, ds, hs), Bd.Defs.of(ds)), ok)) : T(Fs.Parts.are_named(ps))}
  +o = {start.of(rt, n, ds, r) : T(Lb.Bodies.are_of(rs, Nt.Home.rt{}))}
  (hs, (ok,
    (%Equal.sym(Bs(), Bg.Book.bodies(rt, Bd.Defs.of(ds), kn), Lw.Parts.objs(ps, rs), e) : Fronts(Ly.Bodies.at(Nums(rt, n, ds, hs, pl, ls, x), Lb.Homes.plain(Plain(rt, n, ds, hs))), Bg.Bodies.bulk(_));
      %Lh.program(ps, rs, pl, ls, x, m, o) : Fronts(_, Bg.Bodies.bulk(Lw.Parts.objs(ps, rs)));
      parts(ps, rs, m, o))))

def linked(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +pl: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn, +r: T(Lh.Funs.are_of(rt, Nt.Home.rt{}))) -> Linked(rt, n, ds, pl, ls, x):
  linked.of(rt, n, ds, pl, ls, x, r, Lw.walked(rt, n, ds))

# The source
# ----------
#
# In a function of the runtime no jump has a mark (Marks.on of ../../Link/proofs/rel.bend), and so its body is the plain one.

def instrs.rt(xs: List<&2, Cd.Instr>, +n: Re.Nums, +e: {Re.Marks.on(Re.Nums.marks(n)) == False{} : Bool}) -> {xs == Re.Instrs.here(n, xs) : List<&2, Cd.Instr>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Instr{+o, +x, +y, +a, +d}, +rest}:
      %Equal.sym(Bool, Re.Marks.on(Re.Nums.marks(n)), False{}, e) : {Con{Cd.Instr{o, x, y, a, d}, rest} == Con{Cd.Instr{Bg.Op.to(o, d, _), x, y, a, d}, Re.Instrs.here(n, rest)} : List<&2, Cd.Instr>}
      %Equal.sym(Ma.Op, Bg.Op.to(o, d, False{}), o, Ly.to.plain(d, o)) : {Con{Cd.Instr{o, x, y, a, d}, rest} == Con{Cd.Instr{_, x, y, a, d}, Re.Instrs.here(n, rest)} : List<&2, Cd.Instr>}
      Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, z => Con{Cd.Instr{o, x, y, a, d}, z}, rest, Re.Instrs.here(n, rest), instrs.rt(rest, n, e))

def out.rt(o: Cd.Out, +n: Re.Nums, +e: {Re.Marks.on(Re.Nums.marks(n)) == False{} : Bool}) -> {o == Re.Out.here(n, o) : Cd.Out}:
  match o:
    case Cd.Out{+k, +top, +xs}:
      Equal.cong(List<&2, Cd.Instr>, Cd.Out, z => Cd.Out{k, top, z}, xs, Re.Instrs.here(n, xs), instrs.rt(xs, n, e))

def off(g: Nt.Fn, +ms: Re.Marks(), o: T(Lh.Of(g, Nt.Home.rt{}))) -> {Re.Marks.on(Con{Re.Mark.at{g}, ms}) == False{} : Bool}:
  match g:
    case Nt.Fn.rt{_}:
      {==}
    case Nt.Fn.def{+s, +k, +u}:
      K.ff({Re.Marks.on(Con{Re.Mark.at{Nt.Fn.def{s, k, u}}, ms}) == False{} : Bool}, o)

def fun.rt(f: Nt.Fun, +pl: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn, +ms: Re.Marks(), o: T(Lh.Of(Lh.Fun.name(f), Nt.Home.rt{}))) -> {Cd.Fun.body(f) == Ly.Fun.here(Re.Nums{pl, ls, Con{Re.Mark.at{x}, ms}}, f) : Cd.Body}:
  match f:
    case Nt.Fun{+g, +k, +c}:
      +i = Cd.Ins.code(c, k, Cd.Out{0, k, Nil{}})
      +n = {Re.Nums{pl, ls, Con{Re.Mark.at{g}, ms}} : Re.Nums}
      Equal.cong(Cd.Out, Cd.Body, z => Cd.Out.body(z, g, k), i, Re.Out.here(n, i), out.rt(i, n, off(g, ms, o)))

def funs.rt(fs: List<&2, Nt.Fun>, +r: Bs(), +q: Bs(), +pl: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn, +ms: Re.Marks(), +o: T(Lh.Funs.are_of(fs, Nt.Home.rt{})), e: {r == q : Bs()}) ->
  {Bui.Funs.bodies(fs, r) == Ly.Funs.here(Re.Nums{pl, ls, Con{Re.Mark.at{x}, ms}}, fs, q) : Bs()}:
  match fs:
    case Nil{}:
      e
    case Con{+f, +rest}:
      +n = {Re.Nums{pl, ls, Con{Re.Mark.at{x}, ms}} : Re.Nums}
      %fun.rt(f, pl, ls, x, ms, K.and.l(Lh.Of(Lh.Fun.name(f), Nt.Home.rt{}), Lh.Funs.are_of(rest, Nt.Home.rt{}), o)) : {Con{Cd.Fun.body(f), Bui.Funs.bodies(rest, r)} == Con{_, Ly.Funs.here(n, rest, q)} : Bs()}
      Equal.cong(Bs(), Bs(), z => Con{Cd.Fun.body(f), z}, Bui.Funs.bodies(rest, r), Ly.Funs.here(n, rest, q), funs.rt(rest, r, q, pl, ls, x, ms, K.and.r(Lh.Of(Lh.Fun.name(f), Nt.Home.rt{}), Lh.Funs.are_of(rest, Nt.Home.rt{}), o), e))

# the source of the program with the homes hs: the runtime, the start, and the functions of each home with the new ones
def Source(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Rp.Source:
  Rp.Source{rt, Sl.Home.funs(~Tune.limits(), Lw.Start(n, ds)), Ls.Parts.both(Lw.Homes.parts(hs, n, ds))}

# LAW: the plain bodies of `linked` are those that the link says for this source
def source(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +pl: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn, +ms: Re.Marks(), +r: T(Lh.Funs.are_of(rt, Nt.Home.rt{})), +ok: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs)) ->
  {Lb.Homes.plain(Plain(rt, n, ds, hs)) == Ly.Source.here(Re.Nums{pl, ls, Con{Re.Mark.at{x}, ms}}, Source(rt, n, ds, hs)) : Bs()}:
  +kn = Bd.Known.of(~Tune.limits(), n, ds)
  +ps = Lw.Homes.parts(hs, n, ds)
  +ss = Sl.Home.funs(~Tune.limits(), Lw.Start(n, ds))
  +m = {Re.Nums{pl, ls, Con{Re.Mark.at{x}, ms}} : Re.Nums}
  +o = {(%P.start.same(~Tune.limits(), kn) : T(Lh.Funs.are_of(_, Nt.Home.rt{})); funs.of(Bd.Start.funs(kn), Nt.Home.rt{}, Fs.Prog.start(), Md.start.named(kn))) : T(Lh.Funs.are_of(ss, Nt.Home.rt{}))}
  %funs.rt(rt, Bui.Funs.bodies(ss, Nil{}), Ly.Funs.here(m, ss, Nil{}), pl, ls, x, ms, r, funs.rt(ss, Nil{}, Nil{}, pl, ls, x, ms, o, {==})) :
    {Lb.Homes.plain(Plain(rt, n, ds, hs)) == Ly.Parts.here(m, Ls.Parts.both(ps), _) : Bs()}
  Ls.parts(ps, Wp.Start.of(rt, Lw.Start(n, ds)), pl, ls, x, ms, W.parts.named(~Tune.limits(), hs, n, ds, K.and.l(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(~Tune.limits(), n, ds, hs), Bd.Defs.of(ds)), ok)))
