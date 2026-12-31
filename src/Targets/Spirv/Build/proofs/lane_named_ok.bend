# The blocks of a program with its new blocks are well formed
# ==========================================================
#
# Fs.Blocks.are_ok asks that a block fits, and that its jumps go to blocks that take so many values. An old block is found as before (keep). A new one jumps where its old one does: a name with an entry is that of a frame
# (./hoist_table.bend), and nobody jumps to a frame. That the new blocks fit does not follow from the old ones: it is a premise (Fits).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sam
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../group.bend as Gb
import ./hoist_table.bend as Ta
import ./lanes_names.bend as On
import ./lane_named.bend as Ld
import ./lane_named_both.bend as Lb
import ./lane_named_sel.bend as Se

def Bs() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def May() -> Data:
  Maybe<&2, Fl.Block>

# the parts with their new blocks
def News(ps: Pts()) -> Pts():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{h, +bs}, rest}:
      Con{Fs.Part{h, Se.Both(bs, Gb.Blocks.hoists(bs))}, News(rest)}

# what is asked of the program without new blocks
def Good(+st: Bs(), +ps: Pts()) -> Data:
  K.P2(F.Named(st, ps), F.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps}))))

def Old(+st: Bs(), +ps: Pts()) -> Bs():
  Fs.Prog.blocks(Fs.Prog{st, ps})

def All(+st: Bs(), +ps: Pts()) -> Bs():
  Fs.Prog.blocks(Fs.Prog{st, News(ps)})

# An old block is found
# ---------------------

def or.keep(m: May(), +a: May(), +n: May(), +r: May(), +x: Fl.Block, +e: {a == m : May()}, h: {Maybe.or(&2, Fl.Block, m, n) == Some{x} : May()}, k: {n == Some{x} : May()} -> {r == Some{x} : May()}) -> {Maybe.or(&2, Fl.Block, m, r) == Some{x} : May()}:
  match m:
    case Some{+y}:
      h
    case None{}:
      k(h)

def fn.of(f: Nt.Fn) -> {f == Nt.Home.fn(Fo.Fn.home(f), Fo.Fn.num(f)) : Nt.Fn}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

# the blocks of h have no name of another home
def ofs.miss(q: Bool, +b: Fl.Block, +h: Nt.Home, +f: Nt.Fn, +e: {Fl.Block.is_at(b, f) == q : Bool}, o: F.T(Ld.Of(b, h)), no: {Nt.Home.is_eq(h, Fo.Fn.home(f)) == False{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Nt.Home.is_eq(h, Fo.Fn.home(f)), False{}, Equal.sym(Bool, Nt.Home.is_eq(h, Fo.Fn.home(f)), True{}, (%F.at.name(b, f, e) : F.T(Nt.Home.is_eq(h, Fo.Fn.home(_))); o)), no)

def ofs.none(bs: Bs(), +h: Nt.Home, +f: Nt.Fn, +o: F.T(Ld.Ofs(bs, h)), +no: {Nt.Home.is_eq(h, Fo.Fn.home(f)) == False{} : Bool}) -> {Fl.Block.find(bs, f) == None{} : May()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Bool, Fl.Block.is_at(b, f), False{}, ofs.miss(Fl.Block.is_at(b, f), b, h, f, {==}, K.and.l(Ld.Of(b, h), Ld.Ofs(rest, h), o), no)) : {Fl.Block.find.if(_, b, u => Fl.Block.find(rest, f)) == None{} : May()}
      ofs.none(rest, h, f, K.and.r(Ld.Of(b, h), Ld.Ofs(rest, h), o), no)

def home.not.if(q: Bool, +g: Nt.Home, +h: Nt.Home, +e: {Nt.Home.is_eq(h, g) == q : Bool}, n: F.T(Bool.not(Nt.Home.is_eq(g, h)))) -> F.T(Bool.not(q)):
  match q:
    case False{}:
      {==}
    case True{}:
      K.ff(F.T(Bool.not(True{})), (%Sam.home.refl(g) : F.T(Bool.not(_)); (%Sam.home.eq(h, g, e) : F.T(Bool.not(Nt.Home.is_eq(g, _))); n)))

def home.not(+h: Nt.Home, +g: Nt.Home, n: F.T(Bool.not(Nt.Home.is_eq(g, h)))) -> F.T(Bool.not(Nt.Home.is_eq(h, g))):
  home.not.if(Nt.Home.is_eq(h, g), g, h, {==}, n)

# the parts behind have no block of h
def rest.apart(ps: Pts(), +h: Nt.Home, +n: F.T(Fs.Parts.are_named(ps)), +no: F.T(Bool.not(Fs.Parts.has(ps, h)))) -> F.T(Fo.Apart(Fs.Parts.blocks(ps), h)):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      Fo.apart.app(bs, Fs.Parts.blocks(rest), h, Fo.apart.of(bs, g, 0n, Fo.named.of(g, bs, rest, n), h, home.not(h, g, Fo.or.no.l(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), no))), rest.apart(rest, h, Fo.named.rest(g, bs, rest, n), Fo.or.no.r(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), no)))

def rest.home(q: Bool, +rs: Bs(), +h: Nt.Home, +f: Nt.Fn, +x: Fl.Block, +a: F.T(Fo.Apart(rs, h)), +e: {Fl.Block.find(rs, f) == Some{x} : May()}, +g: {Nt.Home.is_eq(h, Fo.Fn.home(f)) == q : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      +n = {(%Equal.sym(Nt.Fn, f, Nt.Home.fn(Fo.Fn.home(f), Fo.Fn.num(f)), fn.of(f)) : {Fl.Block.find(rs, _) == None{} : May()}; (%Sam.home.eq(h, Fo.Fn.home(f), g) : {Fl.Block.find(rs, Nt.Home.fn(_, Fo.Fn.num(f))) == None{} : May()}; Fo.find.none(rs, h, Fo.Fn.num(f), a))) : {Fl.Block.find(rs, f) == None{} : May()}}
      K.none.some(Fl.Block, {True{} == False{} : Bool}, x, Equal.trans(May(), None{}, Fl.Block.find(rs, f), Some{x}, Equal.sym(May(), Fl.Block.find(rs, f), None{}, n), e))

def part.keep(+bs: Bs(), +ns: Bs(), +rs: Bs(), +qs: Bs(), +h: Nt.Home, +f: Nt.Fn, +x: Fl.Block, +o: F.T(Ld.Ofs(ns, h)), +a: F.T(Fo.Apart(rs, h)), +e: {Fl.Block.find(rs, f) == Some{x} : May()}, k: {Fl.Block.find(qs, f) == Some{x} : May()}) -> {Fl.Block.find(On.On(ns, qs), f) == Some{x} : May()}:
  Equal.trans(May(), Fl.Block.find(On.On(ns, qs), f), Maybe.or(&2, Fl.Block, Fl.Block.find(ns, f), Fl.Block.find(qs, f)), Some{x}, F.block.app(ns, qs, f),
    Equal.trans(May(), Maybe.or(&2, Fl.Block, Fl.Block.find(ns, f), Fl.Block.find(qs, f)), Fl.Block.find(qs, f), Some{x}, Fo.or.none(Fl.Block, Fl.Block.find(ns, f), Fl.Block.find(qs, f), ofs.none(ns, h, f, o, rest.home(Nt.Home.is_eq(h, Fo.Fn.home(f)), rs, h, f, x, a, e, {==}))), k))

def parts.keep(ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +n: F.T(Fs.Parts.are_named(ps)), +e: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : May()}) -> {Fl.Block.find(Fs.Parts.blocks(News(ps)), f) == Some{x} : May()}:
  match ps:
    case Nil{}:
      K.none.some(Fl.Block, {Fl.Block.find(Nil{}, f) == Some{x} : May()}, x, e)
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t = Gb.Blocks.hoists(bs)
      +ns = Gb.Blocks.early(bs, t)
      +rs = Fs.Parts.blocks(rest)
      +qs = Fs.Parts.blocks(News(rest))
      %Equal.sym(Bs(), On.On(On.On(bs, ns), qs), On.On(bs, On.On(ns, qs)), K.app.assoc(Fl.Block, bs, ns, qs)) : {Fl.Block.find(_, f) == Some{x} : May()}
      %Equal.sym(May(), Fl.Block.find(On.On(bs, On.On(ns, qs)), f), Maybe.or(&2, Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(On.On(ns, qs), f)), F.block.app(bs, On.On(ns, qs), f)) : {_ == Some{x} : May()}
      or.keep(Fl.Block.find(bs, f), Fl.Block.find(bs, f), Fl.Block.find(rs, f), Fl.Block.find(On.On(ns, qs), f), x, {==}, (%F.block.app(bs, rs, f) : {_ == Some{x} : May()}; e),
        +e2 => part.keep(bs, ns, rs, qs, h, f, x, Lb.news.ofs(bs, t, h, 0n, Fo.named.of(h, bs, rest, n), Fo.named.rt(h, bs, rest, n)), rest.apart(rest, h, Fo.named.rest(h, bs, rest, n), Fo.named.no(h, bs, rest, n)), e2, parts.keep(rest, f, x, Fo.named.rest(h, bs, rest, n), e2)))

def keep(+st: Bs(), +ps: Pts(), +f: Nt.Fn, +x: Fl.Block, g: Good(st, ps), +e: {Fl.Block.find(Old(st, ps), f) == Some{x} : May()}) -> {Fl.Block.find(All(st, ps), f) == Some{x} : May()}:
  ((_, +n), _) = g
  +pre = Fo.Pre(st)
  %Fo.pre.eq(st, News(ps)) : {Fl.Block.find(_, f) == Some{x} : May()}
  %Equal.sym(May(), Fl.Block.find(On.On(pre, Fs.Parts.blocks(News(ps))), f), Maybe.or(&2, Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(Fs.Parts.blocks(News(ps)), f)), F.block.app(pre, Fs.Parts.blocks(News(ps)), f)) : {_ == Some{x} : May()}
  or.keep(Fl.Block.find(pre, f), Fl.Block.find(pre, f), Fl.Block.find(Fs.Parts.blocks(ps), f), Fl.Block.find(Fs.Parts.blocks(News(ps)), f), x, {==},
    (%F.block.app(pre, Fs.Parts.blocks(ps), f) : {_ == Some{x} : May()}; (%Equal.sym(Bs(), On.On(pre, Fs.Parts.blocks(ps)), Old(st, ps), Fo.pre.eq(st, ps)) : {Fl.Block.find(_, f) == Some{x} : May()}; e)), +e2 => parts.keep(ps, f, x, n, e2))

# The jumps of the old blocks
# ---------------------------

def take.if(m: May(), +f: Nt.Fn, +n: Nat, +st: Bs(), +ps: Pts(), +g: Good(st, ps), +e: {Fl.Block.find(Old(st, ps), f) == m : May()}, +j: F.T(Fs.Block.takes(Fl.Block.find(Old(st, ps), f), n))) -> F.T(Fs.Block.takes(Fl.Block.find(All(st, ps), f), n)):
  match m:
    case None{}:
      K.ff(F.T(Fs.Block.takes(Fl.Block.find(All(st, ps), f), n)), (%e : F.T(Fs.Block.takes(_, n)); j))
    case Some{+x}:
      %Equal.sym(May(), Fl.Block.find(All(st, ps), f), Some{x}, keep(st, ps, f, x, g, e)) : F.T(Fs.Block.takes(_, n))
      (%e : F.T(Fs.Block.takes(_, n)); j)

def code.keep(c: Fl.Code, +st: Bs(), +ps: Pts(), +g: Good(st, ps), +j: F.T(Fs.Code.jumps(c, Old(st, ps)))) -> F.T(Fs.Code.jumps(c, All(st, ps))):
  match c:
    case Fl.Code.op{+x0, +x1}:
      code.keep(x1, st, ps, g, j)
    case Fl.Code.push{+x0, +x1, +x2}:
      code.keep(x2, st, ps, g, j)
    case Fl.Code.open{+x0, +x1}:
      code.keep(x1, st, ps, g, j)
    case Fl.Code.split{+x0, +x1, +x2}:
      code.keep(x2, st, ps, g, j)
    case Fl.Code.unpair{+x0, +x1}:
      code.keep(x1, st, ps, g, j)
    case Fl.Code.pair{+x0, +x1, +x2}:
      code.keep(x2, st, ps, g, j)
    case Fl.Code.data{+x0, +x1}:
      code.keep(x1, st, ps, g, j)
    case Fl.Code.rfl{+x0, +x1}:
      code.keep(x1, st, ps, g, j)
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      K.and.i(Fs.Code.jumps(x2, All(st, ps)), Fs.Code.jumps(x3, All(st, ps)), code.keep(x2, st, ps, g, K.and.l(Fs.Code.jumps(x2, Old(st, ps)), Fs.Code.jumps(x3, Old(st, ps)), j)), code.keep(x3, st, ps, g, K.and.r(Fs.Code.jumps(x2, Old(st, ps)), Fs.Code.jumps(x3, Old(st, ps)), j)))
    case Fl.Code.norm{+x0, +x1}:
      code.keep(x1, st, ps, g, j)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.and.i(Fs.Code.jumps(x3, All(st, ps)) && Fs.Code.jumps(x4, All(st, ps)), Fs.Code.jumps(x5, All(st, ps)), K.and.i(Fs.Code.jumps(x3, All(st, ps)), Fs.Code.jumps(x4, All(st, ps)), code.keep(x3, st, ps, g, K.and.l(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), K.and.l(Fs.Code.jumps(x3, Old(st, ps)) && Fs.Code.jumps(x4, Old(st, ps)), Fs.Code.jumps(x5, Old(st, ps)), j))), code.keep(x4, st, ps, g, K.and.r(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), K.and.l(Fs.Code.jumps(x3, Old(st, ps)) && Fs.Code.jumps(x4, Old(st, ps)), Fs.Code.jumps(x5, Old(st, ps)), j)))), code.keep(x5, st, ps, g, K.and.r(Fs.Code.jumps(x3, Old(st, ps)) && Fs.Code.jumps(x4, Old(st, ps)), Fs.Code.jumps(x5, Old(st, ps)), j)))
    case Fl.Code.more{+x0, +x1, +x2}:
      K.and.i(Fs.Code.jumps(x1, All(st, ps)), Fs.Code.jumps(x2, All(st, ps)), code.keep(x1, st, ps, g, K.and.l(Fs.Code.jumps(x1, Old(st, ps)), Fs.Code.jumps(x2, Old(st, ps)), j)), code.keep(x2, st, ps, g, K.and.r(Fs.Code.jumps(x1, Old(st, ps)), Fs.Code.jumps(x2, Old(st, ps)), j)))
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      K.and.i(Fs.Code.jumps(x2, All(st, ps)), Fs.Code.jumps(x3, All(st, ps)), code.keep(x2, st, ps, g, K.and.l(Fs.Code.jumps(x2, Old(st, ps)), Fs.Code.jumps(x3, Old(st, ps)), j)), code.keep(x3, st, ps, g, K.and.r(Fs.Code.jumps(x2, Old(st, ps)), Fs.Code.jumps(x3, Old(st, ps)), j)))
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      K.and.i(Fs.Code.jumps(x3, All(st, ps)), Fs.Code.jumps(x4, All(st, ps)), code.keep(x3, st, ps, g, K.and.l(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), j)), code.keep(x4, st, ps, g, K.and.r(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), j)))
    case Fl.Code.len{+x0, +x1, +x2}:
      K.and.i(Fs.Code.jumps(x1, All(st, ps)), Fs.Code.jumps(x2, All(st, ps)), code.keep(x1, st, ps, g, K.and.l(Fs.Code.jumps(x1, Old(st, ps)), Fs.Code.jumps(x2, Old(st, ps)), j)), code.keep(x2, st, ps, g, K.and.r(Fs.Code.jumps(x1, Old(st, ps)), Fs.Code.jumps(x2, Old(st, ps)), j)))
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      K.and.i(Fs.Code.jumps(x3, All(st, ps)), Fs.Code.jumps(x4, All(st, ps)), code.keep(x3, st, ps, g, K.and.l(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), j)), code.keep(x4, st, ps, g, K.and.r(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), j)))
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.and.i(Fs.Code.jumps(x4, All(st, ps)), Fs.Code.jumps(x5, All(st, ps)), code.keep(x4, st, ps, g, K.and.l(Fs.Code.jumps(x4, Old(st, ps)), Fs.Code.jumps(x5, Old(st, ps)), j)), code.keep(x5, st, ps, g, K.and.r(Fs.Code.jumps(x4, Old(st, ps)), Fs.Code.jumps(x5, Old(st, ps)), j)))
    case Fl.Code.ret{+x0}:
      {==}
    case Fl.Code.eval{+x0}:
      {==}
    case Fl.Code.app{+x0, +x1, +x2}:
      {==}
    case Fl.Code.apply{+x0, +x1, +x2}:
      {==}
    case Fl.Code.jump{+x0, +x1}:
      take.if(Fl.Block.find(Old(st, ps), x0), x0, List.length(&2, Fl.Atom, x1), st, ps, g, {==}, j)
    case Fl.Code.min{+x0, +x1}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def block.keep(b: Fl.Block, +st: Bs(), +ps: Pts(), +g: Good(st, ps), +j: F.T(Fs.Block.is_ok(b, Old(st, ps)))) -> F.T(Fs.Block.is_ok(b, All(st, ps))):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      +b0 = {Fl.Block{f, w, n, c} : Fl.Block}
      +a = Fl.Block.fits(b0, Fs.Room.most())
      K.and.i(a, Fs.Code.jumps(c, All(st, ps)), K.and.l(a, Fs.Code.jumps(c, Old(st, ps)), j), code.keep(c, st, ps, g, K.and.r(a, Fs.Code.jumps(c, Old(st, ps)), j)))

def blocks.keep(bs: Bs(), +st: Bs(), +ps: Pts(), +g: Good(st, ps), +j: F.T(Fs.Blocks.are_ok(bs, Old(st, ps)))) -> F.T(Fs.Blocks.are_ok(bs, All(st, ps))):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +a = Fs.Block.is_ok(b, Old(st, ps))
      +r = Fs.Blocks.are_ok(rest, Old(st, ps))
      K.and.i(Fs.Block.is_ok(b, All(st, ps)), Fs.Blocks.are_ok(rest, All(st, ps)), block.keep(b, st, ps, g, K.and.l(a, r, j)), blocks.keep(rest, st, ps, g, K.and.r(a, r, j)))

# The jumps of the new ones
# -------------------------

# where the home h with the blocks bs is in the program: no block before it is of h
def Lies(+bs: Bs(), +h: Nt.Home, +st: Bs(), +ps: Pts()) -> Data:
  Sigma<&2, &2, Bs(), +pre => Sigma<&2, &2, Bs(), +post => K.P2({Old(st, ps) == On.On(pre, On.On(bs, post)) : Bs()}, K.P2(F.T(Fo.Apart(pre, h)), F.T(Fs.Blocks.are_of(bs, h, 0n))))>>

def Frame.not(b: Fl.Block, +n: Nat, +x: Gb.Hoist, e: {Ta.Start(b) == Some{x} : Maybe<&2, Gb.Hoist>}) -> {Fs.Block.takes(Some{b}, n) == False{} : Bool}:
  match b:
    case Fl.Block{_, Fl.Way.run{}, +m, _}:
      K.none.some(Gb.Hoist, {Nat.is_eq(m, n) == False{} : Bool}, x, e)
    case Fl.Block{_, Fl.Way.fun{_}, _, _}:
      {==}
    case Fl.Block{_, Fl.Way.exp{}, _, _}:
      {==}
    case Fl.Block{_, Fl.Way.frame{}, _, _}:
      {==}

# a block of h is the one that the program has
def lies.find(+bs: Bs(), +h: Nt.Home, +st: Bs(), +ps: Pts(), +u: Nat, +x: Fl.Block, w: Lies(bs, h, st, ps), +e: {Fl.Block.find(bs, Nt.Home.fn(h, u)) == Some{x} : May()}) -> {Fl.Block.find(Old(st, ps), Nt.Home.fn(h, u)) == Some{x} : May()}:
  (+pre, w1) = w
  (+post, w2) = w1
  (+eq, (+a, _)) = w2
  +f = Nt.Home.fn(h, u)
  +r = On.On(bs, post)
  %Equal.sym(Bs(), Old(st, ps), On.On(pre, r), eq) : {Fl.Block.find(_, f) == Some{x} : May()}
  Equal.trans(May(), Fl.Block.find(On.On(pre, r), f), Maybe.or(&2, Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(r, f)), Some{x}, F.block.app(pre, r, f),
    Equal.trans(May(), Maybe.or(&2, Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(r, f)), Fl.Block.find(r, f), Some{x}, Fo.or.none(Fl.Block, Fl.Block.find(pre, f), Fl.Block.find(r, f), Fo.find.none(pre, h, u, a)),
      Equal.trans(May(), Fl.Block.find(r, f), Maybe.or(&2, Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(post, f)), Some{x}, F.block.app(bs, post, f), Fo.or.some(Fl.Block, Fl.Block.find(bs, f), Fl.Block.find(post, f), x, e))))

# the home of a block that is found
def home.if(q: Bool, +b: Fl.Block, +rest: May(), +f: Nt.Fn, +h: Nt.Home, +x: Fl.Block, +e: {Fl.Block.is_at(b, f) == q : Bool}, +o: F.T(Ld.Of(b, h)), g: {Fl.Block.find.if(q, b, u => rest) == Some{x} : May()}, k: {rest == Some{x} : May()} -> {h == Fo.Fn.home(f) : Nt.Home}) -> {h == Fo.Fn.home(f) : Nt.Home}:
  match q:
    case True{}:
      %F.at.name(b, f, e) : {h == Fo.Fn.home(_) : Nt.Home}
      Sam.home.eq(h, Fo.Fn.home(F.Name.of(b)), o)
    case False{}:
      k(g)

def found.home(bs: Bs(), +f: Nt.Fn, +h: Nt.Home, +x: Fl.Block, +o: F.T(Ld.Ofs(bs, h)), e: {Fl.Block.find(bs, f) == Some{x} : May()}) -> {h == Fo.Fn.home(f) : Nt.Home}:
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, {h == Fo.Fn.home(f) : Nt.Home}, x, e)
    case Con{+b, +rest}:
      home.if(Fl.Block.is_at(b, f), b, Fl.Block.find(rest, f), f, h, x, {==}, K.and.l(Ld.Of(b, h), Ld.Ofs(rest, h), o), e, g => found.home(rest, f, h, x, K.and.r(Ld.Of(b, h), Ld.Ofs(rest, h), o), g))

def lies.of(+bs: Bs(), +h: Nt.Home, +st: Bs(), +ps: Pts(), w: Lies(bs, h, st, ps)) -> F.T(Fs.Blocks.are_of(bs, h, 0n)):
  (_, w1) = w
  (_, w2) = w1
  (_, (_, o)) = w2
  o

def lies.name(+bs: Bs(), +h: Nt.Home, +st: Bs(), +ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +w: Lies(bs, h, st, ps), +e: {Fl.Block.find(bs, f) == Some{x} : May()}) -> {Fl.Block.find(Old(st, ps), f) == Some{x} : May()}:
  +u = Fo.Fn.num(f)
  +q = {(%Equal.sym(Nt.Home, h, Fo.Fn.home(f), found.home(bs, f, h, x, Ld.ofs.home(bs, h, 0n, lies.of(bs, h, st, ps, w)), e)) : {f == Nt.Home.fn(_, u) : Nt.Fn}; fn.of(f)) : {f == Nt.Home.fn(h, u) : Nt.Fn}}
  %Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), q) : {Fl.Block.find(Old(st, ps), _) == Some{x} : May()}
  lies.find(bs, h, st, ps, u, x, w, (%q : {Fl.Block.find(bs, _) == Some{x} : May()}; e))

def entry.no(y: Gb.Hoist, +f: Nt.Fn, +n: Nat, +st: Bs(), +ps: Pts(), +bs: Bs(), +h: Nt.Home, +w: Lies(bs, h, st, ps), +j: F.T(Fs.Block.takes(Fl.Block.find(Old(st, ps), f), n)), e: K.P2({Ta.Hoist.name(y) == f : Nt.Fn}, Ta.Entry(bs, Ta.All(bs), y))) -> Empty:
  match y:
    case Gb.Hoist{+f0, +g, +as}:
      (+en, r) = e
      (+b, r1) = r
      (+eb, r2) = r1
      (es, _) = r2
      +fb = {lies.name(bs, h, st, ps, f, b, w, (%en : {Fl.Block.find(bs, _) == Some{b} : May()}; eb)) : {Fl.Block.find(Old(st, ps), f) == Some{b} : May()}}
      K.ff(Empty, Equal.trans(Bool, False{}, Fs.Block.takes(Some{b}, n), True{}, Equal.sym(Bool, Fs.Block.takes(Some{b}, n), False{}, Frame.not(b, n, Gb.Hoist{f0, g, as}, es)), (%fb : F.T(Fs.Block.takes(_, n)); j)))

def jump.if(m: Maybe<&2, Gb.Hoist>, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +t: Gb.Hoists(), +st: Bs(), +ps: Pts(), +g: Good(st, ps), +bs: Bs(), +h: Nt.Home, +w: Lies(bs, h, st, ps), +et: {Gb.Blocks.hoists(bs) == t : Gb.Hoists()}, +e: {Gb.Hoists.get(t, f) == m : Maybe<&2, Gb.Hoist>}, +j: F.T(Fs.Block.takes(Fl.Block.find(Old(st, ps), f), List.length(&2, Fl.Atom, as)))) -> F.T(Fs.Code.jumps(Gb.Hoist.jump(m, f, as), All(st, ps))):
  match m:
    case None{}:
      take.if(Fl.Block.find(Old(st, ps), f), f, List.length(&2, Fl.Atom, as), st, ps, g, {==}, j)
    case Some{+y}:
      Empty.absurd(F.T(Fs.Code.jumps(Gb.Hoist.jump(Some{y}, f, as), All(st, ps))), entry.no(y, f, List.length(&2, Fl.Atom, as), st, ps, bs, h, w, j, Ta.entry(bs, h, lies.of(bs, h, st, ps, w), f, y, (%Equal.sym(Gb.Hoists(), Gb.Blocks.hoists(bs), t, et) : {Gb.Hoists.get(_, f) == Some{y} : Maybe<&2, Gb.Hoist>}; e))))

def push.ok(m: Maybe<&2, Gb.Hoist>, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +all: Bs(), j: F.T(Fs.Code.jumps(c, all))) -> F.T(Fs.Code.jumps(Gb.Hoist.push(m, f, as, c), all)):
  match m:
    case None{}:
      j
    case Some{Gb.Hoist{_, _, _}}:
      j

def code.hoist(c: Fl.Code, +t: Gb.Hoists(), +st: Bs(), +ps: Pts(), +g: Good(st, ps), +bs: Bs(), +h: Nt.Home, +w: Lies(bs, h, st, ps), +et: {Gb.Blocks.hoists(bs) == t : Gb.Hoists()}, +j: F.T(Fs.Code.jumps(c, Old(st, ps)))) -> F.T(Fs.Code.jumps(Gb.Code.hoist(c, t), All(st, ps))):
  match c:
    case Fl.Code.op{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.push{+x0, +x1, +x2}:
      push.ok(Gb.Hoists.get(t, x0), x0, x1, Gb.Code.hoist(x2, t), All(st, ps), code.hoist(x2, t, st, ps, g, bs, h, w, et, j))
    case Fl.Code.open{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.split{+x0, +x1, +x2}:
      code.hoist(x2, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.unpair{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.pair{+x0, +x1, +x2}:
      code.hoist(x2, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.data{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.rfl{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x2, t), All(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x3, t), All(st, ps)), code.hoist(x2, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x2, Old(st, ps)), Fs.Code.jumps(x3, Old(st, ps)), j)), code.hoist(x3, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x2, Old(st, ps)), Fs.Code.jumps(x3, Old(st, ps)), j)))
    case Fl.Code.norm{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x3, t), All(st, ps)) && Fs.Code.jumps(Gb.Code.hoist(x4, t), All(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x5, t), All(st, ps)), K.and.i(Fs.Code.jumps(Gb.Code.hoist(x3, t), All(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x4, t), All(st, ps)), code.hoist(x3, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), K.and.l(Fs.Code.jumps(x3, Old(st, ps)) && Fs.Code.jumps(x4, Old(st, ps)), Fs.Code.jumps(x5, Old(st, ps)), j))), code.hoist(x4, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), K.and.l(Fs.Code.jumps(x3, Old(st, ps)) && Fs.Code.jumps(x4, Old(st, ps)), Fs.Code.jumps(x5, Old(st, ps)), j)))), code.hoist(x5, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x3, Old(st, ps)) && Fs.Code.jumps(x4, Old(st, ps)), Fs.Code.jumps(x5, Old(st, ps)), j)))
    case Fl.Code.more{+x0, +x1, +x2}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x1, t), All(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x2, t), All(st, ps)), code.hoist(x1, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x1, Old(st, ps)), Fs.Code.jumps(x2, Old(st, ps)), j)), code.hoist(x2, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x1, Old(st, ps)), Fs.Code.jumps(x2, Old(st, ps)), j)))
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x2, t), All(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x3, t), All(st, ps)), code.hoist(x2, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x2, Old(st, ps)), Fs.Code.jumps(x3, Old(st, ps)), j)), code.hoist(x3, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x2, Old(st, ps)), Fs.Code.jumps(x3, Old(st, ps)), j)))
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x3, t), All(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x4, t), All(st, ps)), code.hoist(x3, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), j)), code.hoist(x4, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), j)))
    case Fl.Code.len{+x0, +x1, +x2}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x1, t), All(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x2, t), All(st, ps)), code.hoist(x1, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x1, Old(st, ps)), Fs.Code.jumps(x2, Old(st, ps)), j)), code.hoist(x2, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x1, Old(st, ps)), Fs.Code.jumps(x2, Old(st, ps)), j)))
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x3, t), All(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x4, t), All(st, ps)), code.hoist(x3, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), j)), code.hoist(x4, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x3, Old(st, ps)), Fs.Code.jumps(x4, Old(st, ps)), j)))
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x4, t), All(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x5, t), All(st, ps)), code.hoist(x4, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x4, Old(st, ps)), Fs.Code.jumps(x5, Old(st, ps)), j)), code.hoist(x5, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x4, Old(st, ps)), Fs.Code.jumps(x5, Old(st, ps)), j)))
    case Fl.Code.ret{+x0}:
      {==}
    case Fl.Code.eval{+x0}:
      {==}
    case Fl.Code.app{+x0, +x1, +x2}:
      {==}
    case Fl.Code.apply{+x0, +x1, +x2}:
      {==}
    case Fl.Code.jump{+x0, +x1}:
      jump.if(Gb.Hoists.get(t, x0), x0, x1, t, st, ps, g, bs, h, w, et, {==}, j)
    case Fl.Code.min{+x0, +x1}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def body.some(c: Fl.Code, +x: Gb.Hoist, +all: Bs(), j: F.T(Fs.Code.jumps(c, all))) -> F.T(Fs.Code.jumps(Gb.Body.hoist(Fl.Way.frame{}, Some{x}, c), all)):
  match c:
    case Fl.Code.op{+x0, +x1}:
      j
    case Fl.Code.push{+x0, +x1, +x2}:
      j
    case Fl.Code.open{+x0, +x1}:
      j
    case Fl.Code.split{+x0, +x1, +x2}:
      j
    case Fl.Code.unpair{+x0, +x1}:
      j
    case Fl.Code.pair{+x0, +x1, +x2}:
      j
    case Fl.Code.data{+x0, +x1}:
      j
    case Fl.Code.rfl{+x0, +x1}:
      j
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      j
    case Fl.Code.norm{+x0, +x1}:
      j
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      j
    case Fl.Code.more{+x0, +x1, +x2}:
      j
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      j
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      j
    case Fl.Code.len{+x0, +x1, +x2}:
      j
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      j
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      j
    case Fl.Code.ret{+x0}:
      j
    case Fl.Code.eval{+x0}:
      j
    case Fl.Code.app{+x0, +x1, +x2}:
      j
    case Fl.Code.apply{+x0, +x1, +x2}:
      j
    case Fl.Code.jump{+x0, +x1}:
      j
    case Fl.Code.min{+x0, +x1}:
      j
    case Fl.Code.stuck{}:
      j

def body.ok(w: Fl.Way, m: Maybe<&2, Gb.Hoist>, +c: Fl.Code, +all: Bs(), j: F.T(Fs.Code.jumps(c, all))) -> F.T(Fs.Code.jumps(Gb.Body.hoist(w, m, c), all)):
  match w m:
    case Fl.Way.run{} _:
      j
    case Fl.Way.fun{_} _:
      j
    case Fl.Way.exp{} _:
      j
    case Fl.Way.frame{} None{}:
      j
    case Fl.Way.frame{} Some{+x}:
      body.some(c, x, all, j)

# The new blocks
# --------------

# STATEMENT of the premise: the blocks bs fit. No test of the compiler asks it of the new ones (handover/new_room.bend)
def Fit(bs: Bs()) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Fl.Block.fits(b, Fs.Room.most()) && Fit(rest)

def Fits(ps: Pts()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Fs.Part{_, +bs}, rest}:
      K.P2(F.T(Fit(Gb.Blocks.early(bs, Gb.Blocks.hoists(bs)))), Fits(rest))

def block.new(b: Fl.Block, +t: Gb.Hoists(), +st: Bs(), +ps: Pts(), +g: Good(st, ps), +bs: Bs(), +h: Nt.Home, +w: Lies(bs, h, st, ps), +et: {Gb.Blocks.hoists(bs) == t : Gb.Hoists()}, +j: F.T(Fs.Block.is_ok(b, Old(st, ps)))) -> F.T(Fs.Block.jumps(Gb.Block.hoist(b, t), All(st, ps))):
  match b:
    case Fl.Block{+f, +v, +n, +c}:
      +m = Gb.Hoists.get(t, f)
      code.hoist(Gb.Body.hoist(v, m, c), t, st, ps, g, bs, h, w, et, body.ok(v, m, c, Old(st, ps), K.and.r(Fl.Block.fits(Fl.Block{f, v, n, c}, Fs.Room.most()), Fs.Code.jumps(c, Old(st, ps)), j)))

def more(+b: Fl.Block, +r: Bs(), +all: Bs(), +j: F.T(Fs.Block.jumps(b, all)), +f: F.T(Fl.Block.fits(b, Fs.Room.most()) && Fit(r)), k: F.T(Fit(r)) -> F.T(Fs.Blocks.are_ok(r, all))) -> F.T(Fs.Blocks.are_ok(Con{b, r}, all)):
  +p = Fl.Block.fits(b, Fs.Room.most())
  K.and.i(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(r, all), K.and.i(p, Fs.Block.jumps(b, all), K.and.l(p, Fit(r), f), j), k(K.and.r(p, Fit(r), f)))

def add.ok(e: Gb.Early, +b: Fl.Block, +t: Gb.Hoists(), +r: Bs(), +all: Bs(), +j: F.T(Fs.Block.jumps(Gb.Block.hoist(b, t), all)), f: F.T(Fit(Gb.Blocks.add(e, b, t, r))), k: F.T(Fit(r)) -> F.T(Fs.Blocks.are_ok(r, all))) -> F.T(Fs.Blocks.are_ok(Gb.Blocks.add(e, b, t, r), all)):
  match e:
    case Gb.Early.none{}:
      k(f)
    case Gb.Early.frame{}:
      more(Gb.Block.hoist(b, t), r, all, j, f, k)
    case Gb.Early.block{}:
      more(Gb.Block.hoist(b, t), r, all, j, f, k)

def news.ok(cs: Bs(), +t: Gb.Hoists(), +st: Bs(), +ps: Pts(), +g: Good(st, ps), +bs: Bs(), +h: Nt.Home, +w: Lies(bs, h, st, ps), +et: {Gb.Blocks.hoists(bs) == t : Gb.Hoists()}, +j: F.T(Fs.Blocks.are_ok(cs, Old(st, ps))), +f: F.T(Fit(Gb.Blocks.early(cs, t)))) -> F.T(Fs.Blocks.are_ok(Gb.Blocks.early(cs, t), All(st, ps))):
  match cs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +a = Fs.Block.is_ok(b, Old(st, ps))
      +r = Fs.Blocks.are_ok(rest, Old(st, ps))
      add.ok(Gb.Block.early(b, t), b, t, Gb.Blocks.early(rest, t), All(st, ps), block.new(b, t, st, ps, g, bs, h, w, et, K.and.l(a, r, j)), f, +f2 => news.ok(rest, t, st, ps, g, bs, h, w, et, K.and.r(a, r, j), f2))

# All parts
# ---------

def ok.app(xs: Bs(), +ys: Bs(), +all: Bs(), +a: F.T(Fs.Blocks.are_ok(xs, all)), +b: F.T(Fs.Blocks.are_ok(ys, all))) -> F.T(Fs.Blocks.are_ok(On.On(xs, ys), all)):
  match xs:
    case Nil{}:
      b
    case Con{+x, +rest}:
      +p = Fs.Block.is_ok(x, all)
      +q = Fs.Blocks.are_ok(rest, all)
      K.and.i(p, Fs.Blocks.are_ok(On.On(rest, ys), all), K.and.l(p, q, a), ok.app(rest, ys, all, K.and.r(p, q, a), b))

def ok.l(xs: Bs(), +ys: Bs(), +all: Bs(), +a: F.T(Fs.Blocks.are_ok(On.On(xs, ys), all))) -> F.T(Fs.Blocks.are_ok(xs, all)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +p = Fs.Block.is_ok(x, all)
      +q = Fs.Blocks.are_ok(On.On(rest, ys), all)
      K.and.i(p, Fs.Blocks.are_ok(rest, all), K.and.l(p, q, a), ok.l(rest, ys, all, K.and.r(p, q, a)))

def ok.r(xs: Bs(), +ys: Bs(), +all: Bs(), +a: F.T(Fs.Blocks.are_ok(On.On(xs, ys), all))) -> F.T(Fs.Blocks.are_ok(ys, all)):
  match xs:
    case Nil{}:
      a
    case Con{+x, +rest}:
      ok.r(rest, ys, all, K.and.r(Fs.Block.is_ok(x, all), Fs.Blocks.are_ok(On.On(rest, ys), all), a))

def parts.ok(qs: Pts(), +pre: Bs(), +st: Bs(), +ps: Pts(), +g: Good(st, ps), +n: F.T(Fs.Parts.are_named(qs)), fr: Fo.Free(pre, qs), +eq: {Old(st, ps) == On.On(pre, Fs.Parts.blocks(qs)) : Bs()}, +j: F.T(Fs.Blocks.are_ok(Fs.Parts.blocks(qs), Old(st, ps))), f: Fits(qs)) -> F.T(Fs.Blocks.are_ok(Fs.Parts.blocks(News(qs)), All(st, ps))):
  match qs fr f:
    case Nil{} _ _:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest} Tuple{+a, c} Tuple{+f1, f2}:
      +rs = Fs.Parts.blocks(rest)
      +t = Gb.Blocks.hoists(bs)
      +o = Fo.named.of(h, bs, rest, n)
      +jb = ok.l(bs, rs, Old(st, ps), j)
      ok.app(Se.Both(bs, t), Fs.Parts.blocks(News(rest)), All(st, ps),
        ok.app(bs, Gb.Blocks.early(bs, t), All(st, ps), blocks.keep(bs, st, ps, g, jb), news.ok(bs, t, st, ps, g, bs, h, (pre, (rs, (eq, (a, o)))), {==}, jb, f1)),
        parts.ok(rest, On.On(pre, bs), st, ps, g, Fo.named.rest(h, bs, rest, n), Fo.free.app(rest, pre, bs, h, o, Fo.named.no(h, bs, rest, n), c),
          Equal.trans(Bs(), Old(st, ps), On.On(pre, On.On(bs, rs)), On.On(On.On(pre, bs), rs), eq, Equal.sym(Bs(), On.On(On.On(pre, bs), rs), On.On(pre, On.On(bs, rs)), K.app.assoc(Fl.Block, pre, bs, rs))), ok.r(bs, rs, Old(st, ps), j), f2))

# LEMMA
def ok(+st: Bs(), +ps: Pts(), +g: Good(st, ps), f: Fits(ps)) -> F.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(News(ps))), All(st, ps))):
  ((+a, +n), +j) = g
  +bs = Fs.Parts.blocks(ps)
  ok.app(st, Fs.Parts.blocks(News(ps)), All(st, ps), blocks.keep(st, st, ps, g, ok.l(st, bs, Old(st, ps), j)),
    parts.ok(ps, Fo.Pre(st), st, ps, g, n, Fo.pre.free(ps, st, a, n), Equal.sym(Bs(), On.On(Fo.Pre(st), bs), Old(st, ps), Fo.pre.eq(st, ps)), ok.r(st, bs, Old(st, ps), j), f))
