# The words of a call fit into a frame
# ====================================
#
# A call hands over as many words as the function of its block takes. Each function of the module has its words in a frame (BodiesLocalsLe in ProgEnv of ../../Link/proofs/contracts.bend), and a frame has top words.
# LEMMA wide: so the words of each call are at most top, or the call itself is wrong. Only a block that runs (Fl.Way.run) takes more than 4 words, and a frame has 8 or more.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/ins_step.bend as Is
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ./lane_funs.bend as Lf
import ./lane_next.bend as Nx
import ./lanes_homes.bend as Lh
import ./lanes_now.bend as N
import ./lanes_program.bend as Pr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw

def Fns() -> Data:
  List<&2, Nt.Fun>

def Bls() -> Data:
  List<&2, Fl.Block>

# a function of fs takes k words or more
def Takes(+fs: Fns(), +k: Nat) -> Data:
  {Nt.Fun.any_takes(fs, k) == True{} : Bool}

# Lists of functions
# ------------------

def or.r(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.l(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({Bool.or(False{}, b) == True{} : Bool}, h)

def or.in(a: Bool, +b: Bool, +c: Bool, h: {Bool.or(a, b) == True{} : Bool}, next: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      next(h)

def left(as: Fns(), +bs: Fns(), +k: Nat, h: Takes(as, k)) -> Takes(List.append(&2, Nt.Fun, as, bs), k):
  match as:
    case Nil{}:
      K.ff(Takes(List.append(&2, Nt.Fun, Nil{}, bs), k), h)
    case Con{Nt.Fun{+g, +m, +c}, +rest}:
      or.in(Nat.is_le(k, m), Nt.Fun.any_takes(rest, k), Nt.Fun.any_takes(List.append(&2, Nt.Fun, rest, bs), k), h, z => left(rest, bs, k, z))

def right(as: Fns(), +bs: Fns(), +k: Nat, h: Takes(bs, k)) -> Takes(List.append(&2, Nt.Fun, as, bs), k):
  match as:
    case Nil{}:
      h
    case Con{Nt.Fun{+g, +m, +c}, +rest}:
      or.r(Nat.is_le(k, m), Nt.Fun.any_takes(List.append(&2, Nt.Fun, rest, bs), k), right(rest, bs, k, h))

# the words that the function g takes
def Words(g: Nt.Fun) -> Nat:
  match g:
    case Nt.Fun{_, n, _}:
      n

def head(d: Nt.Fun, +rest: Fns(), +g: Nt.Fun, +e: {Some{d} == Some{g} : Maybe<&2, Nt.Fun>}) -> Takes(Con{d, rest}, Words(g)):
  match d:
    case Nt.Fun{+f, +m, +c}:
      %K.some.inj(Nt.Fun, Nt.Fun{f, m, c}, g, e) : Takes(Con{Nt.Fun{f, m, c}, rest}, Words(_))
      or.l(Nat.is_le(m, m), Nt.Fun.any_takes(rest, m), K.le.refl(m))

def later(d: Nt.Fun, +rest: Fns(), +k: Nat, h: Takes(rest, k)) -> Takes(Con{d, rest}, k):
  match d:
    case Nt.Fun{+f, +m, +c}:
      or.r(Nat.is_le(k, m), Nt.Fun.any_takes(rest, k), h)

def find.if(b: Bool, +d: Nt.Fun, +rest: Fns(), +f: Nt.Fn, +g: Nt.Fun, +e: {Nt.Fun.find.if(b, d, _ => Nt.Fun.find(rest, f)) == Some{g} : Maybe<&2, Nt.Fun>}, next: {Nt.Fun.find(rest, f) == Some{g} : Maybe<&2, Nt.Fun>} -> Takes(rest, Words(g))) -> Takes(Con{d, rest}, Words(g)):
  match b:
    case True{}:
      head(d, rest, g, e)
    case False{}:
      later(d, rest, Words(g), next(e))

def find(fs: Fns(), +f: Nt.Fn, +g: Nt.Fun, +e: {Nt.Fun.find(fs, f) == Some{g} : Maybe<&2, Nt.Fun>}) -> Takes(fs, Words(g)):
  match fs:
    case Nil{}:
      K.none.some(Nt.Fun, Takes(Nil{}, Words(g)), g, e)
    case Con{+d, +rest}:
      find.if(Nt.Fun.is_at(d, f), d, rest, f, g, e, z => find(rest, f, g, z))

# The function of a block that runs
# ---------------------------------

def Block.run(+f: Nt.Fn, +n: Nat, +c: Fl.Code) -> Fl.Block:
  Fl.Block{f, Fl.Way.run{}, n, c}

def words.of(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins) -> {Words(Sl.Fun.of(m, f, n, c)) == n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def words.gen(g: Sl.Gen, +f: Nt.Fn, +n: Nat) -> {Words(Sl.Gen.fun(g, f, n)) == n : Nat}:
  match g:
    case Sl.Gen{+c, +m}:
      words.of(m, f, n, c)

def words.fun(+f: Nt.Fn, +n: Nat, +c: Fl.Code) -> {Words(Sl.Block.fun(Block.run(f, n, c))) == 1n+n : Nat}:
  words.gen(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n)

def words.fast(+f: Nt.Fn, +n: Nat, +c: Fl.Code) -> {Words(Sl.Fun.fast(Block.run(f, n, c))) == 1n+n : Nat}:
  +env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
  words.gen(Sl.Gen.or(Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), f, 1n+n)

def is.at(+fs: Fns(), +g: Nt.Fun, +h: Nt.Fun, +k: Nat, +e: {g == h : Nt.Fun}, +w: {Words(h) == k : Nat}, t: Takes(fs, Words(g))) -> Takes(fs, k):
  %Equal.trans(Nat, Words(g), Words(h), k, Equal.cong(Nt.Fun, Nat, z => Words(z), g, h, e), w) : Takes(fs, _)
  t

def rel.takes(m: Maybe<&2, Nt.Fun>, +h: Nt.Home, +all: Bls(), +fs: Fns(), +fn: Nt.Fn, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +e: {Nt.Fun.find(fs, fn) == m : Maybe<&2, Nt.Fun>}, r: Fo.Rel(h, all, Some{Block.run(f, n, c)}, m)) -> Takes(fs, 1n+n):
  match m r:
    case None{} x:
      Empty.absurd(Takes(fs, 1n+n), x)
    case Some{+g} Inl{+a}:
      is.at(fs, g, Sl.Block.fun(Block.run(f, n, c)), 1n+n, a, words.fun(f, n, c), find(fs, fn, g, e))
    case Some{+g} Inr{Tuple{_, +a}}:
      is.at(fs, g, Sl.Fun.fast(Block.run(f, n, c)), 1n+n, a, words.fast(f, n, c), find(fs, fn, g, e))

def home(+bs: Bls(), +fn: Nt.Fn, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +e: {Fl.Block.find(bs, fn) == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>}) -> Takes(Sl.Blocks.sel(bs), 1n+n):
  rel.takes(Nt.Fun.find(Sl.Blocks.sel(bs), fn), Sl.Blocks.home(bs), bs, Sl.Blocks.sel(bs), fn, f, n, c, {==},
    (%e : Fo.Rel(Sl.Blocks.home(bs), bs, _, Nt.Fun.find(Sl.Blocks.sel(bs), fn)); Fo.rel.home(bs, Sl.Blocks.home(bs), fn, {==})))

def parts.pick(m: Maybe<&2, Fl.Block>, +bs: Bls(), +rest: List<&2, Fs.Part>, +fn: Nt.Fn, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +e: {Fl.Block.find(bs, fn) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(Fs.Parts.blocks(rest), fn)) == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>},
  next: {Fl.Block.find(Fs.Parts.blocks(rest), fn) == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>} -> Takes(Nt.Parts.funs(Pr.Parts.both(rest)), 1n+n)) -> Takes(List.append(&2, Nt.Fun, Lh.Funs.both(bs), Nt.Parts.funs(Pr.Parts.both(rest))), 1n+n):
  match m:
    case Some{+b}:
      left(Lh.Funs.both(bs), Nt.Parts.funs(Pr.Parts.both(rest)), 1n+n, left(Sl.Blocks.sel(bs), Sl.Blocks.each(Lh.Added(bs)), 1n+n, home(bs, fn, f, n, c, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(bs, fn), Some{b}, Some{Block.run(f, n, c)}, e, g))))
    case None{}:
      right(Lh.Funs.both(bs), Nt.Parts.funs(Pr.Parts.both(rest)), 1n+n, next(g))

def parts(ps: List<&2, Fs.Part>, +fn: Nt.Fn, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: {Fl.Block.find(Fs.Parts.blocks(ps), fn) == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>}) -> Takes(Nt.Parts.funs(Pr.Parts.both(ps)), 1n+n):
  match ps:
    case Nil{}:
      K.none.some(Fl.Block, Takes(Nt.Parts.funs(Pr.Parts.both(Nil{})), 1n+n), Block.run(f, n, c), g)
    case Con{Fs.Part{+h, +bs}, +rest}:
      parts.pick(Fl.Block.find(bs, fn), bs, rest, fn, f, n, c, {==}, (%F.block.app(bs, Fs.Parts.blocks(rest), fn) : {_ == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>}; g), e => parts(rest, fn, f, n, c, e))

def own.pick(m: Maybe<&2, Fl.Block>, +rs: Fns(), +st: Bls(), +ps: List<&2, Fs.Part>, +fn: Nt.Fn, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +e: {Fl.Block.find(st, fn) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(Fs.Parts.blocks(ps), fn)) == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>}) ->
  Takes(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps))), 1n+n):
  match m:
    case Some{+b}:
      left(List.append(&2, Nt.Fun, rs, Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps)), 1n+n, right(rs, Sl.Blocks.sel(st), 1n+n, home(st, fn, f, n, c, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(st, fn), Some{b}, Some{Block.run(f, n, c)}, e, g))))
    case None{}:
      right(List.append(&2, Nt.Fun, rs, Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps)), 1n+n, parts(ps, fn, f, n, c, g))

def rt.pick(m: Maybe<&2, Fl.Block>, +y: Rt.Layout, +st: Bls(), +ps: List<&2, Fs.Part>, +fn: Nt.Fn, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +e: {Fl.Block.find(F.Prog.rt(), fn) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(F.Prog.own(st, ps), fn)) == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>}) ->
  Takes(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Rl.Runtime.funs(y), Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps))), 1n+n):
  match m:
    case Some{+b}:
      +x = Block.run(f, n, c)
      left(List.append(&2, Nt.Fun, Rl.Runtime.funs(y), Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps)), 1n+n, left(Rl.Runtime.funs(y), Sl.Blocks.sel(st), 1n+n,
        is.at(Rl.Runtime.funs(y), Sl.Block.fun(x), Sl.Block.fun(x), 1n+n, {==}, words.fun(f, n, c), find(Rl.Runtime.funs(y), fn, Sl.Block.fun(x), F.in.find(F.Prog.rt(), Rl.Runtime.funs(y), fn, x, Lf.rt.in(y), Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(F.Prog.rt(), fn), Some{b}, Some{x}, e, g))))))
    case None{}:
      own.pick(Fl.Block.find(st, fn), Rl.Runtime.funs(y), st, ps, fn, f, n, c, {==}, (%F.block.app(st, Fs.Parts.blocks(ps), fn) : {_ == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>}; g))

# LEMMA: what the linker gets has a function that takes the words of the block
def source(+y: Rt.Layout, +st: Bls(), +ps: List<&2, Fs.Part>, +fn: Nt.Fn, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), fn) == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>}) -> Takes(Ic.Program.funs(Pr.Source(y, st, ps)), 1n+n):
  rt.pick(Fl.Block.find(F.Prog.rt(), fn), y, st, ps, fn, f, n, c, {==}, (%F.block.app(F.Prog.rt(), F.Prog.own(st, ps), fn) : {_ == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>}; g))

# The call
# --------

# a frame of the program has top words: 8 or more, and as many as each block that runs takes
def Fits(+bs: Bls(), +top: Nat) -> Type:
  Gc.Le(8n, top) & (@+fn: Nt.Fn -> @+f: Nt.Fn -> @+n: Nat -> @+c: Fl.Code -> {Fl.Block.find(bs, fn) == Some{Block.run(f, n, c)} : Maybe<&2, Fl.Block>} -> Gc.Le(1n+n, top))

def eight(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +ms: Lw.Marks(), +v: Mm.Buffers, h: Ic.ProgEnv(c, ds, top, ps, ls, ms, v)) -> Gc.Le(8n, top):
  (_, (a, _)) = h
  a

def fits(q: Ss.Fix, +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, l: Pr.Loaded(q, pb, n, y, top, two, ms, v)) -> Fits(pb, top):
  match q l:
    case Ss.Fix{+x, +lim, +max, +st, +ps} Tuple{Tuple{_, +eb}, Tuple{_, Tuple{_, Tuple{+ds, +pe}}}}:
      (eight(Pr.Source(y, st, ps), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}, v, pe), +fn => +f => +k => +c => +e =>
        K.p2.snd({Nat.is_lt(1n+k, Nt.Fun.limit()) == True{} : Bool}, Gc.Le(1n+k, top), Is.prog_env.any_takes(Pr.Source(y, st, ps), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}, v, 1n+k, pe,
          source(y, st, ps, fn, f, k, c, (%eb : {Fl.Block.find(_, fn) == Some{Block.run(f, k, c)} : Maybe<&2, Fl.Block>}; e)))))

# a call that is not wrong has at most top words
def Wide(+bs: Bls(), +top: Nat, +c: Ss.Call) -> Data:
  Gc.Alt({Ss.Call.step(bs, c) == Fl.Step.wrong{} : Fl.Step}, Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), top))

def is_fun(w: Fl.Way) -> Bool:
  match w:
    case Fl.Way.fun{_}:
      True{}
    case _:
      False{}

def way.no(+d: Bool, -Z: Data, +e: {Fl.Way.run{} == Fl.Way.fun{d} : Fl.Way}) -> Z:
  K.ff(Z, Equal.cong(Fl.Way, Bool, w => is_fun(w), Fl.Way.run{}, Fl.Way.fun{d}, e))

def small(k: Nat, +top: Nat, +h: Gc.Le(8n, top), e: {Nat.is_le(k, 8n) == True{} : Bool}) -> Gc.Le(k, top):
  K.le.trans(k, 8n, top, e, h)

def block.run(+bs: Bls(), +top: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, h: Fits(bs, top), i: Fd.View(Fl.Way.run{}, Fl.Block.find(bs, f), vs, fs)) -> Gc.Alt({Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.run{}, vs, fs}) == Fl.Step.wrong{} : Fl.Step}, Gc.Le(1n+Fl.Val.length(vs), top)):
  match h i:
    case _ Inl{+e}:
      Inl{e}
    case _ Inr{Inl{Tuple{+d, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}}}}:
      Inr{way.no(d, Gc.Le(1n+Fl.Val.length(vs), top), e)}
    case Tuple{_, all} Inr{Inr{Tuple{+f0, Tuple{+c, Tuple{+e, _}}}}}:
      Inr{all(f)(f0)(Fl.Val.length(vs))(c)(e)}

# the words of a block are those of its way
def block.same(+bs: Bls(), +top: Nat, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +gv: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +su: Ss.T(Ss.Way.suits(w, vs)), h: Gc.Alt({Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}) == Fl.Step.wrong{} : Fl.Step}, Gc.Le(E.Way.words(w, Fl.Val.length(vs)), top))) -> Wide(bs, top, Ss.Call.block{f, w, vs, fs}):
  %Equal.sym(Nat, Gc.Tree.count(Re.Block.trees(w, f, vs, fs)), E.Way.words(w, Fl.Val.length(vs)), Nx.block.count(w, vs, fs, f, gv, su)) : Gc.Alt({Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}) == Fl.Step.wrong{} : Fl.Step}, Gc.Le(_, top))
  h

def block.way(w: Fl.Way, +bs: Bls(), +top: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, h: Fits(bs, top)) -> Gc.Alt({Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}) == Fl.Step.wrong{} : Fl.Step}, Gc.Le(E.Way.words(w, Fl.Val.length(vs)), top)):
  match w h:
    case Fl.Way.run{} +x:
      block.run(bs, top, f, vs, fs, x, Fd.view(Fl.Way.run{}, Fl.Block.find(bs, f), vs, fs))
    case Fl.Way.fun{False{}} Tuple{le, _}:
      Inr{small(3n, top, le, {==})}
    case Fl.Way.fun{True{}} Tuple{le, _}:
      Inr{small(4n, top, le, {==})}
    case Fl.Way.exp{} Tuple{le, _}:
      Inr{small(2n, top, le, {==})}
    case Fl.Way.frame{} Tuple{le, _}:
      Inr{small(2n, top, le, {==})}

# LEMMA: of the program alone
def call(c: Ss.Call, +bs: Bls(), +top: Nat, +good: Ss.T(Ss.Call.is_good(c)), h: Fits(bs, top)) -> Wide(bs, top, c):
  match c h:
    case Ss.Call.done{+v} Tuple{le, _}:
      Inr{small(2n, top, le, {==})}
    case Ss.Call.block{+f, +w, +vs, +fs} x:
      +g1 = {K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good) : Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}))}
      block.same(bs, top, f, w, vs, fs, K.and.r(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), g1), K.and.l(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), g1), block.way(w, bs, top, f, vs, fs, x))
    case Ss.Call.eval{+v, +fs} Tuple{le, _}:
      Inr{small(2n, top, le, {==})}
    case Ss.Call.apply{_, +v, +u, +fs} Tuple{le, _}:
      Inr{small(3n, top, le, {==})}
    case Ss.Call.call{_, +q, +v, +u, +fs} Tuple{le, _}:
      Inr{small(4n, top, le, {==})}

# LEMMA: in a program that is loaded
def wide(+q: Ss.Fix, +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, l: Pr.Loaded(q, pb, n, y, top, two, ms, v), +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c))) -> Wide(pb, top, c):
  call(c, pb, top, good, fits(q, pb, n, y, top, two, ms, v, l))

def Prog.top(g: N.Prog) -> Nat:
  match g:
    case N.Prog{_, _, _, top, _, _}:
      top

def Turn.prog(t: N.Turn) -> N.Prog:
  match t:
    case N.Turn{g, _, _, _, _, _}:
      g

# LEMMA: in the turn t, of the clause Loaded of the state
def turn(t: N.Turn, +v: Mm.Buffers, l: N.Loaded(t, v), +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c))) -> Wide(N.Prog.blocks(Turn.prog(t)), Prog.top(Turn.prog(t)), c):
  match t l:
    case N.Turn{N.Prog{+bs, +n, +y, +top, +two, +ms}, +q, _, _, _, _} Tuple{_, Tuple{p, _}}:
      wide(q, bs, n, y, top, two, ms, v, p, c, good)
