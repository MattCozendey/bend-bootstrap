# selection: the block that a call finds
# ======================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proof.bend as Fp
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./find.bend as F
import ./sim_spec.bend as Ss

# What Flow does
# --------------

# the call is wrong; or its argument is dead where the function's is live, or the other way
# round; or the block f0 starts
def View(+w: Fl.Way, +b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Data:
  Gc.Alt({Ss.Block.step(w, b, vs, fs) == Fl.Step.wrong{} : Fl.Step}, Gc.Alt(
    Hp.Ex(Bool, d => Hp.Ex(Bool, d2 => Hp.Ex(Nt.Fn, f0 => Hp.Ex(Nat, n => Hp.Ex(Fl.Code, c => Gc.And({w == Fl.Way.fun{d} : Fl.Way}, Gc.And({b == Some{Fl.Block{f0, Fl.Way.fun{d2}, n, c}} : Maybe<&2, Fl.Block>},
      Gc.And({Nt.Bool.is_eq(d, d2) == False{} : Bool}, {Ss.Block.step(w, b, vs, fs) == Fl.Step.stuck{} : Fl.Step})))))))),
    Hp.Ex(Nt.Fn, f0 => Hp.Ex(Fl.Code, c => Gc.And({b == Some{Fl.Block{f0, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}, {Ss.Block.step(w, b, vs, fs) == Fl.Step.next{Fl.State{c, vs, fs}} : Fl.Step})))))

def bool.eq(a: Bool, b: Bool, h: Ss.T(Nt.Bool.is_eq(a, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def goes(+w: Fl.Way, +b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f0: Nt.Fn, +c: Fl.Code, e: {b == Some{Fl.Block{f0, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}, s: {Ss.Block.step(w, b, vs, fs) == Fl.Step.next{Fl.State{c, vs, fs}} : Fl.Step}) -> View(w, b, vs, fs):
  Inr{Inr{(f0, (c, (e, s)))}}

# the number of the values
def enter.if(ok: Bool, +w: Fl.Way, +n: Nat, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f0: Nt.Fn, +c: Fl.Code, +e: {Nat.is_eq(n, Fl.Val.length(vs)) == ok : Bool}, +same: {Fl.Way.is_eq(w, w) == True{} : Bool},
  s: {Ss.Block.step(w, Some{Fl.Block{f0, w, n, c}}, vs, fs) == Fl.Step.start(Bool.and(Fl.Way.is_eq(w, w), Nat.is_eq(n, Fl.Val.length(vs))), c, vs, fs) : Fl.Step}) -> View(w, Some{Fl.Block{f0, w, n, c}}, vs, fs):
  match ok:
    case True{}:
      goes(w, Some{Fl.Block{f0, w, n, c}}, vs, fs, f0, c, Equal.cong(Nat, Maybe<&2, Fl.Block>, n1 => Some{Fl.Block{f0, w, n1, c}}, n, Fl.Val.length(vs), K.eq.nat(n, Fl.Val.length(vs), e)),
        Equal.trans(Fl.Step, Ss.Block.step(w, Some{Fl.Block{f0, w, n, c}}, vs, fs), Fl.Step.start(Bool.and(Fl.Way.is_eq(w, w), Nat.is_eq(n, Fl.Val.length(vs))), c, vs, fs), Fl.Step.next{Fl.State{c, vs, fs}}, s,
          (%Equal.sym(Bool, Fl.Way.is_eq(w, w), True{}, same) : {Fl.Step.start(Bool.and(_, Nat.is_eq(n, Fl.Val.length(vs))), c, vs, fs) == Fl.Step.next{Fl.State{c, vs, fs}} : Fl.Step};
            %Equal.sym(Bool, Nat.is_eq(n, Fl.Val.length(vs)), True{}, e) : {Fl.Step.start(_, c, vs, fs) == Fl.Step.next{Fl.State{c, vs, fs}} : Fl.Step}; {==})))
    case False{}:
      Inl{Equal.trans(Fl.Step, Ss.Block.step(w, Some{Fl.Block{f0, w, n, c}}, vs, fs), Fl.Step.start(Bool.and(Fl.Way.is_eq(w, w), Nat.is_eq(n, Fl.Val.length(vs))), c, vs, fs), Fl.Step.wrong{}, s,
        (%Equal.sym(Bool, Fl.Way.is_eq(w, w), True{}, same) : {Fl.Step.start(Bool.and(_, Nat.is_eq(n, Fl.Val.length(vs))), c, vs, fs) == Fl.Step.wrong{} : Fl.Step};
          %Equal.sym(Bool, Nat.is_eq(n, Fl.Val.length(vs)), False{}, e) : {Fl.Step.start(_, c, vs, fs) == Fl.Step.wrong{} : Fl.Step}; {==}))}

# a function, whose argument is as the call says (d2 is d)
def fun.if(ok: Bool, +d: Bool, +n: Nat, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f0: Nt.Fn, +c: Fl.Code, +e: {Nat.is_eq(n, Fl.Val.length(vs)) == ok : Bool}, +same: {Nt.Bool.is_eq(d, d) == True{} : Bool}) -> View(Fl.Way.fun{d}, Some{Fl.Block{f0, Fl.Way.fun{d}, n, c}}, vs, fs):
  match ok:
    case True{}:
      goes(Fl.Way.fun{d}, Some{Fl.Block{f0, Fl.Way.fun{d}, n, c}}, vs, fs, f0, c, Equal.cong(Nat, Maybe<&2, Fl.Block>, n1 => Some{Fl.Block{f0, Fl.Way.fun{d}, n1, c}}, n, Fl.Val.length(vs), K.eq.nat(n, Fl.Val.length(vs), e)),
        (%Equal.sym(Bool, Nt.Bool.is_eq(d, d), True{}, same) : {Fl.Step.app.if(_, Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs) == Fl.Step.next{Fl.State{c, vs, fs}} : Fl.Step};
          %Equal.sym(Bool, Nat.is_eq(n, Fl.Val.length(vs)), True{}, e) : {Fl.Step.start(_, c, vs, fs) == Fl.Step.next{Fl.State{c, vs, fs}} : Fl.Step}; {==}))
    case False{}:
      Inl{(%Equal.sym(Bool, Nt.Bool.is_eq(d, d), True{}, same) : {Fl.Step.app.if(_, Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs) == Fl.Step.wrong{} : Fl.Step};
        %Equal.sym(Bool, Nat.is_eq(n, Fl.Val.length(vs)), False{}, e) : {Fl.Step.start(_, c, vs, fs) == Fl.Step.wrong{} : Fl.Step}; {==})}

def other(+d: Bool, +d2: Bool, +n: Nat, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f0: Nt.Fn, +c: Fl.Code, +no: {Nt.Bool.is_eq(d, d2) == False{} : Bool}) -> View(Fl.Way.fun{d}, Some{Fl.Block{f0, Fl.Way.fun{d2}, n, c}}, vs, fs):
  Inr{Inl{(d, (d2, (f0, (n, (c, ({==}, ({==}, (no, (%Equal.sym(Bool, Nt.Bool.is_eq(d, d2), False{}, no) : {Fl.Step.app.if(_, Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs) == Fl.Step.stuck{} : Fl.Step}; {==})))))))))}}

def view.fun(d: Bool, d2: Bool, +n: Nat, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f0: Nt.Fn, +c: Fl.Code) -> View(Fl.Way.fun{d}, Some{Fl.Block{f0, Fl.Way.fun{d2}, n, c}}, vs, fs):
  match d d2:
    case True{} True{}:
      fun.if(Nat.is_eq(n, Fl.Val.length(vs)), True{}, n, vs, fs, f0, c, {==}, {==})
    case False{} False{}:
      fun.if(Nat.is_eq(n, Fl.Val.length(vs)), False{}, n, vs, fs, f0, c, {==}, {==})
    case True{} False{}:
      other(True{}, False{}, n, vs, fs, f0, c, {==})
    case False{} True{}:
      other(False{}, True{}, n, vs, fs, f0, c, {==})

def view(w: Fl.Way, b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> View(w, b, vs, fs):
  match w b:
    case Fl.Way.run{} None{}:
      Inl{{==}}
    case Fl.Way.run{} Some{Fl.Block{+f0, Fl.Way.run{}, +n, +c}}:
      enter.if(Nat.is_eq(n, Fl.Val.length(vs)), Fl.Way.run{}, n, vs, fs, f0, c, {==}, {==}, {==})
    case Fl.Way.run{} Some{Fl.Block{+f0, Fl.Way.fun{_}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.run{} Some{Fl.Block{+f0, Fl.Way.exp{}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.run{} Some{Fl.Block{+f0, Fl.Way.frame{}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.fun{_} None{}:
      Inl{{==}}
    case Fl.Way.fun{_} Some{Fl.Block{+f0, Fl.Way.run{}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.fun{+d} Some{Fl.Block{+f0, Fl.Way.fun{+d2}, +n, +c}}:
      view.fun(d, d2, n, vs, fs, f0, c)
    case Fl.Way.fun{_} Some{Fl.Block{+f0, Fl.Way.exp{}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.fun{_} Some{Fl.Block{+f0, Fl.Way.frame{}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.exp{} None{}:
      Inl{{==}}
    case Fl.Way.exp{} Some{Fl.Block{+f0, Fl.Way.run{}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.exp{} Some{Fl.Block{+f0, Fl.Way.fun{_}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.exp{} Some{Fl.Block{+f0, Fl.Way.exp{}, +n, +c}}:
      enter.if(Nat.is_eq(n, Fl.Val.length(vs)), Fl.Way.exp{}, n, vs, fs, f0, c, {==}, {==}, {==})
    case Fl.Way.exp{} Some{Fl.Block{+f0, Fl.Way.frame{}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.frame{} None{}:
      Inl{{==}}
    case Fl.Way.frame{} Some{Fl.Block{+f0, Fl.Way.run{}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.frame{} Some{Fl.Block{+f0, Fl.Way.fun{_}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.frame{} Some{Fl.Block{+f0, Fl.Way.exp{}, +n, +c}}:
      Inl{{==}}
    case Fl.Way.frame{} Some{Fl.Block{+f0, Fl.Way.frame{}, +n, +c}}:
      enter.if(Nat.is_eq(n, Fl.Val.length(vs)), Fl.Way.frame{}, n, vs, fs, f0, c, {==}, {==}, {==})

# What is known of the block
# --------------------------

# all blocks of bs ask for at most m words, and get few values
def Fit(bs: List<&2, Fl.Block>, +m: U32) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Fl.Block.fits(b, m) && Fit(rest, m)

def Found(+b: Fl.Block, +f: Nt.Fn, +m: U32) -> Data:
  Gc.And(Ss.T(Fl.Block.fits(b, m)), Ss.T(Fl.Block.is_at(b, f)))

def found.if(hit: Bool, +d: Fl.Block, +rest: Maybe<&2, Fl.Block>, +f: Nt.Fn, +b: Fl.Block, +m: U32, e: {Fl.Block.is_at(d, f) == hit : Bool}, h: Ss.T(Fl.Block.fits(d, m)), next: {rest == Some{b} : Maybe<&2, Fl.Block>} -> Found(b, f, m),
  g: {Fl.Block.find.if(hit, d, u => rest) == Some{b} : Maybe<&2, Fl.Block>}) -> Found(b, f, m):
  match hit:
    case True{}:
      %K.some.inj(Fl.Block, d, b, g) : Found(_, f, m)
      (h, e)
    case False{}:
      next(g)

def found(bs: List<&2, Fl.Block>, +f: Nt.Fn, +b: Fl.Block, +m: U32, +h: Ss.T(Fit(bs, m)), g: {Fl.Block.find(bs, f) == Some{b} : Maybe<&2, Fl.Block>}) -> Found(b, f, m):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, Found(b, f, m), b, g)
    case Con{+d, +rest}:
      found.if(Fl.Block.is_at(d, f), d, Fl.Block.find(rest, f), f, b, m, {==}, K.and.l(Fl.Block.fits(d, m), Fit(rest, m), h), e2 => found(rest, f, b, m, K.and.r(Fl.Block.fits(d, m), Fit(rest, m), h), e2), g)

def fit.ok(bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +h: Ss.T(Fs.Blocks.are_ok(bs, all))) -> Ss.T(Fit(bs, Fs.Room.most())):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Fl.Block.fits(b, Fs.Room.most()), Fit(rest, Fs.Room.most()), K.and.l(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, all), K.and.l(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), h)),
        fit.ok(rest, all, K.and.r(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), h)))

# the blocks of the runtime ask for few words
def fit.app(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +m: U32, +n: U32, +le: Ss.T(U32.is_le(m, n)), +h: Ss.T(Fit(as, m)), g: Ss.T(Fit(bs, n))) -> Ss.T(Fit(List.append(&2, Fl.Block, as, bs), n)):
  match as:
    case Nil{}:
      g
    case Con{+b, +rest}:
      K.and.i(Fl.Block.fits(b, n), Fit(List.append(&2, Fl.Block, rest, bs), n), Fs.a_block_fits_in_more(b, m, n, K.and.l(Fl.Block.fits(b, m), Fit(rest, m), h), le), fit.app(rest, bs, m, n, le, K.and.r(Fl.Block.fits(b, m), Fit(rest, m), h), g))

def fit.prog(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: Ss.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})))) -> Ss.T(Fit(Fs.Prog.blocks(Fs.Prog{st, ps}), Fs.Room.most())):
  %Equal.sym(List<&2, Fl.Block>, Fs.Prog.blocks(Fs.Prog{st, ps}), List.append(&2, Fl.Block, F.Prog.rt(), F.Prog.own(st, ps)), F.prog.blocks(st, ps)) : Ss.T(Fit(_, Fs.Room.most()))
  fit.app(F.Prog.rt(), F.Prog.own(st, ps), 100, Fs.Room.most(), {==}, {==}, fit.ok(F.Prog.own(st, ps), Fs.Prog.blocks(Fs.Prog{st, ps}), ok))
