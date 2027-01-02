# selection: the block that a call finds
# ======================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proof.bend as Fp
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./find.bend as F
import ./sim_spec.bend as Ss
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/shared.bend as Sd
import ../../Drive/proofs/terms.bend as Te
import ./terms.bend as Te2

# What Flow does
# --------------

# the call is wrong; or its argument is dead where the function's is live, or the other way
# round; or the block f0 starts
def View(+w: Fl.Way, +b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Data:
  -t1 = Ss.Block.step(w, b, vs, fs)
  Gc.Alt({t1 == Fl.Step.wrong{} : Fl.Step}, Gc.Alt(
    Hp.Ex(Bool, d => Hp.Ex(Bool, d2 => Hp.Ex(Nt.Fn, f0 => Hp.Ex(Nat, n => Hp.Ex(Fl.Code, c => Gc.And({w == Fl.Way.fun{d} : Fl.Way}, Gc.And({b == Some{Fl.Block{f0, Fl.Way.fun{d2}, n, c}} : Maybe<&2, Fl.Block>},
      Gc.And(K.No(Sd.Bool.is_eq(d, d2)), {t1 == Fl.Step.stuck{} : Fl.Step})))))))),
    Hp.Ex(Nt.Fn, f0 => Hp.Ex(Fl.Code, c => Gc.And({b == Some{Fl.Block{f0, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}, {t1 == Te2.next.State2(c, vs, fs) : Fl.Step})))))

def goes(+w: Fl.Way, +b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f0: Nt.Fn, +c: Fl.Code, e: {b == Some{Fl.Block{f0, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}, s: {Ss.Block.step(w, b, vs, fs) == Te2.next.State2(c, vs, fs) : Fl.Step}) -> View(w, b, vs, fs):
  Inr{Inr{(f0, (c, (e, s)))}}

# the number of the values
def enter.if(ok: Bool, +w: Fl.Way, +n: Nat, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f0: Nt.Fn, +c: Fl.Code, +e: {Te2.is_eq.of2(n, vs) == ok : Bool}, +same: K.Yes(Fl.Way.is_eq(w, w)),
  s: {Ss.Block.step(w, Some{Fl.Block{f0, w, n, c}}, vs, fs) == Fl.Step.start(Bool.and(Fl.Way.is_eq(w, w), Te2.is_eq.of2(n, vs)), c, vs, fs) : Fl.Step}) -> View(w, Some{Fl.Block{f0, w, n, c}}, vs, fs):
  match ok:
    case True{}:
      -t1 = Te2.next.State2(c, vs, fs)
      goes(w, Some{Fl.Block{f0, w, n, c}}, vs, fs, f0, c, (%K.eq.nat(n, Fl.Val.length(vs), e) : {Some{Fl.Block{f0, w, n, c}} == Some{Fl.Block{f0, w, _, c}} : Maybe<&2, Fl.Block>}; {==}),
        Equal.trans(Fl.Step, Ss.Block.step(w, Some{Fl.Block{f0, w, n, c}}, vs, fs), Fl.Step.start(Bool.and(Fl.Way.is_eq(w, w), Te2.is_eq.of2(n, vs)), c, vs, fs), t1, s,
          (%Equal.sym(Bool, Fl.Way.is_eq(w, w), ok, same) : {Fl.Step.start(Bool.and(_, Te2.is_eq.of2(n, vs)), c, vs, fs) == t1 : Fl.Step};
            %Equal.sym(Bool, Te2.is_eq.of2(n, vs), ok, e) : {Fl.Step.start(_, c, vs, fs) == t1 : Fl.Step}; {==})))
    case False{}:
      Inl{Equal.trans(Fl.Step, Ss.Block.step(w, Some{Fl.Block{f0, w, n, c}}, vs, fs), Fl.Step.start(Bool.and(Fl.Way.is_eq(w, w), Te2.is_eq.of2(n, vs)), c, vs, fs), Fl.Step.wrong{}, s,
        (%Equal.sym(Bool, Fl.Way.is_eq(w, w), True{}, same) : {Fl.Step.start(Bool.and(_, Te2.is_eq.of2(n, vs)), c, vs, fs) == Fl.Step.wrong{} : Fl.Step};
          %Equal.sym(Bool, Te2.is_eq.of2(n, vs), ok, e) : {Fl.Step.start(_, c, vs, fs) == Fl.Step.wrong{} : Fl.Step}; {==}))}

# a function, whose argument is as the call says (d2 is d)
def fun.if(ok: Bool, +d: Bool, +n: Nat, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f0: Nt.Fn, +c: Fl.Code, +e: {Te2.is_eq.of2(n, vs) == ok : Bool}, +same: K.Yes(Sd.Bool.is_eq(d, d))) -> View(Fl.Way.fun{d}, Some{Fl.Block{f0, Fl.Way.fun{d}, n, c}}, vs, fs):
  match ok:
    case True{}:
      goes(Fl.Way.fun{d}, Some{Fl.Block{f0, Fl.Way.fun{d}, n, c}}, vs, fs, f0, c, Equal.cong(Nat, Maybe<&2, Fl.Block>, n1 => Some{Fl.Block{f0, Fl.Way.fun{d}, n1, c}}, n, Fl.Val.length(vs), K.eq.nat(n, Fl.Val.length(vs), e)),
        (%Equal.sym(Bool, Sd.Bool.is_eq(d, d), ok, same) : {Fl.Step.app.if(_, Te2.is_eq.of2(n, vs), c, vs, fs) == Te2.next.State2(c, vs, fs) : Fl.Step};
          %Equal.sym(Bool, Te2.is_eq.of2(n, vs), ok, e) : {Fl.Step.start(_, c, vs, fs) == Te2.next.State2(c, vs, fs) : Fl.Step}; {==}))
    case False{}:
      Inl{(%Equal.sym(Bool, Sd.Bool.is_eq(d, d), True{}, same) : {Fl.Step.app.if(_, Te2.is_eq.of2(n, vs), c, vs, fs) == Fl.Step.wrong{} : Fl.Step};
        %Equal.sym(Bool, Te2.is_eq.of2(n, vs), ok, e) : {Fl.Step.start(_, c, vs, fs) == Fl.Step.wrong{} : Fl.Step}; {==})}

def other(+d: Bool, +d2: Bool, +n: Nat, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f0: Nt.Fn, +c: Fl.Code, +no: K.No(Sd.Bool.is_eq(d, d2))) -> View(Fl.Way.fun{d}, Some{Fl.Block{f0, Fl.Way.fun{d2}, n, c}}, vs, fs):
  Inr{Inl{(d, (d2, (f0, (n, (c, ({==}, ({==}, (no, (%Equal.sym(Bool, Sd.Bool.is_eq(d, d2), False{}, no) : {Fl.Step.app.if(_, Te2.is_eq.of2(n, vs), c, vs, fs) == Fl.Step.stuck{} : Fl.Step}; {==})))))))))}}

def view(w: Fl.Way, b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> View(w, b, vs, fs):
  match w b:
    case _ None{}:
      Inl{{==}}
    case Fl.Way.run{} Some{Fl.Block{+f0, Fl.Way.run{}, +n, +c}}:
      enter.if(Te2.is_eq.of2(n, vs), w, n, vs, fs, f0, c, {==}, {==}, {==})
    case Fl.Way.run{} Some{Fl.Block{_, Fl.Way.fun{_}, _, _}}:
      Inl{{==}}
    case Fl.Way.run{} Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      Inl{{==}}
    case Fl.Way.run{} Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      Inl{{==}}
    case Fl.Way.fun{_} Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      Inl{{==}}
    case Fl.Way.fun{+d} Some{Fl.Block{+f0, Fl.Way.fun{+d2}, +n, +c}}:
      By.bool(d, d3 => View(Fl.Way.fun{d3}, Some{Fl.Block{f0, Fl.Way.fun{d2}, n, c}}, vs, fs), By.bool(d2, d22 => View(Fl.Way.fun{True{}}, Some{Fl.Block{f0, Fl.Way.fun{d22}, n, c}}, vs, fs), fun.if(Te2.is_eq.of2(n, vs), True{}, n, vs, fs, f0, c, {==}, {==}), other(True{}, False{}, n, vs, fs, f0, c, {==})), By.bool(d2, d22 => View(Fl.Way.fun{False{}}, Some{Fl.Block{f0, Fl.Way.fun{d22}, n, c}}, vs, fs), other(False{}, True{}, n, vs, fs, f0, c, {==}), fun.if(Te2.is_eq.of2(n, vs), False{}, n, vs, fs, f0, c, {==}, {==})))
    case Fl.Way.fun{_} Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      Inl{{==}}
    case Fl.Way.fun{_} Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      Inl{{==}}
    case Fl.Way.exp{} Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      Inl{{==}}
    case Fl.Way.exp{} Some{Fl.Block{_, Fl.Way.fun{_}, _, _}}:
      Inl{{==}}
    case Fl.Way.exp{} Some{Fl.Block{+f0, Fl.Way.exp{}, +n, +c}}:
      enter.if(Te2.is_eq.of2(n, vs), w, n, vs, fs, f0, c, {==}, {==}, {==})
    case Fl.Way.exp{} Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      Inl{{==}}
    case Fl.Way.frame{} Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      Inl{{==}}
    case Fl.Way.frame{} Some{Fl.Block{_, Fl.Way.fun{_}, _, _}}:
      Inl{{==}}
    case Fl.Way.frame{} Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      Inl{{==}}
    case Fl.Way.frame{} Some{Fl.Block{+f0, Fl.Way.frame{}, +n, +c}}:
      enter.if(Te2.is_eq.of2(n, vs), w, n, vs, fs, f0, c, {==}, {==}, {==})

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
  Gc.And(K.Yes(Fl.Block.fits(b, m)), K.Yes(Fl.Block.is_at(b, f)))

def found(bs: List<&2, Fl.Block>, +f: Nt.Fn, +b: Fl.Block, +m: U32, +h: K.Yes(Fit(bs, m)), g: {Fl.Block.find(bs, f) == Some{b} : Maybe<&2, Fl.Block>}) -> Found(b, f, m):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, Found(b, f, m), b, g)
    case Con{+d, +rest}:
      By.bool.of(Fl.Block.is_at(d, f), hit => @g2: {Fl.Block.find.if(hit, d, u => Fl.Block.find(rest, f)) == Some{b} : Maybe<&2, Fl.Block>} -> Found(b, f, m), e => g2 => (%K.some.inj(Fl.Block, d, b, g2) : Found(_, f, m); (K.and.l(Fl.Block.fits(d, m), Fit(rest, m), h), e)), e => g2 => found(rest, f, b, m, K.and.r(Fl.Block.fits(d, m), Fit(rest, m), h), g2))(g)

def fit.ok(bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +h: K.Yes(Fs.Blocks.are_ok(bs, all))) -> K.Yes(Fit(bs, Fs.Room.most())):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Te2.fits.most(b), Fit(rest, Fs.Room.most()), K.and.l(Te2.fits.most(b), Fs.Block.jumps(b, all), K.and.l(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), h)),
        fit.ok(rest, all, K.and.r(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), h)))

# the blocks of the runtime ask for few words
def fit.app(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +m: U32, +n: U32, +le: K.Yes(U32.is_le(m, n)), +h: K.Yes(Fit(as, m)), g: K.Yes(Fit(bs, n))) -> K.Yes(Fit(Te.append.of2(as, bs), n)):
  match as:
    case Nil{}:
      g
    case Con{+b, +rest}:
      K.and.i(Fl.Block.fits(b, n), Fit(Te.append.of2(rest, bs), n), Fs.a_block_fits_in_more(b, m, n, K.and.l(Fl.Block.fits(b, m), Fit(rest, m), h), le), fit.app(rest, bs, m, n, le, K.and.r(Fl.Block.fits(b, m), Fit(rest, m), h), g))
