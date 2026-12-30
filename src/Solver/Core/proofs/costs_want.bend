import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../ones.bend as On
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./ctx.bend as Ctx

# What a question wants of which nothing is known
# ===============================================

def Fs() -> Data:
  List<&2, V.Failed>

# not proven, not clear, and no run told of it
type Blank<-x: Sh.Shelf, -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, -fs: Fs(), -ks: Ctx.Names(), -open: Ctx.Names()> is Data:
  Blank{ea: Ctx.No(V.Known.all(ks, ps, os)), ec: Ctx.No(V.Fails.clear(fs, ks, V.Names.part(ks, x))), et: Ctx.No(V.Fails.told(fs, ks, V.Names.part(ks, x), open))}

# a question that rests on a hole by the marks has one in its part
def Marked(+ks: Ctx.Names(), x: Sh.Shelf, open: Ctx.Names(), over: Nm.Trie<Bool>) -> Data:
  Ctx.Is(Bool.or(Bool.not(Y.Names.meet(ks, over)), V.Part.meets(V.Names.part(ks, x), open)))

def none_l(a: Bool, -b: Bool, h: Ctx.No(Bool.or(a, b))) -> Ctx.No(a):
  match a:
    case True{}:
      K.ft(Ctx.No(True{}), h)
    case False{}:
      {==}

def none_r(a: Bool, -b: Bool, h: Ctx.No(Bool.or(a, b))) -> Ctx.No(b):
  match a:
    case True{}:
      K.ft(Ctx.No(b), h)
    case False{}:
      h

def none_or(a: Bool, -b: Bool, ha: Ctx.No(a), hb: Ctx.No(b)) -> Ctx.No(Bool.or(a, b)):
  match a:
    case True{}:
      ha
    case False{}:
      hb

# a run that would be enough serves the names
def one_short(same: Bool, fit: Bool, inside: Bool, any: Bool, holed: Bool, meets: Bool, -y: Bool, hm: Ctx.Is(Bool.or(Bool.not(holed), meets)), h: Ctx.No(Bool.or(same, Bool.and(fit, Bool.and(inside, Bool.or(Bool.not(any), meets)))))) ->
  Ctx.No(Bool.and(Bool.and(fit, Bool.or(holed, Bool.not(any))), Bool.and(inside, Bool.not(Bool.and(False{}, y))))):
  match same fit inside any holed meets:
    case True{} fit inside any holed meets:
      K.ft(Ctx.No(Bool.and(Bool.and(fit, Bool.or(holed, Bool.not(any))), Bool.and(inside, True{}))), h)
    case False{} False{} _ _ _ _:
      {==}
    case False{} True{} False{} True{} True{} _:
      {==}
    case False{} True{} False{} True{} False{} _:
      {==}
    case False{} True{} False{} False{} True{} _:
      {==}
    case False{} True{} False{} False{} False{} _:
      {==}
    case False{} True{} True{} False{} True{} _:
      K.ft(Ctx.No(True{}), h)
    case False{} True{} True{} False{} False{} _:
      K.ft(Ctx.No(True{}), h)
    case False{} True{} True{} True{} False{} _:
      {==}
    case False{} True{} True{} True{} True{} True{}:
      K.ft(Ctx.No(True{}), h)
    case False{} True{} True{} True{} True{} False{}:
      K.ff(Ctx.No(True{}), hm)

def short(fs: Fs(), +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), +holed: Bool, +hm: Ctx.Is(Bool.or(Bool.not(holed), V.Part.meets(c, open))), +h: Ctx.No(V.Fails.told(fs, ks, c, open))) -> Ctx.No(V.Fails.enough(False{}, fs, ks, holed)):
  match fs:
    case Nil{}:
      {==}
    case Con{V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure}, +rest}:
      +sv = V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, c, open)
      +x = Bool.or(Bool.not(V.Part.is_empty(old)), V.Whys.give_up(why))
      none_or(Bool.and(Bool.and(fit, Bool.or(holed, Bool.not(V.Choices.any(choices)))), Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(Bool.and(False{}, x)))), V.Fails.enough(False{}, rest, ks, holed),
        one_short(V.Names.same(asked, ks), fit, Y.Names.in(ks, V.Part.s(p)), V.Choices.any(choices), holed, V.Part.meets(c, open), x, hm, none_l(sv, V.Fails.told(rest, ks, c, open), h)),
        short(rest, ks, c, open, holed, hm, none_r(sv, V.Fails.told(rest, ks, c, open), h)))

def none_step(fs: Fs(), +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), +h: Ctx.No(V.Fails.told(fs, ks, c, open))) -> {V.Fails.step(fs, ks, c, open) == 0n : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +sv = V.Job.serves(V.Failed.j(f), ks, c, open)
      %Equal.sym(Bool, sv, False{}, none_l(sv, V.Fails.told(rest, ks, c, open), h)) : {Nat.max(V.Nat.if(_, 1n+V.Failed.step(f), 0n), V.Fails.step(rest, ks, c, open)) == 0n : Nat}
      none_step(rest, ks, c, open, none_r(sv, V.Fails.told(rest, ks, c, open), h))

def wanted_if(near: Bool, +x: Sh.Shelf, +fs: Fs(), +ks: Ctx.Names(), +open: Ctx.Names(), ec: Ctx.No(V.Fails.clear(fs, ks, V.Names.part(ks, x))), +et: Ctx.No(V.Fails.told(fs, ks, V.Names.part(ks, x), open))) ->
  {V.Want.read(False{}, near, False{}, x, fs, ks, open, Nil{}) == [V.Want{ks, 0n}] : List<&2, V.Want>}:
  match near:
    case False{}:
      {==}
    case True{}:
      +c = V.Names.part(ks, x)
      %Equal.sym(Bool, V.Fails.clear(fs, ks, c), False{}, ec) : {V.Want.if(Bool.or(_, V.Fails.told(fs, ks, c, open)), ks, V.Fails.step(fs, ks, c, open), Nil{}) == [V.Want{ks, 0n}] : List<&2, V.Want>}
      %Equal.sym(Bool, V.Fails.told(fs, ks, c, open), False{}, et) : {V.Want.if(_, ks, V.Fails.step(fs, ks, c, open), Nil{}) == [V.Want{ks, 0n}] : List<&2, V.Want>}
      %Equal.sym(Nat, V.Fails.step(fs, ks, c, open), 0n, none_step(fs, ks, c, open, et)) : {[V.Want{ks, _}] == [V.Want{ks, 0n}] : List<&2, V.Want>}
      {==}

# the first run is wanted
def wanted(+x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Ctx.Names(), +open: Ctx.Names(), +over: Nm.Trie<Bool>, +hm: Marked(ks, x, open, over), b: Blank<x, ps, os, fs, ks, open>) -> {Go.Wanted(False{}, x, ps, os, fs, ks, open, over) == [V.Want{ks, 0n}] : List<&2, V.Want>}:
  match b:
    case Blank{ea, ec, +et}:
      %Equal.sym(Bool, V.Known.all(ks, ps, os), False{}, ea) : {V.Want.look(_, False{}, x, fs, ks, open, over, Nil{}) == [V.Want{ks, 0n}] : List<&2, V.Want>}
      %Equal.sym(Bool, V.Fails.enough(False{}, fs, ks, Y.Names.meet(ks, over)), False{}, short(fs, ks, V.Names.part(ks, x), open, Y.Names.meet(ks, over), hm, et)) : {V.Want.read(_, V.Fails.near(fs, ks), False{}, x, fs, ks, open, Nil{}) == [V.Want{ks, 0n}] : List<&2, V.Want>}
      wanted_if(V.Fails.near(fs, ks), x, fs, ks, open, ec, et)

# Something is known
# ------------------

type Known<-x: Sh.Shelf, -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, -fs: Fs(), -ks: Ctx.Names(), -open: Ctx.Names()> is Data:
  Known.all{e: Ctx.Is(V.Known.all(ks, ps, os))}
  Known.clear{e: Ctx.Is(V.Fails.clear(fs, ks, V.Names.part(ks, x)))}
  Known.told{e: Ctx.Is(V.Fails.told(fs, ks, V.Names.part(ks, x), open))}

type Which<-x: Sh.Shelf, -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, -fs: Fs(), -ks: Ctx.Names(), -open: Ctx.Names()> is Data:
  Which.known{h: Known<x, ps, os, fs, ks, open>}
  Which.blank{h: Blank<x, ps, os, fs, ks, open>}

def which_if(a: Bool, c: Bool, t: Bool, -x: Sh.Shelf, -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, -fs: Fs(), -ks: Ctx.Names(), -open: Ctx.Names(), ea: {V.Known.all(ks, ps, os) == a : Bool}, ec: {V.Fails.clear(fs, ks, V.Names.part(ks, x)) == c : Bool}, et: {V.Fails.told(fs, ks, V.Names.part(ks, x), open) == t : Bool}) ->
  Which<x, ps, os, fs, ks, open>:
  match a c t:
    case True{} _ _:
      Which.known{Known.all{ea}}
    case False{} True{} _:
      Which.known{Known.clear{ec}}
    case False{} False{} True{}:
      Which.known{Known.told{et}}
    case False{} False{} False{}:
      Which.blank{Blank{ea, ec, et}}

def which(+x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Ctx.Names(), +open: Ctx.Names()) -> Which<x, ps, os, fs, ks, open>:
  which_if(V.Known.all(ks, ps, os), V.Fails.clear(fs, ks, V.Names.part(ks, x)), V.Fails.told(fs, ks, V.Names.part(ks, x), open), x, ps, os, fs, ks, open, {==}, {==}, {==})

def Wants.any(ws: List<&2, V.Want>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def no_want(-A: Type, -w: V.Want, h: {[w] == Nil{} : List<&2, V.Want>}) -> A:
  K.ft(A, Equal.cong(List<&2, V.Want>, Bool, ws => Wants.any(ws), [w], Nil{}, h))

# when no run is wanted, something is known
def settled(+x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Ctx.Names(), +open: Ctx.Names(), +over: Nm.Trie<Bool>, +hm: Marked(ks, x, open, over), w: Which<x, ps, os, fs, ks, open>, e: {Go.Wanted(False{}, x, ps, os, fs, ks, open, over) == Nil{} : List<&2, V.Want>}) -> Known<x, ps, os, fs, ks, open>:
  match w:
    case Which.known{h}:
      h
    case Which.blank{h}:
      no_want(Known<x, ps, os, fs, ks, open>, V.Want{ks, 0n}, (%wanted(x, ps, os, fs, ks, open, over, hm, h) : {_ == Nil{} : List<&2, V.Want>}; e))

def step_told(told: Bool, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Ctx.Names(), +open: Ctx.Names(), et: {V.Fails.told(fs, ks, V.Names.part(ks, x), open) == told : Bool}, h: Go.Le(1n, V.Fails.step(fs, ks, V.Names.part(ks, x), open))) -> Known<x, ps, os, fs, ks, open>:
  match told:
    case True{}:
      Known.told{et}
    case False{}:
      K.ff(Known<x, ps, os, fs, ks, open>, (%none_step(fs, ks, V.Names.part(ks, x), open, et) : Go.Le(1n, _); h))

def Of(-ks: Ctx.Names(), -open: Ctx.Names(), t: V.Tried) -> Data:
  match t:
    case V.Tried{_, x, ps, os, fs, _, _}:
      Known<x, ps, os, fs, ks, open>

# so it is after a run that served the question
def after(t: V.Tried, +ks: Ctx.Names(), +open: Ctx.Names(), +over: Nm.Trie<Bool>, +hm: Marked(ks, V.Tried.x(t), open, over), a: Go.After<ks, open, over, 0n, t>) -> Of(ks, open, t):
  match t a:
    case V.Tried{_, +x, +ps, +os, +fs, _, _} Go.After.done{Sp.And{e, _}}:
      settled(x, ps, os, fs, ks, open, over, hm, which(x, ps, os, fs, ks, open), e)
    case V.Tried{_, +x, +ps, +os, +fs, _, _} Go.After.more{h}:
      step_told(V.Fails.told(fs, ks, V.Names.part(ks, x), open), x, ps, os, fs, ks, open, {==}, h)
