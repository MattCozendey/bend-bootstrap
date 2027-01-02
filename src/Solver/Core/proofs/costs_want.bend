import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../ones.bend as On
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ../../../Shared/proofs/split.bend as By

# What a question wants of which nothing is known
# ===============================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Fs() -> Data:
  List<&2, V.Failed>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# not proven, not clear, and no run told of it
type Blank<-x: Sh.Shelf, -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, -fs: Fs(), -ks: Names(), -open: Names()> is Data:
  Blank{ea: No(V.Known.all(ks, ps, os)), ec: No(V.Fails.clear(fs, ks, V.Names.part(ks, x))), et: No(V.Fails.told(fs, ks, V.Names.part(ks, x), open))}

# a question that rests on a hole by the marks has one in its part
def Marked(+ks: Names(), x: Sh.Shelf, open: Names(), over: Nm.Trie<Bool>) -> Data:
  Is(Bool.or(Bool.not(Y.Names.meet(ks, over)), V.Part.meets(V.Names.part(ks, x), open)))

def none_l(a: Bool, -b: Bool, h: No(Bool.or(a, b))) -> No(a):
  match a:
    case True{}:
      K.ft(No(a), h)
    case False{}:
      {==}

def none_r(a: Bool, -b: Bool, h: No(Bool.or(a, b))) -> No(b):
  match a:
    case True{}:
      K.ft(No(b), h)
    case False{}:
      h

def short(fs: Fs(), +ks: Names(), +c: V.Part, +open: Names(), +holed: Bool, +hm: Is(Bool.or(Bool.not(holed), V.Part.meets(c, open))), +h: No(V.Fails.told(fs, ks, c, open))) -> No(V.Fails.enough(False{}, fs, ks, holed)):
  match fs:
    case Nil{}:
      {==}
    case Con{V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, _}, +rest}:
      +sv = V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, c, open)
      +x = Bool.or(Bool.not(V.Part.is_empty(old)), V.Whys.give_up(why))
      By.bool(Bool.and(Bool.and(fit, Bool.or(holed, Bool.not(V.Choices.any(choices)))), Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(Bool.and(False{}, x)))), a => @ha: No(a) -> No(Bool.or(a, V.Fails.enough(False{}, rest, ks, holed))), ha => ha, ha => short(rest, ks, c, open, holed, hm, none_r(sv, V.Fails.told(rest, ks, c, open), h)))({\{True: fit2 => inside2 => any2 => holed2 => meets2 => hm2 => h2 => K.ft(No(Bool.and(Bool.and(fit2, Bool.or(holed2, Bool.not(any2))), Bool.and(inside2, True{}))), h2); \{False: \{False: _ => _ => _ => _ => hm2 => h2 => {==}; \{True: \{False: \{True: \{True: _ => hm2 => h2 => {==}; \{False: _ => hm2 => h2 => {==}; \{}}}; \{False: \{True: _ => hm2 => h2 => {==}; \{False: _ => hm2 => h2 => {==}; \{}}}; \{}}}; \{True: \{False: \{True: _ => hm2 => h2 => K.ft(No(True{}), h2); \{False: _ => hm2 => h2 => K.ft(No(True{}), h2); \{}}}; \{True: \{False: _ => hm2 => h2 => {==}; \{True: \{True: hm2 => h2 => K.ft(No(True{}), h2); \{False: hm2 => h2 => K.ff(No(True{}), hm2); \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}} : @same2: Bool -> @fit3: Bool -> @inside3: Bool -> @any3: Bool -> @holed3: Bool -> @meets3: Bool -> @hm2: Is(Bool.or(Bool.not(holed3), meets3)) -> @h2: No(Bool.or(same2, Bool.and(fit3, Bool.and(inside3, Bool.or(Bool.not(any3), meets3))))) -> No(Bool.and(Bool.and(fit3, Bool.or(holed3, Bool.not(any3))), Bool.and(inside3, Bool.not(Bool.and(False{}, x)))))}(V.Names.same(asked, ks), fit, Y.Names.in(ks, V.Part.s(p)), V.Choices.any(choices), holed, V.Part.meets(c, open), hm, none_l(sv, V.Fails.told(rest, ks, c, open), h)))

def none_step(fs: Fs(), +ks: Names(), +c: V.Part, +open: Names(), +h: No(V.Fails.told(fs, ks, c, open))) -> {V.Fails.step(fs, ks, c, open) == 0n : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +sv = V.Job.serves(V.Failed.j(f), ks, c, open)
      %Equal.sym(Bool, sv, False{}, none_l(sv, V.Fails.told(rest, ks, c, open), h)) : {Nat.max(V.Nat.if(_, 1n+V.Failed.step(f), 0n), V.Fails.step(rest, ks, c, open)) == 0n : Nat}
      none_step(rest, ks, c, open, none_r(sv, V.Fails.told(rest, ks, c, open), h))

# the first run is wanted
def wanted(+x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +hm: Marked(ks, x, open, over), b: Blank<x, ps, os, fs, ks, open>) -> {Go.Wanted(False{}, x, ps, os, fs, ks, open, over) == [V.Want{ks, 0n}] : List<&2, V.Want>}:
  match b:
    case Blank{ea, ec, +et}:
      %Equal.sym(Bool, V.Known.all(ks, ps, os), False{}, ea) : {V.Want.look(_, False{}, x, fs, ks, open, over, Nil{}) == [V.Want{ks, 0n}] : List<&2, V.Want>}
      %Equal.sym(Bool, V.Fails.enough(False{}, fs, ks, Y.Names.meet(ks, over)), False{}, short(fs, ks, V.Names.part(ks, x), open, Y.Names.meet(ks, over), hm, et)) : {V.Want.read(_, V.Fails.near(fs, ks), False{}, x, fs, ks, open, Nil{}) == [V.Want{ks, 0n}] : List<&2, V.Want>}
      By.bool(V.Fails.near(fs, ks), near => {V.Want.read(False{}, near, False{}, x, fs, ks, open, Nil{}) == [V.Want{ks, 0n}] : List<&2, V.Want>}, (+c = V.Names.part(ks, x); %Equal.sym(Bool, V.Fails.clear(fs, ks, c), False{}, ec) : {V.Want.if(Bool.or(_, V.Fails.told(fs, ks, c, open)), ks, V.Fails.step(fs, ks, c, open), Nil{}) == [V.Want{ks, 0n}] : List<&2, V.Want>}; %Equal.sym(Bool, V.Fails.told(fs, ks, c, open), False{}, et) : {V.Want.if(_, ks, V.Fails.step(fs, ks, c, open), Nil{}) == [V.Want{ks, 0n}] : List<&2, V.Want>}; %Equal.sym(Nat, V.Fails.step(fs, ks, c, open), 0n, none_step(fs, ks, c, open, et)) : {[V.Want{ks, _}] == [V.Want{ks, 0n}] : List<&2, V.Want>}; {==}), {==})

# Something is known
# ------------------

type Known<-x: Sh.Shelf, -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, -fs: Fs(), -ks: Names(), -open: Names()> is Data:
  Known.all{e: Is(V.Known.all(ks, ps, os))}
  Known.clear{e: Is(V.Fails.clear(fs, ks, V.Names.part(ks, x)))}
  Known.told{e: Is(V.Fails.told(fs, ks, V.Names.part(ks, x), open))}

type Which<-x: Sh.Shelf, -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, -fs: Fs(), -ks: Names(), -open: Names()> is Data:
  Which.known{h: Known<x, ps, os, fs, ks, open>}
  Which.blank{h: Blank<x, ps, os, fs, ks, open>}

def which(+x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Names(), +open: Names()) -> Which<x, ps, os, fs, ks, open>:
  {\{True: _ => _ => ea2 => ec2 => et2 => Which.known{Known.all{ea2}}; \{False: \{True: _ => ea2 => ec2 => et2 => Which.known{Known.clear{ec2}}; \{False: \{True: ea2 => ec2 => et2 => Which.known{Known.told{et2}}; \{False: ea2 => ec2 => et2 => Which.blank{Blank{ea2, ec2, et2}}; \{}}}; \{}}}; \{}}} : @a2: Bool -> @c2: Bool -> @t2: Bool -> @ea2: {V.Known.all(ks, ps, os) == a2 : Bool} -> @ec2: {V.Fails.clear(fs, ks, V.Names.part(ks, x)) == c2 : Bool} -> @et2: {V.Fails.told(fs, ks, V.Names.part(ks, x), open) == t2 : Bool} -> Which<x, ps, os, fs, ks, open>}(V.Known.all(ks, ps, os), V.Fails.clear(fs, ks, V.Names.part(ks, x)), V.Fails.told(fs, ks, V.Names.part(ks, x), open), {==}, {==}, {==})

# when no run is wanted, something is known
def settled(+x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +hm: Marked(ks, x, open, over), w: Which<x, ps, os, fs, ks, open>, e: {Go.Wanted(False{}, x, ps, os, fs, ks, open, over) == Nil{} : List<&2, V.Want>}) -> Known<x, ps, os, fs, ks, open>:
  match w:
    case Which.known{h}:
      h
    case Which.blank{h}:
      K.ft(Known<x, ps, os, fs, ks, open>, Equal.cong(List<&2, V.Want>, Bool, ws => {\{Nil: False{}; \{Con: _ => _ => True{}; \{}}} : @ws2: List<&2, V.Want> -> Bool}(ws), [V.Want{ks, 0n}], Nil{}, (%wanted(x, ps, os, fs, ks, open, over, hm, h) : {_ == Nil{} : List<&2, V.Want>}; e)))

def Of(-ks: Names(), -open: Names(), t: V.Tried) -> Data:
  match t:
    case V.Tried{_, x, ps, os, fs, _, _}:
      Known<x, ps, os, fs, ks, open>

# so it is after a run that served the question
def after(t: V.Tried, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +hm: Marked(ks, V.Tried.x(t), open, over), a: Go.After<ks, open, over, 0n, t>) -> Of(ks, open, t):
  match t a:
    case V.Tried{_, +x, +ps, +os, +fs, _, _} Go.After.done{Sp.And{e, _}}:
      settled(x, ps, os, fs, ks, open, over, hm, which(x, ps, os, fs, ks, open), e)
    case V.Tried{_, +x, +ps, +os, +fs, _, _} Go.After.more{h}:
      By.bool.of(V.Fails.told(fs, ks, V.Names.part(ks, x), open), told => Known<x, ps, os, fs, ks, open>, et => Known.told{et}, et => K.ff(Known<x, ps, os, fs, ks, open>, (%none_step(fs, ks, V.Names.part(ks, x), open, et) : Go.Le(1n, _); h)))
