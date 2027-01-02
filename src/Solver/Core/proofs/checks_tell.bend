import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../rest.bend as Y
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_last.bend as Ls
import ./checks_run.bend as Ru
import ./solver_over.bend as Ov
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# What the last run tells comes out
# =================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Hints() -> Data:
  List<&2, Sl.Hint>

# Lists of hints
# --------------

def Lists(hs: Hints(), h: Sl.Hint) -> Type:
  Sl.Lists(Sl.Hint, hs, h)

def app_l(hs: Hints(), -gs: Hints(), -h: Sl.Hint, l: Lists(hs, h)) -> Lists(Te.append.of2(hs, gs), h):
  match hs l:
    case Nil{} l:
      Empty.absurd(Lists(gs, h), l)
    case Con{_, _} Inl{_}:
      l
    case Con{_, rest} Inr{l}:
      Inr{app_l(rest, gs, h, l)}

def app_r(hs: Hints(), -gs: Hints(), -h: Sl.Hint, l: Lists(gs, h)) -> Lists(Te.append.of2(hs, gs), h):
  match hs:
    case Nil{}:
      l
    case Con{_, rest}:
      Inr{app_r(rest, gs, h, l)}

type Mem<-w: V.Why, -ws: List<&2, V.Why>> is Data:
  Mem.here{rest: List<&2, V.Why>, e: {ws == Con{w, rest} : List<&2, V.Why>}}
  Mem.next{x: V.Why, rest: List<&2, V.Why>, e: {ws == Con{x, rest} : List<&2, V.Why>}, m: Mem<w, rest>}

def every_next(ws: List<&2, V.Why>, +all: List<&2, V.Why>, +x: V.Why, h: Sp.Every(V.Why, ws, w => Mem<w, all>)) -> Sp.Every(V.Why, ws, w => Mem<w, Con{x, all}>):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Sp.And{a, b}:
      Sp.And{Mem.next{x, all, {==}, a}, every_next(rest, all, x, b)}

def every_mem(ws: List<&2, V.Why>) -> Sp.Every(V.Why, ws, w => Mem<w, ws>):
  match ws:
    case Nil{}:
      Unit{}
    case Con{+w, +rest}:
      Sp.And{Mem.here{rest, {==}}, every_next(rest, rest, w, every_mem(rest))}

def Whys.any(ws: List<&2, V.Why>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def Whys.k(ws: List<&2, V.Why>) -> Name():
  match ws:
    case Nil{}:
      ws
    case Con{V.Why{_, k, _}, _}:
      k

def Whys.b(ws: List<&2, V.Why>) -> Word(8n):
  match ws:
    case Nil{}:
      Sd.Byte.from_u32(0)
    case Con{V.Why{_, _, b}, _}:
      b

def Whys.tail(ws: List<&2, V.Why>) -> List<&2, V.Why>:
  match ws:
    case Nil{}:
      ws
    case Con{_, rest}:
      rest

def no_fail(-G: Type, -y: V.Failed, -more: Go.Fs(), e: {Nil{} == Con{y, more} : Go.Fs()}) -> G:
  K.ff(G, (%e : {V.Fails.any(Nil{}) == V.Fails.any(_) : Bool}; {==}))

def fail_head(+x: V.Failed, -rest: Go.Fs(), -y: V.Failed, -more: Go.Fs(), e: {Con{x, rest} == Con{y, more} : Go.Fs()}) -> {x == y : V.Failed}:
  Equal.cong(Go.Fs(), V.Failed, z => {\{Nil: x; \{Con: f => _ => f; \{}}} : @fs2: Go.Fs() -> V.Failed}(z), Con{x, rest}, Con{y, more}, e)

def fail_tail(-x: V.Failed, -rest: Go.Fs(), -y: V.Failed, -more: Go.Fs(), e: {Con{x, rest} == Con{y, more} : Go.Fs()}) -> {rest == more : Go.Fs()}:
  Equal.cong(Go.Fs(), Go.Fs(), z => {\{Nil: Nil{}; \{Con: _ => rest2 => rest2; \{}}} : @fs2: Go.Fs() -> Go.Fs()}(z), Con{x, rest}, Con{y, more}, e)

def whys_rest(why: List<&2, V.Why>, +cs: List<&2, Sl.Choice>, +s: Nm.Trie<Bool>, +rest: Hints(), -h: Sl.Hint, l: Lists(rest, h)) -> Lists(V.Whys.hints(why, cs, s, rest), h):
  match why:
    case Nil{}:
      l
    case Con{V.Why{_, +k, +b}, +more}:
      whys_rest(more, cs, s, V.Why.put.hint(Y.Marks.has(k, s), cs, k, b, rest), h, {\{True: Inr{l}; \{False: l; \{}}} : @b2: Bool -> Lists(V.Why.put.hint(b2, cs, k, b, rest), h)}(Y.Marks.has(k, s)))

def whys_mem(why: List<&2, V.Why>, +cs: List<&2, Sl.Choice>, +s: Nm.Trie<Bool>, +rest: Hints(), +j: Nat, +k: Name(), +b: Word(8n), m: Mem<V.Why{j, k, b}, why>, +hk: K.Yes(Y.Marks.has(k, s)), +hb: K.Yes(Te.refuses.to_u32(b))) ->
  Lists(V.Whys.hints(why, cs, s, rest), Sl.Hint.refused{cs, k, b}):
  match why m:
    case Nil{} Mem.here{more, e}:
      K.ft(Lists(rest, Sl.Hint.refused{cs, k, b}), (%Equal.sym(List<&2, V.Why>, why, Con{V.Why{j, k, b}, more}, e) : {Whys.any(Con{V.Why{j, k, b}, more}) == Whys.any(_) : Bool}; {==}))
    case Nil{} Mem.next{y, more, e, _}:
      K.ft(Lists(rest, Sl.Hint.refused{cs, k, b}), (%Equal.sym(List<&2, V.Why>, why, Con{y, more}, e) : {Whys.any(Con{y, more}) == Whys.any(_) : Bool}; {==}))
    case Con{V.Why{+j0, +k0, +b0}, +more} Mem.here{more2, +e}:
      -t1: Sl.Hint = Sl.Hint.refused{cs, k, b}
      %Equal.sym(Name(), k0, k, (%e : {Whys.k(why) == Whys.k(_) : Name()}; {==})) : Lists(V.Whys.hints(more, cs, s, V.Why.put.hint(Y.Marks.has(_, s), cs, _, b0, rest)), t1)
      %Equal.sym(Word(8n), b0, b, (%e : {Whys.b(why) == Whys.b(_) : Word(8n)}; {==})) : Lists(V.Whys.hints(more, cs, s, V.Why.put.hint(Y.Marks.has(k, s), cs, k, _, rest)), t1)
      whys_rest(more, cs, s, V.Why.put.hint(Y.Marks.has(k, s), cs, k, b, rest), t1,
        (%Equal.sym(Bool, Y.Marks.has(k, s), True{}, hk) : Lists(V.Why.put.hint(_, cs, k, b, rest), t1);
         %Equal.sym(Bool, Te.refuses.to_u32(b), True{}, hb) : Lists(Con{V.Hint.said.if(_, cs, k, b), rest}, t1); Inl{{==}}))
    case Con{V.Why{+j0, +k0, +b0}, +more} Mem.next{y, more2, +e, m}:
      whys_mem(more, cs, s, V.Why.put.hint(Y.Marks.has(k0, s), cs, k0, b0, rest), j, k, b,
        (%Equal.sym(List<&2, V.Why>, more, more2, (%e : {Whys.tail(why) == Whys.tail(_) : List<&2, V.Why>}; {==})) : Mem<V.Why{j, k, b}, _>; m), hk, hb)

def failed_mem(f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), +j: Nat, +k: Name(), +b: Word(8n), hs: K.Yes(V.Job.serves(V.Failed.j(f), ks, c, open)), +ec: {Ru.Job.choices(V.Failed.j(f)) == Nil{} : List<&2, Sl.Choice>},
  m: Mem<V.Why{j, k, b}, Ls.Failed.why(f)>, +hk: K.Yes(Y.Marks.has(k, V.Part.s(c))), +hb: K.Yes(Te.refuses.to_u32(b))) -> Lists(V.Failed.hints(f, ks, c, open), Sl.Hint.refused{Nil{}, k, b}):
  match f:
    case V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, _}:
      %Equal.sym(Bool, V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, c, open), True{}, hs) : Lists(V.Failed.hints.if(Bool.and(Bool.or(fit, Bool.not(V.Choices.any(choices))), _), choices, why, c), Sl.Hint.refused{Nil{}, k, b})
      %Equal.sym(List<&2, Sl.Choice>, choices, Nil{}, ec) : Lists(V.Failed.hints.if(Bool.and(Bool.or(fit, Bool.not(V.Choices.any(_))), True{}), _, why, c), Sl.Hint.refused{Nil{}, k, b})
      %Equal.sym(Bool, Bool.or(fit, True{}), True{}, Bo.or.r(fit, True{}, {==})) : Lists(V.Failed.hints.if(Bool.and(_, True{}), Nil{}, why, c), Sl.Hint.refused{Nil{}, k, b})
      whys_mem(why, Nil{}, V.Part.s(c), Nil{}, j, k, b, m, hk, hb)

# The hints of all runs
# ---------------------

def said_mem(fs: Go.Fs(), +f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), -h: Sl.Hint, m: Ls.Among<f, fs>, l: Lists(V.Failed.hints(f, ks, c, open), h)) -> Lists(V.Fails.said(fs, ks, c, open), h):
  match fs m:
    case Nil{} Ls.Among.here{more, e}:
      no_fail(Lists(fs, h), f, more, e)
    case Nil{} Ls.Among.next{y, more, e, _}:
      no_fail(Lists(fs, h), y, more, e)
    case Con{+x, +rest} Ls.Among.here{more, e}:
      app_l(V.Failed.hints(x, ks, c, open), V.Fails.said(rest, ks, c, open), h, (%Equal.sym(V.Failed, x, f, fail_head(x, rest, f, more, e)) : Lists(V.Failed.hints(_, ks, c, open), h); l))
    case Con{+x, +rest} Ls.Among.next{y, more, e, m}:
      app_r(V.Failed.hints(x, ks, c, open), V.Fails.said(rest, ks, c, open), h, said_mem(rest, f, ks, c, open, h, (%Equal.sym(Go.Fs(), rest, more, fail_tail(x, rest, y, more, e)) : Ls.Among<f, _>; m), l))

def told_mem(fs: Go.Fs(), +f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), m: Ls.Among<f, fs>, hs: K.Yes(V.Job.serves(V.Failed.j(f), ks, c, open))) -> K.Yes(V.Fails.told(fs, ks, c, open)):
  match fs m:
    case Nil{} Ls.Among.here{more, e}:
      no_fail(K.Yes(V.Fails.told(fs, ks, c, open)), f, more, e)
    case Nil{} Ls.Among.next{y, more, e, _}:
      no_fail(K.Yes(V.Fails.told(fs, ks, c, open)), y, more, e)
    case Con{+x, +rest} Ls.Among.here{more, e}:
      Bo.or.l(V.Job.serves(V.Failed.j(x), ks, c, open), V.Fails.told(rest, ks, c, open), (%Equal.sym(V.Failed, x, f, fail_head(x, rest, f, more, e)) : K.Yes(V.Job.serves(V.Failed.j(_), ks, c, open)); hs))
    case Con{+x, +rest} Ls.Among.next{y, more, e, m}:
      Bo.or.r(V.Job.serves(V.Failed.j(x), ks, c, open), V.Fails.told(rest, ks, c, open), told_mem(rest, f, ks, c, open, (%Equal.sym(Go.Fs(), rest, more, fail_tail(x, rest, y, more, e)) : Ls.Among<f, _>; m), hs))

def clear_mem(fs: Go.Fs(), +f: V.Failed, +ks: Names(), +c: V.Part, m: Ls.Among<f, fs>, hs: K.Yes(V.Failed.clears(f, ks, c))) -> K.Yes(V.Fails.clear(fs, ks, c)):
  match fs m:
    case Nil{} Ls.Among.here{more, e}:
      no_fail(K.Yes(V.Fails.clear(fs, ks, c)), f, more, e)
    case Nil{} Ls.Among.next{y, more, e, _}:
      no_fail(K.Yes(V.Fails.clear(fs, ks, c)), y, more, e)
    case Con{+x, +rest} Ls.Among.here{more, e}:
      Bo.or.l(V.Failed.clears(x, ks, c), V.Fails.clear(rest, ks, c), (%Equal.sym(V.Failed, x, f, fail_head(x, rest, f, more, e)) : K.Yes(V.Failed.clears(_, ks, c)); hs))
    case Con{+x, +rest} Ls.Among.next{y, more, e, m}:
      Bo.or.r(V.Failed.clears(x, ks, c), V.Fails.clear(rest, ks, c), clear_mem(rest, f, ks, c, (%Equal.sym(Go.Fs(), rest, more, fail_tail(x, rest, y, more, e)) : Ls.Among<f, _>; m), hs))

# No hint of a run that serves the question has a choice
# -----------------------------------------------------

def Bare(h: Sl.Hint) -> Data:
  match h:
    case Sl.Hint.refused{cs, _, _}:
      {cs == Nil{} : List<&2, Sl.Choice>}
    case Sl.Hint.gave_up{_, _, _}:
      Unit
    case _:
      Sp.Never()

def Bares(hs: Hints()) -> Data:
  Sp.Every(Sl.Hint, hs, h => Bare(h))

def whys_bare(why: List<&2, V.Why>, +s: Nm.Trie<Bool>, +rest: Hints(), +a: Bares(rest)) -> Bares(V.Whys.hints(why, Nil{}, s, rest)):
  match why:
    case Nil{}:
      a
    case Con{V.Why{_, +k, +b}, +more}:
      whys_bare(more, s, V.Why.put.hint(Y.Marks.has(k, s), Nil{}, k, b, rest), By.bool(Y.Marks.has(k, s), is_in => Bares(V.Why.put.hint(is_in, Nil{}, k, b, rest)), Sp.And{By.bool(Te.refuses.to_u32(b), r => Bare(V.Hint.said.if(r, Nil{}, k, b)), {==}, Unit{}), a}, a))

def app_bare(hs: Hints(), -gs: Hints(), a: Bares(hs), b: Bares(gs)) -> Bares(Te.append.of2(hs, gs)):
  match hs a:
    case Nil{} _:
      b
    case Con{_, rest} Sp.And{h, a}:
      Sp.And{h, app_bare(rest, gs, a, b)}

# The same hint is listed once
# ----------------------------

def Bytes.head(bs: Name()) -> Word(8n):
  match bs:
    case Nil{}:
      Sd.Byte.from_u32(0)
    case Con{b, _}:
      b

def Key(k: Name(), b: Word(8n)) -> Name():
  Con{Sd.Byte.from_u32(1), Con{b, k}}

def key_same(h: Sl.Hint, +k: Name(), +b: Word(8n), a: Bare(h), e: {V.Hint.key(h) == Key(k, b) : Name()}) -> {h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}:
  match h:
    case Sl.Hint.refused{+cs, +k0, +b0}:
      +e = Equal.cong(Name(), Name(), z => Sd.Name.tail(z), Key(k0, b0), Key(k, b), e)
      %Equal.sym(List<&2, Sl.Choice>, cs, Nil{}, a) : {Sl.Hint.refused{_, k0, b0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}
      %e : {Sl.Hint.refused{Nil{}, k0, b0} == Sl.Hint.refused{Nil{}, Sd.Name.tail(_), b} : Sl.Hint}
      %e : {Sl.Hint.refused{Nil{}, k0, b0} == Sl.Hint.refused{Nil{}, k0, Bytes.head(_)} : Sl.Hint}
      {==}
    case Sl.Hint.gave_up{_, +k0, +b0}:
      K.ff({h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, Equal.cong(Name(), Bool, z => U32.is_eq(Sd.Byte.to_u32(Bytes.head(z)), 1), Con{Sd.Byte.from_u32(0), Con{b0, k0}}, Key(k, b), e))
    case Sl.Hint.partial{_, _}:
      K.ff({h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.fix{_, _}:
      K.ff({h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.cut{_}:
      K.ff({h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.missing{_, _}:
      K.ff({h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.twice{_, _}:
      K.ff({h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.headed{_, _, _, _}:
      K.ff({h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.fuel{_, _}:
      K.ff({h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.open{_, _}:
      K.ff({h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.guess{_, _, _}:
      K.ff({h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)

def Marks() -> Data:
  Nm.Trie<Bool>

def R(k: Name(), b: Word(8n)) -> Sl.Hint:
  Sl.Hint.refused{Nil{}, k, b}

# the hint at the head is the one that we look for
def once_here(+h: Sl.Hint, +rest: Hints(), +seen: Marks(), +k: Name(), +b: Word(8n), e: {h == R(k, b) : Sl.Hint}, +hn: K.No(Y.Marks.has(Key(k, b), seen))) -> Lists(V.Hints.once(Con{h, rest}, seen), R(k, b)):
  %Equal.sym(Sl.Hint, h, R(k, b), e) : Lists(V.Hints.once(Con{_, rest}, seen), R(k, b))
  %Equal.sym(Bool, Y.Marks.has(Key(k, b), seen), False{}, hn) : Lists(V.Hint.put(_, R(k, b), V.Hints.once(rest, Y.Marks.put(Key(k, b), seen))), R(k, b))
  Inl{{==}}

def once_mem(hs: Hints(), +seen: Marks(), +k: Name(), +b: Word(8n), a: Bares(hs), l: Lists(hs, R(k, b)), +hn: K.No(Y.Marks.has(Key(k, b), seen))) -> Lists(V.Hints.once(hs, seen), R(k, b)):
  match hs a l:
    case Nil{} _ l:
      Empty.absurd(Lists(V.Hints.once(hs, seen), R(k, b)), l)
    case Con{+h, +rest} Sp.And{_, _} Inl{e}:
      once_here(h, rest, seen, k, b, e, hn)
    case Con{+h, +rest} Sp.And{x, a} Inr{l}:
      +t1 = Y.Marks.put(V.Hint.key(h), seen)
      {\{True: es2 => once_here(h, rest, seen, k, b, key_same(h, k, b, x, Equal.sym(Name(), Key(k, b), V.Hint.key(h), Np.name.eq(Key(k, b), V.Hint.key(h), es2))), hn); \{False: es2 => {\{True: once_mem(rest, t1, k, b, a, l, Ov.put_other(Key(k, b), V.Hint.key(h), seen, es2, hn)); \{False: Inr{once_mem(rest, t1, k, b, a, l, Ov.put_other(Key(k, b), V.Hint.key(h), seen, es2, hn))}; \{}}} : @seen2: Bool -> Lists(V.Hint.put(seen2, h, V.Hints.once(rest, t1)), R(k, b))}(Y.Marks.has(V.Hint.key(h), seen)); \{}}} : @same2: Bool -> @es2: {Sd.Name.is_eq(Key(k, b), V.Hint.key(h)) == same2 : Bool} -> Lists(V.Hints.once(Con{h, rest}, seen), R(k, b))}(Sd.Name.is_eq(Key(k, b), V.Hint.key(h)), {==})
