import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../spec.bend as D
import ../laws.bend as La
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_last.bend as Ls
import ./checks_run.bend as Ru
import ./solver_check.bend as Ck
import ./solver_checks.bend as Cs
import ./solver_every.bend as E
import ./solver_failed.bend as Fd
import ./solver_hints.bend as H
import ./solver_letters.bend as Le
import ./solver_out.bend as O
import ./solver_over.bend as Ov
import ./solver_part.bend as Pt
import ./solver_parts.bend as Pa
import ./solver_rest.bend as R
import ./solver_told.bend as To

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

def app_l(hs: Hints(), -gs: Hints(), -h: Sl.Hint, l: Lists(hs, h)) -> Lists(List.append(&2, Sl.Hint, hs, gs), h):
  match hs l:
    case Nil{} l:
      Empty.absurd(Lists(gs, h), l)
    case Con{_, _} Inl{e}:
      Inl{e}
    case Con{_, rest} Inr{l}:
      Inr{app_l(rest, gs, h, l)}

def app_r(hs: Hints(), -gs: Hints(), -h: Sl.Hint, l: Lists(gs, h)) -> Lists(List.append(&2, Sl.Hint, hs, gs), h):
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
    case Con{w, rest} Sp.And{a, b}:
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
      Nil{}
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
      Nil{}
    case Con{_, rest}:
      rest

def Fails.head(fs: Go.Fs(), d: V.Failed) -> V.Failed:
  match fs:
    case Nil{}:
      d
    case Con{f, _}:
      f

def Fails.tail(fs: Go.Fs()) -> Go.Fs():
  match fs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def no_fail(-G: Type, -y: V.Failed, -more: Go.Fs(), e: {Nil{} == Con{y, more} : Go.Fs()}) -> G:
  K.ff(G, Equal.cong(Go.Fs(), Bool, z => V.Fails.any(z), Nil{}, Con{y, more}, e))

def fail_head(+x: V.Failed, -rest: Go.Fs(), -y: V.Failed, -more: Go.Fs(), e: {Con{x, rest} == Con{y, more} : Go.Fs()}) -> {x == y : V.Failed}:
  Equal.cong(Go.Fs(), V.Failed, z => Fails.head(z, x), Con{x, rest}, Con{y, more}, e)

def fail_tail(-x: V.Failed, -rest: Go.Fs(), -y: V.Failed, -more: Go.Fs(), e: {Con{x, rest} == Con{y, more} : Go.Fs()}) -> {rest == more : Go.Fs()}:
  Equal.cong(Go.Fs(), Go.Fs(), z => Fails.tail(z), Con{x, rest}, Con{y, more}, e)

# The hints of one run
# --------------------

def put_rest(b: Bool, -cs: List<&2, Sl.Choice>, -k: Name(), +c: Word(8n), -rest: Hints(), -h: Sl.Hint, l: Lists(rest, h)) -> Lists(V.Why.put.hint(b, cs, k, c, rest), h):
  match b:
    case True{}:
      Inr{l}
    case False{}:
      l

def whys_rest(why: List<&2, V.Why>, +cs: List<&2, Sl.Choice>, +s: Nm.Trie<Bool>, +rest: Hints(), -h: Sl.Hint, l: Lists(rest, h)) -> Lists(V.Whys.hints(why, cs, s, rest), h):
  match why:
    case Nil{}:
      l
    case Con{V.Why{_, +k, +b}, +more}:
      whys_rest(more, cs, s, V.Why.put.hint(Y.Marks.has(k, s), cs, k, b, rest), h, put_rest(Y.Marks.has(k, s), cs, k, b, rest, h, l))

def whys_mem(why: List<&2, V.Why>, +cs: List<&2, Sl.Choice>, +s: Nm.Trie<Bool>, +rest: Hints(), +j: Nat, +k: Name(), +b: Word(8n), m: Mem<V.Why{j, k, b}, why>, +hk: {Y.Marks.has(k, s) == True{} : Bool}, +hb: {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool}) ->
  Lists(V.Whys.hints(why, cs, s, rest), Sl.Hint.refused{cs, k, b}):
  match why m:
    case Nil{} Mem.here{more, e}:
      K.ft(Lists(rest, Sl.Hint.refused{cs, k, b}), Equal.cong(List<&2, V.Why>, Bool, z => Whys.any(z), Con{V.Why{j, k, b}, more}, Nil{}, Equal.sym(List<&2, V.Why>, Nil{}, Con{V.Why{j, k, b}, more}, e)))
    case Nil{} Mem.next{y, more, e, _}:
      K.ft(Lists(rest, Sl.Hint.refused{cs, k, b}), Equal.cong(List<&2, V.Why>, Bool, z => Whys.any(z), Con{y, more}, Nil{}, Equal.sym(List<&2, V.Why>, Nil{}, Con{y, more}, e)))
    case Con{V.Why{+j0, +k0, +b0}, +more} Mem.here{more2, +e}:
      %Equal.sym(Name(), k0, k, Equal.cong(List<&2, V.Why>, Name(), z => Whys.k(z), Con{V.Why{j0, k0, b0}, more}, Con{V.Why{j, k, b}, more2}, e)) : Lists(V.Whys.hints(more, cs, s, V.Why.put.hint(Y.Marks.has(_, s), cs, _, b0, rest)), Sl.Hint.refused{cs, k, b})
      %Equal.sym(Word(8n), b0, b, Equal.cong(List<&2, V.Why>, Word(8n), z => Whys.b(z), Con{V.Why{j0, k0, b0}, more}, Con{V.Why{j, k, b}, more2}, e)) : Lists(V.Whys.hints(more, cs, s, V.Why.put.hint(Y.Marks.has(k, s), cs, k, _, rest)), Sl.Hint.refused{cs, k, b})
      whys_rest(more, cs, s, V.Why.put.hint(Y.Marks.has(k, s), cs, k, b, rest), Sl.Hint.refused{cs, k, b},
        (%Equal.sym(Bool, Y.Marks.has(k, s), True{}, hk) : Lists(V.Why.put.hint(_, cs, k, b, rest), Sl.Hint.refused{cs, k, b});
         %Equal.sym(Bool, Sl.Letter.refuses(Sd.Byte.to_u32(b)), True{}, hb) : Lists(Con{V.Hint.said.if(_, cs, k, b), rest}, Sl.Hint.refused{cs, k, b}); Inl{{==}}))
    case Con{V.Why{+j0, +k0, +b0}, +more} Mem.next{y, more2, +e, m}:
      whys_mem(more, cs, s, V.Why.put.hint(Y.Marks.has(k0, s), cs, k0, b0, rest), j, k, b,
        (%Equal.sym(List<&2, V.Why>, more, more2, Equal.cong(List<&2, V.Why>, List<&2, V.Why>, z => Whys.tail(z), Con{V.Why{j0, k0, b0}, more}, Con{y, more2}, e)) : Mem<V.Why{j, k, b}, _>; m), hk, hb)

def failed_mem(f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), +j: Nat, +k: Name(), +b: Word(8n), hs: {V.Job.serves(V.Failed.j(f), ks, c, open) == True{} : Bool}, +ec: {Ru.Job.choices(V.Failed.j(f)) == Nil{} : List<&2, Sl.Choice>},
  m: Mem<V.Why{j, k, b}, Ls.Failed.why(f)>, +hk: {Y.Marks.has(k, V.Part.s(c)) == True{} : Bool}, +hb: {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool}) -> Lists(V.Failed.hints(f, ks, c, open), Sl.Hint.refused{Nil{}, k, b}):
  match f:
    case V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, _}:
      %Equal.sym(Bool, V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, c, open), True{}, hs) : Lists(V.Failed.hints.if(Bool.and(Bool.or(fit, Bool.not(V.Choices.any(choices))), _), choices, why, c), Sl.Hint.refused{Nil{}, k, b})
      %Equal.sym(List<&2, Sl.Choice>, choices, Nil{}, ec) : Lists(V.Failed.hints.if(Bool.and(Bool.or(fit, Bool.not(V.Choices.any(_))), True{}), _, why, c), Sl.Hint.refused{Nil{}, k, b})
      %Equal.sym(Bool, Bool.or(fit, True{}), True{}, O.or_right(fit, True{}, {==})) : Lists(V.Failed.hints.if(Bool.and(_, True{}), Nil{}, why, c), Sl.Hint.refused{Nil{}, k, b})
      whys_mem(why, Nil{}, V.Part.s(c), Nil{}, j, k, b, m, hk, hb)

# The hints of all runs
# ---------------------

def said_mem(fs: Go.Fs(), +f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), -h: Sl.Hint, m: Ls.Among<f, fs>, l: Lists(V.Failed.hints(f, ks, c, open), h)) -> Lists(V.Fails.said(fs, ks, c, open), h):
  match fs m:
    case Nil{} Ls.Among.here{more, e}:
      no_fail(Lists(Nil{}, h), f, more, e)
    case Nil{} Ls.Among.next{y, more, e, _}:
      no_fail(Lists(Nil{}, h), y, more, e)
    case Con{+x, +rest} Ls.Among.here{more, e}:
      app_l(V.Failed.hints(x, ks, c, open), V.Fails.said(rest, ks, c, open), h, (%Equal.sym(V.Failed, x, f, fail_head(x, rest, f, more, e)) : Lists(V.Failed.hints(_, ks, c, open), h); l))
    case Con{+x, +rest} Ls.Among.next{y, more, e, m}:
      app_r(V.Failed.hints(x, ks, c, open), V.Fails.said(rest, ks, c, open), h, said_mem(rest, f, ks, c, open, h, (%Equal.sym(Go.Fs(), rest, more, fail_tail(x, rest, y, more, e)) : Ls.Among<f, _>; m), l))

def told_mem(fs: Go.Fs(), +f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), m: Ls.Among<f, fs>, hs: {V.Job.serves(V.Failed.j(f), ks, c, open) == True{} : Bool}) -> {V.Fails.told(fs, ks, c, open) == True{} : Bool}:
  match fs m:
    case Nil{} Ls.Among.here{more, e}:
      no_fail({V.Fails.told(Nil{}, ks, c, open) == True{} : Bool}, f, more, e)
    case Nil{} Ls.Among.next{y, more, e, _}:
      no_fail({V.Fails.told(Nil{}, ks, c, open) == True{} : Bool}, y, more, e)
    case Con{+x, +rest} Ls.Among.here{more, e}:
      Ls.or_left(V.Job.serves(V.Failed.j(x), ks, c, open), V.Fails.told(rest, ks, c, open), (%Equal.sym(V.Failed, x, f, fail_head(x, rest, f, more, e)) : {V.Job.serves(V.Failed.j(_), ks, c, open) == True{} : Bool}; hs))
    case Con{+x, +rest} Ls.Among.next{y, more, e, m}:
      Ls.or_right(V.Job.serves(V.Failed.j(x), ks, c, open), V.Fails.told(rest, ks, c, open), told_mem(rest, f, ks, c, open, (%Equal.sym(Go.Fs(), rest, more, fail_tail(x, rest, y, more, e)) : Ls.Among<f, _>; m), hs))

def clear_mem(fs: Go.Fs(), +f: V.Failed, +ks: Names(), +c: V.Part, m: Ls.Among<f, fs>, hs: {V.Failed.clears(f, ks, c) == True{} : Bool}) -> {V.Fails.clear(fs, ks, c) == True{} : Bool}:
  match fs m:
    case Nil{} Ls.Among.here{more, e}:
      no_fail({V.Fails.clear(Nil{}, ks, c) == True{} : Bool}, f, more, e)
    case Nil{} Ls.Among.next{y, more, e, _}:
      no_fail({V.Fails.clear(Nil{}, ks, c) == True{} : Bool}, y, more, e)
    case Con{+x, +rest} Ls.Among.here{more, e}:
      Ls.or_left(V.Failed.clears(x, ks, c), V.Fails.clear(rest, ks, c), (%Equal.sym(V.Failed, x, f, fail_head(x, rest, f, more, e)) : {V.Failed.clears(_, ks, c) == True{} : Bool}; hs))
    case Con{+x, +rest} Ls.Among.next{y, more, e, m}:
      Ls.or_right(V.Failed.clears(x, ks, c), V.Fails.clear(rest, ks, c), clear_mem(rest, f, ks, c, (%Equal.sym(Go.Fs(), rest, more, fail_tail(x, rest, y, more, e)) : Ls.Among<f, _>; m), hs))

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

def said_bare(r: Bool, +k: Name(), +b: Word(8n)) -> Bare(V.Hint.said.if(r, Nil{}, k, b)):
  match r:
    case True{}:
      {==}
    case False{}:
      Unit{}

def put_bare(is_in: Bool, +k: Name(), +b: Word(8n), -rest: Hints(), a: Bares(rest)) -> Bares(V.Why.put.hint(is_in, Nil{}, k, b, rest)):
  match is_in:
    case True{}:
      Sp.And{said_bare(Sl.Letter.refuses(Sd.Byte.to_u32(b)), k, b), a}
    case False{}:
      a

def whys_bare(why: List<&2, V.Why>, +s: Nm.Trie<Bool>, +rest: Hints(), a: Bares(rest)) -> Bares(V.Whys.hints(why, Nil{}, s, rest)):
  match why:
    case Nil{}:
      a
    case Con{V.Why{_, +k, +b}, +more}:
      whys_bare(more, s, V.Why.put.hint(Y.Marks.has(k, s), Nil{}, k, b, rest), put_bare(Y.Marks.has(k, s), k, b, rest, a))

def app_bare(hs: Hints(), -gs: Hints(), a: Bares(hs), b: Bares(gs)) -> Bares(List.append(&2, Sl.Hint, hs, gs)):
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

def Bytes.tail(bs: Name()) -> Name():
  match bs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def Key(k: Name(), b: Word(8n)) -> Name():
  Con{Sd.Byte.from_u32(1), Con{b, k}}

def key_same(h: Sl.Hint, +k: Name(), +b: Word(8n), a: Bare(h), e: {V.Hint.key(h) == Key(k, b) : Name()}) -> {h == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}:
  match h:
    case Sl.Hint.refused{+cs, +k0, +b0}:
      +e = Equal.cong(Name(), Name(), z => Bytes.tail(z), Key(k0, b0), Key(k, b), e)
      %Equal.sym(List<&2, Sl.Choice>, cs, Nil{}, a) : {Sl.Hint.refused{_, k0, b0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}
      %Equal.cong(Name(), Name(), z => Bytes.tail(z), Con{b0, k0}, Con{b, k}, e) : {Sl.Hint.refused{Nil{}, k0, b0} == Sl.Hint.refused{Nil{}, _, b} : Sl.Hint}
      %Equal.cong(Name(), Word(8n), z => Bytes.head(z), Con{b0, k0}, Con{b, k}, e) : {Sl.Hint.refused{Nil{}, k0, b0} == Sl.Hint.refused{Nil{}, k0, _} : Sl.Hint}
      {==}
    case Sl.Hint.gave_up{+cs, +k0, +b0}:
      K.ff({Sl.Hint.gave_up{cs, k0, b0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, Equal.cong(Name(), Bool, z => U32.is_eq(Sd.Byte.to_u32(Bytes.head(z)), 1), Con{Sd.Byte.from_u32(0), Con{b0, k0}}, Key(k, b), e))
    case Sl.Hint.partial{+a0, +b0}:
      K.ff({Sl.Hint.partial{a0, b0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.fix{+a0, +b0}:
      K.ff({Sl.Hint.fix{a0, b0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.cut{+a0}:
      K.ff({Sl.Hint.cut{a0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.missing{+a0, +b0}:
      K.ff({Sl.Hint.missing{a0, b0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.twice{+a0, +b0}:
      K.ff({Sl.Hint.twice{a0, b0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.headed{+a0, +b0, +c0, +d0}:
      K.ff({Sl.Hint.headed{a0, b0, c0, d0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.fuel{+a0, +b0}:
      K.ff({Sl.Hint.fuel{a0, b0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.open{+a0, +b0}:
      K.ff({Sl.Hint.open{a0, b0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)
    case Sl.Hint.guess{+a0, +b0, +c0}:
      K.ff({Sl.Hint.guess{a0, b0, c0} == Sl.Hint.refused{Nil{}, k, b} : Sl.Hint}, a)

def Marks() -> Data:
  Nm.Trie<Bool>

def R(k: Name(), b: Word(8n)) -> Sl.Hint:
  Sl.Hint.refused{Nil{}, k, b}

def put_seen(seen: Bool, -h: Sl.Hint, -rest: Hints(), -r: Sl.Hint, l: Lists(rest, r)) -> Lists(V.Hint.put(seen, h, rest), r):
  match seen:
    case True{}:
      l
    case False{}:
      Inr{l}

# the hint at the head is the one that we look for
def once_here(+h: Sl.Hint, +rest: Hints(), +seen: Marks(), +k: Name(), +b: Word(8n), e: {h == R(k, b) : Sl.Hint}, +hn: {Y.Marks.has(Key(k, b), seen) == False{} : Bool}) -> Lists(V.Hints.once(Con{h, rest}, seen), R(k, b)):
  %Equal.sym(Sl.Hint, h, R(k, b), e) : Lists(V.Hints.once(Con{_, rest}, seen), R(k, b))
  %Equal.sym(Bool, Y.Marks.has(Key(k, b), seen), False{}, hn) : Lists(V.Hint.put(_, R(k, b), V.Hints.once(rest, Y.Marks.put(Key(k, b), seen))), R(k, b))
  Inl{{==}}

def once_next(same: Bool, +h: Sl.Hint, +rest: Hints(), +seen: Marks(), +k: Name(), +b: Word(8n), es: {Sd.Name.is_eq(Key(k, b), V.Hint.key(h)) == same : Bool}, a: Bare(h), +hn: {Y.Marks.has(Key(k, b), seen) == False{} : Bool},
  go: {Y.Marks.has(Key(k, b), Y.Marks.put(V.Hint.key(h), seen)) == False{} : Bool} -> Lists(V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)), R(k, b))) -> Lists(V.Hints.once(Con{h, rest}, seen), R(k, b)):
  match same:
    case True{}:
      once_here(h, rest, seen, k, b, key_same(h, k, b, a, Equal.sym(Name(), Key(k, b), V.Hint.key(h), Np.name.eq(Key(k, b), V.Hint.key(h), es))), hn)
    case False{}:
      put_seen(Y.Marks.has(V.Hint.key(h), seen), h, V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)), R(k, b), go(Ov.put_other(Key(k, b), V.Hint.key(h), seen, es, hn)))

def once_mem(hs: Hints(), +seen: Marks(), +k: Name(), +b: Word(8n), a: Bares(hs), l: Lists(hs, R(k, b)), +hn: {Y.Marks.has(Key(k, b), seen) == False{} : Bool}) -> Lists(V.Hints.once(hs, seen), R(k, b)):
  match hs a l:
    case Nil{} _ l:
      Empty.absurd(Lists(V.Hints.once(Nil{}, seen), R(k, b)), l)
    case Con{+h, +rest} Sp.And{_, _} Inl{e}:
      once_here(h, rest, seen, k, b, e, hn)
    case Con{+h, +rest} Sp.And{x, a} Inr{l}:
      once_next(Sd.Name.is_eq(Key(k, b), V.Hint.key(h)), h, rest, seen, k, b, {==}, x, hn, n => once_mem(rest, Y.Marks.put(V.Hint.key(h), seen), k, b, a, l, n))
