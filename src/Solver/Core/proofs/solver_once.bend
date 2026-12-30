import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ./solver_last.bend as Lt
import ./solver_check.bend as Ck
import ./ctx.bend as Ctx

# What a question was told stays
# ==============================

def Hints() -> Data:
  List<&2, Sl.Hint>

# a implies c, and b implies d
def or_in(a: Bool, -b: Bool, c: Bool, -d: Bool, h: Bo.True(Bool.or(a, b)), l: Bo.True(a) -> Bo.True(c), r: Bo.True(b) -> Bo.True(d)) -> Bo.True(Bool.or(c, d)):
  match a:
    case True{}:
      Bo.or.l(c, d, l({==}))
    case False{}:
      Bo.or.r(c, d, r(h))

# A hint that lasts is in the list
# --------------------------------

def Last(hs: Hints()) -> Bool:
  Lt.Last(hs)

# no hint that lasts was seen
def Fresh(-seen: Ctx.Marks()) -> Type:
  @k: Ctx.Name() -> Bo.False(Y.Marks.has(Con{V.Lasts.byte(True{}), k}, seen))

def put_last(b: Bool, +h: Sl.Hint, -rest: Hints(), eb: Bo.False(b), hl: Bo.True(V.Hint.lasts(h))) -> Bo.True(Last(V.Hint.put(b, h, rest))):
  match b:
    case True{}:
      K.ft(Bo.True(Last(rest)), eb)
    case False{}:
      Bo.or.l(V.Hint.lasts(h), Last(rest), hl)

def put_rest(b: Bool, +h: Sl.Hint, -rest: Hints(), hr: Bo.True(Last(rest))) -> Bo.True(Last(V.Hint.put(b, h, rest))):
  match b:
    case True{}:
      hr
    case False{}:
      Bo.or.r(V.Hint.lasts(h), Last(rest), hr)

# the key of a hint that lasts is new
def key_new(-l: Bool, -k: Ctx.Name(), +seen: Ctx.Marks(), el: Bo.True(l), f: Bo.False(Y.Marks.has(Con{V.Lasts.byte(True{}), k}, seen))) -> Bo.False(Y.Marks.has(Con{V.Lasts.byte(l), k}, seen)):
  %Equal.sym(Bool, l, True{}, el) : Bo.False(Y.Marks.has(Con{V.Lasts.byte(_), k}, seen))
  f

# the key of another one hides none
def key_old(-l: Bool, +j: Ctx.Name(), +k: Ctx.Name(), +seen: Ctx.Marks(), el: Bo.False(l), f: Bo.False(Y.Marks.has(Con{V.Lasts.byte(True{}), k}, seen))) ->
  Bo.False(Y.Marks.has(Con{V.Lasts.byte(True{}), k}, Y.Marks.put(Con{V.Lasts.byte(l), j}, seen))):
  %Equal.sym(Bool, l, False{}, el) : Bo.False(Y.Marks.has(Con{V.Lasts.byte(True{}), k}, Y.Marks.put(Con{V.Lasts.byte(_), j}, seen)))
  Ck.marks_put(False{}, Con{V.Lasts.byte(False{}), j}, Con{V.Lasts.byte(True{}), k}, seen, False{}, f, Np.name.and(j, False{}, k))

def once_step(l: Bool, +h: Sl.Hint, +rest: Hints(), +seen: Ctx.Marks(), +el: {V.Hint.lasts(h) == l : Bool}, f: Fresh(seen), hl: Bo.True(Bool.or(l, Last(rest))),
  go: Fresh(Y.Marks.put(V.Hint.key(h), seen)) -> Bo.True(Last(rest)) -> Bo.True(Last(V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen))))) -> Bo.True(Last(V.Hints.once(Con{h, rest}, seen))):
  match l:
    case True{}:
      put_last(Y.Marks.has(V.Hint.key(h), seen), h, V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)), key_new(V.Hint.lasts(h), V.Hint.said(h), seen, el, f(V.Hint.said(h))), el)
    case False{}:
      put_rest(Y.Marks.has(V.Hint.key(h), seen), h, V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)), go(+k => key_old(V.Hint.lasts(h), V.Hint.said(h), k, seen, el, f(k)), hl))

def once(hs: Hints(), +seen: Ctx.Marks(), f: Fresh(seen), h: Bo.True(Last(hs))) -> Bo.True(Last(V.Hints.once(hs, seen))):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      once_step(V.Hint.lasts(x), x, rest, seen, {==}, f, h, g => l => once(rest, Y.Marks.put(V.Hint.key(x), seen), g, l))

# what is left has only hints of the list
def back_put(b: Bool, +h: Sl.Hint, +rest: Hints(), -all: Bool, p: Bo.True(Last(V.Hint.put(b, h, rest))), go: Bo.True(Last(rest)) -> Bo.True(all)) -> Bo.True(Bool.or(V.Hint.lasts(h), all)):
  match b:
    case True{}:
      Bo.or.r(V.Hint.lasts(h), all, go(p))
    case False{}:
      or_in(V.Hint.lasts(h), Last(rest), V.Hint.lasts(h), all, p, x => x, go)

def back(hs: Hints(), +seen: Ctx.Marks(), h: Bo.True(Last(V.Hints.once(hs, seen)))) -> Bo.True(Last(hs)):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      back_put(Y.Marks.has(V.Hint.key(x), seen), x, V.Hints.once(rest, Y.Marks.put(V.Hint.key(x), seen)), Last(rest), h, l => back(rest, Y.Marks.put(V.Hint.key(x), seen), l))

# Lists that come one after the other
# -----------------------------------

def or_assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def last_append(as: Hints(), +bs: Hints()) -> {Last(List.append(&2, Sl.Hint, as, bs)) == Bool.or(Last(as), Last(bs)) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Bool, Bool.or(V.Hint.lasts(x), Last(List.append(&2, Sl.Hint, rest, bs))), Bool.or(V.Hint.lasts(x), Bool.or(Last(rest), Last(bs))), Bool.or(Bool.or(V.Hint.lasts(x), Last(rest)), Last(bs)),
        Equal.cong(Bool, Bool, b => Bool.or(V.Hint.lasts(x), b), Last(List.append(&2, Sl.Hint, rest, bs)), Bool.or(Last(rest), Last(bs)), last_append(rest, bs)),
        or_assoc(V.Hint.lasts(x), Last(rest), Last(bs)))

def last_both(+as: Hints(), +bs: Hints(), +cs: Hints(), +ds: Hints(), h: Bo.True(Last(List.append(&2, Sl.Hint, as, bs))), l: Bo.True(Last(as)) -> Bo.True(Last(cs)), r: Bo.True(Last(bs)) -> Bo.True(Last(ds))) -> Bo.True(Last(List.append(&2, Sl.Hint, cs, ds))):
  %Equal.sym(Bool, Last(List.append(&2, Sl.Hint, cs, ds)), Bool.or(Last(cs), Last(ds)), last_append(cs, ds)) : Bo.True(_)
  or_in(Last(as), Last(bs), Last(cs), Last(ds), (%last_append(as, bs) : Bo.True(_)
    h), l, r)
