import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ./solver_last.bend as Lt
import ./solver_check.bend as Ck
import ../../../Shared/proofs/split.bend as By

# What a question was told stays
# ==============================

def Name() -> Data:
  List<&2, Word(8n)>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def or_right(c: Bool, -d: Bool, h: Is(d)) -> Is(Bool.or(c, d)):
  %Equal.sym(Bool, d, True{}, h) : Is(Bool.or(c, _))
  K.or.t(c)

# a implies c, and b implies d
def or_in(a: Bool, -b: Bool, c: Bool, -d: Bool, h: Is(Bool.or(a, b)), l: Is(a) -> Is(c), r: Is(b) -> Is(d)) -> Is(Bool.or(c, d)):
  match a:
    case True{}:
      Lt.or_left(c, d, l({==}))
    case False{}:
      or_right(c, d, r(h))

# A hint that lasts is in the list
# --------------------------------

def Last(hs: Hints()) -> Bool:
  Lt.Last(hs)

# no hint that lasts was seen
def Fresh(-seen: Nm.Trie<Bool>) -> Type:
  @k: Name() -> {Y.Marks.has(Con{V.Lasts.byte(True{}), k}, seen) == False{} : Bool}

def put_rest(b: Bool, +h: Sl.Hint, -rest: Hints(), hr: Is(Last(rest))) -> Is(Last(V.Hint.put(b, h, rest))):
  match b:
    case True{}:
      hr
    case False{}:
      or_right(V.Hint.lasts(h), Last(rest), hr)

def once_step(l: Bool, +h: Sl.Hint, +rest: Hints(), +seen: Nm.Trie<Bool>, +el: {V.Hint.lasts(h) == l : Bool}, f: Fresh(seen), hl: Is(Bool.or(l, Last(rest))),
  go: Fresh(Y.Marks.put(V.Hint.key(h), seen)) -> Is(Last(rest)) -> Is(Last(V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen))))) -> Is(Last(V.Hints.once(Con{h, rest}, seen))):
  match l:
    case True{}:
      By.bool(Y.Marks.has(V.Hint.key(h), seen), b => @eb: {b == False{} : Bool} -> Is(Last(V.Hint.put(b, h, V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen))))), eb => K.ft(Is(Last(V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)))), eb), eb => Lt.or_left(V.Hint.lasts(h), Last(V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen))), el))((%Equal.sym(Bool, V.Hint.lasts(h), True{}, el) : {Y.Marks.has(Con{V.Lasts.byte(_), V.Hint.said(h)}, seen) == False{} : Bool}; f(V.Hint.said(h))))
    case False{}:
      put_rest(Y.Marks.has(V.Hint.key(h), seen), h, V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)), go(+k => (%Equal.sym(Bool, V.Hint.lasts(h), False{}, el) : {Y.Marks.has(Con{V.Lasts.byte(True{}), k}, Y.Marks.put(Con{V.Lasts.byte(_), V.Hint.said(h)}, seen)) == False{} : Bool}; Ck.marks_put(False{}, Con{V.Lasts.byte(False{}), V.Hint.said(h)}, Con{V.Lasts.byte(True{}), k}, seen, False{}, f(k), {==})), hl))

def once(hs: Hints(), +seen: Nm.Trie<Bool>, f: Fresh(seen), h: Is(Last(hs))) -> Is(Last(V.Hints.once(hs, seen))):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      once_step(V.Hint.lasts(x), x, rest, seen, {==}, f, h, g => l => once(rest, Y.Marks.put(V.Hint.key(x), seen), g, l))

def back(hs: Hints(), +seen: Nm.Trie<Bool>, h: Is(Last(V.Hints.once(hs, seen)))) -> Is(Last(hs)):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      By.bool(Y.Marks.has(V.Hint.key(x), seen), b => @p: Is(Last(V.Hint.put(b, x, V.Hints.once(rest, Y.Marks.put(V.Hint.key(x), seen))))) -> Is(Bool.or(V.Hint.lasts(x), Last(rest))), p => or_right(V.Hint.lasts(x), Last(rest), back(rest, Y.Marks.put(V.Hint.key(x), seen), p)), p => or_in(V.Hint.lasts(x), Last(V.Hints.once(rest, Y.Marks.put(V.Hint.key(x), seen))), V.Hint.lasts(x), Last(rest), p, x2 => x2, l => back(rest, Y.Marks.put(V.Hint.key(x), seen), l)))(h)

def last_append(as: Hints(), +bs: Hints()) -> {Last(List.append(&2, Sl.Hint, as, bs)) == Bool.or(Last(as), Last(bs)) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Bool, Bool.or(V.Hint.lasts(x), Last(List.append(&2, Sl.Hint, rest, bs))), Bool.or(V.Hint.lasts(x), Bool.or(Last(rest), Last(bs))), Bool.or(Bool.or(V.Hint.lasts(x), Last(rest)), Last(bs)),
        Equal.cong(Bool, Bool, b => Bool.or(V.Hint.lasts(x), b), Last(List.append(&2, Sl.Hint, rest, bs)), Bool.or(Last(rest), Last(bs)), last_append(rest, bs)),
        By.bool(V.Hint.lasts(x), a => {Bool.or(a, Bool.or(Last(rest), Last(bs))) == Bool.or(Bool.or(a, Last(rest)), Last(bs)) : Bool}, {==}, {==}))

def last_both(+as: Hints(), +bs: Hints(), +cs: Hints(), +ds: Hints(), h: Is(Last(List.append(&2, Sl.Hint, as, bs))), l: Is(Last(as)) -> Is(Last(cs)), r: Is(Last(bs)) -> Is(Last(ds))) -> Is(Last(List.append(&2, Sl.Hint, cs, ds))):
  %Equal.sym(Bool, Last(List.append(&2, Sl.Hint, cs, ds)), Bool.or(Last(cs), Last(ds)), last_append(cs, ds)) : Is(_)
  or_in(Last(as), Last(bs), Last(cs), Last(ds), (%last_append(as, bs) : Is(_)
    h), l, r)
