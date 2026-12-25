import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_last.bend as Lt
import ./solver_check.bend as Ck

# What a question was told stays
# ==============================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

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

def put_last(b: Bool, +h: Sl.Hint, -rest: Hints(), eb: {b == False{} : Bool}, hl: Is(V.Hint.lasts(h))) -> Is(Last(V.Hint.put(b, h, rest))):
  match b:
    case True{}:
      K.ft(Is(Last(rest)), eb)
    case False{}:
      Lt.or_left(V.Hint.lasts(h), Last(rest), hl)

def put_rest(b: Bool, +h: Sl.Hint, -rest: Hints(), hr: Is(Last(rest))) -> Is(Last(V.Hint.put(b, h, rest))):
  match b:
    case True{}:
      hr
    case False{}:
      or_right(V.Hint.lasts(h), Last(rest), hr)

# the key of a hint that lasts is new
def key_new(-l: Bool, -k: Name(), +seen: Nm.Trie<Bool>, el: {l == True{} : Bool}, f: {Y.Marks.has(Con{V.Lasts.byte(True{}), k}, seen) == False{} : Bool}) -> {Y.Marks.has(Con{V.Lasts.byte(l), k}, seen) == False{} : Bool}:
  %Equal.sym(Bool, l, True{}, el) : {Y.Marks.has(Con{V.Lasts.byte(_), k}, seen) == False{} : Bool}
  f

# the key of another one hides none
def key_old(-l: Bool, +j: Name(), +k: Name(), +seen: Nm.Trie<Bool>, el: {l == False{} : Bool}, f: {Y.Marks.has(Con{V.Lasts.byte(True{}), k}, seen) == False{} : Bool}) ->
  {Y.Marks.has(Con{V.Lasts.byte(True{}), k}, Y.Marks.put(Con{V.Lasts.byte(l), j}, seen)) == False{} : Bool}:
  %Equal.sym(Bool, l, False{}, el) : {Y.Marks.has(Con{V.Lasts.byte(True{}), k}, Y.Marks.put(Con{V.Lasts.byte(_), j}, seen)) == False{} : Bool}
  Ck.marks_put(False{}, Con{V.Lasts.byte(False{}), j}, Con{V.Lasts.byte(True{}), k}, seen, False{}, f, {==})

def once_step(l: Bool, +h: Sl.Hint, +rest: Hints(), +seen: Nm.Trie<Bool>, +el: {V.Hint.lasts(h) == l : Bool}, f: Fresh(seen), hl: Is(Bool.or(l, Last(rest))),
  go: Fresh(Y.Marks.put(V.Hint.key(h), seen)) -> Is(Last(rest)) -> Is(Last(V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen))))) -> Is(Last(V.Hints.once(Con{h, rest}, seen))):
  match l:
    case True{}:
      put_last(Y.Marks.has(V.Hint.key(h), seen), h, V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)), key_new(V.Hint.lasts(h), V.Hint.said(h), seen, el, f(V.Hint.said(h))), el)
    case False{}:
      put_rest(Y.Marks.has(V.Hint.key(h), seen), h, V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)), go(+k => key_old(V.Hint.lasts(h), V.Hint.said(h), k, seen, el, f(k)), hl))

def once(hs: Hints(), +seen: Nm.Trie<Bool>, f: Fresh(seen), h: Is(Last(hs))) -> Is(Last(V.Hints.once(hs, seen))):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      once_step(V.Hint.lasts(x), x, rest, seen, {==}, f, h, g => l => once(rest, Y.Marks.put(V.Hint.key(x), seen), g, l))

# what is left has only hints of the list
def back_put(b: Bool, +h: Sl.Hint, +rest: Hints(), -all: Bool, p: Is(Last(V.Hint.put(b, h, rest))), go: Is(Last(rest)) -> Is(all)) -> Is(Bool.or(V.Hint.lasts(h), all)):
  match b:
    case True{}:
      or_right(V.Hint.lasts(h), all, go(p))
    case False{}:
      or_in(V.Hint.lasts(h), Last(rest), V.Hint.lasts(h), all, p, x => x, go)

def back(hs: Hints(), +seen: Nm.Trie<Bool>, h: Is(Last(V.Hints.once(hs, seen)))) -> Is(Last(hs)):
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

def last_both(+as: Hints(), +bs: Hints(), +cs: Hints(), +ds: Hints(), h: Is(Last(List.append(&2, Sl.Hint, as, bs))), l: Is(Last(as)) -> Is(Last(cs)), r: Is(Last(bs)) -> Is(Last(ds))) -> Is(Last(List.append(&2, Sl.Hint, cs, ds))):
  %Equal.sym(Bool, Last(List.append(&2, Sl.Hint, cs, ds)), Bool.or(Last(cs), Last(ds)), last_append(cs, ds)) : Is(_)
  or_in(Last(as), Last(bs), Last(cs), Last(ds), (%last_append(as, bs) : Is(_)
    h), l, r)
