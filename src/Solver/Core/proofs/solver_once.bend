import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ./solver_last.bend as Lt
import ./solver_check.bend as Ck
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# What a question was told stays
# ==============================

def Name() -> Data:
  List<&2, Word(8n)>

def Hints() -> Data:
  List<&2, Sl.Hint>


# A hint that lasts is in the list
# --------------------------------

def Last(hs: Hints()) -> Bool:
  Lt.Last(hs)

# no hint that lasts was seen
def Fresh(-seen: Nm.Trie<Bool>) -> Type:
  @k: Name() -> K.No(Y.Marks.has(Con{V.Lasts.byte(True{}), k}, seen))

def put_rest(b: Bool, +h: Sl.Hint, -rest: Hints(), hr: K.Yes(Last(rest))) -> K.Yes(Last(V.Hint.put(b, h, rest))):
  match b:
    case True{}:
      hr
    case False{}:
      Bo.or.r(V.Hint.lasts(h), Last(rest), hr)

def once_step(l: Bool, +h: Sl.Hint, +rest: Hints(), +seen: Nm.Trie<Bool>, +el: {V.Hint.lasts(h) == l : Bool}, f: Fresh(seen), hl: K.Yes(Bool.or(l, Last(rest))),
  go: Fresh(Y.Marks.put(V.Hint.key(h), seen)) -> K.Yes(Last(rest)) -> K.Yes(Last(V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen))))) -> K.Yes(Last(V.Hints.once(Con{h, rest}, seen))):
  match l:
    case True{}:
      -t1 = V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen))
      By.bool(Y.Marks.has(V.Hint.key(h), seen), b => @eb: K.No(b) -> K.Yes(Last(V.Hint.put(b, h, t1))), eb => K.ft(K.Yes(Last(t1)), eb), eb => Bo.or.l(V.Hint.lasts(h), Last(t1), el))((%Equal.sym(Bool, V.Hint.lasts(h), True{}, el) : K.No(Y.Marks.has(Con{V.Lasts.byte(_), V.Hint.said(h)}, seen)); f(V.Hint.said(h))))
    case False{}:
      put_rest(Y.Marks.has(V.Hint.key(h), seen), h, V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)), go(+k => (%Equal.sym(Bool, V.Hint.lasts(h), False{}, el) : K.No(Y.Marks.has(Con{V.Lasts.byte(True{}), k}, Y.Marks.put(Con{V.Lasts.byte(_), V.Hint.said(h)}, seen))); Ck.marks_put(False{}, Con{V.Lasts.byte(False{}), V.Hint.said(h)}, Con{V.Lasts.byte(True{}), k}, seen, False{}, f(k), {==})), hl))

def once(hs: Hints(), +seen: Nm.Trie<Bool>, f: Fresh(seen), h: K.Yes(Last(hs))) -> K.Yes(Last(V.Hints.once(hs, seen))):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      once_step(V.Hint.lasts(x), x, rest, seen, {==}, f, h, g => l => once(rest, Y.Marks.put(V.Hint.key(x), seen), g, l))

def back(hs: Hints(), +seen: Nm.Trie<Bool>, h: K.Yes(Last(V.Hints.once(hs, seen)))) -> K.Yes(Last(hs)):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      +t1 = Y.Marks.put(V.Hint.key(x), seen)
      By.bool(Y.Marks.has(V.Hint.key(x), seen), b => @p: K.Yes(Last(V.Hint.put(b, x, V.Hints.once(rest, t1)))) -> K.Yes(Bool.or(V.Hint.lasts(x), Last(rest))), p => Bo.or.r(V.Hint.lasts(x), Last(rest), back(rest, t1, p)), p => Bo.or.map(V.Hint.lasts(x), Last(V.Hints.once(rest, t1)), V.Hint.lasts(x), Last(rest), p, x2 => x2, l => back(rest, t1, l)))(h)

def last_append(as: Hints(), +bs: Hints()) -> {Last(Te.append.of2(as, bs)) == Bool.or(Last(as), Last(bs)) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      -t1 = Bool.or(V.Hint.lasts(x), Last(Te.append.of2(rest, bs)))
      %By.bool(V.Hint.lasts(x), a => {Bool.or(a, Bool.or(Last(rest), Last(bs))) == Bool.or(Bool.or(a, Last(rest)), Last(bs)) : Bool}, {==}, {==}) : {t1 == _ : Bool}
      %last_append(rest, bs) : {t1 == Bool.or(V.Hint.lasts(x), _) : Bool}
      {==}

def last_both(+as: Hints(), +bs: Hints(), +cs: Hints(), +ds: Hints(), h: K.Yes(Last(Te.append.of2(as, bs))), l: K.Yes(Last(as)) -> K.Yes(Last(cs)), r: K.Yes(Last(bs)) -> K.Yes(Last(ds))) -> K.Yes(Last(Te.append.of2(cs, ds))):
  %Equal.sym(Bool, Last(Te.append.of2(cs, ds)), Bool.or(Last(cs), Last(ds)), last_append(cs, ds)) : K.Yes(_)
  Bo.or.map(Last(as), Last(bs), Last(cs), Last(ds), (%last_append(as, bs) : K.Yes(_)
    h), l, r)
