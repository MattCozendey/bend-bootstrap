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
import ./solver_names.bend as Na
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
      Na.or.l(c, d, l({==}))
    case False{}:
      or_right(c, d, r(h))

# A hint that lasts is in the list
# --------------------------------

def Last(hs: Hints()) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{h, rest}:
      Bool.or(V.Hint.lasts(h), Last(rest))

# no hint that lasts was seen
def Fresh(-seen: Nm.Trie<Bool>) -> Type:
  @k: Name() -> {Y.Marks.has(Con{V.Lasts.byte(True{}), k}, seen) == False{} : Bool}

def put_last(b: Bool, +h: Sl.Hint, -rest: Hints(), eb: {b == False{} : Bool}, hl: Is(V.Hint.lasts(h))) -> Is(Last(V.Hint.put(b, h, rest))):
  match b:
    case True{}:
      K.ft(Is(Last(rest)), eb)
    case False{}:
      Na.or.l(V.Hint.lasts(h), Last(rest), hl)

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

def any_put(b: Bool, -h: Sl.Hint, -rest: Hints(), e: {b == False{} : Bool}) -> Is(V.Hints.any(V.Hint.put(b, h, rest))):
  match b:
    case True{}:
      K.ft(Is(V.Hints.any(rest)), e)
    case False{}:
      {==}

# a list with a hint does not become empty
def any(hs: Hints(), h: Is(V.Hints.any(hs))) -> Is(V.Hints.any(V.Hints.once(hs, Nm.Trie.empty{}))):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      any_put(Y.Marks.has(V.Hint.key(x), Nm.Trie.empty{}), x, V.Hints.once(rest, Y.Marks.put(V.Hint.key(x), Nm.Trie.empty{})), Ck.marks_empty(V.Hint.key(x)))

# More parts and more failures
# ----------------------------

def Fails() -> Data:
  List<&2, V.Failed>

def Parts() -> Data:
  List<&2, V.Part>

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

# two lists, and more in each of them
def last_both(+as: Hints(), +bs: Hints(), +cs: Hints(), +ds: Hints(), h: Is(Last(List.append(&2, Sl.Hint, as, bs))), l: Is(Last(as)) -> Is(Last(cs)), r: Is(Last(bs)) -> Is(Last(ds))) -> Is(Last(List.append(&2, Sl.Hint, cs, ds))):
  %Equal.sym(Bool, Last(List.append(&2, Sl.Hint, cs, ds)), Bool.or(Last(cs), Last(ds)), last_append(cs, ds)) : Is(_)
  or_in(Last(as), Last(bs), Last(cs), Last(ds), (%last_append(as, bs) : Is(_)
    h), l, r)

def own_if(b: Bool, +all: Hints(), +as: Hints(), +bs: Hints(), h: Is(Last(V.Failed.if(b, all, as))), go: Is(Last(as)) -> Is(Last(bs))) -> Is(Last(V.Failed.if(b, all, bs))):
  match b:
    case True{}:
      last_both(all, as, all, bs, h, x => x, go)
    case False{}:
      go(h)

def own_more(fs: Fails(), +f: V.Failed, +ks: Names(), h: Is(Last(V.Fails.own(fs, ks)))) -> Is(Last(V.Fails.own(V.Fails.add(fs, f), ks))):
  match fs:
    case Nil{}:
      K.ff(Is(Last(V.Fails.own(V.Fails.add(Nil{}, f), ks))), h)
    case Con{V.Failed{+asked, last, +all, hints}, +rest}:
      own_if(V.Names.same(asked, ks), all, V.Fails.own(rest, ks), V.Fails.own(V.Fails.add(rest, f), ks), h, x => own_more(rest, f, ks, x))

def hint_or(m: Maybe<&2, Sl.Hint>, -a: Maybe<&2, Sl.Hint>, -b: Maybe<&2, Sl.Hint>, -h: Sl.Hint, e: {V.Hint.or(m, a) == Some{h} : Maybe<&2, Sl.Hint>}, go: {a == Some{h} : Maybe<&2, Sl.Hint>} -> {b == Some{h} : Maybe<&2, Sl.Hint>}) ->
  {V.Hint.or(m, b) == Some{h} : Maybe<&2, Sl.Hint>}:
  match m:
    case Some{x}:
      e
    case None{}:
      go(e)

# the first hint for a def stays the first one
def hint_same(fs: Fails(), +f: V.Failed, +k: Name(), -h: Sl.Hint, e: {V.Fails.hint(fs, k) == Some{h} : Maybe<&2, Sl.Hint>}) -> {V.Fails.hint(V.Fails.add(fs, f), k) == Some{h} : Maybe<&2, Sl.Hint>}:
  match fs:
    case Nil{}:
      K.ff({V.Fails.hint(V.Fails.add(Nil{}, f), k) == Some{h} : Maybe<&2, Sl.Hint>}, Equal.cong(Maybe<&2, Sl.Hint>, Bool, m => Maybe.is_some(&2, Sl.Hint, m), None{}, Some{h}, e))
    case Con{V.Failed{asked, last, all, +hints}, +rest}:
      hint_or(Nm.Trie.get(Sl.Hint, k, hints), V.Fails.hint(rest, k), V.Fails.hint(V.Fails.add(rest, f), k), h, e, x => hint_same(rest, f, k, h, x))

def Last.of(m: Maybe<&2, Sl.Hint>) -> Bool:
  match m:
    case Some{h}:
      V.Hint.lasts(h)
    case None{}:
      False{}

def last_cons(m: Maybe<&2, Sl.Hint>, -hs: Hints()) -> {Last(V.Hint.cons(m, hs)) == Bool.or(Last.of(m), Last(hs)) : Bool}:
  match m:
    case Some{h}:
      {==}
    case None{}:
      {==}

def last_same(m: Maybe<&2, Sl.Hint>, +fs: Fails(), +f: V.Failed, +k: Name(), +em: {V.Fails.hint(fs, k) == m : Maybe<&2, Sl.Hint>}, h: Is(Last.of(m))) -> Is(Last.of(V.Fails.hint(V.Fails.add(fs, f), k))):
  match m:
    case Some{+x}:
      %Equal.sym(Maybe<&2, Sl.Hint>, V.Fails.hint(V.Fails.add(fs, f), k), Some{x}, hint_same(fs, f, k, x, em)) : Is(Last.of(_))
      h
    case None{}:
      K.ff(Is(Last.of(V.Fails.hint(V.Fails.add(fs, f), k))), h)

def of_more(ks: Names(), +fs: Fails(), +f: V.Failed, h: Is(Last(V.Hints.of(ks, fs)))) -> Is(Last(V.Hints.of(ks, V.Fails.add(fs, f)))):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      %Equal.sym(Bool, Last(V.Hint.cons(V.Fails.hint(V.Fails.add(fs, f), k), V.Hints.of(rest, V.Fails.add(fs, f)))), Bool.or(Last.of(V.Fails.hint(V.Fails.add(fs, f), k)), Last(V.Hints.of(rest, V.Fails.add(fs, f)))),
        last_cons(V.Fails.hint(V.Fails.add(fs, f), k), V.Hints.of(rest, V.Fails.add(fs, f)))) : Is(_)
      or_in(Last.of(V.Fails.hint(fs, k)), Last(V.Hints.of(rest, fs)), Last.of(V.Fails.hint(V.Fails.add(fs, f), k)), Last(V.Hints.of(rest, V.Fails.add(fs, f))),
        (%last_cons(V.Fails.hint(fs, k), V.Hints.of(rest, fs)) : Is(_)
        h),
        x => last_same(V.Fails.hint(fs, k), fs, f, k, {==}, x), x => of_more(rest, fs, f, x))

def Raw(+fs: Fails(), +ks: Names()) -> Hints():
  List.append(&2, Sl.Hint, V.Fails.own(fs, ks), V.Hints.of(ks, fs))

def fails_more(+fs: Fails(), +f: V.Failed, +ks: Names(), h: Is(Last(V.Fails.hints(fs, ks)))) -> Is(Last(V.Fails.hints(V.Fails.add(fs, f), ks))):
  once(Raw(V.Fails.add(fs, f), ks), Nm.Trie.empty{}, k => Ck.marks_empty(Con{V.Lasts.byte(True{}), k}),
    last_both(V.Fails.own(fs, ks), V.Hints.of(ks, fs), V.Fails.own(V.Fails.add(fs, f), ks), V.Hints.of(ks, V.Fails.add(fs, f)), back(Raw(fs, ks), Nm.Trie.empty{}, h), x => own_more(fs, f, ks, x), x => of_more(ks, fs, f, x)))

# That there is a hint stays too
# ------------------------------

def any_append(as: Hints(), -bs: Hints()) -> {V.Hints.any(List.append(&2, Sl.Hint, as, bs)) == Bool.or(V.Hints.any(as), V.Hints.any(bs)) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def any_both(+as: Hints(), +bs: Hints(), +cs: Hints(), +ds: Hints(), h: Is(V.Hints.any(List.append(&2, Sl.Hint, as, bs))), l: Is(V.Hints.any(as)) -> Is(V.Hints.any(cs)), r: Is(V.Hints.any(bs)) -> Is(V.Hints.any(ds))) ->
  Is(V.Hints.any(List.append(&2, Sl.Hint, cs, ds))):
  %Equal.sym(Bool, V.Hints.any(List.append(&2, Sl.Hint, cs, ds)), Bool.or(V.Hints.any(cs), V.Hints.any(ds)), any_append(cs, ds)) : Is(_)
  or_in(V.Hints.any(as), V.Hints.any(bs), V.Hints.any(cs), V.Hints.any(ds), (%any_append(as, bs) : Is(_)
    h), l, r)

def own_any_if(b: Bool, +all: Hints(), +as: Hints(), +bs: Hints(), h: Is(V.Hints.any(V.Failed.if(b, all, as))), go: Is(V.Hints.any(as)) -> Is(V.Hints.any(bs))) -> Is(V.Hints.any(V.Failed.if(b, all, bs))):
  match b:
    case True{}:
      any_both(all, as, all, bs, h, x => x, go)
    case False{}:
      go(h)

def own_any(fs: Fails(), +f: V.Failed, +ks: Names(), h: Is(V.Hints.any(V.Fails.own(fs, ks)))) -> Is(V.Hints.any(V.Fails.own(V.Fails.add(fs, f), ks))):
  match fs:
    case Nil{}:
      K.ff(Is(V.Hints.any(V.Fails.own(V.Fails.add(Nil{}, f), ks))), h)
    case Con{V.Failed{+asked, last, +all, hints}, +rest}:
      own_any_if(V.Names.same(asked, ks), all, V.Fails.own(rest, ks), V.Fails.own(V.Fails.add(rest, f), ks), h, x => own_any(rest, f, ks, x))

def any_cons(m: Maybe<&2, Sl.Hint>, -hs: Hints()) -> {V.Hints.any(V.Hint.cons(m, hs)) == Bool.or(Maybe.is_some(&2, Sl.Hint, m), V.Hints.any(hs)) : Bool}:
  match m:
    case Some{h}:
      {==}
    case None{}:
      {==}

def some_same(m: Maybe<&2, Sl.Hint>, +fs: Fails(), +f: V.Failed, +k: Name(), +em: {V.Fails.hint(fs, k) == m : Maybe<&2, Sl.Hint>}, h: Is(Maybe.is_some(&2, Sl.Hint, m))) -> Is(Maybe.is_some(&2, Sl.Hint, V.Fails.hint(V.Fails.add(fs, f), k))):
  match m:
    case Some{+x}:
      %Equal.sym(Maybe<&2, Sl.Hint>, V.Fails.hint(V.Fails.add(fs, f), k), Some{x}, hint_same(fs, f, k, x, em)) : Is(Maybe.is_some(&2, Sl.Hint, _))
      h
    case None{}:
      K.ff(Is(Maybe.is_some(&2, Sl.Hint, V.Fails.hint(V.Fails.add(fs, f), k))), h)

def of_any(ks: Names(), +fs: Fails(), +f: V.Failed, h: Is(V.Hints.any(V.Hints.of(ks, fs)))) -> Is(V.Hints.any(V.Hints.of(ks, V.Fails.add(fs, f)))):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      %Equal.sym(Bool, V.Hints.any(V.Hint.cons(V.Fails.hint(V.Fails.add(fs, f), k), V.Hints.of(rest, V.Fails.add(fs, f)))), Bool.or(Maybe.is_some(&2, Sl.Hint, V.Fails.hint(V.Fails.add(fs, f), k)), V.Hints.any(V.Hints.of(rest, V.Fails.add(fs, f)))),
        any_cons(V.Fails.hint(V.Fails.add(fs, f), k), V.Hints.of(rest, V.Fails.add(fs, f)))) : Is(_)
      or_in(Maybe.is_some(&2, Sl.Hint, V.Fails.hint(fs, k)), V.Hints.any(V.Hints.of(rest, fs)), Maybe.is_some(&2, Sl.Hint, V.Fails.hint(V.Fails.add(fs, f), k)), V.Hints.any(V.Hints.of(rest, V.Fails.add(fs, f))),
        (%any_cons(V.Fails.hint(fs, k), V.Hints.of(rest, fs)) : Is(_)
        h),
        x => some_same(V.Fails.hint(fs, k), fs, f, k, {==}, x), x => of_any(rest, fs, f, x))

def any_back(hs: Hints(), h: Is(V.Hints.any(V.Hints.once(hs, Nm.Trie.empty{})))) -> Is(V.Hints.any(hs)):
  match hs:
    case Nil{}:
      h
    case Con{_, _}:
      {==}

def fails_any(+fs: Fails(), +f: V.Failed, +ks: Names(), h: Is(V.Hints.any(V.Fails.hints(fs, ks)))) -> Is(V.Hints.any(V.Fails.hints(V.Fails.add(fs, f), ks))):
  any(Raw(V.Fails.add(fs, f), ks), any_both(V.Fails.own(fs, ks), V.Hints.of(ks, fs), V.Fails.own(V.Fails.add(fs, f), ks), V.Hints.of(ks, V.Fails.add(fs, f)), any_back(Raw(fs, ks), h), x => own_any(fs, f, ks, x), x => of_any(ks, fs, f, x)))
