# lanes: writes to other words have no order
# ==========================================
#
# The end of a pass writes the values of a jump into the frames of the lane, after Show and Top. LAW swap: buffers after two lists of writes are the same in both orders, when no word is in both. It is do.swap of ../../Machine/proofs/together_writes.bend, for lists of writes that are all there. LAW drop: a write below a list that writes the same word again is not seen.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/together_writes.bend as Tw

def Bs() -> Data:
  Mm.Buffers

# one write, as the two texts have it
def do.put(+m: Bs(), +b: U32, +i: U32, +x: U32, h: W.Changed(m, b, i, x, St.Do(m, b, i, x))) -> {St.Do(m, b, i, x) == Tw.Put(m, b, i, Me.Word.of(x)) : Bs()}:
  (+d, (+e, (_, +f))) = h
  Equal.trans(Bs(), St.Do(m, b, i, x), W.Written(m, b, i, x, d), Tw.Put(m, b, i, Me.Word.of(x)), Equal.sym(Bs(), W.Written(m, b, i, x, d), St.Do(m, b, i, x), f), Equal.sym(Bs(), Tw.Put(m, b, i, Me.Word.of(x)), W.Written(m, b, i, x, d), Tw.put.some(m, b, i, Me.Word.of(x), d, e)))

def put(+m: Bs(), +b: U32, +i: U32, +x: U32, +h: W.In(m, b, i)) -> {St.Do(m, b, i, x) == Tw.Put(m, b, i, Me.Word.of(x)) : Bs()}:
  do.put(m, b, i, x, W.changed(m, b, i, x, St.Do(m, b, i, x), St.do.is(m, b, i, x, h)))

def apart(p: Bool, q: Bool, h: {Bool.not(Bool.and(p, q)) == True{} : Bool}) -> {Bool.or(Bool.or(Bool.not(p), Bool.not(q)), False{}) == True{} : Bool}:
  match p q:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      h

def one(+m: Bs(), +b: U32, +i: U32, +x: U32, +c: U32, +j: U32, +y: U32, +h: W.In(m, b, i), +g: W.In(m, c, j), +n: {Bool.not(St.Same(b, i, c, j)) == True{} : Bool}) -> {St.Do(St.Do(m, b, i, x), c, j, y) == St.Do(St.Do(m, c, j, y), b, i, x) : Bs()}:
  +mx = St.Do(m, b, i, x)
  +my = St.Do(m, c, j, y)
  +px = Tw.Put(m, b, i, Me.Word.of(x))
  +py = Tw.Put(m, c, j, Me.Word.of(y))
  +gx = St.after.in([St.Store{b, i, x}], m, c, j, (h, Unit{}), g)
  +hy = St.after.in([St.Store{c, j, y}], m, b, i, (g, Unit{}), h)
  Equal.trans(Bs(), St.Do(mx, c, j, y), Tw.Put(mx, c, j, Me.Word.of(y)), St.Do(my, b, i, x), put(mx, c, j, y, gx),
    Equal.trans(Bs(), Tw.Put(mx, c, j, Me.Word.of(y)), Tw.Put(my, b, i, Me.Word.of(x)), St.Do(my, b, i, x),
      (%Equal.sym(Bs(), mx, px, put(m, b, i, x, h)) : {Tw.Put(_, c, j, Me.Word.of(y)) == Tw.Put(my, b, i, Me.Word.of(x)) : Bs()}; %Equal.sym(Bs(), my, py, put(m, c, j, y, g)) : {Tw.Put(px, c, j, Me.Word.of(y)) == Tw.Put(_, b, i, Me.Word.of(x)) : Bs()};
        Tw.do.swap(Tw.Ev.write{b, i, Me.Word.of(x)}, Tw.Ev.write{c, j, Me.Word.of(y)}, m, apart(U32.is_eq(b, c), U32.is_eq(i, j), n))),
      Equal.sym(Bs(), St.Do(my, b, i, x), Tw.Put(my, b, i, Me.Word.of(x)), put(my, b, i, x, hy))))

def there(cs: St.Stores(), +m: Bs(), +b: U32, +i: U32, +x: U32, +h: W.In(m, b, i), t: St.There(cs, m)) -> St.There(cs, St.Do(m, b, i, x)):
  match cs t:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+c, +j, _}, rest} Tuple{p, more}:
      (St.after.in([St.Store{b, i, x}], m, c, j, (h, Unit{}), p), there(rest, m, b, i, x, h, more))

# one write goes below a list of others
def below(cs: St.Stores(), +m: Bs(), +b: U32, +i: U32, +x: U32, +h: W.In(m, b, i), t: St.There(cs, m), +n: {St.Not(cs, b, i) == True{} : Bool}) -> {St.Do(St.After(cs, m), b, i, x) == St.After(cs, St.Do(m, b, i, x)) : Bs()}:
  match cs t:
    case Nil{} _:
      {==}
    case Con{St.Store{+c, +j, +y}, +rest} Tuple{+p, +more}:
      +r = St.After(rest, m)
      +nr = Bool.not(St.Same(c, j, b, i))
      Equal.trans(Bs(), St.Do(St.Do(r, c, j, y), b, i, x), St.Do(St.Do(r, b, i, x), c, j, y), St.Do(St.After(rest, St.Do(m, b, i, x)), c, j, y),
        one(r, c, j, y, b, i, x, St.after.in(rest, m, c, j, more, p), St.after.in(rest, m, b, i, more, h), K.and.l(nr, St.Not(rest, b, i), n)),
        Equal.cong(Bs(), Bs(), z => St.Do(z, c, j, y), St.Do(r, b, i, x), St.After(rest, St.Do(m, b, i, x)), below(rest, m, b, i, x, h, more, K.and.r(nr, St.Not(rest, b, i), n))))

# no word of gs is one of cs
def Apart(gs: St.Stores(), +cs: St.Stores()) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{St.Store{b, i, _}, rest}:
      K.P2({St.Not(cs, b, i) == True{} : Bool}, Apart(rest, cs))

def there.after(cs: St.Stores(), +ds: St.Stores(), +m: Bs(), +t: St.There(ds, m), h: St.There(cs, m)) -> St.There(cs, St.After(ds, m)):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, _}, rest} Tuple{p, more}:
      (St.after.in(ds, m, b, i, t, p), there.after(rest, ds, m, t, more))

# LAW
def swap(gs: St.Stores(), +cs: St.Stores(), +m: Bs(), +tg: St.There(gs, m), +tc: St.There(cs, m), a: Apart(gs, cs)) -> {St.After(gs, St.After(cs, m)) == St.After(cs, St.After(gs, m)) : Bs()}:
  match gs tg a:
    case Nil{} _ _:
      {==}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{+p, +more} Tuple{+n, ar}:
      +r = St.After(rest, m)
      Equal.trans(Bs(), St.Do(St.After(rest, St.After(cs, m)), b, i, x), St.Do(St.After(cs, r), b, i, x), St.After(cs, St.Do(r, b, i, x)), Equal.cong(Bs(), Bs(), z => St.Do(z, b, i, x), St.After(rest, St.After(cs, m)), St.After(cs, r), swap(rest, cs, m, more, tc, ar)),
        below(cs, r, b, i, x, St.after.in(rest, m, b, i, more, p), there.after(cs, rest, m, more, tc), n))

# A word that is written again
# ----------------------------

def word.twice(d: Mm.Buffer, +i: U32, +x: Word(32n), +y: Word(32n)) -> {Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, y), i, x) == Mm.Buffer.with_word(d, i, x) : Mm.Buffer}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Tr.Tree<Word(32n)>, Mm.Buffer, t => Mm.Buffer{n, t, cs}, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), ws, i, y), i, x), Tr.Tree.set(Word(32n), ws, i, x), Tw.twice(Word(32n), i, x, y, ws))

def twice.of(+m: Bs(), +b: U32, +i: U32, +x: U32, +y: U32, h: W.Changed(m, b, i, y, St.Do(m, b, i, y))) -> {Tw.Put(Tw.Put(m, b, i, Me.Word.of(y)), b, i, Me.Word.of(x)) == Tw.Put(m, b, i, Me.Word.of(x)) : Bs()}:
  match h:
    case (+d, (+e, _)):
      +dy = Mm.Buffer.with_word(d, i, Me.Word.of(y))
      +my = Mm.Buffers.with(m, b, dy)
      %Equal.sym(Bs(), Tw.Put(m, b, i, Me.Word.of(y)), my, Tw.put.some(m, b, i, Me.Word.of(y), d, e)) : {Tw.Put(_, b, i, Me.Word.of(x)) == Tw.Put(m, b, i, Me.Word.of(x)) : Bs()}
      Equal.trans(Bs(), Tw.Put(my, b, i, Me.Word.of(x)), Mm.Buffers.with(my, b, Mm.Buffer.with_word(dy, i, Me.Word.of(x))), Tw.Put(m, b, i, Me.Word.of(x)), Tw.put.some(my, b, i, Me.Word.of(x), dy, Tw.at.new(m, b, dy)),
        Equal.trans(Bs(), Mm.Buffers.with(my, b, Mm.Buffer.with_word(dy, i, Me.Word.of(x))), Mm.Buffers.with(m, b, Mm.Buffer.with_word(dy, i, Me.Word.of(x))), Tw.Put(m, b, i, Me.Word.of(x)), Tw.with.twice(m, b, dy, Mm.Buffer.with_word(dy, i, Me.Word.of(x))),
          Equal.trans(Bs(), Mm.Buffers.with(m, b, Mm.Buffer.with_word(dy, i, Me.Word.of(x))), Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x))), Tw.Put(m, b, i, Me.Word.of(x)), Equal.cong(Mm.Buffer, Bs(), z => Mm.Buffers.with(m, b, z), Mm.Buffer.with_word(dy, i, Me.Word.of(x)), Mm.Buffer.with_word(d, i, Me.Word.of(x)), word.twice(d, i, Me.Word.of(x), Me.Word.of(y))),
            Equal.sym(Bs(), Tw.Put(m, b, i, Me.Word.of(x)), Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x))), Tw.put.some(m, b, i, Me.Word.of(x), d, e)))))

def twice(+m: Bs(), +b: U32, +i: U32, +x: U32, +y: U32, +h: W.In(m, b, i)) -> {St.Do(St.Do(m, b, i, y), b, i, x) == St.Do(m, b, i, x) : Bs()}:
  +my = St.Do(m, b, i, y)
  Equal.trans(Bs(), St.Do(my, b, i, x), Tw.Put(my, b, i, Me.Word.of(x)), St.Do(m, b, i, x), put(my, b, i, x, St.after.in([St.Store{b, i, y}], m, b, i, (h, Unit{}), h)),
    Equal.trans(Bs(), Tw.Put(my, b, i, Me.Word.of(x)), Tw.Put(Tw.Put(m, b, i, Me.Word.of(y)), b, i, Me.Word.of(x)), St.Do(m, b, i, x), Equal.cong(Bs(), Bs(), z => Tw.Put(z, b, i, Me.Word.of(x)), my, Tw.Put(m, b, i, Me.Word.of(y)), put(m, b, i, y, h)),
      Equal.trans(Bs(), Tw.Put(Tw.Put(m, b, i, Me.Word.of(y)), b, i, Me.Word.of(x)), Tw.Put(m, b, i, Me.Word.of(x)), St.Do(m, b, i, x), twice.of(m, b, i, x, y, W.changed(m, b, i, y, my, St.do.is(m, b, i, y, h))), Equal.sym(Bs(), St.Do(m, b, i, x), Tw.Put(m, b, i, Me.Word.of(x)), put(m, b, i, x, h)))))

# the store that is the word i of b
def Is(+c: U32, +j: U32, +b: U32, +i: U32) -> Data:
  Gc.And({c == b : U32}, {j == i : U32})

def is.of(p: Bool, q: Bool, +c: U32, +j: U32, +b: U32, +i: U32, +e: {U32.is_eq(c, b) == p : Bool}, +f: {U32.is_eq(j, i) == q : Bool}, h: {Bool.and(p, q) == True{} : Bool}) -> Is(c, j, b, i):
  match p q:
    case True{} True{}:
      (Q.eq.of(c, b, e), Q.eq.of(j, i, f))
    case True{} False{}:
      K.ff(Is(c, j, b, i), h)
    case False{} _:
      K.ff(Is(c, j, b, i), h)

def no(+p: Bool, h: {p == False{} : Bool}) -> {Bool.not(p) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => Bool.not(z), p, False{}, h)

def under.is(+r: Bs(), +s: Bs(), +c: U32, +j: U32, +z: U32, +b: U32, +i: U32, +x: U32, +hr: W.In(r, b, i), +hs: W.In(s, b, i), +g: {St.Do(r, b, i, x) == St.Do(s, b, i, x) : Bs()}, q: Is(c, j, b, i)) -> {St.Do(St.Do(r, c, j, z), b, i, x) == St.Do(St.Do(s, c, j, z), b, i, x) : Bs()}:
  match q:
    case (+ec, +ej):
      %Equal.sym(U32, c, b, ec) : {St.Do(St.Do(r, _, j, z), b, i, x) == St.Do(St.Do(s, _, j, z), b, i, x) : Bs()}
      %Equal.sym(U32, j, i, ej) : {St.Do(St.Do(r, b, _, z), b, i, x) == St.Do(St.Do(s, b, _, z), b, i, x) : Bs()}
      Equal.trans(Bs(), St.Do(St.Do(r, b, i, z), b, i, x), St.Do(r, b, i, x), St.Do(St.Do(s, b, i, z), b, i, x), twice(r, b, i, x, z, hr), Equal.trans(Bs(), St.Do(r, b, i, x), St.Do(s, b, i, x), St.Do(St.Do(s, b, i, z), b, i, x), g, Equal.sym(Bs(), St.Do(St.Do(s, b, i, z), b, i, x), St.Do(s, b, i, x), twice(s, b, i, x, z, hs))))

# r: the buffers before the last write and after it, seen from the word i of b
def under.if(q: Bool, +r: Bs(), +s: Bs(), +c: U32, +j: U32, +z: U32, +b: U32, +i: U32, +x: U32, +e: {St.Same(c, j, b, i) == q : Bool}, +pr: W.In(r, c, j), +ps: W.In(s, c, j), +hr: W.In(r, b, i), +hs: W.In(s, b, i), +g: {St.Do(r, b, i, x) == St.Do(s, b, i, x) : Bs()}) -> {St.Do(St.Do(r, c, j, z), b, i, x) == St.Do(St.Do(s, c, j, z), b, i, x) : Bs()}:
  match q:
    case True{}:
      under.is(r, s, c, j, z, b, i, x, hr, hs, g, is.of(U32.is_eq(c, b), U32.is_eq(j, i), c, j, b, i, {==}, {==}, e))
    case False{}:
      +n = no(St.Same(c, j, b, i), e)
      Equal.trans(Bs(), St.Do(St.Do(r, c, j, z), b, i, x), St.Do(St.Do(r, b, i, x), c, j, z), St.Do(St.Do(s, c, j, z), b, i, x), one(r, c, j, z, b, i, x, pr, hr, n),
        Equal.trans(Bs(), St.Do(St.Do(r, b, i, x), c, j, z), St.Do(St.Do(s, b, i, x), c, j, z), St.Do(St.Do(s, c, j, z), b, i, x), Equal.cong(Bs(), Bs(), u => St.Do(u, c, j, z), St.Do(r, b, i, x), St.Do(s, b, i, x), g), Equal.sym(Bs(), St.Do(St.Do(s, c, j, z), b, i, x), St.Do(St.Do(s, b, i, x), c, j, z), one(s, c, j, z, b, i, x, ps, hs, n))))

# m: before the write of y, that a later one hides
def under(cs: St.Stores(), +m: Bs(), +b: U32, +i: U32, +x: U32, +y: U32, +h: W.In(m, b, i), t: St.There(cs, m)) -> {St.Do(St.After(cs, St.Do(m, b, i, y)), b, i, x) == St.Do(St.After(cs, m), b, i, x) : Bs()}:
  match cs t:
    case Nil{} _:
      twice(m, b, i, x, y, h)
    case Con{St.Store{+c, +j, +z}, +rest} Tuple{+p, +more}:
      +my = St.Do(m, b, i, y)
      +ty = there(rest, m, b, i, y, h, more)
      +hy = St.after.in([St.Store{b, i, y}], m, b, i, (h, Unit{}), h)
      +py = St.after.in([St.Store{b, i, y}], m, c, j, (h, Unit{}), p)
      under.if(St.Same(c, j, b, i), St.After(rest, my), St.After(rest, m), c, j, z, b, i, x, {==}, St.after.in(rest, my, c, j, ty, py), St.after.in(rest, m, c, j, more, p), St.after.in(rest, my, b, i, ty, hy), St.after.in(rest, m, b, i, more, h), under(rest, m, b, i, x, y, h, more))

# cs writes the word i of b
def Has(cs: St.Stores(), +b: U32, +i: U32) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{St.Store{c, j, _}, rest}:
      Bool.or(St.Same(c, j, b, i), Has(rest, b, i))

def hide.is(+rest: St.Stores(), +m: Bs(), +c: U32, +j: U32, +z: U32, +b: U32, +i: U32, +y: U32, +h: W.In(m, b, i), +t: St.There(rest, m), q: Is(c, j, b, i)) -> {St.Do(St.After(rest, St.Do(m, b, i, y)), c, j, z) == St.Do(St.After(rest, m), c, j, z) : Bs()}:
  match q:
    case (+ec, +ej):
      %Equal.sym(U32, c, b, ec) : {St.Do(St.After(rest, St.Do(m, b, i, y)), _, j, z) == St.Do(St.After(rest, m), _, j, z) : Bs()}
      %Equal.sym(U32, j, i, ej) : {St.Do(St.After(rest, St.Do(m, b, i, y)), b, _, z) == St.Do(St.After(rest, m), b, _, z) : Bs()}
      under(rest, m, b, i, z, y, h, t)

def hide.if(q: Bool, +rest: St.Stores(), +m: Bs(), +c: U32, +j: U32, +z: U32, +b: U32, +i: U32, +y: U32, +e: {St.Same(c, j, b, i) == q : Bool}, +h: W.In(m, b, i), +t: St.There(rest, m), g: {Has(rest, b, i) == True{} : Bool} -> {St.After(rest, St.Do(m, b, i, y)) == St.After(rest, m) : Bs()}, w: {Bool.or(q, Has(rest, b, i)) == True{} : Bool}) -> {St.Do(St.After(rest, St.Do(m, b, i, y)), c, j, z) == St.Do(St.After(rest, m), c, j, z) : Bs()}:
  match q:
    case True{}:
      hide.is(rest, m, c, j, z, b, i, y, h, t, is.of(U32.is_eq(c, b), U32.is_eq(j, i), c, j, b, i, {==}, {==}, e))
    case False{}:
      Equal.cong(Bs(), Bs(), u => St.Do(u, c, j, z), St.After(rest, St.Do(m, b, i, y)), St.After(rest, m), g(w))

def hide(cs: St.Stores(), +m: Bs(), +b: U32, +i: U32, +y: U32, +h: W.In(m, b, i), t: St.There(cs, m), w: {Has(cs, b, i) == True{} : Bool}) -> {St.After(cs, St.Do(m, b, i, y)) == St.After(cs, m) : Bs()}:
  match cs t w:
    case Nil{} _ w:
      K.ff({St.Do(m, b, i, y) == m : Bs()}, w)
    case Con{St.Store{+c, +j, +z}, +rest} Tuple{_, +more} w:
      hide.if(St.Same(c, j, b, i), rest, m, c, j, z, b, i, y, {==}, h, more, g => hide(rest, m, b, i, y, h, more, g), w)

# each word of ds is written by cs too
def Covers(ds: St.Stores(), +cs: St.Stores()) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{St.Store{b, i, _}, rest}:
      Gc.And({Has(cs, b, i) == True{} : Bool}, Covers(rest, cs))

# LAW
def drop(ds: St.Stores(), +cs: St.Stores(), +m: Bs(), t: St.There(ds, m), +tc: St.There(cs, m), c: Covers(ds, cs)) -> {St.After(cs, St.After(ds, m)) == St.After(cs, m) : Bs()}:
  match ds t c:
    case Nil{} _ _:
      {==}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{+p, +more} Tuple{w, cr}:
      +r = St.After(rest, m)
      Equal.trans(Bs(), St.After(cs, St.Do(r, b, i, x)), St.After(cs, r), St.After(cs, m), hide(cs, r, b, i, x, St.after.in(rest, m, b, i, more, p), there.after(cs, rest, m, more, tc), w), drop(rest, cs, m, more, tc, cr))

# The end of a pass
# -----------------

def Over(ps: St.Stores(), cs: St.Stores()) -> St.Stores():
  match ps:
    case Nil{}:
      cs
    case Con{+p, rest}:
      Con{p, Over(rest, cs)}

def over.after(ps: St.Stores(), +cs: St.Stores(), +m: Bs()) -> {St.After(Over(ps, cs), m) == St.After(ps, St.After(cs, m)) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{St.Store{+b, +i, +x}, +rest}:
      Equal.cong(Bs(), Bs(), z => St.Do(z, b, i, x), St.After(Over(rest, cs), m), St.After(rest, St.After(cs, m)), over.after(rest, cs, m))

def over.there(ps: St.Stores(), +cs: St.Stores(), +m: Bs(), a: St.There(ps, m), +b: St.There(cs, m)) -> St.There(Over(ps, cs), m):
  match ps a:
    case Nil{} _:
      b
    case Con{St.Store{+c, +i, +x}, +rest} Tuple{p, more}:
      (p, over.there(rest, cs, m, more, b))

def or.l(a: Bool, +b: Bool, +c: Bool, h: {Bool.or(a, b) == True{} : Bool}, g: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      g(h)

def has.over(ps: St.Stores(), +cs: St.Stores(), +b: U32, +i: U32, h: {Has(ps, b, i) == True{} : Bool}) -> {Has(Over(ps, cs), b, i) == True{} : Bool}:
  match ps h:
    case Nil{} h:
      K.ff({Has(cs, b, i) == True{} : Bool}, h)
    case Con{St.Store{+c, +j, _}, +rest} h:
      or.l(St.Same(c, j, b, i), Has(rest, b, i), Has(Over(rest, cs), b, i), h, g => has.over(rest, cs, b, i, g))

def covers.over(ds: St.Stores(), +ps: St.Stores(), +cs: St.Stores(), c: Covers(ds, ps)) -> Covers(ds, Over(ps, cs)):
  match ds c:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, _}, rest} Tuple{h, more}:
      (has.over(ps, cs, b, i, h), covers.over(rest, ps, cs, more))

# as drop, with others between
def drop.far(+ds: St.Stores(), +ps: St.Stores(), +cs: St.Stores(), +m: Bs(), +t: St.There(ds, m), +tp: St.There(ps, m), +tc: St.There(cs, m), c: Covers(ds, ps)) -> {St.After(ps, St.After(cs, St.After(ds, m))) == St.After(ps, St.After(cs, m)) : Bs()}:
  +a = Over(ps, cs)
  Equal.trans(Bs(), St.After(ps, St.After(cs, St.After(ds, m))), St.After(a, St.After(ds, m)), St.After(ps, St.After(cs, m)), Equal.sym(Bs(), St.After(a, St.After(ds, m)), St.After(ps, St.After(cs, St.After(ds, m))), over.after(ps, cs, St.After(ds, m))),
    Equal.trans(Bs(), St.After(a, St.After(ds, m)), St.After(a, m), St.After(ps, St.After(cs, m)), drop(ds, a, m, t, over.there(ps, cs, m, tp, tc), covers.over(ds, ps, cs, c)), over.after(ps, cs, m)))

def over(+a: St.Stores(), +x: Bs(), +y: Bs(), e: {x == y : Bs()}) -> {St.After(a, x) == St.After(a, y) : Bs()}:
  Equal.cong(Bs(), Bs(), z => St.After(a, z), x, y, e)

# LAW order. The lane shows its cells (hs), looks at its last frame (ts), gives the values of the jump to the frame (gs), and saves its words (ss). The buffers are those of a lane that has done the last three before (tt, gs, sr), and then
# shows its cells, looks at its last frame and saves its words
def order(+ss: St.Stores(), +sr: St.Stores(), +gs: St.Stores(), +ts: St.Stores(), +tt: St.Stores(), +hs: St.Stores(), +v: Bs(), +t1: St.There(ss, v), +t2: St.There(sr, v), +t3: St.There(gs, v), +t4: St.There(ts, v), +t5: St.There(tt, v), +t6: St.There(hs, v),
  +a1: Apart(gs, ts), +a2: Apart(gs, hs), +a3: Apart(gs, tt), +c1: Covers(sr, ss), +c2: Covers(tt, ts)) -> {St.After(ss, St.After(ts, St.After(hs, St.After(sr, St.After(gs, St.After(tt, v)))))) == St.After(ss, St.After(gs, St.After(ts, St.After(hs, v)))) : Bs()}:
  +v5 = St.After(tt, v)
  +g5 = St.After(gs, v5)
  +gv = St.After(gs, v)
  +hv = St.After(hs, v)
  +th = Over(ts, hs)
  +p1 = {over(ss, St.After(ts, St.After(hs, St.After(sr, g5))), St.After(th, St.After(sr, g5)), Equal.sym(Bs(), St.After(th, St.After(sr, g5)), St.After(ts, St.After(hs, St.After(sr, g5))), over.after(ts, hs, St.After(sr, g5)))) : {St.After(ss, St.After(ts, St.After(hs, St.After(sr, g5)))) == St.After(ss, St.After(th, St.After(sr, g5))) : Bs()}}
  +up = {over.there(ts, hs, v, t4, t6) : St.There(th, v)}
  +p2 = {drop.far(sr, ss, th, g5, there.after(sr, gs, v5, there.after(gs, tt, v, t5, t3), there.after(sr, tt, v, t5, t2)), there.after(ss, gs, v5, there.after(gs, tt, v, t5, t3), there.after(ss, tt, v, t5, t1)), there.after(th, gs, v5, there.after(gs, tt, v, t5, t3), there.after(th, tt, v, t5, up)), c1) : {St.After(ss, St.After(th, St.After(sr, g5))) == St.After(ss, St.After(th, g5)) : Bs()}}
  +p3 = {over(ss, St.After(th, g5), St.After(th, gv), Equal.trans(Bs(), St.After(th, g5), St.After(th, St.After(tt, gv)), St.After(th, gv), over(th, g5, St.After(tt, gv), swap(gs, tt, v, t3, t5, a3)), drop(tt, th, gv, there.after(tt, gs, v, t3, t5), there.after(th, gs, v, t3, up), covers.over(tt, ts, hs, c2)))) : {St.After(ss, St.After(th, g5)) == St.After(ss, St.After(th, gv)) : Bs()}}
  +p4 = {over(ss, St.After(th, gv), St.After(gs, St.After(ts, hv)), Equal.trans(Bs(), St.After(th, gv), St.After(ts, St.After(hs, gv)), St.After(gs, St.After(ts, hv)), over.after(ts, hs, gv),
    Equal.trans(Bs(), St.After(ts, St.After(hs, gv)), St.After(ts, St.After(gs, hv)), St.After(gs, St.After(ts, hv)), over(ts, St.After(hs, gv), St.After(gs, hv), Equal.sym(Bs(), St.After(gs, hv), St.After(hs, gv), swap(gs, hs, v, t3, t6, a2))),
      Equal.sym(Bs(), St.After(gs, St.After(ts, hv)), St.After(ts, St.After(gs, hv)), swap(gs, ts, hv, there.after(gs, hs, v, t6, t3), there.after(ts, hs, v, t6, t4), a1))))) : {St.After(ss, St.After(th, gv)) == St.After(ss, St.After(gs, St.After(ts, hv))) : Bs()}}
  Equal.trans(Bs(), St.After(ss, St.After(ts, St.After(hs, St.After(sr, g5)))), St.After(ss, St.After(th, St.After(sr, g5))), St.After(ss, St.After(gs, St.After(ts, hv))), p1,
    Equal.trans(Bs(), St.After(ss, St.After(th, St.After(sr, g5))), St.After(ss, St.After(th, g5)), St.After(ss, St.After(gs, St.After(ts, hv))), p2, Equal.trans(Bs(), St.After(ss, St.After(th, g5)), St.After(ss, St.After(th, gv)), St.After(ss, St.After(gs, St.After(ts, hv))), p3, p4)))
