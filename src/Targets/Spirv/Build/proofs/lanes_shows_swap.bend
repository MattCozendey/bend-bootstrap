# lanes: writes to other words have no order
# ==========================================
#
# The end of a pass writes the values of a jump into the frames of the lane, after Show and Top. LAW swap: buffers after two lists of writes are the same in both orders, when no word is in both. It is do.swap of ../../Machine/proofs/together_writes.bend, for lists of writes that are all there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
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
