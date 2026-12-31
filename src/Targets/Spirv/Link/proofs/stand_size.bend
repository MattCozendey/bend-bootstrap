# The words of a row
# ==================
#
# A row with room for its cells is under the limit exactly when its functions are: the gaps count in the cells.

import Base
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ../relocation.bend as Re
import ./cell_sums.bend as Cs
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./fit_order.bend as Fo
import ./fit_sizes.bend as Z
import ./fun_edits.bend as Fe
import ./fun_steps.bend as Fu
import ./made_real.bend as Mr
import ./made_short.bend as Ms
import ./order.bend as Od

def Fs() -> Data:
  Od.Fns()

# the size that a function says is the number of its words
def Exact(bs: Fs()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2({R.Size(b) == Z.Body.len(b) : Nat}, Exact(rest))

def exact(bs: Fs(), +u: U32, +s: M.Sized(bs), +h: Z.Le(Z.Lens(bs), U32.to_nat(u))) -> Exact(bs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      +two = Z.le.parts(Z.Body.len(b), Z.Lens(rest), U32.to_nat(u), h)
      +parts = Z.sized.one(b, rest, s)
      (Z.size.exact(b, u, K.p2.fst(M.Sized([b]), M.Sized(rest), parts), K.p2.fst(Z.Le(Z.Body.len(b), U32.to_nat(u)), Z.Le(Z.Lens(rest), U32.to_nat(u)), two)),
        exact(rest, u, K.p2.snd(M.Sized([b]), M.Sized(rest), parts), K.p2.snd(Z.Le(Z.Body.len(b), U32.to_nat(u)), Z.Le(Z.Lens(rest), U32.to_nat(u)), two)))

# then few pieces are few for the size
def slim.of(+b: Cd.Body, +e: {R.Size(b) == Z.Body.len(b) : Nat}, h: Ms.Few(b)) -> Fu.Slim(True{}, b):
  %Equal.sym(Nat, R.Size(b), Z.Body.len(b), e) : {Nat.is_le(Rl.Body.pieces(b), Nat.double(_)) == True{} : Bool}
  h

def oks.con(+b: Cd.Body, +rest: Fs(), two: K.P2(M.Sized([b]), M.Sized(rest)), h: Fu.Slim(True{}, b), more: M.Sized(rest) -> Fe.Oks(True{}, rest)) -> Fe.Oks(True{}, Con{b, rest}):
  match two:
    case Tuple{a, c}:
      ((a, h), more(c))

def oks.slim(bs: Fs(), s: M.Sized(bs), e: Exact(bs), h: Ms.Short(bs)) -> Fe.Oks(True{}, bs):
  match bs e h:
    case Nil{} _ _:
      Unit{}
    case Con{+b, +rest} Tuple{e1, e2} Tuple{h1, h2}:
      oks.con(b, rest, Z.sized.one(b, rest, s), slim.of(b, e1, h1), a => oks.slim(rest, a, e2, h2))

def oks.free(bs: Fs(), s: Mr.Real(bs)) -> Fe.Oks(False{}, bs):
  match bs s:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} Tuple{Tuple{a, _}, more}:
      ((a, Unit{}), oks.free(rest, more))

# The words of the cells
# ----------------------

def cell.words(+b: Cd.Body, +w: Nat, +h: Nat, +p: Nat, +t: Nat, +e: {R.Size(b) == Z.Body.len(b) : Nat}, +le: {Nat.is_le(R.Size(b), w) == True{} : Bool}, ih: {Nat.add(p, h) == t : Nat}) ->
  {Nat.add(Z.Body.len(Re.Body.pad(b, Nat.add(Nat.sub(w, R.Size(b)), h))), p) == Nat.add(w, t) : Nat}:
  +l = Z.Body.len(b)
  +g = Nat.sub(w, R.Size(b))
  %Equal.sym(Nat, Z.Body.len(Re.Body.pad(b, Nat.add(g, h))), Nat.add(l, Nat.add(g, h)), Z.pad.lens(b, Nat.add(g, h))) : {Nat.add(_, p) == Nat.add(w, t) : Nat}
  %K.add.assoc(l, g, h) : {Nat.add(_, p) == Nat.add(w, t) : Nat}
  %Equal.sym(Nat, Nat.add(l, g), w, (%e : {Nat.add(_, g) == w : Nat}; K.le.sub(R.Size(b), w, le))) : {Nat.add(Nat.add(_, h), p) == Nat.add(w, t) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(w, h), p), Nat.add(w, Nat.add(h, p)), K.add.assoc(w, h, p)) : {_ == Nat.add(w, t) : Nat}
  %K.add.comm(p, h) : {Nat.add(w, _) == Nat.add(w, t) : Nat}
  Equal.cong(Nat, Nat, x => Nat.add(w, x), Nat.add(p, h), t, ih)

def real.size(b: Cd.Body, +j: Nat, +w: Nat, +p: Nat, h: L.Real(Rl.Cell{j, w, p, Some{b}})) -> {Nat.is_le(R.Size(b), w) == True{} : Bool}:
  match b h:
    case Cd.Body{_, _, _, _} Tuple{_, le}:
      le

# the placed functions and a gap before them fill the cells
def cells.words(cs: R.Cells(), h: L.Reals(cs), e: Exact(Sa.Funs(cs))) -> {Nat.add(Z.Lens(L.Placed(cs)), L.Hole(cs)) == Cs.Total(cs) : Nat}:
  match cs h e:
    case Nil{} _ _:
      {==}
    case Con{Rl.Cell{+j, +w, +p, Some{+b}}, +rest} Tuple{+a, more} Tuple{+e1, e2}:
      +t = Cs.Total(rest)
      %Equal.sym(Nat, Nat.add(Nat.add(Z.Body.len(Re.Body.pad(b, Nat.add(Nat.sub(w, R.Size(b)), L.Hole(rest)))), Z.Lens(L.Placed(rest))), 0n), Nat.add(Z.Body.len(Re.Body.pad(b, Nat.add(Nat.sub(w, R.Size(b)), L.Hole(rest)))), Z.Lens(L.Placed(rest))),
        K.add.zero(Nat.add(Z.Body.len(Re.Body.pad(b, Nat.add(Nat.sub(w, R.Size(b)), L.Hole(rest)))), Z.Lens(L.Placed(rest))))) : {_ == Nat.add(w, t) : Nat}
      cell.words(b, w, L.Hole(rest), Z.Lens(L.Placed(rest)), t, e1, real.size(b, j, w, p, a), cells.words(rest, more, e2))
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest} Tuple{_, more} g:
      +l = Z.Lens(L.Placed(rest))
      Equal.trans(Nat, Nat.add(l, Nat.add(w, L.Hole(rest))), Nat.add(w, Nat.add(l, L.Hole(rest))), Nat.add(w, Cs.Total(rest)), K.add.swap(w, l, L.Hole(rest)),
        Equal.cong(Nat, Nat, x => Nat.add(w, x), Nat.add(l, L.Hole(rest)), Cs.Total(rest), cells.words(rest, more, g)))

# the gaps only add words
def funs.less(cs: R.Cells()) -> Z.Le(Z.Lens(Sa.Funs(cs)), Z.Lens(L.Placed(cs))):
  match cs:
    case Nil{}:
      {==}
    case Con{Rl.Cell{_, +w, _, Some{+b}}, +rest}:
      +n = Nat.add(Nat.sub(w, R.Size(b)), L.Hole(rest))
      Z.le.both(Z.Body.len(b), Z.Body.len(Re.Body.pad(b, n)), Z.Lens(Sa.Funs(rest)), Z.Lens(L.Placed(rest)), (%Equal.sym(Nat, Z.Body.len(Re.Body.pad(b, n)), Nat.add(Z.Body.len(b), n), Z.pad.lens(b, n)) : Z.Le(Z.Body.len(b), _); K.le.add(Z.Body.len(b), n)), funs.less(rest))
    case Con{Rl.Cell{_, _, _, None{}}, +rest}:
      funs.less(rest)

def sized.funs(cs: R.Cells(), h: L.Reals(cs)) -> M.Sized(Sa.Funs(cs)):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Rl.Cell{_, _, _, Some{Cd.Body{+f, +k, +m, +ws}}}, +rest} Tuple{Tuple{e, _}, more}:
      (e, sized.funs(rest, more))
    case Con{Rl.Cell{_, _, _, None{}}, +rest} Tuple{_, more}:
      sized.funs(rest, more)

def Lim() -> Nat:
  U32.to_nat(Ff.Lim())

# the words that the slots have
def slots.lens(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n)) -> {Ed.Measure.count(Ed.Bodies.measure(M.Slots(cs))) == Z.Lens(L.Placed(cs)) : Nat}:
  %Equal.sym(Ed.Measure, Ed.Bodies.measure(M.Slots(cs)), Ed.Measure{Lk.Bodies.top(Sa.Funs(cs), 8n), List.length(&2, U32, M.Words(cs))}, M.slots.sum(cs, n, g)) : {Ed.Measure.count(_) == Z.Lens(L.Placed(cs)) : Nat}
  Z.link.lens(L.Placed(cs), Lk.Bodies.places(L.Placed(cs)), M.Labels(cs))

# with few words in the functions, the slots have as many as the cells
def slots.total(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +reals: L.Reals(cs), +few: Z.Le(Nat.add(5n, Z.Lens(Sa.Funs(cs))), Lim())) -> {Ed.Measure.count(Ed.Bodies.measure(M.Slots(cs))) == Cs.Total(cs) : Nat}:
  +e = exact(Sa.Funs(cs), Ff.Lim(), sized.funs(cs, reals), K.le.trans(Z.Lens(Sa.Funs(cs)), Nat.add(5n, Z.Lens(Sa.Funs(cs))), Lim(), K.le.right(5n, Z.Lens(Sa.Funs(cs))), few))
  %Equal.sym(Nat, Ed.Measure.count(Ed.Bodies.measure(M.Slots(cs))), Z.Lens(L.Placed(cs)), slots.lens(cs, n, g)) : {_ == Cs.Total(cs) : Nat}
  %K.add.zero(Z.Lens(L.Placed(cs))) : {_ == Cs.Total(cs) : Nat}
  %M.good.hole(cs, n, g) : {Nat.add(Z.Lens(L.Placed(cs)), _) == Cs.Total(cs) : Nat}
  cells.words(cs, reals, e)

# a row under the limit has few words in its functions
def room.few(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +h: {Fl.Room(cs) == True{} : Bool}) -> Z.Le(Nat.add(5n, Z.Lens(Sa.Funs(cs))), Lim()):
  K.le.trans(Nat.add(5n, Z.Lens(Sa.Funs(cs))), Nat.add(5n, Z.Lens(L.Placed(cs))), Lim(), K.le.mono(5n, Z.Lens(Sa.Funs(cs)), Z.Lens(L.Placed(cs)), funs.less(cs)),
    (%slots.lens(cs, n, g) : Z.Le(Nat.add(5n, _), Lim()); h))

# FACT: the two tests of the size say the same
def room.is(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +reals: L.Reals(cs), +room: Z.Le(Nat.add(5n, Cs.Total(cs)), Lim()), +f: Fs(), +ord: Od.Ord(Sa.Funs(cs), f)) -> {Fl.Room(cs) == Ff.Few(f, Ff.Lim()) : Bool}:
  +el = Fo.lens.order(Sa.Funs(cs), f, ord)
  Bls.same(Fl.Room(cs), Ff.Few(f, Ff.Lim()), a => (%el : Z.Le(Nat.add(5n, _), Lim()); room.few(cs, n, g, a)),
    a => (%Equal.sym(Nat, Ed.Measure.count(Ed.Bodies.measure(M.Slots(cs))), Cs.Total(cs), slots.total(cs, n, g, reals, (%Equal.sym(Nat, Z.Lens(Sa.Funs(cs)), Z.Lens(f), el) : Z.Le(Nat.add(5n, _), Lim()); a))) : Z.Le(Nat.add(5n, _), Lim()); room))

# and a row under the limit has room for its cells
def room.total(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +reals: L.Reals(cs), +h: {Fl.Room(cs) == True{} : Bool}) -> Z.Le(Nat.add(5n, Cs.Total(cs)), Lim()):
  %slots.total(cs, n, g, reals, room.few(cs, n, g, h)) : Z.Le(Nat.add(5n, _), Lim())
  h
