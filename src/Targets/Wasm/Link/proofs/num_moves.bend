# Link: the changes of a page
# ===========================
#
# What one finds in a page after its changes (edit.find), and what the changes of a page
# are for the function z: those of its own page only (sets.at, cuts.at).

import Base
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order.bend as Ord1
import ../impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_sorted.bend as S
import ./num_func.bend as F
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_hash.bend as Hs
import ../../../../Shared/proofs/nums.bend as Nu

def Fs.is(fs: F.Fns()) -> Data:
  S.Is(~Lk.Func, ~Lk.Func.cmp, fs)

def Fs.low(-x: Lk.Func, fs: F.Fns()) -> Data:
  S.Low(~Lk.Func, ~Lk.Func.cmp, x, fs)

def Fs.find(fs: F.Fns(), +z: Lk.Func) -> E.One():
  Lb.Sorted.find(~Lk.Func, ~Lk.Func.cmp, fs, z)

def Ch.cmp(a: Lk.Change, b: Lk.Change) -> Cmp:
  Lk.Func.cmp(Lk.Change.func(a), Lk.Change.func(b))

def Z.low(-z: Lk.Func, cs: List<&2, Lk.Change>) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{c, _}:
      {Lk.Func.cmp(z, Lk.Change.func(c)) == LT{} : Cmp}

def Cs.low(-x: Lk.Change, cs: List<&2, Lk.Change>) -> Data:
  Z.low(Lk.Change.func(x), cs)

def Cs.is(cs: List<&2, Lk.Change>) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      K.P2(Cs.low(x, rest), Cs.is(rest))

def cmp.gt.lt(+a: Lk.Func, +b: Lk.Func, h: {Lk.Func.cmp(a, b) == GT{} : Cmp}) -> {Lk.Func.cmp(b, a) == LT{} : Cmp}:
  Equal.trans(Cmp, Lk.Func.cmp(b, a), Ord1.flip(Lk.Func.cmp(a, b)), LT{}, F.flip(a, b), Equal.cong(Cmp, Cmp, k => Ord1.flip(k), Lk.Func.cmp(a, b), GT{}, h))

def cmp.eq.lt(+a: Lk.Func, +b: Lk.Func, +c: Lk.Func, ab: {Lk.Func.cmp(a, b) == EQ{} : Cmp}, bc: {Lk.Func.cmp(b, c) == LT{} : Cmp}) -> {Lk.Func.cmp(a, c) == LT{} : Cmp}:
  S.low.eq(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.same, [c], b, a, bc, ab)

def z.low.trans(cs: List<&2, Lk.Change>, +a: Lk.Func, +b: Lk.Func, h: Z.low(b, cs), ab: {Lk.Func.cmp(a, b) == LT{} : Cmp}) -> Z.low(a, cs):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+c, _}:
      F.trans(a, b, Lk.Change.func(c), ab, h)

def z.low.eq(cs: List<&2, Lk.Change>, +a: Lk.Func, +b: Lk.Func, h: Z.low(b, cs), ab: {Lk.Func.cmp(a, b) == EQ{} : Cmp}) -> Z.low(a, cs):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+c, _}:
      cmp.eq.lt(a, b, Lk.Change.func(c), ab, h)

# One page
# --------

# what one finds of z after the changes cs, when it was m
def After(cs: List<&2, Lk.Change>, +z: Lk.Func, m: E.One()) -> E.One():
  match cs:
    case Nil{}:
      m
    case Con{Lk.Change.set{+f}, rest}:
      S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, After(rest, z, m))
    case Con{Lk.Change.cut{f}, rest}:
      S.At(Lk.Func, Lk.Func.cmp(z, f), None{}, After(rest, z, m))

def After.one(c: Lk.Change, +z: Lk.Func, m: E.One()) -> E.One():
  match c:
    case Lk.Change.set{+f}:
      S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, m)
    case Lk.Change.cut{f}:
      S.At(Lk.Func, Lk.Func.cmp(z, f), None{}, m)

def after.one(c: Lk.Change, +z: Lk.Func, +m: E.One(), +rest: List<&2, Lk.Change>) -> {After(Con{c, rest}, z, m) == After.one(c, z, After(rest, z, m)) : E.One()}:
  match c:
    case Lk.Change.set{_}:
      {==}
    case Lk.Change.cut{_}:
      {==}

def after.one.lt(c: Lk.Change, +z: Lk.Func, +m: E.One(), h: {Lk.Func.cmp(z, Lk.Change.func(c)) == LT{} : Cmp}) -> {After.one(c, z, m) == m : E.One()}:
  match c:
    case Lk.Change.set{+f}:
      S.at.not(Lk.Func, Lk.Func.cmp(z, f), Some{f}, m, h)
    case Lk.Change.cut{+f}:
      S.at.not(Lk.Func, Lk.Func.cmp(z, f), None{}, m, h)

def after.one.gt(c: Lk.Change, +z: Lk.Func, +m: E.One(), h: {Lk.Func.cmp(z, Lk.Change.func(c)) == GT{} : Cmp}) -> {After.one(c, z, m) == m : E.One()}:
  match c:
    case Lk.Change.set{+f}:
      %Equal.sym(Cmp, Lk.Func.cmp(z, f), GT{}, h) : {S.At(Lk.Func, _, Some{f}, m) == m : E.One()}
      {==}
    case Lk.Change.cut{+f}:
      %Equal.sym(Cmp, Lk.Func.cmp(z, f), GT{}, h) : {S.At(Lk.Func, _, None{}, m) == m : E.One()}
      {==}

def after.one.eq(c: Lk.Change, +z: Lk.Func, +m: E.One(), +n: E.One(), h: {Lk.Func.cmp(z, Lk.Change.func(c)) == EQ{} : Cmp}) -> {After.one(c, z, m) == After.one(c, z, n) : E.One()}:
  match c:
    case Lk.Change.set{+f}:
      %Equal.sym(Cmp, Lk.Func.cmp(z, f), EQ{}, h) : {S.At(Lk.Func, _, Some{f}, m) == S.At(Lk.Func, _, Some{f}, n) : E.One()}
      {==}
    case Lk.Change.cut{+f}:
      %Equal.sym(Cmp, Lk.Func.cmp(z, f), EQ{}, h) : {S.At(Lk.Func, _, None{}, m) == S.At(Lk.Func, _, None{}, n) : E.One()}
      {==}

def after.low(cs: List<&2, Lk.Change>, +z: Lk.Func, +m: E.One(), h: Cs.is(cs), +lo: Z.low(z, cs)) -> {After(cs, z, m) == m : E.One()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      (lc, ir) = h
      %Equal.sym(E.One(), After(Con{c, rest}, z, m), After.one(c, z, After(rest, z, m)), after.one(c, z, m, rest)) : {_ == m : E.One()}
      %Equal.sym(E.One(), After(rest, z, m), m, after.low(rest, z, m, ir, z.low.trans(rest, z, Lk.Change.func(c), lc, lo))) : {After.one(c, z, _) == m : E.One()}
      after.one.lt(c, z, m, lo)

def after.shadow.if(d: Cmp, +x: Lk.Change, +xr: List<&2, Lk.Change>, +y: Lk.Change, +z: Lk.Func, +r: E.One(),
  ed: {Lk.Func.cmp(z, Lk.Change.func(y)) == d : Cmp}, lx: Cs.low(x, xr), +ixr: Cs.is(xr), xy: {Ch.cmp(x, y) == EQ{} : Cmp}) ->
  {After.one(x, z, After(xr, z, r)) == After.one(x, z, After(xr, z, After.one(y, z, r))) : E.One()}:
  match d:
    case LT{}:
      %Equal.sym(E.One(), After.one(y, z, r), r, after.one.lt(y, z, r, ed)) : {After.one(x, z, After(xr, z, r)) == After.one(x, z, After(xr, z, _)) : E.One()}
      {==}
    case GT{}:
      %Equal.sym(E.One(), After.one(y, z, r), r, after.one.gt(y, z, r, ed)) : {After.one(x, z, After(xr, z, r)) == After.one(x, z, After(xr, z, _)) : E.One()}
      {==}
    case EQ{}:
      +zx = Equal.trans(Cmp, Lk.Func.cmp(z, Lk.Change.func(x)), Lk.Func.cmp(z, Lk.Change.func(y)), EQ{}, F.same(Lk.Change.func(x), Lk.Change.func(y), z, xy), ed)
      +lz = z.low.eq(xr, z, Lk.Change.func(x), lx, zx)
      %Equal.sym(E.One(), After(xr, z, r), r, after.low(xr, z, r, ixr, lz)) : {After.one(x, z, _) == After.one(x, z, After(xr, z, After.one(y, z, r))) : E.One()}
      %Equal.sym(E.One(), After(xr, z, After.one(y, z, r)), After.one(y, z, r), after.low(xr, z, After.one(y, z, r), ixr, lz)) : {After.one(x, z, r) == After.one(x, z, _) : E.One()}
      after.one.eq(x, z, r, After.one(y, z, r), zx)

def after.comm.if(d: Cmp, +y: Lk.Change, +xs: List<&2, Lk.Change>, +z: Lk.Func, +r: E.One(),
  +ed: {Lk.Func.cmp(z, Lk.Change.func(y)) == d : Cmp}, +ixs: Cs.is(xs), ly: Cs.low(y, xs)) ->
  {After.one(y, z, After(xs, z, r)) == After(xs, z, After.one(y, z, r)) : E.One()}:
  match d:
    case LT{}:
      %Equal.sym(E.One(), After.one(y, z, After(xs, z, r)), After(xs, z, r), after.one.lt(y, z, After(xs, z, r), ed)) : {_ == After(xs, z, After.one(y, z, r)) : E.One()}
      %Equal.sym(E.One(), After.one(y, z, r), r, after.one.lt(y, z, r, ed)) : {After(xs, z, r) == After(xs, z, _) : E.One()}
      {==}
    case GT{}:
      %Equal.sym(E.One(), After.one(y, z, After(xs, z, r)), After(xs, z, r), after.one.gt(y, z, After(xs, z, r), ed)) : {_ == After(xs, z, After.one(y, z, r)) : E.One()}
      %Equal.sym(E.One(), After.one(y, z, r), r, after.one.gt(y, z, r, ed)) : {After(xs, z, r) == After(xs, z, _) : E.One()}
      {==}
    case EQ{}:
      +lz = z.low.eq(xs, z, Lk.Change.func(y), ly, ed)
      %Equal.sym(E.One(), After(xs, z, r), r, after.low(xs, z, r, ixs, lz)) : {After.one(y, z, _) == After(xs, z, After.one(y, z, r)) : E.One()}
      Equal.sym(E.One(), After(xs, z, After.one(y, z, r)), After.one(y, z, r), after.low(xs, z, After.one(y, z, r), ixs, lz))

# Merge sort of changes
# ---------------------

def merge.if.low(o: Cmp, +x: Lk.Change, +y: Lk.Change, +yr: List<&2, Lk.Change>, -b: Lk.Change,
  -rest: Lk.Rest<Lk.Change>, -more: Lk.Rest<Lk.Change> -> List<&2, Lk.Change>,
  bx: {Ch.cmp(b, x) == LT{} : Cmp}, by: {Ch.cmp(b, y) == LT{} : Cmp}) ->
  Cs.low(b, Lk.Changes.merge.if(o, x, y, yr, rest, more)):
  match o:
    case LT{}:
      bx
    case EQ{}:
      bx
    case GT{}:
      by

def merge.step.low(+x: Lk.Change, ys: List<&2, Lk.Change>, -rest: Lk.Rest<Lk.Change>, -b: Lk.Change,
  bx: {Ch.cmp(b, x) == LT{} : Cmp}, bys: Cs.low(b, ys)) -> Cs.low(b, Lk.Changes.merge.step(x, ys, rest)):
  match ys:
    case Nil{}:
      bx
    case Con{+y, +yr}:
      merge.if.low(Ch.cmp(x, y), x, y, yr, b, rest, r => Lk.Changes.merge.step(x, yr, r), bx, bys)

def merge.low(xs: List<&2, Lk.Change>, +ys: List<&2, Lk.Change>, -b: Lk.Change,
  bxs: Cs.low(b, xs), bys: Cs.low(b, ys)) -> Cs.low(b, Lk.Changes.merge(xs, ys)):
  match xs:
    case Nil{}:
      bys
    case Con{+x, +xr}:
      merge.step.low(x, ys, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}, b, bxs, bys)

def merge.if.is(o: Cmp, +x: Lk.Change, +xr: List<&2, Lk.Change>, +y: Lk.Change, +yr: List<&2, Lk.Change>,
  eo: {Ch.cmp(x, y) == o : Cmp}, lx: Cs.low(x, xr), +ly: Cs.low(y, yr), +iyr: Cs.is(yr),
  hr_is: @+zs: List<&2, Lk.Change> -> Cs.is(zs) -> Cs.is(Lk.Changes.merge(xr, zs)),
  ih: (@+zs: List<&2, Lk.Change> -> Cs.is(zs) -> Cs.is(Lk.Changes.merge(xr, zs))) -> Cs.is(Lk.Changes.merge.step(x, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}))) ->
  Cs.is(Lk.Changes.merge.if(o, x, y, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}, r => Lk.Changes.merge.step(x, yr, r))):
  match o:
    case LT{}:
      (merge.low(xr, Con{y, yr}, x, lx, eo), hr_is(Con{y, yr}, (ly, iyr)))
    case EQ{}:
      (merge.low(xr, yr, x, lx, z.low.eq(yr, Lk.Change.func(x), Lk.Change.func(y), ly, eo)), hr_is(yr, iyr))
    case GT{}:
      (merge.step.low(x, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}, y, cmp.gt.lt(Lk.Change.func(x), Lk.Change.func(y), eo), ly), ih(hr_is))

def merge.step.is(+x: Lk.Change, +xr: List<&2, Lk.Change>, ys: List<&2, Lk.Change>, +lx: Cs.low(x, xr), hy: Cs.is(ys),
  hr_is: @+zs: List<&2, Lk.Change> -> Cs.is(zs) -> Cs.is(Lk.Changes.merge(xr, zs))) -> Cs.is(Lk.Changes.merge.step(x, ys, Lk.Rest{zs => Lk.Changes.merge(xr, zs)})):
  match ys:
    case Nil{}:
      (merge.low(xr, Nil{}, x, lx, Unit{}), hr_is(Nil{}, Unit{}))
    case Con{+y, +yr}:
      (+ly, +iyr) = hy
      merge.if.is(Ch.cmp(x, y), x, xr, y, yr, {==}, lx, ly, iyr, hr_is, hi => merge.step.is(x, xr, yr, lx, iyr, hi))

def merge.is(xs: List<&2, Lk.Change>, +ys: List<&2, Lk.Change>, hx: Cs.is(xs), hy: Cs.is(ys)) -> Cs.is(Lk.Changes.merge(xs, ys)):
  match xs:
    case Nil{}:
      hy
    case Con{+x, +xr}:
      (+lx, +ixr) = hx
      merge.step.is(x, xr, ys, lx, hy, zs => izs => merge.is(xr, zs, ixr, izs))

def merge.if.after(o: Cmp, +x: Lk.Change, +xr: List<&2, Lk.Change>, +y: Lk.Change, +yr: List<&2, Lk.Change>, +z: Lk.Func, +m: E.One(),
  eo: {Ch.cmp(x, y) == o : Cmp}, +lx: Cs.low(x, xr), +ixr: Cs.is(xr),
  hr: @+zs: List<&2, Lk.Change> -> {After(Lk.Changes.merge(xr, zs), z, m) == After(xr, z, After(zs, z, m)) : E.One()},
  ih: (@+zs: List<&2, Lk.Change> -> {After(Lk.Changes.merge(xr, zs), z, m) == After(xr, z, After(zs, z, m)) : E.One()}) -> {After(Lk.Changes.merge.step(x, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}), z, m) == After(Con{x, xr}, z, After(yr, z, m)) : E.One()}) ->
  {After(Lk.Changes.merge.if(o, x, y, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}, r => Lk.Changes.merge.step(x, yr, r)), z, m) == After(Con{x, xr}, z, After(Con{y, yr}, z, m)) : E.One()}:
  match o:
    case LT{}:
      %Equal.sym(E.One(), After(Con{x, Lk.Changes.merge(xr, Con{y, yr})}, z, m), After.one(x, z, After(Lk.Changes.merge(xr, Con{y, yr}), z, m)), after.one(x, z, m, Lk.Changes.merge(xr, Con{y, yr}))) : {_ == After(Con{x, xr}, z, After(Con{y, yr}, z, m)) : E.One()}
      %Equal.sym(E.One(), After(Con{x, xr}, z, After(Con{y, yr}, z, m)), After.one(x, z, After(xr, z, After(Con{y, yr}, z, m))), after.one(x, z, After(Con{y, yr}, z, m), xr)) :
        {After.one(x, z, After(Lk.Changes.merge(xr, Con{y, yr}), z, m)) == _ : E.One()}
      Equal.cong(E.One(), E.One(), r => After.one(x, z, r), After(Lk.Changes.merge(xr, Con{y, yr}), z, m), After(xr, z, After(Con{y, yr}, z, m)), hr(Con{y, yr}))
    case EQ{}:
      %Equal.sym(E.One(), After(Con{x, Lk.Changes.merge(xr, yr)}, z, m), After.one(x, z, After(Lk.Changes.merge(xr, yr), z, m)), after.one(x, z, m, Lk.Changes.merge(xr, yr))) : {_ == After(Con{x, xr}, z, After(Con{y, yr}, z, m)) : E.One()}
      %Equal.sym(E.One(), After(Lk.Changes.merge(xr, yr), z, m), After(xr, z, After(yr, z, m)), hr(yr)) : {After.one(x, z, _) == After(Con{x, xr}, z, After(Con{y, yr}, z, m)) : E.One()}
      %Equal.sym(E.One(), After(Con{x, xr}, z, After(Con{y, yr}, z, m)), After.one(x, z, After(xr, z, After(Con{y, yr}, z, m))), after.one(x, z, After(Con{y, yr}, z, m), xr)) :
        {After.one(x, z, After(xr, z, After(yr, z, m))) == _ : E.One()}
      %Equal.sym(E.One(), After(Con{y, yr}, z, m), After.one(y, z, After(yr, z, m)), after.one(y, z, m, yr)) :
        {After.one(x, z, After(xr, z, After(yr, z, m))) == After.one(x, z, After(xr, z, _)) : E.One()}
      after.shadow.if(Lk.Func.cmp(z, Lk.Change.func(y)), x, xr, y, z, After(yr, z, m), {==}, lx, ixr, eo)
    case GT{}:
      %Equal.sym(E.One(), After(Con{y, Lk.Changes.merge.step(x, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)})}, z, m), After.one(y, z, After(Lk.Changes.merge.step(x, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}), z, m)), after.one(y, z, m, Lk.Changes.merge.step(x, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}))) :
        {_ == After(Con{x, xr}, z, After(Con{y, yr}, z, m)) : E.One()}
      %Equal.sym(E.One(), After(Lk.Changes.merge.step(x, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}), z, m), After(Con{x, xr}, z, After(yr, z, m)), ih(hr)) :
        {After.one(y, z, _) == After(Con{x, xr}, z, After(Con{y, yr}, z, m)) : E.One()}
      %Equal.sym(E.One(), After(Con{y, yr}, z, m), After.one(y, z, After(yr, z, m)), after.one(y, z, m, yr)) :
        {After.one(y, z, After(Con{x, xr}, z, After(yr, z, m))) == After(Con{x, xr}, z, _) : E.One()}
      after.comm.if(Lk.Func.cmp(z, Lk.Change.func(y)), y, Con{x, xr}, z, After(yr, z, m), {==}, (lx, ixr), cmp.gt.lt(Lk.Change.func(x), Lk.Change.func(y), eo))

def merge.step.after(+x: Lk.Change, +xr: List<&2, Lk.Change>, ys: List<&2, Lk.Change>, +z: Lk.Func, +m: E.One(),
  +lx: Cs.low(x, xr), +ixr: Cs.is(xr),
  hr: @+zs: List<&2, Lk.Change> -> {After(Lk.Changes.merge(xr, zs), z, m) == After(xr, z, After(zs, z, m)) : E.One()}) ->
  {After(Lk.Changes.merge.step(x, ys, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}), z, m) == After(Con{x, xr}, z, After(ys, z, m)) : E.One()}:
  match ys:
    case Nil{}:
      %Equal.sym(E.One(), After(Con{x, Lk.Changes.merge(xr, Nil{})}, z, m), After.one(x, z, After(Lk.Changes.merge(xr, Nil{}), z, m)), after.one(x, z, m, Lk.Changes.merge(xr, Nil{}))) : {_ == After(Con{x, xr}, z, m) : E.One()}
      %Equal.sym(E.One(), After(Con{x, xr}, z, m), After.one(x, z, After(xr, z, m)), after.one(x, z, m, xr)) : {After.one(x, z, After(Lk.Changes.merge(xr, Nil{}), z, m)) == _ : E.One()}
      Equal.cong(E.One(), E.One(), r => After.one(x, z, r), After(Lk.Changes.merge(xr, Nil{}), z, m), After(xr, z, m), hr(Nil{}))
    case Con{+y, +yr}:
      merge.if.after(Ch.cmp(x, y), x, xr, y, yr, z, m, {==}, lx, ixr, hr, h => merge.step.after(x, xr, yr, z, m, lx, ixr, h))

def merge.after(xs: List<&2, Lk.Change>, +ys: List<&2, Lk.Change>, +z: Lk.Func, +m: E.One(), hx: Cs.is(xs)) ->
  {After(Lk.Changes.merge(xs, ys), z, m) == After(xs, z, After(ys, z, m)) : E.One()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      (+lx, +ixr) = hx
      merge.step.after(x, xr, ys, z, m, lx, ixr, zs => merge.after(xr, zs, z, m, ixr))

def Stack.is(st: List<&2, Maybe<&2, List<&2, Lk.Change>>>) -> Data:
  match st:
    case Nil{}:
      Unit
    case Con{None{}, rest}:
      Stack.is(rest)
    case Con{Some{xs}, rest}:
      K.P2(Cs.is(xs), Stack.is(rest))

def Stack.after(st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, +z: Lk.Func, m: E.One()) -> E.One():
  match st:
    case Nil{}:
      m
    case Con{None{}, rest}:
      Stack.after(rest, z, m)
    case Con{Some{xs}, rest}:
      Stack.after(rest, z, After(xs, z, m))

def carry.is(st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, +run: List<&2, Lk.Change>, hst: Stack.is(st), hrun: Cs.is(run)) ->
  Stack.is(Lk.Changes.carry(st, run)):
  match st:
    case Nil{}:
      (hrun, Unit{})
    case Con{None{}, rest}:
      (hrun, hst)
    case Con{Some{+old}, rest}:
      (hold, hr) = hst
      carry.is(rest, Lk.Changes.merge(old, run), hr, merge.is(old, run, hold, hrun))

def push.is(cs: List<&2, Lk.Change>, +st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, hst: Stack.is(st)) ->
  Stack.is(Lk.Changes.push(cs, st)):
  match cs:
    case Nil{}:
      hst
    case Con{+c, rest}:
      push.is(rest, Lk.Changes.carry(st, [c]), carry.is(st, [c], hst, (Unit{}, Unit{})))

def flush.is(st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, +acc: List<&2, Lk.Change>, hst: Stack.is(st), hacc: Cs.is(acc)) ->
  Cs.is(Lk.Changes.flush(st, acc)):
  match st:
    case Nil{}:
      hacc
    case Con{None{}, rest}:
      flush.is(rest, acc, hst, hacc)
    case Con{Some{+old}, rest}:
      (hold, hr) = hst
      flush.is(rest, Lk.Changes.merge(old, acc), hr, merge.is(old, acc, hold, hacc))

def sort.is(+cs: List<&2, Lk.Change>) -> Cs.is(Lk.Changes.sort(cs)):
  flush.is(Lk.Changes.push(cs, Nil{}), Nil{}, push.is(cs, Nil{}, Unit{}), Unit{})

def carry.after(st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, +run: List<&2, Lk.Change>, +z: Lk.Func, +m: E.One(), hst: Stack.is(st), hrun: Cs.is(run)) ->
  {Stack.after(Lk.Changes.carry(st, run), z, m) == Stack.after(st, z, After(run, z, m)) : E.One()}:
  match st:
    case Nil{}:
      {==}
    case Con{None{}, _}:
      {==}
    case Con{Some{+old}, +rest}:
      (+hold, hr) = hst
      %Equal.sym(E.One(), Stack.after(Lk.Changes.carry(rest, Lk.Changes.merge(old, run)), z, m), Stack.after(rest, z, After(Lk.Changes.merge(old, run), z, m)),
        carry.after(rest, Lk.Changes.merge(old, run), z, m, hr, merge.is(old, run, hold, hrun))) : {_ == Stack.after(rest, z, After(old, z, After(run, z, m))) : E.One()}
      Equal.cong(E.One(), E.One(), r => Stack.after(rest, z, r), After(Lk.Changes.merge(old, run), z, m), After(old, z, After(run, z, m)), merge.after(old, run, z, m, hold))

def push.after(cs: List<&2, Lk.Change>, +st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, +z: Lk.Func, +m: E.One(), +hst: Stack.is(st)) ->
  {Stack.after(Lk.Changes.push(cs, st), z, m) == Stack.after(st, z, After(cs, z, m)) : E.One()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Equal.sym(E.One(), Stack.after(Lk.Changes.push(rest, Lk.Changes.carry(st, [c])), z, m), Stack.after(Lk.Changes.carry(st, [c]), z, After(rest, z, m)),
        push.after(rest, Lk.Changes.carry(st, [c]), z, m, carry.is(st, [c], hst, (Unit{}, Unit{})))) : {_ == Stack.after(st, z, After(Con{c, rest}, z, m)) : E.One()}
      %Equal.sym(E.One(), Stack.after(Lk.Changes.carry(st, [c]), z, After(rest, z, m)), Stack.after(st, z, After([c], z, After(rest, z, m))),
        carry.after(st, [c], z, After(rest, z, m), hst, (Unit{}, Unit{}))) : {_ == Stack.after(st, z, After(Con{c, rest}, z, m)) : E.One()}
      %Equal.sym(E.One(), After([c], z, After(rest, z, m)), After.one(c, z, After(rest, z, m)), after.one(c, z, After(rest, z, m), Nil{})) :
        {Stack.after(st, z, _) == Stack.after(st, z, After(Con{c, rest}, z, m)) : E.One()}
      Equal.cong(E.One(), E.One(), r => Stack.after(st, z, r), After.one(c, z, After(rest, z, m)), After(Con{c, rest}, z, m), Equal.sym(E.One(), After(Con{c, rest}, z, m), After.one(c, z, After(rest, z, m)), after.one(c, z, m, rest)))

def flush.after(st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, +acc: List<&2, Lk.Change>, +z: Lk.Func, +m: E.One(), hst: Stack.is(st)) ->
  {After(Lk.Changes.flush(st, acc), z, m) == Stack.after(st, z, After(acc, z, m)) : E.One()}:
  match st:
    case Nil{}:
      {==}
    case Con{None{}, +rest}:
      flush.after(rest, acc, z, m, hst)
    case Con{Some{+old}, +rest}:
      (+hold, hr) = hst
      %Equal.sym(E.One(), After(Lk.Changes.flush(rest, Lk.Changes.merge(old, acc)), z, m), Stack.after(rest, z, After(Lk.Changes.merge(old, acc), z, m)),
        flush.after(rest, Lk.Changes.merge(old, acc), z, m, hr)) : {_ == Stack.after(rest, z, After(old, z, After(acc, z, m))) : E.One()}
      Equal.cong(E.One(), E.One(), r => Stack.after(rest, z, r), After(Lk.Changes.merge(old, acc), z, m), After(old, z, After(acc, z, m)), merge.after(old, acc, z, m, hold))

def sort.after(+cs: List<&2, Lk.Change>, +z: Lk.Func, +m: E.One()) -> {After(Lk.Changes.sort(cs), z, m) == After(cs, z, m) : E.One()}:
  Equal.trans(E.One(), After(Lk.Changes.sort(cs), z, m), Stack.after(Lk.Changes.push(cs, Nil{}), z, m), After(cs, z, m),
    flush.after(Lk.Changes.push(cs, Nil{}), Nil{}, z, m, push.is(cs, Nil{}, Unit{})), push.after(cs, Nil{}, z, m, Unit{}))

# Linear apply of sorted changes
# ------------------------------

def put.low(c: Lk.Change, -rs: F.Fns(), -b: Lk.Func, bc: {Lk.Func.cmp(b, Lk.Change.func(c)) == LT{} : Cmp}, br: Fs.low(b, rs)) ->
  Fs.low(b, Lk.Funcs.put(c, rs)):
  match c:
    case Lk.Change.set{_}:
      bc
    case Lk.Change.cut{_}:
      br

def put.is(c: Lk.Change, +rs: F.Fns(), lc: Fs.low(Lk.Change.func(c), rs), ir: Fs.is(rs)) -> Fs.is(Lk.Funcs.put(c, rs)):
  match c:
    case Lk.Change.set{_}:
      (lc, ir)
    case Lk.Change.cut{_}:
      ir

def apply.if.low(o: Cmp, +c: Lk.Change, +f: Lk.Func, +fr: F.Fns(), -rest: Lk.Rest<Lk.Func>, +b: Lk.Func,
  +lf: Fs.low(f, fr), +ifr: Fs.is(fr), bc: {Lk.Func.cmp(b, Lk.Change.func(c)) == LT{} : Cmp}, +bf: {Lk.Func.cmp(b, f) == LT{} : Cmp},
  hr_lo: @+gs: F.Fns() -> Fs.is(gs) -> Fs.low(b, gs) -> Fs.low(b, Lk.Rest.apply(Lk.Func, rest, gs))) ->
  Fs.low(b, Lk.Funcs.apply.if(o, c, f, fr, rest, r => Lk.Funcs.apply.step(c, fr, r))):
  match o:
    case LT{}:
      put.low(c, Lk.Rest.apply(Lk.Func, rest, Con{f, fr}), b, bc, hr_lo(Con{f, fr}, (lf, ifr), bf))
    case EQ{}:
      put.low(c, Lk.Rest.apply(Lk.Func, rest, fr), b, bc, hr_lo(fr, ifr, S.low.trans(~Lk.Func, ~Lk.Func.cmp, ~F.trans, fr, f, b, lf, bf)))
    case GT{}:
      bf

def apply.step.low(+c: Lk.Change, fs: F.Fns(), -rest: Lk.Rest<Lk.Func>, +b: Lk.Func, hfs: Fs.is(fs),
  bc: {Lk.Func.cmp(b, Lk.Change.func(c)) == LT{} : Cmp}, bfs: Fs.low(b, fs),
  hr_lo: @+gs: F.Fns() -> Fs.is(gs) -> Fs.low(b, gs) -> Fs.low(b, Lk.Rest.apply(Lk.Func, rest, gs))) ->
  Fs.low(b, Lk.Funcs.apply.step(c, fs, rest)):
  match fs:
    case Nil{}:
      put.low(c, Lk.Rest.apply(Lk.Func, rest, Nil{}), b, bc, hr_lo(Nil{}, Unit{}, Unit{}))
    case Con{+f, +fr}:
      (lf, ifr) = hfs
      apply.if.low(Lk.Func.cmp(Lk.Change.func(c), f), c, f, fr, rest, b, lf, ifr, bc, bfs, hr_lo)

def apply.low(cs: List<&2, Lk.Change>, +fs: F.Fns(), +b: Lk.Func, hcs: Cs.is(cs), hfs: Fs.is(fs),
  +bcs: Z.low(b, cs), bfs: Fs.low(b, fs)) -> Fs.low(b, Lk.Funcs.apply(cs, fs)):
  match cs:
    case Nil{}:
      bfs
    case Con{+c, +cr}:
      (lc, icr) = hcs
      apply.step.low(c, fs, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}, b, hfs, bcs, bfs, gs => igs => bgs => apply.low(cr, gs, b, icr, igs, z.low.trans(cr, b, Lk.Change.func(c), lc, bcs), bgs))

def apply.if.is(o: Cmp, +c: Lk.Change, +cr: List<&2, Lk.Change>, +f: Lk.Func, +fr: F.Fns(),
  eo: {Lk.Func.cmp(Lk.Change.func(c), f) == o : Cmp}, +lc: Cs.low(c, cr), +icr: Cs.is(cr), +lf: Fs.low(f, fr), +ifr: Fs.is(fr),
  hr_is: @+gs: F.Fns() -> Fs.is(gs) -> Fs.is(Lk.Funcs.apply(cr, gs)),
  ih: (@+gs: F.Fns() -> Fs.is(gs) -> Fs.is(Lk.Funcs.apply(cr, gs))) -> Fs.is(Lk.Funcs.apply.step(c, fr, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}))) ->
  Fs.is(Lk.Funcs.apply.if(o, c, f, fr, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}, r => Lk.Funcs.apply.step(c, fr, r))):
  match o:
    case LT{}:
      put.is(c, Lk.Funcs.apply(cr, Con{f, fr}), apply.low(cr, Con{f, fr}, Lk.Change.func(c), icr, (lf, ifr), lc, eo), hr_is(Con{f, fr}, (lf, ifr)))
    case EQ{}:
      put.is(c, Lk.Funcs.apply(cr, fr), apply.low(cr, fr, Lk.Change.func(c), icr, ifr, lc, S.low.eq(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.same, fr, f, Lk.Change.func(c), lf, eo)), hr_is(fr, ifr))
    case GT{}:
      +fc = cmp.gt.lt(Lk.Change.func(c), f, eo)
      (apply.step.low(c, fr, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}, f, ifr, fc, lf, gs => igs => fgs => apply.low(cr, gs, f, icr, igs, z.low.trans(cr, f, Lk.Change.func(c), lc, fc), fgs)), ih(hr_is))

def apply.step.is(+c: Lk.Change, +cr: List<&2, Lk.Change>, fs: F.Fns(), +lc: Cs.low(c, cr), +icr: Cs.is(cr), hfs: Fs.is(fs),
  hr_is: @+gs: F.Fns() -> Fs.is(gs) -> Fs.is(Lk.Funcs.apply(cr, gs))) ->
  Fs.is(Lk.Funcs.apply.step(c, fs, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)})):
  match fs:
    case Nil{}:
      put.is(c, Lk.Funcs.apply(cr, Nil{}), apply.low(cr, Nil{}, Lk.Change.func(c), icr, Unit{}, lc, Unit{}), hr_is(Nil{}, Unit{}))
    case Con{+f, +fr}:
      (+lf, +ifr) = hfs
      apply.if.is(Lk.Func.cmp(Lk.Change.func(c), f), c, cr, f, fr, {==}, lc, icr, lf, ifr, hr_is, hi => apply.step.is(c, cr, fr, lc, icr, ifr, hi))

def apply.is(cs: List<&2, Lk.Change>, +fs: F.Fns(), hcs: Cs.is(cs), hfs: Fs.is(fs)) -> Fs.is(Lk.Funcs.apply(cs, fs)):
  match cs:
    case Nil{}:
      hfs
    case Con{+c, +cr}:
      (+lc, +icr) = hcs
      apply.step.is(c, cr, fs, lc, icr, hfs, gs => igs => apply.is(cr, gs, icr, igs))

# FACT: a page stays in order
def edit.is(cs: List<&2, Lk.Change>, +fs: F.Fns(), +h: Fs.is(fs)) -> Fs.is(Lk.Funcs.edit(cs, fs)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      apply.is(Lk.Changes.sort(Con{c, rest}), fs, sort.is(Con{c, rest}), h)

def put.find.set(d: Cmp, +f: Lk.Func, +rs: F.Fns(), +z: Lk.Func, ed: {Lk.Func.cmp(z, f) == d : Cmp}, lo: Fs.low(f, rs)) ->
  {Lb.Sorted.find.if(Lk.Func, d, f, u => Fs.find(rs, z)) == S.At(Lk.Func, d, Some{f}, Fs.find(rs, z)) : E.One()}:
  match d:
    case LT{}:
      Equal.sym(E.One(), Fs.find(rs, z), None{}, S.low.find(~Lk.Func, ~Lk.Func.cmp, rs, z, S.low.trans(~Lk.Func, ~Lk.Func.cmp, ~F.trans, rs, f, z, lo, ed)))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def put.find.cut(d: Cmp, +f: Lk.Func, +rs: F.Fns(), +z: Lk.Func, ed: {Lk.Func.cmp(z, f) == d : Cmp}, lo: Fs.low(f, rs)) ->
  {Fs.find(rs, z) == S.At(Lk.Func, d, None{}, Fs.find(rs, z)) : E.One()}:
  match d:
    case LT{}:
      {==}
    case EQ{}:
      S.low.find(~Lk.Func, ~Lk.Func.cmp, rs, z, S.low.eq(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.same, rs, f, z, lo, ed))
    case GT{}:
      {==}

def put.find(c: Lk.Change, +rs: F.Fns(), +z: Lk.Func, lo: Fs.low(Lk.Change.func(c), rs)) ->
  {Fs.find(Lk.Funcs.put(c, rs), z) == After.one(c, z, Fs.find(rs, z)) : E.One()}:
  match c:
    case Lk.Change.set{+f}:
      put.find.set(Lk.Func.cmp(z, f), f, rs, z, {==}, lo)
    case Lk.Change.cut{+f}:
      put.find.cut(Lk.Func.cmp(z, f), f, rs, z, {==}, lo)

def apply.eq.find(d: Cmp, +c: Lk.Change, +cr: List<&2, Lk.Change>, +f: Lk.Func, +fr: F.Fns(), +z: Lk.Func,
  ed: {Lk.Func.cmp(z, f) == d : Cmp}, ec: {Lk.Func.cmp(Lk.Change.func(c), f) == EQ{} : Cmp},
  lc: Cs.low(c, cr), +icr: Cs.is(cr), lf: Fs.low(f, fr)) ->
  {After.one(c, z, After(cr, z, Fs.find(fr, z))) == After.one(c, z, After(cr, z, Lb.Sorted.find.if(Lk.Func, d, f, u => Fs.find(fr, z)))) : E.One()}:
  match d:
    case LT{}:
      %S.low.find(~Lk.Func, ~Lk.Func.cmp, fr, z, S.low.trans(~Lk.Func, ~Lk.Func.cmp, ~F.trans, fr, f, z, lf, ed)) :
        {After.one(c, z, After(cr, z, Fs.find(fr, z))) == After.one(c, z, After(cr, z, _)) : E.One()}
      {==}
    case GT{}:
      {==}
    case EQ{}:
      +zc = Equal.trans(Cmp, Lk.Func.cmp(z, Lk.Change.func(c)), Lk.Func.cmp(z, f), EQ{}, F.same(Lk.Change.func(c), f, z, ec), ed)
      +lz = z.low.eq(cr, z, Lk.Change.func(c), lc, zc)
      %Equal.sym(E.One(), After(cr, z, Fs.find(fr, z)), Fs.find(fr, z), after.low(cr, z, Fs.find(fr, z), icr, lz)) :
        {After.one(c, z, _) == After.one(c, z, After(cr, z, Some{f})) : E.One()}
      %Equal.sym(E.One(), After(cr, z, Some{f}), Some{f}, after.low(cr, z, Some{f}, icr, lz)) :
        {After.one(c, z, Fs.find(fr, z)) == After.one(c, z, _) : E.One()}
      after.one.eq(c, z, Fs.find(fr, z), Some{f}, zc)

def apply.gt.find(d: Cmp, +cs: List<&2, Lk.Change>, +f: Lk.Func, +fr: F.Fns(), +z: Lk.Func,
  ed: {Lk.Func.cmp(z, f) == d : Cmp}, +ics: Cs.is(cs), lf: Z.low(f, cs)) ->
  {Lb.Sorted.find.if(Lk.Func, d, f, u => After(cs, z, Fs.find(fr, z))) == After(cs, z, Lb.Sorted.find.if(Lk.Func, d, f, u => Fs.find(fr, z))) : E.One()}:
  match d:
    case LT{}:
      Equal.sym(E.One(), After(cs, z, None{}), None{}, after.low(cs, z, None{}, ics, z.low.trans(cs, z, f, lf, ed)))
    case EQ{}:
      Equal.sym(E.One(), After(cs, z, Some{f}), Some{f}, after.low(cs, z, Some{f}, ics, z.low.eq(cs, z, f, lf, ed)))
    case GT{}:
      {==}

def apply.if.find(o: Cmp, +c: Lk.Change, +cr: List<&2, Lk.Change>, +f: Lk.Func, +fr: F.Fns(), +z: Lk.Func,
  +eo: {Lk.Func.cmp(Lk.Change.func(c), f) == o : Cmp}, +lc: Cs.low(c, cr), +icr: Cs.is(cr), +lf: Fs.low(f, fr), +ifr: Fs.is(fr),
  hr_find: @+gs: F.Fns() -> Fs.is(gs) -> {Fs.find(Lk.Funcs.apply(cr, gs), z) == After(cr, z, Fs.find(gs, z)) : E.One()},
  ih: (@+gs: F.Fns() -> Fs.is(gs) -> {Fs.find(Lk.Funcs.apply(cr, gs), z) == After(cr, z, Fs.find(gs, z)) : E.One()}) -> {Fs.find(Lk.Funcs.apply.step(c, fr, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}), z) == After(Con{c, cr}, z, Fs.find(fr, z)) : E.One()}) ->
  {Fs.find(Lk.Funcs.apply.if(o, c, f, fr, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}, r => Lk.Funcs.apply.step(c, fr, r)), z) == After(Con{c, cr}, z, Fs.find(Con{f, fr}, z)) : E.One()}:
  match o:
    case LT{}:
      %Equal.sym(E.One(), Fs.find(Lk.Funcs.put(c, Lk.Funcs.apply(cr, Con{f, fr})), z), After.one(c, z, Fs.find(Lk.Funcs.apply(cr, Con{f, fr}), z)), put.find(c, Lk.Funcs.apply(cr, Con{f, fr}), z, apply.low(cr, Con{f, fr}, Lk.Change.func(c), icr, (lf, ifr), lc, eo))) :
        {_ == After(Con{c, cr}, z, Fs.find(Con{f, fr}, z)) : E.One()}
      %Equal.sym(E.One(), Fs.find(Lk.Funcs.apply(cr, Con{f, fr}), z), After(cr, z, Fs.find(Con{f, fr}, z)), hr_find(Con{f, fr}, (lf, ifr))) :
        {After.one(c, z, _) == After(Con{c, cr}, z, Fs.find(Con{f, fr}, z)) : E.One()}
      Equal.sym(E.One(), After(Con{c, cr}, z, Fs.find(Con{f, fr}, z)), After.one(c, z, After(cr, z, Fs.find(Con{f, fr}, z))), after.one(c, z, Fs.find(Con{f, fr}, z), cr))
    case EQ{}:
      +cfr = S.low.eq(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.same, fr, f, Lk.Change.func(c), lf, eo)
      %Equal.sym(E.One(), Fs.find(Lk.Funcs.put(c, Lk.Funcs.apply(cr, fr)), z), After.one(c, z, Fs.find(Lk.Funcs.apply(cr, fr), z)), put.find(c, Lk.Funcs.apply(cr, fr), z, apply.low(cr, fr, Lk.Change.func(c), icr, ifr, lc, cfr))) :
        {_ == After(Con{c, cr}, z, Fs.find(Con{f, fr}, z)) : E.One()}
      %Equal.sym(E.One(), Fs.find(Lk.Funcs.apply(cr, fr), z), After(cr, z, Fs.find(fr, z)), hr_find(fr, ifr)) :
        {After.one(c, z, _) == After(Con{c, cr}, z, Fs.find(Con{f, fr}, z)) : E.One()}
      %Equal.sym(E.One(), After(Con{c, cr}, z, Fs.find(Con{f, fr}, z)), After.one(c, z, After(cr, z, Fs.find(Con{f, fr}, z))), after.one(c, z, Fs.find(Con{f, fr}, z), cr)) :
        {After.one(c, z, After(cr, z, Fs.find(fr, z))) == _ : E.One()}
      apply.eq.find(Lk.Func.cmp(z, f), c, cr, f, fr, z, {==}, eo, lc, icr, lf)
    case GT{}:
      %Equal.sym(E.One(), Fs.find(Lk.Funcs.apply.step(c, fr, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}), z), After(Con{c, cr}, z, Fs.find(fr, z)), ih(hr_find)) :
        {Lb.Sorted.find.if(Lk.Func, Lk.Func.cmp(z, f), f, u => _) == After(Con{c, cr}, z, Fs.find(Con{f, fr}, z)) : E.One()}
      apply.gt.find(Lk.Func.cmp(z, f), Con{c, cr}, f, fr, z, {==}, (lc, icr), cmp.gt.lt(Lk.Change.func(c), f, eo))

def apply.step.find(+c: Lk.Change, +cr: List<&2, Lk.Change>, fs: F.Fns(), +z: Lk.Func, +lc: Cs.low(c, cr), +icr: Cs.is(cr), hfs: Fs.is(fs),
  hr_find: @+gs: F.Fns() -> Fs.is(gs) -> {Fs.find(Lk.Funcs.apply(cr, gs), z) == After(cr, z, Fs.find(gs, z)) : E.One()}) ->
  {Fs.find(Lk.Funcs.apply.step(c, fs, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}), z) == After(Con{c, cr}, z, Fs.find(fs, z)) : E.One()}:
  match fs:
    case Nil{}:
      %Equal.sym(E.One(), Fs.find(Lk.Funcs.put(c, Lk.Funcs.apply(cr, Nil{})), z), After.one(c, z, Fs.find(Lk.Funcs.apply(cr, Nil{}), z)), put.find(c, Lk.Funcs.apply(cr, Nil{}), z, apply.low(cr, Nil{}, Lk.Change.func(c), icr, Unit{}, lc, Unit{}))) :
        {_ == After(Con{c, cr}, z, None{}) : E.One()}
      %Equal.sym(E.One(), Fs.find(Lk.Funcs.apply(cr, Nil{}), z), After(cr, z, None{}), hr_find(Nil{}, Unit{})) :
        {After.one(c, z, _) == After(Con{c, cr}, z, None{}) : E.One()}
      Equal.sym(E.One(), After(Con{c, cr}, z, None{}), After.one(c, z, After(cr, z, None{})), after.one(c, z, None{}, cr))
    case Con{+f, +fr}:
      (+lf, +ifr) = hfs
      apply.if.find(Lk.Func.cmp(Lk.Change.func(c), f), c, cr, f, fr, z, {==}, lc, icr, lf, ifr, hr_find, hf => apply.step.find(c, cr, fr, z, lc, icr, ifr, hf))

def apply.find(cs: List<&2, Lk.Change>, +fs: F.Fns(), +z: Lk.Func, hcs: Cs.is(cs), hfs: Fs.is(fs)) ->
  {Fs.find(Lk.Funcs.apply(cs, fs), z) == After(cs, z, Fs.find(fs, z)) : E.One()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +cr}:
      (+lc, +icr) = hcs
      apply.step.find(c, cr, fs, z, lc, icr, hfs, gs => igs => apply.find(cr, gs, z, icr, igs))

# FACT: what one finds in a page after its changes
def edit.find(cs: List<&2, Lk.Change>, +fs: F.Fns(), +z: Lk.Func, +h: Fs.is(fs)) -> {Fs.find(Lk.Funcs.edit(cs, fs), z) == After(cs, z, Fs.find(fs, z)) : E.One()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      Equal.trans(E.One(), Fs.find(Lk.Funcs.apply(Lk.Changes.sort(Con{c, rest}), fs), z), After(Lk.Changes.sort(Con{c, rest}), z, Fs.find(fs, z)), After(Con{c, rest}, z, Fs.find(fs, z)),
        apply.find(Lk.Changes.sort(Con{c, rest}), fs, z, sort.is(Con{c, rest}), h), sort.after(Con{c, rest}, z, Fs.find(fs, z)))

# what holds of each function that comes
def Sets(cs: List<&2, Lk.Change>, -p: Lk.Func -> Data) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{Lk.Change.set{f}, rest}:
      K.P2(p(f), Sets(rest, p))
    case Con{Lk.Change.cut{_}, rest}:
      Sets(rest, p)

def Set.one(c: Lk.Change, p: Lk.Func -> Data) -> Data:
  match c:
    case Lk.Change.set{f}:
      p(f)
    case Lk.Change.cut{_}:
      Unit

def sets.first(c: Lk.Change, -rest: List<&2, Lk.Change>, -p: Lk.Func -> Data, h: Sets(Con{c, rest}, p)) -> Set.one(c, p):
  match c:
    case Lk.Change.set{f}:
      K.p2.fst(p(f), Sets(rest, p), h)
    case Lk.Change.cut{_}:
      Unit{}

def sets.tail(c: Lk.Change, -rest: List<&2, Lk.Change>, -p: Lk.Func -> Data, h: Sets(Con{c, rest}, p)) -> Sets(rest, p):
  match c:
    case Lk.Change.set{f}:
      K.p2.snd(p(f), Sets(rest, p), h)
    case Lk.Change.cut{_}:
      h

def sets.cons(c: Lk.Change, +rest: List<&2, Lk.Change>, -p: Lk.Func -> Data, hc: Set.one(c, p), hr: Sets(rest, p)) -> Sets(Con{c, rest}, p):
  match c:
    case Lk.Change.set{_}:
      (hc, hr)
    case Lk.Change.cut{_}:
      hr

def merge.if.sets(o: Cmp, +x: Lk.Change, +xr: List<&2, Lk.Change>, +y: Lk.Change, +yr: List<&2, Lk.Change>, -p: Lk.Func -> Data,
  hx: Set.one(x, p), hy: Set.one(y, p), hyr: Sets(yr, p),
  hr: @+zs: List<&2, Lk.Change> -> Sets(zs, p) -> Sets(Lk.Changes.merge(xr, zs), p),
  ih: (@+zs: List<&2, Lk.Change> -> Sets(zs, p) -> Sets(Lk.Changes.merge(xr, zs), p)) -> Sets(Lk.Changes.merge.step(x, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}), p)) ->
  Sets(Lk.Changes.merge.if(o, x, y, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}, r => Lk.Changes.merge.step(x, yr, r)), p):
  match o:
    case LT{}:
      sets.cons(x, Lk.Changes.merge(xr, Con{y, yr}), p, hx, hr(Con{y, yr}, sets.cons(y, yr, p, hy, hyr)))
    case EQ{}:
      sets.cons(x, Lk.Changes.merge(xr, yr), p, hx, hr(yr, hyr))
    case GT{}:
      sets.cons(y, Lk.Changes.merge.step(x, yr, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}), p, hy, ih(hr))

def merge.step.sets(+x: Lk.Change, +xr: List<&2, Lk.Change>, ys: List<&2, Lk.Change>, -p: Lk.Func -> Data,
  +hx: Set.one(x, p), +hys: Sets(ys, p), hr: @+zs: List<&2, Lk.Change> -> Sets(zs, p) -> Sets(Lk.Changes.merge(xr, zs), p)) ->
  Sets(Lk.Changes.merge.step(x, ys, Lk.Rest{zs => Lk.Changes.merge(xr, zs)}), p):
  match ys:
    case Nil{}:
      sets.cons(x, Lk.Changes.merge(xr, Nil{}), p, hx, hr(Nil{}, Unit{}))
    case Con{+y, +yr}:
      +hyr = sets.tail(y, yr, p, hys)
      merge.if.sets(Ch.cmp(x, y), x, xr, y, yr, p, hx, sets.first(y, yr, p, hys), hyr, hr, h => merge.step.sets(x, xr, yr, p, hx, hyr, h))

def merge.sets(xs: List<&2, Lk.Change>, +ys: List<&2, Lk.Change>, -p: Lk.Func -> Data, +hxs: Sets(xs, p), hys: Sets(ys, p)) ->
  Sets(Lk.Changes.merge(xs, ys), p):
  match xs:
    case Nil{}:
      hys
    case Con{+x, +xr}:
      +hxr = sets.tail(x, xr, p, hxs)
      merge.step.sets(x, xr, ys, p, sets.first(x, xr, p, hxs), hys, zs => hzs => merge.sets(xr, zs, p, hxr, hzs))

def Stack.sets(st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, -p: Lk.Func -> Data) -> Data:
  match st:
    case Nil{}:
      Unit
    case Con{None{}, rest}:
      Stack.sets(rest, p)
    case Con{Some{xs}, rest}:
      K.P2(Sets(xs, p), Stack.sets(rest, p))

def carry.sets(st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, +run: List<&2, Lk.Change>, -p: Lk.Func -> Data, hst: Stack.sets(st, p), hrun: Sets(run, p)) ->
  Stack.sets(Lk.Changes.carry(st, run), p):
  match st:
    case Nil{}:
      (hrun, Unit{})
    case Con{None{}, _}:
      (hrun, hst)
    case Con{Some{+old}, rest}:
      (hold, hr) = hst
      carry.sets(rest, Lk.Changes.merge(old, run), p, hr, merge.sets(old, run, p, hold, hrun))

def push.sets(cs: List<&2, Lk.Change>, +st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, -p: Lk.Func -> Data, +hcs: Sets(cs, p), hst: Stack.sets(st, p)) ->
  Stack.sets(Lk.Changes.push(cs, st), p):
  match cs:
    case Nil{}:
      hst
    case Con{+c, +rest}:
      push.sets(rest, Lk.Changes.carry(st, [c]), p, sets.tail(c, rest, p, hcs), carry.sets(st, [c], p, hst, sets.cons(c, Nil{}, p, sets.first(c, rest, p, hcs), Unit{})))

def flush.sets(st: List<&2, Maybe<&2, List<&2, Lk.Change>>>, +acc: List<&2, Lk.Change>, -p: Lk.Func -> Data, hst: Stack.sets(st, p), hacc: Sets(acc, p)) ->
  Sets(Lk.Changes.flush(st, acc), p):
  match st:
    case Nil{}:
      hacc
    case Con{None{}, rest}:
      flush.sets(rest, acc, p, hst, hacc)
    case Con{Some{+old}, rest}:
      (hold, hr) = hst
      flush.sets(rest, Lk.Changes.merge(old, acc), p, hr, merge.sets(old, acc, p, hold, hacc))

def sort.sets(+cs: List<&2, Lk.Change>, -p: Lk.Func -> Data, hcs: Sets(cs, p)) -> Sets(Lk.Changes.sort(cs), p):
  flush.sets(Lk.Changes.push(cs, Nil{}), Nil{}, p, push.sets(cs, Nil{}, p, hcs, Unit{}), Unit{})

def put.all(c: Lk.Change, +rs: F.Fns(), -p: Lk.Func -> Data, hc: Set.one(c, p), hr: S.All(Lk.Func, rs, p)) -> S.All(Lk.Func, Lk.Funcs.put(c, rs), p):
  match c:
    case Lk.Change.set{_}:
      (hc, hr)
    case Lk.Change.cut{_}:
      hr

def apply.if.all(o: Cmp, +c: Lk.Change, +cr: List<&2, Lk.Change>, +f: Lk.Func, +fr: F.Fns(), -p: Lk.Func -> Data,
  hc: Set.one(c, p), hf: p(f), hfr: S.All(Lk.Func, fr, p),
  hr: @+gs: F.Fns() -> S.All(Lk.Func, gs, p) -> S.All(Lk.Func, Lk.Funcs.apply(cr, gs), p),
  ih: (@+gs: F.Fns() -> S.All(Lk.Func, gs, p) -> S.All(Lk.Func, Lk.Funcs.apply(cr, gs), p)) -> S.All(Lk.Func, Lk.Funcs.apply.step(c, fr, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}), p)) ->
  S.All(Lk.Func, Lk.Funcs.apply.if(o, c, f, fr, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}, r => Lk.Funcs.apply.step(c, fr, r)), p):
  match o:
    case LT{}:
      put.all(c, Lk.Funcs.apply(cr, Con{f, fr}), p, hc, hr(Con{f, fr}, (hf, hfr)))
    case EQ{}:
      put.all(c, Lk.Funcs.apply(cr, fr), p, hc, hr(fr, hfr))
    case GT{}:
      (hf, ih(hr))

def apply.step.all(+c: Lk.Change, +cr: List<&2, Lk.Change>, fs: F.Fns(), -p: Lk.Func -> Data, +hc: Set.one(c, p), hfs: S.All(Lk.Func, fs, p),
  hr: @+gs: F.Fns() -> S.All(Lk.Func, gs, p) -> S.All(Lk.Func, Lk.Funcs.apply(cr, gs), p)) -> S.All(Lk.Func, Lk.Funcs.apply.step(c, fs, Lk.Rest{gs => Lk.Funcs.apply(cr, gs)}), p):
  match fs:
    case Nil{}:
      put.all(c, Lk.Funcs.apply(cr, Nil{}), p, hc, hr(Nil{}, Unit{}))
    case Con{+f, +fr}:
      (hf, +hfr) = hfs
      apply.if.all(Lk.Func.cmp(Lk.Change.func(c), f), c, cr, f, fr, p, hc, hf, hfr, hr, h => apply.step.all(c, cr, fr, p, hc, hfr, h))

def apply.all(cs: List<&2, Lk.Change>, +fs: F.Fns(), -p: Lk.Func -> Data, +hcs: Sets(cs, p), hfs: S.All(Lk.Func, fs, p)) ->
  S.All(Lk.Func, Lk.Funcs.apply(cs, fs), p):
  match cs:
    case Nil{}:
      hfs
    case Con{+c, +cr}:
      +hcr = sets.tail(c, cr, p, hcs)
      apply.step.all(c, cr, fs, p, sets.first(c, cr, p, hcs), hfs, gs => hgs => apply.all(cr, gs, p, hcr, hgs))

def edit.all(cs: List<&2, Lk.Change>, +fs: F.Fns(), -p: Lk.Func -> Data, hc: Sets(cs, p), +h: S.All(Lk.Func, fs, p)) -> S.All(Lk.Func, Lk.Funcs.edit(cs, fs), p):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      apply.all(Lk.Changes.sort(Con{c, rest}), fs, p, sort.sets(Con{c, rest}, p, hc), h)

# All pages
# ---------

def Same(-A: Data, b: Bool, x: Maybe<&2, A>, y: Maybe<&2, A>) -> Maybe<&2, A>:
  match b:
    case True{}:
      x
    case False{}:
      y

# n, when there is nothing in m
def Without(m: E.One(), n: E.One()) -> E.One():
  match m:
    case Some{_}:
      None{}
    case None{}:
      n

# whether p is the page of z among c
def At(+deep: Nat, +c: U32, +p: Nat, z: Lk.Func) -> Bool:
  Nat.is_eq(U32.to_nat(Lk.Page.find(deep, Lk.Func.x(z), c)), p)

def Pg(+deep: Nat, +c: U32, z: Lk.Func) -> Nat:
  U32.to_nat(Lk.Page.find(deep, Lk.Func.x(z), c))

# what the changes t say of z at the page p, when it was m
def Got(+deep: Nat, +t: Lk.Changes, +p: Nat, +z: Lk.Func, m: E.One()) -> E.One():
  After(R.Ch(deep, t, p), z, m)

def same.same(-A: Data, b: Bool, -x: Maybe<&2, A>) -> {Same(A, b, x, x) == x : Maybe<&2, A>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.if(c: Cmp, +bf: Bool, +az: Bool, +f: Lk.Func, +x: E.One(), h: {Cmp.is_eq(c) == True{} : Bool} -> {bf == az : Bool}) ->
  {Same(Lk.Func, bf, S.At(Lk.Func, c, Some{f}, x), x) == Same(Lk.Func, az, E.First(Lk.Func, S.At(Lk.Func, c, Some{f}, None{}), x), x) : E.One()}:
  match c:
    case LT{}:
      Equal.trans(E.One(), Same(Lk.Func, bf, x, x), x, Same(Lk.Func, az, x, x), same.same(Lk.Func, bf, x), Equal.sym(E.One(), Same(Lk.Func, az, x, x), x, same.same(Lk.Func, az, x)))
    case EQ{}:
      %h({==}) : {Same(Lk.Func, bf, Some{f}, x) == Same(Lk.Func, _, Some{f}, x) : E.One()}
      {==}
    case GT{}:
      Equal.trans(E.One(), Same(Lk.Func, bf, x, x), x, Same(Lk.Func, az, x, x), same.same(Lk.Func, bf, x), Equal.sym(E.One(), Same(Lk.Func, az, x, x), x, same.same(Lk.Func, az, x)))

def one.cut.if(c: Cmp, +bf: Bool, +az: Bool, +f: Lk.Func, +x: E.One(), h: {Cmp.is_eq(c) == True{} : Bool} -> {bf == az : Bool}) ->
  {Same(Lk.Func, bf, S.At(Lk.Func, c, None{}, x), x) == Same(Lk.Func, az, Without(S.At(Lk.Func, c, Some{f}, None{}), x), x) : E.One()}:
  match c:
    case LT{}:
      Equal.trans(E.One(), Same(Lk.Func, bf, x, x), x, Same(Lk.Func, az, x, x), same.same(Lk.Func, bf, x), Equal.sym(E.One(), Same(Lk.Func, az, x, x), x, same.same(Lk.Func, az, x)))
    case EQ{}:
      %h({==}) : {Same(Lk.Func, bf, None{}, x) == Same(Lk.Func, _, None{}, x) : E.One()}
      {==}
    case GT{}:
      Equal.trans(E.One(), Same(Lk.Func, bf, x, x), x, Same(Lk.Func, az, x, x), same.same(Lk.Func, bf, x), Equal.sym(E.One(), Same(Lk.Func, az, x, x), x, same.same(Lk.Func, az, x)))

# functions that are equal in the order have one page
def pg.same(+deep: Nat, +c: U32, +p: Nat, +z: Lk.Func, +f: Lk.Func, h: {Cmp.is_eq(Lk.Func.cmp(z, f)) == True{} : Bool}) -> {Nat.is_eq(Pg(deep, c, f), p) == At(deep, c, p, z) : Bool}:
  %F.same.x(z, f, Wo.is_eq.cmp(Lk.Func.cmp(z, f), h)) : {Nat.is_eq(U32.to_nat(Lk.Page.find(deep, _, c)), p) == At(deep, c, p, z) : Bool}
  {==}

# the page p after one change of the page q
def step.if(b: Bool, +deep: Nat, +t: Lk.Changes, +q: Nat, +p: Nat, +k: Lk.Change, +z: Lk.Func, +m: E.One(), eb: {Nat.is_eq(q, p) == b : Bool}, hd: {Nat.is_le(deep, Nu.n32()) == True{} : Bool}, hq: {Nat.is_lt(q, R.Two(deep)) == True{} : Bool}, hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}) ->
  {Got(deep, Lk.Changes.add(deep, t, q, k), p, z, m) == Same(Lk.Func, b, After(Con{k, R.Ch(deep, t, p)}, z, m), Got(deep, t, p, z, m)) : E.One()}:
  match b:
    case True{}:
      +e = K.eq.nat(q, p, eb)
      %e : {After(R.Ch(deep, Lk.Changes.add(deep, t, q, k), _), z, m) == After(Con{k, R.Ch(deep, t, _)}, z, m) : E.One()}
      Equal.cong(R.Changes(), E.One(), l => After(l, z, m), R.Ch(deep, Lk.Changes.add(deep, t, q, k), q), Con{k, R.Ch(deep, t, q)}, R.add.here(deep, t, q, k))
    case False{}:
      Equal.cong(R.Changes(), E.One(), l => After(l, z, m), R.Ch(deep, Lk.Changes.add(deep, t, q, k), p), R.Ch(deep, t, p), R.add.other(deep, t, q, p, k, hd, eb, hq, hp))

def few(+deep: Nat, dp: Hs.Deep(deep)) -> {Nat.is_le(deep, Nu.n32()) == True{} : Bool}:
  R.le.pred(deep, Nu.n32(), Hs.deep.few(deep, dp))

# one function that comes
def one.set(+deep: Nat, +t: Lk.Changes, +c: U32, +p: Nat, +f: Lk.Func, +z: Lk.Func, +m: E.One(), +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}) ->
  {Got(deep, Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.set{f}), p, z, m) == Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)) : E.One()}:
  Equal.trans(E.One(), Got(deep, Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.set{f}), p, z, m), Same(Lk.Func, Nat.is_eq(Pg(deep, c, f), p), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, Got(deep, t, p, z, m)), Got(deep, t, p, z, m)),
    Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)),
    step.if(Nat.is_eq(Pg(deep, c, f), p), deep, t, Pg(deep, c, f), p, Lk.Change.set{f}, z, m, {==}, few(deep, dp), Hs.page.small(deep, Lk.Func.x(f), c, dp), hp),
    one.if(Lk.Func.cmp(z, f), Nat.is_eq(Pg(deep, c, f), p), At(deep, c, p, z), f, Got(deep, t, p, z, m), h => pg.same(deep, c, p, z, f, h)))

def one.cut(+deep: Nat, +t: Lk.Changes, +c: U32, +p: Nat, +f: Lk.Func, +z: Lk.Func, +m: E.One(), +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}) ->
  {Got(deep, Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.cut{f}), p, z, m) == Same(Lk.Func, At(deep, c, p, z), Without(S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)) : E.One()}:
  Equal.trans(E.One(), Got(deep, Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.cut{f}), p, z, m), Same(Lk.Func, Nat.is_eq(Pg(deep, c, f), p), S.At(Lk.Func, Lk.Func.cmp(z, f), None{}, Got(deep, t, p, z, m)), Got(deep, t, p, z, m)),
    Same(Lk.Func, At(deep, c, p, z), Without(S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)),
    step.if(Nat.is_eq(Pg(deep, c, f), p), deep, t, Pg(deep, c, f), p, Lk.Change.cut{f}, z, m, {==}, few(deep, dp), Hs.page.small(deep, Lk.Func.x(f), c, dp), hp),
    one.cut.if(Lk.Func.cmp(z, f), Nat.is_eq(Pg(deep, c, f), p), At(deep, c, p, z), f, Got(deep, t, p, z, m), h => pg.same(deep, c, p, z, f, h)))

def sets.if(b: Bool, +r: E.One(), +a: E.One(), +x: E.One()) -> {Same(Lk.Func, b, E.First(Lk.Func, r, Same(Lk.Func, b, E.First(Lk.Func, a, x), x)), Same(Lk.Func, b, E.First(Lk.Func, a, x), x)) == Same(Lk.Func, b, E.First(Lk.Func, E.First(Lk.Func, r, a), x), x) : E.One()}:
  match b:
    case True{}:
      Equal.sym(E.One(), E.First(Lk.Func, E.First(Lk.Func, r, a), x), E.First(Lk.Func, r, E.First(Lk.Func, a, x)), E.or.assoc(Lk.Func, r, a, x))
    case False{}:
      {==}

# FACT: the functions fs come: what this says at the page p
def sets.at(fs: F.Fns(), +deep: Nat, +t: Lk.Changes, +c: U32, +p: Nat, +z: Lk.Func, +m: E.One(), +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}) ->
  {Got(deep, Lk.Changes.sets(fs, c, deep, t), p, z, m) == Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, E.In(fs, z), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)) : E.One()}:
  match fs:
    case Nil{}:
      Equal.sym(E.One(), Same(Lk.Func, At(deep, c, p, z), Got(deep, t, p, z, m), Got(deep, t, p, z, m)), Got(deep, t, p, z, m), same.same(Lk.Func, At(deep, c, p, z), Got(deep, t, p, z, m)))
    case Con{+f, +rest}:
      +u = Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.set{f})
      +a = S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{})
      +x = Got(deep, t, p, z, m)
      Equal.trans(E.One(), Got(deep, Lk.Changes.sets(rest, c, deep, u), p, z, m), Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, E.In(rest, z), Got(deep, u, p, z, m)), Got(deep, u, p, z, m)),
        Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, E.First(Lk.Func, E.In(rest, z), a), x), x),
        sets.at(rest, deep, u, c, p, z, m, dp, hp),
        (%Equal.sym(E.One(), Got(deep, u, p, z, m), Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, a, x), x), one.set(deep, t, c, p, f, z, m, dp, hp)) :
           {Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, E.In(rest, z), _), _) == Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, E.First(Lk.Func, E.In(rest, z), a), x), x) : E.One()};
         sets.if(At(deep, c, p, z), E.In(rest, z), a, x)))

def without.or(r: E.One(), a: E.One(), -x: E.One()) -> {Without(r, Without(a, x)) == Without(E.First(Lk.Func, r, a), x) : E.One()}:
  match r a:
    case Some{_} _:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def cuts.if(b: Bool, +r: E.One(), +a: E.One(), +x: E.One()) -> {Same(Lk.Func, b, Without(r, Same(Lk.Func, b, Without(a, x), x)), Same(Lk.Func, b, Without(a, x), x)) == Same(Lk.Func, b, Without(E.First(Lk.Func, r, a), x), x) : E.One()}:
  match b:
    case True{}:
      without.or(r, a, x)
    case False{}:
      {==}

# FACT: the functions fs go
def cuts.at(fs: F.Fns(), +deep: Nat, +t: Lk.Changes, +c: U32, +p: Nat, +z: Lk.Func, +m: E.One(), +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}) ->
  {Got(deep, Lk.Changes.cuts(fs, c, deep, t), p, z, m) == Same(Lk.Func, At(deep, c, p, z), Without(E.In(fs, z), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)) : E.One()}:
  match fs:
    case Nil{}:
      Equal.sym(E.One(), Same(Lk.Func, At(deep, c, p, z), Got(deep, t, p, z, m), Got(deep, t, p, z, m)), Got(deep, t, p, z, m), same.same(Lk.Func, At(deep, c, p, z), Got(deep, t, p, z, m)))
    case Con{+f, +rest}:
      +u = Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.cut{f})
      +a = S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{})
      +x = Got(deep, t, p, z, m)
      Equal.trans(E.One(), Got(deep, Lk.Changes.cuts(rest, c, deep, u), p, z, m), Same(Lk.Func, At(deep, c, p, z), Without(E.In(rest, z), Got(deep, u, p, z, m)), Got(deep, u, p, z, m)),
        Same(Lk.Func, At(deep, c, p, z), Without(E.First(Lk.Func, E.In(rest, z), a), x), x),
        cuts.at(rest, deep, u, c, p, z, m, dp, hp),
        (%Equal.sym(E.One(), Got(deep, u, p, z, m), Same(Lk.Func, At(deep, c, p, z), Without(a, x), x), one.cut(deep, t, c, p, f, z, m, dp, hp)) :
           {Same(Lk.Func, At(deep, c, p, z), Without(E.In(rest, z), _), _) == Same(Lk.Func, At(deep, c, p, z), Without(E.First(Lk.Func, E.In(rest, z), a), x), x) : E.One()};
         cuts.if(At(deep, c, p, z), E.In(rest, z), a, x)))

# The whole change of a page
# --------------------------
#
# old, new: the function z before and after; mv: z among the functions that move; cut, set:
# z among those that go and come. bb, bc: whether the page is the one of z among the pages
# of before and after.

# a function that moves was there
def Was(mv: E.One(), -old: E.One()) -> Data:
  match mv:
    case Some{f}:
      {old == Some{f} : E.One()}
    case None{}:
      Unit

def Kept(old: E.One(), mv: E.One()) -> Data:
  match old mv:
    case Some{_} None{}:
      {True{} == False{} : Bool}
    case _ _:
      Unit

# a function that has another page moves
def Moves(bb: Bool, bc: Bool, old: E.One(), mv: E.One()) -> Data:
  match bb bc:
    case True{} True{}:
      Unit
    case False{} False{}:
      Unit
    case True{} False{}:
      Kept(old, mv)
    case False{} True{}:
      Kept(old, mv)

def G1(bb: Bool, +mv: E.One(), +old: E.One()) -> E.One():
  +b = bb
  +x = Same(Lk.Func, b, old, None{})
  Same(Lk.Func, b, Without(mv, x), x)

def G2(bb: Bool, bc: Bool, +mv: E.One(), +old: E.One()) -> E.One():
  +x = G1(bb, mv, old)
  Same(Lk.Func, bc, E.First(Lk.Func, mv, x), x)

def G3(bb: Bool, bc: Bool, +mv: E.One(), +old: E.One(), cut: E.One()) -> E.One():
  +b = bc
  +x = G2(bb, b, mv, old)
  Same(Lk.Func, b, Without(cut, x), x)

def G4(bb: Bool, bc: Bool, +mv: E.One(), +old: E.One(), cut: E.One(), set: E.One()) -> E.One():
  +b = bc
  +x = G3(bb, b, mv, old, cut)
  Same(Lk.Func, b, E.First(Lk.Func, set, x), x)

# a home without an edit
def table.none(bb: Bool, bc: Bool, old: E.One(), mv: E.One(), w: Was(mv, old), m: Moves(bb, bc, old, mv)) -> {G4(bb, bc, mv, old, None{}, None{}) == Same(Lk.Func, bc, old, None{}) : E.One()}:
  match bb bc old mv:
    case _ _ None{} Some{+f}:
      K.none.some(Lk.Func, {G4(bb, bc, Some{f}, None{}, None{}, None{}) == Same(Lk.Func, bc, None{}, None{}) : E.One()}, f, w)
    case True{} True{} _ None{}:
      {==}
    case False{} False{} _ None{}:
      {==}
    case True{} False{} None{} None{}:
      {==}
    case False{} True{} None{} None{}:
      {==}
    case True{} False{} Some{_} None{}:
      K.ft({G4(True{}, False{}, None{}, old, None{}, None{}) == None{} : E.One()}, m)
    case False{} True{} Some{+x} None{}:
      K.ft({G4(False{}, True{}, None{}, Some{x}, None{}, None{}) == Some{x} : E.One()}, m)
    case True{} True{} Some{+x} Some{+f}:
      Equal.sym(E.One(), Some{x}, Some{f}, w)
    case False{} True{} Some{+x} Some{+f}:
      Equal.sym(E.One(), Some{x}, Some{f}, w)
    case True{} False{} Some{_} Some{_}:
      {==}
    case False{} False{} Some{_} Some{_}:
      {==}

# a page that is not the one of z has it no more
def table.gone(bb: Bool, old: E.One(), mv: E.One(), m: Moves(bb, False{}, old, mv)) -> {G2(bb, False{}, mv, old) == None{} : E.One()}:
  match bb old mv:
    case False{} None{} None{}:
      {==}
    case False{} None{} Some{_}:
      {==}
    case False{} Some{_} None{}:
      {==}
    case False{} Some{_} Some{_}:
      {==}
    case True{} None{} None{}:
      {==}
    case True{} None{} Some{_}:
      {==}
    case True{} Some{+x} None{}:
      K.ft({G2(True{}, False{}, None{}, Some{x}) == None{} : E.One()}, m)
    case True{} Some{_} Some{_}:
      {==}

# a function that goes and does not come is not there
def table.cut(bb: Bool, old: E.One(), mv: E.One(), w: Was(mv, old)) -> {G4(bb, True{}, mv, old, old, None{}) == None{} : E.One()}:
  match bb old mv:
    case _ Some{_} _:
      {==}
    case True{} None{} None{}:
      {==}
    case False{} None{} None{}:
      {==}
    case _ None{} Some{+f}:
      K.none.some(Lk.Func, {G4(bb, True{}, Some{f}, None{}, None{}, None{}) == None{} : E.One()}, f, w)

# a home with an edit
def table.some(bb: Bool, bc: Bool, new: E.One(), +old: E.One(), +mv: E.One(), +cut: E.One(), w: Was(mv, old), m: Moves(bb, bc, old, mv), h: {new == None{} : E.One()} -> {cut == old : E.One()}) -> {G4(bb, bc, mv, old, cut, new) == Same(Lk.Func, bc, new, None{}) : E.One()}:
  match bb bc new:
    case _ True{} Some{_}:
      {==}
    case True{} False{} _:
      table.gone(True{}, old, mv, m)
    case False{} False{} _:
      table.gone(False{}, old, mv, Unit{})
    case +b True{} None{}:
      %Equal.sym(E.One(), cut, old, h({==})) : {G4(b, True{}, mv, old, _, None{}) == None{} : E.One()}
      table.cut(b, old, mv, w)
