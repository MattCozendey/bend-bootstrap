# Link: the locals that Emit declares are enough
# ==============================================
#
# Emit counts the locals of a code in 32 bits (Em.Ins.seen). When they fit, this is their
# number (Last), and each local that the code binds is below it (room).

import Base
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ./adds.bend as Ad
import ./codes.bend as Co

# Counts
# ------

# how many locals there are at the end of the longest way of c, or m
def Layout.last(c: Co.Layout, +n: Nat, +m: Nat) -> Nat:
  match c:
    case Co.Layout.bind{c2}: Layout.last(c2, 1n+n, m)
    case Co.Layout.branch{h, k}: Layout.last(k, n, Layout.last(h, n, m))
    case Co.Layout.cell{c2}: Layout.last(c2, 1n+n, m)
    case Co.Layout.end{}: Nat.max(n, m)

def Last(c: Nt.Ins, +n: Nat, +m: Nat) -> Nat:
  Layout.last(Co.Layout.of(c), n, m)

# whether c makes a cell, or b
def Layout.cells(c: Co.Layout, b: Bool) -> Bool:
  match c:
    case Co.Layout.bind{c2}: Layout.cells(c2, b)
    case Co.Layout.branch{h, k}: Layout.cells(k, Layout.cells(h, b))
    case Co.Layout.cell{c2}: Layout.cells(c2, True{})
    case Co.Layout.end{}: b

def Cells(c: Nt.Ins, b: Bool) -> Bool:
  Layout.cells(Co.Layout.of(c), b)

def Layout.seen(c: Co.Layout, +n: U32, r: Em.Seen) -> Em.Seen:
  match c:
    case Co.Layout.end{}: Em.Seen.with(r, n)
    case Co.Layout.bind{k}: Layout.seen(k, U32.inc(n), r)
    case Co.Layout.cell{k}: Layout.seen(k, U32.inc(n), Em.Seen.cell(r))
    case Co.Layout.branch{h, k}: Layout.seen(k, n, Layout.seen(h, n, r))

# The projection preserves Emit's counter and allocation flag.
def seen.layout(c: Nt.Ins, +n: U32, +r: Em.Seen) ->
  {Em.Ins.seen(c, n, r) == Layout.seen(Co.Layout.of(c), n, r) : Em.Seen}:
  match c:
    case Nt.Ins.let{_, k}: seen.layout(k, U32.inc(n), r)
    case Nt.Ins.if{_, _, _, +h, +k}:
      %Equal.sym(Em.Seen, Em.Ins.seen(h, n, r), Layout.seen(Co.Layout.of(h), n, r), seen.layout(h, n, r)) :
        {Em.Ins.seen(k, n, _) == Layout.seen(Co.Layout.of(k), n, Layout.seen(Co.Layout.of(h), n, r)) : Em.Seen}
      seen.layout(k, n, Layout.seen(Co.Layout.of(h), n, r))
    case Nt.Ins.cell{_, _, k}: seen.layout(k, U32.inc(n), Em.Seen.cell(r))
    case Nt.Ins.call{_, _, k}: seen.layout(k, U32.inc(n), r)
    case Nt.Ins.fix{_, _, _, _, _, _, k}: seen.layout(k, U32.inc(n), r)
    case Nt.Ins.store{_, _, _, k}: seen.layout(k, n, r)
    case Nt.Ins.set{_, _, k}: seen.layout(k, n, r)
    case Nt.Ins.put{_, _, _, k}: seen.layout(k, n, r)
    case Nt.Ins.grow{_, k}: seen.layout(k, U32.inc(n), r)
    case Nt.Ins.flat_get{_, k}: seen.layout(k, U32.inc(n), r)
    case Nt.Ins.flat_set{_, _, k}: seen.layout(k, n, r)
    case Nt.Ins.flat_grow{_, k}: seen.layout(k, U32.inc(n), r)
    case Nt.Ins.jump{_, _}: {==}
    case Nt.Ins.goto{_, _}: {==}
    case Nt.Ins.ret{_}: {==}
    case Nt.Ins.trap{}: {==}

def Seen.cells(r: Em.Seen) -> Bool:
  match r:
    case Em.Seen{_, b}: b

def with.cells(r: Em.Seen, -n: U32) -> {Seen.cells(Em.Seen.with(r, n)) == Seen.cells(r) : Bool}:
  match r:
    case Em.Seen{_, _}: {==}

def cell.cells(r: Em.Seen) -> {Seen.cells(Em.Seen.cell(r)) == True{} : Bool}:
  match r:
    case Em.Seen{_, _}: {==}

# Emit says the same of the cells
def seen.project(c: Co.Layout, +n: U32, +r: Em.Seen) -> {Seen.cells(Layout.seen(c, n, r)) == Layout.cells(c, Seen.cells(r)) : Bool}:
  match c:
    case Co.Layout.bind{+c2}:
      seen.project(c2, U32.inc(n), r)
    case Co.Layout.branch{+h, +k}:
      Equal.trans(Bool, Seen.cells(Layout.seen(k, n, Layout.seen(h, n, r))), Layout.cells(k, Seen.cells(Layout.seen(h, n, r))), Layout.cells(k, Layout.cells(h, Seen.cells(r))), seen.project(k, n, Layout.seen(h, n, r)),
        Equal.cong(Bool, Bool, b => Layout.cells(k, b), Seen.cells(Layout.seen(h, n, r)), Layout.cells(h, Seen.cells(r)), seen.project(h, n, r)))
    case Co.Layout.cell{+c2}:
      Equal.trans(Bool, Seen.cells(Layout.seen(c2, U32.inc(n), Em.Seen.cell(r))), Layout.cells(c2, Seen.cells(Em.Seen.cell(r))), Layout.cells(c2, True{}), seen.project(c2, U32.inc(n), Em.Seen.cell(r)),
        Equal.cong(Bool, Bool, b => Layout.cells(c2, b), Seen.cells(Em.Seen.cell(r)), True{}, cell.cells(r)))
    case Co.Layout.end{}:
      with.cells(r, n)

def seen.cells(c: Nt.Ins, +n: U32, +r: Em.Seen) -> {Seen.cells(Em.Ins.seen(c, n, r)) == Cells(c, Seen.cells(r)) : Bool}:
  +code = c
  %Equal.sym(Em.Seen, Em.Ins.seen(c, n, r), Layout.seen(Co.Layout.of(code), n, r), seen.layout(code, n, r)) :
    {Seen.cells(_) == Cells(c, Seen.cells(r)) : Bool}
  seen.project(Co.Layout.of(code), n, r)

# Bounds
# ------

# Last bounds both the next local and the largest count seen so far.
def Bounds(-n: Nat, -m: Nat, -x: Nat) -> Data:
  K.P2({Nat.is_le(n, x) == True{} : Bool}, {Nat.is_le(m, x) == True{} : Bool})

def bounds.bind(+n: Nat, -m: Nat, +x: Nat, h: Bounds(1n+n, m, x)) -> Bounds(n, m, x):
  (hn, hm) = h
  (K.le.trans(n, 1n+n, x, K.le.succ(n, n, K.le.refl(n)), hn), hm)

def bounds.branch(-n: Nat, +m: Nat, +x: Nat, +y: Nat, h: Bounds(n, m, x), k: Bounds(n, x, y)) -> Bounds(n, m, y):
  (_, hm) = h
  (kn, km) = k
  (kn, K.le.trans(m, x, y, hm, km))

def layout.bounds(c: Co.Layout, +n: Nat, +m: Nat) -> Bounds(n, m, Layout.last(c, n, m)):
  match c:
    case Co.Layout.bind{+c2}:
      bounds.bind(n, m, Layout.last(c2, 1n+n, m), layout.bounds(c2, 1n+n, m))
    case Co.Layout.branch{+h, +k}:
      bounds.branch(n, m, Layout.last(h, n, m), Layout.last(k, n, Layout.last(h, n, m)), layout.bounds(h, n, m), layout.bounds(k, n, Layout.last(h, n, m)))
    case Co.Layout.cell{+c2}:
      bounds.bind(n, m, Layout.last(c2, 1n+n, m), layout.bounds(c2, 1n+n, m))
    case Co.Layout.end{}:
      (Mx.max.l(n, m), Mx.max.r(n, m))

def layout.n(c: Co.Layout, +n: Nat, +m: Nat) -> {Nat.is_le(n, Layout.last(c, n, m)) == True{} : Bool}:
  K.p2.fst({Nat.is_le(n, Layout.last(c, n, m)) == True{} : Bool}, {Nat.is_le(m, Layout.last(c, n, m)) == True{} : Bool}, layout.bounds(c, n, m))

def last.n(c: Nt.Ins, +n: Nat, +m: Nat) -> {Nat.is_le(n, Last(c, n, m)) == True{} : Bool}:
  layout.n(Co.Layout.of(c), n, m)

def layout.m(c: Co.Layout, +n: Nat, +m: Nat) -> {Nat.is_le(m, Layout.last(c, n, m)) == True{} : Bool}:
  K.p2.snd({Nat.is_le(n, Layout.last(c, n, m)) == True{} : Bool}, {Nat.is_le(m, Layout.last(c, n, m)) == True{} : Bool}, layout.bounds(c, n, m))

def last.m(c: Nt.Ins, +n: Nat, +m: Nat) -> {Nat.is_le(m, Last(c, n, m)) == True{} : Bool}:
  layout.m(Co.Layout.of(c), n, m)

# it is no more than x, when n with the locals that c binds is, and m
def bind.le(+b: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(Nat.add(1n+b, n), x) == True{} : Bool}) -> {Nat.is_le(Nat.add(b, 1n+n), x) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(b, 1n+n), 1n+Nat.add(b, n), K.add.succ(b, n)) : {Nat.is_le(_, x) == True{} : Bool}
  h

def left.le(+a: Nat, +b: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(Nat.add(Nat.add(a, b), n), x) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, n), x) == True{} : Bool}:
  K.le.trans(Nat.add(a, n), Nat.add(Nat.add(a, b), n), x, (%K.add.comm(n, a) : {Nat.is_le(_, Nat.add(Nat.add(a, b), n)) == True{} : Bool}; %K.add.comm(n, Nat.add(a, b)) : {Nat.is_le(Nat.add(n, a), _) == True{} : Bool};
    K.le.mono(n, a, Nat.add(a, b), K.le.add(a, b)) : {Nat.is_le(Nat.add(a, n), Nat.add(Nat.add(a, b), n)) == True{} : Bool}), h)

def right.le(+a: Nat, +b: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(Nat.add(Nat.add(a, b), n), x) == True{} : Bool}) -> {Nat.is_le(Nat.add(b, n), x) == True{} : Bool}:
  left.le(b, a, n, x, (%K.add.comm(a, b) : {Nat.is_le(Nat.add(_, n), x) == True{} : Bool}; h : {Nat.is_le(Nat.add(Nat.add(b, a), n), x) == True{} : Bool}))

def layout.le(c: Co.Layout, +n: Nat, +m: Nat, +x: Nat, +e: {Nat.is_le(Nat.add(Co.Layout.binds(c), n), x) == True{} : Bool}, +g: {Nat.is_le(m, x) == True{} : Bool}) -> {Nat.is_le(Layout.last(c, n, m), x) == True{} : Bool}:
  match c:
    case Co.Layout.bind{+c2}: layout.le(c2, 1n+n, m, x, bind.le(Co.Layout.binds(c2), n, x, e), g)
    case Co.Layout.cell{+c2}: layout.le(c2, 1n+n, m, x, bind.le(Co.Layout.binds(c2), n, x, e), g)
    case Co.Layout.branch{+h, +k}: layout.le(k, n, Layout.last(h, n, m), x, right.le(Co.Layout.binds(h), Co.Layout.binds(k), n, x, e), layout.le(h, n, m, x, left.le(Co.Layout.binds(h), Co.Layout.binds(k), n, x, e), g))
    case Co.Layout.end{}: Mx.max.le(n, m, x, e, g)

def last.le(c: Nt.Ins, +n: Nat, +m: Nat, +x: Nat, +e: {Nat.is_le(Nat.add(Co.Ins.binds(c), n), x) == True{} : Bool}, +g: {Nat.is_le(m, x) == True{} : Bool}) -> {Nat.is_le(Last(c, n, m), x) == True{} : Bool}:
  layout.le(Co.Layout.of(c), n, m, x, e, g)

# Numbers
# -------

def count.end(+n: Nat, +m: Nat, +b: Bool, +x: Nat,
  e: {Nat.is_le(n, x) == True{} : Bool}, g: {Nat.is_le(m, x) == True{} : Bool}, +f: {N.fits(32n, x) == True{} : Bool}) ->
  {Em.Seen.with(Em.Seen{U32.from_nat(m), b}, U32.from_nat(n)) == Em.Seen{U32.from_nat(Nat.max(n, m)), b} : Em.Seen}:
  Equal.cong(U32, Em.Seen, z => Em.Seen{z, b}, U32.max(U32.from_nat(n), U32.from_nat(m)), U32.from_nat(Nat.max(n, m)),
    Mx.max(n, m, N.fits.le(32n, n, x, e, f), N.fits.le(32n, m, x, g, f)))

# Bound the counter by the longest path, even if the combined number of
# bindings in distinct branches is larger than the counter can represent.
def layout.count(c: Co.Layout, +n: Nat, +m: Nat, +b: Bool, +x: Nat,
  +e: {Nat.is_le(Layout.last(c, n, m), x) == True{} : Bool}, +f: {N.fits(32n, x) == True{} : Bool}) ->
  {Layout.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}) == Em.Seen{U32.from_nat(Layout.last(c, n, m)), Layout.cells(c, b)} : Em.Seen}:
  match c:
    case Co.Layout.bind{k}:
      layout.count(k, 1n+n, m, b, x, e, f)
    case Co.Layout.branch{+h, +k}:
      +y = Layout.last(h, n, m)
      +left = K.le.trans(y, Layout.last(k, n, y), x, layout.m(k, n, y), e)
      %Equal.sym(Em.Seen, Layout.seen(h, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}),
        Em.Seen{U32.from_nat(y), Layout.cells(h, b)}, layout.count(h, n, m, b, x, left, f)) :
        {Layout.seen(k, U32.from_nat(n), _) == Em.Seen{U32.from_nat(Layout.last(k, n, y)), Layout.cells(k, Layout.cells(h, b))} : Em.Seen}
      layout.count(k, n, y, Layout.cells(h, b), x, e, f)
    case Co.Layout.cell{k}:
      layout.count(k, 1n+n, m, True{}, x, e, f)
    case Co.Layout.end{}:
      count.end(n, m, b, x, K.le.trans(n, Nat.max(n, m), x, Mx.max.l(n, m), e), K.le.trans(m, Nat.max(n, m), x, Mx.max.r(n, m), e), f)

def count.last(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +x: Nat, +e: {Nat.is_le(Last(c, n, m), x) == True{} : Bool}, +f: {N.fits(32n, x) == True{} : Bool}) ->
  {Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}) == Em.Seen{U32.from_nat(Last(c, n, m)), Cells(c, b)} : Em.Seen}:
  +code = c
  %Equal.sym(Em.Seen, Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}),
    Layout.seen(Co.Layout.of(code), U32.from_nat(n), Em.Seen{U32.from_nat(m), b}), seen.layout(code, U32.from_nat(n), Em.Seen{U32.from_nat(m), b})) :
    {_ == Em.Seen{U32.from_nat(Last(c, n, m)), Cells(c, b)} : Em.Seen}
  layout.count(Co.Layout.of(code), n, m, b, x, e, f)

def count(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +x: Nat, +e: {Nat.is_le(Nat.add(Co.Ins.binds(c), n), x) == True{} : Bool}, +g: {Nat.is_le(m, x) == True{} : Bool}, +f: {N.fits(32n, x) == True{} : Bool}) ->
  {Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}) == Em.Seen{U32.from_nat(Last(c, n, m)), Cells(c, b)} : Em.Seen}:
  +code = c
  count.last(code, n, m, b, x, last.le(code, n, m, x, e, g), f)

# Room
# ----

# a code that makes cells has the register hp in a local
def Imp(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def cells.t(c: Co.Layout) -> {Layout.cells(c, True{}) == True{} : Bool}:
  match c:
    case Co.Layout.bind{+c2}:
      cells.t(c2)
    case Co.Layout.branch{+h, +k}:
      Equal.trans(Bool, Layout.cells(k, Layout.cells(h, True{})), Layout.cells(k, True{}), True{}, Equal.cong(Bool, Bool, b => Layout.cells(k, b), Layout.cells(h, True{}), True{}, cells.t(h)), cells.t(k))
    case Co.Layout.cell{+c2}:
      cells.t(c2)
    case Co.Layout.end{}:
      {==}

def layout.imp(b: Bool, +c: Co.Layout, -l: Bool, h: {Imp(Layout.cells(c, b), l) == True{} : Bool}) -> {Imp(b, l) == True{} : Bool}:
  match b:
    case True{}:
      %cells.t(c) : {Imp(_, l) == True{} : Bool}
      h
    case False{}: {==}

def imp.first(b: Bool, +c: Nt.Ins, -l: Bool, h: {Imp(Cells(c, b), l) == True{} : Bool}) -> {Imp(b, l) == True{} : Bool}:
  layout.imp(b, Co.Layout.of(c), l, h)

def layout.imp.t(+c: Co.Layout, -l: Bool, h: {Imp(Layout.cells(c, True{}), l) == True{} : Bool}) -> {l == True{} : Bool}:
  layout.imp(True{}, c, l, h)

def imp.t(+c: Nt.Ins, -l: Bool, h: {Imp(Cells(c, True{}), l) == True{} : Bool}) -> {l == True{} : Bool}:
  layout.imp.t(Co.Layout.of(c), l, h)

def below(+n: Nat, +l: Nat, +k: Nat, e: {Nat.is_le(1n+n, l) == True{} : Bool}, h: {Nat.is_le(l, k) == True{} : Bool}) -> {Nat.is_lt(n, k) == True{} : Bool}:
  K.lt.le.lt(n, l, k, K.le.lt(n, l, e), h)

def room.bind(+c: Co.Layout, +n: Nat, +m: Nat, +k: Nat, +l: Bool,
  e: {Nat.is_le(Layout.last(c, 1n+n, m), k) == True{} : Bool}, h: {Co.Layout.room(c, 1n+n, Ad.Lim.at{k}, l) == True{} : Bool}) ->
  {Nat.is_lt(n, k) && Co.Layout.room(c, 1n+n, Ad.Lim.at{k}, l) == True{} : Bool}:
  K.and.i(Nat.is_lt(n, k), Co.Layout.room(c, 1n+n, Ad.Lim.at{k}, l),
    below(n, Layout.last(c, 1n+n, m), k, layout.n(c, 1n+n, m), e), h)

# each local that c binds is below k, when Last is not above it
def layout.room(c: Co.Layout, +n: Nat, +m: Nat, +b: Bool, +k: Nat, +l: Bool, +e: {Nat.is_le(Layout.last(c, n, m), k) == True{} : Bool}, +g: {Imp(Layout.cells(c, b), l) == True{} : Bool}) -> {Co.Layout.room(c, n, Ad.Lim.at{k}, l) == True{} : Bool}:
  match c:
    case Co.Layout.bind{+c2}:
      room.bind(c2, n, m, k, l, e, layout.room(c2, 1n+n, m, b, k, l, e, g))
    case Co.Layout.branch{+h, +k0}:
      K.and.i(Co.Layout.room(h, n, Ad.Lim.at{k}, l), Co.Layout.room(k0, n, Ad.Lim.at{k}, l),
        layout.room(h, n, m, b, k, l, K.le.trans(Layout.last(h, n, m), Layout.last(k0, n, Layout.last(h, n, m)), k, layout.m(k0, n, Layout.last(h, n, m)), e),
          layout.imp(Layout.cells(h, b), k0, l, g)),
        layout.room(k0, n, Layout.last(h, n, m), Layout.cells(h, b), k, l, e, g))
    case Co.Layout.cell{+c2}:
      K.and.i(l, Nat.is_lt(n, k) && Co.Layout.room(c2, 1n+n, Ad.Lim.at{k}, l), layout.imp.t(c2, l, g), room.bind(c2, n, m, k, l, e, layout.room(c2, 1n+n, m, True{}, k, l, e, g)))
    case Co.Layout.end{}:
      {==}

def room(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +k: Nat, +l: Bool, +e: {Nat.is_le(Last(c, n, m), k) == True{} : Bool}, +g: {Imp(Cells(c, b), l) == True{} : Bool}) -> {Co.Ins.room(c, n, Ad.Lim.at{k}, l) == True{} : Bool}:
  layout.room(Co.Layout.of(c), n, m, b, k, l, e, g)

# while nothing is known of their number
def layout.free(c: Co.Layout, +n: Nat, +b: Bool, +l: Bool, +g: {Imp(Layout.cells(c, b), l) == True{} : Bool}) -> {Co.Layout.room(c, n, Ad.Lim.none{}, l) == True{} : Bool}:
  match c:
    case Co.Layout.bind{+c2}:
      layout.free(c2, 1n+n, b, l, g)
    case Co.Layout.branch{+h, +k}:
      K.and.i(Co.Layout.room(h, n, Ad.Lim.none{}, l), Co.Layout.room(k, n, Ad.Lim.none{}, l), layout.free(h, n, b, l, layout.imp(Layout.cells(h, b), k, l, g)), layout.free(k, n, Layout.cells(h, b), l, g))
    case Co.Layout.cell{+c2}:
      K.and.i(l, Co.Layout.room(c2, 1n+n, Ad.Lim.none{}, l), layout.imp.t(c2, l, g), layout.free(c2, 1n+n, True{}, l, g))
    case Co.Layout.end{}:
      {==}

def free(c: Nt.Ins, +n: Nat, +b: Bool, +l: Bool, +g: {Imp(Cells(c, b), l) == True{} : Bool}) -> {Co.Ins.room(c, n, Ad.Lim.none{}, l) == True{} : Bool}:
  layout.free(Co.Layout.of(c), n, b, l, g)