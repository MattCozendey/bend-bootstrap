# Link: the locals that Emit declares are enough
# ==============================================
#
# Emit counts the locals of a code in 32 bits (Em.Ins.seen). When they fit, this is their
# number (Last), and each local that the code binds is below it (room).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ./adds.bend as Ad
import ./codes.bend as Co

# Counts
# ------

# how many locals there are at the end of the longest way of c, or m
def Last(c: Nt.Ins, +n: Nat, +m: Nat) -> Nat:
  match c:
    case Nt.Ins.let{_, c2}: Last(c2, 1n+n, m)
    case Nt.Ins.if{_, _, _, h, k}: Last(k, n, Last(h, n, m))
    case Nt.Ins.cell{_, _, c2}: Last(c2, 1n+n, m)
    case Nt.Ins.call{_, _, c2}: Last(c2, 1n+n, m)
    case Nt.Ins.fix{_, _, _, _, _, _, c2}: Last(c2, 1n+n, m)
    case Nt.Ins.store{_, _, _, c2}: Last(c2, n, m)
    case Nt.Ins.set{_, _, c2}: Last(c2, n, m)
    case Nt.Ins.put{_, _, _, c2}: Last(c2, n, m)
    case Nt.Ins.grow{_, c2}: Last(c2, 1n+n, m)
    case Nt.Ins.flat_get{_, c2}: Last(c2, 1n+n, m)
    case Nt.Ins.flat_set{_, _, c2}: Last(c2, n, m)
    case Nt.Ins.flat_grow{_, c2}: Last(c2, 1n+n, m)
    case _: Nat.max(n, m)

# whether c makes a cell, or b
def Cells(c: Nt.Ins, b: Bool) -> Bool:
  match c:
    case Nt.Ins.let{_, c2}: Cells(c2, b)
    case Nt.Ins.if{_, _, _, h, k}: Cells(k, Cells(h, b))
    case Nt.Ins.cell{_, _, c2}: Cells(c2, True{})
    case Nt.Ins.call{_, _, c2}: Cells(c2, b)
    case Nt.Ins.fix{_, _, _, _, _, _, c2}: Cells(c2, b)
    case Nt.Ins.store{_, _, _, c2}: Cells(c2, b)
    case Nt.Ins.set{_, _, c2}: Cells(c2, b)
    case Nt.Ins.put{_, _, _, c2}: Cells(c2, b)
    case Nt.Ins.grow{_, c2}: Cells(c2, b)
    case Nt.Ins.flat_get{_, c2}: Cells(c2, b)
    case Nt.Ins.flat_set{_, _, c2}: Cells(c2, b)
    case Nt.Ins.flat_grow{_, c2}: Cells(c2, b)
    case _: b

# Shared 1-step structural shape eliminator for Nt.Ins (4 shapes: step0, step1, cell, if, tail)
type Step is Data:
  Step.s0{c2: Nt.Ins}
  Step.s1{c2: Nt.Ins}
  Step.cell{c2: Nt.Ins}
  Step.if{h: Nt.Ins, k: Nt.Ins}
  Step.tail{}

def Step.of(c: Nt.Ins) -> Step:
  match c:
    case Nt.Ins.let{_, c2}: Step.s1{c2}
    case Nt.Ins.call{_, _, c2}: Step.s1{c2}
    case Nt.Ins.fix{_, _, _, _, _, _, c2}: Step.s1{c2}
    case Nt.Ins.grow{_, c2}: Step.s1{c2}
    case Nt.Ins.flat_get{_, c2}: Step.s1{c2}
    case Nt.Ins.flat_grow{_, c2}: Step.s1{c2}
    case Nt.Ins.cell{_, _, c2}: Step.cell{c2}
    case Nt.Ins.store{_, _, _, c2}: Step.s0{c2}
    case Nt.Ins.set{_, _, c2}: Step.s0{c2}
    case Nt.Ins.put{_, _, _, c2}: Step.s0{c2}
    case Nt.Ins.flat_set{_, _, c2}: Step.s0{c2}
    case Nt.Ins.if{_, _, _, h, k}: Step.if{h, k}
    case _: Step.tail{}

def Step.seen(s: Step, +n: U32, r: Em.Seen) -> Em.Seen:
  match s:
    case Step.s0{c2}: Em.Ins.seen(c2, n, r)
    case Step.s1{c2}: Em.Ins.seen(c2, U32.inc(n), r)
    case Step.cell{c2}: Em.Ins.seen(c2, U32.inc(n), Em.Seen.cell(r))
    case Step.if{h, k}: Em.Ins.seen(k, n, Em.Ins.seen(h, n, r))
    case Step.tail{}: Em.Seen.with(r, n)

def Step.last(s: Step, +n: Nat, m: Nat) -> Nat:
  match s:
    case Step.s0{c2}: Last(c2, n, m)
    case Step.s1{c2}: Last(c2, 1n+n, m)
    case Step.cell{c2}: Last(c2, 1n+n, m)
    case Step.if{h, k}: Last(k, n, Last(h, n, m))
    case Step.tail{}: Nat.max(n, m)

def Step.cells(s: Step, b: Bool) -> Bool:
  match s:
    case Step.s0{c2}: Cells(c2, b)
    case Step.s1{c2}: Cells(c2, b)
    case Step.cell{c2}: Cells(c2, True{})
    case Step.if{h, k}: Cells(k, Cells(h, b))
    case Step.tail{}: b

def Step.binds(s: Step) -> Nat:
  match s:
    case Step.s0{c2}: Co.Ins.binds(c2)
    case Step.s1{c2}: 1n+Co.Ins.binds(c2)
    case Step.cell{c2}: 1n+Co.Ins.binds(c2)
    case Step.if{h, k}: Nat.add(Co.Ins.binds(h), Co.Ins.binds(k))
    case Step.tail{}: 0n

def Step.room(s: Step, +n: Nat, +l: Ad.Lim, +hp: Bool) -> Bool:
  match s:
    case Step.s0{c2}: Co.Ins.room(c2, n, l, hp)
    case Step.s1{c2}: Co.Lim.at(l, n) && Co.Ins.room(c2, 1n+n, l, hp)
    case Step.cell{c2}: hp && (Co.Lim.at(l, n) && Co.Ins.room(c2, 1n+n, l, hp))
    case Step.if{h, k}: Co.Ins.room(h, n, l, hp) && Co.Ins.room(k, n, l, hp)
    case Step.tail{}: True{}

def step.seen(c: Nt.Ins, +n: U32, +r: Em.Seen) -> {Em.Ins.seen(c, n, r) == Step.seen(Step.of(c), n, r) : Em.Seen}:
  Nv.ins.at.f(99n, Em.Seen, c, q => Em.Ins.seen(q, n, r), q => Step.seen(Step.of(q), n, r), q => v => {v == Step.seen(Step.of(q), n, r) : Em.Seen}, _ => {==}, {==}, Unit{})

def step.last(c: Nt.Ins, +n: Nat, +m: Nat) -> {Last(c, n, m) == Step.last(Step.of(c), n, m) : Nat}:
  Nv.ins.at.f(99n, Nat, c, q => Last(q, n, m), q => Step.last(Step.of(q), n, m), q => v => {v == Step.last(Step.of(q), n, m) : Nat}, _ => {==}, {==}, Unit{})

def step.cells(c: Nt.Ins, +b: Bool) -> {Cells(c, b) == Step.cells(Step.of(c), b) : Bool}:
  Nv.ins.at.f(99n, Bool, c, q => Cells(q, b), q => Step.cells(Step.of(q), b), q => v => {v == Step.cells(Step.of(q), b) : Bool}, _ => {==}, {==}, Unit{})

def step.binds(c: Nt.Ins) -> {Co.Ins.binds(c) == Step.binds(Step.of(c)) : Nat}:
  Nv.ins.at.f(99n, Nat, c, Co.Ins.binds, q => Step.binds(Step.of(q)), q => v => {v == Step.binds(Step.of(q)) : Nat}, _ => {==}, {==}, Unit{})

def step.room(c: Nt.Ins, +n: Nat, +l: Ad.Lim, +hp: Bool) -> {Co.Ins.room(c, n, l, hp) == Step.room(Step.of(c), n, l, hp) : Bool}:
  Nv.ins.at.f(99n, Bool, c, q => Co.Ins.room(q, n, l, hp), q => Step.room(Step.of(q), n, l, hp), q => v => {v == Step.room(Step.of(q), n, l, hp) : Bool}, _ => {==}, {==}, Unit{})

def step.ind(~G: Nt.Ins -> Type,
  ~h_s0: @+c: Nt.Ins -> @+c2: Nt.Ins -> @+es: {Step.of(c) == Step.s0{c2} : Step} -> G(c2) -> G(c),
  ~h_s1: @+c: Nt.Ins -> @+c2: Nt.Ins -> @+es: {Step.of(c) == Step.s1{c2} : Step} -> G(c2) -> G(c),
  ~h_cell: @+c: Nt.Ins -> @+c2: Nt.Ins -> @+es: {Step.of(c) == Step.cell{c2} : Step} -> G(c2) -> G(c),
  ~h_if: @+c: Nt.Ins -> @+h: Nt.Ins -> @+k: Nt.Ins -> @+es: {Step.of(c) == Step.if{h, k} : Step} -> G(h) -> G(k) -> G(c),
  ~h_tail: @+c: Nt.Ins -> @+es: {Step.of(c) == Step.tail{} : Step} -> G(c),
  c: Nt.Ins) -> G(c):
  match c:
    case Nt.Ins.let{+e, +c2}: h_s1(Nt.Ins.let{e, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.call{+u, +es, +c2}: h_s1(Nt.Ins.call{u, es, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2}: h_s1(Nt.Ins.fix{o, x, y, a, u, es, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.grow{+e, +c2}: h_s1(Nt.Ins.grow{e, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.flat_get{+e, +c2}: h_s1(Nt.Ins.flat_get{e, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.flat_grow{+e, +c2}: h_s1(Nt.Ins.flat_grow{e, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.cell{+t, +es, +c2}: h_cell(Nt.Ins.cell{t, es, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.store{+a, +i, +e, +c2}: h_s0(Nt.Ins.store{a, i, e, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.set{+i, +e, +c2}: h_s0(Nt.Ins.set{i, e, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.put{+a, +x, +e, +c2}: h_s0(Nt.Ins.put{a, x, e, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.flat_set{+a, +e, +c2}: h_s0(Nt.Ins.flat_set{a, e, c2}, c2, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, c2))
    case Nt.Ins.if{+o, +x, +y, +h, +k}: h_if(Nt.Ins.if{o, x, y, h, k}, h, k, {==}, step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, h), step.ind(~G, ~h_s0, ~h_s1, ~h_cell, ~h_if, ~h_tail, k))
    case Nt.Ins.jump{+f, +es}: h_tail(Nt.Ins.jump{f, es}, {==})
    case Nt.Ins.goto{+e, +es}: h_tail(Nt.Ins.goto{e, es}, {==})
    case Nt.Ins.ret{+e}: h_tail(Nt.Ins.ret{e}, {==})
    case Nt.Ins.trap{}: h_tail(Nt.Ins.trap{}, {==})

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
def seen.cells(c: Nt.Ins, +n: U32, +r: Em.Seen) -> {Seen.cells(Em.Ins.seen(c, n, r)) == Cells(c, Seen.cells(r)) : Bool}:
  step.ind(~(z => @+n0: U32 -> @+r0: Em.Seen -> {Seen.cells(Em.Ins.seen(z, n0, r0)) == Cells(z, Seen.cells(r0)) : Bool}),
    ~(+z => +c2 => +es => ih => +n0 => +r0 =>
      (%Equal.sym(Em.Seen, Em.Ins.seen(z, n0, r0), Em.Ins.seen(c2, n0, r0), Equal.trans(Em.Seen, Em.Ins.seen(z, n0, r0), Step.seen(Step.of(z), n0, r0), Em.Ins.seen(c2, n0, r0), step.seen(z, n0, r0), Equal.cong(Step, Em.Seen, s => Step.seen(s, n0, r0), Step.of(z), Step.s0{c2}, es))) : {Seen.cells(_) == Cells(z, Seen.cells(r0)) : Bool};
      %Equal.sym(Bool, Cells(z, Seen.cells(r0)), Cells(c2, Seen.cells(r0)), Equal.trans(Bool, Cells(z, Seen.cells(r0)), Step.cells(Step.of(z), Seen.cells(r0)), Cells(c2, Seen.cells(r0)), step.cells(z, Seen.cells(r0)), Equal.cong(Step, Bool, s => Step.cells(s, Seen.cells(r0)), Step.of(z), Step.s0{c2}, es))) : {Seen.cells(Em.Ins.seen(c2, n0, r0)) == _ : Bool};
      ih(n0, r0))),
    ~(+z => +c2 => +es => ih => +n0 => +r0 =>
      (%Equal.sym(Em.Seen, Em.Ins.seen(z, n0, r0), Em.Ins.seen(c2, U32.inc(n0), r0), Equal.trans(Em.Seen, Em.Ins.seen(z, n0, r0), Step.seen(Step.of(z), n0, r0), Em.Ins.seen(c2, U32.inc(n0), r0), step.seen(z, n0, r0), Equal.cong(Step, Em.Seen, s => Step.seen(s, n0, r0), Step.of(z), Step.s1{c2}, es))) : {Seen.cells(_) == Cells(z, Seen.cells(r0)) : Bool};
      %Equal.sym(Bool, Cells(z, Seen.cells(r0)), Cells(c2, Seen.cells(r0)), Equal.trans(Bool, Cells(z, Seen.cells(r0)), Step.cells(Step.of(z), Seen.cells(r0)), Cells(c2, Seen.cells(r0)), step.cells(z, Seen.cells(r0)), Equal.cong(Step, Bool, s => Step.cells(s, Seen.cells(r0)), Step.of(z), Step.s1{c2}, es))) : {Seen.cells(Em.Ins.seen(c2, U32.inc(n0), r0)) == _ : Bool};
      ih(U32.inc(n0), r0))),
    ~(+z => +c2 => +es => ih => +n0 => +r0 =>
      (%Equal.sym(Em.Seen, Em.Ins.seen(z, n0, r0), Em.Ins.seen(c2, U32.inc(n0), Em.Seen.cell(r0)), Equal.trans(Em.Seen, Em.Ins.seen(z, n0, r0), Step.seen(Step.of(z), n0, r0), Em.Ins.seen(c2, U32.inc(n0), Em.Seen.cell(r0)), step.seen(z, n0, r0), Equal.cong(Step, Em.Seen, s => Step.seen(s, n0, r0), Step.of(z), Step.cell{c2}, es))) : {Seen.cells(_) == Cells(z, Seen.cells(r0)) : Bool};
      %Equal.sym(Bool, Cells(z, Seen.cells(r0)), Cells(c2, True{}), Equal.trans(Bool, Cells(z, Seen.cells(r0)), Step.cells(Step.of(z), Seen.cells(r0)), Cells(c2, True{}), step.cells(z, Seen.cells(r0)), Equal.cong(Step, Bool, s => Step.cells(s, Seen.cells(r0)), Step.of(z), Step.cell{c2}, es))) : {Seen.cells(Em.Ins.seen(c2, U32.inc(n0), Em.Seen.cell(r0))) == _ : Bool};
      Equal.trans(Bool, Seen.cells(Em.Ins.seen(c2, U32.inc(n0), Em.Seen.cell(r0))), Cells(c2, Seen.cells(Em.Seen.cell(r0))), Cells(c2, True{}), ih(U32.inc(n0), Em.Seen.cell(r0)), Equal.cong(Bool, Bool, b => Cells(c2, b), Seen.cells(Em.Seen.cell(r0)), True{}, cell.cells(r0))))),
    ~(+z => +h => +k => +es => ihh => ihk => +n0 => +r0 =>
      (%Equal.sym(Em.Seen, Em.Ins.seen(z, n0, r0), Em.Ins.seen(k, n0, Em.Ins.seen(h, n0, r0)), Equal.trans(Em.Seen, Em.Ins.seen(z, n0, r0), Step.seen(Step.of(z), n0, r0), Em.Ins.seen(k, n0, Em.Ins.seen(h, n0, r0)), step.seen(z, n0, r0), Equal.cong(Step, Em.Seen, s => Step.seen(s, n0, r0), Step.of(z), Step.if{h, k}, es))) : {Seen.cells(_) == Cells(z, Seen.cells(r0)) : Bool};
      %Equal.sym(Bool, Cells(z, Seen.cells(r0)), Cells(k, Cells(h, Seen.cells(r0))), Equal.trans(Bool, Cells(z, Seen.cells(r0)), Step.cells(Step.of(z), Seen.cells(r0)), Cells(k, Cells(h, Seen.cells(r0))), step.cells(z, Seen.cells(r0)), Equal.cong(Step, Bool, s => Step.cells(s, Seen.cells(r0)), Step.of(z), Step.if{h, k}, es))) : {Seen.cells(Em.Ins.seen(k, n0, Em.Ins.seen(h, n0, r0))) == _ : Bool};
      Equal.trans(Bool, Seen.cells(Em.Ins.seen(k, n0, Em.Ins.seen(h, n0, r0))), Cells(k, Seen.cells(Em.Ins.seen(h, n0, r0))), Cells(k, Cells(h, Seen.cells(r0))), ihk(n0, Em.Ins.seen(h, n0, r0)), Equal.cong(Bool, Bool, b => Cells(k, b), Seen.cells(Em.Ins.seen(h, n0, r0)), Cells(h, Seen.cells(r0)), ihh(n0, r0))))),
    ~(+z => +es => +n0 => +r0 =>
      (%Equal.sym(Em.Seen, Em.Ins.seen(z, n0, r0), Em.Seen.with(r0, n0), Equal.trans(Em.Seen, Em.Ins.seen(z, n0, r0), Step.seen(Step.of(z), n0, r0), Em.Seen.with(r0, n0), step.seen(z, n0, r0), Equal.cong(Step, Em.Seen, s => Step.seen(s, n0, r0), Step.of(z), Step.tail{}, es))) : {Seen.cells(_) == Cells(z, Seen.cells(r0)) : Bool};
      %Equal.sym(Bool, Cells(z, Seen.cells(r0)), Seen.cells(r0), Equal.trans(Bool, Cells(z, Seen.cells(r0)), Step.cells(Step.of(z), Seen.cells(r0)), Seen.cells(r0), step.cells(z, Seen.cells(r0)), Equal.cong(Step, Bool, s => Step.cells(s, Seen.cells(r0)), Step.of(z), Step.tail{}, es))) : {Seen.cells(Em.Seen.with(r0, n0)) == _ : Bool};
      with.cells(r0, n0))),
    c)(n, r)

# Bounds
# ------

def max.l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n +c: K.le.of_zero(c)
    case 1n++p 0n: K.le.refl(1n+p)
    case 1n+p 1n+q: max.l(p, q)

def max.r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n +c: K.le.refl(c)
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: max.r(p, q)

def max.le(a: Nat, b: Nat, x: Nat, h: {Nat.is_le(a, x) == True{} : Bool}, g: {Nat.is_le(b, x) == True{} : Bool}) -> {Nat.is_le(Nat.max(a, b), x) == True{} : Bool}:
  match a b x:
    case 0n _ _: g
    case 1n+_ 0n _: h
    case 1n++p 1n++q 0n: K.ff({Nat.is_le(Nat.max(1n+p, 1n+q), 0n) == True{} : Bool}, h)
    case 1n+p 1n+q 1n+y: max.le(p, q, y, h, g)

def eq.last(+c: Nt.Ins, +s: Step, +n: Nat, +m: Nat, es: {Step.of(c) == s : Step}) -> {Last(c, n, m) == Step.last(s, n, m) : Nat}:
  Equal.trans(Nat, Last(c, n, m), Step.last(Step.of(c), n, m), Step.last(s, n, m), step.last(c, n, m), Equal.cong(Step, Nat, q => Step.last(q, n, m), Step.of(c), s, es))

def eq.cells(+c: Nt.Ins, +s: Step, +b: Bool, es: {Step.of(c) == s : Step}) -> {Cells(c, b) == Step.cells(s, b) : Bool}:
  Equal.trans(Bool, Cells(c, b), Step.cells(Step.of(c), b), Step.cells(s, b), step.cells(c, b), Equal.cong(Step, Bool, q => Step.cells(q, b), Step.of(c), s, es))

def eq.seen(+c: Nt.Ins, +s: Step, +n: U32, +r: Em.Seen, es: {Step.of(c) == s : Step}) -> {Em.Ins.seen(c, n, r) == Step.seen(s, n, r) : Em.Seen}:
  Equal.trans(Em.Seen, Em.Ins.seen(c, n, r), Step.seen(Step.of(c), n, r), Step.seen(s, n, r), step.seen(c, n, r), Equal.cong(Step, Em.Seen, q => Step.seen(q, n, r), Step.of(c), s, es))

def eq.binds(+c: Nt.Ins, +s: Step, es: {Step.of(c) == s : Step}) -> {Co.Ins.binds(c) == Step.binds(s) : Nat}:
  Equal.trans(Nat, Co.Ins.binds(c), Step.binds(Step.of(c)), Step.binds(s), step.binds(c), Equal.cong(Step, Nat, Step.binds, Step.of(c), s, es))

def eq.room(+c: Nt.Ins, +s: Step, +n: Nat, +l: Ad.Lim, +hp: Bool, es: {Step.of(c) == s : Step}) -> {Co.Ins.room(c, n, l, hp) == Step.room(s, n, l, hp) : Bool}:
  Equal.trans(Bool, Co.Ins.room(c, n, l, hp), Step.room(Step.of(c), n, l, hp), Step.room(s, n, l, hp), step.room(c, n, l, hp), Equal.cong(Step, Bool, q => Step.room(q, n, l, hp), Step.of(c), s, es))

# n and m are no more than Last
def last.n(c: Nt.Ins, +n: Nat, +m: Nat) -> {Nat.is_le(n, Last(c, n, m)) == True{} : Bool}:
  step.ind(~(z => @+n0: Nat -> @+m0: Nat -> {Nat.is_le(n0, Last(z, n0, m0)) == True{} : Bool}),
    ~(+z => +c2 => +es => ih => +n0 => +m0 => (%Equal.sym(Nat, Last(z, n0, m0), Last(c2, n0, m0), eq.last(z, Step.s0{c2}, n0, m0, es)) : {Nat.is_le(n0, _) == True{} : Bool}; ih(n0, m0))),
    ~(+z => +c2 => +es => ih => +n0 => +m0 => (%Equal.sym(Nat, Last(z, n0, m0), Last(c2, 1n+n0, m0), eq.last(z, Step.s1{c2}, n0, m0, es)) : {Nat.is_le(n0, _) == True{} : Bool}; K.le.trans(n0, 1n+n0, Last(c2, 1n+n0, m0), K.le.succ(n0, n0, K.le.refl(n0)), ih(1n+n0, m0)))),
    ~(+z => +c2 => +es => ih => +n0 => +m0 => (%Equal.sym(Nat, Last(z, n0, m0), Last(c2, 1n+n0, m0), eq.last(z, Step.cell{c2}, n0, m0, es)) : {Nat.is_le(n0, _) == True{} : Bool}; K.le.trans(n0, 1n+n0, Last(c2, 1n+n0, m0), K.le.succ(n0, n0, K.le.refl(n0)), ih(1n+n0, m0)))),
    ~(+z => +h => +k => +es => _ => ihk => +n0 => +m0 => (%Equal.sym(Nat, Last(z, n0, m0), Last(k, n0, Last(h, n0, m0)), eq.last(z, Step.if{h, k}, n0, m0, es)) : {Nat.is_le(n0, _) == True{} : Bool}; ihk(n0, Last(h, n0, m0)))),
    ~(+z => +es => +n0 => +m0 => (%Equal.sym(Nat, Last(z, n0, m0), Nat.max(n0, m0), eq.last(z, Step.tail{}, n0, m0, es)) : {Nat.is_le(n0, _) == True{} : Bool}; max.l(n0, m0))),
    c)(n, m)

def last.m(c: Nt.Ins, +n: Nat, +m: Nat) -> {Nat.is_le(m, Last(c, n, m)) == True{} : Bool}:
  step.ind(~(z => @+n0: Nat -> @+m0: Nat -> {Nat.is_le(m0, Last(z, n0, m0)) == True{} : Bool}),
    ~(+z => +c2 => +es => ih => +n0 => +m0 => (%Equal.sym(Nat, Last(z, n0, m0), Last(c2, n0, m0), eq.last(z, Step.s0{c2}, n0, m0, es)) : {Nat.is_le(m0, _) == True{} : Bool}; ih(n0, m0))),
    ~(+z => +c2 => +es => ih => +n0 => +m0 => (%Equal.sym(Nat, Last(z, n0, m0), Last(c2, 1n+n0, m0), eq.last(z, Step.s1{c2}, n0, m0, es)) : {Nat.is_le(m0, _) == True{} : Bool}; ih(1n+n0, m0))),
    ~(+z => +c2 => +es => ih => +n0 => +m0 => (%Equal.sym(Nat, Last(z, n0, m0), Last(c2, 1n+n0, m0), eq.last(z, Step.cell{c2}, n0, m0, es)) : {Nat.is_le(m0, _) == True{} : Bool}; ih(1n+n0, m0))),
    ~(+z => +h => +k => +es => ihh => ihk => +n0 => +m0 => (%Equal.sym(Nat, Last(z, n0, m0), Last(k, n0, Last(h, n0, m0)), eq.last(z, Step.if{h, k}, n0, m0, es)) : {Nat.is_le(m0, _) == True{} : Bool}; K.le.trans(m0, Last(h, n0, m0), Last(k, n0, Last(h, n0, m0)), ihh(n0, m0), ihk(n0, Last(h, n0, m0))))),
    ~(+z => +es => +n0 => +m0 => (%Equal.sym(Nat, Last(z, n0, m0), Nat.max(n0, m0), eq.last(z, Step.tail{}, n0, m0, es)) : {Nat.is_le(m0, _) == True{} : Bool}; max.r(n0, m0))),
    c)(n, m)

# it is no more than x, when n with the locals that c binds is, and m
def bind.le(-c: Nt.Ins, +b: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(Nat.add(1n+b, n), x) == True{} : Bool}) -> {Nat.is_le(Nat.add(b, 1n+n), x) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(b, 1n+n), 1n+Nat.add(b, n), K.add.succ(b, n)) : {Nat.is_le(_, x) == True{} : Bool}
  h

def left.le(+a: Nat, +b: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(Nat.add(Nat.add(a, b), n), x) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, n), x) == True{} : Bool}:
  K.le.trans(Nat.add(a, n), Nat.add(Nat.add(a, b), n), x, (%K.add.comm(n, a) : {Nat.is_le(_, Nat.add(Nat.add(a, b), n)) == True{} : Bool}; %K.add.comm(n, Nat.add(a, b)) : {Nat.is_le(Nat.add(n, a), _) == True{} : Bool};
    K.le.mono(n, a, Nat.add(a, b), K.le.add(a, b)) : {Nat.is_le(Nat.add(a, n), Nat.add(Nat.add(a, b), n)) == True{} : Bool}), h)

def right.le(+a: Nat, +b: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(Nat.add(Nat.add(a, b), n), x) == True{} : Bool}) -> {Nat.is_le(Nat.add(b, n), x) == True{} : Bool}:
  left.le(b, a, n, x, (%K.add.comm(a, b) : {Nat.is_le(Nat.add(_, n), x) == True{} : Bool}; h : {Nat.is_le(Nat.add(Nat.add(b, a), n), x) == True{} : Bool}))

def last.le(c: Nt.Ins, +n: Nat, +m: Nat, +x: Nat, +e: {Nat.is_le(Nat.add(Co.Ins.binds(c), n), x) == True{} : Bool}, +g: {Nat.is_le(m, x) == True{} : Bool}) -> {Nat.is_le(Last(c, n, m), x) == True{} : Bool}:
  match c:
    case Nt.Ins.let{_, +c2}: last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.call{_, _, +c2}: last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}: last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.grow{_, +c2}: last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.flat_get{_, +c2}: last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.flat_grow{_, +c2}: last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.cell{_, _, +c2}: last.le(c2, 1n+n, m, x, bind.le(c2, Co.Ins.binds(c2), n, x, e), g)
    case Nt.Ins.store{_, _, _, +c2}: last.le(c2, n, m, x, e, g)
    case Nt.Ins.set{_, _, +c2}: last.le(c2, n, m, x, e, g)
    case Nt.Ins.put{_, _, _, +c2}: last.le(c2, n, m, x, e, g)
    case Nt.Ins.flat_set{_, _, +c2}: last.le(c2, n, m, x, e, g)
    case Nt.Ins.if{_, _, _, +h, +k}: last.le(k, n, Last(h, n, m), x, right.le(Co.Ins.binds(h), Co.Ins.binds(k), n, x, e), last.le(h, n, m, x, left.le(Co.Ins.binds(h), Co.Ins.binds(k), n, x, e), g))
    case Nt.Ins.jump{_, _}: max.le(n, m, x, e, g)
    case Nt.Ins.goto{_, _}: max.le(n, m, x, e, g)
    case Nt.Ins.ret{_}: max.le(n, m, x, e, g)
    case Nt.Ins.trap{}: max.le(n, m, x, e, g)

# Numbers
# -------

def max.lt(x: Nat, y: Nat, e: {Nat.is_lt(x, y) == True{} : Bool}) -> {y == Nat.max(x, y) : Nat}:
  match x y:
    case 0n _: {==}
    case 1n++p 0n: K.ff({0n == Nat.max(1n+p, 0n) : Nat}, e)
    case 1n++p 1n++q: Equal.cong(Nat, Nat, n => 1n+n, q, Nat.max(p, q), max.lt(p, q, e))

def max.ge(x: Nat, y: Nat, e: {Nat.is_lt(x, y) == False{} : Bool}) -> {x == Nat.max(x, y) : Nat}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n++q: K.ft({0n == Nat.max(0n, 1n+q) : Nat}, e)
    case 1n+_ 0n: {==}
    case 1n++p 1n++q: Equal.cong(Nat, Nat, n => 1n+n, p, Nat.max(p, q), max.ge(p, q, e))

def pick.max(b: Bool, +x: Nat, +y: Nat, e: {Nat.is_lt(x, y) == b : Bool}) -> {Bool.pick(U32, b, U32{N.from(32n, y)}, U32{N.from(32n, x)}) == U32{N.from(32n, Nat.max(x, y))} : U32}:
  match b:
    case True{}: Equal.cong(Nat, U32, n => U32{N.from(32n, n)}, y, Nat.max(x, y), max.lt(x, y, e))
    case False{}: Equal.cong(Nat, U32, n => U32{N.from(32n, n)}, x, Nat.max(x, y), max.ge(x, y, e))

def max(+x: Nat, +y: Nat, +hx: {N.fits(32n, x) == True{} : Bool}, +hy: {N.fits(32n, y) == True{} : Bool}) -> {U32.max(U32.from_nat(x), U32.from_nat(y)) == U32.from_nat(Nat.max(x, y)) : U32}:
  %Equal.sym(U32, U32.from_nat(x), U32{N.from(32n, x)}, N.u32.from(x)) : {U32.max(_, U32.from_nat(y)) == U32.from_nat(Nat.max(x, y)) : U32}
  %Equal.sym(U32, U32.from_nat(y), U32{N.from(32n, y)}, N.u32.from(y)) : {U32.max(U32{N.from(32n, x)}, _) == U32.from_nat(Nat.max(x, y)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.max(x, y)), U32{N.from(32n, Nat.max(x, y))}, N.u32.from(Nat.max(x, y))) : {U32.max(U32{N.from(32n, x)}, U32{N.from(32n, y)}) == _ : U32}
  %Equal.sym(Cmp, Word.cmp(32n, N.from(32n, x), N.from(32n, y)), Nat.cmp(x, y), Q.cmp(32n, x, y, hx, hy)) :
    {Bool.pick(U32, Cmp.is_lt(_), U32{N.from(32n, y)}, U32{N.from(32n, x)}) == U32{N.from(32n, Nat.max(x, y))} : U32}
  pick.max(Nat.is_lt(x, y), x, y, {==})

def Count.P(z: Nt.Ins) -> Type:
  @+n0: Nat -> @+m0: Nat -> @+b0: Bool -> @+x0: Nat -> @+e0: {Nat.is_le(Nat.add(Co.Ins.binds(z), n0), x0) == True{} : Bool} -> @+g0: {Nat.is_le(m0, x0) == True{} : Bool} -> @+f0: {N.fits(32n, x0) == True{} : Bool} ->
    {Em.Ins.seen(z, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}) == Em.Seen{U32.from_nat(Last(z, n0, m0)), Cells(z, b0)} : Em.Seen}

def count.s0(+z: Nt.Ins, +c2: Nt.Ins, +es: {Step.of(z) == Step.s0{c2} : Step}, ih: Count.P(c2)) -> Count.P(z):
  +n0 => +m0 => +b0 => +x0 => +e0 => +g0 => +f0 =>
    (%Equal.sym(Em.Seen, Em.Ins.seen(z, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}), Em.Ins.seen(c2, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}), eq.seen(z, Step.s0{c2}, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}, es)) : {_ == Em.Seen{U32.from_nat(Last(z, n0, m0)), Cells(z, b0)} : Em.Seen};
    %Equal.sym(Nat, Last(z, n0, m0), Last(c2, n0, m0), eq.last(z, Step.s0{c2}, n0, m0, es)) : {Em.Ins.seen(c2, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}) == Em.Seen{U32.from_nat(_), Cells(z, b0)} : Em.Seen};
    %Equal.sym(Bool, Cells(z, b0), Cells(c2, b0), eq.cells(z, Step.s0{c2}, b0, es)) : {Em.Ins.seen(c2, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}) == Em.Seen{U32.from_nat(Last(c2, n0, m0)), _} : Em.Seen};
    ih(n0, m0, b0, x0, (%eq.binds(z, Step.s0{c2}, es) : {Nat.is_le(Nat.add(_, n0), x0) == True{} : Bool}; e0), g0, f0))

def count.s1(+z: Nt.Ins, +c2: Nt.Ins, +es: {Step.of(z) == Step.s1{c2} : Step}, ih: Count.P(c2)) -> Count.P(z):
  +n0 => +m0 => +b0 => +x0 => +e0 => +g0 => +f0 =>
    (%Equal.sym(Em.Seen, Em.Ins.seen(z, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}), Em.Ins.seen(c2, U32.inc(U32.from_nat(n0)), Em.Seen{U32.from_nat(m0), b0}), eq.seen(z, Step.s1{c2}, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}, es)) : {_ == Em.Seen{U32.from_nat(Last(z, n0, m0)), Cells(z, b0)} : Em.Seen};
    %Equal.sym(Nat, Last(z, n0, m0), Last(c2, 1n+n0, m0), eq.last(z, Step.s1{c2}, n0, m0, es)) : {Em.Ins.seen(c2, U32.inc(U32.from_nat(n0)), Em.Seen{U32.from_nat(m0), b0}) == Em.Seen{U32.from_nat(_), Cells(z, b0)} : Em.Seen};
    %Equal.sym(Bool, Cells(z, b0), Cells(c2, b0), eq.cells(z, Step.s1{c2}, b0, es)) : {Em.Ins.seen(c2, U32.inc(U32.from_nat(n0)), Em.Seen{U32.from_nat(m0), b0}) == Em.Seen{U32.from_nat(Last(c2, 1n+n0, m0)), _} : Em.Seen};
    ih(1n+n0, m0, b0, x0, bind.le(c2, Co.Ins.binds(c2), n0, x0, (%eq.binds(z, Step.s1{c2}, es) : {Nat.is_le(Nat.add(_, n0), x0) == True{} : Bool}; e0)), g0, f0))

def count.cell(+z: Nt.Ins, +c2: Nt.Ins, +es: {Step.of(z) == Step.cell{c2} : Step}, ih: Count.P(c2)) -> Count.P(z):
  +n0 => +m0 => +b0 => +x0 => +e0 => +g0 => +f0 =>
    (%Equal.sym(Em.Seen, Em.Ins.seen(z, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}), Em.Ins.seen(c2, U32.inc(U32.from_nat(n0)), Em.Seen{U32.from_nat(m0), True{}}), eq.seen(z, Step.cell{c2}, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}, es)) : {_ == Em.Seen{U32.from_nat(Last(z, n0, m0)), Cells(z, b0)} : Em.Seen};
    %Equal.sym(Nat, Last(z, n0, m0), Last(c2, 1n+n0, m0), eq.last(z, Step.cell{c2}, n0, m0, es)) : {Em.Ins.seen(c2, U32.inc(U32.from_nat(n0)), Em.Seen{U32.from_nat(m0), True{}}) == Em.Seen{U32.from_nat(_), Cells(z, b0)} : Em.Seen};
    %Equal.sym(Bool, Cells(z, b0), Cells(c2, True{}), eq.cells(z, Step.cell{c2}, b0, es)) : {Em.Ins.seen(c2, U32.inc(U32.from_nat(n0)), Em.Seen{U32.from_nat(m0), True{}}) == Em.Seen{U32.from_nat(Last(c2, 1n+n0, m0)), _} : Em.Seen};
    ih(1n+n0, m0, True{}, x0, bind.le(c2, Co.Ins.binds(c2), n0, x0, (%eq.binds(z, Step.cell{c2}, es) : {Nat.is_le(Nat.add(_, n0), x0) == True{} : Bool}; e0)), g0, f0))

def count.if(+z: Nt.Ins, +h: Nt.Ins, +k: Nt.Ins, +es: {Step.of(z) == Step.if{h, k} : Step}, ihh: Count.P(h), ihk: Count.P(k)) -> Count.P(z):
  +n0 => +m0 => +b0 => +x0 => +e0 => +g0 => +f0 =>
    (+eb = {(%eq.binds(z, Step.if{h, k}, es) : {Nat.is_le(Nat.add(_, n0), x0) == True{} : Bool}; e0) : {Nat.is_le(Nat.add(Nat.add(Co.Ins.binds(h), Co.Ins.binds(k)), n0), x0) == True{} : Bool}};
    %Equal.sym(Em.Seen, Em.Ins.seen(z, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}), Em.Ins.seen(k, U32.from_nat(n0), Em.Ins.seen(h, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0})), eq.seen(z, Step.if{h, k}, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}, es)) : {_ == Em.Seen{U32.from_nat(Last(z, n0, m0)), Cells(z, b0)} : Em.Seen};
    %Equal.sym(Nat, Last(z, n0, m0), Last(k, n0, Last(h, n0, m0)), eq.last(z, Step.if{h, k}, n0, m0, es)) : {Em.Ins.seen(k, U32.from_nat(n0), Em.Ins.seen(h, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0})) == Em.Seen{U32.from_nat(_), Cells(z, b0)} : Em.Seen};
    %Equal.sym(Bool, Cells(z, b0), Cells(k, Cells(h, b0)), eq.cells(z, Step.if{h, k}, b0, es)) : {Em.Ins.seen(k, U32.from_nat(n0), Em.Ins.seen(h, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0})) == Em.Seen{U32.from_nat(Last(k, n0, Last(h, n0, m0))), _} : Em.Seen};
    Equal.trans(Em.Seen, Em.Ins.seen(k, U32.from_nat(n0), Em.Ins.seen(h, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0})), Em.Ins.seen(k, U32.from_nat(n0), Em.Seen{U32.from_nat(Last(h, n0, m0)), Cells(h, b0)}), Em.Seen{U32.from_nat(Last(k, n0, Last(h, n0, m0))), Cells(k, Cells(h, b0))},
      Equal.cong(Em.Seen, Em.Seen, r => Em.Ins.seen(k, U32.from_nat(n0), r), Em.Ins.seen(h, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}), Em.Seen{U32.from_nat(Last(h, n0, m0)), Cells(h, b0)}, ihh(n0, m0, b0, x0, left.le(Co.Ins.binds(h), Co.Ins.binds(k), n0, x0, eb), g0, f0)),
      ihk(n0, Last(h, n0, m0), Cells(h, b0), x0, right.le(Co.Ins.binds(h), Co.Ins.binds(k), n0, x0, eb), last.le(h, n0, m0, x0, left.le(Co.Ins.binds(h), Co.Ins.binds(k), n0, x0, eb), g0), f0)))

def count.tail(+z: Nt.Ins, +es: {Step.of(z) == Step.tail{} : Step}) -> Count.P(z):
  +n0 => +m0 => +b0 => +x0 => +e0 => +g0 => +f0 =>
    (+en = {(%eq.binds(z, Step.tail{}, es) : {Nat.is_le(Nat.add(_, n0), x0) == True{} : Bool}; e0) : {Nat.is_le(n0, x0) == True{} : Bool}};
    %Equal.sym(Em.Seen, Em.Ins.seen(z, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}), Em.Seen{U32.max(U32.from_nat(n0), U32.from_nat(m0)), b0}, eq.seen(z, Step.tail{}, U32.from_nat(n0), Em.Seen{U32.from_nat(m0), b0}, es)) : {_ == Em.Seen{U32.from_nat(Last(z, n0, m0)), Cells(z, b0)} : Em.Seen};
    %Equal.sym(Nat, Last(z, n0, m0), Nat.max(n0, m0), eq.last(z, Step.tail{}, n0, m0, es)) : {Em.Seen{U32.max(U32.from_nat(n0), U32.from_nat(m0)), b0} == Em.Seen{U32.from_nat(_), Cells(z, b0)} : Em.Seen};
    %Equal.sym(Bool, Cells(z, b0), b0, eq.cells(z, Step.tail{}, b0, es)) : {Em.Seen{U32.max(U32.from_nat(n0), U32.from_nat(m0)), b0} == Em.Seen{U32.from_nat(Nat.max(n0, m0)), _} : Em.Seen};
    Equal.cong(U32, Em.Seen, u => Em.Seen{u, b0}, U32.max(U32.from_nat(n0), U32.from_nat(m0)), U32.from_nat(Nat.max(n0, m0)), max(n0, m0, N.fits.le(32n, n0, x0, en, f0), N.fits.le(32n, m0, x0, g0, f0))))

# what Emit counts
def count(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +x: Nat, +e: {Nat.is_le(Nat.add(Co.Ins.binds(c), n), x) == True{} : Bool}, +g: {Nat.is_le(m, x) == True{} : Bool}, +f: {N.fits(32n, x) == True{} : Bool}) ->
  {Em.Ins.seen(c, U32.from_nat(n), Em.Seen{U32.from_nat(m), b}) == Em.Seen{U32.from_nat(Last(c, n, m)), Cells(c, b)} : Em.Seen}:
  step.ind(~Count.P, ~count.s0, ~count.s1, ~count.cell, ~count.if, ~count.tail, c)(n, m, b, x, e, g, f)

# Room
# ----

# a code that makes cells has the register hp in a local
def Imp(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def cells.t(c: Nt.Ins) -> {Cells(c, True{}) == True{} : Bool}:
  step.ind(~(z => {Cells(z, True{}) == True{} : Bool}),
    ~(+z => +c2 => +es => ih => (%Equal.sym(Bool, Cells(z, True{}), Cells(c2, True{}), eq.cells(z, Step.s0{c2}, True{}, es)) : {_ == True{} : Bool}; ih)),
    ~(+z => +c2 => +es => ih => (%Equal.sym(Bool, Cells(z, True{}), Cells(c2, True{}), eq.cells(z, Step.s1{c2}, True{}, es)) : {_ == True{} : Bool}; ih)),
    ~(+z => +c2 => +es => ih => (%Equal.sym(Bool, Cells(z, True{}), Cells(c2, True{}), eq.cells(z, Step.cell{c2}, True{}, es)) : {_ == True{} : Bool}; ih)),
    ~(+z => +h => +k => +es => ihh => ihk => (%Equal.sym(Bool, Cells(z, True{}), Cells(k, Cells(h, True{})), eq.cells(z, Step.if{h, k}, True{}, es)) : {_ == True{} : Bool}; Equal.trans(Bool, Cells(k, Cells(h, True{})), Cells(k, True{}), True{}, Equal.cong(Bool, Bool, b => Cells(k, b), Cells(h, True{}), True{}, ihh), ihk))),
    ~(+z => +es => eq.cells(z, Step.tail{}, True{}, es)),
    c)

def imp.first(b: Bool, +c: Nt.Ins, -l: Bool, h: {Imp(Cells(c, b), l) == True{} : Bool}) -> {Imp(b, l) == True{} : Bool}:
  match b:
    case True{}:
      %cells.t(c) : {Imp(_, l) == True{} : Bool}
      h
    case False{}: {==}

def imp.t(+c: Nt.Ins, -l: Bool, h: {Imp(Cells(c, True{}), l) == True{} : Bool}) -> {l == True{} : Bool}:
  imp.first(True{}, c, l, h)

def below(+n: Nat, +l: Nat, +k: Nat, e: {Nat.is_le(1n+n, l) == True{} : Bool}, h: {Nat.is_le(l, k) == True{} : Bool}) -> {Nat.is_lt(n, k) == True{} : Bool}:
  K.lt.le.lt(n, l, k, K.le.lt(n, l, e), h)

# each local that c binds is below k, when Last is not above it
def room(c: Nt.Ins, +n: Nat, +m: Nat, +b: Bool, +k: Nat, +l: Bool, +e: {Nat.is_le(Last(c, n, m), k) == True{} : Bool}, +g: {Imp(Cells(c, b), l) == True{} : Bool}) -> {Co.Ins.room(c, n, Ad.Lim.at{k}, l) == True{} : Bool}:
  step.ind(~(z => @+n0: Nat -> @+m0: Nat -> @+b0: Bool -> @+k0: Nat -> @+l0: Bool -> @+e0: {Nat.is_le(Last(z, n0, m0), k0) == True{} : Bool} -> @+g0: {Imp(Cells(z, b0), l0) == True{} : Bool} -> {Co.Ins.room(z, n0, Ad.Lim.at{k0}, l0) == True{} : Bool}),
    ~(+z => +c2 => +es => ih => +n0 => +m0 => +b0 => +k0 => +l0 => +e0 => +g0 =>
      (%Equal.sym(Bool, Co.Ins.room(z, n0, Ad.Lim.at{k0}, l0), Co.Ins.room(c2, n0, Ad.Lim.at{k0}, l0), eq.room(z, Step.s0{c2}, n0, Ad.Lim.at{k0}, l0, es)) : {_ == True{} : Bool};
      ih(n0, m0, b0, k0, l0, (%eq.last(z, Step.s0{c2}, n0, m0, es) : {Nat.is_le(_, k0) == True{} : Bool}; e0), (%eq.cells(z, Step.s0{c2}, b0, es) : {Imp(_, l0) == True{} : Bool}; g0)))),
    ~(+z => +c2 => +es => ih => +n0 => +m0 => +b0 => +k0 => +l0 => +e0 => +g0 =>
      (+el = {(%eq.last(z, Step.s1{c2}, n0, m0, es) : {Nat.is_le(_, k0) == True{} : Bool}; e0) : {Nat.is_le(Last(c2, 1n+n0, m0), k0) == True{} : Bool}};
      +ec = {(%eq.cells(z, Step.s1{c2}, b0, es) : {Imp(_, l0) == True{} : Bool}; g0) : {Imp(Cells(c2, b0), l0) == True{} : Bool}};
      %Equal.sym(Bool, Co.Ins.room(z, n0, Ad.Lim.at{k0}, l0), Nat.is_lt(n0, k0) && Co.Ins.room(c2, 1n+n0, Ad.Lim.at{k0}, l0), eq.room(z, Step.s1{c2}, n0, Ad.Lim.at{k0}, l0, es)) : {_ == True{} : Bool};
      K.and.i(Nat.is_lt(n0, k0), Co.Ins.room(c2, 1n+n0, Ad.Lim.at{k0}, l0), below(n0, Last(c2, 1n+n0, m0), k0, last.n(c2, 1n+n0, m0), el), ih(1n+n0, m0, b0, k0, l0, el, ec)))),
    ~(+z => +c2 => +es => ih => +n0 => +m0 => +b0 => +k0 => +l0 => +e0 => +g0 =>
      (+el = {(%eq.last(z, Step.cell{c2}, n0, m0, es) : {Nat.is_le(_, k0) == True{} : Bool}; e0) : {Nat.is_le(Last(c2, 1n+n0, m0), k0) == True{} : Bool}};
      +ec = {(%eq.cells(z, Step.cell{c2}, b0, es) : {Imp(_, l0) == True{} : Bool}; g0) : {Imp(Cells(c2, True{}), l0) == True{} : Bool}};
      %Equal.sym(Bool, Co.Ins.room(z, n0, Ad.Lim.at{k0}, l0), l0 && (Nat.is_lt(n0, k0) && Co.Ins.room(c2, 1n+n0, Ad.Lim.at{k0}, l0)), eq.room(z, Step.cell{c2}, n0, Ad.Lim.at{k0}, l0, es)) : {_ == True{} : Bool};
      K.and.i(l0, Nat.is_lt(n0, k0) && Co.Ins.room(c2, 1n+n0, Ad.Lim.at{k0}, l0), imp.t(c2, l0, ec), K.and.i(Nat.is_lt(n0, k0), Co.Ins.room(c2, 1n+n0, Ad.Lim.at{k0}, l0), below(n0, Last(c2, 1n+n0, m0), k0, last.n(c2, 1n+n0, m0), el), ih(1n+n0, m0, True{}, k0, l0, el, ec))))),
    ~(+z => +h => +k1 => +es => ihh => ihk => +n0 => +m0 => +b0 => +k0 => +l0 => +e0 => +g0 =>
      (+el = {(%eq.last(z, Step.if{h, k1}, n0, m0, es) : {Nat.is_le(_, k0) == True{} : Bool}; e0) : {Nat.is_le(Last(k1, n0, Last(h, n0, m0)), k0) == True{} : Bool}};
      +ec = {(%eq.cells(z, Step.if{h, k1}, b0, es) : {Imp(_, l0) == True{} : Bool}; g0) : {Imp(Cells(k1, Cells(h, b0)), l0) == True{} : Bool}};
      %Equal.sym(Bool, Co.Ins.room(z, n0, Ad.Lim.at{k0}, l0), Co.Ins.room(h, n0, Ad.Lim.at{k0}, l0) && Co.Ins.room(k1, n0, Ad.Lim.at{k0}, l0), eq.room(z, Step.if{h, k1}, n0, Ad.Lim.at{k0}, l0, es)) : {_ == True{} : Bool};
      K.and.i(Co.Ins.room(h, n0, Ad.Lim.at{k0}, l0), Co.Ins.room(k1, n0, Ad.Lim.at{k0}, l0), ihh(n0, m0, b0, k0, l0, K.le.trans(Last(h, n0, m0), Last(k1, n0, Last(h, n0, m0)), k0, last.m(k1, n0, Last(h, n0, m0)), el), imp.first(Cells(h, b0), k1, l0, ec)), ihk(n0, Last(h, n0, m0), Cells(h, b0), k0, l0, el, ec)))),
    ~(+z => +es => +n0 => +m0 => +b0 => +k0 => +l0 => _ => _ => eq.room(z, Step.tail{}, n0, Ad.Lim.at{k0}, l0, es)),
    c)(n, m, b, k, l, e, g)

# while nothing is known of their number
def free(c: Nt.Ins, +n: Nat, +b: Bool, +l: Bool, +g: {Imp(Cells(c, b), l) == True{} : Bool}) -> {Co.Ins.room(c, n, Ad.Lim.none{}, l) == True{} : Bool}:
  step.ind(~(z => @+n0: Nat -> @+b0: Bool -> @+l0: Bool -> @+g0: {Imp(Cells(z, b0), l0) == True{} : Bool} -> {Co.Ins.room(z, n0, Ad.Lim.none{}, l0) == True{} : Bool}),
    ~(+z => +c2 => +es => ih => +n0 => +b0 => +l0 => +g0 => (%Equal.sym(Bool, Co.Ins.room(z, n0, Ad.Lim.none{}, l0), Co.Ins.room(c2, n0, Ad.Lim.none{}, l0), eq.room(z, Step.s0{c2}, n0, Ad.Lim.none{}, l0, es)) : {_ == True{} : Bool}; ih(n0, b0, l0, (%eq.cells(z, Step.s0{c2}, b0, es) : {Imp(_, l0) == True{} : Bool}; g0)))),
    ~(+z => +c2 => +es => ih => +n0 => +b0 => +l0 => +g0 => (%Equal.sym(Bool, Co.Ins.room(z, n0, Ad.Lim.none{}, l0), Co.Ins.room(c2, 1n+n0, Ad.Lim.none{}, l0), eq.room(z, Step.s1{c2}, n0, Ad.Lim.none{}, l0, es)) : {_ == True{} : Bool}; ih(1n+n0, b0, l0, (%eq.cells(z, Step.s1{c2}, b0, es) : {Imp(_, l0) == True{} : Bool}; g0)))),
    ~(+z => +c2 => +es => ih => +n0 => +b0 => +l0 => +g0 =>
      (+ec = {(%eq.cells(z, Step.cell{c2}, b0, es) : {Imp(_, l0) == True{} : Bool}; g0) : {Imp(Cells(c2, True{}), l0) == True{} : Bool}};
      %Equal.sym(Bool, Co.Ins.room(z, n0, Ad.Lim.none{}, l0), l0 && Co.Ins.room(c2, 1n+n0, Ad.Lim.none{}, l0), eq.room(z, Step.cell{c2}, n0, Ad.Lim.none{}, l0, es)) : {_ == True{} : Bool};
      K.and.i(l0, Co.Ins.room(c2, 1n+n0, Ad.Lim.none{}, l0), imp.t(c2, l0, ec), ih(1n+n0, True{}, l0, ec)))),
    ~(+z => +h => +k => +es => ihh => ihk => +n0 => +b0 => +l0 => +g0 =>
      (+ec = {(%eq.cells(z, Step.if{h, k}, b0, es) : {Imp(_, l0) == True{} : Bool}; g0) : {Imp(Cells(k, Cells(h, b0)), l0) == True{} : Bool}};
      %Equal.sym(Bool, Co.Ins.room(z, n0, Ad.Lim.none{}, l0), Co.Ins.room(h, n0, Ad.Lim.none{}, l0) && Co.Ins.room(k, n0, Ad.Lim.none{}, l0), eq.room(z, Step.if{h, k}, n0, Ad.Lim.none{}, l0, es)) : {_ == True{} : Bool};
      K.and.i(Co.Ins.room(h, n0, Ad.Lim.none{}, l0), Co.Ins.room(k, n0, Ad.Lim.none{}, l0), ihh(n0, b0, l0, imp.first(Cells(h, b0), k, l0, ec)), ihk(n0, Cells(h, b0), l0, ec)))),
    ~(+z => +es => +n0 => +b0 => +l0 => _ => eq.room(z, Step.tail{}, n0, Ad.Lim.none{}, l0, es)),
    c)(n, b, l, g)
