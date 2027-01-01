# collector: what a word holds
# ============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M

# Cells
# -----

# where a cell of the words xs is that a pointer of the kind t to the address a holds
def Where(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat) -> Data:
  +n = Sp.Tree.count(xs)
  Sp.Alt(Sp.And(Sp.Spots.has(new, a, n), Sp.Holds.list(xs, m, new, old, a)),
    Sp.Alt(Sp.And(Sp.Spots.has(old, a, n), Sp.Holds.list(xs, m, Nil{}, Sp.Spots.gen(old, a), a)),
      Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, Sp.And({a == Rt.Bottom.frame() : Nat}, Sp.And({n == 2n : Nat}, Sp.Holds.leaves(xs, m, a))))))

def Cell.in(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat) -> Data:
  Sp.And({Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, Sp.And(Sp.Le(1n, Sp.Tree.count(xs)), Where(t, xs, m, new, old, a)))

# the word that holds a cell, and its cell
def cell.inv.go(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +u: Nt.Cell, +e: Bool, +a: Nat, +o: Bool,
  +h: {t == u : Nt.Cell}, g: {d == e : Bool}, c: Cell.in(u, xs, m, new, old, a)) ->
  Hp.Ex(Nat, b => Hp.Ex(Bool, ob => Sp.And({Nt.Wd.ptr{u, e, a, o} == Nt.Wd.ptr{t, d, b, ob} : Nt.Wd}, Cell.in(t, xs, m, new, old, b)))):
  (a, (o, ((%Equal.sym(Nt.Cell, t, u, h) : {Nt.Wd.ptr{u, e, a, o} == Nt.Wd.ptr{_, d, a, o} : Nt.Wd}; %Equal.sym(Bool, d, e, g) : {Nt.Wd.ptr{u, e, a, o} == Nt.Wd.ptr{u, _, a, o} : Nt.Wd}; {==}
      : {Nt.Wd.ptr{u, e, a, o} == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}),
    (%Equal.sym(Nt.Cell, t, u, h) : Cell.in(_, xs, m, new, old, a); c : Cell.in(t, xs, m, new, old, a)))))

def cell.inv(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, w: Nt.Wd, h: Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w)) ->
  Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Cell.in(t, xs, m, new, old, a)))):
  match w:
    case Nt.Wd.ptr{+u, +e, +a, +o}:
      (p, (q, c)) = h
      cell.inv.go(t, d, xs, m, new, old, u, e, a, o, p, q, c)
    case Nt.Wd.ctor{_}:
      match h:
    case Nt.Wd.odd{_}:
      match h:
    case Nt.Wd.lab{_}:
      match h:
    case Nt.Wd.rfl{}:
      match h:
    case Nt.Wd.opq{}:
      match h:
    case Nt.Wd.nil{}:
      match h:
    case Nt.Wd.nat{_}:
      match h:
    case Nt.Wd.word{_, _}:
      match h:
    case Nt.Wd.u32{_}:
      match h:
    case Nt.Wd.fun{_}:
      match h:
    case Nt.Wd.exp{_}:
      match h:
    case Nt.Wd.none{}:
      match h:
    case Nt.Wd.hdr{_, _}:
      match h:
    case Nt.Wd.fwd{_}:
      match h:
    case Nt.Wd.adr{_}:
      match h:
    case Nt.Wd.num{_}:
      match h:
    case Nt.Wd.slot{_, _}:
      match h:
    case Nt.Wd.raw{_}:
      match h:
    case Nt.Wd.flat{_, _}:
      match h:
    case Nt.Wd.arr{_, _, _, _}:
      match h:

def cell.out(-t: Nt.Cell, -d: Bool, -xs: Sp.Tree, -m: List<&2, Nt.Wd>, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, -a: Nat, -o: Bool, c: Cell.in(t, xs, m, new, old, a)) ->
  Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{t, d, a, o}):
  ({==}, ({==}, c))

def pointer.of(-t: Nt.Cell, -d: Bool, -xs: Sp.Tree, -m: List<&2, Nt.Wd>, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, -w: Nt.Wd,
  c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Cell.in(t, xs, m, new, old, a))))) -> Sigma<Nat, a => Sigma<Bool, o => {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}>>:
  (a, (o, (e, _))) = c
  (a, (o, e))

def Hp.pointer(t, d, xs, m, new, old, w, holds):
  pointer.of(t, d, xs, m, new, old, w, cell.inv(t, d, xs, m, new, old, w, holds))

# More cells
# ----------

def app(ks: List<&2, Sp.Spot>, ps: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  List.append(&2, Sp.Spot, ks, ps)

def has.app(ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +a: Nat, +k: Nat, h: Sp.Spots.has(ps, a, k)) -> Sp.Spots.has(app(ks, ps), a, k):
  match ks:
    case Nil{}:
      h
    case Con{Sp.Spot{+b, +j}, rest}:
      Inr{has.app(rest, ps, a, k, h)}

def has.more(+ps: List<&2, Sp.Spot>, +qs: List<&2, Sp.Spot>, more: Hp.Spots.more(ps, qs), +a: Nat, +k: Nat, h: Sp.Spots.has(ps, a, k)) -> Sp.Spots.has(qs, a, k):
  (+ks, e) = more
  %Equal.sym(List<&2, Sp.Spot>, qs, app(ks, ps), e) : Sp.Spots.has(_, a, k)
  has.app(ks, ps, a, k, h)

def more.refl(+ps: List<&2, Sp.Spot>) -> Hp.Spots.more(ps, ps):
  (Nil{}, {==})

def more.nil(+ps: List<&2, Sp.Spot>) -> Hp.Spots.more(Nil{}, ps):
  (ps, Equal.sym(List<&2, Sp.Spot>, app(ps, Nil{}), ps, K.app.nil(Sp.Spot, ps)))

def more.con(+p: Sp.Spot, +ps: List<&2, Sp.Spot>) -> Hp.Spots.more(ps, Con{p, ps}):
  ([p], {==})

def more.trans(+ps: List<&2, Sp.Spot>, +qs: List<&2, Sp.Spot>, +rs: List<&2, Sp.Spot>, a: Hp.Spots.more(ps, qs), b: Hp.Spots.more(qs, rs)) -> Hp.Spots.more(ps, rs):
  (+ks, e) = a
  (+js, f) = b
  (app(js, ks), (%Equal.sym(List<&2, Sp.Spot>, app(app(js, ks), ps), app(js, app(ks, ps)), K.app.assoc(Sp.Spot, js, ks, ps)) : {rs == _ : List<&2, Sp.Spot>}; %e : {rs == app(js, _) : List<&2, Sp.Spot>}; f
    : {rs == app(app(js, ks), ps) : List<&2, Sp.Spot>}))

# The same words
# --------------

def same.at(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, +k: Nat, same: Hp.Spots.same(ps, m, n), has: Sp.Spots.has(ps, a, k)) ->
  {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>}:
  match ps same has:
    case Nil{} _ _:
      match has:
    case Con{Sp.Spot{+b, +j}, _} Tuple{h, _} Inl{Tuple{e, f}}:
      %e : {Hp.Mem.words(k, n, _) == Hp.Mem.words(k, m, _) : List<&2, Nt.Wd>}
      %f : {Hp.Mem.words(_, n, b) == Hp.Mem.words(_, m, b) : List<&2, Nt.Wd>}
      h
    case Con{Sp.Spot{+b, +j}, rest} Tuple{_, t} Inr{g}:
      same.at(rest, m, n, a, k, t, g)

def same.refl(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>) -> Hp.Spots.same(ps, m, m):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Sp.Spot{_, _}, rest}:
      ({==}, same.refl(rest, m))

def same.app(ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, h: Hp.Spots.same(app(ks, ps), m, n)) -> Hp.Spots.same(ps, m, n):
  match ks:
    case Nil{}:
      h
    case Con{Sp.Spot{+b, +j}, rest}:
      (_, t) = h
      same.app(rest, ps, m, n, t)

def same.trans(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, a: Hp.Spots.same(ps, m, n), b: Hp.Spots.same(ps, n, o)) -> Hp.Spots.same(ps, m, o):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Sp.Spot{+c, +j}, rest}:
      (h, t) = a
      (g, u) = b
      (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(j, o, c), Hp.Mem.words(j, n, c), Hp.Mem.words(j, m, c), g, h), same.trans(rest, m, n, o, t, u))

def same.more(+ps: List<&2, Sp.Spot>, +qs: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, more: Hp.Spots.more(ps, qs), h: Hp.Spots.same(qs, m, n)) -> Hp.Spots.same(ps, m, n):
  (+ks, e) = more
  same.app(ks, ps, m, n, (%e : Hp.Spots.same(_, m, n); h : Hp.Spots.same(app(ks, ps), m, n)))

# The cells that are not young
# ---------------------------

def past.more(ps: List<&2, Sp.Spot>) -> Hp.Spots.more(Sp.Spots.past(ps), ps):
  match ps:
    case Nil{}:
      more.refl(Nil{})
    case Con{Sp.Spot{+b, 0n}, +rest}:
      more.con(Sp.Spot{b, 0n}, rest)
    case Con{Sp.Spot{+b, 1n+(+n)}, +rest}:
      more.trans(Sp.Spots.past(rest), rest, Con{Sp.Spot{b, 1n+n}, rest}, past.more(rest), more.con(Sp.Spot{b, 1n+n}, rest))

def pick.more(b: Bool, +ps: List<&2, Sp.Spot>) -> Hp.Spots.more(Bool.pick(List<&2, Sp.Spot>, b, Sp.Spots.past(ps), ps), ps):
  match b:
    case True{}:
      past.more(ps)
    case False{}:
      more.refl(ps)

def gen.more(+ps: List<&2, Sp.Spot>, +a: Nat) -> Hp.Spots.more(Sp.Spots.gen(ps, a), ps):
  pick.more(Sp.Spots.below(ps, a), ps)

def same.gen(+ps: List<&2, Sp.Spot>, +a: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, h: Hp.Spots.same(ps, m, n)) -> Hp.Spots.same(Sp.Spots.gen(ps, a), m, n):
  same.more(Sp.Spots.gen(ps, a), ps, m, n, gen.more(ps, a), h)

# with more cells, a cell may still point to all that it could point to
def gen.past(ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +a: Nat, h: {Sp.Spots.below(app(ks, ps), a) == True{} : Bool}) -> Hp.Spots.more(Sp.Spots.gen(ps, a), Sp.Spots.past(app(ks, ps))):
  match ks:
    case Nil{}:
      %Equal.sym(Bool, Sp.Spots.below(ps, a), True{}, h) : Hp.Spots.more(Bool.pick(List<&2, Sp.Spot>, _, Sp.Spots.past(ps), ps), Sp.Spots.past(ps))
      more.refl(Sp.Spots.past(ps))
    case Con{Sp.Spot{+b, 0n}, +rest}:
      more.trans(Sp.Spots.gen(ps, a), ps, app(rest, ps), gen.more(ps, a), (rest, {==}))
    case Con{Sp.Spot{_, 1n+_}, +rest}:
      gen.past(rest, ps, a, h)

def gen.pick(b: Bool, +ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +a: Nat, e: {Sp.Spots.below(app(ks, ps), a) == b : Bool}) -> Hp.Spots.more(Sp.Spots.gen(ps, a), Bool.pick(List<&2, Sp.Spot>, b, Sp.Spots.past(app(ks, ps)), app(ks, ps))):
  match b:
    case True{}:
      gen.past(ks, ps, a, e)
    case False{}:
      more.trans(Sp.Spots.gen(ps, a), ps, app(ks, ps), gen.more(ps, a), (ks, {==}))

def more.gen(+ps: List<&2, Sp.Spot>, +qs: List<&2, Sp.Spot>, more: Hp.Spots.more(ps, qs), +a: Nat) -> Hp.Spots.more(Sp.Spots.gen(ps, a), Sp.Spots.gen(qs, a)):
  (+ks, e) = more
  %Equal.sym(List<&2, Sp.Spot>, qs, app(ks, ps), e) : Hp.Spots.more(Sp.Spots.gen(ps, a), Sp.Spots.gen(_, a))
  gen.pick(Sp.Spots.below(app(ks, ps), a), ks, ps, a, {==})

# the first word, and the others
def words.first(k: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, some: Sp.Le(1n, k), h: {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>}) ->
  {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}:
  match k:
    case 0n:
      K.ff({Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}, some)
    case 1n+(+p):
      Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n+p, n, a), Hp.Mem.words(1n+p, m, a), h)

def tail(ws: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def words.rest(+p: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, h: {Hp.Mem.words(1n+p, n, a) == Hp.Mem.words(1n+p, m, a) : List<&2, Nt.Wd>}) ->
  {Hp.Mem.words(p, n, 1n+a) == Hp.Mem.words(p, m, 1n+a) : List<&2, Nt.Wd>}:
  Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => tail(ws), Hp.Mem.words(1n+p, n, a), Hp.Mem.words(1n+p, m, a), h)

def leaves.keep(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, +same: {Hp.Mem.words(Sp.Tree.count(xs), n, a) == Hp.Mem.words(Sp.Tree.count(xs), m, a) : List<&2, Nt.Wd>},
  h: Sp.Holds.leaves(xs, m, a)) -> Sp.Holds.leaves(xs, n, a):
  match xs:
    case Sp.Tree.nil{}:
      Unit{}
    case Sp.Tree.con{Sp.Tree.leaf{+w}, +rest}:
      (e, (no, t)) = h
      +k = Sp.Tree.count(rest)
      (Equal.trans(Nt.Wd, w, Nt.Mem.get(m, a), Nt.Mem.get(n, a), e, Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), words.first(1n+k, m, n, a, K.le.of_zero(k), same))),
        (no, leaves.keep(rest, m, n, 1n+a, words.rest(k, m, n, a, same), t)))
    case Sp.Tree.con{Sp.Tree.cell{_, _, _}, _}:
      match h:
    case Sp.Tree.con{Sp.Tree.nil{}, _}:
      match h:
    case Sp.Tree.con{Sp.Tree.con{_, _}, _}:
      match h:
    case Sp.Tree.leaf{_}:
      match h:
    case Sp.Tree.cell{_, _, _}:
      match h:

# Keeping
# -------

# the words of a list at p are the same
def Same(+x: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, p: Sp.At) -> Data:
  match p:
    case Sp.At.word{_}:
      Unit
    case Sp.At.list{+a}:
      {Hp.Mem.words(Sp.Tree.count(x), n, a) == Hp.Mem.words(Sp.Tree.count(x), m, a) : List<&2, Nt.Wd>}

# the words of a cell are kept when its list is
def Kept(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Type:
  @+new: List<&2, Sp.Spot> -> @+old: List<&2, Sp.Spot> -> @+new2: List<&2, Sp.Spot> -> @+old2: List<&2, Sp.Spot> -> Hp.Keeps(m, new, old, n, new2, old2) ->
    @+a: Nat -> Same(xs, m, n, Sp.At.list{a}) -> Sp.Holds.list(xs, m, new, old, a) -> Sp.Holds.list(xs, n, new2, old2, a)

def size.keep(+t: Nt.Cell, +k: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, +some: Sp.Le(1n, k), +same: {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>},
  h: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}) -> {Nt.Op.size.of(t, Nt.Mem.get(n, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), words.first(k, m, n, a, some, same)) : {Nt.Op.size.of(t, _) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}
  h

def bottom.same(+k: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, c: {k == 2n : Nat}, e: {a == Rt.Bottom.frame() : Nat},
  h: {Hp.Mem.words(2n, n, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : List<&2, Nt.Wd>}) -> {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>}:
  %Equal.sym(Nat, k, 2n, c) : {Hp.Mem.words(_, n, a) == Hp.Mem.words(_, m, a) : List<&2, Nt.Wd>}
  %Equal.sym(Nat, a, Rt.Bottom.frame(), e) : {Hp.Mem.words(2n, n, _) == Hp.Mem.words(2n, m, _) : List<&2, Nt.Wd>}
  h

def cell.keep(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>,
  keeps: Hp.Keeps(m, new, old, n, new2, old2), +w: Nt.Wd, c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Cell.in(t, xs, m, new, old, a)))), ih: Kept(xs, m, n)) ->
  Sp.Holds(Sp.Tree.cell{t, d, xs}, n, new2, old2, w):
  (+sn, (+so, (+mn, (+mo, sb)))) = keeps
  (+a, (+o, (e, (+size, (+some, wh))))) = c
  match wh:
    case Inl{(+has, kids)}:
      +k = Sp.Tree.count(xs)
      +same = same.at(new, m, n, a, k, sn, has)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, n, new2, old2, _)
      cell.out(t, d, xs, n, new2, old2, a, o, (size.keep(t, k, m, n, a, some, same, size), (some,
        Inl{(has.more(new, new2, mn, a, k, has), ih(new, old, new2, old2, (sn, (so, (mn, (mo, sb)))), a, same, kids))})))
    case Inr{Inl{(+has, kids)}}:
      +k = Sp.Tree.count(xs)
      +same = same.at(old, m, n, a, k, so, has)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, n, new2, old2, _)
      cell.out(t, d, xs, n, new2, old2, a, o, (size.keep(t, k, m, n, a, some, same, size), (some,
        Inr{Inl{(has.more(old, old2, mo, a, k, has), ih(Nil{}, Sp.Spots.gen(old, a), Nil{}, Sp.Spots.gen(old2, a), (Unit{}, (same.gen(old, a, m, n, so), (more.refl(Nil{}), (more.gen(old, old2, mo, a), sb)))), a, same, kids))}})))
    case Inr{Inr{(+f, (+g, (+c2, lv)))}}:
      +k = Sp.Tree.count(xs)
      +same = bottom.same(k, a, m, n, c2, g, sb)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, n, new2, old2, _)
      cell.out(t, d, xs, n, new2, old2, a, o, (size.keep(t, k, m, n, a, some, same, size), (some, Inr{Inr{(f, (g, (c2, leaves.keep(xs, m, n, a, same, lv))))}})))

def keep.at(x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>,
  +keeps: Hp.Keeps(m, new, old, n, new2, old2), p: Sp.At, same: Same(x, m, n, p), h: Sp.Holds.at(x, m, new, old, p)) -> Sp.Holds.at(x, n, new2, old2, p):
  match x p:
    case Sp.Tree.leaf{_} Sp.At.word{_}:
      h
    case Sp.Tree.leaf{_} Sp.At.list{_}:
      match h:
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w}:
      cell.keep(t, d, xs, m, new, old, n, new2, old2, keeps, w, cell.inv(t, d, xs, m, new, old, w, h),
        +new0 => +old0 => +new3 => +old3 => k0 => +a => s0 => h0 => keep.at(xs, m, new0, old0, n, new3, old3, k0, Sp.At.list{a}, s0, h0))
    case Sp.Tree.cell{_, _, _} Sp.At.list{_}:
      match h:
    case Sp.Tree.nil{} Sp.At.word{_}:
      match h:
    case Sp.Tree.nil{} Sp.At.list{_}:
      Unit{}
    case Sp.Tree.con{_, _} Sp.At.word{_}:
      match h:
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a}:
      (hz, ht) = h
      +k = Sp.Tree.count(xs)
      +s = same
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), words.first(1n+k, m, n, a, K.le.of_zero(k), s)) : Sp.Holds(z, n, new2, old2, _);
        keep.at(z, m, new, old, n, new2, old2, keeps, Sp.At.word{Nt.Mem.get(m, a)}, Unit{}, hz) : Sp.Holds(z, n, new2, old2, Nt.Mem.get(n, a))),
        keep.at(xs, m, new, old, n, new2, old2, keeps, Sp.At.list{1n+a}, words.rest(k, m, n, a, s), ht))

# The laws
# --------

def Hp.keep(x, m, new, old, n, new2, old2, keeps, w, holds):
  keep.at(x, m, new, old, n, new2, old2, keeps, Sp.At.word{w}, Unit{}, holds)

def Hp.keep.list(xs, m, new, old, n, new2, old2, keeps, a, same, holds):
  keep.at(xs, m, new, old, n, new2, old2, keeps, Sp.At.list{a}, same, holds)

def Hp.keep.all(xs, m, new, old, n, new2, old2, keeps, ws, holds):
  match xs ws holds:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{h, t}:
      (Hp.keep(x, m, new, old, n, new2, old2, keeps, w, h), Hp.keep.all(rest, m, new, old, n, new2, old2, keeps, more, t))
    case Sp.Tree.nil{} Con{_, _} h:
      match h:
    case Sp.Tree.con{_, _} Nil{} h:
      match h:
    case Sp.Tree.leaf{_} Nil{} h:
      match h:
    case Sp.Tree.leaf{_} Con{_, _} h:
      match h:
    case Sp.Tree.cell{_, _, _} Nil{} h:
      match h:
    case Sp.Tree.cell{_, _, _} Con{_, _} h:
      match h:

def Hp.keeps.refl(m, new, old):
  (same.refl(new, m), (same.refl(old, m), (more.refl(new), (more.refl(old), {==}))))

def Hp.keeps.trans(m, new, old, n, new2, old2, o, new3, old3, a, b):
  (sn, (so, (+mn, (+mo, sb)))) = a
  (tn, (to, (un, (uo, tb)))) = b
  (same.trans(new, m, n, o, sn, same.more(new, new2, n, o, mn, tn)), (same.trans(old, m, n, o, so, same.more(old, old2, n, o, mo, to)),
    (more.trans(new, new2, new3, mn, un), (more.trans(old, old2, old3, mo, uo),
      Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, o, Rt.Bottom.frame()), Hp.Mem.words(2n, n, Rt.Bottom.frame()), Hp.Mem.words(2n, m, Rt.Bottom.frame()), tb, sb)))))

def Hp.load.at(xs, m, new, old, a, holds, i, x, at):
  match xs holds i:
    case Sp.Tree.con{+z, _} Tuple{h, _} 0n:
      %K.some.inj(Sp.Tree, z, x, at) : Sp.Holds(_, m, new, old, Nt.Mem.get(m, a))
      h
    case Sp.Tree.con{_, +rest} Tuple{_, +t} 1n+(+p):
      %K.add.succ(p, a) : Sp.Holds(x, m, new, old, Nt.Mem.get(m, _))
      Hp.load.at(rest, m, new, old, 1n+a, t, p, x, at)
    case Sp.Tree.nil{} _ _:
      K.none.some(Sp.Tree, Sp.Holds(x, m, new, old, Nt.Mem.get(m, Nat.add(i, a))), x, at)
    case Sp.Tree.leaf{_} h _:
      match h:
    case Sp.Tree.cell{_, _, _} h _:
      match h:

def Hp.holds.words(xs, m, new, old, a, holds):
  match xs holds:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+z, +rest} Tuple{h, t}:
      (h, Hp.holds.words(rest, m, new, old, 1n+a, t))
    case Sp.Tree.leaf{_} h:
      match h:
    case Sp.Tree.cell{_, _, _} h:
      match h:

def Hp.words.hold(xs, m, new, old, a, holds):
  match xs holds:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+z, +rest} Tuple{h, t}:
      (h, Hp.words.hold(rest, m, new, old, 1n+a, t))
    case Sp.Tree.leaf{_} h:
      match h:
    case Sp.Tree.cell{_, _, _} h:
      match h:

def Hp.holds.count(xs, m, new, old, ws, holds):
  match xs ws holds:
    case Sp.Tree.nil{} Nil{} _:
      {==}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{_, t}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, more), Sp.Tree.count(rest), Hp.holds.count(rest, m, new, old, more, t))
    case Sp.Tree.nil{} Con{_, _} h:
      match h:
    case Sp.Tree.con{_, _} Nil{} h:
      match h:
    case Sp.Tree.leaf{_} Nil{} h:
      match h:
    case Sp.Tree.leaf{_} Con{_, _} h:
      match h:
    case Sp.Tree.cell{_, _, _} Nil{} h:
      match h:
    case Sp.Tree.cell{_, _, _} Con{_, _} h:
      match h:
