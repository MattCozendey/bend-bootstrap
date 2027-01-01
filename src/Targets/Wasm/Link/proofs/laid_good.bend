# Link: the slots of a linked program are those of its functions
# ==============================================================
#
# placed: each function of a source is at its number. from: each function of the program that
# is in a slot is one of the source. export: alloc and run are the last two of the runtime.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../numbers.bend as Nb
import ./nums.bend as Nu
import ./object.bend as Oj
import ./slots.bend as Sl
import ./homes.bend as Hm
import ./homes_find.bend as Fd
import ./laid.bend as La
import ../../../../Compiler/Native/proofs/same.bend as Sam

# Placed
# ------

def num.def(n: Nu.Nums, -s: Nt.Side, -k: List<&2, Word(8n)>, -u: Nat) -> {Sl.Num(n, Nt.Fn.def{s, k, u}) == La.Num(n, Nt.Home.def{s, k}, u) : Nat}:
  match n:
    case Nu.Nums{_, _, _}:
      {==}

def num.of(h: Nt.Home, +n: Nu.Nums, +hs: La.Hs(), +nb: La.Ns(), +ts: Hm.Ss(), +u: Nat, +s: Sl.Slot, +g: La.Given(hs, n, nb), f: {Fd.Find(hs, h) == Some{ts} : Maybe<&2, Hm.Ss()>}, +e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}) ->
  {Sl.Num(n, Nt.Home.fn(h, u)) == La.Num(n, h, u) : Nat}:
  match h:
    case Nt.Home.def{+t, +k}:
      num.def(n, t, k, u)
    case Nt.Home.rt{}:
      Equal.sym(Nat, La.Num(n, Nt.Home.rt{}, u), u, Equal.trans(Nat, La.Num(n, Nt.Home.rt{}, u), U32.to_nat(U32.from_nat(u)), u, La.num.rt(n, u), La.small(n, hs, nb, ts, u, g, f, s, e)))

# ds: the functions of the home h from the number u on
def placed.home(ds: List<&2, Nt.Fun>, +n: Nu.Nums, +hs: La.Hs(), +nb: La.Ns(), +h: Nt.Home, +ts: Hm.Ss(), +u: Nat, +g: La.Given(hs, n, nb), +f: {Fd.Find(hs, h) == Some{ts} : Maybe<&2, Hm.Ss()>}, up: Fd.Upto(ds, ts, u), +o: {Nt.Fun.are_of(ds, h, u) == True{} : Bool}) ->
  Sl.Placed(ds, La.Slots.of(nb, hs), n):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+v, +k, +c}, +rest}:
      (+e, more) = up
      +a = Nt.Fn.is_eq(v, Nt.Home.fn(h, u))
      +b = Nt.Fun.are_of(rest, h, 1n+u)
      ((%Equal.sym(Nt.Fn, v, Nt.Home.fn(h, u), Sam.fn.eq(v, Nt.Home.fn(h, u), K.and.l(a, b, o))) : {Sl.At(La.Slots.of(nb, hs), Sl.Num(n, _)) == Some{Sl.Slot.fun{Nt.Fun{v, k, c}}} : Maybe<&2, Sl.Slot>};
        %Equal.sym(Nat, Sl.Num(n, Nt.Home.fn(h, u)), La.Num(n, h, u), num.of(h, n, hs, nb, ts, u, Sl.Slot.fun{Nt.Fun{v, k, c}}, g, f, e)) : {Sl.At(La.Slots.of(nb, hs), _) == Some{Sl.Slot.fun{Nt.Fun{v, k, c}}} : Maybe<&2, Sl.Slot>};
        La.laid(n, hs, nb, h, ts, u, Sl.Slot.fun{Nt.Fun{v, k, c}}, g, f, e)
        : {Sl.At(La.Slots.of(nb, hs), Sl.Num(n, v)) == Some{Sl.Slot.fun{Nt.Fun{v, k, c}}} : Maybe<&2, Sl.Slot>}),
       placed.home(rest, n, hs, nb, h, ts, 1n+u, g, f, more, K.and.r(a, b, o)))

def placed.app(xs: List<&2, Nt.Fun>, -ys: List<&2, Nt.Fun>, +ss: Hm.Ss(), +n: Nu.Nums, p: Sl.Placed(xs, ss, n), q: Sl.Placed(ys, ss, n)) -> Sl.Placed(List.append(&2, Nt.Fun, xs, ys), ss, n):
  match xs:
    case Nil{}:
      q
    case Con{_, +rest}:
      (a, b) = p
      (a, placed.app(rest, ys, ss, n, b, q))

def placed.parts(ps: List<&2, Nt.Part>, +n: Nu.Nums, +hs: La.Hs(), +nb: La.Ns(), +g: La.Given(hs, n, nb), e: Fd.Each(ps, hs), +o: {Nt.Parts.are_named(ps) == True{} : Bool}) -> Sl.Placed(Nt.Parts.funs(ps), La.Slots.of(nb, hs), n):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+h, +fs}, +rest}:
      (e1, e2) = e
      placed.app(fs, Nt.Parts.funs(rest), La.Slots.of(nb, hs), n, placed.home(fs, n, hs, nb, h, Hm.Funs(fs, Nil{}), 0n, g, e1, Fd.upto(fs, Nil{}), Fd.named.of(h, fs, rest, o)), placed.parts(rest, n, hs, nb, g, e2, Fd.named.rest(h, fs, rest, o)))

# the source: the runtime gs, with the functions that start the program, and the homes ps
def Parts(gs: List<&2, Nt.Fun>, ps: List<&2, Nt.Part>) -> List<&2, Nt.Part>:
  Con{Nt.Part{Nt.Home.rt{}, gs}, ps}

# FACT
def placed(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>, +n: Nu.Nums, +nb: La.Ns(), +g: La.Given(Fd.All(rs, ss, ps), n, nb), +o: {Nt.Parts.are_named(Parts(List.append(&2, Nt.Fun, rs, ss), ps)) == True{} : Bool}) ->
  Sl.Placed(Nt.Parts.funs(Parts(List.append(&2, Nt.Fun, rs, ss), ps)), La.Slots.of(nb, Fd.All(rs, ss, ps)), n):
  +gs = List.append(&2, Nt.Fun, rs, ss)
  +ts = Hm.Funs(gs, Hm.Exports())
  +hs = Fd.All(rs, ss, ps)
  placed.app(gs, Nt.Parts.funs(ps), La.Slots.of(nb, hs), n,
    placed.home(gs, n, hs, nb, Nt.Home.rt{}, ts, 0n, g, Fd.here(Nt.Home.rt{}, ts, Fd.Homes(ps)), Fd.upto(gs, Hm.Exports()), Fd.named.of(Nt.Home.rt{}, gs, ps, o)),
    placed.parts(ps, n, hs, nb, g, Fd.each.more(ps, Fd.Homes(ps), Nt.Home.rt{}, ts, Fd.named.no(Nt.Home.rt{}, gs, ps, o), Fd.each(ps, Fd.named.rest(Nt.Home.rt{}, gs, ps, o))), Fd.named.rest(Nt.Home.rt{}, gs, ps, o)))

# From
# ----

def in.l(xs: List<&2, Nt.Fun>, +ys: List<&2, Nt.Fun>, i: Nat, +d: Nt.Fun, e: {List.get(&2, Nt.Fun, xs, i) == Some{d} : Maybe<&2, Nt.Fun>}) -> {List.get(&2, Nt.Fun, List.append(&2, Nt.Fun, xs, ys), i) == Some{d} : Maybe<&2, Nt.Fun>}:
  match xs i:
    case Nil{} +j:
      K.none.some(Nt.Fun, {List.get(&2, Nt.Fun, ys, j) == Some{d} : Maybe<&2, Nt.Fun>}, d, e)
    case Con{_, _} 0n:
      e
    case Con{_, +rest} 1n+j:
      in.l(rest, ys, j, d, e)

def in.r(xs: List<&2, Nt.Fun>, -ys: List<&2, Nt.Fun>, -i: Nat, -d: Nt.Fun, e: {List.get(&2, Nt.Fun, ys, i) == Some{d} : Maybe<&2, Nt.Fun>}) -> {List.get(&2, Nt.Fun, List.append(&2, Nt.Fun, xs, ys), Nat.add(List.length(&2, Nt.Fun, xs), i)) == Some{d} : Maybe<&2, Nt.Fun>}:
  match xs:
    case Nil{}:
      e
    case Con{_, +rest}:
      in.r(rest, ys, i, d, e)

def app.l(+xs: List<&2, Nt.Fun>, +ys: List<&2, Nt.Fun>, +d: Nt.Fun, h: Sl.In(d, xs)) -> Sl.In(d, List.append(&2, Nt.Fun, xs, ys)):
  (+i, e) = h
  (i, in.l(xs, ys, i, d, e))

def app.r(+xs: List<&2, Nt.Fun>, +ys: List<&2, Nt.Fun>, +d: Nt.Fun, h: Sl.In(d, ys)) -> Sl.In(d, List.append(&2, Nt.Fun, xs, ys)):
  (+i, e) = h
  (Nat.add(List.length(&2, Nt.Fun, xs), i), in.r(xs, ys, i, d, e))

def in.con(+x: Nt.Fun, +xs: List<&2, Nt.Fun>, -d: Nt.Fun, h: Sl.In(d, xs)) -> Sl.In(d, Con{x, xs}):
  (+i, e) = h
  (1n+i, e)

def Slot.fun(s: Maybe<&2, Sl.Slot>, d: Nt.Fun) -> Nt.Fun:
  match s:
    case Some{Sl.Slot.fun{f}}:
      f
    case _:
      d

def Slot.is_fun(s: Maybe<&2, Sl.Slot>) -> Bool:
  match s:
    case Some{Sl.Slot.fun{_}}:
      True{}
    case _:
      False{}

# r has no function of the program
def None(-r: Hm.Ss()) -> Type:
  @v: Nat -> {Slot.is_fun(List.get(&2, Sl.Slot, r, v)) == False{} : Bool}

def none.nil(v: Nat) -> {Slot.is_fun(List.get(&2, Sl.Slot, Nil{}, v)) == False{} : Bool}:
  {==}

def none.exports(v: Nat) -> {Slot.is_fun(List.get(&2, Sl.Slot, Hm.Exports(), v)) == False{} : Bool}:
  match v:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+_:
      {==}

def in.funs(ds: List<&2, Nt.Fun>, -r: Hm.Ss(), u: Nat, +d: Nt.Fun, no: None(r), e: {List.get(&2, Sl.Slot, Hm.Funs(ds, r), u) == Some{Sl.Slot.fun{d}} : Maybe<&2, Sl.Slot>}) -> Sl.In(d, ds):
  match ds u:
    case Nil{} +v:
      K.ft(Sl.In(d, Nil{}), Equal.trans(Bool, True{}, Slot.is_fun(List.get(&2, Sl.Slot, r, v)), False{},
        Equal.sym(Bool, Slot.is_fun(List.get(&2, Sl.Slot, r, v)), True{}, Equal.cong(Maybe<&2, Sl.Slot>, Bool, m => Slot.is_fun(m), List.get(&2, Sl.Slot, r, v), Some{Sl.Slot.fun{d}}, e)), no(v)))
    case Con{+x, _} 0n:
      (0n, Equal.cong(Maybe<&2, Sl.Slot>, Maybe<&2, Nt.Fun>, m => Some{Slot.fun(m, d)}, Some{Sl.Slot.fun{x}}, Some{Sl.Slot.fun{d}}, e))
    case Con{+x, +rest} 1n+v:
      in.con(x, rest, d, in.funs(rest, r, v, d, no, e))

# the function d of the home h of ps is one of ps
def in.parts.if(b: Bool, +fs: List<&2, Nt.Fun>, +rest: List<&2, Nt.Part>, +h: Nt.Home, +ts: Hm.Ss(), +u: Nat, +d: Nt.Fun, f: {Fd.Find.if(b, Hm.Funs(fs, Nil{}), x => Fd.Find(Fd.Homes(rest), h)) == Some{ts} : Maybe<&2, Hm.Ss()>}, e: {List.get(&2, Sl.Slot, ts, u) == Some{Sl.Slot.fun{d}} : Maybe<&2, Sl.Slot>},
  ih: {Fd.Find(Fd.Homes(rest), h) == Some{ts} : Maybe<&2, Hm.Ss()>} -> {List.get(&2, Sl.Slot, ts, u) == Some{Sl.Slot.fun{d}} : Maybe<&2, Sl.Slot>} -> Sl.In(d, Nt.Parts.funs(rest))) -> Sl.In(d, List.append(&2, Nt.Fun, fs, Nt.Parts.funs(rest))):
  match b:
    case True{}:
      app.l(fs, Nt.Parts.funs(rest), d, in.funs(fs, Nil{}, u, d, v => none.nil(v), (%Equal.sym(Hm.Ss(), Hm.Funs(fs, Nil{}), ts, K.some.inj(Hm.Ss(), Hm.Funs(fs, Nil{}), ts, f)) : {List.get(&2, Sl.Slot, _, u) == Some{Sl.Slot.fun{d}} : Maybe<&2, Sl.Slot>}; e)))
    case False{}:
      app.r(fs, Nt.Parts.funs(rest), d, ih(f, e))

def in.parts(ps: List<&2, Nt.Part>, +h: Nt.Home, +ts: Hm.Ss(), +u: Nat, +d: Nt.Fun, f: {Fd.Find(Fd.Homes(ps), h) == Some{ts} : Maybe<&2, Hm.Ss()>}, e: {List.get(&2, Sl.Slot, ts, u) == Some{Sl.Slot.fun{d}} : Maybe<&2, Sl.Slot>}) -> Sl.In(d, Nt.Parts.funs(ps)):
  match ps:
    case Nil{}:
      K.none.some(Hm.Ss(), Sl.In(d, Nil{}), ts, f)
    case Con{Nt.Part{+i, +fs}, +rest}:
      in.parts.if(Nb.Home.is_eq(h, i), fs, rest, h, ts, u, d, f, e, x => y => in.parts(rest, h, ts, u, d, x, y))

def in.all.if(b: Bool, +gs: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>, +h: Nt.Home, +ts: Hm.Ss(), +u: Nat, +d: Nt.Fun, f: {Fd.Find.if(b, Hm.Funs(gs, Hm.Exports()), x => Fd.Find(Fd.Homes(ps), h)) == Some{ts} : Maybe<&2, Hm.Ss()>}, e: {List.get(&2, Sl.Slot, ts, u) == Some{Sl.Slot.fun{d}} : Maybe<&2, Sl.Slot>}) ->
  Sl.In(d, List.append(&2, Nt.Fun, gs, Nt.Parts.funs(ps))):
  match b:
    case True{}:
      app.l(gs, Nt.Parts.funs(ps), d, in.funs(gs, Hm.Exports(), u, d, v => none.exports(v), (%Equal.sym(Hm.Ss(), Hm.Funs(gs, Hm.Exports()), ts, K.some.inj(Hm.Ss(), Hm.Funs(gs, Hm.Exports()), ts, f)) : {List.get(&2, Sl.Slot, _, u) == Some{Sl.Slot.fun{d}} : Maybe<&2, Sl.Slot>}; e)))
    case False{}:
      app.r(gs, Nt.Parts.funs(ps), d, in.parts(ps, h, ts, u, d, f, e))

# what From asks of the slot s
def Want(s: Sl.Slot, -fs: List<&2, Nt.Fun>) -> Data:
  match s:
    case Sl.Slot.fun{d}:
      Sl.In(d, fs)
    case _:
      Unit

def want.at(m: Maybe<&2, Sl.Slot>, +gs: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>, +h: Nt.Home, +ts: Hm.Ss(), +u: Nat, f: {Fd.Find(Con{Fd.Home{Nt.Home.rt{}, Hm.Funs(gs, Hm.Exports())}, Fd.Homes(ps)}, h) == Some{ts} : Maybe<&2, Hm.Ss()>}, e: {List.get(&2, Sl.Slot, ts, u) == m : Maybe<&2, Sl.Slot>}) ->
  Want(Maybe.default(&2, Sl.Slot, m, Sl.Slot.empty{}), Nt.Parts.funs(Parts(gs, ps))):
  match m:
    case Some{Sl.Slot.fun{+d}}:
      in.all.if(Nb.Home.is_eq(h, Nt.Home.rt{}), gs, ps, h, ts, u, d, f, e)
    case Some{Sl.Slot.alloc{}}:
      Unit{}
    case Some{Sl.Slot.run{}}:
      Unit{}
    case Some{Sl.Slot.save{}}:
      Unit{}
    case Some{Sl.Slot.load{}}:
      Unit{}
    case Some{Sl.Slot.empty{}}:
      Unit{}
    case None{}:
      Unit{}

def want(m: Maybe<&2, Hm.Ss()>, +gs: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>, +h: Nt.Home, +u: Nat, f: {Fd.Find(Con{Fd.Home{Nt.Home.rt{}, Hm.Funs(gs, Hm.Exports())}, Fd.Homes(ps)}, h) == m : Maybe<&2, Hm.Ss()>}) -> Want(La.Pick(m, u), Nt.Parts.funs(Parts(gs, ps))):
  match m:
    case Some{+ts}:
      want.at(List.get(&2, Sl.Slot, ts, u), gs, ps, h, ts, u, f, {==})
    case None{}:
      Unit{}

def from.con(s: Sl.Slot, -rest: Hm.Ss(), -fs: List<&2, Nt.Fun>, w: Want(s, fs), r: Sl.From(rest, fs)) -> Sl.From(Con{s, rest}, fs):
  match s:
    case Sl.Slot.fun{_}:
      (w, r)
    case Sl.Slot.alloc{}:
      r
    case Sl.Slot.run{}:
      r
    case Sl.Slot.save{}:
      r
    case Sl.Slot.load{}:
      r
    case Sl.Slot.empty{}:
      r

# FACT: for any slots of the linker
def from(nb: La.Ns(), +rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>) -> Sl.From(La.Slots.of(nb, Fd.All(rs, ss, ps)), Nt.Parts.funs(Parts(List.append(&2, Nt.Fun, rs, ss), ps))):
  match nb:
    case Nil{}:
      Unit{}
    case Con{Nb.Slot.empty{}, +rest}:
      from(rest, rs, ss, ps)
    case Con{Nb.Slot.fn{+h, +u, _}, +rest}:
      +gs = List.append(&2, Nt.Fun, rs, ss)
      +hs = Fd.All(rs, ss, ps)
      from.con(La.Pick(Fd.Find(hs, h), u), La.Slots.of(rest, hs), Nt.Parts.funs(Parts(gs, ps)), want(Fd.Find(hs, h), gs, ps, h, u, {==}), from(rest, rs, ss, ps))

# Exports
# -------

def past(ds: List<&2, Nt.Fun>, -r: Hm.Ss(), -i: Nat) -> {List.get(&2, Sl.Slot, Hm.Funs(ds, r), Nat.add(List.length(&2, Nt.Fun, ds), i)) == List.get(&2, Sl.Slot, r, i) : Maybe<&2, Sl.Slot>}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      past(rest, r, i)

# FACT: the export number i comes after the functions of the runtime
def export(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>, +n: Nu.Nums, +nb: La.Ns(), +g: La.Given(Fd.All(rs, ss, ps), n, nb), +i: Nat, +s: Sl.Slot, e: {List.get(&2, Sl.Slot, Hm.Exports(), i) == Some{s} : Maybe<&2, Sl.Slot>}) ->
  {Sl.At(La.Slots.of(nb, Fd.All(rs, ss, ps)), Nat.add(List.length(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss)), i)) == Some{s} : Maybe<&2, Sl.Slot>}:
  +gs = List.append(&2, Nt.Fun, rs, ss)
  +ts = Hm.Funs(gs, Hm.Exports())
  +hs = Fd.All(rs, ss, ps)
  +u = Nat.add(List.length(&2, Nt.Fun, gs), i)
  +f = Fd.here(Nt.Home.rt{}, ts, Fd.Homes(ps))
  +k = {Equal.trans(Maybe<&2, Sl.Slot>, List.get(&2, Sl.Slot, ts, u), List.get(&2, Sl.Slot, Hm.Exports(), i), Some{s}, past(gs, Hm.Exports(), i), e) : {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}}
  %Equal.trans(Nat, La.Num(n, Nt.Home.rt{}, u), U32.to_nat(U32.from_nat(u)), u, La.num.rt(n, u), La.small(n, hs, nb, ts, u, g, f, s, k)) : {Sl.At(La.Slots.of(nb, hs), _) == Some{s} : Maybe<&2, Sl.Slot>}
  La.laid(n, hs, nb, Nt.Home.rt{}, ts, u, s, g, f, k)

def all.len(bs: List<&2, Ob.Body>, fs: List<&2, Em.Body>, -n: Nu.Nums, -t: Ob.Tables, a: Oj.All(bs, fs, n, t)) -> {List.length(&2, Ob.Body, bs) == List.length(&2, Em.Body, fs) : Nat}:
  match bs fs:
    case Nil{} Nil{}:
      {==}
    case Con{_, +rest} Con{_, +more}:
      (_, r) = a
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Ob.Body, rest), List.length(&2, Em.Body, more), all.len(rest, more, n, t, r))
    case Nil{} Con{_, +more}:
      K.ft({0n == 1n+List.length(&2, Em.Body, more) : Nat}, a)
    case Con{_, +rest} Nil{}:
      K.ft({1n+List.length(&2, Ob.Body, rest) == 0n : Nat}, a)
