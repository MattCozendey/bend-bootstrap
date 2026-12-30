import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Book/Same/proof.bend as Pe
import ../../spec.bend as D
import ../shelf.bend as Sh
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./edit_fill.bend as Fl
import ./edit_book.bend as Ob
import ./ones_edit.bend as Oe
import ./solver_hints.bend as H
import ./ctx.bend as Ctx

# The shelf after an edit
# =======================
#
# An edit that gives one def another body or puts another def in its place, puts a new def before another one, or takes a
# def out, changes one place of the shelf (E.Shelf.change). This gives what a new shelf of the whole book gives.

# A world that has no body for n
# ------------------------------

def or_l(a: Bool, -b: Bool, h: Ctx.No(Bool.or(a, b))) -> Ctx.No(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or_r(a: Bool, -b: Bool, h: Ctx.No(Bool.or(a, b))) -> Ctx.No(b):
  match a:
    case True{}:
      K.ft(Ctx.No(b), h)
    case False{}:
      h

def names_drop(open: Ctx.Names(), +n: Ctx.Name(), +h: Ctx.No(Th.Names.has(open, n))) -> {Sl.Names.drop(open, n) == open : Ctx.Names()}:
  match open:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {Sl.Names.drop.if(_, j, Sl.Names.drop(rest, n)) == Con{j, rest} : Ctx.Names()}
      Equal.cong(Ctx.Names(), Ctx.Names(), r => Con{j, r}, Sl.Names.drop(rest, n), rest, names_drop(rest, n, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)))

def world_drop(open: Ctx.Names(), w: Ctx.World(), +n: Ctx.Name(), +h: Ctx.No(Th.Names.has(open, n)), e: Fl.Fits(open, w)) -> {E.World.drop(open, w, n) == w : Ctx.World()}:
  match open w:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+x, +xs}:
      Fl.succ_zero({E.World.drop(Nil{}, Con{x, xs}, n) == Con{x, xs} : Ctx.World()}, List.length(&2, Bk.Term, xs), e)
    case Con{+j, +rest} Nil{}:
      Fl.zero_succ({E.World.drop(Con{j, rest}, Nil{}, n) == Nil{} : Ctx.World()}, List.length(&2, Ctx.Name(), rest), e)
    case Con{+j, +rest} Con{+x, +xs}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {E.World.drop.if(_, x, E.World.drop(rest, xs, n)) == Con{x, xs} : Ctx.World()}
      Equal.cong(Ctx.World(), Ctx.World(), r => Con{x, r}, E.World.drop(rest, xs, n), xs, world_drop(rest, xs, n, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h), Fl.fits_pred(rest, xs, e)))

def no_body(open: Ctx.Names(), w: Ctx.World(), +n: Ctx.Name(), +v: Bk.Term, +h: Ctx.No(Th.Names.has(open, n))) -> {D.World.body(open, w, n, v) == v : Bk.Term}:
  match open w:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+j, +rest} Con{+x, +xs}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {D.World.body.if(_, x, D.World.body(rest, xs, n, v)) == v : Bk.Term}
      no_body(rest, xs, n, v, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h))

# The filled book
# ---------------

def With(ds: Ctx.Defs(), +n: Ctx.Name(), +v: Bk.Term) -> Ctx.Defs():
  Sh.Defs.with(ds, [Sl.Choice{n, v}], Nil{})

def count_zero(b: Bool, -c: Nat, h: {Sl.Defs.count.if(b, c) == 0n : Nat}) -> Sp.And<Ctx.No(b), {c == 0n : Nat}>:
  match b:
    case True{}:
      Fl.succ_zero(Sp.And<Ctx.No(True{}), {c == 0n : Nat}>, c, h)
    case False{}:
      Sp.And{{==}, h}

def with_other(-b: Bool, +k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, -a: Ctx.Defs(), -r: Ctx.Defs(), +n: Ctx.Name(), +v: Bk.Term, +ne: Ctx.No(Sd.Name.is_eq(k, n)), ih: {a == r : Ctx.Defs()}) -> {Con{Bk.Def{k, T, Sh.Choice.get([Sl.Choice{n, v}], k, u), o}, a} == Con{Bk.Def{k, T, u, o}, r} : Ctx.Defs()}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, ne)) : {Con{Bk.Def{k, T, D.World.body.if(_, v, u), o}, a} == Con{Bk.Def{k, T, u, o}, r} : Ctx.Defs()}
  Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{Bk.Def{k, T, u, o}, x}, a, r, ih)

def Fill(ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World()) -> Ctx.Defs():
  D.Defs.fill(ds, open, w)

def Count(+n: Ctx.Name(), r: Ctx.Defs()) -> Data:
  {Sl.Defs.count(r, n) == 0n : Nat}

def fill_count(+ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +k: Ctx.Name(), h: Count(k, ds)) -> Count(k, Fill(ds, open, w)):
  %Equal.sym(Nat, Sl.Defs.count(Fill(ds, open, w), k), Oe.Count(Sl.Defs.names(Fill(ds, open, w)), k), Oe.count_names(Fill(ds, open, w), k)) : {_ == 0n : Nat}
  %Equal.sym(Ctx.Names(), Sl.Defs.names(Fill(ds, open, w)), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : {Oe.Count(_, k) == 0n : Nat}
  %Oe.count_names(ds, k) : {_ == 0n : Nat}
  h

def with_none_two(+k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +v: Bk.Term, z: Sp.And<Ctx.No(Sd.Name.is_eq(k, n)), Count(n, r)>, go: Count(n, r) -> {With(Fill(r, open, w), n, v) == Fill(r, open, w) : Ctx.Defs()}) ->
  {With(Con{Bk.Def{k, T, u, o}, Fill(r, open, w)}, n, v) == Con{Bk.Def{k, T, u, o}, Fill(r, open, w)} : Ctx.Defs()}:
  match z:
    case Sp.And{ne, c}:
      with_other(False{}, k, T, u, o, With(Fill(r, open, w), n, v), Fill(r, open, w), n, v, ne, go(c))

# no def has the name
def with_none(ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +v: Bk.Term, h: Count(n, ds)) -> {With(Fill(ds, open, w), n, v) == Fill(ds, open, w) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      with_none_two(k, T, D.World.body(open, w, k, u), o, r, open, w, n, v, count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), h), y => with_none(r, open, w, n, v, y))

def one_left(c: Nat, h: Ctx.No(Nat.is_gt(1n+c, 1n))) -> {c == 0n : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      K.ft({1n+p == 0n : Nat}, h)

def flag_eq(a: Bool, b: Bool, -n: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, h: Ctx.Is(E.Flag.is_same(Some{Bk.Def{n, T, v, a}}, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

# the only def of the name n gets the body v, and keeps its type and its flag
def Swaps(+n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Ctx.Names(), +w: Ctx.World(), after: Ctx.Defs(), ds: Ctx.Defs()) -> Data:
  {Fill(after, open, w) == With(Fill(ds, open, w), n, v) : Ctx.Defs()}

def swap_step(b: Bool, +n: Ctx.Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +hn: Ctx.No(Th.Names.has(open, n)), +eb: {Sd.Name.is_eq(k, n) == b : Bool},
  hc: Ctx.No(Nat.is_gt(Sl.Defs.count.if(b, Sl.Defs.count(r, n)), 1n)),
  ht: Ctx.Is(E.Type.is_same(E.Def.kept(Ev.Book.get.if(b, Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ev.Book.get(Fill(r, open, w), n))), Tn)),
  hf: Ctx.Is(E.Flag.is_same(E.Def.kept(Ev.Book.get.if(b, Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ev.Book.get(Fill(r, open, w), n))), on)),
  go: Ctx.No(Nat.is_gt(Sl.Defs.count(r, n), 1n)) -> Ctx.Is(E.Type.is_same(E.Def.kept(Ev.Book.get(Fill(r, open, w), n)), Tn)) -> Ctx.Is(E.Flag.is_same(E.Def.kept(Ev.Book.get(Fill(r, open, w), n)), on)) -> Swaps(n, Tn, v, on, open, w, Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), r)) ->
  Swaps(n, Tn, v, on, open, w, Sl.Defs.put.if(b, Bk.Def{n, Tn, v, on}, Bk.Def{k, T, u, o}, x => Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), r), Con{Bk.Def{k, T, u, o}, r}):
  match b:
    case True{}:
      +f = Fill(r, open, w)
      %Np.name.eq(k, n, eb) : {Con{Bk.Def{_, Tn, D.World.body(open, w, n, v), on}, f} == With(Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, f}, n, v) : Ctx.Defs()}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%Np.name.eq(k, n, eb) : Ctx.Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) :
        {Con{Bk.Def{k, Tn, D.World.body(open, w, n, v), on}, f} == Con{Bk.Def{k, T, D.World.body.if(_, v, D.World.body(open, w, k, u)), o}, With(f, n, v)} : Ctx.Defs()}
      %Equal.sym(Bk.Term, D.World.body(open, w, n, v), v, no_body(open, w, n, v, hn)) : {Con{Bk.Def{k, Tn, _, on}, f} == Con{Bk.Def{k, T, v, o}, With(f, n, v)} : Ctx.Defs()}
      %Pe.term.eq(T, Tn, ht) : {Con{Bk.Def{k, _, v, on}, f} == Con{Bk.Def{k, T, v, o}, With(f, n, v)} : Ctx.Defs()}
      %flag_eq(o, on, k, T, D.World.body(open, w, k, u), hf) : {Con{Bk.Def{k, T, v, _}, f} == Con{Bk.Def{k, T, v, o}, With(f, n, v)} : Ctx.Defs()}
      %Equal.sym(Ctx.Defs(), With(f, n, v), f, with_none(r, open, w, n, v, one_left(Sl.Defs.count(r, n), hc))) : {Con{Bk.Def{k, T, v, o}, f} == Con{Bk.Def{k, T, v, o}, _} : Ctx.Defs()}
      {==}
    case False{}:
      Equal.sym(Ctx.Defs(), With(Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Fill(r, open, w)}, n, v), Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Fill(Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), open, w)},
        with_other(False{}, k, T, D.World.body(open, w, k, u), o, With(Fill(r, open, w), n, v), Fill(Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), open, w), n, v, eb,
          Equal.sym(Ctx.Defs(), Fill(Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), open, w), With(Fill(r, open, w), n, v), go(hc, ht, hf))))

def swaps(ds: Ctx.Defs(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Ctx.Names(), +w: Ctx.World(), +hn: Ctx.No(Th.Names.has(open, n)), hc: Ctx.No(Nat.is_gt(Sl.Defs.count(ds, n), 1n)),
  ht: Ctx.Is(E.Type.is_same(E.Def.kept(Ev.Book.get(Fill(ds, open, w), n)), T)), hf: Ctx.Is(E.Flag.is_same(E.Def.kept(Ev.Book.get(Fill(ds, open, w), n)), o))) -> Swaps(n, T, v, o, open, w, Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), ds):
  match ds:
    case Nil{}:
      K.ff(Swaps(n, T, v, o, open, w, [Bk.Def{n, T, v, o}], Nil{}), ht)
    case Con{Bk.Def{+k, +Tk, +u, +ok}, +r}:
      swap_step(Sd.Name.is_eq(k, n), n, T, v, o, k, Tk, u, ok, r, open, w, hn, {==}, hc, ht, hf, a => b => c => swaps(r, n, T, v, o, open, w, hn, a, b, c))

# A new def before another one
# ----------------------------

def Ins(ds: Ctx.Defs(), +d: Bk.Def, +at: Ctx.Name()) -> Ctx.Defs():
  Sh.Defs.with(ds, Nil{}, [Sh.New{d, at}])

def ins_none_two(+k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Ctx.Defs(), +d: Bk.Def, +at: Ctx.Name(), z: Sp.And<Ctx.No(Sd.Name.is_eq(k, at)), Count(at, r)>, go: Count(at, r) -> {Ins(r, d, at) == r : Ctx.Defs()}) -> {Ins(Con{Bk.Def{k, T, u, o}, r}, d, at) == Con{Bk.Def{k, T, u, o}, r} : Ctx.Defs()}:
  match z:
    case Sp.And{ne, c}:
      %Equal.sym(Bool, Sd.Name.is_eq(at, k), False{}, Np.name.sym(k, at, ne)) : {Sh.News.put.if(_, d, Con{Bk.Def{k, T, u, o}, Ins(r, d, at)}) == Con{Bk.Def{k, T, u, o}, r} : Ctx.Defs()}
      Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{Bk.Def{k, T, u, o}, x}, Ins(r, d, at), r, go(c))

# no def has the name at
def ins_none(ds: Ctx.Defs(), +d: Bk.Def, +at: Ctx.Name(), h: Count(at, ds)) -> {Ins(ds, d, at) == ds : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      ins_none_two(k, T, u, o, r, d, at, count_zero(Sd.Name.is_eq(k, at), Sl.Defs.count(r, at), h), y => ins_none(r, d, at, y))

def After(is_open: Bool, ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +x: Bk.Term) -> Ctx.Defs():
  +is_open = is_open
  Fill(ds, Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x))

def body_same(+is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +x: Bk.Term, +k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, -a: Ctx.Defs(), -b: Ctx.Defs(), ne: Ctx.No(Sd.Name.is_eq(k, n)), e: Fl.Fits(open, w), ih: {a == b : Ctx.Defs()}) ->
  {Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, u), o}, a} == Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, b} : Ctx.Defs()}:
  %Fl.body_after(is_open, open, w, n, x, k, u, Np.name.sym(k, n, ne), e) : {Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, u), o}, a} == Con{Bk.Def{k, T, _, o}, b} : Ctx.Defs()}
  Equal.cong(Ctx.Defs(), Ctx.Defs(), r => Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, u), o}, r}, a, b, ih)

def fill_two(+is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +x: Bk.Term, +k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Ctx.Defs(), +e: Fl.Fits(open, w), z: Sp.And<Ctx.No(Sd.Name.is_eq(k, n)), Count(n, r)>, go: Count(n, r) -> {After(is_open, r, open, w, n, x) == Fill(r, open, w) : Ctx.Defs()}) ->
  {After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x) == Fill(Con{Bk.Def{k, T, u, o}, r}, open, w) : Ctx.Defs()}:
  match z:
    case Sp.And{ne, c}:
      body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, r, open, w, n, x), Fill(r, open, w), ne, e, go(c))

# no def has the name n. Then they have the bodies that they had
def fill_same(ds: Ctx.Defs(), +is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +x: Bk.Term, +e: Fl.Fits(open, w), h: Count(n, ds)) -> {After(is_open, ds, open, w, n, x) == Fill(ds, open, w) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      fill_two(is_open, open, w, n, x, k, T, u, o, r, e, count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), h), y => fill_same(r, is_open, open, w, n, x, e, y))

def Inserts(+is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +x: Bk.Term, +d: Bk.Def, +at: Ctx.Name(), after: Ctx.Defs(), ds: Ctx.Defs()) -> Data:
  {After(is_open, after, open, w, n, x) == Ins(Fill(ds, open, w), d, at) : Ctx.Defs()}

def insert_two(b: Bool, +is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +at: Ctx.Name(), +k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Ctx.Defs(), +e: Fl.Fits(open, w),
  hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term}, +eb: {Sd.Name.is_eq(k, at) == b : Bool}, hc: {Sl.Defs.count.if(b, Sl.Defs.count(r, at)) == 1n : Nat}, z: Sp.And<Ctx.No(Sd.Name.is_eq(k, n)), Count(n, r)>,
  go: {Sl.Defs.count(r, at) == 1n : Nat} -> Count(n, r) -> Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.before(r, Bk.Def{n, Tn, v, on}, at), r)) ->
  Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.before.if(b, Bk.Def{n, Tn, v, on}, Bk.Def{k, T, u, o}, y => Sl.Defs.before(r, Bk.Def{n, Tn, v, on}, at), r), Con{Bk.Def{k, T, u, o}, r}):
  match b z:
    case True{} Sp.And{ne, c}:
      +d = {Bk.Def{n, Tn, v, on} : Bk.Def}
      +f = Fill(r, open, w)
      %Equal.sym(Bool, Sd.Name.is_eq(at, k), True{}, (%Np.name.eq(k, at, eb) : Ctx.Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) :
        {After(is_open, Con{d, Con{Bk.Def{k, T, u, o}, r}}, open, w, n, x) == Sh.News.put.if(_, d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(f, d, at)}) : Ctx.Defs()}
      %Equal.sym(Bk.Term, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v), v, hb) :
        {Con{Bk.Def{n, Tn, _, on}, After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x)} == Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(f, d, at)}} : Ctx.Defs()}
      %Equal.sym(Ctx.Defs(), Ins(f, d, at), f, ins_none(f, d, at, fill_count(r, open, w, at, Equal.cong(Nat, Nat, Fl.pred, 1n+Sl.Defs.count(r, at), 1n, hc)))) :
        {Con{d, After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x)} == Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, _}} : Ctx.Defs()}
      Equal.cong(Ctx.Defs(), Ctx.Defs(), y => Con{d, y}, After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x), Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, f},
        body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, r, open, w, n, x), f, ne, e, fill_same(r, is_open, open, w, n, x, e, c)))
    case False{} Sp.And{ne, c}:
      +d = {Bk.Def{n, Tn, v, on} : Bk.Def}
      %Equal.sym(Bool, Sd.Name.is_eq(at, k), False{}, Np.name.sym(k, at, eb)) :
        {After(is_open, Con{Bk.Def{k, T, u, o}, Sl.Defs.before(r, d, at)}, open, w, n, x) == Sh.News.put.if(_, d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(Fill(r, open, w), d, at)}) : Ctx.Defs()}
      body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, Sl.Defs.before(r, d, at), open, w, n, x), Ins(Fill(r, open, w), d, at), ne, e, go(hc, c))

def inserts(ds: Ctx.Defs(), +is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +at: Ctx.Name(), +e: Fl.Fits(open, w), +hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term},
  hc: {Sl.Defs.count(ds, at) == 1n : Nat}, hn: Count(n, ds)) -> Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.before(ds, Bk.Def{n, Tn, v, on}, at), ds):
  match ds:
    case Nil{}:
      Fl.zero_succ(Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, [Bk.Def{n, Tn, v, on}], Nil{}), 0n, hc)
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      insert_two(Sd.Name.is_eq(k, at), is_open, open, w, n, Tn, v, on, x, at, k, T, u, o, r, e, hb, {==}, hc, count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), hn), y => z => inserts(r, is_open, open, w, n, Tn, v, on, x, at, e, hb, y, z))

# the body of the new def: its own one
def drop_none_if(b: Bool, +j: Ctx.Name(), +n: Ctx.Name(), +rest: Ctx.Names(), eb: {Sd.Name.is_eq(j, n) == b : Bool}, ih: Ctx.No(Th.Names.has(rest, n))) -> Ctx.No(Th.Names.has(Sl.Names.drop.if(b, j, rest), n)):
  match b:
    case True{}:
      ih
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, eb) : Ctx.No(Bool.or(_, Th.Names.has(rest, n)))
      ih

def drop_none(open: Ctx.Names(), +n: Ctx.Name()) -> Ctx.No(Th.Names.has(Sl.Names.drop(open, n), n)):
  match open:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      drop_none_if(Sd.Name.is_eq(j, n), j, n, Sl.Names.drop(rest, n), {==}, drop_none(rest, n))

def body_last(open: Ctx.Names(), w: Ctx.World(), +n: Ctx.Name(), +x: Bk.Term, +v: Bk.Term, +h: Ctx.No(Th.Names.has(open, n)), e: Fl.Fits(open, w)) -> {D.World.body(List.append(&2, Ctx.Name(), open, [n]), List.append(&2, Bk.Term, w, [x]), n, v) == x : Bk.Term}:
  match open w:
    case Nil{} Nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {D.World.body.if(_, x, v) == x : Bk.Term}
      {==}
    case Nil{} Con{+y, +ys}:
      Fl.succ_zero({D.World.body([n], List.append(&2, Bk.Term, Con{y, ys}, [x]), n, v) == x : Bk.Term}, List.length(&2, Bk.Term, ys), e)
    case Con{+j, +rest} Nil{}:
      Fl.zero_succ({D.World.body(List.append(&2, Ctx.Name(), Con{j, rest}, [n]), [x], n, v) == x : Bk.Term}, List.length(&2, Ctx.Name(), rest), e)
    case Con{+j, +rest} Con{+y, +ys}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {D.World.body.if(_, y, D.World.body(List.append(&2, Ctx.Name(), rest, [n]), List.append(&2, Bk.Term, ys, [x]), n, v)) == x : Bk.Term}
      body_last(rest, ys, n, x, v, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h), Fl.fits_pred(rest, ys, e))

def own_body(is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +x: Bk.Term, +v: Bk.Term, e: Fl.Fits(open, w), hx: {is_open == True{} : Bool} -> {x == v : Bk.Term}) -> {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term}:
  match is_open:
    case True{}:
      Equal.trans(Bk.Term, D.World.body(List.append(&2, Ctx.Name(), Sl.Names.drop(open, n), [n]), List.append(&2, Bk.Term, E.World.drop(open, w, n), [x]), n, v), x, v,
        body_last(Sl.Names.drop(open, n), E.World.drop(open, w, n), n, x, v, drop_none(open, n), Fl.fits_drop(open, w, n, e)), hx({==}))
    case False{}:
      no_body(Sl.Names.drop(open, n), E.World.drop(open, w, n), n, v, drop_none(open, n))

def get_first(+n: Ctx.Name(), -d: Bk.Def, -m: Maybe<Bk.Def>) -> {Ev.Book.get.if(Sd.Name.is_eq(n, n), d, m) == Some{d} : Maybe<Bk.Def>}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Ev.Book.get.if(_, d, m) == Some{d} : Maybe<Bk.Def>}
  {==}

def get_new_two(b: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Ctx.Name(), +k: Ctx.Name(), +Tk: Bk.Term, +u: Bk.Term, +ok: Bool, +r: Ctx.Defs(), z: Sp.And<Ctx.No(Sd.Name.is_eq(k, n)), Count(n, r)>,
  go: Count(n, r) -> {Ev.Book.get(Sl.Defs.before(r, Bk.Def{n, T, v, o}, at), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) ->
  {Ev.Book.get(Sl.Defs.before.if(b, Bk.Def{n, T, v, o}, Bk.Def{k, Tk, u, ok}, y => Sl.Defs.before(r, Bk.Def{n, T, v, o}, at), r), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}:
  match b z:
    case True{} _:
      get_first(n, Bk.Def{n, T, v, o}, Ev.Book.get(Con{Bk.Def{k, Tk, u, ok}, r}, n))
    case False{} Sp.And{ne, c}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, n), False{}, ne) : {Ev.Book.get.if(_, Bk.Def{k, Tk, u, ok}, Ev.Book.get(Sl.Defs.before(r, Bk.Def{n, T, v, o}, at), n)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}
      go(c)

def get_new(ds: Ctx.Defs(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Ctx.Name(), h: Count(n, ds)) -> {Ev.Book.get(Sl.Defs.before(ds, Bk.Def{n, T, v, o}, at), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      get_first(n, Bk.Def{n, T, v, o}, None{})
    case Con{Bk.Def{+k, +Tk, +u, +ok}, +r}:
      get_new_two(Sd.Name.is_eq(k, at), n, T, v, o, at, k, Tk, u, ok, r, count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), h), y => get_new(r, n, T, v, o, at, y))

# A def in the place of another one
# ---------------------------------
#
# The old def goes, and the new one goes before the def that stood after the old one

def less_none_two(+k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Ctx.Defs(), +n: Ctx.Name(), z: Sp.And<Ctx.No(Sd.Name.is_eq(k, n)), Count(n, r)>, go: Count(n, r) -> {Sl.Defs.drop(r, [n]) == r : Ctx.Defs()}) -> {Sl.Defs.drop(Con{Bk.Def{k, T, u, o}, r}, [n]) == Con{Bk.Def{k, T, u, o}, r} : Ctx.Defs()}:
  match z:
    case Sp.And{ne, c}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, ne)) : {Sl.Defs.drop.if(Bool.or(_, False{}), Bk.Def{k, T, u, o}, Sl.Defs.drop(r, [n])) == Con{Bk.Def{k, T, u, o}, r} : Ctx.Defs()}
      Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{Bk.Def{k, T, u, o}, x}, Sl.Defs.drop(r, [n]), r, go(c))

# no def has the name n
def less_none(ds: Ctx.Defs(), +n: Ctx.Name(), h: Count(n, ds)) -> {Sl.Defs.drop(ds, [n]) == ds : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      less_none_two(k, T, u, o, r, n, count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), h), y => less_none(r, n, y))

def Next(ds: Ctx.Defs(), +n: Ctx.Name()) -> Maybe<&2, Ctx.Name()>:
  Ob.Names.next(Sl.Defs.names(ds), n)

# the first def of r has the name at
def First(r: Ctx.Defs(), +n: Ctx.Name(), +at: Ctx.Name()) -> Data:
  +r = r
  {Ob.Names.next.if(True{}, Sl.Defs.names(r), u => Next(r, n)) == Some{at} : Maybe<&2, Ctx.Name()>}

def none_next(-G: Type, -at: Ctx.Name(), h: {None{} == Some{at} : Maybe<&2, Ctx.Name()>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Ctx.Name()>, Bool, m => Maybe.is_some(&2, Ctx.Name(), m), None{}, Some{at}, h))

def name_or(m: Maybe<&2, Ctx.Name()>) -> Ctx.Name():
  match m:
    case Some{k}:
      k
    case None{}:
      Nil{}

def is_name(+a: Ctx.Name(), +b: Ctx.Name(), h: {Some{a} == Some{b} : Maybe<&2, Ctx.Name()>}) -> Ctx.Is(Sd.Name.is_eq(a, b)):
  %Equal.cong(Maybe<&2, Ctx.Name()>, Ctx.Name(), m => name_or(m), Some{a}, Some{b}, h) : Ctx.Is(Sd.Name.is_eq(a, _))
  Np.name.refl(a)

def yes_no(-G: Type, -a: Bool, h: Ctx.Is(a), n: Ctx.No(a)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, a, False{}, Equal.sym(Bool, a, True{}, h), n))

def no_first(-G: Type, -b: Bool, -c: Nat, h: Ctx.Is(b), z: Sp.And<Ctx.No(b), {c == 0n : Nat}>) -> G:
  match z:
    case Sp.And{ne, _}:
      yes_no(G, b, h, ne)

def first_there(-G: Type, r: Ctx.Defs(), +n: Ctx.Name(), +at: Ctx.Name(), hx: First(r, n, at), c: Count(at, r)) -> G:
  match r:
    case Nil{}:
      none_next(G, at, hx)
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      no_first(G, Sd.Name.is_eq(k, at), Sl.Defs.count(r, at), is_name(k, at, hx), count_zero(Sd.Name.is_eq(k, at), Sl.Defs.count(r, at), c))

def zero_tail(-b: Bool, -c: Nat, z: Sp.And<Ctx.No(b), {c == 0n : Nat}>) -> {c == 0n : Nat}:
  match z:
    case Sp.And{_, c}:
      c

def next_step(-G: Type, b: Bool, +r: Ctx.Defs(), +n: Ctx.Name(), +at: Ctx.Name(), hx: {Ob.Names.next.if(b, Sl.Defs.names(r), u => Next(r, n)) == Some{at} : Maybe<&2, Ctx.Name()>}, c: Count(at, r), go: {Next(r, n) == Some{at} : Maybe<&2, Ctx.Name()>} -> Count(at, r) -> G) -> G:
  match b:
    case True{}:
      first_there(G, r, n, at, hx, c)
    case False{}:
      go(hx, c)

# the def after n is there
def next_there(-G: Type, ds: Ctx.Defs(), +n: Ctx.Name(), +at: Ctx.Name(), hx: {Next(ds, n) == Some{at} : Maybe<&2, Ctx.Name()>}, c: Count(at, ds)) -> G:
  match ds:
    case Nil{}:
      none_next(G, at, hx)
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      next_step(G, Sd.Name.is_eq(k, n), r, n, at, hx, zero_tail(Sd.Name.is_eq(k, at), Sl.Defs.count(r, at), count_zero(Sd.Name.is_eq(k, at), Sl.Defs.count(r, at), c)), a => b => next_there(G, r, n, at, a, b))

# a def that is there after the one of the name k: k is another name, and it is there once
def once_after(b: Bool, -c: Nat, h: {Sl.Defs.count.if(b, c) == 1n : Nat}, no: {c == 0n : Nat} -> Empty) -> Sp.And<Ctx.No(b), {c == 1n : Nat}>:
  match b:
    case True{}:
      Empty.absurd(Sp.And<Ctx.No(True{}), {c == 1n : Nat}>, no(Equal.cong(Nat, Nat, Fl.pred, 1n+c, 1n, h)))
    case False{}:
      Sp.And{{==}, h}

def one_first(b: Bool, -c: Nat, e: Ctx.Is(b), h: {Sl.Defs.count.if(b, c) == 1n : Nat}) -> {c == 0n : Nat}:
  match b:
    case True{}:
      Equal.cong(Nat, Nat, Fl.pred, 1n+c, 1n, h)
    case False{}:
      K.ff({c == 0n : Nat}, e)

def Moves(+is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +x: Bk.Term, +d: Bk.Def, +at: Ctx.Name(), after: Ctx.Defs(), ds: Ctx.Defs()) -> Data:
  {After(is_open, after, open, w, n, x) == Ins(Sl.Defs.drop(Fill(ds, open, w), [n]), d, at) : Ctx.Defs()}

def ins_first(r: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +at: Ctx.Name(), +d: Bk.Def, +hx: First(r, n, at), hc: {Sl.Defs.count(r, at) == 1n : Nat}) -> {Con{d, Fill(r, open, w)} == Ins(Fill(r, open, w), d, at) : Ctx.Defs()}:
  match r:
    case Nil{}:
      none_next({[d] == Nil{} : Ctx.Defs()}, at, hx)
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      +f = Fill(r, open, w)
      +e = is_name(k, at, hx)
      %Equal.sym(Bool, Sd.Name.is_eq(at, k), True{}, (%Np.name.eq(k, at, e) : Ctx.Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) :
        {Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, f}} == Sh.News.put.if(_, d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(f, d, at)}) : Ctx.Defs()}
      %Equal.sym(Ctx.Defs(), Ins(f, d, at), f, ins_none(f, d, at, fill_count(r, open, w, at, one_first(Sd.Name.is_eq(k, at), Sl.Defs.count(r, at), e, hc)))) :
        {Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, f}} == Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, _}} : Ctx.Defs()}
      {==}

def move_two(b: Bool, +is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +at: Ctx.Name(), +k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Ctx.Defs(), +e: Fl.Fits(open, w),
  hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term}, +eb: {Sd.Name.is_eq(k, n) == b : Bool}, hn: {Sl.Defs.count.if(b, Sl.Defs.count(r, n)) == 1n : Nat},
  +hx: {Ob.Names.next.if(b, Sl.Defs.names(r), y => Next(r, n)) == Some{at} : Maybe<&2, Ctx.Name()>}, z: Sp.And<Ctx.No(Sd.Name.is_eq(k, at)), {Sl.Defs.count(r, at) == 1n : Nat}>,
  go: {Sl.Defs.count(r, n) == 1n : Nat} -> {Next(r, n) == Some{at} : Maybe<&2, Ctx.Name()>} -> {Sl.Defs.count(r, at) == 1n : Nat} -> Moves(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), r)) ->
  Moves(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.put.if(b, Bk.Def{n, Tn, v, on}, Bk.Def{k, T, u, o}, y => Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), r), Con{Bk.Def{k, T, u, o}, r}):
  match b z:
    case True{} Sp.And{_, ca}:
      +d = {Bk.Def{n, Tn, v, on} : Bk.Def}
      +f = Fill(r, open, w)
      +c0 = {Equal.cong(Nat, Nat, Fl.pred, 1n+Sl.Defs.count(r, n), 1n, hn) : Count(n, r)}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%Np.name.eq(k, n, eb) : Ctx.Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) :
        {After(is_open, Con{d, r}, open, w, n, x) == Ins(Sl.Defs.drop.if(Bool.or(_, False{}), Bk.Def{k, T, D.World.body(open, w, k, u), o}, Sl.Defs.drop(f, [n])), d, at) : Ctx.Defs()}
      %Equal.sym(Ctx.Defs(), Sl.Defs.drop(f, [n]), f, less_none(f, n, fill_count(r, open, w, n, c0))) : {After(is_open, Con{d, r}, open, w, n, x) == Ins(_, d, at) : Ctx.Defs()}
      %Equal.sym(Bk.Term, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v), v, hb) : {Con{Bk.Def{n, Tn, _, on}, After(is_open, r, open, w, n, x)} == Ins(f, d, at) : Ctx.Defs()}
      %Equal.sym(Ctx.Defs(), After(is_open, r, open, w, n, x), f, fill_same(r, is_open, open, w, n, x, e, c0)) : {Con{d, _} == Ins(f, d, at) : Ctx.Defs()}
      ins_first(r, open, w, n, at, d, hx, ca)
    case False{} Sp.And{na, ca}:
      +d = {Bk.Def{n, Tn, v, on} : Bk.Def}
      +g = Sl.Defs.drop(Fill(r, open, w), [n])
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, eb)) :
        {After(is_open, Con{Bk.Def{k, T, u, o}, Sl.Defs.swap(r, d)}, open, w, n, x) == Ins(Sl.Defs.drop.if(Bool.or(_, False{}), Bk.Def{k, T, D.World.body(open, w, k, u), o}, g), d, at) : Ctx.Defs()}
      %Equal.sym(Bool, Sd.Name.is_eq(at, k), False{}, Np.name.sym(k, at, na)) :
        {After(is_open, Con{Bk.Def{k, T, u, o}, Sl.Defs.swap(r, d)}, open, w, n, x) == Sh.News.put.if(_, d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(g, d, at)}) : Ctx.Defs()}
      body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, Sl.Defs.swap(r, d), open, w, n, x), Ins(g, d, at), eb, e, go(hn, hx, ca))

def after_if(-G: Data, b: Bool, +r: Ctx.Defs(), +n: Ctx.Name(), +at: Ctx.Name(), hx: {Ob.Names.next.if(b, Sl.Defs.names(r), y => Next(r, n)) == Some{at} : Maybe<&2, Ctx.Name()>}, c: Count(at, r)) -> G:
  next_step(G, b, r, n, at, hx, c, x => y => next_there(G, r, n, at, x, y))

def moves(ds: Ctx.Defs(), +is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +at: Ctx.Name(), +e: Fl.Fits(open, w), +hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term},
  hn: {Sl.Defs.count(ds, n) == 1n : Nat}, +hx: {Next(ds, n) == Some{at} : Maybe<&2, Ctx.Name()>}, hc: {Sl.Defs.count(ds, at) == 1n : Nat}) -> Moves(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.swap(ds, Bk.Def{n, Tn, v, on}), ds):
  match ds:
    case Nil{}:
      none_next(Moves(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, [Bk.Def{n, Tn, v, on}], Nil{}), at, hx)
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      move_two(Sd.Name.is_eq(k, n), is_open, open, w, n, Tn, v, on, x, at, k, T, u, o, r, e, hb, {==}, hn, hx,
        once_after(Sd.Name.is_eq(k, at), Sl.Defs.count(r, at), hc, c => after_if(Empty, Sd.Name.is_eq(k, n), r, n, at, hx, c)), y => z => q => moves(r, is_open, open, w, n, Tn, v, on, x, at, e, hb, y, z, q))

def Ends(+is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +x: Bk.Term, +d: Bk.Def, after: Ctx.Defs(), ds: Ctx.Defs()) -> Data:
  {After(is_open, after, open, w, n, x) == Sl.Defs.add(Sl.Defs.drop(Fill(ds, open, w), [n]), d) : Ctx.Defs()}

def some_none(-G: Type, -k: Ctx.Name(), h: {Some{k} == None{} : Maybe<&2, Ctx.Name()>}) -> G:
  K.ft(G, Equal.cong(Maybe<&2, Ctx.Name()>, Bool, m => Maybe.is_some(&2, Ctx.Name(), m), Some{k}, None{}, h))

def end_two(b: Bool, r: Ctx.Defs(), +is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +e: Fl.Fits(open, w),
  hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term}, +eb: {Sd.Name.is_eq(k, n) == b : Bool}, hx: {Ob.Names.next.if(b, Sl.Defs.names(r), y => Next(r, n)) == None{} : Maybe<&2, Ctx.Name()>},
  go: {Next(r, n) == None{} : Maybe<&2, Ctx.Name()>} -> Ends(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), r)) ->
  Ends(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, Sl.Defs.put.if(b, Bk.Def{n, Tn, v, on}, Bk.Def{k, T, u, o}, y => Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), r), Con{Bk.Def{k, T, u, o}, r}):
  match b r:
    case True{} Nil{}:
      +d = {Bk.Def{n, Tn, v, on} : Bk.Def}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%Np.name.eq(k, n, eb) : Ctx.Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) :
        {After(is_open, [d], open, w, n, x) == Sl.Defs.add(Sl.Defs.drop.if(Bool.or(_, False{}), Bk.Def{k, T, D.World.body(open, w, k, u), o}, Nil{}), d) : Ctx.Defs()}
      %Equal.sym(Bk.Term, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v), v, hb) : {[Bk.Def{n, Tn, _, on}] == [d] : Ctx.Defs()}
      {==}
    case True{} Con{Bk.Def{+j, +Tj, +uj, +oj}, +r}:
      some_none(Ends(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, Con{Bk.Def{n, Tn, v, on}, Con{Bk.Def{j, Tj, uj, oj}, r}}, Con{Bk.Def{k, T, u, o}, Con{Bk.Def{j, Tj, uj, oj}, r}}), j, hx)
    case False{} +r:
      +d = {Bk.Def{n, Tn, v, on} : Bk.Def}
      +g = Sl.Defs.drop(Fill(r, open, w), [n])
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, eb)) :
        {After(is_open, Con{Bk.Def{k, T, u, o}, Sl.Defs.swap(r, d)}, open, w, n, x) == Sl.Defs.add(Sl.Defs.drop.if(Bool.or(_, False{}), Bk.Def{k, T, D.World.body(open, w, k, u), o}, g), d) : Ctx.Defs()}
      body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, Sl.Defs.swap(r, d), open, w, n, x), Sl.Defs.add(g, d), eb, e, go(hx))

# the book has no def n, or it is the last one
def ends(ds: Ctx.Defs(), +is_open: Bool, +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +e: Fl.Fits(open, w), +hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term},
  hx: {Next(ds, n) == None{} : Maybe<&2, Ctx.Name()>}) -> Ends(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, Sl.Defs.swap(ds, Bk.Def{n, Tn, v, on}), ds):
  match ds:
    case Nil{}:
      %Equal.sym(Bk.Term, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v), v, hb) : {[Bk.Def{n, Tn, _, on}] == [Bk.Def{n, Tn, v, on}] : Ctx.Defs()}
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      end_two(Sd.Name.is_eq(k, n), r, is_open, open, w, n, Tn, v, on, x, k, T, u, o, e, hb, {==}, hx, y => ends(r, is_open, open, w, n, Tn, v, on, x, e, hb, y))

def get_swap_two(b: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +k: Ctx.Name(), +Tk: Bk.Term, +u: Bk.Term, +ok: Bool, +r: Ctx.Defs(), eb: {Sd.Name.is_eq(k, n) == b : Bool}, ih: {Ev.Book.get(Sl.Defs.swap(r, Bk.Def{n, T, v, o}), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) ->
  {Ev.Book.get(Sl.Defs.put.if(b, Bk.Def{n, T, v, o}, Bk.Def{k, Tk, u, ok}, y => Sl.Defs.swap(r, Bk.Def{n, T, v, o}), r), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}:
  match b:
    case True{}:
      get_first(n, Bk.Def{n, T, v, o}, Ev.Book.get(r, n))
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, n), False{}, eb) : {Ev.Book.get.if(_, Bk.Def{k, Tk, u, ok}, Ev.Book.get(Sl.Defs.swap(r, Bk.Def{n, T, v, o}), n)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}
      ih

def get_swap(ds: Ctx.Defs(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool) -> {Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      get_first(n, Bk.Def{n, T, v, o}, None{})
    case Con{Bk.Def{+k, +Tk, +u, +ok}, +r}:
      get_swap_two(Sd.Name.is_eq(k, n), n, T, v, o, k, Tk, u, ok, r, {==}, get_swap(r, n, T, v, o))

def next_own(-G: Type, b: Bool, +r: Ctx.Defs(), +n: Ctx.Name(), hx: {Ob.Names.next.if(b, Sl.Defs.names(r), u => Next(r, n)) == Some{n} : Maybe<&2, Ctx.Name()>}, hn: {Sl.Defs.count.if(b, Sl.Defs.count(r, n)) == 1n : Nat}, go: {Next(r, n) == Some{n} : Maybe<&2, Ctx.Name()>} -> {Sl.Defs.count(r, n) == 1n : Nat} -> G) -> G:
  match b:
    case True{}:
      first_there(G, r, n, n, hx, Equal.cong(Nat, Nat, Fl.pred, 1n+Sl.Defs.count(r, n), 1n, hn))
    case False{}:
      go(hx, hn)

# the def after the only one of its name has another name
def next_twice(-G: Type, ds: Ctx.Defs(), +n: Ctx.Name(), hx: {Next(ds, n) == Some{n} : Maybe<&2, Ctx.Name()>}, hn: {Sl.Defs.count(ds, n) == 1n : Nat}) -> G:
  match ds:
    case Nil{}:
      none_next(G, n, hx)
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      next_own(G, Sd.Name.is_eq(k, n), r, n, hx, hn, a => b => next_twice(G, r, n, a, b))

def or_go(a: Bool, -b: Bool, -c: Bool, h: Ctx.Is(Bool.or(a, b)), go: Ctx.Is(b) -> Ctx.Is(c)) -> Ctx.Is(Bool.or(a, c)):
  match a:
    case True{}:
      {==}
    case False{}:
      go(h)

def stays_step(b: Bool, +k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Ctx.Defs(), +n: Ctx.Name(), +at: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(n, at)), +eb: {Sd.Name.is_eq(n, k) == b : Bool}, h: Ctx.Is(Bool.or(Sd.Name.is_eq(k, at), Th.Names.has(Sl.Defs.names(r), at))), go: Ctx.Is(Th.Names.has(Sl.Defs.names(r), at)) -> Ctx.Is(Th.Names.has(Sl.Defs.names(Sl.Defs.drop(r, [n])), at))) ->
  Ctx.Is(Th.Names.has(Sl.Defs.names(Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{k, T, u, o}, Sl.Defs.drop(r, [n]))), at)):
  match b:
    case True{}:
      +nk = {(%Np.name.eq(n, k, eb) : Ctx.No(Sd.Name.is_eq(_, at)); ne) : Ctx.No(Sd.Name.is_eq(k, at))}
      go((%nk : Ctx.Is(Bool.or(_, Th.Names.has(Sl.Defs.names(r), at))); h))
    case False{}:
      or_go(Sd.Name.is_eq(k, at), Th.Names.has(Sl.Defs.names(r), at), Th.Names.has(Sl.Defs.names(Sl.Defs.drop(r, [n])), at), h, go)

# another name is still there when the def n goes
def stays_there(ds: Ctx.Defs(), +n: Ctx.Name(), +at: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(n, at)), h: Ctx.Is(Th.Names.has(Sl.Defs.names(ds), at))) -> Ctx.Is(Th.Names.has(Sl.Defs.names(Sl.Defs.drop(ds, [n])), at)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      stays_step(Sd.Name.is_eq(n, k), k, T, u, o, r, n, at, ne, {==}, h, y => stays_there(r, n, at, ne, y))

# The shelf
# ---------

def Known(+i: D.Instance, k: Ctx.Name()) -> Maybe<&2, Bool>:
  Nm.Trie.get(Bool, k, H.Known(Sl.Instance.book(i)))

def Spot(+i: D.Instance, +f: Ctx.Defs(), +c: Sl.Change) -> Unit -> E.Spot:
  u => E.Change.spot(E.Mark.is_twice(Known(i, Sl.Change.name(c))), Sl.Change.name(c), H.Known(Sl.Instance.book(i)), f)

def BookAt(+i: D.Instance, +w: Ctx.World(), +c: Sl.Change) -> Ctx.Defs():
  D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))

# the one new body is all that the change does to the filled book
def body_book(+ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Nm.Trie.get(Bool, n, H.Known(ds)) == Some{False{}} : Maybe<&2, Bool>}, +hn: Ctx.No(Th.Names.has(open, n)), +e: Fl.Fits(open, w),
  ht: Ctx.Is(E.Type.is_same(E.Def.kept(Ev.Book.get(Fill(ds, open, w), n)), T)), hf: Ctx.Is(E.Flag.is_same(E.Def.kept(Ev.Book.get(Fill(ds, open, w), n)), o))) ->
  {BookAt(D.Instance{ds, open}, w, Sl.Change.put{Bk.Def{n, T, v, o}, False{}}) == With(Fill(ds, open, w), n, v) : Ctx.Defs()}:
  %Equal.sym(Bool, Nat.is_gt(Sl.Defs.count(ds, n), 1n), False{}, Oe.once_of(ds, n, hk)) :
    {Fill(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == With(Fill(ds, open, w), n, v) : Ctx.Defs()}
  %Equal.sym(Ctx.Names(), Sl.Names.drop(open, n), open, names_drop(open, n, hn)) : {Fill(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), _, E.World.drop(open, w, n)) == With(Fill(ds, open, w), n, v) : Ctx.Defs()}
  %Equal.sym(Ctx.World(), E.World.drop(open, w, n), w, world_drop(open, w, n, hn, e)) : {Fill(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), open, _) == With(Fill(ds, open, w), n, v) : Ctx.Defs()}
  swaps(ds, n, T, v, o, open, w, hn, Oe.once_of(ds, n, hk), ht, hf)

# without the def n, the others have the bodies that they had
def less_step(b: Bool, +n: Ctx.Name(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), eb: {Sd.Name.is_eq(n, k) == b : Bool}, ih: {Fill(Sl.Defs.drop(r, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == Sl.Defs.drop(Fill(r, open, w), [n]) : Ctx.Defs()}) ->
  {Fill(Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{k, T, v, o}, Sl.Defs.drop(r, [n])), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{k, T, D.World.body(open, w, k, v), o}, Sl.Defs.drop(Fill(r, open, w), [n])) : Ctx.Defs()}:
  match b:
    case True{}:
      ih
    case False{}:
      %Fl.body_drop(open, w, n, k, v, eb) : {Con{Bk.Def{k, T, D.World.body(Sl.Names.drop(open, n), E.World.drop(open, w, n), k, v), o}, Fill(Sl.Defs.drop(r, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n))} == Con{Bk.Def{k, T, _, o}, Sl.Defs.drop(Fill(r, open, w), [n])} : Ctx.Defs()}
      Equal.cong(Ctx.Defs(), Ctx.Defs(), z => Con{Bk.Def{k, T, D.World.body(Sl.Names.drop(open, n), E.World.drop(open, w, n), k, v), o}, z}, Fill(Sl.Defs.drop(r, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)), Sl.Defs.drop(Fill(r, open, w), [n]), ih)

def less_book(ds: Ctx.Defs(), +n: Ctx.Name(), +open: Ctx.Names(), +w: Ctx.World()) -> {Fill(Sl.Defs.drop(ds, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == Sl.Defs.drop(Fill(ds, open, w), [n]) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      less_step(Sd.Name.is_eq(n, k), n, k, T, v, o, r, open, w, {==}, less_book(r, n, open, w))

def and_both(-a: Bool, -b: Bool, ha: Ctx.Is(a), hb: Ctx.Is(b)) -> Ctx.Is(Bool.and(a, b)):
  %Equal.sym(Bool, a, True{}, ha) : Ctx.Is(Bool.and(_, b))
  hb

def not_not(b: Bool, h: Ctx.Is(Bool.not(b))) -> Ctx.No(b):
  match b:
    case True{}:
      K.ff(Ctx.No(True{}), h)
    case False{}:
      {==}

def none_zero(c: Nat, h: {H.Counted(c) == None{} : Maybe<&2, Bool>}) -> {c == 0n : Nat}:
  match c:
    case 0n:
      {==}
    case 1n:
      K.ft({1n == 0n : Nat}, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), Some{False{}}, None{}, h))
    case 2n+p:
      K.ft({2n+p == 0n : Nat}, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), Some{True{}}, None{}, h))

def once_one(c: Nat, h: {H.Counted(c) == Some{False{}} : Maybe<&2, Bool>}) -> {c == 1n : Nat}:
  match c:
    case 0n:
      K.ff({0n == 1n : Nat}, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), None{}, Some{False{}}, h))
    case 1n:
      {==}
    case 2n+p:
      Oe.once_not({2n+p == 1n : Nat}, True{}, h)

# the edit tells the count of a def by its name
def twice_gt(c: Nat) -> {E.Mark.is_twice(H.Counted(c)) == Nat.is_gt(c, 1n) : Bool}:
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+_:
      {==}

def not_twice(+ds: Ctx.Defs(), +n: Ctx.Name(), h: {E.Mark.is_twice(Nm.Trie.get(Bool, n, H.Known(ds))) == False{} : Bool}) -> {Nat.is_gt(Sl.Defs.count(ds, n), 1n) == False{} : Bool}:
  %twice_gt(Sl.Defs.count(ds, n)) : {_ == False{} : Bool}
  %H.counted(ds, n) : {E.Mark.is_twice(_) == False{} : Bool}
  h

def next_zero_two(+k: Ctx.Name(), +n: Ctx.Name(), +r: Ctx.Defs(), z: Sp.And<Ctx.No(Sd.Name.is_eq(k, n)), Count(n, r)>, go: Count(n, r) -> {Next(r, n) == None{} : Maybe<&2, Ctx.Name()>}) -> {Ob.Names.next.if(Sd.Name.is_eq(k, n), Sl.Defs.names(r), u => Next(r, n)) == None{} : Maybe<&2, Ctx.Name()>}:
  match z:
    case Sp.And{ne, c}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, n), False{}, ne) : {Ob.Names.next.if(_, Sl.Defs.names(r), u => Next(r, n)) == None{} : Maybe<&2, Ctx.Name()>}
      go(c)

# nothing stands after a def that is not there
def next_zero(ds: Ctx.Defs(), +n: Ctx.Name(), h: Count(n, ds)) -> {Next(ds, n) == None{} : Maybe<&2, Ctx.Name()>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      next_zero_two(k, n, r, count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), h), y => next_zero(r, n, y))

def next_one(c: Nat, +ds: Ctx.Defs(), +n: Ctx.Name(), -at: Ctx.Name(), hx: {Next(ds, n) == Some{at} : Maybe<&2, Ctx.Name()>}, ec: {Sl.Defs.count(ds, n) == c : Nat}, h: {Nat.is_gt(c, 1n) == False{} : Bool}) -> {c == 1n : Nat}:
  match c:
    case 0n:
      none_next({0n == 1n : Nat}, at, Equal.trans(Maybe<&2, Ctx.Name()>, None{}, Next(ds, n), Some{at}, Equal.sym(Maybe<&2, Ctx.Name()>, Next(ds, n), None{}, next_zero(ds, n, ec)), hx))
    case 1n:
      {==}
    case 2n+p:
      K.ft({2n+p == 1n : Nat}, h)

# the filled book after the change: the new def has its own body there
def put_book(is_open: Bool, +ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Ctx.Name(), +e: Fl.Fits(open, w), +hn: {Sl.Defs.count(ds, n) == 1n : Nat}, +hx: {Next(ds, n) == Some{at} : Maybe<&2, Ctx.Name()>}, +hc: {Sl.Defs.count(ds, at) == 1n : Nat}) ->
  {Fill(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open), E.World.change(Sl.Change.put{Bk.Def{n, T, v, o}, is_open}, open, w, u => V.Given.body(Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n)))) == Ins(Sl.Defs.drop(Fill(ds, open, w), [n]), Bk.Def{n, T, v, o}, at) : Ctx.Defs()}:
  match is_open:
    case True{}:
      +x = V.Given.body(Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n))
      moves(ds, True{}, open, w, n, T, v, o, x, at, e, own_body(True{}, open, w, n, x, v, e, y => Equal.cong(Maybe<Bk.Def>, Bk.Term, m => V.Given.body(m), Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n), Some{Bk.Def{n, T, v, o}}, get_swap(ds, n, T, v, o))), hn, hx, hc)
    case False{}:
      moves(ds, False{}, open, w, n, T, v, o, v, at, e, own_body(False{}, open, w, n, v, v, e, y => {==}), hn, hx, hc)

def other_there(b: Bool, +ds: Ctx.Defs(), +n: Ctx.Name(), +at: Ctx.Name(), hx: {Next(ds, n) == Some{at} : Maybe<&2, Ctx.Name()>}, hn: {Sl.Defs.count(ds, n) == 1n : Nat}, eb: {Sd.Name.is_eq(n, at) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      next_twice({True{} == False{} : Bool}, ds, n, (%Equal.sym(Ctx.Name(), n, at, Np.name.eq(n, at, eb)) : {Next(ds, n) == Some{_} : Maybe<&2, Ctx.Name()>}; hx), hn)
    case False{}:
      {==}

# the filled book after the change, when the def goes to the end
def put_last(is_open: Bool, +ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +e: Fl.Fits(open, w), +hx: {Next(ds, n) == None{} : Maybe<&2, Ctx.Name()>}) ->
  {Fill(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open), E.World.change(Sl.Change.put{Bk.Def{n, T, v, o}, is_open}, open, w, u => V.Given.body(Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n)))) == Sl.Defs.add(Sl.Defs.drop(Fill(ds, open, w), [n]), Bk.Def{n, T, v, o}) : Ctx.Defs()}:
  match is_open:
    case True{}:
      +x = V.Given.body(Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n))
      ends(ds, True{}, open, w, n, T, v, o, x, e, own_body(True{}, open, w, n, x, v, e, y => Equal.cong(Maybe<Bk.Def>, Bk.Term, m => V.Given.body(m), Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n), Some{Bk.Def{n, T, v, o}}, get_swap(ds, n, T, v, o))), hx)
    case False{}:
      ends(ds, False{}, open, w, n, T, v, o, v, e, own_body(False{}, open, w, n, v, v, e, y => {==}), hx)

def Put(+ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +d: Bk.Def, +is_open: Bool) -> Ctx.Defs():
  BookAt(D.Instance{ds, open}, w, Sl.Change.put{d, is_open})

# at: the name after the def, once in the book
def put_with(+ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +is_open: Bool, +x: Sh.Shelf, +at: Ctx.Name(), +e: Fl.Fits(open, w), +ex: Sp.Shelf.For<x, Fill(ds, open, w)>, +hg: {Nat.is_gt(Sl.Defs.count(ds, n), 1n) == False{} : Bool}, +hx: {Next(ds, n) == Some{at} : Maybe<&2, Ctx.Name()>},
  +ea: {Nm.Trie.get(Bool, at, H.Known(ds)) == Some{False{}} : Maybe<&2, Bool>}) -> Sp.Shelf.For<Sh.Shelf.with(Sh.Shelf.less(x, n), Nil{}, [Sh.New{Bk.Def{n, T, v, o}, at}]), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>:
  +g = Sl.Defs.drop(Fill(ds, open, w), [n])
  +hn = next_one(Sl.Defs.count(ds, n), ds, n, at, hx, {==}, hg)
  +hc = once_one(Sl.Defs.count(ds, at), (%H.counted(ds, at) : {_ == Some{False{}} : Maybe<&2, Bool>}; ea))
  Sp.For.with{Sh.Shelf.less(x, n), g, Nil{}, [Sh.New{Bk.Def{n, T, v, o}, at}], Sp.For.less{x, Fill(ds, open, w), n, ex, {==}, {==}}, {==},
    and_both(Th.Names.has(Sl.Defs.names(g), at), True{}, stays_there(Fill(ds, open, w), n, at, other_there(Sd.Name.is_eq(n, at), ds, n, at, hx, hn, {==}), (%Equal.sym(Ctx.Names(), Sl.Defs.names(Fill(ds, open, w)), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : Ctx.Is(Th.Names.has(_, at)); Oe.there_of(ds, at, ea))), {==}), {==},
    (%Equal.sym(Bool, Nat.is_gt(Sl.Defs.count(ds, n), 1n), False{}, hg) :
        {Fill(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open), E.World.change(Sl.Change.put{Bk.Def{n, T, v, o}, is_open}, open, w, u => V.Given.body(Ev.Book.get(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), n)))) == Ins(g, Bk.Def{n, T, v, o}, at) : Ctx.Defs()}
      put_book(is_open, ds, open, w, n, T, v, o, at, e, hn, hx, hc))}

def put_if(m: Maybe<&2, Bool>, +ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +is_open: Bool, +x: Sh.Shelf, +at: Ctx.Name(), +e: Fl.Fits(open, w), +ex: Sp.Shelf.For<x, Fill(ds, open, w)>, +hg: {Nat.is_gt(Sl.Defs.count(ds, n), 1n) == False{} : Bool}, +hx: {Next(ds, n) == Some{at} : Maybe<&2, Ctx.Name()>},
  em: {Nm.Trie.get(Bool, at, H.Known(ds)) == m : Maybe<&2, Bool>}) -> Sp.Shelf.For<E.Shelf.put(E.Spot.if(m, at), Bk.Def{n, T, v, o}, x, u => Sh.Shelf.of(Put(ds, open, w, Bk.Def{n, T, v, o}, is_open))), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>:
  match m:
    case Some{False{}}:
      put_with(ds, open, w, n, T, v, o, is_open, x, at, e, ex, hg, hx, em)
    case Some{True{}}:
      Sp.For.of{{==}}
    case None{}:
      Sp.For.of{{==}}

def put_next(m: Maybe<&2, Ctx.Name()>, +ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +is_open: Bool, +x: Sh.Shelf, +e: Fl.Fits(open, w), +ex: Sp.Shelf.For<x, Fill(ds, open, w)>, +hg: {Nat.is_gt(Sl.Defs.count(ds, n), 1n) == False{} : Bool}, +em: {Next(ds, n) == m : Maybe<&2, Ctx.Name()>}) ->
  Sp.Shelf.For<E.Shelf.put(E.Spot.of(m, H.Known(ds)), Bk.Def{n, T, v, o}, x, u => Sh.Shelf.of(Put(ds, open, w, Bk.Def{n, T, v, o}, is_open))), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>:
  match m:
    case Some{+at}:
      put_if(Nm.Trie.get(Bool, at, H.Known(ds)), ds, open, w, n, T, v, o, is_open, x, at, e, ex, hg, em, {==})
    case None{}:
      Sp.For.end{Sh.Shelf.less(x, n), Sl.Defs.drop(Fill(ds, open, w), [n]), Bk.Def{n, T, v, o}, Sp.For.less{x, Fill(ds, open, w), n, ex, {==}, {==}}, {==},
        (%Equal.sym(Bool, Nat.is_gt(Sl.Defs.count(ds, n), 1n), False{}, hg) :
            {Fill(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open), E.World.change(Sl.Change.put{Bk.Def{n, T, v, o}, is_open}, open, w, u => V.Given.body(Ev.Book.get(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), n)))) == Sl.Defs.add(Sl.Defs.drop(Fill(ds, open, w), [n]), Bk.Def{n, T, v, o}) : Ctx.Defs()}
          put_last(is_open, ds, open, w, n, T, v, o, e, em))}

def put_for(twice: Bool, +ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +is_open: Bool, +x: Sh.Shelf, +e: Fl.Fits(open, w), +ex: Sp.Shelf.For<x, Fill(ds, open, w)>, et: {E.Mark.is_twice(Known(D.Instance{ds, open}, n)) == twice : Bool}) ->
  Sp.Shelf.For<E.Shelf.put(E.Change.spot(twice, n, H.Known(ds), Fill(ds, open, w)), Bk.Def{n, T, v, o}, x, u => Sh.Shelf.of(Put(ds, open, w, Bk.Def{n, T, v, o}, is_open))), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>:
  match twice:
    case True{}:
      Sp.For.of{{==}}
    case False{}:
      %Equal.sym(Maybe<&2, Ctx.Name()>, E.Defs.next(Fill(ds, open, w), n), Ob.Names.next(Sl.Defs.names(Fill(ds, open, w)), n), Ob.next_is(Fill(ds, open, w), n)) :
        Sp.Shelf.For<E.Shelf.put(E.Spot.of(_, H.Known(ds)), Bk.Def{n, T, v, o}, x, u => Sh.Shelf.of(Put(ds, open, w, Bk.Def{n, T, v, o}, is_open))), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>
      %Equal.sym(Ctx.Names(), Sl.Defs.names(Fill(ds, open, w)), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) :
        Sp.Shelf.For<E.Shelf.put(E.Spot.of(Ob.Names.next(_, n), H.Known(ds)), Bk.Def{n, T, v, o}, x, u => Sh.Shelf.of(Put(ds, open, w, Bk.Def{n, T, v, o}, is_open))), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>
      put_next(Next(ds, n), ds, open, w, n, T, v, o, is_open, x, e, ex, not_twice(ds, n, et), {==})

# the def before the change, in the filled book
def Old(+i: D.Instance, +w: Ctx.World(), +c: Sl.Change) -> Maybe<&2, Bk.Def>:
  E.Def.kept(Ev.Book.get(D.Instance.fill(i, w), Sl.Change.name(c)))

# x: the shelf of the filled book before the change
def shelf_if(b: Bool, typed: Bool, m: Maybe<&2, Bool>, i: D.Instance, c: Sl.Change, +w: Ctx.World(), +x: Sh.Shelf, +e: Fl.Fits(Sl.Instance.open(i), w), +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +em: {Known(i, Sl.Change.name(c)) == m : Maybe<&2, Bool>},
  et: {E.Change.is_typed(m, c, Old(i, w, c)) == typed : Bool}, eb: {E.Change.is_body(typed, c, Sl.Instance.open(i), Old(i, w, c)) == b : Bool}) ->
  Sp.Shelf.For<E.Shelf.change(b, False{}, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>:
  match b typed m i c:
    case False{} _ _ D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, +is_open}:
      put_for(E.Mark.is_twice(Known(D.Instance{ds, open}, n)), ds, open, w, n, T, v, o, is_open, x, e, ex, {==})
    case False{} _ _ +i Sl.Change.before{+d, +at, +o}:
      Sp.For.of{{==}}
    case False{} _ _ D.Instance{+ds, +open} Sl.Change.drop{+n}:
      Sp.For.less{x, Fill(ds, open, w), n, ex, {==}, less_book(ds, n, open, w)}
    case True{} False{} _ +i +c:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>, eb)
    case True{} True{} Some{False{}} D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, False{}}:
      +f = Fill(ds, open, w)
      +eb2 = {eb : Ctx.Is(Bool.and(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(E.Def.kept(Ev.Book.get(f, n)), o)))}
      Sp.For.with{x, f, [Sl.Choice{n, v}], Nil{}, ex,
        and_both(Th.Names.has(Sl.Defs.names(f), n), True{}, (%Equal.sym(Ctx.Names(), Sl.Defs.names(f), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : Ctx.Is(Th.Names.has(_, n)); Oe.there_of(ds, n, em)), {==}), {==}, {==},
        body_book(ds, open, w, n, T, v, o, em, not_not(Th.Names.has(open, n), K.and.l(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(E.Def.kept(Ev.Book.get(f, n)), o), eb2)), e, et,
          K.and.r(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(E.Def.kept(Ev.Book.get(f, n)), o), eb2))}
    case True{} True{} m +i Sl.Change.put{Bk.Def{+n, +T, +v, +o}, True{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Spot(i, D.Instance.fill(i, w), Sl.Change.put{Bk.Def{n, T, v, o}, True{}}), Sl.Change.put{Bk.Def{n, T, v, o}, True{}}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.put{Bk.Def{n, T, v, o}, True{}}))), BookAt(i, w, Sl.Change.put{Bk.Def{n, T, v, o}, True{}})>, eb)
    case True{} True{} m +i Sl.Change.before{+d, +at, +o}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Spot(i, D.Instance.fill(i, w), Sl.Change.before{d, at, o}), Sl.Change.before{d, at, o}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.before{d, at, o}))), BookAt(i, w, Sl.Change.before{d, at, o})>, eb)
    case True{} True{} m +i Sl.Change.drop{+k}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Spot(i, D.Instance.fill(i, w), Sl.Change.drop{k}), Sl.Change.drop{k}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.drop{k}))), BookAt(i, w, Sl.Change.drop{k})>, eb)
    case True{} True{} None{} +i Sl.Change.put{+d, False{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Spot(i, D.Instance.fill(i, w), Sl.Change.put{d, False{}}), Sl.Change.put{d, False{}}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.put{d, False{}}))), BookAt(i, w, Sl.Change.put{d, False{}})>, et)
    case True{} True{} Some{True{}} +i Sl.Change.put{+d, False{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Spot(i, D.Instance.fill(i, w), Sl.Change.put{d, False{}}), Sl.Change.put{d, False{}}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.put{d, False{}}))), BookAt(i, w, Sl.Change.put{d, False{}})>, et)

# the new def before another one is all that the change does to the filled book
def new_book(there: Nat, +ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Ctx.Name(), +is_open: Bool, +x: Bk.Term, +ez: {there == 0n : Nat}, +hn: Count(n, ds), hk: {Sl.Defs.count(ds, at) == 1n : Nat}, +e: Fl.Fits(open, w),
  hx: {is_open == True{} : Bool} -> {x == V.Given.body(Ev.Book.get(Sl.Defs.insert(there, ds, Bk.Def{n, T, v, o}, at), n)) : Bk.Term}) -> {After(is_open, Sl.Defs.insert(there, ds, Bk.Def{n, T, v, o}, at), open, w, n, x) == Ins(Fill(ds, open, w), Bk.Def{n, T, v, o}, at) : Ctx.Defs()}:
  match there:
    case 0n:
      inserts(ds, is_open, open, w, n, T, v, o, x, at, e,
        own_body(is_open, open, w, n, x, v, e, y => Equal.trans(Bk.Term, x, V.Given.body(Ev.Book.get(Sl.Defs.before(ds, Bk.Def{n, T, v, o}, at), n)), v, hx(y),
          Equal.cong(Maybe<Bk.Def>, Bk.Term, m => V.Given.body(m), Ev.Book.get(Sl.Defs.before(ds, Bk.Def{n, T, v, o}, at), n), Some{Bk.Def{n, T, v, o}}, get_new(ds, n, T, v, o, at, hn)))), hk, hn)
    case 1n+p:
      Fl.succ_zero({After(is_open, Sl.Defs.put(ds, Bk.Def{n, T, v, o}), open, w, n, x) == Ins(Fill(ds, open, w), Bk.Def{n, T, v, o}, at) : Ctx.Defs()}, p, ez)

def Place(+i: D.Instance, c: Sl.Change) -> Maybe<&2, Bool>:
  E.Change.place(c, H.Known(Sl.Instance.book(i)))

def New(b: Bool, +i: D.Instance, +w: Ctx.World(), +c: Sl.Change, x: Sh.Shelf) -> Data:
  Sp.Shelf.For<E.Shelf.change(b, True{}, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>

def new_for(is_open: Bool, +ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Ctx.Name(), +x: Sh.Shelf, +e: Fl.Fits(open, w), +ex: Sp.Shelf.For<x, Fill(ds, open, w)>, +hz: Count(n, ds), +hk: {Sl.Defs.count(ds, at) == 1n : Nat},
  +ht: Ctx.Is(Bool.and(Th.Names.has(Sl.Defs.names(Fill(ds, open, w)), at), True{}))) -> New(False{}, D.Instance{ds, open}, w, Sl.Change.before{Bk.Def{n, T, v, o}, at, is_open}, x):
  match is_open:
    case True{}:
      +c = Sl.Defs.count(ds, n)
      Sp.For.with{x, Fill(ds, open, w), Nil{}, [Sh.New{Bk.Def{n, T, v, o}, at}], ex, {==}, ht, {==}, new_book(c, ds, open, w, n, T, v, o, at, True{}, V.Given.body(Ev.Book.get(Sl.Defs.insert(c, ds, Bk.Def{n, T, v, o}, at), n)), hz, hz, hk, e, y => {==})}
    case False{}:
      +c = Sl.Defs.count(ds, n)
      Sp.For.with{x, Fill(ds, open, w), Nil{}, [Sh.New{Bk.Def{n, T, v, o}, at}], ex, {==}, ht, {==}, new_book(c, ds, open, w, n, T, v, o, at, False{}, v, hz, hz, hk, e, y => K.ff({v == V.Given.body(Ev.Book.get(Sl.Defs.insert(c, ds, Bk.Def{n, T, v, o}, at), n)) : Bk.Term}, y))}

def new_with(+is_open: Bool, +ds: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.World(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Ctx.Name(), +x: Sh.Shelf, +e: Fl.Fits(open, w), +ex: Sp.Shelf.For<x, Fill(ds, open, w)>, em: {Known(D.Instance{ds, open}, n) == None{} : Maybe<&2, Bool>}, +ep: {Known(D.Instance{ds, open}, at) == Some{False{}} : Maybe<&2, Bool>}) ->
  New(False{}, D.Instance{ds, open}, w, Sl.Change.before{Bk.Def{n, T, v, o}, at, is_open}, x):
  new_for(is_open, ds, open, w, n, T, v, o, at, x, e, ex, none_zero(Sl.Defs.count(ds, n), (%H.counted(ds, n) : {_ == None{} : Maybe<&2, Bool>}; em)), once_one(Sl.Defs.count(ds, at), (%H.counted(ds, at) : {_ == Some{False{}} : Maybe<&2, Bool>}; ep)),
    and_both(Th.Names.has(Sl.Defs.names(Fill(ds, open, w)), at), True{}, (%Equal.sym(Ctx.Names(), Sl.Defs.names(Fill(ds, open, w)), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : Ctx.Is(Th.Names.has(_, at)); Oe.there_of(ds, at, ep)), {==}))

def shelf_new(m: Maybe<&2, Bool>, pl: Maybe<&2, Bool>, b: Bool, typed: Bool, c: Sl.Change, i: D.Instance, +w: Ctx.World(), +x: Sh.Shelf, +e: Fl.Fits(Sl.Instance.open(i), w), +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, em: {Known(i, Sl.Change.name(c)) == m : Maybe<&2, Bool>}, ep: {Place(i, c) == pl : Maybe<&2, Bool>},
  en: {E.Change.is_new(m, pl, c) == True{} : Bool}, eb: {E.Change.is_body(typed, c, Sl.Instance.open(i), Old(i, w, c)) == b : Bool}) -> New(b, i, w, c, x):
  match m pl b typed c i:
    case None{} Some{False{}} False{} _ Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, +is_open} D.Instance{+ds, +open}:
      new_with(is_open, ds, open, w, n, T, v, o, at, x, e, ex, em, ep)
    case None{} Some{False{}} True{} True{} Sl.Change.before{d, at, o} i:
      K.ff(New(True{}, i, w, Sl.Change.before{d, at, o}, x), eb)
    case None{} Some{False{}} True{} False{} Sl.Change.before{d, at, o} i:
      K.ff(New(True{}, i, w, Sl.Change.before{d, at, o}, x), eb)
    case None{} Some{False{}} b _ Sl.Change.put{d, o} i:
      K.ff(New(b, i, w, Sl.Change.put{d, o}, x), en)
    case None{} Some{False{}} b _ Sl.Change.drop{k} i:
      K.ff(New(b, i, w, Sl.Change.drop{k}, x), en)
    case None{} Some{True{}} b _ c i:
      K.ff(New(b, i, w, c, x), en)
    case None{} None{} b _ c i:
      K.ff(New(b, i, w, c, x), en)
    case Some{_} _ b _ c i:
      K.ff(New(b, i, w, c, x), en)

def shelf_both(nw: Bool, +i: D.Instance, +c: Sl.Change, +w: Ctx.World(), +x: Sh.Shelf, +e: Fl.Fits(Sl.Instance.open(i), w), +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, en: {E.Change.is_new(Known(i, Sl.Change.name(c)), Place(i, c), c) == nw : Bool}) ->
  Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Known(i, Sl.Change.name(c)), c, Old(i, w, c)), c, Sl.Instance.open(i), Old(i, w, c)), nw, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>:
  match nw:
    case True{}:
      +t = E.Change.is_typed(Known(i, Sl.Change.name(c)), c, Old(i, w, c))
      +b = E.Change.is_body(t, c, Sl.Instance.open(i), Old(i, w, c))
      shelf_new(Known(i, Sl.Change.name(c)), Place(i, c), b, t, c, i, w, x, e, ex, {==}, {==}, en, {==})
    case False{}:
      +t = E.Change.is_typed(Known(i, Sl.Change.name(c)), c, Old(i, w, c))
      +b = E.Change.is_body(t, c, Sl.Instance.open(i), Old(i, w, c))
      shelf_if(b, t, Known(i, Sl.Change.name(c)), i, c, w, x, e, ex, {==}, {==}, {==})

def shelf_ok(+i: D.Instance, +c: Sl.Change, +w: Ctx.World(), +x: Sh.Shelf, e: Fl.Fits(Sl.Instance.open(i), w), ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>) ->
  Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Known(i, Sl.Change.name(c)), c, Old(i, w, c)), c, Sl.Instance.open(i), Old(i, w, c)), E.Change.is_new(Known(i, Sl.Change.name(c)), Place(i, c), c), Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>:
  shelf_both(E.Change.is_new(Known(i, Sl.Change.name(c)), Place(i, c), c), i, c, w, x, e, ex, {==})
