import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Incremental/Engine/proofs/same.bend as Ps
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as L
import ../shelf.bend as Sh
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./edit_fill.bend as Fl
import ./ones_edit.bend as Oe
import ./solver_hints.bend as H

# The shelf and the hints after an edit
# =====================================
#
# An edit that gives one def another body changes one place of the shelf (E.Shelf.change), and looks only at this def for
# misnamed ones (E.Hints.change). Both give what a new look at the whole book gives.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def World() -> Data:
  List<&2, Bk.Term>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

# A world that has no body for n
# ------------------------------

def or_l(a: Bool, -b: Bool, h: Not(Bool.or(a, b))) -> Not(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or_r(a: Bool, -b: Bool, h: Not(Bool.or(a, b))) -> Not(b):
  match a:
    case True{}:
      K.ft(Not(b), h)
    case False{}:
      h

def names_drop(open: Names(), +n: Name(), +h: Not(Th.Names.has(open, n))) -> {Sl.Names.drop(open, n) == open : Names()}:
  match open:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {Sl.Names.drop.if(_, j, Sl.Names.drop(rest, n)) == Con{j, rest} : Names()}
      Equal.cong(Names(), Names(), r => Con{j, r}, Sl.Names.drop(rest, n), rest, names_drop(rest, n, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)))

def world_drop(open: Names(), w: World(), +n: Name(), +h: Not(Th.Names.has(open, n)), e: Fl.Fits(open, w)) -> {E.World.drop(open, w, n) == w : World()}:
  match open w:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+x, +xs}:
      Fl.succ_zero({E.World.drop(Nil{}, Con{x, xs}, n) == Con{x, xs} : World()}, List.length(&2, Bk.Term, xs), e)
    case Con{+j, +rest} Nil{}:
      Fl.zero_succ({E.World.drop(Con{j, rest}, Nil{}, n) == Nil{} : World()}, List.length(&2, Name(), rest), e)
    case Con{+j, +rest} Con{+x, +xs}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {E.World.drop.if(_, x, E.World.drop(rest, xs, n)) == Con{x, xs} : World()}
      Equal.cong(World(), World(), r => Con{x, r}, E.World.drop(rest, xs, n), xs, world_drop(rest, xs, n, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h), Fl.fits_pred(rest, xs, e)))

def no_body(open: Names(), w: World(), +n: Name(), +v: Bk.Term, +h: Not(Th.Names.has(open, n))) -> {D.World.body(open, w, n, v) == v : Bk.Term}:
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

def With(ds: Defs(), +n: Name(), +v: Bk.Term) -> Defs():
  Sh.Defs.with(ds, [Sl.Choice{n, v}], Nil{})

def count_zero(b: Bool, -c: Nat, h: {Old.Defs.count.if(b, c) == 0n : Nat}) -> Sp.And<Not(b), {c == 0n : Nat}>:
  match b:
    case True{}:
      Fl.succ_zero(Sp.And<Not(True{}), {c == 0n : Nat}>, c, h)
    case False{}:
      Sp.And{{==}, h}

def with_other(-b: Bool, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, -a: Defs(), -r: Defs(), +n: Name(), +v: Bk.Term, +ne: Not(Sd.Name.is_eq(k, n)), ih: {a == r : Defs()}) -> {Con{Bk.Def{k, T, Sh.Choice.get([Sl.Choice{n, v}], k, u), o}, a} == Con{Bk.Def{k, T, u, o}, r} : Defs()}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, ne)) : {Con{Bk.Def{k, T, D.World.body.if(_, v, u), o}, a} == Con{Bk.Def{k, T, u, o}, r} : Defs()}
  Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, u, o}, x}, a, r, ih)

def Fill(ds: Defs(), +open: Names(), +w: World()) -> Defs():
  D.Defs.fill(ds, open, w)

def Count(+n: Name(), r: Defs()) -> Data:
  {Old.Defs.count(r, n) == 0n : Nat}

def fill_count(+ds: Defs(), +open: Names(), +w: World(), +k: Name(), h: Count(k, ds)) -> Count(k, Fill(ds, open, w)):
  %Equal.sym(Nat, Old.Defs.count(Fill(ds, open, w), k), Oe.Count(Sl.Defs.names(Fill(ds, open, w)), k), Oe.count_names(Fill(ds, open, w), k)) : {_ == 0n : Nat}
  %Equal.sym(Names(), Sl.Defs.names(Fill(ds, open, w)), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : {Oe.Count(_, k) == 0n : Nat}
  %Oe.count_names(ds, k) : {_ == 0n : Nat}
  h

def with_none_two(+k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Defs(), +open: Names(), +w: World(), +n: Name(), +v: Bk.Term, z: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)>, go: Count(n, r) -> {With(Fill(r, open, w), n, v) == Fill(r, open, w) : Defs()}) ->
  {With(Con{Bk.Def{k, T, u, o}, Fill(r, open, w)}, n, v) == Con{Bk.Def{k, T, u, o}, Fill(r, open, w)} : Defs()}:
  match z:
    case Sp.And{ne, c}:
      with_other(False{}, k, T, u, o, With(Fill(r, open, w), n, v), Fill(r, open, w), n, v, ne, go(c))

# no def has the name
def with_none(ds: Defs(), +open: Names(), +w: World(), +n: Name(), +v: Bk.Term, h: Count(n, ds)) -> {With(Fill(ds, open, w), n, v) == Fill(ds, open, w) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      with_none_two(k, T, D.World.body(open, w, k, u), o, r, open, w, n, v, count_zero(Sd.Name.is_eq(k, n), Old.Defs.count(r, n), h), y => with_none(r, open, w, n, v, y))

def one_left(c: Nat, h: Not(Nat.is_gt(1n+c, 1n))) -> {c == 0n : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      K.ft({1n+p == 0n : Nat}, h)

def flag_eq(a: Bool, b: Bool, -n: Name(), -T: Bk.Term, -v: Bk.Term, h: Is(E.Flag.is_same(Some{Bk.Def{n, T, v, a}}, b))) -> {a == b : Bool}:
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
def Swaps(+n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: World(), after: Defs(), ds: Defs()) -> Data:
  {Fill(after, open, w) == With(Fill(ds, open, w), n, v) : Defs()}

def swap_step(b: Bool, +n: Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Defs(), +open: Names(), +w: World(), +hn: Not(Th.Names.has(open, n)), +eb: {Sd.Name.is_eq(k, n) == b : Bool},
  hc: Not(Nat.is_gt(Old.Defs.count.if(b, Old.Defs.count(r, n)), 1n)),
  ht: Is(E.Type.is_same(Ev.Book.get.if(b, Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ev.Book.get(Fill(r, open, w), n)), Tn)),
  hf: Is(E.Flag.is_same(Ev.Book.get.if(b, Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ev.Book.get(Fill(r, open, w), n)), on)),
  go: Not(Nat.is_gt(Old.Defs.count(r, n), 1n)) -> Is(E.Type.is_same(Ev.Book.get(Fill(r, open, w), n), Tn)) -> Is(E.Flag.is_same(Ev.Book.get(Fill(r, open, w), n), on)) -> Swaps(n, Tn, v, on, open, w, Old.Defs.swap(r, Bk.Def{n, Tn, v, on}), r)) ->
  Swaps(n, Tn, v, on, open, w, Old.Defs.put.if(b, Bk.Def{n, Tn, v, on}, Bk.Def{k, T, u, o}, x => Old.Defs.swap(r, Bk.Def{n, Tn, v, on}), r), Con{Bk.Def{k, T, u, o}, r}):
  match b:
    case True{}:
      +f = Fill(r, open, w)
      %Np.name.eq(k, n, eb) : {Con{Bk.Def{_, Tn, D.World.body(open, w, n, v), on}, f} == With(Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, f}, n, v) : Defs()}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%Np.name.eq(k, n, eb) : Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) :
        {Con{Bk.Def{k, Tn, D.World.body(open, w, n, v), on}, f} == Con{Bk.Def{k, T, D.World.body.if(_, v, D.World.body(open, w, k, u)), o}, With(f, n, v)} : Defs()}
      %Equal.sym(Bk.Term, D.World.body(open, w, n, v), v, no_body(open, w, n, v, hn)) : {Con{Bk.Def{k, Tn, _, on}, f} == Con{Bk.Def{k, T, v, o}, With(f, n, v)} : Defs()}
      %Ps.term.eq(T, Tn, ht) : {Con{Bk.Def{k, _, v, on}, f} == Con{Bk.Def{k, T, v, o}, With(f, n, v)} : Defs()}
      %flag_eq(o, on, k, T, D.World.body(open, w, k, u), hf) : {Con{Bk.Def{k, T, v, _}, f} == Con{Bk.Def{k, T, v, o}, With(f, n, v)} : Defs()}
      %Equal.sym(Defs(), With(f, n, v), f, with_none(r, open, w, n, v, one_left(Old.Defs.count(r, n), hc))) : {Con{Bk.Def{k, T, v, o}, f} == Con{Bk.Def{k, T, v, o}, _} : Defs()}
      {==}
    case False{}:
      Equal.sym(Defs(), With(Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Fill(r, open, w)}, n, v), Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Fill(Old.Defs.swap(r, Bk.Def{n, Tn, v, on}), open, w)},
        with_other(False{}, k, T, D.World.body(open, w, k, u), o, With(Fill(r, open, w), n, v), Fill(Old.Defs.swap(r, Bk.Def{n, Tn, v, on}), open, w), n, v, eb,
          Equal.sym(Defs(), Fill(Old.Defs.swap(r, Bk.Def{n, Tn, v, on}), open, w), With(Fill(r, open, w), n, v), go(hc, ht, hf))))

def swaps(ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: World(), +hn: Not(Th.Names.has(open, n)), hc: Not(Nat.is_gt(Old.Defs.count(ds, n), 1n)),
  ht: Is(E.Type.is_same(Ev.Book.get(Fill(ds, open, w), n), T)), hf: Is(E.Flag.is_same(Ev.Book.get(Fill(ds, open, w), n), o))) -> Swaps(n, T, v, o, open, w, Old.Defs.swap(ds, Bk.Def{n, T, v, o}), ds):
  match ds:
    case Nil{}:
      K.ff(Swaps(n, T, v, o, open, w, [Bk.Def{n, T, v, o}], Nil{}), ht)
    case Con{Bk.Def{+k, +Tk, +u, +ok}, +r}:
      swap_step(Sd.Name.is_eq(k, n), n, T, v, o, k, Tk, u, ok, r, open, w, hn, {==}, hc, ht, hf, a => b => c => swaps(r, n, T, v, o, open, w, hn, a, b, c))

# A new def before another one
# ----------------------------

def Ins(ds: Defs(), +d: Bk.Def, +at: Name()) -> Defs():
  Sh.Defs.with(ds, Nil{}, [Sh.New{d, at}])

def ins_none_two(+k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Defs(), +d: Bk.Def, +at: Name(), z: Sp.And<Not(Sd.Name.is_eq(k, at)), Count(at, r)>, go: Count(at, r) -> {Ins(r, d, at) == r : Defs()}) -> {Ins(Con{Bk.Def{k, T, u, o}, r}, d, at) == Con{Bk.Def{k, T, u, o}, r} : Defs()}:
  match z:
    case Sp.And{ne, c}:
      %Equal.sym(Bool, Sd.Name.is_eq(at, k), False{}, Np.name.sym(k, at, ne)) : {Sh.News.put.if(_, d, Con{Bk.Def{k, T, u, o}, Ins(r, d, at)}) == Con{Bk.Def{k, T, u, o}, r} : Defs()}
      Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, u, o}, x}, Ins(r, d, at), r, go(c))

# no def has the name at
def ins_none(ds: Defs(), +d: Bk.Def, +at: Name(), h: Count(at, ds)) -> {Ins(ds, d, at) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      ins_none_two(k, T, u, o, r, d, at, count_zero(Sd.Name.is_eq(k, at), Old.Defs.count(r, at), h), y => ins_none(r, d, at, y))

def After(is_open: Bool, ds: Defs(), +open: Names(), +w: World(), +n: Name(), +x: Bk.Term) -> Defs():
  +is_open = is_open
  Fill(ds, Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x))

def body_same(+is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, -a: Defs(), -b: Defs(), ne: Not(Sd.Name.is_eq(k, n)), e: Fl.Fits(open, w), ih: {a == b : Defs()}) ->
  {Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, u), o}, a} == Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, b} : Defs()}:
  %Fl.body_after(is_open, open, w, n, x, k, u, Np.name.sym(k, n, ne), e) : {Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, u), o}, a} == Con{Bk.Def{k, T, _, o}, b} : Defs()}
  Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, u), o}, r}, a, b, ih)

def fill_two(+is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Defs(), +e: Fl.Fits(open, w), z: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)>, go: Count(n, r) -> {After(is_open, r, open, w, n, x) == Fill(r, open, w) : Defs()}) ->
  {After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x) == Fill(Con{Bk.Def{k, T, u, o}, r}, open, w) : Defs()}:
  match z:
    case Sp.And{ne, c}:
      body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, r, open, w, n, x), Fill(r, open, w), ne, e, go(c))

# no def has the name n. Then they have the bodies that they had
def fill_same(ds: Defs(), +is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +e: Fl.Fits(open, w), h: Count(n, ds)) -> {After(is_open, ds, open, w, n, x) == Fill(ds, open, w) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      fill_two(is_open, open, w, n, x, k, T, u, o, r, e, count_zero(Sd.Name.is_eq(k, n), Old.Defs.count(r, n), h), y => fill_same(r, is_open, open, w, n, x, e, y))

def Inserts(+is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +d: Bk.Def, +at: Name(), after: Defs(), ds: Defs()) -> Data:
  {After(is_open, after, open, w, n, x) == Ins(Fill(ds, open, w), d, at) : Defs()}

def insert_two(b: Bool, +is_open: Bool, +open: Names(), +w: World(), +n: Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +at: Name(), +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Defs(), +e: Fl.Fits(open, w),
  hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term}, +eb: {Sd.Name.is_eq(k, at) == b : Bool}, hc: {Old.Defs.count.if(b, Old.Defs.count(r, at)) == 1n : Nat}, z: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)>,
  go: {Old.Defs.count(r, at) == 1n : Nat} -> Count(n, r) -> Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.before(r, Bk.Def{n, Tn, v, on}, at), r)) ->
  Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.before.if(b, Bk.Def{n, Tn, v, on}, Bk.Def{k, T, u, o}, y => Sl.Defs.before(r, Bk.Def{n, Tn, v, on}, at), r), Con{Bk.Def{k, T, u, o}, r}):
  match b z:
    case True{} Sp.And{ne, c}:
      +d = {Bk.Def{n, Tn, v, on} : Bk.Def}
      +f = Fill(r, open, w)
      %Equal.sym(Bool, Sd.Name.is_eq(at, k), True{}, (%Np.name.eq(k, at, eb) : Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) :
        {After(is_open, Con{d, Con{Bk.Def{k, T, u, o}, r}}, open, w, n, x) == Sh.News.put.if(_, d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(f, d, at)}) : Defs()}
      %Equal.sym(Bk.Term, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v), v, hb) :
        {Con{Bk.Def{n, Tn, _, on}, After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x)} == Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(f, d, at)}} : Defs()}
      %Equal.sym(Defs(), Ins(f, d, at), f, ins_none(f, d, at, fill_count(r, open, w, at, Equal.cong(Nat, Nat, Fl.pred, 1n+Old.Defs.count(r, at), 1n, hc)))) :
        {Con{d, After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x)} == Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, _}} : Defs()}
      Equal.cong(Defs(), Defs(), y => Con{d, y}, After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x), Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, f},
        body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, r, open, w, n, x), f, ne, e, fill_same(r, is_open, open, w, n, x, e, c)))
    case False{} Sp.And{ne, c}:
      +d = {Bk.Def{n, Tn, v, on} : Bk.Def}
      %Equal.sym(Bool, Sd.Name.is_eq(at, k), False{}, Np.name.sym(k, at, eb)) :
        {After(is_open, Con{Bk.Def{k, T, u, o}, Sl.Defs.before(r, d, at)}, open, w, n, x) == Sh.News.put.if(_, d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(Fill(r, open, w), d, at)}) : Defs()}
      body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, Sl.Defs.before(r, d, at), open, w, n, x), Ins(Fill(r, open, w), d, at), ne, e, go(hc, c))

def inserts(ds: Defs(), +is_open: Bool, +open: Names(), +w: World(), +n: Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +at: Name(), +e: Fl.Fits(open, w), +hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term},
  hc: {Old.Defs.count(ds, at) == 1n : Nat}, hn: Count(n, ds)) -> Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.before(ds, Bk.Def{n, Tn, v, on}, at), ds):
  match ds:
    case Nil{}:
      Fl.zero_succ(Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, [Bk.Def{n, Tn, v, on}], Nil{}), 0n, hc)
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      insert_two(Sd.Name.is_eq(k, at), is_open, open, w, n, Tn, v, on, x, at, k, T, u, o, r, e, hb, {==}, hc, count_zero(Sd.Name.is_eq(k, n), Old.Defs.count(r, n), hn), y => z => inserts(r, is_open, open, w, n, Tn, v, on, x, at, e, hb, y, z))

# the body of the new def: its own one
def drop_none_if(b: Bool, +j: Name(), +n: Name(), +rest: Names(), eb: {Sd.Name.is_eq(j, n) == b : Bool}, ih: Not(Th.Names.has(rest, n))) -> Not(Th.Names.has(Sl.Names.drop.if(b, j, rest), n)):
  match b:
    case True{}:
      ih
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, eb) : Not(Bool.or(_, Th.Names.has(rest, n)))
      ih

def drop_none(open: Names(), +n: Name()) -> Not(Th.Names.has(Sl.Names.drop(open, n), n)):
  match open:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      drop_none_if(Sd.Name.is_eq(j, n), j, n, Sl.Names.drop(rest, n), {==}, drop_none(rest, n))

def body_last(open: Names(), w: World(), +n: Name(), +x: Bk.Term, +v: Bk.Term, +h: Not(Th.Names.has(open, n)), e: Fl.Fits(open, w)) -> {D.World.body(List.append(&2, Name(), open, [n]), List.append(&2, Bk.Term, w, [x]), n, v) == x : Bk.Term}:
  match open w:
    case Nil{} Nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {D.World.body.if(_, x, v) == x : Bk.Term}
      {==}
    case Nil{} Con{+y, +ys}:
      Fl.succ_zero({D.World.body([n], List.append(&2, Bk.Term, Con{y, ys}, [x]), n, v) == x : Bk.Term}, List.length(&2, Bk.Term, ys), e)
    case Con{+j, +rest} Nil{}:
      Fl.zero_succ({D.World.body(List.append(&2, Name(), Con{j, rest}, [n]), [x], n, v) == x : Bk.Term}, List.length(&2, Name(), rest), e)
    case Con{+j, +rest} Con{+y, +ys}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {D.World.body.if(_, y, D.World.body(List.append(&2, Name(), rest, [n]), List.append(&2, Bk.Term, ys, [x]), n, v)) == x : Bk.Term}
      body_last(rest, ys, n, x, v, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h), Fl.fits_pred(rest, ys, e))

def own_body(is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +v: Bk.Term, e: Fl.Fits(open, w), hx: {is_open == True{} : Bool} -> {x == v : Bk.Term}) -> {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term}:
  match is_open:
    case True{}:
      Equal.trans(Bk.Term, D.World.body(List.append(&2, Name(), Sl.Names.drop(open, n), [n]), List.append(&2, Bk.Term, E.World.drop(open, w, n), [x]), n, v), x, v,
        body_last(Sl.Names.drop(open, n), E.World.drop(open, w, n), n, x, v, drop_none(open, n), Fl.fits_drop(open, w, n, e)), hx({==}))
    case False{}:
      no_body(Sl.Names.drop(open, n), E.World.drop(open, w, n), n, v, drop_none(open, n))

def get_first(+n: Name(), -d: Bk.Def, -m: Maybe<Bk.Def>) -> {Ev.Book.get.if(Sd.Name.is_eq(n, n), d, m) == Some{d} : Maybe<Bk.Def>}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Ev.Book.get.if(_, d, m) == Some{d} : Maybe<Bk.Def>}
  {==}

def get_new_two(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Name(), +k: Name(), +Tk: Bk.Term, +u: Bk.Term, +ok: Bool, +r: Defs(), z: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)>,
  go: Count(n, r) -> {Ev.Book.get(Sl.Defs.before(r, Bk.Def{n, T, v, o}, at), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) ->
  {Ev.Book.get(Sl.Defs.before.if(b, Bk.Def{n, T, v, o}, Bk.Def{k, Tk, u, ok}, y => Sl.Defs.before(r, Bk.Def{n, T, v, o}, at), r), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}:
  match b z:
    case True{} _:
      get_first(n, Bk.Def{n, T, v, o}, Ev.Book.get(Con{Bk.Def{k, Tk, u, ok}, r}, n))
    case False{} Sp.And{ne, c}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, n), False{}, ne) : {Ev.Book.get.if(_, Bk.Def{k, Tk, u, ok}, Ev.Book.get(Sl.Defs.before(r, Bk.Def{n, T, v, o}, at), n)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}
      go(c)

def get_new(ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Name(), h: Count(n, ds)) -> {Ev.Book.get(Sl.Defs.before(ds, Bk.Def{n, T, v, o}, at), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      get_first(n, Bk.Def{n, T, v, o}, None{})
    case Con{Bk.Def{+k, +Tk, +u, +ok}, +r}:
      get_new_two(Sd.Name.is_eq(k, at), n, T, v, o, at, k, Tk, u, ok, r, count_zero(Sd.Name.is_eq(k, n), Old.Defs.count(r, n), h), y => get_new(r, n, T, v, o, at, y))

# The shelf
# ---------

def BookAt(+i: S.Instance, +w: World(), +c: Sl.Change) -> Defs():
  D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))

def Known(+i: S.Instance, k: Name()) -> Maybe<&2, Bool>:
  Nm.Trie.get(Bool, k, H.Known(Old.Instance.book(i)))

# the one new body is all that the change does to the filled book
def body_book(+ds: Defs(), +open: Names(), +w: World(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Nm.Trie.get(Bool, n, H.Known(ds)) == Some{False{}} : Maybe<&2, Bool>}, +hn: Not(Th.Names.has(open, n)), +e: Fl.Fits(open, w),
  ht: Is(E.Type.is_same(Ev.Book.get(Fill(ds, open, w), n), T)), hf: Is(E.Flag.is_same(Ev.Book.get(Fill(ds, open, w), n), o))) ->
  {BookAt(S.Instance{ds, open}, w, Sl.Change.put{Bk.Def{n, T, v, o}, False{}}) == With(Fill(ds, open, w), n, v) : Defs()}:
  %Equal.sym(Bool, Nat.is_gt(Old.Defs.count(ds, n), 1n), False{}, Oe.once_of(ds, n, hk)) :
    {Fill(Old.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == With(Fill(ds, open, w), n, v) : Defs()}
  %Equal.sym(Names(), Sl.Names.drop(open, n), open, names_drop(open, n, hn)) : {Fill(Old.Defs.swap(ds, Bk.Def{n, T, v, o}), _, E.World.drop(open, w, n)) == With(Fill(ds, open, w), n, v) : Defs()}
  %Equal.sym(World(), E.World.drop(open, w, n), w, world_drop(open, w, n, hn, e)) : {Fill(Old.Defs.swap(ds, Bk.Def{n, T, v, o}), open, _) == With(Fill(ds, open, w), n, v) : Defs()}
  swaps(ds, n, T, v, o, open, w, hn, Oe.once_of(ds, n, hk), ht, hf)

# without the def n, the others have the bodies that they had
def less_step(b: Bool, +n: Name(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(), +open: Names(), +w: World(), eb: {Sd.Name.is_eq(n, k) == b : Bool}, ih: {Fill(Sl.Defs.drop(r, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == Sl.Defs.drop(Fill(r, open, w), [n]) : Defs()}) ->
  {Fill(Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{k, T, v, o}, Sl.Defs.drop(r, [n])), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{k, T, D.World.body(open, w, k, v), o}, Sl.Defs.drop(Fill(r, open, w), [n])) : Defs()}:
  match b:
    case True{}:
      ih
    case False{}:
      %Fl.body_drop(open, w, n, k, v, eb) : {Con{Bk.Def{k, T, D.World.body(Sl.Names.drop(open, n), E.World.drop(open, w, n), k, v), o}, Fill(Sl.Defs.drop(r, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n))} == Con{Bk.Def{k, T, _, o}, Sl.Defs.drop(Fill(r, open, w), [n])} : Defs()}
      Equal.cong(Defs(), Defs(), z => Con{Bk.Def{k, T, D.World.body(Sl.Names.drop(open, n), E.World.drop(open, w, n), k, v), o}, z}, Fill(Sl.Defs.drop(r, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)), Sl.Defs.drop(Fill(r, open, w), [n]), ih)

def less_book(ds: Defs(), +n: Name(), +open: Names(), +w: World()) -> {Fill(Sl.Defs.drop(ds, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == Sl.Defs.drop(Fill(ds, open, w), [n]) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      less_step(Sd.Name.is_eq(n, k), n, k, T, v, o, r, open, w, {==}, less_book(r, n, open, w))

def and_both(-a: Bool, -b: Bool, ha: Is(a), hb: Is(b)) -> Is(Bool.and(a, b)):
  %Equal.sym(Bool, a, True{}, ha) : Is(Bool.and(_, b))
  hb

def not_not(b: Bool, h: Is(Bool.not(b))) -> Not(b):
  match b:
    case True{}:
      K.ff(Not(True{}), h)
    case False{}:
      {==}

# x: the shelf of the filled book before the change
def shelf_if(b: Bool, typed: Bool, m: Maybe<&2, Bool>, i: S.Instance, c: Sl.Change, +w: World(), +x: Sh.Shelf, +e: Fl.Fits(Sl.Instance.open(i), w), +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +em: {Known(i, Sl.Change.name(c)) == m : Maybe<&2, Bool>},
  et: {E.Change.is_typed(m, c, D.Instance.fill(i, w)) == typed : Bool}, eb: {E.Change.is_body(typed, c, Sl.Instance.open(i), D.Instance.fill(i, w)) == b : Bool}) ->
  Sp.Shelf.For<E.Shelf.change(b, False{}, c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>:
  match b typed m i c:
    case False{} _ _ +i Sl.Change.put{+d, +o}:
      Sp.For.of{{==}}
    case False{} _ _ +i Sl.Change.before{+d, +at, +o}:
      Sp.For.of{{==}}
    case False{} _ _ S.Instance{+ds, +open} Sl.Change.drop{+n}:
      Sp.For.less{x, Fill(ds, open, w), n, ex, {==}, less_book(ds, n, open, w)}
    case True{} False{} _ +i +c:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>, eb)
    case True{} True{} Some{False{}} S.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, False{}}:
      +f = Fill(ds, open, w)
      +eb2 = {eb : Is(Bool.and(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(Ev.Book.get(f, n), o)))}
      Sp.For.with{x, f, [Sl.Choice{n, v}], Nil{}, ex,
        and_both(Th.Names.has(Sl.Defs.names(f), n), True{}, (%Equal.sym(Names(), Sl.Defs.names(f), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : Is(Th.Names.has(_, n)); Oe.there_of(ds, n, em)), {==}), {==}, {==},
        body_book(ds, open, w, n, T, v, o, em, not_not(Th.Names.has(open, n), K.and.l(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(Ev.Book.get(f, n), o), eb2)), e, et,
          K.and.r(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(Ev.Book.get(f, n), o), eb2))}
    case True{} True{} m +i Sl.Change.put{Bk.Def{+n, +T, +v, +o}, True{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Sl.Change.put{Bk.Def{n, T, v, o}, True{}}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.put{Bk.Def{n, T, v, o}, True{}}))), BookAt(i, w, Sl.Change.put{Bk.Def{n, T, v, o}, True{}})>, eb)
    case True{} True{} m +i Sl.Change.before{+d, +at, +o}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Sl.Change.before{d, at, o}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.before{d, at, o}))), BookAt(i, w, Sl.Change.before{d, at, o})>, eb)
    case True{} True{} m +i Sl.Change.drop{+k}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Sl.Change.drop{k}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.drop{k}))), BookAt(i, w, Sl.Change.drop{k})>, eb)
    case True{} True{} None{} +i Sl.Change.put{+d, False{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Sl.Change.put{d, False{}}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.put{d, False{}}))), BookAt(i, w, Sl.Change.put{d, False{}})>, et)
    case True{} True{} Some{True{}} +i Sl.Change.put{+d, False{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, False{}, Sl.Change.put{d, False{}}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.put{d, False{}}))), BookAt(i, w, Sl.Change.put{d, False{}})>, et)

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

# the new def before another one is all that the change does to the filled book
def new_book(there: Nat, +ds: Defs(), +open: Names(), +w: World(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Name(), +is_open: Bool, +x: Bk.Term, +ez: {there == 0n : Nat}, +hn: Count(n, ds), hk: {Old.Defs.count(ds, at) == 1n : Nat}, +e: Fl.Fits(open, w),
  hx: {is_open == True{} : Bool} -> {x == V.Given.body(Ev.Book.get(Sl.Defs.insert(there, ds, Bk.Def{n, T, v, o}, at), n)) : Bk.Term}) -> {After(is_open, Sl.Defs.insert(there, ds, Bk.Def{n, T, v, o}, at), open, w, n, x) == Ins(Fill(ds, open, w), Bk.Def{n, T, v, o}, at) : Defs()}:
  match there:
    case 0n:
      inserts(ds, is_open, open, w, n, T, v, o, x, at, e,
        own_body(is_open, open, w, n, x, v, e, y => Equal.trans(Bk.Term, x, V.Given.body(Ev.Book.get(Sl.Defs.before(ds, Bk.Def{n, T, v, o}, at), n)), v, hx(y),
          Equal.cong(Maybe<Bk.Def>, Bk.Term, m => V.Given.body(m), Ev.Book.get(Sl.Defs.before(ds, Bk.Def{n, T, v, o}, at), n), Some{Bk.Def{n, T, v, o}}, get_new(ds, n, T, v, o, at, hn)))), hk, hn)
    case 1n+p:
      Fl.succ_zero({After(is_open, Old.Defs.put(ds, Bk.Def{n, T, v, o}), open, w, n, x) == Ins(Fill(ds, open, w), Bk.Def{n, T, v, o}, at) : Defs()}, p, ez)

def Place(+i: S.Instance, c: Sl.Change) -> Maybe<&2, Bool>:
  E.Change.place(c, H.Known(Old.Instance.book(i)))

def New(b: Bool, +i: S.Instance, +w: World(), +c: Sl.Change, x: Sh.Shelf) -> Data:
  Sp.Shelf.For<E.Shelf.change(b, True{}, c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>

def new_for(is_open: Bool, +ds: Defs(), +open: Names(), +w: World(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Name(), +x: Sh.Shelf, +e: Fl.Fits(open, w), +ex: Sp.Shelf.For<x, Fill(ds, open, w)>, +hz: Count(n, ds), +hk: {Old.Defs.count(ds, at) == 1n : Nat},
  +ht: Is(Bool.and(Th.Names.has(Sl.Defs.names(Fill(ds, open, w)), at), True{}))) -> New(False{}, S.Instance{ds, open}, w, Sl.Change.before{Bk.Def{n, T, v, o}, at, is_open}, x):
  match is_open:
    case True{}:
      +c = Old.Defs.count(ds, n)
      Sp.For.with{x, Fill(ds, open, w), Nil{}, [Sh.New{Bk.Def{n, T, v, o}, at}], ex, {==}, ht, {==}, new_book(c, ds, open, w, n, T, v, o, at, True{}, V.Given.body(Ev.Book.get(Sl.Defs.insert(c, ds, Bk.Def{n, T, v, o}, at), n)), hz, hz, hk, e, y => {==})}
    case False{}:
      +c = Old.Defs.count(ds, n)
      Sp.For.with{x, Fill(ds, open, w), Nil{}, [Sh.New{Bk.Def{n, T, v, o}, at}], ex, {==}, ht, {==}, new_book(c, ds, open, w, n, T, v, o, at, False{}, v, hz, hz, hk, e, y => K.ff({v == V.Given.body(Ev.Book.get(Sl.Defs.insert(c, ds, Bk.Def{n, T, v, o}, at), n)) : Bk.Term}, y))}

def new_with(+is_open: Bool, +ds: Defs(), +open: Names(), +w: World(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Name(), +x: Sh.Shelf, +e: Fl.Fits(open, w), +ex: Sp.Shelf.For<x, Fill(ds, open, w)>, em: {Known(S.Instance{ds, open}, n) == None{} : Maybe<&2, Bool>}, +ep: {Known(S.Instance{ds, open}, at) == Some{False{}} : Maybe<&2, Bool>}) ->
  New(False{}, S.Instance{ds, open}, w, Sl.Change.before{Bk.Def{n, T, v, o}, at, is_open}, x):
  new_for(is_open, ds, open, w, n, T, v, o, at, x, e, ex, none_zero(Old.Defs.count(ds, n), (%H.counted(ds, n) : {_ == None{} : Maybe<&2, Bool>}; em)), once_one(Old.Defs.count(ds, at), (%H.counted(ds, at) : {_ == Some{False{}} : Maybe<&2, Bool>}; ep)),
    and_both(Th.Names.has(Sl.Defs.names(Fill(ds, open, w)), at), True{}, (%Equal.sym(Names(), Sl.Defs.names(Fill(ds, open, w)), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : Is(Th.Names.has(_, at)); Oe.there_of(ds, at, ep)), {==}))

def shelf_new(m: Maybe<&2, Bool>, pl: Maybe<&2, Bool>, b: Bool, typed: Bool, c: Sl.Change, i: S.Instance, +w: World(), +x: Sh.Shelf, +e: Fl.Fits(Sl.Instance.open(i), w), +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, em: {Known(i, Sl.Change.name(c)) == m : Maybe<&2, Bool>}, ep: {Place(i, c) == pl : Maybe<&2, Bool>},
  en: {E.Change.is_new(m, pl, c) == True{} : Bool}, eb: {E.Change.is_body(typed, c, Sl.Instance.open(i), D.Instance.fill(i, w)) == b : Bool}) -> New(b, i, w, c, x):
  match m pl b typed c i:
    case None{} Some{False{}} False{} _ Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, +is_open} S.Instance{+ds, +open}:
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

def shelf_both(nw: Bool, +i: S.Instance, +c: Sl.Change, +w: World(), +x: Sh.Shelf, +e: Fl.Fits(Sl.Instance.open(i), w), +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, en: {E.Change.is_new(Known(i, Sl.Change.name(c)), Place(i, c), c) == nw : Bool}) ->
  Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Known(i, Sl.Change.name(c)), c, D.Instance.fill(i, w)), c, Sl.Instance.open(i), D.Instance.fill(i, w)), nw, c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>:
  match nw:
    case True{}:
      +t = E.Change.is_typed(Known(i, Sl.Change.name(c)), c, D.Instance.fill(i, w))
      +b = E.Change.is_body(t, c, Sl.Instance.open(i), D.Instance.fill(i, w))
      shelf_new(Known(i, Sl.Change.name(c)), Place(i, c), b, t, c, i, w, x, e, ex, {==}, {==}, en, {==})
    case False{}:
      +t = E.Change.is_typed(Known(i, Sl.Change.name(c)), c, D.Instance.fill(i, w))
      +b = E.Change.is_body(t, c, Sl.Instance.open(i), D.Instance.fill(i, w))
      shelf_if(b, t, Known(i, Sl.Change.name(c)), i, c, w, x, e, ex, {==}, {==}, {==})

def shelf_ok(+i: S.Instance, +c: Sl.Change, +w: World(), +x: Sh.Shelf, e: Fl.Fits(Sl.Instance.open(i), w), ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>) ->
  Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Known(i, Sl.Change.name(c)), c, D.Instance.fill(i, w)), c, Sl.Instance.open(i), D.Instance.fill(i, w)), E.Change.is_new(Known(i, Sl.Change.name(c)), Place(i, c), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>:
  shelf_both(E.Change.is_new(Known(i, Sl.Change.name(c)), Place(i, c), c), i, c, w, x, e, ex, {==})

# The hints for the misnamed
# --------------------------

def Bad(ds: Defs(), +names: Nm.Trie<Bool>) -> List<&2, Sl.Hint>:
  V.Hints.bad(ds, names)

def none_first(m: Maybe<&2, Sl.Hint>, -rest: List<&2, Sl.Hint>, h: {V.Hint.cons(m, rest) == Nil{} : List<&2, Sl.Hint>}) -> Sp.And<{m == None{} : Maybe<&2, Sl.Hint>}, {rest == Nil{} : List<&2, Sl.Hint>}>:
  match m:
    case None{}:
      Sp.And{{==}, h}
    case Some{x}:
      K.ff(Sp.And<{Some{x} == None{} : Maybe<&2, Sl.Hint>}, {rest == Nil{} : List<&2, Sl.Hint>}>, Equal.cong(List<&2, Sl.Hint>, Bool, l => List.is_empty(&2, Sl.Hint, l), Con{x, rest}, Nil{}, h))

def bad_step(b: Bool, +d: Bk.Def, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Defs(), +names: Nm.Trie<Bool>, x: Sp.And<{V.Hint.bad(V.Term.bad(T, names, V.Term.bad(u, names, None{})), k) == None{} : Maybe<&2, Sl.Hint>}, {Bad(r, names) == Nil{} : List<&2, Sl.Hint>}>,
  go: {Bad(r, names) == Nil{} : List<&2, Sl.Hint>} -> {Bad(Old.Defs.swap(r, d), names) == Bad([d], names) : List<&2, Sl.Hint>}) ->
  {Bad(Old.Defs.put.if(b, d, Bk.Def{k, T, u, o}, y => Old.Defs.swap(r, d), r), names) == Bad([d], names) : List<&2, Sl.Hint>}:
  match b d x:
    case True{} Bk.Def{+n, +Tn, +v, +on} Sp.And{_, er}:
      %Equal.sym(List<&2, Sl.Hint>, Bad(r, names), Nil{}, er) : {V.Hint.cons(V.Hint.bad(V.Term.bad(Tn, names, V.Term.bad(v, names, None{})), n), _) == Bad([Bk.Def{n, Tn, v, on}], names) : List<&2, Sl.Hint>}
      {==}
    case False{} +d Sp.And{ex, er}:
      %Equal.sym(Maybe<&2, Sl.Hint>, V.Hint.bad(V.Term.bad(T, names, V.Term.bad(u, names, None{})), k), None{}, ex) : {V.Hint.cons(_, Bad(Old.Defs.swap(r, d), names)) == Bad([d], names) : List<&2, Sl.Hint>}
      go(er)

# when no def was misnamed, only the new one can be
def bad_swap(ds: Defs(), +n: Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +names: Nm.Trie<Bool>, h: {Bad(ds, names) == Nil{} : List<&2, Sl.Hint>}) ->
  {Bad(Old.Defs.swap(ds, Bk.Def{n, Tn, v, on}), names) == Bad([Bk.Def{n, Tn, v, on}], names) : List<&2, Sl.Hint>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      bad_step(Sd.Name.is_eq(k, n), Bk.Def{n, Tn, v, on}, k, T, u, o, r, names, none_first(V.Hint.bad(V.Term.bad(T, names, V.Term.bad(u, names, None{})), k), Bad(r, names), h), y => bad_swap(r, n, Tn, v, on, names, y))

def hints_put(m: Maybe<&2, Bool>, +ds: Defs(), +open: Names(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +is_open: Bool, bad: List<&2, Sl.Hint>, +names: Nm.Trie<Bool>, +names2: Nm.Trie<Bool>, +en: {names == H.Known(ds) : Nm.Trie<Bool>},
  eb: {bad == Bad(ds, names) : List<&2, Sl.Hint>}, em: {Nm.Trie.get(Bool, n, names) == m : Maybe<&2, Bool>}, e2: {names2 == E.Names.same.if(m, names, u => V.Names.of(Sl.Defs.names(Old.Defs.put(ds, Bk.Def{n, T, v, o})))) : Nm.Trie<Bool>}) ->
  {E.Hints.change(m, Sl.Change.put{Bk.Def{n, T, v, o}, is_open}, bad, names2, Sl.Instance.change(S.Instance{ds, open}, Sl.Change.put{Bk.Def{n, T, v, o}, is_open})) == Bad(Old.Defs.put(ds, Bk.Def{n, T, v, o}), names2) : List<&2, Sl.Hint>}:
  match m bad:
    case Some{False{}} Nil{}:
      +d = {Bk.Def{n, T, v, o} : Bk.Def}
      %Equal.sym(Nm.Trie<Bool>, names2, names, e2) : {Bad([d], _) == Bad(Old.Defs.put(ds, d), _) : List<&2, Sl.Hint>}
      %Equal.sym(Bool, Nat.is_gt(Old.Defs.count(ds, n), 1n), False{}, Oe.once_of(ds, n, (%en : {Nm.Trie.get(Bool, n, _) == Some{False{}} : Maybe<&2, Bool>}; em))) : {Bad([d], names) == Bad(Old.Defs.put.at(_, ds, d), names) : List<&2, Sl.Hint>}
      Equal.sym(List<&2, Sl.Hint>, Bad(Old.Defs.swap(ds, d), names), Bad([d], names), bad_swap(ds, n, T, v, o, names, Equal.sym(List<&2, Sl.Hint>, Nil{}, Bad(ds, names), eb)))
    case Some{False{}} Con{_, _}:
      {==}
    case Some{True{}} _:
      {==}
    case None{} _:
      {==}

def hints_drop(m: Maybe<&2, Bool>, -k: Name(), -bad: List<&2, Sl.Hint>, -names: Nm.Trie<Bool>, -j: S.Instance) -> {E.Hints.change(m, Sl.Change.drop{k}, bad, names, j) == Bad(Old.Instance.book(j), names) : List<&2, Sl.Hint>}:
  match m:
    case Some{False{}}:
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

def hints_before(m: Maybe<&2, Bool>, -d: Bk.Def, -at: Name(), -o: Bool, -bad: List<&2, Sl.Hint>, -names: Nm.Trie<Bool>, -j: S.Instance) -> {E.Hints.change(m, Sl.Change.before{d, at, o}, bad, names, j) == Bad(Old.Instance.book(j), names) : List<&2, Sl.Hint>}:
  match m:
    case Some{False{}}:
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

# names, bad: before the change
def hints_ok(i: S.Instance, c: Sl.Change, +bad: List<&2, Sl.Hint>, +names: Nm.Trie<Bool>, en: {names == H.Known(Old.Instance.book(i)) : Nm.Trie<Bool>}, eb: {bad == Bad(Old.Instance.book(i), names) : List<&2, Sl.Hint>}) ->
  {E.Hints.change(Nm.Trie.get(Bool, Sl.Change.name(c), names), c, bad, E.Names.change(c, names, Sl.Instance.change(i, c)), Sl.Instance.change(i, c)) == Bad(Old.Instance.book(Sl.Instance.change(i, c)), E.Names.change(c, names, Sl.Instance.change(i, c))) : List<&2, Sl.Hint>}:
  match i c:
    case S.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, +is_open}:
      hints_put(Nm.Trie.get(Bool, n, names), ds, open, n, T, v, o, is_open, bad, names, E.Names.change(Sl.Change.put{Bk.Def{n, T, v, o}, is_open}, names, Sl.Instance.change(S.Instance{ds, open}, Sl.Change.put{Bk.Def{n, T, v, o}, is_open})), en, eb, {==}, {==})
    case +i Sl.Change.before{+d, +at, +o}:
      +c : Sl.Change = Sl.Change.before{d, at, o}
      hints_before(Nm.Trie.get(Bool, Sl.Change.name(c), names), d, at, o, bad, E.Names.change(c, names, Sl.Instance.change(i, c)), Sl.Instance.change(i, c))
    case +i Sl.Change.drop{+k}:
      hints_drop(Nm.Trie.get(Bool, k, names), k, bad, E.Names.change(Sl.Change.drop{k}, names, Sl.Instance.change(i, Sl.Change.drop{k})), Sl.Instance.change(i, Sl.Change.drop{k}))
