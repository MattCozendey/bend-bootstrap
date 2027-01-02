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
import ../../../Shared/proofs/split.bend as By

# The shelf after an edit
# =======================
#
# An edit that gives one def another body or puts another def in its place, puts a new def before another one, or takes a
# def out, changes one place of the shelf (E.Shelf.change). This gives what a new shelf of the whole book gives.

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
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {Sl.Names.drop.if(_, j, Sl.Names.drop(rest, n)) == open : Names()}
      Equal.cong(Names(), Names(), r => Con{j, r}, Sl.Names.drop(rest, n), rest, names_drop(rest, n, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)))

def world_drop(open: Names(), w: World(), +n: Name(), +h: Not(Th.Names.has(open, n)), e: Fl.Fits(open, w)) -> {E.World.drop(open, w, n) == w : World()}:
  match open w:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+x, +xs}:
      Fl.succ_zero({E.World.drop(open, w, n) == w : World()}, List.length(&2, Bk.Term, xs), e)
    case Con{+j, +rest} Nil{}:
      Fl.zero_succ({E.World.drop(open, w, n) == w : World()}, List.length(&2, Name(), rest), e)
    case Con{+j, +rest} Con{+x, +xs}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {E.World.drop.if(_, x, E.World.drop(rest, xs, n)) == w : World()}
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

def count_zero(b: Bool, -c: Nat, h: {Sl.Defs.count.if(b, c) == 0n : Nat}) -> Sp.And<Not(b), {c == 0n : Nat}>:
  match b:
    case True{}:
      Fl.succ_zero(Sp.And<Not(b), {c == 0n : Nat}>, c, h)
    case False{}:
      Sp.And{{==}, h}

def with_other(-b: Bool, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, -a: Defs(), -r: Defs(), +n: Name(), +v: Bk.Term, +ne: Not(Sd.Name.is_eq(k, n)), ih: {a == r : Defs()}) -> {Con{Bk.Def{k, T, Sh.Choice.get([Sl.Choice{n, v}], k, u), o}, a} == Con{Bk.Def{k, T, u, o}, r} : Defs()}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, ne)) : {Con{Bk.Def{k, T, D.World.body.if(_, v, u), o}, a} == Con{Bk.Def{k, T, u, o}, r} : Defs()}
  Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, u, o}, x}, a, r, ih)

def Fill(ds: Defs(), +open: Names(), +w: World()) -> Defs():
  D.Defs.fill(ds, open, w)

def Count(+n: Name(), r: Defs()) -> Data:
  {Sl.Defs.count(r, n) == 0n : Nat}

def fill_count(+ds: Defs(), +open: Names(), +w: World(), +k: Name(), h: Count(k, ds)) -> Count(k, Fill(ds, open, w)):
  %Equal.sym(Nat, Sl.Defs.count(Fill(ds, open, w), k), Oe.Count(Sl.Defs.names(Fill(ds, open, w)), k), Oe.count_names(Fill(ds, open, w), k)) : {_ == 0n : Nat}
  %Equal.sym(Names(), Sl.Defs.names(Fill(ds, open, w)), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : {Oe.Count(_, k) == 0n : Nat}
  %Oe.count_names(ds, k) : {_ == 0n : Nat}
  h

# no def has the name
def with_none(ds: Defs(), +open: Names(), +w: World(), +n: Name(), +v: Bk.Term, h: Count(n, ds)) -> {With(Fill(ds, open, w), n, v) == Fill(ds, open, w) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      {\{Sp.And: ne => c => with_other(False{}, k, T, D.World.body(open, w, k, u), o, With(Fill(r, open, w), n, v), Fill(r, open, w), n, v, ne, with_none(r, open, w, n, v, c)); \{}} : @z2: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)> -> {With(Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Fill(r, open, w)}, n, v) == Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Fill(r, open, w)} : Defs()}}(count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), h))

# the only def of the name n gets the body v, and keeps its type and its flag
def Swaps(+n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: World(), after: Defs(), ds: Defs()) -> Data:
  {Fill(after, open, w) == With(Fill(ds, open, w), n, v) : Defs()}

def swaps(ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: World(), +hn: Not(Th.Names.has(open, n)), hc: Not(Nat.is_gt(Sl.Defs.count(ds, n), 1n)),
  ht: Is(E.Type.is_same(E.Def.kept(Ev.Book.get(Fill(ds, open, w), n)), T)), hf: Is(E.Flag.is_same(E.Def.kept(Ev.Book.get(Fill(ds, open, w), n)), o))) -> Swaps(n, T, v, o, open, w, Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), ds):
  match ds:
    case Nil{}:
      K.ff(Swaps(n, T, v, o, open, w, [Bk.Def{n, T, v, o}], ds), ht)
    case Con{Bk.Def{+k, +Tk, +u, +ok}, +r}:
      By.bool.of(Sd.Name.is_eq(k, n), b2 => @hc2: Not(Nat.is_gt(Sl.Defs.count.if(b2, Sl.Defs.count(r, n)), 1n)) -> @ht2: Is(E.Type.is_same(E.Def.kept(Ev.Book.get.if(b2, Bk.Def{k, Tk, D.World.body(open, w, k, u), ok}, Ev.Book.get(Fill(r, open, w), n))), T)) -> @hf2: Is(E.Flag.is_same(E.Def.kept(Ev.Book.get.if(b2, Bk.Def{k, Tk, D.World.body(open, w, k, u), ok}, Ev.Book.get(Fill(r, open, w), n))), o)) -> Swaps(n, T, v, o, open, w, Sl.Defs.put.if(b2, Bk.Def{n, T, v, o}, Bk.Def{k, Tk, u, ok}, x => Sl.Defs.swap(r, Bk.Def{n, T, v, o}), r), Con{Bk.Def{k, Tk, u, ok}, r}), +eb => hc2 => ht2 => hf2 => (+f = Fill(r, open, w); %Np.name.eq(k, n, eb) : {Con{Bk.Def{_, T, D.World.body(open, w, n, v), o}, f} == With(Con{Bk.Def{k, Tk, D.World.body(open, w, k, u), ok}, f}, n, v) : Defs()}; %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%Np.name.eq(k, n, eb) : Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) : {Con{Bk.Def{k, T, D.World.body(open, w, n, v), o}, f} == Con{Bk.Def{k, Tk, D.World.body.if(_, v, D.World.body(open, w, k, u)), ok}, With(f, n, v)} : Defs()}; %Equal.sym(Bk.Term, D.World.body(open, w, n, v), v, no_body(open, w, n, v, hn)) : {Con{Bk.Def{k, T, _, o}, f} == Con{Bk.Def{k, Tk, v, ok}, With(f, n, v)} : Defs()}; %Pe.term.eq(Tk, T, ht2) : {Con{Bk.Def{k, _, v, o}, f} == Con{Bk.Def{k, Tk, v, ok}, With(f, n, v)} : Defs()}; %{\{True: \{True: h2 => {==}; \{False: h2 => K.ff({True{} == False{} : Bool}, h2); \{}}}; \{False: \{False: h2 => {==}; \{True: h2 => K.ff({False{} == True{} : Bool}, h2); \{}}}; \{}}} : @a2: Bool -> @b3: Bool -> @h2: Is(E.Flag.is_same(Some{Bk.Def{k, Tk, D.World.body(open, w, k, u), a2}}, b3)) -> {a2 == b3 : Bool}}(ok, o, hf2) : {Con{Bk.Def{k, Tk, v, _}, f} == Con{Bk.Def{k, Tk, v, ok}, With(f, n, v)} : Defs()}; %Equal.sym(Defs(), With(f, n, v), f, with_none(r, open, w, n, v, By.nat(Sl.Defs.count(r, n), c2 => @h: Not(Nat.is_gt(1n+c2, 1n)) -> {c2 == 0n : Nat}, h => {==}, p => h => K.ft({1n+p == 0n : Nat}, h))(hc2))) : {Con{Bk.Def{k, Tk, v, ok}, f} == Con{Bk.Def{k, Tk, v, ok}, _} : Defs()}; {==}), +eb => hc2 => ht2 => hf2 => Equal.sym(Defs(), With(Con{Bk.Def{k, Tk, D.World.body(open, w, k, u), ok}, Fill(r, open, w)}, n, v), Con{Bk.Def{k, Tk, D.World.body(open, w, k, u), ok}, Fill(Sl.Defs.swap(r, Bk.Def{n, T, v, o}), open, w)}, with_other(False{}, k, Tk, D.World.body(open, w, k, u), ok, With(Fill(r, open, w), n, v), Fill(Sl.Defs.swap(r, Bk.Def{n, T, v, o}), open, w), n, v, eb, Equal.sym(Defs(), Fill(Sl.Defs.swap(r, Bk.Def{n, T, v, o}), open, w), With(Fill(r, open, w), n, v), swaps(r, n, T, v, o, open, w, hn, hc2, ht2, hf2)))))(hc)(ht)(hf)

# A new def before another one
# ----------------------------

def Ins(ds: Defs(), +d: Bk.Def, +at: Name()) -> Defs():
  Sh.Defs.with(ds, Nil{}, [Sh.New{d, at}])

# no def has the name at
def ins_none(ds: Defs(), +d: Bk.Def, +at: Name(), h: Count(at, ds)) -> {Ins(ds, d, at) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      {\{Sp.And: ne => c => (%Equal.sym(Bool, Sd.Name.is_eq(at, k), False{}, Np.name.sym(k, at, ne)) : {Sh.News.put.if(_, d, Con{Bk.Def{k, T, u, o}, Ins(r, d, at)}) == Con{Bk.Def{k, T, u, o}, r} : Defs()}; Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, u, o}, x}, Ins(r, d, at), r, ins_none(r, d, at, c))); \{}} : @z2: Sp.And<Not(Sd.Name.is_eq(k, at)), Count(at, r)> -> {Ins(Con{Bk.Def{k, T, u, o}, r}, d, at) == Con{Bk.Def{k, T, u, o}, r} : Defs()}}(count_zero(Sd.Name.is_eq(k, at), Sl.Defs.count(r, at), h))

def After(is_open: Bool, ds: Defs(), +open: Names(), +w: World(), +n: Name(), +x: Bk.Term) -> Defs():
  +is_open = is_open
  Fill(ds, Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x))

def body_same(+is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, -a: Defs(), -b: Defs(), ne: Not(Sd.Name.is_eq(k, n)), e: Fl.Fits(open, w), ih: {a == b : Defs()}) ->
  {Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, u), o}, a} == Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, b} : Defs()}:
  %Fl.body_after(is_open, open, w, n, x, k, u, Np.name.sym(k, n, ne), e) : {Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, u), o}, a} == Con{Bk.Def{k, T, _, o}, b} : Defs()}
  Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, u), o}, r}, a, b, ih)

# no def has the name n. Then they have the bodies that they had
def fill_same(ds: Defs(), +is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +e: Fl.Fits(open, w), h: Count(n, ds)) -> {After(is_open, ds, open, w, n, x) == Fill(ds, open, w) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      {\{Sp.And: ne => c => body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, r, open, w, n, x), Fill(r, open, w), ne, e, fill_same(r, is_open, open, w, n, x, e, c)); \{}} : @z2: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)> -> {After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x) == Fill(Con{Bk.Def{k, T, u, o}, r}, open, w) : Defs()}}(count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), h))

def Inserts(+is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +d: Bk.Def, +at: Name(), after: Defs(), ds: Defs()) -> Data:
  {After(is_open, after, open, w, n, x) == Ins(Fill(ds, open, w), d, at) : Defs()}

def inserts(ds: Defs(), +is_open: Bool, +open: Names(), +w: World(), +n: Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +at: Name(), +e: Fl.Fits(open, w), +hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term},
  hc: {Sl.Defs.count(ds, at) == 1n : Nat}, hn: Count(n, ds)) -> Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.before(ds, Bk.Def{n, Tn, v, on}, at), ds):
  match ds:
    case Nil{}:
      Fl.zero_succ(Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, [Bk.Def{n, Tn, v, on}], ds), 0n, hc)
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      {\{True: +eb2 => hc2 => \{Sp.And: ne => c => (+d = {Bk.Def{n, Tn, v, on} : Bk.Def}; +f = Fill(r, open, w); %Equal.sym(Bool, Sd.Name.is_eq(at, k), True{}, (%Np.name.eq(k, at, eb2) : Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) : {After(is_open, Con{d, Con{Bk.Def{k, T, u, o}, r}}, open, w, n, x) == Sh.News.put.if(_, d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(f, d, at)}) : Defs()}; %Equal.sym(Bk.Term, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v), v, hb) : {Con{Bk.Def{n, Tn, _, on}, After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x)} == Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(f, d, at)}} : Defs()}; %Equal.sym(Defs(), Ins(f, d, at), f, ins_none(f, d, at, fill_count(r, open, w, at, Equal.cong(Nat, Nat, Fl.pred, 1n+Sl.Defs.count(r, at), 1n, hc2)))) : {Con{d, After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x)} == Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, _}} : Defs()}; Equal.cong(Defs(), Defs(), y2 => Con{d, y2}, After(is_open, Con{Bk.Def{k, T, u, o}, r}, open, w, n, x), Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, f}, body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, r, open, w, n, x), f, ne, e, fill_same(r, is_open, open, w, n, x, e, c)))); \{}}; \{False: +eb2 => hc2 => \{Sp.And: ne => c => (+d = {Bk.Def{n, Tn, v, on} : Bk.Def}; %Equal.sym(Bool, Sd.Name.is_eq(at, k), False{}, Np.name.sym(k, at, eb2)) : {After(is_open, Con{Bk.Def{k, T, u, o}, Sl.Defs.before(r, d, at)}, open, w, n, x) == Sh.News.put.if(_, d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(Fill(r, open, w), d, at)}) : Defs()}; body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, Sl.Defs.before(r, d, at), open, w, n, x), Ins(Fill(r, open, w), d, at), ne, e, inserts(r, is_open, open, w, n, Tn, v, on, x, at, e, hb, hc2, c))); \{}}; \{}}} : @b2: Bool -> @+eb2: {Sd.Name.is_eq(k, at) == b2 : Bool} -> @hc2: {Sl.Defs.count.if(b2, Sl.Defs.count(r, at)) == 1n : Nat} -> @z2: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)> -> Inserts(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.before.if(b2, Bk.Def{n, Tn, v, on}, Bk.Def{k, T, u, o}, y3 => Sl.Defs.before(r, Bk.Def{n, Tn, v, on}, at), r), Con{Bk.Def{k, T, u, o}, r})}(Sd.Name.is_eq(k, at), {==}, hc, count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), hn))

def drop_none(open: Names(), +n: Name()) -> Not(Th.Names.has(Sl.Names.drop(open, n), n)):
  match open:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, n), b => Not(Th.Names.has(Sl.Names.drop.if(b, j, Sl.Names.drop(rest, n)), n)), eb => drop_none(rest, n), eb => (%Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, eb) : Not(Bool.or(_, Th.Names.has(Sl.Names.drop(rest, n), n))); drop_none(rest, n)))

def body_last(open: Names(), w: World(), +n: Name(), +x: Bk.Term, +v: Bk.Term, +h: Not(Th.Names.has(open, n)), e: Fl.Fits(open, w)) -> {D.World.body(List.append(&2, Name(), open, [n]), List.append(&2, Bk.Term, w, [x]), n, v) == x : Bk.Term}:
  match open w:
    case Nil{} Nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {D.World.body.if(_, x, v) == x : Bk.Term}
      {==}
    case Nil{} Con{+y, +ys}:
      Fl.succ_zero({D.World.body([n], List.append(&2, Bk.Term, w, [x]), n, v) == x : Bk.Term}, List.length(&2, Bk.Term, ys), e)
    case Con{+j, +rest} Nil{}:
      Fl.zero_succ({D.World.body(List.append(&2, Name(), open, [n]), [x], n, v) == x : Bk.Term}, List.length(&2, Name(), rest), e)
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

def get_new(ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Name(), h: Count(n, ds)) -> {Ev.Book.get(Sl.Defs.before(ds, Bk.Def{n, T, v, o}, at), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      get_first(n, Bk.Def{n, T, v, o}, None{})
    case Con{Bk.Def{+k, +Tk, +u, +ok}, +r}:
      {\{True: _ => get_first(n, Bk.Def{n, T, v, o}, Ev.Book.get(Con{Bk.Def{k, Tk, u, ok}, r}, n)); \{False: \{Sp.And: ne => c => (%Equal.sym(Bool, Sd.Name.is_eq(k, n), False{}, ne) : {Ev.Book.get.if(_, Bk.Def{k, Tk, u, ok}, Ev.Book.get(Sl.Defs.before(r, Bk.Def{n, T, v, o}, at), n)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}; get_new(r, n, T, v, o, at, c)); \{}}; \{}}} : @b2: Bool -> @z2: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)> -> {Ev.Book.get(Sl.Defs.before.if(b2, Bk.Def{n, T, v, o}, Bk.Def{k, Tk, u, ok}, y3 => Sl.Defs.before(r, Bk.Def{n, T, v, o}, at), r), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}}(Sd.Name.is_eq(k, at), count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), h))

# no def has the name n
def less_none(ds: Defs(), +n: Name(), h: Count(n, ds)) -> {Sl.Defs.drop(ds, [n]) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      {\{Sp.And: ne => c => (%Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, ne)) : {Sl.Defs.drop.if(Bool.or(_, False{}), Bk.Def{k, T, u, o}, Sl.Defs.drop(r, [n])) == Con{Bk.Def{k, T, u, o}, r} : Defs()}; Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, u, o}, x}, Sl.Defs.drop(r, [n]), r, less_none(r, n, c))); \{}} : @z2: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)> -> {Sl.Defs.drop(Con{Bk.Def{k, T, u, o}, r}, [n]) == Con{Bk.Def{k, T, u, o}, r} : Defs()}}(count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), h))

def Next(ds: Defs(), +n: Name()) -> Maybe<&2, Name()>:
  Ob.Names.next(Sl.Defs.names(ds), n)

# the first def of r has the name at
def First(r: Defs(), +n: Name(), +at: Name()) -> Data:
  +r = r
  {Ob.Names.next.if(True{}, Sl.Defs.names(r), u => Next(r, n)) == Some{at} : Maybe<&2, Name()>}

def none_next(-G: Type, -at: Name(), h: {None{} == Some{at} : Maybe<&2, Name()>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Name()>, Bool, m => Maybe.is_some(&2, Name(), m), None{}, Some{at}, h))

def is_name(+a: Name(), +b: Name(), h: {Some{a} == Some{b} : Maybe<&2, Name()>}) -> Is(Sd.Name.is_eq(a, b)):
  %Equal.cong(Maybe<&2, Name()>, Name(), m => By.maybe(Name(), m, m2 => Name(), Nil{}, k => k), Some{a}, Some{b}, h) : Is(Sd.Name.is_eq(a, _))
  Np.name.refl(a)

def first_there(-G: Type, r: Defs(), +n: Name(), +at: Name(), hx: First(r, n, at), c: Count(at, r)) -> G:
  match r:
    case Nil{}:
      none_next(G, at, hx)
    case Con{Bk.Def{+k, +T, _, _}, +r}:
      {\{Sp.And: ne => _ => K.ft(G, Equal.trans(Bool, True{}, Sd.Name.is_eq(k, at), False{}, Equal.sym(Bool, Sd.Name.is_eq(k, at), True{}, is_name(k, at, hx)), ne)); \{}} : @z2: Sp.And<Not(Sd.Name.is_eq(k, at)), {Sl.Defs.count(r, at) == 0n : Nat}> -> G}(count_zero(Sd.Name.is_eq(k, at), Sl.Defs.count(r, at), c))

def next_step(-G: Type, b: Bool, +r: Defs(), +n: Name(), +at: Name(), hx: {Ob.Names.next.if(b, Sl.Defs.names(r), u => Next(r, n)) == Some{at} : Maybe<&2, Name()>}, c: Count(at, r), go: {Next(r, n) == Some{at} : Maybe<&2, Name()>} -> Count(at, r) -> G) -> G:
  match b:
    case True{}:
      first_there(G, r, n, at, hx, c)
    case False{}:
      go(hx, c)

# the def after n is there
def next_there(-G: Type, ds: Defs(), +n: Name(), +at: Name(), hx: {Next(ds, n) == Some{at} : Maybe<&2, Name()>}, c: Count(at, ds)) -> G:
  match ds:
    case Nil{}:
      none_next(G, at, hx)
    case Con{Bk.Def{+k, +T, _, _}, +r}:
      next_step(G, Sd.Name.is_eq(k, n), r, n, at, hx, {\{Sp.And: _ => c2 => c2; \{}} : @z2: Sp.And<Not(Sd.Name.is_eq(k, at)), {Sl.Defs.count(r, at) == 0n : Nat}> -> {Sl.Defs.count(r, at) == 0n : Nat}}(count_zero(Sd.Name.is_eq(k, at), Sl.Defs.count(r, at), c)), a => b => next_there(G, r, n, at, a, b))

def Moves(+is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +d: Bk.Def, +at: Name(), after: Defs(), ds: Defs()) -> Data:
  {After(is_open, after, open, w, n, x) == Ins(Sl.Defs.drop(Fill(ds, open, w), [n]), d, at) : Defs()}

def ins_first(+r: Defs(), +open: Names(), +w: World(), +n: Name(), +at: Name(), +d: Bk.Def, +hx: First(r, n, at), hc: {Sl.Defs.count(r, at) == 1n : Nat}) -> {Con{d, Fill(r, open, w)} == Ins(Fill(r, open, w), d, at) : Defs()}:
  match r:
    case Nil{}:
      none_next({[d] == r : Defs()}, at, hx)
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      +f = Fill(r, open, w)
      +e = is_name(k, at, hx)
      %Equal.sym(Bool, Sd.Name.is_eq(at, k), True{}, (%Np.name.eq(k, at, e) : Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) :
        {Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, f}} == Sh.News.put.if(_, d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(f, d, at)}) : Defs()}
      %Equal.sym(Defs(), Ins(f, d, at), f, ins_none(f, d, at, fill_count(r, open, w, at, By.bool(Sd.Name.is_eq(k, at), b => @e2: Is(b) -> @h: {Sl.Defs.count.if(b, Sl.Defs.count(r, at)) == 1n : Nat} -> {Sl.Defs.count(r, at) == 0n : Nat}, e2 => h => Equal.cong(Nat, Nat, Fl.pred, 1n+Sl.Defs.count(r, at), 1n, h), e2 => h => K.ff({Sl.Defs.count(r, at) == 0n : Nat}, e2))(e)(hc)))) :
        {Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, f}} == Con{d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, _}} : Defs()}
      {==}

def moves(ds: Defs(), +is_open: Bool, +open: Names(), +w: World(), +n: Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +at: Name(), +e: Fl.Fits(open, w), +hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term},
  hn: {Sl.Defs.count(ds, n) == 1n : Nat}, +hx: {Next(ds, n) == Some{at} : Maybe<&2, Name()>}, hc: {Sl.Defs.count(ds, at) == 1n : Nat}) -> Moves(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.swap(ds, Bk.Def{n, Tn, v, on}), ds):
  match ds:
    case Nil{}:
      none_next(Moves(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, [Bk.Def{n, Tn, v, on}], ds), at, hx)
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      {\{True: +eb2 => hn2 => +hx2 => \{Sp.And: _ => ca => (+d = {Bk.Def{n, Tn, v, on} : Bk.Def}; +f = Fill(r, open, w); +c0 = {Equal.cong(Nat, Nat, Fl.pred, 1n+Sl.Defs.count(r, n), 1n, hn2) : Count(n, r)}; %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%Np.name.eq(k, n, eb2) : Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) : {After(is_open, Con{d, r}, open, w, n, x) == Ins(Sl.Defs.drop.if(Bool.or(_, False{}), Bk.Def{k, T, D.World.body(open, w, k, u), o}, Sl.Defs.drop(f, [n])), d, at) : Defs()}; %Equal.sym(Defs(), Sl.Defs.drop(f, [n]), f, less_none(f, n, fill_count(r, open, w, n, c0))) : {After(is_open, Con{d, r}, open, w, n, x) == Ins(_, d, at) : Defs()}; %Equal.sym(Bk.Term, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v), v, hb) : {Con{Bk.Def{n, Tn, _, on}, After(is_open, r, open, w, n, x)} == Ins(f, d, at) : Defs()}; %Equal.sym(Defs(), After(is_open, r, open, w, n, x), f, fill_same(r, is_open, open, w, n, x, e, c0)) : {Con{d, _} == Ins(f, d, at) : Defs()}; ins_first(r, open, w, n, at, d, hx2, ca)); \{}}; \{False: +eb2 => hn2 => +hx2 => \{Sp.And: na => ca => (+d = {Bk.Def{n, Tn, v, on} : Bk.Def}; +g = Sl.Defs.drop(Fill(r, open, w), [n]); %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, eb2)) : {After(is_open, Con{Bk.Def{k, T, u, o}, Sl.Defs.swap(r, d)}, open, w, n, x) == Ins(Sl.Defs.drop.if(Bool.or(_, False{}), Bk.Def{k, T, D.World.body(open, w, k, u), o}, g), d, at) : Defs()}; %Equal.sym(Bool, Sd.Name.is_eq(at, k), False{}, Np.name.sym(k, at, na)) : {After(is_open, Con{Bk.Def{k, T, u, o}, Sl.Defs.swap(r, d)}, open, w, n, x) == Sh.News.put.if(_, d, Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ins(g, d, at)}) : Defs()}; body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, Sl.Defs.swap(r, d), open, w, n, x), Ins(g, d, at), eb2, e, moves(r, is_open, open, w, n, Tn, v, on, x, at, e, hb, hn2, hx2, ca))); \{}}; \{}}} : @b2: Bool -> @+eb2: {Sd.Name.is_eq(k, n) == b2 : Bool} -> @hn2: {Sl.Defs.count.if(b2, Sl.Defs.count(r, n)) == 1n : Nat} -> @+hx2: {Ob.Names.next.if(b2, Sl.Defs.names(r), y3 => Next(r, n)) == Some{at} : Maybe<&2, Name()>} -> @z2: Sp.And<Not(Sd.Name.is_eq(k, at)), {Sl.Defs.count(r, at) == 1n : Nat}> -> Moves(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, at, Sl.Defs.put.if(b2, Bk.Def{n, Tn, v, on}, Bk.Def{k, T, u, o}, y3 => Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), r), Con{Bk.Def{k, T, u, o}, r})}(Sd.Name.is_eq(k, n), {==}, hn, hx, By.bool(Sd.Name.is_eq(k, at), b => @h: {Sl.Defs.count.if(b, Sl.Defs.count(r, at)) == 1n : Nat} -> Sp.And<Not(b), {Sl.Defs.count(r, at) == 1n : Nat}>, h => Empty.absurd(Sp.And<Not(True{}), {Sl.Defs.count(r, at) == 1n : Nat}>, next_step(Empty, Sd.Name.is_eq(k, n), r, n, at, hx, Equal.cong(Nat, Nat, Fl.pred, 1n+Sl.Defs.count(r, at), 1n, h), x2 => y => next_there(Empty, r, n, at, x2, y))), h => Sp.And{{==}, h})(hc))

def Ends(+is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +d: Bk.Def, after: Defs(), ds: Defs()) -> Data:
  {After(is_open, after, open, w, n, x) == Sl.Defs.add(Sl.Defs.drop(Fill(ds, open, w), [n]), d) : Defs()}

def end_two(b: Bool, r: Defs(), +is_open: Bool, +open: Names(), +w: World(), +n: Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +e: Fl.Fits(open, w),
  hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term}, +eb: {Sd.Name.is_eq(k, n) == b : Bool}, hx: {Ob.Names.next.if(b, Sl.Defs.names(r), y => Next(r, n)) == None{} : Maybe<&2, Name()>},
  go: {Next(r, n) == None{} : Maybe<&2, Name()>} -> Ends(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), r)) ->
  Ends(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, Sl.Defs.put.if(b, Bk.Def{n, Tn, v, on}, Bk.Def{k, T, u, o}, y => Sl.Defs.swap(r, Bk.Def{n, Tn, v, on}), r), Con{Bk.Def{k, T, u, o}, r}):
  match b r:
    case True{} Nil{}:
      +d = {Bk.Def{n, Tn, v, on} : Bk.Def}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), b, (%Np.name.eq(k, n, eb) : Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) :
        {After(is_open, [d], open, w, n, x) == Sl.Defs.add(Sl.Defs.drop.if(Bool.or(_, False{}), Bk.Def{k, T, D.World.body(open, w, k, u), o}, r), d) : Defs()}
      %Equal.sym(Bk.Term, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v), v, hb) : {[Bk.Def{n, Tn, _, on}] == [d] : Defs()}
      {==}
    case True{} Con{Bk.Def{+j, +Tj, +uj, +oj}, +r}:
      K.ft(Ends(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, Con{Bk.Def{n, Tn, v, on}, Con{Bk.Def{j, Tj, uj, oj}, r}}, Con{Bk.Def{k, T, u, o}, Con{Bk.Def{j, Tj, uj, oj}, r}}), Equal.cong(Maybe<&2, Name()>, Bool, m => Maybe.is_some(&2, Name(), m), Some{j}, None{}, hx))
    case False{} +r:
      +d = {Bk.Def{n, Tn, v, on} : Bk.Def}
      +g = Sl.Defs.drop(Fill(r, open, w), [n])
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), b, Np.name.sym(k, n, eb)) :
        {After(is_open, Con{Bk.Def{k, T, u, o}, Sl.Defs.swap(r, d)}, open, w, n, x) == Sl.Defs.add(Sl.Defs.drop.if(Bool.or(_, b), Bk.Def{k, T, D.World.body(open, w, k, u), o}, g), d) : Defs()}
      body_same(is_open, open, w, n, x, k, T, u, o, After(is_open, Sl.Defs.swap(r, d), open, w, n, x), Sl.Defs.add(g, d), eb, e, go(hx))

# the book has no def n, or it is the last one
def ends(ds: Defs(), +is_open: Bool, +open: Names(), +w: World(), +n: Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +x: Bk.Term, +e: Fl.Fits(open, w), +hb: {D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v) == v : Bk.Term},
  hx: {Next(ds, n) == None{} : Maybe<&2, Name()>}) -> Ends(is_open, open, w, n, x, Bk.Def{n, Tn, v, on}, Sl.Defs.swap(ds, Bk.Def{n, Tn, v, on}), ds):
  match ds:
    case Nil{}:
      %Equal.sym(Bk.Term, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, v), v, hb) : {[Bk.Def{n, Tn, _, on}] == [Bk.Def{n, Tn, v, on}] : Defs()}
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      end_two(Sd.Name.is_eq(k, n), r, is_open, open, w, n, Tn, v, on, x, k, T, u, o, e, hb, {==}, hx, y => ends(r, is_open, open, w, n, Tn, v, on, x, e, hb, y))

def get_swap(ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool) -> {Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      get_first(n, Bk.Def{n, T, v, o}, None{})
    case Con{Bk.Def{+k, +Tk, +u, +ok}, +r}:
      By.bool.of(Sd.Name.is_eq(k, n), b => {Ev.Book.get(Sl.Defs.put.if(b, Bk.Def{n, T, v, o}, Bk.Def{k, Tk, u, ok}, y => Sl.Defs.swap(r, Bk.Def{n, T, v, o}), r), n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, eb => get_first(n, Bk.Def{n, T, v, o}, Ev.Book.get(r, n)), eb => (%Equal.sym(Bool, Sd.Name.is_eq(k, n), False{}, eb) : {Ev.Book.get.if(_, Bk.Def{k, Tk, u, ok}, Ev.Book.get(Sl.Defs.swap(r, Bk.Def{n, T, v, o}), n)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}; get_swap(r, n, T, v, o)))

# the def after the only one of its name has another name
def next_twice(-G: Type, ds: Defs(), +n: Name(), hx: {Next(ds, n) == Some{n} : Maybe<&2, Name()>}, hn: {Sl.Defs.count(ds, n) == 1n : Nat}) -> G:
  match ds:
    case Nil{}:
      none_next(G, n, hx)
    case Con{Bk.Def{+k, +T, _, _}, +r}:
      By.bool(Sd.Name.is_eq(k, n), b2 => @hx2: {Ob.Names.next.if(b2, Sl.Defs.names(r), u => Next(r, n)) == Some{n} : Maybe<&2, Name()>} -> @hn2: {Sl.Defs.count.if(b2, Sl.Defs.count(r, n)) == 1n : Nat} -> G, hx2 => hn2 => first_there(G, r, n, n, hx2, Equal.cong(Nat, Nat, Fl.pred, 1n+Sl.Defs.count(r, n), 1n, hn2)), hx2 => hn2 => next_twice(G, r, n, hx2, hn2))(hx)(hn)

# another name is still there when the def n goes
def stays_there(ds: Defs(), +n: Name(), +at: Name(), +ne: Not(Sd.Name.is_eq(n, at)), +h: Is(Th.Names.has(Sl.Defs.names(ds), at))) -> Is(Th.Names.has(Sl.Defs.names(Sl.Defs.drop(ds, [n])), at)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      By.bool.of(Sd.Name.is_eq(n, k), b => Is(Th.Names.has(Sl.Defs.names(Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{k, T, u, o}, Sl.Defs.drop(r, [n]))), at)), +eb => (+nk = {(%Np.name.eq(n, k, eb) : Not(Sd.Name.is_eq(_, at)); ne) : Not(Sd.Name.is_eq(k, at))}; stays_there(r, n, at, ne, (%nk : Is(Bool.or(_, Th.Names.has(Sl.Defs.names(r), at))); h))), +eb => By.bool(Sd.Name.is_eq(k, at), a => @h2: Is(Bool.or(a, Th.Names.has(Sl.Defs.names(r), at))) -> Is(Bool.or(a, Th.Names.has(Sl.Defs.names(Sl.Defs.drop(r, [n])), at))), h2 => {==}, h2 => stays_there(r, n, at, ne, h2))(h))

# The shelf
# ---------

def Known(+i: D.Instance, k: Name()) -> Maybe<&2, Bool>:
  Nm.Trie.get(Bool, k, H.Known(Sl.Instance.book(i)))

def Spot(+i: D.Instance, +f: Defs(), +c: Sl.Change) -> Unit -> E.Spot:
  u => E.Change.spot(E.Mark.is_twice(Known(i, Sl.Change.name(c))), Sl.Change.name(c), H.Known(Sl.Instance.book(i)), f)

def BookAt(+i: D.Instance, +w: World(), +c: Sl.Change) -> Defs():
  D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))

def less_book(ds: Defs(), +n: Name(), +open: Names(), +w: World()) -> {Fill(Sl.Defs.drop(ds, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == Sl.Defs.drop(Fill(ds, open, w), [n]) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      By.bool.of(Sd.Name.is_eq(n, k), b => {Fill(Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{k, T, v, o}, Sl.Defs.drop(r, [n])), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{k, T, D.World.body(open, w, k, v), o}, Sl.Defs.drop(Fill(r, open, w), [n])) : Defs()}, eb => less_book(r, n, open, w), eb => (%Fl.body_drop(open, w, n, k, v, eb) : {Con{Bk.Def{k, T, D.World.body(Sl.Names.drop(open, n), E.World.drop(open, w, n), k, v), o}, Fill(Sl.Defs.drop(r, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n))} == Con{Bk.Def{k, T, _, o}, Sl.Defs.drop(Fill(r, open, w), [n])} : Defs()}; Equal.cong(Defs(), Defs(), z => Con{Bk.Def{k, T, D.World.body(Sl.Names.drop(open, n), E.World.drop(open, w, n), k, v), o}, z}, Fill(Sl.Defs.drop(r, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)), Sl.Defs.drop(Fill(r, open, w), [n]), less_book(r, n, open, w))))

def and_both(-a: Bool, -b: Bool, ha: Is(a), hb: Is(b)) -> Is(Bool.and(a, b)):
  %Equal.sym(Bool, a, True{}, ha) : Is(Bool.and(_, b))
  hb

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

def not_twice(+ds: Defs(), +n: Name(), h: {E.Mark.is_twice(Nm.Trie.get(Bool, n, H.Known(ds))) == False{} : Bool}) -> {Nat.is_gt(Sl.Defs.count(ds, n), 1n) == False{} : Bool}:
  %twice_gt(Sl.Defs.count(ds, n)) : {_ == False{} : Bool}
  %H.counted(ds, n) : {E.Mark.is_twice(_) == False{} : Bool}
  h

# nothing stands after a def that is not there
def next_zero(ds: Defs(), +n: Name(), h: Count(n, ds)) -> {Next(ds, n) == None{} : Maybe<&2, Name()>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, _, _}, +r}:
      {\{Sp.And: ne => c => (%Equal.sym(Bool, Sd.Name.is_eq(k, n), False{}, ne) : {Ob.Names.next.if(_, Sl.Defs.names(r), u => Next(r, n)) == None{} : Maybe<&2, Name()>}; next_zero(r, n, c)); \{}} : @z2: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)> -> {Ob.Names.next.if(Sd.Name.is_eq(k, n), Sl.Defs.names(r), u2 => Next(r, n)) == None{} : Maybe<&2, Name()>}}(count_zero(Sd.Name.is_eq(k, n), Sl.Defs.count(r, n), h))

def next_one(c: Nat, +ds: Defs(), +n: Name(), -at: Name(), hx: {Next(ds, n) == Some{at} : Maybe<&2, Name()>}, ec: {Sl.Defs.count(ds, n) == c : Nat}, h: {Nat.is_gt(c, 1n) == False{} : Bool}) -> {c == 1n : Nat}:
  match c:
    case 0n:
      none_next({0n == 1n : Nat}, at, Equal.trans(Maybe<&2, Name()>, None{}, Next(ds, n), Some{at}, Equal.sym(Maybe<&2, Name()>, Next(ds, n), None{}, next_zero(ds, n, ec)), hx))
    case 1n:
      {==}
    case 2n+p:
      K.ft({2n+p == 1n : Nat}, h)

def Put(+ds: Defs(), +open: Names(), +w: World(), +d: Bk.Def, +is_open: Bool) -> Defs():
  BookAt(D.Instance{ds, open}, w, Sl.Change.put{d, is_open})

# the def before the change, in the filled book
def Old(+i: D.Instance, +w: World(), +c: Sl.Change) -> Maybe<&2, Bk.Def>:
  E.Def.kept(Ev.Book.get(D.Instance.fill(i, w), Sl.Change.name(c)))

# x: the shelf of the filled book before the change
def shelf_if(b: Bool, typed: Bool, m: Maybe<&2, Bool>, i: D.Instance, c: Sl.Change, +w: World(), +x: Sh.Shelf, +e: Fl.Fits(Sl.Instance.open(i), w), +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +em: {Known(i, Sl.Change.name(c)) == m : Maybe<&2, Bool>},
  et: {E.Change.is_typed(m, c, Old(i, w, c)) == typed : Bool}, eb: {E.Change.is_body(typed, c, Sl.Instance.open(i), Old(i, w, c)) == b : Bool}) ->
  Sp.Shelf.For<E.Shelf.change(b, False{}, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>:
  match b typed m i c:
    case False{} _ _ D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, +is_open}:
      By.bool(E.Mark.is_twice(Known(i, n)), twice => @+et2: {E.Mark.is_twice(Known(D.Instance{ds, open}, n)) == twice : Bool} -> Sp.Shelf.For<E.Shelf.put(E.Change.spot(twice, n, H.Known(ds), Fill(ds, open, w)), Bk.Def{n, T, v, o}, x, u4 => Sh.Shelf.of(Put(ds, open, w, Bk.Def{n, T, v, o}, is_open))), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>, +et2 => Sp.For.of{{==}}, +et2 => (%Equal.sym(Maybe<&2, Name()>, E.Defs.next(Fill(ds, open, w), n), Ob.Names.next(Sl.Defs.names(Fill(ds, open, w)), n), Ob.next_is(Fill(ds, open, w), n)) : Sp.Shelf.For<E.Shelf.put(E.Spot.of(_, H.Known(ds)), Bk.Def{n, T, v, o}, x, u4 => Sh.Shelf.of(Put(ds, open, w, Bk.Def{n, T, v, o}, is_open))), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>; %Equal.sym(Names(), Sl.Defs.names(Fill(ds, open, w)), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : Sp.Shelf.For<E.Shelf.put(E.Spot.of(Ob.Names.next(_, n), H.Known(ds)), Bk.Def{n, T, v, o}, x, u4 => Sh.Shelf.of(Put(ds, open, w, Bk.Def{n, T, v, o}, is_open))), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>; By.maybe.of(Name(), Next(ds, n), m3 => Sp.Shelf.For<E.Shelf.put(E.Spot.of(m3, H.Known(ds)), Bk.Def{n, T, v, o}, x, u3 => Sh.Shelf.of(Put(ds, open, w, Bk.Def{n, T, v, o}, is_open))), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>, +em2 => Sp.For.end{Sh.Shelf.less(x, n), Sl.Defs.drop(Fill(ds, open, w), [n]), Bk.Def{n, T, v, o}, Sp.For.less{x, Fill(ds, open, w), n, ex, {==}, {==}}, {==}, (%Equal.sym(Bool, Nat.is_gt(Sl.Defs.count(ds, n), 1n), False{}, not_twice(ds, n, et2)) : {Fill(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open), E.World.change(Sl.Change.put{Bk.Def{n, T, v, o}, is_open}, open, w, u3 => V.Given.body(Ev.Book.get(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), n)))) == Sl.Defs.add(Sl.Defs.drop(Fill(ds, open, w), [n]), Bk.Def{n, T, v, o}) : Defs()} By.bool(is_open, is_open2 => {Fill(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open2), E.World.change(Sl.Change.put{Bk.Def{n, T, v, o}, is_open2}, open, w, u2 => V.Given.body(Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n)))) == Sl.Defs.add(Sl.Defs.drop(Fill(ds, open, w), [n]), Bk.Def{n, T, v, o}) : Defs()}, (+x2 = V.Given.body(Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n)); ends(ds, True{}, open, w, n, T, v, o, x2, e, own_body(True{}, open, w, n, x2, v, e, y => Equal.cong(Maybe<Bk.Def>, Bk.Term, m2 => V.Given.body(m2), Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n), Some{Bk.Def{n, T, v, o}}, get_swap(ds, n, T, v, o))), em2)), ends(ds, False{}, open, w, n, T, v, o, v, e, own_body(False{}, open, w, n, v, v, e, y => {==}), em2)))}, +at2 => +em2 => {\{Some: \{False: +em3 => (+g = Sl.Defs.drop(Fill(ds, open, w), [n]); +hn = next_one(Sl.Defs.count(ds, n), ds, n, at2, em2, {==}, not_twice(ds, n, et2)); +hc = once_one(Sl.Defs.count(ds, at2), (%H.counted(ds, at2) : {_ == Some{False{}} : Maybe<&2, Bool>}; em3)); Sp.For.with{Sh.Shelf.less(x, n), g, Nil{}, [Sh.New{Bk.Def{n, T, v, o}, at2}], Sp.For.less{x, Fill(ds, open, w), n, ex, {==}, {==}}, {==}, and_both(Th.Names.has(Sl.Defs.names(g), at2), True{}, stays_there(Fill(ds, open, w), n, at2, By.bool.of(Sd.Name.is_eq(n, at2), b3 => {b3 == False{} : Bool}, eb3 => next_twice({True{} == False{} : Bool}, ds, n, (%Equal.sym(Name(), n, at2, Np.name.eq(n, at2, eb3)) : {Next(ds, n) == Some{_} : Maybe<&2, Name()>}; em2), hn), eb3 => {==}), (%Equal.sym(Names(), Sl.Defs.names(Fill(ds, open, w)), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : Is(Th.Names.has(_, at2)); Oe.there_of(ds, at2, em3))), {==}), {==}, (%Equal.sym(Bool, Nat.is_gt(Sl.Defs.count(ds, n), 1n), False{}, not_twice(ds, n, et2)) : {Fill(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open), E.World.change(Sl.Change.put{Bk.Def{n, T, v, o}, is_open}, open, w, u32 => V.Given.body(Ev.Book.get(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), n)))) == Ins(g, Bk.Def{n, T, v, o}, at2) : Defs()} By.bool(is_open, is_open22 => {Fill(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open22), E.World.change(Sl.Change.put{Bk.Def{n, T, v, o}, is_open22}, open, w, u22 => V.Given.body(Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n)))) == Ins(Sl.Defs.drop(Fill(ds, open, w), [n]), Bk.Def{n, T, v, o}, at2) : Defs()}, (+x22 = V.Given.body(Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n)); moves(ds, True{}, open, w, n, T, v, o, x22, at2, e, own_body(True{}, open, w, n, x22, v, e, y2 => Equal.cong(Maybe<Bk.Def>, Bk.Term, m22 => V.Given.body(m22), Ev.Book.get(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), n), Some{Bk.Def{n, T, v, o}}, get_swap(ds, n, T, v, o))), hn, em2, hc)), moves(ds, False{}, open, w, n, T, v, o, v, at2, e, own_body(False{}, open, w, n, v, v, e, y2 => {==}), hn, em2, hc)))}); \{True: +em3 => Sp.For.of{{==}}; \{}}}; \{None: +em3 => Sp.For.of{{==}}; \{}}} : @m4: Maybe<&2, Bool> -> @+em3: {Nm.Trie.get(Bool, at2, H.Known(ds)) == m4 : Maybe<&2, Bool>} -> Sp.Shelf.For<E.Shelf.put(E.Spot.if(m4, at2), Bk.Def{n, T, v, o}, x, u6 => Sh.Shelf.of(Put(ds, open, w, Bk.Def{n, T, v, o}, is_open))), Put(ds, open, w, Bk.Def{n, T, v, o}, is_open)>}(Nm.Trie.get(Bool, at2, H.Known(ds)), {==}))))({==})
    case False{} _ _ +i Sl.Change.before{_, _, _}:
      Sp.For.of{{==}}
    case False{} _ _ D.Instance{+ds, +open} Sl.Change.drop{+n}:
      Sp.For.less{x, Fill(ds, open, w), n, ex, {==}, less_book(ds, n, open, w)}
    case True{} False{} _ +i +c:
      K.ff(Sp.Shelf.For<E.Shelf.change(b, typed, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>, eb)
    case True{} True{} Some{False{}} D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, False{}}:
      +f = Fill(ds, open, w)
      +eb2 = {eb : Is(Bool.and(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(E.Def.kept(Ev.Book.get(f, n)), o)))}
      Sp.For.with{x, f, [Sl.Choice{n, v}], Nil{}, ex,
        and_both(Th.Names.has(Sl.Defs.names(f), n), b, (%Equal.sym(Names(), Sl.Defs.names(f), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : Is(Th.Names.has(_, n)); Oe.there_of(ds, n, em)), {==}), {==}, {==},
        (%Equal.sym(Bool, Nat.is_gt(Sl.Defs.count(ds, n), 1n), False{}, Oe.once_of(ds, n, em)) : {Fill(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == With(Fill(ds, open, w), n, v) : Defs()}; %Equal.sym(Names(), Sl.Names.drop(open, n), open, names_drop(open, n, By.bool(Th.Names.has(open, n), b2 => @h: Is(Bool.not(b2)) -> Not(b2), h => K.ff(Not(True{}), h), h => {==})(K.and.l(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(E.Def.kept(Ev.Book.get(f, n)), o), eb2)))) : {Fill(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), _, E.World.drop(open, w, n)) == With(Fill(ds, open, w), n, v) : Defs()}; %Equal.sym(World(), E.World.drop(open, w, n), w, world_drop(open, w, n, By.bool(Th.Names.has(open, n), b2 => @h: Is(Bool.not(b2)) -> Not(b2), h => K.ff(Not(True{}), h), h => {==})(K.and.l(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(E.Def.kept(Ev.Book.get(f, n)), o), eb2)), e)) : {Fill(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), open, _) == With(Fill(ds, open, w), n, v) : Defs()}; swaps(ds, n, T, v, o, open, w, By.bool(Th.Names.has(open, n), b2 => @h: Is(Bool.not(b2)) -> Not(b2), h => K.ff(Not(True{}), h), h => {==})(K.and.l(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(E.Def.kept(Ev.Book.get(f, n)), o), eb2)), Oe.once_of(ds, n, em), et, K.and.r(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(E.Def.kept(Ev.Book.get(f, n)), o), eb2)))}
    case True{} True{} m +i Sl.Change.put{Bk.Def{+n, +T, +v, +o}, True{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(b, False{}, Spot(i, D.Instance.fill(i, w), Sl.Change.put{Bk.Def{n, T, v, o}, b}), Sl.Change.put{Bk.Def{n, T, v, o}, b}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.put{Bk.Def{n, T, v, o}, b}))), BookAt(i, w, Sl.Change.put{Bk.Def{n, T, v, o}, b})>, eb)
    case True{} True{} m +i Sl.Change.before{+d, +at, +o}:
      K.ff(Sp.Shelf.For<E.Shelf.change(b, False{}, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>, eb)
    case True{} True{} m +i Sl.Change.drop{+k}:
      K.ff(Sp.Shelf.For<E.Shelf.change(b, False{}, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>, eb)
    case True{} True{} None{} +i Sl.Change.put{+d, False{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(b, False{}, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>, et)
    case True{} True{} Some{True{}} +i Sl.Change.put{+d, False{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(b, False{}, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>, et)

# the new def before another one is all that the change does to the filled book
def new_book(there: Nat, +ds: Defs(), +open: Names(), +w: World(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Name(), +is_open: Bool, +x: Bk.Term, +ez: {there == 0n : Nat}, +hn: Count(n, ds), hk: {Sl.Defs.count(ds, at) == 1n : Nat}, +e: Fl.Fits(open, w),
  hx: {is_open == True{} : Bool} -> {x == V.Given.body(Ev.Book.get(Sl.Defs.insert(there, ds, Bk.Def{n, T, v, o}, at), n)) : Bk.Term}) -> {After(is_open, Sl.Defs.insert(there, ds, Bk.Def{n, T, v, o}, at), open, w, n, x) == Ins(Fill(ds, open, w), Bk.Def{n, T, v, o}, at) : Defs()}:
  match there:
    case 0n:
      inserts(ds, is_open, open, w, n, T, v, o, x, at, e,
        own_body(is_open, open, w, n, x, v, e, y => Equal.trans(Bk.Term, x, V.Given.body(Ev.Book.get(Sl.Defs.before(ds, Bk.Def{n, T, v, o}, at), n)), v, hx(y),
          Equal.cong(Maybe<Bk.Def>, Bk.Term, m => V.Given.body(m), Ev.Book.get(Sl.Defs.before(ds, Bk.Def{n, T, v, o}, at), n), Some{Bk.Def{n, T, v, o}}, get_new(ds, n, T, v, o, at, hn)))), hk, hn)
    case 1n+p:
      Fl.succ_zero({After(is_open, Sl.Defs.put(ds, Bk.Def{n, T, v, o}), open, w, n, x) == Ins(Fill(ds, open, w), Bk.Def{n, T, v, o}, at) : Defs()}, p, ez)

def Place(+i: D.Instance, c: Sl.Change) -> Maybe<&2, Bool>:
  E.Change.place(c, H.Known(Sl.Instance.book(i)))

def New(b: Bool, +i: D.Instance, +w: World(), +c: Sl.Change, x: Sh.Shelf) -> Data:
  Sp.Shelf.For<E.Shelf.change(b, True{}, Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>

def new_for(is_open: Bool, +ds: Defs(), +open: Names(), +w: World(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Name(), +x: Sh.Shelf, +e: Fl.Fits(open, w), +ex: Sp.Shelf.For<x, Fill(ds, open, w)>, +hz: Count(n, ds), +hk: {Sl.Defs.count(ds, at) == 1n : Nat},
  +ht: Is(Bool.and(Th.Names.has(Sl.Defs.names(Fill(ds, open, w)), at), True{}))) -> New(False{}, D.Instance{ds, open}, w, Sl.Change.before{Bk.Def{n, T, v, o}, at, is_open}, x):
  match is_open:
    case True{}:
      +c = Sl.Defs.count(ds, n)
      Sp.For.with{x, Fill(ds, open, w), Nil{}, [Sh.New{Bk.Def{n, T, v, o}, at}], ex, {==}, ht, {==}, new_book(c, ds, open, w, n, T, v, o, at, True{}, V.Given.body(Ev.Book.get(Sl.Defs.insert(c, ds, Bk.Def{n, T, v, o}, at), n)), hz, hz, hk, e, y => {==})}
    case False{}:
      +c = Sl.Defs.count(ds, n)
      Sp.For.with{x, Fill(ds, open, w), Nil{}, [Sh.New{Bk.Def{n, T, v, o}, at}], ex, {==}, ht, {==}, new_book(c, ds, open, w, n, T, v, o, at, False{}, v, hz, hz, hk, e, y => K.ff({v == V.Given.body(Ev.Book.get(Sl.Defs.insert(c, ds, Bk.Def{n, T, v, o}, at), n)) : Bk.Term}, y))}

def shelf_new(m: Maybe<&2, Bool>, pl: Maybe<&2, Bool>, b: Bool, typed: Bool, c: Sl.Change, i: D.Instance, +w: World(), +x: Sh.Shelf, +e: Fl.Fits(Sl.Instance.open(i), w), +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, em: {Known(i, Sl.Change.name(c)) == m : Maybe<&2, Bool>}, +ep: {Place(i, c) == pl : Maybe<&2, Bool>},
  en: {E.Change.is_new(m, pl, c) == True{} : Bool}, eb: {E.Change.is_body(typed, c, Sl.Instance.open(i), Old(i, w, c)) == b : Bool}) -> New(b, i, w, c, x):
  match m pl b typed c i:
    case None{} Some{False{}} False{} _ Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, +is_open} D.Instance{+ds, +open}:
      new_for(is_open, ds, open, w, n, T, v, o, at, x, e, ex, none_zero(Sl.Defs.count(ds, n), (%H.counted(ds, n) : {_ == None{} : Maybe<&2, Bool>}; em)), once_one(Sl.Defs.count(ds, at), (%H.counted(ds, at) : {_ == Some{False{}} : Maybe<&2, Bool>}; ep)), and_both(Th.Names.has(Sl.Defs.names(Fill(ds, open, w)), at), True{}, (%Equal.sym(Names(), Sl.Defs.names(Fill(ds, open, w)), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : Is(Th.Names.has(_, at)); Oe.there_of(ds, at, ep)), {==}))
    case None{} Some{False{}} True{} True{} Sl.Change.before{_, _, _} i:
      K.ff(New(b, i, w, c, x), eb)
    case None{} Some{False{}} True{} False{} Sl.Change.before{_, _, _} i:
      K.ff(New(b, i, w, c, x), eb)
    case None{} Some{False{}} b _ Sl.Change.put{_, _} i:
      K.ff(New(b, i, w, c, x), en)
    case None{} Some{False{}} b _ Sl.Change.drop{_} i:
      K.ff(New(b, i, w, c, x), en)
    case None{} Some{True{}} b _ c i:
      K.ff(New(b, i, w, c, x), en)
    case None{} None{} b _ c i:
      K.ff(New(b, i, w, c, x), en)
    case Some{_} _ b _ c i:
      K.ff(New(b, i, w, c, x), en)

def shelf_ok(+i: D.Instance, +c: Sl.Change, +w: World(), +x: Sh.Shelf, +e: Fl.Fits(Sl.Instance.open(i), w), +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>) ->
  Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Known(i, Sl.Change.name(c)), c, Old(i, w, c)), c, Sl.Instance.open(i), Old(i, w, c)), E.Change.is_new(Known(i, Sl.Change.name(c)), Place(i, c), c), Spot(i, D.Instance.fill(i, w), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>:
  By.bool.of(E.Change.is_new(Known(i, Sl.Change.name(c)), Place(i, c), c), nw => Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Known(i, Sl.Change.name(c)), c, Old(i, w, c)), c, Sl.Instance.open(i), Old(i, w, c)), nw, Spot(i, D.Instance.fill(i, w), c), c, x, u2 => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>, en => (+t = E.Change.is_typed(Known(i, Sl.Change.name(c)), c, Old(i, w, c)); +b = E.Change.is_body(t, c, Sl.Instance.open(i), Old(i, w, c)); shelf_new(Known(i, Sl.Change.name(c)), Place(i, c), b, t, c, i, w, x, e, ex, {==}, {==}, en, {==})), en => (+t = E.Change.is_typed(Known(i, Sl.Change.name(c)), c, Old(i, w, c)); +b = E.Change.is_body(t, c, Sl.Instance.open(i), Old(i, w, c)); shelf_if(b, t, Known(i, Sl.Change.name(c)), i, c, w, x, e, ex, {==}, {==}, {==})))
