import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../../impl.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../shelf.bend as Sh
import ./heads.bend as He
import ./solver_shelf.bend as Sf
import ./solver_hints.bend as H
import ./solver_checks.bend as Sc
import ./part_known.bend as Pk

# The book with the bodies of a try
# =================================
#
# With bodies for holes, the filled book is the one of another world. New defs come in between, and nothing else changes.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Defs() -> Data:
  List<&2, Bk.Def>

def World() -> Data:
  List<&2, Bk.Term>

def Choices() -> Data:
  List<&2, Sl.Choice>

def News() -> Data:
  List<&2, Sh.New>

def Has(ks: Names(), +k: Name()) -> Data:
  {Th.Names.has(ks, k) == True{} : Bool}

def Not(ks: Names(), +k: Name()) -> Data:
  {Th.Names.has(ks, k) == False{} : Bool}

# The world
# ---------

def body_at(b: Bool, +n: Name(), +k: Name(), +x: Bk.Term, +r: Bk.Term, +cs: Choices(), +v: Bk.Term, -r2: Bk.Term, +eb: {Sd.Name.is_eq(n, k) == b : Bool}, ih: {b == False{} : Bool} -> {r2 == Sh.Choice.get(cs, k, r) : Bk.Term}) ->
  {D.World.body.if(b, Sh.Choice.get(cs, n, x), r2) == Sh.Choice.get(cs, k, D.World.body.if(b, x, r)) : Bk.Term}:
  match b:
    case True{}:
      %Np.name.eq(n, k, eb) : {Sh.Choice.get(cs, n, x) == Sh.Choice.get(cs, _, x) : Bk.Term}
      {==}
    case False{}:
      ih({==})

def not_true(-P: Type, -b: Bool, e: {b == False{} : Bool}, h: {b == True{} : Bool}) -> P:
  K.ff(P, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, e), h))

def or_past(b: Bool, -c: Bool, e: {b == False{} : Bool}, h: {Bool.or(b, c) == True{} : Bool}) -> {c == True{} : Bool}:
  match b:
    case False{}:
      h
    case True{}:
      K.ft({c == True{} : Bool}, e)

def body_with(open: Names(), w: World(), +cs: Choices(), +k: Name(), +v: Bk.Term, el: {List.length(&2, Bk.Term, w) == List.length(&2, Name(), open) : Nat}, h: Has(open, k)) ->
  {D.World.body(open, V.World.with(open, w, cs), k, v) == Sh.Choice.get(cs, k, D.World.body(open, w, k, v)) : Bk.Term}:
  match open w:
    case Nil{} _:
      K.ff({v == Sh.Choice.get(cs, k, v) : Bk.Term}, h)
    case Con{+n, +open} Nil{}:
      K.zero.succ({D.World.body(Con{n, open}, V.World.with(Con{n, open}, Nil{}, cs), k, v) == Sh.Choice.get(cs, k, D.World.body(Con{n, open}, Nil{}, k, v)) : Bk.Term}, List.length(&2, Name(), open), el)
    case Con{+n, +open} Con{+x, +w}:
      body_at(Sd.Name.is_eq(n, k), n, k, x, D.World.body(open, w, k, v), cs, v, D.World.body(open, V.World.with(open, w, cs), k, v), {==}, e => body_with(open, w, cs, k, v, K.succ.inj(List.length(&2, Bk.Term, w), List.length(&2, Name(), open), el), or_past(Sd.Name.is_eq(n, k), Th.Names.has(open, k), e, h)))

def no_not(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, h)

def not_in(-ks: Names(), -js: Names(), +k: Name(), b: Bool, eb: {Th.Names.has(ks, k) == b : Bool}, hk: Not(js, k), go: Has(ks, k) -> Has(js, k)) -> Not(ks, k):
  match b:
    case False{}:
      eb
    case True{}:
      not_true(Not(ks, k), Th.Names.has(js, k), hk, go(eb))

def def_with(b: Bool, +open: Names(), +w: World(), +cs: Choices(), +k: Name(), +v: Bk.Term, eb: {Th.Names.has(open, k) == b : Bool}, el: {List.length(&2, Bk.Term, w) == List.length(&2, Name(), open) : Nat}, +hc: {Th.Names.within(Sh.Choices.names(cs), open) == True{} : Bool}) ->
  {D.World.body(open, V.World.with(open, w, cs), k, v) == Sh.Choice.get(cs, k, D.World.body(open, w, k, v)) : Bk.Term}:
  match b:
    case True{}:
      body_with(open, w, cs, k, v, el, eb)
    case False{}:
      +eb = eb
      %Equal.sym(Bk.Term, D.World.body(open, V.World.with(open, w, cs), k, v), v, He.body_out(open, V.World.with(open, w, cs), k, v, eb)) : {_ == Sh.Choice.get(cs, k, D.World.body(open, w, k, v)) : Bk.Term}
      %Equal.sym(Bk.Term, D.World.body(open, w, k, v), v, He.body_out(open, w, k, v, eb)) : {v == Sh.Choice.get(cs, k, _) : Bk.Term}
      Equal.sym(Bk.Term, Sh.Choice.get(cs, k, v), v, Sf.choice_no(cs, k, v, not_in(Sh.Choices.names(cs), open, k, Th.Names.has(Sh.Choices.names(cs), k), {==}, eb, h => Pk.within_has(Sh.Choices.names(cs), open, k, hc, h))))

def fill_go(ds: Defs(), +open: Names(), +w: World(), +cs: Choices(), +el: {List.length(&2, Bk.Term, w) == List.length(&2, Name(), open) : Nat}, +hc: {Th.Names.within(Sh.Choices.names(cs), open) == True{} : Bool}) ->
  {D.Defs.fill(ds, open, V.World.with(open, w, cs)) == Sh.Defs.with(D.Defs.fill(ds, open, w), cs, Nil{}) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %def_with(Th.Names.has(open, k), open, w, cs, k, v, {==}, el, hc) : {Con{Bk.Def{k, T, D.World.body(open, V.World.with(open, w, cs), k, v), o}, D.Defs.fill(rest, open, V.World.with(open, w, cs))} == Con{Bk.Def{k, T, _, o}, Sh.Defs.with(D.Defs.fill(rest, open, w), cs, Nil{})} : Defs()}
      Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, D.World.body(open, V.World.with(open, w, cs), k, v), o}, r}, D.Defs.fill(rest, open, V.World.with(open, w, cs)), Sh.Defs.with(D.Defs.fill(rest, open, w), cs, Nil{}), fill_go(rest, open, w, cs, el, hc))

# the filled book of the world with the bodies
def fill_with(i: S.Instance, +w: World(), +cs: Choices(), el: {List.length(&2, Bk.Term, w) == List.length(&2, Name(), Sl.Instance.open(i)) : Nat}, hc: {Th.Names.within(Sh.Choices.names(cs), Sl.Instance.open(i)) == True{} : Bool}) ->
  {D.Instance.fill(i, V.World.with(Sl.Instance.open(i), w, cs)) == Sh.Defs.with(D.Instance.fill(i, w), cs, Nil{}) : Defs()}:
  match i:
    case S.Instance{ds, +open}:
      fill_go(ds, open, w, cs, el, hc)

def with_length(open: Names(), w: World(), +cs: Choices(), el: {List.length(&2, Bk.Term, w) == List.length(&2, Name(), open) : Nat}) -> {List.length(&2, Bk.Term, V.World.with(open, w, cs)) == List.length(&2, Name(), open) : Nat}:
  match open w:
    case Nil{} _:
      {==}
    case Con{+n, +open} Nil{}:
      el
    case Con{+n, +open} Con{+x, +w}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Bk.Term, V.World.with(open, w, cs)), List.length(&2, Name(), open),
        with_length(open, w, cs, K.succ.inj(List.length(&2, Bk.Term, w), List.length(&2, Name(), open), el)))

# The names
# ---------

def with_names(ds: Defs(), +cs: Choices()) -> {Sl.Defs.names(Sh.Defs.with(ds, cs, Nil{})) == Sl.Defs.names(ds) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, T, v, o}, +more}:
      Equal.cong(Names(), Names(), x => Con{k, x}, Sl.Defs.names(Sh.Defs.with(more, cs, Nil{})), Sl.Defs.names(more), with_names(more, cs))

# What no try touches
# -------------------

def keep_cong(b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +v2: Bk.Term, +o: Bool, -x: Defs(), -y: Defs(), ev: {b == True{} : Bool} -> {v == v2 : Bk.Term}, e: {x == y : Defs()}) -> {D.Defs.keep.if(b, Bk.Def{k, T, v, o}, x) == D.Defs.keep.if(b, Bk.Def{k, T, v2, o}, y) : Defs()}:
  match b:
    case True{}:
      %ev({==}) : {Con{Bk.Def{k, T, v, o}, x} == Con{Bk.Def{k, T, _, o}, y} : Defs()}
      Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, v, o}, r}, x, y, e)
    case False{}:
      e

def keep_with(ds: Defs(), +cs: Choices(), +js: Names(), +ap: {Sl.Names.apart(js, Sh.Choices.names(cs)) == True{} : Bool}) -> {D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), js) == D.Defs.keep(ds, js) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      keep_cong(Th.Names.has(js, k), k, T, Sh.Choice.get(cs, k, v), v, o, D.Defs.keep(Sh.Defs.with(rest, cs, Nil{}), js), D.Defs.keep(rest, js), h => Sf.choice_no(cs, k, v, Sc.apart_no(js, Sh.Choices.names(cs), k, ap, h)), keep_with(rest, cs, js, ap))

def put_out_if(b: Bool, c: Bool, +d: Bk.Def, -x: Defs(), -y: Defs(), +js: Names(), ed: {c == False{} : Bool}, ec: {Th.Names.has(js, Sh.Def.name(d)) == c : Bool}, e: {D.Defs.keep(x, js) == D.Defs.keep(y, js) : Defs()}) -> {D.Defs.keep(Sh.News.put.if(b, d, x), js) == D.Defs.keep(y, js) : Defs()}:
  match b d:
    case False{} _:
      e
    case True{} Bk.Def{+k, +T, +v, +o}:
      %Equal.sym(Bool, Th.Names.has(js, k), False{}, Equal.trans(Bool, Th.Names.has(js, k), c, False{}, ec, ed)) : {D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(x, js)) == D.Defs.keep(y, js) : Defs()}
      e

# js names none of the new defs
def put_out(new: News(), +k: Name(), +r: Defs(), +js: Names(), +ap: {Sl.Names.apart(Sh.News.names(new), js) == True{} : Bool}) -> {D.Defs.keep(Sh.News.put(new, k, r), js) == D.Defs.keep(r, js) : Defs()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +j}, +more}:
      put_out_if(Sd.Name.is_eq(j, k), Th.Names.has(js, Sh.Def.name(d)), d, Sh.News.put(more, k, r), r, js, no_not(Th.Names.has(js, Sh.Def.name(d)), K.and.l(Bool.not(Th.Names.has(js, Sh.Def.name(d))), Sl.Names.apart(Sh.News.names(more), js), ap)), {==}, put_out(more, k, r, js, K.and.r(Bool.not(Th.Names.has(js, Sh.Def.name(d))), Sl.Names.apart(Sh.News.names(more), js), ap)))

def keep_news(ds: Defs(), +cs: Choices(), +new: News(), +js: Names(), +ap: {Sl.Names.apart(Sh.News.names(new), js) == True{} : Bool}) -> {D.Defs.keep(Sh.Defs.with(ds, cs, new), js) == D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), js) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Defs(), D.Defs.keep(Sh.News.put(new, k, Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)}), js), D.Defs.keep(Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)}, js), put_out(new, k, Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)}, js, ap)) :
        {_ == D.Defs.keep(Sh.Defs.with(Con{Bk.Def{k, T, v, o}, rest}, cs, Nil{}), js) : Defs()}
      keep_cong(Th.Names.has(js, k), k, T, Sh.Choice.get(cs, k, v), Sh.Choice.get(cs, k, v), o, D.Defs.keep(Sh.Defs.with(rest, cs, new), js), D.Defs.keep(Sh.Defs.with(rest, cs, Nil{}), js), h => {==}, keep_news(rest, cs, new, js, ap))

# The names of the book with the new defs: the ones of the book, and the new ones

def later(b: Bool, -c: Bool, h: {c == True{} : Bool}) -> {Bool.or(b, c) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def put_more_if(b: Bool, d: Bk.Def, -x: Defs(), +j: Name(), h: Has(Sl.Defs.names(x), j)) -> Has(Sl.Defs.names(Sh.News.put.if(b, d, x)), j):
  match b d:
    case False{} _:
      h
    case True{} Bk.Def{+k, _, _, _}:
      later(Sd.Name.is_eq(k, j), Th.Names.has(Sl.Defs.names(x), j), h)

def put_more(new: News(), +k: Name(), +r: Defs(), +j: Name(), h: Has(Sl.Defs.names(r), j)) -> Has(Sl.Defs.names(Sh.News.put(new, k, r)), j):
  match new:
    case Nil{}:
      h
    case Con{Sh.New{+d, +n}, +more}:
      put_more_if(Sd.Name.is_eq(n, k), d, Sh.News.put(more, k, r), j, put_more(more, k, r, j, h))

def names_step(b: Bool, -x: Names(), -y: Names(), +j: Name(), h: {Bool.or(b, Th.Names.has(x, j)) == True{} : Bool}, go: Has(x, j) -> Has(y, j)) -> {Bool.or(b, Th.Names.has(y, j)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      go(h)

def names_more(ds: Defs(), +cs: Choices(), +new: News(), +j: Name(), h: Has(Sl.Defs.names(ds), j)) -> Has(Sl.Defs.names(Sh.Defs.with(ds, cs, new)), j):
  match ds:
    case Nil{}:
      K.ff({False{} == True{} : Bool}, h)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      put_more(new, k, Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)}, j,
        names_step(Sd.Name.is_eq(k, j), Sl.Defs.names(rest), Sl.Defs.names(Sh.Defs.with(rest, cs, new)), j, h, x => names_more(rest, cs, new, j, x)))

def back_if(b: Bool, d: Bk.Def, -x: Defs(), -y: Names(), -m: Bool, +j: Name(), +hn: {Bool.or(Sd.Name.is_eq(Sh.Def.name(d), j), m) == False{} : Bool}, h: Has(Sl.Defs.names(Sh.News.put.if(b, d, x)), j), go: {m == False{} : Bool} -> Has(Sl.Defs.names(x), j) -> Has(y, j)) -> Has(y, j):
  match b d:
    case False{} Bk.Def{+k, _, _, _}:
      go(Sf.or_no_r(Sd.Name.is_eq(k, j), m, hn), h)
    case True{} Bk.Def{+k, _, _, _}:
      go(Sf.or_no_r(Sd.Name.is_eq(k, j), m, hn), or_past(Sd.Name.is_eq(k, j), Th.Names.has(Sl.Defs.names(x), j), Sf.or_no_l(Sd.Name.is_eq(k, j), m, hn), h))

def put_back(new: News(), +k: Name(), +r: Defs(), +j: Name(), +hn: Not(Sh.News.names(new), j), h: Has(Sl.Defs.names(Sh.News.put(new, k, r)), j)) -> Has(Sl.Defs.names(r), j):
  match new:
    case Nil{}:
      h
    case Con{Sh.New{+d, +n}, +more}:
      back_if(Sd.Name.is_eq(n, k), d, Sh.News.put(more, k, r), Sl.Defs.names(r), Th.Names.has(Sh.News.names(more), j), j, hn, h, x => y => put_back(more, k, r, j, x, y))

def names_back(ds: Defs(), +cs: Choices(), +new: News(), +j: Name(), +hn: Not(Sh.News.names(new), j), h: Has(Sl.Defs.names(Sh.Defs.with(ds, cs, new)), j)) -> Has(Sl.Defs.names(ds), j):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      names_step(Sd.Name.is_eq(k, j), Sl.Defs.names(Sh.Defs.with(rest, cs, new)), Sl.Defs.names(rest), j,
        put_back(new, k, Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)}, j, hn, h), x => names_back(rest, cs, new, j, hn, x))
