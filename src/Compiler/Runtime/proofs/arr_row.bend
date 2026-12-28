# arrays: the loops over the fields of a row
# ==========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_push.bend as Au
import ./arr_state.bend as As

# Writes in the memory of arrays
# ------------------------------

# the memory of arrays g is f after the writes ps
def Has(+f: Nt.Wd, +ps: List<&2, Am.Put>, +g: Nt.Wd) -> Data:
  Sp.And({Nt.Flat.ws(g) == Am.Puts(ps, Nt.Flat.ws(f)) : List<&2, Nt.Wd>}, {Nt.Flat.pages(g) == Nt.Flat.pages(f) : Nat})

# the run u ends in the state t, which is s after the writes ps in its memory of arrays f
def Did(+s: Nt.State, +f: Nt.Wd, +ps: List<&2, Am.Put>, +u: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Sp.And({u == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Sp.And(As.Moves(s, t), Has(f, ps, Nt.State.flat(t)))))

def did.none(+s: Nt.State, +f: Nt.Wd, +u: Nt.Res, hf: {Nt.State.flat(s) == f : Nt.Wd}, e: {u == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}) -> Did(s, f, Nil{}, u):
  %hf : Did(s, _, Nil{}, u)
  (s, (e, (As.moves.refl(s), ({==}, {==}))))

# one write, and then the other ones
def did.step(+s: Nt.State, +f: Nt.Wd, +x: Nat, +v: Nt.Wd, +ps: List<&2, Am.Put>, +u: Nt.Res, +z: Nt.Res, h: Did(Ao.With(s, Ao.Wrote(f, x, v)), Ao.Wrote(f, x, v), ps, u), g: @+y: Nt.Res -> {u == y : Nt.Res} -> {z == y : Nt.Res}) -> Did(s, f, Con{Am.Put{x, v}, ps}, z):
  (+t, (e, (mv, (e0, g0)))) = h
  +g1 = Ao.Wrote(f, x, v)
  +e1 = {e0 : {Nt.Flat.ws(Nt.State.flat(t)) == Am.Puts(ps, Nt.Flat.sets(Nt.Flat.ws(f), x, v)) : List<&2, Nt.Wd>}}
  +e2 = {g0 : {Nt.Flat.pages(Nt.State.flat(t)) == Nt.Flat.pages(f) : Nat}}
  (t, (g(Nt.Res.ret{Nt.Wd.num{0n}, t}, e), (As.moves.trans(s, Ao.With(s, g1), t, As.moves.with(s, g1), mv), (e1, e2))))

# a memory of arrays with the same pages
def end.pages(+f: Nt.Wd, +g: Nt.Wd, e: {Nt.Flat.pages(f) == Nt.Flat.pages(g) : Nat}) -> {A.Flat.end(f) == A.Flat.end(g) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.mul(x, Nt.Page.words()), Nt.Flat.pages(f), Nt.Flat.pages(g), e)

def wrote.end(+f: Nt.Wd, +x: Nat, +v: Nt.Wd) -> {A.Flat.end(f) == A.Flat.end(Ao.Wrote(f, x, v)) : Nat}:
  end.pages(f, Ao.Wrote(f, x, v), {==})

def has.end(+f: Nt.Wd, +g: Nt.Wd, +ps: List<&2, Am.Put>, h: Has(f, ps, g)) -> {A.Flat.end(g) == A.Flat.end(f) : Nat}:
  (_, e) = h
  end.pages(g, f, e)

# Rt.array.move
# -------------

def Move.run(+k: Nat, +e: Nat, +x: Nat, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.move()}, [Nt.Wd.adr{e}, Nt.Wd.adr{x}, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs)

def Move.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.move()}) == Some{Rt.Fun.array.move()} : Maybe<&2, Nt.Fun>}

def move.end(s: Nt.State, +q: Nat, +e: Nat, +x: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +found: Move.found(fs)) -> {Move.run(1n+q, e, x, r, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.move(), q, [Nt.Wd.adr{e}, Nt.Wd.adr{x}, Nt.Wd.num{r}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(r, r), True{}, K.eq.refl(r)), (Nt.Wd.num{0n}, ({==}, {==})))})

def move.goes(s: Nt.State, +q: Nat, +e: Nat, +x: Nat, +i: Nat, +r: Nat, +v: Nt.Wd, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: Move.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +a: Ao.In(f, Nat.add(i, e)), +b: Ao.In(f, Nat.add(i, x)), +j: Sp.Le(1n+i, A.Flat.end(f)), +ne: {Nat.is_eq(i, r) == False{} : Bool}, +has: A.Is(Nt.Flat.ws(f), Nat.add(i, e), v), h: {Move.run(q, e, x, 1n+i, r, Ao.With(s, Ao.Wrote(f, Nat.add(i, x), v)), fs) == u : Nt.Res}) ->
  {Move.run(1n+q, e, x, i, r, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +ae = {Ao.plus(e, i, Nat.add(i, e), {==}, Ft.below(Nat.add(i, e), end, c, K.le.trans(Nat.add(i, e), 1n+Nat.add(i, e), end, L.le.up(1n, Nat.add(i, e)), a))) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{e}, Nt.Wd.num{i}) == Some{Nt.Wd.adr{Nat.add(i, e)}} : Maybe<&2, Nt.Wd>}}
      +ax = {Ao.plus(x, i, Nat.add(i, x), {==}, Ft.below(Nat.add(i, x), end, c, K.le.trans(Nat.add(i, x), 1n+Nat.add(i, x), end, L.le.up(1n, Nat.add(i, x)), b))) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{i}) == Some{Nt.Wd.adr{Nat.add(i, x)}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.array.move(), q, [Nt.Wd.adr{e}, Nt.Wd.adr{x}, Nt.Wd.num{i}, Nt.Wd.num{r}], s1, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, r), False{}, ne), (v, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{e}, Nt.Wd.num{i}), Nat.add(i, e), v, hf, ae, a, has),
          (v, (Ao.With(s1, Ao.Wrote(f, Nat.add(i, x), v)), ({==}, (Ao.store(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{i}), Nat.add(i, x), v, hf, ax, b),
            ([Nt.Wd.adr{e}, Nt.Wd.adr{x}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], (Ao.cons(Some{Nt.Wd.adr{e}}, Nt.Wd.adr{e}, Nt.Wds.cons(Some{Nt.Wd.adr{x}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]})), [Nt.Wd.adr{x}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
                Ao.cons(Some{Nt.Wd.adr{x}}, Nt.Wd.adr{x}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]}), [Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
                  Ao.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Nt.Wd.num{1n+i}, Some{[Nt.Wd.num{r}]}, [Nt.Wd.num{r}], Ao.add(i, 1n, 1n+i, {==}, Ft.below(1n+i, end, c, j)), {==}))), h)))))))))})

# the word written is none of those still to read
def move.apart(+i: Nat, +x: Nat, +n: Nat, +e: Nat, +r: Nat, +le: Sp.Le(1n+Nat.add(n, i), r), +ir: Sp.Le(1n+i, r), far: Sp.Alt(Sp.Le(Nat.add(r, e), x), Sp.Le(Nat.add(r, x), e))) -> Sp.Alt(Sp.Le(1n+Nat.add(i, x), 1n+Nat.add(i, e)), Sp.Le(Nat.add(n, 1n+Nat.add(i, e)), Nat.add(i, x))):
  match far:
    case Inl{+f}:
      Inr{L.lin([i, x, n, e, r], L.P{L.V{2n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{3n}}}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{4n}}, L.F{L.P{L.V{4n}, L.V{3n}}, L.V{1n}}], (le, (f, Unit{})), {==})}
    case Inr{+f}:
      Inl{L.lin([i, x, r, e], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{3n}}}, [L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (f, Unit{}), {==})}

# LAW: the loop puts the fields w, which are at e from i on, at x
def move.run(k: Nat, w: List<&2, Nt.Wd>, +e: Nat, +x: Nat, +i: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Move.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +sum: {Nat.add(List.length(&2, Nt.Wd, w), i) == r : Nat}, +far: Sp.Alt(Sp.Le(Nat.add(r, e), x), Sp.Le(Nat.add(r, x), e)), +top: Sp.Le(Nat.add(r, e), A.Flat.end(f)), +hi: Sp.Le(Nat.add(r, x), A.Flat.end(f)), +in: A.Row.in(w, Nt.Flat.ws(f), Nat.add(i, e)), +steps: Sp.Le(1n+List.length(&2, Nt.Wd, w), k)) -> Did(s, f, Au.Row.puts(w, Nat.add(i, x)), Move.run(k, e, x, i, r, s, fs)):
  match k w in:
    case 0n +w0 _:
      K.ff(Did(s, f, Au.Row.puts(w0, Nat.add(i, x)), Move.run(0n, e, x, i, r, s, fs)), steps)
    case 1n+(+q) Nil{} _:
      %sum : Did(s, f, Nil{}, Move.run(1n+q, e, x, i, _, s, fs))
      did.none(s, f, Move.run(1n+q, e, x, i, i, s, fs), hf, move.end(s, q, e, x, i, fs, found))
    case 1n+(+q) Con{+v, +rest} Tuple{+has, +more}:
      +n = List.length(&2, Nt.Wd, rest)
      +end = A.Flat.end(f)
      +y = Nat.add(i, x)
      +g = Ao.Wrote(f, y, v)
      +le = {L.le.eq(1n+Nat.add(n, i), r, sum) : Sp.Le(1n+Nat.add(n, i), r)}
      +ir = {L.lin([i, r, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (le, Unit{}), {==}) : Sp.Le(1n+i, r)}
      +ps = {[Am.Put{y, v}] : List<&2, Am.Put>}
      did.step(s, f, y, v, Au.Row.puts(rest, 1n+y), Move.run(q, e, x, 1n+i, r, Ao.With(s, g), fs), Move.run(1n+q, e, x, i, r, s, fs),
        move.run(q, rest, e, x, 1n+i, r, Ao.With(s, g), g, fs, found, Ao.flat.with(s, g), (%wrote.end(f, y, v) : Ft.Cap(Sp.Pages.most(), _); c), Equal.trans(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), r, K.add.succ(n, i), sum), far, (%wrote.end(f, y, v) : Sp.Le(Nat.add(r, e), _); top), (%wrote.end(f, y, v) : Sp.Le(Nat.add(r, x), _); hi),
          Am.row.out(rest, ps, Nt.Flat.ws(f), 1n+Nat.add(i, e), Nat.add(n, 1n+Nat.add(i, e)), 1n+Nat.add(i, e), K.le.refl(1n+Nat.add(i, e)), K.le.refl(Nat.add(n, 1n+Nat.add(i, e))),
            (move.apart(i, x, n, e, r, le, ir, far), Unit{}), more), steps),
        +z => h => move.goes(s, q, e, x, i, r, v, f, fs, z, found, hf, c,
          L.lin([i, e, r, end], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (ir, (top, Unit{})), {==}),
          L.lin([i, x, r, end], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (ir, (hi, Unit{})), {==}),
          L.lin([i, x, r, end], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (ir, (hi, Unit{})), {==}), M.ne.lt(i, r, ir), has, h))

# The fields of a value
# ---------------------

# the word at a of the main memory of s
def State.at(s: Nt.State, +a: Nat) -> Maybe<&2, Nt.Wd>:
  match s:
    case Nt.State{m, _, pages, _, _}:
      Nt.Mem.load.if(Nt.Mem.has(a, pages), m, a)

def Cells(+s: Nt.State, w: List<&2, Nt.Wd>, +a: Nat) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      Sp.And(Sp.And({Nt.Nat.fits(a) == True{} : Bool}, {State.at(s, a) == Some{v} : Maybe<&2, Nt.Wd>}), Cells(s, rest, 1n+a))

# the word v has the fields w: a scalar has one, which it is
def Val(+s: Nt.State, +v: Nt.Wd, +w: List<&2, Nt.Wd>) -> Data:
  Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {w == [v] : List<&2, Nt.Wd>}),
    Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({v == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Sp.And(Sp.And(Sp.Le(2n, a), {Nt.Nat.fits(a) == True{} : Bool}), Cells(s, w, a))))))))

def load.if(b: Bool, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, h: {Nt.Mem.get(m, a) == Nt.Mem.get(n, a) : Nt.Wd}) -> {Nt.Mem.load.if(b, m, a) == Nt.Mem.load.if(b, n, a) : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, x => Some{x}, Nt.Mem.get(m, a), Nt.Mem.get(n, a), h)
    case False{}:
      {==}

# another memory of arrays changes no cell
def only.at(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +pages: Nat, +a: Nat, +lo: Sp.Le(2n, a), h: As.Only(m, n)) -> {Nt.Mem.load.if(Nt.Mem.has(a, pages), n, a) == Nt.Mem.load.if(Nt.Mem.has(a, pages), m, a) : Maybe<&2, Nt.Wd>}:
  match h:
    case Inl{e}:
      %Equal.sym(List<&2, Nt.Wd>, n, m, e) : {Nt.Mem.load.if(Nt.Mem.has(a, pages), _, a) == Nt.Mem.load.if(Nt.Mem.has(a, pages), m, a) : Maybe<&2, Nt.Wd>}
      {==}
    case Inr{Tuple{+f, e}}:
      %Equal.sym(List<&2, Nt.Wd>, n, Nt.Wds.set(m, Nt.Flat.at(), f), e) : {Nt.Mem.load.if(Nt.Mem.has(a, pages), _, a) == Nt.Mem.load.if(Nt.Mem.has(a, pages), m, a) : Maybe<&2, Nt.Wd>}
      load.if(Nt.Mem.has(a, pages), Nt.Wds.set(m, Nt.Flat.at(), f), m, a, M.get.other(m, Nt.Flat.at(), a, f, M.ne.lt(1n, a, lo)))

def at.moves(s: Nt.State, t: Nt.State, +a: Nat, +lo: Sp.Le(2n, a), h: As.Moves(s, t)) -> {State.at(t, a) == State.at(s, a) : Maybe<&2, Nt.Wd>}:
  match s t h:
    case Nt.State{+m, _, +pages, _, _} Nt.State{+n, _, +pages2, _, _} Tuple{o, Tuple{_, Tuple{e, _}}}:
      %Equal.sym(Nat, pages2, pages, e) : {Nt.Mem.load.if(Nt.Mem.has(a, _), n, a) == Nt.Mem.load.if(Nt.Mem.has(a, pages), m, a) : Maybe<&2, Nt.Wd>}
      only.at(m, n, pages, a, lo, o)

def cells.moves(+s: Nt.State, +t: Nt.State, w: List<&2, Nt.Wd>, +a: Nat, +lo: Sp.Le(2n, a), +mv: As.Moves(s, t), h: Cells(s, w, a)) -> Cells(t, w, a):
  match w h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{Tuple{f, e}, more}:
      ((f, Equal.trans(Maybe<&2, Nt.Wd>, State.at(t, a), State.at(s, a), Some{v}, at.moves(s, t, a, lo, mv), e)), cells.moves(s, t, rest, 1n+a, L.lin([a], L.C{2n}, L.P{L.C{1n}, L.V{0n}}, [L.F{L.C{2n}, L.V{0n}}], (lo, Unit{}), {==}), mv, more))

# LAW: the fields of a value stay when the memory of arrays changes
def val.moves(+s: Nt.State, +t: Nt.State, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +mv: As.Moves(s, t), h: Val(s, v, w)) -> Val(t, v, w):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{+u, Tuple{+d, Tuple{+a, Tuple{+ou, Tuple{e, Tuple{Tuple{+lo, f}, cs}}}}}}}:
      Inr{(u, (d, (a, (ou, (e, ((lo, f), cells.moves(s, t, w, a, lo, mv, cs)))))))}

# Rt.array.put
# ------------

def Set.run(+k: Nat, +v: Nt.Wd, +x: Nat, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.put()}, [v, Nt.Wd.adr{x}, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs)

def Set.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.put()}) == Some{Rt.Fun.array.put()} : Maybe<&2, Nt.Fun>}

# the field i of v, as Rt.array.put finds it
def Set.exp() -> Nt.Exp:
  Nt.Exp.if{Nt.Test.ptr{}, Rt.L(0n), Sl.Exp.any(), Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.L(2n)), 0n}, Rt.L(0n)}

def Field(+s: Nt.State, +v: Nt.Wd, +x: Nat, +i: Nat, +r: Nat, +y: Nt.Wd) -> Data:
  {Nt.State.exp(s, Set.exp(), [v, Nt.Wd.adr{x}, Nt.Wd.num{i}, Nt.Wd.num{r}]) == Some{y} : Maybe<&2, Nt.Wd>}

def set.end(s: Nt.State, +q: Nat, +v: Nt.Wd, +x: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +found: Set.found(fs)) -> {Set.run(1n+q, v, x, r, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.put(), q, [v, Nt.Wd.adr{x}, Nt.Wd.num{r}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(r, r), True{}, K.eq.refl(r)), (Nt.Wd.num{0n}, ({==}, {==})))})

def set.goes(s: Nt.State, +q: Nat, +v: Nt.Wd, +x: Nat, +i: Nat, +r: Nat, +y: Nt.Wd, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: Set.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +b: Ao.In(f, Nat.add(i, x)), +j: Sp.Le(1n+i, A.Flat.end(f)), +ne: {Nat.is_eq(i, r) == False{} : Bool}, +field: Field(s, v, x, i, r, y), h: {Set.run(q, v, x, 1n+i, r, Ao.With(s, Ao.Wrote(f, Nat.add(i, x), y)), fs) == u : Nt.Res}) ->
  {Set.run(1n+q, v, x, i, r, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +ax = {Ao.plus(x, i, Nat.add(i, x), {==}, Ft.below(Nat.add(i, x), end, c, K.le.trans(Nat.add(i, x), 1n+Nat.add(i, x), end, L.le.up(1n, Nat.add(i, x)), b))) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{i}) == Some{Nt.Wd.adr{Nat.add(i, x)}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.array.put(), q, [v, Nt.Wd.adr{x}, Nt.Wd.num{i}, Nt.Wd.num{r}], s1, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, r), False{}, ne), (y, (Ao.With(s1, Ao.Wrote(f, Nat.add(i, x), y)), (field, (Ao.store(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{i}), Nat.add(i, x), y, hf, ax, b),
            ([v, Nt.Wd.adr{x}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], (Ao.cons(Some{v}, v, Nt.Wds.cons(Some{Nt.Wd.adr{x}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]})), [Nt.Wd.adr{x}, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
                Ao.cons(Some{Nt.Wd.adr{x}}, Nt.Wd.adr{x}, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]}), [Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
                  Ao.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Nt.Wd.num{1n+i}, Some{[Nt.Wd.num{r}]}, [Nt.Wd.num{r}], Ao.add(i, 1n, 1n+i, {==}, Ft.below(1n+i, end, c, j)), {==}))), h)))))))})

# the field of a cell
def field.cell(s: Nt.State, +t: Nt.Cell, +d: Bool, +ou: Bool, +a: Nat, +x: Nat, +i: Nat, +r: Nat, +y: Nt.Wd, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fi: {Nt.Nat.fits(Nat.add(i, a)) == True{} : Bool}, h: {State.at(s, Nat.add(i, a)) == Some{y} : Maybe<&2, Nt.Wd>}) -> Field(s, Nt.Wd.ptr{t, d, a, ou}, x, i, r, y):
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, d, a, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{i}}), Some{Nt.Wd.adr{Nat.add(i, a)}},
        Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, d, a, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{i}}, Nt.Wd.adr{a}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, a)}}, O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa), {==}, Ao.plus(a, i, Nat.add(i, a), {==}, fi))) :
        {Nt.Exp.load.run(m, pages, _, 0n) == Some{y} : Maybe<&2, Nt.Wd>}
      h

def field.one(s: Nt.State, +v: Nt.Wd, +x: Nat, +i: Nat, +r: Nat, h: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Field(s, v, x, i, r, v):
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}), Some{False{}}, h) :
        {Nt.Exp.if.run(_, Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, v, Nt.Wd.none{}), Some{Nt.Wd.num{i}}), 0n), Some{v}) == Some{v} : Maybe<&2, Nt.Wd>}
      {==}

# the loop over a cell
def set.cell(k: Nat, w: List<&2, Nt.Wd>, +t: Nt.Cell, +d: Bool, +ou: Bool, +a: Nat, +x: Nat, +i: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +lo: Sp.Le(2n, a), +fa: {Nt.Nat.fits(a) == True{} : Bool}, +sum: {Nat.add(List.length(&2, Nt.Wd, w), i) == r : Nat}, +hi: Sp.Le(Nat.add(r, x), A.Flat.end(f)), +in: Cells(s, w, Nat.add(i, a)), +steps: Sp.Le(1n+List.length(&2, Nt.Wd, w), k)) ->
  Did(s, f, Au.Row.puts(w, Nat.add(i, x)), Set.run(k, Nt.Wd.ptr{t, d, a, ou}, x, i, r, s, fs)):
  match k w in:
    case 0n +w0 _:
      K.ff(Did(s, f, Au.Row.puts(w0, Nat.add(i, x)), Set.run(0n, Nt.Wd.ptr{t, d, a, ou}, x, i, r, s, fs)), steps)
    case 1n+(+q) Nil{} _:
      %sum : Did(s, f, Nil{}, Set.run(1n+q, Nt.Wd.ptr{t, d, a, ou}, x, i, _, s, fs))
      did.none(s, f, Set.run(1n+q, Nt.Wd.ptr{t, d, a, ou}, x, i, i, s, fs), hf, set.end(s, q, Nt.Wd.ptr{t, d, a, ou}, x, i, fs, found))
    case 1n+(+q) Con{+y, +rest} Tuple{Tuple{+fi, +has}, +more}:
      +n = List.length(&2, Nt.Wd, rest)
      +end = A.Flat.end(f)
      +z = Nat.add(i, x)
      +g = Ao.Wrote(f, z, y)
      +v = {Nt.Wd.ptr{t, d, a, ou} : Nt.Wd}
      +le = {L.le.eq(1n+Nat.add(n, i), r, sum) : Sp.Le(1n+Nat.add(n, i), r)}
      +ir = {L.lin([i, r, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (le, Unit{}), {==}) : Sp.Le(1n+i, r)}
      did.step(s, f, z, y, Au.Row.puts(rest, 1n+z), Set.run(q, v, x, 1n+i, r, Ao.With(s, g), fs), Set.run(1n+q, v, x, i, r, s, fs),
        set.cell(q, rest, t, d, ou, a, x, 1n+i, r, Ao.With(s, g), g, fs, found, Ao.flat.with(s, g), (%wrote.end(f, z, y) : Ft.Cap(Sp.Pages.most(), _); c), lo, fa, Equal.trans(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), r, K.add.succ(n, i), sum), (%wrote.end(f, z, y) : Sp.Le(Nat.add(r, x), _); hi),
          cells.moves(s, Ao.With(s, g), rest, 1n+Nat.add(i, a), L.lin([a, i], L.C{2n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [L.F{L.C{2n}, L.V{0n}}], (lo, Unit{}), {==}), As.moves.with(s, g), more), steps),
        +o => h => set.goes(s, q, v, x, i, r, y, f, fs, o, found, hf, c,
          L.lin([i, x, r, end], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (ir, (hi, Unit{})), {==}),
          L.lin([i, x, r, end], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (ir, (hi, Unit{})), {==}), M.ne.lt(i, r, ir), field.cell(s, t, d, ou, a, x, i, r, y, fa, fi, has), h))

# a scalar
def set.one(+q: Nat, +v: Nt.Wd, +x: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(1n+x, A.Flat.end(f)),
  h: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Did(s, f, Au.Row.puts([v], x), Set.run(2n+q, v, x, 0n, 1n, s, fs)):
  +g = Ao.Wrote(f, x, v)
  did.step(s, f, x, v, Nil{}, Set.run(1n+q, v, x, 1n, 1n, Ao.With(s, g), fs), Set.run(2n+q, v, x, 0n, 1n, s, fs), did.none(Ao.With(s, g), g, Set.run(1n+q, v, x, 1n, 1n, Ao.With(s, g), fs), Ao.flat.with(s, g), set.end(Ao.With(s, g), q, v, x, 1n, fs, found)),
    +o => e => set.goes(s, 1n+q, v, x, 0n, 1n, v, f, fs, o, found, hf, c, hi, L.lin([x, A.Flat.end(f)], L.C{1n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}), {==}, field.one(s, v, x, 0n, 1n, h), e))

def set.one.go(k: Nat, +v: Nt.Wd, +x: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(1n+x, A.Flat.end(f)), +steps: Sp.Le(2n, k),
  h: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Did(s, f, Au.Row.puts([v], x), Set.run(k, v, x, 0n, 1n, s, fs)):
  match k:
    case 0n:
      K.ff(Did(s, f, Au.Row.puts([v], x), Set.run(0n, v, x, 0n, 1n, s, fs)), steps)
    case 1n:
      K.ff(Did(s, f, Au.Row.puts([v], x), Set.run(1n, v, x, 0n, 1n, s, fs)), steps)
    case 2n+(+q):
      set.one(q, v, x, s, f, fs, found, hf, c, hi, h)

# LAW: the loop puts the fields of v at x
def set.run(k: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +x: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +hi: Sp.Le(Nat.add(r, x), A.Flat.end(f)), +steps: Sp.Le(1n+r, k), +h: Val(s, v, w)) -> Did(s, f, Au.Row.puts(w, x), Set.run(k, v, x, 0n, r, s, fs)):
  match h:
    case Inr{Tuple{+t, Tuple{+d, Tuple{+a, Tuple{+ou, Tuple{+e, Tuple{Tuple{+lo, +fa}, +cs}}}}}}}:
      %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, d, a, ou}, e) : Did(s, f, Au.Row.puts(w, x), Set.run(k, _, x, 0n, r, s, fs))
      +n = List.length(&2, Nt.Wd, w)
      set.cell(k, w, t, d, ou, a, x, 0n, r, s, f, fs, found, hf, c, lo, fa, Equal.trans(Nat, Nat.add(n, 0n), n, r, K.add.zero(n), len), hi, cs, (%Equal.sym(Nat, n, r, len) : Sp.Le(1n+_, k); steps))
    case Inl{Tuple{+np, +e}}:
      +l = {(%e : {List.length(&2, Nt.Wd, _) == r : Nat}; len) : {1n == r : Nat}}
      %Equal.sym(List<&2, Nt.Wd>, w, [v], e) : Did(s, f, Au.Row.puts(_, x), Set.run(k, v, x, 0n, r, s, fs))
      %l : Did(s, f, Au.Row.puts([v], x), Set.run(k, v, x, 0n, _, s, fs))
      set.one.go(k, v, x, s, f, fs, found, hf, c, (%Equal.sym(Nat, 1n, r, l) : Sp.Le(Nat.add(_, x), A.Flat.end(f)); hi), (%Equal.sym(Nat, 1n, r, l) : Sp.Le(1n+_, k); steps), np)
