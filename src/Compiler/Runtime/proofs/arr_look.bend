# arrays: an element of a version
# ===============================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao

# Rt.array.old
# ------------

# the element as the version a had it, which the version t replaced
def Old.run(+k: Nat, +a: Nat, +t: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.old()}, [Nt.Wd.adr{a}, Nt.Wd.num{t}], s, fs)

# the fields v of an element are at z, from lo to lim
def Row.at(+lo: Nat, +lim: Nat, +r: Nat, +v: List<&2, Nt.Wd>, +f: Nt.Wd, +z: Nat) -> Data:
  Sp.And(A.Row.in(v, Nt.Flat.ws(f), z), Sp.And(Sp.Le(lo, z), Sp.Le(Nat.add(r, z), lim)))

# the run gives the address of the fields v
def Gives(+lo: Nat, +lim: Nat, +r: Nat, +v: List<&2, Nt.Wd>, +f: Nt.Wd, +s: Nt.State, +u: Nt.Res) -> Data:
  Hp.Ex(Nat, z => Sp.And(Row.at(lo, lim, r, v, f, z), {u == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}))

# the element w has the mark m, and is v in the version a
def Seen(+lo: Nat, +lim: Nat, +r: Nat, +k: Nat, +a: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +v: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.Alt(Sp.And(Sp.Le(1n+a, m), Gives(lo, lim, r, v, Nt.State.flat(s), s, Old.run(k, a, m, s, fs))), Sp.And(Sp.Le(m, a), {w == v : List<&2, Nt.Wd>}))

# a number below the end of the memory
def fit(+f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +x: Nat, +h: Ao.In(f, x)) -> {Nt.Nat.fits(x) == True{} : Bool}:
  Ft.below(x, A.Flat.end(f), c, L.lin([x, A.Flat.end(f)], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}))

def Old.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.old()}) == Some{Rt.Fun.array.old()} : Maybe<&2, Nt.Fun>}

# the test whether the version a is before the mark m, which the local i has
def before(+a: Nat, +m: Nat, +b: Bool, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +inm: Sp.Le(m, A.Flat.end(f)), h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{a}, Nt.Wd.adr{m}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{m})) == Some{b} : Maybe<&2, Bool>}:
  Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{m}), Nt.Wd.adr{a}, Nt.Wd.adr{m}, Some{b}, {==}, Ao.plus(0n, m, m, K.add.zero(m), Ft.below(m, A.Flat.end(f), c, inm)), h)

def old.step(+lo: Nat, +lim: Nat, +r: Nat, +q: Nat, +a: Nat, +t: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +v: List<&2, Nt.Wd>, s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +up: Sp.Le(lim, A.Flat.end(Nt.State.flat(s))),
  +one: A.Is(Nt.Flat.ws(Nt.State.flat(s)), 1n+t, Nt.Wd.num{m}), +two: A.Row.in(w, Nt.Flat.ws(Nt.State.flat(s)), 2n+t), +from: Sp.Le(lo, 2n+t), +far: Sp.Le(Nat.add(r, 2n+t), lim), +low: Sp.Le(m, t), seen: Seen(lo, lim, r, q, a, m, w, v, s, fs)) ->
  Gives(lo, lim, r, v, Nt.State.flat(s), s, Old.run(1n+q, a, t, s, fs)):
  match s seen:
    case Nt.State{+mm, +gs, +pages, +max, +oks} Inl{Tuple{lt, Tuple{+z, Tuple{at, run}}}}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      +end = A.Flat.end(f)
      +room = {K.le.trans(Nat.add(r, 2n+t), lim, end, far, up) : Sp.Le(Nat.add(r, 2n+t), end)}
      +in1 = {L.lin([t, end, r], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}}], (room, Unit{}), {==}) : Ao.In(f, 1n+t)}
      +inm = {L.lin([m, end, t, r], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{3n}, L.P{L.C{2n}, L.V{2n}}}, L.V{1n}}, L.F{L.V{0n}, L.V{2n}}], (room, (low, Unit{})), {==}) : Sp.Le(m, end)}
      (z, (at, D.fun.run(Rt.Fun.array.old(), q, [Nt.Wd.adr{a}, Nt.Wd.num{t}], s1, fs, Nt.Res.ret{Nt.Wd.adr{z}, s1}, found, {==},
        (Nt.Wd.num{m}, (Ao.fetch(s1, f, Nt.State.exp(s1, Rt.Adr(1n, Rt.L(1n)), [Nt.Wd.adr{a}, Nt.Wd.num{t}]), 1n+t, Nt.Wd.num{m}, {==}, Ao.plus(1n, t, 1n+t, L.ring([t], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), fit(f, c, 1n+t, in1)), in1, one),
          Inl{(before(a, m, True{}, f, c, inm, O.lt.yes(a, m, lt)), ([Nt.Wd.adr{a}, Nt.Wd.num{m}], ({==}, run)))})))))
    case Nt.State{+mm, +gs, +pages, +max, +oks} Inr{Tuple{le, e}}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +f = Nt.State.flat(s1)
      +end = A.Flat.end(f)
      +room = {K.le.trans(Nat.add(r, 2n+t), lim, end, far, up) : Sp.Le(Nat.add(r, 2n+t), end)}
      +in1 = {L.lin([t, end, r], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}}], (room, Unit{}), {==}) : Ao.In(f, 1n+t)}
      +inm = {L.lin([m, end, t, r], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{3n}, L.P{L.C{2n}, L.V{2n}}}, L.V{1n}}, L.F{L.V{0n}, L.V{2n}}], (room, (low, Unit{})), {==}) : Sp.Le(m, end)}
      (2n+t, (((%e : A.Row.in(_, Nt.Flat.ws(f), 2n+t); two), (from, far)), D.fun.run(Rt.Fun.array.old(), q, [Nt.Wd.adr{a}, Nt.Wd.num{t}], s1, fs, Nt.Res.ret{Nt.Wd.adr{2n+t}, s1}, found, {==},
        (Nt.Wd.num{m}, (Ao.fetch(s1, f, Nt.State.exp(s1, Rt.Adr(1n, Rt.L(1n)), [Nt.Wd.adr{a}, Nt.Wd.num{t}]), 1n+t, Nt.Wd.num{m}, {==}, Ao.plus(1n, t, 1n+t, L.ring([t], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), fit(f, c, 1n+t, in1)), in1, one),
          Inr{(before(a, m, False{}, f, c, inm, O.lt.no(a, m, le)), (Nt.Wd.adr{2n+t}, (Ao.plus(2n, t, 2n+t, L.ring([t], L.P{L.V{0n}, L.C{2n}}, L.P{L.C{2n}, L.V{0n}}, {==}, {==}),
            Ft.below(2n+t, end, c, L.lin([t, end, r], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}}], (room, Unit{}), {==}))), {==})))})))))

# Marks
# -----

def marked.get(es: List<&2, A.El>, +p: Nat, j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, h: A.Els.marked(es, p), get: {A.Els.get(es, j) == Some{A.El{w, m}} : Maybe<&2, A.El>}) -> {m == p : Nat}:
  match es j h:
    case Nil{} _ _:
      K.none.some(A.El, {m == p : Nat}, A.El{w, m}, get)
    case Con{A.El{+v, +q}, _} 0n Tuple{e, _}:
      %Ae.mark.inj(v, q, w, m, get) : {_ == p : Nat}
      e
    case Con{A.El{_, _}, rest} 1n+i Tuple{_, r}:
      marked.get(rest, p, i, w, m, r, get)

def mark.go(+r: Nat, +u: Nat, +mu: Nat, +wu: List<&2, Nt.Wd>, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, +get: {A.Els.get(es, j) == Some{A.El{w, m}} : Maybe<&2, A.El>},
  head: Hp.Ex(List<&2, Nt.Wd>, x => {A.Els.get(es, u) == Some{A.El{x, 2n+Nat.add(r, A.Olds.top(r, rest, p))}} : Maybe<&2, A.El>}), k: Ae.Known(Nat.is_eq(u, j)),
  ih: {A.Els.get(A.Els.set(es, u, A.El{wu, mu}), j) == Some{A.El{w, m}} : Maybe<&2, A.El>} -> Sp.Le(m, A.Olds.top(r, rest, p))) -> Sp.Le(m, 2n+Nat.add(r, A.Olds.top(r, rest, p))):
  match head k:
    case Tuple{+x, g} Inl{e}:
      +t = {2n+Nat.add(r, A.Olds.top(r, rest, p)) : Nat}
      L.le.eq(m, t, Ae.mark.inj(w, m, x, t, Equal.trans(Maybe<&2, A.El>, Some{A.El{w, m}}, A.Els.get(es, j), Some{A.El{x, t}}, Equal.sym(Maybe<&2, A.El>, A.Els.get(es, j), Some{A.El{w, m}}, get),
        (%K.eq.nat(u, j, e) : {A.Els.get(es, _) == Some{A.El{x, t}} : Maybe<&2, A.El>}; g))))
    case _ Inr{e}:
      +t = A.Olds.top(r, rest, p)
      L.lin([m, t, r], L.V{0n}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (ih(Equal.trans(Maybe<&2, A.El>, A.Els.get(A.Els.set(es, u, A.El{wu, mu}), j), A.Els.get(es, j), Some{A.El{w, m}}, Ae.get.other(es, u, j, A.El{wu, mu}, e), get)), Unit{}), {==})

# no mark is past the newest version
def mark.le(+r: Nat, us: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, h: A.Marks(r, us, es, p), +get: {A.Els.get(es, j) == Some{A.El{w, m}} : Maybe<&2, A.El>}) -> Sp.Le(m, A.Olds.top(r, us, p)):
  match us h:
    case Nil{} h0:
      L.le.eq(m, p, marked.get(es, p, j, w, m, h0, get))
    case Con{A.Old{+u, +mu, +wu}, +rest} Tuple{head, more}:
      mark.go(r, u, mu, wu, rest, es, p, j, w, m, get, head, Ae.known(Nat.is_eq(u, j)), g => mark.le(r, rest, A.Els.set(es, u, A.El{wu, mu}), p, j, w, m, more, g))

# The element
# -----------

def Found(+lo: Nat, +lim: Nat, +r: Nat, +ea: List<&2, A.El>, +j: Nat, +k: Nat, +a: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, v => Hp.Ex(Nat, q => Sp.And({A.Els.get(ea, j) == Some{A.El{v, q}} : Maybe<&2, A.El>}, Seen(lo, lim, r, k, a, m, w, v, s, fs))))

def Same(+es: List<&2, A.El>, +j: Nat, +x: A.El) -> Data:
  {A.Els.get(es, j) == Some{x} : Maybe<&2, A.El>}

# what is known of the memory of the version t and of the state
def Step(+lo: Nat, +lim: Nat, +r: Nat, +t: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +s: Nt.State) -> Data:
  +f = Nt.State.flat(s)
  Sp.And(A.Is(Nt.Flat.ws(f), 1n+t, Nt.Wd.num{m}), Sp.And(Row.at(lo, lim, r, w, f, 2n+t), Sp.Le(m, t)))

# the version t replaced the element
def look.step(+lo: Nat, +lim: Nat, +r: Nat, +q: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +t: Nat, +w: List<&2, Nt.Wd>, +mu: Nat, +wu: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +up: Sp.Le(lim, A.Flat.end(Nt.State.flat(s))),
  +lt: Sp.Le(1n+a, t), step: Step(lo, lim, r, t, mu, wu, s), h: Found(lo, lim, r, ea, j, q, a, mu, wu, s, fs)) -> Found(lo, lim, r, ea, j, 1n+q, a, t, w, s, fs):
  (one, ((two, (from, room)), low)) = step
  (+v, (+mv, (g, seen))) = h
  (v, (mv, (g, Inl{(lt, old.step(lo, lim, r, q, a, t, mu, wu, v, s, fs, found, c, up, one, two, from, room, low, seen))})))

def look.old(+lo: Nat, +lim: Nat, +r: Nat, k: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +t: Nat, +w: List<&2, Nt.Wd>, +mu: Nat, +wu: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +up: Sp.Le(lim, A.Flat.end(Nt.State.flat(s))),
  +lt: Sp.Le(1n+a, t), step: Step(lo, lim, r, t, mu, wu, s), +n: Nat, +few: Sp.Le(2n+n, k), ih: @+q: Nat -> Sp.Le(1n+n, q) -> Found(lo, lim, r, ea, j, q, a, mu, wu, s, fs)) -> Found(lo, lim, r, ea, j, k, a, t, w, s, fs):
  match k:
    case 0n:
      K.ff(Found(lo, lim, r, ea, j, 0n, a, t, w, s, fs), few)
    case 1n+(+q):
      look.step(lo, lim, r, q, a, ea, j, t, w, mu, wu, s, fs, found, c, up, lt, step, ih(q, few))

def Head(+u: Nat, +es: List<&2, A.El>, +t: Nat) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, x => Same(es, u, A.El{x, t}))

# the newest version t = 3 + top replaced the element u, not j or j
def look.known(+lo: Nat, +lim: Nat, +r: Nat, +u: Nat, +mu: Nat, +wu: List<&2, Nt.Wd>, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Old.found(fs),
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +up: Sp.Le(lim, A.Flat.end(Nt.State.flat(s))), +get: Same(es, j, A.El{w, m}), +few: Sp.Le(2n+A.Olds.len(rest), k), +le: Sp.Le(a, A.Olds.top(r, rest, p)), step: Step(lo, lim, r, 2n+Nat.add(r, A.Olds.top(r, rest, p)), mu, wu, s),
  head: Head(u, es, 2n+Nat.add(r, A.Olds.top(r, rest, p))), b: Ae.Known(Nat.is_eq(u, j)), ih: @+q: Nat -> @+v: List<&2, Nt.Wd> -> @+n: Nat -> Same(A.Els.set(es, u, A.El{wu, mu}), j, A.El{v, n}) -> Sp.Le(1n+A.Olds.len(rest), q) -> Found(lo, lim, r, ea, j, q, a, n, v, s, fs)) ->
  Found(lo, lim, r, ea, j, k, a, m, w, s, fs):
  match head b:
    case Tuple{+x, g} Inl{+e}:
      +t = {2n+Nat.add(r, A.Olds.top(r, rest, p)) : Nat}
      +g2 = {(%K.eq.nat(u, j, e) : Same(es, _, A.El{x, t}); g) : Same(es, j, A.El{x, t})}
      +same = {Equal.trans(Maybe<&2, A.El>, Some{A.El{x, t}}, A.Els.get(es, j), Some{A.El{w, m}}, Equal.sym(Maybe<&2, A.El>, A.Els.get(es, j), Some{A.El{x, t}}, g2), get) : {Some{A.El{x, t}} == Some{A.El{w, m}} : Maybe<&2, A.El>}}
      +new = {(%Equal.sym(Nat, u, j, K.eq.nat(u, j, e)) : Same(A.Els.set(es, _, A.El{wu, mu}), j, A.El{wu, mu}); Ae.get.same(es, j, A.El{wu, mu}, A.El{w, m}, get)) : Same(A.Els.set(es, u, A.El{wu, mu}), j, A.El{wu, mu})}
      %Ae.mark.inj(x, t, w, m, same) : Found(lo, lim, r, ea, j, k, a, _, w, s, fs)
      look.old(lo, lim, r, k, a, ea, j, t, w, mu, wu, s, fs, found, c, up, L.lin([a, A.Olds.top(r, rest, p), r], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==}), step, A.Olds.len(rest), few, +q => h => ih(q, wu, mu, new, h))
    case _ Inr{e}:
      ih(k, w, m, Equal.trans(Maybe<&2, A.El>, A.Els.get(A.Els.set(es, u, A.El{wu, mu}), j), A.Els.get(es, j), Some{A.El{w, m}}, Ae.get.other(es, u, j, A.El{wu, mu}, e), get), L.lin([A.Olds.len(rest), k], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (few, Unit{}), {==}))

# the version a is the newest one, or an older one
def look.next(+lo: Nat, +lim: Nat, +r: Nat, +u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +get: Same(es, j, A.El{w, m}),
  +low: Sp.Le(m, 2n+Nat.add(r, A.Olds.top(r, rest, p))), n: Ae.Vers.next(r, u, rest, es, p, a, ea), go: {A.Vers.at(r, rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>} -> Found(lo, lim, r, ea, j, k, a, m, w, s, fs)) -> Found(lo, lim, r, ea, j, k, a, m, w, s, fs):
  match n:
    case Inl{Tuple{e, same}}:
      (w, (m, ((%same : Same(_, j, A.El{w, m}); get), Inr{((%e : Sp.Le(m, _); low), {==})})))
    case Inr{h}:
      go(h)

def mark.set(+r: Nat, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +u: Nat, +mu: Nat, +wu: List<&2, Nt.Wd>, +p: Nat, +t: Nat, head: Head(u, es, t), more: A.Marks(r, rest, A.Els.set(es, u, A.El{wu, mu}), p)) -> Sp.Le(mu, A.Olds.top(r, rest, p)):
  (+x, g) = head
  mark.le(r, rest, A.Els.set(es, u, A.El{wu, mu}), p, u, wu, mu, more, Ae.get.same(es, u, A.El{wu, mu}, A.El{x, t}, g))

def look.first(+lo: Nat, +lim: Nat, +r: Nat, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, get: Same(es, j, A.El{w, m}), low: Sp.Le(m, p),
  h: Sp.And({p == a : Nat}, {es == ea : List<&2, A.El>})) -> Found(lo, lim, r, ea, j, k, a, m, w, s, fs):
  (e, same) = h
  (w, (m, ((%same : Same(_, j, A.El{w, m}); get), Inr{((%e : Sp.Le(m, _); low), {==})})))

def look(+lo: Nat, +lim: Nat, +sh: A.Sh, us: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +b: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +w: List<&2, Nt.Wd>, +m: Nat, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Old.found(fs),
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +up: Sp.Le(lim, A.Flat.end(Nt.State.flat(s))), +from: Sp.Le(lo, p), +hi: Sp.Le(2n+Nat.add(A.Sh.r(sh), A.Olds.top(A.Sh.r(sh), us, p)), lim), +few: Sp.Le(1n+A.Olds.len(us), k), +marks: A.Marks(A.Sh.r(sh), us, es, p), in: A.Olds.in(sh, us, Nt.Flat.ws(Nt.State.flat(s)), b, p), +at: {A.Vers.at(A.Sh.r(sh), us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>},
  +get: Same(es, j, A.El{w, m})) -> Found(lo, lim, A.Sh.r(sh), ea, j, k, a, m, w, s, fs):
  match us marks in:
    case Nil{} mk _:
      look.first(lo, lim, A.Sh.r(sh), es, p, a, ea, j, w, m, k, s, fs, get, L.le.eq(m, p, marked.get(es, p, j, w, m, mk, get)), Ae.vers.first(A.Sh.r(sh), p, a, es, ea, at, Ae.known(Nat.is_eq(p, a))))
    case Con{A.Old{+u, +mu, +wu}, +rest} Tuple{+head, +more} Tuple{_, Tuple{one, Tuple{two, older}}}:
      +r = A.Sh.r(sh)
      +es2 = A.Els.set(es, u, A.El{wu, mu})
      +t = A.Olds.top(r, rest, p)
      +hi2 = {L.lin([t, lim, r], L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}}}, L.V{1n}}], (hi, Unit{}), {==}) : Sp.Le(2n+Nat.add(r, t), lim)}
      look.next(lo, lim, r, A.Old{u, mu, wu}, rest, es, p, a, ea, j, w, m, k, s, fs, get, mark.le(r, Con{A.Old{u, mu, wu}, rest}, es, p, j, w, m, (head, more), get),
        Ae.vers.next(r, A.Old{u, mu, wu}, rest, es, p, a, ea, at, Ae.known(Nat.is_eq(2n+Nat.add(r, t), a))),
        +h => look.known(lo, lim, r, u, mu, wu, rest, es, p, a, ea, j, w, m, k, s, fs, found, c, up, get, few, L.snd(Sp.Le(p, a), Sp.Le(a, t), Ae.vers.le(r, rest, es2, p, a, ea, h)),
          (one, ((two, (K.le.trans(lo, p, 4n+Nat.add(r, t), from, K.le.trans(p, t, 4n+Nat.add(r, t), Ae.top.low(r, rest, p), L.lin([t, r], L.V{0n}, L.P{L.C{4n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}))), L.lin([t, r, lim], L.P{L.V{1n}, L.P{L.C{4n}, L.P{L.V{1n}, L.V{0n}}}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}}}, L.V{2n}}], (hi, Unit{}), {==}))), L.lin([mu, t, r], L.V{0n}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (mark.set(r, rest, es, u, mu, wu, p, 2n+Nat.add(r, t), head, more), Unit{}), {==}))), head, Ae.known(Nat.is_eq(u, j)),
          +q => +v => +n => g => fw => look(lo, lim, sh, rest, es2, p, b, a, ea, j, v, n, q, s, fs, found, c, up, from, hi2, fw, more, older, h, g)))
