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

# the element w has the mark m, and is v in the version a
def Seen(+k: Nat, +a: Nat, +m: Nat, +w: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.Alt(Sp.And(Sp.Le(1n+a, m), {Old.run(k, a, m, s, fs) == Nt.Res.ret{v, s} : Nt.Res}), Sp.And(Sp.Le(m, a), {w == v : Nt.Wd}))

# a number below the end of the memory
def fit(+f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +x: Nat, +h: Ao.In(f, x)) -> {Nt.Nat.fits(x) == True{} : Bool}:
  Ft.below(x, A.Flat.end(f), c, L.lin([x, A.Flat.end(f)], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}))

def Old.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.old()}) == Some{Rt.Fun.array.old()} : Maybe<&2, Nt.Fun>}

# after the mark is read
def old.goes(+q: Nat, +a: Nat, +t: Nat, +m: Nat, +w: Nt.Wd, +v: Nt.Wd, +mm: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Nt.Wd, +fs: List<&2, Nt.Fun>,
  +hf: {Nt.State.flat(Nt.State{mm, gs, pages, max, oks}) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +two: A.Is(Nt.Flat.ws(f), 2n+t, w), +room: Ao.In(f, 2n+t), +inm: Ao.In(f, m),
  seen: Seen(q, a, m, w, v, Nt.State{mm, gs, pages, max, oks}, fs)) ->
  D.Does(Rt.Lt(Rt.L(0n), Rt.Adr(0n, Rt.L(2n)), Rt.Go(Rt.Rt.array.old(), [Rt.L(0n), Rt.L(2n)]), Rt.Get(Rt.Adr(2n, Rt.L(1n)), Nt.Ins.ret{Rt.L(3n)})), q, [Nt.Wd.adr{a}, Nt.Wd.num{t}, Nt.Wd.num{m}],
    Nt.State{mm, gs, pages, max, oks}, fs, Nt.Res.ret{v, Nt.State{mm, gs, pages, max, oks}}):
  match seen:
    case Inl{Tuple{lt, r}}:
      Inl{(Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{m}), Nt.Wd.adr{a}, Nt.Wd.adr{m}, Some{True{}}, {==}, Ao.plus(0n, m, m, K.add.zero(m), fit(f, c, m, inm)), O.lt.yes(a, m, lt)),
        ([Nt.Wd.adr{a}, Nt.Wd.num{m}], ({==}, r)))}
    case Inr{Tuple{le, e}}:
      Inr{(Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{m}), Nt.Wd.adr{a}, Nt.Wd.adr{m}, Some{False{}}, {==}, Ao.plus(0n, m, m, K.add.zero(m), fit(f, c, m, inm)), O.lt.no(a, m, le)),
        (v, (Ao.fetch(Nt.State{mm, gs, pages, max, oks}, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{t}), 2n+t, v, hf, Ao.plus(2n, t, 2n+t, L.ring([t], L.P{L.V{0n}, L.C{2n}}, L.P{L.C{2n}, L.V{0n}}, {==}, {==}), fit(f, c, 2n+t, room)), room,
            (%e : A.Is(Nt.Flat.ws(f), 2n+t, _); two)),
          (v, ({==}, {==})))))}

def old.step(+q: Nat, +a: Nat, +t: Nat, +m: Nat, +w: Nt.Wd, +v: Nt.Wd, s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +one: A.Is(Nt.Flat.ws(f), 1n+t, Nt.Wd.num{m}), +two: A.Is(Nt.Flat.ws(f), 2n+t, w), +room: Ao.In(f, 2n+t), +low: Sp.Le(m, t), seen: Seen(q, a, m, w, v, s, fs)) -> {Old.run(1n+q, a, t, s, fs) == Nt.Res.ret{v, s} : Nt.Res}:
  match s seen:
    case Nt.State{+mm, +gs, +pages, +max, +oks} +n:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +in1 = {L.lin([t, A.Flat.end(f)], L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}}], (room, Unit{}), {==}) : Ao.In(f, 1n+t)}
      +inm = {L.lin([m, A.Flat.end(f), t], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.C{2n}, L.V{2n}}}, L.V{1n}}, L.F{L.V{0n}, L.V{2n}}], (room, (low, Unit{})), {==}) : Ao.In(f, m)}
      D.fun.run(Rt.Fun.array.old(), q, [Nt.Wd.adr{a}, Nt.Wd.num{t}], s1, fs, Nt.Res.ret{v, s1}, found, {==},
        (Nt.Wd.num{m}, (Ao.fetch(s1, f, Nt.State.exp(s1, Rt.Adr(1n, Rt.L(1n)), [Nt.Wd.adr{a}, Nt.Wd.num{t}]), 1n+t, Nt.Wd.num{m}, hf, Ao.plus(1n, t, 1n+t, L.ring([t], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), fit(f, c, 1n+t, in1)), in1, one),
          old.goes(q, a, t, m, w, v, mm, gs, pages, max, oks, f, fs, hf, c, two, room, inm, n))))

# Marks
# -----

def marked.get(es: List<&2, A.El>, +p: Nat, j: Nat, +w: Nt.Wd, +m: Nat, h: A.Els.marked(es, p), get: {A.Els.get(es, j) == Some{A.El{w, m}} : Maybe<&2, A.El>}) -> {m == p : Nat}:
  match es j h:
    case Nil{} _ _:
      K.none.some(A.El, {m == p : Nat}, A.El{w, m}, get)
    case Con{A.El{+v, +q}, _} 0n Tuple{e, _}:
      %Ae.mark.inj(v, q, w, m, get) : {_ == p : Nat}
      e
    case Con{A.El{_, _}, rest} 1n+i Tuple{_, r}:
      marked.get(rest, p, i, w, m, r, get)

def mark.go(+u: Nat, +mu: Nat, +wu: Nt.Wd, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +j: Nat, +w: Nt.Wd, +m: Nat, +get: {A.Els.get(es, j) == Some{A.El{w, m}} : Maybe<&2, A.El>},
  head: Hp.Ex(Nt.Wd, x => {A.Els.get(es, u) == Some{A.El{x, 3n+A.Olds.top(rest, p)}} : Maybe<&2, A.El>}), k: Ae.Known(Nat.is_eq(u, j)),
  ih: {A.Els.get(A.Els.set(es, u, A.El{wu, mu}), j) == Some{A.El{w, m}} : Maybe<&2, A.El>} -> Sp.Le(m, A.Olds.top(rest, p))) -> Sp.Le(m, 3n+A.Olds.top(rest, p)):
  match head k:
    case Tuple{+x, g} Inl{e}:
      +t = {3n+A.Olds.top(rest, p) : Nat}
      L.le.eq(m, t, Ae.mark.inj(w, m, x, t, Equal.trans(Maybe<&2, A.El>, Some{A.El{w, m}}, A.Els.get(es, j), Some{A.El{x, t}}, Equal.sym(Maybe<&2, A.El>, A.Els.get(es, j), Some{A.El{w, m}}, get),
        (%K.eq.nat(u, j, e) : {A.Els.get(es, _) == Some{A.El{x, t}} : Maybe<&2, A.El>}; g))))
    case _ Inr{e}:
      +t = A.Olds.top(rest, p)
      L.lin([m, t], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (ih(Equal.trans(Maybe<&2, A.El>, A.Els.get(A.Els.set(es, u, A.El{wu, mu}), j), A.Els.get(es, j), Some{A.El{w, m}}, Ae.get.other(es, u, j, A.El{wu, mu}, e), get)), Unit{}), {==})

# no mark is past the newest version
def mark.le(us: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +j: Nat, +w: Nt.Wd, +m: Nat, h: A.Marks(us, es, p), +get: {A.Els.get(es, j) == Some{A.El{w, m}} : Maybe<&2, A.El>}) -> Sp.Le(m, A.Olds.top(us, p)):
  match us h:
    case Nil{} h0:
      L.le.eq(m, p, marked.get(es, p, j, w, m, h0, get))
    case Con{A.Old{+u, +mu, +wu}, +rest} Tuple{head, more}:
      mark.go(u, mu, wu, rest, es, p, j, w, m, get, head, Ae.known(Nat.is_eq(u, j)), g => mark.le(rest, A.Els.set(es, u, A.El{wu, mu}), p, j, w, m, more, g))

# The element
# -----------

def Found(+ea: List<&2, A.El>, +j: Nat, +k: Nat, +a: Nat, +m: Nat, +w: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Wd, v => Hp.Ex(Nat, q => Sp.And({A.Els.get(ea, j) == Some{A.El{v, q}} : Maybe<&2, A.El>}, Seen(k, a, m, w, v, s, fs))))

def Same(+es: List<&2, A.El>, +j: Nat, +x: A.El) -> Data:
  {A.Els.get(es, j) == Some{x} : Maybe<&2, A.El>}

# what is known of the memory of the version t and of the state
def Step(+t: Nat, +m: Nat, +w: Nt.Wd, +s: Nt.State, +f: Nt.Wd) -> Data:
  Sp.And({Nt.State.flat(s) == f : Nt.Wd}, Sp.And(A.Is(Nt.Flat.ws(f), 1n+t, Nt.Wd.num{m}), Sp.And(A.Is(Nt.Flat.ws(f), 2n+t, w), Sp.And(Ao.In(f, 2n+t), Sp.Le(m, t)))))

# the version t replaced the element
def look.step(+q: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +t: Nat, +w: Nt.Wd, +mu: Nat, +wu: Nt.Wd, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +lt: Sp.Le(1n+a, t), step: Step(t, mu, wu, s, f), h: Found(ea, j, q, a, mu, wu, s, fs)) -> Found(ea, j, 1n+q, a, t, w, s, fs):
  (+hf, (one, (two, (room, low)))) = step
  (+v, (+mv, (g, seen))) = h
  (v, (mv, (g, Inl{(lt, old.step(q, a, t, mu, wu, v, s, f, fs, found, hf, c, one, two, room, low, seen))})))

def look.old(k: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +t: Nat, +w: Nt.Wd, +mu: Nat, +wu: Nt.Wd, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +lt: Sp.Le(1n+a, t), step: Step(t, mu, wu, s, f), +n: Nat, +few: Sp.Le(2n+n, k), ih: @+q: Nat -> Sp.Le(1n+n, q) -> Found(ea, j, q, a, mu, wu, s, fs)) -> Found(ea, j, k, a, t, w, s, fs):
  match k:
    case 0n:
      K.ff(Found(ea, j, 0n, a, t, w, s, fs), few)
    case 1n+(+q):
      look.step(q, a, ea, j, t, w, mu, wu, s, f, fs, found, c, lt, step, ih(q, few))

def Head(+u: Nat, +es: List<&2, A.El>, +t: Nat) -> Data:
  Hp.Ex(Nt.Wd, x => Same(es, u, A.El{x, t}))

# the newest version t = 3 + top replaced the element u, not j or j
def look.known(+u: Nat, +mu: Nat, +wu: Nt.Wd, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +w: Nt.Wd, +m: Nat, +k: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Old.found(fs),
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +get: Same(es, j, A.El{w, m}), +few: Sp.Le(2n+A.Olds.len(rest), k), +le: Sp.Le(a, A.Olds.top(rest, p)), step: Step(3n+A.Olds.top(rest, p), mu, wu, s, f),
  head: Head(u, es, 3n+A.Olds.top(rest, p)), b: Ae.Known(Nat.is_eq(u, j)), ih: @+q: Nat -> @+v: Nt.Wd -> @+n: Nat -> Same(A.Els.set(es, u, A.El{wu, mu}), j, A.El{v, n}) -> Sp.Le(1n+A.Olds.len(rest), q) -> Found(ea, j, q, a, n, v, s, fs)) ->
  Found(ea, j, k, a, m, w, s, fs):
  match head b:
    case Tuple{+x, g} Inl{+e}:
      +t = {3n+A.Olds.top(rest, p) : Nat}
      +g2 = {(%K.eq.nat(u, j, e) : Same(es, _, A.El{x, t}); g) : Same(es, j, A.El{x, t})}
      +same = {Equal.trans(Maybe<&2, A.El>, Some{A.El{x, t}}, A.Els.get(es, j), Some{A.El{w, m}}, Equal.sym(Maybe<&2, A.El>, A.Els.get(es, j), Some{A.El{x, t}}, g2), get) : {Some{A.El{x, t}} == Some{A.El{w, m}} : Maybe<&2, A.El>}}
      +new = {(%Equal.sym(Nat, u, j, K.eq.nat(u, j, e)) : Same(A.Els.set(es, _, A.El{wu, mu}), j, A.El{wu, mu}); Ae.get.same(es, j, A.El{wu, mu}, A.El{w, m}, get)) : Same(A.Els.set(es, u, A.El{wu, mu}), j, A.El{wu, mu})}
      %Ae.mark.inj(x, t, w, m, same) : Found(ea, j, k, a, _, w, s, fs)
      look.old(k, a, ea, j, t, w, mu, wu, s, f, fs, found, c, L.lin([a, A.Olds.top(rest, p)], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==}), step, A.Olds.len(rest), few, +q => h => ih(q, wu, mu, new, h))
    case _ Inr{e}:
      ih(k, w, m, Equal.trans(Maybe<&2, A.El>, A.Els.get(A.Els.set(es, u, A.El{wu, mu}), j), A.Els.get(es, j), Some{A.El{w, m}}, Ae.get.other(es, u, j, A.El{wu, mu}, e), get), L.lin([A.Olds.len(rest), k], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (few, Unit{}), {==}))

# the version a is the newest one, or an older one
def look.next(+u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +w: Nt.Wd, +m: Nat, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +get: Same(es, j, A.El{w, m}),
  +low: Sp.Le(m, 3n+A.Olds.top(rest, p)), n: Ae.Vers.next(u, rest, es, p, a, ea), go: {A.Vers.at(rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>} -> Found(ea, j, k, a, m, w, s, fs)) -> Found(ea, j, k, a, m, w, s, fs):
  match n:
    case Inl{Tuple{e, same}}:
      (w, (m, ((%same : Same(_, j, A.El{w, m}); get), Inr{((%e : Sp.Le(m, _); low), {==})})))
    case Inr{h}:
      go(h)

def mark.set(+rest: List<&2, A.Old>, +es: List<&2, A.El>, +u: Nat, +mu: Nat, +wu: Nt.Wd, +p: Nat, +t: Nat, head: Head(u, es, t), more: A.Marks(rest, A.Els.set(es, u, A.El{wu, mu}), p)) -> Sp.Le(mu, A.Olds.top(rest, p)):
  (+x, g) = head
  mark.le(rest, A.Els.set(es, u, A.El{wu, mu}), p, u, wu, mu, more, Ae.get.same(es, u, A.El{wu, mu}, A.El{x, t}, g))

def look.first(+es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +w: Nt.Wd, +m: Nat, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, get: Same(es, j, A.El{w, m}), low: Sp.Le(m, p),
  h: Sp.And({p == a : Nat}, {es == ea : List<&2, A.El>})) -> Found(ea, j, k, a, m, w, s, fs):
  (e, same) = h
  (w, (m, ((%same : Same(_, j, A.El{w, m}); get), Inr{((%e : Sp.Le(m, _); low), {==})})))

def look(us: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +b: Nat, +a: Nat, +ea: List<&2, A.El>, +j: Nat, +w: Nt.Wd, +m: Nat, +k: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Old.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(3n+A.Olds.top(us, p), A.Flat.end(f)), +few: Sp.Le(1n+A.Olds.len(us), k), +marks: A.Marks(us, es, p), in: A.Olds.in(us, Nt.Flat.ws(f), b, p), +at: {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>},
  +get: Same(es, j, A.El{w, m})) -> Found(ea, j, k, a, m, w, s, fs):
  match us marks in:
    case Nil{} mk _:
      look.first(es, p, a, ea, j, w, m, k, s, fs, get, L.le.eq(m, p, marked.get(es, p, j, w, m, mk, get)), Ae.vers.first(p, a, es, ea, at, Ae.known(Nat.is_eq(p, a))))
    case Con{A.Old{+u, +mu, +wu}, +rest} Tuple{+head, +more} Tuple{_, Tuple{one, Tuple{two, older}}}:
      +es2 = A.Els.set(es, u, A.El{wu, mu})
      +t = A.Olds.top(rest, p)
      +hi2 = {L.lin([t, A.Flat.end(f)], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (hi, Unit{}), {==}) : Sp.Le(3n+t, A.Flat.end(f))}
      look.next(A.Old{u, mu, wu}, rest, es, p, a, ea, j, w, m, k, s, fs, get, mark.le(Con{A.Old{u, mu, wu}, rest}, es, p, j, w, m, (head, more), get),
        Ae.vers.next(A.Old{u, mu, wu}, rest, es, p, a, ea, at, Ae.known(Nat.is_eq(3n+t, a))),
        +h => look.known(u, mu, wu, rest, es, p, a, ea, j, w, m, k, s, f, fs, found, c, get, few, L.snd(Sp.Le(p, a), Sp.Le(a, t), Ae.vers.le(rest, es2, p, a, ea, h)),
          (hf, (one, (two, (hi, L.lin([mu, t], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (mark.set(rest, es, u, mu, wu, p, 3n+t, head, more), Unit{}), {==}))))), head, Ae.known(Nat.is_eq(u, j)),
          +q => +v => +n => g => fw => look(rest, es2, p, b, a, ea, j, v, n, q, s, f, fs, found, hf, c, hi2, fw, more, older, h, g)))
