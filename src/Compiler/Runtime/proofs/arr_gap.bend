# arrays: Rt.array.room, which finds a free place
# ===============================================

import Base
import ../../shared/wasm/kit.bend as K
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
import ./gc_steps.bend as Ss
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_dir.bend as Ad
import ./arr_state.bend as As
import ./arr_fill.bend as Af
import ./arr_get.bend as Ag
import ./arr_els.bend as Ae
import ./arr_seal.bend as Ase
import ./arr_room.bend as Ar

# From one block to the next
# --------------------------

# a block of ds starts at b, or ds ends there
def Bound(ds: List<&2, A.Blk>, +b: Nat) -> Data:
  match ds:
    case Nil{}:
      {8n == b : Nat}
    case Con{+x, +rest}:
      Sp.Alt({Nat.add(A.Blk.size(x), A.Dir.end(rest)) == b : Nat}, Bound(rest, b))

# the block at b, which ends where the next one starts
def Nexts(+ds: List<&2, A.Blk>, +b: Nat) -> Data:
  Sp.Alt({A.Dir.end(ds) == b : Nat}, Hp.Ex(A.Blk, x => Sp.And(A.Dir.has(ds, b, x), Bound(ds, Nat.add(A.Blk.size(x), b)))))

def bound.up(+x: A.Blk, +rest: List<&2, A.Blk>, +b: Nat, h: Nexts(rest, b)) -> Nexts(Con{x, rest}, b):
  match h:
    case Inl{+e}:
      Inr{(x, (Inl{(e, {==})}, Inl{Equal.cong(Nat, Nat, z => Nat.add(A.Blk.size(x), z), A.Dir.end(rest), b, e)}))}
    case Inr{Tuple{+y, Tuple{has, bd}}}:
      Inr{(y, (Inr{has}, Inr{bd}))}

def bound.next(ds: List<&2, A.Blk>, +b: Nat, h: Bound(ds, b)) -> Nexts(ds, b):
  match ds h:
    case Nil{} e:
      Inl{e}
    case Con{+x, +rest} Inl{e}:
      Inl{e}
    case Con{+x, +rest} Inr{more}:
      bound.up(x, rest, b, bound.next(rest, b, more))

# the end of a block
def has.bound(ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, has: A.Dir.has(ds, b, x)) -> Bound(ds, Nat.add(A.Blk.size(x), b)):
  match ds has:
    case Nil{} e:
      Empty.absurd({8n == Nat.add(A.Blk.size(x), b) : Nat}, e)
    case Con{+y, +rest} Inl{Tuple{e, g}}:
      %e : Bound(Con{y, rest}, Nat.add(A.Blk.size(x), _))
      %g : Bound(Con{y, rest}, Nat.add(A.Blk.size(_), A.Dir.end(rest)))
      Inl{{==}}
    case Con{_, +rest} Inr{h}:
      Inr{has.bound(rest, b, x, h)}

def size.two(x: A.Blk) -> Sp.Le(2n, A.Blk.size(x)):
  match x:
    case A.Blk{+t, +k, _, _}:
      +r = A.Sh.r(t)
      +n = Nt.Flat.size(k)
      L.lin([r, Nat.add(Nat.mul(n, 2n+r), Nat.mul(n, 1n+r))], L.C{2n}, L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, [], Unit{}, {==})
    case A.Gap{+n}:
      K.le.of_zero(n)

# Rt.tidy.next
# ------------

def Next.run(+k: Nat, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy.next()}, [Nt.Wd.adr{b}], s, fs)

def Next.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.next()}) == Some{Rt.Fun.tidy.next()} : Maybe<&2, Nt.Fun>}

# the newest version has the shape
def top.is(+t: A.Sh, us: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +b: Nat, +p: Nat, h: A.Olds.in(t, us, ws, b, p)) -> A.Is(ws, A.Olds.top(A.Sh.r(t), us, p), A.Sh.wd(t, b)):
  match us h:
    case Nil{} i:
      i
    case Con{A.Old{_, _, _}, _} Tuple{i, _}:
      i

def next.blk(s: Nt.State, +q: Nat, +b: Nat, +t: A.Sh, +n: Nat, +p: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Next.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +i0: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{p}), +i1: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{n}), +ip: A.Is(Nt.Flat.ws(f), p, A.Sh.wd(t, b)), +some: Sp.Le(1n, p), +inp: Sp.Le(1n+p, A.Flat.end(f)), +hi: Sp.Le(Nat.add(A.Block.size(A.Sh.r(t), n), b), A.Flat.end(f))) ->
  {Next.run(1n+q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Block.size(A.Sh.r(t), n), b)}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +r = A.Sh.r(t)
      +z = A.Block.size(r, n)
      +y = Nat.add(Nat.mul(n, 2n+r), Nat.mul(n, 1n+r))
      +end = A.Flat.end(f)
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, y), b), end)}
      +in1 = {L.lin([b, end, r, y], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.V{3n}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}) : Sp.Le(2n+b, end)}
      +in0 = {K.le.trans(1n+b, 2n+b, end, L.le.up(1n, 1n+b), in1) : Sp.Le(1n+b, end)}
      +fr = {Ft.below(r, end, c, L.lin([b, end, r, y], L.V{2n}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.V{3n}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})) : {Nt.Nat.fits(r) == True{} : Bool}}
      +fz = {Ft.below(z, end, c, K.le.trans(z, Nat.add(z, b), end, K.le.add(z, b), hi)) : {Nt.Nat.fits(z) == True{} : Bool}}
      +tw = A.Sh.wd(t, b)
      +er = Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, tw)
      D.fun.run(Rt.Fun.tidy.next(), q, [wb], s0, fs, Nt.Res.ret{Nt.Wd.adr{Nat.add(z, b)}, s0}, found, {==},
        (Nt.Wd.num{p}, (Ao.fetch(s0, f, Some{wb}, b, Nt.Wd.num{p}, hf, {==}, in0, i0), (Nt.Wd.num{n}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, Nt.Wd.num{n}, hf, Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, end, c, in0)), in1, i1),
          Inr{(O.some(Bool, Nat.is_eq(p, 0n), False{}, M.ne.gt(p, 0n, some)), (tw, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{p}), p, tw, hf, Ao.plus(0n, p, p, K.add.zero(p), Ft.below(p, end, c, K.le.trans(p, 1n+p, end, L.le.up(1n, p), inp))), inp, ip),
            (Nt.Wd.adr{Nat.add(z, b)}, (Ao.op.at(Nt.Op.plus{}, Some{wb}, Ase.Size.exp(er, Some{Nt.Wd.num{n}}), wb, Nt.Wd.num{z}, Some{Nt.Wd.adr{Nat.add(z, b)}}, {==}, Ase.size.exp(er, Some{Nt.Wd.num{n}}, r, n, Ag.sh.size(t, b, fr), {==}, fz), Ao.plus(b, z, Nat.add(z, b), {==}, Ft.below(Nat.add(z, b), end, c, hi))), {==})))))})))))

def next.gap(s: Nt.State, +q: Nat, +b: Nat, +n: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Next.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +i0: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{0n}), +i1: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{2n+n}), +hi: Sp.Le(2n+Nat.add(n, b), A.Flat.end(f))) ->
  {Next.run(1n+q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{2n+Nat.add(n, b)}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +in1 = {L.lin([b, end, n], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (hi, Unit{}), {==}) : Sp.Le(2n+b, end)}
      +in0 = {K.le.trans(1n+b, 2n+b, end, L.le.up(1n, 1n+b), in1) : Sp.Le(1n+b, end)}
      D.fun.run(Rt.Fun.tidy.next(), q, [wb], s0, fs, Nt.Res.ret{Nt.Wd.adr{2n+Nat.add(n, b)}, s0}, found, {==},
        (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{wb}, b, Nt.Wd.num{0n}, hf, {==}, in0, i0), (Nt.Wd.num{2n+n}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, Nt.Wd.num{2n+n}, hf, Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, end, c, in0)), in1, i1),
          Inl{({==}, (Nt.Wd.adr{2n+Nat.add(n, b)}, (Ao.plus(b, 2n+n, 2n+Nat.add(n, b), {==}, Ft.below(2n+Nat.add(n, b), end, c, hi)), {==})))})))))

# LAW: Rt.tidy.next gives where the block x at b ends
def next.run(+q: Nat, +b: Nat, x: A.Blk, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Next.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), h: Ag.Block.is(x, b, Nt.Flat.ws(f), A.Flat.end(f))) ->
  {Next.run(1n+q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}:
  match x h:
    case A.Gap{+n} Tuple{Tuple{_, Tuple{i0, i1}}, Tuple{_, hi}}:
      next.gap(s, q, b, n, f, fs, found, hf, c, i0, i1, hi)
    case A.Blk{+t, +k, +es, +us} Tuple{Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, few}}}, _}, Tuple{i0, Tuple{i1, Tuple{_, o}}}}, Tuple{_, hi0}}:
      +n = Nt.Flat.size(k)
      +r = A.Sh.r(t)
      +hi = {hi0 : Sp.Le(Nat.add(A.Block.size(r, n), b), A.Flat.end(f))}
      +p = A.Block.first(r, n, b)
      +top = A.Olds.top(r, us, p)
      next.blk(s, q, b, t, n, top, f, fs, found, hf, c, i0, i1, top.is(t, us, Nt.Flat.ws(f), b, p, o), K.le.trans(1n, p, top, L.lin([b, Nat.mul(n, 1n+r)], L.C{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}), Am.top.le(r, us, p)),
        L.lin([top, r, Nat.add(A.Block.size(r, n), b), A.Flat.end(f)], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (Am.olds.end(r, us, n, b, few), (hi, Unit{})), {==}), hi)

# A place for n words
# -------------------

# n words are free from a place on, or there is no memory for them
def Roomed(+ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({r == Nt.Res.ret{w, t} : Nt.Res}, Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), ds, max),
    Sp.Alt({w == Nt.Wd.none{} : Nt.Wd}, Hp.Ex(Nat, b => Sp.And({w == Nt.Wd.num{b} : Nt.Wd}, Sp.And(Af.Place(ds, Nt.Flat.ws(Nt.State.flat(t)), n, b), Sp.Le(Nat.add(n, b), A.Flat.end(Nt.State.flat(t))))))))))))

# a run that goes on as r from the state t
def roomed.of(+ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +t: Nt.State, +r: Nt.Res, +o: Nt.Res, +mv: As.Moves(s, t), h: Roomed(ds, max, n, t, r), g: @+x: Nt.Res -> {r == x : Nt.Res} -> {o == x : Nt.Res}) -> Roomed(ds, max, n, s, o):
  (+w, (+u, (e, (m2, more)))) = h
  (w, (u, (g(Nt.Res.ret{w, u}, e), (As.moves.trans(s, t, u, mv, m2), more))))

def high.roomed(+ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +r: Nt.Res, h: Ar.High.got(ds, max, n, s, r)) -> Roomed(ds, max, n, s, r):
  match h:
    case Tuple{+w, Tuple{+u, Tuple{e, Tuple{mv, Tuple{is0, Inl{no}}}}}}:
      (w, (u, (e, (mv, (is0, Inl{no})))))
    case Tuple{+w, Tuple{+u, Tuple{e, Tuple{mv, Tuple{is0, Inr{Tuple{yes, le}}}}}}}:
      (w, (u, (e, (mv, (is0, Inr{(A.Dir.end(ds), (yes, (Inl{{==}}, le)))})))))

# Rt.array.find.gap
# -----------------

def Find.run(+k: Nat, +b: Nat, +e: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.find.gap()}, [Nt.Wd.adr{b}, Nt.Wd.adr{e}, Nt.Wd.num{n}], s, fs)

def Find.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find.gap()}) == Some{Rt.Fun.array.find.gap()} : Maybe<&2, Nt.Fun>}, Sp.And(Next.found(fs), Ar.High.found(fs)))

def find.code(+fs: List<&2, Nt.Fun>, h: Find.found(fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find.gap()}) == Some{Rt.Fun.array.find.gap()} : Maybe<&2, Nt.Fun>}:
  (a, _) = h
  a

def find.next(+fs: List<&2, Nt.Fun>, h: Find.found(fs)) -> Next.found(fs):
  (_, (a, _)) = h
  a

def find.high(+fs: List<&2, Nt.Fun>, h: Find.found(fs)) -> Ar.High.found(fs):
  (_, (_, a)) = h
  a

# the words 2 and 3 with other numbers
def Named(+f: Nt.Wd, +x: Nat, +y: Nat) -> Nt.Wd:
  Ao.Wrote(Ao.Wrote(f, 2n, Nt.Wd.num{x}), 3n, Nt.Wd.num{y})

def Named.s(+s: Nt.State, +f: Nt.Wd, +x: Nat, +y: Nat) -> Nt.State:
  Ao.With(Ao.With(s, Ao.Wrote(f, 2n, Nt.Wd.num{x})), Named(f, x, y))

def named.moves(+s: Nt.State, +f: Nt.Wd, +x: Nat, +y: Nat) -> As.Moves(s, Named.s(s, f, x, y)):
  Ase.step.moves(s, Ao.With(s, Ao.Wrote(f, 2n, Nt.Wd.num{x})), Named(f, x, y), As.moves.with(s, Ao.Wrote(f, 2n, Nt.Wd.num{x})))

def named.two(+ws: List<&2, Nt.Wd>, +x: Nat, +y: Nat) -> A.Is(Am.Puts([Am.Put{2n, Nt.Wd.num{x}}, Am.Put{3n, Nt.Wd.num{y}}], ws), 2n, Nt.Wd.num{x}):
  Am.is.out([Am.Put{3n, Nt.Wd.num{y}}], Nt.Flat.sets(ws, 2n, Nt.Wd.num{x}), 2n, 3n, 2n, Nt.Wd.num{x}, {==}, {==}, (Inr{{==}}, Unit{}), Am.sets.same(ws, 2n, Nt.Wd.num{x}))

def named.is(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +x: Nat, +y: Nat, gap: A.Gap.at(ds, Nt.Flat.ws(Named(f, x, y))), h: A.Flat.is(f, ds, max)) -> A.Flat.is(Named(f, x, y), ds, max):
  (in, ((w0, (_, (n4, (n5, n6)))), (w1, more))) = h
  +ws = Nt.Flat.ws(f)
  +ps = {[Am.Put{2n, Nt.Wd.num{x}}, Am.Put{3n, Nt.Wd.num{y}}] : List<&2, Am.Put>}
  +o = {(Inl{{==}}, (Inl{{==}}, Unit{})) : Am.Out(ps, 4n, 8n)}
  (Am.dir.out(ds, ps, ws, (Inl{{==}}, (Inl{{==}}, Unit{})), in), ((Af.w.zero(ds, ws, ps, (Inr{{==}}, (Inr{{==}}, Unit{})), w0), (gap, (Af.num.stay(ws, ps, 4n, 8n, 4n, {==}, {==}, o, n4), (Af.num.stay(ws, ps, 4n, 8n, 5n, {==}, {==}, o, n5), Af.num.stay(ws, ps, 4n, 8n, 6n, {==}, {==}, o, n6))))),
    (Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, (Inr{{==}}, (Inr{{==}}, Unit{})), w1), more)))

# there is no gap with room: take the words behind the directory
def find.end(s: Nt.State, +q: Nat, +b: Nat, +e: Nat, +n: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Find.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in3: Sp.Le(4n, A.Flat.end(f)), +eq: {b == e : Nat},
  h: {Ar.High.run(q, n, Named.s(s, f, 0n, 0n), fs) == o : Nt.Res}) -> {Find.run(1n+q, b, e, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +g = Ao.Wrote(f, 2n, Nt.Wd.num{0n})
      +s1 = Ao.With(s0, g)
      D.fun.run(Rt.Fun.array.find.gap(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{e}, Nt.Wd.num{n}], s0, fs, o, find.code(fs, found), {==},
        Inl{(O.some(Bool, Nat.is_eq(b, e), True{}, (%eq : {Nat.is_eq(b, _) == True{} : Bool}; K.eq.refl(b))), (Nt.Wd.num{0n}, (s1, ({==}, (Ao.store(s0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(3n, 4n, A.Flat.end(f), {==}, in3)),
          (Nt.Wd.num{0n}, (Named.s(s0, f, 0n, 0n), ({==}, (Ao.store(s1, g, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{0n}, Ao.flat.with(s0, g), {==}, in3), ([Nt.Wd.num{n}], ({==}, h)))))))))))})

# the test for the end, when it is not there
def not.end(+b: Nat, +e: Nat, +lt: Sp.Le(1n+b, e)) -> {Nt.Test.run(Nt.Test.eq{}, Nt.Wd.adr{b}, Nt.Wd.adr{e}) == Some{False{}} : Maybe<&2, Bool>}:
  O.some(Bool, Nat.is_eq(b, e), False{}, M.ne.lt(b, e, lt))

# a block is no gap
def find.blk(s: Nt.State, +q: Nat, +b: Nat, +b2: Nat, +e: Nat, +n: Nat, +p: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Find.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +lt: Sp.Le(1n+b, e), +inb: Sp.Le(1n+b, A.Flat.end(f)),
  +i0: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{p}), +some: Sp.Le(1n, p), +nx: {Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{b2}, s} : Nt.Res}, h: {Find.run(q, b2, e, n, s, fs) == o : Nt.Res}) -> {Find.run(1n+q, b, e, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.array.find.gap(), q, [Nt.Wd.adr{b}, Nt.Wd.adr{e}, Nt.Wd.num{n}], s0, fs, o, find.code(fs, found), {==},
        Inr{(not.end(b, e, lt), (Nt.Wd.num{p}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{b}}, b, Nt.Wd.num{p}, hf, {==}, inb, i0), Inr{(O.some(Bool, Nat.is_eq(p, 0n), False{}, M.ne.gt(p, 0n, some)),
          ([Nt.Wd.adr{b}], (Nt.Wd.adr{b2}, (s0, ({==}, (nx, ([Nt.Wd.adr{b2}, Nt.Wd.adr{e}, Nt.Wd.num{n}], ({==}, h))))))))})))})

# the words that the gap of 2 + g words at b lacks or has
def gap.lt(+g: Nat, +n: Nat, +v: Bool, +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{g}, Nt.Wd.num{2n+n}) == Some{v} : Maybe<&2, Bool>}) ->
  {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{g}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{2n})) == Some{v} : Maybe<&2, Bool>}:
  Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.num{g}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{2n}), Nt.Wd.num{g}, Nt.Wd.num{2n+n}, Some{v}, {==}, Ao.add(n, 2n, 2n+n, {==}, fn), h)

def find.small(s: Nt.State, +q: Nat, +b: Nat, +b2: Nat, +e: Nat, +n: Nat, +g: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Find.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +lt: Sp.Le(1n+b, e), +inb: Sp.Le(2n+b, A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool},
  +i0: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{0n}), +i1: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{2n+g}), +small: Sp.Le(1n+g, n), +nx: {Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{b2}, s} : Nt.Res}, h: {Find.run(q, b2, e, n, s, fs) == o : Nt.Res}) -> {Find.run(1n+q, b, e, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      D.fun.run(Rt.Fun.array.find.gap(), q, [wb, Nt.Wd.adr{e}, Nt.Wd.num{n}], s0, fs, o, find.code(fs, found), {==},
        Inr{(not.end(b, e, lt), (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{wb}, b, Nt.Wd.num{0n}, hf, {==}, K.le.trans(1n+b, 2n+b, A.Flat.end(f), L.le.up(1n, 1n+b), inb), i0), Inl{({==},
          (Nt.Wd.num{2n+g}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, Nt.Wd.num{2n+g}, hf, Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, A.Flat.end(f), c, K.le.trans(1n+b, 2n+b, A.Flat.end(f), L.le.up(1n, 1n+b), inb))), inb, i1),
            Inl{(gap.lt(2n+g, n, True{}, fn, O.less.yes(2n+g, 2n+n, small)), ([wb], (Nt.Wd.adr{b2}, (s0, ({==}, (nx, ([Nt.Wd.adr{b2}, Nt.Wd.adr{e}, Nt.Wd.num{n}], ({==}, h))))))))})))})))})

def find.here(s: Nt.State, +q: Nat, +b: Nat, +e: Nat, +n: Nat, +g: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Find.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +lt: Sp.Le(1n+b, e), +hi: Sp.Le(2n+Nat.add(g, b), A.Flat.end(f)), +low: Sp.Le(8n, b), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool},
  +i0: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{0n}), +i1: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{2n+g}), +big: Sp.Le(n, g)) -> {Find.run(1n+q, b, e, n, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, Named.s(s, f, b, 2n+Nat.add(g, b))} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +y = {2n+Nat.add(g, b) : Nat}
      +inb = {L.lin([b, end, g], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (hi, Unit{}), {==}) : Sp.Le(2n+b, end)}
      +in0 = {K.le.trans(1n+b, 2n+b, end, L.le.up(1n, 1n+b), inb) : Sp.Le(1n+b, end)}
      +in3 = {K.le.trans(4n, 8n, end, {==}, K.le.trans(8n, b, end, low, K.le.trans(b, 1n+b, end, L.le.up(1n, b), in0))) : Sp.Le(4n, end)}
      +nb = {Ao.num.adr(b, Ft.below(b, end, c, K.le.trans(b, 1n+b, end, L.le.up(1n, b), in0))) : {Nt.Op.run(Nt.Op.span{}, wb, Nt.Wd.adr{0n}) == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>}}
      +f1 = Ao.Wrote(f, 2n, Nt.Wd.num{b})
      +s1 = Ao.With(s0, f1)
      D.fun.run(Rt.Fun.array.find.gap(), q, [wb, Nt.Wd.adr{e}, Nt.Wd.num{n}], s0, fs, Nt.Res.ret{Nt.Wd.num{b}, Named.s(s0, f, b, y)}, find.code(fs, found), {==},
        Inr{(not.end(b, e, lt), (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{wb}, b, Nt.Wd.num{0n}, hf, {==}, in0, i0), Inl{({==},
          (Nt.Wd.num{2n+g}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, Nt.Wd.num{2n+g}, hf, Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, end, c, in0)), inb, i1),
            Inr{(gap.lt(2n+g, n, False{}, fn, O.less.no(2n+g, 2n+n, big)), (Nt.Wd.num{b}, (s1, (nb, (Ao.store(s0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{b}, hf, {==}, K.le.trans(3n, 4n, end, {==}, in3)),
              (Nt.Wd.num{y}, (Named.s(s0, f, b, y), (Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.span{}, wb, Nt.Wd.adr{0n}), Some{Nt.Wd.num{2n+g}}, Nt.Wd.num{b}, Nt.Wd.num{2n+g}, Some{Nt.Wd.num{y}}, nb, {==}, Ao.add(b, 2n+g, y, {==}, Ft.below(y, end, c, hi))),
                (Ao.store(s1, f1, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{y}, Ao.flat.with(s0, f1), {==}, in3), (Nt.Wd.num{b}, (nb, {==})))))))))))})))})))})

def bound.low(ds: List<&2, A.Blk>, +b: Nat, h: Bound(ds, b)) -> Sp.Le(8n, b):
  match ds h:
    case Nil{} e:
      %e : Sp.Le(8n, _)
      {==}
    case Con{+x, +rest} Inl{e}:
      %e : Sp.Le(8n, _)
      Am.end.low(Con{x, rest})
    case Con{_, +rest} Inr{more}:
      bound.low(rest, b, more)

def bound.high(ds: List<&2, A.Blk>, +b: Nat, h: Bound(ds, b)) -> Sp.Le(b, A.Dir.end(ds)):
  match ds h:
    case Nil{} e:
      %e : Sp.Le(_, 8n)
      {==}
    case Con{+x, +rest} Inl{e}:
      %e : Sp.Le(_, Nat.add(A.Blk.size(x), A.Dir.end(rest)))
      K.le.refl(Nat.add(A.Blk.size(x), A.Dir.end(rest)))
    case Con{+x, +rest} Inr{more}:
      K.le.trans(b, A.Dir.end(rest), Nat.add(A.Blk.size(x), A.Dir.end(rest)), bound.high(rest, b, more), L.le.up(A.Blk.size(x), A.Dir.end(rest)))

def next.at(q: Nat, +b: Nat, +x: A.Blk, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Next.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +some: Sp.Le(1n, q), h: Ag.Block.is(x, b, Nt.Flat.ws(f), A.Flat.end(f))) ->
  {Next.run(q, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}:
  match q:
    case 0n:
      K.ff({Next.run(0n, b, s, fs) == Nt.Res.ret{Nt.Wd.adr{Nat.add(A.Blk.size(x), b)}, s} : Nt.Res}, some)
    case 1n+(+p):
      next.run(p, b, x, s, f, fs, found, hf, c, h)

# the search with q steps
def Find.less(+q: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>) -> Type:
  @+b: Nat -> Bound(ds, b) -> Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(q, b), Nt.Flat.pages(f))) -> Roomed(ds, max, n, s, Find.run(q, b, A.Dir.end(ds), n, s, fs))

def find.last(+q: Nat, +b: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Find.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(1n+q, b), Nt.Flat.pages(f))), +e: {A.Dir.end(ds) == b : Nat}) -> Roomed(ds, max, n, s, Find.run(1n+q, b, A.Dir.end(ds), n, s, fs)):
  +end = A.Dir.end(ds)
  +t = Named.s(s, f, 0n, 0n)
  +g = Named(f, 0n, 0n)
  +g1 = Ao.Wrote(f, 2n, Nt.Wd.num{0n})
  +ws = Nt.Flat.ws(f)
  +p = Nt.Flat.pages(f)
  +in3 = {K.le.trans(4n, 8n, A.Flat.end(f), {==}, K.le.trans(8n, end, A.Flat.end(f), Am.end.low(ds), Ar.flat.end(f, ds, max, flat))) : Sp.Le(4n, A.Flat.end(f))}
  roomed.of(ds, max, n, s, t, Ar.High.run(q, n, t, fs), Find.run(1n+q, b, end, n, s, fs), named.moves(s, f, 0n, 0n),
    high.roomed(ds, max, n, t, Ar.High.run(q, n, t, fs), Ar.high.run(q, n, ds, max, fs, find.high(fs, found), most, ask, t, g, Ao.flat.with(Ao.With(s, g1), g), Ar.with.max(Ao.With(s, g1), g, max, Ar.with.max(s, g1, max, hm)),
      named.is(f, ds, max, 0n, 0n, Inl{(named.two(ws, 0n, 0n), Am.sets.same(Nt.Flat.sets(ws, 2n, Nt.Wd.num{0n}), 3n, Nt.Wd.num{0n}))}, flat),
      L.lin([max, end, q, b, p], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{2n}, L.V{4n}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.V{4n}}}, L.F{L.V{3n}, L.V{1n}}], (steps, (L.eq.le(b, end, e), Unit{})), {==}))),
    +x => h => find.end(s, q, b, end, n, f, fs, x, found, hf, in3, Equal.sym(Nat, end, b, e), h))

def find.pass(+q: Nat, +b: Nat, +b2: Nat, +z: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(1n+q, b), Nt.Flat.pages(f))), +z2: Sp.Le(2n, z), +e: {Nat.add(z, b) == b2 : Nat}, bd: Bound(ds, b2), ih: Find.less(q, ds, max, n, s, f, fs),
  g: @+x: Nt.Res -> {Find.run(q, b2, A.Dir.end(ds), n, s, fs) == x : Nt.Res} -> {Find.run(1n+q, b, A.Dir.end(ds), n, s, fs) == x : Nt.Res}) -> Roomed(ds, max, n, s, Find.run(1n+q, b, A.Dir.end(ds), n, s, fs)):
  +end = A.Dir.end(ds)
  +p = Nt.Flat.pages(f)
  roomed.of(ds, max, n, s, s, Find.run(q, b2, end, n, s, fs), Find.run(1n+q, b, end, n, s, fs), As.moves.refl(s),
    ih(b2, bd, L.lin([max, end, q, b, p, z, b2], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.V{6n}}, L.V{4n}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.V{4n}}}, L.F{L.C{2n}, L.V{5n}}, L.F{L.P{L.V{5n}, L.V{3n}}, L.V{6n}}], (steps, (z2, (L.le.eq(Nat.add(z, b), b2, e), Unit{}))), {==})), g)

def find.gap(+q: Nat, +b: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Find.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(1n+q, b), Nt.Flat.pages(f))), +some: Sp.Le(1n, q), +lt: Sp.Le(1n+b, A.Dir.end(ds)), ih: Find.less(q, ds, max, n, s, f, fs),
  +g: Nat, +has: A.Dir.has(ds, b, A.Gap{g}), bd: Bound(ds, Nat.add(2n+g, b)), isb: Ag.Block.is(A.Gap{g}, b, Nt.Flat.ws(f), A.Flat.end(f)), cmp: Sp.Alt(Sp.Le(n, g), Sp.Le(1n+g, n))) -> Roomed(ds, max, n, s, Find.run(1n+q, b, A.Dir.end(ds), n, s, fs)):
  match isb cmp:
    case Tuple{Tuple{_, Tuple{i0, i1}}, Tuple{low, hi0}} Inl{+big}:
      +y = {2n+Nat.add(g, b) : Nat}
      +hi = {hi0 : Sp.Le(2n+Nat.add(g, b), A.Flat.end(f))}
      +t = Named.s(s, f, b, y)
      +g1 = Ao.Wrote(f, 2n, Nt.Wd.num{b})
      +nf = Named(f, b, y)
      +ws = Nt.Flat.ws(f)
      +ht = {Ao.flat.with(Ao.With(s, g1), nf) : {Nt.State.flat(t) == nf : Nt.Wd}}
      +e2 = Equal.sym(Nt.Wd, Nt.State.flat(t), nf, ht)
      +i2 = {named.two(ws, b, y) : A.Is(Nt.Flat.ws(nf), 2n, Nt.Wd.num{b})}
      +i3 = {Am.sets.same(Nt.Flat.sets(ws, 2n, Nt.Wd.num{b}), 3n, Nt.Wd.num{y}) : A.Is(Nt.Flat.ws(nf), 3n, Nt.Wd.num{y})}
      +d = Nat.sub(g, n)
      +eg = {Ss.gap(n, g, big) : {Nat.add(d, n) == g : Nat}}
      +ge = Equal.sym(Nat, Nat.add(d, n), g, eg)
      (Nt.Wd.num{b}, (t, (find.here(s, q, b, A.Dir.end(ds), n, g, f, fs, found, hf, c, lt, hi, low, fn, i0, i1, big), (named.moves(s, f, b, y),
        ((%e2 : A.Flat.is(_, ds, max); named.is(f, ds, max, b, y, Inr{(b, (g, (has, (i2, i3))))}, flat)),
          Inr{(b, ({==}, ((%e2 : Af.Place(ds, Nt.Flat.ws(_), n, b); Inr{(d, ((%ge : A.Dir.has(ds, b, A.Gap{_}); has), (i2, (%ge : A.Is(Nt.Flat.ws(nf), 3n, Nt.Wd.num{2n+Nat.add(_, b)}); i3))))}),
            (%e2 : Sp.Le(Nat.add(n, b), A.Flat.end(_)); L.lin([n, b, g, A.Flat.end(f)], L.P{L.V{0n}, L.V{1n}}, L.V{3n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, L.V{3n}}], (big, (hi, Unit{})), {==})))))})))))
    case Tuple{Tuple{fine, Tuple{+i0, j1}}, Tuple{+low, hi0}} Inr{+small}:
      +y = {2n+Nat.add(g, b) : Nat}
      +i1 = {j1 : A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{2n+g})}
      +hi = {hi0 : Sp.Le(2n+Nat.add(g, b), A.Flat.end(f))}
      +end = A.Flat.end(f)
      find.pass(q, b, y, 2n+g, ds, max, n, s, f, fs, steps, K.le.of_zero(g), {==}, bd, ih, +o => h =>
        find.small(s, q, b, y, A.Dir.end(ds), n, g, f, fs, o, found, hf, c, lt, L.lin([b, g, end], L.P{L.C{2n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (hi, Unit{}), {==}), fn, i0, i1, small,
          next.at(q, b, A.Gap{g}, s, f, fs, find.next(fs, found), hf, c, some, ((Unit{}, (i0, i1)), (low, hi))), h))

def find.at(+q: Nat, +b: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Find.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(1n+q, b), Nt.Flat.pages(f))), +some: Sp.Le(1n, q), +lt: Sp.Le(1n+b, A.Dir.end(ds)), ih: Find.less(q, ds, max, n, s, f, fs),
  x: A.Blk, +has: A.Dir.has(ds, b, x), bd: Bound(ds, Nat.add(A.Blk.size(x), b)), +isb: Ag.Block.is(x, b, Nt.Flat.ws(f), A.Flat.end(f)), cmp: @+g: Nat -> Sp.Alt(Sp.Le(n, g), Sp.Le(1n+g, n))) -> Roomed(ds, max, n, s, Find.run(1n+q, b, A.Dir.end(ds), n, s, fs)):
  match x isb:
    case A.Blk{+t, +k, +es, +us} Tuple{Tuple{fine, Tuple{i0, more}}, Tuple{low, hi0}}:
      +y = {A.Blk{t, k, es, us} : A.Blk}
      +end = A.Flat.end(f)
      +r = A.Sh.r(t)
      +p = A.Block.first(r, Nt.Flat.size(k), b)
      +hi = {hi0 : Sp.Le(Nat.add(A.Blk.size(y), b), end)}
      +inb = {K.le.trans(1n+b, A.Dir.end(ds), end, lt, Ar.flat.end(f, ds, max, flat)) : Sp.Le(1n+b, end)}
      find.pass(q, b, Nat.add(A.Blk.size(y), b), A.Blk.size(y), ds, max, n, s, f, fs, steps, size.two(y), {==}, bd, ih, +o => h =>
        find.blk(s, q, b, Nat.add(A.Blk.size(y), b), A.Dir.end(ds), n, A.Olds.top(r, us, p), f, fs, o, found, hf, lt, inb, i0, K.le.trans(1n, p, A.Olds.top(r, us, p), L.lin([b, Nat.mul(Nt.Flat.size(k), 1n+r)], L.C{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}), Am.top.le(r, us, p)),
          next.at(q, b, y, s, f, fs, find.next(fs, found), hf, c, some, ((fine, (i0, more)), (low, hi))), h))
    case A.Gap{+g} Tuple{Tuple{fine, Tuple{i0, i1}}, Tuple{low, hi0}}:
      find.gap(q, b, ds, max, n, s, f, fs, found, c, fn, hf, flat, steps, some, lt, ih, g, has, bd, ((fine, (i0, i1)), (low, hi0)), cmp(g))

def find.go(+q: Nat, +b: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Find.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(1n+q, b), Nt.Flat.pages(f))), ih: Find.less(q, ds, max, n, s, f, fs), h: Nexts(ds, b)) -> Roomed(ds, max, n, s, Find.run(1n+q, b, A.Dir.end(ds), n, s, fs)):
  match h:
    case Inl{e}:
      find.last(q, b, ds, max, n, s, f, fs, found, most, ask, hf, hm, flat, steps, e)
    case Inr{Tuple{+x, Tuple{+has, bd}}}:
      +end = A.Dir.end(ds)
      +p = Nt.Flat.pages(f)
      +z = A.Blk.size(x)
      +up = {Ad.has.low(ds, b, x, has) : Sp.Le(Nat.add(z, b), end)}
      +zt = {size.two(x) : Sp.Le(2n, z)}
      find.at(q, b, ds, max, n, s, f, fs, found, As.flat.cap(f, ds, max, most, flat), fn, hf, flat, steps,
        L.lin([max, end, q, b, p, z], L.C{1n}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.V{4n}}}, L.F{L.P{L.V{5n}, L.V{3n}}, L.V{1n}}, L.F{L.C{2n}, L.V{5n}}, L.F{L.V{4n}, L.V{0n}}], (steps, (up, (zt, (Ar.flat.max(f, ds, max, flat), Unit{})))), {==}),
        L.lin([b, end, z], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, L.F{L.C{2n}, L.V{2n}}], (up, (zt, Unit{})), {==}), ih, x, has, bd, Ag.dir.is(ds, f, max, b, x, flat, has), +g => M.le.or(n, g))

# LAW: from b on, Rt.array.find.gap finds a place for n words, or there is no memory for them
def find.run(k: Nat, +b: Nat, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Find.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +flat: A.Flat.is(f, ds, max), +bd: Bound(ds, b), +steps: Sp.Le(2n+Nat.add(max, A.Dir.end(ds)), Nat.add(Nat.add(k, b), Nt.Flat.pages(f)))) -> Roomed(ds, max, n, s, Find.run(k, b, A.Dir.end(ds), n, s, fs)):
  match k:
    case 0n:
      K.ff(Roomed(ds, max, n, s, Find.run(0n, b, A.Dir.end(ds), n, s, fs)), L.lin([max, A.Dir.end(ds), b, Nt.Flat.pages(f)], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{2n}, L.V{1n}}, L.F{L.V{3n}, L.V{0n}}], (steps, (bound.high(ds, b, bd), (Ar.flat.max(f, ds, max, flat), Unit{}))), {==}))
    case 1n+(+q):
      find.go(q, b, ds, max, n, s, f, fs, found, most, ask, fn, hf, hm, flat, steps, +b2 => bd2 => st => find.run(q, b2, ds, max, n, s, f, fs, found, most, ask, fn, hf, hm, flat, bd2, st), bound.next(ds, b, bd))

# Rt.array.room
# -------------

def bound.end(ds: List<&2, A.Blk>) -> Bound(ds, A.Dir.end(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      Inl{{==}}

# where a block starts, the older ones end
def has.start(ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, has: A.Dir.has(ds, b, x)) -> Bound(ds, b):
  match ds has:
    case Nil{} e:
      Empty.absurd({8n == b : Nat}, e)
    case Con{+y, +rest} Inl{Tuple{e, _}}:
      %e : Bound(Con{y, rest}, _)
      Inr{bound.end(rest)}
    case Con{_, +rest} Inr{h}:
      Inr{has.start(rest, b, x, h)}

def Room.run(+k: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.room()}, [Nt.Wd.num{n}], s, fs)

def Room.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.room()}) == Some{Rt.Fun.array.room()} : Maybe<&2, Nt.Fun>}, Find.found(fs))

def room.code(+fs: List<&2, Nt.Fun>, h: Room.found(fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.room()}) == Some{Rt.Fun.array.room()} : Maybe<&2, Nt.Fun>}:
  (a, _) = h
  a

def room.find(+fs: List<&2, Nt.Fun>, h: Room.found(fs)) -> Find.found(fs):
  (_, a) = h
  a

# the test for n words from b to e
def room.lt(+e: Nat, +b: Nat, +n: Nat, +v: Bool, +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +fx: {Nt.Nat.fits(2n+Nat.add(n, b)) == True{} : Bool}, h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{e}, Nt.Wd.num{2n+Nat.add(n, b)}) == Some{v} : Maybe<&2, Bool>}) ->
  {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{e}}, Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{b}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{2n}))) == Some{v} : Maybe<&2, Bool>}:
  +y = {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{2n}) : Maybe<&2, Nt.Wd>}
  +x = {2n+Nat.add(n, b) : Nat}
  Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.num{e}}, Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{b}}, y), Nt.Wd.num{e}, Nt.Wd.num{x}, Some{v}, {==},
    Ao.op.at(Nt.Op.add{}, Some{Nt.Wd.num{b}}, y, Nt.Wd.num{b}, Nt.Wd.num{2n+n}, Some{Nt.Wd.num{x}}, {==}, Ao.add(n, 2n, 2n+n, {==}, fn), Ao.add(b, 2n+n, x, {==}, fx)), h)

# no gap is in use
def room.none(s: Nt.State, +q: Nat, +n: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Room.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in3: Sp.Le(4n, A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool},
  +i2: A.Is(Nt.Flat.ws(f), 2n, Nt.Wd.num{0n}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{0n}), h: {Ar.High.run(q, n, s, fs) == o : Nt.Res}) -> {Room.run(1n+q, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +e0 = {Equal.cong(Nat, Bool, z => Nt.Nat.fits(2n+z), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n))) : {Nt.Nat.fits(2n+n) == Nt.Nat.fits(2n+Nat.add(n, 0n)) : Bool}}
      D.fun.run(Rt.Fun.array.room(), q, [Nt.Wd.num{n}], s0, fs, o, room.code(fs, found), {==},
        (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{0n}, hf, {==}, in3, i3), (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(3n, 4n, A.Flat.end(f), {==}, in3), i2),
          Inl{(room.lt(0n, 0n, n, True{}, fn, Equal.trans(Bool, Nt.Nat.fits(2n+Nat.add(n, 0n)), Nt.Nat.fits(2n+n), True{}, Equal.sym(Bool, Nt.Nat.fits(2n+n), Nt.Nat.fits(2n+Nat.add(n, 0n)), e0), fn), O.less.yes(0n, 2n+Nat.add(n, 0n), {==})),
            Inl{({==}, ([Nt.Wd.num{n}], ({==}, h)))})})))))

# the gap in use has room
def room.here(s: Nt.State, +q: Nat, +n: Nat, +b: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Room.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in3: Sp.Le(4n, A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +fx: {Nt.Nat.fits(2n+Nat.add(n, b)) == True{} : Bool},
  +i2: A.Is(Nt.Flat.ws(f), 2n, Nt.Wd.num{b}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{e}), +big: Sp.Le(2n+Nat.add(n, b), e)) -> {Room.run(1n+q, n, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.array.room(), q, [Nt.Wd.num{n}], s0, fs, Nt.Res.ret{Nt.Wd.num{b}, s0}, room.code(fs, found), {==},
        (Nt.Wd.num{e}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{e}, hf, {==}, in3, i3), (Nt.Wd.num{b}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{b}, hf, {==}, K.le.trans(3n, 4n, A.Flat.end(f), {==}, in3), i2),
          Inr{(room.lt(e, b, n, False{}, fn, fx, O.less.no(e, 2n+Nat.add(n, b), big)), (Nt.Wd.num{b}, ({==}, {==})))})))))

def Room.arms() -> Nt.Ins:
  Rt.Lt(Rt.L(3n), Rt.Gap.need(Rt.L(0n)), Rt.Go(Rt.Rt.array.high(), [Rt.L(0n)]), Rt.Get(Rt.A(0n), Rt.Go(Rt.Rt.array.find.gap(), [Rt.Adr(0n, Rt.L(1n)), Rt.Adr(0n, Rt.L(4n)), Rt.L(0n)])))

def two.sum(+n: Nat, +end: Nat, +a: Nat, +ask: Sp.Le(n, a), +in8: Sp.Le(8n, end)) -> Sp.Le(2n+n, Nat.add(a, Nat.add(end, end))):
  L.lin([n, a, end], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.C{8n}, L.V{2n}}], (ask, (in8, Unit{})), {==})

def far.sum(+n: Nat, +b: Nat, +end: Nat, +a: Nat, +ask: Sp.Le(n, a), +in2: Sp.Le(2n+b, end)) -> Sp.Le(2n+Nat.add(n, b), Nat.add(a, Nat.add(end, end))):
  L.lin([n, a, end, b], L.P{L.C{2n}, L.P{L.V{0n}, L.V{3n}}}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{2n}, L.V{3n}}, L.V{2n}}], (ask, (in2, Unit{})), {==})

def args.two(s: Nt.State, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, ha: {Nt.State.exp(s, a, ls) == Some{x} : Maybe<&2, Nt.Wd>}, hb: {Nt.State.exp(s, b, ls) == Some{y} : Maybe<&2, Nt.Wd>}, hc: {Nt.State.exp(s, c, ls) == Some{z} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(s, [a, b, c], ls) == Some{[x, y, z]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      +ec = Nt.Exp.run(c, ls, m, gs, pages)
      +eb = Nt.Exp.run(b, ls, m, gs, pages)
      Ao.cons(Nt.Exp.run(a, ls, m, gs, pages), x, Nt.Wds.cons(eb, Nt.Wds.cons(ec, Some{Nil{}})), [y, z], ha, Ao.cons(eb, y, Nt.Wds.cons(ec, Some{Nil{}}), [z], hb, Ao.cons(ec, z, Some{Nil{}}, Nil{}, hc, {==})))

def room.arm(+q: Nat, +n: Nat, +b: Nat, +e: Nat, +v: Nat, +to: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in8: Sp.Le(8n, A.Flat.end(f)), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool},
  +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{to}), +inb: Sp.Le(e, A.Flat.end(f)), +ine: Sp.Le(to, A.Flat.end(f)),
  h: Sp.Alt(Sp.And(Sp.Le(1n+v, 2n+n), {Ar.High.run(q, n, s, fs) == o : Nt.Res}), Sp.And(Sp.Le(2n+n, v), {Find.run(q, e, to, n, s, fs) == o : Nt.Res}))) -> D.Does(Room.arms(), q, [Nt.Wd.num{n}, Nt.Wd.num{e}, Nt.Wd.num{b}, Nt.Wd.num{v}], s, fs, o):
  match s h:
    case Nt.State{+m, +gs, +pages, +max, +oks} Inl{Tuple{+lt, h}}:
      Inl{(gap.lt(v, n, True{}, fn, O.less.yes(v, 2n+n, lt)), ([Nt.Wd.num{n}], ({==}, h)))}
    case Nt.State{+m, +gs, +pages, +max, +oks} Inr{Tuple{+ge, h}}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +pb = Ao.plus(0n, e, e, K.add.zero(e), Ft.below(e, end, c, inb))
      +pe = Ao.plus(0n, to, to, K.add.zero(to), Ft.below(to, end, c, ine))
      Inr{(gap.lt(v, n, False{}, fn, O.less.no(v, 2n+n, ge)), (Nt.Wd.num{to}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{to}, hf, {==}, K.le.trans(1n, 8n, end, {==}, in8), i0),
        ([Nt.Wd.adr{e}, Nt.Wd.adr{to}, Nt.Wd.num{n}], (args.two(s0, Rt.Adr(0n, Rt.L(1n)), Rt.Adr(0n, Rt.L(4n)), Rt.L(0n), [Nt.Wd.num{n}, Nt.Wd.num{e}, Nt.Wd.num{b}, Nt.Wd.num{v}, Nt.Wd.num{to}], Nt.Wd.adr{e}, Nt.Wd.adr{to}, Nt.Wd.num{n}, pb, pe, {==}), h)))))}

# it has none: the largest gap says if a search can help
def room.look(s: Nt.State, +q: Nat, +n: Nat, +b: Nat, +e: Nat, +v: Nat, +to: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Room.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in8: Sp.Le(8n, A.Flat.end(f)), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +fx: {Nt.Nat.fits(2n+Nat.add(n, b)) == True{} : Bool},
  +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{to}), +i2: A.Is(Nt.Flat.ws(f), 2n, Nt.Wd.num{b}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{e}), +i6: A.Is(Nt.Flat.ws(f), 6n, Nt.Wd.num{v}), +low: Sp.Le(1n, b), +inb: Sp.Le(e, A.Flat.end(f)), +ine: Sp.Le(to, A.Flat.end(f)), +small: Sp.Le(1n+e, 2n+Nat.add(n, b)),
  h: Sp.Alt(Sp.And(Sp.Le(1n+v, 2n+n), {Ar.High.run(q, n, s, fs) == o : Nt.Res}), Sp.And(Sp.Le(2n+n, v), {Find.run(q, e, to, n, s, fs) == o : Nt.Res}))) -> {Room.run(1n+q, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      D.fun.run(Rt.Fun.array.room(), q, [Nt.Wd.num{n}], s0, fs, o, room.code(fs, found), {==},
        (Nt.Wd.num{e}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{e}, hf, {==}, K.le.trans(4n, 8n, end, {==}, in8), i3), (Nt.Wd.num{b}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{2n}}, 2n, Nt.Wd.num{b}, hf, {==}, K.le.trans(3n, 8n, end, {==}, in8), i2),
          Inl{(room.lt(e, b, n, True{}, fn, fx, O.less.yes(e, 2n+Nat.add(n, b), small)),
            Inr{(O.some(Bool, Nat.is_eq(b, 0n), False{}, M.ne.gt(b, 0n, low)), (Nt.Wd.num{v}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{6n}}, 6n, Nt.Wd.num{v}, hf, {==}, K.le.trans(7n, 8n, end, {==}, in8), i6),
              room.arm(q, n, b, e, v, to, s0, f, fs, o, hf, in8, c, fn, i0, inb, ine, h))))})})))))

def two.fits(+n: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +in8: Sp.Le(8n, end)) -> {Nt.Nat.fits(2n+n) == True{} : Bool}:
  Ft.near(2n+n, end, c, two.sum(n, end, U32.to_nat(Sp.Ask.most()), ask, in8))

def high.steps(+max: Nat, +e: Nat, +q: Nat, +p: Nat, +low: Sp.Le(8n, e), +steps: Sp.Le(Nat.add(max, e), 1n+q)) -> Sp.Le(1n+max, Nat.add(q, p)):
  L.lin([max, e, q, p], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{2n}, L.V{3n}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}, L.F{L.C{8n}, L.V{1n}}], (steps, (low, Unit{})), {==})

# the gap in use is too small: the rest is a search or a grow
def room.go(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Room.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, max), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +in8: Sp.Le(8n, A.Flat.end(f)), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())),
  +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}), +v: Nat, +i6: A.Is(Nt.Flat.ws(f), 6n, Nt.Wd.num{v}), +b: Nat, +g: Nat, +i2: A.Is(Nt.Flat.ws(f), 2n, Nt.Wd.num{b}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(g, b)}), +low: Sp.Le(8n, b), +hi: Sp.Le(2n+Nat.add(g, b), A.Flat.end(f)), +lt: Sp.Le(1n+g, n), +r: Nt.Res,
  goes: @+o: Nt.Res -> {r == o : Nt.Res} -> Sp.Alt(Sp.And(Sp.Le(1n+v, 2n+n), {Ar.High.run(q, n, s, fs) == o : Nt.Res}), Sp.And(Sp.Le(2n+n, v), {Find.run(q, 2n+Nat.add(g, b), A.Dir.end(ds), n, s, fs) == o : Nt.Res})), h: Roomed(ds, max, n, s, r)) -> Roomed(ds, max, n, s, Room.run(1n+q, n, s, fs)):
  +end = A.Flat.end(f)
  +in2 = {L.lin([b, end, g], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (hi, Unit{}), {==}) : Sp.Le(2n+b, end)}
  roomed.of(ds, max, n, s, s, r, Room.run(1n+q, n, s, fs), As.moves.refl(s), h, +o => e => room.look(s, q, n, b, 2n+Nat.add(g, b), v, A.Dir.end(ds), f, fs, o, found, hf, in8, c, fn,
    Ft.near(2n+Nat.add(n, b), end, c, far.sum(n, b, end, U32.to_nat(Sp.Ask.most()), ask, in2)), i0, i2, i3, i6, K.le.trans(1n, 8n, b, {==}, low), hi, Ar.flat.end(f, ds, max, flat),
    L.lin([n, g, b], L.P{L.C{1n}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (lt, Unit{}), {==}), goes(o, e)))

def room.in(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Room.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +fn: {Nt.Nat.fits(2n+n) == True{} : Bool}, +in8: Sp.Le(8n, A.Flat.end(f)),
  +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}), +v: Nat, +i6: A.Is(Nt.Flat.ws(f), 6n, Nt.Wd.num{v}), +b: Nat, +g: Nat, +has: A.Dir.has(ds, b, A.Gap{g}), +i2: A.Is(Nt.Flat.ws(f), 2n, Nt.Wd.num{b}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(g, b)}),
  +low: Sp.Le(8n, b), +hi: Sp.Le(2n+Nat.add(g, b), A.Flat.end(f)), cmp: Sp.Alt(Sp.Le(n, g), Sp.Le(1n+g, n)), big: Sp.Alt(Sp.Le(2n+n, v), Sp.Le(1n+v, 2n+n))) -> Roomed(ds, max, n, s, Room.run(1n+q, n, s, fs)):
  match cmp big:
    case Inl{+le} _:
      +end = A.Flat.end(f)
      +e2 = Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf)
      +y = {2n+Nat.add(g, b) : Nat}
      +d = Nat.sub(g, n)
      +ge = Equal.sym(Nat, Nat.add(d, n), g, Ss.gap(n, g, le))
      +up = {L.lin([n, g, b], L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==}) : Sp.Le(2n+Nat.add(n, b), y)}
      +nb = {K.le.trans(Nat.add(n, b), 2n+Nat.add(n, b), end, L.le.up(2n, Nat.add(n, b)), K.le.trans(2n+Nat.add(n, b), y, end, up, hi)) : Sp.Le(Nat.add(n, b), end)}
      (Nt.Wd.num{b}, (s, (room.here(s, q, n, b, y, f, fs, found, hf, K.le.trans(4n, 8n, end, {==}, in8), fn, Ft.below(2n+Nat.add(n, b), end, c, K.le.trans(2n+Nat.add(n, b), y, end, up, hi)), i2, i3, up), (As.moves.refl(s), ((%e2 : A.Flat.is(_, ds, max); flat),
        Inr{(b, ({==}, ((%e2 : Af.Place(ds, Nt.Flat.ws(_), n, b); Inr{(d, ((%ge : A.Dir.has(ds, b, A.Gap{_}); has), (i2, (%ge : A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(_, b)}); i3))))}), (%e2 : Sp.Le(Nat.add(n, b), A.Flat.end(_)); nb))))})))))
    case Inr{+lt} Inl{+ge}:
      room.go(q, n, ds, max, s, f, fs, found, hf, flat, c, fn, in8, ask, i0, v, i6, b, g, i2, i3, low, hi, lt, Find.run(q, 2n+Nat.add(g, b), A.Dir.end(ds), n, s, fs), +o => h => Inr{(ge, h)},
        find.run(q, 2n+Nat.add(g, b), ds, max, n, s, f, fs, room.find(fs, found), most, ask, fn, hf, hm, flat, has.bound(ds, b, A.Gap{g}, has),
          L.lin([max, A.Dir.end(ds), q, b, Nt.Flat.pages(f), g], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.P{L.C{2n}, L.P{L.V{5n}, L.V{3n}}}}, L.V{4n}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}, L.F{L.C{8n}, L.V{3n}}], (steps, (low, Unit{})), {==})))
    case Inr{+lt} Inr{+less}:
      room.go(q, n, ds, max, s, f, fs, found, hf, flat, c, fn, in8, ask, i0, v, i6, b, g, i2, i3, low, hi, lt, Ar.High.run(q, n, s, fs), +o => h => Inl{(less, h)},
        high.roomed(ds, max, n, s, Ar.High.run(q, n, s, fs), Ar.high.run(q, n, ds, max, fs, find.high(fs, room.find(fs, found)), most, ask, s, f, hf, hm, flat, high.steps(max, A.Dir.end(ds), q, Nt.Flat.pages(f), Am.end.low(ds), steps))))

def room.at(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Room.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q), +w0: A.Ends.at(ds, Nt.Flat.ws(f)), n6: A.Num.at(Nt.Flat.ws(f), 6n), gap: A.Gap.at(ds, Nt.Flat.ws(f))) -> Roomed(ds, max, n, s, Room.run(1n+q, n, s, fs)):
  match n6 gap:
    case _ Inl{Tuple{+i2, i3a}}:
      +i3 = {i3a : A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{0n})}
      +c = As.flat.cap(f, ds, max, most, flat)
      +in8 = {K.le.trans(8n, A.Dir.end(ds), A.Flat.end(f), Am.end.low(ds), Ar.flat.end(f, ds, max, flat)) : Sp.Le(8n, A.Flat.end(f))}
      +hr = Ar.High.run(q, n, s, fs)
      roomed.of(ds, max, n, s, s, hr, Room.run(1n+q, n, s, fs), As.moves.refl(s), high.roomed(ds, max, n, s, hr, Ar.high.run(q, n, ds, max, fs, find.high(fs, room.find(fs, found)), most, ask, s, f, hf, hm, flat, high.steps(max, A.Dir.end(ds), q, Nt.Flat.pages(f), Am.end.low(ds), steps))),
        +o => h => room.none(s, q, n, f, fs, o, found, hf, K.le.trans(4n, 8n, A.Flat.end(f), {==}, in8), two.fits(n, A.Flat.end(f), c, ask, in8), i2, i3, h))
    case Tuple{+v, Tuple{+i6, _}} Inr{Tuple{+b, Tuple{+g, Tuple{+has, Tuple{+i2, i3a}}}}}:
      +i3 = {i3a : A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(g, b)})}
      +c = As.flat.cap(f, ds, max, most, flat)
      +end = A.Flat.end(f)
      +in8 = {K.le.trans(8n, A.Dir.end(ds), end, Am.end.low(ds), Ar.flat.end(f, ds, max, flat)) : Sp.Le(8n, end)}
      room.in(q, n, ds, max, s, f, fs, found, most, ask, hf, hm, flat, steps, c, two.fits(n, end, c, ask, in8), in8, Ase.zero.word(ds, Nt.Flat.ws(f), b, A.Gap{g}, has, w0), v, i6, b, g, has, i2, i3,
        bound.low(ds, b, has.start(ds, b, A.Gap{g}, has)), K.le.trans(2n+Nat.add(g, b), A.Dir.end(ds), end, Ad.has.low(ds, b, A.Gap{g}, has), Ar.flat.end(f, ds, max, flat)), M.le.or(n, g), M.le.or(2n+n, v))

def room.split(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Room.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q), +flat: A.Flat.is(f, ds, max)) -> Roomed(ds, max, n, s, Room.run(1n+q, n, s, fs)):
  (_, ((+w0, (gap, (_, (_, n6)))), _)) = flat
  room.at(q, n, ds, max, s, f, fs, found, most, ask, hf, hm, flat, steps, w0, n6, gap)

# LAW: Rt.array.room finds a place for n words, or there is no memory for them
def room.run(k: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Room.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +s: Nt.State, +f: Nt.Wd,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), k)) -> Roomed(ds, max, n, s, Room.run(k, n, s, fs)):
  match k:
    case 0n:
      K.ff(Roomed(ds, max, n, s, Room.run(0n, n, s, fs)), L.lin([max, A.Dir.end(ds)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{0n}}, L.F{L.C{8n}, L.V{1n}}], (steps, (Am.end.low(ds), Unit{})), {==}))
    case 1n+(+q):
      room.split(q, n, ds, max, s, f, fs, found, most, ask, hf, hm, steps, flat)

# Two blocks
# ----------

def Two(+x: A.Blk, +b: Nat, +y: A.Blk, +c: Nat) -> Data:
  Sp.Alt(Sp.Le(Nat.add(A.Blk.size(x), b), c), Sp.Alt(Sp.Le(Nat.add(A.Blk.size(y), c), b), {y == x : A.Blk}))

def has.two(ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +c: Nat, +y: A.Blk, h: A.Dir.has(ds, b, x), i: A.Dir.has(ds, c, y)) -> Two(x, b, y, c):
  match ds h i:
    case Nil{} e _:
      Empty.absurd(Two(x, b, y, c), e)
    case Con{+z, +rest} Inl{Tuple{_, g}} Inl{Tuple{_, g2}}:
      Inr{Inr{Equal.trans(A.Blk, y, z, x, Equal.sym(A.Blk, z, y, g2), g)}}
    case Con{+z, +rest} Inl{Tuple{e, _}} Inr{i}:
      Inr{Inl{(%e : Sp.Le(Nat.add(A.Blk.size(y), c), _); Ad.has.low(rest, c, y, i))}}
    case Con{+z, +rest} Inr{h} Inl{Tuple{e, _}}:
      Inl{(%e : Sp.Le(Nat.add(A.Blk.size(x), b), _); Ad.has.low(rest, b, x, h))}
    case Con{+z, +rest} Inr{h} Inr{i}:
      has.two(rest, b, x, c, y, h, i)

def two.apart(+x: A.Blk, +b: Nat, +d: Nat, +m: Nat, +c: Nat, +a: Nat, +ea: List<&2, A.El>, at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, h: Two(x, b, A.Gap{Nat.add(d, m)}, c)) -> Af.Apart(x, b, 2n+c, Nat.add(m, c)):
  match h:
    case Inl{l}:
      Inl{K.le.trans(Nat.add(A.Blk.size(x), b), c, 2n+c, l, L.le.up(2n, c))}
    case Inr{Inl{l0}}:
      +l = {l0 : Sp.Le(2n+Nat.add(Nat.add(d, m), c), b)}
      Inr{L.lin([m, c, d, b], L.P{L.V{0n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, L.V{3n}}], (l, Unit{}), {==})}
    case Inr{Inr{e}}:
      Ad.gap.sees(Af.Apart(x, b, 2n+c, Nat.add(m, c)), x, b, a, ea, (%e : {A.Blk.is_gap(_) == True{} : Bool}; {==}), at)

# LAW: a new block is apart from the ones that hold elements
def place.apart(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +m: Nat, +c: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +a: Nat, +ea: List<&2, A.El>, from: Af.Source(ds, t, b, x, a, ea), h: Af.Place(ds, ws, m, c)) -> Af.Apart(x, b, 2n+c, Nat.add(m, c)):
  match from h:
    case Tuple{has, _} Inl{e}:
      Inl{K.le.trans(Nat.add(A.Blk.size(x), b), c, 2n+c, (%e : Sp.Le(Nat.add(A.Blk.size(x), b), _); Ad.has.low(ds, b, x, has)), L.le.up(2n, c))}
    case Tuple{has, Tuple{_, at}} Inr{Tuple{+d, Tuple{has2, _}}}:
      two.apart(x, b, d, m, c, a, ea, at, has.two(ds, b, x, c, A.Gap{Nat.add(d, m)}, has, has2))
