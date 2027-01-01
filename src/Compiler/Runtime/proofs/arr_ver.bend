# arrays: a new version of a block, and its entry in the log
# ==========================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_push.bend as Au
import ./arr_dir.bend as Ad
import ./arr_num.bend as An
import ./arr_state.bend as As
import ./arr_row.bend as Aw
import ./arr_fill.bend as Af
import ./arr_room.bend as Ar
import ./arr_take.bend as Ak
import ./arr_log.bend as Alo

# One block changes
# -----------------

def swap.other(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +x: A.Blk, +y: A.Blk, +sz: {A.Blk.size(x) == A.Blk.size(y) : Nat}, +d: Nat, +z: A.Blk, ne: {x == z : A.Blk} -> Empty, h: Ad.Swap(ds, xs, b, x, y), has: A.Dir.has(ds, d, z)) -> A.Dir.has(xs, d, z):
  match ds xs h has:
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{e, Tuple{_, Tuple{e1, _}}}} Inl{Tuple{_, g}}:
      Empty.absurd(A.Dir.has(Con{y0, more}, d, z), ne(Equal.trans(A.Blk, x, x0, z, Equal.sym(A.Blk, x0, x, e1), g)))
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{e, _}} Inr{g}:
      Inr{(%e : A.Dir.has(_, d, z); g)}
    case Con{+x0, +rest} Con{+y0, +more} Inr{Tuple{e, sw}} Inl{Tuple{g1, g}}:
      Inl{(Equal.trans(Nat, A.Dir.end(more), A.Dir.end(rest), d, Equal.sym(Nat, A.Dir.end(rest), A.Dir.end(more), Ad.swap.end(rest, more, b, x, y, sz, sw)), g1), Equal.trans(A.Blk, y0, x0, z, Equal.sym(A.Blk, x0, y0, e), g))}
    case Con{+x0, +rest} Con{+y0, +more} Inr{Tuple{e, sw}} Inr{g}:
      Inr{swap.other(rest, more, b, x, y, sz, d, z, ne, sw, g)}
    case Nil{} +xs0 e _:
      Empty.absurd(A.Dir.has(xs0, d, z), e)
    case Con{_, _} Nil{} e _:
      Empty.absurd(Empty, e)

def linked.at(zs: List<&2, A.Blk>, +ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, l: A.Dir.linked(zs, ds), has: A.Dir.has(zs, b, x)) -> A.Blk.linked(x, b, ds):
  match zs l has:
    case Nil{} _ e:
      Empty.absurd(A.Blk.linked(x, b, ds), e)
    case Con{+x0, +rest} Tuple{l0, _} Inl{Tuple{e, g}}:
      %e : A.Blk.linked(x, _, ds)
      %g : A.Blk.linked(_, A.Dir.end(rest), ds)
      l0
    case Con{_, +rest} Tuple{_, more} Inr{g}:
      linked.at(rest, ds, b, x, more, g)

# the memory g is f with the writes ps in the block at b, which was x and is y
def swap.flat(+f: Nt.Wd, +g: Nt.Wd, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +max: Nat, +ps: List<&2, Am.Put>, +b: Nat, +x: A.Blk, +y: A.Blk, +sz: {A.Blk.size(x) == A.Blk.size(y) : Nat}, +has: Aw.Has(f, ps, g), +low: Sp.Le(8n, b), +ins: Au.Inside(ps, b, Nat.add(A.Blk.size(x), b)), +hx: A.Dir.has(ds, b, x), +af: A.Blk.after(x, y, b),
  +sw: Ad.Swap(ds, xs, b, x, y), +in: A.Dir.in(xs, Am.Puts(ps, Nt.Flat.ws(f))), +link: A.Dir.linked(xs, xs), +few: Sp.Le(A.Dir.vers(xs), A.Dir.ents(xs)), h: A.Flat.is(f, ds, max)) -> A.Flat.is(g, xs, max):
  (ew, ep) = has
  (_, ((w0, rest), (w1, (end, (one, le))))) = h
  +ws = Nt.Flat.ws(f)
  +hi = Nat.add(A.Blk.size(x), b)
  +bl = {Ad.swap.blks(ds, xs, b, x, y, af, sw) : A.Blks.after(ds, xs)}
  +e = {Ad.swap.end(ds, xs, b, x, y, sz, sw) : {A.Dir.end(ds) == A.Dir.end(xs) : Nat}}
  +o0 = {Au.out.below(ps, b, hi, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), ins) : Am.Out(ps, 0n, 1n)}
  Af.is.of(g, xs, max, Am.Puts(ps, ws), Nt.Flat.pages(f), ew, ep, (in, ((Inr{(%e : A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{_}); Am.is.out(ps, ws, 0n, 1n, 0n, Nt.Wd.num{A.Dir.end(ds)}, {==}, {==}, o0, Ak.zero.word(ds, ws, b, x, hx, w0)))},
      Af.rest.stay(ds, xs, ws, ps, Au.out.below(ps, b, hi, 0n, 8n, low, ins), +c => +n => h0 => Ad.blks.gap(ds, xs, c, n, bl, h0), l => (Ad.chunk.up(ds, xs, Am.Puts(ps, ws), Ad.after.blks(ds, xs, bl), K.p2.fst(A.Chunk.at(ds, Am.Puts(ps, ws)), Sp.And(A.Dir.linked(ds, ds), Sp.Le(A.Dir.vers(ds), A.Dir.ents(ds))), l)), (link, few)), rest)),
    (Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, Au.out.below(ps, b, hi, 1n, 2n, K.le.trans(2n, 8n, b, {==}, low), ins), w1), ((%e : Sp.Le(_, A.Flat.end(f)); end), (one, le))))))

# The entry
# ---------

# the log has the version e at q, more than the blocks have
def Entered(+ds: List<&2, A.Blk>, +g: Nt.Wd, +max: Nat, +b: Nat, +z: A.Blk, +q: Nat, +e: A.Ent) -> Data:
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(g, xs, max), Sp.And(A.Dir.after(ds, xs), Sp.And(A.Dir.has(xs, b, z), Sp.And(A.Dir.logs(xs, q, e), Sp.Le(1n+A.Dir.vers(xs), A.Dir.ents(xs)))))))

def flat.log(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Log.is(ds, Nt.Flat.ws(f)):
  (_, ((_, (_, (_, (a, _)))), _)) = h
  a

def flat.dir(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  (a, _) = h
  a

def not.blk(+n: Nat, +vs: List<&2, A.Ent>, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, e: {A.Log{n, vs} == A.Blk{t, k, es, us} : A.Blk}) -> Empty:
  K.ft(Empty, Equal.cong(A.Blk, Bool, x => Ad.Log.no(x), A.Log{n, vs}, A.Blk{t, k, es, us}, e))

def enter.go(+f: Nt.Wd, +g: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +e: A.Ent, +has: Aw.Has(f, Au.Logged(c, e, A.Ents.end(vs, c)), g), +hc: A.Dir.has(ds, c, A.Log{m, vs}), +hb: A.Dir.has(ds, b, A.Blk{t, k, es, us}),
  +room: Sp.Le(Nat.add(A.Ent.size(e), A.Ents.end(vs, c)), 3n+Nat.add(m, c)), +flat: A.Flat.is(f, ds, max), l: A.Log.is(ds, Nt.Flat.ws(f)), h: Ad.Changed(ds, Am.Puts(Au.Logged(c, e, A.Ents.end(vs, c)), Nt.Flat.ws(f)), c, A.Log{m, vs}, A.Log{m, Con{e, vs}})) -> Entered(ds, g, max, b, A.Blk{t, k, es, us}, A.Ents.end(vs, c), e):
  (_, (link0, few0)) = l
  (+xs, (+in, +sw)) = h
  +link = {link0 : A.Dir.linked(ds, ds)}
  +few = {few0 : Sp.Le(A.Dir.vers(ds), A.Dir.ents(ds))}
  +x = {A.Log{m, vs} : A.Blk}
  +y = {A.Log{m, Con{e, vs}} : A.Blk}
  +q = A.Ents.end(vs, c)
  +af = {({==}, Inr{K.p2.snd({m == m : Nat}, A.Ents.after(vs, vs), Ad.blk.refl(A.Log{m, vs}, c))}) : A.Blk.after(x, y, c)}
  +da = {Ad.after.blks(ds, xs, Ad.swap.blks(ds, xs, c, x, y, af, sw)) : A.Dir.after(ds, xs)}
  +lx = {Ad.swap.linked(ds, xs, c, x, y, xs, {==}, Unit{}, sw, Ad.linked.up(ds, ds, xs, da, link)) : A.Dir.linked(xs, xs)}
  +n = A.Ents.len(vs)
  +v0 = A.Dir.vers(ds)
  +v1 = A.Dir.vers(xs)
  +e0 = A.Dir.ents(ds)
  +e1 = A.Dir.ents(xs)
  +hv = {L.eq.le(v1, v0, Ad.swap.vers(ds, xs, c, x, y, sw)) : Sp.Le(v1, v0)}
  +he = {L.eq.le(1n+Nat.add(n, e0), Nat.add(n, e1), Equal.sym(Nat, Nat.add(n, e1), 1n+Nat.add(n, e0), Ad.swap.ents(ds, xs, c, x, y, sw))) : Sp.Le(1n+Nat.add(n, e0), Nat.add(n, e1))}
  +more = {L.le([v0, v1, e0, e1, n], [L.F{L.V{1n}, L.V{0n}}, L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{4n}, L.V{2n}}}, L.P{L.V{4n}, L.V{3n}}}], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, (hv, (few, (he, {==})))) : Sp.Le(1n+v1, e1)}
  (xs, (swap.flat(f, g, ds, xs, max, Au.Logged(c, e, q), c, x, y, {==}, has, Al.has.from(ds, c, x, hc), Au.logged.inside(c, m, e, q, Am.ents.low(vs, c), L.le([A.Ent.size(e), q, m, c], [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}, (room, {==}))), hc, af, sw, in, lx, L.le([v1, e1], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (more, {==})), flat),
    (da, (swap.other(ds, xs, c, x, y, {==}, b, A.Blk{t, k, es, us}, e => not.blk(m, vs, t, k, es, us, e), sw, hb), ((c, (m, (Con{e, vs}, (Ad.swap.has(ds, xs, c, x, y, sw), Inl{({==}, {==})})))), more)))))

# LAW: the words of an entry in the free room of a chunk give one more version of the log
def ents.fine(e: A.Ent, +vs: List<&2, A.Ent>, h: A.Ents.fine([e]), g: A.Ents.fine(vs)) -> A.Ents.fine(Con{e, vs}):
  match e h:
    case A.Ent{+t, +b, +p, +j, +w} Tuple{l, _}:
      (l, g)

def log.fine(+m: Nat, +c: Nat, +vs: List<&2, A.Ent>, h: A.Blk.fine(A.Log{m, vs}, c)) -> A.Ents.fine(vs):
  (_, a) = h
  a

def enter.flat(+f: Nt.Wd, +g: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +e: A.Ent, +has: Aw.Has(f, Au.Logged(c, e, A.Ents.end(vs, c)), g), +hc: A.Dir.has(ds, c, A.Log{m, vs}), +hb: A.Dir.has(ds, b, A.Blk{t, k, es, us}),
  +room: Sp.Le(Nat.add(A.Ent.size(e), A.Ents.end(vs, c)), 3n+Nat.add(m, c)), +fit: A.Ents.fine([e]), +flat: A.Flat.is(f, ds, max)) -> Entered(ds, g, max, b, A.Blk{t, k, es, us}, A.Ents.end(vs, c), e):
  +x = {A.Log{m, vs} : A.Blk}
  +ws = Nt.Flat.ws(f)
  +q = A.Ents.end(vs, c)
  +in = {flat.dir(f, ds, max, flat) : A.Dir.in(ds, ws)}
  +is0 = {Al.dir.block(ds, ws, c, x, in, hc) : Al.Block.is(x, c, ws, A.Dir.end(ds))}
  +bi = {K.p2.snd(A.Blk.fine(x, c), A.Blk.in(x, ws, c), K.p2.fst(Sp.And(A.Blk.fine(x, c), A.Blk.in(x, ws, c)), Sp.And(Sp.Le(8n, c), Sp.Le(Nat.add(A.Blk.size(x), c), A.Dir.end(ds))), is0)) : A.Blk.in(x, ws, c)}
  enter.go(f, g, ds, max, c, m, vs, b, t, k, es, us, e, has, hc, hb, room, flat, flat.log(f, ds, max, flat),
    Ad.dir.push(ds, ws, Au.Logged(c, e, q), c, x, A.Log{m, Con{e, vs}}, {==}, Au.logged.inside(c, m, e, q, Am.ents.low(vs, c), room), (room, ents.fine(e, vs, fit, log.fine(m, c, vs, K.p2.fst(A.Blk.fine(x, c), A.Blk.in(x, ws, c), K.p2.fst(Sp.And(A.Blk.fine(x, c), A.Blk.in(x, ws, c)), Sp.And(Sp.Le(8n, c), Sp.Le(Nat.add(A.Blk.size(x), c), A.Dir.end(ds))), is0))))), Au.log.push(c, m, vs, e, ws, bi), in, hc))

# The block
# ---------

# the block at b is y
def Newest(+ds: List<&2, A.Blk>, +g: Nt.Wd, +max: Nat, +b: Nat, +y: A.Blk) -> Data:
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(g, xs, max), Sp.And(A.Dir.after(ds, xs), A.Dir.has(xs, b, y))))

def newer.go(+f: Nt.Wd, +g: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +q: Nat, +j: Nat, +w: A.Row(), +v: A.Row(), +has: Aw.Has(f, Au.Newer(A.Sh.r(t), b, j, v, q), g), +hb: A.Dir.has(ds, b, A.Blk{t, k, es, us}), +ins: Au.Inside(Au.Newer(A.Sh.r(t), b, j, v, q), b, Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(k)), b)),
  +af: A.Blk.after(A.Blk{t, k, es, us}, Au.Pushed(t, k, es, us, q, j, w, v), b), +logs: A.Dir.logs(ds, q, A.Ent{t, b, A.Olds.top(us, 2n+b), j, w}), +more: Sp.Le(1n+A.Dir.vers(ds), A.Dir.ents(ds)), +flat: A.Flat.is(f, ds, max), l: A.Log.is(ds, Nt.Flat.ws(f)),
  h: Ad.Changed(ds, Am.Puts(Au.Newer(A.Sh.r(t), b, j, v, q), Nt.Flat.ws(f)), b, A.Blk{t, k, es, us}, Au.Pushed(t, k, es, us, q, j, w, v))) -> Newest(ds, g, max, b, Au.Pushed(t, k, es, us, q, j, w, v)):
  (_, (+link, _)) = l
  (+xs, (+in, +sw)) = h
  +x = {A.Blk{t, k, es, us} : A.Blk}
  +y = {Au.Pushed(t, k, es, us, q, j, w, v) : A.Blk}
  +da = {Ad.after.blks(ds, xs, Ad.swap.blks(ds, xs, b, x, y, af, sw)) : A.Dir.after(ds, xs)}
  +lk = {(Ad.logs.up(ds, xs, q, A.Ent{t, b, A.Olds.top(us, 2n+b), j, w}, da, logs), Ad.olds.up(t, us, b, ds, xs, da, linked.at(ds, ds, b, x, link, hb))) : A.Blk.linked(y, b, xs)}
  +lx = {Ad.swap.linked(ds, xs, b, x, y, xs, {==}, lk, sw, Ad.linked.up(ds, ds, xs, da, link)) : A.Dir.linked(xs, xs)}
  +n = A.Olds.len(us)
  +v0 = A.Dir.vers(ds)
  +v1 = A.Dir.vers(xs)
  +e0 = A.Dir.ents(ds)
  +e1 = A.Dir.ents(xs)
  +hv = {L.eq.le(Nat.add(n, v1), 1n+Nat.add(n, v0), Ad.swap.vers(ds, xs, b, x, y, sw)) : Sp.Le(Nat.add(n, v1), 1n+Nat.add(n, v0))}
  +he = {L.eq.le(e0, e1, Equal.sym(Nat, e1, e0, Ad.swap.ents(ds, xs, b, x, y, sw))) : Sp.Le(e0, e1)}
  (xs, (swap.flat(f, g, ds, xs, max, Au.Newer(A.Sh.r(t), b, j, v, q), b, x, y, {==}, has, Al.has.from(ds, b, x, hb), ins, hb, af, sw, in, lx, L.le([v0, v1, e0, e1, n], [L.F{L.P{L.V{4n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{4n}, L.V{0n}}}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], L.V{1n}, L.V{3n}, (hv, (more, (he, {==})))), flat), (da, Ad.swap.has(ds, xs, b, x, y, sw))))

# LAW: the fields v in place of the element j, and the address q of an entry of the log at the
# head: the block has the version q
def newer.flat(+f: Nt.Wd, +g: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +q: Nat, +j: Nat, +w: A.Row(), +v: A.Row(), +has: Aw.Has(f, Au.Newer(A.Sh.r(t), b, j, v, q), g), +hb: A.Dir.has(ds, b, A.Blk{t, k, es, us}), +rv: A.Row.is(A.Sh.r(t), v), +get: {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}, +lt: Sp.Le(1n+j, Nt.Flat.size(k)),
  +new: A.Olds.fresh(q, us, 2n+b), +logs: A.Dir.logs(ds, q, A.Ent{t, b, A.Olds.top(us, 2n+b), j, w}), +more: Sp.Le(1n+A.Dir.vers(ds), A.Dir.ents(ds)), +flat: A.Flat.is(f, ds, max)) -> Newest(ds, g, max, b, Au.Pushed(t, k, es, us, q, j, w, v)):
  +x = {A.Blk{t, k, es, us} : A.Blk}
  +r = A.Sh.r(t)
  +ws = Nt.Flat.ws(f)
  +ps = Au.Newer(r, b, j, v, q)
  +in = {flat.dir(f, ds, max, flat) : A.Dir.in(ds, ws)}
  +is0 = {Al.dir.block(ds, ws, b, x, in, hb) : Al.Block.is(x, b, ws, A.Dir.end(ds))}
  +both = {K.p2.fst(Sp.And(A.Blk.fine(x, b), A.Blk.in(x, ws, b)), Sp.And(Sp.Le(8n, b), Sp.Le(Nat.add(A.Blk.size(x), b), A.Dir.end(ds))), is0) : Sp.And(A.Blk.fine(x, b), A.Blk.in(x, ws, b))}
  +fi = {K.p2.fst(A.Blk.fine(x, b), A.Blk.in(x, ws, b), both) : A.Blk.fine(x, b)}
  +fe = {K.p2.fst(A.Els.fine(r, es), A.Olds.fine(r, us), K.p2.snd(A.Blk.fits(x), Sp.And(A.Els.fine(r, es), A.Olds.fine(r, us)), fi)) : A.Els.fine(r, es)}
  +ins = {Au.newer.inside(r, b, Nt.Flat.size(k), j, v, q, K.p2.fst({List.length(&2, Nt.Wd, v) == r : Nat}, A.Row.fine(v), rv), lt) : Au.Inside(ps, b, Nat.add(A.Block.size(r, Nt.Flat.size(k)), b))}
  newer.go(f, g, ds, max, b, t, k, es, us, q, j, w, v, has, hb, ins, Ad.after.push(t, k, es, us, q, j, w, v, b, get, new), logs, more, flat, flat.log(f, ds, max, flat),
    Ad.dir.push(ds, ws, ps, b, x, Au.Pushed(t, k, es, us, q, j, w, v), {==}, ins, Ad.fine.push(t, k, es, us, b, q, j, w, v, rv, get, fi), Au.blk.push(t, k, es, us, q, j, w, v, b, ws, rv, fe, K.p2.snd(A.Blk.fine(x, b), A.Blk.in(x, ws, b), both)), in, hb))
