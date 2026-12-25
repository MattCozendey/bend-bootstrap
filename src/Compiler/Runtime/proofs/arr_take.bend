# arrays: Rt.array.take
# =====================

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
import ./gc_copy.bend as Gc
import ./gc_start.bend as St
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_push.bend as Au
import ./arr_dir.bend as Ad
import ./arr_state.bend as As
import ./arr_fill.bend as Af

# A new block at the start of a gap
# ---------------------------------

# xs is ds with the block y and a gap of 2 + c words in place of the gap of 2 + n words at b
def Split(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +y: A.Blk, +c: Nat, +n: Nat) -> Data:
  match ds xs:
    case Con{+x0, +rest} Con{+y0, +more}:
      Sp.Alt(Sp.And({x0 == A.Gap{n} : A.Blk}, Sp.And({y0 == A.Gap{c} : A.Blk}, {more == Con{y, rest} : List<&2, A.Blk>})), Sp.And({x0 == y0 : A.Blk}, Sp.And({A.Dir.end(rest) == A.Dir.end(more) : Nat}, Split(rest, more, b, y, c, n))))
    case _ _:
      Empty

def split.linked(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +y: A.Blk, +c: Nat, +n: Nat, +zs: List<&2, A.Blk>, new: @+a: Nat -> A.Blk.linked(y, a, zs), h: Split(ds, xs, b, y, c, n), l: A.Dir.linked(ds, zs)) -> A.Dir.linked(xs, zs):
  match ds xs h l:
    case Nil{} +xs0 e _:
      Empty.absurd(A.Dir.linked(xs0, zs), e)
    case Con{_, _} Nil{} _ _:
      Unit{}
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{_, Tuple{g, e}}} Tuple{_, m}:
      ((%Equal.sym(A.Blk, y0, A.Gap{c}, g) : A.Blk.linked(_, A.Dir.end(more), zs); Unit{}), (%Equal.sym(List<&2, A.Blk>, more, Con{y, rest}, e) : A.Dir.linked(_, zs); (new(A.Dir.end(rest)), m)))
    case Con{+x0, +rest} Con{+y0, +more} Inr{Tuple{g, Tuple{e, more2}}} Tuple{k, m}:
      ((%e : A.Blk.linked(y0, _, zs); %g : A.Blk.linked(_, A.Dir.end(rest), zs); k), split.linked(rest, more, b, y, c, n, zs, new, more2, m))

def split.vers(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +y: A.Blk, +c: Nat, +n: Nat, +none: {A.Blk.vers(y) == 0n : Nat}, h: Split(ds, xs, b, y, c, n)) -> {A.Dir.vers(ds) == A.Dir.vers(xs) : Nat}:
  match ds xs h:
    case Nil{} +xs0 e:
      Empty.absurd({0n == A.Dir.vers(xs0) : Nat}, e)
    case Con{+x0, +rest} Nil{} e:
      Empty.absurd({A.Dir.vers(Con{x0, rest}) == 0n : Nat}, e)
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{g, Tuple{i, e}}}:
      %Equal.sym(A.Blk, x0, A.Gap{n}, g) : {Nat.add(A.Blk.vers(_), A.Dir.vers(rest)) == Nat.add(A.Blk.vers(y0), A.Dir.vers(more)) : Nat}
      %Equal.sym(A.Blk, y0, A.Gap{c}, i) : {A.Dir.vers(rest) == Nat.add(A.Blk.vers(_), A.Dir.vers(more)) : Nat}
      %Equal.sym(List<&2, A.Blk>, more, Con{y, rest}, e) : {A.Dir.vers(rest) == A.Dir.vers(_) : Nat}
      %Equal.sym(Nat, A.Blk.vers(y), 0n, none) : {A.Dir.vers(rest) == Nat.add(_, A.Dir.vers(rest)) : Nat}
      {==}
    case Con{+x0, +rest} Con{+y0, +more} Inr{Tuple{g, Tuple{_, more2}}}:
      %g : {Nat.add(A.Blk.vers(x0), A.Dir.vers(rest)) == Nat.add(A.Blk.vers(_), A.Dir.vers(more)) : Nat}
      %split.vers(rest, more, b, y, c, n, none, more2) : {Nat.add(A.Blk.vers(x0), A.Dir.vers(rest)) == Nat.add(A.Blk.vers(x0), _) : Nat}
      {==}

def split.ents(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +y: A.Blk, +c: Nat, +n: Nat, h: Split(ds, xs, b, y, c, n)) -> Sp.Le(A.Dir.ents(ds), A.Dir.ents(xs)):
  match ds xs h:
    case Nil{} +xs0 e:
      Empty.absurd(Sp.Le(0n, A.Dir.ents(xs0)), e)
    case Con{+x0, +rest} Nil{} e:
      Empty.absurd(Sp.Le(A.Dir.ents(Con{x0, rest}), 0n), e)
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{g, Tuple{i, e}}}:
      %Equal.sym(A.Blk, x0, A.Gap{n}, g) : Sp.Le(Nat.add(A.Blk.logs(_), A.Dir.ents(rest)), Nat.add(A.Blk.logs(y0), A.Dir.ents(more)))
      %Equal.sym(A.Blk, y0, A.Gap{c}, i) : Sp.Le(A.Dir.ents(rest), Nat.add(A.Blk.logs(_), A.Dir.ents(more)))
      %Equal.sym(List<&2, A.Blk>, more, Con{y, rest}, e) : Sp.Le(A.Dir.ents(rest), A.Dir.ents(_))
      L.le.up(A.Blk.logs(y), A.Dir.ents(rest))
    case Con{+x0, +rest} Con{+y0, +more} Inr{Tuple{g, Tuple{_, more2}}}:
      %g : Sp.Le(Nat.add(A.Blk.logs(x0), A.Dir.ents(rest)), Nat.add(A.Blk.logs(_), A.Dir.ents(more)))
      L.lin([A.Blk.logs(x0), A.Dir.ents(rest), A.Dir.ents(more)], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.V{1n}, L.V{2n}}], (split.ents(rest, more, b, y, c, n, more2), Unit{}), {==})

# the block x is new in xs, at b
def Added(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, +c: Nat, +n: Nat, +xs: List<&2, A.Blk>) -> Data:
  Sp.And(A.Dir.in(xs, ws), Sp.And({A.Dir.end(xs) == A.Dir.end(ds) : Nat}, Sp.And(A.Dir.has(xs, b, x), Sp.And(A.Dir.has(xs, Nat.add(A.Blk.size(x), b), A.Gap{c}), Sp.And(Split(ds, xs, b, x, c, n), A.Dir.after(ds, xs))))))

def added.up(+y: A.Blk, +rest: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, +c: Nat, +n: Nat, fine: A.Blk.fine(y, A.Dir.end(rest)), in: A.Blk.in(y, ws, A.Dir.end(rest)), h: Hp.Ex(List<&2, A.Blk>, xs => Added(rest, ws, b, x, c, n, xs))) -> Hp.Ex(List<&2, A.Blk>, xs => Added(Con{y, rest}, ws, b, x, c, n, xs)):
  (+xs, (d, (+e, (has, (gap, (sp, af)))))) = h
  +e2 = Equal.sym(Nat, A.Dir.end(xs), A.Dir.end(rest), e)
  (Con{y, xs}, (((((%e2 : A.Blk.fine(y, _); fine), (%e2 : A.Blk.in(y, ws, _); in)), d), (Equal.cong(Nat, Nat, z => Nat.add(A.Blk.size(y), z), A.Dir.end(xs), A.Dir.end(rest), e), (Inr{has}, (Inr{gap}, (Inr{({==}, (e2, sp))},
    (Inr{(y, (Inl{(e, {==})}, Ad.blk.refl(y, A.Dir.end(rest))))}, Ad.after.new(rest, y, xs, af)))))))))

# LAW: a new block at the start of a gap leaves a smaller gap, and all other blocks stay
def gap.split(ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +top: Nat, +b: Nat, +x: A.Blk, +c: Nat, +n: Nat, +size: {2n+Nat.add(c, A.Blk.size(x)) == 2n+n : Nat}, +hi: Sp.Le(A.Dir.end(ds), top), +low: Am.Out(ps, 8n, b), +up: Am.Out(ps, 2n+Nat.add(n, b), top),
  fine: A.Blk.fine(x, b), new: A.Blk.in(x, Am.Puts(ps, ws), b), gap: A.Blk.in(A.Gap{c}, Am.Puts(ps, ws), Nat.add(A.Blk.size(x), b)), in: A.Dir.in(ds, ws), has: A.Dir.has(ds, b, A.Gap{n})) -> Hp.Ex(List<&2, A.Blk>, xs => Added(ds, Am.Puts(ps, ws), b, x, c, n, xs)):
  match ds in has:
    case Nil{} _ h:
      Empty.absurd(Hp.Ex(List<&2, A.Blk>, xs => Added(Nil{}, Am.Puts(ps, ws), b, x, c, n, xs)), h)
    case Con{+y, +rest} Tuple{_, more} Inl{Tuple{+e, g0}}:
      +g = {g0 : {y == A.Gap{n} : A.Blk}}
      +d = A.Dir.end(rest)
      +e2 = Equal.sym(Nat, d, b, e)
      +z = A.Blk.size(x)
      +ws2 = Am.Puts(ps, ws)
      (Con{A.Gap{c}, Con{x, rest}}, (((Unit{}, (%e2 : A.Blk.in(A.Gap{c}, ws2, Nat.add(z, _)); gap)), (((%e2 : A.Blk.fine(x, _); fine), (%e2 : A.Blk.in(x, ws2, _); new)), Am.dir.out(rest, ps, ws, (%e2 : Am.Out(ps, 8n, _); low), more))),
        ((%Equal.sym(A.Blk, y, A.Gap{n}, g) : {Nat.add(2n+c, Nat.add(z, d)) == Nat.add(A.Blk.size(_), d) : Nat}; %size : {Nat.add(2n+c, Nat.add(z, d)) == Nat.add(_, d) : Nat}; L.ring([c, z, d], L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, {==}, {==})),
          (Inr{Inl{(e, {==})}}, (Inl{(Equal.cong(Nat, Nat, q => Nat.add(z, q), d, b, e), {==})}, (Inl{(g, ({==}, {==}))},
            (Inl{(%Equal.sym(A.Blk, y, A.Gap{n}, g) : {A.Blk.is_gap(_) == True{} : Bool}; {==})}, Ad.after.new(rest, A.Gap{c}, Con{x, rest}, Ad.after.new(rest, x, rest, Ad.after.refl(rest))))))))))
    case Con{+y, +rest} Tuple{Tuple{+f, i}, more} Inr{+h}:
      +d = A.Dir.end(rest)
      +far = {Al.has.low(rest, b, A.Gap{n}, h) : Sp.Le(2n+Nat.add(n, b), d)}
      added.up(y, rest, Am.Puts(ps, ws), b, x, c, n, f, Am.blk.out(y, ps, ws, d, f, Am.out.less(ps, 2n+Nat.add(n, b), top, d, Nat.add(A.Blk.size(y), d), far, hi, up), i),
        gap.split(rest, ws, ps, top, b, x, c, n, size, K.le.trans(d, Nat.add(A.Blk.size(y), d), top, L.le.up(A.Blk.size(y), d), hi), low, up, fine, new, gap, more, h))

# The log stays
# -------------

# a new block with no later version
def log.split(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +y: A.Blk, +c: Nat, +n: Nat, new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs), none: {A.Blk.vers(y) == 0n : Nat}, +sp: Split(ds, xs, b, y, c, n), +af: A.Dir.after(ds, xs), h: A.Log.is(ds, ws)) -> A.Log.is(xs, ws):
  (ch, (l, le)) = h
  (Ad.chunk.up(ds, xs, ws, af, ch), (split.linked(ds, xs, b, y, c, n, xs, +a => new(a, xs), sp, Ad.linked.up(ds, ds, xs, af, l)),
    (%split.vers(ds, xs, b, y, c, n, none, sp) : Sp.Le(_, A.Dir.ents(xs)); K.le.trans(A.Dir.vers(ds), A.Dir.ents(ds), A.Dir.ents(xs), le, split.ents(ds, xs, b, y, c, n, sp)))))

def log.new(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +y: A.Blk, new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs), none: {A.Blk.vers(y) == 0n : Nat}, h: A.Log.is(ds, ws)) -> A.Log.is(Con{y, ds}, ws):
  (ch, (l, le)) = h
  +af = {Ad.after.new(ds, y, ds, Ad.after.refl(ds)) : A.Dir.after(ds, Con{y, ds})}
  (Ad.chunk.up(ds, Con{y, ds}, ws, af, ch), ((new(A.Dir.end(ds), Con{y, ds}), Ad.linked.up(ds, ds, Con{y, ds}, af, l)),
    (%Equal.sym(Nat, A.Blk.vers(y), 0n, none) : Sp.Le(Nat.add(_, A.Dir.vers(ds)), Nat.add(A.Blk.logs(y), A.Dir.ents(ds))); K.le.trans(A.Dir.vers(ds), A.Dir.ents(ds), Nat.add(A.Blk.logs(y), A.Dir.ents(ds)), le, L.le.up(A.Blk.logs(y), A.Dir.ents(ds))))))

# The memory of arrays after the run
# ----------------------------------

# the block ends at e; v: the words that arrays may still take
def High(+e: Nat, +v: Nat) -> List<&2, Am.Put>:
  [Am.Put{4n, Nt.Wd.num{v}}, Am.Put{0n, Nt.Wd.num{e}}]

# and c words more stay free
def Low(+e: Nat, +v: Nat, +c: Nat) -> List<&2, Am.Put>:
  [Am.Put{4n, Nt.Wd.num{v}}, Am.Put{e, Nt.Wd.num{0n}}, Am.Put{1n+e, Nt.Wd.num{2n+c}}, Am.Put{2n, Nt.Wd.num{e}}]

def Wrote(+f: Nt.Wd, +ps: List<&2, Am.Put>) -> Nt.Wd:
  Nt.Wd.flat{Am.Puts(ps, Nt.Flat.ws(f)), Nt.Flat.pages(f)}

def out.then(ps: List<&2, Am.Put>, +qs: List<&2, Am.Put>, +lo: Nat, +hi: Nat, a: Am.Out(ps, lo, hi), +b: Am.Out(qs, lo, hi)) -> Am.Out(Au.Then(ps, qs), lo, hi):
  match ps a:
    case Nil{} _:
      b
    case Con{Am.Put{_, _}, rest} Tuple{x, more}:
      (x, out.then(rest, qs, lo, hi, more, b))

def is_nil(ds: List<&2, A.Blk>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# a directory with a block has its end in the word 0
def zero.word(ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, has: A.Dir.has(ds, b, x), h: A.Ends.at(ds, ws)) -> A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}):
  match ds has h:
    case +ds0 _ Inr{i}:
      i
    case Nil{} e Inl{_}:
      Empty.absurd(A.Is(ws, 0n, Nt.Wd.num{8n}), e)
    case Con{+y, +rest} _ Inl{Tuple{_, e}}:
      K.ft(A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(Con{y, rest})}), Equal.sym(Bool, False{}, True{}, Equal.cong(List<&2, A.Blk>, Bool, z => is_nil(z), Con{y, rest}, Nil{}, e)))

# the block y of m words is at b in the words ws, and has no later version
def Ready(+y: A.Blk, +b: Nat, +m: Nat, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(A.Blk.fine(y, b), Sp.And(A.Blk.in(y, ws, b), Sp.And({A.Blk.size(y) == m : Nat}, {A.Blk.vers(y) == 0n : Nat})))

def ready.in(+y: A.Blk, +b: Nat, +m: Nat, +ws: List<&2, Nt.Wd>, +qs: List<&2, Am.Put>, +o: Am.Out(qs, b, Nat.add(m, b)), h: Ready(y, b, m, ws)) -> A.Blk.in(y, Am.Puts(qs, ws), b):
  (fine, (in, (sz, _))) = h
  Am.blk.out(y, qs, ws, b, fine, (%Equal.sym(Nat, A.Blk.size(y), m, sz) : Am.Out(qs, b, Nat.add(_, b)); o), in)

# LAW: a block behind the directory is a block of it
def high.is(+y: A.Blk, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +b: Nat, +v: Nat, new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs), +fv: {Nt.Nat.fits(v) == True{} : Bool}, +eb: {A.Dir.end(ds) == b : Nat}, +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f)), h: A.Flat.is(f, ds, max)) ->
  A.Flat.is(Wrote(f, Au.Then(hs, High(Nat.add(m, b), v))), Con{y, ds}, max):
  (fine, (_, (+sz, none))) = rd
  (in, ((_, (g, (_, (n5, n6)))), (w1, (_, (one, le))))) = h
  +ws = Nt.Flat.ws(f)
  +e = Nat.add(m, b)
  +ws1 = Am.Puts(hs, ws)
  +qs = High(e, v)
  +ps = Au.Then(hs, qs)
  +low = {(%eb : Sp.Le(8n, _); Am.end.low(ds)) : Sp.Le(8n, b)}
  +e2 = Equal.sym(Nat, A.Dir.end(ds), b, eb)
  +o1 = {out.then(hs, qs, 1n, 2n, Au.out.below(hs, b, e, 1n, 2n, K.le.trans(2n, 8n, b, {==}, low), ins), (Inr{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 1n, 2n)}
  +o2 = {out.then(hs, qs, 2n, 4n, Au.out.below(hs, b, e, 2n, 4n, K.le.trans(4n, 8n, b, {==}, low), ins), (Inr{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 2n, 4n)}
  +o5 = {out.then(hs, qs, 5n, 8n, Au.out.below(hs, b, e, 5n, 8n, low, ins), (Inl{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 5n, 8n)}
  +o8 = {out.then(hs, qs, 8n, b, Au.out.below(hs, b, e, 8n, b, K.le.refl(b), ins), (Inl{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 8n, b)}
  +tp = {Au.then.puts(hs, qs, ws) : {Am.Puts(ps, ws) == Am.Puts(qs, ws1) : List<&2, Nt.Wd>}}
  +bk = {Equal.sym(List<&2, Nt.Wd>, Am.Puts(ps, ws), Am.Puts(qs, ws1), tp) : {Am.Puts(qs, ws1) == Am.Puts(ps, ws) : List<&2, Nt.Wd>}}
  ((((%e2 : A.Blk.fine(y, _); fine), (%e2 : A.Blk.in(y, Am.Puts(ps, ws), _); %bk : A.Blk.in(y, _, b); ready.in(y, b, m, ws1, qs, (Inl{K.le.trans(5n, 8n, b, {==}, low)}, (Inl{K.le.trans(1n, 8n, b, {==}, low)}, Unit{})), rd))), Am.dir.out(ds, ps, ws, (%e2 : Am.Out(ps, 8n, _); o8), in)),
    ((Inr{(%e2 : A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{Nat.add(A.Blk.size(y), _)}); %Equal.sym(Nat, A.Blk.size(y), m, sz) : A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{Nat.add(_, b)}); %bk : A.Is(_, 0n, Nt.Wd.num{e}); Am.sets.same(Nt.Flat.sets(ws1, 4n, Nt.Wd.num{v}), 0n, Nt.Wd.num{e}))}, (Af.gap.stay(ds, Con{y, ds}, ws, ps, o2, +a => +k => z => Inr{z}, g),
      ((v, ((%bk : A.Is(_, 4n, Nt.Wd.num{v}); Am.is.out([Am.Put{0n, Nt.Wd.num{e}}], Nt.Flat.sets(ws1, 4n, Nt.Wd.num{v}), 4n, 5n, 4n, Nt.Wd.num{v}, {==}, {==}, (Inl{{==}}, Unit{}), Am.sets.same(ws1, 4n, Nt.Wd.num{v}))), fv)),
        (log.new(ds, Am.Puts(ps, ws), y, new, none, Af.log.stay(ds, ws, ps, Am.out.less(ps, 5n, 8n, 5n, 6n, {==}, {==}, o5), n5)), Af.num.stay(ws, ps, 5n, 8n, 6n, {==}, {==}, o5, n6))))),
    (Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, o1, w1), ((%e2 : Sp.Le(Nat.add(A.Blk.size(y), _), A.Flat.end(f)); %Equal.sym(Nat, A.Blk.size(y), m, sz) : Sp.Le(Nat.add(_, b), A.Flat.end(f)); hi), (one, le)))))

# the block x is new
def Put.in(+ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +b: Nat, +x: A.Blk) -> Data:
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(f, xs, max), Sp.And(A.Dir.has(xs, b, x), A.Dir.after(ds, xs))))

def low.of(+ds: List<&2, A.Blk>, +max: Nat, +ws2: List<&2, Nt.Wd>, +pages: Nat, +x: A.Blk, +b: Nat, +c: Nat, +n: Nat, +e: Nat, new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(x, a, zs), none: {A.Blk.vers(x) == 0n : Nat}, +ez: {Nat.add(A.Blk.size(x), b) == e : Nat}, w0: A.Is(ws2, 0n, Nt.Wd.num{A.Dir.end(ds)}), w2: A.Is(ws2, 2n, Nt.Wd.num{e}), w3: A.Is(ws2, 3n, Nt.Wd.num{2n+Nat.add(c, e)}), n4: A.Num.at(ws2, 4n), log: A.Log.is(ds, ws2), n6: A.Num.at(ws2, 6n),
  w1: Sp.Alt(Sp.And(A.Is(ws2, 1n, Nt.Wd.num{0n}), {pages == 1n : Nat}), A.Is(ws2, 1n, Nt.Wd.num{Nat.mul(pages, Nt.Page.words())})), top: Sp.Le(A.Dir.end(ds), Nat.mul(pages, Nt.Page.words())), one: Sp.Le(1n, pages), le: Sp.Le(pages, max), h: Hp.Ex(List<&2, A.Blk>, xs => Added(ds, ws2, b, x, c, n, xs))) ->
  Put.in(ds, max, Nt.Wd.flat{ws2, pages}, b, x):
  (+xs, (d, (+ee, (hx, (hg, (sp, af0)))))) = h
  +af = {af0 : A.Dir.after(ds, xs)}
  (xs, ((d, ((Inr{(%Equal.sym(Nat, A.Dir.end(xs), A.Dir.end(ds), ee) : A.Is(ws2, 0n, Nt.Wd.num{_}); w0)}, (Inr{(e, (c, ((%ez : A.Dir.has(xs, _, A.Gap{c}); hg), (w2, w3))))}, (n4, (log.split(ds, xs, ws2, b, x, c, n, new, none, sp, af, log), n6)))),
      (w1, ((%Equal.sym(Nat, A.Dir.end(xs), A.Dir.end(ds), ee) : Sp.Le(_, Nat.mul(pages, Nt.Page.words())); top), (one, le))))), (hx, af)))

# LAW: a block at the start of a gap is a block of the directory, and the rest of the gap is a gap
def low.is(+y: A.Blk, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +b: Nat, +v: Nat, +c: Nat, new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs), +fv: {Nt.Nat.fits(v) == True{} : Bool}, +has: A.Dir.has(ds, b, A.Gap{Nat.add(c, m)}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(Nat.add(c, m), b)}),
  +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), h: A.Flat.is(f, ds, max)) ->
  Put.in(ds, max, Wrote(f, Au.Then(hs, Low(Nat.add(m, b), v, c))), b, y):
  (fine, (_, (+sz, none))) = rd
  (in, ((w0, (_, (_, (n5, n6)))), (w1, (+top, (one, le))))) = h
  +e = Nat.add(m, b)
  +ws = Nt.Flat.ws(f)
  +end = A.Flat.end(f)
  +ws1 = Am.Puts(hs, ws)
  +qs = Low(e, v, c)
  +ps = Au.Then(hs, qs)
  +low = {Al.has.from(ds, b, A.Gap{Nat.add(c, m)}, has) : Sp.Le(8n, b)}
  +be = {L.le.up(m, b) : Sp.Le(b, e)}
  +e8 = {K.le.trans(8n, b, e, low, be) : Sp.Le(8n, e)}
  +f8 = {K.le.trans(8n, e, 1n+e, e8, L.le.up(1n, e)) : Sp.Le(8n, 1n+e)}
  +o0 = {out.then(hs, qs, 0n, 1n, Au.out.below(hs, b, e, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), ins), (Inr{{==}}, (Inr{K.le.trans(1n, 8n, e, {==}, e8)}, (Inr{K.le.trans(1n, 8n, 1n+e, {==}, f8)}, (Inr{{==}}, Unit{}))))) : Am.Out(ps, 0n, 1n)}
  +o1 = {out.then(hs, qs, 1n, 2n, Au.out.below(hs, b, e, 1n, 2n, K.le.trans(2n, 8n, b, {==}, low), ins), (Inr{{==}}, (Inr{K.le.trans(2n, 8n, e, {==}, e8)}, (Inr{K.le.trans(2n, 8n, 1n+e, {==}, f8)}, (Inr{{==}}, Unit{}))))) : Am.Out(ps, 1n, 2n)}
  +o3 = {out.then(hs, qs, 3n, 4n, Au.out.below(hs, b, e, 3n, 4n, K.le.trans(4n, 8n, b, {==}, low), ins), (Inr{{==}}, (Inr{K.le.trans(4n, 8n, e, {==}, e8)}, (Inr{K.le.trans(4n, 8n, 1n+e, {==}, f8)}, (Inl{{==}}, Unit{}))))) : Am.Out(ps, 3n, 4n)}
  +o5 = {out.then(hs, qs, 5n, 8n, Au.out.below(hs, b, e, 5n, 8n, low, ins), (Inl{{==}}, (Inr{e8}, (Inr{f8}, (Inl{{==}}, Unit{}))))) : Am.Out(ps, 5n, 8n)}
  +o8 = {out.then(hs, qs, 8n, b, Au.out.below(hs, b, e, 8n, b, K.le.refl(b), ins), (Inl{{==}}, (Inr{be}, (Inr{K.le.trans(b, e, 1n+e, be, L.le.up(1n, e))}, (Inl{{==}}, Unit{}))))) : Am.Out(ps, 8n, b)}
  +g = {2n+Nat.add(Nat.add(c, m), b) : Nat}
  +up = {out.then(hs, qs, g, end, Au.out.above(hs, b, e, g, end, L.lin([m, b, c], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, [], Unit{}, {==}), ins), (Inl{L.lin([m, b, c], L.C{5n}, L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, [L.F{L.C{8n}, L.V{1n}}], (low, Unit{}), {==})}, (Inl{L.lin([m, b, c], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, [], Unit{}, {==})}, (Inl{L.lin([m, b, c], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, [], Unit{}, {==})}, (Inl{L.lin([m, b, c], L.C{3n}, L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, [L.F{L.C{8n}, L.V{1n}}], (low, Unit{}), {==})}, Unit{}))))) : Am.Out(ps, g, end)}
  +sum = {L.ring([c, m, b], L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, {==}, {==}) : {g == 2n+Nat.add(c, e) : Nat}}
  +wa = Nt.Flat.sets(ws1, 4n, Nt.Wd.num{v})
  +wb = Nt.Flat.sets(wa, e, Nt.Wd.num{0n})
  +wc = Nt.Flat.sets(wb, 1n+e, Nt.Wd.num{2n+c})
  +tp = {Au.then.puts(hs, qs, ws) : {Am.Puts(ps, ws) == Am.Puts(qs, ws1) : List<&2, Nt.Wd>}}
  +bk = {Equal.sym(List<&2, Nt.Wd>, Am.Puts(ps, ws), Am.Puts(qs, ws1), tp) : {Am.Puts(qs, ws1) == Am.Puts(ps, ws) : List<&2, Nt.Wd>}}
  +e4 = {K.le.trans(5n, 8n, e, {==}, e8) : Sp.Le(5n, e)}
  +nx = {(%bk : A.Blk.in(y, _, b); ready.in(y, b, m, ws1, qs, (Inl{K.le.trans(5n, 8n, b, {==}, low)}, (Inr{K.le.refl(e)}, (Inr{L.le.up(1n, e)}, (Inl{K.le.trans(3n, 8n, b, {==}, low)}, Unit{})))), rd)) : A.Blk.in(y, Am.Puts(ps, ws), b)}
  +ng = {(%bk : A.Blk.in(A.Gap{c}, _, e); (Am.is.out([Am.Put{1n+e, Nt.Wd.num{2n+c}}, Am.Put{2n, Nt.Wd.num{e}}], wb, e, 1n+e, e, Nt.Wd.num{0n}, K.le.refl(e), K.le.refl(1n+e), (Inr{K.le.refl(1n+e)}, (Inl{K.le.trans(3n, 8n, e, {==}, e8)}, Unit{})), Am.sets.same(wa, e, Nt.Wd.num{0n})),
    Am.is.out([Am.Put{2n, Nt.Wd.num{e}}], wc, 1n+e, 2n+e, 1n+e, Nt.Wd.num{2n+c}, K.le.refl(1n+e), K.le.refl(2n+e), (Inl{K.le.trans(3n, 8n, 1n+e, {==}, f8)}, Unit{}), Am.sets.same(wb, 1n+e, Nt.Wd.num{2n+c})))) : A.Blk.in(A.Gap{c}, Am.Puts(ps, ws), e)}
  +ze = {Equal.cong(Nat, Nat, x => Nat.add(x, b), A.Blk.size(y), m, sz) : {Nat.add(A.Blk.size(y), b) == e : Nat}}
  low.of(ds, max, Am.Puts(ps, ws), Nt.Flat.pages(f), y, b, c, Nat.add(c, m), e, new, none, ze, Am.is.out(ps, ws, 0n, 1n, 0n, Nt.Wd.num{A.Dir.end(ds)}, {==}, {==}, o0, zero.word(ds, ws, b, A.Gap{Nat.add(c, m)}, has, w0)), (%bk : A.Is(_, 2n, Nt.Wd.num{e}); Am.sets.same(wc, 2n, Nt.Wd.num{e})),
    (%sum : A.Is(Am.Puts(ps, ws), 3n, Nt.Wd.num{_}); Am.is.out(ps, ws, 3n, 4n, 3n, Nt.Wd.num{g}, {==}, {==}, o3, i3)),
    (v, ((%bk : A.Is(_, 4n, Nt.Wd.num{v}); Am.is.out([Am.Put{e, Nt.Wd.num{0n}}, Am.Put{1n+e, Nt.Wd.num{2n+c}}, Am.Put{2n, Nt.Wd.num{e}}], wa, 4n, 5n, 4n, Nt.Wd.num{v}, {==}, {==}, (Inr{e4}, (Inr{K.le.trans(5n, e, 1n+e, e4, L.le.up(1n, e))}, (Inl{{==}}, Unit{}))), Am.sets.same(ws1, 4n, Nt.Wd.num{v}))), fv)),
    Af.log.stay(ds, ws, ps, Am.out.less(ps, 5n, 8n, 5n, 6n, {==}, {==}, o5), n5), Af.num.stay(ws, ps, 5n, 8n, 6n, {==}, {==}, o5, n6),
    Af.w.one(Nt.Flat.pages(f), end, ws, ps, o1, w1), top, one, le,
    gap.split(ds, ws, ps, end, b, y, c, Nat.add(c, m), (%Equal.sym(Nat, A.Blk.size(y), m, sz) : {2n+Nat.add(c, _) == 2n+Nat.add(c, m) : Nat}; {==}), top, o8, up, fine, nx, (%Equal.sym(Nat, Nat.add(A.Blk.size(y), b), e, ze) : A.Blk.in(A.Gap{c}, Am.Puts(ps, ws), _); ng), in, has))

# The run
# -------

def Take.run(+k: Nat, +b: Nat, +m: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.take()}, [Nt.Wd.adr{b}, Nt.Wd.num{m}], s, fs)

def Take.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.take()}) == Some{Rt.Fun.array.take()} : Maybe<&2, Nt.Fun>}

def fits.less(+a: Nat, +b: Nat, h: Sp.Le(a, b), f: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.Nat.fits(a) == True{} : Bool}:
  Ft.fits.le(a, U32.from_nat(b), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(b)), b, K.eq.nat(U32.to_nat(U32.from_nat(b)), b, f)) : Sp.Le(a, _); h))

# a less z, or 0
def Left.exp(+z: Nat, +a: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{z}, Nt.Wd.num{a}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{a}, Nt.Wd.num{z}), Some{Nt.Wd.num{0n}})

def Left.is(+z: Nat, +a: Nat) -> Data:
  Hp.Ex(Nat, v => Sp.And({Nt.Nat.fits(v) == True{} : Bool}, {Left.exp(z, a) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>}))

def left.of(+z: Nat, +a: Nat, +fa: {Nt.Nat.fits(a) == True{} : Bool}, h: Sp.Alt(Sp.Le(a, z), Sp.Le(1n+z, a))) -> Left.is(z, a):
  match h:
    case Inl{+l}:
      (0n, ({==}, (%Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{z}, Nt.Wd.num{a}), Some{False{}}, O.less.no(z, a, l)) : {Nt.Exp.if.run(_, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{a}, Nt.Wd.num{z}), Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}; {==})))
    case Inr{+l}:
      +v = Nat.sub(a, z)
      +fv = {fits.less(v, a, St.sub.le(a, z), fa) : {Nt.Nat.fits(v) == True{} : Bool}}
      (v, (fv, (%Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{z}, Nt.Wd.num{a}), Some{True{}}, O.less.yes(z, a, l)) : {Nt.Exp.if.run(_, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{a}, Nt.Wd.num{z}), Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>};
        O.sub(a, z, K.le.trans(z, 1n+z, a, L.le.up(1n, z), l), fv))))

# the code after the count of the words that arrays may still take
def Take.end() -> Nt.Exp:
  Rt.Add(Rt.Num(Rt.L(0n)), Rt.L(1n))

def Take.tail() -> Nt.Ins:
  Rt.Get(Rt.A(0n), Rt.Lt(Rt.L(0n), Rt.Adr(0n, Rt.L(3n)),
    Rt.Get(Rt.A(3n), Rt.Put(Rt.Adr(0n, Take.end()), Rt.N(0n), Rt.Put(Rt.Adr(1n, Take.end()), Nt.Exp.op{Nt.Op.sub{}, Rt.L(4n), Take.end()}, Rt.Put(Rt.A(2n), Take.end(), Rt.Ret(Nt.Wd.num{0n}))))), Rt.Put(Rt.A(0n), Take.end(), Rt.Ret(Nt.Wd.num{0n}))))

def Take.ls(+b: Nat, +m: Nat, +a: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{b}, Nt.Wd.num{m}, Nt.Wd.num{a}]

def Left.f(+g: Nt.Wd, +v: Nat) -> Nt.Wd:
  Ao.Wrote(g, 4n, Nt.Wd.num{v})

def take.start(s: Nt.State, +q: Nat, +b: Nat, +m: Nat, +g: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Take.found(fs), +hf: {Nt.State.flat(s) == g : Nt.Wd}, +in4: Sp.Le(5n, A.Flat.end(g)), +a: Nat, +v: Nat, +i4: A.Is(Nt.Flat.ws(g), 4n, Nt.Wd.num{a}), +ev: {Left.exp(m, a) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>}, +o: Nt.Res,
  h: D.Does(Take.tail(), q, Take.ls(b, m, a), Ao.With(s, Left.f(g, v)), fs, o)) -> {Take.run(1n+q, b, m, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.array.take(), q, [Nt.Wd.adr{b}, Nt.Wd.num{m}], s0, fs, o, found, {==},
        (Nt.Wd.num{a}, (Ao.fetch(s0, g, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{a}, hf, {==}, in4, i4),
          (Nt.Wd.num{v}, (Ao.With(s0, Left.f(g, v)), (ev, (Ao.store(s0, g, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{v}, hf, {==}, in4), h)))))))

def step.moves(+s: Nt.State, +t: Nt.State, +f: Nt.Wd, mv: As.Moves(s, t)) -> As.Moves(s, Ao.With(t, f)):
  As.moves.trans(s, t, Ao.With(t, f), mv, As.moves.with(t, f))

# is the address b before w
def before(+b: Nat, +w: Nat, +o: Bool, fw: {Nt.Nat.fits(w) == True{} : Bool}, h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{b}, Nt.Wd.adr{w}) == Some{o} : Maybe<&2, Bool>}) ->
  {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{b}}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{w})) == Some{o} : Maybe<&2, Bool>}:
  Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.adr{b}}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{w}), Nt.Wd.adr{b}, Nt.Wd.adr{w}, Some{o}, {==}, Ao.plus(0n, w, w, K.add.zero(w), fw), h)

def End.exp(+b: Nat, +m: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}), Some{Nt.Wd.num{m}})

def end.exp(+b: Nat, +m: Nat, +f: {Nt.Nat.fits(Nat.add(m, b)) == True{} : Bool}) -> {End.exp(b, m) == Some{Nt.Wd.num{Nat.add(m, b)}} : Maybe<&2, Nt.Wd>}:
  Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}), Some{Nt.Wd.num{m}}, Nt.Wd.num{b}, Nt.Wd.num{m}, Some{Nt.Wd.num{Nat.add(m, b)}}, Ao.num.adr(b, fits.less(b, Nat.add(m, b), L.le.up(m, b), f)), {==}, Ao.add(b, m, Nat.add(m, b), {==}, f))

def High.s(+s4: Nt.State, +f4: Nt.Wd, +e: Nat) -> Nt.State:
  Ao.With(s4, Ao.Wrote(f4, 0n, Nt.Wd.num{e}))

# the block is behind the directory
def tail.high(s4: Nt.State, +f4: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +a: Nat, +fs: List<&2, Nt.Fun>, +w: Nat, +hf: {Nt.State.flat(s4) == f4 : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f4)), +some: Sp.Le(1n, A.Flat.end(f4)), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f4)), +wb: Sp.Le(w, b), +i0: A.Is(Nt.Flat.ws(f4), 0n, Nt.Wd.num{w})) ->
  D.Does(Take.tail(), q, Take.ls(b, m, a), s4, fs, Nt.Res.ret{Nt.Wd.num{0n}, High.s(s4, f4, Nat.add(m, b))}):
  match s4:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +e = {Nat.add(m, b) : Nat}
      +z = {Nt.Wd.num{e} : Nt.Wd}
      +fe = {Ft.below(e, A.Flat.end(f4), c, hi) : {Nt.Nat.fits(e) == True{} : Bool}}
      (Nt.Wd.num{w}, (Ao.fetch(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{w}, hf, {==}, some, i0),
        Inr{(before(b, w, False{}, fits.less(w, e, K.le.trans(w, b, e, wb, L.le.up(m, b)), fe), O.lt.no(b, w, wb)), (z, (Ao.With(s0, Ao.Wrote(f4, 0n, z)), (end.exp(b, m, fe), (Ao.store(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, z, hf, {==}, some),
          (Nt.Wd.num{0n}, ({==}, {==})))))))}))

def Low.f0(+f4: Nt.Wd, +e: Nat) -> Nt.Wd:
  Ao.Wrote(f4, e, Nt.Wd.num{0n})

def Low.f1(+f4: Nt.Wd, +e: Nat, +c: Nat) -> Nt.Wd:
  Ao.Wrote(Low.f0(f4, e), 1n+e, Nt.Wd.num{2n+c})

def Low.f2(+f4: Nt.Wd, +e: Nat, +c: Nat) -> Nt.Wd:
  Ao.Wrote(Low.f1(f4, e, c), 2n, Nt.Wd.num{e})

def Low.s(+s4: Nt.State, +f4: Nt.Wd, +e: Nat, +c: Nat) -> Nt.State:
  Ao.With(Ao.With(Ao.With(s4, Low.f0(f4, e)), Low.f1(f4, e, c)), Low.f2(f4, e, c))

# the block is in a gap, which ends at g, and c words more stay free
def tail.low(s4: Nt.State, +f4: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +a: Nat, +fs: List<&2, Nt.Fun>, +w: Nat, +g: Nat, +c: Nat, +hf: {Nt.State.flat(s4) == f4 : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f4)), +some: Sp.Le(8n, A.Flat.end(f4)),
  +inw: Sp.Le(w, A.Flat.end(f4)), +wb: Sp.Le(1n+b, w), +ge: {Nat.add(Nat.add(m, b), 2n+c) == g : Nat}, +ing: Sp.Le(g, A.Flat.end(f4)), +i0: A.Is(Nt.Flat.ws(f4), 0n, Nt.Wd.num{w}), +i3: A.Is(Nt.Flat.ws(f4), 3n, Nt.Wd.num{g})) ->
  D.Does(Take.tail(), q, Take.ls(b, m, a), s4, fs, Nt.Res.ret{Nt.Wd.num{0n}, Low.s(s4, f4, Nat.add(m, b), c)}):
  match s4:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +e = {Nat.add(m, b) : Nat}
      +end = A.Flat.end(f4)
      +z = {Nt.Wd.num{e} : Nt.Wd}
      +x = {End.exp(b, m) : Maybe<&2, Nt.Wd>}
      +le = {L.le.eq(Nat.add(e, 2n+c), g, ge) : Sp.Le(Nat.add(e, 2n+c), g)}
      +in1 = {L.lin([e, c, g, end], L.P{L.C{2n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (le, (ing, Unit{})), {==}) : Sp.Le(2n+e, end)}
      +in0 = {K.le.trans(1n+e, 2n+e, end, L.le.up(1n, 1n+e), in1) : Sp.Le(1n+e, end)}
      +fe = {Ft.below(e, end, cap, K.le.trans(e, 1n+e, end, L.le.up(1n, e), in0)) : {Nt.Nat.fits(e) == True{} : Bool}}
      +fc = {Ft.below(2n+c, end, cap, L.lin([e, c, g, end], L.P{L.C{2n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (le, (ing, Unit{})), {==})) : {Nt.Nat.fits(2n+c) == True{} : Bool}}
      +ex = {end.exp(b, m, fe) : {x == Some{z} : Maybe<&2, Nt.Wd>}}
      +f0 = Low.f0(f4, e)
      +f1 = Low.f1(f4, e, c)
      +f2 = Low.f2(f4, e, c)
      +s1 = Ao.With(s0, f0)
      +s2 = Ao.With(s1, f1)
      (Nt.Wd.num{w}, (Ao.fetch(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{w}, hf, {==}, K.le.trans(1n, 8n, end, {==}, some), i0),
        Inl{(before(b, w, True{}, Ft.below(w, end, cap, inw), O.lt.yes(b, w, wb)), (Nt.Wd.num{g}, (Ao.fetch(s0, f4, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{g}, hf, {==}, K.le.trans(4n, 8n, end, {==}, some), i3),
          (Nt.Wd.num{0n}, (s1, ({==}, (Ao.store(s0, f4, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, x), e, Nt.Wd.num{0n}, hf, Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, x, Nt.Wd.adr{0n}, z, Some{Nt.Wd.adr{e}}, {==}, ex, Ao.plus(0n, e, e, K.add.zero(e), fe)), in0),
            (Nt.Wd.num{2n+c}, (s2, (Ao.op.at(Nt.Op.sub{}, Some{Nt.Wd.num{g}}, x, Nt.Wd.num{g}, z, Some{Nt.Wd.num{2n+c}}, {==}, ex, (%ge : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{_}, z) == Some{Nt.Wd.num{2n+c}} : Maybe<&2, Nt.Wd>}; Gc.less(e, 2n+c, fc))),
              (Ao.store(s1, f0, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{1n}}, x), 1n+e, Nt.Wd.num{2n+c}, Ao.flat.with(s0, f0), Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{1n}}, x, Nt.Wd.adr{1n}, z, Some{Nt.Wd.adr{1n+e}}, {==}, ex, Ao.plus(1n, e, 1n+e, L.ring([e], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), Ft.below(1n+e, end, cap, in0))), in1),
                (z, (Ao.With(s2, f2), (ex, (Ao.store(s2, f1, Some{Nt.Wd.adr{2n}}, 2n, z, Ao.flat.with(s1, f1), {==}, K.le.trans(3n, 8n, end, {==}, some)),
                  (Nt.Wd.num{0n}, ({==}, {==})))))))))))))))))}))

# The new block
# -------------

# the run r makes y a block of the memory, at b
def Taken(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +b: Nat, +y: A.Blk) -> Data:
  Hp.Ex(Nt.State, u => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, Sp.And(As.Moves(s, u), Put.in(ds, max, Nt.State.flat(u), b, y))))

def put.eq(+ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +ps: List<&2, Am.Put>, +qs: List<&2, Am.Put>, +b: Nat, +y: A.Blk, h: Put.in(ds, max, Wrote(f, Au.Then(ps, qs)), b, y)) -> Put.in(ds, max, Wrote(Wrote(f, ps), qs), b, y):
  %Au.then.puts(ps, qs, Nt.Flat.ws(f)) : Put.in(ds, max, Nt.Wd.flat{_, Nt.Flat.pages(f)}, b, y)
  h

def taken.of(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +b: Nat, +y: A.Blk, +u: Nt.State, +g: Nt.Wd, e: {r == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, mv: As.Moves(s, u), hu: {Nt.State.flat(u) == g : Nt.Wd}, h: Put.in(ds, max, g, b, y)) -> Taken(ds, max, s, r, b, y):
  (u, (e, (mv, (%Equal.sym(Nt.Wd, Nt.State.flat(u), g, hu) : Put.in(ds, max, _, b, y); h))))

# the number in the word 0
def ends.num(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: A.Ends.at(ds, ws)) -> Hp.Ex(Nat, w => Sp.And(A.Is(ws, 0n, Nt.Wd.num{w}), Sp.Le(w, A.Dir.end(ds)))):
  match h:
    case Inl{Tuple{i, _}}:
      (0n, (i, K.le.of_zero(A.Dir.end(ds))))
    case Inr{i}:
      (A.Dir.end(ds), (i, K.le.refl(A.Dir.end(ds))))

# the end of the memory after some writes
def end.wrote(+f: Nt.Wd, +hs: List<&2, Am.Put>, +v: Nat) -> {A.Flat.end(f) == A.Flat.end(Left.f(Wrote(f, hs), v)) : Nat}:
  {==}

def cap.wrote(+f: Nt.Wd, +hs: List<&2, Am.Put>, +v: Nat, h: Ft.Cap(Sp.Pages.most(), A.Flat.end(f))) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(Left.f(Wrote(f, hs), v))):
  %end.wrote(f, hs, v) : Ft.Cap(Sp.Pages.most(), _)
  h

def take.high(+q: Nat, +y: A.Blk, +b: Nat, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Take.found(fs), +hf: {Nt.State.flat(s) == Wrote(f, hs) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs),
  +flat: A.Flat.is(f, ds, max), +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f)), +low: Sp.Le(8n, b), +eb: {A.Dir.end(ds) == b : Nat}, +a: Nat, +i4: A.Is(Am.Puts(hs, Nt.Flat.ws(f)), 4n, Nt.Wd.num{a}),
  w0: Hp.Ex(Nat, w => Sp.And(A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{w}), Sp.Le(w, A.Dir.end(ds)))), l: Left.is(m, a)) -> Taken(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y):
  (+w, (+i0, +wl)) = w0
  (+v, (+fv, +ev)) = l
  +ws = Nt.Flat.ws(f)
  +end = A.Flat.end(f)
  +e = {Nat.add(m, b) : Nat}
  +g = {Wrote(f, hs) : Nt.Wd}
  +f4 = Left.f(g, v)
  +s4 = Ao.With(s, f4)
  +f5 = Ao.Wrote(f4, 0n, Nt.Wd.num{e})
  +u = {High.s(s4, f4, e) : Nt.State}
  +e8 = {K.le.trans(8n, e, end, K.le.trans(8n, b, e, low, L.le.up(m, b)), hi) : Sp.Le(8n, end)}
  +wb = {K.le.trans(w, A.Dir.end(ds), b, wl, L.le.eq(A.Dir.end(ds), b, eb)) : Sp.Le(w, b)}
  +i1 = {Am.is.out(hs, ws, 0n, 1n, 0n, Nt.Wd.num{w}, {==}, {==}, Au.out.below(hs, b, e, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), ins), i0) : A.Is(Am.Puts(hs, ws), 0n, Nt.Wd.num{w})}
  taken.of(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y, u, f5,
    take.start(s, q, b, m, g, fs, found, hf, K.le.trans(5n, 8n, end, {==}, e8), a, v, i4, ev, Nt.Res.ret{Nt.Wd.num{0n}, u},
      tail.high(s4, f4, q, b, m, a, fs, w, Ao.flat.with(s, f4), cap.wrote(f, hs, v, c), K.le.trans(1n, 8n, end, {==}, e8), hi, wb, Am.is.out([Am.Put{4n, Nt.Wd.num{v}}], Am.Puts(hs, ws), 0n, 1n, 0n, Nt.Wd.num{w}, {==}, {==}, (Inr{{==}}, Unit{}), i1))),
    step.moves(s, s4, f5, As.moves.with(s, f4)), Ao.flat.with(s4, f5),
    put.eq(ds, max, f, hs, High(e, v), b, y, (Con{y, ds}, (high.is(y, m, hs, ds, max, f, b, v, new, fv, eb, ins, rd, hi, flat), (Inl{(eb, {==})}, Ad.after.new(ds, y, ds, Ad.after.refl(ds)))))))

def take.low(+q: Nat, +y: A.Blk, +b: Nat, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +c: Nat, +fs: List<&2, Nt.Fun>, +found: Take.found(fs), +hf: {Nt.State.flat(s) == Wrote(f, hs) : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs),
  +flat: A.Flat.is(f, ds, max), +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +low: Sp.Le(8n, b), +has: A.Dir.has(ds, b, A.Gap{Nat.add(c, m)}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(Nat.add(c, m), b)}), +top: Sp.Le(A.Dir.end(ds), A.Flat.end(f)),
  +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}), +a: Nat, +i4: A.Is(Am.Puts(hs, Nt.Flat.ws(f)), 4n, Nt.Wd.num{a}), l: Left.is(m, a)) -> Taken(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y):
  (+v, (+fv, +ev)) = l
  +ws = Nt.Flat.ws(f)
  +w = A.Dir.end(ds)
  +end = A.Flat.end(f)
  +e = {Nat.add(m, b) : Nat}
  +z = {2n+Nat.add(Nat.add(c, m), b) : Nat}
  +g = {Wrote(f, hs) : Nt.Wd}
  +f4 = Left.f(g, v)
  +s4 = Ao.With(s, f4)
  +g0 = Low.f0(f4, e)
  +g1 = Low.f1(f4, e, c)
  +g2 = Low.f2(f4, e, c)
  +u = {Low.s(s4, f4, e, c) : Nt.State}
  +e8 = {K.le.trans(8n, w, end, Am.end.low(ds), top) : Sp.Le(8n, end)}
  +zw = {Al.has.low(ds, b, A.Gap{Nat.add(c, m)}, has) : Sp.Le(z, w)}
  +i1 = {Am.is.out(hs, ws, 0n, 1n, 0n, Nt.Wd.num{w}, {==}, {==}, Au.out.below(hs, b, e, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), ins), i0) : A.Is(Am.Puts(hs, ws), 0n, Nt.Wd.num{w})}
  +j3 = {Am.is.out(hs, ws, 3n, 4n, 3n, Nt.Wd.num{z}, {==}, {==}, Au.out.below(hs, b, e, 3n, 4n, K.le.trans(4n, 8n, b, {==}, low), ins), i3) : A.Is(Am.Puts(hs, ws), 3n, Nt.Wd.num{z})}
  taken.of(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y, u, g2,
    take.start(s, q, b, m, g, fs, found, hf, K.le.trans(5n, 8n, end, {==}, e8), a, v, i4, ev, Nt.Res.ret{Nt.Wd.num{0n}, u},
      tail.low(s4, f4, q, b, m, a, fs, w, z, c, Ao.flat.with(s, f4), cap.wrote(f, hs, v, cap), e8, top, L.lin([c, m, b, w], L.P{L.C{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, L.V{3n}}], (zw, Unit{}), {==}), L.ring([c, m, b], L.P{L.P{L.V{1n}, L.V{2n}}, L.P{L.C{2n}, L.V{0n}}}, L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, {==}, {==}), K.le.trans(z, w, end, zw, top),
        Am.is.out([Am.Put{4n, Nt.Wd.num{v}}], Am.Puts(hs, ws), 0n, 1n, 0n, Nt.Wd.num{w}, {==}, {==}, (Inr{{==}}, Unit{}), i1), Am.is.out([Am.Put{4n, Nt.Wd.num{v}}], Am.Puts(hs, ws), 3n, 4n, 3n, Nt.Wd.num{z}, {==}, {==}, (Inr{{==}}, Unit{}), j3))),
    step.moves(s, Ao.With(Ao.With(s4, g0), g1), g2, step.moves(s, Ao.With(s4, g0), g1, step.moves(s, s4, g0, As.moves.with(s, f4)))), Ao.flat.with(Ao.With(Ao.With(s4, g0), g1), g2),
    put.eq(ds, max, f, hs, Low(e, v, c), b, y, low.is(y, m, hs, ds, max, f, b, v, c, new, fv, has, i3, ins, rd, flat)))

def take.at(+q: Nat, +y: A.Blk, +b: Nat, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Take.found(fs), +hf: {Nt.State.flat(s) == Wrote(f, hs) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs),
  +flat: A.Flat.is(f, ds, max), +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f)), +low: Sp.Le(8n, b), +w0: A.Ends.at(ds, Nt.Flat.ws(f)), +top: Sp.Le(A.Dir.end(ds), A.Flat.end(f)), +a: Nat, +i4: A.Is(Am.Puts(hs, Nt.Flat.ws(f)), 4n, Nt.Wd.num{a}), l: Left.is(m, a), place: Af.Place(ds, Nt.Flat.ws(f), m, b)) ->
  Taken(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y):
  match place:
    case Inl{+eb}:
      take.high(q, y, b, m, hs, ds, max, s, f, fs, found, hf, c, new, flat, ins, rd, hi, low, eb, a, i4, ends.num(ds, Nt.Flat.ws(f), w0), l)
    case Inr{Tuple{+d, Tuple{+has, Tuple{_, i3}}}}:
      take.low(q, y, b, m, hs, ds, max, s, f, d, fs, found, hf, c, new, flat, ins, rd, low, has, i3, top, zero.word(ds, Nt.Flat.ws(f), b, A.Gap{Nat.add(d, m)}, has, w0), a, i4, l)

# LAW: Rt.array.take makes a block of what the writes hs put in a free place
def take.run(+q: Nat, +y: A.Blk, +b: Nat, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Take.found(fs), +hf: {Nt.State.flat(s) == Wrote(f, hs) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs),
  +flat: A.Flat.is(f, ds, max), +place: Af.Place(ds, Nt.Flat.ws(f), m, b), +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f))) -> Taken(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y):
  (_, ((+w0, (_, ((+a, (+i4, +fa)), _))), (_, (+top, _)))) = flat
  +ws = Nt.Flat.ws(f)
  +low = {Af.place.low(ds, ws, m, b, place) : Sp.Le(8n, b)}
  take.at(q, y, b, m, hs, ds, max, s, f, fs, found, hf, c, new, flat, ins, rd, hi, low, w0, top, a, Am.is.out(hs, ws, 4n, 5n, 4n, Nt.Wd.num{a}, {==}, {==}, Au.out.below(hs, b, Nat.add(m, b), 4n, 5n, K.le.trans(5n, 8n, b, {==}, low), ins), i4), left.of(m, a, fa, M.le.or(a, m)), place)
