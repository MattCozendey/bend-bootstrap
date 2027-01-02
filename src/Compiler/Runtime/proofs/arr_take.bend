# arrays: Rt.array.take
# =====================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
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
    case Con{_, +rest} Con{+y0, +more} Inl{Tuple{_, Tuple{g, e}}} Tuple{_, m}:
      ((%Equal.sym(A.Blk, y0, A.Gap{c}, g) : A.Blk.linked(_, A.Dir.end(more), zs); Unit{}), (%Equal.sym(List<&2, A.Blk>, more, Con{y, rest}, e) : A.Dir.linked(_, zs); (new(A.Dir.end(rest)), m)))
    case Con{_, +rest} Con{+y0, +more} Inr{Tuple{g, Tuple{e, more2}}} Tuple{k, m}:
      ((%e : A.Blk.linked(y0, _, zs); %g : A.Blk.linked(_, A.Dir.end(rest), zs); k), split.linked(rest, more, b, y, c, n, zs, new, more2, m))

def split.vers(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +y: A.Blk, +c: Nat, +n: Nat, +none: {A.Blk.vers(y) == 0n : Nat}, h: Split(ds, xs, b, y, c, n)) -> {A.Dir.vers(ds) == A.Dir.vers(xs) : Nat}:
  match ds xs h:
    case Nil{} +xs0 e:
      Empty.absurd({0n == A.Dir.vers(xs0) : Nat}, e)
    case Con{_, _} Nil{} e:
      Empty.absurd({A.Dir.vers(ds) == 0n : Nat}, e)
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{g, Tuple{i, e}}}:
      %Equal.sym(A.Blk, x0, A.Gap{n}, g) : {Nat.add(A.Blk.vers(_), A.Dir.vers(rest)) == Nat.add(A.Blk.vers(y0), A.Dir.vers(more)) : Nat}
      %Equal.sym(A.Blk, y0, A.Gap{c}, i) : {A.Dir.vers(rest) == Nat.add(A.Blk.vers(_), A.Dir.vers(more)) : Nat}
      %Equal.sym(List<&2, A.Blk>, more, Con{y, rest}, e) : {A.Dir.vers(rest) == A.Dir.vers(_) : Nat}
      %Equal.sym(Nat, A.Blk.vers(y), 0n, none) : {A.Dir.vers(rest) == Nat.add(_, A.Dir.vers(rest)) : Nat}
      {==}
    case Con{+x0, +rest} Con{_, +more} Inr{Tuple{g, Tuple{_, more2}}}:
      %g : {Nat.add(A.Blk.vers(x0), A.Dir.vers(rest)) == Nat.add(A.Blk.vers(_), A.Dir.vers(more)) : Nat}
      %split.vers(rest, more, b, y, c, n, none, more2) : {Nat.add(A.Blk.vers(x0), A.Dir.vers(rest)) == Nat.add(A.Blk.vers(x0), _) : Nat}
      {==}

def split.ents(ds: List<&2, A.Blk>, xs: List<&2, A.Blk>, +b: Nat, +y: A.Blk, +c: Nat, +n: Nat, h: Split(ds, xs, b, y, c, n)) -> Sp.Le(A.Dir.ents(ds), A.Dir.ents(xs)):
  match ds xs h:
    case Nil{} +xs0 e:
      Empty.absurd(Sp.Le(0n, A.Dir.ents(xs0)), e)
    case Con{_, _} Nil{} e:
      Empty.absurd(Sp.Le(A.Dir.ents(ds), 0n), e)
    case Con{+x0, +rest} Con{+y0, +more} Inl{Tuple{g, Tuple{i, e}}}:
      %Equal.sym(A.Blk, x0, A.Gap{n}, g) : Sp.Le(Nat.add(A.Blk.logs(_), A.Dir.ents(rest)), Nat.add(A.Blk.logs(y0), A.Dir.ents(more)))
      %Equal.sym(A.Blk, y0, A.Gap{c}, i) : Sp.Le(A.Dir.ents(rest), Nat.add(A.Blk.logs(_), A.Dir.ents(more)))
      %Equal.sym(List<&2, A.Blk>, more, Con{y, rest}, e) : Sp.Le(A.Dir.ents(rest), A.Dir.ents(_))
      L.le.up(A.Blk.logs(y), A.Dir.ents(rest))
    case Con{+x0, +rest} Con{_, +more} Inr{Tuple{g, Tuple{_, more2}}}:
      %g : Sp.Le(Nat.add(A.Blk.logs(x0), A.Dir.ents(rest)), Nat.add(A.Blk.logs(_), A.Dir.ents(more)))
      L.le([A.Blk.logs(x0), A.Dir.ents(rest), A.Dir.ents(more)], [L.F{L.V{1n}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, (split.ents(rest, more, b, y, c, n, more2), {==}))

# the block x is new in xs, at b
def Added(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, +c: Nat, +n: Nat, +xs: List<&2, A.Blk>) -> Data:
  Sp.And(A.Dir.in(xs, ws), Sp.And({A.Dir.end(xs) == A.Dir.end(ds) : Nat}, Sp.And(A.Dir.has(xs, b, x), Sp.And(A.Dir.has(xs, Nat.add(A.Blk.size(x), b), A.Gap{c}), Sp.And(Split(ds, xs, b, x, c, n), Ad.Stay(ds, xs))))))

# LAW: a new block at the start of a gap leaves a smaller gap, and all other blocks stay
def gap.split(ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +top: Nat, +b: Nat, +x: A.Blk, +c: Nat, +n: Nat, +size: {2n+Nat.add(c, A.Blk.size(x)) == 2n+n : Nat}, +hi: Sp.Le(A.Dir.end(ds), top), +low: Am.Out(ps, 8n, b), +up: Am.Out(ps, 2n+Nat.add(n, b), top),
  fine: A.Blk.fine(x, b), new: A.Blk.in(x, Am.Puts(ps, ws), b), gap: A.Blk.in(A.Gap{c}, Am.Puts(ps, ws), Nat.add(A.Blk.size(x), b)), in: A.Dir.in(ds, ws), has: A.Dir.has(ds, b, A.Gap{n})) -> Hp.Ex(List<&2, A.Blk>, xs => Added(ds, Am.Puts(ps, ws), b, x, c, n, xs)):
  match ds in has:
    case Nil{} _ h:
      Empty.absurd(Hp.Ex(List<&2, A.Blk>, xs => Added(ds, Am.Puts(ps, ws), b, x, c, n, xs)), h)
    case Con{+y, +rest} Tuple{_, more} Inl{Tuple{+e, g0}}:
      +g = {g0 : {y == A.Gap{n} : A.Blk}}
      +d = A.Dir.end(rest)
      +e2 = Equal.sym(Nat, d, b, e)
      +z = A.Blk.size(x)
      +ws2 = Am.Puts(ps, ws)
      (Con{A.Gap{c}, Con{x, rest}}, (((Unit{}, (%e2 : A.Blk.in(A.Gap{c}, ws2, Nat.add(z, _)); gap)), (((%e2 : A.Blk.fine(x, _); fine), (%e2 : A.Blk.in(x, ws2, _); new)), Am.dir.out(rest, ps, ws, (%e2 : Am.Out(ps, 8n, _); low), more))),
        ((%Equal.sym(A.Blk, y, A.Gap{n}, g) : {Nat.add(2n+c, Nat.add(z, d)) == Nat.add(A.Blk.size(_), d) : Nat}; %size : {Nat.add(2n+c, Nat.add(z, d)) == Nat.add(_, d) : Nat}; L.eq([c, z, d], [], L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, {==})),
          (Inr{Inl{(e, {==})}}, (Inl{(Equal.cong(Nat, Nat, q => Nat.add(z, q), d, b, e), {==})}, (Inl{(g, ({==}, {==}))},
            (Inl{(%Equal.sym(A.Blk, y, A.Gap{n}, g) : {A.Blk.is_gap(_) == True{} : Bool}; {==})}, Ad.stay.up(rest, A.Gap{c}, Con{x, rest}, Ad.stay.up(rest, x, rest, Ad.stay.refl(rest))))))))))
    case Con{+y, +rest} Tuple{Tuple{+f, i}, more} Inr{+h}:
      +d = A.Dir.end(rest)
      +far = {Al.has.low(rest, b, A.Gap{n}, h) : Sp.Le(2n+Nat.add(n, b), d)}
      {\{Tuple: +xs2 => \{Tuple: d2 => \{Tuple: +e3 => \{Tuple: has2 => \{Tuple: gap2 => \{Tuple: sp => af => (+e22 = Equal.sym(Nat, A.Dir.end(xs2), A.Dir.end(rest), e3); (Con{y, xs2}, (((((%e22 : A.Blk.fine(y, _); f), (%e22 : A.Blk.in(y, Am.Puts(ps, ws), _); Am.blk.out(y, ps, ws, d, f, Am.out.less(ps, 2n+Nat.add(n, b), top, d, Nat.add(A.Blk.size(y), d), far, hi, up), i))), d2), (Equal.cong(Nat, Nat, z2 => Nat.add(A.Blk.size(y), z2), A.Dir.end(xs2), A.Dir.end(rest), e3), (Inr{has2}, (Inr{gap2}, (Inr{({==}, (e22, sp))}, (Inr{Inl{(e3, {==})}}, Ad.stay.up(rest, y, xs2, af)))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Hp.Ex(List<&2, A.Blk>, xs3 => Added(rest, Am.Puts(ps, ws), b, x, c, n, xs3)) -> Hp.Ex(List<&2, A.Blk>, xs3 => Added(Con{y, rest}, Am.Puts(ps, ws), b, x, c, n, xs3))}(gap.split(rest, ws, ps, top, b, x, c, n, size, K.le.trans(d, Nat.add(A.Blk.size(y), d), top, L.le.up(A.Blk.size(y), d), hi), low, up, fine, new, gap, more, h))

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

# a directory with a block has its end in the word 0
def zero.word(ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, has: A.Dir.has(ds, b, x), h: A.Ends.at(ds, ws)) -> A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}):
  match ds has h:
    case +ds0 _ Inr{i}:
      i
    case Nil{} e Inl{_}:
      Empty.absurd(A.Is(ws, 0n, Nt.Wd.num{8n}), e)
    case Con{+y, +rest} _ Inl{Tuple{_, e}}:
      K.ft(A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}), Equal.sym(Bool, False{}, True{}, Equal.cong(List<&2, A.Blk>, Bool, z => {\{Nil: True{}; \{Con: _ => _ => False{}; \{}}} : @ds2: List<&2, A.Blk> -> Bool}(z), ds, Nil{}, e)))

# the block y of m words is at b in the words ws, and has no later version
def Ready(+y: A.Blk, +b: Nat, +m: Nat, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(A.Blk.fine(y, b), Sp.And(A.Blk.in(y, ws, b), Sp.And({A.Blk.size(y) == m : Nat}, {A.Blk.vers(y) == 0n : Nat})))

def ready.in(+y: A.Blk, +b: Nat, +m: Nat, +ws: List<&2, Nt.Wd>, +qs: List<&2, Am.Put>, +o: Am.Out(qs, b, Nat.add(m, b)), h: Ready(y, b, m, ws)) -> A.Blk.in(y, Am.Puts(qs, ws), b):
  (fine, (in, (sz, _))) = h
  Am.blk.out(y, qs, ws, b, fine, (%Equal.sym(Nat, A.Blk.size(y), m, sz) : Am.Out(qs, b, Nat.add(_, b)); o), in)

# the block x is new
def Put.in(+ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +b: Nat, +x: A.Blk) -> Data:
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(f, xs, max), Sp.And(A.Dir.has(xs, b, x), Ad.Stay(ds, xs))))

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
      +s0 = {s : Nt.State}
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

def Low.f0(+f4: Nt.Wd, +e: Nat) -> Nt.Wd:
  Ao.Wrote(f4, e, Nt.Wd.num{0n})

def Low.f1(+f4: Nt.Wd, +e: Nat, +c: Nat) -> Nt.Wd:
  Ao.Wrote(Low.f0(f4, e), 1n+e, Nt.Wd.num{2n+c})

def Low.f2(+f4: Nt.Wd, +e: Nat, +c: Nat) -> Nt.Wd:
  Ao.Wrote(Low.f1(f4, e, c), 2n, Nt.Wd.num{e})

def Low.s(+s4: Nt.State, +f4: Nt.Wd, +e: Nat, +c: Nat) -> Nt.State:
  Ao.With(Ao.With(Ao.With(s4, Low.f0(f4, e)), Low.f1(f4, e, c)), Low.f2(f4, e, c))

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

def cap.wrote(+f: Nt.Wd, +hs: List<&2, Am.Put>, +v: Nat, h: Ft.Cap(Sp.Pages.most(), A.Flat.end(f))) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(Left.f(Wrote(f, hs), v))):
  %{{==} : {A.Flat.end(f) == A.Flat.end(Left.f(Wrote(f, hs), v)) : Nat}} : Ft.Cap(Sp.Pages.most(), _)
  h

def take.at(+q: Nat, +y: A.Blk, +b: Nat, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Take.found(fs), +hf: {Nt.State.flat(s) == Wrote(f, hs) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs),
  +flat: A.Flat.is(f, ds, max), +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f)), +low: Sp.Le(8n, b), +w0: A.Ends.at(ds, Nt.Flat.ws(f)), +top: Sp.Le(A.Dir.end(ds), A.Flat.end(f)), +a: Nat, +i4: A.Is(Am.Puts(hs, Nt.Flat.ws(f)), 4n, Nt.Wd.num{a}), l: Left.is(m, a), place: Af.Place(ds, Nt.Flat.ws(f), m, b)) ->
  Taken(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y):
  match place:
    case Inl{+eb}:
      {\{Tuple: +w2 => \{Tuple: +i0 => +wl => \{Tuple: +v => \{Tuple: +fv => +ev => (+ws = Nt.Flat.ws(f); +end = A.Flat.end(f); +e = {Nat.add(m, b) : Nat}; +g = {Wrote(f, hs) : Nt.Wd}; +f4 = Left.f(g, v); +s4 = Ao.With(s, f4); +f5 = Ao.Wrote(f4, 0n, Nt.Wd.num{e}); +u = {High.s(s4, f4, e) : Nt.State}; +e8 = {K.le.trans(8n, e, end, K.le.trans(8n, b, e, low, L.le.up(m, b)), hi) : Sp.Le(8n, end)}; +wb = {K.le.trans(w2, A.Dir.end(ds), b, wl, L.eq.le(A.Dir.end(ds), b, eb)) : Sp.Le(w2, b)}; +i1 = {Am.is.out(hs, ws, 0n, 1n, 0n, Nt.Wd.num{w2}, {==}, {==}, Au.out.below(hs, b, e, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), ins), i0) : A.Is(Am.Puts(hs, ws), 0n, Nt.Wd.num{w2})}; taken.of(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y, u, f5, take.start(s, q, b, m, g, fs, found, hf, K.le.trans(5n, 8n, end, {==}, e8), a, v, i4, ev, Nt.Res.ret{Nt.Wd.num{0n}, u}, {\{Nt.State: +mm => +gs => +pages => +max2 => +oks => +hf2 => (+s0 = {Nt.State{mm, gs, pages, max2, oks} : Nt.State}; +e4 = {Nat.add(m, b) : Nat}; +z2 = {Nt.Wd.num{e4} : Nt.Wd}; +fe = {Ft.below(e4, A.Flat.end(f4), cap.wrote(f, hs, v, c), hi) : {Nt.Nat.fits(e4) == True{} : Bool}}; (Nt.Wd.num{w2}, (Ao.fetch(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{w2}, hf2, {==}, K.le.trans(1n, 8n, end, {==}, e8), Am.is.out([Am.Put{4n, Nt.Wd.num{v}}], Am.Puts(hs, ws), 0n, 1n, 0n, Nt.Wd.num{w2}, {==}, {==}, (Inr{{==}}, Unit{}), i1)), Inr{(before(b, w2, False{}, fits.less(w2, e4, K.le.trans(w2, b, e4, wb, L.le.up(m, b)), fe), O.lt.no(b, w2, wb)), (z2, (Ao.With(s0, Ao.Wrote(f4, 0n, z2)), (end.exp(b, m, fe), (Ao.store(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, z2, hf2, {==}, K.le.trans(1n, 8n, end, {==}, e8)), (Nt.Wd.num{0n}, ({==}, {==})))))))}))); \{}} : @s42: Nt.State -> @+hf2: {Nt.State.flat(s42) == f4 : Nt.Wd} -> D.Does(Take.tail(), q, Take.ls(b, m, a), s42, fs, Nt.Res.ret{Nt.Wd.num{0n}, High.s(s42, f4, Nat.add(m, b))})}(s4, Ao.flat.with(s, f4))), step.moves(s, s4, f5, As.moves.with(s, f4)), Ao.flat.with(s4, f5), put.eq(ds, max, f, hs, High(e, v), b, y, (Con{y, ds}, ({\{Tuple: +fine => \{Tuple: +w1067 => \{Tuple: +sz => +none => \{Tuple: in => \{Tuple: \{Tuple: _ => \{Tuple: g2 => \{Tuple: _ => \{Tuple: n5 => n6 => \{Tuple: w1 => \{Tuple: _ => \{Tuple: one => le => (+ws2 = Nt.Flat.ws(f); +e3 = Nat.add(m, b); +ws1 = Am.Puts(hs, ws2); +qs = High(e3, v); +ps = Au.Then(hs, qs); +low2 = {(%eb : Sp.Le(8n, _); Am.end.low(ds)) : Sp.Le(8n, b)}; +e2 = Equal.sym(Nat, A.Dir.end(ds), b, eb); +o1 = {out.then(hs, qs, 1n, 2n, Au.out.below(hs, b, e3, 1n, 2n, K.le.trans(2n, 8n, b, {==}, low2), ins), (Inr{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 1n, 2n)}; +o2 = {out.then(hs, qs, 2n, 4n, Au.out.below(hs, b, e3, 2n, 4n, K.le.trans(4n, 8n, b, {==}, low2), ins), (Inr{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 2n, 4n)}; +o5 = {out.then(hs, qs, 5n, 8n, Au.out.below(hs, b, e3, 5n, 8n, low2, ins), (Inl{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 5n, 8n)}; +o8 = {out.then(hs, qs, 8n, b, Au.out.below(hs, b, e3, 8n, b, K.le.refl(b), ins), (Inl{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 8n, b)}; +tp = {Au.then.puts(hs, qs, ws2) : {Am.Puts(ps, ws2) == Am.Puts(qs, ws1) : List<&2, Nt.Wd>}}; +bk = {Equal.sym(List<&2, Nt.Wd>, Am.Puts(ps, ws2), Am.Puts(qs, ws1), tp) : {Am.Puts(qs, ws1) == Am.Puts(ps, ws2) : List<&2, Nt.Wd>}}; ((((%e2 : A.Blk.fine(y, _); fine), (%e2 : A.Blk.in(y, Am.Puts(ps, ws2), _); %bk : A.Blk.in(y, _, b); ready.in(y, b, m, ws1, qs, (Inl{K.le.trans(5n, 8n, b, {==}, low2)}, (Inl{K.le.trans(1n, 8n, b, {==}, low2)}, Unit{})), (fine, (w1067, (sz, none)))))), Am.dir.out(ds, ps, ws2, (%e2 : Am.Out(ps, 8n, _); o8), in)), ((Inr{(%e2 : A.Is(Am.Puts(ps, ws2), 0n, Nt.Wd.num{Nat.add(A.Blk.size(y), _)}); %Equal.sym(Nat, A.Blk.size(y), m, sz) : A.Is(Am.Puts(ps, ws2), 0n, Nt.Wd.num{Nat.add(_, b)}); %bk : A.Is(_, 0n, Nt.Wd.num{e3}); Am.sets.same(Nt.Flat.sets(ws1, 4n, Nt.Wd.num{v}), 0n, Nt.Wd.num{e3}))}, (Af.gap.stay(ds, Con{y, ds}, ws2, ps, o2, +a2 => +k => z => Inr{z}, g2), ((v, ((%bk : A.Is(_, 4n, Nt.Wd.num{v}); Am.is.out([Am.Put{0n, Nt.Wd.num{e3}}], Nt.Flat.sets(ws1, 4n, Nt.Wd.num{v}), 4n, 5n, 4n, Nt.Wd.num{v}, {==}, {==}, (Inl{{==}}, Unit{}), Am.sets.same(ws1, 4n, Nt.Wd.num{v}))), fv)), ({\{Tuple: ch => \{Tuple: l2 => le2 => (+af = {Ad.after.new(ds, y, ds, Ad.after.refl(ds)) : A.Dir.after(ds, Con{y, ds})}; (Ad.chunk.up(ds, Con{y, ds}, Am.Puts(ps, ws2), af, ch), ((new(A.Dir.end(ds), Con{y, ds}), Ad.linked.up(ds, ds, Con{y, ds}, af, l2)), (%Equal.sym(Nat, A.Blk.vers(y), 0n, none) : Sp.Le(Nat.add(_, A.Dir.vers(ds)), Nat.add(A.Blk.logs(y), A.Dir.ents(ds))); K.le.trans(A.Dir.vers(ds), A.Dir.ents(ds), Nat.add(A.Blk.logs(y), A.Dir.ents(ds)), le2, L.le.up(A.Blk.logs(y), A.Dir.ents(ds))))))); \{}}; \{}} : @h22: A.Log.is(ds, Am.Puts(ps, ws2)) -> A.Log.is(Con{y, ds}, Am.Puts(ps, ws2))}(Af.log.stay(ds, ws2, ps, Am.out.less(ps, 5n, 8n, 5n, 6n, {==}, {==}, o5), n5)), Af.num.stay(ws2, ps, 5n, 8n, 6n, {==}, {==}, o5, n6))))), (Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws2, ps, o1, w1), ((%e2 : Sp.Le(Nat.add(A.Blk.size(y), _), A.Flat.end(f)); %Equal.sym(Nat, A.Blk.size(y), m, sz) : Sp.Le(Nat.add(_, b), A.Flat.end(f)); hi), (one, le)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+rd2: Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))) -> @h3: A.Flat.is(f, ds, max) -> A.Flat.is(Wrote(f, Au.Then(hs, High(Nat.add(m, b), v))), Con{y, ds}, max)}(rd, flat), (Inl{(eb, {==})}, Ad.stay.up(ds, y, ds, Ad.stay.refl(ds)))))))); \{}}; \{}}; \{}}; \{}} : @w02: Hp.Ex(Nat, w3 => Sp.And(A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{w3}), Sp.Le(w3, A.Dir.end(ds)))) -> @l3: Left.is(m, a) -> Taken(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y)}({\{Inl: \{Tuple: i => _ => (0n, (i, K.le.of_zero(A.Dir.end(ds)))); \{}}; \{Inr: i => (A.Dir.end(ds), (i, K.le.refl(A.Dir.end(ds)))); \{}}} : @h2: A.Ends.at(ds, Nt.Flat.ws(f)) -> Hp.Ex(Nat, w => Sp.And(A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{w}), Sp.Le(w, A.Dir.end(ds))))}(w0), l)
    case Inr{Tuple{+d, Tuple{+has, Tuple{_, +i3}}}}:
      {\{Tuple: +v2 => \{Tuple: +fv2 => +ev2 => (+ws3 = Nt.Flat.ws(f); +w4 = A.Dir.end(ds); +end4 = A.Flat.end(f); +e5 = {Nat.add(m, b) : Nat}; +z3 = {2n+Nat.add(Nat.add(d, m), b) : Nat}; +g4 = {Wrote(f, hs) : Nt.Wd}; +f42 = Left.f(g4, v2); +s43 = Ao.With(s, f42); +g0 = Low.f0(f42, e5); +g1 = Low.f1(f42, e5, d); +g22 = Low.f2(f42, e5, d); +u2 = {Low.s(s43, f42, e5, d) : Nt.State}; +e83 = {K.le.trans(8n, w4, end4, Am.end.low(ds), top) : Sp.Le(8n, end4)}; +zw = {Al.has.low(ds, b, A.Gap{Nat.add(d, m)}, has) : Sp.Le(z3, w4)}; +i12 = {Am.is.out(hs, ws3, 0n, 1n, 0n, Nt.Wd.num{w4}, {==}, {==}, Au.out.below(hs, b, e5, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), ins), zero.word(ds, Nt.Flat.ws(f), b, A.Gap{Nat.add(d, m)}, has, w0)) : A.Is(Am.Puts(hs, ws3), 0n, Nt.Wd.num{w4})}; +j3 = {Am.is.out(hs, ws3, 3n, 4n, 3n, Nt.Wd.num{z3}, {==}, {==}, Au.out.below(hs, b, e5, 3n, 4n, K.le.trans(4n, 8n, b, {==}, low), ins), i3) : A.Is(Am.Puts(hs, ws3), 3n, Nt.Wd.num{z3})}; taken.of(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y, u2, g22, take.start(s, q, b, m, g4, fs, found, hf, K.le.trans(5n, 8n, end4, {==}, e83), a, v2, i4, ev2, Nt.Res.ret{Nt.Wd.num{0n}, u2}, {\{Nt.State: +mm2 => +gs2 => +pages2 => +max22 => +oks2 => +hf22 => (+s02 = {Nt.State{mm2, gs2, pages2, max22, oks2} : Nt.State}; +e32 = {Nat.add(m, b) : Nat}; +end3 = A.Flat.end(f42); +z22 = {Nt.Wd.num{e32} : Nt.Wd}; +x2 = {End.exp(b, m) : Maybe<&2, Nt.Wd>}; +le3 = {L.eq.le(Nat.add(e32, 2n+d), z3, L.eq([d, m, b], [], L.P{L.P{L.V{1n}, L.V{2n}}, L.P{L.C{2n}, L.V{0n}}}, L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, {==})) : Sp.Le(Nat.add(e32, 2n+d), z3)}; +in1 = {L.le([e32, d, z3, end3], [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], L.P{L.C{2n}, L.V{0n}}, L.V{3n}, (le3, (K.le.trans(z3, w4, end4, zw, top), {==}))) : Sp.Le(2n+e32, end3)}; +in0 = {K.le.trans(1n+e32, 2n+e32, end3, L.le.up(1n, 1n+e32), in1) : Sp.Le(1n+e32, end3)}; +fe2 = {Ft.below(e32, end3, cap.wrote(f, hs, v2, c), K.le.trans(e32, 1n+e32, end3, L.le.up(1n, e32), in0)) : {Nt.Nat.fits(e32) == True{} : Bool}}; +fc = {Ft.below(2n+d, end3, cap.wrote(f, hs, v2, c), L.le([e32, d, z3, end3], [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], L.P{L.C{2n}, L.V{1n}}, L.V{3n}, (le3, (K.le.trans(z3, w4, end4, zw, top), {==})))) : {Nt.Nat.fits(2n+d) == True{} : Bool}}; +ex = {end.exp(b, m, fe2) : {x2 == Some{z22} : Maybe<&2, Nt.Wd>}}; +f0 = Low.f0(f42, e32); +f1 = Low.f1(f42, e32, d); +f2 = Low.f2(f42, e32, d); +s1 = Ao.With(s02, f0); +s2 = Ao.With(s1, f1); (Nt.Wd.num{w4}, (Ao.fetch(s02, f42, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{w4}, hf22, {==}, K.le.trans(1n, 8n, end3, {==}, e83), Am.is.out([Am.Put{4n, Nt.Wd.num{v2}}], Am.Puts(hs, ws3), 0n, 1n, 0n, Nt.Wd.num{w4}, {==}, {==}, (Inr{{==}}, Unit{}), i12)), Inl{(before(b, w4, True{}, Ft.below(w4, end3, cap.wrote(f, hs, v2, c), top), O.lt.yes(b, w4, L.le([d, m, b, w4], [L.F{L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, L.V{3n}}], L.P{L.C{1n}, L.V{2n}}, L.V{3n}, (zw, {==})))), (Nt.Wd.num{z3}, (Ao.fetch(s02, f42, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{z3}, hf22, {==}, K.le.trans(4n, 8n, end3, {==}, e83), Am.is.out([Am.Put{4n, Nt.Wd.num{v2}}], Am.Puts(hs, ws3), 3n, 4n, 3n, Nt.Wd.num{z3}, {==}, {==}, (Inr{{==}}, Unit{}), j3)), (Nt.Wd.num{0n}, (s1, ({==}, (Ao.store(s02, f42, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, x2), e32, Nt.Wd.num{0n}, hf22, Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, x2, Nt.Wd.adr{0n}, z22, Some{Nt.Wd.adr{e32}}, {==}, ex, Ao.plus(0n, e32, e32, K.add.zero(e32), fe2)), in0), (Nt.Wd.num{2n+d}, (s2, (Ao.op.at(Nt.Op.sub{}, Some{Nt.Wd.num{z3}}, x2, Nt.Wd.num{z3}, z22, Some{Nt.Wd.num{2n+d}}, {==}, ex, (%L.eq([d, m, b], [], L.P{L.P{L.V{1n}, L.V{2n}}, L.P{L.C{2n}, L.V{0n}}}, L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, {==}) : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{_}, z22) == Some{Nt.Wd.num{2n+d}} : Maybe<&2, Nt.Wd>}; Gc.less(e32, 2n+d, fc))), (Ao.store(s1, f0, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{1n}}, x2), 1n+e32, Nt.Wd.num{2n+d}, Ao.flat.with(s02, f0), Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{1n}}, x2, Nt.Wd.adr{1n}, z22, Some{Nt.Wd.adr{1n+e32}}, {==}, ex, Ao.plus(1n, e32, 1n+e32, L.eq([e32], [], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}), Ft.below(1n+e32, end3, cap.wrote(f, hs, v2, c), in0))), in1), (z22, (Ao.With(s2, f2), (ex, (Ao.store(s2, f1, Some{Nt.Wd.adr{2n}}, 2n, z22, Ao.flat.with(s1, f1), {==}, K.le.trans(3n, 8n, end3, {==}, e83)), (Nt.Wd.num{0n}, ({==}, {==})))))))))))))))))}))); \{}} : @s422: Nt.State -> @+hf22: {Nt.State.flat(s422) == f42 : Nt.Wd} -> D.Does(Take.tail(), q, Take.ls(b, m, a), s422, fs, Nt.Res.ret{Nt.Wd.num{0n}, Low.s(s422, f42, Nat.add(m, b), d)})}(s43, Ao.flat.with(s, f42))), step.moves(s, Ao.With(Ao.With(s43, g0), g1), g22, step.moves(s, Ao.With(s43, g0), g1, step.moves(s, s43, g0, As.moves.with(s, f42)))), Ao.flat.with(Ao.With(Ao.With(s43, g0), g1), g22), put.eq(ds, max, f, hs, Low(e5, v2, d), b, y, {\{Tuple: +fine2 => \{Tuple: +w1068 => \{Tuple: +sz2 => +none2 => \{Tuple: in2 => \{Tuple: \{Tuple: w03 => \{Tuple: _ => \{Tuple: _ => \{Tuple: n52 => n62 => \{Tuple: w12 => \{Tuple: +top2 => \{Tuple: one2 => le4 => (+e22 = Nat.add(m, b); +ws22 = Nt.Flat.ws(f); +end2 = A.Flat.end(f); +ws12 = Am.Puts(hs, ws22); +qs2 = Low(e22, v2, d); +ps2 = Au.Then(hs, qs2); +low22 = {Al.has.from(ds, b, A.Gap{Nat.add(d, m)}, has) : Sp.Le(8n, b)}; +be = {L.le.up(m, b) : Sp.Le(b, e22)}; +e82 = {K.le.trans(8n, b, e22, low22, be) : Sp.Le(8n, e22)}; +f8 = {K.le.trans(8n, e22, 1n+e22, e82, L.le.up(1n, e22)) : Sp.Le(8n, 1n+e22)}; +o0 = {out.then(hs, qs2, 0n, 1n, Au.out.below(hs, b, e22, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low22), ins), (Inr{{==}}, (Inr{K.le.trans(1n, 8n, e22, {==}, e82)}, (Inr{K.le.trans(1n, 8n, 1n+e22, {==}, f8)}, (Inr{{==}}, Unit{}))))) : Am.Out(ps2, 0n, 1n)}; +o12 = {out.then(hs, qs2, 1n, 2n, Au.out.below(hs, b, e22, 1n, 2n, K.le.trans(2n, 8n, b, {==}, low22), ins), (Inr{{==}}, (Inr{K.le.trans(2n, 8n, e22, {==}, e82)}, (Inr{K.le.trans(2n, 8n, 1n+e22, {==}, f8)}, (Inr{{==}}, Unit{}))))) : Am.Out(ps2, 1n, 2n)}; +o3 = {out.then(hs, qs2, 3n, 4n, Au.out.below(hs, b, e22, 3n, 4n, K.le.trans(4n, 8n, b, {==}, low22), ins), (Inr{{==}}, (Inr{K.le.trans(4n, 8n, e22, {==}, e82)}, (Inr{K.le.trans(4n, 8n, 1n+e22, {==}, f8)}, (Inl{{==}}, Unit{}))))) : Am.Out(ps2, 3n, 4n)}; +o52 = {out.then(hs, qs2, 5n, 8n, Au.out.below(hs, b, e22, 5n, 8n, low22, ins), (Inl{{==}}, (Inr{e82}, (Inr{f8}, (Inl{{==}}, Unit{}))))) : Am.Out(ps2, 5n, 8n)}; +o82 = {out.then(hs, qs2, 8n, b, Au.out.below(hs, b, e22, 8n, b, K.le.refl(b), ins), (Inl{{==}}, (Inr{be}, (Inr{K.le.trans(b, e22, 1n+e22, be, L.le.up(1n, e22))}, (Inl{{==}}, Unit{}))))) : Am.Out(ps2, 8n, b)}; +g3 = {2n+Nat.add(Nat.add(d, m), b) : Nat}; +up = {out.then(hs, qs2, g3, end2, Au.out.above(hs, b, e22, g3, end2, L.le([m, b, d], [], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, {==}), ins), (Inl{L.le([m, b, d], [L.F{L.C{8n}, L.V{1n}}], L.C{5n}, L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, (low22, {==}))}, (Inl{L.le([m, b, d], [], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, {==})}, (Inl{L.le([m, b, d], [], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, {==})}, (Inl{L.le([m, b, d], [L.F{L.C{8n}, L.V{1n}}], L.C{3n}, L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, (low22, {==}))}, Unit{}))))) : Am.Out(ps2, g3, end2)}; +sum = {L.eq([d, m, b], [], L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, {==}) : {g3 == 2n+Nat.add(d, e22) : Nat}}; +wa = Nt.Flat.sets(ws12, 4n, Nt.Wd.num{v2}); +wb2 = Nt.Flat.sets(wa, e22, Nt.Wd.num{0n}); +wc = Nt.Flat.sets(wb2, 1n+e22, Nt.Wd.num{2n+d}); +tp2 = {Au.then.puts(hs, qs2, ws22) : {Am.Puts(ps2, ws22) == Am.Puts(qs2, ws12) : List<&2, Nt.Wd>}}; +bk2 = {Equal.sym(List<&2, Nt.Wd>, Am.Puts(ps2, ws22), Am.Puts(qs2, ws12), tp2) : {Am.Puts(qs2, ws12) == Am.Puts(ps2, ws22) : List<&2, Nt.Wd>}}; +e42 = {K.le.trans(5n, 8n, e22, {==}, e82) : Sp.Le(5n, e22)}; +nx = {(%bk2 : A.Blk.in(y, _, b); ready.in(y, b, m, ws12, qs2, (Inl{K.le.trans(5n, 8n, b, {==}, low22)}, (Inr{K.le.refl(e22)}, (Inr{L.le.up(1n, e22)}, (Inl{K.le.trans(3n, 8n, b, {==}, low22)}, Unit{})))), (fine2, (w1068, (sz2, none2))))) : A.Blk.in(y, Am.Puts(ps2, ws22), b)}; +ng = {(%bk2 : A.Blk.in(A.Gap{d}, _, e22); (Am.is.out([Am.Put{1n+e22, Nt.Wd.num{2n+d}}, Am.Put{2n, Nt.Wd.num{e22}}], wb2, e22, 1n+e22, e22, Nt.Wd.num{0n}, K.le.refl(e22), K.le.refl(1n+e22), (Inr{K.le.refl(1n+e22)}, (Inl{K.le.trans(3n, 8n, e22, {==}, e82)}, Unit{})), Am.sets.same(wa, e22, Nt.Wd.num{0n})), Am.is.out([Am.Put{2n, Nt.Wd.num{e22}}], wc, 1n+e22, 2n+e22, 1n+e22, Nt.Wd.num{2n+d}, K.le.refl(1n+e22), K.le.refl(2n+e22), (Inl{K.le.trans(3n, 8n, 1n+e22, {==}, f8)}, Unit{}), Am.sets.same(wb2, 1n+e22, Nt.Wd.num{2n+d})))) : A.Blk.in(A.Gap{d}, Am.Puts(ps2, ws22), e22)}; +ze = {Equal.cong(Nat, Nat, x => Nat.add(x, b), A.Blk.size(y), m, sz2) : {Nat.add(A.Blk.size(y), b) == e22 : Nat}}; {\{Tuple: +xs => \{Tuple: d2 => \{Tuple: +ee => \{Tuple: hx => \{Tuple: hg => \{Tuple: +sp => af0 => (+af2 = {af0 : Ad.Stay(ds, xs)}; (xs, ((d2, ((Inr{(%Equal.sym(Nat, A.Dir.end(xs), A.Dir.end(ds), ee) : A.Is(Am.Puts(ps2, ws22), 0n, Nt.Wd.num{_}); Am.is.out(ps2, ws22, 0n, 1n, 0n, Nt.Wd.num{A.Dir.end(ds)}, {==}, {==}, o0, zero.word(ds, ws22, b, A.Gap{Nat.add(d, m)}, has, w03)))}, (Inr{(e22, (d, ((%ze : A.Dir.has(xs, _, A.Gap{d}); hg), ((%bk2 : A.Is(_, 2n, Nt.Wd.num{e22}); Am.sets.same(wc, 2n, Nt.Wd.num{e22})), (%sum : A.Is(Am.Puts(ps2, ws22), 3n, Nt.Wd.num{_}); Am.is.out(ps2, ws22, 3n, 4n, 3n, Nt.Wd.num{g3}, {==}, {==}, o3, i3))))))}, ((v2, ((%bk2 : A.Is(_, 4n, Nt.Wd.num{v2}); Am.is.out([Am.Put{e22, Nt.Wd.num{0n}}, Am.Put{1n+e22, Nt.Wd.num{2n+d}}, Am.Put{2n, Nt.Wd.num{e22}}], wa, 4n, 5n, 4n, Nt.Wd.num{v2}, {==}, {==}, (Inr{e42}, (Inr{K.le.trans(5n, e22, 1n+e22, e42, L.le.up(1n, e22))}, (Inl{{==}}, Unit{}))), Am.sets.same(ws12, 4n, Nt.Wd.num{v2}))), fv2)), ({\{Tuple: ch2 => \{Tuple: l22 => le22 => (Ad.chunk.up(ds, xs, Am.Puts(ps2, ws22), Ad.stay.after(ds, xs, af2), ch2), (split.linked(ds, xs, b, y, d, Nat.add(d, m), xs, +a22 => new(a22, xs), sp, Ad.linked.up(ds, ds, xs, Ad.stay.after(ds, xs, af2), l22)), (%split.vers(ds, xs, b, y, d, Nat.add(d, m), none2, sp) : Sp.Le(_, A.Dir.ents(xs)); K.le.trans(A.Dir.vers(ds), A.Dir.ents(ds), A.Dir.ents(xs), le22, split.ents(ds, xs, b, y, d, Nat.add(d, m), sp))))); \{}}; \{}} : @h23: A.Log.is(ds, Am.Puts(ps2, ws22)) -> A.Log.is(xs, Am.Puts(ps2, ws22))}(Af.log.stay(ds, ws22, ps2, Am.out.less(ps2, 5n, 8n, 5n, 6n, {==}, {==}, o52), n52)), Af.num.stay(ws22, ps2, 5n, 8n, 6n, {==}, {==}, o52, n62))))), (Af.w.one(Nt.Flat.pages(f), end2, ws22, ps2, o12, w12), ((%Equal.sym(Nat, A.Dir.end(xs), A.Dir.end(ds), ee) : Sp.Le(_, Nat.mul(Nt.Flat.pages(f), Nt.Page.words())); top2), (one2, le4))))), (hx, af2)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h32: Hp.Ex(List<&2, A.Blk>, xs2 => Added(ds, Am.Puts(ps2, ws22), b, y, d, Nat.add(d, m), xs2)) -> Put.in(ds, max, Nt.Wd.flat{Am.Puts(ps2, ws22), Nt.Flat.pages(f)}, b, y)}(gap.split(ds, ws22, ps2, end2, b, y, d, Nat.add(d, m), (%Equal.sym(Nat, A.Blk.size(y), m, sz2) : {2n+Nat.add(d, _) == 2n+Nat.add(d, m) : Nat}; {==}), top2, o82, up, fine2, nx, (%Equal.sym(Nat, Nat.add(A.Blk.size(y), b), e22, ze) : A.Blk.in(A.Gap{d}, Am.Puts(ps2, ws22), _); ng), in2, has))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+rd22: Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))) -> @h4: A.Flat.is(f, ds, max) -> Put.in(ds, max, Wrote(f, Au.Then(hs, Low(Nat.add(m, b), v2, d))), b, y)}(rd, flat)))); \{}}; \{}} : @l4: Left.is(m, a) -> Taken(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y)}(l)

# LAW: Rt.array.take makes a block of what the writes hs put in a free place
def take.run(+q: Nat, +y: A.Blk, +b: Nat, +m: Nat, +hs: List<&2, Am.Put>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Take.found(fs), +hf: {Nt.State.flat(s) == Wrote(f, hs) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), new: @+a: Nat -> @+zs: List<&2, A.Blk> -> A.Blk.linked(y, a, zs),
  +flat: A.Flat.is(f, ds, max), +place: Af.Place(ds, Nt.Flat.ws(f), m, b), +ins: Au.Inside(hs, b, Nat.add(m, b)), +rd: Ready(y, b, m, Am.Puts(hs, Nt.Flat.ws(f))), +hi: Sp.Le(Nat.add(m, b), A.Flat.end(f))) -> Taken(ds, max, s, Take.run(1n+q, b, m, s, fs), b, y):
  (_, ((+w0, (_, ((+a, (+i4, +fa)), _))), (_, (+top, _)))) = flat
  +ws = Nt.Flat.ws(f)
  +low = {Af.place.low(ds, ws, m, b, place) : Sp.Le(8n, b)}
  take.at(q, y, b, m, hs, ds, max, s, f, fs, found, hf, c, new, flat, ins, rd, hi, low, w0, top, a, Am.is.out(hs, ws, 4n, 5n, 4n, Nt.Wd.num{a}, {==}, {==}, Au.out.below(hs, b, Nat.add(m, b), 4n, 5n, K.le.trans(5n, 8n, b, {==}, low), ins), i4), {\{Inl: +l => (0n, ({==}, (%Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{m}, Nt.Wd.num{a}), Some{False{}}, O.less.no(m, a, l)) : {Nt.Exp.if.run(_, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{a}, Nt.Wd.num{m}), Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}; {==}))); \{Inr: +l => (+v = Nat.sub(a, m); +fv = {fits.less(v, a, St.sub.le(a, m), fa) : {Nt.Nat.fits(v) == True{} : Bool}}; (v, (fv, (%Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{m}, Nt.Wd.num{a}), Some{True{}}, O.less.yes(m, a, l)) : {Nt.Exp.if.run(_, Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{a}, Nt.Wd.num{m}), Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>}; O.sub(a, m, K.le.trans(m, 1n+m, a, L.le.up(1n, m), l), fv))))); \{}}} : @h2: Sp.Alt(Sp.Le(a, m), Sp.Le(1n+m, a)) -> Left.is(m, a)}(M.le.or(a, m)), place)
