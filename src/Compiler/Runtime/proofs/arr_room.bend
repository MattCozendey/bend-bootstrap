# arrays: Rt.array.high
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
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_state.bend as As
import ./arr_fill.bend as Af
import ./arr_look.bend as Al
import ./arr_dir.bend as Ad

# A grow
# ------

# f with n pages more
def Grown(+f: Nt.Wd, n: Nat) -> Nt.Wd:
  Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(n, Nt.Flat.pages(f))}

def Grow.ends(+s: Nt.State, +f: Nt.Wd, +n: Nat, +max: Nat, r: Nt.Made) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({r == Nt.Made{w, t} : Nt.Made}, Sp.And(As.Moves(s, t),
    Sp.Alt(Sp.And({w == Nt.Wd.none{} : Nt.Wd}, {Nt.State.flat(t) == f : Nt.Wd}),
      Sp.And(Hp.Ex(Nat, p => {w == Nt.Wd.num{p} : Nt.Wd}), Sp.And({Nt.State.flat(t) == Grown(f, n) : Nt.Wd}, Sp.Le(Nat.add(n, Nt.Flat.pages(f)), max))))))))

def grow.ok(ok: Bool, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +rest: List<&2, Bool>, +drop: As.Drops(oks, rest), +n: Nat, +le: Sp.Le(Nat.add(n, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max)) ->
  Grow.ends(Nt.State{m, gs, pages, max, oks}, Nt.Mem.get(m, Nt.Flat.at()), n, max, Nt.State.flat.grow.ok(ok, n, Nt.Mem.get(m, Nt.Flat.at()), m, gs, pages, max, rest)):
  match ok:
    case True{}:
      +f = Nt.Mem.get(m, Nt.Flat.at())
      +p = Nt.Flat.pages(f)
      (Nt.Wd.num{p}, (Nt.State{Nt.Wds.set(m, Nt.Flat.at(), Grown(f, n)), gs, pages, max, rest}, ({==}, ((Inr{(Grown(f, n), {==})}, ({==}, ({==}, ({==}, drop)))), Inr{((p, {==}), (M.get.same(m, Nt.Flat.at(), Grown(f, n)), le))}))))
    case False{}:
      (Nt.Wd.none{}, (Nt.State{m, gs, pages, max, rest}, ({==}, ((Inl{{==}}, ({==}, ({==}, ({==}, drop)))), Inl{({==}, {==})}))))

def grow.goes(s: Nt.State, +f: Nt.Wd, +n: Nat, +max: Nat, hf: {Nt.State.flat(s) == f : Nt.Wd}, hm: {Sp.State.max(s) == max : Nat}) -> Grow.ends(s, f, n, max, Nt.State.flat.grow(s, n)):
  match s:
    case Nt.State{+m, +gs, +pages, +max0, +oks}:
      %hf : Grow.ends(s, _, n, max, Nt.State.flat.grow(s, n))
      %hm : Grow.ends(s, Nt.Mem.get(m, Nt.Flat.at()), n, _, Nt.State.flat.grow(s, n))
      {\{True: \{Con: +ok => +rest => +e2 => grow.ok(ok, m, gs, pages, max0, Con{ok, rest}, rest, Inr{As.drops.refl(rest)}, n, e2); \{Nil: +e2 => grow.ok(True{}, m, gs, pages, max0, Nil{}, Nil{}, {==}, n, e2); \{}}}; \{False: +oks0 => +e2 => (Nt.Wd.none{}, (Nt.State{m, gs, pages, max0, oks0}, ({==}, ((Inl{{==}}, ({==}, ({==}, ({==}, As.drops.refl(oks0))))), Inl{({==}, {==})})))); \{}}} : @b2: Bool -> @oks2: List<&2, Bool> -> @+e2: {Nat.is_le(Nat.add(n, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max0) == b2 : Bool} -> Grow.ends(Nt.State{m, gs, pages, max0, oks2}, Nt.Mem.get(m, Nt.Flat.at()), n, max0, Nt.State.flat.grow.if(b2, n, Nt.Mem.get(m, Nt.Flat.at()), m, gs, pages, max0, oks2))}(Nat.is_le(Nat.add(n, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max0), oks, {==})

# The two numbers
# ---------------

def pick.some(+x: Nat, +c: Nat, +h: Sp.Le(1n, c)) -> {Nt.Exp.if.run(Some{Nat.is_eq(c, 0n)}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{c}}) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nat.is_eq(c, 0n), False{}, M.ne.gt(c, 0n, h)) : {Nt.Exp.if.run(Some{_}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{c}}) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}
  {==}

# the word at y is a number c, and with it the code gets the number e
def Reads(+ws: List<&2, Nt.Wd>, +y: Nat, +x: Nat, +e: Nat) -> Data:
  Hp.Ex(Nat, c => Sp.And(A.Is(ws, y, Nt.Wd.num{c}), {Nt.Exp.if.run(Some{Nat.is_eq(c, 0n)}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{c}}) == Some{Nt.Wd.num{e}} : Maybe<&2, Nt.Wd>}))

# The memory with more pages
# --------------------------

# f with n pages more, and with its new end
def More(+f: Nt.Wd, +n: Nat) -> Nt.Wd:
  Ao.Wrote(Grown(f, n), 1n, Nt.Wd.num{A.Flat.end(Grown(f, n))})

def grown.end(+f: Nt.Wd, +n: Nat) -> {Nat.add(Nat.mul(n, Nt.Page.words()), A.Flat.end(f)) == A.Flat.end(Grown(f, n)) : Nat}:
  Equal.sym(Nat, Nat.mul(Nat.add(n, Nt.Flat.pages(f)), Nt.Page.words()), Nat.add(Nat.mul(n, Nt.Page.words()), A.Flat.end(f)), L.mul.add(n, Nt.Flat.pages(f), Nt.Page.words()))

def grown.le(+f: Nt.Wd, +n: Nat) -> Sp.Le(A.Flat.end(f), A.Flat.end(Grown(f, n))):
  %grown.end(f, n) : Sp.Le(A.Flat.end(f), _)
  L.le.up(Nat.mul(n, Nt.Page.words()), A.Flat.end(f))

def page.two(p: Nat, one: Sp.Le(1n, p)) -> Sp.Le(2n, Nat.mul(p, Nt.Page.words())):
  match p:
    case 0n:
      K.ff(Sp.Le(2n, 0n), one)
    case 1n+(+q):
      K.le.trans(2n, Nt.Page.words(), Nat.add(Nt.Page.words(), Nat.mul(q, Nt.Page.words())), {==}, K.le.add(Nt.Page.words(), Nat.mul(q, Nt.Page.words())))

def two(+g: Nat, +f: Nt.Wd, one: Sp.Le(1n, Nt.Flat.pages(f))) -> Ao.In(Grown(f, g), 1n):
  K.le.trans(2n, A.Flat.end(f), A.Flat.end(Grown(f, g)), page.two(Nt.Flat.pages(f), one), grown.le(f, g))

# The loop
# --------

def High.run(+k: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.high()}, [Nt.Wd.num{n}], s, fs)

def High.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.high()}) == Some{Rt.Fun.array.high()} : Maybe<&2, Nt.Fun>}

# n words from the end of the directory on, or none
def High.got(+ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({r == Nt.Res.ret{w, t} : Nt.Res}, Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), ds, max),
    Sp.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sp.And({w == Nt.Wd.num{A.Dir.end(ds)} : Nt.Wd}, Sp.Le(Nat.add(n, A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t))))))))))

def Room.does(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State) -> Data:
  Hp.Ex(Nt.Wd, +w => Hp.Ex(Nt.State, +u => Sp.And(D.Does(c, q, ls, t, fs, Nt.Res.ret{w, u}), Sp.And(As.Moves(s, u), Sp.And(A.Flat.is(Nt.State.flat(u), ds, max), Sp.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sp.And({w == Nt.Wd.num{A.Dir.end(ds)} : Nt.Wd}, Sp.Le(Nat.add(n, A.Dir.end(ds)), A.Flat.end(Nt.State.flat(u))))))))))

# the run with q steps
def Room.less(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  @+t: Nt.State -> @+f: Nt.Wd -> {Nt.State.flat(t) == f : Nt.Wd} -> {Sp.State.max(t) == max : Nat} -> A.Flat.is(f, ds, max) -> Sp.Le(1n+max, Nat.add(q, Nt.Flat.pages(f))) -> High.got(ds, max, n, t, High.run(q, n, t, fs))

def moves.max(s: Nt.State, t: Nt.State, +max: Nat, h: As.Moves(s, t), e: {Sp.State.max(s) == max : Nat}) -> {Sp.State.max(t) == max : Nat}:
  match s t h:
    case Nt.State{_, _, _, +max0, _} Nt.State{_, _, _, +max1, _} Tuple{_, Tuple{_, Tuple{_, Tuple{g, _}}}}:
      Equal.trans(Nat, max1, max0, max, g, e)

def with.max(s: Nt.State, -f: Nt.Wd, +max: Nat, e: {Sp.State.max(s) == max : Nat}) -> {Sp.State.max(Ao.With(s, f)) == max : Nat}:
  match s:
    case Nt.State{_, _, _, _, _}:
      e

def page.cap(+f: Nt.Wd, +n: Nat, +e: {Nt.Flat.pages(f) == n : Nat}, h: Sp.Le(n, U32.to_nat(Sp.Pages.most()))) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(f)):
  +g = {Equal.cong(Nat, Nat, x => Nat.mul(x, Nt.Page.words()), n, Nt.Flat.pages(f), Equal.sym(Nat, Nt.Flat.pages(f), n, e)) : {Nat.mul(n, Nt.Page.words()) == A.Flat.end(f) : Nat}}
  %g : Ft.Cap(Sp.Pages.most(), _)
  Ft.cap.of(Sp.Pages.most(), n, h)

# after the grow of g pages, that the engine gave
def more.all(+q: Nat, +g: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +rest: List<&2, Nt.Wd>, +t: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +s: Nt.State, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(t) == Grown(f, g) : Nt.Wd}, +hm: {Sp.State.max(t) == max : Nat}, +one: Sp.Le(1n, Nt.Flat.pages(f)), +mv: As.Moves(s, t), +is0: A.Flat.is(f, ds, max), +le: Sp.Le(Nat.add(g, Nt.Flat.pages(f)), max), +some: Sp.Le(1n, g), +steps: Sp.Le(1n+max, 1n+Nat.add(q, Nt.Flat.pages(f))), ih: Room.less(q, n, ds, max, fs)) ->
  Room.does(Rt.Room.more(g), q, Con{Nt.Wd.num{n}, Con{x, Con{y, Con{z, Con{Nt.Wd.num{A.Flat.end(f)}, rest}}}}}, t, fs, ds, max, n, s):
  +p = Nt.Flat.pages(f)
  {\{Tuple: +w2 => \{Tuple: +u => \{Tuple: run => \{Tuple: m2 => \{Tuple: is2 => a => (w2, (u, ({\{Nt.State: +m3 => +gs => +pages => +max0 => +oks => hf2 => run2 => (+e2 = A.Flat.end(Grown(f, g)); (Nt.Wd.num{e2}, (Nt.State{Nt.Wds.set(m3, Nt.Flat.at(), More(f, g)), gs, pages, max0, oks}, (Ao.op.at(Nt.Op.add{}, Some{Nt.Wd.num{A.Flat.end(f)}}, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{g}), Nt.Wd.num{A.Flat.end(f)}, Nt.Wd.num{Nat.mul(g, Nt.Page.words())}, Some{Nt.Wd.num{e2}}, {==}, Ao.mul(Nt.Page.words(), g, Ft.below(Nat.mul(g, Nt.Page.words()), e2, page.cap(Grown(f, g), Nat.add(g, p), {==}, K.le.trans(Nat.add(g, p), max, U32.to_nat(Sp.Pages.most()), le, most)), (%grown.end(f, g) : Sp.Le(Nat.mul(g, Nt.Page.words()), _); K.le.add(Nat.mul(g, Nt.Page.words()), A.Flat.end(f))))), Ao.add(A.Flat.end(f), Nat.mul(g, Nt.Page.words()), e2, grown.end(f, g), Ft.below(e2, e2, page.cap(Grown(f, g), Nat.add(g, p), {==}, K.le.trans(Nat.add(g, p), max, U32.to_nat(Sp.Pages.most()), le, most)), K.le.refl(e2)))), (Ao.store(Nt.State{m3, gs, pages, max0, oks}, Grown(f, g), Some{Nt.Wd.adr{1n}}, 1n, Nt.Wd.num{e2}, hf2, {==}, two(g, f, one)), ([Nt.Wd.num{n}], ({==}, run2))))))); \{}} : @t2: Nt.State -> @hf2: {Nt.State.flat(t2) == Grown(f, g) : Nt.Wd} -> @run2: {High.run(q, n, Ao.With(t2, More(f, g)), fs) == Nt.Res.ret{w2, u} : Nt.Res} -> D.Does(Rt.Room.more(g), q, Con{Nt.Wd.num{n}, Con{x, Con{y, Con{z, Con{Nt.Wd.num{A.Flat.end(f)}, rest}}}}}, t2, fs, Nt.Res.ret{w2, u})}(t, hf, run), (As.moves.trans(s, Ao.With(t, More(f, g)), u, As.moves.trans(s, t, Ao.With(t, More(f, g)), mv, As.moves.with(t, More(f, g))), m2), (is2, a))))); \{}}; \{}}; \{}}; \{}}; \{}} : @h4: High.got(ds, max, n, Ao.With(t, More(f, g)), High.run(q, n, Ao.With(t, More(f, g)), fs)) -> Room.does(Rt.Room.more(g), q, Con{Nt.Wd.num{n}, Con{x, Con{y, Con{z, Con{Nt.Wd.num{A.Flat.end(f)}, rest}}}}}, t, fs, ds, max, n, s)}(ih(Ao.With(t, More(f, g)), More(f, g), Ao.flat.with(t, More(f, g)), with.max(t, More(f, g), max, hm), {\{Tuple: in => \{Tuple: \{Tuple: w0 => \{Tuple: g2 => \{Tuple: n4 => \{Tuple: n5 => n6 => \{Tuple: _ => \{Tuple: end => \{Tuple: one2 => _ => (+w = {Nt.Wd.num{A.Flat.end(Grown(f, g))} : Nt.Wd}; +ws = Nt.Flat.ws(f); +ps = {[Am.Put{1n, w}] : List<&2, Am.Put>}; +o = {(Inl{{==}}, Unit{}) : Am.Out(ps, 2n, 8n)}; (Am.dir.out(ds, [Am.Put{1n, w}], Nt.Flat.ws(f), (Inl{{==}}, Unit{}), in), (({\{Inl: \{Tuple: i => e => Inl{(Equal.trans(Nt.Wd, A.At(Nt.Flat.sets(Nt.Flat.ws(f), 1n, w), 0n), A.At(Nt.Flat.ws(f), 0n), Nt.Wd.num{0n}, Am.sets.other(Nt.Flat.ws(f), 1n, 0n, w, {==}), i), e)}; \{}}; \{Inr: i => Inr{Equal.trans(Nt.Wd, A.At(Nt.Flat.sets(Nt.Flat.ws(f), 1n, w), 0n), A.At(Nt.Flat.ws(f), 0n), Nt.Wd.num{A.Dir.end(ds)}, Am.sets.other(Nt.Flat.ws(f), 1n, 0n, w, {==}), i)}; \{}}} : @h2: Sp.Alt(Sp.And(A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)})) -> Sp.Alt(Sp.And(A.Is(Nt.Flat.sets(Nt.Flat.ws(f), 1n, w), 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(Nt.Flat.sets(Nt.Flat.ws(f), 1n, w), 0n, Nt.Wd.num{A.Dir.end(ds)}))}(w0), (Af.gap.stay(ds, ds, ws, ps, (Inl{{==}}, Unit{}), +y2 => +m => z2 => z2, g2), (Af.num.stay(ws, ps, 2n, 8n, 4n, {==}, {==}, o, n4), (Af.log.stay(ds, ws, ps, (Inl{{==}}, Unit{}), n5), Af.num.stay(ws, ps, 2n, 8n, 6n, {==}, {==}, o, n6))))), (Inr{Am.sets.same(Nt.Flat.ws(f), 1n, w)}, (K.le.trans(A.Dir.end(ds), A.Flat.end(f), A.Flat.end(Grown(f, g)), end, grown.le(f, g)), (K.le.trans(1n, Nt.Flat.pages(f), Nat.add(g, Nt.Flat.pages(f)), one2, L.le.up(g, Nt.Flat.pages(f))), le)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h3: A.Flat.is(f, ds, max) -> A.Flat.is(More(f, g), ds, max)}(is0), L.le([max, q, g, p], [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{3n}}}}, L.F{L.C{1n}, L.V{2n}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, (steps, (some, {==})))))

def imm(t: Nt.State, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(t, Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      {==}

# is the word in the local i none
def none.test(t: Nt.State, +i: Nat, +w: Nt.Wd, +b: Bool, +ls: List<&2, Nt.Wd>, +has: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, h: {Nt.Exp.test.run(Nt.Test.none{}, Some{w}, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.test(t, Nt.Test.none{}, Rt.L(i), Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{w}, has) : {Nt.Exp.test.run(Nt.Test.none{}, _, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}
      h

def ret.does(t: Nt.State, +q: Nat, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>) -> D.Does(Rt.Ret(w), q, ls, t, fs, Nt.Res.ret{w, t}):
  match t:
    case Nt.State{_, _, _, _, _}:
      (w, ({==}, {==}))

# the locals of the loop
def Room.ls(+n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +f: Nt.Wd, +rest: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{Nt.Wd.num{n}, Con{x, Con{y, Con{z, Con{Nt.Wd.num{A.Flat.end(f)}, rest}}}}}

def then.no(+g: Nat, +i: Nat, +no: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, has: {Nt.Wds.get(ls, i) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>},
  h: Room.does(no, q, ls, t, fs, ds, max, n, s)) -> Room.does(Rt.Room.then(g, i, no), q, ls, t, fs, ds, max, n, s):
  (+w, (+u, (d, e))) = h
  (w, (u, (Inl{(none.test(t, i, Nt.Wd.none{}, True{}, ls, has, {==}), d)}, e)))

def then.more(+g: Nat, +i: Nat, +no: Nt.Ins, +p: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, has: {Nt.Wds.get(ls, i) == Some{Nt.Wd.num{p}} : Maybe<&2, Nt.Wd>},
  h: Room.does(Rt.Room.more(g), q, ls, t, fs, ds, max, n, s)) -> Room.does(Rt.Room.then(g, i, no), q, ls, t, fs, ds, max, n, s):
  (+w, (+u, (d, e))) = h
  (w, (u, (Inr{(none.test(t, i, Nt.Wd.num{p}, False{}, ls, has, {==}), d)}, e)))

# a grow
def grow.does(+g: Nat, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +v: Nt.Wd, +u: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, made: {Nt.State.flat.grow(t, g) == Nt.Made{v, u} : Nt.Made},
  h: Room.does(c, q, Nt.Wds.snoc(ls, v), u, fs, ds, max, n, s)) -> Room.does(Nt.Ins.flat_grow{Rt.N(g), c}, q, ls, t, fs, ds, max, n, s):
  (+w, (+x, (d, e))) = h
  (w, (x, ((g, (v, (u, (imm(t, Nt.Wd.num{g}, ls), (made, d))))), e)))

def tail.test(t: Nt.State, +n: Nat, +x: Nt.Wd, +z: Nt.Wd, +from: Nat, +f: Nt.Wd, +b: Bool, fits: {Nt.Nat.fits(Nat.add(n, from)) == True{} : Bool}, h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{A.Flat.end(f)}, Nt.Wd.num{Nat.add(n, from)}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.test(t, Nt.Test.lt{}, Rt.L(4n), Rt.Add(Rt.L(2n), Rt.L(0n)), Room.ls(n, x, Nt.Wd.num{from}, z, f, [])) == Some{b} : Maybe<&2, Bool>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.num{A.Flat.end(f)}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{from}, Nt.Wd.num{n}), Nt.Wd.num{A.Flat.end(f)}, Nt.Wd.num{Nat.add(n, from)}, Some{b}, {==}, Ao.add(from, n, Nat.add(n, from), {==}, fits), h)

def loc(t: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, h: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(t, Rt.L(i), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      h

# the number in the local i, or x when it is 0
def if.exp(t: Nt.State, +i: Nat, +x: Nat, +c: Nat, +e: Nat, +ls: List<&2, Nt.Wd>, +has: {Nt.Wds.get(ls, i) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>},
  h: {Nt.Exp.if.run(Some{Nat.is_eq(c, 0n)}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{c}}) == Some{Nt.Wd.num{e}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(t, Rt.Room.or(i, x), ls) == Some{Nt.Wd.num{e}} : Maybe<&2, Nt.Wd>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{Nt.Wd.num{c}}, has) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, _, Some{Nt.Wd.num{0n}}), Some{Nt.Wd.num{x}}, _) == Some{Nt.Wd.num{e}} : Maybe<&2, Nt.Wd>}
      h

def get.imm(+t: Nt.State, +f: Nt.Wd, +x: Nat, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, hf: {Nt.State.flat(t) == f : Nt.Wd}, in: Ao.In(f, x), has: A.Is(Nt.Flat.ws(f), x, w)) -> {Nt.Flat.get(Nt.State.flat(t), Nt.State.exp(t, Rt.A(x), ls)) == Some{w} : Maybe<&2, Nt.Wd>}:
  Ao.fetch(t, f, Nt.State.exp(t, Rt.A(x), ls), x, w, hf, imm(t, Nt.Wd.adr{x}, ls), in, has)

def flat.one(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> Sp.Le(1n, Nt.Flat.pages(f)):
  (_, (_, (_, (_, (o, _))))) = h
  o

def flat.max(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> Sp.Le(Nt.Flat.pages(f), max):
  (_, (_, (_, (_, (_, o))))) = h
  o

def flat.end(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> Sp.Le(A.Dir.end(ds), A.Flat.end(f)):
  (_, (_, (_, (o, _)))) = h
  o

def flat.from(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> Reads(Nt.Flat.ws(f), 0n, Rt.Block.first(), A.Dir.end(ds)):
  (_, ((o, _), _)) = h
  match o:
    case Inl{Tuple{i, e}}:
      %Equal.sym(List<&2, A.Blk>, ds, Nil{}, e) : Reads(Nt.Flat.ws(f), 0n, Rt.Block.first(), A.Dir.end(_))
      (0n, (i, {==}))
    case Inr{i}:
      +c = A.Dir.end(ds)
      (c, (i, pick.some(Rt.Block.first(), c, L.le([c], [L.F{L.C{8n}, L.V{0n}}], L.C{1n}, L.V{0n}, (Am.end.low(ds), {==})))))

def flat.to(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +some: Sp.Le(1n, A.Flat.end(f)), h: A.Flat.is(f, ds, max)) -> Reads(Nt.Flat.ws(f), 1n, Nt.Page.words(), A.Flat.end(f)):
  (_, (_, (o, _))) = h
  match o:
    case Inl{Tuple{i, e}}:
      (0n, (i, (%Equal.sym(Nat, Nt.Flat.pages(f), 1n, e) : {Some{Nt.Wd.num{Nt.Page.words()}} == Some{Nt.Wd.num{Nat.mul(_, Nt.Page.words())}} : Maybe<&2, Nt.Wd>};
        Equal.cong(Nat, Maybe<&2, Nt.Wd>, x => Some{Nt.Wd.num{x}}, Nt.Page.words(), Nat.add(Nt.Page.words(), 0n), Equal.sym(Nat, Nat.add(Nt.Page.words(), 0n), Nt.Page.words(), K.add.zero(Nt.Page.words()))))))
    case Inr{i}:
      +c = A.Flat.end(f)
      (c, (i, pick.some(Nt.Page.words(), c, some)))

def head.does(+q: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +found: High.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +two: Sp.Le(2n, A.Flat.end(f)),
  a: Reads(Nt.Flat.ws(f), 0n, Rt.Block.first(), A.Dir.end(ds)), b: Reads(Nt.Flat.ws(f), 1n, Nt.Page.words(), A.Flat.end(f)), h: @+x: Nt.Wd -> @+z: Nt.Wd -> Room.does(Rt.Room.test(), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s)) ->
  High.got(ds, max, n, s, High.run(1n+q, n, s, fs)):
  match a b:
    case Tuple{+c, Tuple{ic, ec}} Tuple{+d, Tuple{id, ed}}:
      {\{Tuple: +w => \{Tuple: +u => \{Tuple: go => e => (+from = A.Dir.end(ds); (w, (u, (D.fun.run(Nt.Fun{Nt.Fn.rt{Rt.Rt.array.high()}, 1n, Rt.Room.code(Nt.Page.words(), Rt.Room.test())}, q, [Nt.Wd.num{n}], s, fs, Nt.Res.ret{w, u}, found, {==}, (Nt.Wd.num{c}, (get.imm(s, f, 0n, Nt.Wd.num{c}, [Nt.Wd.num{n}], hf, K.le.trans(1n, 2n, A.Flat.end(f), {==}, two), ic), (Nt.Wd.num{from}, (if.exp(s, 1n, Rt.Block.first(), c, from, [Nt.Wd.num{n}, Nt.Wd.num{c}], {==}, ec), (Nt.Wd.num{d}, (get.imm(s, f, 1n, Nt.Wd.num{d}, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{A.Dir.end(ds)}], hf, two, id), (Nt.Wd.num{A.Flat.end(f)}, (if.exp(s, 3n, Nt.Page.words(), d, A.Flat.end(f), [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{from}, Nt.Wd.num{d}], {==}, ed), go))))))))), e)))); \{}}; \{}}; \{}} : @h2: Room.does(Rt.Room.test(), q, Room.ls(n, Nt.Wd.num{c}, Nt.Wd.num{A.Dir.end(ds)}, Nt.Wd.num{d}, f, []), s, fs, ds, max, n, s) -> High.got(ds, max, n, s, High.run(1n+q, n, s, fs))}(h(Nt.Wd.num{c}, Nt.Wd.num{d}))

# LAW: Rt.array.high finds n words at the end of the directory, or there is no memory for them
def high.run(k: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +found: High.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +s: Nt.State, +f: Nt.Wd,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(1n+max, Nat.add(k, Nt.Flat.pages(f)))) -> High.got(ds, max, n, s, High.run(k, n, s, fs)):
  match k:
    case 0n:
      K.ff(High.got(ds, max, n, s, High.run(0n, n, s, fs)), L.le([max, Nt.Flat.pages(f)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], L.C{1n}, L.C{0n}, (steps, (flat.max(f, ds, max, flat), {==}))))
    case 1n+(+q):
      +from = A.Dir.end(ds)
      +end = A.Flat.end(f)
      +one = flat.one(f, ds, max, flat)
      +two2 = page.two(Nt.Flat.pages(f), one)
      +c = As.flat.cap(f, ds, max, most, flat)
      +fits = Ft.near(Nat.add(n, from), end, c, L.le([n, from, U32.to_nat(Sp.Ask.most()), end], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{3n}}}, (ask, (flat.end(f, ds, max, flat), {==}))))
      head.does(q, n, s, f, ds, max, fs, found, hf, two2, flat.from(f, ds, max, flat), flat.to(f, ds, max, K.le.trans(1n, 2n, end, {==}, two2), flat),
        +x => +z => {\{Inl: +le => (+from2 = A.Dir.end(ds); (Nt.Wd.num{from2}, (s, (Inr{(tail.test(s, n, x, z, from2, f, False{}, fits, O.less.no(A.Flat.end(f), Nat.add(n, from2), le)), (Nt.Wd.num{from2}, (loc(s, 2n, Room.ls(n, x, Nt.Wd.num{from2}, z, f, []), Nt.Wd.num{from2}, {==}), {==})))}, (As.moves.refl(s), ((%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : A.Flat.is(_, ds, max); flat), Inr{({==}, (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Sp.Le(Nat.add(n, from2), A.Flat.end(_)); le))})))))); \{Inr: +lt => {\{Tuple: +w => \{Tuple: +u3 => \{Tuple: d2 => e3 => (w, (u3, (Inl{(tail.test(s, n, x, z, A.Dir.end(ds), f, True{}, fits, O.less.yes(A.Flat.end(f), Nat.add(n, A.Dir.end(ds)), lt)), d2)}, e3))); \{}}; \{}}; \{}} : @h4: Room.does(Nt.Ins.flat_grow{Rt.N(128n), Rt.Room.then(128n, 5n, Rt.Room.no(16n))}, q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s) -> Room.does(Rt.Room.test(), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s)}({\{Tuple: +v => \{Tuple: +u => \{Tuple: made => \{Tuple: +m2 => \{Inl: \{Tuple: e0 => fu0 => (+e = {e0 : {v == Nt.Wd.none{} : Nt.Wd}}; +fu = {fu0 : {Nt.State.flat(u) == f : Nt.Wd}}; +hu = {moves.max(s, u, max, m2, hm) : {Sp.State.max(u) == max : Nat}}; grow.does(128n, Rt.Room.then(128n, 5n, Rt.Room.no(16n)), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, v, u, fs, ds, max, n, s, made, then.no(128n, 5n, Rt.Room.no(16n), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [v]), u, fs, ds, max, n, s, O.some(Nt.Wd, v, Nt.Wd.none{}, e), (%Equal.sym(Nt.Wd, v, Nt.Wd.none{}, e) : Room.does(Rt.Room.no(16n), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [_]), u, fs, ds, max, n, s); {\{Tuple: +v2 => \{Tuple: +u2 => \{Tuple: made2 => \{Tuple: +m22 => \{Inl: \{Tuple: e2 => fu02 => (+fu2 = {fu02 : {Nt.State.flat(u2) == f : Nt.Wd}}; +m3 = {As.moves.trans(s, u, u2, m2, m22) : As.Moves(s, u2)}; grow.does(16n, Rt.Room.then(16n, 6n, Rt.Ret(Nt.Wd.none{})), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [Nt.Wd.none{}]), u, v2, u2, fs, ds, max, n, s, made2, then.no(16n, 6n, Rt.Ret(Nt.Wd.none{}), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [Nt.Wd.none{}, v2]), u2, fs, ds, max, n, s, O.some(Nt.Wd, v2, Nt.Wd.none{}, e2), (Nt.Wd.none{}, (u2, (ret.does(u2, q, Nt.Wd.none{}, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [Nt.Wd.none{}, v2]), fs), (m3, ((%Equal.sym(Nt.Wd, Nt.State.flat(u2), f, fu2) : A.Flat.is(_, ds, max); flat), Inl{{==}})))))))); \{}}; \{Inr: \{Tuple: \{Tuple: +p2 => e2 => \{Tuple: fu02 => le02 => (+fu2 = {fu02 : {Nt.State.flat(u2) == Grown(f, 16n) : Nt.Wd}}; +le2 = {le02 : Sp.Le(Nat.add(16n, Nt.Flat.pages(f)), max)}; grow.does(16n, Rt.Room.then(16n, 6n, Rt.Ret(Nt.Wd.none{})), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [Nt.Wd.none{}]), u, v2, u2, fs, ds, max, n, s, made2, then.more(16n, 6n, Rt.Ret(Nt.Wd.none{}), p2, q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [Nt.Wd.none{}, v2]), u2, fs, ds, max, n, s, O.some(Nt.Wd, v2, Nt.Wd.num{p2}, e2), more.all(q, 16n, n, x, Nt.Wd.num{A.Dir.end(ds)}, z, [Nt.Wd.none{}, v2], u2, f, ds, max, fs, s, most, fu2, moves.max(u, u2, max, m22, hu), one, As.moves.trans(s, u, u2, m2, m22), flat, le2, {==}, steps, +t => +g => a => b => c => d => high.run(q, n, ds, max, fs, found, most, ask, t, g, a, b, c, d))))); \{}}; \{}}; \{}}; \{}}}; \{}}; \{}}; \{}}; \{}} : @h2: Grow.ends(u, f, 16n, max, Nt.State.flat.grow(u, 16n)) -> Room.does(Nt.Ins.flat_grow{Rt.N(16n), Rt.Room.then(16n, 6n, Rt.Ret(Nt.Wd.none{}))}, q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [Nt.Wd.none{}]), u, fs, ds, max, n, s)}(grow.goes(u, f, 16n, max, fu, hu)))))); \{}}; \{Inr: \{Tuple: \{Tuple: +p => e => \{Tuple: fu0 => le0 => (+fu = {fu0 : {Nt.State.flat(u) == Grown(f, 128n) : Nt.Wd}}; +le3 = {le0 : Sp.Le(Nat.add(128n, Nt.Flat.pages(f)), max)}; grow.does(128n, Rt.Room.then(128n, 5n, Rt.Room.no(16n)), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, v, u, fs, ds, max, n, s, made, then.more(128n, 5n, Rt.Room.no(16n), p, q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [v]), u, fs, ds, max, n, s, O.some(Nt.Wd, v, Nt.Wd.num{p}, e), more.all(q, 128n, n, x, Nt.Wd.num{A.Dir.end(ds)}, z, [v], u, f, ds, max, fs, s, most, fu, moves.max(s, u, max, m2, hm), one, m2, flat, le3, {==}, steps, +t => +g => a => b => c => d => high.run(q, n, ds, max, fs, found, most, ask, t, g, a, b, c, d))))); \{}}; \{}}; \{}}; \{}}}; \{}}; \{}}; \{}}; \{}} : @h3: Grow.ends(s, f, 128n, max, Nt.State.flat.grow(s, 128n)) -> Room.does(Nt.Ins.flat_grow{Rt.N(128n), Rt.Room.then(128n, 5n, Rt.Room.no(16n))}, q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s)}(grow.goes(s, f, 128n, max, hf, hm))); \{}}} : @o2: Sp.Alt(Sp.Le(Nat.add(n, A.Dir.end(ds)), A.Flat.end(f)), Sp.Le(1n+A.Flat.end(f), Nat.add(n, A.Dir.end(ds)))) -> Room.does(Rt.Room.test(), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s)}(M.le.or(Nat.add(n, from), end)))
