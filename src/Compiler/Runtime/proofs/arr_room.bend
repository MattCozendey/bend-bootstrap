# arrays: Rt.array.room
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
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_dir.bend as Ad
import ./arr_state.bend as As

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

def grow.if(b: Bool, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, oks: List<&2, Bool>, +n: Nat, +e: {Nat.is_le(Nat.add(n, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max) == b : Bool}) ->
  Grow.ends(Nt.State{m, gs, pages, max, oks}, Nt.Mem.get(m, Nt.Flat.at()), n, max, Nt.State.flat.grow.if(b, n, Nt.Mem.get(m, Nt.Flat.at()), m, gs, pages, max, oks)):
  match b oks:
    case True{} Con{+ok, +rest}:
      grow.ok(ok, m, gs, pages, max, Con{ok, rest}, rest, Inr{As.drops.refl(rest)}, n, e)
    case True{} Nil{}:
      grow.ok(True{}, m, gs, pages, max, Nil{}, Nil{}, {==}, n, e)
    case False{} +oks0:
      (Nt.Wd.none{}, (Nt.State{m, gs, pages, max, oks0}, ({==}, ((Inl{{==}}, ({==}, ({==}, ({==}, As.drops.refl(oks0))))), Inl{({==}, {==})}))))

def grow.goes(s: Nt.State, +f: Nt.Wd, +n: Nat, +max: Nat, hf: {Nt.State.flat(s) == f : Nt.Wd}, hm: {Sp.State.max(s) == max : Nat}) -> Grow.ends(s, f, n, max, Nt.State.flat.grow(s, n)):
  match s:
    case Nt.State{+m, +gs, +pages, +max0, +oks}:
      %hf : Grow.ends(Nt.State{m, gs, pages, max0, oks}, _, n, max, Nt.State.flat.grow(Nt.State{m, gs, pages, max0, oks}, n))
      %hm : Grow.ends(Nt.State{m, gs, pages, max0, oks}, Nt.Mem.get(m, Nt.Flat.at()), n, _, Nt.State.flat.grow(Nt.State{m, gs, pages, max0, oks}, n))
      grow.if(Nat.is_le(Nat.add(n, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max0), m, gs, pages, max0, oks, n, {==})

# The two numbers
# ---------------

# the number c, or x when it is 0
def pick.zero(+x: Nat) -> {Nt.Exp.if.run(Some{Nat.is_eq(0n, 0n)}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{x}} : Maybe<&2, Nt.Wd>}:
  {==}

def pick.some(+x: Nat, +c: Nat, +h: Sp.Le(1n, c)) -> {Nt.Exp.if.run(Some{Nat.is_eq(c, 0n)}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{c}}) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nat.is_eq(c, 0n), False{}, M.ne.gt(c, 0n, h)) : {Nt.Exp.if.run(Some{_}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{c}}) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}
  {==}

# the word at y is a number c, and with it the code gets the number e
def Reads(+ws: List<&2, Nt.Wd>, +y: Nat, +x: Nat, +e: Nat) -> Data:
  Hp.Ex(Nat, c => Sp.And(A.Is(ws, y, Nt.Wd.num{c}), {Nt.Exp.if.run(Some{Nat.is_eq(c, 0n)}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{c}}) == Some{Nt.Wd.num{e}} : Maybe<&2, Nt.Wd>}))

def reads.from(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: Sp.Alt(Sp.And(A.Is(ws, 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}))) -> Reads(ws, 0n, Rt.Block.first(), A.Dir.end(ds)):
  match h:
    case Inl{Tuple{i, e}}:
      %Equal.sym(List<&2, A.Blk>, ds, Nil{}, e) : Reads(ws, 0n, Rt.Block.first(), A.Dir.end(_))
      (0n, (i, {==}))
    case Inr{i}:
      +c = A.Dir.end(ds)
      (c, (i, pick.some(Rt.Block.first(), c, L.lin([c], L.C{1n}, L.V{0n}, [L.F{L.C{8n}, L.V{0n}}], (Am.end.low(ds), Unit{}), {==}))))

def reads.end(+f: Nt.Wd, +some: Sp.Le(1n, A.Flat.end(f)), h: Sp.Alt(Sp.And(A.Is(Nt.Flat.ws(f), 1n, Nt.Wd.num{0n}), {Nt.Flat.pages(f) == 1n : Nat}), A.Is(Nt.Flat.ws(f), 1n, Nt.Wd.num{A.Flat.end(f)}))) -> Reads(Nt.Flat.ws(f), 1n, Nt.Page.words(), A.Flat.end(f)):
  match h:
    case Inl{Tuple{i, e}}:
      (0n, (i, (%Equal.sym(Nat, Nt.Flat.pages(f), 1n, e) : {Some{Nt.Wd.num{Nt.Page.words()}} == Some{Nt.Wd.num{Nat.mul(_, Nt.Page.words())}} : Maybe<&2, Nt.Wd>};
        Equal.cong(Nat, Maybe<&2, Nt.Wd>, x => Some{Nt.Wd.num{x}}, Nt.Page.words(), Nat.add(Nt.Page.words(), 0n), Equal.sym(Nat, Nat.add(Nt.Page.words(), 0n), Nt.Page.words(), K.add.zero(Nt.Page.words()))))))
    case Inr{i}:
      +c = A.Flat.end(f)
      (c, (i, pick.some(Nt.Page.words(), c, some)))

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

def more.end(+f: Nt.Wd, +n: Nat) -> {A.Flat.end(More(f, n)) == A.Flat.end(Grown(f, n)) : Nat}:
  {==}

def word.zero(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, h: Sp.Alt(Sp.And(A.Is(ws, 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}))) ->
  Sp.Alt(Sp.And(A.Is(Nt.Flat.sets(ws, 1n, w), 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(Nt.Flat.sets(ws, 1n, w), 0n, Nt.Wd.num{A.Dir.end(ds)})):
  match h:
    case Inl{Tuple{i, e}}:
      Inl{(Equal.trans(Nt.Wd, A.At(Nt.Flat.sets(ws, 1n, w), 0n), A.At(ws, 0n), Nt.Wd.num{0n}, Am.sets.other(ws, 1n, 0n, w, {==}), i), e)}
    case Inr{i}:
      Inr{Equal.trans(Nt.Wd, A.At(Nt.Flat.sets(ws, 1n, w), 0n), A.At(ws, 0n), Nt.Wd.num{A.Dir.end(ds)}, Am.sets.other(ws, 1n, 0n, w, {==}), i)}

def more.is(+f: Nt.Wd, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +le: Sp.Le(Nat.add(n, Nt.Flat.pages(f)), max), h: A.Flat.is(f, ds, max)) -> A.Flat.is(More(f, n), ds, max):
  (in, (w0, (_, (end, (one, _))))) = h
  +w = {Nt.Wd.num{A.Flat.end(Grown(f, n))} : Nt.Wd}
  (Am.dir.out(ds, [Am.Put{1n, w}], Nt.Flat.ws(f), (Inl{{==}}, Unit{}), in), (word.zero(ds, Nt.Flat.ws(f), w, w0), (Inr{Am.sets.same(Nt.Flat.ws(f), 1n, w)},
    (K.le.trans(A.Dir.end(ds), A.Flat.end(f), A.Flat.end(Grown(f, n)), end, grown.le(f, n)), (K.le.trans(1n, Nt.Flat.pages(f), Nat.add(n, Nt.Flat.pages(f)), one, L.le.up(n, Nt.Flat.pages(f))), le)))))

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

def Room.run(+k: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.room()}, [Nt.Wd.num{n}], s, fs)

def Room.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.room()}) == Some{Rt.Fun.array.room()} : Maybe<&2, Nt.Fun>}

# n words from the end of the directory on, or none
def Roomed(+ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({r == Nt.Res.ret{w, t} : Nt.Res}, Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), ds, max),
    Sp.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sp.And({w == Nt.Wd.num{A.Dir.end(ds)} : Nt.Wd}, Sp.Le(Nat.add(n, A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t))))))))))

def more.goes(t: Nt.State, +q: Nat, +g: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +rest: List<&2, Nt.Wd>, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +r: Nt.Res,
  hf: {Nt.State.flat(t) == Grown(f, g) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Grown(f, g))), +one: Sp.Le(1n, Nt.Flat.pages(f)), run: {Room.run(q, n, Ao.With(t, More(f, g)), fs) == r : Nt.Res}) ->
  D.Does(Rt.Room.more(g), q, Con{Nt.Wd.num{n}, Con{x, Con{y, Con{z, Con{Nt.Wd.num{A.Flat.end(f)}, rest}}}}}, t, fs, r):
  match t:
    case Nt.State{+m, +gs, +pages, +max0, +oks}:
      +e = A.Flat.end(Grown(f, g))
      (Nt.Wd.num{e}, (Nt.State{Nt.Wds.set(m, Nt.Flat.at(), More(f, g)), gs, pages, max0, oks}, (Ao.op.at(Nt.Op.add{}, Some{Nt.Wd.num{A.Flat.end(f)}}, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{g}), Nt.Wd.num{A.Flat.end(f)}, Nt.Wd.num{Nat.mul(g, Nt.Page.words())}, Some{Nt.Wd.num{e}}, {==},
          Ao.mul(Nt.Page.words(), g, Ft.below(Nat.mul(g, Nt.Page.words()), e, c, (%grown.end(f, g) : Sp.Le(Nat.mul(g, Nt.Page.words()), _); K.le.add(Nat.mul(g, Nt.Page.words()), A.Flat.end(f))))),
          Ao.add(A.Flat.end(f), Nat.mul(g, Nt.Page.words()), e, grown.end(f, g), Ft.below(e, e, c, K.le.refl(e)))),
        (Ao.store(Nt.State{m, gs, pages, max0, oks}, Grown(f, g), Some{Nt.Wd.adr{1n}}, 1n, Nt.Wd.num{e}, hf, {==}, two(g, f, one)),
          ([Nt.Wd.num{n}], ({==}, run))))))

# what a run in the state s gives: the word w and the state u
def Room.ends(+ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +w: Nt.Wd, +u: Nt.State) -> Data:
  Sp.And(As.Moves(s, u), Sp.And(A.Flat.is(Nt.State.flat(u), ds, max),
    Sp.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sp.And({w == Nt.Wd.num{A.Dir.end(ds)} : Nt.Wd}, Sp.Le(Nat.add(n, A.Dir.end(ds)), A.Flat.end(Nt.State.flat(u)))))))

def Room.does(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => Sp.And(D.Does(c, q, ls, t, fs, Nt.Res.ret{w, u}), Room.ends(ds, max, n, s, w, u))))

# the run with q steps
def Room.less(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  @+t: Nt.State -> @+f: Nt.Wd -> {Nt.State.flat(t) == f : Nt.Wd} -> {Sp.State.max(t) == max : Nat} -> A.Flat.is(f, ds, max) -> Sp.Le(1n+max, Nat.add(q, Nt.Flat.pages(f))) -> Roomed(ds, max, n, t, Room.run(q, n, t, fs))

def moves.max(s: Nt.State, t: Nt.State, +max: Nat, h: As.Moves(s, t), e: {Sp.State.max(s) == max : Nat}) -> {Sp.State.max(t) == max : Nat}:
  match s t h:
    case Nt.State{_, _, _, +max0, _} Nt.State{_, _, _, +max1, _} Tuple{_, Tuple{_, Tuple{_, Tuple{g, _}}}}:
      Equal.trans(Nat, max1, max0, max, g, e)

def with.max(s: Nt.State, -f: Nt.Wd, +max: Nat, e: {Sp.State.max(s) == max : Nat}) -> {Sp.State.max(Ao.With(s, f)) == max : Nat}:
  match s:
    case Nt.State{_, _, _, _, _}:
      e

def more.does(+q: Nat, +g: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +rest: List<&2, Nt.Wd>, +t: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +s: Nt.State,
  +hf: {Nt.State.flat(t) == Grown(f, g) : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Grown(f, g))), +one: Sp.Le(1n, Nt.Flat.pages(f)), +mv: As.Moves(s, t), h: Roomed(ds, max, n, Ao.With(t, More(f, g)), Room.run(q, n, Ao.With(t, More(f, g)), fs))) ->
  Room.does(Rt.Room.more(g), q, Con{Nt.Wd.num{n}, Con{x, Con{y, Con{z, Con{Nt.Wd.num{A.Flat.end(f)}, rest}}}}}, t, fs, ds, max, n, s):
  (+w, (+u, (run, (m2, (is2, a))))) = h
  (w, (u, (more.goes(t, q, g, n, x, y, z, rest, f, ds, max, fs, Nt.Res.ret{w, u}, hf, c, one, run), (As.moves.trans(s, Ao.With(t, More(f, g)), u, As.moves.trans(s, t, Ao.With(t, More(f, g)), mv, As.moves.with(t, More(f, g))), m2), (is2, a)))))

def page.cap(+f: Nt.Wd, +n: Nat, +e: {Nt.Flat.pages(f) == n : Nat}, h: Sp.Le(n, U32.to_nat(Sp.Pages.most()))) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(f)):
  +g = {Equal.cong(Nat, Nat, x => Nat.mul(x, Nt.Page.words()), n, Nt.Flat.pages(f), Equal.sym(Nat, Nt.Flat.pages(f), n, e)) : {Nat.mul(n, Nt.Page.words()) == A.Flat.end(f) : Nat}}
  %g : Ft.Cap(Sp.Pages.most(), _)
  Ft.cap.of(Sp.Pages.most(), n, h)

# after the grow of g pages, that the engine gave
def more.all(+q: Nat, +g: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +rest: List<&2, Nt.Wd>, +t: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +s: Nt.State, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(t) == Grown(f, g) : Nt.Wd}, +hm: {Sp.State.max(t) == max : Nat}, +one: Sp.Le(1n, Nt.Flat.pages(f)), +mv: As.Moves(s, t), +is0: A.Flat.is(f, ds, max), +le: Sp.Le(Nat.add(g, Nt.Flat.pages(f)), max), +some: Sp.Le(1n, g), +steps: Sp.Le(1n+max, 1n+Nat.add(q, Nt.Flat.pages(f))), ih: Room.less(q, n, ds, max, fs)) ->
  Room.does(Rt.Room.more(g), q, Con{Nt.Wd.num{n}, Con{x, Con{y, Con{z, Con{Nt.Wd.num{A.Flat.end(f)}, rest}}}}}, t, fs, ds, max, n, s):
  +p = Nt.Flat.pages(f)
  more.does(q, g, n, x, y, z, rest, t, f, ds, max, fs, s, hf, page.cap(Grown(f, g), Nat.add(g, p), {==}, K.le.trans(Nat.add(g, p), max, U32.to_nat(Sp.Pages.most()), le, most)), one, mv,
    ih(Ao.With(t, More(f, g)), More(f, g), Ao.flat.with(t, More(f, g)), with.max(t, More(f, g), max, hm), more.is(f, g, ds, max, le, is0), L.lin([max, q, g, p], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{3n}}}}, L.F{L.C{1n}, L.V{2n}}], (steps, (some, Unit{})), {==})))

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

# the grow of 16 pages
def grow.last(+g: Nat, +some: Sp.Le(1n, g), +q: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +t: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +s: Nt.State, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hm: {Sp.State.max(t) == max : Nat}, +one: Sp.Le(1n, Nt.Flat.pages(f)), +mv: As.Moves(s, t), +is0: A.Flat.is(f, ds, max), +steps: Sp.Le(1n+max, 1n+Nat.add(q, Nt.Flat.pages(f))), ih: Room.less(q, n, ds, max, fs), h: Grow.ends(t, f, g, max, Nt.State.flat.grow(t, g))) ->
  Room.does(Nt.Ins.flat_grow{Rt.N(g), Rt.Room.then(g, 6n, Rt.Ret(Nt.Wd.none{}))}, q, Room.ls(n, x, y, z, f, [Nt.Wd.none{}]), t, fs, ds, max, n, s):
  match h:
    case Tuple{+v, Tuple{+u, Tuple{made, Tuple{+m2, Inl{Tuple{e, fu0}}}}}}:
      +fu = {fu0 : {Nt.State.flat(u) == f : Nt.Wd}}
      +m3 = {As.moves.trans(s, t, u, mv, m2) : As.Moves(s, u)}
      grow.does(g, Rt.Room.then(g, 6n, Rt.Ret(Nt.Wd.none{})), q, Room.ls(n, x, y, z, f, [Nt.Wd.none{}]), t, v, u, fs, ds, max, n, s, made,
        then.no(g, 6n, Rt.Ret(Nt.Wd.none{}), q, Room.ls(n, x, y, z, f, [Nt.Wd.none{}, v]), u, fs, ds, max, n, s, O.some(Nt.Wd, v, Nt.Wd.none{}, e),
          (Nt.Wd.none{}, (u, (ret.does(u, q, Nt.Wd.none{}, Room.ls(n, x, y, z, f, [Nt.Wd.none{}, v]), fs), (m3, ((%Equal.sym(Nt.Wd, Nt.State.flat(u), f, fu) : A.Flat.is(_, ds, max); is0), Inl{{==}})))))))
    case Tuple{+v, Tuple{+u, Tuple{made, Tuple{+m2, Inr{Tuple{Tuple{+p, e}, Tuple{fu0, le0}}}}}}}:
      +fu = {fu0 : {Nt.State.flat(u) == Grown(f, g) : Nt.Wd}}
      +le = {le0 : Sp.Le(Nat.add(g, Nt.Flat.pages(f)), max)}
      grow.does(g, Rt.Room.then(g, 6n, Rt.Ret(Nt.Wd.none{})), q, Room.ls(n, x, y, z, f, [Nt.Wd.none{}]), t, v, u, fs, ds, max, n, s, made,
        then.more(g, 6n, Rt.Ret(Nt.Wd.none{}), p, q, Room.ls(n, x, y, z, f, [Nt.Wd.none{}, v]), u, fs, ds, max, n, s, O.some(Nt.Wd, v, Nt.Wd.num{p}, e),
          more.all(q, g, n, x, y, z, [Nt.Wd.none{}, v], u, f, ds, max, fs, s, most, fu, moves.max(t, u, max, m2, hm), one, As.moves.trans(s, t, u, mv, m2), is0, le, some, steps, ih)))

# the grow of 128 pages, or else of 16
def grow.first(+b: Nat, +g: Nat, +big: Sp.Le(1n, b), +some: Sp.Le(1n, g), +q: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hm: {Sp.State.max(s) == max : Nat}, +one: Sp.Le(1n, Nt.Flat.pages(f)), +is0: A.Flat.is(f, ds, max), +steps: Sp.Le(1n+max, 1n+Nat.add(q, Nt.Flat.pages(f))), ih: Room.less(q, n, ds, max, fs), h: Grow.ends(s, f, b, max, Nt.State.flat.grow(s, b))) ->
  Room.does(Nt.Ins.flat_grow{Rt.N(b), Rt.Room.then(b, 5n, Rt.Room.no(g))}, q, Room.ls(n, x, y, z, f, []), s, fs, ds, max, n, s):
  match h:
    case Tuple{+v, Tuple{+u, Tuple{made, Tuple{+m2, Inl{Tuple{e0, fu0}}}}}}:
      +e = {e0 : {v == Nt.Wd.none{} : Nt.Wd}}
      +fu = {fu0 : {Nt.State.flat(u) == f : Nt.Wd}}
      +hu = {moves.max(s, u, max, m2, hm) : {Sp.State.max(u) == max : Nat}}
      grow.does(b, Rt.Room.then(b, 5n, Rt.Room.no(g)), q, Room.ls(n, x, y, z, f, []), s, v, u, fs, ds, max, n, s, made,
        then.no(b, 5n, Rt.Room.no(g), q, Room.ls(n, x, y, z, f, [v]), u, fs, ds, max, n, s, O.some(Nt.Wd, v, Nt.Wd.none{}, e),
          (%Equal.sym(Nt.Wd, v, Nt.Wd.none{}, e) : Room.does(Rt.Room.no(g), q, Room.ls(n, x, y, z, f, [_]), u, fs, ds, max, n, s);
            grow.last(g, some, q, n, x, y, z, u, f, ds, max, fs, s, most, hu, one, m2, is0, steps, ih, grow.goes(u, f, g, max, fu, hu)))))
    case Tuple{+v, Tuple{+u, Tuple{made, Tuple{+m2, Inr{Tuple{Tuple{+p, e}, Tuple{fu0, le0}}}}}}}:
      +fu = {fu0 : {Nt.State.flat(u) == Grown(f, b) : Nt.Wd}}
      +le = {le0 : Sp.Le(Nat.add(b, Nt.Flat.pages(f)), max)}
      grow.does(b, Rt.Room.then(b, 5n, Rt.Room.no(g)), q, Room.ls(n, x, y, z, f, []), s, v, u, fs, ds, max, n, s, made,
        then.more(b, 5n, Rt.Room.no(g), p, q, Room.ls(n, x, y, z, f, [v]), u, fs, ds, max, n, s, O.some(Nt.Wd, v, Nt.Wd.num{p}, e),
          more.all(q, b, n, x, y, z, [v], u, f, ds, max, fs, s, most, fu, moves.max(s, u, max, m2, hm), one, m2, is0, le, big, steps, ih)))

def tail.test(t: Nt.State, +n: Nat, +x: Nt.Wd, +z: Nt.Wd, +from: Nat, +f: Nt.Wd, +b: Bool, fits: {Nt.Nat.fits(Nat.add(n, from)) == True{} : Bool}, h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{A.Flat.end(f)}, Nt.Wd.num{Nat.add(n, from)}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.State.test(t, Nt.Test.lt{}, Rt.L(4n), Rt.Add(Rt.L(2n), Rt.L(0n)), Room.ls(n, x, Nt.Wd.num{from}, z, f, [])) == Some{b} : Maybe<&2, Bool>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.num{A.Flat.end(f)}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{from}, Nt.Wd.num{n}), Nt.Wd.num{A.Flat.end(f)}, Nt.Wd.num{Nat.add(n, from)}, Some{b}, {==}, Ao.add(from, n, Nat.add(n, from), {==}, fits), h)

def loc(t: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, h: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(t, Rt.L(i), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      h

def tail.yes(+q: Nat, +n: Nat, +x: Nt.Wd, +z: Nt.Wd, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>,
  test: {Nt.State.test(s, Nt.Test.lt{}, Rt.L(4n), Rt.Add(Rt.L(2n), Rt.L(0n)), Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, [])) == Some{True{}} : Maybe<&2, Bool>},
  h: Room.does(Nt.Ins.flat_grow{Rt.N(128n), Rt.Room.then(128n, 5n, Rt.Room.no(16n))}, q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s)) -> Room.does(Rt.Room.test(), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s):
  (+w, (+u, (d, e))) = h
  (w, (u, (Inl{(test, d)}, e)))

def tail.does(+q: Nat, +n: Nat, +x: Nt.Wd, +z: Nt.Wd, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat},
  +one: Sp.Le(1n, Nt.Flat.pages(f)), +is0: A.Flat.is(f, ds, max), +fits: {Nt.Nat.fits(Nat.add(n, A.Dir.end(ds))) == True{} : Bool}, +steps: Sp.Le(1n+max, 1n+Nat.add(q, Nt.Flat.pages(f))), ih: Room.less(q, n, ds, max, fs),
  o: Sp.Alt(Sp.Le(Nat.add(n, A.Dir.end(ds)), A.Flat.end(f)), Sp.Le(1n+A.Flat.end(f), Nat.add(n, A.Dir.end(ds))))) -> Room.does(Rt.Room.test(), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s):
  match o:
    case Inl{+le}:
      +from = A.Dir.end(ds)
      (Nt.Wd.num{from}, (s, (Inr{(tail.test(s, n, x, z, from, f, False{}, fits, O.less.no(A.Flat.end(f), Nat.add(n, from), le)), (Nt.Wd.num{from}, (loc(s, 2n, Room.ls(n, x, Nt.Wd.num{from}, z, f, []), Nt.Wd.num{from}, {==}), {==})))},
        (As.moves.refl(s), ((%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : A.Flat.is(_, ds, max); is0), Inr{({==}, (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Sp.Le(Nat.add(n, from), A.Flat.end(_)); le))})))))
    case Inr{+lt}:
      tail.yes(q, n, x, z, s, f, ds, max, fs, tail.test(s, n, x, z, A.Dir.end(ds), f, True{}, fits, O.less.yes(A.Flat.end(f), Nat.add(n, A.Dir.end(ds)), lt)),
        grow.first(128n, 16n, {==}, {==}, q, n, x, Nt.Wd.num{A.Dir.end(ds)}, z, s, f, ds, max, fs, most, hm, one, is0, steps, ih, grow.goes(s, f, 128n, max, hf, hm)))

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

def head.body(+test: Nt.Ins, +page: Nat, +q: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +from: Nat, +fs: List<&2, Nt.Fun>, +c: Nat, +d: Nat, +e: Nat, +r: Nt.Res,
  gc: {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.A(0n), [Nt.Wd.num{n}])) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>},
  ec: {Nt.State.exp(s, Rt.Room.or(1n, Rt.Block.first()), [Nt.Wd.num{n}, Nt.Wd.num{c}]) == Some{Nt.Wd.num{from}} : Maybe<&2, Nt.Wd>},
  gd: {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.A(1n), [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{from}])) == Some{Nt.Wd.num{d}} : Maybe<&2, Nt.Wd>},
  ed: {Nt.State.exp(s, Rt.Room.or(3n, page), [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{from}, Nt.Wd.num{d}]) == Some{Nt.Wd.num{e}} : Maybe<&2, Nt.Wd>},
  h: D.Does(test, q, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{from}, Nt.Wd.num{d}, Nt.Wd.num{e}], s, fs, r)) -> D.Does(Rt.Room.code(page, test), q, [Nt.Wd.num{n}], s, fs, r):
  (Nt.Wd.num{c}, (gc, (Nt.Wd.num{from}, (ec, (Nt.Wd.num{d}, (gd, (Nt.Wd.num{e}, (ed, h))))))))

# Bend compares numbers one by one: so test and page are any ones here
def head.run(+test: Nt.Ins, +page: Nat, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.room()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.array.room()}, 1n, Rt.Room.code(page, test)}} : Maybe<&2, Nt.Fun>},
  len: {Nat.is_eq(1n, List.length(&2, Nt.Wd, ws)) == True{} : Bool}, h: D.Does(Rt.Room.code(page, test), q, ws, s, fs, r)) -> {Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.array.room()}, ws, s, fs) == r : Nt.Res}:
  D.fun.run(Nt.Fun{Nt.Fn.rt{Rt.Rt.array.room()}, 1n, Rt.Room.code(page, test)}, q, ws, s, fs, r, found, len, h)

def head.at(+q: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Room.found(fs), +c: Nat, +d: Nat,
  gc: {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.A(0n), [Nt.Wd.num{n}])) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}, ec: {Nt.Exp.if.run(Some{Nat.is_eq(c, 0n)}, Some{Nt.Wd.num{Rt.Block.first()}}, Some{Nt.Wd.num{c}}) == Some{Nt.Wd.num{A.Dir.end(ds)}} : Maybe<&2, Nt.Wd>},
  gd: {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.A(1n), [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{A.Dir.end(ds)}])) == Some{Nt.Wd.num{d}} : Maybe<&2, Nt.Wd>}, ed: {Nt.Exp.if.run(Some{Nat.is_eq(d, 0n)}, Some{Nt.Wd.num{Nt.Page.words()}}, Some{Nt.Wd.num{d}}) == Some{Nt.Wd.num{A.Flat.end(f)}} : Maybe<&2, Nt.Wd>},
  h: Room.does(Rt.Room.test(), q, Room.ls(n, Nt.Wd.num{c}, Nt.Wd.num{A.Dir.end(ds)}, Nt.Wd.num{d}, f, []), s, fs, ds, max, n, s)) -> Roomed(ds, max, n, s, Room.run(1n+q, n, s, fs)):
  (+w, (+u, (go, e))) = h
  +from = A.Dir.end(ds)
  (w, (u, (head.run(Rt.Room.test(), Nt.Page.words(), q, [Nt.Wd.num{n}], s, fs, Nt.Res.ret{w, u}, found, {==},
      head.body(Rt.Room.test(), Nt.Page.words(), q, n, s, f, from, fs, c, d, A.Flat.end(f), Nt.Res.ret{w, u}, gc, if.exp(s, 1n, Rt.Block.first(), c, from, [Nt.Wd.num{n}, Nt.Wd.num{c}], {==}, ec), gd,
        if.exp(s, 3n, Nt.Page.words(), d, A.Flat.end(f), [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{from}, Nt.Wd.num{d}], {==}, ed), go)), e)))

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
  (_, (o, _)) = h
  reads.from(ds, Nt.Flat.ws(f), o)

def flat.to(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +some: Sp.Le(1n, A.Flat.end(f)), h: A.Flat.is(f, ds, max)) -> Reads(Nt.Flat.ws(f), 1n, Nt.Page.words(), A.Flat.end(f)):
  (_, (_, (o, _))) = h
  reads.end(f, some, o)

def asked(+n: Nat, +from: Nat, +end: Nat, +a: Nat, +h: Sp.Le(n, a), +g: Sp.Le(from, end)) -> Sp.Le(Nat.add(n, from), Nat.add(a, Nat.add(end, end))):
  L.lin([n, from, a, end], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}], (h, (g, Unit{})), {==})

def head.does(+q: Nat, +n: Nat, +s: Nt.State, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Room.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +two: Sp.Le(2n, A.Flat.end(f)),
  a: Reads(Nt.Flat.ws(f), 0n, Rt.Block.first(), A.Dir.end(ds)), b: Reads(Nt.Flat.ws(f), 1n, Nt.Page.words(), A.Flat.end(f)), h: @+x: Nt.Wd -> @+z: Nt.Wd -> Room.does(Rt.Room.test(), q, Room.ls(n, x, Nt.Wd.num{A.Dir.end(ds)}, z, f, []), s, fs, ds, max, n, s)) ->
  Roomed(ds, max, n, s, Room.run(1n+q, n, s, fs)):
  match a b:
    case Tuple{+c, Tuple{ic, ec}} Tuple{+d, Tuple{id, ed}}:
      head.at(q, n, s, f, ds, max, fs, found, c, d, get.imm(s, f, 0n, Nt.Wd.num{c}, [Nt.Wd.num{n}], hf, K.le.trans(1n, 2n, A.Flat.end(f), {==}, two), ic), ec, get.imm(s, f, 1n, Nt.Wd.num{d}, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{A.Dir.end(ds)}], hf, two, id), ed,
        h(Nt.Wd.num{c}, Nt.Wd.num{d}))

# LAW: Rt.array.room finds n words at the end of the directory, or there is no memory for them
def room.run(k: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Room.found(fs), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ask: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +s: Nt.State, +f: Nt.Wd,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(1n+max, Nat.add(k, Nt.Flat.pages(f)))) -> Roomed(ds, max, n, s, Room.run(k, n, s, fs)):
  match k:
    case 0n:
      K.ff(Roomed(ds, max, n, s, Room.run(0n, n, s, fs)), L.lin([max, Nt.Flat.pages(f)], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (steps, (flat.max(f, ds, max, flat), Unit{})), {==}))
    case 1n+(+q):
      +from = A.Dir.end(ds)
      +end = A.Flat.end(f)
      +one = flat.one(f, ds, max, flat)
      +two2 = page.two(Nt.Flat.pages(f), one)
      +c = As.flat.cap(f, ds, max, most, flat)
      +fits = Ft.near(Nat.add(n, from), end, c, asked(n, from, end, U32.to_nat(Sp.Ask.most()), ask, flat.end(f, ds, max, flat)))
      head.does(q, n, s, f, ds, max, fs, found, hf, two2, flat.from(f, ds, max, flat), flat.to(f, ds, max, K.le.trans(1n, 2n, end, {==}, two2), flat),
        +x => +z => tail.does(q, n, x, z, s, f, ds, max, fs, most, hf, hm, one, flat, fits, steps, +t => +g => a => b => c => d => room.run(q, n, ds, max, fs, found, most, ask, t, g, a, b, c, d), M.le.or(Nat.add(n, from), end)))

def xa(+fs: List<&2, Nt.Fun>, found: Room.found(fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.room()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.array.room()}, 1n, Rt.Room.code(Nt.Page.words(), Rt.Room.test())}} : Maybe<&2, Nt.Fun>}:
  found

def xb(+q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, h: Room.does(Rt.Room.test(), q, ls, t, fs, ds, max, n, s)) ->
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => D.Does(Rt.Room.test(), q, ls, t, fs, Nt.Res.ret{w, u}))):
  (+w, (+u, (go, e))) = h
  (w, (u, go))
