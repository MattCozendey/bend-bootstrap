# arrays: Rt.array.chunk and Rt.array.log, which find a place for a new version
# ==============================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_num.bend as Gn
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_push.bend as Au
import ./arr_dir.bend as Ad
import ./arr_state.bend as As
import ./arr_get.bend as Ag
import ./arr_fill.bend as Af
import ./arr_take.bend as Ak
import ./arr_room.bend as Ar
import ./arr_gap.bend as Arg
import ../../../Shared/proofs/nums.bend as Nu

# The results
# -----------

# the chunk at c has room for n words, in the memory g that has the versions of ds
def Open(+ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +g: Nt.Wd, +c: Nat) -> Data:
  Hp.Ex(List<&2, A.Blk>, xs => Hp.Ex(Nat, m => Hp.Ex(List<&2, A.Ent>, vs => Sp.And(A.Flat.is(g, xs, max), Sp.And(A.Dir.has(xs, c, A.Log{m, vs}), Sp.And(Sp.Le(Nat.add(n, A.Ents.end(vs, c)), 3n+Nat.add(m, c)), Ad.Stay(ds, xs)))))))

# the run r gives a chunk with room for n words, or none: there is no memory for it
def Got(+ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, u => Sp.And(As.Moves(s, u), Sp.Alt(Sp.And({r == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}, A.Flat.is(Nt.State.flat(u), ds, max)),
    Hp.Ex(Nat, c => Sp.And({r == Nt.Res.ret{Nt.Wd.adr{c}, u} : Nt.Res}, Open(ds, max, n, Nt.State.flat(u), c))))))

def got.of(+ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +r: Nt.Res, +o: Nt.Res, h: Got(ds, max, n, s, r), g: @+x: Nt.Res -> {r == x : Nt.Res} -> {o == x : Nt.Res}) -> Got(ds, max, n, s, o):
  match h:
    case Tuple{+u, Tuple{mv, Inl{Tuple{e, is0}}}}:
      (u, (mv, Inl{(g(Nt.Res.ret{Nt.Wd.none{}, u}, e), is0)}))
    case Tuple{+u, Tuple{mv, Inr{Tuple{+c, Tuple{e, more}}}}}:
      (u, (mv, Inr{(c, (g(Nt.Res.ret{Nt.Wd.adr{c}, u}, e), more))}))

# Numbers
# -------

def adr.exp(+b: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  Ao.plus(0n, b, b, K.add.zero(b), fb)

def adr.plus(+b: Nat, +i: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +fi: {Nt.Nat.fits(Nat.add(i, b)) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Some{Nt.Wd.num{i}}) == Some{Nt.Wd.adr{Nat.add(i, b)}} : Maybe<&2, Nt.Wd>}:
  Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Some{Nt.Wd.num{i}}, Nt.Wd.adr{b}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, b)}}, adr.exp(b, fb), {==}, Ao.plus(b, i, Nat.add(i, b), {==}, fi))

# Rt.array.chunk
# --------------

def Chunk.run(+k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.chunk()}, [], s, fs)

def Chunk.code(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.chunk()}) == Some{Rt.Fun.array.chunk()} : Maybe<&2, Nt.Fun>}

def Chunk.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Chunk.code(fs), Sp.And(Arg.Room.found(fs), Ak.Take.found(fs)))

# the words of a new chunk
def Head(+z: Nat, +c: Nat) -> List<&2, Am.Put>:
  [Am.Put{c, Nt.Wd.num{1n}}, Am.Put{1n+c, Nt.Wd.num{z}}, Am.Put{2n+c, Nt.Wd.num{3n+c}}]

def New(+m: Nat) -> A.Blk:
  A.Log{m, Nil{}}

def head.inside(+z: Nat, +c: Nat, +two: Sp.Le(3n, z)) -> Au.Inside(Head(z, c), c, Nat.add(z, c)):
  ((K.le.refl(c), L.lin([z, c], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{3n}, L.V{0n}}], (two, Unit{}), {==})), ((L.le.up(1n, c), L.lin([z, c], L.P{L.C{2n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{3n}, L.V{0n}}], (two, Unit{}), {==})), ((L.le.up(2n, c), L.lin([z, c], L.P{L.C{3n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{3n}, L.V{0n}}], (two, Unit{}), {==})), Unit{})))

def head.ready(+m: Nat, +c: Nat, +ws: List<&2, Nt.Wd>) -> Ak.Ready(New(m), c, 3n+m, Am.Puts(Head(3n+m, c), ws)):
  +w1 = Nt.Flat.sets(ws, c, Nt.Wd.num{1n})
  +w2 = Nt.Flat.sets(w1, 1n+c, Nt.Wd.num{3n+m})
  +p2 = {[Am.Put{2n+c, Nt.Wd.num{3n+c}}] : List<&2, Am.Put>}
  +p1 = {Con{Am.Put{1n+c, Nt.Wd.num{3n+m}}, p2} : List<&2, Am.Put>}
  ((L.lin([m, c], L.P{L.C{3n}, L.V{1n}}, L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), Unit{}), ((Am.is.out(p1, w1, c, 1n+c, c, Nt.Wd.num{1n}, K.le.refl(c), K.le.refl(1n+c), (Inr{K.le.refl(1n+c)}, (Inr{L.le.up(1n, 1n+c)}, Unit{})), Am.sets.same(ws, c, Nt.Wd.num{1n})),
    (Am.is.out(p2, w2, 1n+c, 2n+c, 1n+c, Nt.Wd.num{3n+m}, K.le.refl(1n+c), K.le.refl(2n+c), (Inr{K.le.refl(2n+c)}, Unit{}), Am.sets.same(w1, 1n+c, Nt.Wd.num{3n+m})), (Am.sets.same(w2, 2n+c, Nt.Wd.num{3n+c}), Unit{}))), ({==}, {==})))

# the word 5 says that the chunk at c is the one that new versions use
def flat.use(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +has: A.Dir.has(ds, c, A.Log{m, vs}), h: A.Flat.is(f, ds, max)) -> A.Flat.is(Ao.Wrote(f, 5n, Nt.Wd.num{c}), ds, max):
  (in, ((w0, (g, (n4, ((_, more), n6)))), (w1, rest))) = h
  +ws = Nt.Flat.ws(f)
  +ps = {[Am.Put{5n, Nt.Wd.num{c}}] : List<&2, Am.Put>}
  (Am.dir.out(ds, ps, ws, (Inl{{==}}, Unit{}), in), ((Af.w.zero(ds, ws, ps, (Inr{{==}}, Unit{}), w0), (Af.gap.stay(ds, ds, ws, ps, (Inr{{==}}, Unit{}), +b => +n => x => x, g), (Af.num.stay(ws, ps, 4n, 5n, 4n, {==}, {==}, (Inr{{==}}, Unit{}), n4),
    ((Inr{(c, (m, (vs, (has, Am.sets.same(ws, 5n, Nt.Wd.num{c})))))}, more), Af.num.stay(ws, ps, 6n, 7n, 6n, {==}, {==}, (Inl{{==}}, Unit{}), n6))))), (Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, (Inr{{==}}, Unit{}), w1), rest)))

def Chunk.f1(+f: Nt.Wd, +c: Nat) -> Nt.Wd:
  Ao.Wrote(f, c, Nt.Wd.num{1n})

def Chunk.f2(+f: Nt.Wd, +z: Nat, +c: Nat) -> Nt.Wd:
  Ao.Wrote(Chunk.f1(f, c), 1n+c, Nt.Wd.num{z})

def Chunk.f3(+f: Nt.Wd, +z: Nat, +c: Nat) -> Nt.Wd:
  Ao.Wrote(Chunk.f2(f, z, c), 2n+c, Nt.Wd.num{3n+c})

def Chunk.s3(+s: Nt.State, +f: Nt.Wd, +z: Nat, +c: Nat) -> Nt.State:
  Ao.With(Ao.With(Ao.With(s, Chunk.f1(f, c)), Chunk.f2(f, z, c)), Chunk.f3(f, z, c))

def s3.moves(+s: Nt.State, +f: Nt.Wd, +z: Nat, +c: Nat) -> As.Moves(s, Chunk.s3(s, f, z, c)):
  +s1 = Ao.With(s, Chunk.f1(f, c))
  Ak.step.moves(s, Ao.With(s1, Chunk.f2(f, z, c)), Chunk.f3(f, z, c), Ak.step.moves(s, s1, Chunk.f2(f, z, c), As.moves.with(s, Chunk.f1(f, c))))

def s3.flat(+s: Nt.State, +f: Nt.Wd, +z: Nat, +c: Nat) -> {Nt.State.flat(Chunk.s3(s, f, z, c)) == Ak.Wrote(f, Head(z, c)) : Nt.Wd}:
  Ao.flat.with(Ao.With(Ao.With(s, Chunk.f1(f, c)), Chunk.f2(f, z, c)), Chunk.f3(f, z, c))

# the state after the run, when Rt.array.take left v
def Chunk.v(+v: Nt.State, +c: Nat) -> Nt.State:
  Ao.With(v, Ao.Wrote(Nt.State.flat(v), 5n, Nt.Wd.num{c}))

def Chunk.rest() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(0n), Rt.Ret(Nt.Wd.none{}), Rt.Put(Rt.Adr(0n, Rt.L(0n)), Rt.N(1n), Rt.Put(Rt.Plus(Rt.Adr(0n, Rt.L(0n)), Rt.N(1n)), Rt.N(Rt.Log.chunk()), Rt.Put(Rt.Plus(Rt.Adr(0n, Rt.L(0n)), Rt.N(2n)), Rt.Add(Rt.L(0n), Rt.N(3n)),
    Nt.Ins.call{Rt.Rt.array.take(), [Rt.Adr(0n, Rt.L(0n)), Rt.N(Rt.Log.chunk())], Rt.Put(Rt.A(5n), Rt.L(0n), Nt.Ins.ret{Rt.Adr(0n, Rt.L(0n))})}))))

def size.exps(s: Nt.State) -> {Nt.State.exps(s, [Rt.N(Rt.Log.chunk())], Nil{}) == Some{[Nt.Wd.num{Rt.Log.chunk()}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def chunk.head(+q: Nat, +w: Nt.Wd, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Chunk.code(fs), +e: {Arg.Room.run(q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{w, u} : Nt.Res}, h: D.Does(Chunk.rest(), q, [w], u, fs, o)) -> {Chunk.run(1n+q, s, fs) == o : Nt.Res}:
  D.fun.run(Rt.Fun.array.chunk(), q, [], s, fs, o, found, {==}, ([Nt.Wd.num{Rt.Log.chunk()}], (w, (u, (size.exps(s), (e, h))))))

def chunk.none(+q: Nat, +u: Nt.State, +fs: List<&2, Nt.Fun>) -> D.Does(Chunk.rest(), q, [Nt.Wd.none{}], u, fs, Nt.Res.ret{Nt.Wd.none{}, u}):
  Inl{(Ar.none.test(u, 0n, Nt.Wd.none{}, True{}, [Nt.Wd.none{}], {==}, {==}), Ar.ret.does(u, q, Nt.Wd.none{}, [Nt.Wd.none{}], fs))}

def chunk.some(+q: Nat, +c: Nat, u: Nt.State, v: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +hf: {Nt.State.flat(u) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(3n+c, A.Flat.end(f)), +five: Sp.Le(6n, A.Flat.end(Nt.State.flat(v))),
  take: {Ak.Take.run(q, c, Rt.Log.chunk(), Chunk.s3(u, f, Rt.Log.chunk(), c), fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}) -> D.Does(Chunk.rest(), q, [Nt.Wd.num{c}], u, fs, Nt.Res.ret{Nt.Wd.adr{c}, Chunk.v(v, c)}):
  match u v:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +v0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +z = Rt.Log.chunk()
      +end = A.Flat.end(f)
      +wc = {Nt.Wd.num{c} : Nt.Wd}
      +f1 = Chunk.f1(f, c)
      +f2 = Chunk.f2(f, z, c)
      +f3 = Chunk.f3(f, z, c)
      +s1 = Ao.With(s0, f1)
      +s2 = Ao.With(s1, f2)
      +in1 = {K.le.trans(2n+c, 3n+c, end, L.le.up(1n, 2n+c), hi) : Sp.Le(2n+c, end)}
      +in0 = {K.le.trans(1n+c, 2n+c, end, L.le.up(1n, 1n+c), in1) : Sp.Le(1n+c, end)}
      +fc = {Ft.below(c, end, cap, K.le.trans(c, 1n+c, end, L.le.up(1n, c), in0)) : {Nt.Nat.fits(c) == True{} : Bool}}
      +ec = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, wc)
      +hc = {adr.exp(c, fc) : {ec == Some{Nt.Wd.adr{c}} : Maybe<&2, Nt.Wd>}}
      Inr{(Ar.none.test(s0, 0n, wc, False{}, [wc], {==}, {==}), (Nt.Wd.num{1n}, (s1, ({==}, (Ao.store(s0, f, ec, c, Nt.Wd.num{1n}, hf, hc, in0),
        (Nt.Wd.num{z}, (s2, ({==}, (Ao.store(s1, f1, Nt.Exp.op.run(Nt.Op.plus{}, ec, Some{Nt.Wd.num{1n}}), 1n+c, Nt.Wd.num{z}, Ao.flat.with(s0, f1), adr.plus(c, 1n, fc, Ft.below(1n+c, end, cap, in0)), in1),
          (Nt.Wd.num{3n+c}, (Ao.With(s2, f3), (Ao.add(c, 3n, 3n+c, {==}, Ft.below(3n+c, end, cap, hi)), (Ao.store(s2, f2, Nt.Exp.op.run(Nt.Op.plus{}, ec, Some{Nt.Wd.num{2n}}), 2n+c, Nt.Wd.num{3n+c}, Ao.flat.with(s1, f2), adr.plus(c, 2n, fc, Ft.below(2n+c, end, cap, in1)), hi),
            ([Nt.Wd.adr{c}, Nt.Wd.num{z}], (Nt.Wd.num{0n}, (v0, (Ao.cons(ec, Nt.Wd.adr{c}, Some{[Nt.Wd.num{z}]}, [Nt.Wd.num{z}], hc, {==}), (take,
              (wc, (Chunk.v(v0, c), ({==}, (Ao.store(v0, Nt.State.flat(v0), Some{Nt.Wd.adr{5n}}, 5n, wc, {==}, {==}, five), (Nt.Wd.adr{c}, (hc, {==}))))))))))))))))))))))))}

def chunk.take(+fs: List<&2, Nt.Fun>, h: Chunk.found(fs)) -> Ak.Take.found(fs):
  (_, (_, a)) = h
  a

def chunk.room(+fs: List<&2, Nt.Fun>, h: Chunk.found(fs)) -> Arg.Room.found(fs):
  (_, (a, _)) = h
  a

def chunk.code(+fs: List<&2, Nt.Fun>, h: Chunk.found(fs)) -> Chunk.code(fs):
  (a, _) = h
  a

def chunk.done(+q: Nat, +n: Nat, +m: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Chunk.found(fs), +le: Sp.Le(n, m), +c: Nat, +mv: As.Moves(s, u),
  +ra: {Arg.Room.run(1n+q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{Nt.Wd.num{c}, u} : Nt.Res}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u))), +hi: Sp.Le(3n+c, A.Flat.end(Nt.State.flat(u))),
  h: Ak.Taken(ds, max, Chunk.s3(u, Nt.State.flat(u), Rt.Log.chunk(), c), Ak.Take.run(1n+q, c, Rt.Log.chunk(), Chunk.s3(u, Nt.State.flat(u), Rt.Log.chunk(), c), fs), c, New(m))) -> Got(ds, max, n, s, Chunk.run(2n+q, s, fs)):
  (+v, (+e, (mt, (+xs, (+flat, (+has, af)))))) = h
  +f = Nt.State.flat(u)
  +g = Nt.State.flat(v)
  +z = Rt.Log.chunk()
  +five = {K.le.trans(6n, A.Dir.end(xs), A.Flat.end(g), K.le.trans(6n, 8n, A.Dir.end(xs), {==}, Am.end.low(xs)), Ar.flat.end(g, xs, max, flat)) : Sp.Le(6n, A.Flat.end(g))}
  (Chunk.v(v, c), (Ak.step.moves(s, v, Ao.Wrote(g, 5n, Nt.Wd.num{c}), As.moves.trans(s, u, v, mv, As.moves.trans(u, Chunk.s3(u, f, z, c), v, s3.moves(u, f, z, c), mt))),
    Inr{(c, (chunk.head(1n+q, Nt.Wd.num{c}, s, u, fs, Nt.Res.ret{Nt.Wd.adr{c}, Chunk.v(v, c)}, chunk.code(fs, found), ra, chunk.some(1n+q, c, u, v, f, fs, {==}, cap, hi, five, e)),
      (xs, (m, (Nil{}, ((%Equal.sym(Nt.Wd, Nt.State.flat(Chunk.v(v, c)), Ao.Wrote(g, 5n, Nt.Wd.num{c}), Ao.flat.with(v, Ao.Wrote(g, 5n, Nt.Wd.num{c}))) : A.Flat.is(_, xs, max); flat.use(g, xs, max, c, m, Nil{}, has, flat)),
        (has, (L.lin([n, m, c], L.P{L.V{0n}, L.P{L.C{3n}, L.V{2n}}}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==}), af))))))))}))

# n: how many words a new version has, m: how many the versions of a new chunk have
def chunk.end(+q: Nat, +n: Nat, +m: Nat, +e: {3n+m == Rt.Log.chunk() : Nat}, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Chunk.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +le: Sp.Le(n, m), h: Arg.Roomed(ds, max, Rt.Log.chunk(), s, Arg.Room.run(1n+q, Rt.Log.chunk(), s, fs))) ->
  Got(ds, max, n, s, Chunk.run(2n+q, s, fs)):
  match h:
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{mv, Tuple{is0, Inl{e0}}}}}}:
      +r1 = {(%e0 : {Arg.Room.run(1n+q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg.Room.run(1n+q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}}
      (u, (mv, Inl{(chunk.head(1n+q, Nt.Wd.none{}, s, u, fs, Nt.Res.ret{Nt.Wd.none{}, u}, L.fst(Chunk.code(fs), Sp.And(Arg.Room.found(fs), Ak.Take.found(fs)), found), r1, chunk.none(1n+q, u, fs)), is0)}))
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{+mv, Tuple{+flat, Inr{Tuple{+c, Tuple{e0, Tuple{place, hi0}}}}}}}}}:
      +z = Rt.Log.chunk()
      +f = Nt.State.flat(u)
      +hi = {hi0 : Sp.Le(Nat.add(z, c), A.Flat.end(f))}
      +r1 = {(%e0 : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{c}, u} : Nt.Res}}
      +cap = As.flat.cap(f, ds, max, hm, flat)
      +y = New(m)
      +es = Equal.sym(Nat, 3n+m, z, e)
      +three = {(%e : Sp.Le(3n, _); K.le.of_zero(m)) : Sp.Le(3n, z)}
      +s3 = Chunk.s3(u, f, z, c)
      chunk.done(q, n, m, ds, max, s, u, fs, found, le, c, mv, r1, cap, L.lin([Rt.Log.chunk(), c, A.Flat.end(f)], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.C{3n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (three, (hi, Unit{})), {==}),
        Ak.take.run(q, y, c, z, Head(z, c), ds, max, s3, f, fs, chunk.take(fs, found), s3.flat(u, f, z, c), cap, +a => +zs => Unit{}, flat, place, head.inside(z, c, three), (%e : Ak.Ready(y, c, _, Am.Puts(Head(_, c), Nt.Flat.ws(f))); head.ready(m, c, Nt.Flat.ws(f))), hi))

def chunk.run(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Chunk.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max),
  +le: Sp.Le(n, Nu.n4093()), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q)) -> Got(ds, max, n, s, Chunk.run(2n+q, s, fs)):
  chunk.end(q, n, Nu.n4093(), {==}, ds, max, s, fs, found, hm, le, Arg.room.run(1n+q, Rt.Log.chunk(), ds, max, fs, chunk.room(fs, found), hm, Gn.lit.le(4096, Sp.Ask.most(), {==}), s, f, hf, hx, flat, steps))

# Rt.array.log
# ------------

def Log.run(+k: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.log()}, [Nt.Wd.num{n}], s, fs)

def Log.code(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.log()}) == Some{Rt.Fun.array.log()} : Maybe<&2, Nt.Fun>}

def Log.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Log.code(fs), Chunk.found(fs))

# there is no chunk
def log.none(s: Nt.State, +q: Nat, +n: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Log.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in5: Sp.Le(6n, A.Flat.end(f)), +i5: A.Is(Nt.Flat.ws(f), 5n, Nt.Wd.num{0n}), h: {Chunk.run(q, s, fs) == o : Nt.Res}) -> {Log.run(1n+q, n, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.array.log(), q, [Nt.Wd.num{n}], s0, fs, o, found, {==},
        (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{5n}}, 5n, Nt.Wd.num{0n}, hf, {==}, in5, i5), Inl{({==}, (Nil{}, ({==}, h)))})))

def Log.tail() -> Nt.Ins:
  Rt.Lt(Rt.Add(Rt.L(1n), Rt.L(2n)), Rt.Add(Rt.L(3n), Rt.L(0n)), Rt.Go(Rt.Rt.array.chunk(), []), Nt.Ins.ret{Rt.Adr(0n, Rt.L(1n))})

def log.arm(+q: Nat, s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +n: Nat, +c: Nat, +m: Nat, +e: Nat, +hx: {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}) == Some{Nt.Wd.num{Nat.add(3n+m, c)}} : Maybe<&2, Nt.Wd>},
  +hy: {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{e}, Nt.Wd.num{n}) == Some{Nt.Wd.num{Nat.add(n, e)}} : Maybe<&2, Nt.Wd>}, +fc: {Nt.Nat.fits(c) == True{} : Bool},
  h: Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{True{}} : Maybe<&2, Bool>}, {Chunk.run(q, s, fs) == o : Nt.Res}),
    Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{False{}} : Maybe<&2, Bool>}, {Nt.Res.ret{Nt.Wd.adr{c}, s} == o : Nt.Res}))) -> D.Does(Log.tail(), q, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{e}], s, fs, o):
  match s h:
    case Nt.State{_, _, _, _, _} Inl{Tuple{t, run}}:
      Inl{(Ao.test.at(Nt.Test.lt{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}), Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{e}, Nt.Wd.num{n}), Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}, Some{True{}}, hx, hy, t), (Nil{}, ({==}, run)))}
    case Nt.State{_, _, _, _, _} Inr{Tuple{t, run}}:
      Inr{(Ao.test.at(Nt.Test.lt{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}), Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{e}, Nt.Wd.num{n}), Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}, Some{False{}}, hx, hy, t), (Nt.Wd.adr{c}, (adr.exp(c, fc), run)))}

# there is a chunk at c, of 3 + m words, whose free room starts at e
def log.some(s: Nt.State, +q: Nat, +n: Nat, +c: Nat, +m: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Log.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in5: Sp.Le(6n, A.Flat.end(f)), +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +i5: A.Is(Nt.Flat.ws(f), 5n, Nt.Wd.num{c}), +i1: A.Is(Nt.Flat.ws(f), 1n+c, Nt.Wd.num{3n+m}), +i2: A.Is(Nt.Flat.ws(f), 2n+c, Nt.Wd.num{e}), +low: Sp.Le(8n, c), +hi: Sp.Le(Nat.add(3n+m, c), A.Flat.end(f)), +fe: {Nt.Nat.fits(Nat.add(n, e)) == True{} : Bool},
  h: Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{True{}} : Maybe<&2, Bool>}, {Chunk.run(q, s, fs) == o : Nt.Res}),
    Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{False{}} : Maybe<&2, Bool>}, {Nt.Res.ret{Nt.Wd.adr{c}, s} == o : Nt.Res}))) -> {Log.run(1n+q, n, s, fs) == o : Nt.Res}:
  match s h:
    case Nt.State{+mm, +gs, +pages, +max, +oks} +h:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +in2 = {L.lin([c, m, end], L.P{L.C{3n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, L.V{2n}}], (hi, Unit{}), {==}) : Sp.Le(3n+c, end)}
      +in1 = {K.le.trans(2n+c, 3n+c, end, L.le.up(1n, 2n+c), in2) : Sp.Le(2n+c, end)}
      +fc = {Ft.below(c, end, cap, K.le.trans(c, 3n+c, end, L.le.up(3n, c), in2)) : {Nt.Nat.fits(c) == True{} : Bool}}
      +ec = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{c})
      +ex = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{c}, Nt.Wd.num{3n+m})
      +ey = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{e}, Nt.Wd.num{n})
      +hx = {Ao.add(c, 3n+m, Nat.add(3n+m, c), {==}, Ft.below(Nat.add(3n+m, c), end, cap, hi)) : {ex == Some{Nt.Wd.num{Nat.add(3n+m, c)}} : Maybe<&2, Nt.Wd>}}
      +hy = {Ao.add(e, n, Nat.add(n, e), {==}, fe) : {ey == Some{Nt.Wd.num{Nat.add(n, e)}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.array.log(), q, [Nt.Wd.num{n}], s0, fs, o, found, {==},
        (Nt.Wd.num{c}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{5n}}, 5n, Nt.Wd.num{c}, hf, {==}, in5, i5), Inr{(O.some(Bool, Nat.is_eq(c, 0n), False{}, M.ne.gt(c, 0n, K.le.trans(1n, 8n, c, {==}, low))),
          (Nt.Wd.num{3n+m}, (Ao.fetch(s0, f, Nt.Exp.op.run(Nt.Op.plus{}, ec, Some{Nt.Wd.num{1n}}), 1n+c, Nt.Wd.num{3n+m}, hf, adr.plus(c, 1n, fc, Ft.below(1n+c, end, cap, K.le.trans(1n+c, 2n+c, end, L.le.up(1n, 1n+c), in1))), in1, i1),
            (Nt.Wd.num{e}, (Ao.fetch(s0, f, Nt.Exp.op.run(Nt.Op.plus{}, ec, Some{Nt.Wd.num{2n}}), 2n+c, Nt.Wd.num{e}, hf, adr.plus(c, 2n, fc, Ft.below(2n+c, end, cap, in1)), in2, i2),
              log.arm(q, s0, fs, o, n, c, m, e, hx, hy, fc, h))))))})))

def log.code(+fs: List<&2, Nt.Fun>, h: Log.found(fs)) -> Log.code(fs):
  (a, _) = h
  a

def log.chunks(+fs: List<&2, Nt.Fun>, h: Log.found(fs)) -> Chunk.found(fs):
  (_, a) = h
  a

def flat.five(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +flat: A.Flat.is(f, ds, max)) -> Sp.Le(6n, A.Flat.end(f)):
  K.le.trans(6n, A.Dir.end(ds), A.Flat.end(f), K.le.trans(6n, 8n, A.Dir.end(ds), {==}, Am.end.low(ds)), Ar.flat.end(f, ds, max, flat))

def flat.chunk(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Chunk.at(ds, Nt.Flat.ws(f)):
  (_, ((_, (_, (_, ((c, _), _)))), _)) = h
  c

def log.pick(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Log.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +new: Got(ds, max, n, s, Chunk.run(q, s, fs)),
  +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +has: A.Dir.has(ds, c, A.Log{m, vs}), +i5: A.Is(Nt.Flat.ws(f), 5n, Nt.Wd.num{c}), +i1: A.Is(Nt.Flat.ws(f), 1n+c, Nt.Wd.num{3n+m}), +i2: A.Is(Nt.Flat.ws(f), 2n+c, Nt.Wd.num{A.Ents.end(vs, c)}), +low: Sp.Le(8n, c), +hi: Sp.Le(Nat.add(3n+m, c), A.Flat.end(f)),
  +fe: {Nt.Nat.fits(Nat.add(n, A.Ents.end(vs, c))) == True{} : Bool}, +five: Sp.Le(6n, A.Flat.end(f)), cmp: Sp.Alt(Sp.Le(Nat.add(n, A.Ents.end(vs, c)), Nat.add(3n+m, c)), Sp.Le(1n+Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c))))) -> Got(ds, max, n, s, Log.run(1n+q, n, s, fs)):
  match cmp:
    case Inl{+room}:
      (s, (As.moves.refl(s), Inr{(c, (log.some(s, q, n, c, m, A.Ents.end(vs, c), f, fs, Nt.Res.ret{Nt.Wd.adr{c}, s}, found, hf, five, cap, i5, i1, i2, low, hi, fe, Inr{(O.less.no(Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c)), room), {==})}),
        (ds, (m, (vs, ((%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : A.Flat.is(_, ds, max); flat), (has, (room, Ad.stay.refl(ds)))))))))}))
    case Inr{+none}:
      got.of(ds, max, n, s, Chunk.run(q, s, fs), Log.run(1n+q, n, s, fs), new, +o => g => log.some(s, q, n, c, m, A.Ents.end(vs, c), f, fs, o, found, hf, five, cap, i5, i1, i2, low, hi, fe, Inl{(O.less.yes(Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c)), none), g)}))

def few.lit() -> Sp.Le(U32.to_nat(4093), U32.to_nat(Sp.Ask.most())):
  Gn.lit.le(4093, Sp.Ask.most(), {==})

def few.nat() -> {Nu.n4093() == U32.to_nat(4093) : Nat}:
  {==}

def few.of(+n: Nat, +m: Nat, +c: U32, +ask: Nat, le: Sp.Le(n, m), e: {m == U32.to_nat(c) : Nat}, h: Sp.Le(U32.to_nat(c), ask)) -> Sp.Le(n, ask):
  K.le.trans(n, U32.to_nat(c), ask, %e : Sp.Le(n, _); le, h)

def few.ask(+n: Nat, +le: Sp.Le(n, Nu.n4093())) -> Sp.Le(n, U32.to_nat(Sp.Ask.most())):
  few.of(n, Nu.n4093(), 4093, U32.to_nat(Sp.Ask.most()), le, few.nat(), few.lit())

def near.sum(+n: Nat, +e: Nat, +m: Nat, +c: Nat, +end: Nat, +ask: Nat, +few: Sp.Le(n, ask), +fine: Sp.Le(e, 3n+Nat.add(m, c)), +hi: Sp.Le(Nat.add(3n+m, c), end)) -> Sp.Le(Nat.add(n, e), Nat.add(ask, Nat.add(end, end))):
  L.lin([n, e, m, c, end, ask], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{5n}, L.P{L.V{4n}, L.V{4n}}}, [L.F{L.V{0n}, L.V{5n}}, L.F{L.V{1n}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}}, L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{3n}}, L.V{4n}}], (few, (fine, (hi, Unit{}))), {==})

def log.chunk(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Log.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +le: Sp.Le(n, Nu.n4093()), +new: Got(ds, max, n, s, Chunk.run(q, s, fs)),
  +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +has: A.Dir.has(ds, c, A.Log{m, vs}), +i5: A.Is(Nt.Flat.ws(f), 5n, Nt.Wd.num{c}), at: Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(f), A.Flat.end(f)), cmp: Sp.Alt(Sp.Le(Nat.add(n, A.Ents.end(vs, c)), Nat.add(3n+m, c)), Sp.Le(1n+Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c))))) ->
  Got(ds, max, n, s, Log.run(1n+q, n, s, fs)):
  (((fine0, _), (_, (i1, (i2, _)))), (low, hi0)) = at
  +fine = {fine0 : Sp.Le(A.Ents.end(vs, c), 3n+Nat.add(m, c))}
  +hi = {hi0 : Sp.Le(Nat.add(3n+m, c), A.Flat.end(f))}
  +e = A.Ents.end(vs, c)
  +end = A.Flat.end(f)
  +fe = {Ft.near(Nat.add(n, e), end, cap, near.sum(n, e, m, c, end, U32.to_nat(Sp.Ask.most()), few.ask(n, le), fine, hi)) : {Nt.Nat.fits(Nat.add(n, e)) == True{} : Bool}}
  log.pick(q, n, ds, max, s, f, fs, log.code(fs, found), hf, cap, flat, new, c, m, vs, has, i5, i1, i2, low, hi, fe, flat.five(f, ds, max, flat), cmp)

# Rt.array.log on a memory with a chunk, or with none
def log.at(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Log.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, max), +le: Sp.Le(n, Nu.n4093()),
  +new: Got(ds, max, n, s, Chunk.run(q, s, fs)), at: A.Chunk.at(ds, Nt.Flat.ws(f))) -> Got(ds, max, n, s, Log.run(1n+q, n, s, fs)):
  match at:
    case Inl{+i5}:
      got.of(ds, max, n, s, Chunk.run(q, s, fs), Log.run(1n+q, n, s, fs), new, +o => e => log.none(s, q, n, f, fs, o, log.code(fs, found), hf, flat.five(f, ds, max, flat), i5, e))
    case Inr{Tuple{+c, Tuple{+m, Tuple{+vs, Tuple{+has, +i5}}}}}:
      log.chunk(q, n, ds, max, s, f, fs, found, hf, As.flat.cap(f, ds, max, hm, flat), flat, le, new, c, m, vs, has, i5, Ag.dir.is(ds, f, max, c, A.Log{m, vs}, flat, has), M.le.or(Nat.add(n, A.Ents.end(vs, c)), Nat.add(3n+m, c)))

# LAW: Rt.array.log gives a chunk with room for n words, or there is no memory for it
def log.run(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Log.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max),
  +le: Sp.Le(n, Nu.n4093()), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q)) -> Got(ds, max, n, s, Log.run(3n+q, n, s, fs)):
  log.at(2n+q, n, ds, max, s, f, fs, found, hm, hf, flat, le, chunk.run(q, n, ds, max, s, f, fs, log.chunks(fs, found), hm, hf, hx, flat, le, steps), flat.chunk(f, ds, max, flat))
