# arrays: Rt.array.chunk and Rt.array.log, which find a place for a new version
# ==============================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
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

# The results
# -----------

# the chunk at c has room for n words, in the memory g that has the versions of ds

# the run r gives a chunk with room for n words, or none: there is no memory for it
def Got(+ds: List<&2, A.Blk>, +max: Nat, +n: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, u => Sp.And(As.Moves(s, u), Sp.Alt(Sp.And({r == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}, A.Flat.is(Nt.State.flat(u), ds, max)),
    Hp.Ex(Nat, +c => Sp.And({r == Nt.Res.ret{Nt.Wd.adr{c}, u} : Nt.Res}, Hp.Ex(List<&2, A.Blk>, xs => Hp.Ex(Nat, m => Hp.Ex(List<&2, A.Ent>, vs => Sp.And(A.Flat.is(Nt.State.flat(u), xs, max), Sp.And(A.Dir.has(xs, c, A.Log{m, vs}), Sp.And(Sp.Le(Nat.add(n, A.Ents.end(vs, c)), 3n+Nat.add(m, c)), Ad.Stay(ds, xs))))))))))))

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

def Chunk.f1(+f: Nt.Wd, +c: Nat) -> Nt.Wd:
  Ao.Wrote(f, c, Nt.Wd.num{1n})

def Chunk.f2(+f: Nt.Wd, +z: Nat, +c: Nat) -> Nt.Wd:
  Ao.Wrote(Chunk.f1(f, c), 1n+c, Nt.Wd.num{z})

def Chunk.f3(+f: Nt.Wd, +z: Nat, +c: Nat) -> Nt.Wd:
  Ao.Wrote(Chunk.f2(f, z, c), 2n+c, Nt.Wd.num{3n+c})

def Chunk.s3(+s: Nt.State, +f: Nt.Wd, +z: Nat, +c: Nat) -> Nt.State:
  Ao.With(Ao.With(Ao.With(s, Chunk.f1(f, c)), Chunk.f2(f, z, c)), Chunk.f3(f, z, c))

# the state after the run, when Rt.array.take left v
def Chunk.v(+v: Nt.State, +c: Nat) -> Nt.State:
  Ao.With(v, Ao.Wrote(Nt.State.flat(v), 5n, Nt.Wd.num{c}))

def Chunk.rest() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(0n), Rt.Ret(Nt.Wd.none{}), Rt.Put(Rt.Adr(0n, Rt.L(0n)), Rt.N(1n), Rt.Put(Rt.Plus(Rt.Adr(0n, Rt.L(0n)), Rt.N(1n)), Rt.N(Rt.Log.chunk()), Rt.Put(Rt.Plus(Rt.Adr(0n, Rt.L(0n)), Rt.N(2n)), Rt.Add(Rt.L(0n), Rt.N(3n)),
    Nt.Ins.call{Rt.Rt.array.take(), [Rt.Adr(0n, Rt.L(0n)), Rt.N(Rt.Log.chunk())], Rt.Put(Rt.A(5n), Rt.L(0n), Nt.Ins.ret{Rt.Adr(0n, Rt.L(0n))})}))))

def chunk.head(+q: Nat, +w: Nt.Wd, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Chunk.code(fs), +e: {Arg.Room.run(q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{w, u} : Nt.Res}, h: D.Does(Chunk.rest(), q, [w], u, fs, o)) -> {Chunk.run(1n+q, s, fs) == o : Nt.Res}:
  D.fun.run(Rt.Fun.array.chunk(), q, [], s, fs, o, found, {==}, ([Nt.Wd.num{Rt.Log.chunk()}], (w, (u, ({\{Nt.State: _ => _ => _ => _ => _ => {==}; \{}} : @s2: Nt.State -> {Nt.State.exps(s2, [Rt.N(Rt.Log.chunk())], Nil{}) == Some{[Nt.Wd.num{Rt.Log.chunk()}]} : Maybe<&2, List<&2, Nt.Wd>>}}(s), (e, h))))))

# n: how many words a new version has, m: how many the versions of a new chunk have
def chunk.end(+q: Nat, +n: Nat, +m: Nat, +e: {3n+m == Rt.Log.chunk() : Nat}, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Chunk.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +le: Sp.Le(n, m), h: Arg.Roomed(ds, max, Rt.Log.chunk(), s, Arg.Room.run(1n+q, Rt.Log.chunk(), s, fs))) ->
  Got(ds, max, n, s, Chunk.run(2n+q, s, fs)):
  match h:
    case Tuple{_, Tuple{+u, Tuple{ra, Tuple{mv, Tuple{is0, Inl{e0}}}}}}:
      +r1 = {(%e0 : {Arg.Room.run(1n+q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg.Room.run(1n+q, Rt.Log.chunk(), s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}}
      (u, (mv, Inl{(chunk.head(1n+q, Nt.Wd.none{}, s, u, fs, Nt.Res.ret{Nt.Wd.none{}, u}, K.p2.fst(Chunk.code(fs), Sp.And(Arg.Room.found(fs), Ak.Take.found(fs)), found), r1, Inl{(Ar.none.test(u, 0n, Nt.Wd.none{}, True{}, [Nt.Wd.none{}], {==}, {==}), Ar.ret.does(u, 1n+q, Nt.Wd.none{}, [Nt.Wd.none{}], fs))}), is0)}))
    case Tuple{_, Tuple{+u, Tuple{ra, Tuple{+mv, Tuple{+flat, Inr{Tuple{+c, Tuple{e0, Tuple{place, hi0}}}}}}}}}:
      +z = Rt.Log.chunk()
      +f = Nt.State.flat(u)
      +hi = {hi0 : Sp.Le(Nat.add(z, c), A.Flat.end(f))}
      +r1 = {(%e0 : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{c}, u} : Nt.Res}}
      +cap = As.flat.cap(f, ds, max, hm, flat)
      +y = New(m)
      +es = Equal.sym(Nat, 3n+m, z, e)
      +three = {(%e : Sp.Le(3n, _); K.le.of_zero(m)) : Sp.Le(3n, z)}
      +s3 = Chunk.s3(u, f, z, c)
      {\{Tuple: +v => \{Tuple: +e2 => \{Tuple: mt => \{Tuple: +xs => \{Tuple: +flat2 => \{Tuple: +has => af => (+f4 = Nt.State.flat(u); +g = Nt.State.flat(v); +z3 = Rt.Log.chunk(); +five = {K.le.trans(6n, A.Dir.end(xs), A.Flat.end(g), K.le.trans(6n, 8n, A.Dir.end(xs), {==}, Am.end.low(xs)), Ar.flat.end(g, xs, max, flat2)) : Sp.Le(6n, A.Flat.end(g))}; (Chunk.v(v, c), (Ak.step.moves(s, v, Ao.Wrote(g, 5n, Nt.Wd.num{c}), As.moves.trans(s, u, v, mv, As.moves.trans(u, Chunk.s3(u, f4, z3, c), v, (+s1 = Ao.With(u, Chunk.f1(f4, c)); Ak.step.moves(u, Ao.With(s1, Chunk.f2(f4, z3, c)), Chunk.f3(f4, z3, c), Ak.step.moves(u, s1, Chunk.f2(f4, z3, c), As.moves.with(u, Chunk.f1(f4, c))))), mt))), Inr{(c, (chunk.head(1n+q, Nt.Wd.num{c}, s, u, fs, Nt.Res.ret{Nt.Wd.adr{c}, Chunk.v(v, c)}, {\{Tuple: a3 => _ => a3; \{}} : @h3: Chunk.found(fs) -> Chunk.code(fs)}(found), r1, {\{Nt.State: +m2 => +gs => +pages => +max2 => +oks => \{Nt.State: +m1 => +gs1 => +pages1 => +max1 => +oks1 => +hf2 => +five2 => take2 => (+s0 = {Nt.State{m2, gs, pages, max2, oks} : Nt.State}; +v0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}; +z2 = Rt.Log.chunk(); +end = A.Flat.end(f4); +wc = {Nt.Wd.num{c} : Nt.Wd}; +f1 = Chunk.f1(f4, c); +f2 = Chunk.f2(f4, z2, c); +f3 = Chunk.f3(f4, z2, c); +s12 = Ao.With(s0, f1); +s2 = Ao.With(s12, f2); +in1 = {K.le.trans(2n+c, 3n+c, end, L.le.up(1n, 2n+c), L.le([Rt.Log.chunk(), c, A.Flat.end(f)], [L.F{L.C{3n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, (three, (hi, {==})))) : Sp.Le(2n+c, end)}; +in0 = {K.le.trans(1n+c, 2n+c, end, L.le.up(1n, 1n+c), in1) : Sp.Le(1n+c, end)}; +fc = {Ft.below(c, end, cap, K.le.trans(c, 1n+c, end, L.le.up(1n, c), in0)) : {Nt.Nat.fits(c) == True{} : Bool}}; +ec = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, wc); +hc = {adr.exp(c, fc) : {ec == Some{Nt.Wd.adr{c}} : Maybe<&2, Nt.Wd>}}; Inr{(Ar.none.test(s0, 0n, wc, False{}, [wc], {==}, {==}), (Nt.Wd.num{1n}, (s12, ({==}, (Ao.store(s0, f4, ec, c, Nt.Wd.num{1n}, hf2, hc, in0), (Nt.Wd.num{z2}, (s2, ({==}, (Ao.store(s12, f1, Nt.Exp.op.run(Nt.Op.plus{}, ec, Some{Nt.Wd.num{1n}}), 1n+c, Nt.Wd.num{z2}, Ao.flat.with(s0, f1), adr.plus(c, 1n, fc, Ft.below(1n+c, end, cap, in0)), in1), (Nt.Wd.num{3n+c}, (Ao.With(s2, f3), (Ao.add(c, 3n, 3n+c, {==}, Ft.below(3n+c, end, cap, L.le([Rt.Log.chunk(), c, A.Flat.end(f)], [L.F{L.C{3n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, (three, (hi, {==}))))), (Ao.store(s2, f2, Nt.Exp.op.run(Nt.Op.plus{}, ec, Some{Nt.Wd.num{2n}}), 2n+c, Nt.Wd.num{3n+c}, Ao.flat.with(s12, f2), adr.plus(c, 2n, fc, Ft.below(2n+c, end, cap, in1)), L.le([Rt.Log.chunk(), c, A.Flat.end(f)], [L.F{L.C{3n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, (three, (hi, {==})))), ([Nt.Wd.adr{c}, Nt.Wd.num{z2}], (Nt.Wd.num{0n}, (v0, (Ao.cons(ec, Nt.Wd.adr{c}, Some{[Nt.Wd.num{z2}]}, [Nt.Wd.num{z2}], hc, {==}), (take2, (wc, (Chunk.v(v0, c), ({==}, (Ao.store(v0, Nt.State.flat(v0), Some{Nt.Wd.adr{5n}}, 5n, wc, {==}, {==}, five2), (Nt.Wd.adr{c}, (hc, {==}))))))))))))))))))))))))}); \{}}; \{}} : @u2: Nt.State -> @v2: Nt.State -> @+hf2: {Nt.State.flat(u2) == f4 : Nt.Wd} -> @+five2: Sp.Le(6n, A.Flat.end(Nt.State.flat(v2))) -> @take2: {Ak.Take.run(1n+q, c, Rt.Log.chunk(), Chunk.s3(u2, f4, Rt.Log.chunk(), c), fs) == Nt.Res.ret{Nt.Wd.num{0n}, v2} : Nt.Res} -> D.Does(Chunk.rest(), 1n+q, [Nt.Wd.num{c}], u2, fs, Nt.Res.ret{Nt.Wd.adr{c}, Chunk.v(v2, c)})}(u, v, {==}, five, e2)), (xs, (m, (Nil{}, ((%Equal.sym(Nt.Wd, Nt.State.flat(Chunk.v(v, c)), Ao.Wrote(g, 5n, Nt.Wd.num{c}), Ao.flat.with(v, Ao.Wrote(g, 5n, Nt.Wd.num{c}))) : A.Flat.is(_, xs, max); {\{Tuple: in => \{Tuple: \{Tuple: w0 => \{Tuple: g2 => \{Tuple: n4 => \{Tuple: \{Tuple: _ => more => n6 => \{Tuple: w12 => rest => (+ws = Nt.Flat.ws(g); +ps = {[Am.Put{5n, Nt.Wd.num{c}}] : List<&2, Am.Put>}; (Am.dir.out(xs, ps, ws, (Inl{{==}}, Unit{}), in), ((Af.w.zero(xs, ws, ps, (Inr{{==}}, Unit{}), w0), (Af.gap.stay(xs, xs, ws, ps, (Inr{{==}}, Unit{}), +b => +n2 => x => x, g2), (Af.num.stay(ws, ps, 4n, 5n, 4n, {==}, {==}, (Inr{{==}}, Unit{}), n4), ((Inr{(c, (m, (Nil{}, (has, Am.sets.same(ws, 5n, Nt.Wd.num{c})))))}, more), Af.num.stay(ws, ps, 6n, 7n, 6n, {==}, {==}, (Inl{{==}}, Unit{}), n6))))), (Af.w.one(Nt.Flat.pages(g), A.Flat.end(g), ws, ps, (Inr{{==}}, Unit{}), w12), rest)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h22: A.Flat.is(g, xs, max) -> A.Flat.is(Ao.Wrote(g, 5n, Nt.Wd.num{c}), xs, max)}(flat2)), (has, (L.le([n, m, c], [L.F{L.V{0n}, L.V{1n}}], L.P{L.V{0n}, L.P{L.C{3n}, L.V{2n}}}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{2n}}}, (le, {==})), af))))))))}))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h4: Ak.Taken(ds, max, Chunk.s3(u, Nt.State.flat(u), Rt.Log.chunk(), c), Ak.Take.run(1n+q, c, Rt.Log.chunk(), Chunk.s3(u, Nt.State.flat(u), Rt.Log.chunk(), c), fs), c, New(m)) -> Got(ds, max, n, s, Chunk.run(2n+q, s, fs))}(Ak.take.run(q, y, c, z, Head(z, c), ds, max, s3, f, fs, {\{Tuple: _ => \{Tuple: _ => a2 => a2; \{}}; \{}} : @h2: Chunk.found(fs) -> Ak.Take.found(fs)}(found), Ao.flat.with(Ao.With(Ao.With(u, Chunk.f1(f, c)), Chunk.f2(f, z, c)), Chunk.f3(f, z, c)), cap, +a => +zs => Unit{}, flat, place, ((K.le.refl(c), L.le([z, c], [L.F{L.C{3n}, L.V{0n}}], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, (three, {==}))), ((L.le.up(1n, c), L.le([z, c], [L.F{L.C{3n}, L.V{0n}}], L.P{L.C{2n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, (three, {==}))), ((L.le.up(2n, c), L.le([z, c], [L.F{L.C{3n}, L.V{0n}}], L.P{L.C{3n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, (three, {==}))), Unit{}))), (%e : Ak.Ready(y, c, _, Am.Puts(Head(_, c), Nt.Flat.ws(f))); (+w1 = Nt.Flat.sets(Nt.Flat.ws(f), c, Nt.Wd.num{1n}); +w2 = Nt.Flat.sets(w1, 1n+c, Nt.Wd.num{3n+m}); +p2 = {[Am.Put{2n+c, Nt.Wd.num{3n+c}}] : List<&2, Am.Put>}; +p1 = {Con{Am.Put{1n+c, Nt.Wd.num{3n+m}}, p2} : List<&2, Am.Put>}; ((L.le([m, c], [], L.P{L.C{3n}, L.V{1n}}, L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}, {==}), Unit{}), ((Am.is.out(p1, w1, c, 1n+c, c, Nt.Wd.num{1n}, K.le.refl(c), K.le.refl(1n+c), (Inr{K.le.refl(1n+c)}, (Inr{L.le.up(1n, 1n+c)}, Unit{})), Am.sets.same(Nt.Flat.ws(f), c, Nt.Wd.num{1n})), (Am.is.out(p2, w2, 1n+c, 2n+c, 1n+c, Nt.Wd.num{3n+m}, K.le.refl(1n+c), K.le.refl(2n+c), (Inr{K.le.refl(2n+c)}, Unit{}), Am.sets.same(w1, 1n+c, Nt.Wd.num{3n+m})), (Am.sets.same(w2, 2n+c, Nt.Wd.num{3n+c}), Unit{}))), ({==}, {==}))))), hi))

# Rt.array.log
# ------------

def Log.run(+k: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.log()}, [Nt.Wd.num{n}], s, fs)

def Log.code(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.log()}) == Some{Rt.Fun.array.log()} : Maybe<&2, Nt.Fun>}

def Log.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Log.code(fs), Chunk.found(fs))

def Log.tail() -> Nt.Ins:
  Rt.Lt(Rt.Add(Rt.L(1n), Rt.L(2n)), Rt.Add(Rt.L(3n), Rt.L(0n)), Rt.Go(Rt.Rt.array.chunk(), []), Nt.Ins.ret{Rt.Adr(0n, Rt.L(1n))})

# there is a chunk at c, of 3 + m words, whose free room starts at e
def log.some(s: Nt.State, +q: Nat, +n: Nat, +c: Nat, +m: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +found: Log.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in5: Sp.Le(6n, A.Flat.end(f)), +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +i5: A.Is(Nt.Flat.ws(f), 5n, Nt.Wd.num{c}), +i1: A.Is(Nt.Flat.ws(f), 1n+c, Nt.Wd.num{3n+m}), +i2: A.Is(Nt.Flat.ws(f), 2n+c, Nt.Wd.num{e}), +low: Sp.Le(8n, c), +hi: Sp.Le(Nat.add(3n+m, c), A.Flat.end(f)), +fe: {Nt.Nat.fits(Nat.add(n, e)) == True{} : Bool},
  h: Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{True{}} : Maybe<&2, Bool>}, {Chunk.run(q, s, fs) == o : Nt.Res}),
    Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{False{}} : Maybe<&2, Bool>}, {Nt.Res.ret{Nt.Wd.adr{c}, s} == o : Nt.Res}))) -> {Log.run(1n+q, n, s, fs) == o : Nt.Res}:
  match s h:
    case Nt.State{+mm, +gs, +pages, +max, +oks} +h:
      +s0 = {s : Nt.State}
      +end = A.Flat.end(f)
      +in2 = {L.le([c, m, end], [L.F{L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, L.V{2n}}], L.P{L.C{3n}, L.V{0n}}, L.V{2n}, (hi, {==})) : Sp.Le(3n+c, end)}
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
              {\{Nt.State: _ => _ => _ => _ => _ => \{Inl: \{Tuple: t => run => Inl{(Ao.test.at(Nt.Test.lt{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}), Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{e}, Nt.Wd.num{n}), Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}, Some{True{}}, hx, hy, t), (Nil{}, ({==}, run)))}; \{}}; \{Inr: \{Tuple: t => run => Inr{(Ao.test.at(Nt.Test.lt{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}), Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{e}, Nt.Wd.num{n}), Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}, Some{False{}}, hx, hy, t), (Nt.Wd.adr{c}, (adr.exp(c, fc), run)))}; \{}}; \{}}}; \{}} : @s2: Nt.State -> @h2: Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{True{}} : Maybe<&2, Bool>}, {Chunk.run(q, s2, fs) == o : Nt.Res}), Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{Nat.add(3n+m, c)}, Nt.Wd.num{Nat.add(n, e)}) == Some{False{}} : Maybe<&2, Bool>}, {Nt.Res.ret{Nt.Wd.adr{c}, s2} == o : Nt.Res})) -> D.Does(Log.tail(), q, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{e}], s2, fs, o)}(s0, h))))))})))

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

def few.of(+n: Nat, +m: Nat, +c: U32, +ask: Nat, le: Sp.Le(n, m), e: {m == U32.to_nat(c) : Nat}, h: Sp.Le(U32.to_nat(c), ask)) -> Sp.Le(n, ask):
  K.le.trans(n, U32.to_nat(c), ask, %e : Sp.Le(n, _); le, h)

def few.ask(+n: Nat, +le: Sp.Le(n, 4093n)) -> Sp.Le(n, U32.to_nat(Sp.Ask.most())):
  few.of(n, 4093n, 4093, U32.to_nat(Sp.Ask.most()), le, {==}, Gn.lit.le(4093, Sp.Ask.most(), {==}))

def near.sum(+n: Nat, +e: Nat, +m: Nat, +c: Nat, +end: Nat, +ask: Nat, +few: Sp.Le(n, ask), +fine: Sp.Le(e, 3n+Nat.add(m, c)), +hi: Sp.Le(Nat.add(3n+m, c), end)) -> Sp.Le(Nat.add(n, e), Nat.add(ask, Nat.add(end, end))):
  L.le([n, e, m, c, end, ask], [L.F{L.V{0n}, L.V{5n}}, L.F{L.V{1n}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}}, L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{3n}}, L.V{4n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{5n}, L.P{L.V{4n}, L.V{4n}}}, (few, (fine, (hi, {==}))))

# LAW: Rt.array.log gives a chunk with room for n words, or there is no memory for it
def log.run(+q: Nat, +n: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Log.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max),
  +le: Sp.Le(n, 4093n), +steps: Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+q)) -> Got(ds, max, n, s, Log.run(3n+q, n, s, fs)):
  {\{Inl: +i5 => got.of(ds, max, n, s, Chunk.run(2n+q, s, fs), Log.run(1n+(2n+q), n, s, fs), chunk.end(q, n, 4093n, {==}, ds, max, s, fs, log.chunks(fs, found), hm, le, Arg.room.run(1n+q, Rt.Log.chunk(), ds, max, fs, {\{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}} : @h2: Chunk.found(fs) -> Arg.Room.found(fs)}(log.chunks(fs, found)), hm, Gn.lit.le(4096, Sp.Ask.most(), {==}), s, f, hf, hx, flat, steps)), +o => e => {\{Nt.State: +m2 => +gs => +pages => +max2 => +oks => +hf2 => h22 => (+s0 = {Nt.State{m2, gs, pages, max2, oks} : Nt.State}; D.fun.run(Rt.Fun.array.log(), 2n+q, [Nt.Wd.num{n}], s0, fs, o, log.code(fs, found), {==}, (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{5n}}, 5n, Nt.Wd.num{0n}, hf2, {==}, flat.five(f, ds, max, flat), i5), Inl{({==}, (Nil{}, ({==}, h22)))})))); \{}} : @s2: Nt.State -> @+hf2: {Nt.State.flat(s2) == f : Nt.Wd} -> @h22: {Chunk.run(2n+q, s2, fs) == o : Nt.Res} -> {Log.run(1n+(2n+q), n, s2, fs) == o : Nt.Res}}(s, hf, e)); \{Inr: \{Tuple: +c => \{Tuple: +m => \{Tuple: +vs => \{Tuple: +has => +i5 => {\{Tuple: \{Tuple: \{Tuple: fine0 => _ => \{Tuple: _ => \{Tuple: +i1 => \{Tuple: +i2 => _ => \{Tuple: +low => hi0 => (+fine = {fine0 : Sp.Le(A.Ents.end(vs, c), 3n+Nat.add(m, c))}; +hi = {hi0 : Sp.Le(Nat.add(3n+m, c), A.Flat.end(f))}; +e2 = A.Ents.end(vs, c); +end = A.Flat.end(f); +fe = {Ft.near(Nat.add(n, e2), end, As.flat.cap(f, ds, max, hm, flat), near.sum(n, e2, m, c, end, U32.to_nat(Sp.Ask.most()), few.ask(n, le), fine, hi)) : {Nt.Nat.fits(Nat.add(n, e2)) == True{} : Bool}}; {\{Inl: +room => (s, (As.moves.refl(s), Inr{(c, (log.some(s, 2n+q, n, c, m, A.Ents.end(vs, c), f, fs, Nt.Res.ret{Nt.Wd.adr{c}, s}, log.code(fs, found), hf, flat.five(f, ds, max, flat), As.flat.cap(f, ds, max, hm, flat), i5, i1, i2, low, hi, fe, Inr{(O.less.no(Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c)), room), {==})}), (ds, (m, (vs, ((%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : A.Flat.is(_, ds, max); flat), (has, (room, Ad.stay.refl(ds)))))))))})); \{Inr: +none => got.of(ds, max, n, s, Chunk.run(2n+q, s, fs), Log.run(1n+(2n+q), n, s, fs), chunk.end(q, n, 4093n, {==}, ds, max, s, fs, log.chunks(fs, found), hm, le, Arg.room.run(1n+q, Rt.Log.chunk(), ds, max, fs, {\{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}} : @h2: Chunk.found(fs) -> Arg.Room.found(fs)}(log.chunks(fs, found)), hm, Gn.lit.le(4096, Sp.Ask.most(), {==}), s, f, hf, hx, flat, steps)), +o2 => g => log.some(s, 2n+q, n, c, m, A.Ents.end(vs, c), f, fs, o2, log.code(fs, found), hf, flat.five(f, ds, max, flat), As.flat.cap(f, ds, max, hm, flat), i5, i1, i2, low, hi, fe, Inl{(O.less.yes(Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c)), none), g)})); \{}}} : @cmp2: Sp.Alt(Sp.Le(Nat.add(n, A.Ents.end(vs, c)), Nat.add(3n+m, c)), Sp.Le(1n+Nat.add(3n+m, c), Nat.add(n, A.Ents.end(vs, c)))) -> Got(ds, max, n, s, Log.run(1n+(2n+q), n, s, fs))}(M.le.or(Nat.add(n, A.Ents.end(vs, c)), Nat.add(3n+m, c)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @at2: Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(f), A.Flat.end(f)) -> Got(ds, max, n, s, Log.run(1n+(2n+q), n, s, fs))}(Ag.dir.is(ds, f, max, c, A.Log{m, vs}, flat, has)); \{}}; \{}}; \{}}; \{}}; \{}}} : @at3: A.Chunk.at(ds, Nt.Flat.ws(f)) -> Got(ds, max, n, s, Log.run(1n+(2n+q), n, s, fs))}(flat.chunk(f, ds, max, flat))
