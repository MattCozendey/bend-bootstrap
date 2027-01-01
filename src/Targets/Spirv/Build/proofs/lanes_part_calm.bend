# What stands between two turns of the program stays when the host puts more memory
# =================================================================================
#
# For the laws of ./lanes_done_parts.bend, with Grow of ./lanes_part_step.bend. LEMMAS: calm, room and rests: Calm, Room and Rests of ./lanes_done_parts.bend stay. FACT both: the words 34 and 38 say how many pages there are.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/impl.bend as Lk
import ../../Link/proofs/block.bend as Lb
import ../../Link/proofs/boot_line.bend as Bo
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_start.bend as Lt
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/writes.bend as W
import ./lanes_make_numbers.bend as Ma
import ./lanes_boots.bend as B
import ./lane_done_way.bend as Dw
import ./lanes_done_parts.bend as Dp
import ./lanes_link.bend as Ln
import ./lanes_main.bend as Mn
import ./lanes_make_memory.bend as Mk
import ./lanes_marks_host.bend as Ho
import ./lanes_now.bend as N
import ./lanes_part_grow.bend as Pg
import ./lanes_part_step.bend as Ps
import ./lanes_program.bend as Pr
import ./lanes_scan_state.bend as Sst
import ./lanes_scans.bend as Sc
import ./lanes_sees.bend as Se
import ./lanes_slide_law.bend as Slw
import ./lanes_solo_break.bend as Br
import ./lanes_solo_call.bend as Ca
import ./lanes_state.bend as S
import ./lanes_still_loaded.bend as Sld
import ./lanes_words.bend as Lw
import ./lanes_x2.bend as X

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Words() -> Data:
  List<&2, Nt.Wd>

# The memory
# ----------

def half(+p: U32, +l: Yes(U32.is_lt(p, 65536))) -> {U32.to_nat(U32.shrn(U32.mul(p, 16384), 1n)) == Ma.W(U32.to_nat(p)) : Nat}:
  %Na.from.to(p) : {U32.to_nat(U32.shrn(U32.mul(_, 16384), 1n)) == Ma.W(U32.to_nat(p)) : Nat}
  Mk.half.size(U32.to_nat(p), (%Na.lt.to(p, 65536) : Yes(_); l))

def longer(+v: Mm.Buffers, +w: Mm.Buffers, m: Pg.Memory(v, w)) -> Br.Longer(v, w):
  (+p, (+q, (((+l, +s), (+k, +t)), (+le, _)))) = m
  (U32.mul(p, 16384), (U32.mul(q, 16384), ((s, t), (%Equal.sym(Nat, U32.to_nat(U32.shrn(U32.mul(p, 16384), 1n)), Ma.W(U32.to_nat(p)), half(p, l)) : Gc.Le(_, U32.to_nat(U32.shrn(U32.mul(q, 16384), 1n)));
    %Equal.sym(Nat, U32.to_nat(U32.shrn(U32.mul(q, 16384), 1n)), Ma.W(U32.to_nat(q)), half(q, k)) : Gc.Le(Ma.W(U32.to_nat(p)), _); Mk.words.le(U32.to_nat(p), U32.to_nat(q), (%Na.le.to(p, q) : Yes(_); le))))))

def whole(+w: Mm.Buffers, +q: U32, a: N.Pages.are(w, 1, q)) -> Mn.Whole(w, 1):
  (+l, s) = a
  +e = Bo.pages.back(q, l)
  (U32.mul(q, 16384), (s, ((%Equal.sym(U32, U32.div(U32.mul(q, 16384), 16384), q, e) : Yes(U32.is_lt(_, 65536)); l), (%Equal.sym(U32, U32.div(U32.mul(q, 16384), 16384), q, e) : {U32.mul(_, 16384) == U32.mul(q, 16384) : U32}; {==}))))

def whole.of(+v: Mm.Buffers, +w: Mm.Buffers, m: Pg.Memory(v, w)) -> Mn.Whole(w, 1):
  (_, (+q, ((_, a), _))) = m
  whole(w, q, a)

def word(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +w: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +g: N.Longer(w, u, 1), h: Se.Word.told(q, n, ms, w, a)) -> Se.Word.told(q, n, ms, u, a):
  match q h:
    case None{} _:
      Unit{}
    case Some{+x} Tuple{+l, Tuple{+k, Tuple{i, Tuple{+b, +c}}}}:
      (l, (k, (i, (Sc.longer(1, w, u, g, Ls.At(a), l, b), Sc.longer(1, w, u, g, U32.add(Ls.At(a), 1), k, c)))))

def told(+n: Lr.Nums, +ms: Lw.Marks(), +m: Words(), +x: S.Space, +w: Mm.Buffers, +u: Mm.Buffers, +g: N.Longer(w, u, 1), h: Se.Cells.told(n, ms, w, B.One(m, x))) -> Se.Cells.told(n, ms, u, B.One(m, x)):
  ((a, (b, _)), _) = h
  ((word(Nt.Wds.get(m, 2n), n, ms, w, u, 2n, g, a), (word(Nt.Wds.get(m, 3n), n, ms, w, u, 3n, g, b), Unit{})), Unit{})

def places(g: N.Prog, +m: Words(), +x: S.Space, +w: Mm.Buffers, +u: Mm.Buffers, l: Br.Longer(w, u), +gr: N.Longer(w, u, 1), h: Ca.Places(g, m, x, w)) -> Ca.Places(g, m, x, u):
  match g h:
    case N.Prog{_, +n, +y, _, _, +ms} Tuple{r, t}:
      (Br.real(y, B.One(m, x), w, u, l, r), told(n, ms, m, x, w, u, gr, t))

def lim(+two: Nat, +v: Mm.Buffers, o: Pg.One(two, v)) -> Sst.Lim(two):
  (_, +f) = o
  Nm.fits.le(Nms.n32(), 99n+Sl.Slice.links(two), Sl.Slice.size(two), (%K.add.comm(Sl.Slice.links(two), 29n) : Gc.Le(Sl.Slice.links(two), _); K.le.add(Sl.Slice.links(two), 29n)), Nm.fits.more(Nms.n30(), 2n, Sl.Slice.size(two), f))

def space(g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +e: Mm.Buffers, +u: Mm.Buffers, +f: Sst.Lim(N.Prog.two(g)), +gr: N.Longer(e, u, 1), b: N.Break.puts(e, u, N.Prog.two(g)), h: Ca.Space(g, fx, m, x, e)) -> Ca.Space(g, fx, m, x, u):
  match g f b h:
    case N.Prog{_, _, _, _, +two, _} f b Tuple{fine, Tuple{Tuple{order, Tuple{room, Tuple{+o, Tuple{l, Tuple{k, +r}}}}}, rest}}:
      (fine, ((order, (room, (o, (Slw.mode.host(two, e, u, o, f, b, l), (k, Sc.longer(1, e, u, gr, Se.Cap.at(x), U32.from_nat(Se.Cap.of(o)), r)))))), rest))

# The program
# -----------

def there(g: N.Prog, +fx: Ss.Fix, +v: Mm.Buffers, +w: Mm.Buffers, +e: {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, h: B.Code.there(g, fx, v)) -> B.Code.there(g, fx, w):
  Ca.there(g, fx, v, w, e, h)

def home(+g: N.Prog, +fx: Ss.Fix, +v: Mm.Buffers, +w: Mm.Buffers, +h: Ps.Grow(N.Prog.two(g), v, w), x: Ca.Home(g, fx, v)) -> Ca.Home(g, fx, w):
  (co, (z, (_, m2))) = x
  +two = N.Prog.two(g)
  +p = Pg.puts.of(two, v, w, h)
  (there(g, fx, v, w, Pg.code(two, v, w, p), co), (Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, Pg.size0(two, v, w, p), z),
    (whole.of(v, w, Pg.memory(two, v, w, h)), Ca.whole.as(v, w, 2, Pg.same2(v, w, Pg.arrays(two, v, w, h)), m2))))

def host.at(fx: Ss.Fix, +bs: Pr.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, h: Pr.Loaded(fx, bs, n, y, top, two, ms, v)) -> Gc.And({Lr.Marks.has_host(ms) == True{} : Bool}, {two == Nat.double(top) : Nat}):
  match fx h:
    case Ss.Fix{_, _, _, +st, +ps} Tuple{_, Tuple{Tuple{+e, _}, Tuple{Tuple{d, _}, _}}}:
      ((%Equal.sym(Lw.Marks(), ms, Pr.Marks(y, st, ps), e) : {Lr.Marks.has_host(_) == True{} : Bool}; Ho.homes(Pr.Homes(ps, y, st))), d)

def pe(+ev: I.Env, +v: Mm.Buffers, +w: Mm.Buffers, +s: Lb.Same3(v, w), h: I.Env.pe(ev, v)) -> I.Env.pe(ev, w):
  (e1, (e2, (e3, (e4, (e5, (e6, (e7, e8))))))) = h
  (e1, (e2, (e3, (e4, (e5, (e6, (e7, Sld.bodies(Ly.Source.here(I.Env.n(ev), I.Env.c(ev)), I.Env.n(ev), v, w, s, e8))))))))

def code(+ev: I.Env, +i: Nat, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +hh: {Lr.Nums.has_host(I.Env.n(ev)) == True{} : Bool}, +e: {I.Env.most(ev) == Md.Unasked() : U32}, +h: Ps.Grow(Nat.double(I.Env.top(ev)), v, w), x: Dp.Code.at(ev, i, Nil{}, st, d, v)) -> Dp.Code.at(ev, i, Nil{}, st, d, w):
  (+b, (+pc, (+kc, ((s, p), (_, (k, c)))))) = x
  +s3 = {Pg.code(Nat.double(I.Env.top(ev)), v, w, Pg.puts.of(Nat.double(I.Env.top(ev)), v, w, h)) : {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}}
  (b, (pc, (kc, ((Pg.stands(ev, st, v, w, hh, e, h, s), pe(ev, v, w, s3, p)), (Unit{}, (Lb.block.same3(Dp.Turn.code(i), I.Env.n(I.Env.at(ev, Lk.Fn.turn())), v, w, pc, kc, s3, k), c))))))

# what Env of a program says
def Known(+g: N.Prog, +fx: Ss.Fix, +ds: List<&2, Nat>) -> Data:
  Gc.And(Gc.And({Lr.Nums.has_host(I.Env.n(Dp.Env(g, fx, ds))) == True{} : Bool}, {I.Env.most(Dp.Env(g, fx, ds)) == Md.Unasked() : U32}), {N.Prog.two(g) == Nat.double(I.Env.top(Dp.Env(g, fx, ds))) : Nat})

def known.of(+ps: Pr.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +ds: List<&2, Nat>, h: Gc.And({Lr.Marks.has_host(ms) == True{} : Bool}, {two == Nat.double(top) : Nat})) -> Known(N.Prog{ps, n, y, top, two, ms}, fx, ds):
  (a, b) = h
  ((a, {==}), b)

def known(g: N.Prog, +fx: Ss.Fix, +ds: List<&2, Nat>, +v: Mm.Buffers, h: Ca.Home(g, fx, v)) -> Known(g, fx, ds):
  match g h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{Tuple{l, _}, _}:
      known.of(ps, n, y, top, two, ms, fx, ds, host.at(fx, ps, n, y, top, two, ms, v, l))

def code.env(+g: N.Prog, +fx: Ss.Fix, +ds: List<&2, Nat>, +i: Nat, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, k: Known(g, fx, ds), +h: Ps.Grow(N.Prog.two(g), v, w), +x: Dp.Code.at(Dp.Env(g, fx, ds), i, Nil{}, st, d, v)) -> Dp.Code.at(Dp.Env(g, fx, ds), i, Nil{}, st, d, w):
  ((+a, +b), +c) = k
  code(Dp.Env(g, fx, ds), i, st, d, v, w, a, b, (%c : Ps.Grow(_, v, w); h), x)

# the slice of the program, and the limit of its words
def slice.of(+ev: I.Env, +i: Nat, +ws: Words(), +st: I.St, +d: S.Cpu, +v: Mm.Buffers, x: Dp.Code.at(ev, i, ws, st, d, v)) -> Pg.One(Nat.double(I.Env.top(ev)), v):
  (_, (_, (_, (((s, _), _), _)))) = x
  s

def one.two(+g: N.Prog, +fx: Ss.Fix, +ds: List<&2, Nat>, +i: Nat, +ws: Words(), +st: I.St, +d: S.Cpu, +v: Mm.Buffers, k: Known(g, fx, ds), +x: Dp.Code.at(Dp.Env(g, fx, ds), i, ws, st, d, v)) -> Pg.One(N.Prog.two(g), v):
  (_, +c) = k
  %Equal.sym(Nat, N.Prog.two(g), Nat.double(I.Env.top(Dp.Env(g, fx, ds))), c) : Pg.One(_, v)
  slice.of(Dp.Env(g, fx, ds), i, ws, st, d, v, x)

def calm(+z: X.Fixed, +ds: List<&2, Nat>, +i: Nat, +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +h: Ps.Grow(N.Prog.two(X.Fixed.g(z)), v, w), x: Dp.Calm(z, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), i, Nil{}, us, m, r, pg, d, v)) ->
  Dp.Calm(z, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), i, Nil{}, us, m, r, pg, d, w):
  (+c, (n, +o)) = x
  +two = N.Prog.two(X.Fixed.g(z))
  (code.env(X.Fixed.g(z), X.Fixed.x(z), ds, i, I.St{m, Dw.Regs(r, us), pg}, d, v, w, known(X.Fixed.g(z), X.Fixed.x(z), ds, v, o), h, c),
    (Slw.none.host(two, v, w, lim(two, v, one.two(X.Fixed.g(z), X.Fixed.x(z), ds, i, Nil{}, I.St{m, Dw.Regs(r, us), pg}, d, v, known(X.Fixed.g(z), X.Fixed.x(z), ds, v, o), c)), n, Pg.puts.of(two, v, w, h)), home(X.Fixed.g(z), X.Fixed.x(z), v, w, h, o)))

def lim.calm(+z: X.Fixed, +ds: List<&2, Nat>, +i: Nat, +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +d: S.Cpu, +v: Mm.Buffers, x: Dp.Calm(z, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), i, Nil{}, us, m, r, pg, d, v)) -> Sst.Lim(N.Prog.two(X.Fixed.g(z))):
  (+c, (_, +o)) = x
  lim(N.Prog.two(X.Fixed.g(z)), v, one.two(X.Fixed.g(z), X.Fixed.x(z), ds, i, Nil{}, I.St{m, Dw.Regs(r, us), pg}, d, v, known(X.Fixed.g(z), X.Fixed.x(z), ds, v, o), c))

# the heap does not ask for more than that
def room.space(+z: X.Fixed, +m: Words(), +x: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, +f: Sst.Lim(N.Prog.two(X.Fixed.g(z))), +h: Ps.Grow(N.Prog.two(X.Fixed.g(z)), v, w), y: Gc.And(Ca.Space(X.Fixed.g(z), X.Fixed.x(z), m, x, v), Ca.Places(X.Fixed.g(z), m, x, v))) ->
  Gc.And(Ca.Space(X.Fixed.g(z), X.Fixed.x(z), m, x, w), Ca.Places(X.Fixed.g(z), m, x, w)):
  (a, b) = y
  +two = N.Prog.two(X.Fixed.g(z))
  +p = Pg.puts.of(two, v, w, h)
  +l = Pg.long(two, v, w, p)
  (space(X.Fixed.g(z), X.Fixed.x(z), m, x, v, w, f, l, p, a), places(X.Fixed.g(z), m, x, v, w, longer(v, w, Pg.memory(two, v, w, h)), l, b))

# LEMMA
def rests(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +i: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +h: Ps.Grow(N.Prog.two(X.Fixed.g(z)), v, w), x: Dp.Rests(z, f, i, d, v)) -> Dp.Rests(z, f, i, d, w):
  match x:
    case Tuple{g, Tuple{+ds, Tuple{+l, Tuple{+wa, Tuple{+us, Tuple{+m, Tuple{+r, Tuple{+pg, Tuple{+new, Tuple{+old, Tuple{+c, Tuple{Tuple{s, more}, o}}}}}}}}}}}}:
      (g, (ds, (l, (wa, (us, (m, (r, (pg, (new, (old, (calm(z, ds, i, us, m, r, pg, d, v, w, h, c),
        ((room.space(z, m, Dp.Space.of(N.Prog.layout(X.Fixed.g(z)), r, new, old), v, w, lim.calm(z, ds, i, us, m, r, pg, d, v, c), h, s), more), o))))))))))))
