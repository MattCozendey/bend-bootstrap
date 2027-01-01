# X2: the program is in buffer 3
# ==============================
#
# there: Code.there of lanes_boots.bend, which a dispatch of Boots asks for, from Coded of lanes_x2.bend. The program is that of a book that the compiler takes (Fixed.fine).

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/better.bend as Bt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../shared/label.bend as Lab
import ../../../shared/place.bend as Pl
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/fronts.bend as Fr
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/rel.bend as Re
import ./lanes_words.bend as Lw
import ./lanes_backs.bend as Ba
import ./lanes_boots.bend as Br
import ./lanes_compiled.bend as Lc
import ./lanes_four.bend as R
import ./lanes_linked.bend as Lk2
import ./lanes_linked_prog.bend as Lp
import ./lanes_loaded.bend as Ld
import ./lanes_made_runs.bend as Mr
import ./lanes_now.bend as N
import ./lanes_program.bend as Pr
import ./lanes_session.bend as Se
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_still_loaded.bend as Sld
import ./lanes_x2_word.bend as Wo
import ./lanes_x2.bend as X
import ./lanes_hop_shown.bend as Hs
import ../../../shared/roles/proofs/role_fine.bend as Rf

def Ok(q: Fs.Prog) -> Data:
  {Fs.Prog.is_ok(q) == True{} : Bool}

# the program of a run is well formed
def is_ok(z: X.Fixed, h: X.Fixed.source(z)) -> Ok(X.Run.q(X.Fixed.run(z))):
  match z h:
    case X.Fixed{R.Run{+q, _, _, _}, _, _, _, _} Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{_, Tuple{+k, Tuple{+e, _}}}}}}:
      %Equal.sym(Fs.Prog, q, X.Joined(n, ds, hs), e) : Ok(_)
      Bt.ok(~Tune.limits(), R.Prog(n, ds, hs), k)

def free(+ps: Pl.Places, +ls: Lab.Labels, +ms: Re.Marks(), +ns: Re.Marks(), +v: Mm.Buffers, h: Ba.Table(Re.Nums{ps, ls, ms}, 5, v)) -> Ba.Table(Re.Nums{ps, ls, ns}, 5, v):
  match h:
    case Tuple{+a, +b}:
      (a, Ba.marks.free(41n, 0n, ps, ls, ms, ns, v, b))

# LEMMA: the table of the ways back, whatever the marks are
def table(+st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +bs: Ld.Bs(), +ms: Lw.Marks(), +code: List<&2, U32>, +v: Mm.Buffers, +k: Ok(Fs.Prog{st, ps}), +em: {ms == Pr.Marks(Tune.layout(), st, ps) : Lw.Marks()}, +e: Lk2.Coded(bs, True{}, code), +o: Se.Of(Pr.Source(Tune.layout(), st, ps), bs, True{}, Ld.There(ms)),
  +s3: Bl.Same3(Sv.Spirv.first(code), v)) -> Ba.Table(Lk2.Nums(bs, True{}, ms), 5, v):
  +c = Pr.Source(Tune.layout(), st, ps)
  +mt = Ld.There(ms)
  +nn = Lk2.Nums(bs, True{}, mt)
  +x = Lk2.code.is(bs, True{}, code, e)
  +d = Lc.names.code(c, bs, True{}, mt, code, o, x)
  +w = Mr.valid.host(Se.Prog(c), V.Depths(), mt, Ld.host(Tune.layout(), st, ps, ms, em), Lc.valid.ok(st, ps, k, d))
  +t = Ba.table.fits(bs, True{}, mt, c, code, Ba.in.env(c, V.Depths(), Lk2.Top(bs), Lk2.Places(bs, True{}), Lk2.Labels(bs, True{}), mt, Sv.Spirv.first(code), Ld.env(c, V.Depths(), bs, mt, code, w, o, e)),
    Ba.back.in(st, ps, d), Fr.lens(Ly.Source.here(nn, c), bs, nn, o, Fr.source.full(c, nn)), x)
  free(Lk2.Places(bs, True{}), Lk2.Labels(bs, True{}), mt, ms, v, Ba.table.same(nn, Sv.Spirv.first(code), v, s3, t))

def code.of(+n: Re.Nums, +top: Nat, +two: Nat, +ms: Lw.Marks(), +code: List<&2, U32>, +st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +lim: Gc.Lim, +max: Nat, +v: Mm.Buffers, +k: Ok(Fs.Prog{st, ps}), +s3: Bl.Same3(Sv.Spirv.first(code), v), h: Ld.Linked(n, Tune.layout(), top, two, ms, code, Fs.Prog{st, ps})) ->
  Br.Code.there(N.Prog{Fs.Prog.blocks(Fs.Prog{st, ps}), n, Tune.layout(), top, two, ms}, Ss.Fix{Tune.layout(), lim, max, st, ps}, v):
  match h:
    case Tuple{+bs, Tuple{Tuple{+e, +o}, Tuple{Tuple{+en, +em}, Tuple{+et, +ew}}}}:
      +d = Lc.names.code(Pr.Source(Tune.layout(), st, ps), bs, True{}, Ld.There(ms), code, o, Lk2.code.is(bs, True{}, code, e))
      (Ld.loaded.of(bs, n, Tune.layout(), top, two, ms, code, st, ps, lim, max, V.Depths(), v, Lc.valid.ok(st, ps, k, d), s3, ((e, o), ((en, em), (et, ew)))),
        (((5, (%Equal.sym(Re.Nums, n, Lk2.Nums(bs, True{}, ms), en) : N.Back.table(_, 5, v); table(st, ps, bs, ms, code, v, k, em, e, o, s3))), Sld.read3(Sv.Spirv.first(code), v, 4, Gr.U(two), s3, Wo.made(bs, two, code, (%et : {two == Nat.double(_) : Nat}; ew), Lk2.code.is(bs, True{}, code, e)))), ({==}, Rf.fix.fine(Tune.layout(), Hs.layout(), lim, max, Fs.Prog{st, ps}, k))))

def there.at(g: N.Prog, q: Fs.Prog, +lim: Gc.Lim, +max: Nat, +code: List<&2, U32>, +v: Mm.Buffers, +k: Ok(q), +s3: Bl.Same3(Sv.Spirv.first(code), v), +eb: {Fs.Prog.blocks(q) == N.Prog.blocks(g) : Pr.Blocks()}, +ey: {N.Prog.layout(g) == Tune.layout() : Rt.Layout}, h: Lp.Linked(g, code, q)) ->
  Br.Code.there(g, X.Fix.of(q, N.Prog.layout(g), lim, max), v):
  match g q k eb ey h:
    case N.Prog{+bl, +n, +y, +top, +two, +ms} Fs.Prog{+st, +ps} +k +eb +ey h:
      %Equal.sym(Rt.Layout, y, Tune.layout(), ey) : Br.Code.there(N.Prog{bl, n, _, top, two, ms}, Ss.Fix{_, lim, max, st, ps}, v)
      %eb : Br.Code.there(N.Prog{_, n, Tune.layout(), top, two, ms}, Ss.Fix{Tune.layout(), lim, max, st, ps}, v)
      code.of(n, top, two, ms, code, st, ps, lim, max, v, k, s3, (%ey : Ld.Linked(n, _, top, two, ms, code, Fs.Prog{st, ps}); h))

# LEMMA
def there(+z: X.Fixed, +v: Mm.Buffers, f: X.Fixed.fine(z), +c: X.Coded(z, v)) -> Br.Code.there(X.Fixed.g(z), X.Fixed.x(z), v):
  match f:
    case Tuple{Tuple{+eb, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ey, +lk}}}}}}}, Tuple{_, +so}}:
      there.at(X.Fixed.g(z), X.Run.q(X.Fixed.run(z)), X.Fixed.lim(z), U32.to_nat(X.Fixed.most(z)), X.Made.code(X.Fixed.m(z)), v, is_ok(z, so), c, eb, ey, lk)
