# The passes of the first lane, one by one, stay in its part of the deal
# =====================================================================
#
# From what the first lane knows between two passes (Inv): a pass of a walk (walk), a pass that is a turn (turn) and the last code (last) touch what is in the zones of the lane, and Inv stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/code_kept.bend as Ckd
import ../../Machine/proofs/control.bend as Cc
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/first_known.bend as Fk
import ../../Machine/proofs/first_view.bend as Fv
import ../../Machine/proofs/first_zones.bend as Fz
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/idle_loops.bend as Ip
import ../../Machine/proofs/idle_symbols.bend as Is
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/lane_union.bend as Lu
import ../../Machine/proofs/lens.bend as Ln
import ../../Machine/proofs/lets.bend as Ls
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_first.bend as Sf
import ../../Machine/proofs/slice_touched.bend as Sd
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/turn_state.bend as St
import ../../Machine/proofs/turn_walks.bend as Tw
import ../../Machine/proofs/walks_begin.bend as Wb
import ../../Machine/proofs/walks_runs.bend as Wr
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_boots_laps.bend as Lps
import ./lanes_boots_loop.bend as Bl
import ./lanes_boots_opened.bend as Ot
import ./lanes_boots_own.bend as Ob
import ./lanes_boots_pass.bend as Bp
import ./lanes_boots_zones.bend as Bz
import ../../Machine/proofs/lane_zones.bend as Lz
import ../../Machine/proofs/slice_zones.bend as Zn
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_reads.bend as Rd
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/touched.bend as To
import ./lanes_turn_reads.bend as Tr2
import ./lanes_near_walk.bend as Nw
import ./lanes_state.bend as S
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_turn_head.bend as Hd
import ./lanes_turn_puts.bend as P

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# What the lane knows between two passes
# --------------------------------------

# no buffer has another size than in ds, and the code is the same
def Inv(+b: Bool, +two: Nat, +k: Nat, +ds: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers) -> Data:
  K.P2(Nw.Own(b, two, k, vs), K.P2(K.P2(La.Fits(vs), Ln.Enough(vs)), Bl.Space(ds, cs)))

def Names() -> Vs():
  [G.On(), G.Base(), G.Me(), G.Bank(), G.Rel(), Ma.Two(), G.Vars()]

def leaves() -> Yes(To.Code.leaves(Re.Loop(), Names())):
  {==}

def on(+i: U32, +x: U32, +vs: Vs(), +ws: Vs(), +e: {Me.At(U32, vs, i, 0) == Me.At(U32, ws, i, 0) : Mu()}, +h: St.Has(vs, i, x)) -> St.Has(ws, i, x):
  Equal.trans(Mu(), Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Some{x}, Equal.sym(Mu(), Me.At(U32, vs, i, 0), Me.At(U32, ws, i, 0), e), h)

def own.on(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +ws: Vs(), t: To.Kept(Names(), vs, ws), h: Nw.Own(b, two, k, vs)) -> Nw.Own(b, two, k, ws):
  match t h:
    case Tuple{+e0, Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+e4, Tuple{+e5, Tuple{+e6, _}}}}}}} Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, +h6}}}}}}:
      (on(G.On(), 1, vs, ws, e0, h0), (on(G.Base(), 0, vs, ws, e1, h1), (on(G.Me(), 0, vs, ws, e2, h2), (on(G.Bank(), Fk.Bit(b), vs, ws, e3, h3), (on(G.Rel(), Is.Rel(two), vs, ws, e4, h4), (on(Ma.Two(), Gr.U(two), vs, ws, e5, h5), on(G.Vars(), Fz.W(k), vs, ws, e6, h6)))))))

def fits.on(+vs: Vs(), +ws: Vs(), +e: {Gt.Shape(ws) == Gt.Shape(vs) : Vs()}, h: La.Fits(vs)) -> La.Fits(ws):
  match h:
    case Tuple{+ms, +f}:
      (ms, Equal.trans(Vs(), Gt.Shape(ws), Gt.Shape(vs), List.append(&2, U32, Gt.First(), ms), e, f))

# LEMMA
def inv(+b: Bool, +two: Nat, +k: Nat, +ds: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +es: Mm.Buffers, +run: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, es}} : Mst()}, h: Inv(b, two, k, ds, vs, cs)) -> Inv(b, two, k, ds, ws, es):
  match h:
    case Tuple{+o, Tuple{Tuple{+f, +e}, +sp}}:
      (own.on(b, two, k, vs, ws, To.kept(Re.Loop(), 0, 0, 0, Names(), vs, vs, cs, Me.St{ws, es}, run, leaves(), To.kept.all(Names(), vs)), o),
        ((fits.on(vs, ws, Bl.shape.run(Re.Loop(), 0, 0, 0, vs, cs, Gt.Shape(vs), Me.St{ws, es}, run, {==}), f),
          (%Equal.sym(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), Hd.size(Re.Loop(), 0, 0, vs, cs, Me.St{ws, es}, run)) : Yes(Nat.is_le(U32.to_nat(G.Vars()), _)); e)),
          Bl.space.then(ds, cs, es, sp, (Th.sizes(Re.Loop(), 0, 0, 0, vs, cs, Mz.Sizes(cs), Me.St{ws, es}, run, {==}), Ckd.code(Re.Loop(), 0, 0, 0, vs, cs, 3, Me.St{ws, es}, {==}, run)))))

def room(+b: Bool, +two: Nat, +k: Nat, +ds: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, h: Inv(b, two, k, ds, vs, cs)) -> Ls.Room(vs):
  match h:
    case Tuple{_, Tuple{Tuple{_, +e}, _}}:
      Ln.room(vs, e)

def own(+b: Bool, +two: Nat, +k: Nat, +ds: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, h: Inv(b, two, k, ds, vs, cs)) -> Nw.Own(b, two, k, vs):
  match h:
    case Tuple{+o, _}:
      o

def space(+b: Bool, +two: Nat, +k: Nat, +ds: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, h: Inv(b, two, k, ds, vs, cs)) -> Bl.Space(ds, cs):
  match h:
    case Tuple{_, Tuple{_, +s}}:
      s

def base(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), h: Nw.Own(b, two, k, vs)) -> St.Has(vs, G.Base(), 0):
  match h:
    case Tuple{_, Tuple{+a, _}}:
      a

def two.of(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), h: Nw.Own(b, two, k, vs)) -> St.Has(vs, Ma.Two(), Gr.U(two)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}:
      a

def read3(+bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, +e: {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, +h: {Me.Read(bs, 3, 4) == Some{x} : Mu()}) -> {Me.Read(cs, 3, 4) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(cs, 3, 4), Me.Read(bs, 3, 4), Some{x}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 4)), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), e), h)

def read4(+two: Nat, +ds: Mm.Buffers, +cs: Mm.Buffers, +g: {Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Mu()}, h: Bl.Space(ds, cs)) -> {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Mu()}:
  match h:
    case Tuple{_, +e}:
      read3(ds, cs, Gr.U(two), e, g)

# From the zones to the deal
# --------------------------

def sized(+r: Lps.Room, +ds: Mm.Buffers, +cs: Mm.Buffers, sp: Bl.Space(ds, cs), z: Lps.Sized(r, ds)) -> Lps.Sized(r, cs):
  match sp:
    case Tuple{+e, _}:
      Lps.sized.same(r, ds, cs, e, z)

def deal.of(+c: Sh.Code, +two: Nat, +b: Bool, +k: Nat, +cod: U32, +arr: U32, +mem: U32, +vs: Vs(), +cs: Mm.Buffers, +s: Me.St, e: Bz.Sizes(Mz.Sizes(cs), cod, arr, mem), +o: Yes(Lz.Sites.fair(To.Code.sites(c, Nil{}))), +run: {Me.Code.run(c, 0, 0, 0, vs, cs) == Some{s} : Mst()}, n: Fz.Every(Ob.Of(c, vs, cs), two, b, k)) -> Zo.Inside(Ob.Of(c, vs, cs), Bz.Part(two, b, Fz.W(k), cod, arr, mem)):
  match e:
    case Tuple{+e1, Tuple{+e2, +e3}}:
      Ob.inside(Ob.Of(c, vs, cs), two, b, k, cod, arr, mem, Mz.Sizes(cs), e1, e2, e3, Th.code(c, 0, 0, 0, vs, cs, Mz.Sizes(cs), s, run, {==}),
        Lz.fair(Ob.Of(c, vs, cs), To.Code.sites(c, Nil{}), Nil{}, 0, vs, o, To.code(c, Nil{}, 0, 0, 0, Nil{}, vs, vs, cs, Lz.leaves.none(c), Unit{})), n)

# LEMMA: what a code touches is in the deal, when its words of control are in the zones
def deal(+c: Sh.Code, +b: Bool, +two: Nat, +k: Nat, +ds: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +s: Me.St, +z: Lps.Sized(Ot.Rm(ds, b, Bn.Pow(k)), ds), +sp: Bl.Space(ds, cs), +o: Yes(Lz.Sites.fair(To.Code.sites(c, Nil{}))), +run: {Me.Code.run(c, 0, 0, 0, vs, cs) == Some{s} : Mst()}, n: Fz.Every(Ob.Of(c, vs, cs), two, b, k)) -> Zo.Inside(Ob.Of(c, vs, cs), Ot.Zs(two, ds, b, Bn.Pow(k))):
  deal.of(c, two, b, k, Ot.Size(ds, 3), Ot.Size(ds, 2), Ot.Size(ds, 1), vs, cs, s, sized(Ot.Rm(ds, b, Bn.Pow(k)), ds, cs, sp, z), o, run, n)

# The stages of a walk
# --------------------

def stage(+st: U32, +o: Sh.Bin, +n: U32, +vs: Vs(), +u: Mm.Buffers, +z: Bool, h: St.Has(vs, G.Stage(), st), e: {Me.Bin.eval(o, st, n) == Some{Me.Bit(z)} : Mu()}) -> {Me.Exp.eval(Sh.Exp.op{o, G.V(G.Stage()), G.K(n)}, 0, vs, u) == Some{Me.Bit(z)} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, vs, G.Stage(), 0), Some{st}, h) : {Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Some{n}, y => Me.Bin.eval(o, x, y))) == Some{Me.Bit(z)} : Mu()}
  e

# the stage st is none of the others
def Parks(+st: U32) -> Data:
  K.P2({U32.is_ne(st, 0) == True{} : Bool}, K.P2({Me.Bin.eval(Sh.Bin.lt{}, st, 9) == Some{0} : Mu()}, K.P2({Me.Bin.eval(Sh.Bin.eq{}, st, 9) == Some{0} : Mu()}, {Me.Bin.eval(Sh.Bin.eq{}, st, 12) == Some{0} : Mu()})))

def parks(out: Bool) -> Parks(Nw.Way.stage(out)):
  match out:
    case True{}:
      ({==}, ({==}, ({==}, {==})))
    case False{}:
      ({==}, ({==}, ({==}, {==})))

def rest.touches(+st: U32, +vs: Vs(), +u: Mm.Buffers, +h: St.Has(vs, G.Stage(), st), +nz: {U32.is_ne(st, 0) == True{} : Bool}) -> {Ob.Of(G.Group.pass(), vs, u) == Ob.Of(Bp.Rest(), vs, u) : T.Touches()}:
  %Equal.sym(Mu(), Me.At(U32, vs, G.Stage(), 0), Some{st}, h) : {T.Next(_, x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Ob.Of(Bp.Rest(), vs, u), Ob.Of(G.Group.turn(), vs, u)),
      T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u), Bp.Turn(vs, u)), ws => cs => Nil{}))) == Ob.Of(Bp.Rest(), vs, u) : T.Touches()}
  %Equal.sym(Bool, U32.is_ne(st, 0), True{}, nz) : {T.Both(Bool.pick(T.Touches(), _, Ob.Of(Bp.Rest(), vs, u), Ob.Of(G.Group.turn(), vs, u)),
      T.After(Bool.pick(Mst(), _, Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u), Bp.Turn(vs, u)), ws => cs => Nil{})) == Ob.Of(Bp.Rest(), vs, u) : T.Touches()}
  +q = Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u)
  %Equal.sym(T.Touches(), T.After(q, ws => cs => Nil{}), Nil{}, Lps.none(q)) : {T.Both(Ob.Of(Bp.Rest(), vs, u), _) == Ob.Of(Bp.Rest(), vs, u) : T.Touches()}
  Lps.all(Ob.Of(Bp.Rest(), vs, u))

def rest.run(+st: U32, +vs: Vs(), +u: Mm.Buffers, +h: St.Has(vs, G.Stage(), st), +nz: {U32.is_ne(st, 0) == True{} : Bool}) -> {Bp.Pass(vs, u) == Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u) : Mst()}:
  %Equal.sym(Mu(), Me.At(U32, vs, G.Stage(), 0), Some{st}, h) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u), Bp.Turn(vs, u)), ws => ds => Me.Code.run(Ma.End(), 0, 0, 0, ws, ds))) == Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u) : Mst()}
  %Equal.sym(Bool, U32.is_ne(st, 0), True{}, nz) : {Me.St.then(Bool.pick(Mst(), _, Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u), Bp.Turn(vs, u)), ws => ds => Me.Code.run(Ma.End(), 0, 0, 0, ws, ds)) == Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u) : Mst()}
  Bp.then.end(Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u))

def park.touches(+st: U32, +vs: Vs(), +u: Mm.Buffers, +h: St.Has(vs, G.Stage(), st), p: Parks(st)) -> {Ob.Of(G.Group.pass(), vs, u) == Ob.Of(G.Park.pass(), vs, u) : T.Touches()}:
  match p:
    case Tuple{+nz, Tuple{+a, Tuple{+b, +c}}}:
      +r = Ob.Of(G.Park.pass(), vs, u)
      Equal.trans(T.Touches(), Ob.Of(G.Group.pass(), vs, u), Ob.Of(Bp.Rest(), vs, u), r, rest.touches(st, vs, u, h, nz),
        Equal.trans(T.Touches(), Ob.Of(Bp.Rest(), vs, u), Ob.Of(Bp.Rest2(), vs, u), r, Lps.pick(Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Bp.Rest2(), vs, u, False{}, stage(st, Sh.Bin.lt{}, 9, vs, u, False{}, h, a), {==}),
          Equal.trans(T.Touches(), Ob.Of(Bp.Rest2(), vs, u), Ob.Of(Bp.Rest3(), vs, u), r, Lps.pick(Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Bp.Rest3(), vs, u, False{}, stage(st, Sh.Bin.eq{}, 9, vs, u, False{}, h, b), {==}),
            Lps.pick(Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), vs, u, False{}, stage(st, Sh.Bin.eq{}, 12, vs, u, False{}, h, c), {==}))))

def park.run(+st: U32, +vs: Vs(), +u: Mm.Buffers, +h: St.Has(vs, G.Stage(), st), p: Parks(st)) -> {Bp.Pass(vs, u) == Me.Code.run(G.Park.pass(), 0, 0, 0, vs, u) : Mst()}:
  match p:
    case Tuple{+nz, Tuple{+a, Tuple{+b, +c}}}:
      +r = Me.Code.run(G.Park.pass(), 0, 0, 0, vs, u)
      Equal.trans(Mst(), Bp.Pass(vs, u), Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u), r, rest.run(st, vs, u, h, nz),
        Equal.trans(Mst(), Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u), Me.Code.run(Bp.Rest2(), 0, 0, 0, vs, u), r, Bp.pick(Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Bp.Rest2(), vs, u, False{}, stage(st, Sh.Bin.lt{}, 9, vs, u, False{}, h, a)),
          Equal.trans(Mst(), Me.Code.run(Bp.Rest2(), 0, 0, 0, vs, u), Me.Code.run(Bp.Rest3(), 0, 0, 0, vs, u), r, Bp.pick(Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Bp.Rest3(), vs, u, False{}, stage(st, Sh.Bin.eq{}, 9, vs, u, False{}, h, b)),
            Bp.pick(Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), vs, u, False{}, stage(st, Sh.Bin.eq{}, 12, vs, u, False{}, h, c)))))

# on all buffers the first lane runs the pass as it is
def first.run(+vs: Vs(), +cs: Mm.Buffers, +h: St.Has(vs, G.Base(), 0)) -> {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Bp.Pass(vs, cs) : Mst()}:
  Sf.run(G.Group.pass(), 0, 0, vs, cs, h, {==}, {==})

def first.touches(+vs: Vs(), +cs: Mm.Buffers, +h: St.Has(vs, G.Base(), 0)) -> {Ob.Of(Re.Loop(), vs, cs) == Ob.Of(G.Group.pass(), vs, cs) : T.Touches()}:
  Sf.touches(G.Group.pass(), 0, 0, vs, cs, h, {==}, {==})

# A pass of a walk
# ----------------

def N2(+two: Nat) -> U32:
  Gr.U(Nat.add(two, two))

def shl.two(+two: Nat) -> {Me.Bin.eval(Sh.Bin.shl{}, Gr.U(two), 1) == Some{N2(two)} : Mu()}:
  St.double(Gr.U(two), N2(two), Gr.eq([two], Nil{}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, {==}))

# the lane is on a walk, as L.Walks
def Walks(+vs: Vs()) -> Data:
  Gc.Alt(St.Has(vs, G.Stage(), 10), Gc.Alt(St.Has(vs, G.Stage(), 11), St.Has(vs, G.Stage(), 12)))

def walk.by(+c: Sh.Code, +b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, +h: St.Has(vs, G.Base(), 0), +e: {Ob.Of(G.Group.pass(), vs, cs) == Ob.Of(c, vs, cs) : T.Touches()}, n: Nw.Near(c, two, b, k, vs, cs)) -> Nw.Near(Re.Loop(), two, b, k, vs, cs):
  %Equal.sym(T.Touches(), Ob.Of(Re.Loop(), vs, cs), Ob.Of(c, vs, cs), Equal.trans(T.Touches(), Ob.Of(Re.Loop(), vs, cs), Ob.Of(G.Group.pass(), vs, cs), Ob.Of(c, vs, cs), first.touches(vs, cs, h), e)) : Fz.Every(_, two, b, k)
  n

def ran(+c: Sh.Code, +vs: Vs(), +cs: Mm.Buffers, +s: Me.St, +h: St.Has(vs, G.Base(), 0), +e: {Bp.Pass(vs, cs) == Me.Code.run(c, 0, 0, 0, vs, cs) : Mst()}, +run: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{s} : Mst()}) -> {Me.Code.run(c, 0, 0, 0, vs, cs) == Some{s} : Mst()}:
  Equal.trans(Mst(), Me.Code.run(c, 0, 0, 0, vs, cs), Bp.Pass(vs, cs), Some{s}, Equal.sym(Mst(), Bp.Pass(vs, cs), Me.Code.run(c, 0, 0, 0, vs, cs), e),
    Equal.trans(Mst(), Bp.Pass(vs, cs), Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), Some{s}, Equal.sym(Mst(), Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), Bp.Pass(vs, cs), first.run(vs, cs, h)), run))

def Walked(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs()) -> Data:
  K.P2(Nw.Near(Re.Loop(), two, b, k, vs, cs), Wb.Begun(N2(two), ws))

def begun.park(+st: U32, +ch: U32, +two: Nat, +vs: Vs(), +cs: Mm.Buffers, +s: Me.St, +hs: St.Has(vs, G.Stage(), st), +hc: St.Has(vs, G.CH(), ch), +ht: St.Has(vs, Ma.Two(), Gr.U(two)), +run: {Me.Code.run(G.Park.pass(), 0, 0, 0, vs, cs) == Some{s} : Mst()}) -> Wb.Begun(N2(two), Wb.St.vs(s)):
  Wb.park(vs, cs, s, st, ch, Gr.U(two), N2(two), hs, hc, ht, shl.two(two), run)

def begun.of(+two: Nat, +vs: Vs(), +cs: Mm.Buffers, +s: Me.St, +ht: St.Has(vs, Ma.Two(), Gr.U(two)), +run: {Me.Code.run(G.Park.pass(), 0, 0, 0, vs, cs) == Some{s} : Mst()}, h: Wb.Begun(N2(two), vs)) -> Wb.Begun(N2(two), Wb.St.vs(s)):
  match h:
    case Tuple{+st, Tuple{+ch, Tuple{+hs, Tuple{+hc, _}}}}:
      begun.park(st, ch, two, vs, cs, s, hs, hc, ht, run)

def park.near(+out: Bool, +b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +es: Mm.Buffers, +f: Cs.Fits(two), +hk: Yes(Nat.is_lt(k, 7n)), +r: Ls.Room(vs), +o: Nw.Own(b, two, k, vs), +g: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Mu()}, +hs: St.Has(vs, G.Stage(), Nw.Way.stage(out)),
  +run: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, es}} : Mst()}, +e: Nw.Ends(out, ws), +q: Wb.Begun(N2(two), vs)) -> Walked(b, two, k, vs, cs, ws):
  +h0 = base(b, two, k, vs, o)
  +r2 = ran(G.Park.pass(), vs, cs, Me.St{ws, es}, h0, park.run(Nw.Way.stage(out), vs, cs, hs, parks(out)), run)
  (walk.by(G.Park.pass(), b, two, k, vs, cs, h0, park.touches(Nw.Way.stage(out), vs, cs, hs, parks(out)), Nw.park(out, b, two, k, vs, cs, ws, es, f, hk, r, o, g, hs, r2, e, q)),
    begun.of(two, vs, cs, Me.St{ws, es}, two.of(b, two, k, vs, o), r2, q))

def away.at(+st: U32, +vs: Vs(), +hs: St.Has(vs, G.Stage(), st), +ok: Yes(Wb.Ok(st)), h: Ip.At(vs, Nil{}, G.CH(), Kn.Fact.none{})) -> Wb.In(Wb.Away(), vs):
  match h:
    case Tuple{+ch, Tuple{+hc, _}}:
      (st, (ch, (hs, (hc, Inr{Inr{Inl{({==}, ok)}}}))))

def away(+st: U32, +vs: Vs(), +r: Ls.Room(vs), +hs: St.Has(vs, G.Stage(), st), +ok: Yes(Wb.Ok(st))) -> Wb.In(Wb.Away(), vs):
  away.at(st, vs, hs, ok, Ip.free(vs, Nil{}, G.CH(), r, {==}))

# the loop goes on
def Runs(+vs: Vs()) -> Data:
  Hp.Ex(U32, a => Gc.And(St.Has(vs, Ma.Run(), a), {U32.is_ne(a, 0) == True{} : Bool}))

# the run is over, or the lane knows how many of its entries it offers, or it goes on with the walk
def After(+ws: Vs()) -> Data:
  Gc.Alt(St.Has(ws, Ma.Run(), 0), Nw.Done(ws))

def done.of(+vs: Vs(), +ws: Vs(), +s: Wr.Same(vs, ws), rn: Runs(vs), e: After(ws)) -> Nw.Done(ws):
  match rn e:
    case _ Inr{+d}:
      d
    case Tuple{+a, Tuple{+ha, +ne}} Inl{+h0}:
      K.ft(Nw.Done(ws), Equal.trans(Bool, True{}, U32.is_ne(a, 0), False{}, Equal.sym(Bool, U32.is_ne(a, 0), True{}, ne),
        Equal.cong(U32, Bool, x => U32.is_ne(x, 0), a, 0, K.some.inj(U32, a, 0, Equal.trans(Mu(), Some{a}, Me.At(U32, vs, Ma.Run(), 0), Some{0}, Equal.sym(Mu(), Me.At(U32, vs, Ma.Run(), 0), Some{a}, ha), Equal.trans(Mu(), Me.At(U32, vs, Ma.Run(), 0), Me.At(U32, ws, Ma.Run(), 0), Some{0}, Equal.sym(Mu(), Me.At(U32, ws, Ma.Run(), 0), Me.At(U32, vs, Ma.Run(), 0), s), h0))))))

def back.done(+two: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +es: Mm.Buffers, +h0: St.Has(vs, G.Base(), 0), +ht: St.Has(vs, Ma.Two(), Gr.U(two)), +hs: St.Has(vs, G.Stage(), 11), +run: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, es}} : Mst()}, +rn: Runs(vs), +e: After(ws), q: Wb.Begun(N2(two), vs)) -> Nw.Done(ws):
  match q:
    case Tuple{+st, Tuple{+ch, Tuple{_, Tuple{+hc, _}}}}:
      done.of(vs, ws, Wr.back(vs, cs, Me.St{ws, es}, ch, Gr.U(two), N2(two), hs, hc, ht, shl.two(two), ran(G.Park.pass(), vs, cs, Me.St{ws, es}, h0, park.run(11, vs, cs, hs, parks(False{})), run)), rn, e)

# LEMMA: a pass of a walk
def walk(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +es: Mm.Buffers, +f: Cs.Fits(two), +hk: Yes(Nat.is_lt(k, 7n)), +r: Ls.Room(vs), +o: Nw.Own(b, two, k, vs), +g: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Mu()}, w: Walks(vs),
  +run: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, es}} : Mst()}, +rn: Runs(vs), +e: After(ws), +q: Wb.Begun(N2(two), vs)) -> Walked(b, two, k, vs, cs, ws):
  match w:
    case Inl{+hs}:
      park.near(True{}, b, two, k, vs, cs, ws, es, f, hk, r, o, g, hs, run, Unit{}, q)
    case Inr{Inl{+hs}}:
      park.near(False{}, b, two, k, vs, cs, ws, es, f, hk, r, o, g, hs, run, back.done(two, vs, cs, ws, es, base(b, two, k, vs, o), two.of(b, two, k, vs, o), hs, run, rn, e, q), q)
    case Inr{Inr{+hs}}:
      +h0 = base(b, two, k, vs, o)
      +r2 = ran(G.Learn.pass(), vs, cs, Me.St{ws, es}, h0, Bp.learn(vs, cs, hs), run)
      (walk.by(G.Learn.pass(), b, two, k, vs, cs, h0, Lps.learn(vs, cs, hs), Nw.learn(b, two, k, vs, cs, ws, es, f, hk, r, o, g, hs, r2, done.of(vs, ws, Wr.learn(vs, cs, ws, es, r2), rn, e))),
        Wb.good(Wb.After(G.Learn.pass(), Wb.Away()), N2(two), ws, Wb.learn.good(), Wb.after(G.Learn.pass(), Wb.Away(), 0, 0, vs, cs, Me.St{ws, es}, r2, away(12, vs, r, hs, {==}))))

# A pass that is a turn
# ---------------------

# THE TURN OF THE FIRST LANE, as it sees its slice (u): it runs, the frames are in their places, and its instruction does what the steps of the machine do (Plain of ./lanes_turn_head.bend)
def Turning(+two: Nat, +vs: Vs(), +cs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u => Sigma<&2, &2, Me.St, s => Sigma<&2, &2, Me.St, t => Sigma<&2, &2, U32, fp => Sigma<&2, &2, U32, alt => K.P2(K.P2(S.View.of(cs, 0n, two, u), {Me.Code.run(G.Group.turn(), 0, 0, 0, vs, u) == Some{s} : Mst()}), K.P2(K.P2(P.Frame(two, fp), P.Frame(two, alt)),
    K.P2(K.P2(St.Has(vs, Ma.Fp(), fp), St.Has(vs, Ma.Alt(), alt)),
      Sigma<&2, &2, U32, pc => Sigma<&2, &2, U32, kw => K.P2(St.Has(vs, Ma.Pc(), pc), K.P2({Me.Read(u, 3, pc) == Some{kw} : Mu()}, K.P2({U32.is_eq(U32.and(kw, 255), 194) == False{} : Bool}, Hd.Plain(Ma.Turn(), U32.and(U32.and(kw, 255), 127), two, vs, u, t))))>>)))>>>>>

# what the lane knows besides when it takes a turn
def Calm(+vs: Vs()) -> Data:
  K.P2(St.Has(vs, G.Fail(), 0), K.P2(St.Has(vs, G.Goes(), 0), K.P2(St.Has(vs, G.Again(), 0), K.P2(St.Has(vs, Ma.Run(), 1), K.P2(St.Has(vs, G.Stage(), 0), Ip.At(vs, Nil{}, G.Ent(), St.Few()))))))

def begins(+b: Bool, +two: Nat, +k: Nat, +fp: U32, +alt: U32, +vs: Vs(), +hf: St.Has(vs, Ma.Fp(), fp), +ha: St.Has(vs, Ma.Alt(), alt), o: Nw.Own(b, two, k, vs), c: Calm(vs)) -> Hd.Begins(b, two, fp, alt, vs):
  match o c:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, _}}}}}} Tuple{+c0, Tuple{+c1, Tuple{+c2, Tuple{+c3, Tuple{+c4, +c5}}}}}:
      (h0, (h1, (h2, (h3, (h4, (h5, (c0, (c1, (c2, (c3, (c4, (c5, (hf, (ha, Unit{}))))))))))))))

def calm.stage(+vs: Vs(), c: Calm(vs)) -> St.Has(vs, G.Stage(), 0):
  match c:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}:
      a

def size.fits(+two: Nat, +f: Cs.Fits(two)) -> Yes(N.fits(Nu.n32(), Sl.Slice.size(two))):
  N.fits.le(Nu.n32(), Sl.Slice.size(two), Nat.add(Nat.mul(64n, Cc.Size(two)), 64n),
    Li.lin([two], [], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, Li.Ex.k{64n}}, {==}, {==}), f)

def two.fits(+two: Nat, +f: Cs.Fits(two)) -> Tr2.Fits(two):
  N.fits.le(Nu.n32(), two, Sl.Slice.size(two), Li.lin([two], [], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==}), size.fits(two, f))

def size.as(+two: Nat) -> {Sl.Slice.size(two) == Nat.add(Co.Rel(two), 128n) : Nat}:
  K.add.comm(128n, Sl.Slice.links(two))

def view.size(+two: Nat, +cs: Mm.Buffers, +u: Mm.Buffers, v: S.View.of(cs, 0n, two, u)) -> {Tr.Tree.get(U32, Mz.Sizes(u), 0) == Some{Gr.U(Nat.add(Co.Rel(two), 128n))} : Mu()}:
  match v:
    case Tuple{_, Tuple{+e, _}}:
      %size.as(two) : {Tr.Tree.get(U32, Mz.Sizes(u), 0) == Some{Gr.U(_)} : Mu()}
      Equal.trans(Mu(), Tr.Tree.get(U32, Mz.Sizes(u), 0), W.Size(u, 0), Some{Gr.U(Sl.Slice.size(two))}, Mz.size.at(u, 0), e)

def view.read(+two: Nat, +cs: Mm.Buffers, +u: Mm.Buffers, +g: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Mu()}, v: S.View.of(cs, 0n, two, u)) -> {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}:
  match v:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +e}}}}:
      read3(cs, u, Gr.U(two), e, g)

# on the slice from the word 0 on nothing moves
def still(ts: T.Touches(), f: Zn.All.fair(ts)) -> {Sd.Moved(ts, 0) == ts : T.Touches()}:
  match ts f:
    case Nil{} _:
      {==}
    case Con{T.Touch{+v, +b, +i}, +rest} Tuple{+a, more}:
      +h = K.and.l(Sc.Buffer.is_known(b), Bool.not(v) || Bool.not(U32.is_eq(b, 3)), a)
      %Equal.sym(U32, Sc.Slot(b, 0, i), i, Fv.slot(b, i, h)) : {Con{T.Touch{v, b, _}, Sd.Moved(rest, 0)} == Con{T.Touch{v, b, i}, rest} : T.Touches()}
      Equal.cong(T.Touches(), T.Touches(), z => Con{T.Touch{v, b, i}, z}, Sd.Moved(rest, 0), rest, still(rest, more))

def turn.view(+two: Nat, +vs: Vs(), +cs: Mm.Buffers, +u: Mm.Buffers, s: Me.St, +f: Cs.Fits(two), +h0: St.Has(vs, G.Base(), 0), +h: St.Has(vs, G.Stage(), 0), +v: S.View.of(cs, 0n, two, u), +run: {Me.Code.run(G.Group.turn(), 0, 0, 0, vs, u) == Some{s} : Mst()}) -> {Ob.Of(Re.Loop(), vs, cs) == Ob.Of(G.Group.turn(), vs, u) : T.Touches()}:
  match s run:
    case Me.St{+ws, +w} +run:
      Equal.trans(T.Touches(), Ob.Of(Re.Loop(), vs, cs), Sd.Moved(Ob.Of(G.Group.pass(), vs, u), 0), Ob.Of(G.Group.turn(), vs, u),
        Sd.code(G.Group.pass(), 0, 0, 0, 0, vs, u, cs, 0, Sl.Slice.size(two), ws, w, size.fits(two, f), Gt.pass.local(), h0, v, Equal.trans(Mst(), Bp.Pass(vs, u), Bp.Turn(vs, u), Some{Me.St{ws, w}}, Bp.turn(vs, u, h), run)),
        Equal.trans(T.Touches(), Sd.Moved(Ob.Of(G.Group.pass(), vs, u), 0), Ob.Of(G.Group.pass(), vs, u), Ob.Of(G.Group.turn(), vs, u), still(Ob.Of(G.Group.pass(), vs, u), Lps.fair(vs, u)), Lps.turn(vs, u, h)))

def turn.every(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +f: Cs.Fits(two), +v: S.View.of(cs, 0n, two, u), +run: {Me.Code.run(G.Group.turn(), 0, 0, 0, vs, u) == Some{s} : Mst()}, p: P.Puts(Ob.Of(G.Group.turn(), vs, u), two, b, k)) -> Fz.Every(Ob.Of(G.Group.turn(), vs, u), two, b, k):
  P.every(Ob.Of(G.Group.turn(), vs, u), two, b, k, Mz.Sizes(u), view.size(two, cs, u, v), (%size.as(two) : {U32.to_nat(Gr.U(_)) == _ : Nat}; Pc.to.u(Sl.Slice.size(two), size.fits(two, f))), Th.code(G.Group.turn(), 0, 0, 0, vs, u, Mz.Sizes(u), s, run, {==}), p)

# LEMMA: a pass that is a turn
def turn.near(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, +f: Cs.Fits(two), +hk: Yes(Nat.is_lt(k, 7n)), +fe: K.P2(La.Fits(vs), Ln.Enough(vs)), +o: Nw.Own(b, two, k, vs), +g: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Mu()}, +c: Calm(vs), t: Turning(two, vs, cs)) -> Nw.Near(Re.Loop(), two, b, k, vs, cs):
  match t:
    case Tuple{+u, Tuple{+s, Tuple{+t, Tuple{+fp, Tuple{+alt, Tuple{Tuple{+v, +run}, Tuple{Tuple{+ff, +fa}, Tuple{Tuple{+hf, +ha}, +p}}}}}}}}:
      %Equal.sym(T.Touches(), Ob.Of(Re.Loop(), vs, cs), Ob.Of(G.Group.turn(), vs, u), turn.view(two, vs, cs, u, s, f, base(b, two, k, vs, o), calm.stage(vs, c), v, run)) : Fz.Every(_, two, b, k)
      turn.every(b, two, k, vs, cs, u, s, f, v, run, Hd.touched(b, two, fp, alt, k, vs, u, s, t, run, ((f, (two.fits(two, f), (hk, (ff, fa)))), (begins(b, two, k, fp, alt, vs, hf, ha, o, c), (fe, (view.read(two, cs, u, g, v), p))))))

def begun.run(+two: Nat, +vs: Vs(), +cs: Mm.Buffers, +s: Me.St, +r: Ls.Room(vs), +h: St.Has(vs, G.Stage(), 0), +run: {Me.Code.run(G.Group.turn(), 0, 0, 0, vs, cs) == Some{s} : Mst()}) -> Wb.Begun(N2(two), Wb.St.vs(s)):
  Wb.good(Wb.After(G.Group.turn(), Wb.Away()), N2(two), Wb.St.vs(s), Wb.turn.good(), Wb.after(G.Group.turn(), Wb.Away(), 0, 0, vs, cs, s, run, away(0, vs, r, h, {==})))

def turn.ran(+vs: Vs(), +cs: Mm.Buffers, +s: Me.St, +h0: St.Has(vs, G.Base(), 0), +h: St.Has(vs, G.Stage(), 0), +run: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{s} : Mst()}) -> {Me.Code.run(G.Group.turn(), 0, 0, 0, vs, cs) == Some{s} : Mst()}:
  ran(G.Group.turn(), vs, cs, s, h0, Bp.turn(vs, cs, h), run)

def turn(+b: Bool, +two: Nat, +k: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +es: Mm.Buffers, +f: Cs.Fits(two), +hk: Yes(Nat.is_lt(k, 7n)), +fe: K.P2(La.Fits(vs), Ln.Enough(vs)), +r: Ls.Room(vs), +o: Nw.Own(b, two, k, vs), +g: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Mu()}, +c: Calm(vs), t: Turning(two, vs, cs), +run: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, es}} : Mst()}) -> Walked(b, two, k, vs, cs, ws):
  (turn.near(b, two, k, vs, cs, f, hk, fe, o, g, c, t), begun.run(two, vs, cs, Me.St{ws, es}, r, calm.stage(vs, c), turn.ran(vs, cs, Me.St{ws, es}, base(b, two, k, vs, o), calm.stage(vs, c), run)))
