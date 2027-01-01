# The phase of the last entry, over a turn that leaves the entries
# ================================================================
#
# Phase.code of ./lanes_lane.bend says that the lane knows the word of its last entry when all entries are offered (Ent is Fc), and 0 else. LEMMA phase: this stays over a turn that leaves the links and these variables. As at most 8 entries are
# offered, the word is a link when it counts; else nothing is asked of the number of the entries.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_known_on.bend as Ko
import ./lanes_run_sizes.bend as Ra
import ./lanes_turn_keeps.bend as Tk
import ./lanes_stays.bend as Ls
import ./lanes_inside_links.bend as Il

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def All() -> Sh.Exp:
  Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc())))

def Word.exp() -> Sh.Exp:
  Sh.Exp.at{0, Il.Phase.exp()}

def Exp() -> Sh.Exp:
  Ma.Or0(All(), Word.exp())

def Eval(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Mu():
  Me.Exp.eval(e, n, vs, bs)

# not all are offered
# -------------------

def none.of(b: Bool) -> {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(b), Me.Bit(False{})) == Some{0} : Mu()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def none(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32, +f: U32, +he: S.Vars.has(vs, G.Ent(), e), +hf: S.Vars.has(vs, G.Fc(), f), +ne: {U32.is_eq(e, f) == False{} : Bool}) -> {Eval(All(), n, vs, bs) == Some{0} : Mu()}:
  Ko.two(Sh.Bin.and{}, Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), n, vs, bs, Me.Bit(U32.is_ne(e, 0)), Me.Bit(U32.is_eq(e, f)), 0, Ko.two(Sh.Bin.ne{}, G.V(G.Ent()), G.K(0), n, vs, bs, e, 0, Me.Bit(U32.is_ne(e, 0)), he, {==}, {==}), Ko.two(Sh.Bin.eq{}, G.V(G.Ent()), G.V(G.Fc()), n, vs, bs, e, f, Me.Bit(U32.is_eq(e, f)), he, hf, {==}),
    (%Equal.sym(Bool, U32.is_eq(e, f), False{}, ne) : {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(U32.is_ne(e, 0)), Me.Bit(_)) == Some{0} : Mu()}; none.of(U32.is_ne(e, 0))))

# then the phase is 0, whatever the word is
def zero(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, +a: {Eval(All(), n, vs, bs) == Some{0} : Mu()}, +b: {Eval(Word.exp(), n, vs, bs) == Some{x} : Mu()}) -> {Eval(Exp(), n, vs, bs) == Some{0} : Mu()}:
  %Equal.sym(Mu(), Eval(All(), n, vs, bs), Some{0}, a) : {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Eval(Word.exp(), n, vs, bs), +d => Some{Me.Pick(c, d, 0)})) == Some{0} : Mu()}
  %Equal.sym(Mu(), Eval(Word.exp(), n, vs, bs), Some{x}, b) : {Maybe.bind(&2, U32, U32, _, +d => Some{Me.Pick(0, d, 0)}) == Some{0} : Mu()}
  {==}

# From the code
# -------------

def St.vs(s: Me.St) -> Vs():
  match s:
    case Me.St{vs, _}:
      vs

def has.set(+vs: Vs(), +i: U32, +x: U32, +bs: Mm.Buffers, +r: Le.Room(vs), +o: Le.Yes(Le.Ok(i)), +q: {Some{Me.St{Me.With(U32, vs, i, 0, x), bs}} == Some{Me.St{vs, bs}} : Mst()}) -> S.Vars.has(vs, i, x):
  %Equal.cong(Me.St, Vs(), s => St.vs(s), Me.St{Me.With(U32, vs, i, 0, x), bs}, Me.St{vs, bs}, K.some.inj(Me.St, Me.St{Me.With(U32, vs, i, 0, x), bs}, Me.St{vs, bs}, q)) : S.Vars.has(_, i, x)
  Le.with.same(vs, i, 0, x, Le.there(vs, i, r, o))

# what the lane knew: the word is there, and the value of the phase
def Knew(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Hp.Ex(U32, q => Hp.Ex(U32, w => Gc.And(Gc.And({Eval(Exp(), n, vs, bs) == Some{x} : Mu()}, S.Vars.has(vs, G.Phase(), x)), Gc.And({Eval(Il.Phase.exp(), n, vs, bs) == Some{q} : Mu()}, {Me.Read(bs, 0, q) == Some{w} : Mu()})))))

def knew(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +r: Le.Room(vs), k: L.Stays(L.Phase.code(), n, Me.St{vs, bs})) -> Knew(n, vs, bs):
  X.given(U32, Me.St, Knew(n, vs, bs), Eval(Exp(), n, vs, bs), x => Some{Me.St{Me.With(U32, vs, G.Phase(), 0, x), bs}}, Me.St{vs, bs}, k, +x => +p => +q =>
    X.given(U32, U32, Knew(n, vs, bs), Eval(All(), n, vs, bs), c => Maybe.bind(&2, U32, U32, Eval(Word.exp(), n, vs, bs), +d => Some{Me.Pick(c, d, 0)}), x, p, c => _ => p2 =>
      X.given(U32, U32, Knew(n, vs, bs), Eval(Word.exp(), n, vs, bs), d => Some{Me.Pick(c, d, 0)}, x, p2, +d => p3 => _ =>
        X.given(U32, U32, Knew(n, vs, bs), Eval(Il.Phase.exp(), n, vs, bs), j => Me.Read(bs, 0, j), d, p3, +j => +p4 => +p5 => (x, (j, (d, ((p, has.set(vs, G.Phase(), x, bs, r, {==}, q)), (p4, p5)))))))))

def still(+n: U32, +ws: Vs(), +cs: Mm.Buffers, +x: U32, he: {Eval(Exp(), n, ws, cs) == Some{x} : Mu()}, hp: S.Vars.has(ws, G.Phase(), x)) -> L.Stays(L.Phase.code(), n, Me.St{ws, cs}):
  Ag.still.set(G.Phase(), Exp(), Ma.End(), n, ws, cs, x, he, hp, {==})

# Where the word is
# -----------------

def Place(+st: U32, +rel: U32, +e: U32) -> U32:
  U32.add(st, U32.add(rel, U32.add(63, O.Left(e, 1n))))

def place(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +st: U32, +rel: U32, +e: U32, +hb: S.Vars.has(vs, G.Base(), st), +hr: S.Vars.has(vs, G.Rel(), rel), +he: S.Vars.has(vs, G.Ent(), e)) -> {Eval(Il.Phase.exp(), n, vs, bs) == Some{Place(st, rel, e)} : Mu()}:
  +i = {O.Left(e, 1n) : U32}
  Ko.two(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.Last(1)), n, vs, bs, st, U32.add(rel, U32.add(63, i)), Place(st, rel, e), hb,
    Ko.two(Sh.Bin.add{}, G.V(G.Rel()), G.Last(1), n, vs, bs, rel, U32.add(63, i), U32.add(rel, U32.add(63, i)), hr, Ko.two(Sh.Bin.add{}, G.K(63), Ma.Shl(G.V(G.Ent()), 1), n, vs, bs, 63, i, U32.add(63, i), {==}, Ko.two(Sh.Bin.shl{}, G.V(G.Ent()), G.K(1), n, vs, bs, e, 1, i, he, {==}, {==}), {==}), {==}), {==})

def in.read.of(+bs: Mm.Buffers, +q: U32, +w: U32, +h: {Me.Read(bs, 0, q) == Some{w} : Mu()}, d: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(bs, 0) == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, q) == True{} : Bool})>) -> W.In(bs, 0, q):
  match d:
    case Tuple{+d, Tuple{+e, _}}:
      +s = {Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), a => W.Size.of(a), Mm.Buffers.at(bs, 0), Some{d}, e) : {W.Size(bs, 0) == Some{Mm.Buffer.size(d)} : Mu()}}
      (Mm.Buffer.size(d), (s, Sc.read.in(Mm.Buffers.at(bs, 0), q, Mm.Buffer.size(d), w, h, s)))

def in.read(+bs: Mm.Buffers, +q: U32, +w: U32, +h: {Me.Read(bs, 0, q) == Some{w} : Mu()}) -> W.In(bs, 0, q):
  in.read.of(bs, q, w, h, Sc.read.has(Mm.Buffers.at(bs, 0), q, w, h))

# the word is there after the pass too
def word(+l: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +q: U32, +w: U32, +h: {Me.Read(bs, 0, q) == Some{w} : Mu()}, +e: {L.Does(G.Group.pass(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Mst()}, +hq: {Eval(Il.Phase.exp(), Gr.U(l), ws, cs) == Some{q} : Mu()}) -> {Eval(Word.exp(), Gr.U(l), ws, cs) == Some{Pw.Val(Me.Read(cs, 0, q))} : Mu()}:
  %Equal.sym(Mu(), Eval(Il.Phase.exp(), Gr.U(l), ws, cs), Some{q}, hq) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(cs, 0, j)) == Some{Pw.Val(Me.Read(cs, 0, q))} : Mu()}
  Pw.read.some(cs, 0, q, W.in.move(bs, cs, 0, q, Equal.sym(Mu(), W.Size(bs, 0), W.Size(cs, 0), Tk.size.turn(G.Group.pass(), Gr.U(l), vs, bs, ws, cs, 0, e)), in.read(bs, q, w, h)))

# The two cases
# -------------

# what the turn sets
def Clean(+js: Vs()) -> Data:
  Gc.And(Le.Yes(Ls.Clear(G.Group.slice(L.Phase.code()), js)), Gc.And(Gc.And({Bt.Numbers.has(js, G.Ent()) == False{} : Bool}, {Bt.Numbers.has(js, G.Fc()) == False{} : Bool}), Gc.And({Bt.Numbers.has(js, G.Phase()) == False{} : Bool}, Gc.And({Bt.Numbers.has(js, G.Base()) == False{} : Bool}, {Bt.Numbers.has(js, G.Rel()) == False{} : Bool}))))

def passed(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, t: Ko.Passed(l, two, vs, bs, ws, cs, v, w)) -> Gc.And(J.Runs(G.Group.pass(), vs, v, ws, w), {L.Does(G.Group.pass(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Mst()}):
  (_, a) = t
  a

def off(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +e: U32, +f: U32, +r: Le.Room(vs), +j: J.Sets(vs, ws, js), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +he: S.Vars.has(vs, G.Ent(), e), +hf: S.Vars.has(vs, G.Fc(), f), +ne: {U32.is_eq(e, f) == False{} : Bool}, +t: Ko.Passed(l, two, vs, bs, ws, cs, v, w), c: Clean(js), k: Knew(Gr.U(l), vs, bs)) ->
  L.Stays(L.Phase.code(), Gr.U(l), Me.St{ws, cs}):
  match c k:
    case Tuple{_, Tuple{Tuple{+ce, +cf}, Tuple{+cp, Tuple{+cb, +cr}}}} Tuple{+x, Tuple{+q, Tuple{+z, Tuple{Tuple{+k1, +k2}, Tuple{+k3, +k4}}}}}:
      +n = {Gr.U(l) : U32}
      +hb = {Ko.based(l, two, vs, bs, ws, cs, v, w, t) : S.Vars.has(vs, G.Base(), Ko.Start(l, two))}
      +p = {Place(Ko.Start(l, two), Ko.Rel(two), e) : U32}
      +eq = {K.some.inj(U32, q, p, Equal.trans(Mu(), Some{q}, Eval(Il.Phase.exp(), n, vs, bs), Some{p}, Equal.sym(Mu(), Eval(Il.Phase.exp(), n, vs, bs), Some{q}, k3), place(n, vs, bs, Ko.Start(l, two), Ko.Rel(two), e, hb, hr, he))) : {q == p : U32}}
      +rd = {(%eq : {Me.Read(bs, 0, _) == Some{z} : Mu()}; k4) : {Me.Read(bs, 0, p) == Some{z} : Mu()}}
      +he2 = {T.sets.stay(vs, ws, js, G.Ent(), e, r, ce, j, he) : S.Vars.has(ws, G.Ent(), e)}
      +pw = {place(n, ws, cs, Ko.Start(l, two), Ko.Rel(two), e, T.sets.stay(vs, ws, js, G.Base(), Ko.Start(l, two), r, cb, j, hb), T.sets.stay(vs, ws, js, G.Rel(), Ko.Rel(two), r, cr, j, hr), he2) : {Eval(Il.Phase.exp(), n, ws, cs) == Some{p} : Mu()}}
      +x0 = {K.some.inj(U32, x, 0, Equal.trans(Mu(), Some{x}, Eval(Exp(), n, vs, bs), Some{0}, Equal.sym(Mu(), Eval(Exp(), n, vs, bs), Some{x}, k1), zero(n, vs, bs, z, none(n, vs, bs, e, f, he, hf, ne), (%Equal.sym(Mu(), Eval(Il.Phase.exp(), n, vs, bs), Some{q}, k3) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, 0, j)) == Some{z} : Mu()}; k4)))) : {x == 0 : U32}}
      still(n, ws, cs, 0, zero(n, ws, cs, Pw.Val(Me.Read(cs, 0, p)), none(n, ws, cs, e, f, he2, T.sets.stay(vs, ws, js, G.Fc(), f, r, cf, j, hf), ne), word(l, vs, bs, ws, cs, p, z, rd, K.p2.snd(J.Runs(G.Group.pass(), vs, v, ws, w), {L.Does(G.Group.pass(), n, Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Mst()}, passed(l, two, vs, bs, ws, cs, v, w, t)), pw)),
        T.sets.stay(vs, ws, js, G.Phase(), 0, r, cp, j, (%x0 : S.Vars.has(vs, G.Phase(), _); k2)))

def on(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +e: U32, +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +he: S.Vars.has(vs, G.Ent(), e), +le: Gc.Le(U32.to_nat(e), 8n), +t: Il.Turn(l, two, vs, bs, ws, cs, v, w), c: Clean(js), k: L.Stays(L.Phase.code(), Gr.U(l), Me.St{vs, bs})) ->
  L.Stays(L.Phase.code(), Gr.U(l), Me.St{ws, cs}):
  match c:
    case Tuple{+cl, _}:
      Il.phase(l, two, vs, bs, ws, cs, v, w, js, U32.to_nat(e), K.le.trans(U32.to_nat(e), 8n, 24n, le, {==}), r, r2, j, cl, hr, (%Equal.sym(U32, Gr.U(U32.to_nat(e)), e, Ra.as.nat(e)) : S.Vars.has(vs, G.Ent(), _); he), t, k)

def cases(b: Bool, +l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +e: U32, +f: U32, +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +he: S.Vars.has(vs, G.Ent(), e), +hf: S.Vars.has(vs, G.Fc(), f), +le: Gc.Le(U32.to_nat(f), 8n), +eq: {U32.is_eq(e, f) == b : Bool}, +t: Il.Turn(l, two, vs, bs, ws, cs, v, w), +c: Clean(js), +k: L.Stays(L.Phase.code(), Gr.U(l), Me.St{vs, bs})) ->
  L.Stays(L.Phase.code(), Gr.U(l), Me.St{ws, cs}):
  match b:
    case True{}:
      on(l, two, vs, bs, ws, cs, v, w, js, e, r, r2, j, hr, he, (%Equal.sym(U32, e, f, Q.eq.of(e, f, eq)) : Gc.Le(U32.to_nat(_), 8n); le), t, c, k)
    case False{}:
      off(l, two, vs, bs, ws, cs, v, w, js, e, f, r, j, hr, he, hf, eq, K.p2.fst(Ko.Passed(l, two, vs, bs, ws, cs, v, w), Il.Links(two, v, w), t), c, knew(Gr.U(l), vs, bs, r, k))

# LEMMA. At most 8 entries are offered
def phase(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +le: Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n), +t: Il.Turn(l, two, vs, bs, ws, cs, v, w), +c: Clean(js), +k: L.Stays(L.Phase.code(), Gr.U(l), Me.St{vs, bs})) -> L.Stays(L.Phase.code(), Gr.U(l), Me.St{ws, cs}):
  cases(U32.is_eq(T.D(vs, G.Ent()), T.D(vs, G.Fc())), l, two, vs, bs, ws, cs, v, w, js, T.D(vs, G.Ent()), T.D(vs, G.Fc()), r, r2, j, hr, T.held(vs, G.Ent(), r, {==}), T.held(vs, G.Fc(), r, {==}), le, {==}, t, c, k)
