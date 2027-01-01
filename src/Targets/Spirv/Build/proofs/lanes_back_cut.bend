# The results of a lane that has turns again
# ==========================================
#
# La.Left.code of ./lanes_lane.bend is La.Left.save, and then the word of the results is cut: no bit of the last entry or behind it. LEMMA cuts: from the end of the save (Saves of ./lanes_back_save.bend) to the end of the whole. Only the word of the results
# is another one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ./lanes_steps.bend as T
import ../../Machine/proofs/cells.bend as Ce
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_gives_ran.bend as Ra
import ./lanes_gives_two.bend as Gt
import ./lanes_jumps.bend as J
import ./lanes_joins_keeps.bend as Jk
import ./lanes_kept_back.bend as Kb
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_ready_save.bend as Sv
import ./lanes_ready_moved.bend as Mv
import ./lanes_ready_sim.bend as Rs
import ./lanes_rest.bend as Re
import ./lanes_rests_first.bend as F
import ./lanes_ready_slice.bend as Ws
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saves_on.bend as So
import ./lanes_settle_writes.bend as Sz
import ./lanes_save_plain.bend as Sp
import ./lanes_waits_save.bend as Wa
import ./lanes_shows_pair.bend as Pa
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ../../Machine/proofs/top_text.bend as To
import ./lanes_back_save.bend as Sb
import ../../Machine/proofs/floats/numbers.bend as Fn

def Lk(+two: Nat) -> U32:
  U32.add(Ko.Rel(two), G.At.ready())

def L103(+two: Nat, +l: Nat) -> U32:
  U32.add(Ko.Start(l, two), Lk(two))

def Value() -> Sh.Exp:
  Ma.And(G.V(G.Ready()), La.Left.bits())

def Cut() -> Sh.Code:
  G.Hold(G.K(G.At.ready()), Value(), Ma.End())

# the word
def Word103(+zs: Sb.Xs(), +i: Nat) -> U32:
  U32.and(T.D(zs, G.Ready()), To.Mask(i))

def With(+two: Nat, +x: U32, +v: Sb.Bs()) -> Sb.Bs():
  St.Do(v, 0, Lk(two), x)

def At103(+two: Nat, +v: Sb.Bs()) -> Data:
  W.In(v, 0, Lk(two))

# The word of the cut
# -------------------

def Shifts(+e: U32) -> Sb.Mu():
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Some{U32.and(U32.sub(e, 1), 31)}, b => Me.Bin.eval(Sh.Bin.shl{}, 1, b)), +a => Maybe.bind(&2, U32, U32, Some{1}, b => Me.Bin.eval(Sh.Bin.sub{}, a, b)))

def shifts(i: Nat, h: Gc.Le(1n+i, 8n)) -> {Shifts(Gr.U(1n+i)) == Some{To.Mask(i)} : Sb.Mu()}:
  match i:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+p):
      K.ff({Shifts(Gr.U(9n+p)) == Some{To.Mask(8n+p)} : Sb.Mu()}, h)

def value(+zs: Sb.Xs(), +n: U32, +bs: Sb.Bs(), +i: Nat, +hi: Gc.Le(1n+i, 8n), +e: S.Vars.has(zs, G.Ent(), Gr.U(1n+i)), +r: S.Vars.has(zs, G.Ready(), T.D(zs, G.Ready()))) -> {Me.Exp.eval(Value(), n, zs, bs) == Some{Word103(zs, i)} : Sb.Mu()}:
  %Equal.sym(Sb.Mu(), Me.At(U32, zs, G.Ready(), 0), Some{T.D(zs, G.Ready())}, r) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(La.Left.bits(), n, zs, bs), b => Me.Bin.eval(Sh.Bin.and{}, a, b))) == Some{Word103(zs, i)} : Sb.Mu()}
  %Equal.sym(Sb.Mu(), Me.At(U32, zs, G.Ent(), 0), Some{Gr.U(1n+i)}, e) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Some{1}, b => Me.Bin.eval(Sh.Bin.sub{}, a, b))), +a => Maybe.bind(&2, U32, U32, Some{31}, b => Me.Bin.eval(Sh.Bin.and{}, a, b))), b => Me.Bin.eval(Sh.Bin.shl{}, 1, b)), +a => Maybe.bind(&2, U32, U32, Some{1}, b => Me.Bin.eval(Sh.Bin.sub{}, a, b))), b => Me.Bin.eval(Sh.Bin.and{}, T.D(zs, G.Ready()), b)) == Some{Word103(zs, i)} : Sb.Mu()}
  %Equal.sym(Sb.Mu(), Shifts(Gr.U(1n+i)), Some{To.Mask(i)}, shifts(i, hi)) : {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.and{}, T.D(zs, G.Ready()), b)) == Some{Word103(zs, i)} : Sb.Mu()}
  {==}

# It runs
# -------

def write(+two: Nat, +x: U32, +v: Sb.Bs(), +i: At103(two, v)) -> {Me.Write(v, 0, Lk(two), x) == Some{With(two, x, v)} : Maybe<&2, Sb.Bs()>}:
  St.do.is(v, 0, Lk(two), x, i)

def runs(+two: Nat, +zs: Sb.Xs(), +v: Sb.Bs(), +x: U32, +hr: S.Vars.has(zs, G.Rel(), Ko.Rel(two)), +e: {Me.Exp.eval(Value(), 0, zs, v) == Some{x} : Sb.Mu()}, +i: At103(two, v)) -> J.Runs(Cut(), zs, v, zs, With(two, x, v)):
  %Equal.sym(Sb.Mu(), Me.At(U32, zs, G.Rel(), 0), Some{Ko.Rel(two)}, hr) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Some{G.At.ready()}, d => Me.Bin.eval(Sh.Bin.add{}, c, d))), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(Value(), 0, zs, v), x => Maybe.bind(&2, Sb.Bs(), Me.St, Me.Write(v, 0, j, x), cs => Me.Code.run(Ma.End(), 0, 0, 0, zs, cs)))) == Some{Me.St{zs, With(two, x, v)}} : Sb.Ms()}
  %Equal.sym(Sb.Mu(), Me.Exp.eval(Value(), 0, zs, v), Some{x}, e) : {Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Sb.Bs(), Me.St, Me.Write(v, 0, Lk(two), x), cs => Me.Code.run(Ma.End(), 0, 0, 0, zs, cs))) == Some{Me.St{zs, With(two, x, v)}} : Sb.Ms()}
  %Equal.sym(Maybe<&2, Sb.Bs()>, Me.Write(v, 0, Lk(two), x), Some{With(two, x, v)}, write(two, x, v, i)) : {Maybe.bind(&2, Sb.Bs(), Me.St, _, cs => Me.Code.run(Ma.End(), 0, 0, 0, zs, cs)) == Some{Me.St{zs, With(two, x, v)}} : Sb.Ms()}
  {==}

# the same write, on the memory
def real(+two: Nat, +l: Nat, +n: U32, +zs: Sb.Xs(), +w1: Sb.Bs(), +w: Sb.Bs(), +x: U32, +hb: Sc.Based(zs, Ko.Start(l, two)), +hr: S.Vars.has(zs, G.Rel(), Ko.Rel(two)), +e: {Me.Exp.eval(Value(), n, zs, w1) == Some{x} : Sb.Mu()}, h: {La.Does(Cut(), n, Me.St{zs, w1}) == Some{Me.St{zs, w}} : Sb.Ms()}) -> {Me.Write(w1, 0, L103(two, l), x) == Some{w} : Maybe<&2, Sb.Bs()>}:
  +r = {(%hr : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, Me.At(U32, zs, G.Base(), 0), +c => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +c2 => Maybe.bind(&2, U32, U32, Some{G.At.ready()}, d => Me.Bin.eval(Sh.Bin.add{}, c2, d))), d => Me.Bin.eval(Sh.Bin.add{}, c, d))), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(Value(), n, zs, w1), x => Maybe.bind(&2, Sb.Bs(), Me.St, Me.Write(w1, 0, j, x), cs => Me.Code.run(Ma.End(), n, 0, 0, zs, cs)))) == Some{Me.St{zs, w}} : Sb.Ms()}; h) :
    {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, Me.At(U32, zs, G.Base(), 0), +c => Some{U32.add(c, Lk(two))}), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(Value(), n, zs, w1), x => Maybe.bind(&2, Sb.Bs(), Me.St, Me.Write(w1, 0, j, x), cs => Some{Me.St{zs, cs}}))) == Some{Me.St{zs, w}} : Sb.Ms()}}
  +q = {(%hb : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, +c => Some{U32.add(c, Lk(two))}), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(Value(), n, zs, w1), x => Maybe.bind(&2, Sb.Bs(), Me.St, Me.Write(w1, 0, j, x), cs => Some{Me.St{zs, cs}}))) == Some{Me.St{zs, w}} : Sb.Ms()}; r) :
    {Maybe.bind(&2, U32, Me.St, Me.Exp.eval(Value(), n, zs, w1), x => Maybe.bind(&2, Sb.Bs(), Me.St, Me.Write(w1, 0, L103(two, l), x), cs => Some{Me.St{zs, cs}})) == Some{Me.St{zs, w}} : Sb.Ms()}}
  Sb.wrote.of(Me.Write(w1, 0, L103(two, l), x), zs, w, (%e : {Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Sb.Bs(), Me.St, Me.Write(w1, 0, L103(two, l), x), cs => Some{Me.St{zs, cs}})) == Some{Me.St{zs, w}} : Sb.Ms()}; q))

# The words
# ---------

def same.if(z: Bool, +two: Nat, +x: U32, +v: Sb.Bs(), +i: U32, +h: At103(two, v), +e: {U32.is_eq(Lk(two), i) == z : Bool}) -> {Me.Read(With(two, x, v), 0, i) == Bool.pick(Sb.Mu(), z, Some{x}, Me.Read(v, 0, i)) : Sb.Mu()}:
  %e : {Me.Read(With(two, x, v), 0, i) == Bool.pick(Sb.Mu(), _, Some{x}, Me.Read(v, 0, i)) : Sb.Mu()}
  St.get.do(v, 0, Lk(two), x, 0, i, h)

def word(z: Bool, +two: Nat, +x: U32, +v: Sb.Bs(), +o: Sb.Bs(), +p: Nat, +f: Fn.Fits(Ko.Size(two)), +i: At103(two, o), +hp: Gc.Le(p, Ko.Size(two)), +e: {Ws.Is.loose(Sl.Slice.links(two), p) == z : Bool}, h: Ws.One.sim(Sl.Slice.links(two), v, o, p)) -> Ws.One.sim(Sl.Slice.links(two), v, With(two, x, o), p):
  match z h:
    case True{} _:
      Inl{e}
    case False{} Inl{+a}:
      Inl{a}
    case False{} Inr{+a}:
      Inr{Equal.trans(Sb.Mu(), Me.Read(With(two, x, o), 0, Gr.U(p)), Me.Read(o, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), same.if(False{}, two, x, o, Gr.U(p), i,
        (%Gr.nat(So.Lk(two), 103n) : {U32.is_eq(_, Gr.U(p)) == False{} : Bool}; Rs.away(U32.is_eq(Gr.U(Nat.add(So.Lk(two), 103n)), Gr.U(p)), two, p, f, hp, e, {==}))), a)}

def words(n: Nat, +two: Nat, +x: U32, +v: Sb.Bs(), +o: Sb.Bs(), +f: Fn.Fits(Ko.Size(two)), +i: At103(two, o), +hn: Gc.Le(n, Ko.Size(two)), h: Ws.Words(n, Sl.Slice.links(two), v, o)) -> Ws.Words(n, Sl.Slice.links(two), v, With(two, x, o)):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, rest}:
      +h0 = {K.le.trans(p, 1n+p, Ko.Size(two), K.le.succ(p, p, K.le.refl(p)), hn) : Gc.Le(p, Ko.Size(two))}
      (word(Ws.Is.loose(Sl.Slice.links(two), p), two, x, v, o, p, f, i, h0, {==}, a), words(p, two, x, v, o, f, i, h0, rest))

def shared(+two: Nat, +x: U32, +v: Sb.Bs(), +i: At103(two, v)) -> Sc.Shared.same(With(two, x, v), v):
  +w = write(two, x, v, i)
  (Sc.buffer.keep(v, 0, Lk(two), x, With(two, x, v), 1, {==}, w), (Sc.buffer.keep(v, 0, Lk(two), x, With(two, x, v), 2, {==}, w), Sc.buffer.keep(v, 0, Lk(two), x, With(two, x, v), 3, {==}, w)))

def sim(+two: Nat, +x: U32, +v: Sb.Bs(), +o: Sb.Bs(), +f: Fn.Fits(Ko.Size(two)), +i: At103(two, o), h: Ws.Sim(two, v, o)) -> Ws.Sim(two, v, With(two, x, o)):
  match h:
    case Tuple{+w, +s}:
      (words(Ko.Size(two), two, x, v, o, f, i, K.le.refl(Ko.Size(two)), w), Sv.shared.then(With(two, x, o), o, v, shared(two, x, o, i), s))

def keep.then(+zn: Zo.Zones(), +u: Sb.Bs(), +w1: Sb.Bs(), +w: Sb.Bs(), h: Sa.Keeps(zn, u, w1), f: Sa.From(zn, w1, w)) -> Sa.Keeps(zn, u, w):
  match h:
    case Tuple{+z, Tuple{+y, Tuple{a, Tuple{b, c}}}}:
      (z, (y, (a, (b, Pl.from.then(zn, y, w1, w, c, f)))))

def places(+l: Nat, +two: Nat, +zn: Zo.Zones(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), lo: Jk.Low(l, two, zn)) -> {Tt.Writes(zn, 0, L103(two, l)) == True{} : Bool}:
  match lo:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}:
      Jk.link(l, two, zn, G.At.ready(), 103n, {==}, {==}, hl, ro, a)

# one word of the results, in the zones of the lane
def put(+g: N.Prog, +k: Nat, +cl: S.Cells, +x: U32, +w1: Sb.Bs(), +w: Sb.Bs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +e: {Me.Write(w1, 0, L103(N.Prog.two(g), 1n+k), x) == Some{w} : Maybe<&2, Sb.Bs()>}) -> Sa.From(Re.Zones(g, 1n+k, cl, Nil{}, Nil{}, Nil{}), w1, w):
  Pl.from.put(Re.Zones(g, 1n+k, cl, Nil{}, Nil{}, Nil{}), w1, 0, L103(N.Prog.two(g), 1n+k), x, w, e, places(1n+k, N.Prog.two(g), Re.Zones(g, 1n+k, cl, Nil{}, Nil{}, Nil{}), hl, ro, Jk.step(g, 1n+k, cl, Nil{}, Nil{}, Nil{})))

# The end
# -------

def Cuts(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Sb.Xs(), +i: Nat, +u: Sb.Bs(), +c1: Sb.Bs()) -> Data:
  Hp.Ex(Sb.Bs(), w => Gc.And({La.Does(La.Left.code(), Gr.U(1n+k), Me.St{zs, c1}) == Some{Me.St{zs, w}} : Sb.Ms()}, Gc.And(Mv.Moved(N.Prog.two(g), 1n+k, Word103(zs, i), u, w), F.Keep(g, k, cl, u, w))))

def end(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Sb.Xs(), +i: Nat, +u: Sb.Bs(), +c1: Sb.Bs(), +w1: Sb.Bs(), +v: Sb.Bs(), +o: Sb.Bs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +f: Fn.Fits(Ko.Size(N.Prog.two(g))), +hi: Gc.Le(1n+i, 8n), +hb: Sc.Based(zs, Ko.Start(1n+k, N.Prog.two(g))), +hr: S.Vars.has(zs, G.Rel(), Ko.Rel(N.Prog.two(g))), +hj: S.Vars.has(zs, G.Ent(), Gr.U(1n+i)), +hd: S.Vars.has(zs, G.Ready(), T.D(zs, G.Ready())), +at: At103(N.Prog.two(g), o), +vu: S.View.of(u, 1n+k, N.Prog.two(g), v), +sm: Ws.Sim(N.Prog.two(g), v, o),
  +e1: {La.Does(La.Left.save(), Gr.U(1n+k), Me.St{zs, c1}) == Some{Me.St{zs, w1}} : Sb.Ms()}, +kp: F.Keep(g, k, cl, u, w1), h: V.Ended(Cut(), Gr.U(1n+k), zs, w1, zs, With(N.Prog.two(g), Word103(zs, i), o), Ko.Start(1n+k, N.Prog.two(g)), Ko.Size(N.Prog.two(g)))) -> Cuts(g, k, cl, zs, i, u, c1):
  match h:
    case Tuple{+w, Tuple{+e2, +se}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +x = Word103(zs, i)
      (w, (Pa.does.seq(La.Left.save(), Cut(), Gr.U(l), zs, c1, zs, w1, zs, w, e1, e2), ((v, (With(two, x, o), ((vu, Sb.seen(two, l, zs, With(two, x, o), w, se)), (sim(two, x, v, o, f, at, sm), W.there(o, 0, Lk(two), x, With(two, x, o), write(two, x, o, at)))))),
        keep.then(Re.Zones(g, l, cl, Nil{}, Nil{}, Nil{}), u, w1, w, kp, put(g, k, cl, x, w1, w, hl, ro, real(two, l, Gr.U(l), zs, w1, w, x, hb, hr, value(zs, Gr.U(l), w1, i, hi, hj, hd), e2))))))

def sees(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Sb.Xs(), +i: Nat, +u: Sb.Bs(), +c1: Sb.Bs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +hi: Gc.Le(1n+i, 8n), +hj: S.Vars.has(zs, G.Ent(), Gr.U(1n+i)), +r: Le.Room(zs), +hr: S.Vars.has(zs, G.Rel(), Ko.Rel(N.Prog.two(g))), +hb: Sc.Based(zs, Ko.Start(1n+k, N.Prog.two(g))), h: Sb.Saves(g, k, cl, zs, u, c1)) -> Cuts(g, k, cl, zs, i, u, c1):
  match h:
    case Tuple{+w1, Tuple{+e1, Tuple{Tuple{+v, Tuple{+o, Tuple{Tuple{+vu, +vo}, Tuple{+sm, _}}}}, +kp}}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +f = Wa.fit(two, ro)
      +x = Word103(zs, i)
      +sz = {Sv.sized(two, l, w1, o, f, vo) : So.Sized(two, o)}
      +at = {So.link.at(two, o, 103n, sz, {==}) : At103(two, o)}
      +hd = {T.held(zs, G.Ready(), r, {==}) : S.Vars.has(zs, G.Ready(), T.D(zs, G.Ready()))}
      end(g, k, cl, zs, i, u, c1, w1, v, o, hl, ro, So.fits(two, o, sz), hi, hb, hr, hj, hd, at, vu, sm, e1, kp,
        V.does(Cut(), Gr.U(l), zs, o, w1, zs, With(two, x, o), Ko.Start(l, two), Ko.Size(two), {==}, Sv.sees(two, l, zs, w1, o, f, hb, vo), runs(two, zs, o, x, hr, value(zs, 0, o, i, hi, hj, hd), at)))

# LEMMA
def cuts(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Sb.Xs(), +i: Nat, +u: Sb.Bs(), +c1: Sb.Bs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +hi: Gc.Le(1n+i, 8n), +hj: S.Vars.has(zs, G.Ent(), Gr.U(1n+i)), rs: Sv.Rests(N.Prog.two(g), 1n+k, zs), h: Sb.Saves(g, k, cl, zs, u, c1)) -> Cuts(g, k, cl, zs, i, u, c1):
  match rs:
    case Tuple{+r, Tuple{Tuple{_, +rl}, Tuple{+ba, _}}}:
      sees(g, k, cl, zs, i, u, c1, hl, ro, hi, hj, r, rl, ba, h)
