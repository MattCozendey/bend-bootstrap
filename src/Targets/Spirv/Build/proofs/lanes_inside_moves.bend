# What the turn of a lane in its call leaves
# ==========================================
#
# x: the lane before the pass, on the slice v; its turn (Did of ./lanes_inside_ahead.bend) leads to w. LEMMA moved: the pass of the loop ends, and what it leaves is Steps and Leaves of ./lanes_inside_ran.bend. The pass sets the variables of the machine, and Flat.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/code_kept.bend as Ck
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_on_view.bend as V
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_rest.bend as Re
import ./lanes_own_zones.bend as Oz
import ./lanes_make_numbers.bend as Mk
import ./lanes_jumps.bend as J
import ./lanes_beside.bend as Bd
import ./lanes_turn_last.bend as Tl
import ./lanes_steps.bend as T
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_saves_on.bend as So
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_like.bend as Lk
import ./lanes_inside_links.bend as Il
import ./lanes_inside_works.bend as Wk
import ./lanes_inside_save.bend as Sv
import ./lanes_inside_same.bend as Sm
import ./lanes_inside_kept.bend as Ky
import ./lanes_inside_vars.bend as Iva
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_step.bend as Ip
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_ran.bend as Rn
import ./lanes_inside_turned.bend as Td

def Vs() -> Data:
  List<&2, U32>

def Mb() -> Data:
  Maybe<&2, U32>

def Buf() -> Data:
  Maybe<&2, Mm.Buffer>

# The variables that the pass sets
# --------------------------------

def Js() -> Vs():
  Con{G.Flat(), Iva.Names()}

def clean() -> Wk.Clean(Js()):
  ({==}, (({==}, ({==}, ({==}, ({==}, Unit{})))), (({==}, (({==}, {==}), ({==}, ({==}, {==})))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))) 

def flat.more(+vs: Vs(), +zs: Vs(), j: J.Sets(vs, zs, Js())) -> J.Sets(vs, Me.With(U32, zs, G.Flat(), 0, 1), Js()):
  (+us, (e, (a, b))) = j
  (Con{Le.Known{G.Flat(), 1}, us}, (Equal.cong(Vs(), Vs(), z => Me.With(U32, z, G.Flat(), 0, 1), zs, Le.Puts(us, vs), e), (a, b)))

def sets.by(+vm: Vs(), +ws: Vs(), +more: Vs(), +own2: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +me: U32, +g: Gt.Full(ws), +j: J.Sets(Gt.Lane.vars(vm, more), Gt.Lane.vars(ws, more), Js()), r: Td.Rooms(more, own2, v, w, me)) -> J.Sets(Gt.Lane.vars(vm, more), Gt.Lane.vars(ws, own2), Js()):
  match r:
    case Inl{Tuple{e, _}}:
      %Equal.sym(Vs(), own2, more, e) : J.Sets(Gt.Lane.vars(vm, more), Gt.Lane.vars(ws, _), Js())
      j
    case Inr{Tuple{e, _}}:
      %Equal.sym(Vs(), own2, Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1), e) : J.Sets(Gt.Lane.vars(vm, more), Gt.Lane.vars(ws, _), Js())
      %Gt.own.with(ws, more, G.Flat(), 1, g, {==}) : J.Sets(Gt.Lane.vars(vm, more), _, Js())
      flat.more(Gt.Lane.vars(vm, more), Gt.Lane.vars(ws, more), j)

def sets(+vm: Vs(), +ws: Vs(), +more: Vs(), +own2: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +me: U32, +s: {Iva.Seven(vm) == Iva.Seven(ws) : Mb()}, +f: Gt.Full(vm), +g: Gt.Full(ws), r: Td.Rooms(more, own2, v, w, me)) -> J.Sets(Gt.Lane.vars(vm, more), Gt.Lane.vars(ws, own2), Js()):
  +j = {Bd.sets.wide(Gt.Lane.vars(vm, more), Gt.Lane.vars(ws, more), Iva.Names(), Js(), {==}, Iva.sets(vm, ws, more, s, f, g)) : J.Sets(Gt.Lane.vars(vm, more), Gt.Lane.vars(ws, more), Js())}
  sets.by(vm, ws, more, own2, v, w, me, g, j, r)

# The own variables
# -----------------

# a variable that is not one of the machine
def own(+vm: Vs(), +more: Vs(), +i: U32, +x: U32, +f: Gt.Full(vm), h: {Gt.Has(Gt.First(), i, 0) == False{} : Bool}, a: S.Vars.has(Gt.Lane.vars(vm, more), i, x)) -> Gt.Own(more, i, x):
  %Gt.past.full(vm, f) : {Me.At(U32, more, i, _) == Some{x} : Mb()}
  %Gt.at.past(vm, more, i, 0, Gt.has.full(vm, i, f, h)) : {_ == Some{x} : Mb()}
  a

def own.still(+more: Vs(), +own2: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +me: U32, +i: U32, +x: U32, +n: {U32.is_eq(G.Flat(), i) == False{} : Bool}, +o: Gt.Own(more, i, x), r: Td.Rooms(more, own2, v, w, me)) -> Gt.Own(own2, i, x):
  match r:
    case Inl{Tuple{e, _}}:
      %Equal.sym(Vs(), own2, more, e) : Gt.Own(_, i, x)
      o
    case Inr{Tuple{e, _}}:
      %Equal.sym(Vs(), own2, Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1), e) : Gt.Own(_, i, x)
      Gt.more.op(Ma.Op.flat_set{}, more, i, x, n, o)

def same.var(+vs: Vs(), +ws: Vs(), +i: U32, +r: Le.Room(vs), +j: J.Sets(vs, ws, Js()), +no: {Bt.Numbers.has(Js(), i) == False{} : Bool}, +o: {Le.Ok(i) == True{} : Bool}) -> Sm.Var.same(vs, ws, i):
  Equal.cong(Mb(), U32, m => Maybe.default(&2, U32, m, 0), Me.At(U32, ws, i, 0), Some{T.D(vs, i)}, T.sets.stay(vs, ws, Js(), i, T.D(vs, i), r, no, j, T.held(vs, i, r, o)))

def vars.same(+vs: Vs(), +ws: Vs(), +r: Le.Room(vs), +j: J.Sets(vs, ws, Js())) -> Sm.Vars.same(vs, ws):
  ((same.var(vs, ws, G.Ready(), r, j, {==}, {==}), (same.var(vs, ws, G.Ent(), r, j, {==}, {==}), same.var(vs, ws, G.Join(), r, j, {==}, {==}))), (same.var(vs, ws, G.Fc(), r, j, {==}, {==}), same.var(vs, ws, G.Ripe(), r, j, {==}, {==})))

# A word that the turn does not write
# -----------------------------------

def word(+g: N.Prog, +l: Nat, +cs: S.Cells, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, +n: Lk.No(Lk.Ok(Is.Zones(g, l, cs), Ko.Start(l, N.Prog.two(g)), b, i)), h: Sv.Writes(g, l, cs, v, w)) -> {Me.Read(v, b, i) == Me.Read(w, b, i) : Mb()}:
  (+ts, (ok, (+ss, (+e, (+th, md))))) = h
  Lk.word.view(ss, v, w, e, th, b, i, Lk.not.at(ss, Is.Zones(g, l, cs), Ko.Start(l, N.Prog.two(g)), b, i, n, Lk.stores.ok(ss, ts, Is.Zones(g, l, cs), Ko.Start(l, N.Prog.two(g)), ok, md)))

# the word 2 is one of the host
def word.two(+g: N.Prog, +l: Nat, +cs: S.Cells, +v: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), h: Sv.Writes(g, l, cs, v, w)) -> Ko.Reads(w, v, 0, 2):
  +two = N.Prog.two(g)
  +j = {U32.add(Ko.Start(l, two), Gr.U(2n)) : U32}
  Equal.sym(Mb(), Me.Read(v, 0, 2), Me.Read(w, 0, 2), word(g, l, cs, v, w, 0, 2, Is.rest.no(g, l, cs, j, Is.low.no(Is.Start(l, two), two, 2n, j, Oz.place(l, two, 2n, hl, Is.small(two, 2n, {==}), ro), {==})), h))

# What the lane wants
# -------------------

def shared(+vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, h: V.Sees(vs, v, bs, start, size)) -> Sc.Shared.same(v, bs):
  (_, (_, (_, (_, a)))) = h
  a

def arrays(+v: Mm.Buffers, +bs: Mm.Buffers, h: Sc.Shared.same(v, bs)) -> {Me.Read(v, 2, 0) == Me.Read(bs, 2, 0) : Mb()}:
  (_, (e, _)) = h
  Lk.read.at(v, bs, 2, 0, e)

# the lane does not want arrays: they are not there, or it knows of them
def Flat.says(+y: Me.St) -> Data:
  Gc.Alt({Me.Read(C.St.bs(y), 2, 0) == Some{0} : Mb()}, Hp.Ex(U32, f => Gc.And(L.Var(y, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool})))

def flat.still(+vm: Vs(), +more: Vs(), +ws: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +f: Gt.Full(vm), +g: Gt.Full(ws), +e: {Me.Read(ds, 2, 0) == Me.Read(bs, 2, 0) : Mb()}, h: Flat.says(Me.St{Gt.Lane.vars(vm, more), bs})) -> Flat.says(Me.St{Gt.Lane.vars(ws, more), ds}):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Mb(), Me.Read(ds, 2, 0), Me.Read(bs, 2, 0), Some{0}, e, a)}
    case Inr{Tuple{+x, Tuple{a, n}}}:
      Inr{(x, (Gt.own(ws, more, G.Flat(), x, g, {==}, own(vm, more, G.Flat(), x, f, {==}, a)), n))}

def flat.one(+vm: Vs(), +more: Vs(), +ws: Vs(), +f: Gt.Full(vm), +g: Gt.Full(ws), +r: Le.Room(Gt.Lane.vars(vm, more))) -> S.Vars.has(Gt.Lane.vars(ws, Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1)), G.Flat(), 1):
  +x = T.D(Gt.Lane.vars(vm, more), G.Flat())
  +o = {own(vm, more, G.Flat(), x, f, {==}, T.held(Gt.Lane.vars(vm, more), G.Flat(), r, {==})) : Gt.Own(more, G.Flat(), x)}
  Gt.own(ws, Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1), G.Flat(), 1, g, {==}, Le.with.same(more, G.Flat(), Ma.Vars.count(), 1, (%Equal.sym(Mb(), Me.At(U32, more, G.Flat(), Ma.Vars.count()), Some{x}, o) : Le.Yes(Maybe.is_some(&2, U32, _)); {==})))

def flat.of(+vm: Vs(), +more: Vs(), +ws: Vs(), +own2: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +me: U32, +f: Gt.Full(vm), +g: Gt.Full(ws), +r: Le.Room(Gt.Lane.vars(vm, more)), +sv: Sc.Shared.same(v, bs), +sw: Sc.Shared.same(w, ds), rs: Td.Rooms(more, own2, v, w, me), h: Flat.says(Me.St{Gt.Lane.vars(vm, more), bs})) -> Flat.says(Me.St{Gt.Lane.vars(ws, own2), ds}):
  match rs:
    case Inl{Tuple{e, a}}:
      %Equal.sym(Vs(), own2, more, e) : Flat.says(Me.St{Gt.Lane.vars(ws, _), ds})
      flat.still(vm, more, ws, bs, ds, f, g, K.trans3(Mb(), Me.Read(ds, 2, 0), Me.Read(w, 2, 0), Me.Read(v, 2, 0), Me.Read(bs, 2, 0), Equal.sym(Mb(), Me.Read(w, 2, 0), Me.Read(ds, 2, 0), arrays(w, ds, sw)), Lk.read.at(w, v, 2, 0, a), arrays(v, bs, sv)), h)
    case Inr{Tuple{e, _}}:
      %Equal.sym(Vs(), own2, Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1), e) : Flat.says(Me.St{Gt.Lane.vars(ws, _), ds})
      Inr{(1, (flat.one(vm, more, ws, f, g, r), {==}))}

# the first lane alone writes to the arrays
def other.me(+p: Nat, +h: Gc.Le(2n+p, 64n), e: {Gr.U(1n+p) == 0 : U32}) -> Empty:
  +n = {Mk.small.to(1n+p, K.le.trans(1n+p, 64n, U32.to_nat(65535), K.le.trans(1n+p, 2n+p, 64n, K.le.right(1n, 1n+p), h), {==})) : {U32.to_nat(Gr.U(1n+p)) == 1n+p : Nat}}
  K.zero.succ(Empty, p, Equal.trans(Nat, 0n, U32.to_nat(Gr.U(1n+p)), 1n+p, Equal.sym(Nat, U32.to_nat(Gr.U(1n+p)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(1n+p), 0, e)), n))

def flat.other(+p: Nat, +hl: Gc.Le(2n+p, 64n), +vm: Vs(), +more: Vs(), +ws: Vs(), +own2: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +f: Gt.Full(vm), +g: Gt.Full(ws), rs: Td.Rooms(more, own2, v, w, Gr.U(1n+p)), h: S.Vars.has(Gt.Lane.vars(vm, more), G.Flat(), 0)) -> S.Vars.has(Gt.Lane.vars(ws, own2), G.Flat(), 0):
  match rs:
    case Inl{Tuple{e, _}}:
      %Equal.sym(Vs(), own2, more, e) : S.Vars.has(Gt.Lane.vars(ws, _), G.Flat(), 0)
      Gt.own(ws, more, G.Flat(), 0, g, {==}, own(vm, more, G.Flat(), 0, f, {==}, h))
    case Inr{Tuple{_, e}}:
      Empty.absurd(S.Vars.has(Gt.Lane.vars(ws, own2), G.Flat(), 0), other.me(p, hl, e))

def wants(l: Nat, +two: Nat, +hl: Gc.Le(1n+l, 64n), +vm: Vs(), +more: Vs(), +ws: Vs(), +own2: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +f: Gt.Full(vm), +g: Gt.Full(ws), +r: Le.Room(Gt.Lane.vars(vm, more)), +j: J.Sets(Gt.Lane.vars(vm, more), Gt.Lane.vars(ws, own2), Js()),
  ps: Ko.Passed(l, two, Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(ws, own2), ds, v, w), +li: Il.Links(two, v, w), +rs: Td.Rooms(more, own2, v, w, Gr.U(l)), h: L.Wants(l, two, Me.St{Gt.Lane.vars(vm, more), bs})) -> L.Wants(l, two, Me.St{Gt.Lane.vars(ws, own2), ds}):
  match l ps h:
    case 0n +ps Tuple{a, Tuple{b, Tuple{c, d}}}:
      +x = {Me.St{Gt.Lane.vars(vm, more), bs} : Me.St}
      +y = {Me.St{Gt.Lane.vars(ws, own2), ds} : Me.St}
      (Kn.alt.var(x, y, Js(), G.Allowed(), 0, G.Mode(), G.Mode.many(), r, j, {==}, {==}, a), (Kn.wish(two, x, y, Js(), r, j, {==}, {==}, Il.ground(two, Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(ws, own2), ds, v, w, li, ps), b),
        (flat.of(vm, more, ws, own2, bs, ds, v, w, 0, f, g, r, shared(Gt.Lane.vars(vm, more), v, bs, Ko.Start(0n, two), Ko.Size(two), Il.before(0n, two, Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(ws, own2), ds, v, w, ps)), shared(Gt.Lane.vars(ws, own2), w, ds, Ko.Start(0n, two), Ko.Size(two), Il.after(0n, two, Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(ws, own2), ds, v, w, ps)), rs, c), Kn.wishing(x, y, Js(), r, j, {==}, {==}, d))))
    case 1n+(+p) _ Tuple{a, b}:
      (T.sets.stay(Gt.Lane.vars(vm, more), Gt.Lane.vars(ws, own2), Js(), G.Wish(), 0, r, {==}, j, a), flat.other(p, hl, vm, more, ws, own2, ds, v, w, f, g, rs, b))

# The pass
# --------

def runs(+ws: Vs(), +own2: Vs(), h: Td.Two(Ma.Run(), 1, ws)) -> Gc.Alt(S.Vars.has(Gt.Lane.vars(ws, own2), Ma.Run(), 1), S.Vars.has(Gt.Lane.vars(ws, own2), Ma.Run(), 0)):
  match h:
    case Inl{a}:
      Inl{Gt.at.app(ws, own2, Ma.Run(), 0, 1, a)}
    case Inr{a}:
      Inr{Gt.at.app(ws, own2, Ma.Run(), 0, 0, a)}

def Moved(+h: L.Here, +g: N.Prog, +own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +x: Me.St, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), own2 => Hp.Ex(Mm.Buffers, ds => Gc.And(Rn.Steps(h, g, x, Me.St{Gt.Lane.vars(ws, own2), ds}, v, w, Js()), Gc.And(Rn.Leaves(L.Here.l(h), g, own, cs, s, x, Me.St{Gt.Lane.vars(ws, own2), ds}, v, w),
    Gc.And(So.Sized(N.Prog.two(g), w), Sm.Ls(N.Prog.two(g), So.Out(N.Prog.two(g), C.St.vs(x), v), So.Out(N.Prog.two(g), Gt.Lane.vars(ws, own2), w)))))))

def H(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers) -> L.Here:
  Ip.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0)

def does(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, p: Ko.Passed(l, two, vs, bs, ws, cs, v, w)) -> {L.Run(Pa.Pass(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}:
  (_, (_, e)) = p
  e

def joined(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +own2: Vs(), +ds: Mm.Buffers,
  +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +f: Gt.Full(vm), +sz: So.Sized(N.Prog.two(g), v), +rv: Le.Room(Gt.Lane.vars(vm, more)), +f0: S.Vars.has(Gt.Lane.vars(vm, more), G.Fail(), 0), +hr: S.Vars.has(Gt.Lane.vars(vm, more), G.Rel(), Ko.Rel(N.Prog.two(g))), +mn: Td.Mine(more, Gr.U(wd), Gr.U(l)), +h1: S.Vars.has(Gt.Lane.vars(vm, more), Ma.Run(), 1),
  wa: L.Wants(l, N.Prog.two(g), Me.St{Gt.Lane.vars(vm, more), bs}), +pg: Ky.Pages.word(l, v, w), +ct: S.Control.is(w, 0, 0), +wr: Sv.Writes(g, l, cs, v, w), +li: Il.Links(N.Prog.two(g), v, w), ca: Ah.Calm(l, N.Prog.two(g), v, w), ai: Ah.Aside(l, own, s, v, w),
  +pt: Td.Past(vm, more, v, ws, own2, w, Gr.U(l)), +ps: Ko.Passed(l, N.Prog.two(g), Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(ws, own2), ds, v, w)) -> Moved(H(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0), g, own, cs, s, Me.St{Gt.Lane.vars(vm, more), bs}, v, ws, w):
  match mn pt:
    case Tuple{Tuple{Tuple{+g0, +a0}, _}, _} Tuple{Tuple{+rn, +fw}, Tuple{Tuple{+sv, +rr}, +rs}}:
      +two = N.Prog.two(g)
      +vs = Gt.Lane.vars(vm, more)
      +zs = Gt.Lane.vars(ws, own2)
      +j = {sets(vm, ws, more, own2, v, w, Gr.U(l), sv, f, fw, rs) : J.Sets(vs, zs, Js())}
      +sw = {Rn.sized.of(l, two, vs, bs, zs, ds, v, w, Js(), ro, rv, j, clean(), f0, hr, ps, ct) : So.Sized(two, w)}
      +ls = {Sm.out(vs, zs, two, v, w, sz, sw, Sm.of.links(two, v, w, li), vars.same(vs, zs, rv, j)) : Sm.Ls(two, So.Out(two, vs, v), So.Out(two, zs, w))}
      (own2, (ds, (((ps, (((1, (h1, {==})), does(l, two, vs, bs, zs, ds, v, w, ps)), ((Gt.own(ws, own2, G.Goes(), 0, fw, {==}, own.still(more, own2, v, w, Gr.U(l), G.Goes(), 0, {==}, g0, rs)), Gt.own(ws, own2, G.Again(), 0, fw, {==}, own.still(more, own2, v, w, Gr.U(l), G.Again(), 0, {==}, a0, rs))),
          (ct, runs(ws, own2, rr))))), (j, (clean(), li))),
        (((wr, (Ky.firm(l, two, vs, v, zs, w, ca, ls), ai)), ((word.two(g, l, cs, v, w, hl, ro, wr), Ck.code(G.Group.pass(), 0, 0, 0, vs, v, 3, Me.St{zs, w}, {==}, rn)), (wants(l, two, hl, vm, more, ws, own2, bs, ds, v, w, f, fw, rv, j, ps, li, rs, wa), pg))),
          (sw, ls)))))

# LEMMA. x: the lane, us: what it saved before
def moved.of(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +own2: Vs(),
  +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +f: Gt.Full(vm), +sz: So.Sized(N.Prog.two(g), v), +rv: Le.Room(Gt.Lane.vars(vm, more)), +f0: S.Vars.has(Gt.Lane.vars(vm, more), G.Fail(), 0), +hr: S.Vars.has(Gt.Lane.vars(vm, more), G.Rel(), Ko.Rel(N.Prog.two(g))), +mn: Td.Mine(more, Gr.U(wd), Gr.U(l)), +h1: S.Vars.has(Gt.Lane.vars(vm, more), Ma.Run(), 1),
  wa: L.Wants(l, N.Prog.two(g), Me.St{Gt.Lane.vars(vm, more), bs}), +pg: Ky.Pages.word(l, v, w), +ct: S.Control.is(w, 0, 0), +wr: Sv.Writes(g, l, cs, v, w), +li: Il.Links(N.Prog.two(g), v, w), ca: Ah.Calm(l, N.Prog.two(g), v, w), ai: Ah.Aside(l, own, s, v, w),
  +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), +rn: Gt.Runs(G.Group.pass(), 0, 0, Gt.Lane.vars(vm, more), v, Gt.Lane.vars(ws, own2), w), +pt: Td.Past(vm, more, v, ws, own2, w, Gr.U(l)),
  h: V.Ended(G.Group.pass(), Gr.U(l), Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(ws, own2), w, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g)))) -> Moved(H(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0), g, own, cs, s, Me.St{Gt.Lane.vars(vm, more), bs}, v, ws, w):
  (+ds, (+e2, +s2)) = h
  joined(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, own, cs, s, vm, more, bs, v, ws, w, own2, ds, hl, ro, f, sz, rv, f0, hr, mn, h1, wa, pg, ct, wr, li, ca, ai, pt, ((se, s2), (rn, e2)))

def moved.by(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers,
  +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +f: Gt.Full(vm), +sz: So.Sized(N.Prog.two(g), v), +rv: Le.Room(Gt.Lane.vars(vm, more)), +f0: S.Vars.has(Gt.Lane.vars(vm, more), G.Fail(), 0), +hr: S.Vars.has(Gt.Lane.vars(vm, more), G.Rel(), Ko.Rel(N.Prog.two(g))), +mn: Td.Mine(more, Gr.U(wd), Gr.U(l)), +h1: S.Vars.has(Gt.Lane.vars(vm, more), Ma.Run(), 1),
  wa: L.Wants(l, N.Prog.two(g), Me.St{Gt.Lane.vars(vm, more), bs}), +pg: Ky.Pages.word(l, v, w), +ct: S.Control.is(w, 0, 0), +wr: Sv.Writes(g, l, cs, v, w), +li: Il.Links(N.Prog.two(g), v, w), ca: Ah.Calm(l, N.Prog.two(g), v, w), ai: Ah.Aside(l, own, s, v, w),
  +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), pt: Hp.Ex(Vs(), own2 => Td.Past(vm, more, v, ws, own2, w, Gr.U(l)))) -> Moved(H(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0), g, own, cs, s, Me.St{Gt.Lane.vars(vm, more), bs}, v, ws, w):
  match pt:
    case Tuple{+own2, Tuple{Tuple{+rn, +fw}, +rest}}:
      moved.of(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, own, cs, s, vm, more, bs, v, ws, w, own2, hl, ro, f, sz, rv, f0, hr, mn, h1, wa, pg, ct, wr, li, ca, ai, se, rn, ((rn, fw), rest),
        V.does(G.Group.pass(), Gr.U(l), Gt.Lane.vars(vm, more), v, bs, Gt.Lane.vars(ws, own2), w, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g)), Gt.pass.local(), se, rn))
