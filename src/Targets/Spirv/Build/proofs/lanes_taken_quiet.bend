import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lens.bend as Ls
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/pass_far.bend as Pf
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_inside_law.bend as I
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_ends.bend as En
import ./lanes_lane_named.bend as Ln
import ./lanes_lane_quiet.bend as Lq
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_taken_ends.bend as Te

# What the lane knows behind a pass whose jump gave its values itself
# ===================================================================
#
# ./lanes_lane_quiet.bend for the jumps of ./lanes_taken_ends.bend. Vars are Lane.vars of ./lanes_lane_call.bend, but for Taken, which is 1 here. LEMMA ready: with the quiet end the lane is Ready, and saves w


def Vars(+h: L.Here, +z: Me.St) -> Data:
  Gc.And(Gc.And(L.Known(h, z), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), z)), Gc.And(L.Wants(L.Here.l(h), L.Here.two(h), z), Gc.And(L.Var(z, G.Stage(), 0), Gc.And(L.Var(z, Ma.Run(), 1), Gc.And(L.Var(z, G.Fail(), 0), Gc.And(L.Learns(z),
    Gc.And(N.Lane.link(C.St.bs(z), L.Here.two(h), L.Here.l(h), G.At.epoch(), L.Turn.e(L.Here.t(h))), Gc.And(L.Stops(L.Here.l(h), L.Turn.e(L.Here.t(h))), Gc.And(L.Sound(L.Here.n(h), z), L.Alone(L.Here.l(h), L.Here.two(h), C.St.bs(z)))))))))))

def vars.of(+h: L.Here, +vs: Lq.Vs(), +bs: Mm.Buffers, v: Gc.And(Vars(h, Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs}))) -> Gc.And(L.Known(h, Me.St{vs, bs}), Gc.And(Le.Room(vs), Lv.Value(Me.At(U32, vs, G.Vars(), 0)))):
  match v:
    case ((((+a, (+b, (+c, (+d, +n)))), _), _), _):
      ((a, (b, (c, (d, n)))), (Ls.room(vs, Lq.enough(L.Here.d(h), vs, n)), (Gr.U(M.Turn.w(L.Here.t(h))), d)))

# What stays, as in ./lanes_lane_quiet.bend
# -----------------------------------------

def known.after(+h: L.Here, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs), +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), k: L.Known(h, Me.St{vs, bs})) -> L.Known(h, Me.St{ws, cs}):
  match k:
    case (f, (w, (hb, (hv, +hn)))):
      (Te.fixed.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, f), (Te.words.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, w), (Te.var.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, G.Bank(), N.Other(L.Turn.r(L.Here.t(h))), e, {==}, hb),
        (Te.var.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, G.Vars(), Gr.U(M.Turn.w(L.Here.t(h))), e, {==}, hv), Lv.after(Pe.End(), Lv.Fact.long{List.length(&2, U32, M.Vars(L.Here.d(h)))}, L.Here.n(h), vs, bs, ws, cs, {==}, r, hn)))))

def wants.offers(+two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(0n, two, b, vs, bs, ws, cs), a: Gc.Alt(Tw.Is(vs, G.Allowed(), 0), Tw.Is(vs, G.Mode(), G.Mode.many()))) -> Gc.Alt(Tw.Is(ws, G.Allowed(), 0), Tw.Is(ws, G.Mode(), G.Mode.many())):
  match a:
    case Inl{v}:
      Inl{Te.var.after(0n, two, b, vs, bs, ws, cs, G.Allowed(), 0, e, {==}, v)}
    case Inr{v}:
      Inr{Te.var.after(0n, two, b, vs, bs, ws, cs, G.Mode(), G.Mode.many(), e, {==}, v)}

def link.after(+two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +j: Nat, +x: U32, +e: Te.Ended(0n, two, b, vs, bs, ws, cs), +lt: Gc.Le(j, 128n), h: S.Link.is(bs, two, Gr.U(j), x)) -> S.Link.is(cs, two, Gr.U(j), x):
  Equal.trans(Maybe<&2, U32>, S.Link(cs, two, Gr.U(j)), S.Link(bs, two, Gr.U(j)), Some{x}, (%Gr.nat(Sl.Slice.links(two), j) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>};
    Te.stays(0n, two, b, vs, bs, ws, cs, Nat.add(Sl.Slice.links(two), j), e, Pf.out.own(two, 0n, j), Li.le([Sl.Slice.links(two), j], [Li.Two{Li.E.v{1n}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Li.E.k{0n}}, (lt, Unit{}), {==}))), h)

def wants.stop(+two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(0n, two, b, vs, bs, ws, cs), a: Gc.Alt(Gc.And(Tw.Is(vs, G.Wish(), 0), Tw.Is(vs, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(bs, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool})))) ->
    Gc.Alt(Gc.And(Tw.Is(ws, G.Wish(), 0), Tw.Is(ws, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(cs, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool}))):
  match a:
    case Inl{(v, w)}:
      Inl{(Te.var.after(0n, two, b, vs, bs, ws, cs, G.Wish(), 0, e, {==}, v), Te.var.after(0n, two, b, vs, bs, ws, cs, G.Early.var(), 0, e, {==}, w))}
    case Inr{(+x, (h, ne))}:
      Inr{(x, (link.after(two, b, vs, bs, ws, cs, 124n, x, e, {==}, h), ne))}

def wants.flat(+two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(0n, two, b, vs, bs, ws, cs), a: Gc.Alt({Me.Read(bs, 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, f => Gc.And(Tw.Is(vs, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool})))) ->
    Gc.Alt({Me.Read(cs, 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, f => Gc.And(Tw.Is(ws, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool}))):
  match a:
    case Inl{h}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(cs, 2, 0), Me.Read(bs, 2, 0), Some{0}, Te.buf.same(0n, two, b, vs, bs, ws, cs, 2, 0, e, {==}), h)}
    case Inr{(+f, (v, ne))}:
      Inr{(f, (Te.var.after(0n, two, b, vs, bs, ws, cs, G.Flat(), f, e, {==}, v), ne))}

def wants.wishing(+two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(0n, two, b, vs, bs, ws, cs), a: L.Wishing(Me.St{vs, bs})) -> L.Wishing(Me.St{ws, cs}):
  match a:
    case Inl{h}:
      Inl{Te.var.after(0n, two, b, vs, bs, ws, cs, G.Mode(), G.Mode.many(), e, {==}, h)}
    case Inr{Inl{h}}:
      Inr{Inl{Te.var.after(0n, two, b, vs, bs, ws, cs, G.Wish(), 0, e, {==}, h)}}
    case Inr{Inr{Tuple{h, k}}}:
      Inr{Inr{(Te.var.after(0n, two, b, vs, bs, ws, cs, G.Wish(), 2, e, {==}, h), Te.var.after(0n, two, b, vs, bs, ws, cs, G.Mode(), G.Mode.none(), e, {==}, k))}}

def wants.after(l: Nat, +two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(l, two, b, vs, bs, ws, cs), w: L.Wants(l, two, Me.St{vs, bs})) -> L.Wants(l, two, Me.St{ws, cs}):
  match l w:
    case 0n Tuple{a, Tuple{c, Tuple{d, w}}}:
      (wants.offers(two, b, vs, bs, ws, cs, e, a), (wants.stop(two, b, vs, bs, ws, cs, e, c), (wants.flat(two, b, vs, bs, ws, cs, e, d), wants.wishing(two, b, vs, bs, ws, cs, e, w))))
    case 1n+(+p) Tuple{a, c}:
      (Te.var.after(1n+p, two, b, vs, bs, ws, cs, G.Wish(), 0, e, {==}, a), Te.var.after(1n+p, two, b, vs, bs, ws, cs, G.Flat(), 0, e, {==}, c))

def learns.after(+l: Nat, +two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(l, two, b, vs, bs, ws, cs), +rm: Le.Room(vs), ag: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0)), +p: Pe.Parts(Gr.U(l), vs, bs, ws, cs), w: L.Learns(Me.St{vs, bs})) -> L.Learns(Me.St{ws, cs}):
  match w:
    case Inl{a}:
      Inl{Te.var.after(l, two, b, vs, bs, ws, cs, G.Late.var(), 0, e, {==}, a)}
    case Inr{Inl{a}}:
      Inr{Inl{Te.var.after(l, two, b, vs, bs, ws, cs, G.Late.var(), 1, e, {==}, a)}}
    case Inr{Inr{((u, +v), (a, (+c, d)))}}:
      Inr{Inr{((Te.var.after(l, two, b, vs, bs, ws, cs, G.Late.var(), 2, e, {==}, u), En.aged.of(Gr.U(l), vs, bs, ws, cs, rm, c, v, ag, p)), (Te.var.after(l, two, b, vs, bs, ws, cs, G.Mode(), G.Mode.new(), e, {==}, a), (Te.var.after(l, two, b, vs, bs, ws, cs, G.Ent(), 0, e, {==}, c), Te.var.after(l, two, b, vs, bs, ws, cs, G.Join(), 0, e, {==}, d))))}}

def alone.after(l: Nat, +two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(l, two, b, vs, bs, ws, cs), w: L.Alone(l, two, bs)) -> L.Alone(l, two, cs):
  match l w:
    case 0n a:
      link.after(two, b, vs, bs, ws, cs, 104n, 0, e, {==}, a)
    case 1n+_ _:
      Unit{}

def busy.at(l: Nat, +two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(l, two, b, vs, bs, ws, cs), w: L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), N.Lane.link(bs, two, l, 17, 1))) ->
  L.Either.lane(l, Gc.Alt(S.Link.is(cs, two, G.At.park(), 0), S.Link.is(cs, two, 17, 1)), N.Lane.link(cs, two, l, 17, 1)):
  match l w:
    case 0n Inl{a}:
      Inl{link.after(two, b, vs, bs, ws, cs, 119n, 0, e, {==}, a)}
    case 0n Inr{a}:
      Inr{link.after(two, b, vs, bs, ws, cs, 17n, 1, e, {==}, a)}
    case 1n+(+k) a:
      Te.lane.link(1n+k, two, b, vs, bs, ws, cs, 17n, 1, e, {==}, a)

def sound.after(+l: Nat, +two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(l, two, b, vs, bs, ws, cs), +r: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs), +rm: Le.Room(vs), +rw: Le.Room(ws), h: L.Sound(Gr.U(l), Me.St{vs, bs})) -> L.Sound(Gr.U(l), Me.St{ws, cs}):
  +m = Lv.Eval(En.Status(), Gr.U(l), vs, bs)
  +q = {Sh.Exp.at{0, G.K(0)} : Sh.Exp}
  +a = Lq.ask.by(Lv.Eval(En.Status(), Gr.U(l), vs, bs), Gr.U(l), vs, bs, Sh.Exp.at{0, G.K(0)}, rm, {==})
  +c = Lq.ask.by(Lv.Eval(En.Status(), Gr.U(l), vs, bs), Gr.U(l), ws, cs, Sh.Exp.at{0, G.K(0)}, rw, Te.status.same(l, two, b, vs, bs, ws, cs, e, r))
  (%Equal.trans(U32, L.Ask(q, Gr.U(l), Me.St{vs, bs}), Maybe.default(&2, U32, m, 0), L.Ask(q, Gr.U(l), Me.St{ws, cs}), a, Equal.sym(U32, L.Ask(q, Gr.U(l), Me.St{ws, cs}), Maybe.default(&2, U32, m, 0), c)) : {U32.is_ne(_, 0) == False{} : Bool}; h)

def watches.after(+c: Sh.Code, +l: Nat, +two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(l, two, b, vs, bs, ws, cs), +r: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs), +rw: Le.Room(ws), +ry: {L.Does(c, Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, f: Lc.Few(Me.St{vs, bs}), k: Lc.Looks.by(c, Gr.U(l), Me.St{vs, bs})) -> L.Watches(Gr.U(l), Me.St{ws, cs}):
  match f k:
    case Tuple{+k0, Tuple{+he, +le}} Inl{a}:
      Lq.watches.now(Gr.U(l), ws, cs, rw, Te.top.after(l, two, b, vs, bs, ws, cs, k0, le, e, he, Inl{a}))
    case Tuple{+k0, Tuple{+he, +le}} Inr{Tuple{+a, Inl{t}}}:
      Lq.watches.now(Gr.U(l), ws, cs, rw, Te.top.after(l, two, b, vs, bs, ws, cs, k0, le, e, he, Inr{(a, t)}))
    case _ Inr{Tuple{+a, Inr{Tuple{s, _}}}}:
      Lq.watches.then(c, Gr.U(l), vs, bs, ws, cs, a, Pe.parts(Gr.U(l), vs, bs, ws, cs, r), ry, s)

def phase.now(+l: Nat, +two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(l, two, b, vs, bs, ws, cs), +rw: Le.Room(ws), +ep: U32, +sm: Sw.Small(two), +ek: N.Lane.link(cs, two, l, G.At.epoch(), ep), +k0: Nat, +he: Tw.Is(vs, G.Ent(), Gr.U(k0)), +le: Gc.Le(k0, 24n), a: En.Settled(Gr.U(l), vs, bs)) -> L.Stays(L.Phase.code(), Gr.U(l), Me.St{ws, cs}):
  En.phase.now(Gr.U(l), ws, cs, rw, Te.top.after(l, two, b, vs, bs, ws, cs, k0, le, e, he, a), En.phase.there(l, two, b, k0, ws, cs, G.At.epoch(), ep, sm, le, Te.var.after(l, two, b, vs, bs, ws, cs, G.Ent(), Gr.U(k0), e, {==}, he), Te.placed.after(l, two, b, vs, bs, ws, cs, e), ek))

def phase.after(+c: Sh.Code, +l: Nat, +two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +e: Te.Ended(l, two, b, vs, bs, ws, cs), +r: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs), +rw: Le.Room(ws), +ep: U32, +sm: Sw.Small(two), +ek: N.Lane.link(cs, two, l, G.At.epoch(), ep), f: Lc.Few(Me.St{vs, bs}), k: Lc.Looks.by(c, Gr.U(l), Me.St{vs, bs})) -> L.Stays(L.Phase.code(), Gr.U(l), Me.St{ws, cs}):
  match f k:
    case Tuple{+k0, Tuple{+he, +le}} Inl{+a}:
      phase.now(l, two, b, vs, bs, ws, cs, e, rw, ep, sm, ek, k0, he, le, Inl{a})
    case Tuple{+k0, Tuple{+he, +le}} Inr{Tuple{+a, Inl{+t}}}:
      phase.now(l, two, b, vs, bs, ws, cs, e, rw, ep, sm, ek, k0, he, le, Inr{(a, t)})
    case Tuple{+k0, Tuple{+he, +le}} Inr{Tuple{+a, Inr{Tuple{_, Tuple{+p, _}}}}}:
      Te.phase.stays(l, two, b, vs, bs, ws, cs, k0, le, e, rw, Te.var.after(l, two, b, vs, bs, ws, cs, G.Ent(), Gr.U(k0), e, {==}, he), a, p, Te.placed.after(l, two, b, vs, bs, ws, cs, e), Pe.parts(Gr.U(l), vs, bs, ws, cs, r))

def ended.of(+h: L.Here, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +us: Mm.Buffers, +xs: Lq.Vs(), +bd: Lc.Bound(h), k: L.Known(h, Me.St{vs, bs}), sl: Te.None.given(L.Here.n(h), vs, bs), +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), +rw: Lv.Ran(G.Group.slice(L.Save.code()), L.Here.n(h), ws, cs, xs, us),
    o: Gc.And({U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(L.Here.t(h)), 64n)), f: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), us), +bk: Lq.Bank(L.Turn.r(L.Here.t(h)))) -> Hp.Ex(Nat, b => Te.Ended(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs)):
  match k o bk:
    case Tuple{+fx, Tuple{_, Tuple{+hb, Tuple{_, ln}}}} Tuple{_, +hw} Tuple{+b, Tuple{+eb, +lb}}:
      +rm = Ls.room(vs, Lq.enough(L.Here.d(h), vs, ln))
      +hb1 : Tw.Is(vs, G.Bank(), Gr.U(b)) = (%eb : Tw.Is(vs, G.Bank(), _); hb)
      +e3 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(us, 3), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), Lv.after(G.Group.slice(L.Save.code()), Lv.Fact.buf{3, Mm.Buffers.at(cs, 3)}, L.Here.n(h), ws, cs, xs, us, {==}, rw, {==}), Lv.after(Pe.End(), Lv.Fact.buf{3, Mm.Buffers.at(bs, 3)}, L.Here.n(h), vs, bs, ws, cs, {==}, r, {==}))
      +sz = Lq.sized(L.Here.l(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.d(h), bs, us, bd, hw, e3, f)
      +pl = En.placed(L.Here.l(h), L.Here.two(h), b, vs, bs, rm, hb1, lb, fx, sz)
      (b, (rm, (sz, (pl, (sl, r)))))

def sized.small(+l: Nat, +two: Nat, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, e: Te.Ended(l, two, b, vs, bs, ws, cs)) -> Sw.Small(two):
  match e:
    case (_, ((_, (_, (_, +g))), _)):
      g

def ready.of(+c: Sh.Code, +h: L.Here, +b: Nat, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), +e: Te.Ended(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs), v: Gc.And(Vars(h, Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs})), +k: Lc.Looks.by(c, L.Here.n(h), Me.St{vs, bs}), +f: Lc.Few(Me.St{vs, bs}),
    +ry: {L.Does(c, L.Here.n(h), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Lq.Ready(h, Me.St{ws, cs}):
  match v:
    case (((kn, lo), (wa, (st, (ru, (fa, (le, (+ek, (sp, (so, al))))))))), bu):
      +p = Pe.parts(L.Here.n(h), vs, bs, ws, cs, r)
      +rw = Pe.room(Pe.End(), L.Here.n(h), vs, bs, ws, cs, rm, r)
      +ey = Te.lane.link(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, 47n, L.Turn.e(L.Here.t(h)), e, {==}, ek)
      (Te.var.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, G.Stage(), 0, e, {==}, st), ((known.after(h, b, vs, bs, ws, cs, e, r, kn), (Te.lo.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, lo), (wants.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, wa),
        (Te.var.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, G.Fail(), 0, e, {==}, fa), (En.goes.of(L.Here.n(h), vs, bs, ws, cs, rm, p), (En.again.of(L.Here.n(h), vs, bs, ws, cs, rm, Lq.looks.again(c, L.Here.n(h), vs, bs, k), p), (learns.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, rm, Lq.looks.again(c, L.Here.n(h), vs, bs, k), p, le), (ey, (phase.after(c, L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, r, rw, L.Turn.e(L.Here.t(h)), sized.small(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e), ey, f, k), (sp, (sound.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, r, rm, rw, so), alone.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, al)))))))))))),
          ((watches.after(c, L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, r, Pe.room(Pe.End(), L.Here.n(h), vs, bs, ws, cs, rm, r), ry, f, k), busy.at(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, bu)), En.run.of(L.Here.n(h), vs, bs, ws, cs, rm, ru, p))))

# Together
# --------

# the state behind the operation. c: what comes in this pass
def Called.vars(+c: Sh.Code, +h: L.Here, +z: Me.St) -> Data:
  Gc.And(Gc.And(Vars(h, z), L.Busy(h, z)), Gc.And(Lc.Looks.by(c, L.Here.n(h), z), Gc.And(Te.None.given(L.Here.n(h), C.St.vs(z), C.St.bs(z)), Lc.Few(z))))

def Quiet(+h: L.Here, +z: Me.St, +w: Me.St) -> Data:
  Hp.Ex(Me.St, y => Gc.And({L.Does(Lc.Quiet.code(), L.Here.n(h), z) == Some{y} : Maybe<&2, Me.St>}, Gc.And(Lq.Ready(h, y), I.Saves(h, y, w))))

def ready.join.at(+h: L.Here, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), v: Gc.And(Vars(h, Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs})), +k: Lc.Looks.by(Lc.Quiet.code(), L.Here.n(h), Me.St{vs, bs}), +f: Lc.Few(Me.St{vs, bs}), e: Hp.Ex(Nat, b => Te.Ended(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs))) -> Lq.Ready(h, Me.St{ws, cs}):
  match e:
    case Tuple{+b, +e}:
      ready.of(Lc.Quiet.code(), h, b, vs, bs, ws, cs, rm, r, e, v, k, f, r)

def ready.join(+h: L.Here, +vs: Lq.Vs(), +bs: Mm.Buffers, +ws: Lq.Vs(), +cs: Mm.Buffers, +xs: Lq.Vs(), +us: Mm.Buffers, +bd: Lc.Bound(h), +v: Gc.And(Vars(h, Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs})), +k: Lc.Looks.by(Lc.Quiet.code(), L.Here.n(h), Me.St{vs, bs}), sl: Te.None.given(L.Here.n(h), vs, bs), +f: Lc.Few(Me.St{vs, bs}),
  +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), +rw: Lv.Ran(G.Group.slice(L.Save.code()), L.Here.n(h), ws, cs, xs, us), g: Gc.And(L.Known(h, Me.St{vs, bs}), Gc.And(Le.Room(vs), Lv.Value(Me.At(U32, vs, G.Vars(), 0)))),
    +o: Gc.And({U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(L.Here.t(h)), 64n)), fi: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), us)) -> Lq.Ready(h, Me.St{ws, cs}):
  match g:
    case Tuple{+kn, Tuple{+rm, _}}:
      ready.join.at(h, vs, bs, ws, cs, rm, r, v, k, f, ended.of(h, vs, bs, ws, cs, us, xs, bd, kn, sl, r, rw, o, fi, Lq.bank(L.Turn.r(L.Here.t(h)), K.p2.fst({U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(L.Here.t(h)), 64n), o))))

# LEMMA. fi, o: what the state says of the slices and the lanes
def ready(+h: L.Here, +z: Me.St, +w: Me.St, +bd: Lc.Bound(h), v: Called.vars(Lc.Quiet.code(), h, z), r: Ln.Called.runs(h, z, w), +o: Gc.And({U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(L.Here.t(h)), 64n)), fi: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(w))) -> Quiet(h, z, w):
  match z w v r fi:
    case Me.St{+vs, +bs} Me.St{+xs, +us} Tuple{+v, Tuple{+k, Tuple{sl, f}}} Tuple{Me.St{+ws, +cs}, Tuple{+r, +rw}} fi:
      (Me.St{ws, cs}, (r, (ready.join(h, vs, bs, ws, cs, xs, us, bd, v, k, sl, f, r, rw, vars.of(h, vs, bs, v), o, fi), rw)))
