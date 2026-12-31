# tree_run.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./tree_kit.bend as TkQ
import ../tree_run.bend as Me9
import ../tree_num.bend as Tn
import ../walk_val.bend as W
import ../../../Runtime/impl.bend as Rt
import ../../../Flow/impl.bend as Fl
import ../sim_run.bend as Sr
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/arr_els.bend as Ae
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_spec.bend as SsQ
import ./tree_spec.bend as TsQ
import ./rt_kit.bend as RkQ
import ./sim_heap.bend as ShQ
import ../sim_node.bend as Nd
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_steps.bend as Gt
import ./sim_node.bend as NdQ
import ../rel.bend as Re
import ../../../Runtime/proofs/arr_spec.bend as A
import ./walk_runs.bend as RnQ
import ../../../Runtime/proofs/arr_made.bend as Am
import ../../../Runtime/proofs/gc_heap.bend as Hp

def half.rest(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +m: Nat, +fm: W.Fits(m), +l: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +c: Nt.Ins, +g1: TkQ.Exp.is(own9, h, Rt.L(1n), ls, Tn.Wn(m)), +gl: TkQ.Exp.is(own9, h, Rt.L(l), ls, Tn.Wn(Nt.Nat.half(m))),
  k: p(TkQ.Run(own9, x, n, Sr.Pick(Fl.Half.is(m, Nt.Nat.half(m)), c, Me9.None.code()), ls, h)), z: Ae.Known(Nat.is_eq(Nt.Nat.half(m), 0n))) -> p(TkQ.Run(own9, x, n, Me9.Half.rest(l, c), ls, h)):
  match z:
    case Inl{+e}:
      TkQ.two(own9, p, x, n, True{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(l), Rt.W(Tn.Wn(0n)), Me9.None.code(), Rt.If.rel(Nt.Rel.eq{}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, Me9.None.code()), ls, h, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n), gl, TkQ.imm(own9, h, Tn.Wn(0n), ls),
        (%e : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n)) == Some{_} : Maybe<&2, Bool>}; Tn.test.eq(Nt.Nat.half(m), 0n, Tn.fits.half(m, fm), {==})),
        (%Me9.half.not(m, Nt.Nat.half(m), e) : p(TkQ.Run(own9, x, n, Sr.Pick(_, c, Me9.None.code()), ls, h)); k))
    case Inr{+e}:
      TkQ.two(own9, p, x, n, False{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(l), Rt.W(Tn.Wn(0n)), Me9.None.code(), Rt.If.rel(Nt.Rel.eq{}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, Me9.None.code()), ls, h, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n), gl, TkQ.imm(own9, h, Tn.Wn(0n), ls),
        (%e : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n)) == Some{_} : Maybe<&2, Bool>}; Tn.test.eq(Nt.Nat.half(m), 0n, Tn.fits.half(m, fm), {==})),
        TkQ.two(own9, p, x, n, Fl.Half.is(m, Nt.Nat.half(m)), Nt.Test.rel{Nt.Rel.eq{}}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, Me9.None.code(), ls, h, Tn.Wn(Nat.double(Nt.Nat.half(m))), Tn.Wn(m), TkQ.shl(own9, h, Rt.L(l), ls, Nt.Nat.half(m), gl), g1,
          (%Equal.sym(Bool, Fl.Half.is(m, Nt.Nat.half(m)), Nat.is_eq(Nat.double(Nt.Nat.half(m)), m), Me9.half.eq(m, Nt.Nat.half(m), e)) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nat.double(Nt.Nat.half(m))), Tn.Wn(m)) == Some{_} : Maybe<&2, Bool>};
            Tn.test.eq(Nat.double(Nt.Nat.half(m)), m, Tn.fits.twice(m, fm), fm)), k))

def half(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +m: Nat, +fm: W.Fits(m), +l: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +c: Nt.Ins, +g0: TkQ.Exp.is(own9, h, Rt.L(1n), ls, Tn.Wn(m)), +g1: {Nt.Wds.get(Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), 1n) == Some{Tn.Wn(m)} : Maybe<&2, Nt.Wd>}, +gl: {Nt.Wds.get(Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), l) == Some{Tn.Wn(Nt.Nat.half(m))} : Maybe<&2, Nt.Wd>},
  k: p(TkQ.Run(own9, x, n, Sr.Pick(Fl.Half.is(m, Nt.Nat.half(m)), c, Me9.None.code()), Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), h))) -> p(TkQ.Run(own9, x, n, Rt.Tree.half(Rt.L(1n), l, c), ls, h)):
  +w = Tn.Wn(Nt.Nat.half(m))
  +l1 = Nt.Wds.snoc(ls, w)
  TkQ.let(own9, p, x, n, Rt.Op.u32(Nt.Prim.u32_shr{}, Rt.L(1n), Rt.L(1n)), Me9.Half.rest(l, c), ls, h, w, TkQ.shr(own9, h, Rt.L(1n), ls, m, fm, g0),
    half.rest(own9, p, x, n, m, fm, l, l1, h, c, TkQ.loc(own9, h, 1n, l1, Tn.Wn(m), g1), TkQ.loc(own9, h, l, l1, w, gl), k, Ae.known(Nat.is_eq(Nt.Nat.half(m), 0n))))

def lost.here(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, live: SsQ.Here.live(own9, x, h)) -> TsQ.Finds(own9, x, a, h, None{}, Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, h)}):
  (h, ({==}, (live, RkQ.after.up(own9, a, h, h, ShQ.after.refl(own9, h)))))

def none.run(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), +o: Maybe<&2, Fl.Val>, e: {o == None{} : Maybe<&2, Fl.Val>}) -> TsQ.Finds(own9, x, a, h, o, TkQ.Run(own9, x, n, Me9.None.code(), ls, h)):
  %Equal.sym(Maybe<&2, Fl.Val>, o, None{}, e) : TsQ.Finds(own9, x, a, h, _, TkQ.Run(own9, x, n, Me9.None.code(), ls, h))
  TkQ.ret(own9, r => TsQ.Finds(own9, x, a, h, None{}, r), x, n, Rt.W(Nt.Wd.none{}), ls, h, Nt.Wd.none{}, TkQ.imm(own9, h, Nt.Wd.none{}, ls), lost.here(own9, x, a, h, live))

def lost.of(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +n: Nat, +r: Nt.Res, +k: Ss.Here, live: SsQ.Here.live(own9, x, k), after: SsQ.Here.after(own9, a, h, k), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, k)})) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), TsQ.Lost(own9, x, a, h, r)):
  match l:
    case Inl{e}:
      Inr{(k, (e, (live, after)))}
    case Inr{m}:
      Inl{m}

def lost.later(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: TsQ.Lost(own9, x, a, h, SsQ.Helper.run(own9, x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, u, ws, h)), TsQ.Lost(own9, x, a, h, SsQ.Helper.run(own9, x, n, u, ws, h))):
  (+k, (e, (live, after))) = g
  lost.of(own9, x, a, h, n, SsQ.Helper.run(own9, x, n, u, ws, h), k, live, after, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), Nt.Wd.none{}, SsQ.Here.state(own9, k), e))

def some.of(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +v: Fl.Val, +n: Nat, -r: Nt.Res, +tg: Gc.And(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{}))), g: NdQ.Ends(own9, x, a, h, Re.Tree.of(v), n, r)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), TsQ.Finds(own9, x, a, h, Some{v}, r)):
  match g:
    case Inl{m}:
      Inl{m}
    case Inr{s}:
      Inr{(tg, s)}

def later(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, o: Maybe<&2, Fl.Val>, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: TsQ.Finds(own9, x, a, h, o, SsQ.Helper.run(own9, x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, u, ws, h)), TsQ.Finds(own9, x, a, h, o, SsQ.Helper.run(own9, x, n, u, ws, h))):
  match o g:
    case Some{+v} Tuple{+tg, s}:
      some.of(own9, x, a, h, v, n, SsQ.Helper.run(own9, x, n, u, ws, h), tg, NdQ.ends(own9, x, a, h, Re.Tree.of(v), n, u, ws, s))
    case None{} s:
      lost.later(own9, x, a, h, n, u, ws, s)

def End(+own9: Ow.Own, +h: Ss.Here) -> Nat:
  A.Flat.end(Nt.State.flat(SsQ.Here.state(own9, h)))

def end.most(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds)) -> Gc.Le(End(own9, h), Me9.Most(x)):
  Am.end.most(Nt.State.flat(SsQ.Here.state(own9, h)), ds, Ss.Fix.max(x), RnQ.flat.now(own9, x, h, ds, f))

def end.now(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, i: Hp.Ex(List<&2, A.Blk>, ds => NdQ.Flats(own9, x, h, ds))) -> Gc.Le(End(own9, h), Me9.Most(x)):
  match i:
    case Tuple{+ds, f}:
      end.most(own9, x, h, ds, f)

def end.max(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, live: SsQ.Here.live(own9, x, h)) -> Gc.Le(End(own9, h), Me9.Most(x)):
  end.now(own9, x, h, NdQ.flats(own9, x, h, live))
