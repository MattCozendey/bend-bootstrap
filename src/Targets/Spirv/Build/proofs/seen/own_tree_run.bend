# tree_run.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./own_tree_kit.bend as TkQ0
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/tree_run.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Select/proofs/own/tree_run.bend as Me0
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/tree_spec.bend as TsQ
import ./own_sim_spec.bend as SsQ0
import ./plain_gc_steps.bend as Gt0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ./own_sim_node.bend as NdQ0
import ../../../../../Compiler/Select/proofs/rel.bend as Re

def half.rest(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +m: Nat, +fm: W.Fits(m), +l: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +c: Nt.Ins, +g1: TkQ0.Exp.is(own9, h, Rt.L(1n), ls, Tn.Wn(m)), +gl: TkQ0.Exp.is(own9, h, Rt.L(l), ls, Tn.Wn(Nt.Nat.half(m))),
  k: p(TkQ0.Run(own9, x, n, Sr.Pick(Fl.Half.is(m, Nt.Nat.half(m)), c, Me9.None.code()), ls, h)), z: Ae.Known(Nat.is_eq(Nt.Nat.half(m), 0n))) -> p(TkQ0.Run(own9, x, n, Me9.Half.rest(l, c), ls, h)):
  match z:
    case Inl{+e}:
      TkQ0.two(own9, p, x, n, True{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(l), Rt.W(Tn.Wn(0n)), Me9.None.code(), Rt.If.rel(Nt.Rel.eq{}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, Me9.None.code()), ls, h, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n), gl, TkQ0.imm(own9, h, Tn.Wn(0n), ls),
        (%e : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n)) == Some{_} : Maybe<&2, Bool>}; Tn.test.eq(Nt.Nat.half(m), 0n, Tn.fits.half(m, fm), {==})),
        (%Me9.half.not(m, Nt.Nat.half(m), e) : p(TkQ0.Run(own9, x, n, Sr.Pick(_, c, Me9.None.code()), ls, h)); k))
    case Inr{+e}:
      TkQ0.two(own9, p, x, n, False{}, Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(l), Rt.W(Tn.Wn(0n)), Me9.None.code(), Rt.If.rel(Nt.Rel.eq{}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, Me9.None.code()), ls, h, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n), gl, TkQ0.imm(own9, h, Tn.Wn(0n), ls),
        (%e : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nt.Nat.half(m)), Tn.Wn(0n)) == Some{_} : Maybe<&2, Bool>}; Tn.test.eq(Nt.Nat.half(m), 0n, Tn.fits.half(m, fm), {==})),
        TkQ0.two(own9, p, x, n, Fl.Half.is(m, Nt.Nat.half(m)), Nt.Test.rel{Nt.Rel.eq{}}, Rt.Op.u32(Nt.Prim.u32_shl{}, Rt.L(l), Rt.L(l)), Rt.L(1n), c, Me9.None.code(), ls, h, Tn.Wn(Nat.double(Nt.Nat.half(m))), Tn.Wn(m), TkQ0.shl(own9, h, Rt.L(l), ls, Nt.Nat.half(m), gl), g1,
          (%Equal.sym(Bool, Fl.Half.is(m, Nt.Nat.half(m)), Nat.is_eq(Nat.double(Nt.Nat.half(m)), m), Me9.half.eq(m, Nt.Nat.half(m), e)) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Tn.Wn(Nat.double(Nt.Nat.half(m))), Tn.Wn(m)) == Some{_} : Maybe<&2, Bool>};
            Tn.test.eq(Nat.double(Nt.Nat.half(m)), m, Tn.fits.twice(m, fm), fm)), k))

def half(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +n: Nat, +m: Nat, +fm: W.Fits(m), +l: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +c: Nt.Ins, +g0: TkQ0.Exp.is(own9, h, Rt.L(1n), ls, Tn.Wn(m)), +g1: {Nt.Wds.get(Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), 1n) == Some{Tn.Wn(m)} : Maybe<&2, Nt.Wd>}, +gl: {Nt.Wds.get(Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), l) == Some{Tn.Wn(Nt.Nat.half(m))} : Maybe<&2, Nt.Wd>},
  k: p(TkQ0.Run(own9, x, n, Sr.Pick(Fl.Half.is(m, Nt.Nat.half(m)), c, Me9.None.code()), Nt.Wds.snoc(ls, Tn.Wn(Nt.Nat.half(m))), h))) -> p(TkQ0.Run(own9, x, n, Rt.Tree.half(Rt.L(1n), l, c), ls, h)):
  +w = Tn.Wn(Nt.Nat.half(m))
  +l1 = Nt.Wds.snoc(ls, w)
  TkQ0.let(own9, p, x, n, Rt.Op.u32(Nt.Prim.u32_shr{}, Rt.L(1n), Rt.L(1n)), Me9.Half.rest(l, c), ls, h, w, TkQ0.shr(own9, h, Rt.L(1n), ls, m, fm, g0),
    half.rest(own9, p, x, n, m, fm, l, l1, h, c, TkQ0.loc(own9, h, 1n, l1, Tn.Wn(m), g1), TkQ0.loc(own9, h, l, l1, w, gl), k, Ae.known(Nat.is_eq(Nt.Nat.half(m), 0n))))

def none.run(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, live: SsQ.Here.live(own9, x, h), +o: Maybe<&2, Fl.Val>, e: {o == None{} : Maybe<&2, Fl.Val>}) -> TsQ.Finds(own9, x, a, h, o, TkQ0.Run(own9, x, n, Me9.None.code(), ls, h)):
  %Equal.sym(Maybe<&2, Fl.Val>, o, None{}, e) : TsQ.Finds(own9, x, a, h, _, TkQ0.Run(own9, x, n, Me9.None.code(), ls, h))
  TkQ0.ret(own9, r => TsQ.Finds(own9, x, a, h, None{}, r), x, n, Rt.W(Nt.Wd.none{}), ls, h, Nt.Wd.none{}, TkQ0.imm(own9, h, Nt.Wd.none{}, ls), Me0.lost.here(own9, x, a, h, live))

def lost.later(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: TsQ.Lost(own9, x, a, h, SsQ0.Helper.run(own9, x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ0.Helper.run(own9, x, n, u, ws, h)), TsQ.Lost(own9, x, a, h, SsQ0.Helper.run(own9, x, n, u, ws, h))):
  (+k, (e, (live, after))) = g
  Me0.lost.of(own9, x, a, h, n, SsQ0.Helper.run(own9, x, n, u, ws, h), k, live, after, Gt0.later(own9, n, Nd.Enough(x), Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), Nt.Wd.none{}, SsQ.Here.state(own9, k), e))

def later(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, o: Maybe<&2, Fl.Val>, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: TsQ.Finds(own9, x, a, h, o, SsQ0.Helper.run(own9, x, Nd.Enough(x), u, ws, h))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ0.Helper.run(own9, x, n, u, ws, h)), TsQ.Finds(own9, x, a, h, o, SsQ0.Helper.run(own9, x, n, u, ws, h))):
  match o g:
    case Some{+v} Tuple{+tg, s}:
      Me0.some.of(own9, x, a, h, v, n, SsQ0.Helper.run(own9, x, n, u, ws, h), tg, NdQ0.ends(own9, x, a, h, Re.Tree.of(v), n, u, ws, s))
    case None{} s:
      lost.later(own9, x, a, h, n, u, ws, s)
