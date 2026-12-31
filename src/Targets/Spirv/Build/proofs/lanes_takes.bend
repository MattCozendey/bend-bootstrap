import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/finish_text.bend as F
import ../../Machine/proofs/finish.bend as Fi
import ../../Machine/proofs/adopt_text.bend as X
import ../../Link/proofs/state.bend as Ls
import ./lanes_links.bend as Ln
import ./lanes_leave.bend as Lv
import ./lanes_finish.bend as Lf
import ./lanes_adopt.bend as La

# A lane has the value of its work, and the task that wants it was left
# =====================================================================
#
# Finish of ../../Machine/group.bend, when the record says in the bank b, which this dispatch reads, that the lane that offered the work left. Finish has written nothing before it goes on in Adopt, so the
# laws of ./lanes_finish.bend and ./lanes_adopt.bend are about the same memory.

# alt: the frame with the value. fp: the one that the next call reads
def Vars(+two: Nat, +l: Nat, +b: Bool, +alt: Nat, +fp: Nat) -> L.Sets():
  [L.Known{G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two)))}, L.Known{G.Base(), Ln.Start(l, two)}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{Ma.Alt(), Gr.U(alt)}, L.Known{Ma.Fp(), Gr.U(fp)}]

# STATEMENT. ws: the entries that the other lane left, its own work first. The lane goes on with them, with its value for the frame g
def Takes.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+id: Nat -> @+a: Nat -> @+ba: Nat -> @+fp: Nat -> @+g: Nat -> @+kl: U32 -> @+kh: U32 -> @+gh: U32 -> @+hd: U32 -> @+e: U32 -> @+v: Mm.Buffers -> @+b: Bool -> @+alt: Nat -> @+t0: U32 -> @+t1: U32 -> @+ws: Lv.Ones() -> L.Yes(Nat.is_le(1n, List.length(&2, Lv.One, ws))) -> L.Yes(Nat.is_le(List.length(&2, Lv.One, ws), 8n)) -> Sw.Small(two) -> Ar.Areas.fine(X.Areas(Ln.Halves(two), id, a, ba, fp, g, Lv.Ents(ws))) -> L.Room(vs) -> Ar.Areas.fine(F.Areas(Ln.Halves(two), id, alt)) -> L.Has.all(Vars(two, l, b, alt, fp), vs) -> S.View.of(bs, l, two, v) -> Li.Le(Nat.add(Nat.double(fp), 4n), Sl.Slice.size(two)) -> S.Link.is(v, two, G.At.epoch(), e) -> S.Link.is(v, two, G.At.own(), S.Bytes(id)) -> S.Control.is(v, G.Reg.base(), U32.add(S.Bytes(ba), 7680)) -> S.Note.is(bs, id, 8, S.Bytes(a)) -> S.Note.is(bs, a, 0, Gr.U(List.length(&2, Lv.One, ws))) -> Lv.Two.at(bs, 1n+a, S.Bytes(g), gh) -> S.Note.is(bs, g, 0, hd) -> Lv.Lefts.at(ws, bs, 2n+a) -> Hp.Ex(U32, x => Hp.Ex(U32, y => Hp.Ex(U32, z => Hp.Ex(U32, w => La.Args.at(v, fp, x, y, z, w))))) -> La.Frees(8n, bs, 1n+ba) -> Lf.Value.at(v, alt, kl, kh) -> S.Note.is(bs, id, 6, t0) -> S.Note.is(bs, id, 7, t1) -> {Bool.pick(U32, b, t1, t0) == 1 : U32} -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Finish()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(X.Sets(Lv.Ents(ws), Ar.Num{gh}, hd), X.Areas(Ln.Halves(two), id, a, ba, fp, g, Lv.Ents(ws))), L.Puts(V.Un(F.Read(Ar.Num{kl}, Ar.Num{kh}), F.Areas(Ln.Halves(two), id, alt)), vs)), cs}} : Maybe<&2, Me.St>}, La.Adopted(cs, two, l, ba, fp, g, kl, kh, gh, e, id, ws)))

# Its proof
# ---------

def flag(b: Bool, +two: Nat, +l: Nat, +id: Nat, +alt: Nat, +t0: U32, +t1: U32, +kl: U32, +kh: U32) -> {V.Sx(Fi.Left(), F.Read(Ar.Num{kl}, Ar.Num{kh}), F.Facts(Ln.Start(l, two), b), [V.Cell{1n, G.At.own(), Ar.Ptr{2n, 0}}, V.Cell{2n, 6, Ar.Num{t0}}, V.Cell{2n, 7, Ar.Num{t1}}, V.Cell{3n, 0, Ar.Num{kl}}, V.Cell{3n, 1, Ar.Num{kh}}], F.Areas(Ln.Halves(two), id, alt)) == Some{Ar.Num{Bool.pick(U32, b, t1, t0)}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# up to Adopt
def reads(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +id: Nat, +kl: U32, +kh: U32, +b: Bool, +alt: Nat, +t0: U32, +t1: U32, +r: L.Room(vs), +fa: Ar.Areas.fine(F.Areas(Ln.Halves(two), id, alt)), +ha: L.Has.all(V.Un(F.Facts(Ln.Start(l, two), b), F.Areas(Ln.Halves(two), id, alt)), vs), +al: V.All([V.Cell{1n, G.At.own(), Ar.Ptr{2n, 0}}, V.Cell{2n, 6, Ar.Num{t0}}, V.Cell{2n, 7, Ar.Num{t1}}, V.Cell{3n, 0, Ar.Num{kl}}, V.Cell{3n, 1, Ar.Num{kh}}], F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), bs), +ht: {Bool.pick(U32, b, t1, t0) == 1 : U32}) -> {Me.Code.run(G.Group.slice(G.Finish()), n, 0, 0, vs, bs) == R.Run(G.Adopt(), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)) : Maybe<&2, Me.St>}:
  %Equal.sym(Sh.Code, G.Finish(), Ma.Let(G.U0(), Ma.Shl(G.V(Ma.Alt()), 1), Ma.Let(G.KL(), Sh.Exp.at{0, G.V(G.U0())}, Ma.Let(G.KH(), Sh.Exp.at{0, Ma.Add(G.V(G.U0()), G.K(1))}, Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}}))), {==}) : {T.Code(_, n, vs, bs) == R.Run(G.Adopt(), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, R.Run(Ma.Let(G.U0(), Ma.Shl(G.V(Ma.Alt()), 1), Ma.Let(G.KL(), Sh.Exp.at{0, G.V(G.U0())}, Ma.Let(G.KH(), Sh.Exp.at{0, Ma.Add(G.V(G.U0()), G.K(1))}, Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}}))), n, Nil{}, vs, bs, F.Areas(Ln.Halves(two), id, alt)), R.Run(Ma.Let(G.KL(), Sh.Exp.at{0, G.V(G.U0())}, Ma.Let(G.KH(), Sh.Exp.at{0, Ma.Add(G.V(G.U0()), G.K(1))}, Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}})), n, [V.Fact{G.U0(), Ar.Wrd{3n, 0}}], vs, bs, F.Areas(Ln.Halves(two), id, alt)), R.Run(G.Adopt(), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)), St.set(G.U0(), Ma.Shl(G.V(Ma.Alt()), 1), Ma.Let(G.KL(), Sh.Exp.at{0, G.V(G.U0())}, Ma.Let(G.KH(), Sh.Exp.at{0, Ma.Add(G.V(G.U0()), G.K(1))}, Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}})), n, Nil{}, vs, F.Facts(Ln.Start(l, two), b), [V.Cell{1n, G.At.own(), Ar.Ptr{2n, 0}}, V.Cell{2n, 6, Ar.Num{t0}}, V.Cell{2n, 7, Ar.Num{t1}}, V.Cell{3n, 0, Ar.Num{kl}}, V.Cell{3n, 1, Ar.Num{kh}}], bs, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), Ar.Wrd{3n, 0}, r, fa, (ha, ({==}, (V.known(F.Facts(Ln.Start(l, two), b), vs, G.Base(), Ar.Num{Ln.Start(l, two)}, F.Areas(Ln.Halves(two), id, alt), ha, {==}), al))), {==}),
    Equal.trans(Maybe<&2, Me.St>, R.Run(Ma.Let(G.KL(), Sh.Exp.at{0, G.V(G.U0())}, Ma.Let(G.KH(), Sh.Exp.at{0, Ma.Add(G.V(G.U0()), G.K(1))}, Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}})), n, [V.Fact{G.U0(), Ar.Wrd{3n, 0}}], vs, bs, F.Areas(Ln.Halves(two), id, alt)), R.Run(Ma.Let(G.KH(), Sh.Exp.at{0, Ma.Add(G.V(G.U0()), G.K(1))}, Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}}), n, [V.Fact{G.KL(), Ar.Num{kl}}, V.Fact{G.U0(), Ar.Wrd{3n, 0}}], vs, bs, F.Areas(Ln.Halves(two), id, alt)), R.Run(G.Adopt(), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)), St.set(G.KL(), Sh.Exp.at{0, G.V(G.U0())}, Ma.Let(G.KH(), Sh.Exp.at{0, Ma.Add(G.V(G.U0()), G.K(1))}, Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}}), n, [V.Fact{G.U0(), Ar.Wrd{3n, 0}}], vs, F.Facts(Ln.Start(l, two), b), [V.Cell{1n, G.At.own(), Ar.Ptr{2n, 0}}, V.Cell{2n, 6, Ar.Num{t0}}, V.Cell{2n, 7, Ar.Num{t1}}, V.Cell{3n, 0, Ar.Num{kl}}, V.Cell{3n, 1, Ar.Num{kh}}], bs, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), Ar.Num{kl}, r, fa, (ha, ({==}, (V.known(F.Facts(Ln.Start(l, two), b), vs, G.Base(), Ar.Num{Ln.Start(l, two)}, F.Areas(Ln.Halves(two), id, alt), ha, {==}), al))), {==}),
      Equal.trans(Maybe<&2, Me.St>, R.Run(Ma.Let(G.KH(), Sh.Exp.at{0, Ma.Add(G.V(G.U0()), G.K(1))}, Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}}), n, [V.Fact{G.KL(), Ar.Num{kl}}, V.Fact{G.U0(), Ar.Wrd{3n, 0}}], vs, bs, F.Areas(Ln.Halves(two), id, alt)), R.Run(Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}}, n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)), R.Run(G.Adopt(), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)), St.set(G.KH(), Sh.Exp.at{0, Ma.Add(G.V(G.U0()), G.K(1))}, Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}}, n, [V.Fact{G.KL(), Ar.Num{kl}}, V.Fact{G.U0(), Ar.Wrd{3n, 0}}], vs, F.Facts(Ln.Start(l, two), b), [V.Cell{1n, G.At.own(), Ar.Ptr{2n, 0}}, V.Cell{2n, 6, Ar.Num{t0}}, V.Cell{2n, 7, Ar.Num{t1}}, V.Cell{3n, 0, Ar.Num{kl}}, V.Cell{3n, 1, Ar.Num{kh}}], bs, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), Ar.Num{kh}, r, fa, (ha, ({==}, (V.known(F.Facts(Ln.Start(l, two), b), vs, G.Base(), Ar.Num{Ln.Start(l, two)}, F.Areas(Ln.Halves(two), id, alt), ha, {==}), al))), {==}),
        Equal.trans(Maybe<&2, Me.St>, R.Run(Sh.Code.if{Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), Sh.Code.end{}}, n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)), R.Run(Bool.pick(Sh.Code, U32.is_ne(Bool.pick(U32, b, t1, t0), 0), G.Adopt(), T.Then(Fi.Gives(), F.Rest())), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)), R.Run(G.Adopt(), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)),
          T.ask(Fi.Left(), G.Adopt(), T.Then(Fi.Gives(), F.Rest()), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, F.Facts(Ln.Start(l, two), b), [V.Cell{1n, G.At.own(), Ar.Ptr{2n, 0}}, V.Cell{2n, 6, Ar.Num{t0}}, V.Cell{2n, 7, Ar.Num{t1}}, V.Cell{3n, 0, Ar.Num{kl}}, V.Cell{3n, 1, Ar.Num{kh}}], bs, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), Ar.Num{Bool.pick(U32, b, t1, t0)}, r, fa, (ha, ({==}, (V.known(F.Facts(Ln.Start(l, two), b), vs, G.Base(), Ar.Num{Ln.Start(l, two)}, F.Areas(Ln.Halves(two), id, alt), ha, {==}), al))), flag(b, two, l, id, alt, t0, t1, kl, kh)),
          (%Equal.sym(U32, Bool.pick(U32, b, t1, t0), 1, ht) : {R.Run(Bool.pick(Sh.Code, U32.is_ne(_, 0), G.Adopt(), T.Then(Fi.Gives(), F.Rest())), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)) == R.Run(G.Adopt(), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)) : Maybe<&2, Me.St>}; {==})))))

def both(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +id: Nat, +a: Nat, +ba: Nat, +fp: Nat, +g: Nat, +kl: U32, +kh: U32, +gh: U32, +hd: U32, +e: U32, +v: Mm.Buffers, +b: Bool, +alt: Nat, +t0: U32, +t1: U32, +ws: Lv.Ones(), +e1: {Me.Code.run(G.Group.slice(G.Finish()), n, 0, 0, vs, bs) == R.Run(G.Adopt(), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)) : Maybe<&2, Me.St>}, h: Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Adopt()), n, 0, 0, L.Puts(V.Un(F.Read(Ar.Num{kl}, Ar.Num{kh}), F.Areas(Ln.Halves(two), id, alt)), vs), bs) == Some{Me.St{L.Puts(V.Un(X.Sets(Lv.Ents(ws), Ar.Num{gh}, hd), X.Areas(Ln.Halves(two), id, a, ba, fp, g, Lv.Ents(ws))), L.Puts(V.Un(F.Read(Ar.Num{kl}, Ar.Num{kh}), F.Areas(Ln.Halves(two), id, alt)), vs)), cs}} : Maybe<&2, Me.St>}, La.Adopted(cs, two, l, ba, fp, g, kl, kh, gh, e, id, ws)))) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Finish()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(X.Sets(Lv.Ents(ws), Ar.Num{gh}, hd), X.Areas(Ln.Halves(two), id, a, ba, fp, g, Lv.Ents(ws))), L.Puts(V.Un(F.Read(Ar.Num{kl}, Ar.Num{kh}), F.Areas(Ln.Halves(two), id, alt)), vs)), cs}} : Maybe<&2, Me.St>}, La.Adopted(cs, two, l, ba, fp, g, kl, kh, gh, e, id, ws))):
  match h:
    case (+cs, (+run, +ad)):
      (cs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Group.slice(G.Finish()), n, 0, 0, vs, bs), R.Run(G.Adopt(), n, F.Read(Ar.Num{kl}, Ar.Num{kh}), vs, bs, F.Areas(Ln.Halves(two), id, alt)), Some{Me.St{L.Puts(V.Un(X.Sets(Lv.Ents(ws), Ar.Num{gh}, hd), X.Areas(Ln.Halves(two), id, a, ba, fp, g, Lv.Ents(ws))), L.Puts(V.Un(F.Read(Ar.Num{kl}, Ar.Num{kh}), F.Areas(Ln.Halves(two), id, alt)), vs)), cs}}, e1, run), ad))

def takes.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +id: Nat, +a: Nat, +ba: Nat, +fp: Nat, +g: Nat, +kl: U32, +kh: U32, +gh: U32, +hd: U32, +e: U32, +v: Mm.Buffers, +b: Bool, +alt: Nat, +t0: U32, +t1: U32, +ws: Lv.Ones(), +ha1: L.Yes(Nat.is_le(1n, List.length(&2, Lv.One, ws))), +ha8: L.Yes(Nat.is_le(List.length(&2, Lv.One, ws), 8n)), +sm: Sw.Small(two), +fi: Ar.Areas.fine(X.Areas(Ln.Halves(two), id, a, ba, fp, g, Lv.Ents(ws))), +r: L.Room(vs), +fa: Ar.Areas.fine(F.Areas(Ln.Halves(two), id, alt)), +hv: L.Has.all(Vars(two, l, b, alt, fp), vs), +vw: S.View.of(bs, l, two, v), +lf: Li.Le(Nat.add(Nat.double(fp), 4n), Sl.Slice.size(two)), +ep: S.Link.is(v, two, G.At.epoch(), e), +ow: S.Link.is(v, two, G.At.own(), S.Bytes(id)), +mr: S.Control.is(v, G.Reg.base(), U32.add(S.Bytes(ba), 7680)), +rc: S.Note.is(bs, id, 8, S.Bytes(a)), +ct: S.Note.is(bs, a, 0, Gr.U(List.length(&2, Lv.One, ws))), +gg: Lv.Two.at(bs, 1n+a, S.Bytes(g), gh), +hg: S.Note.is(bs, g, 0, hd), +ls: Lv.Lefts.at(ws, bs, 2n+a), +fm: Hp.Ex(U32, x => Hp.Ex(U32, y => Hp.Ex(U32, z => Hp.Ex(U32, w => La.Args.at(v, fp, x, y, z, w))))), +fr: La.Frees(8n, bs, 1n+ba), +va: Lf.Value.at(v, alt, kl, kh), +h6: S.Note.is(bs, id, 6, t0), +h7: S.Note.is(bs, id, 7, t1), +ht: {Bool.pick(U32, b, t1, t0) == 1 : U32}) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Finish()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(X.Sets(Lv.Ents(ws), Ar.Num{gh}, hd), X.Areas(Ln.Halves(two), id, a, ba, fp, g, Lv.Ents(ws))), L.Puts(V.Un(F.Read(Ar.Num{kl}, Ar.Num{kh}), F.Areas(Ln.Halves(two), id, alt)), vs)), cs}} : Maybe<&2, Me.St>}, La.Adopted(cs, two, l, ba, fp, g, kl, kh, gh, e, id, ws))):
  match hv va:
    case Tuple{+c1, (+c2, (+c3, (+c4, (+c5, _))))} Tuple{+v0, +v1}:
      both(vs, bs, two, l, n, id, a, ba, fp, g, kl, kh, gh, hd, e, v, b, alt, t0, t1, ws, reads(vs, bs, two, l, n, id, kl, kh, b, alt, t0, t1, r, fa, (c1, (c2, (c3, (c4, Unit{})))), ((Ln.holds(bs, two, l, Ln.Halves(two), v, 102n, U32.add(S.Bytes(id), 0), Ln.halves(two), sm, vw, (%Equal.sym(U32, U32.add(S.Bytes(id), 0), S.Bytes(id), Lv.bare(S.Bytes(id))) : S.Link.is(v, two, 102, _); ow), {==})), (Lf.note(bs, two, l, id, alt, 6, t0, h6, {==}), (Lf.note(bs, two, l, id, alt, 7, t1, h7, {==}), (Lf.word(bs, two, l, id, alt, v, 0, kl, sm, vw, v0, {==}), (Lf.word(bs, two, l, id, alt, v, 1, kh, sm, vw, v1, {==}), Unit{}))))), ht),
        La.adopt()(L.Puts(V.Un(F.Read(Ar.Num{kl}, Ar.Num{kh}), F.Areas(Ln.Halves(two), id, alt)), vs))(bs)(two)(l)(n)(id)(a)(ba)(fp)(g)(kl)(kh)(gh)(hd)(e)(v)(ws)(ha1)(ha8)(sm)(fi)(L.room.puts(V.Un(F.Read(Ar.Num{kl}, Ar.Num{kh}), F.Areas(Ln.Halves(two), id, alt)), vs, r))(L.looks(V.Un(X.Facts(Ln.Start(l, two), Ar.Num{kl}, Ar.Num{kh}), X.Areas(Ln.Halves(two), id, a, ba, fp, g, Lv.Ents(ws))), V.Un(F.Read(Ar.Num{kl}, Ar.Num{kh}), F.Areas(Ln.Halves(two), id, alt)), vs, r, {==}, (c1, (c2, (c5, ({==}, ({==}, Unit{})))))))(vw)(lf)(ep)(ow)(mr)(rc)(ct)(gg)(hg)(ls)(fm)(fr))

def takes() -> Takes.law():
  +vs => +bs => +two => +l => +n => +id => +a => +ba => +fp => +g => +kl => +kh => +gh => +hd => +e => +v => +b => +alt => +t0 => +t1 => +ws => +ha1 => +ha8 => +sm => +fi => +r => +fa => +hv => +vw => +lf => +ep => +ow => +mr => +rc => +ct => +gg => +hg => +ls => +fm => +fr => +va => +h6 => +h7 => +ht => takes.of(vs, bs, two, l, n, id, a, ba, fp, g, kl, kh, gh, hd, e, v, b, alt, t0, t1, ws, ha1, ha8, sm, fi, r, fa, hv, vw, lf, ep, ow, mr, rc, ct, gg, hg, ls, fm, fr, va, h6, h7, ht)
