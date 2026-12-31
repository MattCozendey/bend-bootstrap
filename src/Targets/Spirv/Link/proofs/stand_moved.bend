# The host of a row that stands has the moved program
# ===================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/label_laws.bend as Ll
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocation.bend as Re
import ../spec.bend as Spc
import ./bytes_same.bend as St
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./delta_count.bend as Dc
import ./edit.bend as J
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./fit_order.bend as Fo
import ./fit_sizes.bend as Z
import ./order.bend as Od
import ./patches.bend as Pa
import ./pieces.bend as P
import ./stand_fit.bend as Sf
import ./stand_size.bend as Ss
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

def Ws() -> Data:
  List<&2, U32>

# Labels that agree link the same
# -------------------------------

def label.same(+k: Lc.Name(), +a: Lc.Ops(), +b: Lc.Ops(), +g: Lc.Agree(a, b)) -> {Lk.Label.of(k, Lc.Run(a)) == Lk.Label.of(k, Lc.Run(b)) : U32}:
  Equal.cong(U32, U32, x => Lk.Label.of.if(Sd.Name.is_eq(k, Nt.Name.bool(False{})), 64, u => Lk.Label.of.if(Sd.Name.is_eq(k, Nt.Name.bool(True{})), 65, v => x)), Ll.Num(a, k), Ll.Num(b, k), Ll.number.same(a, b, k, g))

def words.agree(ws: P.Ws(), +ps: Pl.Places, +a: Lc.Ops(), +b: Lc.Ops(), +g: Lc.Agree(a, b)) -> J.Words.agree(ws, ps, ps, Lc.Run(a), Lc.Run(b)):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Cd.Word32.k{_}, +rest}:
      (Unit{}, words.agree(rest, ps, a, b, g))
    case Con{Cd.Word32.label{+k}, +rest}:
      (label.same(k, a, b, g), words.agree(rest, ps, a, b, g))
    case Con{Cd.Word32.high{+k, _}, +rest}:
      (label.same(k, a, b, g), words.agree(rest, ps, a, b, g))
    case Con{Cd.Word32.fn{_}, +rest}:
      ({==}, words.agree(rest, ps, a, b, g))

def link.agree(bs: Fs(), +ps: Pl.Places, +a: Lc.Ops(), +b: Lc.Ops(), +g: Lc.Agree(a, b)) -> {Lk.Bodies.link(bs, ps, Lc.Run(a)) == Lk.Bodies.link(bs, ps, Lc.Run(b)) : Ws()}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      %link.agree(rest, ps, a, b, g) : {Lk.Words.link(ws, ps, Lc.Run(a), Lk.Bodies.link(rest, ps, Lc.Run(a))) == Lk.Words.link(ws, ps, Lc.Run(b), _) : Ws()}
      J.words.link.same(ws, ps, ps, Lc.Run(a), Lc.Run(b), Lk.Bodies.link(rest, ps, Lc.Run(a)), words.agree(ws, ps, a, b, g))

# The code of a row
# -----------------

def Wanted(+bs: Fs()) -> Lb.Labels:
  Lk.Labels.of(Ff.Whole(bs), Lb.Labels.none())

# the labels of the fresh program
def row.wanted(+cs: R.Cells(), +bs: Fs(), +ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs)), +ps: Pl.Places, +xs: Fs()) -> {Lk.Bodies.link(xs, ps, M.Labels(cs)) == Lk.Bodies.link(xs, ps, Wanted(bs)) : Ws()}:
  %Equal.sym(Lb.Labels, M.Labels(cs), Lc.Run(Fo.Ops.of(Sa.Funs(cs), Nil{})), Fo.labels.run(Sa.Funs(cs), Nil{})) : {Lk.Bodies.link(xs, ps, _) == Lk.Bodies.link(xs, ps, Wanted(bs)) : Ws()}
  %Equal.sym(Lb.Labels, Wanted(bs), Lc.Run(Fo.Ops.of(Ff.Whole(bs), Nil{})), Fo.labels.run(Ff.Whole(bs), Nil{})) : {Lk.Bodies.link(xs, ps, Lc.Run(Fo.Ops.of(Sa.Funs(cs), Nil{}))) == Lk.Bodies.link(xs, ps, _) : Ws()}
  link.agree(xs, ps, Fo.Ops.of(Sa.Funs(cs), Nil{}), Fo.Ops.of(Ff.Whole(bs), Nil{}), Fo.agree(Sa.Funs(cs), Ff.Whole(bs), ord))

def Linked(+cs: R.Cells(), +bs: Fs()) -> Ws():
  Lk.Bodies.link(L.Placed(cs), Lk.Bodies.places(L.Placed(cs)), Wanted(bs))

# FACT: the slots with the labels os link to the placed functions with the labels of the fresh program
def slots.linked(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +os: Lc.Ops(), +agree: Lc.Agree(os, Dc.Ops(R.Frags(cs), Nil{})), +bs: Fs(), +ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs))) ->
  {Lk.Bodies.link(J.Slots.bodies(Ed.Places.count(Sa.Slots.places(cs)), 0n, M.Slots(cs)), Sa.Slots.places(cs), Lc.Run(os)) == Linked(cs, bs) : Ws()}:
  +ps = Sa.Slots.places(cs)
  +xs = J.Slots.bodies(Ed.Places.count(ps), 0n, M.Slots(cs))
  K.trans3(Ws(), Lk.Bodies.link(xs, ps, Lc.Run(os)), Lk.Bodies.link(xs, ps, M.Labels(cs)), M.Words(cs), Linked(cs, bs),
    (%Equal.sym(Lb.Labels, M.Labels(cs), Lc.Run(Dc.Ops(R.Frags(cs), Nil{})), Sf.row.labels(cs)) : {Lk.Bodies.link(xs, ps, Lc.Run(os)) == Lk.Bodies.link(xs, ps, _) : Ws()}; link.agree(xs, ps, os, Dc.Ops(R.Frags(cs), Nil{}), agree)),
    M.slots.words(cs, n, g), row.wanted(cs, bs, ord, Lk.Bodies.places(L.Placed(cs)), L.Placed(cs)))

def Code(+cs: R.Cells(), +bs: Fs()) -> Ws():
  K.app(U32, Pa.Header(Lk.Bodies.top(bs, 8n)), Linked(cs, bs))

def code.fits(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +bs: Fs(), +e: {Fl.Room(cs) == True{} : Bool}) -> {Lk.Code.fit.in(Code(cs, bs), Lk.Box.limit(Lk.Box{})) == Some{Code(cs, bs)} : Maybe<&2, Ws()>}:
  +ok : Z.Le(Nat.add(5n, List.length(&2, U32, Linked(cs, bs))), Ss.Lim()) = (%Equal.sym(Nat, List.length(&2, U32, Linked(cs, bs)), Z.Lens(L.Placed(cs)), Z.link.lens(L.Placed(cs), Lk.Bodies.places(L.Placed(cs)), Wanted(bs))) : Z.Le(Nat.add(5n, _), Ss.Lim());
    %Ss.slots.lens(cs, n, g) : Z.Le(Nat.add(5n, _), Ss.Lim()); e)
  Fl.pick.true(Maybe<&2, Ws()>, Nat.is_le(List.length(&2, U32, Code(cs, bs)), U32.to_nat(Lk.Box.limit(Lk.Box{}))), Some{Code(cs, bs)}, None{}, ok)

# FACT: the code of a row that stands is that of a moved program
def row.moved(+cs: R.Cells(), +n: Nat, +g: Sa.Good(cs, n), +os: Lc.Ops(), +agree: Lc.Agree(os, Dc.Ops(R.Frags(cs), Nil{})), +bs: Fs(), +ord: Od.Ord(Sa.Funs(cs), Ff.Whole(bs)), f: Sf.Front<cs, bs>, +e: {Fl.Room(cs) == True{} : Bool}, +actual: Re.Bytes(),
  +ea: {actual == Spc.Code.bytes.box(Lk.Box{}, Pa.Code(Lk.Bodies.top(bs, 8n), Sa.Slots.places(cs), M.Slots(cs), Lc.Run(os))) : Re.Bytes()}) -> Re.Moved(Fl.Top(bs), Fl.Tail(bs), actual):
  match f:
    case Sf.Front{+w, +p, +rest, +ec, +more}:
      +us : R.Cells() = Con{Tc.Held(0n, w, p, Fl.Boot(bs)), rest}
      (Sa.Funs(rest), (Od.sym(Sa.Funs(rest), Fl.Tail(bs), more), (Sa.Gaps(cs), (L.Placed(cs), (
        (%Equal.cong(R.Cells(), Fs(), x => Sa.Funs(x), cs, us, ec) : {L.Placed(cs) == Re.Bodies.pad(_, Sa.Gaps(cs)) : Fs()}; Sa.placed.pad(cs)), (Code(cs, bs), (
          {==}, (code.fits(cs, n, g, bs, e),
            Equal.trans(Re.Bytes(), actual, Spc.Code.bytes.box(Lk.Box{}, Code(cs, bs)), C.Code.bytes.box(Lk.Box{}, Code(cs, bs)),
              (%slots.linked(cs, n, g, os, agree, bs, ord) : {actual == Spc.Code.bytes.box(Lk.Box{}, K.app(U32, Pa.Header(Lk.Bodies.top(bs, 8n)), _)) : Re.Bytes()}; ea), St.code.bytes.box.same(Lk.Box{}, Code(cs, bs)))))))))))
