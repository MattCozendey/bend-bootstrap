import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as C
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../shelf.bend as Sh
import ../turns.bend as T
import ../solver_spec.bend as Sp
import ./after.bend as Af
import ./solver_check.bend as Ck
import ./solver_whole.bend as Wh
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# The types of the goals
# ======================
#
# What Goals.typed answers is what the core said of each type.


def Behind(ds: List<&2, Bk.Def>, d: Bk.Def) -> List<&2, Bk.Def>:
  List.append(&2, Bk.Def, ds, Con{d, Nil{}})
def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def typed_if(b: Bool, -rest: Unit -> Bool, h: Is(T.Goals.typed.if(b, rest))) -> Sp.And<Is(b), Is(rest(Unit{}))>:
  match b:
    case True{}:
      Sp.And{{==}, h}
    case False{}:
      K.ff(Sp.And<Is(b), Is(rest(Unit{}))>, h)

def one(m: Maybe<&2, Word(8n)>, h: Is(T.Letter.is_one(m))) -> {m == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}:
  match m:
    case Some{+b}:
      Af.one_some(m, h)
    case None{}:
      K.ff({m == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, h)

def takes_ok(+n: Sl.Sizes, +ds: List<&2, Bk.Def>, +d: Bk.Def, +h: Is(T.Core.takes(n, ds, d))) -> L.Found<Behind(ds, d), List.length(&2, Bk.Def, ds)>:
  +j = List.length(&2, Bk.Def, ds)
  +cs = Sl.Commands.whole(n, Behind(ds, d))
  +m = L.Bytes.at(L.Reply.bytes(C.Core.run(Af.Ask(j), V.Core.book(n, Behind(ds, d), C.Core.first()))), 12n)
  L.Found{cs, U32.from_nat(j), 1, 0n, Wh.whole_read(n, Behind(ds, d)),
    (%U32.add_comm(0, U32.from_nat(j)) : {j == U32.to_nat(_) : Nat}; K.eq.nat(j, U32.to_nat(U32.add(0, U32.from_nat(j))), K.and.l(V.Index.fits(j), T.Letter.is_one(m), h))),
    (%Equal.sym(C.Core, L.Core.after(cs, C.Core.first()), V.Core.book(n, Behind(ds, d), C.Core.first()), Ck.book_sent(n, Behind(ds, d), C.Core.first())) :
      {L.Bytes.at(L.Reply.bytes(C.Core.run(Af.Ask(j), _)), 12n) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>};
     one(m, K.and.r(V.Index.fits(j), T.Letter.is_one(m), h)))}

def typed_put(+n: Sl.Sizes, +ds: List<&2, Bk.Def>, +d: Bk.Def, -r: Bool, -P: Data, h: Sp.And<Is(T.Core.takes(n, ds, d)), Is(r)>, go: Is(r) -> P) -> Sp.And<L.Found<Behind(ds, d), List.length(&2, Bk.Def, ds)>, P>:
  match h:
    case Sp.And{a, b}:
      Sp.And{takes_ok(n, ds, d, a), go(b)}

def typed_ok(new: List<&2, Sh.New>, +n: Sl.Sizes, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: Is(T.Goals.typed(new, n, ds, k))) -> Sp.Goals.Typed(ds, k, new):
  match new:
    case Nil{}:
      Unit{}
    case Con{Sh.New{Bk.Def{_, +Q, _, _}, _}, +rest}:
      typed_put(n, ds, T.Goal.type(k, Q), T.Goals.typed(rest, n, ds, k), Sp.Goals.Typed(ds, k, rest), typed_if(T.Core.takes(n, ds, T.Goal.type(k, Q)), u => T.Goals.typed(rest, n, ds, k), h), g => typed_ok(rest, n, ds, k, g))
