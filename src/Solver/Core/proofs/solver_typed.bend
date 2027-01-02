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

# The types of the goals
# ======================
#
# What Goals.typed answers is what the core said of each type.

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Behind(ds: List<&2, Bk.Def>, d: Bk.Def) -> List<&2, Bk.Def>:
  List.append(&2, Bk.Def, ds, Con{d, Nil{}})

def typed_ok(new: List<&2, Sh.New>, +n: Sl.Sizes, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: Is(T.Goals.typed(new, n, ds, k))) -> Sp.Goals.Typed(ds, k, new):
  match new:
    case Nil{}:
      Unit{}
    case Con{Sh.New{Bk.Def{_, +Q, _, _}, _}, +rest}:
      {\{Sp.And: +a => b3 => Sp.And{(+j = List.length(&2, Bk.Def, ds); +cs = Sl.Commands.whole(n, Behind(ds, T.Goal.type(k, Q))); +m = L.Bytes.at(L.Reply.bytes(C.Core.run(Af.Ask(j), V.Core.book(n, Behind(ds, T.Goal.type(k, Q)), C.Core.first()))), 12n); L.Found{cs, U32.from_nat(j), 1, 0n, Wh.whole_read(n, Behind(ds, T.Goal.type(k, Q))), (%U32.add_comm(0, U32.from_nat(j)) : {j == U32.to_nat(_) : Nat}; K.eq.nat(j, U32.to_nat(U32.add(0, U32.from_nat(j))), K.and.l(V.Index.fits(j), T.Letter.is_one(m), a))), (%Equal.sym(C.Core, L.Core.after(cs, C.Core.first()), V.Core.book(n, Behind(ds, T.Goal.type(k, Q)), C.Core.first()), Ck.book_sent(n, Behind(ds, T.Goal.type(k, Q)), C.Core.first())) : {L.Bytes.at(L.Reply.bytes(C.Core.run(Af.Ask(j), _)), 12n) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}; By.maybe(Word(8n), m, m2 => @h22: Is(T.Letter.is_one(m2)) -> {m2 == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, h22 => K.ff({None{} == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, h22), +b2 => h22 => Af.one_some(Some{b2}, h22))(K.and.r(V.Index.fits(j), T.Letter.is_one(m), a)))}), typed_ok(rest, n, ds, k, b3)}; \{}} : @h3: Sp.And<Is(T.Core.takes(n, ds, T.Goal.type(k, Q))), Is(T.Goals.typed(rest, n, ds, k))> -> Sp.And<L.Found<Behind(ds, T.Goal.type(k, Q)), List.length(&2, Bk.Def, ds)>, Sp.Goals.Typed(ds, k, rest)>}(By.bool(T.Core.takes(n, ds, T.Goal.type(k, Q)), b => @h2: Is(T.Goals.typed.if(b, u => T.Goals.typed(rest, n, ds, k))) -> Sp.And<Is(b), Is(T.Goals.typed(rest, n, ds, k))>, h2 => Sp.And{{==}, h2}, h2 => K.ff(Sp.And<Is(False{}), Is(T.Goals.typed(rest, n, ds, k))>, h2))(h))
