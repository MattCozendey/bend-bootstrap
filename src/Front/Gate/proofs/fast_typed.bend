import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../../Solver/Core/proofs/heads_typed.bend as Hd
import ../../../Shared/proofs/split.bend as By

# Order-independent typing transport with heads
# =============================================
#
# Like Solver/Core/proofs/heads_typed.bend, except ds and ds2 need not share def order or extra defs:
# Covers(ds, ds2) only asks that every def in ds has a matching def in ds2 (same name & type, and either
# the same body or a head in ds).

# every def of ds is covered by a def of ds2 (same name & type, same body or head)
def Covers(ds: List<&2, Bk.Def>, ds2: List<&2, Bk.Def>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, T, v, _}, rest}:
      Sigma<&2, &2, Hd.Got<ds2, k, k, T, v>, _ => Covers(rest, ds2)>

def got(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, c: Covers(ds, ds2), +k: Hd.Name(), +n: Hd.Name(), +T: Bk.Term, -v: Bk.Term, -o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> Hd.Got<ds2, k, n, T, v>:
  match ds c:
    case Nil{} _:
      Hd.none_some(Hd.Got<ds2, k, n, T, v>, Bk.Def{n, T, v, o}, eg)
    case Con{Bk.Def{+k1, +T1, +v1, +o1}, +rest} Tuple{g, cr}:
      By.bool.of(Sd.Name.is_eq(k1, k), b => @eg2: {Ev.Book.get.if(b, Bk.Def{k1, T1, v1, o1}, Ev.Book.get(rest, k)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Hd.Got<ds2, k, n, T, v>, eb => eg2 => Hd.same(d => Hd.Got<ds2, k, Hd.Def.name(d), Hd.Def.type(d), Hd.Def.body(d)>, Bk.Def{k1, T1, v1, o1}, Bk.Def{n, T, v, o}, eg2, (%Nr.name.eq(k1, k, eb) : Hd.Got<ds2, _, k1, T1, v1>; g)), eb => eg2 => got(rest, ds2, cr, k, n, T, v, o, eg2))(eg)
def typed(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +c: Covers(ds, ds2), -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>) -> TD.TypedD<ds2, G, t, T>:
  Hd.typed_in(~Covers, ~got, ds, ds2, c, G, t, T, p)
