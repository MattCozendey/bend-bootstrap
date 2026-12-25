import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/proof.bend as Np
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../edit.bend as E
import ./edit_refs.bend as R

# A change leaves the defs of other names as they are
# ===================================================

def Defs() -> Data:
  List<&2, Bk.Def>

def World() -> Data:
  List<&2, Bk.Term>

def Fits(open: R.Names(), w: World()) -> Data:
  {List.length(&2, Bk.Term, w) == List.length(&2, R.Name(), open) : Nat}

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def fits_pred(-open: R.Names(), -w: World(), e: {1n+List.length(&2, Bk.Term, w) == 1n+List.length(&2, R.Name(), open) : Nat}) -> Fits(open, w):
  Equal.cong(Nat, Nat, pred, 1n+List.length(&2, Bk.Term, w), 1n+List.length(&2, R.Name(), open), e)

def zero_succ(-G: Type, -n: Nat, e: {0n == 1n+n : Nat}) -> G:
  K.ff(G, Equal.sym(Bool, True{}, False{}, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 0n, 1n+n, e)))

def succ_zero(-G: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> G:
  zero_succ(G, n, Equal.sym(Nat, 1n+n, 0n, e))

# The bodies
# ----------

# the world after a change of the def n, that is a hole with the body x then, or is not
def After(is_open: Bool, open: R.Names(), w: World(), +n: R.Name(), x: Bk.Term) -> World():
  match is_open:
    case True{}:
      List.append(&2, Bk.Term, E.World.drop(open, w, n), [x])
    case False{}:
      E.World.drop(open, w, n)

def fits_drop_step(b: Bool, -j: R.Name(), -x: Bk.Term, -open: R.Names(), -w: World(), e: Fits(open, w)) -> Fits(Sl.Names.drop.if(b, j, open), E.World.drop.if(b, x, w)):
  match b:
    case True{}:
      e
    case False{}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Bk.Term, w), List.length(&2, R.Name(), open), e)

def fits_drop(open: R.Names(), w: World(), +n: R.Name(), e: Fits(open, w)) -> Fits(Sl.Names.drop(open, n), E.World.drop(open, w, n)):
  match open w:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{x, xs}:
      succ_zero(Fits(Nil{}, E.World.drop(Nil{}, Con{x, xs}, n)), List.length(&2, Bk.Term, xs), e)
    case Con{+j, +more} Nil{}:
      zero_succ(Fits(Sl.Names.drop(Con{j, more}, n), E.World.drop(Con{j, more}, Nil{}, n)), List.length(&2, R.Name(), more), e)
    case Con{+j, +more} Con{+x, +xs}:
      fits_drop_step(Sd.Name.is_eq(j, n), j, x, Sl.Names.drop(more, n), E.World.drop(more, xs, n), fits_drop(more, xs, n, fits_pred(more, xs, e)))

def fits_end(open: R.Names(), w: World(), -n: R.Name(), -x: Bk.Term, e: Fits(open, w)) -> Fits(List.append(&2, R.Name(), open, [n]), List.append(&2, Bk.Term, w, [x])):
  match open w:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      succ_zero(Fits([n], List.append(&2, Bk.Term, Con{y, ys}, [x])), List.length(&2, Bk.Term, ys), e)
    case Con{+j, +more} Nil{}:
      zero_succ(Fits(List.append(&2, R.Name(), Con{j, more}, [n]), [x]), List.length(&2, R.Name(), more), e)
    case Con{+j, +more} Con{+y, +ys}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Bk.Term, List.append(&2, Bk.Term, ys, [x])), List.length(&2, R.Name(), List.append(&2, R.Name(), more, [n])), fits_end(more, ys, n, x, fits_pred(more, ys, e)))

def fits_after(is_open: Bool, +open: R.Names(), +w: World(), +n: R.Name(), -x: Bk.Term, e: Fits(open, w)) -> Fits(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)):
  match is_open:
    case True{}:
      fits_end(Sl.Names.drop(open, n), E.World.drop(open, w, n), n, x, fits_drop(open, w, n, e))
    case False{}:
      fits_drop(open, w, n, e)

def body_cong(b: Bool, -x: Bk.Term, -y: Bk.Term, -z: Bk.Term, e: {y == z : Bk.Term}) -> {D.World.body.if(b, x, y) == D.World.body.if(b, x, z) : Bk.Term}:
  %e : {D.World.body.if(b, x, y) == D.World.body.if(b, x, _) : Bk.Term}
  {==}

def body_drop_step(b: Bool, +j: R.Name(), +x: Bk.Term, +open: R.Names(), +w: World(), +n: R.Name(), +k: R.Name(), +v: Bk.Term, -r: Bk.Term, eb: {Sd.Name.is_eq(j, n) == b : Bool}, ne: {Sd.Name.is_eq(n, k) == False{} : Bool},
  ih: {D.World.body(open, w, k, v) == r : Bk.Term}) -> {D.World.body(Sl.Names.drop.if(b, j, open), E.World.drop.if(b, x, w), k, v) == D.World.body.if(Sd.Name.is_eq(j, k), x, r) : Bk.Term}:
  match b:
    case True{}:
      %Equal.sym(R.Name(), j, n, Np.name.eq(j, n, eb)) : {D.World.body(open, w, k, v) == D.World.body.if(Sd.Name.is_eq(_, k), x, r) : Bk.Term}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, ne) : {D.World.body(open, w, k, v) == D.World.body.if(_, x, r) : Bk.Term}
      ih
    case False{}:
      body_cong(Sd.Name.is_eq(j, k), x, D.World.body(open, w, k, v), r, ih)

def no_world(open: R.Names(), -k: R.Name(), +v: Bk.Term) -> {D.World.body(open, Nil{}, k, v) == v : Bk.Term}:
  match open:
    case Nil{}:
      {==}
    case Con{j, more}:
      {==}

def body_drop(open: R.Names(), w: World(), +n: R.Name(), +k: R.Name(), +v: Bk.Term, +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> {D.World.body(Sl.Names.drop(open, n), E.World.drop(open, w, n), k, v) == D.World.body(open, w, k, v) : Bk.Term}:
  match open w:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{x, xs}:
      {==}
    case Con{+j, +more} Nil{}:
      no_world(Sl.Names.drop(Con{j, more}, n), k, v)
    case Con{+j, +more} Con{+x, +xs}:
      body_drop_step(Sd.Name.is_eq(j, n), j, x, Sl.Names.drop(more, n), E.World.drop(more, xs, n), n, k, v, D.World.body(more, xs, k, v), {==}, ne, body_drop(more, xs, n, k, v, ne))

def body_end(open: R.Names(), w: World(), +n: R.Name(), +x: Bk.Term, +k: R.Name(), +v: Bk.Term, +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, e: Fits(open, w)) ->
  {D.World.body(List.append(&2, R.Name(), open, [n]), List.append(&2, Bk.Term, w, [x]), k, v) == D.World.body(open, w, k, v) : Bk.Term}:
  match open w:
    case Nil{} Nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, ne) : {D.World.body.if(_, x, v) == v : Bk.Term}
      {==}
    case Nil{} Con{+y, +ys}:
      succ_zero({D.World.body([n], List.append(&2, Bk.Term, Con{y, ys}, [x]), k, v) == v : Bk.Term}, List.length(&2, Bk.Term, ys), e)
    case Con{+j, +more} Nil{}:
      zero_succ({D.World.body(List.append(&2, R.Name(), Con{j, more}, [n]), [x], k, v) == v : Bk.Term}, List.length(&2, R.Name(), more), e)
    case Con{+j, +more} Con{+y, +ys}:
      body_cong(Sd.Name.is_eq(j, k), y, D.World.body(List.append(&2, R.Name(), more, [n]), List.append(&2, Bk.Term, ys, [x]), k, v), D.World.body(more, ys, k, v), body_end(more, ys, n, x, k, v, ne, fits_pred(more, ys, e)))

# a def of another name has the same body after the change
def body_after(is_open: Bool, +open: R.Names(), +w: World(), +n: R.Name(), +x: Bk.Term, +k: R.Name(), +v: Bk.Term, +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, e: Fits(open, w)) ->
  {D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), k, v) == D.World.body(open, w, k, v) : Bk.Term}:
  match is_open:
    case True{}:
      %body_drop(open, w, n, k, v, ne) : {D.World.body(List.append(&2, R.Name(), Sl.Names.drop(open, n), [n]), List.append(&2, Bk.Term, E.World.drop(open, w, n), [x]), k, v) == _ : Bk.Term}
      body_end(Sl.Names.drop(open, n), E.World.drop(open, w, n), n, x, k, v, ne, fits_drop(open, w, n, e))
    case False{}:
      body_drop(open, w, n, k, v, ne)

# The defs
# --------

# two names, of which only the second one is in ks
def apart(b: Bool, +ks: R.Names(), +n: R.Name(), +k: R.Name(), hn: {Th.Names.has(ks, n) == False{} : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool}, eb: {Sd.Name.is_eq(n, k) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      %hk : {_ == False{} : Bool}
      %Np.name.eq(n, k, eb) : {Th.Names.has(ks, _) == False{} : Bool}
      hn
    case False{}:
      {==}

# one def of both books
def cell(b: Bool, is_open: Bool, +open: R.Names(), +w: World(), +n: R.Name(), +x: Bk.Term, +ks: R.Names(), +k: R.Name(), -T: Bk.Term, +v: Bk.Term, -o: Bool, -a: Defs(), -r: Defs(), hn: {Th.Names.has(ks, n) == False{} : Bool}, e: Fits(open, w),
  eb: {Th.Names.has(ks, k) == b : Bool}, ih: {a == r : List<&2, Bk.Def>}) ->
  {D.Defs.keep.if(b, Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), k, v), o}, a) == D.Defs.keep.if(b, Bk.Def{k, T, D.World.body(open, w, k, v), o}, r) : List<&2, Bk.Def>}:
  match b:
    case True{}:
      %ih : {Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), k, v), o}, a} == Con{Bk.Def{k, T, D.World.body(open, w, k, v), o}, _} : List<&2, Bk.Def>}
      %body_after(is_open, open, w, n, x, k, v, apart(Sd.Name.is_eq(n, k), ks, n, k, hn, eb, {==}), e) :
        {Con{Bk.Def{k, T, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), k, v), o}, a} == Con{Bk.Def{k, T, _, o}, a} : List<&2, Bk.Def>}
      {==}
    case False{}:
      ih

# the kept defs of ds after the change, and before
def Same(is_open: Bool, +open: R.Names(), +w: World(), +n: R.Name(), +x: Bk.Term, +ks: R.Names(), after: Defs(), ds: Defs()) -> Data:
  {D.Defs.keep(D.Defs.fill(after, Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks) == D.Defs.keep(D.Defs.fill(ds, open, w), ks) : List<&2, Bk.Def>}

def same_all(ds: Defs(), +is_open: Bool, +open: R.Names(), +w: World(), +n: R.Name(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) -> Same(is_open, open, w, n, x, ks, ds, ds):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      cell(Th.Names.has(ks, k), is_open, open, w, n, x, ks, k, T, v, o, D.Defs.keep(D.Defs.fill(rest, Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, e, {==},
        same_all(rest, is_open, open, w, n, x, ks, hn, e))

# a def of the name n is not kept
def gone_l(+ks: R.Names(), +n: R.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -a: Defs(), -r: Defs(), hn: {Th.Names.has(ks, n) == False{} : Bool}, ih: {a == r : List<&2, Bk.Def>}) -> {D.Defs.keep.if(Th.Names.has(ks, n), Bk.Def{n, T, v, o}, a) == r : List<&2, Bk.Def>}:
  %Equal.sym(Bool, Th.Names.has(ks, n), False{}, hn) : {D.Defs.keep.if(_, Bk.Def{n, T, v, o}, a) == r : List<&2, Bk.Def>}
  ih

def gone_r(+ks: R.Names(), +n: R.Name(), +k: R.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -a: Defs(), -r: Defs(), hn: {Th.Names.has(ks, n) == False{} : Bool}, eq: {k == n : R.Name()}, ih: {a == r : List<&2, Bk.Def>}) -> {a == D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, r) : List<&2, Bk.Def>}:
  %Equal.sym(R.Name(), k, n, eq) : {a == D.Defs.keep.if(Th.Names.has(ks, _), Bk.Def{k, T, v, o}, r) : List<&2, Bk.Def>}
  %Equal.sym(Bool, Th.Names.has(ks, n), False{}, hn) : {a == D.Defs.keep.if(_, Bk.Def{k, T, v, o}, r) : List<&2, Bk.Def>}
  ih

def swap_step(b: Bool, +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +is_open: Bool, +open: R.Names(), +w: World(), +x: Bk.Term, +ks: R.Names(),
  +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w), eb: {Sd.Name.is_eq(k, n) == b : Bool}, ih: Same(is_open, open, w, n, x, ks, Old.Defs.swap(rest, Bk.Def{n, Tn, vn, on}), rest)) ->
  Same(is_open, open, w, n, x, ks, Old.Defs.put.if(b, Bk.Def{n, Tn, vn, on}, Bk.Def{k, T, v, o}, u => Old.Defs.swap(rest, Bk.Def{n, Tn, vn, on}), rest), Con{Bk.Def{k, T, v, o}, rest}):
  match b:
    case True{}:
      +new = D.Defs.keep(D.Defs.fill(rest, Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks)
      +old = D.Defs.keep(D.Defs.fill(rest, open, w), ks)
      gone_l(ks, n, Tn, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), n, vn), on, new, D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, D.World.body(open, w, k, v), o}, old), hn,
        gone_r(ks, n, k, T, D.World.body(open, w, k, v), o, new, old, hn, Np.name.eq(k, n, eb), same_all(rest, is_open, open, w, n, x, ks, hn, e)))
    case False{}:
      cell(Th.Names.has(ks, k), is_open, open, w, n, x, ks, k, T, v, o, D.Defs.keep(D.Defs.fill(Old.Defs.swap(rest, Bk.Def{n, Tn, vn, on}), Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, e, {==}, ih)

def same_swap(ds: Defs(), +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +is_open: Bool, +open: R.Names(), +w: World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) ->
  Same(is_open, open, w, n, x, ks, Old.Defs.swap(ds, Bk.Def{n, Tn, vn, on}), ds):
  match ds:
    case Nil{}:
      gone_l(ks, n, Tn, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), n, vn), on, Nil{}, Nil{}, hn, {==})
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      swap_step(Sd.Name.is_eq(k, n), n, Tn, vn, on, k, T, v, o, rest, is_open, open, w, x, ks, hn, e, {==}, same_swap(rest, n, Tn, vn, on, is_open, open, w, x, ks, hn, e))

def same_add(ds: Defs(), +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +is_open: Bool, +open: R.Names(), +w: World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) ->
  Same(is_open, open, w, n, x, ks, Old.Defs.add(ds, Bk.Def{n, Tn, vn, on}), ds):
  match ds:
    case Nil{}:
      gone_l(ks, n, Tn, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), n, vn), on, Nil{}, Nil{}, hn, {==})
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      cell(Th.Names.has(ks, k), is_open, open, w, n, x, ks, k, T, v, o, D.Defs.keep(D.Defs.fill(Old.Defs.add(rest, Bk.Def{n, Tn, vn, on}), Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, e, {==},
        same_add(rest, n, Tn, vn, on, is_open, open, w, x, ks, hn, e))

def same_put(twice: Bool, +ds: Defs(), +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +is_open: Bool, +open: R.Names(), +w: World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) ->
  Same(is_open, open, w, n, x, ks, Old.Defs.put.at(twice, ds, Bk.Def{n, Tn, vn, on}), ds):
  match twice:
    case True{}:
      same_add(ds, n, Tn, vn, on, is_open, open, w, x, ks, hn, e)
    case False{}:
      same_swap(ds, n, Tn, vn, on, is_open, open, w, x, ks, hn, e)

def drop_step(b: Bool, +n: R.Name(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +open: R.Names(), +w: World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w),
  eb: {Sd.Name.is_eq(n, k) == b : Bool}, ih: Same(False{}, open, w, n, x, ks, Sl.Defs.drop(rest, [n]), rest)) ->
  Same(False{}, open, w, n, x, ks, Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{k, T, v, o}, Sl.Defs.drop(rest, [n])), Con{Bk.Def{k, T, v, o}, rest}):
  match b:
    case True{}:
      gone_r(ks, n, k, T, D.World.body(open, w, k, v), o, D.Defs.keep(D.Defs.fill(Sl.Defs.drop(rest, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, Equal.sym(R.Name(), n, k, Np.name.eq(n, k, eb)), ih)
    case False{}:
      cell(Th.Names.has(ks, k), False{}, open, w, n, x, ks, k, T, v, o, D.Defs.keep(D.Defs.fill(Sl.Defs.drop(rest, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, e, {==}, ih)

def same_drop(ds: Defs(), +n: R.Name(), +open: R.Names(), +w: World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) -> Same(False{}, open, w, n, x, ks, Sl.Defs.drop(ds, [n]), ds):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      drop_step(Sd.Name.is_eq(n, k), n, k, T, v, o, rest, open, w, x, ks, hn, e, {==}, same_drop(rest, n, open, w, x, ks, hn, e))

# The change
# ----------

# after the change, in its world, the defs of the names ks are what they were
def change_keep(+i: S.Instance, +w: World(), change: Sl.Change, +ks: R.Names(), hn: {Th.Names.has(ks, Sl.Change.name(change)) == False{} : Bool}, e: Fits(Sl.Instance.open(i), w)) ->
  {D.Defs.keep(D.Instance.fill(Sl.Instance.change(i, change), E.World.change(change, Sl.Instance.open(i), w)), ks) == D.Defs.keep(D.Instance.fill(i, w), ks) : List<&2, Bk.Def>}:
  match i change:
    case S.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, True{}}:
      same_put(Nat.is_gt(Old.Defs.count(ds, n), 1n), ds, n, T, v, o, True{}, open, w, v, ks, hn, e)
    case S.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, False{}}:
      same_put(Nat.is_gt(Old.Defs.count(ds, n), 1n), ds, n, T, v, o, False{}, open, w, v, ks, hn, e)
    case S.Instance{+ds, +open} Sl.Change.drop{+n}:
      same_drop(ds, n, open, w, Bk.Term.Efq{}, ks, hn, e)

# the new world has a body for each hole
def change_fits(i: S.Instance, +w: World(), change: Sl.Change, e: Fits(Sl.Instance.open(i), w)) -> Fits(Sl.Instance.open(Sl.Instance.change(i, change)), E.World.change(change, Sl.Instance.open(i), w)):
  match i change:
    case S.Instance{ds, +open} Sl.Change.put{Bk.Def{+n, T, +v, o}, True{}}:
      fits_after(True{}, open, w, n, v, e)
    case S.Instance{ds, +open} Sl.Change.put{Bk.Def{+n, T, +v, o}, False{}}:
      fits_after(False{}, open, w, n, v, e)
    case S.Instance{ds, +open} Sl.Change.drop{+n}:
      fits_drop(open, w, n, e)
