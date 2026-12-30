import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../edit.bend as E
import ./edit_refs.bend as R
import ./ctx.bend as Ctx

# A change leaves the defs of other names as they are
# ===================================================

def Fits(open: R.Names(), w: Ctx.World()) -> Data:
  {List.length(&2, Bk.Term, w) == List.length(&2, R.Name(), open) : Nat}

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def fits_pred(-open: R.Names(), -w: Ctx.World(), e: {1n+List.length(&2, Bk.Term, w) == 1n+List.length(&2, R.Name(), open) : Nat}) -> Fits(open, w):
  Equal.cong(Nat, Nat, pred, 1n+List.length(&2, Bk.Term, w), 1n+List.length(&2, R.Name(), open), e)

def zero_succ(-G: Type, -n: Nat, e: {0n == 1n+n : Nat}) -> G:
  K.ff(G, Equal.sym(Bool, True{}, False{}, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 0n, 1n+n, e)))

def succ_zero(-G: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> G:
  zero_succ(G, n, Equal.sym(Nat, 1n+n, 0n, e))

# The bodies
# ----------

# the world after a change of the def n, that is a hole with the body x then, or is not
def After(is_open: Bool, open: R.Names(), w: Ctx.World(), +n: R.Name(), x: Bk.Term) -> Ctx.World():
  match is_open:
    case True{}:
      List.append(&2, Bk.Term, E.World.drop(open, w, n), [x])
    case False{}:
      E.World.drop(open, w, n)

def fits_drop_step(b: Bool, -j: R.Name(), -x: Bk.Term, -open: R.Names(), -w: Ctx.World(), e: Fits(open, w)) -> Fits(Sl.Names.drop.if(b, j, open), E.World.drop.if(b, x, w)):
  match b:
    case True{}:
      e
    case False{}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Bk.Term, w), List.length(&2, R.Name(), open), e)

def fits_drop(open: R.Names(), w: Ctx.World(), +n: R.Name(), e: Fits(open, w)) -> Fits(Sl.Names.drop(open, n), E.World.drop(open, w, n)):
  match open w:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{x, xs}:
      succ_zero(Fits(Nil{}, E.World.drop(Nil{}, Con{x, xs}, n)), List.length(&2, Bk.Term, xs), e)
    case Con{+j, +more} Nil{}:
      zero_succ(Fits(Sl.Names.drop(Con{j, more}, n), E.World.drop(Con{j, more}, Nil{}, n)), List.length(&2, R.Name(), more), e)
    case Con{+j, +more} Con{+x, +xs}:
      fits_drop_step(Sd.Name.is_eq(j, n), j, x, Sl.Names.drop(more, n), E.World.drop(more, xs, n), fits_drop(more, xs, n, fits_pred(more, xs, e)))

def fits_end(open: R.Names(), w: Ctx.World(), -n: R.Name(), -x: Bk.Term, e: Fits(open, w)) -> Fits(List.append(&2, R.Name(), open, [n]), List.append(&2, Bk.Term, w, [x])):
  match open w:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      succ_zero(Fits([n], List.append(&2, Bk.Term, Con{y, ys}, [x])), List.length(&2, Bk.Term, ys), e)
    case Con{+j, +more} Nil{}:
      zero_succ(Fits(List.append(&2, R.Name(), Con{j, more}, [n]), [x]), List.length(&2, R.Name(), more), e)
    case Con{+j, +more} Con{+y, +ys}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Bk.Term, List.append(&2, Bk.Term, ys, [x])), List.length(&2, R.Name(), List.append(&2, R.Name(), more, [n])), fits_end(more, ys, n, x, fits_pred(more, ys, e)))

def fits_after(is_open: Bool, +open: R.Names(), +w: Ctx.World(), +n: R.Name(), -x: Bk.Term, e: Fits(open, w)) -> Fits(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)):
  match is_open:
    case True{}:
      fits_end(Sl.Names.drop(open, n), E.World.drop(open, w, n), n, x, fits_drop(open, w, n, e))
    case False{}:
      fits_drop(open, w, n, e)

def body_cong(b: Bool, -x: Bk.Term, -y: Bk.Term, -z: Bk.Term, e: {y == z : Bk.Term}) -> {D.World.body.if(b, x, y) == D.World.body.if(b, x, z) : Bk.Term}:
  %e : {D.World.body.if(b, x, y) == D.World.body.if(b, x, _) : Bk.Term}
  {==}

def body_drop_step(b: Bool, +j: R.Name(), +x: Bk.Term, +open: R.Names(), +w: Ctx.World(), +n: R.Name(), +k: R.Name(), +v: Bk.Term, -r: Bk.Term, eb: {Sd.Name.is_eq(j, n) == b : Bool}, ne: {Sd.Name.is_eq(n, k) == False{} : Bool},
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

def body_drop(open: R.Names(), w: Ctx.World(), +n: R.Name(), +k: R.Name(), +v: Bk.Term, +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> {D.World.body(Sl.Names.drop(open, n), E.World.drop(open, w, n), k, v) == D.World.body(open, w, k, v) : Bk.Term}:
  match open w:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{x, xs}:
      {==}
    case Con{+j, +more} Nil{}:
      no_world(Sl.Names.drop(Con{j, more}, n), k, v)
    case Con{+j, +more} Con{+x, +xs}:
      body_drop_step(Sd.Name.is_eq(j, n), j, x, Sl.Names.drop(more, n), E.World.drop(more, xs, n), n, k, v, D.World.body(more, xs, k, v), {==}, ne, body_drop(more, xs, n, k, v, ne))

def body_end(open: R.Names(), w: Ctx.World(), +n: R.Name(), +x: Bk.Term, +k: R.Name(), +v: Bk.Term, +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, e: Fits(open, w)) ->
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
def body_after(is_open: Bool, +open: R.Names(), +w: Ctx.World(), +n: R.Name(), +x: Bk.Term, +k: R.Name(), +v: Bk.Term, +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, e: Fits(open, w)) ->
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
def cell(b: Bool, is_open: Bool, +open: R.Names(), +w: Ctx.World(), +n: R.Name(), +x: Bk.Term, +ks: R.Names(), +k: R.Name(), -T: Bk.Term, +v: Bk.Term, -o: Bool, -a: Ctx.Defs(), -r: Ctx.Defs(), hn: {Th.Names.has(ks, n) == False{} : Bool}, e: Fits(open, w),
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
def Same(is_open: Bool, +open: R.Names(), +w: Ctx.World(), +n: R.Name(), +x: Bk.Term, +ks: R.Names(), after: Ctx.Defs(), ds: Ctx.Defs()) -> Data:
  {D.Defs.keep(D.Defs.fill(after, Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks) == D.Defs.keep(D.Defs.fill(ds, open, w), ks) : List<&2, Bk.Def>}

def same_all(ds: Ctx.Defs(), +is_open: Bool, +open: R.Names(), +w: Ctx.World(), +n: R.Name(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) -> Same(is_open, open, w, n, x, ks, ds, ds):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      cell(Th.Names.has(ks, k), is_open, open, w, n, x, ks, k, T, v, o, D.Defs.keep(D.Defs.fill(rest, Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, e, {==},
        same_all(rest, is_open, open, w, n, x, ks, hn, e))

# a def of the name n is not kept
def gone_l(+ks: R.Names(), +n: R.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -a: Ctx.Defs(), -r: Ctx.Defs(), hn: {Th.Names.has(ks, n) == False{} : Bool}, ih: {a == r : List<&2, Bk.Def>}) -> {D.Defs.keep.if(Th.Names.has(ks, n), Bk.Def{n, T, v, o}, a) == r : List<&2, Bk.Def>}:
  %Equal.sym(Bool, Th.Names.has(ks, n), False{}, hn) : {D.Defs.keep.if(_, Bk.Def{n, T, v, o}, a) == r : List<&2, Bk.Def>}
  ih

def gone_r(+ks: R.Names(), +n: R.Name(), +k: R.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -a: Ctx.Defs(), -r: Ctx.Defs(), hn: {Th.Names.has(ks, n) == False{} : Bool}, eq: {k == n : R.Name()}, ih: {a == r : List<&2, Bk.Def>}) -> {a == D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, r) : List<&2, Bk.Def>}:
  %Equal.sym(R.Name(), k, n, eq) : {a == D.Defs.keep.if(Th.Names.has(ks, _), Bk.Def{k, T, v, o}, r) : List<&2, Bk.Def>}
  %Equal.sym(Bool, Th.Names.has(ks, n), False{}, hn) : {a == D.Defs.keep.if(_, Bk.Def{k, T, v, o}, r) : List<&2, Bk.Def>}
  ih

def swap_step(b: Bool, +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ctx.Defs(), +is_open: Bool, +open: R.Names(), +w: Ctx.World(), +x: Bk.Term, +ks: R.Names(),
  +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w), eb: {Sd.Name.is_eq(k, n) == b : Bool}, ih: Same(is_open, open, w, n, x, ks, Sl.Defs.swap(rest, Bk.Def{n, Tn, vn, on}), rest)) ->
  Same(is_open, open, w, n, x, ks, Sl.Defs.put.if(b, Bk.Def{n, Tn, vn, on}, Bk.Def{k, T, v, o}, u => Sl.Defs.swap(rest, Bk.Def{n, Tn, vn, on}), rest), Con{Bk.Def{k, T, v, o}, rest}):
  match b:
    case True{}:
      +new = D.Defs.keep(D.Defs.fill(rest, Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks)
      +old = D.Defs.keep(D.Defs.fill(rest, open, w), ks)
      gone_l(ks, n, Tn, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), n, vn), on, new, D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, D.World.body(open, w, k, v), o}, old), hn,
        gone_r(ks, n, k, T, D.World.body(open, w, k, v), o, new, old, hn, Np.name.eq(k, n, eb), same_all(rest, is_open, open, w, n, x, ks, hn, e)))
    case False{}:
      cell(Th.Names.has(ks, k), is_open, open, w, n, x, ks, k, T, v, o, D.Defs.keep(D.Defs.fill(Sl.Defs.swap(rest, Bk.Def{n, Tn, vn, on}), Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, e, {==}, ih)

def same_swap(ds: Ctx.Defs(), +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +is_open: Bool, +open: R.Names(), +w: Ctx.World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) ->
  Same(is_open, open, w, n, x, ks, Sl.Defs.swap(ds, Bk.Def{n, Tn, vn, on}), ds):
  match ds:
    case Nil{}:
      gone_l(ks, n, Tn, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), n, vn), on, Nil{}, Nil{}, hn, {==})
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      swap_step(Sd.Name.is_eq(k, n), n, Tn, vn, on, k, T, v, o, rest, is_open, open, w, x, ks, hn, e, {==}, same_swap(rest, n, Tn, vn, on, is_open, open, w, x, ks, hn, e))

def same_add(ds: Ctx.Defs(), +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +is_open: Bool, +open: R.Names(), +w: Ctx.World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) ->
  Same(is_open, open, w, n, x, ks, Sl.Defs.add(ds, Bk.Def{n, Tn, vn, on}), ds):
  match ds:
    case Nil{}:
      gone_l(ks, n, Tn, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), n, vn), on, Nil{}, Nil{}, hn, {==})
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      cell(Th.Names.has(ks, k), is_open, open, w, n, x, ks, k, T, v, o, D.Defs.keep(D.Defs.fill(Sl.Defs.add(rest, Bk.Def{n, Tn, vn, on}), Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, e, {==},
        same_add(rest, n, Tn, vn, on, is_open, open, w, x, ks, hn, e))

def same_put(twice: Bool, +ds: Ctx.Defs(), +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +is_open: Bool, +open: R.Names(), +w: Ctx.World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) ->
  Same(is_open, open, w, n, x, ks, Sl.Defs.put.at(twice, ds, Bk.Def{n, Tn, vn, on}), ds):
  match twice:
    case True{}:
      same_add(ds, n, Tn, vn, on, is_open, open, w, x, ks, hn, e)
    case False{}:
      same_swap(ds, n, Tn, vn, on, is_open, open, w, x, ks, hn, e)

def before_step(b: Bool, +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ctx.Defs(), +at: R.Name(), +is_open: Bool, +open: R.Names(), +w: Ctx.World(), +x: Bk.Term, +ks: R.Names(),
  +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w), ih: Same(is_open, open, w, n, x, ks, Sl.Defs.before(rest, Bk.Def{n, Tn, vn, on}, at), rest)) ->
  Same(is_open, open, w, n, x, ks, Sl.Defs.before.if(b, Bk.Def{n, Tn, vn, on}, Bk.Def{k, T, v, o}, u => Sl.Defs.before(rest, Bk.Def{n, Tn, vn, on}, at), rest), Con{Bk.Def{k, T, v, o}, rest}):
  match b:
    case True{}:
      +old = {Con{Bk.Def{k, T, v, o}, rest} : Ctx.Defs()}
      gone_l(ks, n, Tn, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), n, vn), on, D.Defs.keep(D.Defs.fill(old, Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks), D.Defs.keep(D.Defs.fill(old, open, w), ks), hn,
        same_all(old, is_open, open, w, n, x, ks, hn, e))
    case False{}:
      cell(Th.Names.has(ks, k), is_open, open, w, n, x, ks, k, T, v, o, D.Defs.keep(D.Defs.fill(Sl.Defs.before(rest, Bk.Def{n, Tn, vn, on}, at), Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, e, {==}, ih)

def same_before(ds: Ctx.Defs(), +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +at: R.Name(), +is_open: Bool, +open: R.Names(), +w: Ctx.World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) ->
  Same(is_open, open, w, n, x, ks, Sl.Defs.before(ds, Bk.Def{n, Tn, vn, on}, at), ds):
  match ds:
    case Nil{}:
      gone_l(ks, n, Tn, D.World.body(Sl.Names.put(open, n, is_open), After(is_open, open, w, n, x), n, vn), on, Nil{}, Nil{}, hn, {==})
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      before_step(Sd.Name.is_eq(k, at), n, Tn, vn, on, k, T, v, o, rest, at, is_open, open, w, x, ks, hn, e, same_before(rest, n, Tn, vn, on, at, is_open, open, w, x, ks, hn, e))

def same_insert(there: Nat, +ds: Ctx.Defs(), +n: R.Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +at: R.Name(), +is_open: Bool, +open: R.Names(), +w: Ctx.World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) ->
  Same(is_open, open, w, n, x, ks, Sl.Defs.insert(there, ds, Bk.Def{n, Tn, vn, on}, at), ds):
  match there:
    case 0n:
      same_before(ds, n, Tn, vn, on, at, is_open, open, w, x, ks, hn, e)
    case 1n+_:
      same_put(Nat.is_gt(Sl.Defs.count(ds, n), 1n), ds, n, Tn, vn, on, is_open, open, w, x, ks, hn, e)

def drop_step(b: Bool, +n: R.Name(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ctx.Defs(), +open: R.Names(), +w: Ctx.World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w),
  eb: {Sd.Name.is_eq(n, k) == b : Bool}, ih: Same(False{}, open, w, n, x, ks, Sl.Defs.drop(rest, [n]), rest)) ->
  Same(False{}, open, w, n, x, ks, Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{k, T, v, o}, Sl.Defs.drop(rest, [n])), Con{Bk.Def{k, T, v, o}, rest}):
  match b:
    case True{}:
      gone_r(ks, n, k, T, D.World.body(open, w, k, v), o, D.Defs.keep(D.Defs.fill(Sl.Defs.drop(rest, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, Equal.sym(R.Name(), n, k, Np.name.eq(n, k, eb)), ih)
    case False{}:
      cell(Th.Names.has(ks, k), False{}, open, w, n, x, ks, k, T, v, o, D.Defs.keep(D.Defs.fill(Sl.Defs.drop(rest, [n]), Sl.Names.drop(open, n), E.World.drop(open, w, n)), ks), D.Defs.keep(D.Defs.fill(rest, open, w), ks), hn, e, {==}, ih)

def same_drop(ds: Ctx.Defs(), +n: R.Name(), +open: R.Names(), +w: Ctx.World(), +x: Bk.Term, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +e: Fits(open, w)) -> Same(False{}, open, w, n, x, ks, Sl.Defs.drop(ds, [n]), ds):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      drop_step(Sd.Name.is_eq(n, k), n, k, T, v, o, rest, open, w, x, ks, hn, e, {==}, same_drop(rest, n, open, w, x, ks, hn, e))

# The change
# ----------

# the instance and the world after the change
def Next(+i: D.Instance, +w: Ctx.World(), +change: Sl.Change) -> Ctx.World():
  E.World.change(change, Sl.Instance.open(i), w, u => V.Given.body(Ev.Book.get(Sl.Instance.book(Sl.Instance.change(i, change)), Sl.Change.name(change))))

# after the change, in its world, the defs of the names ks are what they were
def change_keep(+i: D.Instance, +w: Ctx.World(), +change: Sl.Change, +ks: R.Names(), hn: {Th.Names.has(ks, Sl.Change.name(change)) == False{} : Bool}, e: Fits(Sl.Instance.open(i), w)) ->
  {D.Defs.keep(D.Instance.fill(Sl.Instance.change(i, change), Next(i, w, change)), ks) == D.Defs.keep(D.Instance.fill(i, w), ks) : List<&2, Bk.Def>}:
  match i change:
    case D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, True{}}:
      same_put(Nat.is_gt(Sl.Defs.count(ds, n), 1n), ds, n, T, v, o, True{}, open, w, V.Given.body(Ev.Book.get(Sl.Defs.put(ds, Bk.Def{n, T, v, o}), n)), ks, hn, e)
    case D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, False{}}:
      same_put(Nat.is_gt(Sl.Defs.count(ds, n), 1n), ds, n, T, v, o, False{}, open, w, v, ks, hn, e)
    case D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, True{}}:
      +c = Sl.Defs.count(ds, n)
      same_insert(c, ds, n, T, v, o, at, True{}, open, w, V.Given.body(Ev.Book.get(Sl.Defs.insert(c, ds, Bk.Def{n, T, v, o}, at), n)), ks, hn, e)
    case D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, False{}}:
      same_insert(Sl.Defs.count(ds, n), ds, n, T, v, o, at, False{}, open, w, v, ks, hn, e)
    case D.Instance{+ds, +open} Sl.Change.drop{+n}:
      same_drop(ds, n, open, w, Bk.Term.Efq{}, ks, hn, e)

# the new world has a body for each hole
def change_fits(+i: D.Instance, +w: Ctx.World(), +change: Sl.Change, e: Fits(Sl.Instance.open(i), w)) -> Fits(Sl.Instance.open(Sl.Instance.change(i, change)), Next(i, w, change)):
  match i change:
    case D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, True{}}:
      fits_after(True{}, open, w, n, V.Given.body(Ev.Book.get(Sl.Defs.put(ds, Bk.Def{n, T, v, o}), n)), e)
    case D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, False{}}:
      fits_after(False{}, open, w, n, v, e)
    case D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, True{}}:
      fits_after(True{}, open, w, n, V.Given.body(Ev.Book.get(Sl.Defs.insert(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at), n)), e)
    case D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, False{}}:
      fits_after(False{}, open, w, n, v, e)
    case D.Instance{+ds, +open} Sl.Change.drop{+n}:
      fits_drop(open, w, n, e)

# The world that the book gives
# -----------------------------

# both books give the same body to each name but n
def Alike(ds2: Ctx.Defs(), ds: Ctx.Defs(), +k: R.Name()) -> Data:
  {Ev.Book.get(ds2, k) == Ev.Book.get(ds, k) : Maybe<Bk.Def>}

def get_cong(b: Bool, -d: Bk.Def, -x: Maybe<Bk.Def>, -y: Maybe<Bk.Def>, e: {x == y : Maybe<Bk.Def>}) -> {Ev.Book.get.if(b, d, x) == Ev.Book.get.if(b, d, y) : Maybe<Bk.Def>}:
  Equal.cong(Maybe<Bk.Def>, Maybe<Bk.Def>, m => Ev.Book.get.if(b, d, m), x, y, e)

def get_past(+n: R.Name(), +k: R.Name(), -d: Bk.Def, -x: Maybe<Bk.Def>, ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> {Ev.Book.get.if(Sd.Name.is_eq(n, k), d, x) == x : Maybe<Bk.Def>}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, ne) : {Ev.Book.get.if(_, d, x) == x : Maybe<Bk.Def>}
  {==}

def alike_add(ds: Ctx.Defs(), +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +k: R.Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> Alike(Sl.Defs.add(ds, Bk.Def{n, T, v, o}), ds, k):
  match ds:
    case Nil{}:
      get_past(n, k, Bk.Def{n, T, v, o}, None{}, ne)
    case Con{Bk.Def{+m, +T2, +v2, +o2}, +rest}:
      get_cong(Sd.Name.is_eq(m, k), Bk.Def{m, T2, v2, o2}, Ev.Book.get(Sl.Defs.add(rest, Bk.Def{n, T, v, o}), k), Ev.Book.get(rest, k), alike_add(rest, n, T, v, o, k, ne))

def alike_swap_step(b: Bool, +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +m: R.Name(), +T2: Bk.Term, +v2: Bk.Term, +o2: Bool, +rest: Ctx.Defs(), +k: R.Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, eb: {Sd.Name.is_eq(m, n) == b : Bool},
  ih: Alike(Sl.Defs.swap(rest, Bk.Def{n, T, v, o}), rest, k)) -> Alike(Sl.Defs.put.if(b, Bk.Def{n, T, v, o}, Bk.Def{m, T2, v2, o2}, u => Sl.Defs.swap(rest, Bk.Def{n, T, v, o}), rest), Con{Bk.Def{m, T2, v2, o2}, rest}, k):
  match b:
    case True{}:
      Equal.trans(Maybe<Bk.Def>, Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)), Ev.Book.get(rest, k), Ev.Book.get.if(Sd.Name.is_eq(m, k), Bk.Def{m, T2, v2, o2}, Ev.Book.get(rest, k)),
        get_past(n, k, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k), ne),
        Equal.sym(Maybe<Bk.Def>, Ev.Book.get.if(Sd.Name.is_eq(m, k), Bk.Def{m, T2, v2, o2}, Ev.Book.get(rest, k)), Ev.Book.get(rest, k),
          get_past(m, k, Bk.Def{m, T2, v2, o2}, Ev.Book.get(rest, k), (%Equal.sym(R.Name(), m, n, Np.name.eq(m, n, eb)) : {Sd.Name.is_eq(_, k) == False{} : Bool}; ne))))
    case False{}:
      get_cong(Sd.Name.is_eq(m, k), Bk.Def{m, T2, v2, o2}, Ev.Book.get(Sl.Defs.swap(rest, Bk.Def{n, T, v, o}), k), Ev.Book.get(rest, k), ih)

def alike_swap(ds: Ctx.Defs(), +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +k: R.Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> Alike(Sl.Defs.swap(ds, Bk.Def{n, T, v, o}), ds, k):
  match ds:
    case Nil{}:
      get_past(n, k, Bk.Def{n, T, v, o}, None{}, ne)
    case Con{Bk.Def{+m, +T2, +v2, +o2}, +rest}:
      alike_swap_step(Sd.Name.is_eq(m, n), n, T, v, o, m, T2, v2, o2, rest, k, ne, {==}, alike_swap(rest, n, T, v, o, k, ne))

def alike_put(twice: Bool, +ds: Ctx.Defs(), +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +k: R.Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> Alike(Sl.Defs.put.at(twice, ds, Bk.Def{n, T, v, o}), ds, k):
  match twice:
    case True{}:
      alike_add(ds, n, T, v, o, k, ne)
    case False{}:
      alike_swap(ds, n, T, v, o, k, ne)

def alike_before_step(b: Bool, +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: R.Name(), +m: R.Name(), +T2: Bk.Term, +v2: Bk.Term, +o2: Bool, +rest: Ctx.Defs(), +k: R.Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool},
  ih: Alike(Sl.Defs.before(rest, Bk.Def{n, T, v, o}, at), rest, k)) -> Alike(Sl.Defs.before.if(b, Bk.Def{n, T, v, o}, Bk.Def{m, T2, v2, o2}, u => Sl.Defs.before(rest, Bk.Def{n, T, v, o}, at), rest), Con{Bk.Def{m, T2, v2, o2}, rest}, k):
  match b:
    case True{}:
      get_past(n, k, Bk.Def{n, T, v, o}, Ev.Book.get(Con{Bk.Def{m, T2, v2, o2}, rest}, k), ne)
    case False{}:
      get_cong(Sd.Name.is_eq(m, k), Bk.Def{m, T2, v2, o2}, Ev.Book.get(Sl.Defs.before(rest, Bk.Def{n, T, v, o}, at), k), Ev.Book.get(rest, k), ih)

def alike_before(ds: Ctx.Defs(), +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: R.Name(), +k: R.Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> Alike(Sl.Defs.before(ds, Bk.Def{n, T, v, o}, at), ds, k):
  match ds:
    case Nil{}:
      get_past(n, k, Bk.Def{n, T, v, o}, None{}, ne)
    case Con{Bk.Def{+m, +T2, +v2, +o2}, +rest}:
      alike_before_step(Sd.Name.is_eq(m, at), n, T, v, o, at, m, T2, v2, o2, rest, k, ne, alike_before(rest, n, T, v, o, at, k, ne))

def alike_insert(there: Nat, +ds: Ctx.Defs(), +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: R.Name(), +k: R.Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> Alike(Sl.Defs.insert(there, ds, Bk.Def{n, T, v, o}, at), ds, k):
  match there:
    case 0n:
      alike_before(ds, n, T, v, o, at, k, ne)
    case 1n+_:
      alike_put(Nat.is_gt(Sl.Defs.count(ds, n), 1n), ds, n, T, v, o, k, ne)

def alike_drop_step(b: Bool, +n: R.Name(), +m: R.Name(), +T2: Bk.Term, +v2: Bk.Term, +o2: Bool, +rest: Ctx.Defs(), +k: R.Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, eb: {Sd.Name.is_eq(n, m) == b : Bool}, ih: Alike(Sl.Defs.drop(rest, [n]), rest, k)) ->
  Alike(Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{m, T2, v2, o2}, Sl.Defs.drop(rest, [n])), Con{Bk.Def{m, T2, v2, o2}, rest}, k):
  match b:
    case True{}:
      Equal.trans(Maybe<Bk.Def>, Ev.Book.get(Sl.Defs.drop(rest, [n]), k), Ev.Book.get(rest, k), Ev.Book.get.if(Sd.Name.is_eq(m, k), Bk.Def{m, T2, v2, o2}, Ev.Book.get(rest, k)), ih,
        Equal.sym(Maybe<Bk.Def>, Ev.Book.get.if(Sd.Name.is_eq(m, k), Bk.Def{m, T2, v2, o2}, Ev.Book.get(rest, k)), Ev.Book.get(rest, k),
          get_past(m, k, Bk.Def{m, T2, v2, o2}, Ev.Book.get(rest, k), (%Np.name.eq(n, m, eb) : {Sd.Name.is_eq(_, k) == False{} : Bool}; ne))))
    case False{}:
      get_cong(Sd.Name.is_eq(m, k), Bk.Def{m, T2, v2, o2}, Ev.Book.get(Sl.Defs.drop(rest, [n]), k), Ev.Book.get(rest, k), ih)

def alike_drop(ds: Ctx.Defs(), +n: R.Name(), +k: R.Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> Alike(Sl.Defs.drop(ds, [n]), ds, k):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+m, +T2, +v2, +o2}, +rest}:
      alike_drop_step(Sd.Name.is_eq(n, m), n, m, T2, v2, o2, rest, k, ne, {==}, alike_drop(rest, n, k, ne))

# the defs after the change of the def n
type Changed<-ds: Ctx.Defs(), -n: R.Name(), -ds2: Ctx.Defs()> is Data:
  Changed.put{T: Bk.Term, v: Bk.Term, o: Bool, e: {ds2 == Sl.Defs.put(ds, Bk.Def{n, T, v, o}) : Ctx.Defs()}}
  Changed.before{T: Bk.Term, v: Bk.Term, o: Bool, at: R.Name(), e: {ds2 == Sl.Defs.insert(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at) : Ctx.Defs()}}
  Changed.drop{e: {ds2 == Sl.Defs.drop(ds, [n]) : Ctx.Defs()}}

def alike(+ds: Ctx.Defs(), +n: R.Name(), +ds2: Ctx.Defs(), x: Changed<ds, n, ds2>, +k: R.Name(), ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> Alike(ds2, ds, k):
  match x:
    case Changed.put{+T, +v, +o, e}:
      %Equal.sym(Ctx.Defs(), ds2, Sl.Defs.put(ds, Bk.Def{n, T, v, o}), e) : Alike(_, ds, k)
      alike_put(Nat.is_gt(Sl.Defs.count(ds, n), 1n), ds, n, T, v, o, k, ne)
    case Changed.before{+T, +v, +o, +at, e}:
      %Equal.sym(Ctx.Defs(), ds2, Sl.Defs.insert(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at), e) : Alike(_, ds, k)
      alike_insert(Sl.Defs.count(ds, n), ds, n, T, v, o, at, k, ne)
    case Changed.drop{e}:
      %Equal.sym(Ctx.Defs(), ds2, Sl.Defs.drop(ds, [n]), e) : Alike(_, ds, k)
      alike_drop(ds, n, k, ne)

def given_step(b: Bool, +j: R.Name(), +n: R.Name(), +more: R.Names(), +ds: Ctx.Defs(), +ds2: Ctx.Defs(), x: Changed<ds, n, ds2>, eb: {Sd.Name.is_eq(j, n) == b : Bool}, ih: {V.World.given(Sl.Names.drop(more, n), ds2) == E.World.drop(more, V.World.given(more, ds), n) : Ctx.World()}) ->
  {V.World.given(Sl.Names.drop.if(b, j, Sl.Names.drop(more, n)), ds2) == E.World.drop.if(b, V.Given.body(Ev.Book.get(ds, j)), E.World.drop(more, V.World.given(more, ds), n)) : Ctx.World()}:
  match b:
    case True{}:
      ih
    case False{}:
      %ih : {Con{V.Given.body(Ev.Book.get(ds2, j)), V.World.given(Sl.Names.drop(more, n), ds2)} == Con{V.Given.body(Ev.Book.get(ds, j)), _} : Ctx.World()}
      Equal.cong(Maybe<Bk.Def>, Ctx.World(), m => Con{V.Given.body(m), V.World.given(Sl.Names.drop(more, n), ds2)}, Ev.Book.get(ds2, j), Ev.Book.get(ds, j), alike(ds, n, ds2, x, j, Np.name.sym(j, n, eb)))

def given_drop(open: R.Names(), +n: R.Name(), +ds: Ctx.Defs(), +ds2: Ctx.Defs(), +x: Changed<ds, n, ds2>) -> {V.World.given(Sl.Names.drop(open, n), ds2) == E.World.drop(open, V.World.given(open, ds), n) : Ctx.World()}:
  match open:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      given_step(Sd.Name.is_eq(j, n), j, n, more, ds, ds2, x, {==}, given_drop(more, n, ds, ds2, x))

def given_end(open: R.Names(), +n: R.Name(), +ds: Ctx.Defs()) -> {V.World.given(List.append(&2, R.Name(), open, [n]), ds) == List.append(&2, Bk.Term, V.World.given(open, ds), [V.Given.body(Ev.Book.get(ds, n))]) : Ctx.World()}:
  match open:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      Equal.cong(Ctx.World(), Ctx.World(), w => Con{V.Given.body(Ev.Book.get(ds, j)), w}, V.World.given(List.append(&2, R.Name(), more, [n]), ds), List.append(&2, Bk.Term, V.World.given(more, ds), [V.Given.body(Ev.Book.get(ds, n))]), given_end(more, n, ds))

# the world that the book gives becomes the one that the new book gives
def change_given(+i: D.Instance, +change: Sl.Change) -> {Next(i, V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)), change) == V.World.given(Sl.Instance.open(Sl.Instance.change(i, change)), Sl.Instance.book(Sl.Instance.change(i, change))) : Ctx.World()}:
  match i change:
    case D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, True{}}:
      +ds2 = Sl.Defs.put(ds, Bk.Def{n, T, v, o})
      %given_drop(open, n, ds, ds2, Changed.put{T, v, o, {==}}) : {List.append(&2, Bk.Term, _, [V.Given.body(Ev.Book.get(ds2, n))]) == V.World.given(List.append(&2, R.Name(), Sl.Names.drop(open, n), [n]), ds2) : Ctx.World()}
      Equal.sym(Ctx.World(), V.World.given(List.append(&2, R.Name(), Sl.Names.drop(open, n), [n]), ds2), List.append(&2, Bk.Term, V.World.given(Sl.Names.drop(open, n), ds2), [V.Given.body(Ev.Book.get(ds2, n))]), given_end(Sl.Names.drop(open, n), n, ds2))
    case D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, False{}}:
      Equal.sym(Ctx.World(), V.World.given(Sl.Names.drop(open, n), Sl.Defs.put(ds, Bk.Def{n, T, v, o})), E.World.drop(open, V.World.given(open, ds), n), given_drop(open, n, ds, Sl.Defs.put(ds, Bk.Def{n, T, v, o}), Changed.put{T, v, o, {==}}))
    case D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, True{}}:
      +ds2 = Sl.Defs.insert(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at)
      %given_drop(open, n, ds, ds2, Changed.before{T, v, o, at, {==}}) : {List.append(&2, Bk.Term, _, [V.Given.body(Ev.Book.get(ds2, n))]) == V.World.given(List.append(&2, R.Name(), Sl.Names.drop(open, n), [n]), ds2) : Ctx.World()}
      Equal.sym(Ctx.World(), V.World.given(List.append(&2, R.Name(), Sl.Names.drop(open, n), [n]), ds2), List.append(&2, Bk.Term, V.World.given(Sl.Names.drop(open, n), ds2), [V.Given.body(Ev.Book.get(ds2, n))]), given_end(Sl.Names.drop(open, n), n, ds2))
    case D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, False{}}:
      +ds2 = Sl.Defs.insert(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at)
      Equal.sym(Ctx.World(), V.World.given(Sl.Names.drop(open, n), ds2), E.World.drop(open, V.World.given(open, ds), n), given_drop(open, n, ds, ds2, Changed.before{T, v, o, at, {==}}))
    case D.Instance{+ds, +open} Sl.Change.drop{+n}:
      Equal.sym(Ctx.World(), V.World.given(Sl.Names.drop(open, n), Sl.Defs.drop(ds, [n])), E.World.drop(open, V.World.given(open, ds), n), given_drop(open, n, ds, Sl.Defs.drop(ds, [n]), Changed.drop{{==}}))
