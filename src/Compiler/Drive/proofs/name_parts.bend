# Drive: the parts of a pair
# ==========================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./val_spec.bend as V
import ./val_kit.bend as K
import ./val_num.bend as Vn
import ./val_fields.bend as F
import ./val_den.bend as Vd
import ./val_view.bend as Vv
import ./val_norm.bend as Vm
import ./val_imm.bend as Vi
import ./act_spec.bend as A
import ./name_sort.bend as S
import ./name_pair.bend as N
import ./name_tab.bend as Tb

# Live pairs of K
# ---------------

# what follows the first component of a live pair
def live.of(q: Bk.Quan, -y: Cd.Val, +w: Cd.Val, d: {Cd.Quan.is_dead(q) == False{} : Bool}) -> {R.K.live(Cd.Val.tup{q, y, w}) == Some{w} : Maybe<&2, Cd.Val>}:
  match q:
    case Bk.Quan.Q0{}:
      K.ft({R.K.live(Cd.Val.tup{Bk.Quan.Q0{}, y, w}) == Some{w} : Maybe<&2, Cd.Val>}, d)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# what follows 1 + i fields comes after what follows i fields
def rest.next(i: Nat, m: Maybe<&2, Cd.Val>, +v: Cd.Val, +w: Cd.Val, h: R.Is(R.K.rest(i, m), v), +l: R.Is(R.K.live(v), w)) -> R.Is(R.K.rest(1n+i, m), w):
  match i m:
    case 0n None{}:
      K.no.use(R.Is(None{}, w), v, h)
    case 1n+_ None{}:
      K.no.use(R.Is(None{}, w), v, h)
    case 0n Some{+x}:
      %Equal.sym(Maybe<&2, Cd.Val>, R.K.live(x), Some{v}, h) : R.Is(R.K.rest(0n, _), w)
      l
    case 1n+p Some{+x}:
      rest.next(p, R.K.live(x), v, w, h, l)

# t has 1 + n fields, of which y is the first one
def Fields.more(-t: Cd.Val, -n: Nat, -y: Cd.Val, -ys: Cd.Val) -> Data:
  Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Cd.Val, w => R.P3({t == Cd.Val.tup{q, y, w} : Cd.Val}, {Cd.Quan.is_dead(q) == False{} : Bool}, R.Is(Cd.Val.fields(n, w), ys))>>

def Con.hd(v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.con{a, _}:
      a
    case _:
      Cd.Val.nil{}

def Con.tl(v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.con{_, b}:
      b
    case _:
      Cd.Val.nil{}

def con.hd(-a: Cd.Val, -y: Cd.Val, -zs: Cd.Val, -ys: Cd.Val, e: {Cd.Val.con{a, zs} == Cd.Val.con{y, ys} : Cd.Val}) -> {a == y : Cd.Val}:
  Equal.cong(Cd.Val, Cd.Val, v => Con.hd(v), Cd.Val.con{a, zs}, Cd.Val.con{y, ys}, e)

def con.tl(-a: Cd.Val, -y: Cd.Val, -zs: Cd.Val, -ys: Cd.Val, e: {Cd.Val.con{a, zs} == Cd.Val.con{y, ys} : Cd.Val}) -> {zs == ys : Cd.Val}:
  Equal.cong(Cd.Val, Cd.Val, v => Con.tl(v), Cd.Val.con{a, zs}, Cd.Val.con{y, ys}, e)

def more.of(+q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, -n: Nat, -y: Cd.Val, +ys: Cd.Val, d: {Cd.Quan.is_dead(q) == False{} : Bool}, +zs: Cd.Val, f: R.Is(Cd.Val.fields(n, b), zs), +e: {Cd.Val.con{a, zs} == Cd.Val.con{y, ys} : Cd.Val}) ->
  Fields.more(Cd.Val.tup{q, a, b}, n, y, ys):
  (q, (b, (Equal.cong(Cd.Val, Cd.Val, v => Cd.Val.tup{q, v, b}, a, y, con.hd(a, y, zs, ys, e)), (d, (%con.tl(a, y, zs, ys, e) : R.Is(Cd.Val.fields(n, b), _); f)))))

def fields.more(t: Cd.Val, +n: Nat, -y: Cd.Val, +ys: Cd.Val, h: R.Is(Cd.Val.fields(1n+n, t), Cd.Val.con{y, ys})) -> Fields.more(t, n, y, ys):
  match t:
    case Cd.Val.tup{+q, +a, +b}:
      F.more.use(Cd.Quan.is_dead(q), a, Cd.Val.fields(n, b), z => @e: {z == Cd.Val.con{y, ys} : Cd.Val} -> Fields.more(Cd.Val.tup{q, a, b}, n, y, ys), Cd.Val.con{y, ys}, h,
        d => zs => f => e => more.of(q, a, b, n, y, ys, d, zs, f, e))({==})
    case Cd.Val.lab{+a0}:
      K.no.use(Fields.more(Cd.Val.lab{a0}, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.rfl{}:
      K.no.use(Fields.more(Cd.Val.rfl{}, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.opq{}:
      K.no.use(Fields.more(Cd.Val.opq{}, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.fun{+a0, +a1, +a2}:
      K.no.use(Fields.more(Cd.Val.fun{a0, a1, a2}, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.exp{+a0, +a1}:
      K.no.use(Fields.more(Cd.Val.exp{a0, a1}, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.pap{+a0, +a1, +a2}:
      K.no.use(Fields.more(Cd.Val.pap{a0, a1, a2}, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.nil{}:
      K.no.use(Fields.more(Cd.Val.nil{}, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.con{+a0, +a1}:
      K.no.use(Fields.more(Cd.Val.con{a0, a1}, n, y, ys), Cd.Val.con{y, ys}, h)

def zero.of(ok: Bool, +k: List<&2, Word(8n)>, -ys: Cd.Val, e: {Cd.Val.is_unit(Cd.Val.lab{k}) == ok : Bool}, h: R.Is(Cd.Val.fields.end(ok), ys)) -> {Cd.Val.lab{k} == D.K.row(Cd.Val.nil{}) : Cd.Val}:
  match ok:
    case True{}:
      Equal.cong(List<&2, Word(8n)>, Cd.Val, j => Cd.Val.lab{j}, k, Cd.Name.unit(), K.name.eq(k, Cd.Name.unit(), e))
    case False{}:
      K.no.use({Cd.Val.lab{k} == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)

# t has no fields: it is the label ()
def fields.zero(t: Cd.Val, -ys: Cd.Val, h: R.Is(Cd.Val.fields(0n, t), ys)) -> {t == D.K.row(Cd.Val.nil{}) : Cd.Val}:
  match t:
    case Cd.Val.lab{+k}:
      zero.of(Cd.Val.is_unit(Cd.Val.lab{k}), k, ys, {==}, h)
    case Cd.Val.rfl{}:
      K.no.use({Cd.Val.rfl{} == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.opq{}:
      K.no.use({Cd.Val.opq{} == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.tup{+a0, +a1, +a2}:
      K.no.use({Cd.Val.tup{a0, a1, a2} == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.fun{+a0, +a1, +a2}:
      K.no.use({Cd.Val.fun{a0, a1, a2} == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.exp{+a0, +a1}:
      K.no.use({Cd.Val.exp{a0, a1} == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.pap{+a0, +a1, +a2}:
      K.no.use({Cd.Val.pap{a0, a1, a2} == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.nil{}:
      K.no.use({Cd.Val.nil{} == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.con{+a0, +a1}:
      K.no.use({Cd.Val.con{a0, a1} == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)

# Sorts of parts
# --------------

def pair.data(q: Bk.Quan, -y: Cd.Val, -w: Cd.Val, d: {Cd.Quan.is_dead(q) == False{} : Bool}, h: R.True(Cd.Val.is_data(Cd.Val.tup{q, y, w}))) -> R.True(Cd.Val.is_data(w)):
  K.and.r(Bool.or(Cd.Quan.is_dead(q), Cd.Val.is_data(y)), Cd.Val.is_data(w), h)

# what is known of the rest of a pair v
def part.sorted(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -m: Nat, -env: Fl.Val, -v: Cd.Val, +q: Bk.Quan, -y: Cd.Val, -w: Cd.Val, +e: {v == Cd.Val.tup{q, y, w} : Cd.Val}, d: {Cd.Quan.is_dead(q) == False{} : Bool}, h: R.Sorted(so, at, x, i, env, v)) ->
  R.Sorted(Dr.Sort.part(so), None{}, x, m, env, w):
  match so:
    case Dr.Sort.data{}:
      pair.data(q, y, w, d, (%e : R.True(Cd.Val.is_data(_)); h))
    case Dr.Sort.num{+t}:
      (z, h1) = h
      (g, _) = h1
      pair.data(q, y, w, d, (%e : R.True(Cd.Val.is_data(_)); (%Equal.sym(Cd.Val, v, D.K.num(z), g) : R.True(Cd.Val.is_data(_)); V.num.data(z))))
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
