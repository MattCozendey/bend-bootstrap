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
import ../../../Shared/proofs/split.bend as By

# Live pairs of K
# ---------------

# what follows the first component of a live pair
def live.of(q: Bk.Quan, -y: Cd.Val, +w: Cd.Val, d: {Cd.Quan.is_dead(q) == False{} : Bool}) -> {R.K.live(Cd.Val.tup{q, y, w}) == Some{w} : Maybe<&2, Cd.Val>}:
  match q:
    case Bk.Quan.Q0{}:
      K.ft({R.K.live(Cd.Val.tup{q, y, w}) == Some{w} : Maybe<&2, Cd.Val>}, d)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# what follows 1 + i fields comes after what follows i fields
def rest.next(i: Nat, m: Maybe<&2, Cd.Val>, +v: Cd.Val, +w: Cd.Val, h: R.Is(R.K.rest(i, m), v), +l: R.Is(R.K.live(v), w)) -> R.Is(R.K.rest(1n+i, m), w):
  match i m:
    case 0n None{}:
      K.no.use(R.Is(m, w), v, h)
    case 1n+_ None{}:
      K.no.use(R.Is(m, w), v, h)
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

def fields.more(t: Cd.Val, +n: Nat, -y: Cd.Val, +ys: Cd.Val, h: R.Is(Cd.Val.fields(1n+n, t), Cd.Val.con{y, ys})) -> Fields.more(t, n, y, ys):
  match t:
    case Cd.Val.tup{+q, +a, +b}:
      F.more.use(Cd.Quan.is_dead(q), a, Cd.Val.fields(n, b), z => @e: {z == Cd.Val.con{y, ys} : Cd.Val} -> Fields.more(t, n, y, ys), Cd.Val.con{y, ys}, h,
        d => +zs => f => +e => (q, (b, (Equal.cong(Cd.Val, Cd.Val, v => Cd.Val.tup{q, v, b}, a, y, con.hd(a, y, zs, ys, e)), (d, (%con.tl(a, y, zs, ys, e) : R.Is(Cd.Val.fields(n, b), _); f))))))({==})
    case Cd.Val.lab{+a0}:
      K.no.use(Fields.more(t, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.rfl{}:
      K.no.use(Fields.more(t, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.opq{}:
      K.no.use(Fields.more(t, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.fun{+a0, +a1, +a2}:
      K.no.use(Fields.more(t, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.exp{+a0, +a1}:
      K.no.use(Fields.more(t, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.pap{+a0, +a1, +a2}:
      K.no.use(Fields.more(t, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.nil{}:
      K.no.use(Fields.more(t, n, y, ys), Cd.Val.con{y, ys}, h)
    case Cd.Val.con{+a0, +a1}:
      K.no.use(Fields.more(t, n, y, ys), Cd.Val.con{y, ys}, h)

# t has no fields: it is the label ()
def fields.zero(t: Cd.Val, -ys: Cd.Val, h: R.Is(Cd.Val.fields(0n, t), ys)) -> {t == D.K.row(Cd.Val.nil{}) : Cd.Val}:
  match t:
    case Cd.Val.lab{+k}:
      By.bool(Cd.Val.is_unit(t), ok => @e: {Cd.Val.is_unit(Cd.Val.lab{k}) == ok : Bool} -> @h2: R.Is(Cd.Val.fields.end(ok), ys) -> {Cd.Val.lab{k} == D.K.row(Cd.Val.nil{}) : Cd.Val}, e => h2 => Equal.cong(List<&2, Word(8n)>, Cd.Val, j => Cd.Val.lab{j}, k, Cd.Name.unit(), K.name.eq(k, Cd.Name.unit(), e)), e => h2 => K.no.use({Cd.Val.lab{k} == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h2))({==})(h)
    case Cd.Val.rfl{}:
      K.no.use({t == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.opq{}:
      K.no.use({t == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.tup{+a0, +a1, +a2}:
      K.no.use({t == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.fun{+a0, +a1, +a2}:
      K.no.use({t == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.exp{+a0, +a1}:
      K.no.use({t == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.pap{+a0, +a1, +a2}:
      K.no.use({t == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)
    case Cd.Val.nil{}:
      K.no.use({t == D.K.row(t) : Cd.Val}, ys, h)
    case Cd.Val.con{+a0, +a1}:
      K.no.use({t == D.K.row(Cd.Val.nil{}) : Cd.Val}, ys, h)

# Sorts of parts
# --------------

def pair.data(q: Bk.Quan, +y: Cd.Val, +w: Cd.Val, h: R.True(Cd.Val.is_data(Cd.Val.tup{q, y, w}))) -> R.True(Cd.Val.is_data(w)):
  K.and.r(Bool.or(Cd.Quan.is_dead(q), Cd.Val.is_data(y)), Cd.Val.is_data(w), h)

# what is known of the rest of a pair v
def part.sorted(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -m: Nat, -env: Fl.Val, -v: Cd.Val, +q: Bk.Quan, +y: Cd.Val, +w: Cd.Val, +e: {v == Cd.Val.tup{q, y, w} : Cd.Val}, h: R.Sorted(so, at, x, i, env, v)) ->
  R.Sorted(Dr.Sort.part(so), None{}, x, m, env, w):
  match so:
    case Dr.Sort.data{}:
      pair.data(q, y, w, (%e : R.True(Cd.Val.is_data(_)); h))
    case Dr.Sort.num{_}:
      (z, h1) = h
      (g, _) = h1
      pair.data(q, y, w, (%e : R.True(Cd.Val.is_data(_)); (%Equal.sym(Cd.Val, v, D.K.num(z), g) : R.True(Cd.Val.is_data(_)); V.num.data(z))))
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}

# Names for rests
# ---------------

# the pairs of the fields as
def rest.named(as: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +ys: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys), +tt: R.True(Ks.Val.are_terms(ys)), +c: R.True(Ks.Val.is_clean(D.K.row(ys)))) ->
  A.Makes(Dr.Rest.named(as, t), x, env, r, D.K.row(ys)):
  match as:
    case Nil{}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, ys, d) : A.Makes(Dr.Named{Dr.Sym.unit(), t}, x, env, r, D.K.row(_))
      N.same.makes(t, x, env, r, h, Dr.Sym.unit(), D.K.row(Cd.Val.nil{}), {==})
    case Con{+a, +rest}:
      +kd = R.Cx.defs(x)
      K.con.use(D.Sym.den(kd, r, a), D.Syms.den(kd, r, rest), z => @tz: R.True(Ks.Val.are_terms(z)) -> @cz: R.True(Ks.Val.is_clean(D.K.row(z))) -> A.Makes(Dr.Rest.named(as, t), x, env, r, D.K.row(z)), ys, d,
        +y => +zs => +ha => +hr => +tz => +cz => N.row.named(Dr.Look.label(Dr.Tab.look(t, a)), t, x, env, r, h, a, y, ha, N.look.label(Dr.Tab.look(t, a), a, x, env, r, y, Tn.look(a, t, x, env, r, h, y, ha)), rest, zs, hr,
          K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), tz), K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), tz), K.and.l(Ks.Val.is_clean(y), Ks.Val.is_clean(D.K.row(zs)), cz), K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(D.K.row(zs)), cz)))(tt, c)

# what follows i fields of the symbol s: w, which has the fields as
def tail.named(as: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s: Dr.Sym, +i: Nat, +so: Dr.Sort, +w: Cd.Val, hr: R.Is(R.K.rest(i, D.Sym.den(R.Cx.defs(x), r, s)), w),
  +ys: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys), f: R.Is(Cd.Val.fields(List.length(&2, Dr.Sym, as), w), ys), c: R.True(Ks.Val.is_clean(w)), q: R.Sorted(so, None{}, x, D.Rho.length(r), env, w)) -> A.Makes(Dr.Tail.named(t, s, i, as, so), x, env, r, w):
  match as:
    case Nil{}:
      %Equal.sym(Cd.Val, w, D.K.row(Cd.Val.nil{}), fields.zero(w, ys, f)) : A.Makes(Dr.Named{Dr.Sym.unit(), t}, x, env, r, _)
      N.same.makes(t, x, env, r, h, Dr.Sym.unit(), D.K.row(Cd.Val.nil{}), {==})
    case Con{+a, +rest}:
      +p = D.Rho.snoc(r, Some{w})
      N.node.makes(t, x, env, r, h, Dr.Node.tail{s, i, as}, so, w, c, Unit{},
        (Tn.rest.less(R.Cx.defs(x), r, p, Tn.less.snoc(r, Some{w}), i, s, w, hr), (ys, (T.syms.grow(R.Cx.defs(x), r, p, N.grown.snoc(r, Some{w}), as, ys, d), f))), q)

# Parts
# -----

def quan.live(-kd: List<&2, Cd.Def>, -r: D.Rho(), +q: Bk.Quan, d: {Cd.Quan.is_dead(q) == False{} : Bool}) -> R.Is(D.Sym.den(kd, r, Dr.Sym.quan(False{})), Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}):
  %Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, d) : R.Is(Some{Cd.Val.lab{Cd.Name.quan(False{})}}, Cd.Val.lab{Cd.Name.quan(_)})
  {==}

# a live pair whose second component has a name
def live.is(m: Dr.Named, +a: Dr.Sym, -s: Dr.Sym, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, -v: Cd.Val, e: {v == Cd.Val.tup{q, y, z} : Cd.Val}, d: {Cd.Quan.is_dead(q) == False{} : Bool},
  ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), y), h: A.Makes(m, x, env, r, z)) -> A.Parts.is(Dr.Parts.live(a, m), s, x, env, r, v):
  match m:
    case Dr.Named{_, _}:
      (+p, h1) = h
      (+g, h2) = h1
      (k, hb) = h2
      (p, (q, (y, (z, (g, (k, (e, (quan.live(R.Cx.defs(x), p, q, d), (T.sym.grow(R.Cx.defs(x), r, p, g, a, y, ha), hb)))))))))

# What a node says of a pair
# --------------------------

# v is a live pair that starts with the label k
def Labelled(-v: Cd.Val) -> Data:
  Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Cd.Val, z => R.P2({v == Cd.Val.tup{q, Cd.Val.lab{k}, z} : Cd.Val}, {Cd.Quan.is_dead(q) == False{} : Bool})>>>

def Shows(-v: Cd.Val, -k: List<&2, Word(8n)>, -z: Cd.Val) -> Data:
  Sigma<&2, &2, Bk.Quan, q => R.P2({v == Cd.Val.tup{q, Cd.Val.lab{k}, z} : Cd.Val}, {Cd.Quan.is_dead(q) == False{} : Bool})>

def shows.no(+v: Cd.Val, -k: List<&2, Word(8n)>, -z: Cd.Val, n: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, e: {R.K.view(v) == Some{R.Ctor{k, z}} : Maybe<&2, R.Ctor>}) -> Shows(v, k, z):
  K.none.some(R.Ctor, Shows(v, k, z), R.Ctor{k, z}, Equal.trans(Maybe<&2, R.Ctor>, None{}, R.K.view(v), Some{R.Ctor{k, z}}, Equal.sym(Maybe<&2, R.Ctor>, R.K.view(v), None{}, n), e))

def shows.lab(+q: Bk.Quan, +j: List<&2, Word(8n)>, +b: Cd.Val, -k: List<&2, Word(8n)>, -z: Cd.Val, d: {Cd.Quan.is_dead(q) == False{} : Bool}, +e: {Some{R.Ctor{j, b}} == Some{R.Ctor{k, z}} : Maybe<&2, R.Ctor>}) -> Shows(Cd.Val.tup{q, Cd.Val.lab{j}, b}, k, z):
  (q, ((%Equal.cong(Maybe<&2, R.Ctor>, List<&2, Word(8n)>, c => N.Ctor.name(c, j), Some{R.Ctor{j, b}}, Some{R.Ctor{k, z}}, e) : {Cd.Val.tup{q, Cd.Val.lab{j}, b} == Cd.Val.tup{q, Cd.Val.lab{_}, z} : Cd.Val};
    Equal.cong(Cd.Val, Cd.Val, y => Cd.Val.tup{q, Cd.Val.lab{j}, y}, b, z, Equal.cong(Maybe<&2, R.Ctor>, Cd.Val, c => N.Ctor.rest(c), Some{R.Ctor{j, b}}, Some{R.Ctor{k, z}}, e))), d))

# what a case sees of v
def view.pair(v: Cd.Val, -k: List<&2, Word(8n)>, -z: Cd.Val, e: {R.K.view(v) == Some{R.Ctor{k, z}} : Maybe<&2, R.Ctor>}) -> Shows(v, k, z):
  match v:
    case Cd.Val.tup{+q, +y, +b}:
      match q y:
        case Bk.Quan.Q0{} +y0:
          shows.no(Cd.Val.tup{q, y0, b}, k, z, Vm.view.dead(y0, b), e)
        case Bk.Quan.Q1{} Cd.Val.lab{+j}:
          shows.lab(q, j, b, k, z, {==}, e)
        case Bk.Quan.Q1{} Cd.Val.rfl{}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q1{} Cd.Val.opq{}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q1{} Cd.Val.tup{+a02, +a12, +a22}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q1{} Cd.Val.fun{+a02, +a12, +a22}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q1{} Cd.Val.exp{+a02, +a12}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q1{} Cd.Val.pap{+a02, +a12, +a22}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q1{} Cd.Val.nil{}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q1{} Cd.Val.con{+a02, +a12}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q2{} Cd.Val.lab{+j}:
          shows.lab(q, j, b, k, z, {==}, e)
        case Bk.Quan.Q2{} Cd.Val.rfl{}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q2{} Cd.Val.opq{}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q2{} Cd.Val.tup{+a02, +a12, +a22}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q2{} Cd.Val.fun{+a02, +a12, +a22}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q2{} Cd.Val.exp{+a02, +a12}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q2{} Cd.Val.pap{+a02, +a12, +a22}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q2{} Cd.Val.nil{}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
        case Bk.Quan.Q2{} Cd.Val.con{+a02, +a12}:
          shows.no(Cd.Val.tup{q, y, b}, k, z, {==}, e)
    case Cd.Val.lab{+a0}:
      shows.no(v, k, z, {==}, e)
    case Cd.Val.rfl{}:
      shows.no(v, k, z, {==}, e)
    case Cd.Val.opq{}:
      shows.no(v, k, z, {==}, e)
    case Cd.Val.fun{+a0, +a1, +a2}:
      shows.no(v, k, z, {==}, e)
    case Cd.Val.exp{+a0, +a1}:
      shows.no(v, k, z, {==}, e)
    case Cd.Val.pap{+a0, +a1, +a2}:
      shows.no(v, k, z, {==}, e)
    case Cd.Val.nil{}:
      shows.no(v, k, z, {==}, e)
    case Cd.Val.con{+a0, +a1}:
      shows.no(v, k, z, {==}, e)

def Seen(-v: Cd.Val) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Cd.Val, z => {R.K.view(v) == Some{R.Ctor{k, z}} : Maybe<&2, R.Ctor>}>>

# a value that has a normal form
def norm.seen(y: Fl.Val, -E: D.Env, -v: Cd.Val, h: R.Norm(y, E, v)) -> Seen(v):
  match y:
    case Fl.Val.odd{+j}:
      (z, h1) = h
      (e, _) = h1
      (j, (z, e))
    case Fl.Val.lab{_}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.rfl{}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.opq{}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.tup{_, _, _}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.ctor{_, _}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.nat{_}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.u32{_}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.word{_, _}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.fun{_, _}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.exp{_, _}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.nil{}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))
    case Fl.Val.con{_, _}:
      (k, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (z, h6) = h5
      (e, _) = h6
      (k, (z, e))

def ctor.label(v: Cd.Val, h: R.True(R.K.is_ctor(v))) -> Labelled(v):
  match v:
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{+k}, +z}:
      (Bk.Quan.Q1{}, (k, (z, ({==}, {==}))))
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.rfl{}, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.opq{}, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.tup{_, _, _}, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.fun{_, _, _}, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.exp{_, _}, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.pap{_, _, _}, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.nil{}, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.con{_, _}, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.lab{_}:
      K.ff(Labelled(v), h)
    case Cd.Val.rfl{}:
      K.ff(Labelled(v), h)
    case Cd.Val.opq{}:
      K.ff(Labelled(v), h)
    case Cd.Val.fun{_, _, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.exp{_, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.pap{_, _, _}:
      K.ff(Labelled(v), h)
    case Cd.Val.nil{}:
      K.ff(Labelled(v), h)
    case Cd.Val.con{_, _}:
      K.ff(Labelled(v), h)

# a value that is a number
def num.label(-v: Cd.Val, -t: Nt.Num, h: S.Says(Dr.Sort.num{t}, v)) -> Labelled(v):
  (+z, h1) = h
  (e, _) = h1
  {\{Tuple: +k => \{Tuple: +ys => \{Tuple: g => _ => (Bk.Quan.Q1{}, (k, (D.K.row(ys), (Equal.trans(Cd.Val, v, D.K.num(z), D.K.ctor(k, ys), e, g), {==})))); \{}}; \{}}; \{}} : @c3: Sigma<&2, &2, List<&2, Word(8n)>, k2 => Sigma<&2, &2, Cd.Val, ys2 => R.P2({D.K.num(z) == D.K.ctor(k2, ys2) : Cd.Val}, R.True(Ks.Val.are_terms(ys2)))>> -> Labelled(v)}(N.num.ctor(z))

def halves(+i: Nat, +so: Dr.Sort, +t: Dr.Tab, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), +c: R.True(Ks.Val.is_clean(v)), -at: Maybe<&2, Fl.Atom>, g: R.Sorted(so, at, x, i, env, v),
  l: Labelled(v)) -> A.Parts.is(Dr.Tab.parts(t, i, so), s, x, env, r, v):
  (+q, l1) = l
  (+k, l2) = l1
  (+z, l3) = l2
  (+e, +d) = l3
  %Equal.sym(Cd.Val, v, Cd.Val.tup{q, Cd.Val.lab{k}, z}, e) : A.Parts.is(Dr.Tab.parts(t, i, so), s, x, env, r, _)
  {\{Dr.Tab: +es => +m => +n => \{Tuple: +w1348 => \{Tuple: +e2 => +w1349 => (+kd = R.Cx.defs(x); +p = Tb.snoc2(r, Cd.Val.lab{k}, z); +g2 = Tb.snoc2.grown(r, Cd.Val.lab{k}, z); +hp = {T.sym.grow(kd, r, p, g2, Dr.Sym.nam{i}, Cd.Val.tup{q, Cd.Val.lab{k}, z}, (%e : R.Is(D.Rho.at(r, i), _); hi)) : R.Is(D.Sym.den(kd, p, Dr.Sym.nam{i}), Cd.Val.tup{q, Cd.Val.lab{k}, z})}; +a1 = {(%Equal.sym(Nat, m, D.Rho.length(r), e2) : R.Is(D.Rho.at(p, _), Cd.Val.lab{k}); Tb.snoc2.fst(r, Cd.Val.lab{k}, z)) : R.Is(D.Rho.at(p, m), Cd.Val.lab{k})}; +a2 = {(%Equal.sym(Nat, m, D.Rho.length(r), e2) : R.Is(D.Rho.at(p, 1n+_), z); Tb.snoc2.snd(r, Cd.Val.lab{k}, z)) : R.Is(D.Rho.at(p, 1n+m), z)}; (p, (q, (Cd.Val.lab{k}, (z, (g2, (Tb.tab.add2(Dr.Tab{es, m, n}, x, env, r, (w1348, (e2, w1349)), Dr.Ent{None{}, Dr.Node.part{Dr.Sym.nam{i}, True{}, Some{1n+m}}, Dr.Sort.data{}, None{}}, Cd.Val.lab{k}, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.nam{i}, False{}, Some{m}}, Dr.Sort.part(so), None{}}, z, (K.and.l(Ks.Val.is_clean(Cd.Val.lab{k}), Ks.Val.is_clean(z), (%e : R.True(Ks.Val.is_clean(_)); c)), (Unit{}, ((q, (Cd.Val.lab{k}, (z, (hp, (d, ({==}, a2)))))), ({==}, (Unit{}, Unit{}))))), (K.and.r(Ks.Val.is_clean(Cd.Val.lab{k}), Ks.Val.is_clean(z), (%e : R.True(Ks.Val.is_clean(_)); c)), (Unit{}, ((q, (Cd.Val.lab{k}, (z, (hp, (d, ({==}, a1)))))), (part.sorted(so, at, x, i, 1n+D.Rho.length(r), env, v, q, Cd.Val.lab{k}, z, e, g), (Unit{}, Unit{})))))), ({==}, (quan.live(kd, p, q, d), (a1, a2)))))))))); \{}}; \{}}; \{}} : @t2: Dr.Tab -> @+h2: R.TabOk(t2, x, env, r) -> A.Parts.is(Dr.Tab.parts(t2, i, so), s, x, env, r, Cd.Val.tup{q, Cd.Val.lab{k}, z})}(t, h)

# Constants
# ---------

# the constructor k with the fields as
def fields.is(+k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +t: Dr.Tab, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +ys: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys), tt: R.True(Ks.Val.are_terms(ys)), c: R.True(Ks.Val.is_clean(D.K.row(ys))),
  -v: Cd.Val, e: R.Is(Some{D.K.ctor(k, ys)}, v)) -> A.Parts.is(Dr.Parts.live(Dr.Sym.lab(k), Dr.Rest.named(as, t)), s, x, env, r, v):
  live.is(Dr.Rest.named(as, t), Dr.Sym.lab(k), s, x, env, r, Bk.Quan.Q1{}, Cd.Val.lab{k}, D.K.row(ys), v, Equal.sym(Cd.Val, D.K.ctor(k, ys), v, K.some.inj(Cd.Val, D.K.ctor(k, ys), v, e)), {==}, {==}, rest.named(as, t, x, env, r, h, ys, d, tt, c))

# a constant with no name and no fields is no pair
def imm.single(+v0: Fl.Val, +x: R.Cx, +v: Cd.Val, h: R.Is(D.Imm.den(R.Cx.defs(x), v0), v)) -> V.Two.is(Fl.Val.two(v0), R.Cx.env(x), v):
  V.val.two(R.Cx.env(x), v0, v, V.val.imm(R.Cx.env(x), v0, v, h))

def imm.parts(v0: Fl.Val, +t: Dr.Tab, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, e: R.Is(D.Imm.den(R.Cx.defs(x), v0), v)) -> A.Parts.is(Dr.View.parts(Fl.Val.view(v0), t), s, x, env, r, v):
  match v0:
    case Fl.Val.ctor{+k, +vs}:
      match vs:
        case Fl.Val.nil{}:
          fields.is(k, Nil{}, t, s, x, env, r, h, Cd.Val.nil{}, {==}, {==}, {==}, v, e)
        case Fl.Val.lab{+b02}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.rfl{}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.opq{}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.tup{+b02, +b12, +b2}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.ctor{+b02, +b12}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.nat{+b02}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.u32{+b02}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.word{+b02, +b12}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.odd{+b02}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.fun{+b02, +b12}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.exp{+b02, +b12}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
        case Fl.Val.con{+b02, +b12}:
          K.no.use(A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.ctor{k, vs}), t), s, x, env, r, v), v, e)
    case Fl.Val.nat{+n}:
      By.nat(n, n2 => @e2: R.Is(Some{D.K.nat(n2)}, v) -> A.Parts.is(Dr.View.parts(Fl.Val.view(Fl.Val.nat{n2}), t), s, x, env, r, v), e2 => fields.is(Nt.Name.zero(), Nil{}, t, s, x, env, r, h, Cd.Val.nil{}, {==}, {==}, {==}, v, e2), +m => e2 => fields.is(Nt.Name.succ(), [Dr.Sym.imm{Fl.Val.nat{m}}], t, s, x, env, r, h, D.K.one(D.K.nat(m)), {==}, K.and.i(Ks.Val.is_term(D.K.nat(m)), True{}, Vd.nat.term(m), {==}), K.and.i(Ks.Val.is_clean(D.K.nat(m)), True{}, Vd.nat.clean(m), {==}), v, e2))(e)
    case Fl.Val.word{+n, +w}:
      match n w:
        case 0n WNil{}:
          fields.is(Pg.Program.name.wnil(), Nil{}, t, s, x, env, r, h, Cd.Val.nil{}, {==}, {==}, {==}, v, e)
        case 1n+(+m2) WCon{+b, +u}:
          +kd = R.Cx.defs(x)
          fields.is(Pg.Program.name.wcon(), [Dr.Sym.imm{Fl.Val.bool(b)}, Dr.Sym.imm{Fl.Val.word{m2, u}}], t, s, x, env, r, h, Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(m2, u))},
            K.con.mk(D.Imm.den(kd, Fl.Val.bool(b)), Some{D.K.one(D.K.word(m2, u))}, D.K.bool(b), D.K.one(D.K.word(m2, u)), {==}, {==}),
            K.and.i(Ks.Val.is_term(D.K.word(m2, u)), True{}, Vd.word.term(m2, u), {==}), K.and.i(Ks.Val.is_clean(D.K.word(m2, u)), True{}, Vd.word.clean(m2, u), {==}), v, e)
    case Fl.Val.u32{U32{+w}}:
      fields.is(Nt.Name.u32(), [Dr.Sym.imm{Fl.Val.word{32n, w}}], t, s, x, env, r, h, D.K.one(D.K.word(32n, w)), {==}, K.and.i(Ks.Val.is_term(D.K.word(32n, w)), True{}, Vd.word.term(32n, w), {==}),
        K.and.i(Ks.Val.is_clean(D.K.word(32n, w)), True{}, Vd.word.clean(32n, w), {==}), v, e)
    case Fl.Val.tup{_, _, _}:
      K.no.use(A.Parts.is(Dr.Parts.no{}, s, x, env, r, v), v, e)
    case Fl.Val.odd{_}:
      K.no.use(A.Parts.is(Dr.Parts.no{}, s, x, env, r, v), v, e)
    case Fl.Val.con{_, _}:
      K.no.use(A.Parts.is(Dr.Parts.no{}, s, x, env, r, v), v, e)
    case Fl.Val.lab{+b0}:
      imm.single(v0, x, v, e)
    case Fl.Val.rfl{}:
      imm.single(v0, x, v, e)
    case Fl.Val.opq{}:
      imm.single(v0, x, v, e)
    case Fl.Val.fun{+b0, +b1}:
      imm.single(v0, x, v, e)
    case Fl.Val.exp{+b0, +b1}:
      imm.single(v0, x, v, e)
    case Fl.Val.nil{}:
      imm.single(v0, x, v, e)

def node.tail(+s0: Dr.Sym, +i0: Nat, +a: Dr.Sym, +as: List<&2, Dr.Sym>, +so: Dr.Sort, +t: Dr.Tab, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, +c: R.True(Ks.Val.is_clean(v)), -at: Maybe<&2, Fl.Atom>, -i: Nat, g: R.Sorted(so, at, x, i, env, v),
  k: R.Known(Dr.Node.tail{s0, i0, Con{a, as}}, R.Cx.env(x), env, r, v)) -> A.Parts.is(Dr.Parts.live(a, Dr.Tail.named(t, s0, 1n+i0, as, Dr.Sort.part(so))), s, x, env, r, v):
  (hr, k1) = k
  (+xs, k2) = k1
  (d, f) = k2
  +n = List.length(&2, Dr.Sym, as)
  K.con.use(D.Sym.den(R.Cx.defs(x), r, a), D.Syms.den(R.Cx.defs(x), r, as), z => @f0: R.Is(Cd.Val.fields(1n+n, v), z) -> A.Parts.is(Dr.Parts.live(a, Dr.Tail.named(t, s0, 1n+i0, as, Dr.Sort.part(so))), s, x, env, r, v), xs, d,
    +y => +ys => +ha => +hs => f0 => {\{Tuple: +q => \{Tuple: +w => \{Tuple: +e => \{Tuple: +dq => f2 => live.is(Dr.Tail.named(t, s0, 1n+i0, as, Dr.Sort.part(so)), a, s, x, env, r, q, y, w, v, e, dq, ha, tail.named(as, t, x, env, r, h, s0, 1n+i0, Dr.Sort.part(so), w, rest.next(i0, D.Sym.den(R.Cx.defs(x), r, s0), v, w, hr, (%Equal.sym(Cd.Val, v, Cd.Val.tup{q, y, w}, e) : R.Is(R.K.live(_), w); live.of(q, y, w, dq))), ys, hs, f2, K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(w), (%e : R.True(Ks.Val.is_clean(_)); c)), part.sorted(so, at, x, i, D.Rho.length(r), env, v, q, y, w, e, g))); \{}}; \{}}; \{}}; \{}} : @m4: Fields.more(v, List.length(&2, Dr.Sym, as), y, ys) -> A.Parts.is(Dr.Parts.live(a, Dr.Tail.named(t, s0, 1n+i0, as, Dr.Sort.part(so))), s, x, env, r, v)}(fields.more(v, n, y, ys, f0)))(f)

def node.view(+i: Nat, +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +so: Dr.Sort, +t: Dr.Tab, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), +c: R.True(Ks.Val.is_clean(v)), -at: Maybe<&2, Fl.Atom>, g: R.Sorted(so, at, x, i, env, v),
  n: R.Known(Dr.Node.view{k, as}, R.Cx.env(x), env, r, v)) -> A.Parts.is(Dr.Parts.live(Dr.Sym.lab(k), Dr.Tail.named(t, Dr.Sym.nam{i}, 0n, as, Dr.Sort.part(so))), s, x, env, r, v):
  (+ys, n1) = n
  (d, n2) = n1
  (+z, n3) = n2
  (e, f) = n3
  {\{Tuple: +q => \{Tuple: +e2 => +dq => live.is(Dr.Tail.named(t, Dr.Sym.nam{i}, 0n, as, Dr.Sort.part(so)), Dr.Sym.lab(k), s, x, env, r, q, Cd.Val.lab{k}, z, v, e2, dq, {==}, tail.named(as, t, x, env, r, h, Dr.Sym.nam{i}, 0n, Dr.Sort.part(so), z, (%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(r, i), Some{v}, hi) : R.Is(R.K.rest(0n, _), z); (%Equal.sym(Cd.Val, v, Cd.Val.tup{q, Cd.Val.lab{k}, z}, e2) : R.Is(R.K.live(_), z); live.of(q, Cd.Val.lab{k}, z, dq))), ys, d, f, (%e2 : R.True(Ks.Val.is_clean(_)); c), part.sorted(so, at, x, i, D.Rho.length(r), env, v, q, Cd.Val.lab{k}, z, e2, g))); \{}}; \{}} : @p2: Shows(v, k, z) -> A.Parts.is(Dr.Parts.live(Dr.Sym.lab(k), Dr.Tail.named(t, Dr.Sym.nam{i}, 0n, as, Dr.Sort.part(so))), s, x, env, r, v)}(view.pair(v, k, z, e))

def node.row(+a: Dr.Sym, +as: List<&2, Dr.Sym>, +t: Dr.Tab, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, c: R.True(Ks.Val.is_clean(v)), k: R.Known(Dr.Node.row{Con{a, as}}, R.Cx.env(x), env, r, v)) ->
  A.Parts.is(Dr.Parts.live(a, Dr.Rest.named(as, t)), s, x, env, r, v):
  +kd = R.Cx.defs(x)
  N.row.use(D.Syms.den(kd, r, Con{a, as}), w => @cw: R.True(Ks.Val.is_clean(w)) -> A.Parts.is(Dr.Parts.live(a, Dr.Rest.named(as, t)), s, x, env, r, w), v, k, zs => d => tt =>
    K.con.use(D.Sym.den(kd, r, a), D.Syms.den(kd, r, as), z => @tz: R.True(Ks.Val.are_terms(z)) -> @cw: R.True(Ks.Val.is_clean(D.K.row(z))) -> A.Parts.is(Dr.Parts.live(a, Dr.Rest.named(as, t)), s, x, env, r, D.K.row(z)), zs, d,
      +y => +ys => +ha => +hs => tz => cz => live.is(Dr.Rest.named(as, t), a, s, x, env, r, Bk.Quan.Q1{}, y, D.K.row(ys), Cd.Val.tup{Bk.Quan.Q1{}, y, D.K.row(ys)}, {==}, {==}, ha,
        rest.named(as, t, x, env, r, h, ys, hs, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(ys), tz), K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(D.K.row(ys)), cz))))(tt))(c)

def node.ctor(+j: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +t: Dr.Tab, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, c: R.True(Ks.Val.is_clean(v)), k: R.Known(Dr.Node.ctor{j, as}, R.Cx.env(x), env, r, v)) ->
  A.Parts.is(Dr.Parts.live(Dr.Sym.lab(j), Dr.Rest.named(as, t)), s, x, env, r, v):
  K.ctor.use(j, D.Syms.den(R.Cx.defs(x), r, as), w => @cw: R.True(Ks.Val.is_clean(w)) -> A.Parts.is(Dr.Parts.live(Dr.Sym.lab(j), Dr.Rest.named(as, t)), s, x, env, r, w), v, k,
    +ys => +d => +tt => cw => fields.is(j, as, t, s, x, env, r, h, ys, d, tt, cw, D.K.ctor(j, ys), {==}))(c)

def node.tup(+q: Bk.Quan, +a: Dr.Sym, +b: Dr.Sym, +t: Dr.Tab, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), -v: Cd.Val, k: R.Known(Dr.Node.tup{q, a, b}, R.Cx.env(x), env, r, v)) ->
  A.Parts.is(Dr.Parts.ok{Dr.Sym.quan(Cd.Quan.is_dead(q)), a, b, t}, s, x, env, r, v):
  K.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), w => A.Parts.is(Dr.Parts.ok{Dr.Sym.quan(Cd.Quan.is_dead(q)), a, b, t}, s, x, env, r, w), v, k,
    y => z => ha => hb => tt => (r, (q, (y, (z, (N.grown.refl(r), (h, ({==}, ({==}, (ha, hb))))))))))

def node.two(+l: Dr.Sym, +a: Dr.Sym, +b: Dr.Sym, +t: Dr.Tab, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), -v: Cd.Val, k: R.Known(Dr.Node.two{l, a, b}, R.Cx.env(x), env, r, v)) -> A.Parts.is(Dr.Parts.ok{l, a, b, t}, s, x, env, r, v):
  (q, k1) = k
  (y, k2) = k1
  (z, k3) = k2
  (r, (q, (y, (z, (N.grown.refl(r), (h, k3))))))

# All symbols
# -----------

def closure(m: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Val, -v: Cd.Val, h: R.Is(D.Val.map(m, f), v), e: @xs: Cd.Val -> {R.K.is_pair(f(xs)) == False{} : Bool}) -> {R.K.is_pair(v) == False{} : Bool}:
  K.map.use(m, f, w => {R.K.is_pair(w) == False{} : Bool}, v, h, xs => a => e(xs))

def norm.is(+v: Cd.Val, -E: D.Env, -env: Fl.Val, -a: Fl.Atom, h: Sigma<&2, &2, Fl.Val, y => R.P2({Fl.Atom.val(env, a) == Some{y} : Maybe<&2, Fl.Val>}, R.Norm(y, E, v))>) -> Labelled(v):
  (+y, h1) = h
  (_, n) = h1
  {\{Tuple: +k => \{Tuple: +z => e => {\{Tuple: q => a2 => (q, (k, (z, a2))); \{}} : @h2: Shows(v, k, z) -> Labelled(v)}(view.pair(v, k, z, e)); \{}}; \{}} : @h3: Seen(v) -> Labelled(v)}(norm.seen(y, E, v, n))

def pick.is(+o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +y: Dr.Sym, +z: Dr.Sym, +v: Cd.Val, -E: D.Env, -env: Fl.Val, -r: D.Rho(), h: R.Known(Dr.Node.pick{o, a, b, y, z}, E, env, r, v)) -> Labelled(v):
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (_, h4) = h3
  (_, h5) = h4
  (_, h6) = h5
  (_, h7) = h6
  (c, _) = h7
  ctor.label(v, c)

# the name i, whose node is nd and whose sort is so
def nam.parts(+i: Nat, nd: Dr.Node, so: Dr.Sort, +at: Maybe<&2, Fl.Atom>, +up: Maybe<&2, Nat>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s: Dr.Sym, +v: Cd.Val, es: {s == Dr.Sym.nam{i} : Dr.Sym}, +hi: R.Is(D.Rho.at(r, i), v),
  +c: R.True(Ks.Val.is_clean(v)), b: R.Built(at, nd, R.Cx.env(x), env, v), +k: R.Known(nd, R.Cx.env(x), env, r, v), +g: R.Sorted(so, at, x, i, env, v), n: R.Up(up, r), pk: R.Picked(at, nd, env)) ->
  A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v):
  match nd so:
    case Dr.Node.tail{+s0, +i0, Con{+a, +as}} Dr.Sort.any{}:
      node.tail(s0, i0, a, as, so, t, s, x, env, r, h, v, c, at, i, g, k)
    case Dr.Node.tail{+s0, +i0, Con{+a, +as}} Dr.Sort.free{}:
      node.tail(s0, i0, a, as, so, t, s, x, env, r, h, v, c, at, i, g, k)
    case Dr.Node.tail{+s0, +i0, Con{+a, +as}} Dr.Sort.data{}:
      node.tail(s0, i0, a, as, so, t, s, x, env, r, h, v, c, at, i, g, k)
    case Dr.Node.tail{+s0, +i0, Con{+a, +as}} Dr.Sort.num{+u}:
      node.tail(s0, i0, a, as, so, t, s, x, env, r, h, v, c, at, i, g, k)
    case Dr.Node.tail{_, _, Nil{}} Dr.Sort.any{}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.tail{_, _, Nil{}} Dr.Sort.free{}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.tail{_, _, Nil{}} Dr.Sort.data{}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.tail{_, _, Nil{}} Dr.Sort.num{_}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.open{_} Dr.Sort.any{}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.open{_} Dr.Sort.free{}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.open{_} Dr.Sort.data{}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.open{_} Dr.Sort.num{_}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.tup{+q, +a, +b0} Dr.Sort.any{}:
      node.tup(q, a, b0, t, s, x, env, r, h, v, k)
    case Dr.Node.tup{+q, +a, +b0} Dr.Sort.free{}:
      node.tup(q, a, b0, t, s, x, env, r, h, v, k)
    case Dr.Node.tup{+q, +a, +b0} Dr.Sort.data{}:
      node.tup(q, a, b0, t, s, x, env, r, h, v, k)
    case Dr.Node.tup{+q, +a, +b0} Dr.Sort.num{_}:
      node.tup(q, a, b0, t, s, x, env, r, h, v, k)
    case Dr.Node.row{Con{+a, +as}} Dr.Sort.any{}:
      node.row(a, as, t, s, x, env, r, h, v, c, k)
    case Dr.Node.row{Con{+a, +as}} Dr.Sort.free{}:
      node.row(a, as, t, s, x, env, r, h, v, c, k)
    case Dr.Node.row{Con{+a, +as}} Dr.Sort.data{}:
      node.row(a, as, t, s, x, env, r, h, v, c, k)
    case Dr.Node.row{Con{+a, +as}} Dr.Sort.num{_}:
      node.row(a, as, t, s, x, env, r, h, v, c, k)
    case Dr.Node.row{Nil{}} Dr.Sort.any{}:
      K.no.use(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), v, k)
    case Dr.Node.row{Nil{}} Dr.Sort.free{}:
      K.no.use(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), v, k)
    case Dr.Node.row{Nil{}} Dr.Sort.data{}:
      K.no.use(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), v, k)
    case Dr.Node.row{Nil{}} Dr.Sort.num{+u}:
      K.no.use(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), v, k)
    case Dr.Node.ctor{+j, +as} Dr.Sort.any{}:
      node.ctor(j, as, t, s, x, env, r, h, v, c, k)
    case Dr.Node.ctor{+j, +as} Dr.Sort.free{}:
      node.ctor(j, as, t, s, x, env, r, h, v, c, k)
    case Dr.Node.ctor{+j, +as} Dr.Sort.data{}:
      node.ctor(j, as, t, s, x, env, r, h, v, c, k)
    case Dr.Node.ctor{+j, +as} Dr.Sort.num{_}:
      node.ctor(j, as, t, s, x, env, r, h, v, c, k)
    case Dr.Node.two{+l, +a, +b0} Dr.Sort.any{}:
      node.two(l, a, b0, t, s, x, env, r, h, v, k)
    case Dr.Node.two{+l, +a, +b0} Dr.Sort.free{}:
      node.two(l, a, b0, t, s, x, env, r, h, v, k)
    case Dr.Node.two{+l, +a, +b0} Dr.Sort.data{}:
      node.two(l, a, b0, t, s, x, env, r, h, v, k)
    case Dr.Node.two{+l, +a, +b0} Dr.Sort.num{_}:
      node.two(l, a, b0, t, s, x, env, r, h, v, k)
    case Dr.Node.fun{+d, +f, +vs} Dr.Sort.any{}:
      closure(D.Syms.den(R.Cx.defs(x), r, vs), xs => Cd.Val.fun{d, f, xs}, v, k, xs => {==})
    case Dr.Node.fun{+d, +f, +vs} Dr.Sort.free{}:
      closure(D.Syms.den(R.Cx.defs(x), r, vs), xs => Cd.Val.fun{d, f, xs}, v, k, xs => {==})
    case Dr.Node.fun{+d, +f, +vs} Dr.Sort.data{}:
      closure(D.Syms.den(R.Cx.defs(x), r, vs), xs => Cd.Val.fun{d, f, xs}, v, k, xs => {==})
    case Dr.Node.fun{+d, +f, +vs} Dr.Sort.num{_}:
      closure(D.Syms.den(R.Cx.defs(x), r, vs), xs => Cd.Val.fun{d, f, xs}, v, k, xs => {==})
    case Dr.Node.pap{+j, +d, +p} Dr.Sort.any{}:
      closure(D.Sym.den(R.Cx.defs(x), r, p), xs => Cd.Val.pap{j, d, xs}, v, k, xs => {==})
    case Dr.Node.pap{+j, +d, +p} Dr.Sort.free{}:
      closure(D.Sym.den(R.Cx.defs(x), r, p), xs => Cd.Val.pap{j, d, xs}, v, k, xs => {==})
    case Dr.Node.pap{+j, +d, +p} Dr.Sort.data{}:
      closure(D.Sym.den(R.Cx.defs(x), r, p), xs => Cd.Val.pap{j, d, xs}, v, k, xs => {==})
    case Dr.Node.pap{+j, +d, +p} Dr.Sort.num{_}:
      closure(D.Sym.den(R.Cx.defs(x), r, p), xs => Cd.Val.pap{j, d, xs}, v, k, xs => {==})
    case Dr.Node.exp{+f, +vs} Dr.Sort.any{}:
      closure(D.Syms.den(R.Cx.defs(x), r, vs), xs => Cd.Val.exp{f, xs}, v, k, xs => {==})
    case Dr.Node.exp{+f, +vs} Dr.Sort.free{}:
      closure(D.Syms.den(R.Cx.defs(x), r, vs), xs => Cd.Val.exp{f, xs}, v, k, xs => {==})
    case Dr.Node.exp{+f, +vs} Dr.Sort.data{}:
      closure(D.Syms.den(R.Cx.defs(x), r, vs), xs => Cd.Val.exp{f, xs}, v, k, xs => {==})
    case Dr.Node.exp{+f, +vs} Dr.Sort.num{_}:
      closure(D.Syms.den(R.Cx.defs(x), r, vs), xs => Cd.Val.exp{f, xs}, v, k, xs => {==})
    case Dr.Node.norm{Fl.Atom.loc{+j}} Dr.Sort.any{}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, norm.is(v, R.Cx.env(x), env, Fl.Atom.loc{j}, k))
    case Dr.Node.norm{Fl.Atom.loc{+j}} Dr.Sort.free{}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, norm.is(v, R.Cx.env(x), env, Fl.Atom.loc{j}, k))
    case Dr.Node.norm{Fl.Atom.loc{+j}} Dr.Sort.data{}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, norm.is(v, R.Cx.env(x), env, Fl.Atom.loc{j}, k))
    case Dr.Node.norm{Fl.Atom.loc{+j}} Dr.Sort.num{+u}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, norm.is(v, R.Cx.env(x), env, Fl.Atom.loc{j}, k))
    case Dr.Node.norm{Fl.Atom.imm{_}} Dr.Sort.any{}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.norm{Fl.Atom.imm{_}} Dr.Sort.free{}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.norm{Fl.Atom.imm{_}} Dr.Sort.data{}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.norm{Fl.Atom.imm{_}} Dr.Sort.num{_}:
      Empty.absurd(A.Parts.is(Dr.Look.parts(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t), s, x, env, r, v), k)
    case Dr.Node.view{+j, +as} Dr.Sort.any{}:
      node.view(i, j, as, so, t, s, x, env, r, h, v, hi, c, at, g, k)
    case Dr.Node.view{+j, +as} Dr.Sort.free{}:
      node.view(i, j, as, so, t, s, x, env, r, h, v, hi, c, at, g, k)
    case Dr.Node.view{+j, +as} Dr.Sort.data{}:
      node.view(i, j, as, so, t, s, x, env, r, h, v, hi, c, at, g, k)
    case Dr.Node.view{+j, +as} Dr.Sort.num{+u}:
      node.view(i, j, as, so, t, s, x, env, r, h, v, hi, c, at, g, k)
    case Dr.Node.pick{+o, +a, +b0, +y, +z} Dr.Sort.any{}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, pick.is(o, a, b0, y, z, v, R.Cx.env(x), env, r, k))
    case Dr.Node.pick{+o, +a, +b0, +y, +z} Dr.Sort.free{}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, pick.is(o, a, b0, y, z, v, R.Cx.env(x), env, r, k))
    case Dr.Node.pick{+o, +a, +b0, +y, +z} Dr.Sort.data{}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, pick.is(o, a, b0, y, z, v, R.Cx.env(x), env, r, k))
    case Dr.Node.pick{+o, +a, +b0, +y, +z} Dr.Sort.num{+u}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, pick.is(o, a, b0, y, z, v, R.Cx.env(x), env, r, k))
    case Dr.Node.any{} Dr.Sort.num{+u}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, num.label(v, u, S.sorted.kind(so, at, x, i, env, v, g)))
    case Dr.Node.any{} Dr.Sort.any{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.any{} Dr.Sort.free{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.any{} Dr.Sort.data{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.part{_, _, _} Dr.Sort.num{+u}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, num.label(v, u, S.sorted.kind(so, at, x, i, env, v, g)))
    case Dr.Node.part{_, _, _} Dr.Sort.any{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.part{_, _, _} Dr.Sort.free{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.part{_, _, _} Dr.Sort.data{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.rest{_, _} Dr.Sort.num{+u}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, num.label(v, u, S.sorted.kind(so, at, x, i, env, v, g)))
    case Dr.Node.rest{_, _} Dr.Sort.any{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.rest{_, _} Dr.Sort.free{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.rest{_, _} Dr.Sort.data{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.prim{_, _, _} Dr.Sort.num{+u}:
      halves(i, so, t, s, x, env, r, h, v, hi, c, at, g, num.label(v, u, S.sorted.kind(so, at, x, i, env, v, g)))
    case Dr.Node.prim{_, _, _} Dr.Sort.any{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.prim{_, _, _} Dr.Sort.free{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))
    case Dr.Node.prim{_, _, _} Dr.Sort.data{}:
      (es, (hi, (c, (b, (k, (g, (n, pk)))))))

def look.parts(l: Dr.Look, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s: Dr.Sym, +v: Cd.Val, hl: T.Look.is(l, s, x, env, r, v)) -> A.Parts.is(Dr.Look.parts(l, t), s, x, env, r, v):
  match l:
    case Dr.Look.imm{+v0}:
      imm.parts(v0, t, s, x, env, r, h, v, hl)
    case Dr.Look.con{_, _}:
      (y, h1) = hl
      (z, h2) = h1
      (e, _) = h2
      %Equal.sym(Cd.Val, v, Cd.Val.con{y, z}, e) : {R.K.is_pair(_) == False{} : Bool}
      {==}
    case Dr.Look.nam{+i, Dr.Ent{+at, +nd, +so, +up}}:
      (es, h1) = hl
      (hi, h2) = h1
      (c, h3) = h2
      (b, h4) = h3
      (k, h5) = h4
      (g, h6) = h5
      (n, pk) = h6
      nam.parts(i, nd, so, at, up, t, x, env, r, h, s, v, es, hi, c, b, k, g, n, pk)

def A.parts.ok(t, x, env, r, h, s, v, hs):
  look.parts(Dr.Tab.look(t, s), t, x, env, r, h, s, v, T.look.ok(t, x, env, r, h, s, v, hs))
