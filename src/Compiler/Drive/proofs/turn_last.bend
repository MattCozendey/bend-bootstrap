# Drive: the last value of a turn
# ===============================
#
# It is a list of bytes, or a request and the function that takes the answer. Both machines
# read it in the same way, because a value of Flow and its value of K are the same term.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_names.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./prog_homes.bend as H
import ./prog_vals.bend as Pv
import ./step_kind.bend as Kd
import ./step_apply.bend as Al

# Terms
# -----

def nat.term(n: Nat) -> {Fs.Nat.term(n) == Sp.Term.of(D.K.nat(n)) : Bk.Term}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %nat.term(p) : {Fs.Nat.term(1n+p) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nt.Name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}
      {==}

def bit.term(b: Bool) -> {Pg.Program.bit(b) == Sp.Term.of(D.K.bool(b)) : Bk.Term}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def word.term(n: Nat, w: Word(n)) -> {Pg.Program.word(n, w) == Sp.Term.of(D.K.word(n, w)) : Bk.Term}:
  match n w:
    case 0n _:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      %bit.term(b) : {Pg.Program.word(1n+p, WCon{b, t}) == Pg.Program.ctor(Pg.Program.name.wcon(), [_, Sp.Term.of(D.K.word(p, t))]) : Bk.Term}
      %word.term(p, t) : {Pg.Program.word(1n+p, WCon{b, t}) == Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(b), _]) : Bk.Term}
      {==}

def u32.term(x: U32) -> {Fs.Val.term(Fl.Val.u32{x}, False{}) == Sp.Term.of(D.K.u32(x)) : Bk.Term}:
  match x:
    case U32{+w}:
      %word.term(32n, w) : {Pg.Program.ctor(Nt.Name.u32(), [Pg.Program.word(32n, w)]) == Pg.Program.ctor(Nt.Name.u32(), [_]) : Bk.Term}
      {==}

# a value of this form is a term with bytes
def is_told(k: Kd.Form) -> Bool:
  match k:
    case Kd.Form.lab{}:
      True{}
    case Kd.Form.rfl{}:
      True{}
    case Kd.Form.pair{}:
      True{}
    case _:
      False{}

def not.told(u: Cd.Val, -k: Kd.Form, h: Kd.Of(u, k), e: {is_told(k) == False{} : Bool}) -> {Bk.Term.Efq{} == Sp.Term.of(u) : Bk.Term}:
  match u:
    case Cd.Val.lab{+j}:
      K.ft({Bk.Term.Efq{} == Sp.Term.of(Cd.Val.lab{j}) : Bk.Term}, (%Equal.sym(Kd.Form, Kd.Form.lab{}, k, h) : {is_told(_) == False{} : Bool}; e))
    case Cd.Val.rfl{}:
      K.ft({Bk.Term.Efq{} == Sp.Term.of(Cd.Val.rfl{}) : Bk.Term}, (%Equal.sym(Kd.Form, Kd.Form.rfl{}, k, h) : {is_told(_) == False{} : Bool}; e))
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{+r, +c1, +c2}:
      K.ft({Bk.Term.Efq{} == Sp.Term.of(Cd.Val.tup{r, c1, c2}) : Bk.Term}, (%Equal.sym(Kd.Form, Kd.Form.pair{}, k, h) : {is_told(_) == False{} : Bool}; e))
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def not.terms(u: Cd.Val, -k: Kd.Form, h: Kd.Of(u, k), e: {Al.is_list(k) == False{} : Bool}) -> {Ks.Val.are_terms(u) == False{} : Bool}:
  match u:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      K.ft({Ks.Val.are_terms(Cd.Val.nil{}) == False{} : Bool}, (%Equal.sym(Kd.Form, Kd.Form.nil{}, k, h) : {Al.is_list(_) == False{} : Bool}; e))
    case Cd.Val.con{+c1, +c2}:
      K.ft({Ks.Val.are_terms(Cd.Val.con{c1, c2}) == False{} : Bool}, (%Equal.sym(Kd.Form, Kd.Form.con{}, k, h) : {Al.is_list(_) == False{} : Bool}; e))

# in: v is the list of a constructor's fields
def Side(in: Bool, u: Cd.Val) -> Cd.Val:
  match in:
    case True{}:
      D.K.row(u)
    case False{}:
      u

def Same(-v: Fl.Val, -in: Bool, -u: Cd.Val) -> Data:
  {Fs.Val.term(v, in) == Sp.Term.of(Side(in, u)) : Bk.Term}

def no.fields(+v: Fl.Val, +E: D.Env, +u: Cd.Val, d: R.Is(D.Val.den(E, v), u), t: R.True(Ks.Val.are_terms(u)), e: {Al.is_list(Kd.flow.form(v)) == False{} : Bool}) -> Same(v, True{}, u):
  K.ff(Same(v, True{}, u), (%not.terms(u, Kd.flow.form(v), Kd.kind(v, E, u, d), e) : {_ == True{} : Bool}; t))

def no.told(+v: Fl.Val, +E: D.Env, +u: Cd.Val, d: R.Is(D.Val.den(E, v), u), e: {is_told(Kd.flow.form(v)) == False{} : Bool}) -> {Bk.Term.Efq{} == Sp.Term.of(u) : Bk.Term}:
  not.told(u, Kd.flow.form(v), Kd.kind(v, E, u, d), e)

# the term of the value v, which is u in K
def same(v: Fl.Val, in: Bool, +E: D.Env, +u: Cd.Val, d: R.Is(D.Val.den(E, v), u), t: R.Data.if(in, R.True(Ks.Val.are_terms(u)), Unit)) -> Same(v, in, u):
  match v in:
    case Fl.Val.lab{+k} False{}:
      Vk.is.use(Cd.Val.lab{k}, z => Same(Fl.Val.lab{k}, False{}, z), u, d, {==})
    case Fl.Val.rfl{} False{}:
      Vk.is.use(Cd.Val.rfl{}, z => Same(Fl.Val.rfl{}, False{}, z), u, d, {==})
    case Fl.Val.tup{+q, +a, +b} False{}:
      Vk.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => Same(Fl.Val.tup{q, a, b}, False{}, z), u, d,
        y => z => i => j => _ => (%same(a, False{}, E, y, i, Unit{}) : {Fs.Val.term(Fl.Val.tup{q, a, b}, False{}) == Bk.Term.Tup{q, _, Sp.Term.of(z)} : Bk.Term};
          (%same(b, False{}, E, z, j, Unit{}) : {Fs.Val.term(Fl.Val.tup{q, a, b}, False{}) == Bk.Term.Tup{q, Fs.Val.term(a, False{}), _} : Bk.Term}; {==})))
    case Fl.Val.ctor{+k, +vs} False{}:
      Vk.ctor.use(k, D.Val.den(E, vs), z => Same(Fl.Val.ctor{k, vs}, False{}, z), u, d,
        ys => i => g => (%same(vs, True{}, E, ys, i, g) : {Fs.Val.term(Fl.Val.ctor{k, vs}, False{}) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, _} : Bk.Term}; {==}))
    case Fl.Val.nat{+n} False{}:
      Vk.is.use(D.K.nat(n), z => Same(Fl.Val.nat{n}, False{}, z), u, d, nat.term(n))
    case Fl.Val.u32{+x} False{}:
      Vk.is.use(D.K.u32(x), z => Same(Fl.Val.u32{x}, False{}, z), u, d, u32.term(x))
    case Fl.Val.word{+n, +w} False{}:
      Vk.is.use(D.K.word(n, w), z => Same(Fl.Val.word{n, w}, False{}, z), u, d, word.term(n, w))
    case Fl.Val.odd{+k} False{}:
      K.no(Same(Fl.Val.odd{k}, False{}, u), u, d)
    case Fl.Val.nil{} True{}:
      Vk.is.use(Cd.Val.nil{}, z => Same(Fl.Val.nil{}, True{}, z), u, d, {==})
    case Fl.Val.con{+a, +b} True{}:
      {N.cons.use(D.Val.den(E, a), D.Val.den(E, b), z => R.True(Ks.Val.are_terms(z)) -> Same(Fl.Val.con{a, b}, True{}, z), u, d,
        y => zs => i => j => g => (%same(a, False{}, E, y, i, Unit{}) : {Fs.Val.term(Fl.Val.con{a, b}, True{}) == Bk.Term.Tup{Bk.Quan.Q1{}, _, Sp.Term.of(D.K.row(zs))} : Bk.Term};
          (%same(b, True{}, E, zs, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), g)) : {Fs.Val.term(Fl.Val.con{a, b}, True{}) == Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), _} : Bk.Term}; {==})))
        : R.True(Ks.Val.are_terms(u)) -> Same(Fl.Val.con{a, b}, True{}, u)}(t)
    case Fl.Val.opq{} False{}:
      no.told(Fl.Val.opq{}, E, u, d, {==})
    case Fl.Val.fun{+j, +us} False{}:
      no.told(Fl.Val.fun{j, us}, E, u, d, {==})
    case Fl.Val.exp{+j, +us} False{}:
      no.told(Fl.Val.exp{j, us}, E, u, d, {==})
    case Fl.Val.nil{} False{}:
      no.told(Fl.Val.nil{}, E, u, d, {==})
    case Fl.Val.con{+c1, +c2} False{}:
      no.told(Fl.Val.con{c1, c2}, E, u, d, {==})
    case Fl.Val.lab{+j} True{}:
      no.fields(Fl.Val.lab{j}, E, u, d, t, {==})
    case Fl.Val.rfl{} True{}:
      no.fields(Fl.Val.rfl{}, E, u, d, t, {==})
    case Fl.Val.opq{} True{}:
      no.fields(Fl.Val.opq{}, E, u, d, t, {==})
    case Fl.Val.tup{+r, +c1, +c2} True{}:
      no.fields(Fl.Val.tup{r, c1, c2}, E, u, d, t, {==})
    case Fl.Val.ctor{+j, +us} True{}:
      no.fields(Fl.Val.ctor{j, us}, E, u, d, t, {==})
    case Fl.Val.nat{+i} True{}:
      no.fields(Fl.Val.nat{i}, E, u, d, t, {==})
    case Fl.Val.u32{+x} True{}:
      no.fields(Fl.Val.u32{x}, E, u, d, t, {==})
    case Fl.Val.word{+i, +w} True{}:
      no.fields(Fl.Val.word{i, w}, E, u, d, t, {==})
    case Fl.Val.odd{+j} True{}:
      no.fields(Fl.Val.odd{j}, E, u, d, t, {==})
    case Fl.Val.fun{+j, +us} True{}:
      no.fields(Fl.Val.fun{j, us}, E, u, d, t, {==})
    case Fl.Val.exp{+j, +us} True{}:
      no.fields(Fl.Val.exp{j, us}, E, u, d, t, {==})

def bytes.same(+v: Fl.Val, +E: D.Env, +u: Cd.Val, d: R.Is(D.Val.den(E, v), u)) -> {Fs.Val.bytes(v) == Sp.Val.bytes(u) : Maybe<&2, List<&2, Word(8n)>>}:
  %same(v, False{}, E, u, d, Unit{}) : {Fs.Val.bytes(v) == Pg.Program.unbytes(_) : Maybe<&2, List<&2, Word(8n)>>}
  {==}

# Live pairs
# ----------

# a pair of the quantity Q1
def is_live(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.tup{Bk.Quan.Q1{}, _, _}:
      True{}
    case _:
      False{}

# m: the pair that v is when it is a live one. u: the value of v in K
def LiveIs(m: Maybe<&2, Fs.Live>, -E: D.Env, -p: Fs.Prog, -u: Cd.Val) -> Data:
  match m:
    case Some{Fs.Live{a, b}}:
      Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P6({u == Cd.Val.tup{Bk.Quan.Q1{}, y, z} : Cd.Val}, R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), z), R.True(Bool.and(Ks.Val.is_clean(y), Ks.Val.is_clean(z))),
        Pv.Ok(a, S.Env.names(E), S.Prog.parts(p)), Pv.Ok(b, S.Env.names(E), S.Prog.parts(p)))>>
    case None{}:
      {is_live(u) == False{} : Bool}

def not.pair(u: Cd.Val, h: {R.K.is_pair(u) == False{} : Bool}) -> {is_live(u) == False{} : Bool}:
  match u:
    case Cd.Val.tup{+r, +c1, +c2}:
      K.ft({is_live(Cd.Val.tup{r, c1, c2}) == False{} : Bool}, h)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def two.live(t: Maybe<&2, Fl.Two>, +E: D.Env, +p: Fs.Prog, +u: Cd.Val, c: R.True(Ks.Val.is_clean(u)), h: V.Two.is(t, E, u), +g: R.True(Pv.Two.in(t, S.Env.names(E), S.Prog.parts(p)))) -> LiveIs(Fs.Two.live(t), E, p, u):
  match t:
    case Some{Fl.Two{Bk.Quan.Q1{}, +a, +b}}:
      (y, (z, (da, (db, e0)))) = h
      +e = {e0 : {u == Cd.Val.tup{Bk.Quan.Q1{}, y, z} : Cd.Val}}
      (y, (z, (e, (da, (db, ((%e : R.True(Ks.Val.is_clean(_)); c), (K.and.l(H.Val.in(a, S.Env.names(E), S.Prog.parts(p)), H.Val.in(b, S.Env.names(E), S.Prog.parts(p)), g), K.and.r(H.Val.in(a, S.Env.names(E), S.Prog.parts(p)), H.Val.in(b, S.Env.names(E), S.Prog.parts(p)), g))))))))
    case Some{Fl.Two{Bk.Quan.Q0{}, a, b}}:
      (y, (z, (_, (_, e)))) = h
      %Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q0{}, y, z}, e) : {is_live(_) == False{} : Bool}
      {==}
    case Some{Fl.Two{Bk.Quan.Q2{}, a, b}}:
      (y, (z, (_, (_, e)))) = h
      %Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q2{}, y, z}, e) : {is_live(_) == False{} : Bool}
      {==}
    case None{}:
      not.pair(u, h)

def live.of(+v: Fl.Val, +E: D.Env, +p: Fs.Prog, +u: Cd.Val, +d: R.Is(D.Val.den(E, v), u), c: R.True(Ks.Val.is_clean(u)), ok: Pv.Ok(v, S.Env.names(E), S.Prog.parts(p))) -> LiveIs(Fs.Val.live(v), E, p, u):
  two.live(Fl.Val.two(v), E, p, u, c, V.val.two(E, v, u, d), Pv.two.in(v, S.Env.names(E), S.Prog.parts(p), ok))

# Values that are no request
# --------------------------

def None.is(-t: Nu.Turn) -> Data:
  {t == Nu.Turn.none{} : Nu.Turn}

def no.pair(u: Cd.Val, e: {is_live(u) == False{} : Bool}) -> None.is(Nu.Val.ask(u)):
  match u:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, +c1, +c2}:
      K.ft(None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, c1, c2})), e)
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def no.head(y: Cd.Val, -z: Cd.Val, -k: Kd.Form, h: Kd.Of(y, k), e: {Al.is_lab(k) == False{} : Bool}) -> None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, y, z})):
  match y:
    case Cd.Val.lab{+i0}:
      K.ft(None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{i0}, z})), (%Equal.sym(Kd.Form, Kd.Form.lab{}, k, h) : {Al.is_lab(_) == False{} : Bool}; e))
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def no.second(z: Cd.Val, -j: List<&2, Word(8n)>, e: {is_live(z) == False{} : Bool}) -> None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, z})):
  match z:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, +c1, +c2}:
      K.ft(None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, c1, c2}})), e)
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def no.third(z: Cd.Val, -j: List<&2, Word(8n)>, -y: Cd.Val, e: {is_live(z) == False{} : Bool}) -> None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}})):
  match z:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, +c1, +c2}:
      K.ft(None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, Cd.Val.tup{Bk.Quan.Q1{}, c1, c2}}})), e)
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def no.last(z: Cd.Val, -j: List<&2, Word(8n)>, -y: Cd.Val, -y3: Cd.Val, -k: Kd.Form, h: Kd.Of(z, k), e: {Al.is_lab(k) == False{} : Bool}) -> None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, Cd.Val.tup{Bk.Quan.Q1{}, y3, z}}})):
  match z:
    case Cd.Val.lab{+i0}:
      K.ft(None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, Cd.Val.tup{Bk.Quan.Q1{}, y3, Cd.Val.lab{i0}}}})), (%Equal.sym(Kd.Form, Kd.Form.lab{}, k, h) : {Al.is_lab(_) == False{} : Bool}; e))
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def none.same(-t: Nu.Turn, -E: D.Env, -p: Fs.Prog, e: None.is(t)) -> B.Turn.same.raw(Fs.Turn.none{}, t, E, p):
  %Equal.sym(Nu.Turn, t, Nu.Turn.none{}, e) : B.Turn.same.raw(Fs.Turn.none{}, _, E, p)
  Unit{}

# Requests
# --------
#
# Do{req, k} is a pair of its label and its fields, which are two more pairs and a label.

# m: the bytes of the request; k: the function that waits, which is y in K
def ask.if(ok: Bool, m: Maybe<&2, List<&2, Word(8n)>>, -E: D.Env, -p: Fs.Prog, -k: Fl.Val, -y: Cd.Val, w: B.Waiting.raw(Some{k}, Some{y}, E, p)) -> B.Turn.same.raw(Fs.Ask.if(ok, m, k), Nu.Ask.if(ok, m, y), E, p):
  match ok m:
    case True{} Some{_}:
      ({==}, w)
    case True{} None{}:
      Unit{}
    case False{} _:
      Unit{}

def waiting(+k: Fl.Val, +E: D.Env, +p: Fs.Prog, +y: Cd.Val, d: R.Is(D.Val.den(E, k), y), c: R.True(Ks.Val.is_clean(y)), ok: Pv.Ok(k, S.Env.names(E), S.Prog.parts(p))) -> B.Waiting.raw(Some{k}, Some{y}, E, p):
  (d, (N.clean.term(y, c), (%Equal.sym(Bool, Bp.Homes.within(Bp.Val.homes(k, Nil{}), S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Val.in(k, S.Env.names(E), S.Prog.parts(p)), True{}), H.val.in(k, Nil{}, S.Env.names(E), S.Prog.parts(p))) : R.True(_);
    K.and.i(H.Val.in(k, S.Env.names(E), S.Prog.parts(p)), True{}, ok, {==}))))

# m: what follows the bytes req, which are y in K
def end.same(m: Maybe<&2, Fs.Live>, +j: List<&2, Word(8n)>, +req: Fl.Val, +y: Cd.Val, +E: D.Env, +p: Fs.Prog, +z: Cd.Val, d: R.Is(D.Val.den(E, req), y), h: LiveIs(m, E, p, z)) ->
  B.Turn.same.raw(Fs.Ask.end(Sd.Name.is_eq(j, Sn.Session.name.do()), req, m), Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p):
  match m:
    case Some{Fs.Live{+k, Fl.Val.lab{+w}}}:
      (+y3, (+z3, (e, (dk, (dw, (c, (ok, _))))))) = h
      +i = {c : R.True(Bool.and(Ks.Val.is_clean(y3), Ks.Val.is_clean(z3)))}
      +ok2 = Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(w, Pg.Program.name.unit()))
      %Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : B.Turn.same.raw(Fs.Ask.if(ok2, Fs.Val.bytes(req), k), Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}), E, p)
      %K.some.inj(Cd.Val, Cd.Val.lab{w}, z3, dw) : B.Turn.same.raw(Fs.Ask.if(ok2, Fs.Val.bytes(req), k), Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, Cd.Val.tup{Bk.Quan.Q1{}, y3, _}}}), E, p)
      %bytes.same(req, E, y, d) : B.Turn.same.raw(Fs.Ask.if(ok2, Fs.Val.bytes(req), k), Nu.Ask.if(ok2, _, y3), E, p)
      ask.if(ok2, Fs.Val.bytes(req), E, p, k, y3, waiting(k, E, p, y3, dk, K.and.l(Ks.Val.is_clean(y3), Ks.Val.is_clean(z3), i), ok))
    case None{}:
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, no.third(z, j, y, h))
    case Some{Fs.Live{_, Fl.Val.rfl{}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.rfl{}), Kd.kind(Fl.Val.rfl{}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.opq{}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.opq{}), Kd.kind(Fl.Val.opq{}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.tup{+r, +c1, +c2}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.tup{r, c1, c2}), Kd.kind(Fl.Val.tup{r, c1, c2}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.ctor{+j0, +us}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.ctor{j0, us}), Kd.kind(Fl.Val.ctor{j0, us}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.nat{+i0}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.nat{i0}), Kd.kind(Fl.Val.nat{i0}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.u32{+x}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.u32{x}), Kd.kind(Fl.Val.u32{x}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.word{+i0, +w0}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.word{i0, w0}), Kd.kind(Fl.Val.word{i0, w0}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.odd{+j0}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.odd{j0}), Kd.kind(Fl.Val.odd{j0}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.fun{+j0, +us}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.fun{j0, us}), Kd.kind(Fl.Val.fun{j0, us}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.exp{+j0, +us}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.exp{j0, us}), Kd.kind(Fl.Val.exp{j0, us}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.nil{}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.nil{}), Kd.kind(Fl.Val.nil{}, E, z3, dw), {==})))
    case Some{Fs.Live{_, Fl.Val.con{+c1, +c2}}}:
      (+y3, (+z3, (e, (_, (dw, _))))) = h
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}}), E, p, (%Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y3, z3}, e) : None.is(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, y, _}}));
        no.last(z3, j, y, y3, Kd.flow.form(Fl.Val.con{c1, c2}), Kd.kind(Fl.Val.con{c1, c2}, E, z3, dw), {==})))

# m: the fields after the label j
def fields.same(m: Maybe<&2, Fs.Live>, +j: List<&2, Word(8n)>, +E: D.Env, +p: Fs.Prog, +z: Cd.Val, h: LiveIs(m, E, p, z)) -> B.Turn.same.raw(Fs.Ask.fields(Sd.Name.is_eq(j, Sn.Session.name.do()), m), Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, z}), E, p):
  match m:
    case Some{Fs.Live{+req, +b}}:
      (+y, (+z2, (e, (d, (db, (c, (_, ok))))))) = h
      +i = {c : R.True(Bool.and(Ks.Val.is_clean(y), Ks.Val.is_clean(z2)))}
      %Equal.sym(Cd.Val, z, Cd.Val.tup{Bk.Quan.Q1{}, y, z2}, e) : B.Turn.same.raw(Fs.Ask.end(Sd.Name.is_eq(j, Sn.Session.name.do()), req, Fs.Val.live(b)), Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, _}), E, p)
      end.same(Fs.Val.live(b), j, req, y, E, p, z2, d, live.of(b, E, p, z2, db, K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(z2), i), ok))
    case None{}:
      none.same(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, z}), E, p, no.second(z, j, h))

# m: the pair that the last value is, which is u in K
def ask.same(m: Maybe<&2, Fs.Live>, +E: D.Env, +p: Fs.Prog, +u: Cd.Val, h: LiveIs(m, E, p, u)) -> B.Turn.same.raw(Fs.Val.ask(m), Nu.Val.ask(u), E, p):
  match m:
    case Some{Fs.Live{Fl.Val.lab{+j}, +b}}:
      (+y, (+z, (e, (dj, (db, (c, (_, ok))))))) = h
      +i = {c : R.True(Bool.and(Ks.Val.is_clean(y), Ks.Val.is_clean(z)))}
      %Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : B.Turn.same.raw(Fs.Ask.fields(Sd.Name.is_eq(j, Sn.Session.name.do()), Fs.Val.live(b)), Nu.Val.ask(_), E, p)
      %K.some.inj(Cd.Val, Cd.Val.lab{j}, y, dj) : B.Turn.same.raw(Fs.Ask.fields(Sd.Name.is_eq(j, Sn.Session.name.do()), Fs.Val.live(b)), Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, _, z}), E, p)
      fields.same(Fs.Val.live(b), j, E, p, z, live.of(b, E, p, z, db, K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(z), i), ok))
    case None{}:
      none.same(Nu.Val.ask(u), E, p, no.pair(u, h))
    case Some{Fs.Live{Fl.Val.rfl{}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.rfl{}), Kd.kind(Fl.Val.rfl{}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.opq{}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.opq{}), Kd.kind(Fl.Val.opq{}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.tup{+r, +c1, +c2}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.tup{r, c1, c2}), Kd.kind(Fl.Val.tup{r, c1, c2}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.ctor{+j0, +us}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.ctor{j0, us}), Kd.kind(Fl.Val.ctor{j0, us}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.nat{+i0}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.nat{i0}), Kd.kind(Fl.Val.nat{i0}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.u32{+x}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.u32{x}), Kd.kind(Fl.Val.u32{x}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.word{+i0, +w0}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.word{i0, w0}), Kd.kind(Fl.Val.word{i0, w0}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.odd{+j0}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.odd{j0}), Kd.kind(Fl.Val.odd{j0}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.fun{+j0, +us}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.fun{j0, us}), Kd.kind(Fl.Val.fun{j0, us}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.exp{+j0, +us}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.exp{j0, us}), Kd.kind(Fl.Val.exp{j0, us}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.nil{}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.nil{}), Kd.kind(Fl.Val.nil{}, E, y, dj), {==})))
    case Some{Fs.Live{Fl.Val.con{+c1, +c2}, _}}:
      (+y, (+z, (e, (dj, _)))) = h
      none.same(Nu.Val.ask(u), E, p, (%Equal.sym(Cd.Val, u, Cd.Val.tup{Bk.Quan.Q1{}, y, z}, e) : None.is(Nu.Val.ask(_)); no.head(y, z, Kd.flow.form(Fl.Val.con{c1, c2}), Kd.kind(Fl.Val.con{c1, c2}, E, y, dj), {==})))

# The law
# -------

# m: the bytes that both values are
def turn.of(m: Maybe<&2, List<&2, Word(8n)>>, +E: D.Env, +p: Fs.Prog, +v: Fl.Val, +u: Cd.Val, h: LiveIs(Fs.Val.live(v), E, p, u)) -> B.Turn.same.raw(Fs.Val.turn.of(m, v), Nu.Val.turn.of(m, u), E, p):
  match m:
    case Some{_}:
      {==}
    case None{}:
      ask.same(Fs.Val.live(v), E, p, u, h)

def within.ok(+v: Fl.Val, +E: D.Env, +p: Fs.Prog, h: R.True(Bp.Homes.within(Bp.Val.homes(v, Nil{}), S.Env.names(E), S.Prog.parts(p)))) -> Pv.Ok(v, S.Env.names(E), S.Prog.parts(p)):
  K.and.l(H.Val.in(v, S.Env.names(E), S.Prog.parts(p)), True{}, (%H.val.in(v, Nil{}, S.Env.names(E), S.Prog.parts(p)) : R.True(_); h))

def last(+E: D.Env, +p: Fs.Prog, +v: Fl.Val, +u: Cd.Val, +d: R.Is(D.Val.den(E, v), u), t: R.True(Ks.Val.is_term(u)), h: R.True(Bp.Homes.within(Bp.Val.homes(v, Nil{}), S.Env.names(E), S.Prog.parts(p)))) -> B.Turn.same.raw(Fs.Val.turn(v), Nu.Val.turn(u), E, p):
  %bytes.same(v, E, u, d) : B.Turn.same.raw(Fs.Val.turn(v), Nu.Val.turn.of(_, u), E, p)
  turn.of(Fs.Val.bytes(v), E, p, v, u, live.of(v, E, p, u, d, V.val.clean(E, v, u, d, t), within.ok(v, E, p, h)))

def B.last.same(E, p, v, u, den, term, homes):
  last(E, p, v, u, den, term, homes)
