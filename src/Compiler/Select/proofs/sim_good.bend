# selection: values that Flow makes from good ones are good
# =========================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Vf
import ../../Runtime/proofs/gc_fits.bend as Fit
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ../../../Shared/proofs/nums.bend as Nu

def and.i(a: Bool, -b: Bool, h: Ss.T(a), g: Ss.T(b)) -> Ss.T(Bool.and(a, b)):
  K.and.i(a, b, h, g)

def and.l(a: Bool, -b: Bool, h: Ss.T(Bool.and(a, b))) -> Ss.T(a):
  K.and.l(a, b, h)

def and.r(a: Bool, -b: Bool, h: Ss.T(Bool.and(a, b))) -> Ss.T(b):
  K.and.r(a, b, h)

# Numbers
# -------

def fits.in(+n: Nat, h: Ss.T(Nt.Nat.fits(n))) -> Ss.T(N.fits(Nu.n32(), n)):
  %N.u32.from(n) : Ss.T(Nat.is_eq(U32.to_nat(_), n))
  h

# a smaller number fits too
def fits.less(+a: Nat, +b: Nat, +l: Ss.T(Nat.is_le(a, b)), h: Ss.T(Nt.Nat.fits(b))) -> Ss.T(Nt.Nat.fits(a)):
  Fit.fits.of(a, N.fits.le(Nu.n32(), a, b, l, fits.in(b, h)))

def le.one(+n: Nat) -> Ss.T(Nat.is_le(n, 1n+n)):
  K.le.succ(n, n, K.le.refl(n))

def le.pred(n: Nat, m: Nat, h: Ss.T(Nat.is_le(1n+n, m))) -> Ss.T(Nat.is_le(n, m)):
  match n m:
    case 0n +m0: K.le.of_zero(m0)
    case 1n+(+p) 0n: K.ff(Ss.T(Nat.is_le(1n+p, 0n)), h)
    case 1n+p 1n+q: le.pred(p, q, h)

# Constructors as pairs
# ---------------------

def chain.term(vs: Fl.Val) -> Ss.T(Fl.Val.is_term(Fl.Val.chain(vs))):
  Vf.val.at.f(11n, Bool, vs, u => Fl.Val.is_term(Fl.Val.chain(u)), _ => True{}, _ => r => Ss.T(r), _ => {==}, {==}, {==})

def chain.good(vs: Fl.Val, +h: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(Fl.Val.chain(vs), Re.Place.value{})):
  Vf.val.list.rec(~Unit, ~(_ => u => Re.Val.is_good(u, Re.Place.fields{})),
    ~(_ => u => Ss.T(Re.Val.is_good(Fl.Val.chain(u), Re.Place.value{}))), ~(+_ => {==}),
    ~(+_ => +_ => {==}),
    ~(+_ => +a1 => +b1 => +hb => ih =>
      and.i(Fl.Val.is_term(a1) && Fl.Val.is_term(Fl.Val.chain(b1)) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(Fl.Val.chain(b1), Re.Place.value{}),
        and.i(Fl.Val.is_term(a1) && Fl.Val.is_term(Fl.Val.chain(b1)), Re.Val.is_good(a1, Re.Place.value{}),
          and.i(Fl.Val.is_term(a1), Fl.Val.is_term(Fl.Val.chain(b1)),
            and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), hb)), chain.term(b1)),
          and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), hb))),
        ih(Unit{}, and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), hb)))),
    vs, Unit{}, h)

def Two.good(t: Maybe<&2, Fl.Two>) -> Bool:
  match t:
    case Some{Fl.Two{_, a, b}}: Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.value{})
    case None{}: True{}

def Fields.good(t: Maybe<&2, Fl.View>) -> Bool:
  match t:
    case Some{Fl.View{_, vs}}: Re.Val.is_good(vs, Re.Place.fields{})
    case None{}: True{}

def bool.good(b: Bool) -> Ss.T(Re.Val.is_good(Fl.Val.bool(b), Re.Place.value{})):
  match b:
    case True{}: {==}
    case False{}: {==}

# the fields of a constructor
def view.good(v: Fl.Val, +h: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(Fields.good(Fl.Val.view(v))):
  match v:
    case Fl.Val.nat{0n}: {==}
    case Fl.Val.nat{1n+(+n)}: and.i(True{} && Nt.Nat.fits(n), True{}, fits.less(n, 1n+n, le.one(n), h), {==})
    case Fl.Val.u32{U32{_}}: {==}
    case Fl.Val.word{0n, _}: {==}
    case Fl.Val.word{1n+(+n), WCon{+b, _}}:
      and.i(True{} && Re.Val.is_good(Fl.Val.bool(b), Re.Place.value{}), True{} && Nat.is_le(n, Nu.n32()) && True{}, bool.good(b), and.i(Nat.is_le(n, Nu.n32()), True{}, le.pred(n, Nu.n32(), h), {==}))
    case Fl.Val.ctor{_, +vs}: and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), h)
    case Fl.Val.lab{_}: {==}
    case Fl.Val.rfl{}: {==}
    case Fl.Val.opq{}: {==}
    case Fl.Val.tup{_, _, _}: {==}
    case Fl.Val.odd{_}: {==}
    case Fl.Val.fun{_, _}: {==}
    case Fl.Val.exp{_, _}: {==}
    case Fl.Val.nil{}: {==}
    case Fl.Val.con{_, _}: {==}

def view.two(t: Maybe<&2, Fl.View>, h: Ss.T(Fields.good(t))) -> Ss.T(Two.good(Fl.View.two(t))):
  match t:
    case Some{Fl.View{_, +vs}}: chain.good(vs, h)
    case None{}: {==}

# the components of a pair
def two.good(v: Fl.Val, +h: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(Two.good(Fl.Val.two(v))):
  Vf.val.at.f(3n, Maybe<&2, Fl.Two>, v, Fl.Val.two, u => Fl.View.two(Fl.Val.view(u)),
    u => r => @+h0: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> Ss.T(Two.good(r)),
    u => h0 => view.two(Fl.Val.view(u), view.good(u, h0)), {==},
    _ => a1 => b1 => h0 =>
      and.i(Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}),
        and.r(Fl.Val.is_term(a1) && Fl.Val.is_term(b1), Re.Val.is_good(a1, Re.Place.value{}),
          and.l(Fl.Val.is_term(a1) && Fl.Val.is_term(b1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), h0)),
        and.r(Fl.Val.is_term(a1) && Fl.Val.is_term(b1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), h0)))(h)

# A pair as a constructor
# -----------------------

# the list of the fields of a constructor, at most n
def List.good(t: Maybe<&2, Fl.Val>, n: Nat) -> Bool:
  match t:
    case Some{+vs}: Nat.is_le(Fl.Val.length(vs), n) && Re.Val.is_good(vs, Re.Place.fields{})
    case None{}: True{}

def list.con(t: Maybe<&2, Fl.Val>, +a: Fl.Val, +n: Nat, +ha: Ss.T(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{})), +h: Ss.T(List.good(t, n))) -> Ss.T(List.good(Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, t), 1n+n)):
  match t:
    case Some{+vs}:
      and.i(Nat.is_le(Fl.Val.length(vs), n), Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(vs, Re.Place.fields{}),
        and.l(Nat.is_le(Fl.Val.length(vs), n), Re.Val.is_good(vs, Re.Place.fields{}), h),
        and.i(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(vs, Re.Place.fields{}), ha,
          and.r(Nat.is_le(Fl.Val.length(vs), n), Re.Val.is_good(vs, Re.Place.fields{}), h)))
    case None{}: {==}

def end.good(b: Bool, +n: Nat) -> Ss.T(List.good(Fl.Fields.end(b), n)):
  match b:
    case True{}: and.i(Nat.is_le(0n, n), True{}, K.le.of_zero(n), {==})
    case False{}: {==}

def ctor.good(b: Bool, +k: List<&2, Word(8n)>, +vs: Fl.Val, +n: Nat, e: {Nat.is_lt(Fl.Val.length(vs), n) == b : Bool}, h: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(List.good(Fl.Fields.ctor(b, Fl.Val.con{Fl.Val.lab{k}, vs}), n)):
  match b:
    case True{}: and.i(Nat.is_le(1n+Fl.Val.length(vs), n), Re.Val.is_good(vs, Re.Place.fields{}), K.lt.le(Fl.Val.length(vs), n, e), h)
    case False{}: {==}

def fields.view(t: Maybe<&2, Fl.View>, +n: Nat, h: Ss.T(Fields.good(t))) -> Ss.T(List.good(Fl.Fields.view(t, n), n)):
  match t:
    case Some{Fl.View{+k, +vs}}: ctor.good(Nat.is_lt(Fl.Val.length(vs), n), k, vs, n, {==}, h)
    case None{}: {==}

def fields.tup(q: Bk.Quan, +p: Nat, +a: Fl.Val, +b: Fl.Val, +h: Ss.T(Re.Val.is_good(Fl.Val.tup{q, a, b}, Re.Place.value{})),
  ih: Ss.T(Re.Val.is_good(b, Re.Place.value{})) -> Ss.T(List.good(Fl.Val.fields(p, b), p))) -> Ss.T(List.good(Fl.Val.fields(1n+p, Fl.Val.tup{q, a, b}), 1n+p)):
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}:
      list.con(Fl.Val.fields(p, b), a, p, and.i(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}),
        and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h))),
        and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h))),
        ih(and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h)))
    case Bk.Quan.Q2{}:
      list.con(Fl.Val.fields(p, b), a, p, and.i(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}),
        and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h))),
        and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h))),
        ih(and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h)))

def fields.good(n: Nat, v: Fl.Val, +h: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(List.good(Fl.Val.fields(n, v), n)):
  match n:
    case 0n:
      Vf.val.at.f2(0n, 3n, Maybe<&2, Fl.Val>, v, u => Fl.Val.fields(0n, u), u => Fl.Fields.view(Fl.Val.view(u), 0n),
        u => r => @+h0: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> Ss.T(List.good(r, 0n)),
        u => h0 => fields.view(Fl.Val.view(u), 0n, view.good(u, h0)), {==},
        k => _ => end.good(Sd.Name.is_eq(k, Pg.Program.name.unit()), 0n),
        _ => _ => _ => _ => {==})(h)
    case 1n+(+p):
      Vf.val.at.f2(0n, 3n, Maybe<&2, Fl.Val>, v, u => Fl.Val.fields(1n+p, u), u => Fl.Fields.view(Fl.Val.view(u), 1n+p),
        u => r => @+h0: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> Ss.T(List.good(r, 1n+p)),
        u => h0 => fields.view(Fl.Val.view(u), 1n+p, view.good(u, h0)), {==},
        k => _ => end.good(Sd.Name.is_eq(k, Pg.Program.name.unit()), 1n+p),
        q => a => b => h0 => fields.tup(q, p, a, b, h0, hb => fields.good(p, b, hb)))(h)

def of.good(t: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +h: Ss.T(List.good(t, 15n))) -> Ss.T(Re.Val.is_good(Fl.Norm.of(k, t), Re.Place.value{})):
  match t:
    case Some{+vs}:
      and.i(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), K.le.lt(Fl.Val.length(vs), Nu.n16(), and.l(Nat.is_le(Fl.Val.length(vs), 15n), Re.Val.is_good(vs, Re.Place.fields{}), h)), and.r(Nat.is_le(Fl.Val.length(vs), 15n), Re.Val.is_good(vs, Re.Place.fields{}), h))
    case None{}: {==}

def Maybe.good(t: Maybe<&2, Fl.Val>) -> Bool:
  match t:
    case Some{v}: Re.Val.is_good(v, Re.Place.value{})
    case None{}: True{}

def norm.tup(q: Bk.Quan, a: Fl.Val, +b: Fl.Val, +h: Ss.T(Re.Val.is_good(Fl.Val.tup{q, a, b}, Re.Place.value{}))) -> Ss.T(Maybe.good(Fl.Val.norm(Fl.Val.tup{q, a, b}))):
  match q:
    case Bk.Quan.Q0{}:
      Vf.val.at.f(0n, Maybe<&2, Fl.Val>, a, u => Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q0{}, u, b}), _ => None{}, _ => r => Ss.T(Maybe.good(r)), _ => {==}, {==}, _ => {==})
    case Bk.Quan.Q1{}:
      Vf.val.at.f(0n, Maybe<&2, Fl.Val>, a, u => Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q1{}, u, b}), _ => None{},
        u => r => @+h0: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q1{}, u, b}, Re.Place.value{})) -> Ss.T(Maybe.good(r)),
        _ => _ => {==}, {==},
        k => h0 => of.good(Fl.Val.fields(15n, b), k, fields.good(15n, b, and.r(True{} && Fl.Val.is_term(b) && True{}, Re.Val.is_good(b, Re.Place.value{}), h0))))(h)
    case Bk.Quan.Q2{}:
      Vf.val.at.f(0n, Maybe<&2, Fl.Val>, a, u => Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q2{}, u, b}), _ => None{},
        u => r => @+h0: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q2{}, u, b}, Re.Place.value{})) -> Ss.T(Maybe.good(r)),
        _ => _ => {==}, {==},
        k => h0 => of.good(Fl.Val.fields(15n, b), k, fields.good(15n, b, and.r(True{} && Fl.Val.is_term(b) && True{}, Re.Val.is_good(b, Re.Place.value{}), h0))))(h)

# what Code.norm gives
def norm.good(v: Fl.Val, +h: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(Maybe.good(Fl.Val.norm(v))):
  match v:
    case Fl.Val.tup{+q, +a, +b}: norm.tup(q, a, b, h)
    case Fl.Val.ctor{_, _}: h
    case Fl.Val.nat{_}: h
    case Fl.Val.u32{_}: h
    case Fl.Val.word{_, _}: h
    case Fl.Val.lab{_}: {==}
    case Fl.Val.rfl{}: {==}
    case Fl.Val.opq{}: {==}
    case Fl.Val.odd{_}: {==}
    case Fl.Val.fun{_, _}: {==}
    case Fl.Val.exp{_, _}: {==}
    case Fl.Val.nil{}: {==}
    case Fl.Val.con{_, _}: {==}
