import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ./prims.bend as RP
import ./nth.bend as RN
import ./walk.bend as Wk
import ./walk_prj.bend as WP
import ./unpack.bend as Up

# Small lemmas
# ------------

def wfw.ne_absurd(-G: Type, +a: U32, +b: U32, +hne: {U32.is_eq(a, b) == False{} : Bool}, +e: {a == b : U32}) -> G:
  +e1 = Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b, e)
  +e2 = Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{}, e1, Wk.wk.u32_eq_refl(b))
  K.bool.ff(G, Equal.trans(Bool, False{}, U32.is_eq(a, b), True{}, Equal.sym(Bool, U32.is_eq(a, b), False{}, hne), e2))

def wfw.and_t(k: Bool) -> {(k && True{}) == k : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      {==}

def wfw.and_u32(a: Bool, b: Bool) -> {U32.and(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(a && b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def wfw.tag_is(+x: Hp.Cx, +S: Cr.Cir.State, +c: U32, +t: Bk.Term, +kk: U32,
  +hat: {Hp.V.is(Hp.V.at(x, S, c, 0n), t) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(S), c) == kk : U32},
  +hk: {Hp.V.tag.of(kk) == kk : U32}) -> {Hp.V.tag(t) == kk : U32}:
  +et = Wk.wk.v_is_some(Hp.V.at(x, S, c, 0n), t, hat)
  +ht = Hp.view.tag(U32.to_nat(Lg.St.next(S)), x, Lg.St.cells(S), c, 0n, t, et)
  Equal.trans(U32, Hp.V.tag(t), Hp.V.tag.of(Hp.Tg(Lg.St.cells(S), c)), kk, Equal.sym(U32, Hp.V.tag.of(Hp.Tg(Lg.St.cells(S), c)), Hp.V.tag(t), ht),
    Equal.trans(U32, Hp.V.tag.of(Hp.Tg(Lg.St.cells(S), c)), Hp.V.tag.of(kk), kk,
      Equal.cong(U32, U32, z => Hp.V.tag.of(z), Hp.Tg(Lg.St.cells(S), c), kk, htg), hk))

def wfw.lam_qn(+x: Hp.Cx, +S: Cr.Cir.State, +c: U32, +p: Bk.Quan, +f: Bk.Term,
  +hat: {Hp.V.is(Hp.V.at(x, S, c, 0n), Bk.Term.Lam{p, f}) == True{} : Bool}) ->
  {Hp.Qn(Lg.St.cells(S), c) == Mc.Img.quan(p) : U32}:
  Wk.wk.u32_eq_ok(Hp.Qn(Lg.St.cells(S), c), Mc.Img.quan(p),
    Wk.wk.chk_q(x, Lg.St.cells(S), c, 0n, Bk.Term.Lam{p, f},
      Hp.view.chk(U32.to_nat(Lg.St.next(S)), x, Lg.St.cells(S), c, 0n, Bk.Term.Lam{p, f},
        Wk.wk.v_is_some(Hp.V.at(x, S, c, 0n), Bk.Term.Lam{p, f}, hat))))

# AM steps
# --------

def wfw.am_prj(+ds: List<&2, Bk.Def>, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +r: Bk.Quan,
  +a: Bk.Term, +b: Bk.Term, +rest: List<&2, A.Ag>, +hl: {El.Quan.live(q) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Bk.Term.Tup{r, a, b}}, rest}) ==
    A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}}) : A.AW}:
  %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {A.AM.walk.if(_, A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}})) ==
      A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}}) : A.AW}
  {==}

def wfw.am_mat(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +kn: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, A.Ag>, +hl: {El.Quan.live(q) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) ==
    A.AM.walk.pick(Sd.Name.is_eq(j, k0), A.AM.walk(ds, hh, e, rest), A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest})) : A.AW}:
  %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {A.AM.walk.if(_, A.AM.walk.pick(Sd.Name.is_eq(j, k0), A.AM.walk(ds, hh, e, rest), A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}))) ==
      A.AM.walk.pick(Sd.Name.is_eq(j, k0), A.AM.walk(ds, hh, e, rest), A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest})) : A.AW}
  {==}

def wfw.am_hit(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +kn: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, A.Ag>, +hl: {El.Quan.live(q) == True{} : Bool},
  +hn: {Sd.Name.is_eq(j, k0) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) == A.AM.walk(ds, hh, e, rest) : A.AW}:
  +e1 = wfw.am_mat(ds, k0, hh, mm, e, q, kn, j, rest, hl)
  {(%hn : {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) ==
      A.AM.walk.pick(_, A.AM.walk(ds, hh, e, rest), A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest})) : A.AW}; e1) :
    {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) == A.AM.walk(ds, hh, e, rest) : A.AW}}

def wfw.am_miss(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +kn: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, A.Ag>, +hl: {El.Quan.live(q) == True{} : Bool},
  +hn: {Sd.Name.is_eq(j, k0) == False{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) ==
    A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) : A.AW}:
  +e1 = wfw.am_mat(ds, k0, hh, mm, e, q, kn, j, rest, hl)
  {(%hn : {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) ==
      A.AM.walk.pick(_, A.AM.walk(ds, hh, e, rest), A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest})) : A.AW}; e1) :
    {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) ==
      A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) : A.AW}}

def wfw.am_lam(+ds: List<&2, Bk.Def>, +p: Bk.Quan, +f: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +k: Bool, +x0: Bk.Term, +rest: List<&2, A.Ag>, +hb: {El.Quan.binds(p, q, x0) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Lam{p, f}, e, Con{A.Ag{q, k, x0}, rest}) == A.AM.walk(ds, f, Con{A.Ag{q, k, x0}, e}, rest) : A.AW}:
  %Equal.sym(Bool, El.Quan.binds(p, q, x0), True{}, hb) :
    {A.AM.walk.if(_, A.AM.walk(ds, f, Con{A.Ag{q, k, x0}, e}, rest)) == A.AM.walk(ds, f, Con{A.Ag{q, k, x0}, e}, rest) : A.AW}
  {==}

def wfw.binds(p: Bk.Quan, q: Bk.Quan, +x0: Bk.Term, +hp: {U32.is_zero(Mc.Img.quan(p)) == False{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool}, +hd: {El.Term.is_data(x0) == True{} : Bool}) ->
  {El.Quan.binds(p, q, x0) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} _:
      K.bool.ff({El.Quan.binds(Bk.Quan.Q0{}, q, x0) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hp))
    case _ Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.binds(p, Bk.Quan.Q0{}, x0) == True{} : Bool}, hq)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      hd
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      hd


def wfw.prj_of(t: Bk.Term, +ht: {Hp.V.tag(t) == 11 : U32}, -G: Type,
  k: @+a: Bk.Term -> @+e: {t == Bk.Term.Prj{a} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      wfw.ne_absurd(G, 0, 11, {==}, ht)
    case Bk.Term.Ref{_}:
      wfw.ne_absurd(G, 1, 11, {==}, ht)
    case Bk.Term.Ann{_, _}:
      wfw.ne_absurd(G, 2, 11, {==}, ht)
    case Bk.Term.Let{_, _, _}:
      wfw.ne_absurd(G, 3, 11, {==}, ht)
    case Bk.Term.Typ{_}:
      wfw.ne_absurd(G, 4, 11, {==}, ht)
    case Bk.Term.Min{_, _}:
      wfw.ne_absurd(G, 5, 11, {==}, ht)
    case Bk.Term.All{_, _, _}:
      wfw.ne_absurd(G, 6, 11, {==}, ht)
    case Bk.Term.Lam{_, _}:
      wfw.ne_absurd(G, 7, 11, {==}, ht)
    case Bk.Term.App{_, _, _}:
      wfw.ne_absurd(G, 8, 11, {==}, ht)
    case Bk.Term.Sig{_, _, _}:
      wfw.ne_absurd(G, 9, 11, {==}, ht)
    case Bk.Term.Tup{_, _, _}:
      wfw.ne_absurd(G, 10, 11, {==}, ht)
    case Bk.Term.Prj{+a}:
      k(a, {==})
    case Bk.Term.Enu{_}:
      wfw.ne_absurd(G, 12, 11, {==}, ht)
    case Bk.Term.Lab{_}:
      wfw.ne_absurd(G, 13, 11, {==}, ht)
    case Bk.Term.Mat{_, _, _}:
      wfw.ne_absurd(G, 14, 11, {==}, ht)
    case Bk.Term.Efq{}:
      wfw.ne_absurd(G, 15, 11, {==}, ht)
    case Bk.Term.Eql{_, _, _}:
      wfw.ne_absurd(G, 16, 11, {==}, ht)
    case Bk.Term.Rfl{}:
      wfw.ne_absurd(G, 17, 11, {==}, ht)
    case Bk.Term.Rwt{_, _, _}:
      wfw.ne_absurd(G, 18, 11, {==}, ht)

def wfw.lam_of(t: Bk.Term, +ht: {Hp.V.tag(t) == 7 : U32}, -G: Type,
  k: @+a: Bk.Quan -> @+b: Bk.Term -> @+e: {t == Bk.Term.Lam{a, b} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      wfw.ne_absurd(G, 0, 7, {==}, ht)
    case Bk.Term.Ref{_}:
      wfw.ne_absurd(G, 1, 7, {==}, ht)
    case Bk.Term.Ann{_, _}:
      wfw.ne_absurd(G, 2, 7, {==}, ht)
    case Bk.Term.Let{_, _, _}:
      wfw.ne_absurd(G, 3, 7, {==}, ht)
    case Bk.Term.Typ{_}:
      wfw.ne_absurd(G, 4, 7, {==}, ht)
    case Bk.Term.Min{_, _}:
      wfw.ne_absurd(G, 5, 7, {==}, ht)
    case Bk.Term.All{_, _, _}:
      wfw.ne_absurd(G, 6, 7, {==}, ht)
    case Bk.Term.Lam{+a, +b}:
      k(a, b, {==})
    case Bk.Term.App{_, _, _}:
      wfw.ne_absurd(G, 8, 7, {==}, ht)
    case Bk.Term.Sig{_, _, _}:
      wfw.ne_absurd(G, 9, 7, {==}, ht)
    case Bk.Term.Tup{_, _, _}:
      wfw.ne_absurd(G, 10, 7, {==}, ht)
    case Bk.Term.Prj{_}:
      wfw.ne_absurd(G, 11, 7, {==}, ht)
    case Bk.Term.Enu{_}:
      wfw.ne_absurd(G, 12, 7, {==}, ht)
    case Bk.Term.Lab{_}:
      wfw.ne_absurd(G, 13, 7, {==}, ht)
    case Bk.Term.Mat{_, _, _}:
      wfw.ne_absurd(G, 14, 7, {==}, ht)
    case Bk.Term.Efq{}:
      wfw.ne_absurd(G, 15, 7, {==}, ht)
    case Bk.Term.Eql{_, _, _}:
      wfw.ne_absurd(G, 16, 7, {==}, ht)
    case Bk.Term.Rfl{}:
      wfw.ne_absurd(G, 17, 7, {==}, ht)
    case Bk.Term.Rwt{_, _, _}:
      wfw.ne_absurd(G, 18, 7, {==}, ht)

def wfw.mat_of(t: Bk.Term, +ht: {Hp.V.tag(t) == 14 : U32}, -G: Type,
  k: @+a: List<&2, Word(8n)> -> @+b: Bk.Term -> @+c: Bk.Term -> @+e: {t == Bk.Term.Mat{a, b, c} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      wfw.ne_absurd(G, 0, 14, {==}, ht)
    case Bk.Term.Ref{_}:
      wfw.ne_absurd(G, 1, 14, {==}, ht)
    case Bk.Term.Ann{_, _}:
      wfw.ne_absurd(G, 2, 14, {==}, ht)
    case Bk.Term.Let{_, _, _}:
      wfw.ne_absurd(G, 3, 14, {==}, ht)
    case Bk.Term.Typ{_}:
      wfw.ne_absurd(G, 4, 14, {==}, ht)
    case Bk.Term.Min{_, _}:
      wfw.ne_absurd(G, 5, 14, {==}, ht)
    case Bk.Term.All{_, _, _}:
      wfw.ne_absurd(G, 6, 14, {==}, ht)
    case Bk.Term.Lam{_, _}:
      wfw.ne_absurd(G, 7, 14, {==}, ht)
    case Bk.Term.App{_, _, _}:
      wfw.ne_absurd(G, 8, 14, {==}, ht)
    case Bk.Term.Sig{_, _, _}:
      wfw.ne_absurd(G, 9, 14, {==}, ht)
    case Bk.Term.Tup{_, _, _}:
      wfw.ne_absurd(G, 10, 14, {==}, ht)
    case Bk.Term.Prj{_}:
      wfw.ne_absurd(G, 11, 14, {==}, ht)
    case Bk.Term.Enu{_}:
      wfw.ne_absurd(G, 12, 14, {==}, ht)
    case Bk.Term.Lab{_}:
      wfw.ne_absurd(G, 13, 14, {==}, ht)
    case Bk.Term.Mat{+a, +b, +c}:
      k(a, b, c, {==})
    case Bk.Term.Efq{}:
      wfw.ne_absurd(G, 15, 14, {==}, ht)
    case Bk.Term.Eql{_, _, _}:
      wfw.ne_absurd(G, 16, 14, {==}, ht)
    case Bk.Term.Rfl{}:
      wfw.ne_absurd(G, 17, 14, {==}, ht)
    case Bk.Term.Rwt{_, _, _}:
      wfw.ne_absurd(G, 18, 14, {==}, ht)




def wfw.aux_m(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +h: Bk.Term, +m: Bk.Term,
  p: {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} &
     (({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})) &
      ({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), m) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})))) ->
  {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), m) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool}):
  match p:
    case Tuple{_, q}:
      match q:
        case Tuple{_, rm}:
          rm

def wfw.aux_h(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +h: Bk.Term, +m: Bk.Term,
  p: {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} &
     (({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})) &
      ({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), m) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})))) ->
  {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool}):
  match p:
    case Tuple{_, q}:
      match q:
        case Tuple{rh, _}:
          rh

def wfw.aux_p(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +h: Bk.Term, +m: Bk.Term,
  p: {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} &
     (({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})) &
      ({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), m) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})))) ->
  {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool}:
  match p:
    case Tuple{hp, _}:
      hp


# The search loop over a Mat chain (register 11)
# ----------------------------------------------

def wfw.lcond(+lab: U32) -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.ne(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(lab)))

def wfw.lbody() -> Cr.Cir.Stmt:
  Mc.M.set(11n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(11n))))

def wfw.loop_econd(+S: Cr.Cir.State, +lab: U32, +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32, +r16: U32, +c: U32,
  +hcell: {Lg.St.is_cell(S, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, wfw.lcond(lab), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16])) == Some{Bool.to_u32((U32.is_eq(Hp.Tg(Lg.St.cells(S), c), 14) && U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c), lab)))} : Maybe<&2, U32>}:
  match S:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +RSc = {[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16] : List<&2, U32>}
      +St = Wk.wk.with_regs(s, RSc)
      +hc2 = WP.wp.cell_wr(s, RSc, c, hcell)
      +hg = Wk.wk.wr_g(True{}, s, RSc, 11n)
      +etag = Wk.wk.eval_tag(True{}, Mc.M.g(11n), St, c, hg, hc2)
      +e1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), St, Hp.Tg(cl, c), 14, etag, {==})
      +ef2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(11n), St, c, hg, hc2)
      +e2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(lab), St, Hp.Fd(2n, cl, c), lab, ef2, {==})
      +b1 = U32.is_eq(Hp.Tg(cl, c), 14)
      +b2 = U32.is_ne(Hp.Fd(2n, cl, c), lab)
      +e3 = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.ne(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(lab)),
        St, Bool.to_u32(b1), Bool.to_u32(b2), e1, e2)
      Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, wfw.lcond(lab), St), Some{U32.and(Bool.to_u32(b1), Bool.to_u32(b2))},
        Some{Bool.to_u32(b1 && b2)}, e3, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(b1), Bool.to_u32(b2)),
          Bool.to_u32(b1 && b2), wfw.and_u32(b1, b2)))

# the loop leaves at a cell that is not a Mat
def wfw.loop_done(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +S: Cr.Cir.State, +b: Nat, +lab: U32, +nm: List<&2, Word(8n)>,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kn: Bool, +xs: List<&2, A.Ag>,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  hic: @+c0: U32 -> @+hi0: {Hp.V.img(x, Lg.St.cells(S), c0) == True{} : Bool} -> {Lg.St.is_cell(S, c0) == True{} : Bool},
  +hlive: {El.Quan.live(q) == True{} : Bool},
  +hnm: {Hp.V.name(Hp.Cx.ks(x), lab) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
  +hid: {lab == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32},
  +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32, +r16: U32,
  -K: Cr.Cir.State -> Type,
  +t: Bk.Term, +c: U32,
  +hnt: {U32.is_eq(Hp.V.tag(t), 14) == False{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(S), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, S, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c), x) == True{} : Bool},
  k: @+c2: U32 -> @+t2: Bk.Term ->
    @+himg2: {Hp.V.img(x, Lg.St.cells(S), c2) == True{} : Bool} ->
    @+hat2: {Hp.V.is(Hp.V.at(x, S, c2, 0n), t2) == True{} : Bool} ->
    @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c2), x) == True{} : Bool} ->
    @+hx: {(U32.is_eq(Hp.Tg(Lg.St.cells(S), c2), 14) && U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c2), lab)) == False{} : Bool} ->
    @+hw: {A.AM.walk(ds, t, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) == A.AM.walk(ds, t2, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) : A.AW} ->
    K(Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c2, r12, r13, r14, r15, r16]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No):
  +bb = (U32.is_eq(Hp.Tg(Lg.St.cells(S), c), 14) && U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c), lab))
  +econd = wfw.loop_econd(S, lab, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, c, hic(c, himg))
  K.bool.case(bb, Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No),
    ht => (
      +h1 = K.bool.and_l(U32.is_eq(Hp.Tg(Lg.St.cells(S), c), 14), U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c), lab), ht)
      +et = wfw.tag_is(x, S, c, t, 14, hat, Wk.wk.u32_eq_ok(Hp.Tg(Lg.St.cells(S), c), 14, h1), {==})
      wfw.ne_absurd(Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No),
        Hp.V.tag(t), 14, hnt, et)),
    hf => (
      +hz = {(%Equal.sym(Bool, bb, False{}, hf) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) : {U32.is_zero(Bool.to_u32(bb)) == True{} : Bool}}
      Lg.tot.while.done.go(funcs, True{}, wfw.lcond(lab), wfw.lbody(), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No, Bool.to_u32(bb), econd, hz,
        k(c, t, himg, hat, hwin, hf, {==}))))

def wfw.loop_mat(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +S: Cr.Cir.State, +b: Nat, +lab: U32, +nm: List<&2, Word(8n)>,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kn: Bool, +xs: List<&2, A.Ag>,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  hic: @+c0: U32 -> @+hi0: {Hp.V.img(x, Lg.St.cells(S), c0) == True{} : Bool} -> {Lg.St.is_cell(S, c0) == True{} : Bool},
  +hlive: {El.Quan.live(q) == True{} : Bool},
  +hnm: {Hp.V.name(Hp.Cx.ks(x), lab) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
  +hid: {lab == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32},
  +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32, +r16: U32,
  -K: Cr.Cir.State -> Type,
  +k0: List<&2, Word(8n)>, +hm: Bk.Term, +mm: Bk.Term, +c: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(S), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, S, c, 0n), Bk.Term.Mat{k0, hm, mm}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c), x) == True{} : Bool},
  rec: @+c1: U32 ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(S), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, S, c1, 0n), mm) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c1), x) == True{} : Bool} ->
    (@+c2: U32 -> @+t2: Bk.Term ->
    @+himg2: {Hp.V.img(x, Lg.St.cells(S), c2) == True{} : Bool} ->
    @+hat2: {Hp.V.is(Hp.V.at(x, S, c2, 0n), t2) == True{} : Bool} ->
    @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c2), x) == True{} : Bool} ->
    @+hx: {(U32.is_eq(Hp.Tg(Lg.St.cells(S), c2), 14) && U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c2), lab)) == False{} : Bool} ->
    @+hw: {A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) == A.AM.walk(ds, t2, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) : A.AW} ->
    K(Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c2, r12, r13, r14, r15, r16]))) ->
    Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c1, r12, r13, r14, r15, r16]), b, K, Lg.No),
  k: @+c2: U32 -> @+t2: Bk.Term ->
    @+himg2: {Hp.V.img(x, Lg.St.cells(S), c2) == True{} : Bool} ->
    @+hat2: {Hp.V.is(Hp.V.at(x, S, c2, 0n), t2) == True{} : Bool} ->
    @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c2), x) == True{} : Bool} ->
    @+hx: {(U32.is_eq(Hp.Tg(Lg.St.cells(S), c2), 14) && U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c2), lab)) == False{} : Bool} ->
    @+hw: {A.AM.walk(ds, Bk.Term.Mat{k0, hm, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) == A.AM.walk(ds, t2, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) : A.AW} ->
    K(Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c2, r12, r13, r14, r15, r16]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No):
  match S:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +RSc = {[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16] : List<&2, U32>}
      +St = Wk.wk.with_regs(s, RSc)
      +bb = (U32.is_eq(Hp.Tg(cl, c), 14) && U32.is_ne(Hp.Fd(2n, cl, c), lab))
      +hcell = hic(c, himg)
      +econd = wfw.loop_econd(s, lab, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, c, hcell)
      -LOOP = Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), St, b, K, Lg.No)
      K.bool.case(bb, LOOP,
        ht => (
          +hne = K.bool.not_t(U32.is_eq(Hp.Fd(2n, cl, c), lab), K.bool.and_r(U32.is_eq(Hp.Tg(cl, c), 14), U32.is_ne(Hp.Fd(2n, cl, c), lab), ht))
          +hz = {(%Equal.sym(Bool, bb, True{}, ht) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) : {U32.is_zero(Bool.to_u32(bb)) == False{} : Bool}}
          +etm = Wk.wk.v_is_some(Hp.V.at(x, s, c, 0n), Bk.Term.Mat{k0, hm, mm}, hat)
          pn = Wk.wk.v_mat_name(U32.to_nat(nx), x, cl, c, k0, hm, mm, etm)
          +en2 = WP.wp.p1({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c)) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>},
            {Hp.Fd(2n, cl, c) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32}, pn)
          +ei2 = WP.wp.p2({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c)) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>},
            {Hp.Fd(2n, cl, c) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32}, pn)
          +eiff = Wk.wk.name_eq_iff(Hp.Cx.ks(x), lab, Hp.Fd(2n, cl, c), nm, k0, hnm, hid, en2, ei2)
          +hnmf = Equal.trans(Bool, Sd.Name.is_eq(nm, k0), U32.is_eq(lab, Hp.Fd(2n, cl, c)), False{},
            Equal.sym(Bool, U32.is_eq(lab, Hp.Fd(2n, cl, c)), Sd.Name.is_eq(nm, k0), eiff),
            Wk.wk.u32_ne_sym(Hp.Fd(2n, cl, c), lab, hne))
          +ewm = wfw.am_miss(ds, k0, hm, mm, e, q, kn, nm, xs, hlive, hnmf)
          +etg = Wk.wk.u32_eq_ok(Hp.Tg(cl, c), 14, K.bool.and_l(U32.is_eq(Hp.Tg(cl, c), 14), U32.is_ne(Hp.Fd(2n, cl, c), lab), ht))
          aux = Wk.wk.img_mat_aux(x, s, c, k0, hm, mm, h307, himg, hat, hwin, etg)
          +himg_p = wfw.aux_p(x, s, c, hm, mm, aux)
          +mmp = wfw.aux_m(x, s, c, hm, mm, aux)
          +himg_m = WP.wp.p1({Hp.V.img(x, cl, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))) == True{} : Bool}, {Hp.V.is(Hp.V.at(x, s, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c)), 0n), mm) == True{} : Bool} & {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nx), cl, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))), x) == True{} : Bool}, mmp)
          +hat_m = WP.wp.p1({Hp.V.is(Hp.V.at(x, s, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c)), 0n), mm) == True{} : Bool}, {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nx), cl, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))), x) == True{} : Bool}, WP.wp.p2({Hp.V.img(x, cl, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))) == True{} : Bool}, {Hp.V.is(Hp.V.at(x, s, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c)), 0n), mm) == True{} : Bool} & {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nx), cl, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))), x) == True{} : Bool}, mmp))
          +hwin_m = WP.wp.p2({Hp.V.is(Hp.V.at(x, s, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c)), 0n), mm) == True{} : Bool}, {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nx), cl, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))), x) == True{} : Bool}, WP.wp.p2({Hp.V.img(x, cl, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))) == True{} : Bool}, {Hp.V.is(Hp.V.at(x, s, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c)), 0n), mm) == True{} : Bool} & {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nx), cl, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))), x) == True{} : Bool}, mmp))
          +hcp = hic(Hp.Fd(3n, cl, c), himg_p)
          +hg = Wk.wk.wr_g(True{}, s, RSc, 11n)
          +hc2 = WP.wp.cell_wr(s, RSc, c, hcell)
          +ef3 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(11n), St, c, hg, hc2)
          +ef33 = Wk.wk.eval_field(True{}, 3n, Mc.M.f(3n, Mc.M.g(11n)), St, Hp.Fd(3n, cl, c), ef3, WP.wp.cell_wr(s, RSc, Hp.Fd(3n, cl, c), hcp))
          +cm = Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))
          q = rec(cm, himg_m, hat_m, hwin_m, c2 => t2 => i2 => a2 => w2 => hx => hw =>
            k(c2, t2, i2, a2, w2, hx, Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Mat{k0, hm, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}),
              A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}), A.AM.walk(ds, t2, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}), ewm, hw)))
          tbody = Wk.wk.set_wr1(funcs, True{}, 11n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(11n))), s, RSc, b,
            x2 => Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), x2, b, K, Lg.No), cm, ef33, {==}, q)
          Lg.tot.while.step.go(funcs, True{}, wfw.lcond(lab), wfw.lbody(), St, b, K, Lg.No, Bool.to_u32(bb), econd, hz, tbody)),
        hf => (
          +hz = {(%Equal.sym(Bool, bb, False{}, hf) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) : {U32.is_zero(Bool.to_u32(bb)) == True{} : Bool}}
          Lg.tot.while.done.go(funcs, True{}, wfw.lcond(lab), wfw.lbody(), St, b, K, Lg.No, Bool.to_u32(bb), econd, hz,
            k(c, Bk.Term.Mat{k0, hm, mm}, himg, hat, hwin, hf, {==}))))


def wfw.loop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +S: Cr.Cir.State, +b: Nat, +lab: U32, +nm: List<&2, Word(8n)>,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kn: Bool, +xs: List<&2, A.Ag>,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  hic: @+c0: U32 -> @+hi0: {Hp.V.img(x, Lg.St.cells(S), c0) == True{} : Bool} -> {Lg.St.is_cell(S, c0) == True{} : Bool},
  +hlive: {El.Quan.live(q) == True{} : Bool},
  +hnm: {Hp.V.name(Hp.Cx.ks(x), lab) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
  +hid: {lab == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32},
  +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32, +r16: U32,
  -K: Cr.Cir.State -> Type,
  t: Bk.Term, +c: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(S), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, S, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c), x) == True{} : Bool},
  k: @+c2: U32 -> @+t2: Bk.Term ->
    @+himg2: {Hp.V.img(x, Lg.St.cells(S), c2) == True{} : Bool} ->
    @+hat2: {Hp.V.is(Hp.V.at(x, S, c2, 0n), t2) == True{} : Bool} ->
    @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c2), x) == True{} : Bool} ->
    @+hx: {(U32.is_eq(Hp.Tg(Lg.St.cells(S), c2), 14) && U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c2), lab)) == False{} : Bool} ->
    @+hw: {A.AM.walk(ds, t, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) == A.AM.walk(ds, t2, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) : A.AW} ->
    K(Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c2, r12, r13, r14, r15, r16]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No):
  match t:
    case Bk.Term.Var{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Var{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Ref{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Ref{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Ann{+a0, +a1}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Ann{a0, a1}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Let{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Let{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Typ{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Typ{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Min{+a0, +a1}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Min{a0, a1}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.All{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.All{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Lam{+a0, +a1}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Lam{a0, a1}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.App{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.App{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Sig{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Sig{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Tup{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Tup{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Prj{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Prj{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Enu{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Enu{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Lab{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Lab{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Mat{+k0, +hm, +mm}:
      wfw.loop_mat(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, k0, hm, mm, c, himg, hat, hwin,
        wfw.loop(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, mm), k)
    case Bk.Term.Efq{}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Efq{}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Eql{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Eql{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Rfl{}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Rfl{}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Rwt{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hic, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Rwt{a0, a1, a2}, c, {==}, himg, hat, hwin, k)

# the fast path of a T.word value (Fn.walk.prj.word): a step, or register 16 stays 0
def wfw.fast_word(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b12: U32, +b13: U32, +b14: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 19 : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.Fn.walk.prj.word(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  ?TODO
