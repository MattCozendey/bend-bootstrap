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
import ./walk_cases.bend as Wc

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




def wfw.tri_elim(-A: Data, -B: Data, -C: Data, -G: Type, p: A & (B & C), k: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  match p:
    case Tuple{+a, q}:
      Wk.wk.pair_elim(B, C, G, q, b => c => k(a, b, c))

def wfw.mat_aux_elim(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +h: Bk.Term, +m: Bk.Term, -G: Type,
  p: {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} &
     (({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})) &
      ({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), m) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool}))),
  k: @+hp: {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} ->
     ({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})) ->
     ({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), m) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})) -> G) -> G:
  match p:
    case Tuple{+hp, q}:
      match q:
        case Tuple{qh, qm}:
          k(hp, qh, qm)


def wfw.bcase(+b: Bool, -A: Type, -G: Type, a: A, t: @+h: {b == True{} : Bool} -> A -> G, f: @+h: {b == False{} : Bool} -> A -> G) -> G:
  match b:
    case True{}:
      t({==}, a)
    case False{}:
      f({==}, a)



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
  +hfx: {Hp.Fix(x, S) == True{} : Bool},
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
    @+hsz: {Nat.is_le(Pg.Term.size(t2), Pg.Term.size(t)) == True{} : Bool} ->
    K(Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c2, r12, r13, r14, r15, r16]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No):
  +bb = (U32.is_eq(Hp.Tg(Lg.St.cells(S), c), 14) && U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c), lab))
  +econd = wfw.loop_econd(S, lab, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, c, Wk.wk.fix_is_cell_img(x, S, c, hfx, himg))
  K.bool.case(bb, Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No),
    ht => (
      +h1 = K.bool.and_l(U32.is_eq(Hp.Tg(Lg.St.cells(S), c), 14), U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c), lab), ht)
      +et = wfw.tag_is(x, S, c, t, 14, hat, Wk.wk.u32_eq_ok(Hp.Tg(Lg.St.cells(S), c), 14, h1), {==})
      wfw.ne_absurd(Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No),
        Hp.V.tag(t), 14, hnt, et)),
    hf => (
      +hz = {(%Equal.sym(Bool, bb, False{}, hf) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) : {U32.is_zero(Bool.to_u32(bb)) == True{} : Bool}}
      Lg.tot.while.done.go(funcs, True{}, wfw.lcond(lab), wfw.lbody(), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No, Bool.to_u32(bb), econd, hz,
        k(c, t, himg, hat, hwin, hf, {==}, Wk.wk.nat_le_refl(Pg.Term.size(t))))))

def wfw.loop_mat(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +S: Cr.Cir.State, +b: Nat, +lab: U32, +nm: List<&2, Word(8n)>,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kn: Bool, +xs: List<&2, A.Ag>,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfx: {Hp.Fix(x, S) == True{} : Bool},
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
    @+hsz: {Nat.is_le(Pg.Term.size(t2), Pg.Term.size(mm)) == True{} : Bool} ->
    K(Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c2, r12, r13, r14, r15, r16]))) ->
    Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c1, r12, r13, r14, r15, r16]), b, K, Lg.No),
  k: @+c2: U32 -> @+t2: Bk.Term ->
    @+himg2: {Hp.V.img(x, Lg.St.cells(S), c2) == True{} : Bool} ->
    @+hat2: {Hp.V.is(Hp.V.at(x, S, c2, 0n), t2) == True{} : Bool} ->
    @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c2), x) == True{} : Bool} ->
    @+hx: {(U32.is_eq(Hp.Tg(Lg.St.cells(S), c2), 14) && U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c2), lab)) == False{} : Bool} ->
    @+hw: {A.AM.walk(ds, Bk.Term.Mat{k0, hm, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) == A.AM.walk(ds, t2, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(t2), Pg.Term.size(Bk.Term.Mat{k0, hm, mm})) == True{} : Bool} ->
    K(Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c2, r12, r13, r14, r15, r16]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No):
  match S:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +RSc = {[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16] : List<&2, U32>}
      +St = Wk.wk.with_regs(s, RSc)
      +bb = (U32.is_eq(Hp.Tg(cl, c), 14) && U32.is_ne(Hp.Fd(2n, cl, c), lab))
      +hcell = Wk.wk.fix_is_cell_img(x, S, c, hfx, himg)
      +econd = wfw.loop_econd(s, lab, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, c, hcell)
      -LOOP = Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), St, b, K, Lg.No)
      wfw.bcase(bb, @+c2: U32 -> @+t2: Bk.Term ->
    @+himg2: {Hp.V.img(x, Lg.St.cells(S), c2) == True{} : Bool} ->
    @+hat2: {Hp.V.is(Hp.V.at(x, S, c2, 0n), t2) == True{} : Bool} ->
    @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c2), x) == True{} : Bool} ->
    @+hx: {(U32.is_eq(Hp.Tg(Lg.St.cells(S), c2), 14) && U32.is_ne(Hp.Fd(2n, Lg.St.cells(S), c2), lab)) == False{} : Bool} ->
    @+hw: {A.AM.walk(ds, Bk.Term.Mat{k0, hm, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) == A.AM.walk(ds, t2, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(t2), Pg.Term.size(Bk.Term.Mat{k0, hm, mm})) == True{} : Bool} ->
    K(Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c2, r12, r13, r14, r15, r16])), LOOP, k,
        ht => k => (
          +hne = K.bool.not_t(U32.is_eq(Hp.Fd(2n, cl, c), lab), K.bool.and_r(U32.is_eq(Hp.Tg(cl, c), 14), U32.is_ne(Hp.Fd(2n, cl, c), lab), ht))
          +hz = {(%Equal.sym(Bool, bb, True{}, ht) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) : {U32.is_zero(Bool.to_u32(bb)) == False{} : Bool}}
          +etm = Wk.wk.v_is_some(Hp.V.at(x, s, c, 0n), Bk.Term.Mat{k0, hm, mm}, hat)
          Wk.wk.pair_elim({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c)) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>},
            {Hp.Fd(2n, cl, c) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32}, LOOP,
            Wk.wk.v_mat_name(U32.to_nat(nx), x, cl, c, k0, hm, mm, etm), en2 => ei2 => (
          +eiff = Wk.wk.name_eq_iff(Hp.Cx.ks(x), lab, Hp.Fd(2n, cl, c), nm, k0, hnm, hid, en2, ei2)
          +hnmf = Equal.trans(Bool, Sd.Name.is_eq(nm, k0), U32.is_eq(lab, Hp.Fd(2n, cl, c)), False{},
            Equal.sym(Bool, U32.is_eq(lab, Hp.Fd(2n, cl, c)), Sd.Name.is_eq(nm, k0), eiff),
            Wk.wk.u32_ne_sym(Hp.Fd(2n, cl, c), lab, hne))
          +ewm = wfw.am_miss(ds, k0, hm, mm, e, q, kn, nm, xs, hlive, hnmf)
          +etg = Wk.wk.u32_eq_ok(Hp.Tg(cl, c), 14, K.bool.and_l(U32.is_eq(Hp.Tg(cl, c), 14), U32.is_ne(Hp.Fd(2n, cl, c), lab), ht))
          wfw.mat_aux_elim(x, s, c, hm, mm, LOOP, Wk.wk.img_mat_aux(x, s, c, k0, hm, mm, h307, himg, hat, hwin, etg), himg_p => qh => qm =>
          wfw.tri_elim({Hp.V.img(x, cl, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))) == True{} : Bool}, {Hp.V.is(Hp.V.at(x, s, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c)), 0n), mm) == True{} : Bool}, {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nx), cl, Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))), x) == True{} : Bool}, LOOP, qm, himg_m => hat_m => hwin_m => (
          +hcp = Wk.wk.fix_is_cell_img(x, S, Hp.Fd(3n, cl, c), hfx, himg_p)
          +hg = Wk.wk.wr_g(True{}, s, RSc, 11n)
          +hc2 = WP.wp.cell_wr(s, RSc, c, hcell)
          +ef3 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(11n), St, c, hg, hc2)
          +ef33 = Wk.wk.eval_field(True{}, 3n, Mc.M.f(3n, Mc.M.g(11n)), St, Hp.Fd(3n, cl, c), ef3, WP.wp.cell_wr(s, RSc, Hp.Fd(3n, cl, c), hcp))
          +cm = Hp.Fd(3n, cl, Hp.Fd(3n, cl, c))
          qr = rec(cm, himg_m, hat_m, hwin_m, c2 => t2 => i2 => a2 => w2 => hx => hw => hsz =>
            k(c2, t2, i2, a2, w2, hx, Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Mat{k0, hm, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}),
              A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}), A.AM.walk(ds, t2, e, Con{A.Ag{q, kn, Bk.Term.Lab{nm}}, xs}), ewm, hw),
            Wk.wk.fromT(Nat.is_le(Pg.Term.size(t2), Pg.Term.size(Bk.Term.Mat{k0, hm, mm})), N.le_trans(Pg.Term.size(t2), Pg.Term.size(mm), Pg.Term.size(Bk.Term.Mat{k0, hm, mm}),
              N.toLe(Pg.Term.size(t2), Pg.Term.size(mm), hsz), N.le_succ(Pg.Term.size(mm), Nat.add(Pg.Term.size(hm), Pg.Term.size(mm)), N.le_add_l(Pg.Term.size(hm), Pg.Term.size(mm)))))))
          tbody = Wk.wk.set_wr1(funcs, True{}, 11n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(11n))), s, RSc, b,
            x2 => Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), x2, b, K, Lg.No), cm, ef33, {==}, qr)
          Lg.tot.while.step.go(funcs, True{}, wfw.lcond(lab), wfw.lbody(), St, b, K, Lg.No, Bool.to_u32(bb), econd, hz, tbody))))))),
        hf => k => (
          +hz = {(%Equal.sym(Bool, bb, False{}, hf) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) : {U32.is_zero(Bool.to_u32(bb)) == True{} : Bool}}
          Lg.tot.while.done.go(funcs, True{}, wfw.lcond(lab), wfw.lbody(), St, b, K, Lg.No, Bool.to_u32(bb), econd, hz,
            k(c, Bk.Term.Mat{k0, hm, mm}, himg, hat, hwin, hf, {==}, Wk.wk.nat_le_refl(Pg.Term.size(Bk.Term.Mat{k0, hm, mm}))))))


def wfw.loop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +S: Cr.Cir.State, +b: Nat, +lab: U32, +nm: List<&2, Word(8n)>,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kn: Bool, +xs: List<&2, A.Ag>,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfx: {Hp.Fix(x, S) == True{} : Bool},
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
    @+hsz: {Nat.is_le(Pg.Term.size(t2), Pg.Term.size(t)) == True{} : Bool} ->
    K(Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c2, r12, r13, r14, r15, r16]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfw.lcond(lab), wfw.lbody()), Wk.wk.with_regs(S, [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, c, r12, r13, r14, r15, r16]), b, K, Lg.No):
  match t:
    case Bk.Term.Var{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Var{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Ref{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Ref{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Ann{+a0, +a1}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Ann{a0, a1}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Let{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Let{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Typ{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Typ{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Min{+a0, +a1}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Min{a0, a1}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.All{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.All{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Lam{+a0, +a1}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Lam{a0, a1}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.App{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.App{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Sig{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Sig{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Tup{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Tup{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Prj{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Prj{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Enu{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Enu{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Lab{+a0}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Lab{a0}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Mat{+k0, +hm, +mm}:
      wfw.loop_mat(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, k0, hm, mm, c, himg, hat, hwin,
        wfw.loop(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, mm), k)
    case Bk.Term.Efq{}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Efq{}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Eql{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Eql{a0, a1, a2}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Rfl{}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Rfl{}, c, {==}, himg, hat, hwin, k)
    case Bk.Term.Rwt{+a0, +a1, +a2}:
      wfw.loop_done(funcs, x, S, b, lab, nm, ds, e, q, kn, xs, h307, hfx, hlive, hnm, hid, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12, r13, r14, r15, r16, K, Bk.Term.Rwt{a0, a1, a2}, c, {==}, himg, hat, hwin, k)

# a new argument cell whose header hd only has the tag, quantity and flags
# of an argument (h.arg for any such header)
def wfw.h_arg_chs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>, +hd: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hroom2: {Hp.Room(x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Con{R.Alloc.cell(st), L}) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})) == True{} : Bool},
  +hchs: {Hp.Chs(Con{Hp.Ch{ln, as}, chs}, x, st) == True{} : Bool},
  +hin_chs: {Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L) == True{} : Bool},
  +hin_vc: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hheld_c: {Hp.V.held.at(x, st, c, 0n, t) == True{} : Bool},
  +ef1_n: {Hp.Fd(1n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == ln : U32},
  +ef2_n: {Hp.Fd(2n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == c : U32},
  +etg_n: {Hp.Tg(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == Mc.K.arg() : U32},
  +eqn_n: {Hp.Qn(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == Mc.Img.quan(q) : U32},
  +ekn_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.known()) == k : Bool},
  +hns_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool}) ->
  {Hp.Chs(Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}, x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})) == True{} : Bool}:
  +v = {Cr.Cir.Cell{hd, ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
  +hchs_all = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
  +hchs_nd = K.bool.and_r(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
  +hchs_all2 = RP.pr.fresh_chs_all(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, held1, hroom, hgo, hchs_all, hin_chs)
  +hch_as2 = K.bool.and_l(Hp.Chs.go(as, x, st2, ln), Hp.Chs.all(chs, x, st2), hchs_all2)
  +hch_rest2 = K.bool.and_r(Hp.Chs.go(as, x, st2, ln), Hp.Chs.all(chs, x, st2), hchs_all2)
  +a1 = RP.pr.fresh_own_n(x, st, L, r, v, hroom2)
  +a2 = RP.pr.make_is_cell_self(x, st, L, r, v, hroom, hrlt)
  +a3 = Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n)
  +a4 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()), U32.is_eq(Mc.K.arg(), Mc.K.arg()), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m2, n), Mc.K.arg(), etg_n), {==})
  +a5 = Equal.trans(Bool, U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), U32.is_eq(Mc.Img.quan(q), Mc.Img.quan(q)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.Img.quan(q)), Hp.Qn(m2, n), Mc.Img.quan(q), eqn_n), RP.pr.u32_eq_refl(Mc.Img.quan(q)))
  +a6 = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), Hp.V.beq(k, k), True{},
    Equal.cong(Bool, Bool, z => Hp.V.beq(z, k), Hp.Fl(m2, n, Mc.F.known()), k, ekn_n), RP.pr.beq_refl(k))
  +a7 = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t), Hp.V.held.at(x, st2, c, 0n, t), True{},
    Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, 0n, t), Hp.Fd(2n, m2, n), c, ef2_n),
    RP.pr.fresh_held_at(x, st, L, r, v, c, 0n, t, hroom, hheld_c, hin_vc))
  +a8 = Equal.trans(Bool, Hp.Chs.go(as, x, st2, Hp.Fd(1n, m2, n)), Hp.Chs.go(as, x, st2, ln), True{},
    Equal.cong(U32, Bool, z => Hp.Chs.go(as, x, st2, z), Hp.Fd(1n, m2, n), ln, ef1_n), hch_as2)
  +p2 = K.bool.and_i(Hp.V.own(x, st2, n), Lg.St.is_cell(st2, n), a1, a2)
  +p3 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n), Bool.not(Hp.Fl(m2, n, Mc.F.static())), p2, a3)
  +p4 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())), U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()), p3, a4)
  +p5 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()),
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), p4, a5)
  +p6 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), p5, a6)
  +p7 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t), p6, a7)
  +hch_n_go = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k) && Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t),
    Hp.Chs.go(as, x, st2, Hp.Fd(1n, m2, n)), p7, a8)
  +enodes_old = RP.pr.fresh_chs_nodes(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, hroom, hin_chs)
  +enodes2 = Equal.trans(List<&2, U32>,
    Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2),
    Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m2)},
    Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)},
    Equal.cong(U32, List<&2, U32>, z => Con{n, List.append(&2, U32, Hp.Chs.nodes.go(as, m2, z), Hp.Chs.nodes(chs, m2))},
      Hp.Fd(1n, m2, n), ln, ef1_n),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z},
      Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m2), Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), enodes_old))
  +hnm_nodes = RP.pr.all_in_not_mem_fresh(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), x, st, L, hroom,
    RP.pr.all_in_of_sub(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L,
      RP.pr.chs_nodes_sub_cells(Con{Hp.Ch{ln, as}, chs}, st), hin_chs))
  +hchs_nd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2)),
    Hp.V.nodup(Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
      Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2), Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)}, enodes2),
    K.bool.and_i(Bool.not(K.Mem(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), n)),
      Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)),
      Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), n), False{}, hnm_nodes), hchs_nd))
  K.bool.and_i(Hp.Chs.all(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, x, st2),
    Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2)),
    K.bool.and_i(Hp.Chs.go(Con{A.Ag{q, k, t}, as}, x, st2, n), Hp.Chs.all(chs, x, st2), hch_n_go, hch_rest2), hchs_nd2)

def wfw.h_arg_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>, +hd: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})) == True{} : Bool},
  +hstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool},
  +hin_vc: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hin_rs: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool},
  +hin_frs: {Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L) == True{} : Bool},
  +hin_chs: {Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L) == True{} : Bool},
  +ef1_n: {Hp.Fd(1n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == ln : U32},
  +hns_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool},
  +hnb_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.build()) == False{} : Bool},
  +eptrs: {Hp.Ptrs(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == [c] : List<&2, U32>},
  +ec_vc: {Hp.V.cells(U32.to_nat(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}))),
    Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), c) == Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>},
  +erc2: {Hp.Rts.cells(rs, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})) == Hp.Rts.cells(rs, st) : List<&2, U32>},
  +efrc2: {Hp.Frs.cells(fs, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Lg.St.reg(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Mc.R.sp())) ==
    Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>},
  +echc_old: {Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})) ==
    Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st) : List<&2, U32>}) ->
  {Hp.Cov(x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Con{R.Alloc.cell(st), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}:
  +v = {Cr.Cir.Cell{hd, ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +vc = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c)
  +rc = Hp.Rts.cells(rs, st)
  +fc = Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp()))
  +cc = Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)
  +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
  +held2 = Hp.V.held(st2, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs})
  +held2_flat = List.append(&2, U32, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}))
  +epc = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, n), st2),
    List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), []), vc,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, n), [c], eptrs),
    Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), []),
      Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), vc,
      RP.pr.mem_app_nil(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c)), ec_vc))
  +echc2 = Equal.trans(List<&2, U32>,
    Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2),
    Con{n, List.append(&2, U32, vc, Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st2))},
    Con{n, List.append(&2, U32, vc, cc)},
    (
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, n), st2), vc, epc) :
        {Con{n, List.append(&2, U32, List.append(&2, U32, _, Hp.Chs.cells.go(as, st2, Hp.Fd(1n, m2, n))), Hp.Chs.cells(chs, st2))} ==
          Con{n, List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(1n, m2, n), ln, ef1_n) :
        {Con{n, List.append(&2, U32, List.append(&2, U32, vc, Hp.Chs.cells.go(as, st2, _)), Hp.Chs.cells(chs, st2))} ==
          Con{n, List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z},
        List.append(&2, U32, List.append(&2, U32, vc, Hp.Chs.cells.go(as, st2, ln)), Hp.Chs.cells(chs, st2)),
        List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2))),
        RP.pr.list_app_assoc(U32, vc, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, List.append(&2, U32, vc, z)},
      Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st2), cc, echc_old))
  +eheld2 = {(
    %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st2), rc, erc2) :
      {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2))) == held2_flat : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), fc, efrc2) :
      {List.append(&2, U32, rc, List.append(&2, U32, _, Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2))) == held2_flat : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, rc, List.append(&2, U32, fc, z)),
      Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2), Con{n, List.append(&2, U32, vc, cc)}, echc2)) : {held2 == held2_flat : List<&2, U32>}}
  +hmem_n2 = Equal.trans(Bool, K.Mem(held2, n), K.Mem(held2_flat, n), True{},
    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, n), held2, held2_flat, eheld2),
    RP.pr.mem_app_r(rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), n,
      RP.pr.mem_app_r(fc, Con{n, List.append(&2, U32, vc, cc)}, n, RP.pr.mem_con_self(n, List.append(&2, U32, vc, cc)))))
  +hsub_h = Equal.trans(Bool, R.Live.sub(held1, held2), R.Live.sub(held1, held2_flat), True{},
    Equal.cong(List<&2, U32>, Bool, z => R.Live.sub(held1, z), held2, held2_flat, eheld2),
    RP.pr.live_sub_app_i(List.append(&2, U32, vc, rc), List.append(&2, U32, fc, cc), held2_flat,
      RP.pr.live_sub_app_i(vc, rc, held2_flat,
        RP.pr.live_sub_to_app_r(vc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          RP.pr.live_sub_to_app_r(vc, fc, Con{n, List.append(&2, U32, vc, cc)},
            RP.pr.live_sub_con(vc, n, List.append(&2, U32, vc, cc),
              RP.pr.live_sub_to_app_l(vc, vc, cc, RP.pr.live_sub_refl(vc))))),
        RP.pr.live_sub_to_app_l(rc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), RP.pr.live_sub_refl(rc))),
      RP.pr.live_sub_app_i(fc, cc, held2_flat,
        RP.pr.live_sub_to_app_r(fc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          RP.pr.live_sub_to_app_l(fc, fc, Con{n, List.append(&2, U32, vc, cc)}, RP.pr.live_sub_refl(fc))),
        RP.pr.live_sub_to_app_r(cc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          RP.pr.live_sub_to_app_r(cc, fc, Con{n, List.append(&2, U32, vc, cc)},
            RP.pr.live_sub_con(cc, n, List.append(&2, U32, vc, cc),
              RP.pr.live_sub_to_app_r(cc, vc, cc, RP.pr.live_sub_refl(cc))))))))
  +hgo_n = K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())) && (Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n)), Hp.V.st.ok(m2, n),
    K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())), Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.build()), False{}, hnb_n),
      K.bool.or_r(Hp.Fl(m2, n, Mc.F.static()), K.Mem(held2, n), hmem_n2)),
    K.bool.or_l(Bool.not(Hp.Fl(m2, n, Mc.F.static())),
      Hp.V.all.static(Hp.Ptrs(m2, n), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, n))) || Bool.not(U32.is_zero(Hp.Fv(m2, n)))),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n)))
  +hgo2 = K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())) && (Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n)) && Hp.V.st.ok(m2, n),
    Hp.Cov.go(L, m2, held2), hgo_n,
    RP.pr.fresh_cov_go(L, x, st, L, r, v, held1, held2, hroom, RP.pr.live_sub_refl(L), hclo, hsub_h, hgo))
  +hin2 = Equal.trans(Bool, Hp.V.all.in(held2, x, st2, Con{n, L}), Hp.V.all.in(held2_flat, x, st2, Con{n, L}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{n, L}), held2, held2_flat, eheld2),
    RP.pr.all_in_app_i(rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), x, st2, Con{n, L},
      RP.pr.fresh_all_in_mono(rc, x, st, L, r, v, hroom, hin_rs),
      RP.pr.all_in_app_i(fc, Con{n, List.append(&2, U32, vc, cc)}, x, st2, Con{n, L},
        RP.pr.fresh_all_in_mono(fc, x, st, L, r, v, hroom, hin_frs),
        K.bool.and_i(Hp.V.in(x, st2, Con{n, L}, n), Hp.V.all.in(List.append(&2, U32, vc, cc), x, st2, Con{n, L}),
          K.bool.or_l(K.Mem(Con{n, L}, n), Hp.V.img(x, m2, n), RP.pr.mem_con_self(n, L)),
          RP.pr.all_in_app_i(vc, cc, x, st2, Con{n, L},
            RP.pr.fresh_all_in_mono(vc, x, st, L, r, v, hroom, hin_vc),
            RP.pr.fresh_all_in_mono(cc, x, st, L, r, v, hroom, hin_chs))))))
  +estat = Equal.trans(Nat, Hp.V.stat(Con{n, L}, m2), Hp.V.stat(L, m2), Hp.V.stat(L, m),
    Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.stat(L, m2)), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n),
    RP.pr.fresh_stat_go(L, x, st, L, r, v, hroom, RP.pr.live_sub_refl(L)))
  +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(Con{n, L}, m2), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(Con{n, L}, m2), Hp.V.stat(L, m), estat), hstat)
  RP.pr.mk_cov(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, hgo2, hin2, hstat2)

def wfw.h_arg_hd(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>, +hd: U32,
  +htg: {Hs.Hd.tag(hd) == Mc.K.arg() : U32},
  +hqn: {Hs.Hd.q(hd) == Mc.Img.quan(q) : U32},
  +hkn: {Hs.Hd.has(hd, Mc.F.known()) == k : Bool},
  +hnst: {Hs.Hd.has(hd, Mc.F.static()) == False{} : Bool},
  +hnbd: {Hs.Hd.has(hd, Mc.F.build()) == False{} : Bool},
  +hs: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs}) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), 268435456) == True{} : Bool}) ->
  {Hp.H(x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}),
    Con{R.Alloc.cell(st), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}:
  +v = {Cr.Cir.Cell{hd, ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +hrlt = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr)
  +eg_n = RP.pr.fresh_get_self(st, r, v)
  +ef0_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
  +ef1_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
  +ef2_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
  +etg_n = Equal.trans(U32, Hp.Tg(m2, n), Hs.Hd.tag(hd), Mc.K.arg(),
    Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, n), hd, ef0_n),
    htg)
  +eqn_n = Equal.trans(U32, Hp.Qn(m2, n), Hs.Hd.q(hd), Mc.Img.quan(q),
    Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m2, n), hd, ef0_n),
    hqn)
  +ekn_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.known()), Hs.Hd.has(hd, Mc.F.known()), k,
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.Fd(0n, m2, n), hd, ef0_n),
    hkn)
  +hns_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(hd, Mc.F.static()), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, n), hd, ef0_n),
    hnst)
  +hnb_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(hd, Mc.F.build()), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, n), hd, ef0_n),
    hnbd)
  +eptrs = Equal.trans(List<&2, U32>, Hp.Ptrs(m2, n), [Hp.Fd(2n, m2, n)], [c],
    RP.pr.arg_ptrs(m2, n, hnb_n, etg_n),
    Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m2, n), c, ef2_n))
  RP.pr.h_elim(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs},
    {Hp.H(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}, hs,
    hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
      RP.pr.cov_elim(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs},
        {Hp.H(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}, hcov,
        hgo => hin_held => hstat => (
          +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
          +hroom2 = RP.pr.fresh_room(x, st, L, r, v, hroom, hrlt, hn)
          +hin_rts_all = RP.pr.all_in_app_l(Hp.Rts.cells(Con{Hp.Rt{c, 0n, t}, rs}, st),
            List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)), x, st, L, hin_held)
          +hin_fc = RP.pr.all_in_app_r(Hp.Rts.cells(Con{Hp.Rt{c, 0n, t}, rs}, st),
            List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)), x, st, L, hin_held)
          +hin_frs = RP.pr.all_in_app_l(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L, hin_fc)
          +hin_chs = RP.pr.all_in_app_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L, hin_fc)
          +hin_vc = RP.pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rs, st), x, st, L, hin_rts_all)
          +hin_rs = RP.pr.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rs, st), x, st, L, hin_rts_all)
          +hin_c = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L, c, hin_vc,
            RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(st)), m, c, RP.pr.next_pos(x, st, hfix)))
          +hncnt_n = Equal.trans(Bool, U32.is_lt(Hp.Tg(m2, n), 25), U32.is_lt(Mc.K.arg(), 25), False{},
            Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m2, n), Mc.K.arg(), etg_n), {==})
          +hcnt_n = K.bool.or_l(Bool.not(Hp.V.counted(m2, n)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, n)), Nat.add(Hp.V.refs(Con{n, L}, m2, n), Hp.Rt.count(rs, n))),
            Equal.cong(Bool, Bool, z => Bool.not(Bool.and(Bool.and(z, Bool.not(Hp.Fl(m2, n, Mc.F.static()))), Bool.not(Hp.Fl(m2, n, Mc.F.build())))),
              U32.is_lt(Hp.Tg(m2, n), 25), False{}, hncnt_n))
          +hcnt2 = K.bool.and_i(
            Bool.not(Hp.V.counted(m2, n)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, n)), Nat.add(Hp.V.refs(Con{n, L}, m2, n), Hp.Rt.count(rs, n))),
            Hp.Cnt.go(L, m2, Con{n, L}, rs), hcnt_n,
            RP.pr.cnt_go_arg(L, x, st, L, r, v, c, t, rs, hroom, RP.pr.live_sub_refl(L), hcnt, eptrs))
          +hclo_n = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, n), x, st2, Con{n, L}), Hp.V.all.in([c], x, st2, Con{n, L}), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{n, L}), Hp.Ptrs(m2, n), [c], eptrs),
            K.bool.and_i(Hp.V.in(x, st2, Con{n, L}, c), True{}, RP.pr.fresh_in_mono(x, st, L, r, v, c, hroom, hin_c), {==}))
          +hclo2 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m2, n), x, st2, Con{n, L}), Hp.Clo.go(L, x, st2, Con{n, L}),
            hclo_n, RP.pr.fresh_clo_go(L, x, st, L, r, v, hroom, RP.pr.live_sub_refl(L), hclo))
          +hrts_c = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, 0n, t),
            Hp.Rts(rs, x, st), hrts)
          +hheld_c = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, 0n, t), hrts_c)
          +hvis_c = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n), hheld_c)
          +hrts_rs = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, 0n, t),
            Hp.Rts(rs, x, st), hrts)
          +hrts2 = RP.pr.fresh_rts(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs)
          +esp = RP.pr.make_sp_reg(x, st, L, r, v, hroom, hr)
          +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
          +hfrs_go = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfrs_nd = K.bool.and_r(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfrs_go2 = Equal.trans(Bool, Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.go(fs, x, st2, Lg.St.reg(st, Mc.R.sp())), True{},
            Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            RP.pr.fresh_frs_go(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), held1, hroom, hgo, hfrs_go, hin_frs))
          +hfrs_nd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp()))),
            Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
              Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
              Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m2, Lg.St.reg(st, Mc.R.sp())),
                Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
                Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, m2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
                RP.pr.fresh_frs_nodes(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), hroom, hin_frs))), hfrs_nd)
          +hfrs2 = K.bool.and_i(Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp()))), hfrs_go2, hfrs_nd2)
          +hchs2 = wfw.h_arg_chs(x, st, L, rs, fs, chs, r, q, k, t, c, ln, as, hd, hroom, hrlt, hroom2, hgo, hchs, hin_chs, hin_vc, hheld_c, ef1_n, ef2_n, etg_n, eqn_n, ekn_n, hns_n)
          +hchs_all = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
          +ec_vc = RP.pr.fresh_vcells_eq(x, st, L, r, v, c, 0n, t, hroom, hvis_c, hin_vc)
          +erc2 = RP.pr.fresh_rts_cells(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs)
          +efrc2 = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
            Hp.Frs.cells(fs, st2, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())),
            Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            RP.pr.fresh_frs_cells(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), held1, hroom, hgo, hfrs_go, hin_frs))
          +echc_old = RP.pr.fresh_chs_cells(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, held1, hroom, hgo, hchs_all, hin_chs)
          +hcov2 = wfw.h_arg_cov(x, st, L, rs, fs, chs, r, q, k, t, c, ln, as, hd, hroom, hclo, hgo, hstat, hin_vc, hin_rs, hin_frs, hin_chs, ef1_n, hns_n, hnb_n, eptrs, ec_vc, erc2, efrc2, echc_old)
          RP.pr.mk_h(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2, hcov2))))

# Branch and condition helpers
# ----------------------------

def wfw.bcase4(+bb: Bool, -A1: Type, -A2: Type, -A3: Type, -A4: Type, -G: Type, a1: A1, a2: A2, a3: A3, a4: A4,
  t: @+h: {bb == True{} : Bool} -> A1 -> A2 -> A3 -> A4 -> G,
  f: @+h: {bb == False{} : Bool} -> A1 -> A2 -> A3 -> A4 -> G) -> G:
  match bb:
    case True{}:
      t({==}, a1, a2, a3, a4)
    case False{}:
      f({==}, a1, a2, a3, a4)

def wfw.if_t(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type, +bb: Bool,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>},
  +ht: {bb == True{} : Bool}, t: Lg.Tot.go(funcs, True{}, y, st, b, K, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.if{c, y, n}, st, b, K, Lg.No):
  +hz = {(%Equal.sym(Bool, bb, True{}, ht) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) : {U32.is_zero(Bool.to_u32(bb)) == False{} : Bool}}
  Wk.wk.tot_if_t(funcs, True{}, c, y, n, st, b, K, Lg.No, Bool.to_u32(bb), he, hz, t)

def wfw.if_f(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type, +bb: Bool,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>},
  +hf: {bb == False{} : Bool}, t: Lg.Tot.go(funcs, True{}, n, st, b, K, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.if{c, y, n}, st, b, K, Lg.No):
  +hz = {(%Equal.sym(Bool, bb, False{}, hf) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) : {U32.is_zero(Bool.to_u32(bb)) == True{} : Bool}}
  Wk.wk.tot_if_f(funcs, True{}, c, y, n, st, b, K, Lg.No, Bool.to_u32(bb), he, hz, t)

# a `when` whose condition is false: nothing runs
def wfw.when_f(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type, +bb: Bool,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>},
  +hf: {bb == False{} : Bool}, q: K(st)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.when(c, y), st, b, K, Lg.No):
  wfw.if_f(funcs, c, y, Cr.Cir.Stmt.nop{}, st, b, K, bb, he, hf, Wk.wk.tot_nop(funcs, True{}, st, b, K, Lg.No, q))

def wfw.ev_tag(+St: Cr.Cir.State, +r: Nat, +c: U32, +tg: U32,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(r), St) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(St, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), St) == Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg))} : Maybe<&2, U32>}:
  Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg), St, Hp.Tg(Lg.St.cells(St), c), tg,
    Wk.wk.eval_tag(True{}, Mc.M.g(r), St, c, hg, hc), {==})

def wfw.ev_tag_lab(+St: Cr.Cir.State, +r: Nat, +c: U32, +tg: U32, +lab: U32,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(r), St) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(St, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(lab))), St) ==
    Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(St), c), lab))} : Maybe<&2, U32>}:
  +b1 = U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg)
  +b2 = U32.is_eq(Hp.Fd(2n, Lg.St.cells(St), c), lab)
  +e1 = wfw.ev_tag(St, r, c, tg, hg, hc)
  +e2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(lab), St, Hp.Fd(2n, Lg.St.cells(St), c), lab,
    Wk.wk.eval_field(True{}, 2n, Mc.M.g(r), St, c, hg, hc), {==})
  +e3 = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(lab)),
    St, Bool.to_u32(b1), Bool.to_u32(b2), e1, e2)
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(lab))), St),
    Some{U32.and(Bool.to_u32(b1), Bool.to_u32(b2))}, Some{Bool.to_u32(b1 && b2)}, e3,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(b1), Bool.to_u32(b2)), Bool.to_u32(b1 && b2), wfw.and_u32(b1, b2)))

def wfw.ev_tag_q(+St: Cr.Cir.State, +r: Nat, +c: U32, +tg: U32,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(r), St) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(St, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0))), St) ==
    Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg) && U32.is_ne(Hp.Qn(Lg.St.cells(St), c), 0))} : Maybe<&2, U32>}:
  +b1 = U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg)
  +b2 = U32.is_ne(Hp.Qn(Lg.St.cells(St), c), 0)
  +e1 = wfw.ev_tag(St, r, c, tg, hg, hc)
  +e2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.q(Mc.M.g(r)), Mc.M.c(0), St, Hp.Qn(Lg.St.cells(St), c), 0,
    Wk.wk.eval_q(True{}, Mc.M.g(r), St, c, hg, hc), {==})
  +e3 = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0)),
    St, Bool.to_u32(b1), Bool.to_u32(b2), e1, e2)
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0))), St),
    Some{U32.and(Bool.to_u32(b1), Bool.to_u32(b2))}, Some{Bool.to_u32(b1 && b2)}, e3,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(b1), Bool.to_u32(b2)), Bool.to_u32(b1 && b2), wfw.and_u32(b1, b2)))

# the name and id facts of a fixed label of the image
def wfw.lab_pair(+x: Hp.Cx, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, i, nm) == True{} : Bool}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, Mc.I.lab(i))) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>} &
  {Hp.Fd(2n, m, Mc.I.lab(i)) == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32}:
  +g = U32.to_nat(Hp.Cx.im(x))
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m, Mc.I.lab(i), Bk.Term.Lab{nm}), hlab)
  +p1 = K.bool.and_l(Hp.Fl(m, Mc.I.lab(i), Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{nm}),
    Hp.ImgOK.within(Hp.V.cells(g, m, Mc.I.lab(i)), x), hat)
  +his = K.bool.and_r(Hp.Fl(m, Mc.I.lab(i), Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{nm}), p1)
  Wk.wk.v_lab_name(g, x, m, Mc.I.lab(i), nm, Wk.wk.v_is_some(Hp.V.tm(g, x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{nm}, his))

def wfw.lab_fd(+x: Hp.Cx, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, i, nm) == True{} : Bool}) ->
  {Hp.Fd(2n, m, Mc.I.lab(i)) == i : U32}:
  Wk.wk.u32_eq_ok(Hp.Fd(2n, m, Mc.I.lab(i)), i,
    K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(i), Bk.Term.Lab{nm}), hlab))

def wfw.lab_name(+x: Hp.Cx, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, i, nm) == True{} : Bool}) ->
  {Hp.V.name(Hp.Cx.ks(x), i) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>}:
  +e = wfw.lab_fd(x, m, i, nm, hlab)
  +h0 = WP.wp.p1({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, Mc.I.lab(i))) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
    {Hp.Fd(2n, m, Mc.I.lab(i)) == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32}, wfw.lab_pair(x, m, i, nm, hlab))
  {(%e : {Hp.V.name(Hp.Cx.ks(x), _) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>}; h0) : {Hp.V.name(Hp.Cx.ks(x), i) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>}}

def wfw.lab_id(+x: Hp.Cx, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, i, nm) == True{} : Bool}) ->
  {i == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32}:
  +e = wfw.lab_fd(x, m, i, nm, hlab)
  +h0 = WP.wp.p2({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, Mc.I.lab(i))) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
    {Hp.Fd(2n, m, Mc.I.lab(i)) == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32}, wfw.lab_pair(x, m, i, nm, hlab))
  Equal.trans(U32, i, Hp.Fd(2n, m, Mc.I.lab(i)), Mc.Img.id(Hp.Cx.ks(x), nm, 0), Equal.sym(U32, Hp.Fd(2n, m, Mc.I.lab(i)), i, e), h0)

# register 16 is 1: the general path does not run
def wfw.skip_u(+funcs: List<&2, Cr.Cir.Func>, +St: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), St) == Some{1} : Maybe<&2, U32>}, q: K(St)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), St, b, K, Lg.No):
  +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(16n), Mc.M.c(0), St, 1, 0, hg, {==})
  WP.wp.tot_then_nop(funcs, True{}, WP.wp.prj_when_u(), St, b, K,
    wfw.when_f(funcs, Mc.M.eq(Mc.M.g(16n), Mc.M.c(0)), WP.wp.prj_do_u(), St, b, K, False{}, he, {==}, q))

# the Mat hit after its release, with the state X in its fields
def wfw.hit_go(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Mat{k0, h, m}),
  +M0: Cr.Cir.State, +rX: List<&2, U32>, +cX: Cr.Cir.Cells, +fX: U32, +nX: U32, +fiX: U32, +imX: U32, +pgX: U32,
  +liX: U32, +inX: List<&2, Word(8n)>, +oX: List<&2, Word(8n)>, +onX: U32,
  +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca1: U32,
  +rest: List<&2, A.Ag>, +tc0: U32, +s5: U32, +s6: U32, +s7: U32, +s8: U32, +s9: U32, +s10: U32, +s11: U32, +s13: U32, +s14: U32, +s15: U32, +s16: U32,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M0), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M0, tc, 0n), Bk.Term.Mat{k0, h, m}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M0)), Lg.St.cells(M0), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(h)), Wk.wk.pot(rest))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M0), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M0) == Lg.St.outn(st0) : U32},
  +L2: List<&2, U32>,
  +hregs: {rX == Wk.wk.RS(tc0, ca1, ce, List.length(&2, A.Ag, e), 0, [s5, s6, s7, s8, s9, s10, s11, tc, s13, s14, s15, s16]) : List<&2, U32>},
  +hpost: {Hp.H(x, Wk.wk.with_regs(Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}, cregs), L2, rs, fs,
       Con{Hp.Ch{ca1, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
       Hp.Agree(L2, Lg.St.cells(M0), cX) && R.Shrunk(L2, L) &&
       U32.is_eq(nX, Lg.St.next(M0)) && Nat.is_le(R.Stat(Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}), R.Stat(M0)) &&
       I.ImgOK.agree(x, Lg.St.cells(M0), cX) == True{} : Bool},
  +hfx2: {Lg.St.fixed(Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}) == Lg.St.fixed(M0) : Lg.St.Fixed},
  +hout2: {oX == Lg.St.out(M0) : List<&2, Word(8n)>},
  +houtn2: {onX == Lg.St.outn(M0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}},
    Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}, I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
      s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, rest), s3), Lg.No), Lg.No), Lg.No):
  +Xs = {Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX} : Cr.Cir.State}
  +funcs = R.Funcs(extra)
  +b = I.Cells.bytes(Hp.Cx.fi(x), N)
  +n = List.length(&2, A.Ag, e)
  +RSx = Wk.wk.RS(tc0, ca1, ce, n, 0, [s5, s6, s7, s8, s9, s10, s11, tc, s13, s14, s15, s16])
  -Qh = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, rest), s2) : Cr.Cir.State -> Type}
  -CONT = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Qh, Lg.No), Lg.No) : Cr.Cir.State -> Type}
  +W = Wk.wk.with_regs(Xs, cregs)
  +chsX = {Con{Hp.Ch{ca1, rest}, Con{Hp.Ch{ce, e}, chs}} : List<&2, Hp.Ch>}
  +B1 = Hp.H(x, W, L2, rs, fs, chsX)
  +B2 = Hp.Agree(L2, Lg.St.cells(M0), cX)
  +B3 = R.Shrunk(L2, L)
  +B4 = U32.is_eq(nX, Lg.St.next(M0))
  +B5 = Nat.is_le(R.Stat(Xs), R.Stat(M0))
  +B6 = I.ImgOK.agree(x, Lg.St.cells(M0), cX)
  +q5 = K.bool.and_l(B1 && B2 && B3 && B4 && B5, B6, hpost)
  +hag = K.bool.and_r(B1 && B2 && B3 && B4 && B5, B6, hpost)
  +q4 = K.bool.and_l(B1 && B2 && B3 && B4, B5, q5)
  +hstX0 = K.bool.and_r(B1 && B2 && B3 && B4, B5, q5)
  +q3 = K.bool.and_l(B1 && B2 && B3, B4, q4)
  +hnx = K.bool.and_r(B1 && B2 && B3, B4, q4)
  +q2 = K.bool.and_l(B1 && B2, B3, q3)
  +hshr = K.bool.and_r(B1 && B2, B3, q3)
  +hH = K.bool.and_l(B1, B2, q2)
  +enx = Wk.wk.u32_eq_ok(nX, Lg.St.next(M0), hnx)
  +hnle = {(%Equal.sym(U32, nX, Lg.St.next(M0), enx) : {U32.is_le(Lg.St.next(M0), _) == True{} : Bool};
    Wk.wk.u32_le_refl(Lg.St.next(M0))) : {U32.is_le(Lg.St.next(M0), nX) == True{} : Bool}}
  +hfixX = Wk.wk.h_fix(x, W, L2, rs, fs, chsX, hH)
  +hHs = Hp.h.chs_swap(x, W, L2, rs, fs, [], Hp.Ch{ca1, rest}, Hp.Ch{ce, e}, chs, hH)
  +hle = K.bool.and_r(R.Live.sub(L2, L), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), hshr)
  +rhs = Nat.add(Nat.mul(2n, Pg.Term.size(h)), Wk.wk.pot(rest))
  +hnX = Wk.wk.fromT(Nat.is_le(Nat.add(List.length(&2, U32, L2), rhs), 2n+N),
    N.le_trans(Nat.add(List.length(&2, U32, L2), rhs), Nat.add(List.length(&2, U32, L), rhs), 2n+N,
      N.add_mono(List.length(&2, U32, L2), List.length(&2, U32, L), rhs, rhs,
        N.toLe(List.length(&2, U32, L2), List.length(&2, U32, L), hle), N.le_refl(rhs)),
      N.toLe(Nat.add(List.length(&2, U32, L), rhs), 2n+N, hn)))
  +hhwX = {(%Equal.sym(U32, nX, Lg.St.next(M0), enx) :
      {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st0)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), N))) == True{} : Bool};
    hhw) : {R.Hw(st0, Xs, Hp.Cx.fi(x), N) == True{} : Bool}}
  +hstX = Wk.wk.fromT(Nat.is_le(R.Stat(Xs), R.Stat(st0)),
    N.le_trans(R.Stat(Xs), R.Stat(M0), R.Stat(st0),
      N.toLe(R.Stat(Xs), R.Stat(M0), hstX0), N.toLe(R.Stat(M0), R.Stat(st0), hst)))
  +hfxX = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Xs), Lg.St.fixed(M0), Lg.St.fixed(st0), hfx2, hfx)
  +houtX = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Xs), Lg.St.out(M0), Lg.St.out(st0), hout2, hout)
  +houtnX = Equal.trans(U32, Lg.St.outn(Xs), Lg.St.outn(M0), Lg.St.outn(st0), houtn2, houtn)
  +hlt = Wk.wk.nat_lt_of_le_succ(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(h), Pg.Term.size(m)),
    N.add_mono(1n, 1n, Pg.Term.size(h), Nat.add(Pg.Term.size(h), Pg.Term.size(m)),
      N.le_refl(1n), N.le_add_r(Pg.Term.size(h), Pg.Term.size(m))))
  kt = Wk.wk.img_keep(x, M0, Xs, tc, Bk.Term.Mat{k0, h, m}, h307, himg, hat, hwin, hag, hnle)
  tset = Wc.wc.tri_elim({Hp.V.img(x, cX, tc) == True{} : Bool},
    {Hp.V.is(Hp.V.at(x, Xs, tc, 0n), Bk.Term.Mat{k0, h, m}) == True{} : Bool},
    {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nX), cX, tc), x) == True{} : Bool},
    Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}},
      Wk.wk.with_regs(Xs, RSx), b, CONT, Lg.No),
    kt, himgX => hatX => hwinX => (
      +etgX = Wk.wk.tag_of(x, Xs, tc, Bk.Term.Mat{k0, h, m}, 14, {==}, hatX, {==})
      +hicX = Wk.wk.hic(x, Xs, cregs, L2, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca1, rest}, chs}}, tc, hHs, himgX)
      aux = Wk.wk.img_mat_aux(x, Xs, tc, k0, h, m, h307, himgX, hatX, hwinX, etgX)
      Wc.wc.mat_aux_elim(x, Xs, tc, h, m,
        Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}},
          Wk.wk.with_regs(Xs, RSx), b, CONT, Lg.No),
        aux, himg_p => trh => trm => (
          +pX = Hp.Fd(3n, cX, tc)
          +tc_h = Hp.Fd(2n, cX, pX)
          +h0 = Wk.wk.wr_g(True{}, Xs, RSx, 12n)
          +hf3 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(12n), Wk.wk.with_regs(Xs, RSx), tc, h0, hicX)
          +hicp = Wk.wk.fix_is_cell_img(x, W, pX, hfixX, himg_p)
          +hf2 = Wk.wk.eval_field(True{}, 2n, Mc.M.f(3n, Mc.M.g(12n)), Wk.wk.with_regs(Xs, RSx), pX, hf3, hicp)
          Wc.wc.tri_elim({Hp.V.img(x, cX, tc_h) == True{} : Bool},
            {Hp.V.is(Hp.V.at(x, Xs, tc_h, 0n), h) == True{} : Bool},
            {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nX), cX, tc_h), x) == True{} : Bool},
            Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}},
              Wk.wk.with_regs(Xs, RSx), b, CONT, Lg.No),
            trh, himg_h => hat_h => hwin_h => (
              +RS1 = List.set(&2, U32, RSx, 0n, tc_h)
              +RS2 = List.set(&2, U32, RS1, 16n, 1)
              q = ih(h, hlt, Xs, L2, tc_h, ce, e, ca1, rest, [s5, s6, s7, s8, s9, s10, s11, tc, s13, s14, s15, 1], hHs, {==}, himg_h, hat_h, hwin_h,
                hnX, hhwX, hstX, hfxX, houtX, houtnX)
              tk = wfw.skip_u(funcs, Wk.wk.with_regs(Xs, RS2), b, s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Qh, Lg.No),
                Wk.wk.wr_g(True{}, Xs, RS2, 16n), q)
              tnop = Wk.wk.tot_nop(funcs, True{}, Wk.wk.with_regs(Xs, RS2), b, CONT, Lg.No, tk)
              t16 = Wk.wk.set_wr(funcs, True{}, 16n, Mc.M.c(1), Cr.Cir.Stmt.nop{}, Xs, RS1, b, CONT, 1, {==}, {==}, tnop)
              Wk.wk.set_wr(funcs, True{}, 0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n))), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}},
                Xs, RSx, b, CONT, tc_h, hf2, {==}, t16)))))))
  %Equal.sym(List<&2, U32>, rX, RSx, hregs) :
    Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}},
      Cr.Cir.State{_, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}, b, CONT, Lg.No)
  tset

# the Mat hit, after the dec of the label and the release of its argument cell:
# wt goes to h (field 2 of the aux cell), and the walk goes on in h
def wfw.hit_after(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Mat{k0, h, m}),
  +M0: Cr.Cir.State, X: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca1: U32,
  +rest: List<&2, A.Ag>, +tc0: U32, +s5: U32, +s6: U32, +s7: U32, +s8: U32, +s9: U32, +s10: U32, +s11: U32, +s13: U32, +s14: U32, +s15: U32, +s16: U32,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M0), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M0, tc, 0n), Bk.Term.Mat{k0, h, m}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M0)), Lg.St.cells(M0), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(h)), Wk.wk.pot(rest))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M0), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M0) == Lg.St.outn(st0) : U32},
  p: &L2:List<&2, U32> -> {Lg.St.regs(X) == Wk.wk.RS(tc0, ca1, ce, List.length(&2, A.Ag, e), 0, [s5, s6, s7, s8, s9, s10, s11, tc, s13, s14, s15, s16]) : List<&2, U32>} &
      ({Hp.H(x, Wk.wk.with_regs(X, cregs), L2, rs, fs, Con{Hp.Ch{ca1, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
       Hp.Agree(L2, Lg.St.cells(M0), Lg.St.cells(X)) && R.Shrunk(L2, L) &&
       U32.is_eq(Lg.St.next(X), Lg.St.next(M0)) && Nat.is_le(R.Stat(X), R.Stat(M0)) &&
       I.ImgOK.agree(x, Lg.St.cells(M0), Lg.St.cells(X)) == True{} : Bool} &
      ({Lg.St.fixed(X) == Lg.St.fixed(M0) : Lg.St.Fixed} &
       ({Lg.St.out(X) == Lg.St.out(M0) : List<&2, Word(8n)>} & {Lg.St.outn(X) == Lg.St.outn(M0) : U32})))) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}}, X,
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
      s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, rest), s3), Lg.No), Lg.No), Lg.No):
  match X:
    case Cr.Cir.State{+rX, +cX, +fX, +nX, +fiX, +imX, +pgX, +liX, +inX, +oX, +onX}:
      match p:
        case Tuple{+L2, p1}:
          match p1:
            case Tuple{+hregs, p2}:
              match p2:
                case Tuple{+hpost, p3}:
                  match p3:
                    case Tuple{+hfx2, p4}:
                      Wk.wk.pair_elim({oX == Lg.St.out(M0) : List<&2, Word(8n)>}, {onX == Lg.St.outn(M0) : U32},
                        Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}},
                          Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}, I.Cells.bytes(Hp.Cx.fi(x), N),
                          s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
                          s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
                            s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, rest), s3), Lg.No), Lg.No), Lg.No),
                        p4, hout2 => houtn2 => wfw.hit_go(extra, x, cregs, rs, fs, chs, st0, N, k0, h, m, ih, M0,
                          rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX, L, tc, ce, e, ca1, rest, tc0, s5, s6, s7, s8, s9, s10, s11, s13, s14, s15, s16, h307,
                          himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, L2, hregs, hpost, hfx2, hout2, houtn2))

# the Mat hit: wargs goes on to the rest, the label loses a pointer, its argument
# cell is free, and the walk goes on in h
def wfw.hit(rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Mat{k0, h, m}),
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc0: U32, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +bq: Bk.Quan, +bk: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +r7: U32, +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{bq, bk, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Mat{k0, h, m}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Mat{k0, h, m})), Wk.wk.pot(Con{A.Ag{bq, bk, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.dec(6n), Mc.M.release(5n),
      Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Mc.M.set(16n, Mc.M.c(1))]),
    Wk.wk.with_regs(M, Wk.wk.RS(tc0, ca, ce, List.length(&2, A.Ag, e), 0,
      [ca, Hp.Fd(2n, Lg.St.cells(M), ca), r7, b8, b9, b10, b11, tc, b13, b14, b15, b16])),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
      s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, rest), s3), Lg.No), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ag = {A.Ag{bq, bk, ax} : A.Ag}
      +n = List.length(&2, A.Ag, e)
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wx = Hp.Fd(2n, Lg.St.cells(s), ca)
      +ca1 = Hp.Fd(1n, Lg.St.cells(s), ca)
      +scL = {[ca, wx, r7, b8, b9, b10, b11, tc, b13, b14, b15, b16] : List<&2, U32>}
      +RS3 = Wk.wk.RS(tc0, ca, ce, n, 0, scL)
      +RS4 = Wk.wk.RS(tc0, ca1, ce, n, 0, scL)
      +S3 = Wk.wk.with_regs(s, RS3)
      +S4 = Wk.wk.with_regs(s, RS4)
      -Qh = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, rest), s2) : Cr.Cir.State -> Type}
      -CONT = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Qh, Lg.No), Lg.No) : Cr.Cir.State -> Type}
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs_f, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs_f, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs_f, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +hca_cell = Wk.wk.chs_con_cell(x, stH, ag, rest, ca, hgo)
      +hf1 = Wk.wk.eval_field(True{}, 1n, Mc.M.g(5n), S3, ca, Wk.wk.wr_g(True{}, s, RS3, 5n), hca_cell)
      +h307 = Wk.wk.imgok_im_ge(x, Lg.St.cells(s), Wk.wk.h_img(x, stH, L, rs, fs, chs_f, hs))
      +hn2 = Wc.wc.mat_hn_h(List.length(&2, U32, L), Pg.Term.size(h), Pg.Term.size(m), Wk.wk.pot(rest),
        Wk.wk.pot(Con{ag, rest}), N, hn, Wk.wk.pot_le2(rest))
      +hs4 = Hp.h.chs_swap(x, stH, L, rs, fs, [], Hp.Ch{ce, e}, Hp.Ch{ca, Con{ag, rest}}, chs, hs)
      +tail = {Cr.Cir.Stmt.seq{Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}} : Cr.Cir.Stmt}
      trel = Wk.wk.release_arg_in(rel_fn, extra, x, S4, cregs, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, 5n, 6n, ca, ag, rest, b,
        hs4, Wk.wk.wr_reg(s, RS4, 5n), Wk.wk.wr_reg(s, RS4, 6n))
      twk = Lg.tot.wk.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.dec(6n), Mc.M.release(5n)}, S4, b, b,
        x2 => &L2:List<&2, U32> -> {Lg.St.regs(x2) == Lg.St.regs(S4) : List<&2, U32>} &
          ({Hp.H(x, Wk.wk.with_regs(x2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(S4), ca), rest}, Con{Hp.Ch{ce, e}, chs}}) &&
           Hp.Agree(L2, Lg.St.cells(S4), Lg.St.cells(x2)) && R.Shrunk(L2, L) &&
           U32.is_eq(Lg.St.next(x2), Lg.St.next(S4)) && Nat.is_le(R.Stat(x2), R.Stat(S4)) &&
           I.ImgOK.agree(x, Lg.St.cells(S4), Lg.St.cells(x2)) == True{} : Bool} &
          ({Lg.St.fixed(x2) == Lg.St.fixed(S4) : Lg.St.Fixed} &
           ({Lg.St.out(x2) == Lg.St.out(S4) : List<&2, Word(8n)>} & {Lg.St.outn(x2) == Lg.St.outn(S4) : U32}))),
        x2 => Lg.Tot.go(funcs, True{}, tail, x2, b, CONT, Lg.No), Lg.No, Lg.No,
        Wk.wk.nat_le_refl(b),
        x2 => pp => wfw.hit_after(extra, x, cregs, rs, fs, chs, st0, N, k0, h, m, ih, s, x2, L, tc, ce, e, ca1, rest, tc0, ca, wx, r7, b8, b9, b10, b11, b13, b14, b15, b16,
          h307, himg, hat, hwin, hn2, hhw, hst, hfx, hout, houtn, pp),
        k => x2 => hh => hh, trel)
      tseq = Lg.tot.seq.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.dec(6n), Mc.M.release(5n)}, tail, S4, b, CONT, Lg.No, twk)
      tre = Wc.wc.tot_reassoc(funcs, True{}, Mc.M.dec(6n), Mc.M.release(5n), tail, S4, b, CONT, tseq)
      Wk.wk.set_wr(funcs, True{}, 1n, Mc.M.f(1n, Mc.M.g(5n)), Cr.Cir.Stmt.seq{Mc.M.dec(6n), Cr.Cir.Stmt.seq{Mc.M.release(5n), tail}},
        s, RS3, b, CONT, ca1, hf1, {==}, tre)


# The WNil branch
# ---------------

def wfw.c3() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.wnil())))

def wfw.c4() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.unit())))

def wfw.s_hitn() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.dec(6n), Mc.M.release(5n),
    Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Mc.M.set(16n, Mc.M.c(1))])

def wfw.s_b3() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(11n)))), Mc.M.when(wfw.c4(), wfw.s_hitn())])

def wfw.s_nil() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(0n))), Mc.M.while(wfw.lcond(Mc.N.wnil()), wfw.lbody()), Mc.M.when(wfw.c3(), wfw.s_b3())])

# a smaller IH from a larger one
def wfw.ih_down(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +big: Bk.Term, +sm: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, big),
  +hle: N.Le(Pg.Term.size(sm), Pg.Term.size(big))) -> Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, sm):
  s1 => hl => ih(s1, Wk.wk.nat_lt_of_le_succ(Pg.Term.size(s1), Pg.Term.size(big),
    N.le_trans(1n+Pg.Term.size(s1), Pg.Term.size(sm), Pg.Term.size(big), Wk.wk.nat_le_succ_of_lt(Pg.Term.size(s1), Pg.Term.size(sm), hl), hle)))

def wfw.hn_mono(+a: Nat, +s1: Nat, +s2: Nat, +p: Nat, +n: Nat, +hle: N.Le(s1, s2),
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, s2), p)), 2n+n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, s1), p)), 2n+n) == True{} : Bool}:
  +hA = Wk.wk.nat_mul_le_r(2n, s1, s2, hle)
  +hB = N.add_mono(Nat.mul(2n, s1), Nat.mul(2n, s2), p, p, hA, N.le_refl(p))
  +hC = Wk.wk.nat_add_le_r(a, Nat.add(Nat.mul(2n, s1), p), Nat.add(Nat.mul(2n, s2), p), hB)
  Wk.wk.fromT(Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, s1), p)), 2n+n),
    N.le_trans(Nat.add(a, Nat.add(Nat.mul(2n, s1), p)), Nat.add(a, Nat.add(Nat.mul(2n, s2), p)), 2n+n, hC,
      N.toLe(Nat.add(a, Nat.add(Nat.mul(2n, s2), p)), 2n+n, hn)))

def wfw.nil_hit(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b12: U32, +r13: U32, +b14: U32, +r15: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +c2: U32, +c12: U32, +hh: Bk.Term,
  +ht4: {(U32.is_eq(Hp.Tg(Lg.St.cells(M), c12), Mc.T.mat()) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(M), c12), Mc.N.unit())) == True{} : Bool},
  +himg_h: {Hp.V.img(x, Lg.St.cells(M), c12) == True{} : Bool},
  +hat_h: {Hp.V.is(Hp.V.at(x, M, c12, 0n), hh) == True{} : Bool},
  +hwin_h: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c12), x) == True{} : Bool},
  +E03: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}) == A.AM.walk(Hp.Cx.ds(x), hh, e, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}) : A.AW},
  +hleh: N.Le(Pg.Term.size(hh), Pg.Term.size(Bk.Term.Prj{h}))) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfw.s_hitn(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, c12, r13, b14, r15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, cl, ca)
      +wq = Hp.Qn(cl, ca)
      +ag = {A.Ag{q, k, Hp.V.word(0n, v)} : A.Ag}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{ag, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      +hfixed = Wk.wk.imgok_fixed(x, cl, himgok)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs1, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs1, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs1, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +eqn = Wk.wk.chs_con_qn(x, stH, ag, rest, ca, hgo)
      +hzq = {(%eqn : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hlive = WP.wp.live_of(q, hzq)
      +RC2 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, c12, r13, b14, r15, 0] : List<&2, U32>}
      +etg12 = Wk.wk.u32_eq_ok(Hp.Tg(cl, c12), Mc.T.mat(), K.bool.and_l(U32.is_eq(Hp.Tg(cl, c12), Mc.T.mat()), U32.is_eq(Hp.Fd(2n, cl, c12), Mc.N.unit()), ht4))
      +efd12 = Wk.wk.u32_eq_ok(Hp.Fd(2n, cl, c12), Mc.N.unit(), K.bool.and_r(U32.is_eq(Hp.Tg(cl, c12), Mc.T.mat()), U32.is_eq(Hp.Fd(2n, cl, c12), Mc.N.unit()), ht4))
      +vtag = wfw.tag_is(x, s, c12, hh, 14, hat_h, etg12, {==})
      +W0 = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{ag, rest})
      -G = Lg.Tot.go(funcs, True{}, wfw.s_hitn(), Wk.wk.with_regs(s, RC2), b, K4, Lg.No)
      wfw.mat_of(hh, vtag, G, k1 => hb1 => mb => eh => (
        +hatm = {(%eh : {Hp.V.is(Hp.V.at(x, s, c12, 0n), _) == True{} : Bool}; hat_h) : {Hp.V.is(Hp.V.at(x, s, c12, 0n), Bk.Term.Mat{k1, hb1, mb}) == True{} : Bool}}
        +E03m = {(%eh : {W0 == A.AM.walk(Hp.Cx.ds(x), _, e, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}) : A.AW}; E03) : {W0 == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k1, hb1, mb}, e, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}) : A.AW}}
        +hlem = {(%eh : N.Le(Pg.Term.size(_), Pg.Term.size(Bk.Term.Prj{h})); hleh) : N.Le(Pg.Term.size(Bk.Term.Mat{k1, hb1, mb}), Pg.Term.size(Bk.Term.Prj{h}))}
        +etm = Wk.wk.v_is_some(Hp.V.at(x, s, c12, 0n), Bk.Term.Mat{k1, hb1, mb}, hatm)
        +en2 = WP.wp.p1({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c12)) == Some{k1} : Maybe<&2, List<&2, Word(8n)>>},
          {Hp.Fd(2n, cl, c12) == Mc.Img.id(Hp.Cx.ks(x), k1, 0) : U32}, Wk.wk.v_mat_name(U32.to_nat(nx), x, cl, c12, k1, hb1, mb, etm))
        +ei2 = WP.wp.p2({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c12)) == Some{k1} : Maybe<&2, List<&2, Word(8n)>>},
          {Hp.Fd(2n, cl, c12) == Mc.Img.id(Hp.Cx.ks(x), k1, 0) : U32}, Wk.wk.v_mat_name(U32.to_nat(nx), x, cl, c12, k1, hb1, mb, etm))
        +hnm = wfw.lab_name(x, cl, Mc.N.unit(), Pg.Program.name.unit(), Wk.wk.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed))
        +hid = wfw.lab_id(x, cl, Mc.N.unit(), Pg.Program.name.unit(), Wk.wk.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed))
        +eiff = Wk.wk.name_eq_iff(Hp.Cx.ks(x), Mc.N.unit(), Hp.Fd(2n, cl, c12), Pg.Program.name.unit(), k1, hnm, hid, en2, ei2)
        +h3e = {(%Equal.sym(U32, Hp.Fd(2n, cl, c12), Mc.N.unit(), efd12) : {U32.is_eq(Mc.N.unit(), _) == True{} : Bool}; Wk.wk.u32_eq_refl(Mc.N.unit())) :
          {U32.is_eq(Mc.N.unit(), Hp.Fd(2n, cl, c12)) == True{} : Bool}}
        +hn1 = Equal.trans(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), k1), U32.is_eq(Mc.N.unit(), Hp.Fd(2n, cl, c12)), True{},
          Equal.sym(Bool, U32.is_eq(Mc.N.unit(), Hp.Fd(2n, cl, c12)), Sd.Name.is_eq(Pg.Program.name.unit(), k1), eiff), h3e)
        +E3 = wfw.am_hit(Hp.Cx.ds(x), k1, hb1, mb, e, q, k, Pg.Program.name.unit(), rest, hlive, hn1)
        +Eall = Equal.trans(A.AW, W0, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k1, hb1, mb}, e, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}), A.AM.walk(Hp.Cx.ds(x), hb1, e, rest), E03m, E3)
        ihM = wfw.ih_down(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}, Bk.Term.Mat{k1, hb1, mb}, ih, hlem)
        +hnM = wfw.hn_mono(List.length(&2, U32, L), Pg.Term.size(Bk.Term.Mat{k1, hb1, mb}), Pg.Term.size(Bk.Term.Prj{h}), Wk.wk.pot(Con{ag, rest}), N, hlem, hn)
        thit = wfw.hit(rel_fn, extra, x, cregs, rs, fs, chs, st0, N, k1, hb1, mb, ihM, s, L, tc, c12, ce, e, ca, q, k, Hp.V.word(0n, v), rest,
          wq, b8, b9, b10, c2, r13, b14, r15, 0, hs, himg_h, hatm, hwin_h, hnM, hhw, hst, hfx, hout, houtn)
        %Equal.sym(A.AW, W0, A.AM.walk(Hp.Cx.ds(x), hb1, e, rest), Eall) :
          Lg.Tot.go(funcs, True{}, wfw.s_hitn(), Wk.wk.with_regs(s, RC2), b,
            s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b,
              s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, s3), Lg.No), Lg.No), Lg.No)
        thit))

def wfw.nil_mat(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b12: U32, +r13: U32, +b14: U32, +r15: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +c2: U32, +k0: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term,
  +himg2: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Mat{k0, hh, mm}) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +hw: {A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(Pg.Term.size(Bk.Term.Mat{k0, hh, mm}), Pg.Term.size(h)) == True{} : Bool},
  +hfd: {Hp.Fd(2n, Lg.St.cells(M), c2) == Mc.N.wnil() : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfw.s_b3(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, b12, r13, b14, r15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, cl, ca)
      +wq = Hp.Qn(cl, ca)
      +ag = {A.Ag{q, k, Hp.V.word(0n, v)} : A.Ag}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{ag, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      +hfixed = Wk.wk.imgok_fixed(x, cl, himgok)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs1, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs1, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs1, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +eqn = Wk.wk.chs_con_qn(x, stH, ag, rest, ca, hgo)
      +hzq = {(%eqn : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hlive = WP.wp.live_of(q, hzq)
      +RC = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, b12, r13, b14, r15, 0] : List<&2, U32>}
      +S = Wk.wk.with_regs(s, RC)
      +hc2 = Wk.wk.fix_is_cell_img(x, stH, c2, hfix, himg2)
      +hg11 = Wk.wk.wr_g(True{}, s, RC, 11n)
      +etm = Wk.wk.v_is_some(Hp.V.at(x, s, c2, 0n), Bk.Term.Mat{k0, hh, mm}, hat2)
      +en2 = WP.wp.p1({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c2)) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>}, {Hp.Fd(2n, cl, c2) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32}, Wk.wk.v_mat_name(U32.to_nat(nx), x, cl, c2, k0, hh, mm, etm))
      +ei2 = WP.wp.p2({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c2)) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>}, {Hp.Fd(2n, cl, c2) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32}, Wk.wk.v_mat_name(U32.to_nat(nx), x, cl, c2, k0, hh, mm, etm))
      +hnm = wfw.lab_name(x, cl, Mc.N.wnil(), Pg.Program.name.wnil(), Wk.wk.fix_lab_wnil(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed))
      +hid = wfw.lab_id(x, cl, Mc.N.wnil(), Pg.Program.name.wnil(), Wk.wk.fix_lab_wnil(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed))
      +eiff = Wk.wk.name_eq_iff(Hp.Cx.ks(x), Mc.N.wnil(), Hp.Fd(2n, cl, c2), Pg.Program.name.wnil(), k0, hnm, hid, en2, ei2)
      +h3e = {(%Equal.sym(U32, Hp.Fd(2n, cl, c2), Mc.N.wnil(), hfd) : {U32.is_eq(Mc.N.wnil(), _) == True{} : Bool}; Wk.wk.u32_eq_refl(Mc.N.wnil())) :
        {U32.is_eq(Mc.N.wnil(), Hp.Fd(2n, cl, c2)) == True{} : Bool}}
      +hn0 = Equal.trans(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), k0), U32.is_eq(Mc.N.wnil(), Hp.Fd(2n, cl, c2)), True{},
        Equal.sym(Bool, U32.is_eq(Mc.N.wnil(), Hp.Fd(2n, cl, c2)), Sd.Name.is_eq(Pg.Program.name.wnil(), k0), eiff), h3e)
      +W0 = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{ag, rest})
      +E1 = wfw.am_prj(Hp.Cx.ds(x), h, e, q, k, Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()}, rest, hlive)
      +E2 = wfw.am_hit(Hp.Cx.ds(x), k0, hh, mm, e, q, k && True{}, Pg.Program.name.wnil(), Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}, hlive, hn0)
      +E03 = Equal.trans(A.AW, W0, A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), A.AM.walk(Hp.Cx.ds(x), hh, e, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}), E1, Equal.trans(A.AW, A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), A.AM.walk(Hp.Cx.ds(x), hh, e, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}), hw, E2))
      +hleh = N.le_trans(Pg.Term.size(hh), Pg.Term.size(Bk.Term.Mat{k0, hh, mm}), 1n+Pg.Term.size(h),
        N.le_succ(Pg.Term.size(hh), Nat.add(Pg.Term.size(hh), Pg.Term.size(mm)), N.le_add_r(Pg.Term.size(hh), Pg.Term.size(mm))),
        N.le_succ(Pg.Term.size(Bk.Term.Mat{k0, hh, mm}), Pg.Term.size(h), N.toLe(Pg.Term.size(Bk.Term.Mat{k0, hh, mm}), Pg.Term.size(h), hsz)))
      +etg = Wk.wk.tag_of(x, s, c2, Bk.Term.Mat{k0, hh, mm}, 14, {==}, hat2, {==})
      -G3 = Lg.Tot.go(funcs, True{}, wfw.s_b3(), S, b, K4, Lg.No)
      Wc.wc.mat_aux_elim(x, s, c2, hh, mm, G3, Wk.wk.img_mat_aux(x, s, c2, k0, hh, mm, h307, himg2, hat2, hwin2, etg), himg_p => trh => trm =>
        Wc.wc.tri_elim({Hp.V.img(x, cl, Hp.Fd(2n, cl, Hp.Fd(3n, cl, c2))) == True{} : Bool}, {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, cl, Hp.Fd(3n, cl, c2)), 0n), hh) == True{} : Bool}, {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nx), cl, Hp.Fd(2n, cl, Hp.Fd(3n, cl, c2))), x) == True{} : Bool}, G3, trh, himg_h => hat_h => hwin_h => (
          +c3 = Hp.Fd(3n, cl, c2)
          +c12 = Hp.Fd(2n, cl, c3)
          +hc3 = Wk.wk.fix_is_cell_img(x, stH, c3, hfix, himg_p)
          +ef3 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(11n), S, c2, hg11, WP.wp.cell_wr(s, RC, c2, hc2))
          +ef32 = Wk.wk.eval_field(True{}, 2n, Mc.M.f(3n, Mc.M.g(11n)), S, c3, ef3, WP.wp.cell_wr(s, RC, c3, hc3))
          +RC2 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, c12, r13, b14, r15, 0] : List<&2, U32>}
          +S2 = Wk.wk.with_regs(s, RC2)
          +hc12 = Wk.wk.fix_is_cell_img(x, stH, c12, hfix, himg_h)
          +he4 = wfw.ev_tag_lab(S2, 12n, c12, Mc.T.mat(), Mc.N.unit(), Wk.wk.wr_g(True{}, s, RC2, 12n), WP.wp.cell_wr(s, RC2, c12, hc12))
          +bb4 = U32.is_eq(Hp.Tg(cl, c12), Mc.T.mat()) && U32.is_eq(Hp.Fd(2n, cl, c12), Mc.N.unit())
          -G4 = Lg.Tot.go(funcs, True{}, Mc.M.when(wfw.c4(), wfw.s_hitn()), S2, b, K4, Lg.No)
          t4 = wfw.bcase4(bb4, WP.wp.UnpackSpec(), Wk.wk.DecSpec(), Wk.wk.RelSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), G4, unpack_fn, dec_fn, rel_fn, ih,
            ht => u => d => r => i => wfw.if_t(funcs, wfw.c4(), wfw.s_hitn(), Cr.Cir.Stmt.nop{}, S2, b, K4, bb4, he4, ht,
              wfw.nil_hit(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, b12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, c2, c12, hh, ht, himg_h, hat_h, hwin_h, E03, hleh)),
            hf => u => d => r => i => wfw.when_f(funcs, wfw.c4(), wfw.s_hitn(), S2, b, K4, bb4, he4, hf,
              WP.wp.prj_general(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, Hp.V.word(0n, v), rest, ca, s, L, tc, ce, e, b8, b9, b10, c2, c12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)))
          Wk.wk.set_wr(funcs, True{}, 12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(11n))), Cr.Cir.Stmt.seq{Mc.M.when(wfw.c4(), wfw.s_hitn()), Cr.Cir.Stmt.nop{}},
            s, RC, b, K4, c12, ef32, {==}, WP.wp.tot_then_nop(funcs, True{}, Mc.M.when(wfw.c4(), wfw.s_hitn()), S2, b, K4, t4)))))

def wfw.nil_after(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b12: U32, +r13: U32, +b14: U32, +r15: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +c2: U32, +t2: Bk.Term,
  +himg2: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, M, c2, 0n), t2) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +hw: {A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}) == A.AM.walk(Hp.Cx.ds(x), t2, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(Pg.Term.size(t2), Pg.Term.size(h)) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfw.c3(), wfw.s_b3()), Cr.Cir.Stmt.nop{}},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, b12, r13, b14, r15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, cl, ca)
      +wq = Hp.Qn(cl, ca)
      +ag = {A.Ag{q, k, Hp.V.word(0n, v)} : A.Ag}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{ag, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      +hfixed = Wk.wk.imgok_fixed(x, cl, himgok)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs1, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs1, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs1, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +eqn = Wk.wk.chs_con_qn(x, stH, ag, rest, ca, hgo)
      +hzq = {(%eqn : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hlive = WP.wp.live_of(q, hzq)
      +RC = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, b12, r13, b14, r15, 0] : List<&2, U32>}
      +S = Wk.wk.with_regs(s, RC)
      +hc2 = Wk.wk.fix_is_cell_img(x, stH, c2, hfix, himg2)
      +he3 = wfw.ev_tag_lab(S, 11n, c2, Mc.T.mat(), Mc.N.wnil(), Wk.wk.wr_g(True{}, s, RC, 11n), WP.wp.cell_wr(s, RC, c2, hc2))
      +bb3 = U32.is_eq(Hp.Tg(cl, c2), Mc.T.mat()) && U32.is_eq(Hp.Fd(2n, cl, c2), Mc.N.wnil())
      -G3 = Lg.Tot.go(funcs, True{}, Mc.M.when(wfw.c3(), wfw.s_b3()), S, b, K4, Lg.No)
      WP.wp.tot_then_nop(funcs, True{}, Mc.M.when(wfw.c3(), wfw.s_b3()), S, b, K4,
        wfw.bcase4(bb3, WP.wp.UnpackSpec(), Wk.wk.DecSpec(), Wk.wk.RelSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), G3, unpack_fn, dec_fn, rel_fn, ih,
          ht => u => d => r => i => (
            +etg = Wk.wk.u32_eq_ok(Hp.Tg(cl, c2), Mc.T.mat(), K.bool.and_l(U32.is_eq(Hp.Tg(cl, c2), Mc.T.mat()), U32.is_eq(Hp.Fd(2n, cl, c2), Mc.N.wnil()), ht))
            +hfd = Wk.wk.u32_eq_ok(Hp.Fd(2n, cl, c2), Mc.N.wnil(), K.bool.and_r(U32.is_eq(Hp.Tg(cl, c2), Mc.T.mat()), U32.is_eq(Hp.Fd(2n, cl, c2), Mc.N.wnil()), ht))
            +vtag = wfw.tag_is(x, s, c2, t2, 14, hat2, etg, {==})
            wfw.mat_of(t2, vtag, G3, k0 => hh => mm => et => (
              +hatm = {(%et : {Hp.V.is(Hp.V.at(x, s, c2, 0n), _) == True{} : Bool}; hat2) : {Hp.V.is(Hp.V.at(x, s, c2, 0n), Bk.Term.Mat{k0, hh, mm}) == True{} : Bool}}
              +hwm = {(%et : {A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}) == A.AM.walk(Hp.Cx.ds(x), _, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}) : A.AW}; hw) : {A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wnil()}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}) : A.AW}}
              +hszm = {(%et : {Nat.is_le(Pg.Term.size(_), Pg.Term.size(h)) == True{} : Bool}; hsz) : {Nat.is_le(Pg.Term.size(Bk.Term.Mat{k0, hh, mm}), Pg.Term.size(h)) == True{} : Bool}}
              wfw.if_t(funcs, wfw.c3(), wfw.s_b3(), Cr.Cir.Stmt.nop{}, S, b, K4, bb3, he3, ht,
                wfw.nil_mat(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, b12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, c2, k0, hh, mm, himg2, hatm, hwin2, hwm, hszm, hfd))))),
          hf => u => d => r => i => wfw.when_f(funcs, wfw.c3(), wfw.s_b3(), S, b, K4, bb3, he3, hf,
            WP.wp.prj_general(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, Hp.V.word(0n, v), rest, ca, s, L, tc, ce, e, b8, b9, b10, c2, b12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF))))

def wfw.wnil(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b12: U32, +r13: U32, +b14: U32, +r15: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +b11: U32) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfw.s_nil(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, r13, b14, r15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(0n, v)}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, cl, ca)
      +wq = Hp.Qn(cl, ca)
      +ag = {A.Ag{q, k, Hp.V.word(0n, v)} : A.Ag}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{ag, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      +hfixed = Wk.wk.imgok_fixed(x, cl, himgok)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs1, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs1, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs1, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +eqn = Wk.wk.chs_con_qn(x, stH, ag, rest, ca, hgo)
      +hzq = {(%eqn : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hlive = WP.wp.live_of(q, hzq)
      +R1 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, b11, b12, r13, b14, r15, 0] : List<&2, U32>}
      +S1 = Wk.wk.with_regs(s, R1)
      +hic = Wk.wk.hic(x, s, cregs, L, rs, fs, chs1, tc, hs, himg)
      +etgP = Wk.wk.tag_of(x, s, tc, Bk.Term.Prj{h}, 11, {==}, hat, {==})
      +hbit = {(%Equal.sym(U32, Hp.Tg(cl, tc), 11, etgP) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(cl, tc)), 1)) == False{} : Bool}}
      +hncon = {(%Equal.sym(U32, Hp.Tg(cl, tc), 11, etgP) : {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
        {U32.is_eq(Hp.Tg(cl, tc), Mc.T.con()) == False{} : Bool}}
      +c11 = Hp.Fd(2n, cl, tc)
      -IMF = {Hp.V.img(x, cl, c11) == True{} : Bool}
      -ATF = {Hp.V.is(Hp.V.at(x, s, c11, 0n), h) == True{} : Bool}
      -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nx), cl, c11), x) == True{} : Bool}
      +himg11 = WP.wp.p1(IMF, ATF & WNF, Wk.wk.img_child_2(x, s, tc, Bk.Term.Prj{h}, h, h307, himg, hat, hwin, hbit, hncon, {==}))
      +hat11 = WP.wp.p1(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_child_2(x, s, tc, Bk.Term.Prj{h}, h, h307, himg, hat, hwin, hbit, hncon, {==})))
      +hwin11 = WP.wp.p2(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_child_2(x, s, tc, Bk.Term.Prj{h}, h, h307, himg, hat, hwin, hbit, hncon, {==})))
      +hf0 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(0n), S1, tc, Wk.wk.wr_g(True{}, s, R1, 0n), WP.wp.cell_wr(s, R1, tc, hic))
      +hnm = wfw.lab_name(x, cl, Mc.N.wnil(), Pg.Program.name.wnil(), Wk.wk.fix_lab_wnil(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed))
      +hid = wfw.lab_id(x, cl, Mc.N.wnil(), Pg.Program.name.wnil(), Wk.wk.fix_lab_wnil(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed))
      +R2 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c11, b12, r13, b14, r15, 0] : List<&2, U32>}
      -KW = {s5 => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfw.c3(), wfw.s_b3()), Cr.Cir.Stmt.nop{}}, s5, b, K4, Lg.No) : Cr.Cir.State -> Type}
      tl = wfw.loop(funcs, x, stH, b, Mc.N.wnil(), Pg.Program.name.wnil(), Hp.Cx.ds(x), e, q, k && True{}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}, h307, hfix, hlive, hnm, hid,
        tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, b12, r13, b14, r15, 0, KW, h, c11, himg11, hat11, hwin11,
        c2 => t2 => i2 => a2 => w2 => hx => hw => hsz =>
          wfw.nil_after(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, b12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, c2, t2, i2, a2, w2, hw, hsz))
      tseq = Lg.tot.seq.go(funcs, True{}, Mc.M.while(wfw.lcond(Mc.N.wnil()), wfw.lbody()),
        Cr.Cir.Stmt.seq{Mc.M.when(wfw.c3(), wfw.s_b3()), Cr.Cir.Stmt.nop{}}, Wk.wk.with_regs(s, R2), b, K4, Lg.No, tl)
      Wk.wk.set_wr(funcs, True{}, 11n, Mc.M.f(2n, Mc.M.g(0n)),
        Cr.Cir.Stmt.seq{Mc.M.while(wfw.lcond(Mc.N.wnil()), wfw.lbody()), Cr.Cir.Stmt.seq{Mc.M.when(wfw.c3(), wfw.s_b3()), Cr.Cir.Stmt.nop{}}},
        s, R1, b, K4, c11, hf0, {==}, tseq)


# The WCon branch
# ---------------

def wfw.c3w() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.wcon())))

def wfw.c4w() -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.prj()))

def wfw.s_bind() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(14n, Mc.M.f(3n, Mc.M.g(6n))),
    Mc.M.set(12n, Mc.M.pick(Mc.M.and(Mc.M.g(14n), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
    Mc.M.set(13n, Mc.M.sub(Mc.M.g(13n), Mc.M.c(1))),
    Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.wnil())),
      Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(8)), Mc.M.set(11n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1)))),
        Mc.M.make(11n, Mc.M.c(Mc.M.h.word()), Mc.M.g(13n), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1))))),
    Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(12n)),
    Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)},
    Mc.M.set(2n, Mc.M.g(10n)),
    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))),
    Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(15n)))),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

def wfw.s_cprj() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(12n))),
    Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.lam())), Mc.M.ne(Mc.M.q(Mc.M.g(11n)), Mc.M.c(0))), Mc.M.do([
      Mc.M.set(14n, Mc.M.f(2n, Mc.M.g(11n))),
      Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.prj())), Mc.M.do([
        Mc.M.set(14n, Mc.M.f(2n, Mc.M.g(14n))),
        Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.lam())), Mc.M.ne(Mc.M.q(Mc.M.g(14n)), Mc.M.c(0))), Mc.M.do([
          Mc.M.set(15n, Mc.M.f(2n, Mc.M.g(14n))),
          Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(15n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(15n)), Mc.M.c(Mc.N.unit()))),
            wfw.s_bind())]))]))]))])

def wfw.s_b3w() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(11n)))), Mc.M.when(wfw.c4w(), wfw.s_cprj())])

def wfw.s_con() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(0n))), Mc.M.while(wfw.lcond(Mc.N.wcon()), wfw.lbody()), Mc.M.when(wfw.c3w(), wfw.s_b3w())])

# the Prj after the WCon hit: the λ, Prj, λ and Mat () chain, and the bind of the bit and the rest word

def wfw.con_prj(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b12: U32, +r13: U32, +b14: U32, +r15: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +hnz: {U32.is_eq(r13, 0) == False{} : Bool},
  +e13: {r13 == Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) : U32},
  +evv: {v == Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) : U32},
  +hok: {Hp.V.word.ok(r13, v) == True{} : Bool},
  +c2: U32, +c12: U32, +hh: Bk.Term,
  +ht4: {U32.is_eq(Hp.Tg(Lg.St.cells(M), c12), Mc.T.prj()) == True{} : Bool},
  +himg_h: {Hp.V.img(x, Lg.St.cells(M), c12) == True{} : Bool},
  +hat_h: {Hp.V.is(Hp.V.at(x, M, c12, 0n), hh) == True{} : Bool},
  +hwin_h: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c12), x) == True{} : Bool},
  +E03: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}) == A.AM.walk(Hp.Cx.ds(x), hh, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : A.AW},
  +hleh: N.Le(Pg.Term.size(hh), Pg.Term.size(Bk.Term.Prj{h}))) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfw.s_cprj(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, c12, r13, b14, r15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  ?TODO

def wfw.con_mat(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b12: U32, +r13: U32, +b14: U32, +r15: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +hnz: {U32.is_eq(r13, 0) == False{} : Bool},
  +e13: {r13 == Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) : U32},
  +evv: {v == Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) : U32},
  +hok: {Hp.V.word.ok(r13, v) == True{} : Bool},
  +c2: U32, +k0: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term,
  +himg2: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Mat{k0, hh, mm}) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +hw: {A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}) : A.AW},
  +hsz: {Nat.is_le(Pg.Term.size(Bk.Term.Mat{k0, hh, mm}), Pg.Term.size(h)) == True{} : Bool},
  +hfd: {Hp.Fd(2n, Lg.St.cells(M), c2) == Mc.N.wcon() : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfw.s_b3w(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, b12, r13, b14, r15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, cl, ca)
      +wq = Hp.Qn(cl, ca)
      +ag = {A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)} : A.Ag}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{ag, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      +hfixed = Wk.wk.imgok_fixed(x, cl, himgok)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs1, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs1, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs1, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +eqn = Wk.wk.chs_con_qn(x, stH, ag, rest, ca, hgo)
      +hzq = {(%eqn : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hlive = WP.wp.live_of(q, hzq)
      +RC = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, b12, r13, b14, r15, 0] : List<&2, U32>}
      +S = Wk.wk.with_regs(s, RC)
      +hc2 = Wk.wk.fix_is_cell_img(x, stH, c2, hfix, himg2)
      +hg11 = Wk.wk.wr_g(True{}, s, RC, 11n)
      +etm = Wk.wk.v_is_some(Hp.V.at(x, s, c2, 0n), Bk.Term.Mat{k0, hh, mm}, hat2)
      +en2 = WP.wp.p1({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c2)) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>}, {Hp.Fd(2n, cl, c2) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32}, Wk.wk.v_mat_name(U32.to_nat(nx), x, cl, c2, k0, hh, mm, etm))
      +ei2 = WP.wp.p2({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c2)) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>}, {Hp.Fd(2n, cl, c2) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32}, Wk.wk.v_mat_name(U32.to_nat(nx), x, cl, c2, k0, hh, mm, etm))
      +hnm = wfw.lab_name(x, cl, Mc.N.wcon(), Pg.Program.name.wcon(), Wk.wk.fix_lab_wcon(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed))
      +hid = wfw.lab_id(x, cl, Mc.N.wcon(), Pg.Program.name.wcon(), Wk.wk.fix_lab_wcon(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed))
      +eiff = Wk.wk.name_eq_iff(Hp.Cx.ks(x), Mc.N.wcon(), Hp.Fd(2n, cl, c2), Pg.Program.name.wcon(), k0, hnm, hid, en2, ei2)
      +h3e = {(%Equal.sym(U32, Hp.Fd(2n, cl, c2), Mc.N.wcon(), hfd) : {U32.is_eq(Mc.N.wcon(), _) == True{} : Bool}; Wk.wk.u32_eq_refl(Mc.N.wcon())) :
        {U32.is_eq(Mc.N.wcon(), Hp.Fd(2n, cl, c2)) == True{} : Bool}}
      +hn0 = Equal.trans(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), k0), U32.is_eq(Mc.N.wcon(), Hp.Fd(2n, cl, c2)), True{},
        Equal.sym(Bool, U32.is_eq(Mc.N.wcon(), Hp.Fd(2n, cl, c2)), Sd.Name.is_eq(Pg.Program.name.wcon(), k0), eiff), h3e)
      +W0 = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{ag, rest})
      +E1 = wfw.am_prj(Hp.Cx.ds(x), h, e, q, k, Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))]), rest, hlive)
      +E2 = wfw.am_hit(Hp.Cx.ds(x), k0, hh, mm, e, q, k && True{}, Pg.Program.name.wcon(), Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}, hlive, hn0)
      +E03 = Equal.trans(A.AW, W0, A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}), A.AM.walk(Hp.Cx.ds(x), hh, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}), E1, Equal.trans(A.AW, A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}), A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}), A.AM.walk(Hp.Cx.ds(x), hh, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}), hw, E2))
      +hleh = N.le_trans(Pg.Term.size(hh), Pg.Term.size(Bk.Term.Mat{k0, hh, mm}), 1n+Pg.Term.size(h),
        N.le_succ(Pg.Term.size(hh), Nat.add(Pg.Term.size(hh), Pg.Term.size(mm)), N.le_add_r(Pg.Term.size(hh), Pg.Term.size(mm))),
        N.le_succ(Pg.Term.size(Bk.Term.Mat{k0, hh, mm}), Pg.Term.size(h), N.toLe(Pg.Term.size(Bk.Term.Mat{k0, hh, mm}), Pg.Term.size(h), hsz)))
      +etg = Wk.wk.tag_of(x, s, c2, Bk.Term.Mat{k0, hh, mm}, 14, {==}, hat2, {==})
      -G3 = Lg.Tot.go(funcs, True{}, wfw.s_b3w(), S, b, K4, Lg.No)
      Wc.wc.mat_aux_elim(x, s, c2, hh, mm, G3, Wk.wk.img_mat_aux(x, s, c2, k0, hh, mm, h307, himg2, hat2, hwin2, etg), himg_p => trh => trm =>
        Wc.wc.tri_elim({Hp.V.img(x, cl, Hp.Fd(2n, cl, Hp.Fd(3n, cl, c2))) == True{} : Bool}, {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, cl, Hp.Fd(3n, cl, c2)), 0n), hh) == True{} : Bool}, {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nx), cl, Hp.Fd(2n, cl, Hp.Fd(3n, cl, c2))), x) == True{} : Bool}, G3, trh, himg_h => hat_h => hwin_h => (
          +c3 = Hp.Fd(3n, cl, c2)
          +c12 = Hp.Fd(2n, cl, c3)
          +hc3 = Wk.wk.fix_is_cell_img(x, stH, c3, hfix, himg_p)
          +ef3 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(11n), S, c2, hg11, WP.wp.cell_wr(s, RC, c2, hc2))
          +ef32 = Wk.wk.eval_field(True{}, 2n, Mc.M.f(3n, Mc.M.g(11n)), S, c3, ef3, WP.wp.cell_wr(s, RC, c3, hc3))
          +RC2 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, c12, r13, b14, r15, 0] : List<&2, U32>}
          +S2 = Wk.wk.with_regs(s, RC2)
          +hc12 = Wk.wk.fix_is_cell_img(x, stH, c12, hfix, himg_h)
          +he4 = wfw.ev_tag(S2, 12n, c12, Mc.T.prj(), Wk.wk.wr_g(True{}, s, RC2, 12n), WP.wp.cell_wr(s, RC2, c12, hc12))
          +bb4 = U32.is_eq(Hp.Tg(cl, c12), Mc.T.prj())
          -G4 = Lg.Tot.go(funcs, True{}, Mc.M.when(wfw.c4w(), wfw.s_cprj()), S2, b, K4, Lg.No)
          t4 = wfw.bcase4(bb4, WP.wp.UnpackSpec(), Wk.wk.DecSpec(), Wk.wk.RelSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), G4, unpack_fn, dec_fn, rel_fn, ih,
            ht => u => d => r => i => wfw.if_t(funcs, wfw.c4w(), wfw.s_cprj(), Cr.Cir.Stmt.nop{}, S2, b, K4, bb4, he4, ht,
              wfw.con_prj(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, b12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hnz, e13, evv, hok, c2, c12, hh, ht, himg_h, hat_h, hwin_h, E03, hleh)),
            hf => u => d => r => i => wfw.when_f(funcs, wfw.c4w(), wfw.s_cprj(), S2, b, K4, bb4, he4, hf,
              WP.wp.prj_general(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest, ca, s, L, tc, ce, e, b8, b9, b10, c2, c12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)))
          Wk.wk.set_wr(funcs, True{}, 12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(11n))), Cr.Cir.Stmt.seq{Mc.M.when(wfw.c4w(), wfw.s_cprj()), Cr.Cir.Stmt.nop{}},
            s, RC, b, K4, c12, ef32, {==}, WP.wp.tot_then_nop(funcs, True{}, Mc.M.when(wfw.c4w(), wfw.s_cprj()), S2, b, K4, t4)))))

def wfw.con_after(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b12: U32, +r13: U32, +b14: U32, +r15: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +hnz: {U32.is_eq(r13, 0) == False{} : Bool},
  +e13: {r13 == Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) : U32},
  +evv: {v == Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) : U32},
  +hok: {Hp.V.word.ok(r13, v) == True{} : Bool},
  +c2: U32, +t2: Bk.Term,
  +himg2: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, M, c2, 0n), t2) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +hw: {A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}) == A.AM.walk(Hp.Cx.ds(x), t2, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}) : A.AW},
  +hsz: {Nat.is_le(Pg.Term.size(t2), Pg.Term.size(h)) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfw.c3w(), wfw.s_b3w()), Cr.Cir.Stmt.nop{}},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, b12, r13, b14, r15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, cl, ca)
      +wq = Hp.Qn(cl, ca)
      +ag = {A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)} : A.Ag}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{ag, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      +hfixed = Wk.wk.imgok_fixed(x, cl, himgok)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs1, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs1, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs1, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +eqn = Wk.wk.chs_con_qn(x, stH, ag, rest, ca, hgo)
      +hzq = {(%eqn : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hlive = WP.wp.live_of(q, hzq)
      +RC = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, b12, r13, b14, r15, 0] : List<&2, U32>}
      +S = Wk.wk.with_regs(s, RC)
      +hc2 = Wk.wk.fix_is_cell_img(x, stH, c2, hfix, himg2)
      +he3 = wfw.ev_tag_lab(S, 11n, c2, Mc.T.mat(), Mc.N.wcon(), Wk.wk.wr_g(True{}, s, RC, 11n), WP.wp.cell_wr(s, RC, c2, hc2))
      +bb3 = U32.is_eq(Hp.Tg(cl, c2), Mc.T.mat()) && U32.is_eq(Hp.Fd(2n, cl, c2), Mc.N.wcon())
      -G3 = Lg.Tot.go(funcs, True{}, Mc.M.when(wfw.c3w(), wfw.s_b3w()), S, b, K4, Lg.No)
      WP.wp.tot_then_nop(funcs, True{}, Mc.M.when(wfw.c3w(), wfw.s_b3w()), S, b, K4,
        wfw.bcase4(bb3, WP.wp.UnpackSpec(), Wk.wk.DecSpec(), Wk.wk.RelSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), G3, unpack_fn, dec_fn, rel_fn, ih,
          ht => u => d => r => i => (
            +etg = Wk.wk.u32_eq_ok(Hp.Tg(cl, c2), Mc.T.mat(), K.bool.and_l(U32.is_eq(Hp.Tg(cl, c2), Mc.T.mat()), U32.is_eq(Hp.Fd(2n, cl, c2), Mc.N.wcon()), ht))
            +hfd = Wk.wk.u32_eq_ok(Hp.Fd(2n, cl, c2), Mc.N.wcon(), K.bool.and_r(U32.is_eq(Hp.Tg(cl, c2), Mc.T.mat()), U32.is_eq(Hp.Fd(2n, cl, c2), Mc.N.wcon()), ht))
            +vtag = wfw.tag_is(x, s, c2, t2, 14, hat2, etg, {==})
            wfw.mat_of(t2, vtag, G3, k0 => hh => mm => et => (
              +hatm = {(%et : {Hp.V.is(Hp.V.at(x, s, c2, 0n), _) == True{} : Bool}; hat2) : {Hp.V.is(Hp.V.at(x, s, c2, 0n), Bk.Term.Mat{k0, hh, mm}) == True{} : Bool}}
              +hwm = {(%et : {A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}) == A.AM.walk(Hp.Cx.ds(x), _, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}) : A.AW}; hw) : {A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.wcon()}}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}}) : A.AW}}
              +hszm = {(%et : {Nat.is_le(Pg.Term.size(_), Pg.Term.size(h)) == True{} : Bool}; hsz) : {Nat.is_le(Pg.Term.size(Bk.Term.Mat{k0, hh, mm}), Pg.Term.size(h)) == True{} : Bool}}
              wfw.if_t(funcs, wfw.c3w(), wfw.s_b3w(), Cr.Cir.Stmt.nop{}, S, b, K4, bb3, he3, ht,
                wfw.con_mat(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, b12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hnz, e13, evv, hok, c2, k0, hh, mm, himg2, hatm, hwin2, hwm, hszm, hfd))))),
          hf => u => d => r => i => wfw.when_f(funcs, wfw.c3w(), wfw.s_b3w(), S, b, K4, bb3, he3, hf,
            WP.wp.prj_general(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest, ca, s, L, tc, ce, e, b8, b9, b10, c2, b12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF))))

def wfw.wcon(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b12: U32, +r13: U32, +b14: U32, +r15: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +hnz: {U32.is_eq(r13, 0) == False{} : Bool},
  +e13: {r13 == Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) : U32},
  +evv: {v == Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) : U32},
  +hok: {Hp.V.word.ok(r13, v) == True{} : Bool},
  +b11: U32) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfw.s_con(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, r13, b14, r15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, cl, ca)
      +wq = Hp.Qn(cl, ca)
      +ag = {A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)} : A.Ag}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{ag, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      +hfixed = Wk.wk.imgok_fixed(x, cl, himgok)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs1, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs1, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs1, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +eqn = Wk.wk.chs_con_qn(x, stH, ag, rest, ca, hgo)
      +hzq = {(%eqn : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hlive = WP.wp.live_of(q, hzq)
      +R1 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, b11, b12, r13, b14, r15, 0] : List<&2, U32>}
      +S1 = Wk.wk.with_regs(s, R1)
      +hic = Wk.wk.hic(x, s, cregs, L, rs, fs, chs1, tc, hs, himg)
      +etgP = Wk.wk.tag_of(x, s, tc, Bk.Term.Prj{h}, 11, {==}, hat, {==})
      +hbit = {(%Equal.sym(U32, Hp.Tg(cl, tc), 11, etgP) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(cl, tc)), 1)) == False{} : Bool}}
      +hncon = {(%Equal.sym(U32, Hp.Tg(cl, tc), 11, etgP) : {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
        {U32.is_eq(Hp.Tg(cl, tc), Mc.T.con()) == False{} : Bool}}
      +c11 = Hp.Fd(2n, cl, tc)
      -IMF = {Hp.V.img(x, cl, c11) == True{} : Bool}
      -ATF = {Hp.V.is(Hp.V.at(x, s, c11, 0n), h) == True{} : Bool}
      -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nx), cl, c11), x) == True{} : Bool}
      +himg11 = WP.wp.p1(IMF, ATF & WNF, Wk.wk.img_child_2(x, s, tc, Bk.Term.Prj{h}, h, h307, himg, hat, hwin, hbit, hncon, {==}))
      +hat11 = WP.wp.p1(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_child_2(x, s, tc, Bk.Term.Prj{h}, h, h307, himg, hat, hwin, hbit, hncon, {==})))
      +hwin11 = WP.wp.p2(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_child_2(x, s, tc, Bk.Term.Prj{h}, h, h307, himg, hat, hwin, hbit, hncon, {==})))
      +hf0 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(0n), S1, tc, Wk.wk.wr_g(True{}, s, R1, 0n), WP.wp.cell_wr(s, R1, tc, hic))
      +hnm = wfw.lab_name(x, cl, Mc.N.wcon(), Pg.Program.name.wcon(), Wk.wk.fix_lab_wcon(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed))
      +hid = wfw.lab_id(x, cl, Mc.N.wcon(), Pg.Program.name.wcon(), Wk.wk.fix_lab_wcon(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed))
      +R2 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c11, b12, r13, b14, r15, 0] : List<&2, U32>}
      -KW = {s5 => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfw.c3w(), wfw.s_b3w()), Cr.Cir.Stmt.nop{}}, s5, b, K4, Lg.No) : Cr.Cir.State -> Type}
      tl = wfw.loop(funcs, x, stH, b, Mc.N.wcon(), Pg.Program.name.wcon(), Hp.Cx.ds(x), e, q, k && True{}, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}, h307, hfix, hlive, hnm, hid,
        tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, b12, r13, b14, r15, 0, KW, h, c11, himg11, hat11, hwin11,
        c2 => t2 => i2 => a2 => w2 => hx => hw => hsz =>
          wfw.con_after(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, b12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hnz, e13, evv, hok, c2, t2, i2, a2, w2, hw, hsz))
      tseq = Lg.tot.seq.go(funcs, True{}, Mc.M.while(wfw.lcond(Mc.N.wcon()), wfw.lbody()),
        Cr.Cir.Stmt.seq{Mc.M.when(wfw.c3w(), wfw.s_b3w()), Cr.Cir.Stmt.nop{}}, Wk.wk.with_regs(s, R2), b, K4, Lg.No, tl)
      Wk.wk.set_wr(funcs, True{}, 11n, Mc.M.f(2n, Mc.M.g(0n)),
        Cr.Cir.Stmt.seq{Mc.M.while(wfw.lcond(Mc.N.wcon()), wfw.lbody()), Cr.Cir.Stmt.seq{Mc.M.when(wfw.c3w(), wfw.s_b3w()), Cr.Cir.Stmt.nop{}}},
        s, R1, b, K4, c11, hf0, {==}, tseq)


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
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, cl, ca)
      +wq = Hp.Qn(cl, ca)
      +w = Hp.Fd(2n, cl, wx)
      +bits = Hp.Fd(3n, cl, wx)
      +tg = Hp.Tg(cl, wx)
      +stH = Wk.wk.with_regs(s, cregs)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      -HA = {Hp.V.held.at(x, stH, wx, 0n, ax) == True{} : Bool}
      -IN1 = {Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), cl, wx), x, stH, L) == True{} : Bool}
      -IN2 = {Hp.V.in(x, stH, L, wx) == True{} : Bool}
      -IN3 = {Lg.St.is_cell(stH, wx) == True{} : Bool}
      -MM = {K.Mem(L, ca) == True{} : Bool}
      +hicw = {WP.wp.p2(IN2, IN3, WP.wp.p2(IN1, IN2 & IN3, WP.wp.p2(HA, IN1 & (IN2 & IN3), WP.wp.p2(MM, HA & (IN1 & (IN2 & IN3)),
        Wk.wk.chs_con_wx_info(x, stH, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs))))) : {Lg.St.is_cell(s, wx) == True{} : Bool}}
      +hheld = WP.wp.p1(HA, IN1 & (IN2 & IN3), WP.wp.p2(MM, HA & (IN1 & (IN2 & IN3)),
        Wk.wk.chs_con_wx_info(x, stH, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs)))
      +his = K.bool.and_l(Hp.V.is(Hp.V.at(x, stH, wx, 0n), ax), Hp.V.rc(U32.to_nat(nx), cl, wx, 0n), hheld)
      +etm = Wk.wk.v_is_some(Hp.V.at(x, stH, wx, 0n), ax, his)
      +R0 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, b11, b12, b13, b14, tg, 0] : List<&2, U32>}
      +R1 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, b11, b12, w, b14, tg, 0] : List<&2, U32>}
      +S1 = Wk.wk.with_regs(s, R1)
      +ef13 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(6n), Wk.wk.with_regs(s, R0), wx, Wk.wk.wr_g(True{}, s, R0, 6n), WP.wp.cell_wr(s, R0, wx, hicw))
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(13n), Mc.M.c(0), S1, w, 0, Wk.wk.wr_g(True{}, s, R1, 13n), {==})
      +bb = U32.is_eq(w, 0)
      -CI = Mc.M.eq(Mc.M.g(13n), Mc.M.c(0))
      -G1 = Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.if{CI, wfw.s_nil(), wfw.s_con()}, S1, b, K4, Lg.No)
      -OK = {Hp.V.word.ok(w, bits) == True{} : Bool}
      -EV = {ax == Hp.V.word(U32.to_nat(w), bits) : Bk.Term}
      tif = Wk.wk.pair_elim(OK, EV, G1, Hp.view.word(U32.to_nat(nx), x, cl, wx, 0n, ax, etm, htg), hok => ev0 =>
        wfw.bcase4(bb, WP.wp.UnpackSpec(), Wk.wk.DecSpec(), Wk.wk.RelSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), G1,
          unpack_fn, dec_fn, rel_fn, ih,
          ht => u => d => r => i => (
            +e0 = Equal.cong(U32, Nat, z => U32.to_nat(z), w, 0, Wk.wk.u32_eq_ok(w, 0, ht))
            +evz = Equal.trans(Bk.Term, ax, Hp.V.word(U32.to_nat(w), bits), Hp.V.word(0n, bits), ev0,
              Equal.cong(Nat, Bk.Term, z => Hp.V.word(z, bits), U32.to_nat(w), 0n, e0))
            +hs0 = {(%evz : {Hp.H(x, stH, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, _}, rest}}, chs}}) == True{} : Bool}; hs) :
              {Hp.H(x, stH, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(0n, bits)}, rest}}, chs}}) == True{} : Bool}}
            +hn0 = {(%evz : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, _}, rest}))), 2n+N) == True{} : Bool}; hn) :
              {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(0n, bits)}, rest}))), 2n+N) == True{} : Bool}}
            tw = wfw.wnil(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, bits, rest, ca, s, L, tc, ce, e,
              b8, b9, b10, b12, w, b14, tg, hs0, himg, hat, hwin, hn0, hhw, hst, hfx, hout, houtn, hzF, b11)
            tw2 = {(%Equal.sym(Bk.Term, ax, Hp.V.word(0n, bits), evz) :
              Lg.Tot.go(funcs, True{}, wfw.s_nil(), S1, b, s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b,
                s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b,
                  s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, _}, rest}), s3), Lg.No), Lg.No), Lg.No);
              tw) : Lg.Tot.go(funcs, True{}, wfw.s_nil(), S1, b, K4, Lg.No)}
            wfw.if_t(funcs, CI, wfw.s_nil(), wfw.s_con(), S1, b, K4, bb, he, ht, tw2)),
          hf => u => d => r => i => (
            +es = Equal.sym(Nat, 1n+U32.to_nat(U32.sub(w, 1)), U32.to_nat(w), Wk.wk.u32_sub1_nat(w, hf))
            +evs = Equal.trans(Bk.Term, ax, Hp.V.word(U32.to_nat(w), bits), Hp.V.word(1n+U32.to_nat(U32.sub(w, 1)), bits), ev0,
              Equal.cong(Nat, Bk.Term, z => Hp.V.word(z, bits), U32.to_nat(w), 1n+U32.to_nat(U32.sub(w, 1)), es))
            +hs1 = {(%evs : {Hp.H(x, stH, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, _}, rest}}, chs}}) == True{} : Bool}; hs) :
              {Hp.H(x, stH, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(w, 1)), bits)}, rest}}, chs}}) == True{} : Bool}}
            +hn1 = {(%evs : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, _}, rest}))), 2n+N) == True{} : Bool}; hn) :
              {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(w, 1)), bits)}, rest}))), 2n+N) == True{} : Bool}}
            tw = wfw.wcon(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, bits, rest, ca, s, L, tc, ce, e,
              b8, b9, b10, b12, w, b14, tg, hs1, himg, hat, hwin, hn1, hhw, hst, hfx, hout, houtn, hzF, hf, {==}, {==}, hok, b11)
            tw2 = {(%Equal.sym(Bk.Term, ax, Hp.V.word(1n+U32.to_nat(U32.sub(w, 1)), bits), evs) :
              Lg.Tot.go(funcs, True{}, wfw.s_con(), S1, b, s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b,
                s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b,
                  s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, _}, rest}), s3), Lg.No), Lg.No), Lg.No);
              tw) : Lg.Tot.go(funcs, True{}, wfw.s_con(), S1, b, K4, Lg.No)}
            wfw.if_f(funcs, CI, wfw.s_nil(), wfw.s_con(), S1, b, K4, bb, he, hf, tw2))))
      Wk.wk.set_wr(funcs, True{}, 13n, Mc.M.f(2n, Mc.M.g(6n)), Cr.Cir.Stmt.seq{Cr.Cir.Stmt.if{CI, wfw.s_nil(), wfw.s_con()}, Cr.Cir.Stmt.nop{}},
        s, R0, b, K4, w, ef13, {==},
        WP.wp.tot_then_nop(funcs, True{}, Cr.Cir.Stmt.if{CI, wfw.s_nil(), wfw.s_con()}, S1, b, K4, tif))
