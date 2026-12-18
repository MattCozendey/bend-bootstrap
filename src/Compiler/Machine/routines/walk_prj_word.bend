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
import ./walk_bind.bend as Wbd
import ./walk_prj_nat.bend as Wfn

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

# the statements of the Prj after the WCon hit, level by level
def wfw.cb3() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(15n, Mc.M.f(2n, Mc.M.g(14n))),
    Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(15n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(15n)), Mc.M.c(Mc.N.unit()))),
      wfw.s_bind())])

def wfw.cb2() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(14n, Mc.M.f(2n, Mc.M.g(14n))),
    Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.lam())), Mc.M.ne(Mc.M.q(Mc.M.g(14n)), Mc.M.c(0))), wfw.cb3())])

def wfw.cb1() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(14n, Mc.M.f(2n, Mc.M.g(11n))),
    Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.prj())), wfw.cb2())])

def wfw.cprj_eq() -> {wfw.s_cprj() == Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(12n))),
    Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.lam())), Mc.M.ne(Mc.M.q(Mc.M.g(11n)), Mc.M.c(0))), wfw.cb1())]) : Cr.Cir.Stmt}:
  {==}

# the end of the fast step at a Prj: the general path, then the loop
def wfw.KP(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool,
  +ax: Bk.Term, +rest: List<&2, A.Ag>) -> Cr.Cir.State -> Type:
  s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No), Lg.No)

# R.Regs.with is Wk.wk.with_regs
def wfw.rw_eq(st: Cr.Cir.State, +regs: List<&2, U32>) -> {R.Regs.with(st, regs) == Wk.wk.with_regs(st, regs) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the rest word of a WCon step, in register 11: the static wnil, a byte of the cache, or a new word cell
def wfw.kid3(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +N: Nat, +Y: Cr.Cir.State,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +c11: U32, +za: U32, +w1: U32, +v: U32, +c15: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(Y, cregs), L, rs, fs, chs) == True{} : Bool},
  +hok: {Hp.V.word.ok(w1, U32.shrn(v, 1n)) == True{} : Bool},
  +hB: {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool},
  +rest: Cr.Cir.Stmt, -K: Cr.Cir.State -> Type,
  cont: @+Y2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+zb: U32 ->
    @+hs2: {Hp.H(x, Wk.wk.with_regs(Y2, cregs), L2, Con{Hp.Rt{zb, 0n, Hp.V.word(U32.to_nat(w1), U32.shrn(v, 1n))}, rs}, fs, chs) == True{} : Bool} ->
    @+hl2: {Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(Y), Lg.St.cells(Y2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(Y), Lg.St.cells(Y2)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(Y), Lg.St.next(Y2)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(Y2), R.Stat(Y)) == True{} : Bool} ->
    @+hhw: {R.Hw(Y, Y2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hfx: {Lg.St.fixed(Y2) == Lg.St.fixed(Y) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(Y2) == Lg.St.out(Y) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(Y2) == Lg.St.outn(Y) : U32} ->
    Lg.Tot.go(R.Funcs(extra), True{}, rest, Wk.wk.with_regs(Y2, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, zb, za, w1, v, c15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), K, Lg.No)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.wnil())), Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(8)), Mc.M.set(11n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1)))), Mc.M.make(11n, Mc.M.c(Mc.M.h.word()), Mc.M.g(13n), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1))))), rest},
    Wk.wk.with_regs(Y, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c11, za, w1, v, c15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), K, Lg.No):
  match Y:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +Yl = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +YR = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c11, za, w1, v, c15, 0] : List<&2, U32>}
      +Ys = {Cr.Cir.State{YR, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +sh = U32.shrn(v, 1n)
      -Qr = {s2 => Lg.Tot.go(funcs, True{}, rest, s2, B, K, Lg.No) : Cr.Cir.State -> Type}
      +IF8 = Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(8)), Mc.M.set(11n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1)))),
        Mc.M.make(11n, Mc.M.c(Mc.M.h.word()), Mc.M.g(13n), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1))))
      +IFK = Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.wnil())), IF8)
      +h13 = Wk.wk.wr_g(True{}, Yl, YR, 13n)
      +h14 = Wk.wk.wr_g(True{}, Yl, YR, 14n)
      +esh = {Wk.wk.eval_op(True{}, Cr.Cir.Op.shr_u{}, Mc.M.g(14n), Mc.M.c(1), Ys, v, 1, h14, {==}) :
        {Cr.Cir.eval.in(True{}, Mc.M.shr(Mc.M.g(14n), Mc.M.c(1)), Ys) == Some{sh} : Maybe<&2, U32>}}
      +hl1 = Wk.wk.fromT(Nat.is_le(List.length(&2, U32, L), 1n+List.length(&2, U32, L)), N.le_succ(List.length(&2, U32, L), List.length(&2, U32, L), N.le_refl(List.length(&2, U32, L))))
      +hfixd = Wk.wk.imgok_fixed(x, cy, Wk.wk.h_img(x, sw, L, rs, fs, chs, hs))
      +econd0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(13n), Mc.M.c(0), Ys, w1, 0, h13, {==})
      -CT = {@+Y2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+zb: U32 ->
    @+hs2: {Hp.H(x, Wk.wk.with_regs(Y2, cregs), L2, Con{Hp.Rt{zb, 0n, Hp.V.word(U32.to_nat(w1), U32.shrn(v, 1n))}, rs}, fs, chs) == True{} : Bool} ->
    @+hl2: {Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(Y), Lg.St.cells(Y2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(Y), Lg.St.cells(Y2)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(Y), Lg.St.next(Y2)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(Y2), R.Stat(Y)) == True{} : Bool} ->
    @+hhw: {R.Hw(Y, Y2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hfx: {Lg.St.fixed(Y2) == Lg.St.fixed(Y) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(Y2) == Lg.St.out(Y) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(Y2) == Lg.St.outn(Y) : U32} ->
    Lg.Tot.go(R.Funcs(extra), True{}, rest, Wk.wk.with_regs(Y2, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, zb, za, w1, v, c15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), K, Lg.No) : Type}
      tIFK = K.bool.case(U32.is_eq(w1, 0), CT -> Lg.Tot.go(funcs, True{}, IFK, Ys, B, Qr, Lg.No),
        +ha => kc => (
          +hnz0 = {(%Equal.sym(Bool, U32.is_eq(w1, 0), True{}, ha) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) :
            {U32.is_zero(Bool.to_u32(U32.is_eq(w1, 0))) == False{} : Bool}}
          +hZ = Wk.wk.img_at_root_nv(x, sw, L, rs, fs, chs, Mc.I.wnil(), Hp.V.word(0n, 0), hs,
            Wk.wk.fix_at_wnil(U32.to_nat(Hp.Cx.im(x)), x, cy, hfixd), {==})
          +ezp = Equal.sym(Nat, U32.to_nat(w1), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), w1, 0, Wk.wk.u32_eq_ok(w1, 0, ha)))
          +hs2 = {(%ezp : {Hp.H(x, sw, L, Con{Hp.Rt{Mc.I.wnil(), 0n, Hp.V.word(_, sh)}, rs}, fs, chs) == True{} : Bool}; hZ) :
            {Hp.H(x, sw, L, Con{Hp.Rt{Mc.I.wnil(), 0n, Hp.V.word(U32.to_nat(w1), sh)}, rs}, fs, chs) == True{} : Bool}}
          q = kc(Yl, L, Mc.I.wnil(), hs2, hl1, Hp.agree.refl(L, cy), RP.pr.imgok_agree_refl(x, cy), Wk.wk.u32_le_refl(ny),
            Wk.wk.nat_le_refl(R.Stat(Yl)), Wk.wk.hw_same_next(Yl, Yl, Hp.Cx.fi(x), 1n+List.length(&2, U32, L), {==}), {==}, {==}, {==})
          Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.wnil())), IF8, Ys, B, Qr, Lg.No,
            Bool.to_u32(U32.is_eq(w1, 0)), econd0, hnz0,
            Wk.wk.tot_set(funcs, True{}, 11n, Mc.M.c(Mc.I.wnil()), Ys, B, Qr, Lg.No, Mc.I.wnil(), {==}, {==}, q))),
        +hna => kc => (
          +hz0 = {(%Equal.sym(Bool, U32.is_eq(w1, 0), False{}, hna) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
            {U32.is_zero(Bool.to_u32(U32.is_eq(w1, 0))) == True{} : Bool}}
          +econd8 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(13n), Mc.M.c(8), Ys, w1, 8, h13, {==})
          t8 = K.bool.case(U32.is_eq(w1, 8), CT -> Lg.Tot.go(funcs, True{}, IF8, Ys, B, Qr, Lg.No),
            +hb8 => kc2 => (
              +hnz8 = {(%Equal.sym(Bool, U32.is_eq(w1, 8), True{}, hb8) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) :
                {U32.is_zero(Bool.to_u32(U32.is_eq(w1, 8))) == False{} : Bool}}
              +e8 = Wk.wk.u32_eq_ok(w1, 8, hb8)
              +hok8 = {(%e8 : {Hp.V.word.ok(_, sh) == True{} : Bool}; hok) : {Hp.V.word.ok(8, sh) == True{} : Bool}}
              +hC = Wk.wk.img_cache_root(x, sw, L, rs, fs, chs, sh, hs, Wk.wk.word_ok_8_lt(sh, hok8))
              +en8 = Equal.sym(Nat, U32.to_nat(w1), 8n, Equal.cong(U32, Nat, z => U32.to_nat(z), w1, 8, e8))
              +hs2 = {(%en8 : {Hp.H(x, sw, L, Con{Hp.Rt{U32.add(Mc.I.cache(), sh), 0n, Hp.V.word(_, sh)}, rs}, fs, chs) == True{} : Bool}; hC) :
                {Hp.H(x, sw, L, Con{Hp.Rt{U32.add(Mc.I.cache(), sh), 0n, Hp.V.word(U32.to_nat(w1), sh)}, rs}, fs, chs) == True{} : Bool}}
              +eadd = Wk.wk.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1)), Ys, Mc.I.cache(), sh, {==}, esh)
              q = kc2(Yl, L, U32.add(Mc.I.cache(), sh), hs2, hl1, Hp.agree.refl(L, cy), RP.pr.imgok_agree_refl(x, cy), Wk.wk.u32_le_refl(ny),
                Wk.wk.nat_le_refl(R.Stat(Yl)), Wk.wk.hw_same_next(Yl, Yl, Hp.Cx.fi(x), 1n+List.length(&2, U32, L), {==}), {==}, {==}, {==})
              Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(13n), Mc.M.c(8)), Mc.M.set(11n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1)))),
                Mc.M.make(11n, Mc.M.c(Mc.M.h.word()), Mc.M.g(13n), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1))), Ys, B, Qr, Lg.No,
                Bool.to_u32(U32.is_eq(w1, 8)), econd8, hnz8,
                Wk.wk.tot_set(funcs, True{}, 11n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1))), Ys, B, Qr, Lg.No,
                  U32.add(Mc.I.cache(), sh), eadd, {==}, q))),
            +hn8 => kc2 => (
              +hz8 = {(%Equal.sym(Bool, U32.is_eq(w1, 8), False{}, hn8) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
                {U32.is_zero(Bool.to_u32(U32.is_eq(w1, 8))) == True{} : Bool}}
              +hfix = Wk.wk.h_fix(x, sw, L, rs, fs, chs, hs)
              +hnr = Wk.wk.fix_nregs(x, sw, hfix)
              +hdx = Equal.trans(Bool, Nat.is_lt(Mc.R.dx(), List.length(&2, U32, cregs)), Nat.is_lt(Mc.R.dx(), Mc.Mach.regs()), True{},
                Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dx(), z), List.length(&2, U32, cregs), Mc.Mach.regs(), hnr), {==})
              +hble = Up.up.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), N, hB)
              +cell = {Cr.Cir.Cell{Mc.M.h.word(), 1, w1, sh} : Cr.Cir.Cell}
              +al = R.Alloc.cell(Ys)
              tmk = Up.up.tot_make_word_in(funcs, x, Ys, cregs, L, rs, fs, chs, 11n, Mc.M.g(13n), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1)), w1, sh,
                hs, {==}, hdx, h13, esh, hok, B, hble, Qr,
                st2 => hs2r => hag => himg => hstat => hhw => hfx => hout => houtn => hnr2 => est => (
                  +hs2 = {(%wfw.rw_eq(st2, cregs) : {Hp.H(x, _, Con{al, L}, Con{Hp.Rt{al, 0n, Hp.V.word(U32.to_nat(w1), sh)}, rs}, fs, chs) == True{} : Bool}; hs2r) :
                    {Hp.H(x, Wk.wk.with_regs(st2, cregs), Con{al, L}, Con{Hp.Rt{al, 0n, Hp.V.word(U32.to_nat(w1), sh)}, rs}, fs, chs) == True{} : Bool}}
                  +hnxa = Wk.wk.make_st_next_le(x, Ys, cregs, 11n, cell, hfix)
                  +hnx = {(%Equal.sym(Cr.Cir.State, st2, R.Make.st(Ys, 11n, cell), est) : {U32.is_le(ny, Lg.St.next(_)) == True{} : Bool}; hnxa) :
                    {U32.is_le(ny, Lg.St.next(st2)) == True{} : Bool}}
                  +RS2 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, al, za, w1, v, c15, 0] : List<&2, U32>}
                  +er0 = WP.wp.regs_make(Ys, 11n, cell)
                  +er1 = {(%Equal.sym(Cr.Cir.State, st2, R.Make.st(Ys, 11n, cell), est) : {Lg.St.regs(_) == RS2 : List<&2, U32>}; er0) :
                    {Lg.St.regs(st2) == RS2 : List<&2, U32>}}
                  q = kc2(st2, Con{al, L}, al, hs2, Wk.wk.nat_le_refl(1n+List.length(&2, U32, L)), hag, himg, hnx, hstat, hhw, hfx, hout, houtn)
                  WP.wp.tot_coerce(funcs, True{}, rest, st2, Wk.wk.with_regs(st2, RS2), B, K, Lg.No,
                    Equal.sym(Cr.Cir.State, Wk.wk.with_regs(st2, RS2), st2, WP.wp.state_of_regs(st2, RS2, er1)), q)))
              Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(13n), Mc.M.c(8)), Mc.M.set(11n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1)))),
                Mc.M.make(11n, Mc.M.c(Mc.M.h.word()), Mc.M.g(13n), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1))), Ys, B, Qr, Lg.No,
                Bool.to_u32(U32.is_eq(w1, 8)), econd8, hz8, tmk)))(kc)
          Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.wnil())), IF8, Ys, B, Qr, Lg.No,
            Bool.to_u32(U32.is_eq(w1, 0)), econd0, hz0, t8)))(cont)
      Lg.tot.seq.go(funcs, True{}, IFK, rest, Ys, B, K, Lg.No, tIFK)

# 1 + |L| <= N, from the measure at a Prj of λ, Prj, λ, Mat
def wfw.cb_hB(+L: List<&2, U32>, +N: Nat, +h: Bk.Term, +P: Nat, +p1: Bk.Quan, +p2: Bk.Quan, +k0: List<&2, Word(8n)>, +body: Bk.Term, +mm: Bk.Term,
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), P)), 2n+N) == True{} : Bool},
  +hleh: N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), Pg.Term.size(Bk.Term.Prj{h}))) ->
  {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool}:
  +a = List.length(&2, U32, L)
  +S = Pg.Term.size(Bk.Term.Prj{h})
  +M2 = Nat.mul(2n, S)
  +hle2 = N.le_trans(2n, Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), S,
    {N.le_zero(3n+Nat.add(Pg.Term.size(body), Pg.Term.size(mm))) : N.Le(2n, Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}))}, hleh)
  +h2m = {Wk.wk.nat_mul_le_r(2n, 2n, S, hle2) : N.Le(4n, M2)}
  +hA1 = Wk.wk.nat_add_le_r(a, 4n, M2, h2m)
  +hA2 = Wk.wk.nat_add_le_r(a, M2, Nat.add(M2, P), N.le_add_r(M2, P))
  +hA = N.le_trans(Nat.add(a, 4n), Nat.add(a, Nat.add(M2, P)), 2n+N,
    N.le_trans(Nat.add(a, 4n), Nat.add(a, M2), Nat.add(a, Nat.add(M2, P)), hA1, hA2),
    N.toLe(Nat.add(a, Nat.add(M2, P)), 2n+N, hn))
  +hB = N.le_rw_l(Nat.add(a, 4n), 4n+a, 2n+N, Wk.wk.nat_add_comm(a, 4n), hA)
  +hC = {N.weaken(1n+a, N, hB) : N.Le(1n+a, N)}
  Wk.wk.fromT(Nat.is_le(1n+a, N), hC)

# a word is data
def wfw.word_data(+n: Nat, +v: U32) -> {El.Term.is_data(Hp.V.word(n, v)) == True{} : Bool}:
  Up.up.word_is_data(n, v)

# image cells keep fields 2 and 3 where the image agrees (copied from cd.tbl_at, cd.agree_f3)
def wfw.tbl_f3(+n: Nat, +start: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree.tbl(n, start, m, m2) == True{} : Bool},
  +hle: N.Le(U32.to_nat(start), U32.to_nat(c)),
  +hlt: N.Le(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), n))) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  match n:
    case 0n:
      +h1 = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c), hlt,
        N.le_rw_l(U32.to_nat(start), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c),
          Equal.sym(Nat, Nat.add(U32.to_nat(start), 0n), U32.to_nat(start), N.add_zero(U32.to_nat(start))), hle))
      Empty.absurd({Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}, N.not_succ_le(U32.to_nat(c), h1))
    case 1n+j:
      +A1 = U32.is_eq(Hp.Fd(1n, m2, start), Hp.Fd(1n, m, start)) && U32.is_eq(Hp.Fd(2n, m2, start), Hp.Fd(2n, m, start))
      +A3 = U32.is_eq(Hp.Fd(3n, m2, start), Hp.Fd(3n, m, start))
      +hs = K.bool.and_r(A1, A3, K.bool.and_l(A1 && A3, I.ImgOK.agree.tbl(j, U32.inc(start), m, m2), ha))
      +hr = K.bool.and_r(A1 && A3, I.ImgOK.agree.tbl(j, U32.inc(start), m, m2), ha)
      K.bool.case(U32.is_eq(start, c), {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32},
        heq => (
          %Wk.wk.u32_eq_ok(start, c, heq) : {Hp.Fd(3n, m2, _) == Hp.Fd(3n, m, _) : U32}
          Wk.wk.u32_eq_ok(Hp.Fd(3n, m2, start), Hp.Fd(3n, m, start), hs)),
        hne => (
          +hne_n = K.bool.case(Nat.is_eq(U32.to_nat(start), U32.to_nat(c)), {Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool},
            ht => (
              +eu = Wk.wk.u32_eq_of_nat_eq(start, c, K.nat.is_eq_ok(U32.to_nat(start), U32.to_nat(c), ht))
              K.bool.tf2({Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool}, U32.is_eq(start, c),
                (%eu : {U32.is_eq(start, _) == True{} : Bool}; Wk.wk.u32_eq_refl(start)), hne)),
            hf => hf)
          +hst_lt = Wk.wk.nat_le_succ_of_lt(U32.to_nat(start), U32.to_nat(c),
            Wk.wk.nat_lt_of_le_ne(U32.to_nat(start), U32.to_nat(c), Wk.wk.fromT(Nat.is_le(U32.to_nat(start), U32.to_nat(c)), hle), hne_n))
          +einc = Wk.wk.u32_inc_nat_lt(start, c, hst_lt)
          +hle2 = N.le_rw_l(1n+U32.to_nat(start), U32.to_nat(U32.inc(start)), U32.to_nat(c),
            Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc), hst_lt)
          +hlt2 = N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 1n+j), Nat.add(U32.to_nat(U32.inc(start)), j),
            Equal.trans(Nat, Nat.add(U32.to_nat(start), 1n+j), 1n+Nat.add(U32.to_nat(start), j), Nat.add(U32.to_nat(U32.inc(start)), j),
              N.add_succ_r(U32.to_nat(start), j),
              Equal.cong(Nat, Nat, z => Nat.add(z, j), 1n+U32.to_nat(start), U32.to_nat(U32.inc(start)),
                Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc))), hlt)
          wfw.tbl_f3(j, U32.inc(start), m, m2, c, hr, hle2, hlt2)))


def wfw.agree_f3(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  +h307_n = Z.le.of(307, Hp.Cx.im(x), h307)
  +P1 = I.ImgOK.agree.go(282n, 1, m, m2)
  +P2 = I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2)
  +P3 = I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2)
  +hbody = Wk.wk.or_elim(U32.is_lt(Hp.Cx.im(x), 307), P1 && P2 && P3, {P1 && P2 && P3 == True{} : Bool}, I.ImgOK.agree.unf(x, m, m2, ha),
    hlt => Empty.absurd({P1 && P2 && P3 == True{} : Bool},
      N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), 307n, U32.to_nat(Hp.Cx.im(x)),
        Z.lt.of(Hp.Cx.im(x), 307, hlt), h307_n))),
    hr => hr)
  +hg1 = K.bool.and_l(P1, P2, K.bool.and_l(P1 && P2, P3, hbody))
  +hg2 = K.bool.and_r(P1, P2, K.bool.and_l(P1 && P2, P3, hbody))
  +hg3 = K.bool.and_r(P1 && P2, P3, hbody)
  K.bool.case(U32.is_le(c, 282), {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32},
    +hlo => HpV.agree.same.f3(m, m2, c,
      Wk.wk.imgok_agree_go_at(282n, 1, m, m2, c, hg1, Z.nz.of(c, hnz), Z.le.of(c, 282, hlo))),
    +hnlo => K.bool.case(U32.is_le(c, 307), {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32},
      +htb => wfw.tbl_f3(25n, Mc.I.table(), m, m2, c, hg2, HpC.cnt.u32.not_le_gt(c, 282, hnlo), Z.le.of(c, 307, htb)),
      +hhi =>
        +h1 = HpC.cnt.u32.not_le_gt(c, 307, hhi)
        +h2 = Z.le.of(c, Hp.Cx.im(x), hle)
        +esum = Equal.trans(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
          1n+Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)),
          {==},
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), U32.to_nat(Hp.Cx.im(x)),
            Equal.trans(Nat, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
              Nat.add(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), 307n), U32.to_nat(Hp.Cx.im(x)),
              Z.add.comm(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), Z.sub.add(U32.to_nat(Hp.Cx.im(x)), 307n, h307_n))))
        +hlt = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(Hp.Cx.im(x)), Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
          Equal.sym(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)), esum), h2)
        HpV.agree.same.f3(m, m2, c, Wk.wk.imgok_agree_go_at(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2, c, hg3, h1, hlt))))


def wfw.tbl_f2(+n: Nat, +start: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree.tbl(n, start, m, m2) == True{} : Bool},
  +hle: N.Le(U32.to_nat(start), U32.to_nat(c)),
  +hlt: N.Le(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), n))) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  match n:
    case 0n:
      +h1 = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c), hlt,
        N.le_rw_l(U32.to_nat(start), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c),
          Equal.sym(Nat, Nat.add(U32.to_nat(start), 0n), U32.to_nat(start), N.add_zero(U32.to_nat(start))), hle))
      Empty.absurd({Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}, N.not_succ_le(U32.to_nat(c), h1))
    case 1n+j:
      +A1 = U32.is_eq(Hp.Fd(1n, m2, start), Hp.Fd(1n, m, start)) && U32.is_eq(Hp.Fd(2n, m2, start), Hp.Fd(2n, m, start))
      +A3 = U32.is_eq(Hp.Fd(3n, m2, start), Hp.Fd(3n, m, start))
      +B1 = U32.is_eq(Hp.Fd(1n, m2, start), Hp.Fd(1n, m, start))
      +B2 = U32.is_eq(Hp.Fd(2n, m2, start), Hp.Fd(2n, m, start))
      +hs = K.bool.and_r(B1, B2, K.bool.and_l(A1, A3, K.bool.and_l(A1 && A3, I.ImgOK.agree.tbl(j, U32.inc(start), m, m2), ha)))
      +hr = K.bool.and_r(A1 && A3, I.ImgOK.agree.tbl(j, U32.inc(start), m, m2), ha)
      K.bool.case(U32.is_eq(start, c), {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32},
        heq => (
          %Wk.wk.u32_eq_ok(start, c, heq) : {Hp.Fd(2n, m2, _) == Hp.Fd(2n, m, _) : U32}
          Wk.wk.u32_eq_ok(Hp.Fd(2n, m2, start), Hp.Fd(2n, m, start), hs)),
        hne => (
          +hne_n = K.bool.case(Nat.is_eq(U32.to_nat(start), U32.to_nat(c)), {Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool},
            ht => (
              +eu = Wk.wk.u32_eq_of_nat_eq(start, c, K.nat.is_eq_ok(U32.to_nat(start), U32.to_nat(c), ht))
              K.bool.tf2({Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool}, U32.is_eq(start, c),
                (%eu : {U32.is_eq(start, _) == True{} : Bool}; Wk.wk.u32_eq_refl(start)), hne)),
            hf => hf)
          +hst_lt = Wk.wk.nat_le_succ_of_lt(U32.to_nat(start), U32.to_nat(c),
            Wk.wk.nat_lt_of_le_ne(U32.to_nat(start), U32.to_nat(c), Wk.wk.fromT(Nat.is_le(U32.to_nat(start), U32.to_nat(c)), hle), hne_n))
          +einc = Wk.wk.u32_inc_nat_lt(start, c, hst_lt)
          +hle2 = N.le_rw_l(1n+U32.to_nat(start), U32.to_nat(U32.inc(start)), U32.to_nat(c),
            Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc), hst_lt)
          +hlt2 = N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 1n+j), Nat.add(U32.to_nat(U32.inc(start)), j),
            Equal.trans(Nat, Nat.add(U32.to_nat(start), 1n+j), 1n+Nat.add(U32.to_nat(start), j), Nat.add(U32.to_nat(U32.inc(start)), j),
              N.add_succ_r(U32.to_nat(start), j),
              Equal.cong(Nat, Nat, z => Nat.add(z, j), 1n+U32.to_nat(start), U32.to_nat(U32.inc(start)),
                Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc))), hlt)
          wfw.tbl_f2(j, U32.inc(start), m, m2, c, hr, hle2, hlt2)))


def wfw.agree_f2(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  +h307_n = Z.le.of(307, Hp.Cx.im(x), h307)
  +P1 = I.ImgOK.agree.go(282n, 1, m, m2)
  +P2 = I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2)
  +P3 = I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2)
  +hbody = Wk.wk.or_elim(U32.is_lt(Hp.Cx.im(x), 307), P1 && P2 && P3, {P1 && P2 && P3 == True{} : Bool}, I.ImgOK.agree.unf(x, m, m2, ha),
    hlt => Empty.absurd({P1 && P2 && P3 == True{} : Bool},
      N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), 307n, U32.to_nat(Hp.Cx.im(x)),
        Z.lt.of(Hp.Cx.im(x), 307, hlt), h307_n))),
    hr => hr)
  +hg1 = K.bool.and_l(P1, P2, K.bool.and_l(P1 && P2, P3, hbody))
  +hg2 = K.bool.and_r(P1, P2, K.bool.and_l(P1 && P2, P3, hbody))
  +hg3 = K.bool.and_r(P1 && P2, P3, hbody)
  K.bool.case(U32.is_le(c, 282), {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32},
    +hlo => HpV.agree.same.f2(m, m2, c,
      Wk.wk.imgok_agree_go_at(282n, 1, m, m2, c, hg1, Z.nz.of(c, hnz), Z.le.of(c, 282, hlo))),
    +hnlo => K.bool.case(U32.is_le(c, 307), {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32},
      +htb => wfw.tbl_f2(25n, Mc.I.table(), m, m2, c, hg2, HpC.cnt.u32.not_le_gt(c, 282, hnlo), Z.le.of(c, 307, htb)),
      +hhi =>
        +h1 = HpC.cnt.u32.not_le_gt(c, 307, hhi)
        +h2 = Z.le.of(c, Hp.Cx.im(x), hle)
        +esum = Equal.trans(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
          1n+Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)),
          {==},
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), U32.to_nat(Hp.Cx.im(x)),
            Equal.trans(Nat, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
              Nat.add(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), 307n), U32.to_nat(Hp.Cx.im(x)),
              Z.add.comm(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), Z.sub.add(U32.to_nat(Hp.Cx.im(x)), 307n, h307_n))))
        +hlt = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(Hp.Cx.im(x)), Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
          Equal.sym(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)), esum), h2)
        HpV.agree.same.f2(m, m2, c, Wk.wk.imgok_agree_go_at(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2, c, hg3, h1, hlt))))


# a λ of a live quantity binds data
def wfw.binds_d(p: Bk.Quan, q: Bk.Quan, +t: Bk.Term, +hq: {El.Quan.live(q) == True{} : Bool},
  +hp: {U32.is_ne(Mc.Img.quan(p), 0) == True{} : Bool}, +hd: {El.Term.is_data(t) == True{} : Bool}) ->
  {El.Quan.binds(p, q, t) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} _:
      K.bool.ff({El.Quan.binds(Bk.Quan.Q0{}, q, t) == True{} : Bool}, hp)
    case _ Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.binds(p, Bk.Quan.Q0{}, t) == True{} : Bool}, hq)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      hd
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      hd

# the AM steps of a Prj of λ, Prj, λ, Mat () on the pair of a bit and a word
def wfw.am5(+ds: List<&2, Bk.Def>, +p1: Bk.Quan, +p2: Bk.Quan, +k0: List<&2, Word(8n)>, +body: Bk.Term, +mm: Bk.Term,
  +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +b: Bool, +W: Bk.Term, +rest: List<&2, A.Ag>,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hp1: {U32.is_ne(Mc.Img.quan(p1), 0) == True{} : Bool},
  +hp2: {U32.is_ne(Mc.Img.quan(p2), 0) == True{} : Bool},
  +hk0: {Sd.Name.is_eq(Pg.Program.name.unit(), k0) == True{} : Bool},
  +hdW: {El.Term.is_data(W) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(b), W])}, rest}) ==
    A.AM.walk(ds, body, Con{A.Ag{q, k, W}, Con{A.Ag{q, k, Pg.Program.bit(b)}, e}}, rest) : A.AW}:
  +s1 = {wfw.am_prj(ds, Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}, e, q, k, Bk.Quan.Q1{}, Pg.Program.bit(b), Bk.Term.Tup{Bk.Quan.Q1{}, W, Bk.Term.Lab{Pg.Program.name.unit()}}, rest, hl) : {A.AM.walk(ds, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(b), W])}, rest}) == A.AM.walk(ds, Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}, e, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, W, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW}}
  +s2 = wfw.am_lam(ds, p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}, e, q, (k && True{}), Pg.Program.bit(b), Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, W, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}, wfw.binds_d(p1, q, Pg.Program.bit(b), hl, hp1, Wk.wk.bit_is_data(b)))
  +s3 = {wfw.am_prj(ds, Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}, q, k, Bk.Quan.Q1{}, W, Bk.Term.Lab{Pg.Program.name.unit()}, rest, hl) : {A.AM.walk(ds, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, W, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}) == A.AM.walk(ds, Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}, Con{A.Ag{q, (k && True{}), W}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}) : A.AW}}
  +s4 = wfw.am_lam(ds, p2, Bk.Term.Mat{k0, body, mm}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}, q, (k && True{}), W, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}, wfw.binds_d(p2, q, W, hl, hp2, hdW))
  +s5 = wfw.am_hit(ds, k0, body, mm, Con{A.Ag{q, (k && True{}), W}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}}, q, k, Pg.Program.name.unit(), rest, hl, hk0)
  +s6 = Equal.cong(Bool, A.AW, z => A.AM.walk(ds, body, Con{A.Ag{q, z, W}, Con{A.Ag{q, z, Pg.Program.bit(b)}, e}}, rest), (k && True{}), k, wfw.and_t(k))
  Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(b), W])}, rest}), A.AM.walk(ds, Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}, e, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, W, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, body, Con{A.Ag{q, k, W}, Con{A.Ag{q, k, Pg.Program.bit(b)}, e}}, rest), s1,
    Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}, e, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, W, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, W, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}), A.AM.walk(ds, body, Con{A.Ag{q, k, W}, Con{A.Ag{q, k, Pg.Program.bit(b)}, e}}, rest), s2,
      Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, W, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}), A.AM.walk(ds, Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}, Con{A.Ag{q, (k && True{}), W}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), A.AM.walk(ds, body, Con{A.Ag{q, k, W}, Con{A.Ag{q, k, Pg.Program.bit(b)}, e}}, rest), s3,
        Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}, Con{A.Ag{q, (k && True{}), W}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), A.AM.walk(ds, Bk.Term.Mat{k0, body, mm}, Con{A.Ag{q, (k && True{}), W}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}), A.AM.walk(ds, body, Con{A.Ag{q, k, W}, Con{A.Ag{q, k, Pg.Program.bit(b)}, e}}, rest), s4,
          Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Mat{k0, body, mm}, Con{A.Ag{q, (k && True{}), W}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}), A.AM.walk(ds, body, Con{A.Ag{q, (k && True{}), W}, Con{A.Ag{q, (k && True{}), Pg.Program.bit(b)}, e}}, rest), A.AM.walk(ds, body, Con{A.Ag{q, k, W}, Con{A.Ag{q, k, Pg.Program.bit(b)}, e}}, rest), s5, s6)))))

# the size of the Mat's body under the chain
def wfw.cb_hle(+h: Bk.Term, +p1: Bk.Quan, +p2: Bk.Quan, +k0: List<&2, Word(8n)>, +body: Bk.Term, +mm: Bk.Term,
  +hleh: N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), Pg.Term.size(Bk.Term.Prj{h}))) -> N.Le(Pg.Term.size(Bk.Term.Prj{body}), Pg.Term.size(Bk.Term.Prj{h})):
  +sb = Pg.Term.size(body)
  +h5 = {N.le_add_r(sb, Pg.Term.size(mm)) : N.Le(5n+sb, Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}))}
  +h1 = N.le_succ(1n+sb, 3n+sb, N.le_succ(1n+sb, 2n+sb, N.le_succ(1n+sb, 1n+sb, N.le_refl(1n+sb))))
  +h2 = N.le_trans(1n+sb, 4n+sb, 5n+sb, h1, N.le_succ(4n+sb, 4n+sb, N.le_refl(4n+sb)))
  N.le_trans(1n+sb, 5n+sb, Pg.Term.size(Bk.Term.Prj{h}), h2, N.le_trans(5n+sb, Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), Pg.Term.size(Bk.Term.Prj{h}), h5, hleh))

# the room for the second make of the bind
def wfw.cb_hB2(+L: List<&2, U32>, +L2: List<&2, U32>, +N: Nat, +h: Bk.Term, +P: Nat, +p1: Bk.Quan, +p2: Bk.Quan,
  +k0: List<&2, Word(8n)>, +body: Bk.Term, +mm: Bk.Term,
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), P)), 2n+N) == True{} : Bool},
  +hleh: N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), Pg.Term.size(Bk.Term.Prj{h})),
  +hl2: {Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) == True{} : Bool}) ->
  {Nat.is_le(1n+List.length(&2, U32, L2), N) == True{} : Bool}:
  +a = List.length(&2, U32, L)
  +c = List.length(&2, U32, L2)
  +S = Pg.Term.size(Bk.Term.Prj{h})
  +M2 = Nat.mul(2n, S)
  +hle2 = N.le_trans(2n, Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), S, {N.le_zero(3n+Nat.add(Pg.Term.size(body), Pg.Term.size(mm))) : N.Le(2n, Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}))}, hleh)
  +h2m = {Wk.wk.nat_mul_le_r(2n, 2n, S, hle2) : N.Le(4n, M2)}
  +hA1 = Wk.wk.nat_add_le_r(a, 4n, M2, h2m)
  +hA2 = Wk.wk.nat_add_le_r(a, M2, Nat.add(M2, P), N.le_add_r(M2, P))
  +hA = N.le_trans(Nat.add(a, 4n), Nat.add(a, Nat.add(M2, P)), 2n+N,
    N.le_trans(Nat.add(a, 4n), Nat.add(a, M2), Nat.add(a, Nat.add(M2, P)), hA1, hA2),
    N.toLe(Nat.add(a, Nat.add(M2, P)), 2n+N, hn))
  +hB = {N.le_rw_l(Nat.add(a, 4n), 4n+a, 2n+N, Wk.wk.nat_add_comm(a, 4n), hA) : N.Le(2n+a, N)}
  +hc = {N.toLe(c, 1n+a, hl2) : N.Le(1n+c, 2n+a)}
  Wk.wk.fromT(Nat.is_le(1n+c, N), N.le_trans(1n+c, 2n+a, N, hc, hB))

# the measure for the walk of the Mat's body
def wfw.cb_hn4(+L: List<&2, U32>, +L2: List<&2, U32>, +N: Nat, +h: Bk.Term, +P: Nat, +Pr: Nat, +p1: Bk.Quan, +p2: Bk.Quan,
  +k0: List<&2, Word(8n)>, +body: Bk.Term, +mm: Bk.Term,
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), P)), 2n+N) == True{} : Bool},
  +hleh: N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), Pg.Term.size(Bk.Term.Prj{h})),
  +hl2: {Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) == True{} : Bool},
  +hPr: {Nat.is_le(Pr, 2n) == True{} : Bool},
  +l4: Nat, +hl4: {Nat.is_le(l4, 1n+List.length(&2, U32, L2)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(body)), Pr)), 2n+N) == True{} : Bool}:
  +a = List.length(&2, U32, L)
  +c = List.length(&2, U32, L2)
  +S = Pg.Term.size(Bk.Term.Prj{h})
  +sb = Pg.Term.size(body)
  +M2 = Nat.mul(2n, S)
  +m = Nat.mul(2n, sb)
  +X = Nat.add(l4, Nat.add(m, Pr))
  +h5 = {N.le_add_r(sb, Pg.Term.size(mm)) : N.Le(5n+sb, Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}))}
  +hs = N.le_trans(5n+sb, Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), S, h5, hleh)
  +hm10 = {Wk.wk.nat_mul_le_r(2n, 5n+sb, S, hs) : N.Le(Nat.mul(2n, 5n+sb), M2)}
  +e10 = {Wk.wk.nat_mul2_add(5n, sb) : {Nat.mul(2n, 5n+sb) == 10n+m : Nat}}
  +hM = N.le_rw_l(Nat.mul(2n, 5n+sb), 10n+m, M2, e10, hm10)
  +h4 = N.le_trans(4n+m, 10n+m, M2, {N.le_add_l(6n, 4n+m) : N.Le(4n+m, 10n+m)}, hM)
  +h4P = N.le_trans(4n+m, M2, Nat.add(M2, P), h4, N.le_add_r(M2, P))
  +hl = N.le_trans(l4, 1n+c, 2n+a, N.toLe(l4, 1n+c, hl4), {N.toLe(c, 1n+a, hl2) : N.Le(1n+c, 2n+a)})
  +hr = N.le_rw_r(Nat.add(m, Pr), Nat.add(m, 2n), 2n+m, Wk.wk.nat_add_2(m), Wk.wk.nat_add_le_r(m, Pr, 2n, N.toLe(Pr, 2n, hPr)))
  +hX1 = N.add_mono(l4, 2n+a, Nat.add(m, Pr), 2n+m, hl, hr)
  +hX2 = N.le_rw_r(X, Nat.add(2n+a, 2n+m), Nat.add(a, 4n+m), N.add_two(a, 2n+m), hX1)
  +hX3 = N.le_trans(X, Nat.add(a, 4n+m), Nat.add(a, Nat.add(M2, P)), hX2, Wk.wk.nat_add_le_r(a, 4n+m, Nat.add(M2, P), h4P))
  Wk.wk.fromT(Nat.is_le(X, 2n+N), N.le_trans(X, Nat.add(a, Nat.add(M2, P)), 2n+N, hX3, N.toLe(Nat.add(a, Nat.add(M2, P)), 2n+N, hn)))

# an image cell (nonzero, at most im) is a cell of any Fix state, whatever its registers
def wfw.img_cell(+x: Hp.Cx, +Y: Cr.Cir.State, +cregs: List<&2, U32>, +RS: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, Wk.wk.with_regs(Y, cregs)) == True{} : Bool},
  +h1: {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}) ->
  {Lg.St.is_cell(Wk.wk.with_regs(Y, RS), c) == True{} : Bool}:
  +S1 = Wk.wk.with_regs(Y, cregs)
  +h2 = {(%Wk.wk.fix_im_eq(x, S1, hf) : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; h1) :
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(S1)) == True{} : Bool}}
  +h3 = K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(S1)),
    U32.is_le(Lg.St.first(S1), c) && U32.is_lt(c, Lg.St.next(S1)), h2)
  +h4 = {(%Wk.wk.with_regs_is_cell(Y, c, cregs) : {_ == True{} : Bool}; h3) : {Lg.St.is_cell(Y, c) == True{} : Bool}}
  {(%Equal.sym(Bool, Lg.St.is_cell(Wk.wk.with_regs(Y, RS), c), Lg.St.is_cell(Y, c), Wk.wk.with_regs_is_cell(Y, c, RS)) : {_ == True{} : Bool}; h4) :
    {Lg.St.is_cell(Wk.wk.with_regs(Y, RS), c) == True{} : Bool}}

# the read of the Mat's body (f2 of f3 of register 15) after stores that keep the image
def wfw.cb_hx(+x: Hp.Cx, +m: Cr.Cir.Cells, +Y: Cr.Cir.State, +cregs: List<&2, U32>, +RS: List<&2, U32>, +c15: U32,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(15n), Wk.wk.with_regs(Y, RS)) == Some{c15} : Maybe<&2, U32>},
  +hfY: {Hp.Fix(x, Wk.wk.with_regs(Y, cregs)) == True{} : Bool},
  +ha: {I.ImgOK.agree(x, m, Lg.St.cells(Y)) == True{} : Bool},
  +himg15: {Hp.V.img(x, m, c15) == True{} : Bool},
  +himgp: {Hp.V.img(x, m, Hp.Fd(3n, m, c15)) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(15n))), Wk.wk.with_regs(Y, RS)) == Some{Hp.Fd(2n, m, Hp.Fd(3n, m, c15))} : Maybe<&2, U32>}:
  +S2 = Wk.wk.with_regs(Y, RS)
  +aux = Hp.Fd(3n, m, c15)
  +NL15 = Bool.not(U32.is_zero(c15)) && U32.is_le(c15, Hp.Cx.im(x))
  +NLa = Bool.not(U32.is_zero(aux)) && U32.is_le(aux, Hp.Cx.im(x))
  +h15 = K.bool.and_l(NL15, Hp.Fl(m, c15, Mc.F.static()), himg15)
  +ha1 = K.bool.and_l(NLa, Hp.Fl(m, aux, Mc.F.static()), himgp)
  +nz15 = K.bool.not_t(U32.is_zero(c15), K.bool.and_l(Bool.not(U32.is_zero(c15)), U32.is_le(c15, Hp.Cx.im(x)), h15))
  +le15 = K.bool.and_r(Bool.not(U32.is_zero(c15)), U32.is_le(c15, Hp.Cx.im(x)), h15)
  +nza = K.bool.not_t(U32.is_zero(aux), K.bool.and_l(Bool.not(U32.is_zero(aux)), U32.is_le(aux, Hp.Cx.im(x)), ha1))
  +lea = K.bool.and_r(Bool.not(U32.is_zero(aux)), U32.is_le(aux, Hp.Cx.im(x)), ha1)
  +ec = Wk.wk.with_regs_cells(Y, RS)
  +p3 = Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(S2), c15), Hp.Fd(3n, Lg.St.cells(Y), c15), aux,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, c15), Lg.St.cells(S2), Lg.St.cells(Y), ec),
    wfw.agree_f3(x, m, Lg.St.cells(Y), c15, ha, h307, nz15, le15))
  +e1 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(15n), S2, c15, hg, wfw.img_cell(x, Y, cregs, RS, c15, hfY, h15))
  +e1b = {(%p3 : {Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.g(15n)), S2) == Some{_} : Maybe<&2, U32>}; e1) :
    {Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.g(15n)), S2) == Some{aux} : Maybe<&2, U32>}}
  +p2 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(S2), aux), Hp.Fd(2n, Lg.St.cells(Y), aux), Hp.Fd(2n, m, aux),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, aux), Lg.St.cells(S2), Lg.St.cells(Y), ec),
    wfw.agree_f2(x, m, Lg.St.cells(Y), aux, ha, h307, nza, lea))
  +e2 = Wk.wk.eval_field(True{}, 2n, Mc.M.f(3n, Mc.M.g(15n)), S2, aux, e1b, wfw.img_cell(x, Y, cregs, RS, aux, hfY, ha1))
  {(%p2 : {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(15n))), S2) == Some{_} : Maybe<&2, U32>}; e2) :
    {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(15n))), S2) == Some{Hp.Fd(2n, m, aux)} : Maybe<&2, U32>}}

# after the rest word: the bind of the bit and the rest word (wbd.bind2_w), then the walk of the Mat's body
def wfw.cb_fin(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +r13: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}}) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +c15: U32, +p1: Bk.Quan, +p2: Bk.Quan, +k0: List<&2, Word(8n)>, +body: Bk.Term, +mm: Bk.Term,
  +hp1: {U32.is_ne(Mc.Img.quan(p1), 0) == True{} : Bool},
  +hp2: {U32.is_ne(Mc.Img.quan(p2), 0) == True{} : Bool},
  +himg_c15: {Hp.V.img(x, Lg.St.cells(M), c15) == True{} : Bool},
  +hat_c15: {Hp.V.is(Hp.V.at(x, M, c15, 0n), Bk.Term.Mat{k0, body, mm}) == True{} : Bool},
  +hwin_c15: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c15), x) == True{} : Bool},
  +hk0: {Sd.Name.is_eq(Pg.Program.name.unit(), k0) == True{} : Bool},
  +E03: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : A.AW},
  +hleh: N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), Pg.Term.size(Bk.Term.Prj{h})),
  +Y2: Cr.Cir.State, +L2: List<&2, U32>, +zb: U32,
  +hs2: {Hp.H(x, Wk.wk.with_regs(Y2, cregs), L2, Con{Hp.Rt{zb, 0n, Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))}, Con{Hp.Rt{Bool.pick(U32, U32.is_ne(U32.and(v, 1), 0), Mc.I.true(), Mc.I.false()), 0n, Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0))}, rs}}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}}) == True{} : Bool},
  +hl2: {Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) == True{} : Bool},
  +hag: {Hp.Agree(L, Lg.St.cells(M), Lg.St.cells(Y2)) == True{} : Bool},
  +himg2: {I.ImgOK.agree(x, Lg.St.cells(M), Lg.St.cells(Y2)) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(M), Lg.St.next(Y2)) == True{} : Bool},
  +hstat: {Nat.is_le(R.Stat(Y2), R.Stat(M)) == True{} : Bool},
  +hhw2: {R.Hw(M, Y2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
  +hfx2: {Lg.St.fixed(Y2) == Lg.St.fixed(M) : Lg.St.Fixed},
  +hout2: {Lg.St.out(Y2) == Lg.St.out(M) : List<&2, Word(8n)>},
  +houtn2: {Lg.St.outn(Y2) == Lg.St.outn(M) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Wbd.wbd.s_bind2_w(Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(15n)))),
    Wk.wk.with_regs(Y2, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, zb, Bool.pick(U32, U32.is_ne(U32.and(v, 1), 0), Mc.I.true(), Mc.I.false()), U32.sub(r13, 1), v, c15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N), wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest), Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +stH = Wk.wk.with_regs(s, cregs)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      -KPX = wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest)
      -AWR = {t => A.AM.walk(Hp.Cx.ds(x), t, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : Bk.Term -> A.AW}
      -W0 = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest})
      +wx = Hp.Fd(2n, cl, ca)
      +wq = Hp.Qn(cl, ca)
      +bv = U32.is_ne(U32.and(v, 1), 0)
      +za = Bool.pick(U32, U32.is_ne(U32.and(v, 1), 0), Mc.I.true(), Mc.I.false())
      +w1 = U32.sub(r13, 1)
      +ag = {A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)} : A.Ag}
      +cY = Lg.St.cells(Y2)
      +hsY = Hp.h.rts_swap(x, Wk.wk.with_regs(Y2, cregs), L2, [], Hp.Rt{zb, 0n, Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))}, Hp.Rt{za, 0n, Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0))}, rs, fs, chs1, hs2)
      -HA = {Hp.V.held.at(x, stH, wx, 0n, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)) == True{} : Bool}
      -IN1 = {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(stH)), Lg.St.cells(stH), wx), x, stH, L) == True{} : Bool}
      -IN2 = {Hp.V.in(x, stH, L, wx) == True{} : Bool}
      -IN3 = {Lg.St.is_cell(stH, wx) == True{} : Bool}
      +hmem = WP.wp.p1({K.Mem(L, ca) == True{} : Bool}, HA & (IN1 & (IN2 & IN3)),
        Wk.wk.chs_con_wx_info(x, stH, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest, hs))
      +hsame = Wk.wk.agree_mem(L, cl, cY, ca, hag, hmem)
      +A0 = U32.is_eq(Hp.Fd(0n, cY, ca), Hp.Fd(0n, cl, ca))
      +A2 = U32.is_eq(Hp.Fd(2n, cY, ca), Hp.Fd(2n, cl, ca))
      +A3 = U32.is_eq(Hp.Fd(3n, cY, ca), Hp.Fd(3n, cl, ca))
      +hwx = Wk.wk.u32_eq_ok(Hp.Fd(2n, cY, ca), wx, K.bool.and_r(A0, A2, K.bool.and_l(A0 && A2, A3, hsame)))
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs1, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs1, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs1, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +eqn = Wk.wk.chs_con_qn(x, stH, ag, rest, ca, hgo)
      +hzq = {(%eqn : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hlive = WP.wp.live_of(q, hzq)
      +WB = A.AM.walk(Hp.Cx.ds(x), body, Con{A.Ag{q, k, Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))}, Con{A.Ag{q, k, Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0))}, e}}, rest)
      +EQw = Equal.trans(A.AW, W0, AWR(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), WB, E03,
        wfw.am5(Hp.Cx.ds(x), p1, p2, k0, body, mm, e, q, k, bv, Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n)), rest, hlive, hp1, hp2, hk0, wfw.word_data(U32.to_nat(w1), U32.shrn(v, 1n))))
      +P = Wk.wk.pot(Con{ag, rest})
      +hB1 = wfw.cb_hB(L, N, h, P, p1, p2, k0, body, mm, hn, hleh)
      +hB2 = wfw.cb_hB2(L, L2, N, h, P, p1, p2, k0, body, mm, hn, hleh, hl2)
      ihB = wfw.ih_down(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}, Bk.Term.Prj{body}, ih, wfw.cb_hle(h, p1, p2, k0, body, mm, hleh))
      +hhwY = Wk.wk.hw_trans(st0, s, Y2, Hp.Cx.fi(x), N, 1n+List.length(&2, U32, L), N, hhw, hhw2, N.le_refl(N), N.toLe(1n+List.length(&2, U32, L), N, hB1))
      +hstY = Wk.wk.nat_le_trans(R.Stat(Y2), R.Stat(s), R.Stat(st0), hstat, hst)
      +hfxY = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y2), Lg.St.fixed(s), Lg.St.fixed(st0), hfx2, hfx)
      +houtY = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y2), Lg.St.out(s), Lg.St.out(st0), hout2, hout)
      +houtnY = Equal.trans(U32, Lg.St.outn(Y2), Lg.St.outn(s), Lg.St.outn(st0), houtn2, houtn)
      -G = Lg.Tot.go(funcs, True{}, Wbd.wbd.s_bind2_w(Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(15n)))),
        Wk.wk.with_regs(Y2, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, zb, za, w1, v, c15, 0]), b, KPX, Lg.No)
      Wfn.wfn.ch_mat(x, s, c15, k0, body, mm, h307, himg_c15, hat_c15, hwin_c15, G, himgp => himgh => hath => hwinh => himgm => hatm => hwinm => (
        +aux = Hp.Fd(3n, cl, c15)
        +tcf = Hp.Fd(2n, cl, aux)
        -IMF = {Hp.V.img(x, cY, tcf) == True{} : Bool}
        -ATF = {Hp.V.is(Hp.V.at(x, Y2, tcf, 0n), body) == True{} : Bool}
        -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y2)), cY, tcf), x) == True{} : Bool}
        +himgf = WP.wp.p1(IMF, ATF & WNF, Wk.wk.img_keep(x, s, Y2, tcf, body, h307, himgh, hath, hwinh, himg2, hnx))
        +hatf = WP.wp.p1(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, s, Y2, tcf, body, h307, himgh, hath, hwinh, himg2, hnx)))
        +hwinf = WP.wp.p2(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, s, Y2, tcf, body, h307, himgh, hath, hwinh, himg2, hnx)))
        Wbd.wbd.bind2_w(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, body, ihB, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest, ca, tc, ce, e, wx, wq, b8, b9, b10, w1, v, c15, 0,
          za, Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), zb, Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n)), Y2, L2, hsY, hwx, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(15n))), tcf,
          Y => hfY => hagY => hnxY => wfw.cb_hx(x, cl, Y, cregs,
            [tc, Hp.Fd(1n, cY, ca), R.Alloc.cell(Y2), U32.from_nat(2n+List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, R.Alloc.cell(Y2), zb, za, w1, v, c15, 0],
            c15, h307, Wk.wk.wr_g(True{}, Y, [tc, Hp.Fd(1n, cY, ca), R.Alloc.cell(Y2), U32.from_nat(2n+List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, R.Alloc.cell(Y2), zb, za, w1, v, c15, 0], 15n),
            hfY, Wk.wk.imgok_agree_trans(x, cl, cY, Lg.St.cells(Y), himg2, hagY), himg_c15, himgp),
          h307, himgf, hatf, hwinf, hB2,
          l4 => hl4 => wfw.cb_hn4(L, L2, N, h, P, Wk.wk.pot(rest), p1, p2, k0, body, mm, hn, hleh, hl2, Wk.wk.pot_le2(rest), l4, hl4),
          hhwY, hstY, hfxY, houtY, houtnY, KPX,
          s4 => hg => t => {(%Equal.sym(A.AW, W0, WB, EQw) :
            Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b,
              s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, s3), Lg.No), Lg.No); t) :
            KPX(s4)})))

# the bind of the bit and the rest word, at the Mat () under λ, Prj, λ
def wfw.cb(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +r13: U32,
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
  +c11: U32, +c12: U32, +c14: U32, +c15: U32, +p1: Bk.Quan, +p2: Bk.Quan, +k0: List<&2, Word(8n)>, +body: Bk.Term, +mm: Bk.Term,
  +hp1: {U32.is_ne(Mc.Img.quan(p1), 0) == True{} : Bool},
  +hp2: {U32.is_ne(Mc.Img.quan(p2), 0) == True{} : Bool},
  +himg_c15: {Hp.V.img(x, Lg.St.cells(M), c15) == True{} : Bool},
  +hat_c15: {Hp.V.is(Hp.V.at(x, M, c15, 0n), Bk.Term.Mat{k0, body, mm}) == True{} : Bool},
  +hwin_c15: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c15), x) == True{} : Bool},
  +hk0: {Sd.Name.is_eq(Pg.Program.name.unit(), k0) == True{} : Bool},
  +E03: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : A.AW},
  +hleh: N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), Pg.Term.size(Bk.Term.Prj{h}))) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfw.s_bind(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c11, c12, r13, c14, c15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest), Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +stH = Wk.wk.with_regs(s, cregs)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      -KPX = wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest)
      -AWR = {t => A.AM.walk(Hp.Cx.ds(x), t, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : Bk.Term -> A.AW}
      -W0 = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest})
      +wx = Hp.Fd(2n, cl, ca)
      +wq = Hp.Qn(cl, ca)
      +bv = U32.is_ne(U32.and(v, 1), 0)
      +za = Bool.pick(U32, U32.is_ne(U32.and(v, 1), 0), Mc.I.true(), Mc.I.false())
      +w1 = U32.sub(r13, 1)
      +RC0 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c11, c12, r13, c14, c15, 0] : List<&2, U32>}
      +RC1 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c11, c12, r13, v, c15, 0] : List<&2, U32>}
      +RC2 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c11, za, r13, v, c15, 0] : List<&2, U32>}
      +RC3 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c11, za, w1, v, c15, 0] : List<&2, U32>}
      +S0 = Wk.wk.with_regs(s, RC0)
      +S1 = Wk.wk.with_regs(s, RC1)
      +S2 = Wk.wk.with_regs(s, RC2)
      -HA = {Hp.V.held.at(x, stH, wx, 0n, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)) == True{} : Bool}
      -IN1 = {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(stH)), Lg.St.cells(stH), wx), x, stH, L) == True{} : Bool}
      -IN2 = {Hp.V.in(x, stH, L, wx) == True{} : Bool}
      -IN3 = {Lg.St.is_cell(stH, wx) == True{} : Bool}
      +hcw0 = WP.wp.p2(IN2, IN3, WP.wp.p2(IN1, IN2 & IN3, WP.wp.p2(HA, IN1 & (IN2 & IN3), WP.wp.p2({K.Mem(L, ca) == True{} : Bool}, HA & (IN1 & (IN2 & IN3)),
        Wk.wk.chs_con_wx_info(x, stH, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest, hs)))))
      +hcw = {hcw0 : {Lg.St.is_cell(s, wx) == True{} : Bool}}
      +ef3 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(6n), S0, wx, Wk.wk.wr_g(True{}, s, RC0, 6n), WP.wp.cell_wr(s, RC0, wx, hcw))
      +ev14 = {(%Equal.sym(U32, v, Hp.Fd(3n, cl, wx), evv) : {Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.g(6n)), S0) == Some{_} : Maybe<&2, U32>}; ef3) :
        {Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.g(6n)), S0) == Some{v} : Maybe<&2, U32>}}
      +ea0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.g(14n), Mc.M.c(1), S1, v, 1, Wk.wk.wr_g(True{}, s, RC1, 14n), {==})
      +ea = {(%Up.up.u32_and1_bit(v) : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(14n), Mc.M.c(1)), S1) == Some{_} : Maybe<&2, U32>}; ea0) :
        {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(14n), Mc.M.c(1)), S1) == Some{Bool.to_u32(bv)} : Maybe<&2, U32>}}
      +ep = Up.up.eval_pick(True{}, Mc.M.and(Mc.M.g(14n), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), S1, bv, Mc.I.true(), Mc.I.false(), ea, {==}, {==})
      +es = Wk.wk.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.g(13n), Mc.M.c(1), S2, r13, 1, Wk.wk.wr_g(True{}, s, RC2, 13n), {==})
      +hsB = Up.up.bit_root(x, stH, L, rs, fs, chs1, bv, hs)
      +hok1 = Up.up.word_ok_step(r13, v, hok, hnz)
      +hB1 = wfw.cb_hB(L, N, h, Wk.wk.pot(Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}), p1, p2, k0, body, mm, hn, hleh)
      +REST = Wbd.wbd.s_bind2_w(Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(15n))))
      tk = wfw.kid3(extra, x, cregs, L, Con{Hp.Rt{za, 0n, Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0))}, rs}, fs, chs1, N, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, c11, za, w1, v, c15,
        hsB, hok1, hB1, REST, KPX,
        Y2 => L2 => zb => hs2 => hl2 => hag => himg2 => hnx => hstat => hhw2 => hfx2 => hout2 => houtn2 =>
          wfw.cb_fin(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, r13, hs, hn, hhw, hst, hfx, hout, houtn, hzF, c15, p1, p2, k0, body, mm, hp1, hp2, himg_c15, hat_c15, hwin_c15, hk0, E03, hleh, Y2, L2, zb, hs2, hl2, hag, himg2, hnx, hstat, hhw2, hfx2, hout2, houtn2))
      +R13 = {Cr.Cir.Stmt.seq{Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.wnil())), Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(8)), Mc.M.set(11n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1)))), Mc.M.make(11n, Mc.M.c(Mc.M.h.word()), Mc.M.g(13n), Mc.M.shr(Mc.M.g(14n), Mc.M.c(1))))), REST} : Cr.Cir.Stmt}
      +R12 = {Cr.Cir.Stmt.seq{Mc.M.set(13n, Mc.M.sub(Mc.M.g(13n), Mc.M.c(1))), R13} : Cr.Cir.Stmt}
      +R14 = {Cr.Cir.Stmt.seq{Mc.M.set(12n, Mc.M.pick(Mc.M.and(Mc.M.g(14n), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), R12} : Cr.Cir.Stmt}
      Wk.wk.set_wr(funcs, True{}, 14n, Mc.M.f(3n, Mc.M.g(6n)), R14, s, RC0, b, KPX, v, ev14, {==},
        Wk.wk.set_wr(funcs, True{}, 12n, Mc.M.pick(Mc.M.and(Mc.M.g(14n), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R12, s, RC1, b, KPX, za, ep, {==},
          Wk.wk.set_wr(funcs, True{}, 13n, Mc.M.sub(Mc.M.g(13n), Mc.M.c(1)), R13, s, RC2, b, KPX, w1, es, {==}, tk)))

# the Mat () test on the body of the second λ
def wfw.cp4(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +r13: U32,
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
  +c11: U32, +c12: U32, +c14: U32, +r15: U32, +p1: Bk.Quan, +p2: Bk.Quan, +f2: Bk.Term,
  +hp1: {U32.is_ne(Mc.Img.quan(p1), 0) == True{} : Bool},
  +hp2: {U32.is_ne(Mc.Img.quan(p2), 0) == True{} : Bool},
  +himg_c14: {Hp.V.img(x, Lg.St.cells(M), c14) == True{} : Bool},
  +hat_c14: {Hp.V.is(Hp.V.at(x, M, c14, 0n), Bk.Term.Lam{p2, f2}) == True{} : Bool},
  +hwin_c14: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c14), x) == True{} : Bool},
  +E03: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, f2}}}}, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : A.AW},
  +hleh: N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, f2}}}}), Pg.Term.size(Bk.Term.Prj{h}))) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfw.cb3(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c11, c12, r13, c14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest), Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +stH = Wk.wk.with_regs(s, cregs)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      -KPX = wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest)
      -AWR = {t => A.AM.walk(Hp.Cx.ds(x), t, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : Bk.Term -> A.AW}
      -W0 = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest})
      +RC = {[tc, ca, ce, nn, 0, ca, Hp.Fd(2n, cl, ca), Hp.Qn(cl, ca), b8, b9, b10, c11, c12, r13, c14, r15, 0] : List<&2, U32>}
      -G = Lg.Tot.go(funcs, True{}, wfw.cb3(), Wk.wk.with_regs(s, RC), b, KPX, Lg.No)
      Wfn.wfn.ch_lam(x, s, c14, p2, f2, h307, himg_c14, hat_c14, hwin_c14, G, himgN => hatN => hwinN => (
        +c15 = Hp.Fd(2n, cl, c14)
        +hcF = Wk.wk.fix_is_cell_img(x, stH, c14, hfix, himg_c14)
        +hcN = Wk.wk.fix_is_cell_img(x, stH, c15, hfix, himgN)
        +ef = Wk.wk.eval_field(True{}, 2n, Mc.M.g(14n), Wk.wk.with_regs(s, RC), c14, Wk.wk.wr_g(True{}, s, RC, 14n), WP.wp.cell_wr(s, RC, c14, hcF))
        +RC1 = {[tc, ca, ce, nn, 0, ca, Hp.Fd(2n, cl, ca), Hp.Qn(cl, ca), b8, b9, b10, c11, c12, r13, c14, c15, 0] : List<&2, U32>}
        +S1 = Wk.wk.with_regs(s, RC1)
        +cnd = Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(15n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(15n)), Mc.M.c(Mc.N.unit())))
        +he1 = wfw.ev_tag_lab(S1, 15n, c15, Mc.T.mat(), Mc.N.unit(), Wk.wk.wr_g(True{}, s, RC1, 15n), WP.wp.cell_wr(s, RC1, c15, hcN))
        +ba = U32.is_eq(Hp.Tg(cl, c15), Mc.T.mat())
        +bu = U32.is_eq(Hp.Fd(2n, cl, c15), Mc.N.unit())
        -GW = Lg.Tot.go(funcs, True{}, Mc.M.when(cnd, wfw.s_bind()), S1, b, KPX, Lg.No)
        t1 = wfw.bcase4(ba && bu, WP.wp.UnpackSpec(), Wk.wk.DecSpec(), Wk.wk.RelSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GW, unpack_fn, dec_fn, rel_fn, ih,
          ht => u => d => r => i => (
            +htl = K.bool.and_l(ba, bu, ht)
            +hbu = K.bool.and_r(ba, bu, ht)
            +ev = Wfn.wfn.tag_is(x, s, c15, f2, 14, hatN, Wk.wk.u32_eq_ok(Hp.Tg(cl, c15), Mc.T.mat(), htl), {==})
            Wfn.wfn.tinv_mat(f2, ev, GW, k0 => body => mm => et => (
              +hatb = {(%et : {Hp.V.is(Hp.V.at(x, s, c15, 0n), _) == True{} : Bool}; hatN) : {Hp.V.is(Hp.V.at(x, s, c15, 0n), Bk.Term.Mat{k0, body, mm}) == True{} : Bool}}
              +E2 = {(%et : {W0 == AWR(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, _}}}}) : A.AW}; E03) : {W0 == AWR(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}) : A.AW}}
              +hl2 = {(%et : N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, _}}}}), Pg.Term.size(Bk.Term.Prj{h})); hleh) : N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k0, body, mm}}}}}), Pg.Term.size(Bk.Term.Prj{h}))}
              +etm = Wk.wk.v_is_some(Hp.V.at(x, s, c15, 0n), Bk.Term.Mat{k0, body, mm}, hatb)
              +en2 = WP.wp.p1({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c15)) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>}, {Hp.Fd(2n, cl, c15) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32}, Wk.wk.v_mat_name(U32.to_nat(nx), x, cl, c15, k0, body, mm, etm))
              +ei2 = WP.wp.p2({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c15)) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>}, {Hp.Fd(2n, cl, c15) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32}, Wk.wk.v_mat_name(U32.to_nat(nx), x, cl, c15, k0, body, mm, etm))
              +hfixed = Wk.wk.imgok_fixed(x, cl, himgok)
              +hlab = Wk.wk.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixed)
              +hnm = wfw.lab_name(x, cl, Mc.N.unit(), Pg.Program.name.unit(), hlab)
              +hid = wfw.lab_id(x, cl, Mc.N.unit(), Pg.Program.name.unit(), hlab)
              +eiff = Wk.wk.name_eq_iff(Hp.Cx.ks(x), Mc.N.unit(), Hp.Fd(2n, cl, c15), Pg.Program.name.unit(), k0, hnm, hid, en2, ei2)
              +hfd = Wk.wk.u32_eq_ok(Hp.Fd(2n, cl, c15), Mc.N.unit(), hbu)
              +h3e = {(%Equal.sym(U32, Hp.Fd(2n, cl, c15), Mc.N.unit(), hfd) : {U32.is_eq(Mc.N.unit(), _) == True{} : Bool}; Wk.wk.u32_eq_refl(Mc.N.unit())) :
                {U32.is_eq(Mc.N.unit(), Hp.Fd(2n, cl, c15)) == True{} : Bool}}
              +hk0 = Equal.trans(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), k0), U32.is_eq(Mc.N.unit(), Hp.Fd(2n, cl, c15)), True{},
                Equal.sym(Bool, U32.is_eq(Mc.N.unit(), Hp.Fd(2n, cl, c15)), Sd.Name.is_eq(Pg.Program.name.unit(), k0), eiff), h3e)
              wfw.if_t(funcs, cnd, wfw.s_bind(), Cr.Cir.Stmt.nop{}, S1, b, KPX, ba && bu, he1, ht,
                wfw.cb(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, r13, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hnz, e13, evv, hok, c11, c12, c14, c15, p1, p2, k0, body, mm, hp1, hp2, himgN, hatb, hwinN, hk0, E2, hl2))))),
          hf => u => d => r => i => wfw.when_f(funcs, cnd, wfw.s_bind(), S1, b, KPX, ba && bu, he1, hf,
            WP.wp.prj_general(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest, ca, s, L, tc, ce, e, b8, b9, b10, c11, c12, r13, c14, c15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)))
        Wk.wk.set_wr(funcs, True{}, 15n, Mc.M.f(2n, Mc.M.g(14n)), Cr.Cir.Stmt.seq{Mc.M.when(cnd, wfw.s_bind()), Cr.Cir.Stmt.nop{}},
          s, RC, b, KPX, c15, ef, {==}, WP.wp.tot_then_nop(funcs, True{}, Mc.M.when(cnd, wfw.s_bind()), S1, b, KPX, t1))))

# the λ test on the body of the inner Prj
def wfw.cp3(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +r13: U32,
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
  +c11: U32, +c12: U32, +c14: U32, +r15: U32, +p1: Bk.Quan, +g2: Bk.Term,
  +hp1: {U32.is_ne(Mc.Img.quan(p1), 0) == True{} : Bool},
  +himg_c14: {Hp.V.img(x, Lg.St.cells(M), c14) == True{} : Bool},
  +hat_c14: {Hp.V.is(Hp.V.at(x, M, c14, 0n), Bk.Term.Prj{g2}) == True{} : Bool},
  +hwin_c14: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c14), x) == True{} : Bool},
  +E03: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{g2}}}, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : A.AW},
  +hleh: N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{g2}}}), Pg.Term.size(Bk.Term.Prj{h}))) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfw.cb2(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c11, c12, r13, c14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest), Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +stH = Wk.wk.with_regs(s, cregs)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      -KPX = wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest)
      -AWR = {t => A.AM.walk(Hp.Cx.ds(x), t, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : Bk.Term -> A.AW}
      -W0 = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest})
      +RC = {[tc, ca, ce, nn, 0, ca, Hp.Fd(2n, cl, ca), Hp.Qn(cl, ca), b8, b9, b10, c11, c12, r13, c14, r15, 0] : List<&2, U32>}
      -G = Lg.Tot.go(funcs, True{}, wfw.cb2(), Wk.wk.with_regs(s, RC), b, KPX, Lg.No)
      Wfn.wfn.ch_prj(x, s, c14, g2, h307, himg_c14, hat_c14, hwin_c14, G, himgN => hatN => hwinN => (
        +c14b = Hp.Fd(2n, cl, c14)
        +hcF = Wk.wk.fix_is_cell_img(x, stH, c14, hfix, himg_c14)
        +hcN = Wk.wk.fix_is_cell_img(x, stH, c14b, hfix, himgN)
        +ef = Wk.wk.eval_field(True{}, 2n, Mc.M.g(14n), Wk.wk.with_regs(s, RC), c14, Wk.wk.wr_g(True{}, s, RC, 14n), WP.wp.cell_wr(s, RC, c14, hcF))
        +RC1 = {[tc, ca, ce, nn, 0, ca, Hp.Fd(2n, cl, ca), Hp.Qn(cl, ca), b8, b9, b10, c11, c12, r13, c14b, r15, 0] : List<&2, U32>}
        +S1 = Wk.wk.with_regs(s, RC1)
        +cnd = Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.lam())), Mc.M.ne(Mc.M.q(Mc.M.g(14n)), Mc.M.c(0)))
        +he1 = wfw.ev_tag_q(S1, 14n, c14b, Mc.T.lam(), Wk.wk.wr_g(True{}, s, RC1, 14n), WP.wp.cell_wr(s, RC1, c14b, hcN))
        +ba = U32.is_eq(Hp.Tg(cl, c14b), Mc.T.lam())
        +bq = U32.is_ne(Hp.Qn(cl, c14b), 0)
        -GW = Lg.Tot.go(funcs, True{}, Mc.M.when(cnd, wfw.cb3()), S1, b, KPX, Lg.No)
        t1 = wfw.bcase4(ba && bq, WP.wp.UnpackSpec(), Wk.wk.DecSpec(), Wk.wk.RelSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GW, unpack_fn, dec_fn, rel_fn, ih,
          ht => u => d => r => i => (
            +htl = K.bool.and_l(ba, bq, ht)
            +hq2 = K.bool.and_r(ba, bq, ht)
            +ev = Wfn.wfn.tag_is(x, s, c14b, g2, 7, hatN, Wk.wk.u32_eq_ok(Hp.Tg(cl, c14b), Mc.T.lam(), htl), {==})
            Wfn.wfn.tinv_lam(g2, ev, GW, p2 => f2 => et => (
              +hatb = {(%et : {Hp.V.is(Hp.V.at(x, s, c14b, 0n), _) == True{} : Bool}; hatN) : {Hp.V.is(Hp.V.at(x, s, c14b, 0n), Bk.Term.Lam{p2, f2}) == True{} : Bool}}
              +E2 = {(%et : {W0 == AWR(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{_}}}) : A.AW}; E03) : {W0 == AWR(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, f2}}}}) : A.AW}}
              +hl2 = {(%et : N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{_}}}), Pg.Term.size(Bk.Term.Prj{h})); hleh) : N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{Bk.Term.Lam{p2, f2}}}}), Pg.Term.size(Bk.Term.Prj{h}))}
              +eq2 = Wfn.wfn.lam_qn(x, s, c14b, p2, f2, hatb)
              +hp2 = {(%eq2 : {U32.is_ne(_, 0) == True{} : Bool}; hq2) : {U32.is_ne(Mc.Img.quan(p2), 0) == True{} : Bool}}
              wfw.if_t(funcs, cnd, wfw.cb3(), Cr.Cir.Stmt.nop{}, S1, b, KPX, ba && bq, he1, ht,
                wfw.cp4(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, r13, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hnz, e13, evv, hok, c11, c12, c14b, r15, p1, p2, f2, hp1, hp2, himgN, hatb, hwinN, E2, hl2))))),
          hf => u => d => r => i => wfw.when_f(funcs, cnd, wfw.cb3(), S1, b, KPX, ba && bq, he1, hf,
            WP.wp.prj_general(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest, ca, s, L, tc, ce, e, b8, b9, b10, c11, c12, r13, c14b, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)))
        Wk.wk.set_wr(funcs, True{}, 14n, Mc.M.f(2n, Mc.M.g(14n)), Cr.Cir.Stmt.seq{Mc.M.when(cnd, wfw.cb3()), Cr.Cir.Stmt.nop{}},
          s, RC, b, KPX, c14b, ef, {==}, WP.wp.tot_then_nop(funcs, True{}, Mc.M.when(cnd, wfw.cb3()), S1, b, KPX, t1))))

# the Prj test on the body of the first λ
def wfw.cp2(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +v: U32, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +r13: U32,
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
  +c11: U32, +c12: U32, +b14: U32, +r15: U32, +p1: Bk.Quan, +f1: Bk.Term,
  +hp1: {U32.is_ne(Mc.Img.quan(p1), 0) == True{} : Bool},
  +himg_c11: {Hp.V.img(x, Lg.St.cells(M), c11) == True{} : Bool},
  +hat_c11: {Hp.V.is(Hp.V.at(x, M, c11, 0n), Bk.Term.Lam{p1, f1}) == True{} : Bool},
  +hwin_c11: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c11), x) == True{} : Bool},
  +E03: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Lam{p1, f1}}, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : A.AW},
  +hleh: N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, f1}}), Pg.Term.size(Bk.Term.Prj{h}))) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfw.cb1(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c11, c12, r13, b14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest), Lg.No):
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +stH = Wk.wk.with_regs(s, cregs)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      -KPX = wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest)
      -AWR = {t => A.AM.walk(Hp.Cx.ds(x), t, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : Bk.Term -> A.AW}
      -W0 = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest})
      +RC = {[tc, ca, ce, nn, 0, ca, Hp.Fd(2n, cl, ca), Hp.Qn(cl, ca), b8, b9, b10, c11, c12, r13, b14, r15, 0] : List<&2, U32>}
      -G = Lg.Tot.go(funcs, True{}, wfw.cb1(), Wk.wk.with_regs(s, RC), b, KPX, Lg.No)
      Wfn.wfn.ch_lam(x, s, c11, p1, f1, h307, himg_c11, hat_c11, hwin_c11, G, himgN => hatN => hwinN => (
        +c14 = Hp.Fd(2n, cl, c11)
        +hcF = Wk.wk.fix_is_cell_img(x, stH, c11, hfix, himg_c11)
        +hcN = Wk.wk.fix_is_cell_img(x, stH, c14, hfix, himgN)
        +ef = Wk.wk.eval_field(True{}, 2n, Mc.M.g(11n), Wk.wk.with_regs(s, RC), c11, Wk.wk.wr_g(True{}, s, RC, 11n), WP.wp.cell_wr(s, RC, c11, hcF))
        +RC1 = {[tc, ca, ce, nn, 0, ca, Hp.Fd(2n, cl, ca), Hp.Qn(cl, ca), b8, b9, b10, c11, c12, r13, c14, r15, 0] : List<&2, U32>}
        +S1 = Wk.wk.with_regs(s, RC1)
        +cnd = Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.prj()))
        +he1 = wfw.ev_tag(S1, 14n, c14, Mc.T.prj(), Wk.wk.wr_g(True{}, s, RC1, 14n), WP.wp.cell_wr(s, RC1, c14, hcN))
        +ba = U32.is_eq(Hp.Tg(cl, c14), Mc.T.prj())
        -GW = Lg.Tot.go(funcs, True{}, Mc.M.when(cnd, wfw.cb2()), S1, b, KPX, Lg.No)
        t1 = wfw.bcase4(ba, WP.wp.UnpackSpec(), Wk.wk.DecSpec(), Wk.wk.RelSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GW, unpack_fn, dec_fn, rel_fn, ih,
          ht => u => d => r => i => (
            +ev = Wfn.wfn.tag_is(x, s, c14, f1, 11, hatN, Wk.wk.u32_eq_ok(Hp.Tg(cl, c14), Mc.T.prj(), ht), {==})
            Wfn.wfn.tinv_prj(f1, ev, GW, g2 => et => (
              +hatb = {(%et : {Hp.V.is(Hp.V.at(x, s, c14, 0n), _) == True{} : Bool}; hatN) : {Hp.V.is(Hp.V.at(x, s, c14, 0n), Bk.Term.Prj{g2}) == True{} : Bool}}
              +E2 = {(%et : {W0 == AWR(Bk.Term.Prj{Bk.Term.Lam{p1, _}}) : A.AW}; E03) : {W0 == AWR(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{g2}}}) : A.AW}}
              +hl2 = {(%et : N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, _}}), Pg.Term.size(Bk.Term.Prj{h})); hleh) : N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, Bk.Term.Prj{g2}}}), Pg.Term.size(Bk.Term.Prj{h}))}
              wfw.if_t(funcs, cnd, wfw.cb2(), Cr.Cir.Stmt.nop{}, S1, b, KPX, ba, he1, ht,
                wfw.cp3(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, r13, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hnz, e13, evv, hok, c11, c12, c14, r15, p1, g2, hp1, himgN, hatb, hwinN, E2, hl2))))),
          hf => u => d => r => i => wfw.when_f(funcs, cnd, wfw.cb2(), S1, b, KPX, ba, he1, hf,
            WP.wp.prj_general(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest, ca, s, L, tc, ce, e, b8, b9, b10, c11, c12, r13, c14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)))
        Wk.wk.set_wr(funcs, True{}, 14n, Mc.M.f(2n, Mc.M.g(11n)), Cr.Cir.Stmt.seq{Mc.M.when(cnd, wfw.cb2()), Cr.Cir.Stmt.nop{}},
          s, RC, b, KPX, c14, ef, {==}, WP.wp.tot_then_nop(funcs, True{}, Mc.M.when(cnd, wfw.cb2()), S1, b, KPX, t1))))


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
  match M:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +li, +inp, +ou, +on}:
      +s = {Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, li, inp, ou, on} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +stH = Wk.wk.with_regs(s, cregs)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs1, hs)
      +himgok = Wk.wk.h_img(x, stH, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cl, himgok)
      -KPX = wfw.KP(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest)
      -AWR = {t => A.AM.walk(Hp.Cx.ds(x), t, e, Con{A.Ag{q, k, Pg.Program.fields([Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), Hp.V.word(U32.to_nat(U32.sub(r13, 1)), U32.shrn(v, 1n))])}, rest}) : Bk.Term -> A.AW}
      -W0 = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v)}, rest})
      +RC = {[tc, ca, ce, nn, 0, ca, Hp.Fd(2n, cl, ca), Hp.Qn(cl, ca), b8, b9, b10, c2, c12, r13, b14, r15, 0] : List<&2, U32>}
      +etg12 = Wk.wk.u32_eq_ok(Hp.Tg(cl, c12), Mc.T.prj(), ht4)
      +ev12 = Wfn.wfn.tag_is(x, s, c12, hh, 11, hat_h, etg12, {==})
      -G = Lg.Tot.go(funcs, True{}, wfw.s_cprj(), Wk.wk.with_regs(s, RC), b, KPX, Lg.No)
      Wfn.wfn.tinv_prj(hh, ev12, G, g1 => et1 => (
        +hat_h1 = {(%et1 : {Hp.V.is(Hp.V.at(x, s, c12, 0n), _) == True{} : Bool}; hat_h) : {Hp.V.is(Hp.V.at(x, s, c12, 0n), Bk.Term.Prj{g1}) == True{} : Bool}}
        +E1 = {(%et1 : {W0 == AWR(_) : A.AW}; E03) : {W0 == AWR(Bk.Term.Prj{g1}) : A.AW}}
        +hl1 = {(%et1 : N.Le(Pg.Term.size(_), Pg.Term.size(Bk.Term.Prj{h})); hleh) : N.Le(Pg.Term.size(Bk.Term.Prj{g1}), Pg.Term.size(Bk.Term.Prj{h}))}
        Wfn.wfn.ch_prj(x, s, c12, g1, h307, himg_h, hat_h1, hwin_h, G, himg11 => hat11 => hwin11 => (
          +c11 = Hp.Fd(2n, cl, c12)
          +hc12 = Wk.wk.fix_is_cell_img(x, stH, c12, hfix, himg_h)
          +hc11 = Wk.wk.fix_is_cell_img(x, stH, c11, hfix, himg11)
          +ef = Wk.wk.eval_field(True{}, 2n, Mc.M.g(12n), Wk.wk.with_regs(s, RC), c12, Wk.wk.wr_g(True{}, s, RC, 12n), WP.wp.cell_wr(s, RC, c12, hc12))
          +RC1 = {[tc, ca, ce, nn, 0, ca, Hp.Fd(2n, cl, ca), Hp.Qn(cl, ca), b8, b9, b10, c11, c12, r13, b14, r15, 0] : List<&2, U32>}
          +S1 = Wk.wk.with_regs(s, RC1)
          +cnd = Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.lam())), Mc.M.ne(Mc.M.q(Mc.M.g(11n)), Mc.M.c(0)))
          +he1 = wfw.ev_tag_q(S1, 11n, c11, Mc.T.lam(), Wk.wk.wr_g(True{}, s, RC1, 11n), WP.wp.cell_wr(s, RC1, c11, hc11))
          +ba = U32.is_eq(Hp.Tg(cl, c11), Mc.T.lam())
          +bq = U32.is_ne(Hp.Qn(cl, c11), 0)
          -GW = Lg.Tot.go(funcs, True{}, Mc.M.when(cnd, wfw.cb1()), S1, b, KPX, Lg.No)
          t1 = wfw.bcase4(ba && bq, WP.wp.UnpackSpec(), Wk.wk.DecSpec(), Wk.wk.RelSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GW, unpack_fn, dec_fn, rel_fn, ih,
            ht => u => d => r => i => (
              +htl = K.bool.and_l(ba, bq, ht)
              +hq1 = K.bool.and_r(ba, bq, ht)
              +ev11 = Wfn.wfn.tag_is(x, s, c11, g1, 7, hat11, Wk.wk.u32_eq_ok(Hp.Tg(cl, c11), Mc.T.lam(), htl), {==})
              Wfn.wfn.tinv_lam(g1, ev11, GW, p1 => f1 => et2 => (
                +hat11b = {(%et2 : {Hp.V.is(Hp.V.at(x, s, c11, 0n), _) == True{} : Bool}; hat11) : {Hp.V.is(Hp.V.at(x, s, c11, 0n), Bk.Term.Lam{p1, f1}) == True{} : Bool}}
                +E2 = {(%et2 : {W0 == AWR(Bk.Term.Prj{_}) : A.AW}; E1) : {W0 == AWR(Bk.Term.Prj{Bk.Term.Lam{p1, f1}}) : A.AW}}
                +hl2 = {(%et2 : N.Le(Pg.Term.size(Bk.Term.Prj{_}), Pg.Term.size(Bk.Term.Prj{h})); hl1) : N.Le(Pg.Term.size(Bk.Term.Prj{Bk.Term.Lam{p1, f1}}), Pg.Term.size(Bk.Term.Prj{h}))}
                +eq1 = Wfn.wfn.lam_qn(x, s, c11, p1, f1, hat11b)
                +hp1 = {(%eq1 : {U32.is_ne(_, 0) == True{} : Bool}; hq1) : {U32.is_ne(Mc.Img.quan(p1), 0) == True{} : Bool}}
                wfw.if_t(funcs, cnd, wfw.cb1(), Cr.Cir.Stmt.nop{}, S1, b, KPX, ba && bq, he1, ht,
                  wfw.cp2(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, v, rest, ca, s, L, tc, ce, e, b8, b9, b10, r13, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hnz, e13, evv, hok, c11, c12, b14, r15, p1, f1, hp1, himg11, hat11b, hwin11, E2, hl2))))),
            hf => u => d => r => i => wfw.when_f(funcs, cnd, wfw.cb1(), S1, b, KPX, ba && bq, he1, hf,
              WP.wp.prj_general(u, d, r, extra, x, cregs, rs, fs, chs, st0, N, h, i, hb, q, k, Hp.V.word(1n+U32.to_nat(U32.sub(r13, 1)), v), rest, ca, s, L, tc, ce, e, b8, b9, b10, c11, c12, r13, b14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)))
          Wk.wk.set_wr(funcs, True{}, 11n, Mc.M.f(2n, Mc.M.g(12n)), Cr.Cir.Stmt.seq{Mc.M.when(cnd, wfw.cb1()), Cr.Cir.Stmt.nop{}},
            s, RC, b, KPX, c11, ef, {==}, WP.wp.tot_then_nop(funcs, True{}, Mc.M.when(cnd, wfw.cb1()), S1, b, KPX, t1))))))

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
      +CI = Mc.M.eq(Mc.M.g(13n), Mc.M.c(0))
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
