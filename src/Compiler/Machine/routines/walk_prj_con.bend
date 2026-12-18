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
import ./walk_bind.bend as Wbd

# The fast path of a T.con value (Fn.walk.prj.con)
# ------------------------------------------------

# Helpers shared with the word fast path (copies of walk_prj_word.bend's)
# -----------------------------------------------------------------


def wfc.ne_absurd(-G: Type, +a: U32, +b: U32, +hne: {U32.is_eq(a, b) == False{} : Bool}, +e: {a == b : U32}) -> G:
  +e1 = Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b, e)
  +e2 = Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{}, e1, Wk.wk.u32_eq_refl(b))
  K.bool.ff(G, Equal.trans(Bool, False{}, U32.is_eq(a, b), True{}, Equal.sym(Bool, U32.is_eq(a, b), False{}, hne), e2))

def wfc.and_t(k: Bool) -> {(k && True{}) == k : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      {==}

def wfc.and_u32(a: Bool, b: Bool) -> {U32.and(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(a && b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def wfc.tag_is(+x: Hp.Cx, +S: Cr.Cir.State, +c: U32, +t: Bk.Term, +kk: U32,
  +hat: {Hp.V.is(Hp.V.at(x, S, c, 0n), t) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(S), c) == kk : U32},
  +hk: {Hp.V.tag.of(kk) == kk : U32}) -> {Hp.V.tag(t) == kk : U32}:
  +et = Wk.wk.v_is_some(Hp.V.at(x, S, c, 0n), t, hat)
  +ht = Hp.view.tag(U32.to_nat(Lg.St.next(S)), x, Lg.St.cells(S), c, 0n, t, et)
  Equal.trans(U32, Hp.V.tag(t), Hp.V.tag.of(Hp.Tg(Lg.St.cells(S), c)), kk, Equal.sym(U32, Hp.V.tag.of(Hp.Tg(Lg.St.cells(S), c)), Hp.V.tag(t), ht),
    Equal.trans(U32, Hp.V.tag.of(Hp.Tg(Lg.St.cells(S), c)), Hp.V.tag.of(kk), kk,
      Equal.cong(U32, U32, z => Hp.V.tag.of(z), Hp.Tg(Lg.St.cells(S), c), kk, htg), hk))

def wfc.lam_qn(+x: Hp.Cx, +S: Cr.Cir.State, +c: U32, +p: Bk.Quan, +f: Bk.Term,
  +hat: {Hp.V.is(Hp.V.at(x, S, c, 0n), Bk.Term.Lam{p, f}) == True{} : Bool}) ->
  {Hp.Qn(Lg.St.cells(S), c) == Mc.Img.quan(p) : U32}:
  Wk.wk.u32_eq_ok(Hp.Qn(Lg.St.cells(S), c), Mc.Img.quan(p),
    Wk.wk.chk_q(x, Lg.St.cells(S), c, 0n, Bk.Term.Lam{p, f},
      Hp.view.chk(U32.to_nat(Lg.St.next(S)), x, Lg.St.cells(S), c, 0n, Bk.Term.Lam{p, f},
        Wk.wk.v_is_some(Hp.V.at(x, S, c, 0n), Bk.Term.Lam{p, f}, hat))))

# AM steps
# --------

def wfc.am_prj(+ds: List<&2, Bk.Def>, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +r: Bk.Quan,
  +a: Bk.Term, +b: Bk.Term, +rest: List<&2, A.Ag>, +hl: {El.Quan.live(q) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Bk.Term.Tup{r, a, b}}, rest}) ==
    A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}}) : A.AW}:
  %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {A.AM.walk.if(_, A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}})) ==
      A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}}) : A.AW}
  {==}

def wfc.am_mat(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +kn: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, A.Ag>, +hl: {El.Quan.live(q) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) ==
    A.AM.walk.pick(Sd.Name.is_eq(j, k0), A.AM.walk(ds, hh, e, rest), A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest})) : A.AW}:
  %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {A.AM.walk.if(_, A.AM.walk.pick(Sd.Name.is_eq(j, k0), A.AM.walk(ds, hh, e, rest), A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}))) ==
      A.AM.walk.pick(Sd.Name.is_eq(j, k0), A.AM.walk(ds, hh, e, rest), A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest})) : A.AW}
  {==}

def wfc.am_hit(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +kn: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, A.Ag>, +hl: {El.Quan.live(q) == True{} : Bool},
  +hn: {Sd.Name.is_eq(j, k0) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) == A.AM.walk(ds, hh, e, rest) : A.AW}:
  +e1 = wfc.am_mat(ds, k0, hh, mm, e, q, kn, j, rest, hl)
  {(%hn : {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) ==
      A.AM.walk.pick(_, A.AM.walk(ds, hh, e, rest), A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest})) : A.AW}; e1) :
    {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) == A.AM.walk(ds, hh, e, rest) : A.AW}}

def wfc.am_miss(+ds: List<&2, Bk.Def>, +k0: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +kn: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, A.Ag>, +hl: {El.Quan.live(q) == True{} : Bool},
  +hn: {Sd.Name.is_eq(j, k0) == False{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) ==
    A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) : A.AW}:
  +e1 = wfc.am_mat(ds, k0, hh, mm, e, q, kn, j, rest, hl)
  {(%hn : {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) ==
      A.AM.walk.pick(_, A.AM.walk(ds, hh, e, rest), A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest})) : A.AW}; e1) :
    {A.AM.walk(ds, Bk.Term.Mat{k0, hh, mm}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) ==
      A.AM.walk(ds, mm, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}) : A.AW}}

def wfc.am_lam(+ds: List<&2, Bk.Def>, +p: Bk.Quan, +f: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +k: Bool, +x0: Bk.Term, +rest: List<&2, A.Ag>, +hb: {El.Quan.binds(p, q, x0) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Lam{p, f}, e, Con{A.Ag{q, k, x0}, rest}) == A.AM.walk(ds, f, Con{A.Ag{q, k, x0}, e}, rest) : A.AW}:
  %Equal.sym(Bool, El.Quan.binds(p, q, x0), True{}, hb) :
    {A.AM.walk.if(_, A.AM.walk(ds, f, Con{A.Ag{q, k, x0}, e}, rest)) == A.AM.walk(ds, f, Con{A.Ag{q, k, x0}, e}, rest) : A.AW}
  {==}

def wfc.binds(p: Bk.Quan, q: Bk.Quan, +x0: Bk.Term, +hp: {U32.is_zero(Mc.Img.quan(p)) == False{} : Bool},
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


def wfc.prj_of(t: Bk.Term, +ht: {Hp.V.tag(t) == 11 : U32}, -G: Type,
  k: @+a: Bk.Term -> @+e: {t == Bk.Term.Prj{a} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      wfc.ne_absurd(G, 0, 11, {==}, ht)
    case Bk.Term.Ref{_}:
      wfc.ne_absurd(G, 1, 11, {==}, ht)
    case Bk.Term.Ann{_, _}:
      wfc.ne_absurd(G, 2, 11, {==}, ht)
    case Bk.Term.Let{_, _, _}:
      wfc.ne_absurd(G, 3, 11, {==}, ht)
    case Bk.Term.Typ{_}:
      wfc.ne_absurd(G, 4, 11, {==}, ht)
    case Bk.Term.Min{_, _}:
      wfc.ne_absurd(G, 5, 11, {==}, ht)
    case Bk.Term.All{_, _, _}:
      wfc.ne_absurd(G, 6, 11, {==}, ht)
    case Bk.Term.Lam{_, _}:
      wfc.ne_absurd(G, 7, 11, {==}, ht)
    case Bk.Term.App{_, _, _}:
      wfc.ne_absurd(G, 8, 11, {==}, ht)
    case Bk.Term.Sig{_, _, _}:
      wfc.ne_absurd(G, 9, 11, {==}, ht)
    case Bk.Term.Tup{_, _, _}:
      wfc.ne_absurd(G, 10, 11, {==}, ht)
    case Bk.Term.Prj{+a}:
      k(a, {==})
    case Bk.Term.Enu{_}:
      wfc.ne_absurd(G, 12, 11, {==}, ht)
    case Bk.Term.Lab{_}:
      wfc.ne_absurd(G, 13, 11, {==}, ht)
    case Bk.Term.Mat{_, _, _}:
      wfc.ne_absurd(G, 14, 11, {==}, ht)
    case Bk.Term.Efq{}:
      wfc.ne_absurd(G, 15, 11, {==}, ht)
    case Bk.Term.Eql{_, _, _}:
      wfc.ne_absurd(G, 16, 11, {==}, ht)
    case Bk.Term.Rfl{}:
      wfc.ne_absurd(G, 17, 11, {==}, ht)
    case Bk.Term.Rwt{_, _, _}:
      wfc.ne_absurd(G, 18, 11, {==}, ht)

def wfc.lam_of(t: Bk.Term, +ht: {Hp.V.tag(t) == 7 : U32}, -G: Type,
  k: @+a: Bk.Quan -> @+b: Bk.Term -> @+e: {t == Bk.Term.Lam{a, b} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      wfc.ne_absurd(G, 0, 7, {==}, ht)
    case Bk.Term.Ref{_}:
      wfc.ne_absurd(G, 1, 7, {==}, ht)
    case Bk.Term.Ann{_, _}:
      wfc.ne_absurd(G, 2, 7, {==}, ht)
    case Bk.Term.Let{_, _, _}:
      wfc.ne_absurd(G, 3, 7, {==}, ht)
    case Bk.Term.Typ{_}:
      wfc.ne_absurd(G, 4, 7, {==}, ht)
    case Bk.Term.Min{_, _}:
      wfc.ne_absurd(G, 5, 7, {==}, ht)
    case Bk.Term.All{_, _, _}:
      wfc.ne_absurd(G, 6, 7, {==}, ht)
    case Bk.Term.Lam{+a, +b}:
      k(a, b, {==})
    case Bk.Term.App{_, _, _}:
      wfc.ne_absurd(G, 8, 7, {==}, ht)
    case Bk.Term.Sig{_, _, _}:
      wfc.ne_absurd(G, 9, 7, {==}, ht)
    case Bk.Term.Tup{_, _, _}:
      wfc.ne_absurd(G, 10, 7, {==}, ht)
    case Bk.Term.Prj{_}:
      wfc.ne_absurd(G, 11, 7, {==}, ht)
    case Bk.Term.Enu{_}:
      wfc.ne_absurd(G, 12, 7, {==}, ht)
    case Bk.Term.Lab{_}:
      wfc.ne_absurd(G, 13, 7, {==}, ht)
    case Bk.Term.Mat{_, _, _}:
      wfc.ne_absurd(G, 14, 7, {==}, ht)
    case Bk.Term.Efq{}:
      wfc.ne_absurd(G, 15, 7, {==}, ht)
    case Bk.Term.Eql{_, _, _}:
      wfc.ne_absurd(G, 16, 7, {==}, ht)
    case Bk.Term.Rfl{}:
      wfc.ne_absurd(G, 17, 7, {==}, ht)
    case Bk.Term.Rwt{_, _, _}:
      wfc.ne_absurd(G, 18, 7, {==}, ht)

def wfc.mat_of(t: Bk.Term, +ht: {Hp.V.tag(t) == 14 : U32}, -G: Type,
  k: @+a: List<&2, Word(8n)> -> @+b: Bk.Term -> @+c: Bk.Term -> @+e: {t == Bk.Term.Mat{a, b, c} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      wfc.ne_absurd(G, 0, 14, {==}, ht)
    case Bk.Term.Ref{_}:
      wfc.ne_absurd(G, 1, 14, {==}, ht)
    case Bk.Term.Ann{_, _}:
      wfc.ne_absurd(G, 2, 14, {==}, ht)
    case Bk.Term.Let{_, _, _}:
      wfc.ne_absurd(G, 3, 14, {==}, ht)
    case Bk.Term.Typ{_}:
      wfc.ne_absurd(G, 4, 14, {==}, ht)
    case Bk.Term.Min{_, _}:
      wfc.ne_absurd(G, 5, 14, {==}, ht)
    case Bk.Term.All{_, _, _}:
      wfc.ne_absurd(G, 6, 14, {==}, ht)
    case Bk.Term.Lam{_, _}:
      wfc.ne_absurd(G, 7, 14, {==}, ht)
    case Bk.Term.App{_, _, _}:
      wfc.ne_absurd(G, 8, 14, {==}, ht)
    case Bk.Term.Sig{_, _, _}:
      wfc.ne_absurd(G, 9, 14, {==}, ht)
    case Bk.Term.Tup{_, _, _}:
      wfc.ne_absurd(G, 10, 14, {==}, ht)
    case Bk.Term.Prj{_}:
      wfc.ne_absurd(G, 11, 14, {==}, ht)
    case Bk.Term.Enu{_}:
      wfc.ne_absurd(G, 12, 14, {==}, ht)
    case Bk.Term.Lab{_}:
      wfc.ne_absurd(G, 13, 14, {==}, ht)
    case Bk.Term.Mat{+a, +b, +c}:
      k(a, b, c, {==})
    case Bk.Term.Efq{}:
      wfc.ne_absurd(G, 15, 14, {==}, ht)
    case Bk.Term.Eql{_, _, _}:
      wfc.ne_absurd(G, 16, 14, {==}, ht)
    case Bk.Term.Rfl{}:
      wfc.ne_absurd(G, 17, 14, {==}, ht)
    case Bk.Term.Rwt{_, _, _}:
      wfc.ne_absurd(G, 18, 14, {==}, ht)




def wfc.tri_elim(-A: Data, -B: Data, -C: Data, -G: Type, p: A & (B & C), k: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  match p:
    case Tuple{+a, q}:
      Wk.wk.pair_elim(B, C, G, q, b => c => k(a, b, c))

def wfc.mat_aux_elim(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +h: Bk.Term, +m: Bk.Term, -G: Type,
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


def wfc.bcase(+b: Bool, -A: Type, -G: Type, a: A, t: @+h: {b == True{} : Bool} -> A -> G, f: @+h: {b == False{} : Bool} -> A -> G) -> G:
  match b:
    case True{}:
      t({==}, a)
    case False{}:
      f({==}, a)



# The search loop over a Mat chain (register 11)
# ----------------------------------------------

def wfc.bcase4(+bb: Bool, -A1: Type, -A2: Type, -A3: Type, -A4: Type, -G: Type, a1: A1, a2: A2, a3: A3, a4: A4,
  t: @+h: {bb == True{} : Bool} -> A1 -> A2 -> A3 -> A4 -> G,
  f: @+h: {bb == False{} : Bool} -> A1 -> A2 -> A3 -> A4 -> G) -> G:
  match bb:
    case True{}:
      t({==}, a1, a2, a3, a4)
    case False{}:
      f({==}, a1, a2, a3, a4)

def wfc.if_t(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type, +bb: Bool,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>},
  +ht: {bb == True{} : Bool}, t: Lg.Tot.go(funcs, True{}, y, st, b, K, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.if{c, y, n}, st, b, K, Lg.No):
  +hz = {(%Equal.sym(Bool, bb, True{}, ht) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) : {U32.is_zero(Bool.to_u32(bb)) == False{} : Bool}}
  Wk.wk.tot_if_t(funcs, True{}, c, y, n, st, b, K, Lg.No, Bool.to_u32(bb), he, hz, t)

def wfc.if_f(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type, +bb: Bool,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>},
  +hf: {bb == False{} : Bool}, t: Lg.Tot.go(funcs, True{}, n, st, b, K, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.if{c, y, n}, st, b, K, Lg.No):
  +hz = {(%Equal.sym(Bool, bb, False{}, hf) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) : {U32.is_zero(Bool.to_u32(bb)) == True{} : Bool}}
  Wk.wk.tot_if_f(funcs, True{}, c, y, n, st, b, K, Lg.No, Bool.to_u32(bb), he, hz, t)

# a `when` whose condition is false: nothing runs
def wfc.when_f(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type, +bb: Bool,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>},
  +hf: {bb == False{} : Bool}, q: K(st)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.when(c, y), st, b, K, Lg.No):
  wfc.if_f(funcs, c, y, Cr.Cir.Stmt.nop{}, st, b, K, bb, he, hf, Wk.wk.tot_nop(funcs, True{}, st, b, K, Lg.No, q))

def wfc.ev_tag(+St: Cr.Cir.State, +r: Nat, +c: U32, +tg: U32,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(r), St) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(St, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), St) == Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg))} : Maybe<&2, U32>}:
  Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg), St, Hp.Tg(Lg.St.cells(St), c), tg,
    Wk.wk.eval_tag(True{}, Mc.M.g(r), St, c, hg, hc), {==})

def wfc.ev_tag_lab(+St: Cr.Cir.State, +r: Nat, +c: U32, +tg: U32, +lab: U32,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(r), St) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(St, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(lab))), St) ==
    Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(St), c), lab))} : Maybe<&2, U32>}:
  +b1 = U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg)
  +b2 = U32.is_eq(Hp.Fd(2n, Lg.St.cells(St), c), lab)
  +e1 = wfc.ev_tag(St, r, c, tg, hg, hc)
  +e2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(lab), St, Hp.Fd(2n, Lg.St.cells(St), c), lab,
    Wk.wk.eval_field(True{}, 2n, Mc.M.g(r), St, c, hg, hc), {==})
  +e3 = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(lab)),
    St, Bool.to_u32(b1), Bool.to_u32(b2), e1, e2)
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(lab))), St),
    Some{U32.and(Bool.to_u32(b1), Bool.to_u32(b2))}, Some{Bool.to_u32(b1 && b2)}, e3,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(b1), Bool.to_u32(b2)), Bool.to_u32(b1 && b2), wfc.and_u32(b1, b2)))

def wfc.ev_tag_q(+St: Cr.Cir.State, +r: Nat, +c: U32, +tg: U32,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(r), St) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(St, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0))), St) ==
    Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg) && U32.is_ne(Hp.Qn(Lg.St.cells(St), c), 0))} : Maybe<&2, U32>}:
  +b1 = U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg)
  +b2 = U32.is_ne(Hp.Qn(Lg.St.cells(St), c), 0)
  +e1 = wfc.ev_tag(St, r, c, tg, hg, hc)
  +e2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.q(Mc.M.g(r)), Mc.M.c(0), St, Hp.Qn(Lg.St.cells(St), c), 0,
    Wk.wk.eval_q(True{}, Mc.M.g(r), St, c, hg, hc), {==})
  +e3 = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0)),
    St, Bool.to_u32(b1), Bool.to_u32(b2), e1, e2)
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0))), St),
    Some{U32.and(Bool.to_u32(b1), Bool.to_u32(b2))}, Some{Bool.to_u32(b1 && b2)}, e3,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(b1), Bool.to_u32(b2)), Bool.to_u32(b1 && b2), wfc.and_u32(b1, b2)))

# the name and id facts of a fixed label of the image
def wfc.lab_pair(+x: Hp.Cx, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, i, nm) == True{} : Bool}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, Mc.I.lab(i))) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>} &
  {Hp.Fd(2n, m, Mc.I.lab(i)) == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32}:
  +g = U32.to_nat(Hp.Cx.im(x))
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m, Mc.I.lab(i), Bk.Term.Lab{nm}), hlab)
  +p1 = K.bool.and_l(Hp.Fl(m, Mc.I.lab(i), Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{nm}),
    Hp.ImgOK.within(Hp.V.cells(g, m, Mc.I.lab(i)), x), hat)
  +his = K.bool.and_r(Hp.Fl(m, Mc.I.lab(i), Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{nm}), p1)
  Wk.wk.v_lab_name(g, x, m, Mc.I.lab(i), nm, Wk.wk.v_is_some(Hp.V.tm(g, x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{nm}, his))

def wfc.lab_fd(+x: Hp.Cx, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, i, nm) == True{} : Bool}) ->
  {Hp.Fd(2n, m, Mc.I.lab(i)) == i : U32}:
  Wk.wk.u32_eq_ok(Hp.Fd(2n, m, Mc.I.lab(i)), i,
    K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(i), Bk.Term.Lab{nm}), hlab))

def wfc.lab_name(+x: Hp.Cx, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, i, nm) == True{} : Bool}) ->
  {Hp.V.name(Hp.Cx.ks(x), i) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>}:
  +e = wfc.lab_fd(x, m, i, nm, hlab)
  +h0 = WP.wp.p1({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, Mc.I.lab(i))) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
    {Hp.Fd(2n, m, Mc.I.lab(i)) == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32}, wfc.lab_pair(x, m, i, nm, hlab))
  {(%e : {Hp.V.name(Hp.Cx.ks(x), _) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>}; h0) : {Hp.V.name(Hp.Cx.ks(x), i) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>}}

def wfc.lab_id(+x: Hp.Cx, +m: Cr.Cir.Cells, +i: U32, +nm: List<&2, Word(8n)>,
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, i, nm) == True{} : Bool}) ->
  {i == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32}:
  +e = wfc.lab_fd(x, m, i, nm, hlab)
  +h0 = WP.wp.p2({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, Mc.I.lab(i))) == Some{nm} : Maybe<&2, List<&2, Word(8n)>>},
    {Hp.Fd(2n, m, Mc.I.lab(i)) == Mc.Img.id(Hp.Cx.ks(x), nm, 0) : U32}, wfc.lab_pair(x, m, i, nm, hlab))
  Equal.trans(U32, i, Hp.Fd(2n, m, Mc.I.lab(i)), Mc.Img.id(Hp.Cx.ks(x), nm, 0), Equal.sym(U32, Hp.Fd(2n, m, Mc.I.lab(i)), i, e), h0)

# register 16 is 1: the general path does not run
def wfc.skip_u(+funcs: List<&2, Cr.Cir.Func>, +St: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), St) == Some{1} : Maybe<&2, U32>}, q: K(St)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), St, b, K, Lg.No):
  +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(16n), Mc.M.c(0), St, 1, 0, hg, {==})
  WP.wp.tot_then_nop(funcs, True{}, WP.wp.prj_when_u(), St, b, K,
    wfc.when_f(funcs, Mc.M.eq(Mc.M.g(16n), Mc.M.c(0)), WP.wp.prj_do_u(), St, b, K, False{}, he, {==}, q))

# a smaller IH from a larger one
def wfc.ih_down(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +big: Bk.Term, +sm: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, big),
  +hle: N.Le(Pg.Term.size(sm), Pg.Term.size(big))) -> Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, sm):
  s1 => hl => ih(s1, Wk.wk.nat_lt_of_le_succ(Pg.Term.size(s1), Pg.Term.size(big),
    N.le_trans(1n+Pg.Term.size(s1), Pg.Term.size(sm), Pg.Term.size(big), Wk.wk.nat_le_succ_of_lt(Pg.Term.size(s1), Pg.Term.size(sm), hl), hle)))

def wfc.hn_mono(+a: Nat, +s1: Nat, +s2: Nat, +p: Nat, +n: Nat, +hle: N.Le(s1, s2),
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, s2), p)), 2n+n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, s1), p)), 2n+n) == True{} : Bool}:
  +hA = Wk.wk.nat_mul_le_r(2n, s1, s2, hle)
  +hB = N.add_mono(Nat.mul(2n, s1), Nat.mul(2n, s2), p, p, hA, N.le_refl(p))
  +hC = Wk.wk.nat_add_le_r(a, Nat.add(Nat.mul(2n, s1), p), Nat.add(Nat.mul(2n, s2), p), hB)
  Wk.wk.fromT(Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, s1), p)), 2n+n),
    N.le_trans(Nat.add(a, Nat.add(Nat.mul(2n, s1), p)), Nat.add(a, Nat.add(Nat.mul(2n, s2), p)), 2n+n, hC,
      N.toLe(Nat.add(a, Nat.add(Nat.mul(2n, s2), p)), 2n+n, hn)))

def wfc.cond_w() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.ne(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())))

def wfc.body_w() -> Cr.Cir.Stmt:
  Mc.M.set(11n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(11n))))

def wfc.and0l(b: Bool) -> {U32.and(0, Bool.to_u32(b)) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a cell whose term's former is not a Mat has no Mat tag
def wfc.tg_ne(+m: U32, +v: U32, +htg: {Hp.V.tag.of(m) == v : U32},
  +hne: {U32.is_eq(v, 14) == False{} : Bool}) ->
  {U32.is_eq(m, 14) == False{} : Bool}:
  K.bool.case(U32.is_le(19, m) && U32.is_le(m, 22),
    {U32.is_eq(m, 14) == False{} : Bool},
    ht => (
      +h19 = K.bool.and_l(U32.is_le(19, m), U32.is_le(m, 22), ht)
      K.bool.case(U32.is_eq(m, 14), {U32.is_eq(m, 14) == False{} : Bool},
        hm => (
          +em = Wk.wk.u32_eq_ok(m, 14, hm)
          +enm = Equal.cong(U32, Nat, z => U32.to_nat(z), m, 14, em)
          +hle = Z.le.of(19, m, h19)
          +hle14 = N.le_rw_r(19n, U32.to_nat(m), 14n, enm, hle)
          +h15 = N.le_trans(15n, 19n, 14n, N.toLe(15n, 19n, {==}), hle14)
          Empty.absurd({U32.is_eq(m, 14) == False{} : Bool}, N.not_succ_le(14n, h15))),
        hf => hf)),
    hf => (
      +etm = Equal.cong(Bool, U32, z => Bool.pick(U32, z, 10, m),
        U32.is_le(19, m) && U32.is_le(m, 22), False{}, hf)
      +emv = Equal.trans(U32, m, Hp.V.tag.of(m), v, Equal.sym(U32, Hp.V.tag.of(m), m, etm), htg)
      Equal.trans(Bool, U32.is_eq(m, 14), U32.is_eq(v, 14), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 14), m, v, emv), hne)))

def wfc.tag_ne(+x: Hp.Cx, +s: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hne: {U32.is_eq(Hp.V.tag(t), 14) == False{} : Bool}) ->
  {U32.is_eq(Hp.Tg(Lg.St.cells(s), c), 14) == False{} : Bool}:
  +et = Wk.wk.v_is_some(Hp.V.at(x, s, c, 0n), t, hat)
  +ht = Hp.view.tag(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), c, 0n, t, et)
  wfc.tg_ne(Hp.Tg(Lg.St.cells(s), c), Hp.V.tag(t), ht, hne)

def wfc.name_sym(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>) -> {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool}:
  K.bool.case(Sd.Name.is_eq(a, b), {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool},
    ht => (
      +eab = Wk.wk.name_eq_ok(a, b, ht)
      %eab : {Sd.Name.is_eq(a, _) == Sd.Name.is_eq(_, a) : Bool}
      {==}),
    hf => K.bool.case(Sd.Name.is_eq(b, a), {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool},
      ht2 => (
        +eba = Wk.wk.name_eq_ok(b, a, ht2)
        +hf2 = {(%eba : {Sd.Name.is_eq(a, _) == False{} : Bool}; hf) : {Sd.Name.is_eq(a, a) == False{} : Bool}}
        K.bool.tf2({Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool}, Sd.Name.is_eq(a, a), Wk.wk.name_eq_refl(a), hf2)),
      hf2 => Equal.trans(Bool, Sd.Name.is_eq(a, b), False{}, Sd.Name.is_eq(b, a), hf, Equal.sym(Bool, Sd.Name.is_eq(b, a), False{}, hf2))))

# the mat's label is con: the name test, as Eval writes it (the argument's label first)
def wfc.mat_con(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +id: U32, +k0: List<&2, Word(8n)>,
  +etm: {Hp.V.tm(g, x, m, tc, 0n) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>},
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, id, k0) == True{} : Bool}) ->
  {U32.is_eq(Hp.Fd(2n, m, tc), id) == Sd.Name.is_eq(k0, k) : Bool}:
  Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, tc), id), Sd.Name.is_eq(k, k0), Sd.Name.is_eq(k0, k),
    Wk.wk.mat_name_eq_const(g, x, m, tc, k, h, ml, id, k0, etm, hlab), wfc.name_sym(k, k0))

# the image's labels from the heap invariant's Fix
def wfc.lab_con(+x: Hp.Cx, +s: Cr.Cir.State, +hfix: {Hp.Fix(x, s) == True{} : Bool}) ->
  {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Mc.N.con(), Pg.Program.name.con()) == True{} : Bool}:
  Wk.wk.fix_lab_con(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Wk.wk.imgok_fixed(x, Lg.St.cells(s), Wk.wk.fix_imgok(x, s, hfix)))

def wfc.lab_unit(+x: Hp.Cx, +s: Cr.Cir.State, +hfix: {Hp.Fix(x, s) == True{} : Bool}) ->
  {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Mc.N.unit(), Pg.Program.name.unit()) == True{} : Bool}:
  Wk.wk.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Wk.wk.imgok_fixed(x, Lg.St.cells(s), Wk.wk.fix_imgok(x, s, hfix)))

def wfc.sz_mat_m(+kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term) ->
  {Nat.is_le(Pg.Term.size(mm), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})) == True{} : Bool}:
  Wk.wk.fromT(Nat.is_le(Pg.Term.size(mm), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})),
    N.le_succ(Pg.Term.size(mm), Nat.add(Pg.Term.size(hh), Pg.Term.size(mm)), N.le_add_l(Pg.Term.size(hh), Pg.Term.size(mm))))

# the loop of the con fast path: its end, at a term that is no Mat
def wfc.loop_exit(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +b12: U32, +b13: U32, +b14: U32, +tg: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +h0: Bk.Term, +c0: U32,
  +hne: {U32.is_eq(Hp.V.tag(h0), 14) == False{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), h0) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  k1: @+c1: U32 -> @+h1: Bk.Term ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
    @+ew: {A.AM.walk(ds, h0, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
      A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(h0)) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0]), b, Kw, Lg.No):
  match s:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(s0, RS)
      +hic = Wk.wk.fix_is_cell_img(x, s0, c0, hfix, himg)
      +hic2 = WP.wp.cell_wr(s0, RS, c0, hic)
      +eg11 = Wk.wk.wr_g(True{}, s0, RS, 11n)
      +et = Wk.wk.eval_tag(True{}, Mc.M.g(11n), st, c0, eg11, hic2)
      +ef2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(11n), st, c0, eg11, hic2)
      +tg0 = Hp.Tg(cells, c0)
      +f20 = Hp.Fd(2n, cells, c0)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), st, tg0, 14, et, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con()), st, f20, 2, ef2, {==})
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())),
        Mc.M.ne(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())), st,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg0, 14), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, f20, 2), ha, hb)
      +etg = wfc.tag_ne(x, s0, c0, h0, hat, hne)
      +hz = {(%Equal.sym(Bool, U32.is_eq(tg0, 14), False{}, etg) :
          {U32.is_zero(U32.and(Bool.to_u32(_), Bool.to_u32(U32.is_ne(f20, 2)))) == True{} : Bool};
          (%Equal.sym(U32, U32.and(0, Bool.to_u32(U32.is_ne(f20, 2))), 0, wfc.and0l(U32.is_ne(f20, 2))) :
            {U32.is_zero(_) == True{} : Bool}; {==})) :
        {U32.is_zero(U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, 2)))) == True{} : Bool}}
      Lg.tot.while.done.go(funcs, True{}, wfc.cond_w(), wfc.body_w(), st, b, Kw, Lg.No,
        U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, 2))), he, hz,
        k1(c0, h0, himg, hat, hwin, {==}, Wk.wk.nat_le_refl(Pg.Term.size(h0))))

# the loop at a Mat: a hit of con ends it; else it goes on to the other case
def wfc.loop_hit(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +b12: U32, +b13: U32, +b14: U32, +tg: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +c0: U32,
  +ehit: {Sd.Name.is_eq(Pg.Program.name.con(), kn) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), Bk.Term.Mat{kn, hh, mm}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  k1: @+c1: U32 -> @+h1: Bk.Term ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Mat{kn, hh, mm}, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
      A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0]), b, Kw, Lg.No):
  match s:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(s0, RS)
      +tm = {Bk.Term.Mat{kn, hh, mm} : Bk.Term}
      +hic = Wk.wk.fix_is_cell_img(x, s0, c0, hfix, himg)
      +hic2 = WP.wp.cell_wr(s0, RS, c0, hic)
      +eg11 = Wk.wk.wr_g(True{}, s0, RS, 11n)
      +et = Wk.wk.eval_tag(True{}, Mc.M.g(11n), st, c0, eg11, hic2)
      +ef2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(11n), st, c0, eg11, hic2)
      +tg0 = Hp.Tg(cells, c0)
      +f20 = Hp.Fd(2n, cells, c0)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), st, tg0, 14, et, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con()), st, f20, 2, ef2, {==})
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())),
        Mc.M.ne(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())), st,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg0, 14), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, f20, 2), ha, hb)
      +etm = Wk.wk.v_is_some(Hp.V.at(x, s0, c0, 0n), tm, hat)
      +etg14 = Wk.wk.tag_of(x, s0, c0, tm, 14, {==}, hat, {==})
      +etgb = {(%Equal.sym(U32, tg0, 14, etg14) : {U32.is_eq(_, 14) == True{} : Bool}; {==}) : {U32.is_eq(tg0, 14) == True{} : Bool}}
      +enm = wfc.mat_con(U32.to_nat(next), x, cells, c0, kn, hh, mm, Mc.N.con(), Pg.Program.name.con(), etm, wfc.lab_con(x, s0, hfix))
      +enm2 = Equal.trans(Bool, U32.is_eq(f20, 2), Sd.Name.is_eq(Pg.Program.name.con(), kn), True{}, enm, ehit)
      +hz = {(%Equal.sym(Bool, U32.is_eq(tg0, 14), True{}, etgb) :
          {U32.is_zero(U32.and(Bool.to_u32(_), Bool.to_u32(Bool.not(U32.is_eq(f20, 2))))) == True{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(f20, 2), True{}, enm2) :
            {U32.is_zero(U32.and(1, Bool.to_u32(Bool.not(_)))) == True{} : Bool}; {==})) :
        {U32.is_zero(U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(Bool.not(U32.is_eq(f20, 2))))) == True{} : Bool}}
      Lg.tot.while.done.go(funcs, True{}, wfc.cond_w(), wfc.body_w(), st, b, Kw, Lg.No,
        U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, 2))), he, hz,
        k1(c0, tm, himg, hat, hwin, {==}, Wk.wk.nat_le_refl(Pg.Term.size(tm))))

def wfc.loop_step(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +b12: U32, +b13: U32, +b14: U32, +tg: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +c0: U32,
  +ehit: {Sd.Name.is_eq(Pg.Program.name.con(), kn) == False{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), Bk.Term.Mat{kn, hh, mm}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  k1: @+c1: U32 -> @+h1: Bk.Term ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Mat{kn, hh, mm}, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
      A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0])),
  krec: @+cm: U32 ->
    @+himgm: {Hp.V.img(x, Lg.St.cells(s), cm) == True{} : Bool} ->
    @+hatm: {Hp.V.is(Hp.V.at(x, s, cm, 0n), mm) == True{} : Bool} ->
    @+hwinm: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cm), x) == True{} : Bool} ->
    (@+c1: U32 -> @+h1: Bk.Term ->
      @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
      @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
      @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
      @+ew: {A.AM.walk(ds, mm, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
        A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
      @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(mm)) == True{} : Bool} ->
      Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0]))) ->
    Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
      Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, cm, b12, b13, b14, tg, 0]), b, Kw, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0]), b, Kw, Lg.No):
  match s:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(s0, RS)
      +tm = {Bk.Term.Mat{kn, hh, mm} : Bk.Term}
      +hic = Wk.wk.fix_is_cell_img(x, s0, c0, hfix, himg)
      +hic2 = WP.wp.cell_wr(s0, RS, c0, hic)
      +eg11 = Wk.wk.wr_g(True{}, s0, RS, 11n)
      +et = Wk.wk.eval_tag(True{}, Mc.M.g(11n), st, c0, eg11, hic2)
      +ef2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(11n), st, c0, eg11, hic2)
      +tg0 = Hp.Tg(cells, c0)
      +f20 = Hp.Fd(2n, cells, c0)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), st, tg0, 14, et, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con()), st, f20, 2, ef2, {==})
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())),
        Mc.M.ne(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())), st,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg0, 14), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, f20, 2), ha, hb)
      +etm = Wk.wk.v_is_some(Hp.V.at(x, s0, c0, 0n), tm, hat)
      +etg14 = Wk.wk.tag_of(x, s0, c0, tm, 14, {==}, hat, {==})
      +etgb = {(%Equal.sym(U32, tg0, 14, etg14) : {U32.is_eq(_, 14) == True{} : Bool}; {==}) : {U32.is_eq(tg0, 14) == True{} : Bool}}
      +enm = wfc.mat_con(U32.to_nat(next), x, cells, c0, kn, hh, mm, Mc.N.con(), Pg.Program.name.con(), etm, wfc.lab_con(x, s0, hfix))
      +enm2 = Equal.trans(Bool, U32.is_eq(f20, 2), Sd.Name.is_eq(Pg.Program.name.con(), kn), False{}, enm, ehit)
      +hnz = {(%Equal.sym(Bool, U32.is_eq(tg0, 14), True{}, etgb) :
          {U32.is_zero(U32.and(Bool.to_u32(_), Bool.to_u32(Bool.not(U32.is_eq(f20, 2))))) == False{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(f20, 2), False{}, enm2) :
            {U32.is_zero(U32.and(1, Bool.to_u32(Bool.not(_)))) == False{} : Bool}; {==})) :
        {U32.is_zero(U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(Bool.not(U32.is_eq(f20, 2))))) == False{} : Bool}}
      haux = Wk.wk.img_mat_aux(x, s0, c0, kn, hh, mm, h307, himg, hat, hwin, etg14)
      +p = Hp.Fd(3n, cells, c0)
      +cm = Hp.Fd(3n, cells, p)
      -IP = {Hp.V.img(x, cells, p) == True{} : Bool}
      -IH2 = {Hp.V.img(x, cells, Hp.Fd(2n, cells, p)) == True{} : Bool} &
        ({Hp.V.is(Hp.V.at(x, s0, Hp.Fd(2n, cells, p), 0n), hh) == True{} : Bool} &
         {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, p)), x) == True{} : Bool})
      -IM = {Hp.V.img(x, cells, cm) == True{} : Bool}
      -AM = {Hp.V.is(Hp.V.at(x, s0, cm, 0n), mm) == True{} : Bool}
      -WM = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, cm), x) == True{} : Bool}
      -G = {Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()), st, b, Kw, Lg.No) : Type}
      Wk.wk.pair_t_elim(IP, IH2 & (IM & (AM & WM)), G, haux, himgp => hrest =>
        Wk.wk.pair_tt_elim(IH2, IM & (AM & WM), G, hrest, hh2 => hmw =>
          Wk.wk.pair_t_elim(IM, AM & WM, G, hmw, himgm => haw =>
            Wk.wk.pair_t_elim(AM, WM, G, haw, hatm => hwinm => (
            +hicp = WP.wp.cell_wr(s0, RS, p, Wk.wk.fix_is_cell_img(x, s0, p, hfix, himgp))
            +ef3 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(11n), st, c0, eg11, hic2)
            +ef33 = Wk.wk.eval_field(True{}, 3n, Mc.M.f(3n, Mc.M.g(11n)), st, p, ef3, hicp)
            +ag0 = {A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}} : A.Ag}
            +estep = {(%Equal.sym(Bool, El.Quan.live(q), True{}, hq) :
                {A.AM.walk.if(_, A.AM.walk.pick(Sd.Name.is_eq(Pg.Program.name.con(), kn), A.AM.walk(ds, hh, e, ys),
                  A.AM.walk(ds, mm, e, Con{ag0, ys}))) == A.AM.walk(ds, mm, e, Con{ag0, ys}) : A.AW};
                (%Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.con(), kn), False{}, ehit) :
                  {A.AM.walk.if(True{}, A.AM.walk.pick(_, A.AM.walk(ds, hh, e, ys),
                    A.AM.walk(ds, mm, e, Con{ag0, ys}))) == A.AM.walk(ds, mm, e, Con{ag0, ys}) : A.AW}; {==})) :
              {A.AM.walk(ds, tm, e, Con{ag0, ys}) == A.AM.walk(ds, mm, e, Con{ag0, ys}) : A.AW}}
            +hszm = wfc.sz_mat_m(kn, hh, mm)
            -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()), z, b, Kw, Lg.No) : Cr.Cir.State -> Type}
            tnext = krec(cm, himgm, hatm, hwinm,
              c1 => h1 => hi1 => ha1 => hw1 => ew1 => hs1 =>
                k1(c1, h1, hi1, ha1, hw1,
                  Equal.trans(A.AW, A.AM.walk(ds, tm, e, Con{ag0, ys}), A.AM.walk(ds, mm, e, Con{ag0, ys}), A.AM.walk(ds, h1, e, Con{ag0, ys}), estep, ew1),
                  Wk.wk.nat_le_trans(Pg.Term.size(h1), Pg.Term.size(mm), Pg.Term.size(tm), hs1, hszm)))
            Lg.tot.while.step.go(funcs, True{}, wfc.cond_w(), wfc.body_w(), st, b, Kw, Lg.No,
              U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, 2))), he, hnz,
              Wk.wk.set_wr1(funcs, True{}, 11n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(11n))), s0, RS, b, QW, cm, ef33, {==}, tnext)))))))

def wfc.loop_mat(hit: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +b12: U32, +b13: U32, +b14: U32, +tg: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +c0: U32,
  +ehit: {Sd.Name.is_eq(Pg.Program.name.con(), kn) == hit : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), Bk.Term.Mat{kn, hh, mm}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  k1: @+c1: U32 -> @+h1: Bk.Term ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Mat{kn, hh, mm}, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
      A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0])),
  krec: @+cm: U32 ->
    @+himgm: {Hp.V.img(x, Lg.St.cells(s), cm) == True{} : Bool} ->
    @+hatm: {Hp.V.is(Hp.V.at(x, s, cm, 0n), mm) == True{} : Bool} ->
    @+hwinm: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cm), x) == True{} : Bool} ->
    (@+c1: U32 -> @+h1: Bk.Term ->
      @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
      @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
      @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
      @+ew: {A.AM.walk(ds, mm, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
        A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
      @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(mm)) == True{} : Bool} ->
      Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0]))) ->
    Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
      Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, cm, b12, b13, b14, tg, 0]), b, Kw, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0]), b, Kw, Lg.No):
  match hit:
    case True{}:
      wfc.loop_hit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys,
        hq, h307, hfix, kn, hh, mm, c0, ehit, himg, hat, hwin, k1)
    case False{}:
      wfc.loop_step(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys,
        hq, h307, hfix, kn, hh, mm, c0, ehit, himg, hat, hwin, k1, krec)

# the loop of the con fast path, by the term of register 11
def wfc.loop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +b12: U32, +b13: U32, +b14: U32, +tg: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  h0: Bk.Term, +c0: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), h0) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  k1: @+c1: U32 -> @+h1: Bk.Term ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
    @+ew: {A.AM.walk(ds, h0, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
      A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(h0)) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0]), b, Kw, Lg.No):
  match h0:
    case Bk.Term.Mat{+kn, +hh, +mm}:
      wfc.loop_mat(Sd.Name.is_eq(Pg.Program.name.con(), kn), funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg,
        ds, e, q, kk, ys, hq, h307, hfix, kn, hh, mm, c0, {==}, himg, hat, hwin, k1,
        cm => hi => ha => hw => k1m => wfc.loop(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg,
          ds, e, q, kk, ys, hq, h307, hfix, mm, cm, hi, ha, hw, k1m))
    case Bk.Term.Var{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Var{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Ref{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Ref{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Ann{+a1, +a2}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Ann{a1, a2}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Let{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Let{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Typ{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Typ{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Min{+a1, +a2}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Min{a1, a2}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.All{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.All{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Lam{+a1, +a2}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Lam{a1, a2}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.App{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.App{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Sig{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Sig{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Tup{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Tup{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Prj{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Prj{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Enu{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Enu{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Lab{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Lab{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Efq{}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Efq{}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Eql{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Eql{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Rfl{}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Rfl{}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Rwt{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Rwt{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)

# a new argument cell whose header hd only has the tag, quantity and flags
# of an argument (h.arg for any such header)
def wfc.h_arg_chs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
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

def wfc.h_arg_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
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

def wfc.h_arg_hd(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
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
          +hchs2 = wfc.h_arg_chs(x, st, L, rs, fs, chs, r, q, k, t, c, ln, as, hd, hroom, hrlt, hroom2, hgo, hchs, hin_chs, hin_vc, hheld_c, ef1_n, ef2_n, etg_n, eqn_n, ekn_n, hns_n)
          +hchs_all = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
          +ec_vc = RP.pr.fresh_vcells_eq(x, st, L, r, v, c, 0n, t, hroom, hvis_c, hin_vc)
          +erc2 = RP.pr.fresh_rts_cells(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs)
          +efrc2 = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
            Hp.Frs.cells(fs, st2, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())),
            Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            RP.pr.fresh_frs_cells(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), held1, hroom, hgo, hfrs_go, hin_frs))
          +echc_old = RP.pr.fresh_chs_cells(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, held1, hroom, hgo, hchs_all, hin_chs)
          +hcov2 = wfc.h_arg_cov(x, st, L, rs, fs, chs, r, q, k, t, c, ln, as, hd, hroom, hclo, hgo, hstat, hin_vc, hin_rs, hin_frs, hin_chs, ef1_n, hns_n, hnb_n, eptrs, ec_vc, erc2, efrc2, echc_old)
          RP.pr.mk_h(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2, hcov2))))

# the continuations of the con fast path
def wfc.F(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool,
  +ax: Bk.Term, +rest: List<&2, A.Ag>) -> Cr.Cir.State -> Type:
  s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
    s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No)

def wfc.K4(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool,
  +ax: Bk.Term, +rest: List<&2, A.Ag>) -> Cr.Cir.State -> Type:
  s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    wfc.F(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No)

# the statements after the loop
def wfc.c_hit() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())))

def wfc.c1() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.inc(11n),
    Mc.M.inc(12n),
    Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)),
    Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(12n), Mc.M.c(0)},
    Mc.M.set(2n, Mc.M.g(10n)),
    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))),
    Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n))))),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

def wfc.c2() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.inc(11n),
    Mc.M.inc(12n),
    Mc.M.set(15n, Mc.M.f(0n, Mc.M.g(5n))),
    Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.f(1n, Mc.M.g(5n)), Mc.M.c(Mc.I.lab(Mc.N.unit())), Mc.M.c(0)},
    Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.g(10n), Mc.M.g(12n), Mc.M.c(0)},
    Mc.M.set(1n, Mc.M.g(10n)),
    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)),
    Mc.M.set(2n, Mc.M.g(5n)),
    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
    Mc.M.set(0n, Mc.M.g(14n)),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

def wfc.c3() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.inc(11n),
    Mc.M.inc(12n),
    Mc.M.make(14n, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.data()))),
      Mc.M.shl(Mc.M.fv(Mc.M.g(12n)), Mc.M.c(13))), Mc.M.g(12n), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
    Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)},
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(14n)),
    Mc.M.set(1n, Mc.M.g(10n)),
    Mc.M.set(0n, Mc.M.g(13n)),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

def wfc.lam13() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(13n)), Mc.M.c(Mc.T.lam())),
    Mc.M.and(Mc.M.ne(Mc.M.q(Mc.M.g(13n)), Mc.M.c(0)),
      Mc.M.or(Mc.M.ne(Mc.M.q(Mc.M.g(13n)), Mc.M.c(2)), Mc.M.flag(Mc.M.g(11n), Mc.F.data()))))

def wfc.lam14() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.lam())),
    Mc.M.and(Mc.M.ne(Mc.M.q(Mc.M.g(14n)), Mc.M.c(0)),
      Mc.M.or(Mc.M.ne(Mc.M.q(Mc.M.g(14n)), Mc.M.c(2)), Mc.M.flag(Mc.M.g(12n), Mc.F.data()))))

def wfc.matu() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(14n))), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(14n))), Mc.M.c(Mc.N.unit())))

def wfc.z16() -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.g(16n), Mc.M.c(0))

def wfc.a14() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(14n, Mc.M.f(2n, Mc.M.g(14n))),
    Mc.M.when(wfc.lam14(), Mc.M.when(wfc.matu(), wfc.c1())),
    Mc.M.when(wfc.z16(), wfc.c2())])

def wfc.a13() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(14n, Mc.M.f(2n, Mc.M.g(13n))),
    Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.prj())), wfc.a14())])

def wfc.prj_do() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(12n))),
    Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(6n))),
    Mc.M.set(12n, Mc.M.f(3n, Mc.M.g(6n))),
    Mc.M.when(wfc.lam13(), wfc.a13()),
    Mc.M.when(wfc.z16(), wfc.c3())])

def wfc.hit_do() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(11n)))),
    Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.prj())), wfc.prj_do())])

def wfc.con_eq() -> {Mc.Fn.walk.prj.con() == Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(0n))), Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Mc.M.when(wfc.c_hit(), wfc.hit_do())]) : Cr.Cir.Stmt}:
  {==}

# a when whose condition is 0, then nothing
def wfc.when_skip(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, +v: U32, +he: {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool}, q: Q(st)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(c, y), Cr.Cir.Stmt.nop{}}, st, b, Q, Lg.No):
  Lg.tot.seq.go(funcs, True{}, Mc.M.when(c, y), Cr.Cir.Stmt.nop{}, st, b, Q, Lg.No,
    Wk.wk.tot_if_f(funcs, True{}, c, y, Cr.Cir.Stmt.nop{}, st, b, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, b, Q, Lg.No), Lg.No,
      v, he, hz,
      Wk.wk.tot_nop(funcs, True{}, st, b, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, b, Q, Lg.No), Lg.No,
        Wk.wk.tot_nop(funcs, True{}, st, b, Q, Lg.No, q))))

# the skips after a case: r16 is 1, so the later cases do not run
def wfc.sk_c3(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), s) == Some{1} : Maybe<&2, U32>}, q: K(s)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, s, b, K, Lg.No):
  wfc.when_skip(funcs, wfc.z16(), wfc.c3(), s, b, K, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 1, 0), Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(16n), Mc.M.c(0), s, 1, 0, hg, {==}), {==}, q)

def wfc.sk_c2(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), s) == Some{1} : Maybe<&2, U32>}, q: K(s)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, s, b, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, b, K, Lg.No), Lg.No):
  Wk.wk.tot_nop(funcs, True{}, s, b, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, b, K, Lg.No), Lg.No, wfc.sk_c3(funcs, s, b, K, hg, q))

def wfc.sk_c1(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), s) == Some{1} : Maybe<&2, U32>}, q: K(s)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c2()), Cr.Cir.Stmt.nop{}}, s, b,
    z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, b, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, b, K, Lg.No), Lg.No), Lg.No):
  wfc.when_skip(funcs, wfc.z16(), wfc.c2(), s, b, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, b, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, b, K, Lg.No), Lg.No),
    Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 1, 0), Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(16n), Mc.M.c(0), s, 1, 0, hg, {==}), {==}, wfc.sk_c2(funcs, s, b, K, hg, q))

# a field read of a register's cell, under any registers
def wfc.ef(s: Cr.Cir.State, +RS: List<&2, U32>, +k: Nat, +ec: Cr.Cir.Expr, +c: U32,
  +he: {Cr.Cir.eval.in(True{}, ec, Wk.wk.with_regs(s, RS)) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(s, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.field{k, ec}, Wk.wk.with_regs(s, RS)) == Some{Hp.Fd(k, Lg.St.cells(s), c)} : Maybe<&2, U32>}:
  match s:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Wk.wk.eval_field(True{}, k, ec, Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn}, c, he, hi)

def wfc.etg(s: Cr.Cir.State, +RS: List<&2, U32>, +ec: Cr.Cir.Expr, +c: U32,
  +he: {Cr.Cir.eval.in(True{}, ec, Wk.wk.with_regs(s, RS)) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(s, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.tag(ec), Wk.wk.with_regs(s, RS)) == Some{Hp.Tg(Lg.St.cells(s), c)} : Maybe<&2, U32>}:
  match s:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Wk.wk.eval_tag(True{}, ec, Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn}, c, he, hi)

def wfc.and_b(a: Bool, b: Bool) -> {U32.and(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(a && b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the eval of the hit condition: the tag and the label of register 11's cell
def wfc.ev_hit(+M: Cr.Cir.State, +RS: List<&2, U32>, +c1: U32,
  +e11: {Cr.Cir.eval.in(True{}, Mc.M.g(11n), Wk.wk.with_regs(M, RS)) == Some{c1} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(M, c1) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, wfc.c_hit(), Wk.wk.with_regs(M, RS)) ==
    Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(M), c1), 14) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(M), c1), 2))} : Maybe<&2, U32>}:
  +tg1 = Hp.Tg(Lg.St.cells(M), c1)
  +f21 = Hp.Fd(2n, Lg.St.cells(M), c1)
  +st = Wk.wk.with_regs(M, RS)
  +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), st, tg1, 14, wfc.etg(M, RS, Mc.M.g(11n), c1, e11, hi), {==})
  +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con()), st, f21, 2, wfc.ef(M, RS, 2n, Mc.M.g(11n), c1, e11, hi), {==})
  +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())),
    Mc.M.eq(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())), st,
    Bool.to_u32(U32.is_eq(tg1, 14)), Bool.to_u32(U32.is_eq(f21, 2)), ha, hb)
  %wfc.and_b(U32.is_eq(tg1, 14), U32.is_eq(f21, 2)) : {Cr.Cir.eval.in(True{}, wfc.c_hit(), st) == Some{_} : Maybe<&2, U32>}
  he

# a miss of the fast path: the general path (registers 11 and 12 any)
def wfc.miss(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, c2, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N),
    wfc.F(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  WP.wp.prj_general(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e,
    b8, b9, b10, c1, c2, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)

# the end of the fast path at a miss of the hit condition
def wfc.after_no(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +b12: U32, +b13: U32, +b14: U32,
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
  +v: U32, +he: {Cr.Cir.eval.in(True{}, wfc.c_hit(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0])) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.c_hit(), wfc.hit_do()), Cr.Cir.Stmt.nop{}},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  wfc.when_skip(R.Funcs(extra), wfc.c_hit(), wfc.hit_do(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), v, he, hz,
    wfc.miss(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF))

def wfc.sz_mat_h(+kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +h: Bk.Term,
  +hle: {Nat.is_le(Pg.Term.size(Bk.Term.Mat{kn, hh, mm}), Pg.Term.size(h)) == True{} : Bool}) ->
  {Nat.is_le(2n+Pg.Term.size(hh), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}:
  Wk.wk.fromT(Nat.is_le(2n+Pg.Term.size(hh), Pg.Term.size(Bk.Term.Prj{h})),
    N.le_trans(1n+Pg.Term.size(hh), 1n+Nat.add(Pg.Term.size(hh), Pg.Term.size(mm)), Pg.Term.size(h),
      N.le_add_r(Pg.Term.size(hh), Pg.Term.size(mm)), N.toLe(Pg.Term.size(Bk.Term.Mat{kn, hh, mm}), Pg.Term.size(h), hle)))

def wfc.pair_go(-A: Type, -B: Type, -G: Type, p: A & B, k: A -> B -> G) -> G:
  match p:
    case Tuple{a, b}:
      k(a, b)

def wfc.or_u32(a: Bool, b: Bool) -> {U32.or(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(a || b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def wfc.ev_rw(+ex: Cr.Cir.Expr, +St: Cr.Cir.State, +v1: U32, +v2: U32,
  +he: {Cr.Cir.eval.in(True{}, ex, St) == Some{v1} : Maybe<&2, U32>}, +eq: {v1 == v2 : U32}) ->
  {Cr.Cir.eval.in(True{}, ex, St) == Some{v2} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, ex, St), Some{v1}, Some{v2}, he,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, v1, v2, eq))

# the LAM test of the fast path, on the cell c (a λ that binds) and the data flag of d
def wfc.lb(+m: Cr.Cir.Cells, +c: U32, +d: U32) -> Bool:
  U32.is_eq(Hp.Tg(m, c), Mc.T.lam()) && (U32.is_ne(Hp.Qn(m, c), 0) && (U32.is_ne(Hp.Qn(m, c), 2) || Hp.Fl(m, d, Mc.F.data())))

def wfc.ev_lam(+St: Cr.Cir.State, +ra: Nat, +rb: Nat, +c: U32, +d: U32,
  +hga: {Cr.Cir.eval.in(True{}, Mc.M.g(ra), St) == Some{c} : Maybe<&2, U32>},
  +hgb: {Cr.Cir.eval.in(True{}, Mc.M.g(rb), St) == Some{d} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(St, c) == True{} : Bool},
  +hd: {Lg.St.is_cell(St, d) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ra)), Mc.M.c(Mc.T.lam())),
    Mc.M.and(Mc.M.ne(Mc.M.q(Mc.M.g(ra)), Mc.M.c(0)),
      Mc.M.or(Mc.M.ne(Mc.M.q(Mc.M.g(ra)), Mc.M.c(2)), Mc.M.flag(Mc.M.g(rb), Mc.F.data())))), St) ==
    Some{Bool.to_u32(wfc.lb(Lg.St.cells(St), c, d))} : Maybe<&2, U32>}:
  +m = Lg.St.cells(St)
  +b1 = U32.is_eq(Hp.Tg(m, c), Mc.T.lam())
  +b2 = U32.is_ne(Hp.Qn(m, c), 0)
  +b3 = U32.is_ne(Hp.Qn(m, c), 2)
  +b4 = Hp.Fl(m, d, Mc.F.data())
  +X3 = Mc.M.ne(Mc.M.q(Mc.M.g(ra)), Mc.M.c(2))
  +X4 = Mc.M.flag(Mc.M.g(rb), Mc.F.data())
  +X2 = Mc.M.ne(Mc.M.q(Mc.M.g(ra)), Mc.M.c(0))
  +X1 = Mc.M.eq(Mc.M.tag(Mc.M.g(ra)), Mc.M.c(Mc.T.lam()))
  +eqq = Wk.wk.eval_q(True{}, Mc.M.g(ra), St, c, hga, hc)
  +e1 = wfc.ev_tag(St, ra, c, Mc.T.lam(), hga, hc)
  +e2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.q(Mc.M.g(ra)), Mc.M.c(0), St, Hp.Qn(m, c), 0, eqq, {==})
  +e3 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.q(Mc.M.g(ra)), Mc.M.c(2), St, Hp.Qn(m, c), 2, eqq, {==})
  +e4 = Wk.wk.eval_flag(True{}, Mc.M.g(rb), Mc.F.data(), St, d, hgb, hd)
  +e34 = wfc.ev_rw(Mc.M.or(X3, X4), St, U32.or(Bool.to_u32(b3), Bool.to_u32(b4)), Bool.to_u32(b3 || b4),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, X3, X4, St, Bool.to_u32(b3), Bool.to_u32(b4), e3, e4), wfc.or_u32(b3, b4))
  +e234 = wfc.ev_rw(Mc.M.and(X2, Mc.M.or(X3, X4)), St, U32.and(Bool.to_u32(b2), Bool.to_u32(b3 || b4)), Bool.to_u32(b2 && (b3 || b4)),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, X2, Mc.M.or(X3, X4), St, Bool.to_u32(b2), Bool.to_u32(b3 || b4), e2, e34), wfc.and_u32(b2, b3 || b4))
  wfc.ev_rw(Mc.M.and(X1, Mc.M.and(X2, Mc.M.or(X3, X4))), St, U32.and(Bool.to_u32(b1), Bool.to_u32(b2 && (b3 || b4))), Bool.to_u32(b1 && (b2 && (b3 || b4))),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, X1, Mc.M.and(X2, Mc.M.or(X3, X4)), St, Bool.to_u32(b1), Bool.to_u32(b2 && (b3 || b4)), e1, e234),
    wfc.and_u32(b1, b2 && (b3 || b4)))

# the con cell wx held by the chain head ca: its Held facts
def wfc.wx_held(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>,
  +ca: U32, +q: Bk.Quan, +k: Bool, +tw: Bk.Term, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs}}) == True{} : Bool}) ->
  {Hp.V.Held(x, st, L, Hp.Fd(2n, Lg.St.cells(st), ca), 0n, tw) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca), 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca)), x, st, L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +wx = Hp.Fd(2n, m, ca)
  -HA = {Hp.V.held.at(x, st, wx, 0n, tw) == True{} : Bool}
  -IN1 = {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, wx), x, st, L) == True{} : Bool}
  -IN2 = {Hp.V.in(x, st, L, wx) == True{} : Bool}
  -IN3 = {Lg.St.is_cell(st, wx) == True{} : Bool}
  +ha = WP.wp.p1(HA, IN1 & (IN2 & IN3), WP.wp.p2({K.Mem(L, ca) == True{} : Bool}, HA & (IN1 & (IN2 & IN3)),
    Wk.wk.chs_con_wx_info(x, st, L, rs, fs, chs, ce, e, ca, q, k, tw, rest, hs)))
  +hi1 = WP.wp.p1(IN1, IN2 & IN3, WP.wp.p2(HA, IN1 & (IN2 & IN3), WP.wp.p2({K.Mem(L, ca) == True{} : Bool}, HA & (IN1 & (IN2 & IN3)),
    Wk.wk.chs_con_wx_info(x, st, L, rs, fs, chs, ce, e, ca, q, k, tw, rest, hs))))
  +hi2 = WP.wp.p1(IN2, IN3, WP.wp.p2(IN1, IN2 & IN3, WP.wp.p2(HA, IN1 & (IN2 & IN3), WP.wp.p2({K.Mem(L, ca) == True{} : Bool}, HA & (IN1 & (IN2 & IN3)),
    Wk.wk.chs_con_wx_info(x, st, L, rs, fs, chs, ce, e, ca, q, k, tw, rest, hs)))))
  +his = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, wx, 0n), tw), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, wx, 0n), ha)
  +hrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st, wx, 0n), tw), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, wx, 0n), ha)
  +hheld = K.bool.and_i(Hp.V.in(x, st, L, wx), Hp.V.is(Hp.V.at(x, st, wx, 0n), tw), hi2, his)
  K.bool.and_i(Hp.V.Held(x, st, L, wx, 0n, tw) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, wx, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, wx), x, st, L),
    K.bool.and_i(Hp.V.Held(x, st, L, wx, 0n, tw), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, wx, 0n), hheld, hrc), hi1)

# the image facts of the child h2 of the Prj cell c2
def wfc.h2_img(+x: Hp.Cx, +M: Cr.Cir.State, +c2: U32, +h2: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, M, Hp.Fd(2n, Lg.St.cells(M), c2), 0n), h2) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)), x) == True{} : Bool}):
  +etgp = Wk.wk.tag_of(x, M, c2, Bk.Term.Prj{h2}, 11, {==}, hat1, {==})
  +hbit = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(M), c2), 11, etgp) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(M), c2)), 1)) == False{} : Bool}}
  +hncon = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(M), c2), 11, etgp) : {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
    {U32.is_eq(Hp.Tg(Lg.St.cells(M), c2), Mc.T.con()) == False{} : Bool}}
  Wk.wk.img_child_2(x, M, c2, Bk.Term.Prj{h2}, h2, h307, himg1, hat1, hwin1, hbit, hncon, {==})

# the end of each fast step: register 16 is 1, so every later `when` skips, and the general path too
def wfc.t3(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool,
  +ax: Bk.Term, +rest: List<&2, A.Ag>, +Z: Cr.Cir.State,
  +hg16: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), Z) == Some{1} : Maybe<&2, U32>},
  t: wfc.F(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest)(Z)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, Z, I.Cells.bytes(Hp.Cx.fi(x), N),
    wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(16n), Mc.M.c(0), Z, 1, 0, hg16, {==})
  wfc.when_skip(R.Funcs(extra), wfc.z16(), wfc.c3(), Z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest),
    Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 1, 0), he, {==},
    wfc.skip_u(R.Funcs(extra), Z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.F(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), hg16, t))

def wfc.rw_eq(s: Cr.Cir.State, +r: List<&2, U32>) -> {R.Regs.with(s, r) == Wk.wk.with_regs(s, r) : Cr.Cir.State}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the shared start of the three fast steps: inc 11 (the head), inc 12 (the tail)
# Agree on a list with c at its head: c keeps field 2, and the rest agrees
def wfc.agree_fd2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +cs: List<&2, U32>,
  +h: {Hp.Agree(Con{c, cs}, m, m2) == True{} : Bool}) -> {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  +A = U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c))
  +B = U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))
  +C = U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c))
  +hsm = K.bool.and_l(A && B && C, Hp.Agree(cs, m, m2), h)
  Wk.wk.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), K.bool.and_r(A, B, K.bool.and_l(A && B, C, hsm)))

def wfc.agree_tl(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +cs: List<&2, U32>,
  +h: {Hp.Agree(Con{c, cs}, m, m2) == True{} : Bool}) -> {Hp.Agree(cs, m, m2) == True{} : Bool}:
  K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(cs, m, m2), h)

def wfc.inc2(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, M: Cr.Cir.State, +RS: List<&2, U32>, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ca1: U32, +cb1: U32, +ta: Bk.Term, +tb: Bk.Term, +rest: Cr.Cir.Stmt, +b: Nat, -Q: Cr.Cir.State -> Type, +kc: U32,
  +hr1: {Lg.Reg(Wk.wk.with_regs(M, RS), 11n) == Some{ca1} : Maybe<&2, U32>},
  +hr2: {Lg.Reg(Wk.wk.with_regs(M, RS), 12n) == Some{cb1} : Maybe<&2, U32>},
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs) == True{} : Bool},
  +hna: {Hp.V.Held(x, Wk.wk.with_regs(M, cregs), L, ca1, 0n, ta) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), ca1, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), ca1), x, Wk.wk.with_regs(M, cregs), L) == True{} : Bool},
  +hnb: {Hp.V.Held(x, Wk.wk.with_regs(M, cregs), L, cb1, 0n, tb) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), cb1, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), cb1), x, Wk.wk.with_regs(M, cregs), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  cont: @+st2: Cr.Cir.State ->
    @+hs2: {Hp.H(x, Wk.wk.with_regs(st2, cregs), L, Con{Hp.Rt{cb1, 0n, tb}, Con{Hp.Rt{ca1, 0n, ta}, rs}}, fs, chs) == True{} : Bool} ->
    @+eregs: {Lg.St.regs(st2) == RS : List<&2, U32>} ->
    @+enx: {Lg.St.next(st2) == Lg.St.next(M) : U32} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(M), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hstat: {R.Stat(st2) == R.Stat(M) : Nat} ->
    @+hfx: {Lg.St.fixed(st2) == Lg.St.fixed(M) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(M) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(M) : U32} ->
    @+hkc: {Hp.Fd(2n, Lg.St.cells(st2), kc) == Hp.Fd(2n, Lg.St.cells(M), kc) : U32} ->
    Lg.Tot.go(funcs, True{}, rest, st2, b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.inc(11n), Cr.Cir.Stmt.seq{Mc.M.inc(12n), rest}}, Wk.wk.with_regs(M, RS), b, Q, Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +cst = {Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw0 = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +R2 = {Cr.Cir.Stmt.seq{Mc.M.inc(12n), rest} : Cr.Cir.Stmt}
      +ks0 = {Con{cb1, Hp.V.cells(U32.to_nat(next), cells, cb1)} : List<&2, U32>}
      +ks = {Con{kc, ks0} : List<&2, U32>}
      t1 = Up.up.inc_in(funcs, x, cst, cregs, L, rs, fs, chs, ks, 11n, ca1, ta, b, hr1, hs, hna,
        hns => Wk.wk.u32_lt_231_to_max(Hp.Fd(1n, cells, ca1), Wk.wk.held_count_lt_231(x, sw0, L, rs, fs, chs, ca1, ta, hs, hb, hna, hns)),
        z => Lg.Tot.go(funcs, True{}, R2, z, b, Q, Lg.No),
        +st1 => hs1 => eregs1 => enx1 => hag1 => hks1 => himg1 => hsame1 => hstat1 => hf1o => hf1s => hf0a => (
          +S1 = st1
          +sw1 = R.Regs.with(st1, cregs)
          +c1 = Lg.St.cells(st1)
          +enxw = Equal.trans(U32, Lg.St.next(sw1), Lg.St.next(st1), next, Up.up.with_regs_next(st1, cregs), enx1)
          +hkc1 = wfc.agree_fd2(cells, c1, kc, ks0, hks1)
          +hksw = Up.up.agree_rw(ks0, cells, c1, cells, Lg.St.cells(sw1), {==}, Equal.sym(Cr.Cir.Cells, Lg.St.cells(sw1), c1, Up.up.with_regs_cells(st1, cregs)),
            wfc.agree_tl(cells, c1, kc, ks0, hks1))
          +hnb1 = Up.up.held_after_agree(x, sw0, sw1, L, cb1, tb, enxw, hksw, hnb)
          +hr2b = Equal.trans(Maybe<&2, U32>, Lg.Reg(S1, 12n), Lg.Reg(cst, 12n), Some{cb1}, Up.up.reg_rw_regs(S1, cst, 12n, eregs1), hr2)
          +efx1 = Up.up.same_fixed(sw0, sw1, [], hsame1)
          +eo1 = Up.up.same_out(sw0, sw1, [], hsame1)
          +eon1 = Up.up.same_outn(sw0, sw1, [], hsame1)
          Lg.tot.seq.go(funcs, True{}, Mc.M.inc(12n), rest, S1, b, Q, Lg.No, Up.up.inc_in(funcs, x, S1, cregs, L, Con{Hp.Rt{ca1, 0n, ta}, rs}, fs, chs, [kc], 12n, cb1, tb, b, hr2b, hs1, hnb1,
            hns2 => (
              +hns0 = Equal.trans(Bool, Hp.Fl(cells, cb1, Mc.F.static()), Hp.Fl(c1, cb1, Mc.F.static()), False{},
                Equal.sym(Bool, Hp.Fl(c1, cb1, Mc.F.static()), Hp.Fl(cells, cb1, Mc.F.static()),
                  Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, c1, cb1), Hp.Fd(0n, cells, cb1), hf0a(cb1))), hns2)
              +hlt0 = Wk.wk.held_count_lt_231(x, sw0, L, rs, fs, chs, cb1, tb, hs, hb, hnb, hns0)
              K.bool.case(U32.is_eq(ca1, cb1), {U32.is_lt(Hp.Fd(1n, c1, cb1), 4294967295) == True{} : Bool},
                heq => (
                  +es = Up.up.inc1_self_cong(cells, c1, ca1, cb1, hf1s, heq)
                  (%Equal.sym(U32, Hp.Fd(1n, c1, cb1), Bool.pick(U32, Hp.Fl(cells, cb1, Mc.F.static()), Hp.Fd(1n, cells, cb1), U32.add(Hp.Fd(1n, cells, cb1), 1)), es) :
                    {U32.is_lt(_, 4294967295) == True{} : Bool};
                    Up.up.u32_lt_max_pick(Hp.Fl(cells, cb1, Mc.F.static()), Hp.Fd(1n, cells, cb1), hlt0))),
                hne => (
                  (%Equal.sym(U32, Hp.Fd(1n, c1, cb1), Hp.Fd(1n, cells, cb1), hf1o(cb1, hne)) :
                    {U32.is_lt(_, 4294967295) == True{} : Bool};
                    Wk.wk.u32_lt_231_to_max(Hp.Fd(1n, cells, cb1), hlt0))))),
            z => Lg.Tot.go(funcs, True{}, rest, z, b, Q, Lg.No),
            +st2 => hs2 => eregs2 => enx2 => hag2 => hks2 => himg2 => hsame2 => hstat2 => hf1o2 => hf1s2 => hf0b => (
              +swb = R.Regs.with(st2, cregs)
              +efx2 = Up.up.same_fixed(sw1, swb, [], hsame2)
              +eo2 = Up.up.same_out(sw1, swb, [], hsame2)
              +eon2 = Up.up.same_outn(sw1, swb, [], hsame2)
              +hs2w = {(%wfc.rw_eq(st2, cregs) : {Hp.H(x, _, L, Con{Hp.Rt{cb1, 0n, tb}, Con{Hp.Rt{ca1, 0n, ta}, rs}}, fs, chs) == True{} : Bool}; hs2) :
                {Hp.H(x, Wk.wk.with_regs(st2, cregs), L, Con{Hp.Rt{cb1, 0n, tb}, Con{Hp.Rt{ca1, 0n, ta}, rs}}, fs, chs) == True{} : Bool}}
              cont(st2, hs2w,
                Equal.trans(List<&2, U32>, Lg.St.regs(st2), Lg.St.regs(st1), RS, eregs2, eregs1),
                Equal.trans(U32, Lg.St.next(st2), Lg.St.next(st1), next, enx2, enx1),
                Wk.wk.imgok_agree_trans(x, cells, c1, Lg.St.cells(st2), himg1, himg2),
                Equal.trans(Nat, R.Stat(st2), R.Stat(swb), R.Stat(sw0), Equal.sym(Nat, R.Stat(swb), R.Stat(st2), Up.up.with_regs_stat(st2, cregs)),
                  Equal.trans(Nat, R.Stat(swb), R.Stat(sw1), R.Stat(sw0), hstat2, hstat1)),
                Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(swb), Lg.St.fixed(sw0), Equal.sym(Lg.St.Fixed, Lg.St.fixed(swb), Lg.St.fixed(st2), Up.up.with_regs_fixed(st2, cregs)),
                  Equal.trans(Lg.St.Fixed, Lg.St.fixed(swb), Lg.St.fixed(sw1), Lg.St.fixed(sw0), efx2, efx1)),
                Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(swb), out, Equal.sym(List<&2, Word(8n)>, Lg.St.out(swb), Lg.St.out(st2), Up.up.with_regs_out(st2, cregs)),
                  Equal.trans(List<&2, Word(8n)>, Lg.St.out(swb), Lg.St.out(sw1), out, eo2, eo1)),
                Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(swb), outn, Equal.sym(U32, Lg.St.outn(swb), Lg.St.outn(st2), Up.up.with_regs_outn(st2, cregs)),
                  Equal.trans(U32, Lg.St.outn(swb), Lg.St.outn(sw1), outn, eon2, eon1)),
                Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(st2), kc), Hp.Fd(2n, c1, kc), Hp.Fd(2n, cells, kc), wfc.agree_fd2(c1, Lg.St.cells(st2), kc, [], hks2), hkc1)))))))
      Lg.tot.seq.go(funcs, True{}, Mc.M.inc(11n), R2, cst, b, Q, Lg.No, t1)

def wfc.hdr12_eval(+st: Cr.Cir.State, +ct: U32,
  +e12: {Cr.Cir.eval.in(True{}, Mc.M.g(12n), st) == Some{ct} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(st, ct) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.data()))),
      Mc.M.shl(Mc.M.fv(Mc.M.g(12n)), Mc.M.c(13))), st) ==
    Some{Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, Hp.Fl(Lg.St.cells(st), ct, Mc.F.data()), 768, 256), Hp.Fv(Lg.St.cells(st), ct))} : Maybe<&2, U32>}:
  +m = Lg.St.cells(st)
  +f0 = Hp.Fd(0n, m, ct)
  +EH = {Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())) : Cr.Cir.Expr}
  +EA = {Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.data())) : Cr.Cir.Expr}
  +ES = {Mc.M.shl(Mc.M.fv(Mc.M.g(12n)), Mc.M.c(13)) : Cr.Cir.Expr}
  +ef0 = Up.up.eval_field(True{}, 0n, Mc.M.g(12n), st, ct, e12, hcell)
  +ea = Up.up.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.data()), st, f0, Mc.F.data(), ef0, {==})
  +eh = {{==} : {Cr.Cir.eval.in(True{}, EH, st) == Some{330} : Maybe<&2, U32>}}
  +eo1 = Up.up.eval_op(True{}, Cr.Cir.Op.or{}, EH, EA, st, 330, U32.and(f0, Mc.F.data()), eh, ea)
  +efv = Up.up.eval_fv(True{}, Mc.M.g(12n), st, ct, e12, hcell)
  +esh = Up.up.eval_op(True{}, Cr.Cir.Op.shl{}, Mc.M.fv(Mc.M.g(12n)), Mc.M.c(13), st, Hp.Fv(m, ct), 13, efv, {==})
  +eall = Up.up.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.or(EH, EA), ES, st,
    Cr.Cir.op.eval(Cr.Cir.Op.or{}, 330, U32.and(f0, Mc.F.data())), Cr.Cir.op.eval(Cr.Cir.Op.shl{}, Hp.Fv(m, ct), 13), eo1, esh)
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.or(Mc.M.or(EH, EA), ES), st),
    Some{U32.or(U32.or(330, U32.and(f0, Mc.F.data())), U32.shln(U32.shrn(f0, 13n), 13n))},
    Some{Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, U32.is_ne(U32.and(f0, Mc.F.data()), 0), 768, 256), U32.shrn(f0, 13n))},
    eall,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.or(U32.or(330, U32.and(f0, Mc.F.data())), U32.shln(U32.shrn(f0, 13n), 13n)),
      Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, U32.is_ne(U32.and(f0, Mc.F.data()), 0), 768, 256), U32.shrn(f0, 13n)),
      Up.up.u32_tup_con1_hdr(f0)))

# the header of the con arm's second make (Tup{1, h, reg 6}), from the cells ca (reg 5) and cb (reg 6)

# the budget of one make, from hn
def wfc.hble_of(+l: Nat, +s: Nat, +p: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(l, Nat.add(Nat.mul(2n, s), p)), 2n+n) == True{} : Bool}, +hs: N.Le(3n, s)) -> N.Le(1n+l, n):
  +a = N.toLe(Nat.add(l, Nat.add(Nat.mul(2n, s), p)), 2n+n, hn)
  +c1 = Wk.wk.nat_mul_le_r(2n, 3n, s, hs)
  +c2 = N.le_trans(Nat.mul(2n, 3n), Nat.mul(2n, s), Nat.add(Nat.mul(2n, s), p), c1, N.le_add_r(Nat.mul(2n, s), p))
  +c3 = Wk.wk.nat_add_le_r(l, Nat.mul(2n, 3n), Nat.add(Nat.mul(2n, s), p), c2)
  +c4 = N.le_trans(Nat.add(l, 6n), Nat.add(l, Nat.add(Nat.mul(2n, s), p)), 2n+n, c3, a)
  +c5 = N.le_rw_l(Nat.add(l, 6n), Nat.add(6n, l), 2n+n, Wk.wk.nat_add_comm(l, 6n), c4)
  N.le_trans(1n+l, 4n+l, n, N.le_succ(1n+l, 3n+l, N.le_succ(1n+l, 2n+l, N.le_succ(1n+l, 1n+l, N.le_refl(1n+l)))), c5)

# CASE3's Tup{1, tail, ()} make (register 14), after the two incs
def wfc.c3_mk(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, st2: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term, +RS: List<&2, U32>, +b: Nat, -Q: Cr.Cir.State -> Type,
  +hs2: {Hp.H(x, Wk.wk.with_regs(st2, cregs), L, Con{Hp.Rt{cb, 0n, tb}, Con{Hp.Rt{ca, 0n, ta}, rs}}, fs, chs) == True{} : Bool},
  +eregs: {Lg.St.regs(st2) == RS : List<&2, U32>},
  +hr12: {List.get(&2, U32, RS, 12n) == Some{cb} : Maybe<&2, U32>},
  +hnr: {Nat.is_lt(14n, List.length(&2, U32, RS)) == True{} : Bool},
  +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
  +hble: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  cont: @+st3: Cr.Cir.State ->
    @+hs3: {Hp.H(x, Wk.wk.with_regs(st3, cregs), Con{R.Alloc.cell(st2), L}, Con{Hp.Rt{R.Alloc.cell(st2), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, tb, Bk.Term.Lab{Pg.Program.name.unit()}}}, Con{Hp.Rt{ca, 0n, ta}, rs}}, fs, chs) == True{} : Bool} ->
    @+himg3: {I.ImgOK.agree(x, Lg.St.cells(st2), Lg.St.cells(st3)) == True{} : Bool} ->
    @+hstat3: {Nat.is_le(R.Stat(st3), R.Stat(st2)) == True{} : Bool} ->
    @+hhw3: {R.Hw(st2, st3, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hfx3: {Lg.St.fixed(st3) == Lg.St.fixed(st2) : Lg.St.Fixed} ->
    @+hout3: {Lg.St.out(st3) == Lg.St.out(st2) : List<&2, Word(8n)>} ->
    @+houtn3: {Lg.St.outn(st3) == Lg.St.outn(st2) : U32} ->
    @+est3: {st3 == R.Make.st(st2, 14n, Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, Hp.Fl(Lg.St.cells(st2), cb, Mc.F.data()), 768, 256), Hp.Fv(Lg.St.cells(st2), cb)), 1, cb, Mc.I.lab(Mc.N.unit())}) : Cr.Cir.State} ->
    Lg.Tot.go(funcs, True{}, Mc.M.do([Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)}, Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(14n)), Mc.M.set(1n, Mc.M.g(10n)), Mc.M.set(0n, Mc.M.g(13n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), st3, b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.make(14n, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(12n)), Mc.M.c(13))), Mc.M.g(12n), Mc.M.c(Mc.I.lab(Mc.N.unit()))), Mc.M.do([Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)}, Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(14n)), Mc.M.set(1n, Mc.M.g(10n)), Mc.M.set(0n, Mc.M.g(13n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))])}, st2, b, Q, Lg.No):
  match st2:
    case Cr.Cir.State{+r2, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +S2 = {Cr.Cir.State{r2, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +lun = Mc.I.lab(Mc.N.unit())
      +tu = {Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}
      +rs1 = {Con{Hp.Rt{ca, 0n, ta}, rs} : List<&2, Hp.Rt>}
      +hU = Up.up.img_lab_root(x, sw, L, Con{Hp.Rt{cb, 0n, tb}, rs1}, fs, chs, Mc.N.unit(), Pg.Program.name.unit(), hs2,
        Up.up.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, cells, Up.up.h_fixed(x, sw, L, Con{Hp.Rt{cb, 0n, tb}, rs1}, fs, chs, hs2)))
      +hsp = Hp.h.rts_swap(x, sw, L, [], Hp.Rt{lun, 0n, tu}, Hp.Rt{cb, 0n, tb}, rs1, fs, chs, hU)
      +htm_u = Up.up.root_head_tm(x, sw, L, lun, tu, Con{Hp.Rt{cb, 0n, tb}, rs1}, fs, chs, hU)
      +hfvu = Up.up.fv_zero_lab(x, cells, lun, U32.to_nat(next), Pg.Program.name.unit(), htm_u)
      +hcell_cb = Up.up.cn.root_cell(x, S2, cregs, L, cb, tb, rs1, fs, chs, hs2)
      +edcb = Up.up.cn.root_data(x, sw, L, cb, tb, rs1, fs, chs, hs2)
      +e12 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, r2, 12n), List.get(&2, U32, RS, 12n), Some{cb},
        Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, 12n), r2, RS, eregs), hr12)
      +he1 = wfc.hdr12_eval(S2, cb, e12, hcell_cb)
      +hr = Equal.trans(Bool, Nat.is_lt(14n, List.length(&2, U32, r2)), Nat.is_lt(14n, List.length(&2, U32, RS)), True{},
        Equal.cong(List<&2, U32>, Bool, z => Nat.is_lt(14n, List.length(&2, U32, z)), r2, RS, eregs), hnr)
      +hdx = Up.up.hdx_of(x, S2, cregs, L, Con{Hp.Rt{cb, 0n, tb}, Con{Hp.Rt{lun, 0n, tu}, rs1}}, fs, chs, hsp)
      +dfl1 = Hp.Fl(cells, cb, Mc.F.data())
      +fv1 = Hp.Fv(cells, cb)
      +hfv1_eq = {(%Equal.sym(U32, Hp.Fv(cells, lun), 0, hfvu) : {fv1 == U32.max(fv1, _) : U32};
        Equal.sym(U32, U32.max(fv1, 0), fv1, Up.up.cn.max0(fv1))) : {fv1 == U32.max(Hp.Fv(cells, cb), Hp.Fv(cells, lun)) : U32}}
      +hd1 = Equal.trans(Bool, dfl1, El.Term.is_data(tb), El.Term.is_data(tb) && True{}, edcb, Equal.sym(Bool, El.Term.is_data(tb) && True{}, El.Term.is_data(tb), Up.up.and_r_true(El.Term.is_data(tb))))
      tmk = Up.up.cn.make_pairv_in(funcs, x, S2, cregs, L, rs1, fs, chs, 14n, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(12n)), Mc.M.c(13))), Mc.M.g(12n), Mc.M.c(lun), cb, lun, tb, tu, dfl1, fv1,
        hsp, hr, hdx, he1, e12, {==}, Up.up.fv_lt_524288(Hp.Fd(0n, cells, cb)), hfv1_eq, hd1, hvb, {==}, b, hble,
        z => Lg.Tot.go(funcs, True{}, Mc.M.do([Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)}, Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(14n)), Mc.M.set(1n, Mc.M.g(10n)), Mc.M.set(0n, Mc.M.g(13n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), z, b, Q, Lg.No),
        +st3 => +hs3 => +hag3 => +himg3 => +hstat3 => +hhw3 => +hfx3 => +hout3 => +houtn3 => +hnr3 => +est3 =>
          cont(st3, {(%wfc.rw_eq(st3, cregs) : {Hp.H(x, _, Con{R.Alloc.cell(S2), L}, Con{Hp.Rt{R.Alloc.cell(S2), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, tb, tu}}, rs1}, fs, chs) == True{} : Bool}; hs3) :
            {Hp.H(x, Wk.wk.with_regs(st3, cregs), Con{R.Alloc.cell(S2), L}, Con{Hp.Rt{R.Alloc.cell(S2), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, tb, tu}}, rs1}, fs, chs) == True{} : Bool}},
            himg3, hstat3, hhw3, hfx3, hout3, houtn3, est3))
      Lg.tot.seq.go(funcs, True{}, Mc.M.make(14n, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(12n)), Mc.M.c(13))), Mc.M.g(12n), Mc.M.c(lun)), Mc.M.do([Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)}, Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(14n)), Mc.M.set(1n, Mc.M.g(10n)), Mc.M.set(0n, Mc.M.g(13n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), S2, b, Q, Lg.No, tmk)

# the walk of CASE3: the con arg splits into hd and (tl, ())
def wfc.c3_am(+ds: List<&2, Bk.Def>, +h: Bk.Term, +h2: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +ax: Bk.Term,
  +hd: Bk.Term, +tl: Bk.Term, +rest: List<&2, A.Ag>,
  +ew: {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(ds, h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW}) ->
  {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(ds, h2, e, Con{A.Ag{q, k, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW}:
  Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(ds, h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, h2, e, Con{A.Ag{q, k, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), ew,
    Equal.cong(Bool, A.AW, z => A.AM.walk(ds, h2, e, Con{A.Ag{q, z, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), k && True{}, k, wfc.and_t(k)))

# the allocation cell does not look at the registers
def wfc.alloc_wr(st: Cr.Cir.State, +regs: List<&2, U32>) -> {R.Alloc.cell(Wk.wk.with_regs(st, regs)) == R.Alloc.cell(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# CASE3 budget: the new argument cell fits
def wfc.c3_hB(+L: List<&2, U32>, +N: Nat, +h: Bk.Term, +P: Nat, +h2: Bk.Term,
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), P)), 2n+N) == True{} : Bool},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}) ->
  {Nat.is_le(2n+List.length(&2, U32, L), N) == True{} : Bool}:
  +a = List.length(&2, U32, L)
  +S = Pg.Term.size(Bk.Term.Prj{h})
  +M2 = Nat.mul(2n, S)
  +hle2 = N.le_trans(2n, 3n+Pg.Term.size(h2), S, N.le_zero(1n+Pg.Term.size(h2)), N.toLe(3n+Pg.Term.size(h2), S, hsz))
  +h2m = {Wk.wk.nat_mul_le_r(2n, 2n, S, hle2) : N.Le(4n, M2)}
  +hA1 = Wk.wk.nat_add_le_r(a, 4n, M2, h2m)
  +hA2 = Wk.wk.nat_add_le_r(a, M2, Nat.add(M2, P), N.le_add_r(M2, P))
  +hA = N.le_trans(Nat.add(a, 4n), Nat.add(a, Nat.add(M2, P)), 2n+N,
    N.le_trans(Nat.add(a, 4n), Nat.add(a, M2), Nat.add(a, Nat.add(M2, P)), hA1, hA2),
    N.toLe(Nat.add(a, Nat.add(M2, P)), 2n+N, hn))
  +hB = {N.le_rw_l(Nat.add(a, 4n), 4n+a, 2n+N, Wk.wk.nat_add_comm(a, 4n), hA) : N.Le(2n+a, N)}
  Wk.wk.fromT(Nat.is_le(2n+a, N), hB)

# CASE3 measure: the walk of h2 with one more argument cell
def wfc.c3_hn4(+L: List<&2, U32>, +N: Nat, +h: Bk.Term, +P: Nat, +h2: Bk.Term, +Pr: Nat,
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), P)), 2n+N) == True{} : Bool},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +hPr: {Nat.is_le(Pr, 2n) == True{} : Bool},
  +l4: Nat, +hl4: {Nat.is_le(l4, 2n+List.length(&2, U32, L)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(h2)), Pr)), 2n+N) == True{} : Bool}:
  +a = List.length(&2, U32, L)
  +S = Pg.Term.size(Bk.Term.Prj{h})
  +sb = Pg.Term.size(h2)
  +M2 = Nat.mul(2n, S)
  +m = Nat.mul(2n, sb)
  +X = Nat.add(l4, Nat.add(m, Pr))
  +hs = N.toLe(3n+sb, S, hsz)
  +hm10 = {Wk.wk.nat_mul_le_r(2n, 3n+sb, S, hs) : N.Le(Nat.mul(2n, 3n+sb), M2)}
  +e10 = {Wk.wk.nat_mul2_add(3n, sb) : {Nat.mul(2n, 3n+sb) == 6n+m : Nat}}
  +hM = N.le_rw_l(Nat.mul(2n, 3n+sb), 6n+m, M2, e10, hm10)
  +h4 = N.le_trans(4n+m, 6n+m, M2, {N.le_add_l(2n, 4n+m) : N.Le(4n+m, 6n+m)}, hM)
  +h4P = N.le_trans(4n+m, M2, Nat.add(M2, P), h4, N.le_add_r(M2, P))
  +hl = N.toLe(l4, 2n+a, hl4)
  +hr = N.le_rw_r(Nat.add(m, Pr), Nat.add(m, 2n), 2n+m, Wk.wk.nat_add_2(m), Wk.wk.nat_add_le_r(m, Pr, 2n, N.toLe(Pr, 2n, hPr)))
  +hX1 = N.add_mono(l4, 2n+a, Nat.add(m, Pr), 2n+m, hl, hr)
  +hX2 = N.le_rw_r(X, Nat.add(2n+a, 2n+m), Nat.add(a, 4n+m), N.add_two(a, 2n+m), hX1)
  +hX3 = N.le_trans(X, Nat.add(a, 4n+m), Nat.add(a, Nat.add(M2, P)), hX2, Wk.wk.nat_add_le_r(a, 4n+m, Nat.add(M2, P), h4P))
  Wk.wk.fromT(Nat.is_le(X, 2n+N), N.le_trans(X, Nat.add(a, Nat.add(M2, P)), 2n+N, hX3, N.toLe(Nat.add(a, Nat.add(M2, P)), 2n+N, hn)))

# CASE3 after the make of Tup{1, tail, ()}: the arg cell of the head, the store in ca, the dec, the walk of h2 (the bind part)
def wfc.c3_bind(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +h2: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +st2: Cr.Cir.State, +st3: Cr.Cir.State,
  +eregs2: {Lg.St.regs(st2) == [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>},
  +enx2: {Lg.St.next(st2) == Lg.St.next(M) : U32},
  +himg2: {I.ImgOK.agree(x, Lg.St.cells(M), Lg.St.cells(st2)) == True{} : Bool},
  +hstat2: {R.Stat(st2) == R.Stat(M) : Nat},
  +hfx2: {Lg.St.fixed(st2) == Lg.St.fixed(M) : Lg.St.Fixed},
  +hout2: {Lg.St.out(st2) == Lg.St.out(M) : List<&2, Word(8n)>},
  +houtn2: {Lg.St.outn(st2) == Lg.St.outn(M) : U32},
  +hs3: {Hp.H(x, Wk.wk.with_regs(st3, cregs), Con{R.Alloc.cell(st2), L}, Con{Hp.Rt{R.Alloc.cell(st2), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, hd}, rs}}, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg3: {I.ImgOK.agree(x, Lg.St.cells(st2), Lg.St.cells(st3)) == True{} : Bool},
  +hstat3: {Nat.is_le(R.Stat(st3), R.Stat(st2)) == True{} : Bool},
  +hhw3: {R.Hw(st2, st3, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
  +hfx3: {Lg.St.fixed(st3) == Lg.St.fixed(st2) : Lg.St.Fixed},
  +hout3: {Lg.St.out(st3) == Lg.St.out(st2) : List<&2, Word(8n)>},
  +houtn3: {Lg.St.outn(st3) == Lg.St.outn(st2) : U32},
  +hs2: {Hp.H(x, Wk.wk.with_regs(st2, cregs), L, Con{Hp.Rt{Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, tl}, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, hd}, rs}}, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hkc2: {Hp.Fd(2n, Lg.St.cells(st2), ca) == Hp.Fd(2n, Lg.St.cells(M), ca) : U32},
  +est3: {st3 == R.Make.st(st2, 14n, Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, Hp.Fl(Lg.St.cells(st2), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Mc.F.data()), 768, 256), Hp.Fv(Lg.St.cells(st2), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)))), 1, Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Mc.I.lab(Mc.N.unit())}) : Cr.Cir.State}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)}, Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(14n)), Mc.M.set(1n, Mc.M.g(10n)), Mc.M.set(0n, Mc.M.g(13n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), st3, I.Cells.bytes(Hp.Cx.fi(x), N),
    z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  +funcs = R.Funcs(extra)
  +B = I.Cells.bytes(Hp.Cx.fi(x), N)
  -K4v = wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest)
  -KN = {z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, B, K4v, Lg.No) : Cr.Cir.State -> Type}
  +cell = {Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, Hp.Fl(Lg.St.cells(st2), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Mc.F.data()), 768, 256), Hp.Fv(Lg.St.cells(st2), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)))), 1, Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Mc.I.lab(Mc.N.unit())} : Cr.Cir.Cell}
  +sw2 = Wk.wk.with_regs(st2, cregs)
  +rts2 = {Con{Hp.Rt{Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, tl}, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, hd}, rs}} : List<&2, Hp.Rt>}
  # ca is not the new cell
  +hroom2 = Wk.wk.h_room(x, sw2, L, rts2, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, hs2)
  +hnot0 = WP.wp.p1({K.Mem(L, R.Alloc.cell(sw2)) == False{} : Bool}, {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(sw2)) == True{} : Bool},
    Wk.wk.alloc_not_in_L(x, sw2, L, hroom2))
  +hnot = {(%wfc.alloc_wr(st2, cregs) : {K.Mem(L, _) == False{} : Bool}; hnot0) : {K.Mem(L, R.Alloc.cell(st2)) == False{} : Bool}}
  +hmem = WP.wp.mem_ca(x, sw2, L, rts2, fs, chs, ce, e, ca, q, k, ax, rest, hs2)
  +hne = WP.wp.mem_ne(L, ca, R.Alloc.cell(st2), hmem, hnot)
  +ecm = Wk.wk.cells_make(st2, 14n, cell)
  +ek1 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, ca), Lg.St.cells(R.Make.st(st2, 14n, cell)), Cr.Cir.Cells.set(Lg.St.cells(st2), R.Alloc.cell(st2), cell), ecm)
  +ek2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(st2), R.Alloc.cell(st2), cell), ca), Cr.Cir.Cells.get(Lg.St.cells(st2), ca),
    RP.pr.cells_get_set_ne(Lg.St.cells(st2), R.Alloc.cell(st2), cell, ca, hne))
  +ek3 = {Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(R.Make.st(st2, 14n, cell)), ca), Hp.Fd(2n, Cr.Cir.Cells.set(Lg.St.cells(st2), R.Alloc.cell(st2), cell), ca), Hp.Fd(2n, Lg.St.cells(M), ca),
    ek1, Equal.trans(U32, Hp.Fd(2n, Cr.Cir.Cells.set(Lg.St.cells(st2), R.Alloc.cell(st2), cell), ca), Hp.Fd(2n, Lg.St.cells(st2), ca), Hp.Fd(2n, Lg.St.cells(M), ca), ek2, hkc2)) :
    {Hp.Fd(2n, Lg.St.cells(R.Make.st(st2, 14n, cell)), ca) == Hp.Fd(2n, Lg.St.cells(M), ca) : U32}}
  +hkc3 = {(%Equal.sym(Cr.Cir.State, st3, R.Make.st(st2, 14n, cell), est3) : {Hp.Fd(2n, Lg.St.cells(_), ca) == Hp.Fd(2n, Lg.St.cells(M), ca) : U32}; ek3) :
    {Hp.Fd(2n, Lg.St.cells(st3), ca) == Hp.Fd(2n, Lg.St.cells(M), ca) : U32}}
  # the registers of st3
  +er0 = WP.wp.regs_make(st2, 14n, cell)
  +er1 = {(%eregs2 : {Lg.St.regs(R.Make.st(st2, 14n, cell)) == List.set(&2, U32, _, 14n, R.Alloc.cell(st2)) : List<&2, U32>}; er0) :
    {Lg.St.regs(R.Make.st(st2, 14n, cell)) == [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), R.Alloc.cell(st2), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>}}
  +eregs3 = {(%Equal.sym(Cr.Cir.State, st3, R.Make.st(st2, 14n, cell), est3) : {Lg.St.regs(_) == [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), R.Alloc.cell(st2), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>}; er1) :
    {Lg.St.regs(st3) == [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), R.Alloc.cell(st2), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>}}
  # the heap, the image and the bookkeeping of st3
  +hY = Hp.h.rts_swap(x, Wk.wk.with_regs(st3, cregs), Con{R.Alloc.cell(st2), L}, [], Hp.Rt{R.Alloc.cell(st2), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, Hp.Rt{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, hd}, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, hs3)
  ih2 = wfc.ih_down(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}, Bk.Term.Prj{h2}, ih,
    N.le_trans(1n+Pg.Term.size(h2), 3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h}), N.le_succ(1n+Pg.Term.size(h2), 2n+Pg.Term.size(h2), N.le_succ(1n+Pg.Term.size(h2), 1n+Pg.Term.size(h2), N.le_refl(1n+Pg.Term.size(h2)))),
      N.toLe(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h}), hsz)))
  +hB0 = wfc.c3_hB(L, N, h, Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), h2, hn, hsz)
  +hfix2 = Wk.wk.h_fix(x, sw2, L, rts2, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, hs2)
  +hnx3a = Wk.wk.make_st_next_le(x, st2, cregs, 14n, cell, hfix2)
  +hnx3 = {(%Equal.sym(Cr.Cir.State, st3, R.Make.st(st2, 14n, cell), est3) : {U32.is_le(Lg.St.next(st2), Lg.St.next(_)) == True{} : Bool}; hnx3a) :
    {U32.is_le(Lg.St.next(st2), Lg.St.next(st3)) == True{} : Bool}}
  +hnxM = {(%enx2 : {U32.is_le(_, Lg.St.next(st3)) == True{} : Bool}; hnx3) : {U32.is_le(Lg.St.next(M), Lg.St.next(st3)) == True{} : Bool}}
  +hagM3 = Wk.wk.imgok_agree_trans(x, Lg.St.cells(M), Lg.St.cells(st2), Lg.St.cells(st3), himg2, himg3)
  +hhw2 = Wk.wk.hw_trans(st0, M, st2, Hp.Cx.fi(x), N, N, N, hhw, Wk.wk.hw_same_next(M, st2, Hp.Cx.fi(x), N, enx2), N.le_refl(N), N.le_refl(N))
  +hhwY = Wk.wk.hw_trans(st0, st2, st3, Hp.Cx.fi(x), N, 1n+List.length(&2, U32, L), N, hhw2, hhw3, N.le_refl(N),
    N.weaken(1n+List.length(&2, U32, L), N, N.toLe(2n+List.length(&2, U32, L), N, hB0)))
  +hst2 = {(%Equal.sym(Nat, R.Stat(st2), R.Stat(M), hstat2) : {Nat.is_le(_, R.Stat(st0)) == True{} : Bool}; hst) : {Nat.is_le(R.Stat(st2), R.Stat(st0)) == True{} : Bool}}
  +hstY = Wk.wk.nat_le_trans(R.Stat(st3), R.Stat(st2), R.Stat(st0), hstat3, hst2)
  +hfxY = Equal.trans(Lg.St.Fixed, Lg.St.fixed(st3), Lg.St.fixed(st2), Lg.St.fixed(st0), hfx3, Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(M), Lg.St.fixed(st0), hfx2, hfx))
  +houtY = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st3), Lg.St.out(st2), Lg.St.out(st0), hout3, Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(M), Lg.St.out(st0), hout2, hout))
  +houtnY = Equal.trans(U32, Lg.St.outn(st3), Lg.St.outn(st2), Lg.St.outn(st0), houtn3, Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(M), Lg.St.outn(st0), houtn2, houtn))
  -IMF = {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)) == True{} : Bool}
  -ATF = {Hp.V.is(Hp.V.at(x, M, Hp.Fd(2n, Lg.St.cells(M), c2), 0n), h2) == True{} : Bool}
  -WIF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)), x) == True{} : Bool}
  -IMF3 = {Hp.V.img(x, Lg.St.cells(st3), Hp.Fd(2n, Lg.St.cells(M), c2)) == True{} : Bool}
  -ATF3 = {Hp.V.is(Hp.V.at(x, st3, Hp.Fd(2n, Lg.St.cells(M), c2), 0n), h2) == True{} : Bool}
  -WIF3 = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), Hp.Fd(2n, Lg.St.cells(M), c2)), x) == True{} : Bool}
  -G = Lg.Tot.go(funcs, True{}, Wbd.wbd.s_push(Mc.M.g(13n)), st3, B, KN, Lg.No)
  wfc.tri_elim(IMF, ATF, WIF, G, wfc.h2_img(x, M, c2, h2, h307, himg1, hat1, hwin1), himgh => hath => hwinh => (
    KP = Wk.wk.img_keep(x, M, st3, Hp.Fd(2n, Lg.St.cells(M), c2), h2, h307, himgh, hath, hwinh, hagM3, hnxM)
    wfc.tri_elim(IMF3, ATF3, WIF3, G, KP, himgf => hatf => hwinf => (
      +eam = wfc.c3_am(Hp.Cx.ds(x), h, h2, e, q, k, ax, hd, tl, rest, ew)
      t = Wbd.wbd.push(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h2, ih2, q, k, ax, rest, ca, tc, ce, e, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca),
        b8, b9, b10, Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), hd, R.Alloc.cell(st2), Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}, st3, Con{R.Alloc.cell(st2), L}, hY, hkc3, Mc.M.g(13n), Hp.Fd(2n, Lg.St.cells(M), c2),
        Y => hfY => hagY => hnxY => Wk.wk.wr_g(True{}, Y, [tc, R.Alloc.cell(st3), ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, R.Alloc.cell(st3), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), R.Alloc.cell(st2), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0], 13n),
        h307, himgf, hatf, hwinf,
        Wk.wk.fromT(Nat.is_le(2n+List.length(&2, U32, L), N), N.toLe(2n+List.length(&2, U32, L), N, hB0)),
        l4 => hl4 => wfc.c3_hn4(L, N, h, Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), h2, Wk.wk.pot(Con{A.Ag{q, k, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), hn, hsz,
          Wk.wk.pot_le2(Con{A.Ag{q, k, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), l4, hl4),
        hhwY, hstY, hfxY, houtY, houtnY, KN,
        s4 => hg => tw => Wk.wk.tot_nop(funcs, True{}, s4, B, K4v, Lg.No,
          {(%Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), eam) : Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, B,
            s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, B, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, s3), Lg.No), Lg.No); tw) : K4v(s4)}))
      WP.wp.tot_coerce(funcs, True{}, Wbd.wbd.s_push(Mc.M.g(13n)), st3, Wk.wk.with_regs(st3, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), R.Alloc.cell(st2), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), B, KN, Lg.No,
        Equal.sym(Cr.Cir.State, Wk.wk.with_regs(st3, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), R.Alloc.cell(st2), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), st3, WP.wp.state_of_regs(st3, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), R.Alloc.cell(st2), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0], eregs3)), t)))))

# CASE3: the default fast step
def wfc.case3(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +h2: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wx = Hp.Fd(2n, cells, ca)
      +hdc = Hp.Fd(2n, cells, wx)
      +tlc = Hp.Fd(3n, cells, wx)
      +h2c = Hp.Fd(2n, cells, c2)
      +RS0 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, Hp.Qn(cells, ca), b8, b9, b10, hdc, tlc, h2c, b14, Hp.Tg(cells, wx), 0] : List<&2, U32>}
      +S = Wk.wk.with_regs(M0, RS0)
      +sw = Wk.wk.with_regs(M0, cregs)
      -KN = {z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No) : Cr.Cir.State -> Type}
      +CH = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +R3 = Mc.M.do([Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)}, Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(14n)), Mc.M.set(1n, Mc.M.g(10n)), Mc.M.set(0n, Mc.M.g(13n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))])
      +hsc = {(%eax : {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, _}, rest}}, chs}}) == True{} : Bool}; hs) :
        {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.con(hd, tl)}, rest}}, chs}}) == True{} : Bool}}
      +hwh = wfc.wx_held(x, sw, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.con(hd, tl), rest, hsc)
      +hk2 = Up.up.cn.kid2(x, sw, L, wx, hd, tl, hwh, htg)
      +hk3 = Up.up.cn.kid3(x, sw, L, wx, hd, tl, wfc.wx_held(x, sw, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.con(hd, tl), rest, hsc), htg)
      # the tail is a value
      +hha = K.bool.and_l(Hp.V.Held(x, sw, L, wx, 0n, Hp.V.con(hd, tl)) && Hp.V.rc(U32.to_nat(next), cells, wx, 0n),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, wx), x, sw, L), wfc.wx_held(x, sw, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.con(hd, tl), rest, hsc))
      +hvis = K.bool.and_r(Hp.V.in(x, sw, L, wx), Hp.V.is(Hp.V.at(x, sw, wx, 0n), Hp.V.con(hd, tl)),
        K.bool.and_l(Hp.V.Held(x, sw, L, wx, 0n, Hp.V.con(hd, tl)), Hp.V.rc(U32.to_nat(next), cells, wx, 0n), hha))
      +etm = Wk.wk.v_is_some(Hp.V.at(x, sw, wx, 0n), Hp.V.con(hd, tl), hvis)
      +hchk = Hp.view.chk(U32.to_nat(next), x, cells, wx, 0n, Hp.V.con(hd, tl), etm)
      +hvc = Up.up.chk_val(x, cells, wx, 0n, Hp.V.con(hd, tl), hchk, Up.up.chk_con_val(x, cells, wx, 0n, Hp.V.con(hd, tl), hchk, htg))
      +hvtl = Up.up.cn.vals_tl(Hp.Cx.ds(x), hd, tl, hvc)
      # the budget
      +hs3 = N.le_trans(3n, Nat.add(3n, Pg.Term.size(h2)), Pg.Term.size(Bk.Term.Prj{h}), N.le_add_r(3n, Pg.Term.size(h2)),
        N.toLe(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h}), hsz))
      +hl1 = wfc.hble_of(List.length(&2, U32, L), Pg.Term.size(Bk.Term.Prj{h}), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), N, hn, hs3)
      +hble = Up.up.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), N, Wk.wk.fromT(Nat.is_le(1n+List.length(&2, U32, L), N), hl1))
      +ez = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(16n), Mc.M.c(0), S, 0, 0, Wk.wk.wr_g(True{}, M0, RS0, 16n), {==})
      tc3 = wfc.inc2(funcs, x, M0, RS0, cregs, L, rs, fs, CH, hdc, tlc, hd, tl,
        Cr.Cir.Stmt.seq{Mc.M.make(14n, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(12n)), Mc.M.c(13))), Mc.M.g(12n), Mc.M.c(Mc.I.lab(Mc.N.unit()))), R3}, B, KN, ca,
        {==}, {==}, hs, hk2, hk3, hb,
        +st2 => +hs2 => +eregs2 => +enx2 => +himg2 => +hstat2 => +hfx2 => +hout2 => +houtn2 => +hkc2 =>
          wfc.c3_mk(funcs, x, st2, cregs, L, rs, fs, CH, hdc, tlc, hd, tl, RS0, B, KN, hs2, eregs2, {==}, {==}, hvtl, hble,
            +st3 => +hs3 => +himg3 => +hstat3 => +hhw3 => +hfx3 => +hout3 => +houtn3 => +est3 =>
              wfc.c3_bind(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz, st2, st3, eregs2, enx2, himg2, hstat2, hfx2, hout2, houtn2, hs3, himg3, hstat3, hhw3, hfx3, hout3, houtn3, hs2, hkc2, est3)))
      tw = Wk.wk.tot_if_t(funcs, True{}, wfc.z16(), wfc.c3(), Cr.Cir.Stmt.nop{}, S, B, KN, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 0, 0), ez, {==}, tc3)
      Lg.tot.seq.go(funcs, True{}, Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}, S, B, wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, tw)

# the image facts of field 2 of an image cell c whose tag tg has a field-2 child
def wfc.kid_img(+x: Hp.Cx, +M: Cr.Cir.State, +c: U32, +t: Bk.Term, +u: Bk.Term, +tg: U32,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c), x) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(M), c) == tg : U32},
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 1)) == False{} : Bool},
  +hc: {U32.is_eq(tg, Mc.T.con()) == False{} : Bool},
  +ekid: {Hp.V.kid(t, 2n) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c)) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, M, Hp.Fd(2n, Lg.St.cells(M), c), 0n), u) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c)), x) == True{} : Bool}):
  +hbit = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(M), c), tg, etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hb) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(M), c)), 1)) == False{} : Bool}}
  +hncon = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(M), c), tg, etg) : {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; hc) :
    {U32.is_eq(Hp.Tg(Lg.St.cells(M), c), Mc.T.con()) == False{} : Bool}}
  Wk.wk.img_child_2(x, M, c, t, u, h307, himg, hat, hwin, hbit, hncon, ekid)

def wfc.ev_tag_lab_e(+St: Cr.Cir.State, +ec: Cr.Cir.Expr, +c: U32, +tg: U32, +lab: U32,
  +he: {Cr.Cir.eval.in(True{}, ec, St) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(St, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(ec), Mc.M.c(tg)), Mc.M.eq(Mc.M.f(2n, ec), Mc.M.c(lab))), St) ==
    Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(St), c), lab))} : Maybe<&2, U32>}:
  +b1 = U32.is_eq(Hp.Tg(Lg.St.cells(St), c), tg)
  +b2 = U32.is_eq(Hp.Fd(2n, Lg.St.cells(St), c), lab)
  +e1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(ec), Mc.M.c(tg), St, Hp.Tg(Lg.St.cells(St), c), tg,
    Wk.wk.eval_tag(True{}, ec, St, c, he, hc), {==})
  +e2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, ec), Mc.M.c(lab), St, Hp.Fd(2n, Lg.St.cells(St), c), lab,
    Wk.wk.eval_field(True{}, 2n, ec, St, c, he, hc), {==})
  wfc.ev_rw(Mc.M.and(Mc.M.eq(Mc.M.tag(ec), Mc.M.c(tg)), Mc.M.eq(Mc.M.f(2n, ec), Mc.M.c(lab))), St,
    U32.and(Bool.to_u32(b1), Bool.to_u32(b2)), Bool.to_u32(b1 && b2),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(ec), Mc.M.c(tg)), Mc.M.eq(Mc.M.f(2n, ec), Mc.M.c(lab)), St,
      Bool.to_u32(b1), Bool.to_u32(b2), e1, e2), wfc.and_u32(b1, b2))

# the walk of CASE1: λ p (Prj (λ p2 (Mat () hm mm))) on the con arg walks hm, with tl and hd bound
def wfc.binds_q(p: Bk.Quan, q: Bk.Quan, +t: Bk.Term, +hq: {El.Quan.live(q) == True{} : Bool},
  +hl: {U32.is_ne(Mc.Img.quan(p), 0) && (U32.is_ne(Mc.Img.quan(p), 2) || El.Term.is_data(t)) == True{} : Bool}) ->
  {El.Quan.binds(p, q, t) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} _:
      K.bool.ff({El.Quan.binds(Bk.Quan.Q0{}, q, t) == True{} : Bool}, hl)
    case _ Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.binds(p, Bk.Quan.Q0{}, t) == True{} : Bool}, hq)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      hl
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      hl

def wfc.binds_lb(p: Bk.Quan, q: Bk.Quan, +t: Bk.Term, +n: U32, +d: Bool,
  +en: {n == Mc.Img.quan(p) : U32}, +ed: {d == El.Term.is_data(t) : Bool}, +hq: {El.Quan.live(q) == True{} : Bool},
  +hl: {U32.is_ne(n, 0) && (U32.is_ne(n, 2) || d) == True{} : Bool}) ->
  {El.Quan.binds(p, q, t) == True{} : Bool}:
  +f = Equal.cong(U32, Bool, z => U32.is_ne(z, 0) && (U32.is_ne(z, 2) || d), n, Mc.Img.quan(p), en)
  +hl1 = Equal.trans(Bool, U32.is_ne(Mc.Img.quan(p), 0) && (U32.is_ne(Mc.Img.quan(p), 2) || d), U32.is_ne(n, 0) && (U32.is_ne(n, 2) || d), True{},
    Equal.sym(Bool, U32.is_ne(n, 0) && (U32.is_ne(n, 2) || d), U32.is_ne(Mc.Img.quan(p), 0) && (U32.is_ne(Mc.Img.quan(p), 2) || d), f), hl)
  +g = Equal.cong(Bool, Bool, z => U32.is_ne(Mc.Img.quan(p), 0) && (U32.is_ne(Mc.Img.quan(p), 2) || z), d, El.Term.is_data(t), ed)
  +hl2 = Equal.trans(Bool, U32.is_ne(Mc.Img.quan(p), 0) && (U32.is_ne(Mc.Img.quan(p), 2) || El.Term.is_data(t)),
    U32.is_ne(Mc.Img.quan(p), 0) && (U32.is_ne(Mc.Img.quan(p), 2) || d), True{},
    Equal.sym(Bool, U32.is_ne(Mc.Img.quan(p), 0) && (U32.is_ne(Mc.Img.quan(p), 2) || d), U32.is_ne(Mc.Img.quan(p), 0) && (U32.is_ne(Mc.Img.quan(p), 2) || El.Term.is_data(t)), g), hl1)
  wfc.binds_q(p, q, t, hq, hl2)

def wfc.c1_am(+ds: List<&2, Bk.Def>, +h: Bk.Term, +h2: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +ax: Bk.Term,
  +hd: Bk.Term, +tl: Bk.Term, +rest: List<&2, A.Ag>, +p: Bk.Quan, +g: Bk.Term, +p2: Bk.Quan,
  +k1: List<&2, Word(8n)>, +hm: Bk.Term, +mm: Bk.Term,
  +ew: {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(ds, h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +eh: {h2 == Bk.Term.Lam{p, Bk.Term.Prj{g}} : Bk.Term},
  +eg: {g == Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}} : Bk.Term},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hbp: {El.Quan.binds(p, q, hd) == True{} : Bool},
  +hbp2: {El.Quan.binds(p2, q, tl) == True{} : Bool},
  +hn1: {Sd.Name.is_eq(Pg.Program.name.unit(), k1) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(ds, hm, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, hd}, e}}, rest) : A.AW}:
  +c1 = Equal.cong(Bk.Term, A.AW, z => A.AM.walk(ds, z, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), h2, Bk.Term.Lam{p, Bk.Term.Prj{g}}, eh)
  +e1 = wfc.am_lam(ds, p, Bk.Term.Prj{g}, e, q, k && True{}, hd, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}, hbp)
  +e2 = wfc.am_prj(ds, g, Con{A.Ag{q, k && True{}, hd}, e}, q, k, Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}, rest, hq)
  +c3 = Equal.cong(Bk.Term, A.AW, z => A.AM.walk(ds, z, Con{A.Ag{q, k && True{}, hd}, e}, Con{A.Ag{q, k && True{}, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), g, Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}, eg)
  +e3 = wfc.am_lam(ds, p2, Bk.Term.Mat{k1, hm, mm}, Con{A.Ag{q, k && True{}, hd}, e}, q, k && True{}, tl, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}, hbp2)
  +e4 = wfc.am_hit(ds, k1, hm, mm, Con{A.Ag{q, k && True{}, tl}, Con{A.Ag{q, k && True{}, hd}, e}}, q, k, Pg.Program.name.unit(), rest, hq, hn1)
  +c5 = Equal.cong(Bool, A.AW, z => A.AM.walk(ds, hm, Con{A.Ag{q, z, tl}, Con{A.Ag{q, z, hd}, e}}, rest), k && True{}, k, wfc.and_t(k))
  Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(ds, h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, hm, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, hd}, e}}, rest), ew,
   Equal.trans(A.AW, A.AM.walk(ds, h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, Bk.Term.Lam{p, Bk.Term.Prj{g}}, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, hm, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, hd}, e}}, rest), c1,
    Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Lam{p, Bk.Term.Prj{g}}, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, Bk.Term.Prj{g}, Con{A.Ag{q, k && True{}, hd}, e}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}), A.AM.walk(ds, hm, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, hd}, e}}, rest), e1,
     Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Prj{g}, Con{A.Ag{q, k && True{}, hd}, e}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}), A.AM.walk(ds, g, Con{A.Ag{q, k && True{}, hd}, e}, Con{A.Ag{q, k && True{}, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), A.AM.walk(ds, hm, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, hd}, e}}, rest), e2,
      Equal.trans(A.AW, A.AM.walk(ds, g, Con{A.Ag{q, k && True{}, hd}, e}, Con{A.Ag{q, k && True{}, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), A.AM.walk(ds, Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}, Con{A.Ag{q, k && True{}, hd}, e}, Con{A.Ag{q, k && True{}, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), A.AM.walk(ds, hm, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, hd}, e}}, rest), c3,
       Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}, Con{A.Ag{q, k && True{}, hd}, e}, Con{A.Ag{q, k && True{}, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), A.AM.walk(ds, Bk.Term.Mat{k1, hm, mm}, Con{A.Ag{q, k && True{}, tl}, Con{A.Ag{q, k && True{}, hd}, e}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}), A.AM.walk(ds, hm, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, hd}, e}}, rest), e3,
        Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Mat{k1, hm, mm}, Con{A.Ag{q, k && True{}, tl}, Con{A.Ag{q, k && True{}, hd}, e}}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}), A.AM.walk(ds, hm, Con{A.Ag{q, k && True{}, tl}, Con{A.Ag{q, k && True{}, hd}, e}}, rest), A.AM.walk(ds, hm, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, hd}, e}}, rest), e4, c5)))))))

# the walk of CASE2: λ p (Prj g) on the con arg binds hd and walks g on tl, ()
def wfc.c2_am(+ds: List<&2, Bk.Def>, +h: Bk.Term, +h2: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +ax: Bk.Term,
  +hd: Bk.Term, +tl: Bk.Term, +rest: List<&2, A.Ag>, +p: Bk.Quan, +g: Bk.Term,
  +ew: {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(ds, h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +eh: {h2 == Bk.Term.Lam{p, Bk.Term.Prj{g}} : Bk.Term},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hbp: {El.Quan.binds(p, q, hd) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(ds, g, Con{A.Ag{q, k, hd}, e}, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}) : A.AW}:
  +c1 = Equal.cong(Bk.Term, A.AW, z => A.AM.walk(ds, z, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), h2, Bk.Term.Lam{p, Bk.Term.Prj{g}}, eh)
  +e1 = wfc.am_lam(ds, p, Bk.Term.Prj{g}, e, q, k && True{}, hd, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}, hbp)
  +e2 = wfc.am_prj(ds, g, Con{A.Ag{q, k && True{}, hd}, e}, q, k, Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}, rest, hq)
  +c5 = Equal.cong(Bool, A.AW, z => A.AM.walk(ds, g, Con{A.Ag{q, z, hd}, e}, Con{A.Ag{q, z, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), k && True{}, k, wfc.and_t(k))
  Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(ds, h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, g, Con{A.Ag{q, k, hd}, e}, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), ew,
   Equal.trans(A.AW, A.AM.walk(ds, h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, Bk.Term.Lam{p, Bk.Term.Prj{g}}, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, g, Con{A.Ag{q, k, hd}, e}, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), c1,
    Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Lam{p, Bk.Term.Prj{g}}, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}), A.AM.walk(ds, Bk.Term.Prj{g}, Con{A.Ag{q, k && True{}, hd}, e}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}), A.AM.walk(ds, g, Con{A.Ag{q, k, hd}, e}, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), e1,
     Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Prj{g}, Con{A.Ag{q, k && True{}, hd}, e}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}), A.AM.walk(ds, g, Con{A.Ag{q, k && True{}, hd}, e}, Con{A.Ag{q, k && True{}, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), A.AM.walk(ds, g, Con{A.Ag{q, k, hd}, e}, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), e2, c5))))

# a Mat cell with the unit label: its term is a Mat whose name is ()
def wfc.mat_unit(+x: Hp.Cx, +M: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +hfixd: {Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(M)) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, c, 0n), t) == True{} : Bool},
  +hmu: {U32.is_eq(Hp.Tg(Lg.St.cells(M), c), Mc.T.mat()) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(M), c), Mc.N.unit()) == True{} : Bool},
  -G: Type,
  k: @+k1: List<&2, Word(8n)> -> @+hm: Bk.Term -> @+mm: Bk.Term -> @+et: {t == Bk.Term.Mat{k1, hm, mm} : Bk.Term} ->
    @+hn1: {Sd.Name.is_eq(Pg.Program.name.unit(), k1) == True{} : Bool} -> G) -> G:
  +cl = Lg.St.cells(M)
  +etg = Wk.wk.u32_eq_ok(Hp.Tg(cl, c), Mc.T.mat(), K.bool.and_l(U32.is_eq(Hp.Tg(cl, c), Mc.T.mat()), U32.is_eq(Hp.Fd(2n, cl, c), Mc.N.unit()), hmu))
  +efd = Wk.wk.u32_eq_ok(Hp.Fd(2n, cl, c), Mc.N.unit(), K.bool.and_r(U32.is_eq(Hp.Tg(cl, c), Mc.T.mat()), U32.is_eq(Hp.Fd(2n, cl, c), Mc.N.unit()), hmu))
  wfc.mat_of(t, wfc.tag_is(x, M, c, t, 14, hat, etg, {==}), G, k1 => hm => mm => et => (
    +hatm = {(%et : {Hp.V.is(Hp.V.at(x, M, c, 0n), _) == True{} : Bool}; hat) : {Hp.V.is(Hp.V.at(x, M, c, 0n), Bk.Term.Mat{k1, hm, mm}) == True{} : Bool}}
    +etm = Wk.wk.v_is_some(Hp.V.at(x, M, c, 0n), Bk.Term.Mat{k1, hm, mm}, hatm)
    +en2 = WP.wp.p1({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c)) == Some{k1} : Maybe<&2, List<&2, Word(8n)>>},
      {Hp.Fd(2n, cl, c) == Mc.Img.id(Hp.Cx.ks(x), k1, 0) : U32}, Wk.wk.v_mat_name(U32.to_nat(Lg.St.next(M)), x, cl, c, k1, hm, mm, etm))
    +ei2 = WP.wp.p2({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, cl, c)) == Some{k1} : Maybe<&2, List<&2, Word(8n)>>},
      {Hp.Fd(2n, cl, c) == Mc.Img.id(Hp.Cx.ks(x), k1, 0) : U32}, Wk.wk.v_mat_name(U32.to_nat(Lg.St.next(M)), x, cl, c, k1, hm, mm, etm))
    +hnm = wfc.lab_name(x, cl, Mc.N.unit(), Pg.Program.name.unit(), Wk.wk.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixd))
    +hid = wfc.lab_id(x, cl, Mc.N.unit(), Pg.Program.name.unit(), Wk.wk.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, cl, hfixd))
    +eiff = Wk.wk.name_eq_iff(Hp.Cx.ks(x), Mc.N.unit(), Hp.Fd(2n, cl, c), Pg.Program.name.unit(), k1, hnm, hid, en2, ei2)
    +h3e = {(%Equal.sym(U32, Hp.Fd(2n, cl, c), Mc.N.unit(), efd) : {U32.is_eq(Mc.N.unit(), _) == True{} : Bool}; Wk.wk.u32_eq_refl(Mc.N.unit())) :
      {U32.is_eq(Mc.N.unit(), Hp.Fd(2n, cl, c)) == True{} : Bool}}
    k(k1, hm, mm, et, Equal.trans(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), k1), U32.is_eq(Mc.N.unit(), Hp.Fd(2n, cl, c)), True{},
      Equal.sym(Bool, U32.is_eq(Mc.N.unit(), Hp.Fd(2n, cl, c)), Sd.Name.is_eq(Pg.Program.name.unit(), k1), eiff), h3e))))

# the shape λ p (Prj g) of h2, and the image facts of g
def wfc.shape2(+x: Hp.Cx, +M: Cr.Cir.State, +c2: U32, +h2: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +etl: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)) == 7 : U32},
  +etp: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))) == 11 : U32},
  -G: Type,
  k: @+p: Bk.Quan -> @+g: Bk.Term -> @+eh: {h2 == Bk.Term.Lam{p, Bk.Term.Prj{g}} : Bk.Term} ->
    @+himgg: {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)))) == True{} : Bool} ->
    @+hatg: {Hp.V.is(Hp.V.at(x, M, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), 0n), g) == True{} : Bool} ->
    @+hwing: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)))), x) == True{} : Bool} ->
    @+hath2: {Hp.V.is(Hp.V.at(x, M, Hp.Fd(2n, Lg.St.cells(M), c2), 0n), h2) == True{} : Bool} -> G) -> G:
  +cl = Lg.St.cells(M)
  +nx = U32.to_nat(Lg.St.next(M))
  +h2c = Hp.Fd(2n, cl, c2)
  +bc = Hp.Fd(2n, cl, h2c)
  +gc = Hp.Fd(2n, cl, bc)
  -IMH = {Hp.V.img(x, cl, h2c) == True{} : Bool}
  -ATH = {Hp.V.is(Hp.V.at(x, M, h2c, 0n), h2) == True{} : Bool}
  -WIH = {Hp.ImgOK.within(Hp.V.cells(nx, cl, h2c), x) == True{} : Bool}
  wfc.tri_elim(IMH, ATH, WIH, G, wfc.h2_img(x, M, c2, h2, h307, himg1, hat1, hwin1), himgh => hath => hwinh =>
    wfc.lam_of(h2, wfc.tag_is(x, M, h2c, h2, 7, hath, etl, {==}), G, p => b => eh2 => (
      +hatl = {(%eh2 : {Hp.V.is(Hp.V.at(x, M, h2c, 0n), _) == True{} : Bool}; hath) : {Hp.V.is(Hp.V.at(x, M, h2c, 0n), Bk.Term.Lam{p, b}) == True{} : Bool}}
      -IMB = {Hp.V.img(x, cl, bc) == True{} : Bool}
      -ATB = {Hp.V.is(Hp.V.at(x, M, bc, 0n), b) == True{} : Bool}
      -WIB = {Hp.ImgOK.within(Hp.V.cells(nx, cl, bc), x) == True{} : Bool}
      wfc.tri_elim(IMB, ATB, WIB, G, wfc.kid_img(x, M, h2c, Bk.Term.Lam{p, b}, b, 7, h307, himgh, hatl, hwinh, etl, {==}, {==}, {==}), himgb => hatb => hwinb =>
        wfc.prj_of(b, wfc.tag_is(x, M, bc, b, 11, hatb, etp, {==}), G, g => eb => (
          +hatp = {(%eb : {Hp.V.is(Hp.V.at(x, M, bc, 0n), _) == True{} : Bool}; hatb) : {Hp.V.is(Hp.V.at(x, M, bc, 0n), Bk.Term.Prj{g}) == True{} : Bool}}
          +eh = Equal.trans(Bk.Term, h2, Bk.Term.Lam{p, b}, Bk.Term.Lam{p, Bk.Term.Prj{g}}, eh2, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Lam{p, z}, b, Bk.Term.Prj{g}, eb))
          -IMG = {Hp.V.img(x, cl, gc) == True{} : Bool}
          -ATG = {Hp.V.is(Hp.V.at(x, M, gc, 0n), g) == True{} : Bool}
          -WIG = {Hp.ImgOK.within(Hp.V.cells(nx, cl, gc), x) == True{} : Bool}
          wfc.tri_elim(IMG, ATG, WIG, G, wfc.kid_img(x, M, bc, Bk.Term.Prj{g}, g, 11, h307, himgb, hatp, hwinb, etp, {==}, {==}, {==}),
            himgg => hatg => hwing => k(p, g, eh, himgg, hatg, hwing, hath))))))))

# CASE2's size: h2 = λ p (Prj g), so Prj h is at least size(g) + 3
def wfc.c2_sz(+h: Bk.Term, +h2: Bk.Term, +p: Bk.Quan, +g: Bk.Term,
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +eh: {h2 == Bk.Term.Lam{p, Bk.Term.Prj{g}} : Bk.Term}) ->
  N.Le(3n+Pg.Term.size(g), Pg.Term.size(Bk.Term.Prj{h})):
  +es = {Equal.cong(Bk.Term, Nat, z => 3n+Pg.Term.size(z), h2, Bk.Term.Lam{p, Bk.Term.Prj{g}}, eh) :
    {3n+Pg.Term.size(h2) == 5n+Pg.Term.size(g) : Nat}}
  +hA = {N.le_add_l(2n, 3n+Pg.Term.size(g)) : N.Le(3n+Pg.Term.size(g), 5n+Pg.Term.size(g))}
  +hB = N.le_rw_r(3n+Pg.Term.size(g), 5n+Pg.Term.size(g), 3n+Pg.Term.size(h2), Equal.sym(Nat, 3n+Pg.Term.size(h2), 5n+Pg.Term.size(g), es), hA)
  N.le_trans(3n+Pg.Term.size(g), 3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h}), hB,
    N.toLe(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h}), hsz))

# CASE2 after the two incs: the bind of the head into ca, the arg cells of the tail and (), the walk of g (the bind part)
def wfc.c2_bind(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +h2: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +hl: {wfc.lb(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))) == True{} : Bool},
  +htp: {U32.is_eq(Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Mc.T.prj()) == True{} : Bool},
  +p: Bk.Quan, +g: Bk.Term, +eh: {h2 == Bk.Term.Lam{p, Bk.Term.Prj{g}} : Bk.Term},
  +st2: Cr.Cir.State,
  +eregs2: {Lg.St.regs(st2) == [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>},
  +enx2: {Lg.St.next(st2) == Lg.St.next(M) : U32},
  +himg2: {I.ImgOK.agree(x, Lg.St.cells(M), Lg.St.cells(st2)) == True{} : Bool},
  +hstat2: {R.Stat(st2) == R.Stat(M) : Nat},
  +hfx2: {Lg.St.fixed(st2) == Lg.St.fixed(M) : Lg.St.Fixed},
  +hout2: {Lg.St.out(st2) == Lg.St.out(M) : List<&2, Word(8n)>},
  +houtn2: {Lg.St.outn(st2) == Lg.St.outn(M) : U32},
  +hs2: {Hp.H(x, Wk.wk.with_regs(st2, cregs), L, Con{Hp.Rt{Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, tl}, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, hd}, rs}}, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hkc2: {Hp.Fd(2n, Lg.St.cells(st2), ca) == Hp.Fd(2n, Lg.St.cells(M), ca) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([Mc.M.set(15n, Mc.M.f(0n, Mc.M.g(5n))), Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.f(1n, Mc.M.g(5n)), Mc.M.c(Mc.I.lab(Mc.N.unit())), Mc.M.c(0)}, Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.g(10n), Mc.M.g(12n), Mc.M.c(0)}, Mc.M.set(1n, Mc.M.g(10n)), Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)), Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), Mc.M.set(2n, Mc.M.g(5n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))), Mc.M.set(0n, Mc.M.g(14n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), st2, I.Cells.bytes(Hp.Cx.fi(x), N),
    z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wx = Hp.Fd(2n, cells, ca)
      +hdc = Hp.Fd(2n, cells, wx)
      +tlc = Hp.Fd(3n, cells, wx)
      +h2c = Hp.Fd(2n, cells, c2)
      +bc = Hp.Fd(2n, cells, h2c)
      +gc = Hp.Fd(2n, cells, bc)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +RS2 = {[tc, ca, ce, nn, 0, ca, wx, Hp.Qn(cells, ca), b8, b9, b10, hdc, tlc, h2c, gc, Hp.Tg(cells, wx), 0] : List<&2, U32>}
      +sw = Wk.wk.with_regs(M0, cregs)
      +tu = {Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}
      +ys2 = {Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, tu}, rest}} : List<&2, A.Ag>}
      -K4v = wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest)
      -K3 = {z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, B, K4v, Lg.No) : Cr.Cir.State -> Type}
      -K2 = {z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, B, K3, Lg.No) : Cr.Cir.State -> Type}
      -KK = {z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, B, K2, Lg.No) : Cr.Cir.State -> Type}
      # hd's data flag
      +hsc = {(%eax : {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, _}, rest}}, chs}}) == True{} : Bool}; hs) :
        {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.con(hd, tl)}, rest}}, chs}}) == True{} : Bool}}
      +hk2 = Up.up.cn.kid2(x, sw, L, wx, hd, tl, wfc.wx_held(x, sw, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.con(hd, tl), rest, hsc), htg)
      +nxn = U32.to_nat(next)
      +hha2 = K.bool.and_l(Hp.V.Held(x, sw, L, hdc, 0n, hd) && Hp.V.rc(nxn, cells, hdc, 0n), Hp.V.all.in(Hp.V.cells(nxn, cells, hdc), x, sw, L), hk2)
      +hvis2 = K.bool.and_r(Hp.V.in(x, sw, L, hdc), Hp.V.is(Hp.V.at(x, sw, hdc, 0n), hd), K.bool.and_l(Hp.V.Held(x, sw, L, hdc, 0n, hd), Hp.V.rc(nxn, cells, hdc, 0n), hha2))
      +hdd = Up.up.chk_data(x, cells, hdc, 0n, hd, Hp.view.chk(nxn, x, cells, hdc, 0n, hd, Wk.wk.v_is_some(Hp.V.at(x, sw, hdc, 0n), hd, hvis2)))
      +b1 = U32.is_eq(Hp.Tg(cells, h2c), Mc.T.lam())
      +b2 = U32.is_ne(Hp.Qn(cells, h2c), 0) && (U32.is_ne(Hp.Qn(cells, h2c), 2) || Hp.Fl(cells, hdc, Mc.F.data()))
      +etl = Wk.wk.u32_eq_ok(Hp.Tg(cells, h2c), Mc.T.lam(), K.bool.and_l(b1, b2, hl))
      +etp = Wk.wk.u32_eq_ok(Hp.Tg(cells, bc), Mc.T.prj(), htp)
      # the measures
      +hsg = wfc.c2_sz(h, h2, p, g, hsz, eh)
      ih2 = wfc.ih_down(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}, Bk.Term.Prj{g}, ih,
        N.le_trans(1n+Pg.Term.size(g), 3n+Pg.Term.size(g), Pg.Term.size(Bk.Term.Prj{h}), N.le_add_l(2n, 1n+Pg.Term.size(g)), hsg))
      +hB0 = wfc.c3_hB(L, N, h, Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), h2, hn, hsz)
      +hszg = Wk.wk.fromT(Nat.is_le(3n+Pg.Term.size(g), Pg.Term.size(Bk.Term.Prj{h})), hsg)
      # the bookkeeping of st2
      +hhw2 = Wk.wk.hw_trans(st0, M0, st2, Hp.Cx.fi(x), N, N, N, hhw, Wk.wk.hw_same_next(M0, st2, Hp.Cx.fi(x), N, enx2), N.le_refl(N), N.le_refl(N))
      +hst2 = {(%Equal.sym(Nat, R.Stat(st2), R.Stat(M0), hstat2) : {Nat.is_le(_, R.Stat(st0)) == True{} : Bool}; hst) : {Nat.is_le(R.Stat(st2), R.Stat(st0)) == True{} : Bool}}
      +hfxS = Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(M0), Lg.St.fixed(st0), hfx2, hfx)
      +houtS = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(M0), Lg.St.out(st0), hout2, hout)
      +houtnS = Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(M0), Lg.St.outn(st0), houtn2, houtn)
      +hnxM2 = {(%Equal.sym(U32, Lg.St.next(st2), next, enx2) : {U32.is_le(next, _) == True{} : Bool}; Wk.wk.u32_le_refl(next)) :
        {U32.is_le(next, Lg.St.next(st2)) == True{} : Bool}}
      # the unit label root, and ca's header
      +sw2 = Wk.wk.with_regs(st2, cregs)
      +CH = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +rts2 = {Con{Hp.Rt{tlc, 0n, tl}, Con{Hp.Rt{hdc, 0n, hd}, rs}} : List<&2, Hp.Rt>}
      +hU = Up.up.img_lab_root(x, sw2, L, rts2, fs, CH, Mc.N.unit(), Pg.Program.name.unit(), hs2,
        Up.up.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw2), Up.up.h_fixed(x, sw2, L, rts2, fs, CH, hs2)))
      +hgo2 = WP.wp.hgo_ca(x, sw2, L, rts2, fs, chs, ce, e, ca, A.Ag{q, k, ax}, rest, hs2)
      +hcs2 = Wk.wk.chs_con_cell(x, sw2, A.Ag{q, k, ax}, rest, ca, hgo2)
      +hca2 = Equal.trans(Bool, Lg.St.is_cell(st2, ca), Lg.St.is_cell(sw2, ca), True{},
        Equal.sym(Bool, Lg.St.is_cell(sw2, ca), Lg.St.is_cell(st2, ca), Wk.wk.with_regs_is_cell(st2, ca, cregs)), hcs2)
      +he15 = wfc.ef(st2, RS2, 0n, Mc.M.g(5n), ca, Wk.wk.wr_g(True{}, st2, RS2, 5n), hca2)
      -IMH = {Hp.V.img(x, cells, h2c) == True{} : Bool}
      -ATH = {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), h2) == True{} : Bool}
      -WIH = {Hp.ImgOK.within(Hp.V.cells(nxn, cells, h2c), x) == True{} : Bool}
      -IMB = {Hp.V.img(x, cells, bc) == True{} : Bool}
      -ATB = {Hp.V.is(Hp.V.at(x, M0, bc, 0n), Bk.Term.Prj{g}) == True{} : Bool}
      -WIB = {Hp.ImgOK.within(Hp.V.cells(nxn, cells, bc), x) == True{} : Bool}
      -IMG = {Hp.V.img(x, cells, gc) == True{} : Bool}
      -ATG = {Hp.V.is(Hp.V.at(x, M0, gc, 0n), g) == True{} : Bool}
      -WIG = {Hp.ImgOK.within(Hp.V.cells(nxn, cells, gc), x) == True{} : Bool}
      -IMF = {Hp.V.img(x, Lg.St.cells(st2), gc) == True{} : Bool}
      -ATF = {Hp.V.is(Hp.V.at(x, st2, gc, 0n), g) == True{} : Bool}
      -WIF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), gc), x) == True{} : Bool}
      +STM = {Cr.Cir.Stmt.seq{Mc.M.set(15n, Mc.M.f(0n, Mc.M.g(5n))), Wbd.wbd.s_bindp()} : Cr.Cir.Stmt}
      -G = Lg.Tot.go(funcs, True{}, STM, st2, B, KK, Lg.No)
      wfc.tri_elim(IMH, ATH, WIH, G, wfc.h2_img(x, M0, c2, h2, h307, himg1, hat1, hwin1), himgh => hath => hwinh => (
        +hatl = {(%eh : {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), _) == True{} : Bool}; hath) :
          {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), Bk.Term.Lam{p, Bk.Term.Prj{g}}) == True{} : Bool}}
        +hbp = wfc.binds_lb(p, q, hd, Hp.Qn(cells, h2c), Hp.Fl(cells, hdc, Mc.F.data()), wfc.lam_qn(x, M0, h2c, p, Bk.Term.Prj{g}, hatl), hdd, hq, K.bool.and_r(b1, b2, hl))
        +eam = wfc.c2_am(Hp.Cx.ds(x), h, h2, e, q, k, ax, hd, tl, rest, p, g, ew, eh, hq, hbp)
        wfc.tri_elim(IMB, ATB, WIB, G, wfc.kid_img(x, M0, h2c, Bk.Term.Lam{p, Bk.Term.Prj{g}}, Bk.Term.Prj{g}, 7, h307, himgh, hatl, hwinh, etl, {==}, {==}, {==}),
          himgb => hatb => hwinb =>
          wfc.tri_elim(IMG, ATG, WIG, G, wfc.kid_img(x, M0, bc, Bk.Term.Prj{g}, g, 11, h307, himgb, hatb, hwinb, etp, {==}, {==}, {==}),
            himgg => hatg => hwing =>
            wfc.tri_elim(IMF, ATF, WIF, G, Wk.wk.img_keep(x, M0, st2, gc, g, h307, himgg, hatg, hwing, himg2, hnxM2),
              himgf => hatf => hwinf => (
                tb = Wbd.wbd.bindp(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, g, ih2, q, k, ax, rest, ca, tc, ce, e, wx, Hp.Qn(cells, ca),
                  b8, b9, b10, h2c, gc, 0, hdc, hd, tlc, tl, st2, L, hU, hkc2, h307, himgf, hatf, hwinf, hB0,
                  l4 => hl4 => wfc.c3_hn4(L, N, h, Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), g, Wk.wk.pot(ys2), hn, hszg, Wk.wk.pot_le2(ys2), l4, hl4),
                  hhw2, hst2, hfxS, houtS, houtnS, KK,
                  s4 => hg => tw => Wk.wk.tot_nop(funcs, True{}, s4, B, K2, Lg.No,
                    wfc.sk_c2(funcs, s4, B, K4v, hg,
                      {(%Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(Hp.Cx.ds(x), g, Con{A.Ag{q, k, hd}, e}, ys2), eam) :
                        Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, B,
                          s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, B, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, s3), Lg.No), Lg.No); tw) : K4v(s4)})))
                t15 = WP.wp.set_seq_wr(funcs, True{}, 15n, Mc.M.f(0n, Mc.M.g(5n)), Wbd.wbd.s_bindp(), st2, RS2, B, KK, Hp.Fd(0n, Lg.St.cells(st2), ca), he15, {==}, tb)
                WP.wp.tot_coerce(funcs, True{}, STM, st2, Wk.wk.with_regs(st2, RS2), B, KK, Lg.No,
                  Equal.sym(Cr.Cir.State, Wk.wk.with_regs(st2, RS2), st2, WP.wp.state_of_regs(st2, RS2, eregs2)), t15)))))))

# measure facts: room for one new cell, given a term of size at least 2
def wfc.hb_gen(+a: Nat, +S: Nat, +P: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, S), P)), 2n+n) == True{} : Bool},
  +hs: N.Le(2n, S)) -> {Nat.is_le(1n+a, n) == True{} : Bool}:
  +S2 = Nat.mul(2n, S)
  +h4 = {Wk.wk.nat_mul_le_r(2n, 2n, S, hs) : N.Le(4n, S2)}
  +h4p = N.le_trans(4n, S2, Nat.add(S2, P), h4, N.le_add_r(S2, P))
  +hA = N.le_trans(Nat.add(a, 4n), Nat.add(a, Nat.add(S2, P)), 2n+n,
    Wk.wk.nat_add_le_r(a, 4n, Nat.add(S2, P), h4p), N.toLe(Nat.add(a, Nat.add(S2, P)), 2n+n, hn))
  +hB = N.le_rw_l(Nat.add(a, 4n), 4n+a, 2n+n, Wk.wk.nat_add_comm(a, 4n), hA)
  +hC = {N.weaken(1n+a, n, hB) : N.Le(1n+a, n)}
  Wk.wk.fromT(Nat.is_le(1n+a, n), hC)

# measure facts: the walk of a subterm s, with S at least s+2, and a new pot p of at most 2
def wfc.hn_gen(+a: Nat, +s: Nat, +S: Nat, +P: Nat, +p: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, S), P)), 2n+n) == True{} : Bool},
  +hs: N.Le(2n+s, S), +hp: {Nat.is_le(p, 2n) == True{} : Bool},
  +l4: Nat, +hl4: {Nat.is_le(l4, 1n+a) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, s), p)), 2n+n) == True{} : Bool}:
  +ms = Nat.mul(2n, s)
  +S2 = Nat.mul(2n, S)
  +Zt = Nat.add(a, 2n+ms)
  +hA = Wk.wk.nat_add_le_r(ms, p, 2n, N.toLe(p, 2n, hp))
  +hA2 = N.le_rw_r(Nat.add(ms, p), Nat.add(ms, 2n), 2n+ms, Wk.wk.nat_add_comm(ms, 2n), hA)
  +hD = {N.add_mono(l4, 1n+a, Nat.add(ms, p), 2n+ms, N.toLe(l4, 1n+a, hl4), hA2) : N.Le(Nat.add(l4, Nat.add(ms, p)), 1n+Zt)}
  +hE = N.le_succ(1n+Zt, 1n+Zt, N.le_refl(1n+Zt))
  +e2 = Equal.trans(Nat, Nat.add(a, 4n+ms), 1n+Nat.add(a, 3n+ms), 2n+Zt, N.add_succ_r(a, 3n+ms),
    Equal.cong(Nat, Nat, w => 1n+w, Nat.add(a, 3n+ms), 1n+Zt, N.add_succ_r(a, 2n+ms)))
  +hF = N.le_rw_r(1n+Zt, 2n+Zt, Nat.add(a, 4n+ms), Equal.sym(Nat, Nat.add(a, 4n+ms), 2n+Zt, e2), hE)
  +em = {Wk.wk.nat_mul2_add(2n, s) : {Nat.mul(2n, 2n+s) == 4n+ms : Nat}}
  +hm = N.le_rw_l(Nat.mul(2n, 2n+s), 4n+ms, S2, em, Wk.wk.nat_mul_le_r(2n, 2n+s, S, hs))
  +hm3 = N.le_trans(4n+ms, S2, Nat.add(S2, P), hm, N.le_add_r(S2, P))
  +hm4 = Wk.wk.nat_add_le_r(a, 4n+ms, Nat.add(S2, P), hm3)
  +hG = N.le_trans(Nat.add(l4, Nat.add(ms, p)), 1n+Zt, 2n+n, hD,
    N.le_trans(1n+Zt, Nat.add(a, 4n+ms), 2n+n, hF,
      N.le_trans(Nat.add(a, 4n+ms), Nat.add(a, Nat.add(S2, P)), 2n+n, hm4, N.toLe(Nat.add(a, Nat.add(S2, P)), 2n+n, hn))))
  Wk.wk.fromT(Nat.is_le(Nat.add(l4, Nat.add(ms, p)), 2n+n), hG)

# CASE1's size: h2 = λ p (Prj (λ p2 (Mat k1 hm mm))), so Prj h is at least size(hm) + 7
def wfc.c1_sz(+h: Bk.Term, +h2: Bk.Term, +p: Bk.Quan, +g: Bk.Term, +p2: Bk.Quan, +k1: List<&2, Word(8n)>, +hm: Bk.Term, +mm: Bk.Term,
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +eh: {h2 == Bk.Term.Lam{p, Bk.Term.Prj{g}} : Bk.Term},
  +eg: {g == Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}} : Bk.Term}) ->
  N.Le(7n+Pg.Term.size(hm), Pg.Term.size(Bk.Term.Prj{h})):
  +X = Nat.add(Pg.Term.size(hm), Pg.Term.size(mm))
  +et = Equal.trans(Bk.Term, h2, Bk.Term.Lam{p, Bk.Term.Prj{g}}, Bk.Term.Lam{p, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}}}, eh,
    Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Lam{p, Bk.Term.Prj{z}}, g, Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}, eg))
  +es = {Equal.cong(Bk.Term, Nat, z => 3n+Pg.Term.size(z), h2, Bk.Term.Lam{p, Bk.Term.Prj{Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}}}, et) :
    {3n+Pg.Term.size(h2) == 7n+X : Nat}}
  +hA = {N.le_add_r(Pg.Term.size(hm), Pg.Term.size(mm)) : N.Le(7n+Pg.Term.size(hm), 7n+X)}
  +hB = N.le_rw_r(7n+Pg.Term.size(hm), 7n+X, 3n+Pg.Term.size(h2), Equal.sym(Nat, 3n+Pg.Term.size(h2), 7n+X, es), hA)
  N.le_trans(7n+Pg.Term.size(hm), 3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h}), hB,
    N.toLe(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h}), hsz))

# fields 2 and 3 of the cell c agree in m and m2
def wfc.S23(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32) -> Bool:
  U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c))

def wfc.s23_of_same(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {wfc.S23(m, m2, c) == True{} : Bool}:
  +A0 = U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c))
  +A2 = U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))
  +A3 = U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c))
  K.bool.and_i(A2, A3, K.bool.and_r(A0, A2, K.bool.and_l(A0 && A2, A3, h)), K.bool.and_r(A0 && A2, A3, h))

def wfc.nat_lt_of_not_le(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == False{} : Bool}) -> N.Le(1n+b, a):
  match a b:
    case 0n 0n:
      K.bool.tf(N.Le(1n, 0n), h)
    case 0n 1n+b2:
      K.bool.tf(N.Le(2n+b2, 0n), h)
    case 1n+a2 0n:
      {N.le_zero(a2) : N.Le(1n, 1n+a2)}
    case 1n+a2 1n+b2:
      wfc.nat_lt_of_not_le(a2, b2, h)

# a table cell of the range keeps its fields 2 and 3
def wfc.tbl_at(+n: Nat, +start: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree.tbl(n, start, m, m2) == True{} : Bool},
  +hle: N.Le(U32.to_nat(start), U32.to_nat(c)),
  +hlt: N.Le(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), n))) ->
  {wfc.S23(m, m2, c) == True{} : Bool}:
  match n:
    case 0n:
      +h1 = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c), hlt,
        N.le_rw_l(U32.to_nat(start), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c),
          Equal.sym(Nat, Nat.add(U32.to_nat(start), 0n), U32.to_nat(start), N.add_zero(U32.to_nat(start))), hle))
      Empty.absurd({wfc.S23(m, m2, c) == True{} : Bool}, N.not_succ_le(U32.to_nat(c), h1))
    case 1n+j:
      +A1 = U32.is_eq(Hp.Fd(1n, m2, start), Hp.Fd(1n, m, start))
      +A2 = U32.is_eq(Hp.Fd(2n, m2, start), Hp.Fd(2n, m, start))
      +A3 = U32.is_eq(Hp.Fd(3n, m2, start), Hp.Fd(3n, m, start))
      +hs = K.bool.and_l(A1 && A2 && A3, I.ImgOK.agree.tbl(j, U32.inc(start), m, m2), ha)
      +hr = K.bool.and_r(A1 && A2 && A3, I.ImgOK.agree.tbl(j, U32.inc(start), m, m2), ha)
      +hs23 = K.bool.and_i(A2, A3, K.bool.and_r(A1, A2, K.bool.and_l(A1 && A2, A3, hs)), K.bool.and_r(A1 && A2, A3, hs))
      K.bool.case(U32.is_eq(start, c), {wfc.S23(m, m2, c) == True{} : Bool},
        heq => (
          %Up.up.u32_eq_ok(start, c, heq) : {wfc.S23(m, m2, _) == True{} : Bool}
          hs23),
        hne => (
          +hne_n = K.bool.case(Nat.is_eq(U32.to_nat(start), U32.to_nat(c)), {Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool},
            ht => (
              +eu = Up.up.u32_eq_of_nat_eq(start, c, K.nat.is_eq_ok(U32.to_nat(start), U32.to_nat(c), ht))
              K.bool.tf2({Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool}, U32.is_eq(start, c),
                (%eu : {U32.is_eq(start, _) == True{} : Bool}; Up.up.u32_eq_refl(start)), hne)),
            hf => hf)
          +hst_lt = Up.up.nat_le_succ_of_lt(U32.to_nat(start), U32.to_nat(c),
            Up.up.nat_lt_of_le_ne(U32.to_nat(start), U32.to_nat(c), Up.up.fromT(Nat.is_le(U32.to_nat(start), U32.to_nat(c)), hle), hne_n))
          +einc = Up.up.u32_inc_nat_lt(start, c, hst_lt)
          +hle2 = N.le_rw_l(1n+U32.to_nat(start), U32.to_nat(U32.inc(start)), U32.to_nat(c),
            Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc), hst_lt)
          +hlt2 = N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 1n+j), Nat.add(U32.to_nat(U32.inc(start)), j),
            Equal.trans(Nat, Nat.add(U32.to_nat(start), 1n+j), 1n+Nat.add(U32.to_nat(start), j), Nat.add(U32.to_nat(U32.inc(start)), j),
              N.add_succ_r(U32.to_nat(start), j),
              Equal.cong(Nat, Nat, z => Nat.add(z, j), 1n+U32.to_nat(start), U32.to_nat(U32.inc(start)),
                Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc))), hlt)
          wfc.tbl_at(j, U32.inc(start), m, m2, c, hr, hle2, hlt2)))

# the bridge: an image cell (V.img) keeps its fields 2 and 3 under ImgOK.agree
def wfc.img_s23(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, m, c) == True{} : Bool}) ->
  {wfc.S23(m, m2, c) == True{} : Bool}:
  +h307_n = Z.le.of(307, Hp.Cx.im(x), h307)
  +G1 = I.ImgOK.agree.go(282n, 1, m, m2)
  +GTB = I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2)
  +G2 = I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2)
  +hbody = Up.up.or_elim(U32.is_lt(Hp.Cx.im(x), 307), G1 && GTB && G2, {G1 && GTB && G2 == True{} : Bool}, I.ImgOK.agree.unf(x, m, m2, ha),
    hlt => Empty.absurd({G1 && GTB && G2 == True{} : Bool},
      N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), 307n, U32.to_nat(Hp.Cx.im(x)),
        Z.lt.of(Hp.Cx.im(x), 307, hlt), h307_n))),
    hr => hr)
  +hg1 = K.bool.and_l(G1, GTB, K.bool.and_l(G1 && GTB, G2, hbody))
  +hgt = K.bool.and_r(G1, GTB, K.bool.and_l(G1 && GTB, G2, hbody))
  +hg2 = K.bool.and_r(G1 && GTB, G2, hbody)
  +NZB = Bool.not(U32.is_zero(c))
  +LEB = U32.is_le(c, Hp.Cx.im(x))
  +hnl = K.bool.and_l(NZB && LEB, Hp.Fl(m, c, Mc.F.static()), himg)
  +h1 = Z.nz.of(c, K.bool.not_t(U32.is_zero(c), K.bool.and_l(NZB, LEB, hnl)))
  +h2 = Z.le.of(c, Hp.Cx.im(x), K.bool.and_r(NZB, LEB, hnl))
  +cn = U32.to_nat(c)
  K.bool.case(Nat.is_le(cn, 282n), {wfc.S23(m, m2, c) == True{} : Bool},
    hlo => wfc.s23_of_same(m, m2, c, Up.up.imgok_agree_go_at(282n, 1, m, m2, c, hg1, h1, N.toLe(cn, 282n, hlo))),
    hhi => K.bool.case(Nat.is_le(cn, 307n), {wfc.S23(m, m2, c) == True{} : Bool},
      htb => wfc.tbl_at(25n, Mc.I.table(), m, m2, c, hgt, wfc.nat_lt_of_not_le(cn, 282n, hhi), N.toLe(cn, 307n, htb)),
      hbk => (
        +esum = Equal.trans(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
          1n+Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)),
          {==},
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), U32.to_nat(Hp.Cx.im(x)),
            Equal.trans(Nat, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
              Nat.add(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), 307n), U32.to_nat(Hp.Cx.im(x)),
              Z.add.comm(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), Z.sub.add(U32.to_nat(Hp.Cx.im(x)), 307n, h307_n))))
        +hlt = N.le_rw_r(1n+cn, 1n+U32.to_nat(Hp.Cx.im(x)), Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
          Equal.sym(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)), esum), h2)
        wfc.s23_of_same(m, m2, c, Up.up.imgok_agree_go_at(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2, c, hg2,
          wfc.nat_lt_of_not_le(cn, 307n, hbk), hlt)))))

def wfc.s23_fd2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {wfc.S23(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  Wk.wk.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h))

def wfc.s23_fd3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {wfc.S23(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  Wk.wk.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h))

# CASE1 helpers for the bind
# the hit branch hm is smaller than Prj h
def wfc.c1_le(+h: Bk.Term, +h2: Bk.Term, +p: Bk.Quan, +g: Bk.Term, +p2: Bk.Quan, +k1: List<&2, Word(8n)>, +hm: Bk.Term, +mm: Bk.Term,
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}, +eh: {h2 == Bk.Term.Lam{p, Bk.Term.Prj{g}} : Bk.Term}, +eg: {g == Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}} : Bk.Term}) -> N.Le(Pg.Term.size(Bk.Term.Prj{hm}), Pg.Term.size(Bk.Term.Prj{h})):
  +h7 = wfc.c1_sz(h, h2, p, g, p2, k1, hm, mm, hsz, eh, eg)
  N.le_trans(1n+Pg.Term.size(hm), 7n+Pg.Term.size(hm), Pg.Term.size(Bk.Term.Prj{h}), {N.le_add_l(6n, 1n+Pg.Term.size(hm)) : N.Le(1n+Pg.Term.size(hm), 7n+Pg.Term.size(hm))}, h7)

def wfc.c1_hB(+L: List<&2, U32>, +N: Nat, +h: Bk.Term, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +h2: Bk.Term,
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool}, +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}) -> {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool}:
  +HN = Pg.Term.size(h2)
  +h2s = N.le_trans(2n, 3n+HN, Pg.Term.size(Bk.Term.Prj{h}), {N.le_add_r(2n, 1n+HN) : N.Le(2n, 3n+HN)}, N.toLe(3n+HN, Pg.Term.size(Bk.Term.Prj{h}), hsz))
  wfc.hb_gen(List.length(&2, U32, L), Pg.Term.size(Bk.Term.Prj{h}), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), N, hn, h2s)

def wfc.c1_hn4(+L: List<&2, U32>, +N: Nat, +h: Bk.Term, +h2: Bk.Term, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +hd: Bk.Term, +tl: Bk.Term, +p: Bk.Quan, +g: Bk.Term, +p2: Bk.Quan, +k1: List<&2, Word(8n)>, +hm: Bk.Term, +mm: Bk.Term,
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool}, +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}, +eh: {h2 == Bk.Term.Lam{p, Bk.Term.Prj{g}} : Bk.Term}, +eg: {g == Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}} : Bk.Term}, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term}) ->
  @+l4: Nat -> @+hl4: {Nat.is_le(l4, 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(hm)), Wk.wk.pot(rest))), 2n+N) == True{} : Bool}:
  l4 => hl4 => wfc.hn_gen(List.length(&2, U32, L), Pg.Term.size(hm), Pg.Term.size(Bk.Term.Prj{h}), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), Wk.wk.pot(rest), N, hn,
    N.le_trans(2n+Pg.Term.size(hm), 7n+Pg.Term.size(hm), Pg.Term.size(Bk.Term.Prj{h}), {N.le_add_l(5n, 2n+Pg.Term.size(hm)) : N.Le(2n+Pg.Term.size(hm), 7n+Pg.Term.size(hm))}, wfc.c1_sz(h, h2, p, g, p2, k1, hm, mm, hsz, eh, eg)), Wk.wk.pot_le2(rest), l4, hl4)

# CASE1: from the λ cell gc, the Mat cell f2(gc), its aux cell and the hit cell f2(aux), in M
def wfc.c1_imgs(+x: Hp.Cx, +M: Cr.Cir.State, +gc: U32, +p2: Bk.Quan, +k1: List<&2, Word(8n)>, +hm: Bk.Term, +mm: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himgg: {Hp.V.img(x, Lg.St.cells(M), gc) == True{} : Bool},
  +hatg: {Hp.V.is(Hp.V.at(x, M, gc, 0n), Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}) == True{} : Bool},
  +hwing: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), gc), x) == True{} : Bool}, -G: Type,
  k: @+himgm: {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)) == True{} : Bool} -> @+himgp: {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc))) == True{} : Bool} ->
    @+himgt: {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))) == True{} : Bool} -> @+hatt: {Hp.V.is(Hp.V.at(x, M, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc))), 0n), hm) == True{} : Bool} -> @+hwint: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))), x) == True{} : Bool} -> G) -> G:
  +etl = Wk.wk.tag_of(x, M, gc, Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}, 7, {==}, hatg, {==})
  -IM = {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)) == True{} : Bool}
  -AM = {Hp.V.is(Hp.V.at(x, M, Hp.Fd(2n, Lg.St.cells(M), gc), 0n), Bk.Term.Mat{k1, hm, mm}) == True{} : Bool}
  -WM = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)), x) == True{} : Bool}
  -IT = {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))) == True{} : Bool}
  -AT = {Hp.V.is(Hp.V.at(x, M, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc))), 0n), hm) == True{} : Bool}
  -WT = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))), x) == True{} : Bool}
  wfc.tri_elim(IM, AM, WM, G, wfc.kid_img(x, M, gc, Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}, Bk.Term.Mat{k1, hm, mm}, 7, h307, himgg, hatg, hwing, etl, {==}, {==}, {==}),
    himgm => hatm => hwinm => (
      +etm = Wk.wk.tag_of(x, M, Hp.Fd(2n, Lg.St.cells(M), gc), Bk.Term.Mat{k1, hm, mm}, 14, {==}, hatm, {==})
      wfc.mat_aux_elim(x, M, Hp.Fd(2n, Lg.St.cells(M), gc), hm, mm, G, Wk.wk.img_mat_aux(x, M, Hp.Fd(2n, Lg.St.cells(M), gc), k1, hm, mm, h307, himgm, hatm, hwinm, etm),
        himgp => qh => qm => wfc.tri_elim(IT, AT, WT, G, qh, himgt => hatt => hwint => k(himgm, himgp, himgt, hatt, hwint)))))

# a cell of the image (nonzero, at most im) is a cell of any state whose image bound is im
def wfc.is_cell_of(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +eim: {Hp.Cx.im(x) == Lg.St.image(st) : U32},
  +h: {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  +h2 = {(%eim : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; h) :
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)) == True{} : Bool}}
  K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)), U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), h2)

def wfc.img_nzle(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +h: {Hp.V.img(x, m, c) == True{} : Bool}) ->
  {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}:
  K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), h)

# the eval of f2(f3(f2 g14)) in a later state Y that keeps the image
def wfc.c1_hX_at(+x: Hp.Cx, +M: Cr.Cir.State, +st2: Cr.Cir.State, +cregs: List<&2, U32>, +tc: U32, +ca: U32, +e: List<&2, A.Ag>,
  +wx: U32, +wq: U32, +r8: U32, +r9: U32, +za: U32, +zb: U32, +r13: U32, +gc: U32, +r15: U32,
  +p2: Bk.Quan, +k1: List<&2, Word(8n)>, +hm: Bk.Term, +mm: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himgg: {Hp.V.img(x, Lg.St.cells(M), gc) == True{} : Bool},
  +hatg: {Hp.V.is(Hp.V.at(x, M, gc, 0n), Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}) == True{} : Bool},
  +hwing: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), gc), x) == True{} : Bool},
  +himg2: {I.ImgOK.agree(x, Lg.St.cells(M), Lg.St.cells(st2)) == True{} : Bool},
  +enx2: {Lg.St.next(st2) == Lg.St.next(M) : U32},
  +Y: Cr.Cir.State, +hfx: {Hp.Fix(x, Wk.wk.with_regs(Y, cregs)) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st2), Lg.St.cells(Y)) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n)))), Wk.wk.with_regs(Y, [tc, Hp.Fd(1n, Lg.St.cells(st2), ca), R.Alloc.cell(st2), U32.from_nat(2n+List.length(&2, A.Ag, e)), 0, ca, wx, wq, r8, r9, R.Alloc.cell(st2), za, zb, r13, gc, r15, 0])) == Some{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))} : Maybe<&2, U32>}:
  match Y:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +Y0 = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +RSY = {[tc, Hp.Fd(1n, Lg.St.cells(st2), ca), R.Alloc.cell(st2), U32.from_nat(2n+List.length(&2, A.Ag, e)), 0, ca, wx, wq, r8, r9, R.Alloc.cell(st2), za, zb, r13, gc, r15, 0] : List<&2, U32>}
      +S = Wk.wk.with_regs(Y0, RSY)
      +cl = Lg.St.cells(M)
      +mc = Hp.Fd(2n, Lg.St.cells(M), gc)
      +aux = Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc))
      +eim = {Wk.wk.fix_im_eq(x, Wk.wk.with_regs(Y0, cregs), hfx) : {Hp.Cx.im(x) == Lg.St.image(S) : U32}}
      +hagMY = Wk.wk.imgok_agree_trans(x, cl, Lg.St.cells(st2), cy, himg2, hag)
      -G = {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n)))), S) == Some{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))} : Maybe<&2, U32>}
      wfc.c1_imgs(x, M, gc, p2, k1, hm, mm, h307, himgg, hatg, hwing, G, himgm => himgp => himgt => hatt => hwint => (
        +s1 = wfc.s23_fd2(cl, cy, gc, wfc.img_s23(x, cl, cy, gc, hagMY, h307, himgg))
        +s2 = wfc.s23_fd3(cl, cy, mc, wfc.img_s23(x, cl, cy, mc, hagMY, h307, himgm))
        +s3 = wfc.s23_fd2(cl, cy, aux, wfc.img_s23(x, cl, cy, aux, hagMY, h307, himgp))
        +h0 = Wk.wk.wr_g(True{}, Y0, RSY, 14n)
        +e1 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(14n), S, gc, h0, wfc.is_cell_of(x, S, gc, eim, wfc.img_nzle(x, cl, gc, himgg)))
        +e1b = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(14n)), S), Some{Hp.Fd(2n, cy, gc)}, Some{mc}, e1,
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, cy, gc), mc, s1))
        +e2 = Wk.wk.eval_field(True{}, 3n, Mc.M.f(2n, Mc.M.g(14n)), S, mc, e1b, wfc.is_cell_of(x, S, mc, eim, wfc.img_nzle(x, cl, mc, himgm)))
        +e2b = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n))), S), Some{Hp.Fd(3n, cy, mc)}, Some{aux}, e2,
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(3n, cy, mc), aux, s2))
        +e3 = Wk.wk.eval_field(True{}, 2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n))), S, aux, e2b, wfc.is_cell_of(x, S, aux, eim, wfc.img_nzle(x, cl, aux, himgp)))
        Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n)))), S), Some{Hp.Fd(2n, cy, aux)}, Some{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))}, e3,
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, cy, aux), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc))), s3))))

# the hit branch's cell f2(f3(f2 gc)) and its image facts, kept from M to st2
def wfc.c1_tcf(+x: Hp.Cx, +M: Cr.Cir.State, +st2: Cr.Cir.State, +gc: U32, +p2: Bk.Quan, +k1: List<&2, Word(8n)>, +hm: Bk.Term, +mm: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himgg: {Hp.V.img(x, Lg.St.cells(M), gc) == True{} : Bool},
  +hatg: {Hp.V.is(Hp.V.at(x, M, gc, 0n), Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}) == True{} : Bool},
  +hwing: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), gc), x) == True{} : Bool},
  +himg2: {I.ImgOK.agree(x, Lg.St.cells(M), Lg.St.cells(st2)) == True{} : Bool},
  +enx2: {Lg.St.next(st2) == Lg.St.next(M) : U32}) ->
  {Hp.V.img(x, Lg.St.cells(st2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, st2, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc))), 0n), hm) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))), x) == True{} : Bool}):
  +hnle = {(%Equal.sym(U32, Lg.St.next(st2), Lg.St.next(M), enx2) : {U32.is_le(Lg.St.next(M), _) == True{} : Bool}; Wk.wk.u32_le_refl(Lg.St.next(M))) :
    {U32.is_le(Lg.St.next(M), Lg.St.next(st2)) == True{} : Bool}}
  wfc.c1_imgs(x, M, gc, p2, k1, hm, mm, h307, himgg, hatg, hwing,
    {Hp.V.img(x, Lg.St.cells(st2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))) == True{} : Bool} &
    ({Hp.V.is(Hp.V.at(x, st2, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc))), 0n), hm) == True{} : Bool} &
     {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))), x) == True{} : Bool}),
    himgm => himgp => himgt => hatt => hwint => Wk.wk.img_keep(x, M, st2, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc))), hm, h307, himgt, hatt, hwint, himg2, hnle))

# the eval of f2(f3(f2 g14)) in any later state that keeps the image
def wfc.c1_hX(+x: Hp.Cx, +M: Cr.Cir.State, +st2: Cr.Cir.State, +cregs: List<&2, U32>, +tc: U32, +ca: U32, +e: List<&2, A.Ag>,
  +wx: U32, +wq: U32, +r8: U32, +r9: U32, +za: U32, +zb: U32, +r13: U32, +gc: U32, +r15: U32,
  +p2: Bk.Quan, +k1: List<&2, Word(8n)>, +hm: Bk.Term, +mm: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himgg: {Hp.V.img(x, Lg.St.cells(M), gc) == True{} : Bool},
  +hatg: {Hp.V.is(Hp.V.at(x, M, gc, 0n), Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}) == True{} : Bool},
  +hwing: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), gc), x) == True{} : Bool},
  +himg2: {I.ImgOK.agree(x, Lg.St.cells(M), Lg.St.cells(st2)) == True{} : Bool},
  +enx2: {Lg.St.next(st2) == Lg.St.next(M) : U32}) ->
  @+Y: Cr.Cir.State -> @+hfx: {Hp.Fix(x, Wk.wk.with_regs(Y, cregs)) == True{} : Bool} ->
  @+hag: {I.ImgOK.agree(x, Lg.St.cells(st2), Lg.St.cells(Y)) == True{} : Bool} ->
  @+hnx: {U32.is_le(Lg.St.next(st2), Lg.St.next(Y)) == True{} : Bool} ->
  {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n)))), Wk.wk.with_regs(Y, [tc, Hp.Fd(1n, Lg.St.cells(st2), ca), R.Alloc.cell(st2), U32.from_nat(2n+List.length(&2, A.Ag, e)), 0, ca, wx, wq, r8, r9, R.Alloc.cell(st2), za, zb, r13, gc, r15, 0])) == Some{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), gc)))} : Maybe<&2, U32>}:
  Y => hfx => hag => hnx => wfc.c1_hX_at(x, M, st2, cregs, tc, ca, e, wx, wq, r8, r9, za, zb, r13, gc, r15, p2, k1, hm, mm, h307, himgg, hatg, hwing, himg2, enx2, Y, hfx, hag)

# CASE1 after the two incs: the binds of the head and the tail, the walk of the hit branch hm (the bind part)
def wfc.c1_bind(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +h2: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +hl: {wfc.lb(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))) == True{} : Bool},
  +htp: {U32.is_eq(Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Mc.T.prj()) == True{} : Bool},
  +hl14: {wfc.lb(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))) == True{} : Bool},
  +hmu: {U32.is_eq(Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))))), Mc.T.mat()) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))))), Mc.N.unit()) == True{} : Bool},
  +p: Bk.Quan, +g: Bk.Term, +eh: {h2 == Bk.Term.Lam{p, Bk.Term.Prj{g}} : Bk.Term},
  +p2: Bk.Quan, +k1: List<&2, Word(8n)>, +hm: Bk.Term, +mm: Bk.Term,
  +eg: {g == Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}} : Bk.Term},
  +hn1: {Sd.Name.is_eq(Pg.Program.name.unit(), k1) == True{} : Bool},
  +eam: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), hm, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, hd}, e}}, rest) : A.AW},
  +himgg: {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)))) == True{} : Bool},
  +hatgm: {Hp.V.is(Hp.V.at(x, M, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), 0n), Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}) == True{} : Bool},
  +hwing: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)))), x) == True{} : Bool},
  +st2: Cr.Cir.State,
  +eregs2: {Lg.St.regs(st2) == [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>},
  +enx2: {Lg.St.next(st2) == Lg.St.next(M) : U32},
  +himg2: {I.ImgOK.agree(x, Lg.St.cells(M), Lg.St.cells(st2)) == True{} : Bool},
  +hstat2: {R.Stat(st2) == R.Stat(M) : Nat},
  +hfx2: {Lg.St.fixed(st2) == Lg.St.fixed(M) : Lg.St.Fixed},
  +hout2: {Lg.St.out(st2) == Lg.St.out(M) : List<&2, Word(8n)>},
  +houtn2: {Lg.St.outn(st2) == Lg.St.outn(M) : U32},
  +hs2: {Hp.H(x, Wk.wk.with_regs(st2, cregs), L, Con{Hp.Rt{Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, tl}, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, hd}, rs}}, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hkc2: {Hp.Fd(2n, Lg.St.cells(st2), ca) == Hp.Fd(2n, Lg.St.cells(M), ca) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)), Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(12n), Mc.M.c(0)}, Mc.M.set(2n, Mc.M.g(10n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))), Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n))))), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), st2, I.Cells.bytes(Hp.Cx.fi(x), N),
    z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c2()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No), Lg.No):
  +funcs = R.Funcs(extra)
  +B = I.Cells.bytes(Hp.Cx.fi(x), N)
  -K4v = wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest)
  -K2 = {z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c2()), Cr.Cir.Stmt.nop{}}, z, B, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, B, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, B, K4v, Lg.No), Lg.No), Lg.No) : Cr.Cir.State -> Type}
  +RSG = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>}
  +hY = Hp.h.rts_swap(x, Wk.wk.with_regs(st2, cregs), L, [], Hp.Rt{Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, tl}, Hp.Rt{Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0n, hd}, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, hs2)
  ih2 = wfc.ih_down(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}, Bk.Term.Prj{hm}, ih, wfc.c1_le(h, h2, p, g, p2, k1, hm, mm, hsz, eh, eg))
  +hhwY = Wk.wk.hw_trans(st0, M, st2, Hp.Cx.fi(x), N, N, N, hhw, Wk.wk.hw_same_next(M, st2, Hp.Cx.fi(x), N, enx2), N.le_refl(N), N.le_refl(N))
  +hstY = {(%Equal.sym(Nat, R.Stat(st2), R.Stat(M), hstat2) : {Nat.is_le(_, R.Stat(st0)) == True{} : Bool}; hst) : {Nat.is_le(R.Stat(st2), R.Stat(st0)) == True{} : Bool}}
  +hfxY = Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(M), Lg.St.fixed(st0), hfx2, hfx)
  +houtY = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(M), Lg.St.out(st0), hout2, hout)
  +houtnY = Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(M), Lg.St.outn(st0), houtn2, houtn)
  -IMF = {Hp.V.img(x, Lg.St.cells(st2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))))))) == True{} : Bool}
  -ATF = {Hp.V.is(Hp.V.at(x, st2, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)))))), 0n), hm) == True{} : Bool}
  -WIF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))))))), x) == True{} : Bool}
  -G = Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)), Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(12n), Mc.M.c(0)}, Mc.M.set(2n, Mc.M.g(10n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))), Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n))))), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), st2, B, K2, Lg.No)
  wfc.tri_elim(IMF, ATF, WIF, G, wfc.c1_tcf(x, M, st2, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), p2, k1, hm, mm, h307, himgg, hatgm, hwing, himg2, enx2), himgf => hatf => hwinf => (
    t = Wbd.wbd.bind2_c(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, hm, ih2, q, k, ax, rest, ca, tc, ce, e, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0,
      Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), hd, Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), tl, st2, L, hY, hkc2, Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n)))), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)))))),
      wfc.c1_hX(x, M, st2, cregs, tc, ca, e, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), p2, k1, hm, mm, h307, himgg, hatgm, hwing, himg2, enx2),
      h307, himgf, hatf, hwinf,
      wfc.c1_hB(L, N, h, q, k, ax, rest, h2, hn, hsz),
      wfc.c1_hn4(L, N, h, h2, q, k, ax, rest, hd, tl, p, g, p2, k1, hm, mm, hn, hsz, eh, eg, eax),
      hhwY, hstY, hfxY, houtY, houtnY, K2,
      s4 => hg => tw => wfc.sk_c1(funcs, s4, B, K4v, hg,
        {(%Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(Hp.Cx.ds(x), hm, Con{A.Ag{q, k, tl}, Con{A.Ag{q, k, hd}, e}}, rest), eam) : Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, B,
          s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, B, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, s3), Lg.No), Lg.No); tw) : K4v(s4)}))
    WP.wp.tot_coerce(funcs, True{}, Wbd.wbd.s_bind2_c(Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n))))), st2, Wk.wk.with_regs(st2, RSG), B, K2, Lg.No,
      Equal.sym(Cr.Cir.State, Wk.wk.with_regs(st2, RSG), st2, WP.wp.state_of_regs(st2, RSG, eregs2)), t)))

# CASE2: λ, Prj, then a bind of the head; the tail and () stay as arguments
def wfc.case2(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +h2: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +hl: {wfc.lb(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))) == True{} : Bool},
  +htp: {U32.is_eq(Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Mc.T.prj()) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c2()), Cr.Cir.Stmt.nop{}},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N),
    z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wx = Hp.Fd(2n, cells, ca)
      +hdc = Hp.Fd(2n, cells, wx)
      +tlc = Hp.Fd(3n, cells, wx)
      +h2c = Hp.Fd(2n, cells, c2)
      +bc = Hp.Fd(2n, cells, h2c)
      +gc = Hp.Fd(2n, cells, bc)
      +mc = Hp.Fd(2n, cells, gc)
      +RS2 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, Hp.Qn(cells, ca), b8, b9, b10, hdc, tlc, h2c, gc, Hp.Tg(cells, wx), 0] : List<&2, U32>}
      +S2 = Wk.wk.with_regs(M0, RS2)
      +sw = Wk.wk.with_regs(M0, cregs)
      +CH = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hsc = {(%eax : {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, _}, rest}}, chs}}) == True{} : Bool}; hs) :
        {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.con(hd, tl)}, rest}}, chs}}) == True{} : Bool}}
      +hk2 = Up.up.cn.kid2(x, sw, L, wx, hd, tl, wfc.wx_held(x, sw, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.con(hd, tl), rest, hsc), htg)
      +hk3 = Up.up.cn.kid3(x, sw, L, wx, hd, tl, wfc.wx_held(x, sw, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.con(hd, tl), rest, hsc), htg)
      +b1 = U32.is_eq(Hp.Tg(cells, h2c), Mc.T.lam())
      +b2 = U32.is_ne(Hp.Qn(cells, h2c), 0) && (U32.is_ne(Hp.Qn(cells, h2c), 2) || Hp.Fl(cells, hdc, Mc.F.data()))
      +etl = Wk.wk.u32_eq_ok(Hp.Tg(cells, h2c), Mc.T.lam(), K.bool.and_l(b1, b2, hl))
      +etp = Wk.wk.u32_eq_ok(Hp.Tg(cells, bc), Mc.T.prj(), htp)
      -KN2 = {z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No) : Cr.Cir.State -> Type}
      -G = {Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c2()), Cr.Cir.Stmt.nop{}}, S2, B, z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No) : Type}
      wfc.shape2(x, M0, c2, h2, h307, himg1, hat1, hwin1, etl, etp, G, p => g => eh => himgg => hatg => hwing => hath2 => (
        +ez = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(16n), Mc.M.c(0), S2, 0, 0, Wk.wk.wr_g(True{}, M0, RS2, 16n), {==})
        tc2 = wfc.inc2(funcs, x, M0, RS2, cregs, L, rs, fs, CH, hdc, tlc, hd, tl, Mc.M.do([Mc.M.set(15n, Mc.M.f(0n, Mc.M.g(5n))), Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.f(1n, Mc.M.g(5n)), Mc.M.c(Mc.I.lab(Mc.N.unit())), Mc.M.c(0)}, Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.g(10n), Mc.M.g(12n), Mc.M.c(0)}, Mc.M.set(1n, Mc.M.g(10n)), Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)), Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), Mc.M.set(2n, Mc.M.g(5n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))), Mc.M.set(0n, Mc.M.g(14n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), B, KN2, ca,
          {==}, {==}, hs, hk2, hk3, hb,
          +st2 => +hs2 => +eregs2 => +enx2 => +himg2 => +hstat2 => +hfx2 => +hout2 => +houtn2 => +hkc2 =>
            wfc.c2_bind(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz, hl, htp, p, g, eh, st2, eregs2, enx2, himg2, hstat2, hfx2, hout2, houtn2, hs2, hkc2))
        tw = Wk.wk.tot_if_t(funcs, True{}, wfc.z16(), wfc.c2(), Cr.Cir.Stmt.nop{}, S2, B, KN2, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 0, 0), ez, {==}, tc2)
        Lg.tot.seq.go(funcs, True{}, Mc.M.when(wfc.z16(), wfc.c2()), Cr.Cir.Stmt.nop{}, S2, B, z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No, tw)))

# CASE1: λ, Prj, λ, Mat () — both the head and the tail are bound
def wfc.case1(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +h2: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +hl: {wfc.lb(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))) == True{} : Bool},
  +htp: {U32.is_eq(Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Mc.T.prj()) == True{} : Bool},
  +hl14: {wfc.lb(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))) == True{} : Bool},
  +hmu: {U32.is_eq(Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))))), Mc.T.mat()) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))))), Mc.N.unit()) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfc.c1(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N),
    z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c2()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wx = Hp.Fd(2n, cells, ca)
      +hdc = Hp.Fd(2n, cells, wx)
      +tlc = Hp.Fd(3n, cells, wx)
      +h2c = Hp.Fd(2n, cells, c2)
      +bc = Hp.Fd(2n, cells, h2c)
      +gc = Hp.Fd(2n, cells, bc)
      +mc = Hp.Fd(2n, cells, gc)
      +RS2 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, Hp.Qn(cells, ca), b8, b9, b10, hdc, tlc, h2c, gc, Hp.Tg(cells, wx), 0] : List<&2, U32>}
      +S2 = Wk.wk.with_regs(M0, RS2)
      +sw = Wk.wk.with_regs(M0, cregs)
      +CH = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hsc = {(%eax : {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, _}, rest}}, chs}}) == True{} : Bool}; hs) :
        {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.con(hd, tl)}, rest}}, chs}}) == True{} : Bool}}
      +hk2 = Up.up.cn.kid2(x, sw, L, wx, hd, tl, wfc.wx_held(x, sw, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.con(hd, tl), rest, hsc), htg)
      +hk3 = Up.up.cn.kid3(x, sw, L, wx, hd, tl, wfc.wx_held(x, sw, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.con(hd, tl), rest, hsc), htg)
      +b1 = U32.is_eq(Hp.Tg(cells, h2c), Mc.T.lam())
      +b2 = U32.is_ne(Hp.Qn(cells, h2c), 0) && (U32.is_ne(Hp.Qn(cells, h2c), 2) || Hp.Fl(cells, hdc, Mc.F.data()))
      +etl = Wk.wk.u32_eq_ok(Hp.Tg(cells, h2c), Mc.T.lam(), K.bool.and_l(b1, b2, hl))
      +etp = Wk.wk.u32_eq_ok(Hp.Tg(cells, bc), Mc.T.prj(), htp)
      -G = {Lg.Tot.go(funcs, True{}, wfc.c1(), S2, B, z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c2()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No), Lg.No) : Type}
      +hfixd = Up.up.h_fixed(x, sw, L, rs, fs, CH, hs)
      +c1t = U32.is_eq(Hp.Tg(cells, gc), Mc.T.lam())
      +c2t = U32.is_ne(Hp.Qn(cells, gc), 0) && (U32.is_ne(Hp.Qn(cells, gc), 2) || Hp.Fl(cells, tlc, Mc.F.data()))
      +etl2 = Wk.wk.u32_eq_ok(Hp.Tg(cells, gc), Mc.T.lam(), K.bool.and_l(c1t, c2t, hl14))
      +nxn = U32.to_nat(next)
      +hha2 = K.bool.and_l(Hp.V.Held(x, sw, L, hdc, 0n, hd) && Hp.V.rc(nxn, cells, hdc, 0n), Hp.V.all.in(Hp.V.cells(nxn, cells, hdc), x, sw, L), hk2)
      +hvis2 = K.bool.and_r(Hp.V.in(x, sw, L, hdc), Hp.V.is(Hp.V.at(x, sw, hdc, 0n), hd), K.bool.and_l(Hp.V.Held(x, sw, L, hdc, 0n, hd), Hp.V.rc(nxn, cells, hdc, 0n), hha2))
      +hdd = Up.up.chk_data(x, cells, hdc, 0n, hd, Hp.view.chk(nxn, x, cells, hdc, 0n, hd, Wk.wk.v_is_some(Hp.V.at(x, sw, hdc, 0n), hd, hvis2)))
      +hha3 = K.bool.and_l(Hp.V.Held(x, sw, L, tlc, 0n, tl) && Hp.V.rc(nxn, cells, tlc, 0n), Hp.V.all.in(Hp.V.cells(nxn, cells, tlc), x, sw, L), hk3)
      +hvis3 = K.bool.and_r(Hp.V.in(x, sw, L, tlc), Hp.V.is(Hp.V.at(x, sw, tlc, 0n), tl), K.bool.and_l(Hp.V.Held(x, sw, L, tlc, 0n, tl), Hp.V.rc(nxn, cells, tlc, 0n), hha3))
      +htd = Up.up.chk_data(x, cells, tlc, 0n, tl, Hp.view.chk(nxn, x, cells, tlc, 0n, tl, Wk.wk.v_is_some(Hp.V.at(x, sw, tlc, 0n), tl, hvis3)))
      wfc.shape2(x, M0, c2, h2, h307, himg1, hat1, hwin1, etl, etp, G, p => g => eh => himgg => hatg => hwing => hath2 =>
        wfc.lam_of(g, wfc.tag_is(x, M0, gc, g, 7, hatg, etl2, {==}), G, p2 => b2t => eg2 => (
          +hatg2 = {(%eg2 : {Hp.V.is(Hp.V.at(x, M0, gc, 0n), _) == True{} : Bool}; hatg) : {Hp.V.is(Hp.V.at(x, M0, gc, 0n), Bk.Term.Lam{p2, b2t}) == True{} : Bool}}
          -IMM = {Hp.V.img(x, cells, mc) == True{} : Bool}
          -ATM = {Hp.V.is(Hp.V.at(x, M0, mc, 0n), b2t) == True{} : Bool}
          -WIM = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, mc), x) == True{} : Bool}
          +hatm = WP.wp.p1(ATM, WIM, WP.wp.p2(IMM, ATM & WIM, wfc.kid_img(x, M0, gc, Bk.Term.Lam{p2, b2t}, b2t, 7, h307, himgg, hatg2, hwing, etl2, {==}, {==}, {==})))
          wfc.mat_unit(x, M0, mc, b2t, hfixd, hatm, hmu, G, k1 => hm => mm => em => hn1 => (
            +eg = Equal.trans(Bk.Term, g, Bk.Term.Lam{p2, b2t}, Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}, eg2,
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Lam{p2, z}, b2t, Bk.Term.Mat{k1, hm, mm}, em))
            +hath3 = {(%eh : {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), _) == True{} : Bool}; hath2) : {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), Bk.Term.Lam{p, Bk.Term.Prj{g}}) == True{} : Bool}}
            +hbp = wfc.binds_lb(p, q, hd, Hp.Qn(cells, h2c), Hp.Fl(cells, hdc, Mc.F.data()), wfc.lam_qn(x, M0, h2c, p, Bk.Term.Prj{g}, hath3), hdd, hq, K.bool.and_r(b1, b2, hl))
            +hbp2 = wfc.binds_lb(p2, q, tl, Hp.Qn(cells, gc), Hp.Fl(cells, tlc, Mc.F.data()), wfc.lam_qn(x, M0, gc, p2, b2t, hatg2), htd, hq, K.bool.and_r(c1t, c2t, hl14))
            +eam = wfc.c1_am(Hp.Cx.ds(x), h, h2, e, q, k, ax, hd, tl, rest, p, g, p2, k1, hm, mm, ew, eh, eg, hq, hbp, hbp2, hn1)
            +hatgm = {(%eg : {Hp.V.is(Hp.V.at(x, M0, gc, 0n), _) == True{} : Bool}; hatg) : {Hp.V.is(Hp.V.at(x, M0, gc, 0n), Bk.Term.Lam{p2, Bk.Term.Mat{k1, hm, mm}}) == True{} : Bool}}
            wfc.inc2(funcs, x, M0, RS2, cregs, L, rs, fs, CH, hdc, tlc, hd, tl, Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)), Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(12n), Mc.M.c(0)}, Mc.M.set(2n, Mc.M.g(10n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))), Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n))))), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), B, z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c2()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No), ca,
              {==}, {==}, hs, hk2, hk3, hb,
              +st2 => +hs2 => +eregs2 => +enx2 => +himg2 => +hstat2 => +hfx2 => +hout2 => +houtn2 => +hkc2 =>
                wfc.c1_bind(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz, hl, htp, hl14, hmu, p, g, eh, p2, k1, hm, mm, eg, hn1, eam, himgg, hatgm, hwing, st2, eregs2, enx2, himg2, hstat2, hfx2, hout2, houtn2, hs2, hkc2)))))))

# the λ under the Prj is followed by a Prj: CASE1 or CASE2
def wfc.a14_go(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +h2: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +hl: {wfc.lb(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))) == True{} : Bool},
  +htp: {U32.is_eq(Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2))), Mc.T.prj()) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfc.a14(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2)), Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N),
    z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wx = Hp.Fd(2n, cells, ca)
      +hdc = Hp.Fd(2n, cells, wx)
      +tlc = Hp.Fd(3n, cells, wx)
      +h2c = Hp.Fd(2n, cells, c2)
      +bc = Hp.Fd(2n, cells, h2c)
      +gc = Hp.Fd(2n, cells, bc)
      +mc = Hp.Fd(2n, cells, gc)
      +RS1 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, Hp.Qn(cells, ca), b8, b9, b10, hdc, tlc, h2c, bc, Hp.Tg(cells, wx), 0] : List<&2, U32>}
      +RS2 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, Hp.Qn(cells, ca), b8, b9, b10, hdc, tlc, h2c, gc, Hp.Tg(cells, wx), 0] : List<&2, U32>}
      +S2 = Wk.wk.with_regs(M0, RS2)
      +sw = Wk.wk.with_regs(M0, cregs)
      +R3 = {Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}} : Cr.Cir.Stmt}
      +R2 = {Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c2()), Cr.Cir.Stmt.nop{}} : Cr.Cir.Stmt}
      -K3 = {z => Lg.Tot.go(funcs, True{}, R3, z, B, wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No) : Cr.Cir.State -> Type}
      -K3n = {z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, B, K3, Lg.No) : Cr.Cir.State -> Type}
      -K2 = {z => Lg.Tot.go(funcs, True{}, R2, z, B, K3n, Lg.No) : Cr.Cir.State -> Type}
      +MU = {wfc.matu() : Cr.Cir.Expr}
      -IMH = {Hp.V.img(x, cells, h2c) == True{} : Bool}
      -ATH = {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), h2) == True{} : Bool}
      -WIH = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, h2c), x) == True{} : Bool}
      -G = {Lg.Tot.go(funcs, True{}, wfc.a14(), Wk.wk.with_regs(M0, RS1), B, K3n, Lg.No) : Type}
      +b1 = U32.is_eq(Hp.Tg(cells, h2c), Mc.T.lam())
      +b2 = U32.is_ne(Hp.Qn(cells, h2c), 0) && (U32.is_ne(Hp.Qn(cells, h2c), 2) || Hp.Fl(cells, hdc, Mc.F.data()))
      +etl = Wk.wk.u32_eq_ok(Hp.Tg(cells, h2c), Mc.T.lam(), K.bool.and_l(b1, b2, hl))
      +etp = Wk.wk.u32_eq_ok(Hp.Tg(cells, bc), Mc.T.prj(), htp)
      # the tail cell is a cell
      +hsc = {(%eax : {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, _}, rest}}, chs}}) == True{} : Bool}; hs) :
        {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.con(hd, tl)}, rest}}, chs}}) == True{} : Bool}}
      +hk3 = Up.up.cn.kid3(x, sw, L, wx, hd, tl, wfc.wx_held(x, sw, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.con(hd, tl), rest, hsc), htg)
      +hroom = Wk.wk.h_room(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, hs)
      +hin3 = K.bool.and_l(Hp.V.in(x, sw, L, tlc), Hp.V.is(Hp.V.at(x, sw, tlc, 0n), tl),
        K.bool.and_l(Hp.V.Held(x, sw, L, tlc, 0n, tl), Hp.V.rc(U32.to_nat(next), cells, tlc, 0n),
          K.bool.and_l(Hp.V.Held(x, sw, L, tlc, 0n, tl) && Hp.V.rc(U32.to_nat(next), cells, tlc, 0n),
            Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, tlc), x, sw, L), hk3)))
      +hict = {RP.pr.in_is_cell(x, sw, L, tlc, hroom, hin3) : {Lg.St.is_cell(M0, tlc) == True{} : Bool}}
      wfc.tri_elim(IMH, ATH, WIH, G, wfc.h2_img(x, M0, c2, h2, h307, himg1, hat1, hwin1), himgh => hath => hwinh =>
        wfc.lam_of(h2, wfc.tag_is(x, M0, h2c, h2, 7, hath, etl, {==}), G, p => b => eh2 => (
          +hatl = {(%eh2 : {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), _) == True{} : Bool}; hath) : {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), Bk.Term.Lam{p, b}) == True{} : Bool}}
          -IMB = {Hp.V.img(x, cells, bc) == True{} : Bool}
          -ATB = {Hp.V.is(Hp.V.at(x, M0, bc, 0n), b) == True{} : Bool}
          -WIB = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, bc), x) == True{} : Bool}
          wfc.tri_elim(IMB, ATB, WIB, G, wfc.kid_img(x, M0, h2c, Bk.Term.Lam{p, b}, b, 7, h307, himgh, hatl, hwinh, etl, {==}, {==}, {==}), himgb => hatb => hwinb =>
            wfc.prj_of(b, wfc.tag_is(x, M0, bc, b, 11, hatb, etp, {==}), G, g => eb => (
              +hatp = {(%eb : {Hp.V.is(Hp.V.at(x, M0, bc, 0n), _) == True{} : Bool}; hatb) : {Hp.V.is(Hp.V.at(x, M0, bc, 0n), Bk.Term.Prj{g}) == True{} : Bool}}
              -IMG = {Hp.V.img(x, cells, gc) == True{} : Bool}
              -ATG = {Hp.V.is(Hp.V.at(x, M0, gc, 0n), g) == True{} : Bool}
              -WIG = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, gc), x) == True{} : Bool}
              wfc.tri_elim(IMG, ATG, WIG, G, wfc.kid_img(x, M0, bc, Bk.Term.Prj{g}, g, 11, h307, himgb, hatp, hwinb, etp, {==}, {==}, {==}), himgg => hatg => hwing => (
                +hicb = {Wk.wk.fix_is_cell_img(x, sw, bc, hfix, himgb) : {Lg.St.is_cell(M0, bc) == True{} : Bool}}
                +hicg = {Wk.wk.fix_is_cell_img(x, sw, gc, hfix, himgg) : {Lg.St.is_cell(M0, gc) == True{} : Bool}}
                +egc = wfc.ef(M0, RS1, 2n, Mc.M.g(14n), bc, Wk.wk.wr_g(True{}, M0, RS1, 14n), hicb)
                +e14 = Wk.wk.wr_g(True{}, M0, RS2, 14n)
                +ev14 = wfc.ev_lam(S2, 14n, 12n, gc, tlc, e14, Wk.wk.wr_g(True{}, M0, RS2, 12n),
                  WP.wp.cell_wr(M0, RS2, gc, hicg), WP.wp.cell_wr(M0, RS2, tlc, hict))
                +l14 = wfc.lb(cells, gc, tlc)
                -GL = {Lg.Tot.go(funcs, True{}, Mc.M.when(wfc.lam14(), Mc.M.when(MU, wfc.c1())), S2, B, K2, Lg.No) : Type}
                tl14 = wfc.bcase(l14, Wk.wk.DecSpec() & Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GL, (dec_fn, ih),
                  h14 => pp => wfc.pair_go(Wk.wk.DecSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GL, pp, dec_fn => ih => (
                    +c1t = U32.is_eq(Hp.Tg(cells, gc), Mc.T.lam())
                    +c2t = U32.is_ne(Hp.Qn(cells, gc), 0) && (U32.is_ne(Hp.Qn(cells, gc), 2) || Hp.Fl(cells, tlc, Mc.F.data()))
                    +etl2 = Wk.wk.u32_eq_ok(Hp.Tg(cells, gc), Mc.T.lam(), K.bool.and_l(c1t, c2t, h14))
                    wfc.if_t(funcs, wfc.lam14(), Mc.M.when(MU, wfc.c1()), Cr.Cir.Stmt.nop{}, S2, B, K2, l14, ev14, h14,
                      wfc.lam_of(g, wfc.tag_is(x, M0, gc, g, 7, hatg, etl2, {==}), Lg.Tot.go(funcs, True{}, Mc.M.when(MU, wfc.c1()), S2, B, K2, Lg.No), p2 => b2 => eg => (
                        +hatg2 = {(%eg : {Hp.V.is(Hp.V.at(x, M0, gc, 0n), _) == True{} : Bool}; hatg) : {Hp.V.is(Hp.V.at(x, M0, gc, 0n), Bk.Term.Lam{p2, b2}) == True{} : Bool}}
                        -IMM = {Hp.V.img(x, cells, mc) == True{} : Bool}
                        -ATM = {Hp.V.is(Hp.V.at(x, M0, mc, 0n), b2) == True{} : Bool}
                        -WIM = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, mc), x) == True{} : Bool}
                        +himgm = WP.wp.p1(IMM, ATM & WIM, wfc.kid_img(x, M0, gc, Bk.Term.Lam{p2, b2}, b2, 7, h307, himgg, hatg2, hwing, etl2, {==}, {==}, {==}))
                        +hicm = {Wk.wk.fix_is_cell_img(x, sw, mc, hfix, himgm) : {Lg.St.is_cell(M0, mc) == True{} : Bool}}
                        +emc = wfc.ef(M0, RS2, 2n, Mc.M.g(14n), gc, e14, hicg)
                        +evm = wfc.ev_tag_lab_e(S2, Mc.M.f(2n, Mc.M.g(14n)), mc, Mc.T.mat(), Mc.N.unit(), emc, WP.wp.cell_wr(M0, RS2, mc, hicm))
                        +mu = U32.is_eq(Hp.Tg(cells, mc), Mc.T.mat()) && U32.is_eq(Hp.Fd(2n, cells, mc), Mc.N.unit())
                        -GM = {Lg.Tot.go(funcs, True{}, Mc.M.when(MU, wfc.c1()), S2, B, K2, Lg.No) : Type}
                        wfc.bcase(mu, Wk.wk.DecSpec() & Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GM, (dec_fn, ih),
                          hm => pq => wfc.pair_go(Wk.wk.DecSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GM, pq, dec_fn => ih =>
                            wfc.if_t(funcs, MU, wfc.c1(), Cr.Cir.Stmt.nop{}, S2, B, K2, mu, evm, hm,
                              wfc.case1(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz, hl, htp, h14, hm))),
                          hm => pq => wfc.pair_go(Wk.wk.DecSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GM, pq, dec_fn => ih =>
                            wfc.when_f(funcs, MU, wfc.c1(), S2, B, K2, mu, evm, hm,
                              wfc.case2(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz, hl, htp))))))))),
                  h14 => pp => wfc.pair_go(Wk.wk.DecSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GL, pp, dec_fn => ih =>
                    wfc.when_f(funcs, wfc.lam14(), Mc.M.when(MU, wfc.c1()), S2, B, K2, l14, ev14, h14,
                      wfc.case2(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz, hl, htp))))
                t1 = Lg.tot.seq.go(funcs, True{}, Mc.M.when(wfc.lam14(), Mc.M.when(MU, wfc.c1())), R2, S2, B, K3n, Lg.No, tl14)
                WP.wp.set_seq_wr(funcs, True{}, 14n, Mc.M.f(2n, Mc.M.g(14n)), Cr.Cir.Stmt.seq{Mc.M.when(wfc.lam14(), Mc.M.when(MU, wfc.c1())), R2},
                  M0, RS1, B, K3n, gc, egc, {==}, t1)))))))))

# the LAM13 step: the λ under the Prj (CASE1, CASE2, or CASE3 when no Prj follows)
def wfc.a13_go(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +h2: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +hl: {wfc.lb(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), c2), Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfc.a13(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N),
    z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wx = Hp.Fd(2n, cells, ca)
      +hdc = Hp.Fd(2n, cells, wx)
      +tlc = Hp.Fd(3n, cells, wx)
      +h2c = Hp.Fd(2n, cells, c2)
      +bc = Hp.Fd(2n, cells, h2c)
      +RS0 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, Hp.Qn(cells, ca), b8, b9, b10, hdc, tlc, h2c, b14, Hp.Tg(cells, wx), 0] : List<&2, U32>}
      +RS1 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, Hp.Qn(cells, ca), b8, b9, b10, hdc, tlc, h2c, bc, Hp.Tg(cells, wx), 0] : List<&2, U32>}
      +S1 = Wk.wk.with_regs(M0, RS1)
      +sw = Wk.wk.with_regs(M0, cregs)
      +R3 = {Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}} : Cr.Cir.Stmt}
      -K3 = {z => Lg.Tot.go(funcs, True{}, R3, z, B, wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No) : Cr.Cir.State -> Type}
      -K3n = {z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, B, K3, Lg.No) : Cr.Cir.State -> Type}
      +TP = {Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.prj())) : Cr.Cir.Expr}
      -IMH = {Hp.V.img(x, cells, h2c) == True{} : Bool}
      -ATH = {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), h2) == True{} : Bool}
      -WIH = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, h2c), x) == True{} : Bool}
      -G = {Lg.Tot.go(funcs, True{}, wfc.a13(), Wk.wk.with_regs(M0, RS0), B, K3, Lg.No) : Type}
      +b1 = U32.is_eq(Hp.Tg(cells, h2c), Mc.T.lam())
      +b2 = U32.is_ne(Hp.Qn(cells, h2c), 0) && (U32.is_ne(Hp.Qn(cells, h2c), 2) || Hp.Fl(cells, hdc, Mc.F.data()))
      +etl = Wk.wk.u32_eq_ok(Hp.Tg(cells, h2c), Mc.T.lam(), K.bool.and_l(b1, b2, hl))
      wfc.tri_elim(IMH, ATH, WIH, G, wfc.h2_img(x, M0, c2, h2, h307, himg1, hat1, hwin1), himgh => hath => hwinh =>
        wfc.lam_of(h2, wfc.tag_is(x, M0, h2c, h2, 7, hath, etl, {==}), G, p => b => eh2 => (
          +hatl = {(%eh2 : {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), _) == True{} : Bool}; hath) : {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), Bk.Term.Lam{p, b}) == True{} : Bool}}
          -IMB = {Hp.V.img(x, cells, bc) == True{} : Bool}
          -ATB = {Hp.V.is(Hp.V.at(x, M0, bc, 0n), b) == True{} : Bool}
          -WIB = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, bc), x) == True{} : Bool}
          +himgb = WP.wp.p1(IMB, ATB & WIB, wfc.kid_img(x, M0, h2c, Bk.Term.Lam{p, b}, b, 7, h307, himgh, hatl, hwinh, etl, {==}, {==}, {==}))
          +hich = {Wk.wk.fix_is_cell_img(x, sw, h2c, hfix, himgh) : {Lg.St.is_cell(M0, h2c) == True{} : Bool}}
          +hicb = {Wk.wk.fix_is_cell_img(x, sw, bc, hfix, himgb) : {Lg.St.is_cell(M0, bc) == True{} : Bool}}
          +ebc = wfc.ef(M0, RS0, 2n, Mc.M.g(13n), h2c, Wk.wk.wr_g(True{}, M0, RS0, 13n), hich)
          +ecnd = wfc.ev_tag(S1, 14n, bc, Mc.T.prj(), Wk.wk.wr_g(True{}, M0, RS1, 14n), WP.wp.cell_wr(M0, RS1, bc, hicb))
          +tp = U32.is_eq(Hp.Tg(cells, bc), Mc.T.prj())
          -GW = {Lg.Tot.go(funcs, True{}, Mc.M.when(TP, wfc.a14()), S1, B, K3n, Lg.No) : Type}
          tw = wfc.bcase(tp, Wk.wk.DecSpec() & Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GW, (dec_fn, ih),
            ht => pp => wfc.pair_go(Wk.wk.DecSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GW, pp, dec_fn => ih =>
              wfc.if_t(funcs, TP, wfc.a14(), Cr.Cir.Stmt.nop{}, S1, B, K3n, tp, ecnd, ht,
                wfc.a14_go(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz, hl, ht))),
            hf => pp => wfc.pair_go(Wk.wk.DecSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GW, pp, dec_fn => ih =>
              wfc.when_f(funcs, TP, wfc.a14(), S1, B, K3n, tp, ecnd, hf,
                Wk.wk.tot_nop(funcs, True{}, S1, B, K3, Lg.No,
                  wfc.case3(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, bc, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz)))))
          t1 = Lg.tot.seq.go(funcs, True{}, Mc.M.when(TP, wfc.a14()), Cr.Cir.Stmt.nop{}, S1, B, K3, Lg.No, tw)
          WP.wp.set_seq_wr(funcs, True{}, 14n, Mc.M.f(2n, Mc.M.g(13n)), Cr.Cir.Stmt.seq{Mc.M.when(TP, wfc.a14()), Cr.Cir.Stmt.nop{}},
            M0, RS0, B, K3, bc, ebc, {==}, t1))))

# after the three sets of the Prj step: register 11 holds the head cell, 12 the
# tail cell, 13 the cell of h2; the LAM13 fast steps (CASE1, CASE2) or CASE3
def wfc.prj_rest(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +h2: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.lam13(), wfc.a13()), Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Fd(2n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), Hp.Fd(2n, Lg.St.cells(M), c2), b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wx = Hp.Fd(2n, cells, ca)
      +hdc = Hp.Fd(2n, cells, wx)
      +tlc = Hp.Fd(3n, cells, wx)
      +h2c = Hp.Fd(2n, cells, c2)
      +RS0 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, Hp.Qn(cells, ca), b8, b9, b10, hdc, tlc, h2c, b14, Hp.Tg(cells, wx), 0] : List<&2, U32>}
      +S = Wk.wk.with_regs(M0, RS0)
      +sw = Wk.wk.with_regs(M0, cregs)
      +R3 = {Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}} : Cr.Cir.Stmt}
      -K3 = {z => Lg.Tot.go(funcs, True{}, R3, z, B, wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No) : Cr.Cir.State -> Type}
      -IMH = {Hp.V.img(x, cells, h2c) == True{} : Bool}
      -ATH = {Hp.V.is(Hp.V.at(x, M0, h2c, 0n), h2) == True{} : Bool}
      -WIH = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, h2c), x) == True{} : Bool}
      +himgh = WP.wp.p1(IMH, ATH & WIH, wfc.h2_img(x, M0, c2, h2, h307, himg1, hat1, hwin1))
      +hich = {Wk.wk.fix_is_cell_img(x, sw, h2c, hfix, himgh) : {Lg.St.is_cell(M0, h2c) == True{} : Bool}}
      +hsc = {(%eax : {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, _}, rest}}, chs}}) == True{} : Bool}; hs) :
        {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.con(hd, tl)}, rest}}, chs}}) == True{} : Bool}}
      +hwh = wfc.wx_held(x, sw, L, rs, fs, chs, ce, e, ca, q, k, Hp.V.con(hd, tl), rest, hsc)
      +hk2 = Up.up.cn.kid2(x, sw, L, wx, hd, tl, hwh, htg)
      +hroom = Wk.wk.h_room(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, hs)
      +hin2 = K.bool.and_l(Hp.V.in(x, sw, L, hdc), Hp.V.is(Hp.V.at(x, sw, hdc, 0n), hd),
        K.bool.and_l(Hp.V.Held(x, sw, L, hdc, 0n, hd), Hp.V.rc(U32.to_nat(next), cells, hdc, 0n),
          K.bool.and_l(Hp.V.Held(x, sw, L, hdc, 0n, hd) && Hp.V.rc(U32.to_nat(next), cells, hdc, 0n),
            Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, hdc), x, sw, L), hk2)))
      +hicd = {RP.pr.in_is_cell(x, sw, L, hdc, hroom, hin2) : {Lg.St.is_cell(M0, hdc) == True{} : Bool}}
      +ev = wfc.ev_lam(S, 13n, 11n, h2c, hdc, Wk.wk.wr_g(True{}, M0, RS0, 13n), Wk.wk.wr_g(True{}, M0, RS0, 11n),
        WP.wp.cell_wr(M0, RS0, h2c, hich), WP.wp.cell_wr(M0, RS0, hdc, hicd))
      +lb = wfc.lb(cells, h2c, hdc)
      -GA = {Lg.Tot.go(funcs, True{}, Mc.M.when(wfc.lam13(), wfc.a13()), S, B, K3, Lg.No) : Type}
      tA = wfc.bcase(lb, Wk.wk.DecSpec() & Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GA, (dec_fn, ih),
        hl => p => wfc.pair_go(Wk.wk.DecSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GA, p, dec_fn => ih => wfc.if_t(funcs, wfc.lam13(), wfc.a13(), Cr.Cir.Stmt.nop{}, S, B, K3, lb, ev, hl,
          wfc.a13_go(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz, hl))),
        hl => p => wfc.pair_go(Wk.wk.DecSpec(), Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}), GA, p, dec_fn => ih => wfc.when_f(funcs, wfc.lam13(), wfc.a13(), S, B, K3, lb, ev, hl,
          wfc.case3(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz))))
      Lg.tot.seq.go(funcs, True{}, Mc.M.when(wfc.lam13(), wfc.a13()), R3, S, B, wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, tA)

def wfc.prj(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +h2: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c2) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c2), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfc.prj_do(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, c2, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +wx = Hp.Fd(2n, cells, ca)
      +hdc = Hp.Fd(2n, cells, wx)
      +tlc = Hp.Fd(3n, cells, wx)
      +h2c = Hp.Fd(2n, cells, c2)
      +sw = Wk.wk.with_regs(M0, cregs)
      -HA = {Hp.V.held.at(x, sw, wx, 0n, ax) == True{} : Bool}
      -IN1 = {Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, wx), x, sw, L) == True{} : Bool}
      -IN2 = {Hp.V.in(x, sw, L, wx) == True{} : Bool}
      -IN3 = {Lg.St.is_cell(sw, wx) == True{} : Bool}
      +hicw = {WP.wp.p2(IN2, IN3, WP.wp.p2(IN1, IN2 & IN3, WP.wp.p2(HA, IN1 & (IN2 & IN3), WP.wp.p2({K.Mem(L, ca) == True{} : Bool}, HA & (IN1 & (IN2 & IN3)),
        Wk.wk.chs_con_wx_info(x, sw, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs))))) : {Lg.St.is_cell(M0, wx) == True{} : Bool}}
      +hic2 = {Wk.wk.fix_is_cell_img(x, sw, c2, hfix, himg1) : {Lg.St.is_cell(M0, c2) == True{} : Bool}}
      +RSa = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, c1, c2, b13, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
      +RSb = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, c1, c2, h2c, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
      +RSc = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, hdc, c2, h2c, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
      +e13 = wfc.ef(M0, RSa, 2n, Mc.M.g(12n), c2, Wk.wk.wr_g(True{}, M0, RSa, 12n), hic2)
      +e11 = wfc.ef(M0, RSb, 2n, Mc.M.g(6n), wx, Wk.wk.wr_g(True{}, M0, RSb, 6n), hicw)
      +e12 = wfc.ef(M0, RSc, 3n, Mc.M.g(6n), wx, Wk.wk.wr_g(True{}, M0, RSc, 6n), hicw)
      tr = wfc.prj_rest(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg1, hat1, hwin1, ew, hsz)
      t3 = WP.wp.set_seq_wr(funcs, True{}, 12n, Mc.M.f(3n, Mc.M.g(6n)), Cr.Cir.Stmt.seq{Mc.M.when(wfc.lam13(), wfc.a13()), Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}}, M0, RSc, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), tlc, e12, {==}, tr)
      t2 = WP.wp.set_seq_wr(funcs, True{}, 11n, Mc.M.f(2n, Mc.M.g(6n)), Cr.Cir.Stmt.seq{Mc.M.set(12n, Mc.M.f(3n, Mc.M.g(6n))), Cr.Cir.Stmt.seq{Mc.M.when(wfc.lam13(), wfc.a13()), Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}}},
        M0, RSb, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), hdc, e11, {==}, t3)
      WP.wp.set_seq_wr(funcs, True{}, 13n, Mc.M.f(2n, Mc.M.g(12n)),
        Cr.Cir.Stmt.seq{Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(6n))), Cr.Cir.Stmt.seq{Mc.M.set(12n, Mc.M.f(3n, Mc.M.g(6n))), Cr.Cir.Stmt.seq{Mc.M.when(wfc.lam13(), wfc.a13()), Cr.Cir.Stmt.seq{Mc.M.when(wfc.z16(), wfc.c3()), Cr.Cir.Stmt.nop{}}}}},
        M0, RSa, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), h2c, e13, {==}, t2)

def wfc.view_con_elim(-f: Nat, -x: Hp.Cx, -m: Cr.Cir.Cells, -c: U32, -d: Nat, -t: Bk.Term,
  p: (&h:Bk.Term -> &tl:Bk.Term ->
    {t == Hp.V.con(h, tl) : Bk.Term} &
    ({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{h} : Maybe<&2, Bk.Term>} &
      {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})),
  -G: Type,
  fn: @+h: Bk.Term -> @+tl: Bk.Term ->
    @+et: {t == Hp.V.con(h, tl) : Bk.Term} ->
    @+eh: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{h} : Maybe<&2, Bk.Term>} ->
    @+etl: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>} -> G) -> G:
  match p:
    case (+h, (+tl, (+et, (+eh, etl)))):
      fn(h, tl, et, eh, etl)

# a T.con cell reads as V.con of its two kids
def wfc.view_con(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +eat: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +htg: {Hp.Tg(m, c) == Mc.T.con() : U32}, -G: Type,
  k: @+h: Bk.Term -> @+tl: Bk.Term -> @+et: {t == Hp.V.con(h, tl) : Bk.Term} ->
    @+eh: {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), 0n) == Some{h} : Maybe<&2, Bk.Term>} ->
    @+etl: {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 0n) == Some{tl} : Maybe<&2, Bk.Term>} -> G) -> G:
  match g:
    case 0n:
      Empty.absurd(G, (%eat : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n++f:
      wfc.view_con_elim(f, x, m, c, 0n, t, Hp.view.con(f, x, m, c, 0n, t, eat, htg), G,
        +h => +tl => +et => +eh => +etl => (
          +ef1 = Wk.wk.nat_add_comm(f, 1n)
          k(h, tl, et,
            (%ef1 : {Hp.V.tm(_, x, m, Hp.Fd(2n, m, c), 0n) == Some{h} : Maybe<&2, Bk.Term>}; Hp.view.more(f, 1n, x, m, Hp.Fd(2n, m, c), 0n, h, eh)),
            (%ef1 : {Hp.V.tm(_, x, m, Hp.Fd(3n, m, c), 0n) == Some{tl} : Maybe<&2, Bk.Term>}; Hp.view.more(f, 1n, x, m, Hp.Fd(3n, m, c), 0n, tl, etl)))))

# a cell whose term's former is not a Prj has no Prj tag
def wfc.tg_ne11(+m: U32, +v: U32, +htg: {Hp.V.tag.of(m) == v : U32},
  +hne: {U32.is_eq(v, 11) == False{} : Bool}) ->
  {U32.is_eq(m, 11) == False{} : Bool}:
  K.bool.case(U32.is_le(19, m) && U32.is_le(m, 22),
    {U32.is_eq(m, 11) == False{} : Bool},
    ht => (
      +h19 = K.bool.and_l(U32.is_le(19, m), U32.is_le(m, 22), ht)
      K.bool.case(U32.is_eq(m, 11), {U32.is_eq(m, 11) == False{} : Bool},
        hm => (
          +em = Wk.wk.u32_eq_ok(m, 11, hm)
          +enm = Equal.cong(U32, Nat, z => U32.to_nat(z), m, 11, em)
          +hle = Z.le.of(19, m, h19)
          +hle11 = N.le_rw_r(19n, U32.to_nat(m), 11n, enm, hle)
          +h12 = N.le_trans(12n, 19n, 11n, N.toLe(12n, 19n, {==}), hle11)
          Empty.absurd({U32.is_eq(m, 11) == False{} : Bool}, N.not_succ_le(11n, h12))),
        hf => hf)),
    hf => (
      +etm = Equal.cong(Bool, U32, z => Bool.pick(U32, z, 10, m),
        U32.is_le(19, m) && U32.is_le(m, 22), False{}, hf)
      +emv = Equal.trans(U32, m, Hp.V.tag.of(m), v, Equal.sym(U32, Hp.V.tag.of(m), m, etm), htg)
      Equal.trans(Bool, U32.is_eq(m, 11), U32.is_eq(v, 11), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 11), m, v, emv), hne)))

def wfc.tag_ne11(+x: Hp.Cx, +s: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hne: {U32.is_eq(Hp.V.tag(t), 11) == False{} : Bool}) ->
  {U32.is_eq(Hp.Tg(Lg.St.cells(s), c), 11) == False{} : Bool}:
  +et = Wk.wk.v_is_some(Hp.V.at(x, s, c, 0n), t, hat)
  +ht = Hp.view.tag(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), c, 0n, t, et)
  wfc.tg_ne11(Hp.Tg(Lg.St.cells(s), c), Hp.V.tag(t), ht, hne)

# the hit of the con label: register 12 gets the hit branch; a Prj there is the fast step
def wfc.hit_go(isp: Bool, unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +b12: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c1) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c1, 0n), Bk.Term.Mat{kn, hh, mm}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c1), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), hh, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}) : A.AW},
  +hsz: {Nat.is_le(2n+Pg.Term.size(hh), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool},
  +eisp: {U32.is_eq(Hp.V.tag(hh), 11) == isp : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfc.hit_do(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N),
    z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  match isp:
    case True{}:
      match M:
        case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:

          +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +funcs = R.Funcs(extra)
          +RSa = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
          +RSb = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, c1, Hp.Fd(2n, cells, Hp.Fd(3n, cells, c1)), b13, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
          +st2 = Wk.wk.with_regs(M0, RSb)
          +hic1 = {Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M0, cregs), c1, hfix, himg1) : {Lg.St.is_cell(M0, c1) == True{} : Bool}}
          +etg14 = Wk.wk.tag_of(x, M0, c1, Bk.Term.Mat{kn, hh, mm}, 14, {==}, hat1, {==})
          haux = Wk.wk.img_mat_aux(x, M0, c1, kn, hh, mm, h307, himg1, hat1, hwin1, etg14)
          +p = Hp.Fd(3n, cells, c1)
          +c2 = Hp.Fd(2n, cells, p)
          -G = {Lg.Tot.go(R.Funcs(extra), True{}, wfc.hit_do(), Wk.wk.with_regs(M0, RSa), I.Cells.bytes(Hp.Cx.fi(x), N),
              z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No) : Type}
          -IM2 = {Hp.V.img(x, cells, c2) == True{} : Bool}
          -AT2 = {Hp.V.is(Hp.V.at(x, M0, c2, 0n), hh) == True{} : Bool}
          -WI2 = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, c2), x) == True{} : Bool}
          wfc.mat_aux_elim(x, M0, c1, hh, mm, G, haux, hp => qh => qm =>
            wfc.tri_elim(IM2, AT2, WI2, G, qh, himg2 => hat2 => hwin2 =>
              wfc.prj_of(hh, Wk.wk.u32_eq_ok(Hp.V.tag(hh), 11, eisp), G, h2 => ehh => (
                +hicp = {Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M0, cregs), p, hfix, hp) : {Lg.St.is_cell(M0, p) == True{} : Bool}}
                +hic2 = {Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M0, cregs), c2, hfix, himg2) : {Lg.St.is_cell(M0, c2) == True{} : Bool}}
                +e11 = Wk.wk.wr_g(True{}, M0, RSa, 11n)
                +ef3 = wfc.ef(M0, RSa, 3n, Mc.M.g(11n), c1, e11, hic1)
                +ef23 = wfc.ef(M0, RSa, 2n, Mc.M.f(3n, Mc.M.g(11n)), p, ef3, hicp)
                +e12 = Wk.wk.wr_g(True{}, M0, RSb, 12n)
                +ecnd = wfc.ev_tag(st2, 12n, c2, 11, e12, WP.wp.cell_wr(M0, RSb, c2, hic2))
                +hat2p = {(%ehh : {Hp.V.is(Hp.V.at(x, M0, c2, 0n), _) == True{} : Bool}; hat2) : {Hp.V.is(Hp.V.at(x, M0, c2, 0n), Bk.Term.Prj{h2}) == True{} : Bool}}
                +etg11 = Wk.wk.tag_of(x, M0, c2, Bk.Term.Prj{h2}, 11, {==}, hat2p, {==})
                +hbb = {(%Equal.sym(U32, Hp.Tg(cells, c2), 11, etg11) : {U32.is_eq(_, 11) == True{} : Bool}; {==}) :
                  {U32.is_eq(Hp.Tg(cells, c2), 11) == True{} : Bool}}
                +ew2 = {(%ehh : {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), _, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}) : A.AW}; ew) :
                  {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h2}, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}) : A.AW}}
                +ew3 = Equal.trans(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h2}, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}),
                  A.AM.walk(Hp.Cx.ds(x), h2, e, Con{A.Ag{q, k && True{}, hd}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest}}),
                  ew2, wfc.am_prj(Hp.Cx.ds(x), h2, e, q, k, Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}, rest, hq))
                +hsz3 = {(%ehh : {Nat.is_le(2n+Pg.Term.size(_), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}; hsz) :
                  {Nat.is_le(3n+Pg.Term.size(h2), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}}
                +CND = {Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.prj())) : Cr.Cir.Expr}
                -KN2 = {z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No) : Cr.Cir.State -> Type}
                tp = wfc.prj(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h2, himg2, hat2p, hwin2, ew3, hsz3)
                tl2 = Lg.tot.wk.go(funcs, True{}, wfc.prj_do(), st2, I.Cells.bytes(Hp.Cx.fi(x), N), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), KN2, Lg.No, Lg.No, Wk.wk.nat_le_refl(I.Cells.bytes(Hp.Cx.fi(x), N)),
                  +zz => qq => Wk.wk.tot_nop(funcs, True{}, zz, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No, Wk.wk.tot_nop(funcs, True{}, zz, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, qq)),
                  k0 => y => hh0 => hh0, tp)
                tw = Lg.tot.seq.go(funcs, True{}, Mc.M.when(CND, wfc.prj_do()), Cr.Cir.Stmt.nop{}, st2, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No,
                  wfc.if_t(funcs, CND, wfc.prj_do(), Cr.Cir.Stmt.nop{}, st2, I.Cells.bytes(Hp.Cx.fi(x), N), KN2, U32.is_eq(Hp.Tg(cells, c2), 11), ecnd, hbb, tl2))
                WP.wp.set_seq_wr(funcs, True{}, 12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(11n))), Mc.M.do([Mc.M.when(CND, wfc.prj_do())]),
                  M0, RSa, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), c2, ef23, {==}, tw)))))
    case False{}:
      match M:
        case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:

          +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +funcs = R.Funcs(extra)
          +RSa = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
          +RSb = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, c1, Hp.Fd(2n, cells, Hp.Fd(3n, cells, c1)), b13, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
          +st2 = Wk.wk.with_regs(M0, RSb)
          +hic1 = {Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M0, cregs), c1, hfix, himg1) : {Lg.St.is_cell(M0, c1) == True{} : Bool}}
          +etg14 = Wk.wk.tag_of(x, M0, c1, Bk.Term.Mat{kn, hh, mm}, 14, {==}, hat1, {==})
          haux = Wk.wk.img_mat_aux(x, M0, c1, kn, hh, mm, h307, himg1, hat1, hwin1, etg14)
          +p = Hp.Fd(3n, cells, c1)
          +c2 = Hp.Fd(2n, cells, p)
          -G = {Lg.Tot.go(R.Funcs(extra), True{}, wfc.hit_do(), Wk.wk.with_regs(M0, RSa), I.Cells.bytes(Hp.Cx.fi(x), N),
              z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No) : Type}
          -IM2 = {Hp.V.img(x, cells, c2) == True{} : Bool}
          -AT2 = {Hp.V.is(Hp.V.at(x, M0, c2, 0n), hh) == True{} : Bool}
          -WI2 = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, c2), x) == True{} : Bool}
          wfc.mat_aux_elim(x, M0, c1, hh, mm, G, haux, hp => qh => qm =>
            wfc.tri_elim(IM2, AT2, WI2, G, qh, himg2 => hat2 => hwin2 => (
              +hicp = {Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M0, cregs), p, hfix, hp) : {Lg.St.is_cell(M0, p) == True{} : Bool}}
              +hic2 = {Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M0, cregs), c2, hfix, himg2) : {Lg.St.is_cell(M0, c2) == True{} : Bool}}
              +e11 = Wk.wk.wr_g(True{}, M0, RSa, 11n)
              +ef3 = wfc.ef(M0, RSa, 3n, Mc.M.g(11n), c1, e11, hic1)
              +ef23 = wfc.ef(M0, RSa, 2n, Mc.M.f(3n, Mc.M.g(11n)), p, ef3, hicp)
              +e12 = Wk.wk.wr_g(True{}, M0, RSb, 12n)
              +ecnd = wfc.ev_tag(st2, 12n, c2, 11, e12, WP.wp.cell_wr(M0, RSb, c2, hic2))
              +hbf = wfc.tag_ne11(x, M0, c2, hh, hat2, eisp)
              +hz = {(%Equal.sym(Bool, U32.is_eq(Hp.Tg(cells, c2), 11), False{}, hbf) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
                {U32.is_zero(Bool.to_u32(U32.is_eq(Hp.Tg(cells, c2), 11))) == True{} : Bool}}
              +CND = {Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.prj())) : Cr.Cir.Expr}
              tm = wfc.miss(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, c2, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)
              tw = wfc.when_skip(funcs, CND, wfc.prj_do(), st2, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Bool.to_u32(U32.is_eq(Hp.Tg(cells, c2), 11)), ecnd, hz,
                Wk.wk.tot_nop(funcs, True{}, st2, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, tm))
              WP.wp.set_seq_wr(funcs, True{}, 12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(11n))), Mc.M.do([Mc.M.when(CND, wfc.prj_do())]),
                M0, RSa, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), c2, ef23, {==}, tw))))

def wfc.hit(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +b12: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c1) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c1, 0n), Bk.Term.Mat{kn, hh, mm}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c1), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), hh, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}) : A.AW},
  +hsz: {Nat.is_le(2n+Pg.Term.size(hh), Pg.Term.size(Bk.Term.Prj{h})) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfc.hit_do(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N),
    z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  wfc.hit_go(U32.is_eq(Hp.V.tag(hh), 11), unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, kn, hh, mm,
    himg1, hat1, hwin1, ew, hsz, {==})

# after the loop, at a term that is no Mat
def wfc.after_nm(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +b12: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h1: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c1) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c1, 0n), h1) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c1), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h1, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.con()}}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(h)) == True{} : Bool},
  +hne: {U32.is_eq(Hp.V.tag(h1), 14) == False{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.c_hit(), wfc.hit_do()), Cr.Cir.Stmt.nop{}},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +RSa = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
      +hic1 = {Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M0, cregs), c1, hfix, himg1) : {Lg.St.is_cell(M0, c1) == True{} : Bool}}
      +he = wfc.ev_hit(M0, RSa, c1, Wk.wk.wr_g(True{}, M0, RSa, 11n), hic1)
      +etg = wfc.tag_ne(x, M0, c1, h1, hat1, hne)
      +f21 = Hp.Fd(2n, cells, c1)
      +hz = {(%Equal.sym(Bool, U32.is_eq(Hp.Tg(cells, c1), 14), False{}, etg) : {U32.is_zero(Bool.to_u32(_ && U32.is_eq(f21, 2))) == True{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(Hp.Tg(cells, c1), 14) && U32.is_eq(f21, 2))) == True{} : Bool}}
      wfc.after_no(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, Bool.to_u32(U32.is_eq(Hp.Tg(cells, c1), 14) && U32.is_eq(f21, 2)), he, hz)

# after the loop, at a Mat: a hit of con, or a miss
def wfc.after_mat(hit: Bool, unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +b12: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  +kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c1) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c1, 0n), Bk.Term.Mat{kn, hh, mm}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c1), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{kn, hh, mm}, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.con()}}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(Pg.Term.size(Bk.Term.Mat{kn, hh, mm}), Pg.Term.size(h)) == True{} : Bool},
  +ehit: {Sd.Name.is_eq(Pg.Program.name.con(), kn) == hit : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.c_hit(), wfc.hit_do()), Cr.Cir.Stmt.nop{}},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  match hit:
    case True{}:
      match M:
        case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:

          +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +funcs = R.Funcs(extra)
          +RSa = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
          +st = Wk.wk.with_regs(M0, RSa)
          +hic1 = {Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M0, cregs), c1, hfix, himg1) : {Lg.St.is_cell(M0, c1) == True{} : Bool}}
          +he = wfc.ev_hit(M0, RSa, c1, Wk.wk.wr_g(True{}, M0, RSa, 11n), hic1)
          +etg14 = Wk.wk.tag_of(x, M0, c1, Bk.Term.Mat{kn, hh, mm}, 14, {==}, hat1, {==})
          +etm = Wk.wk.v_is_some(Hp.V.at(x, M0, c1, 0n), Bk.Term.Mat{kn, hh, mm}, hat1)
          +enm = wfc.mat_con(U32.to_nat(next), x, cells, c1, kn, hh, mm, Mc.N.con(), Pg.Program.name.con(), etm, wfc.lab_con(x, Wk.wk.with_regs(M0, cregs), hfix))
          +enm2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, cells, c1), 2), Sd.Name.is_eq(Pg.Program.name.con(), kn), True{}, enm, ehit)
          +f21 = Hp.Fd(2n, cells, c1)
          +hbb = {(%Equal.sym(U32, Hp.Tg(cells, c1), 14, etg14) : {U32.is_eq(_, 14) && U32.is_eq(f21, 2) == True{} : Bool};
              (%Equal.sym(Bool, U32.is_eq(f21, 2), True{}, enm2) : {U32.is_eq(14, 14) && _ == True{} : Bool}; {==})) :
            {U32.is_eq(Hp.Tg(cells, c1), 14) && U32.is_eq(f21, 2) == True{} : Bool}}
          +ew2 = Equal.trans(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{kn, hh, mm}, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.con()}}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}}), A.AM.walk(Hp.Cx.ds(x), hh, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}),
            ew, wfc.am_hit(Hp.Cx.ds(x), kn, hh, mm, e, q, k && True{}, Pg.Program.name.con(), Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}, hq, ehit))
          +hsz2 = wfc.sz_mat_h(kn, hh, mm, h, hsz)
          th = wfc.hit(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, kn, hh, mm, himg1, hat1, hwin1, ew2, hsz2)
          Lg.tot.seq.go(funcs, True{}, Mc.M.when(wfc.c_hit(), wfc.hit_do()), Cr.Cir.Stmt.nop{}, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No,
            wfc.if_t(funcs, wfc.c_hit(), wfc.hit_do(), Cr.Cir.Stmt.nop{}, st, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No),
              U32.is_eq(Hp.Tg(cells, c1), 14) && U32.is_eq(f21, 2), he, hbb, th))
    case False{}:
      match M:
        case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:

          +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +RSa = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
          +hic1 = {Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M0, cregs), c1, hfix, himg1) : {Lg.St.is_cell(M0, c1) == True{} : Bool}}
          +he = wfc.ev_hit(M0, RSa, c1, Wk.wk.wr_g(True{}, M0, RSa, 11n), hic1)
          +etg14 = Wk.wk.tag_of(x, M0, c1, Bk.Term.Mat{kn, hh, mm}, 14, {==}, hat1, {==})
          +etm = Wk.wk.v_is_some(Hp.V.at(x, M0, c1, 0n), Bk.Term.Mat{kn, hh, mm}, hat1)
          +enm = wfc.mat_con(U32.to_nat(next), x, cells, c1, kn, hh, mm, Mc.N.con(), Pg.Program.name.con(), etm, wfc.lab_con(x, Wk.wk.with_regs(M0, cregs), hfix))
          +enm2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, cells, c1), 2), Sd.Name.is_eq(Pg.Program.name.con(), kn), False{}, enm, ehit)
          +f21 = Hp.Fd(2n, cells, c1)
          +hz = {(%Equal.sym(U32, Hp.Tg(cells, c1), 14, etg14) : {U32.is_zero(Bool.to_u32(U32.is_eq(_, 14) && U32.is_eq(f21, 2))) == True{} : Bool};
              (%Equal.sym(Bool, U32.is_eq(f21, 2), False{}, enm2) : {U32.is_zero(Bool.to_u32(U32.is_eq(14, 14) && _)) == True{} : Bool}; {==})) :
            {U32.is_zero(Bool.to_u32(U32.is_eq(Hp.Tg(cells, c1), 14) && U32.is_eq(f21, 2))) == True{} : Bool}}
          wfc.after_no(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, Bool.to_u32(U32.is_eq(Hp.Tg(cells, c1), 14) && U32.is_eq(f21, 2)), he, hz)

# after the loop: register 11 holds the cell of h1
def wfc.after(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +b12: U32, +b13: U32, +b14: U32,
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
  +hd: Bk.Term, +tl: Bk.Term, +eax: {ax == Hp.V.con(hd, tl) : Bk.Term},
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32},
  h1: Bk.Term,
  +himg1: {Hp.V.img(x, Lg.St.cells(M), c1) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, M, c1, 0n), h1) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c1), x) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h1, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.con()}}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}}) : A.AW},
  +hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(h)) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.c_hit(), wfc.hit_do()), Cr.Cir.Stmt.nop{}},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  match h1:
    case Bk.Term.Var{+a1}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Var{a1}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Ref{+a1}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Ref{a1}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Ann{+a1, +a2}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Ann{a1, a2}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Let{+a1, +a2, +a3}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Let{a1, a2, a3}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Typ{+a1}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Typ{a1}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Min{+a1, +a2}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Min{a1, a2}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.All{+a1, +a2, +a3}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.All{a1, a2, a3}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Lam{+a1, +a2}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Lam{a1, a2}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.App{+a1, +a2, +a3}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.App{a1, a2, a3}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Sig{+a1, +a2, +a3}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Sig{a1, a2, a3}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Tup{+a1, +a2, +a3}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Tup{a1, a2, a3}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Prj{+a1}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Prj{a1}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Enu{+a1}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Enu{a1}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Lab{+a1}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Lab{a1}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Mat{+a1, +a2, +a3}:
      wfc.after_mat(Sd.Name.is_eq(Pg.Program.name.con(), a1), unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg,
        a1, a2, a3, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Efq{}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Efq{}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Eql{+a1, +a2, +a3}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Eql{a1, a2, a3}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Rfl{}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Rfl{}, himg1, hat1, hwin1, ew, hsz, {==})
    case Bk.Term.Rwt{+a1, +a2, +a3}:
      wfc.after_nm(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, Bk.Term.Rwt{a1, a2, a3}, himg1, hat1, hwin1, ew, hsz, {==})

def wfc.fast_con(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.Fn.walk.prj.con(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, cells, ca)
      +wq = Hp.Qn(cells, ca)
      +tg = Hp.Tg(cells, wx)
      +RS0 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
      +sw = Wk.wk.with_regs(M0, cregs)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hfix = Wk.wk.h_fix(x, sw, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cells, Wk.wk.fix_imgok(x, sw, hfix))
      +hgo = WP.wp.hgo_ca(x, sw, L, rs, fs, chs, ce, e, ca, A.Ag{q, k, ax}, rest, hs)
      +eqn0 = {Wk.wk.chs_con_qn(x, sw, A.Ag{q, k, ax}, rest, ca, hgo) : {wq == Mc.Img.quan(q) : U32}}
      +hzq = {(%eqn0 : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hq = WP.wp.live_of(q, hzq)
      -HA = {Hp.V.held.at(x, sw, wx, 0n, ax) == True{} : Bool}
      -IN1 = {Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, wx), x, sw, L) == True{} : Bool}
      -IN2 = {Hp.V.in(x, sw, L, wx) == True{} : Bool}
      -IN3 = {Lg.St.is_cell(sw, wx) == True{} : Bool}
      +hheld = WP.wp.p1(HA, IN1 & (IN2 & IN3), WP.wp.p2({K.Mem(L, ca) == True{} : Bool}, HA & (IN1 & (IN2 & IN3)),
        Wk.wk.chs_con_wx_info(x, sw, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs)))
      +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, sw, wx, 0n), ax), Hp.V.rc(U32.to_nat(next), cells, wx, 0n), hheld)
      +eat = {Wk.wk.v_is_some(Hp.V.at(x, sw, wx, 0n), ax, hvis) : {Hp.V.tm(U32.to_nat(next), x, cells, wx, 0n) == Some{ax} : Maybe<&2, Bk.Term>}}
      +etgp = Wk.wk.tag_of(x, M0, tc, Bk.Term.Prj{h}, 11, {==}, hat, {==})
      +hbit = {(%Equal.sym(U32, Hp.Tg(cells, tc), 11, etgp) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(cells, tc)), 1)) == False{} : Bool}}
      +hncon = {(%Equal.sym(U32, Hp.Tg(cells, tc), 11, etgp) : {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
        {U32.is_eq(Hp.Tg(cells, tc), Mc.T.con()) == False{} : Bool}}
      +c0 = Hp.Fd(2n, cells, tc)
      -GG = {Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(0n))), Mc.M.while(wfc.cond_w(), wfc.body_w()),
          Mc.M.when(wfc.c_hit(), wfc.hit_do())]), Wk.wk.with_regs(M0, RS0), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No) : Type}
      -IM0 = {Hp.V.img(x, cells, c0) == True{} : Bool}
      -AT0 = {Hp.V.is(Hp.V.at(x, M0, c0, 0n), h) == True{} : Bool}
      -WI0 = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, c0), x) == True{} : Bool}
      tt = wfc.view_con(U32.to_nat(next), x, cells, wx, ax, eat, htg, GG, hd => tl => eax => eh => etl =>
        wfc.tri_elim(IM0, AT0, WI0, GG, Wk.wk.img_child_2(x, M0, tc, Bk.Term.Prj{h}, h, h307, himg, hat, hwin, hbit, hncon, {==}),
          himg0 => hat0 => hwin0 => (
            +hict = {Wk.wk.fix_is_cell_img(x, sw, tc, hfix, himg) : {Lg.St.is_cell(M0, tc) == True{} : Bool}}
            +ef = wfc.ef(M0, RS0, 2n, Mc.M.g(0n), tc, Wk.wk.wr_g(True{}, M0, RS0, 0n), hict)
            +ew0 = {(%Equal.sym(Bk.Term, ax, Hp.V.con(hd, tl), eax) :
                {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, _}, rest}) == A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.con()}}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}}) : A.AW};
                wfc.am_prj(Hp.Cx.ds(x), h, e, q, k, Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}, rest, hq)) :
              {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.con()}}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}}) : A.AW}}
            tloop = wfc.loop(funcs, x, sw, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.c_hit(), wfc.hit_do()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg,
              Hp.Cx.ds(x), e, q, k && True{}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}, hq, h307, hfix, h, c0, himg0, hat0, hwin0,
              c1 => h1 => hi1 => ha1 => hw1 => ew1 => hs1 =>
                wfc.after(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hd, tl, eax, hfix, h307, hq, htg, h1, hi1, ha1, hw1,
                  Equal.trans(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.con()}}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}}), A.AM.walk(Hp.Cx.ds(x), h1, e, Con{A.Ag{q, k && True{}, Bk.Term.Lab{Pg.Program.name.con()}}, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, hd, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, rest}}), ew0, ew1), hs1))
            t2 = Lg.tot.seq.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
              Cr.Cir.Stmt.seq{Mc.M.when(wfc.c_hit(), wfc.hit_do()), Cr.Cir.Stmt.nop{}},
              Wk.wk.with_regs(M0, List.set(&2, U32, RS0, 11n, c0)), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, tloop)
            WP.wp.set_seq_wr(funcs, True{}, 11n, Mc.M.f(2n, Mc.M.g(0n)),
              Mc.M.do([Mc.M.while(wfc.cond_w(), wfc.body_w()), Mc.M.when(wfc.c_hit(), wfc.hit_do())]),
              M0, RS0, I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), c0, ef, {==}, t2))))
      %wfc.con_eq() : Lg.Tot.go(funcs, True{}, _, Wk.wk.with_regs(M0, RS0), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No)
      tt
