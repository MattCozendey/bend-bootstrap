# compiler: the names of a compiled body are in the image's name table
# ======================================================================
#
# sbn.names gives STM.stm.NamesOk for the body of a def of the book: each
# label and Mat key that the tree theorem reads is in the image's name list
# (Img.names, through IP.st.AllIn), or is a known name of a folded literal
# (IP.st.fold.ok).

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ./sem_expr.bend as SE
import ./sem_tree_main.bend as STM

# a name in the list is in the table
def sbn.lab(+xs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M)),
  +h: {IP.st.tr.first(Mc.Img.known(xs), k) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {SE.LabOk(Mc.Img.known(xs), k) == True{} : Bool}:
  +ks = Mc.Img.known(xs)
  +ids = Mc.Img.ids(ks, 0, Mc.Img.Trie.none{})
  +ev = IP.st.nm.ev(ks, k, M, hlen, h)
  +ei = IP.st.nm.ei(ks, k, M, hlen, h)
  +e2 = {(%ei : {Hp.V.name(ks, _) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}; ev) :
    {Hp.V.name(ks, Mc.Img.id(ks, k, 0)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}}
  +h1 = {(%ei : {U32.is_eq(Mc.Img.trie.find(ids, k), _) == True{} : Bool}; IP.img.u32.eq_refl(Mc.Img.trie.find(ids, k))) :
    {U32.is_eq(Mc.Img.trie.find(ids, k), Mc.Img.id(ks, k, 0)) == True{} : Bool}}
  +h2 = {(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, Mc.Img.id(ks, k, 0)), Some{k}, e2) :
      {SE.MaybeNameEq(_, k) == True{} : Bool}; IP.st.tr.name.eq.refl(k)) :
    {SE.MaybeNameEq(Hp.V.name(ks, Mc.Img.id(ks, k, 0)), k) == True{} : Bool}}
  K.bool.and_i(U32.is_eq(Mc.Img.trie.find(ids, k), Mc.Img.id(ks, k, 0)),
    SE.MaybeNameEq(Hp.V.name(ks, Mc.Img.id(ks, k, 0)), k), h1, h2)

# the known names of the folded literals
def sbn.lab.unit(+xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()) == True{} : Bool}:
  sbn.lab(xs, Pg.Program.name.unit(), M, hlen, {==})

def sbn.lab.wnil(+xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.LabOk(Mc.Img.known(xs), Pg.Program.name.wnil()) == True{} : Bool}:
  sbn.lab(xs, Pg.Program.name.wnil(), M, hlen, {==})

def sbn.lab.wcon(+xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.LabOk(Mc.Img.known(xs), Pg.Program.name.wcon()) == True{} : Bool}:
  sbn.lab(xs, Pg.Program.name.wcon(), M, hlen, {==})

def sbn.lab.true(+xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.LabOk(Mc.Img.known(xs), Pg.Program.name.true()) == True{} : Bool}:
  sbn.lab(xs, Pg.Program.name.true(), M, hlen, {==})

def sbn.lab.false(+xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.LabOk(Mc.Img.known(xs), Pg.Program.name.false()) == True{} : Bool}:
  sbn.lab(xs, Pg.Program.name.false(), M, hlen, {==})

def sbn.lab.u32(+xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.LabOk(Mc.Img.known(xs), Mc.Img.name.u32()) == True{} : Bool}:
  sbn.lab(xs, Mc.Img.name.u32(), M, hlen, {==})

def sbn.lab.zero(+xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.LabOk(Mc.Img.known(xs), Mc.Img.name.zero()) == True{} : Bool}:
  sbn.lab(xs, Mc.Img.name.zero(), M, hlen, {==})

def sbn.lab.succ(+xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.LabOk(Mc.Img.known(xs), Mc.Img.name.succ()) == True{} : Bool}:
  sbn.lab(xs, Mc.Img.name.succ(), M, hlen, {==})

# ExprNamesOk of a folded literal, one level down, at an abstract name list (on
# Img.known a conversion would search the known names)
def sbn.bit.t.eq(+ks: List<&2, List<&2, Word(8n)>>) ->
  {SE.ExprNamesOk(ks, Pg.Program.bit(True{})) == (SE.LabOk(ks, Pg.Program.name.true()) && SE.LabOk(ks, Pg.Program.name.unit())) : Bool}:
  {==}

def sbn.bit.f.eq(+ks: List<&2, List<&2, Word(8n)>>) ->
  {SE.ExprNamesOk(ks, Pg.Program.bit(False{})) == (SE.LabOk(ks, Pg.Program.name.false()) && SE.LabOk(ks, Pg.Program.name.unit())) : Bool}:
  {==}

def sbn.word.z.eq(+ks: List<&2, List<&2, Word(8n)>>, +v: U32) ->
  {SE.ExprNamesOk(ks, Hp.V.word(0n, v)) == (SE.LabOk(ks, Pg.Program.name.wnil()) && SE.LabOk(ks, Pg.Program.name.unit())) : Bool}:
  {==}

def sbn.word.s.eq(+ks: List<&2, List<&2, Word(8n)>>, +p: Nat, +v: U32) ->
  {SE.ExprNamesOk(ks, Hp.V.word(1n+p, v)) ==
    (SE.LabOk(ks, Pg.Program.name.wcon()) && (SE.ExprNamesOk(ks, Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0))) &&
      (SE.ExprNamesOk(ks, Hp.V.word(p, U32.shrn(v, 1n))) && SE.LabOk(ks, Pg.Program.name.unit())))) : Bool}:
  {==}

def sbn.nat.z.eq(+ks: List<&2, List<&2, Word(8n)>>) ->
  {SE.ExprNamesOk(ks, Hp.V.nat(0n)) == (SE.LabOk(ks, Mc.Img.name.zero()) && SE.LabOk(ks, Pg.Program.name.unit())) : Bool}:
  {==}

def sbn.nat.s.eq(+ks: List<&2, List<&2, Word(8n)>>, +p: Nat) ->
  {SE.ExprNamesOk(ks, Hp.V.nat(1n+p)) ==
    (SE.LabOk(ks, Mc.Img.name.succ()) && (SE.ExprNamesOk(ks, Hp.V.nat(p)) && SE.LabOk(ks, Pg.Program.name.unit()))) : Bool}:
  {==}

# the folded literals
def sbn.bit(b: Bool, +xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.ExprNamesOk(Mc.Img.known(xs), Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, SE.ExprNamesOk(Mc.Img.known(xs), Pg.Program.bit(True{})),
        SE.LabOk(Mc.Img.known(xs), Pg.Program.name.true()) && SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
        sbn.bit.t.eq(Mc.Img.known(xs))) : {_ == True{} : Bool}
      K.bool.and_i(SE.LabOk(Mc.Img.known(xs), Pg.Program.name.true()), SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
        sbn.lab.true(xs, M, hlen), sbn.lab.unit(xs, M, hlen))
    case False{}:
      %Equal.sym(Bool, SE.ExprNamesOk(Mc.Img.known(xs), Pg.Program.bit(False{})),
        SE.LabOk(Mc.Img.known(xs), Pg.Program.name.false()) && SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
        sbn.bit.f.eq(Mc.Img.known(xs))) : {_ == True{} : Bool}
      K.bool.and_i(SE.LabOk(Mc.Img.known(xs), Pg.Program.name.false()), SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
        sbn.lab.false(xs, M, hlen), sbn.lab.unit(xs, M, hlen))

def sbn.word(n: Nat, +v: U32, +xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.ExprNamesOk(Mc.Img.known(xs), Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      %Equal.sym(Bool, SE.ExprNamesOk(Mc.Img.known(xs), Hp.V.word(0n, v)),
        SE.LabOk(Mc.Img.known(xs), Pg.Program.name.wnil()) && SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
        sbn.word.z.eq(Mc.Img.known(xs), v)) : {_ == True{} : Bool}
      K.bool.and_i(SE.LabOk(Mc.Img.known(xs), Pg.Program.name.wnil()), SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
        sbn.lab.wnil(xs, M, hlen), sbn.lab.unit(xs, M, hlen))
    case 1n++p:
      +b = U32.is_ne(U32.and(v, 1), 0)
      +wt = Hp.V.word(p, U32.shrn(v, 1n))
      %Equal.sym(Bool, SE.ExprNamesOk(Mc.Img.known(xs), Hp.V.word(1n+p, v)),
        SE.LabOk(Mc.Img.known(xs), Pg.Program.name.wcon()) &&
          (SE.ExprNamesOk(Mc.Img.known(xs), Pg.Program.bit(b)) && (SE.ExprNamesOk(Mc.Img.known(xs), wt) && SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()))),
        sbn.word.s.eq(Mc.Img.known(xs), p, v)) : {_ == True{} : Bool}
      K.bool.and_i(SE.LabOk(Mc.Img.known(xs), Pg.Program.name.wcon()),
        SE.ExprNamesOk(Mc.Img.known(xs), Pg.Program.bit(b)) && (SE.ExprNamesOk(Mc.Img.known(xs), wt) && SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit())),
        sbn.lab.wcon(xs, M, hlen),
        K.bool.and_i(SE.ExprNamesOk(Mc.Img.known(xs), Pg.Program.bit(b)), SE.ExprNamesOk(Mc.Img.known(xs), wt) && SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
          sbn.bit(b, xs, M, hlen),
          K.bool.and_i(SE.ExprNamesOk(Mc.Img.known(xs), wt), SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
            sbn.word(p, U32.shrn(v, 1n), xs, M, hlen), sbn.lab.unit(xs, M, hlen))))

# ExprNamesOk of a U32 literal, one level down, at an abstract name list (on
# Img.known a conversion would search the known names)
def sbn.u32.eq(+ks: List<&2, List<&2, Word(8n)>>, +v: U32) ->
  {SE.ExprNamesOk(ks, Hp.V.u32(v)) ==
    (SE.LabOk(ks, Mc.Img.name.u32()) && (SE.ExprNamesOk(ks, Hp.V.word(32n, v)) && SE.LabOk(ks, Pg.Program.name.unit()))) : Bool}:
  {==}

def sbn.u32(+v: U32, +xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.ExprNamesOk(Mc.Img.known(xs), Hp.V.u32(v)) == True{} : Bool}:
  +ks = Mc.Img.known(xs)
  +wt = Hp.V.word(32n, v)
  %Equal.sym(Bool, SE.ExprNamesOk(ks, Hp.V.u32(v)),
    SE.LabOk(ks, Mc.Img.name.u32()) && (SE.ExprNamesOk(ks, wt) && SE.LabOk(ks, Pg.Program.name.unit())), sbn.u32.eq(ks, v)) :
    {_ == True{} : Bool}
  K.bool.and_i(SE.LabOk(ks, Mc.Img.name.u32()), SE.ExprNamesOk(ks, wt) && SE.LabOk(ks, Pg.Program.name.unit()),
    sbn.lab.u32(xs, M, hlen),
    K.bool.and_i(SE.ExprNamesOk(ks, wt), SE.LabOk(ks, Pg.Program.name.unit()),
      sbn.word(32n, v, xs, M, hlen), sbn.lab.unit(xs, M, hlen)))

def sbn.nat(n: Nat, +xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M))) ->
  {SE.ExprNamesOk(Mc.Img.known(xs), Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      %Equal.sym(Bool, SE.ExprNamesOk(Mc.Img.known(xs), Hp.V.nat(0n)),
        SE.LabOk(Mc.Img.known(xs), Mc.Img.name.zero()) && SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
        sbn.nat.z.eq(Mc.Img.known(xs))) : {_ == True{} : Bool}
      K.bool.and_i(SE.LabOk(Mc.Img.known(xs), Mc.Img.name.zero()), SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
        sbn.lab.zero(xs, M, hlen), sbn.lab.unit(xs, M, hlen))
    case 1n++p:
      +nt = Hp.V.nat(p)
      %Equal.sym(Bool, SE.ExprNamesOk(Mc.Img.known(xs), Hp.V.nat(1n+p)),
        SE.LabOk(Mc.Img.known(xs), Mc.Img.name.succ()) && (SE.ExprNamesOk(Mc.Img.known(xs), nt) && SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit())),
        sbn.nat.s.eq(Mc.Img.known(xs), p)) : {_ == True{} : Bool}
      K.bool.and_i(SE.LabOk(Mc.Img.known(xs), Mc.Img.name.succ()), SE.ExprNamesOk(Mc.Img.known(xs), nt) && SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
        sbn.lab.succ(xs, M, hlen),
        K.bool.and_i(SE.ExprNamesOk(Mc.Img.known(xs), nt), SE.LabOk(Mc.Img.known(xs), Pg.Program.name.unit()),
          sbn.nat(p, xs, M, hlen), sbn.lab.unit(xs, M, hlen)))

# a folded tuple has only known names
def sbn.fold.res(+t: Bk.Term, +cell: Cr.Cir.Cell, +xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M)),
  fr: IP.st.FoldRes<t, cell>) ->
  {SE.ExprNamesOk(Mc.Img.known(xs), t) == True{} : Bool}:
  match fr:
    case IP.st.FoldRes.word{+w, +v, +ecell, +hok, +et}:
      %et : {SE.ExprNamesOk(Mc.Img.known(xs), _) == True{} : Bool}
      sbn.word(U32.to_nat(w), v, xs, M, hlen)
    case IP.st.FoldRes.u32{+v, +ecell, +et}:
      %et : {SE.ExprNamesOk(Mc.Img.known(xs), _) == True{} : Bool}
      sbn.u32(v, xs, M, hlen)
    case IP.st.FoldRes.nat{+n, +ecell, +et}:
      %et : {SE.ExprNamesOk(Mc.Img.known(xs), _) == True{} : Bool}
      sbn.nat(U32.to_nat(n), xs, M, hlen)

def sbn.tup(m: Maybe<&2, Cr.Cir.Cell>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M)),
  +em: {Mc.Img.fold(Bk.Term.Tup{q, a, b}) == m : Maybe<&2, Cr.Cir.Cell>},
  +h: IP.st.AllIn(Mc.Img.names.tup(m, acc, ac => Mc.Img.names(a, Mc.Img.names(b, ac))), Mc.Img.known(xs)),
  ka: IP.st.AllIn(Mc.Img.names(a, Mc.Img.names(b, acc)), Mc.Img.known(xs)) -> {SE.ExprNamesOk(Mc.Img.known(xs), a) == True{} : Bool},
  kb: IP.st.AllIn(Mc.Img.names(b, acc), Mc.Img.known(xs)) -> {SE.ExprNamesOk(Mc.Img.known(xs), b) == True{} : Bool}) ->
  {SE.ExprNamesOk(Mc.Img.known(xs), Bk.Term.Tup{q, a, b}) == True{} : Bool}:
  match m:
    case Some{+c}:
      sbn.fold.res(Bk.Term.Tup{q, a, b}, c, xs, M, hlen, IP.st.fold.ok(Bk.Term.Tup{q, a, b}, c, em))
    case None{}:
      K.bool.and_i(SE.ExprNamesOk(Mc.Img.known(xs), a), SE.ExprNamesOk(Mc.Img.known(xs), b),
        ka(h), kb(IP.st.allin.names(a, Mc.Img.names(b, acc), Mc.Img.known(xs), h)))

# the expressions
def sbn.eno(t: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>, +xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M)),
  +h: IP.st.AllIn(Mc.Img.names(t, acc), Mc.Img.known(xs))) ->
  {SE.ExprNamesOk(Mc.Img.known(xs), t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      sbn.eno(a, Mc.Img.names(b, acc), xs, M, hlen, h)
    case Bk.Term.Let{_, +v, +f}:
      K.bool.and_i(SE.ExprNamesOk(Mc.Img.known(xs), v), SE.ExprNamesOk(Mc.Img.known(xs), f),
        sbn.eno(v, Mc.Img.names(f, acc), xs, M, hlen, h),
        sbn.eno(f, acc, xs, M, hlen, IP.st.allin.names(v, Mc.Img.names(f, acc), Mc.Img.known(xs), h)))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, +f, +a}:
      K.bool.and_i(SE.ExprNamesOk(Mc.Img.known(xs), f), SE.ExprNamesOk(Mc.Img.known(xs), a),
        sbn.eno(f, Mc.Img.names(a, acc), xs, M, hlen, h),
        sbn.eno(a, acc, xs, M, hlen, IP.st.allin.names(f, Mc.Img.names(a, acc), Mc.Img.known(xs), h)))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      sbn.tup(Mc.Img.fold(Bk.Term.Tup{q, a, b}), q, a, b, acc, xs, M, hlen, {==}, h,
        ha => sbn.eno(a, Mc.Img.names(b, acc), xs, M, hlen, ha),
        hb => sbn.eno(b, acc, xs, M, hlen, hb))
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{+nm}:
      sbn.lab(xs, nm, M, hlen, IP.st.allin.hd(nm, acc, Mc.Img.known(xs), h))
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# the case tree
def sbn.tree(t: Bk.Term, +acc: List<&2, List<&2, Word(8n)>>, +xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M)),
  +h: IP.st.AllIn(Mc.Img.names(t, acc), Mc.Img.known(xs))) ->
  {STM.stm.NamesOk(Mc.Img.known(xs), t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      sbn.eno(Bk.Term.Var{i}, acc, xs, M, hlen, h)
    case Bk.Term.Ref{+k}:
      sbn.eno(Bk.Term.Ref{k}, acc, xs, M, hlen, h)
    case Bk.Term.Ann{+a, +b}:
      sbn.tree(a, Mc.Img.names(b, acc), xs, M, hlen, h)
    case Bk.Term.Let{_, +v, +f}:
      K.bool.and_i(SE.ExprNamesOk(Mc.Img.known(xs), v), STM.stm.NamesOk(Mc.Img.known(xs), f),
        sbn.eno(v, Mc.Img.names(f, acc), xs, M, hlen, h),
        sbn.tree(f, acc, xs, M, hlen, IP.st.allin.names(v, Mc.Img.names(f, acc), Mc.Img.known(xs), h)))
    case Bk.Term.Typ{+a}:
      sbn.eno(Bk.Term.Typ{a}, acc, xs, M, hlen, h)
    case Bk.Term.Min{+a, +b}:
      sbn.eno(Bk.Term.Min{a, b}, acc, xs, M, hlen, h)
    case Bk.Term.All{+q, +a, +b}:
      sbn.eno(Bk.Term.All{q, a, b}, acc, xs, M, hlen, h)
    case Bk.Term.Lam{_, +f}:
      sbn.tree(f, acc, xs, M, hlen, h)
    case Bk.Term.App{_, +f, +a}:
      K.bool.and_i(STM.stm.NamesOk(Mc.Img.known(xs), f), SE.ExprNamesOk(Mc.Img.known(xs), a),
        sbn.tree(f, Mc.Img.names(a, acc), xs, M, hlen, h),
        sbn.eno(a, acc, xs, M, hlen, IP.st.allin.names(f, Mc.Img.names(a, acc), Mc.Img.known(xs), h)))
    case Bk.Term.Sig{+q, +a, +b}:
      sbn.eno(Bk.Term.Sig{q, a, b}, acc, xs, M, hlen, h)
    case Bk.Term.Tup{+q, +a, +b}:
      sbn.eno(Bk.Term.Tup{q, a, b}, acc, xs, M, hlen, h)
    case Bk.Term.Prj{+h0}:
      sbn.tree(h0, acc, xs, M, hlen, h)
    case Bk.Term.Enu{+es}:
      sbn.eno(Bk.Term.Enu{es}, acc, xs, M, hlen, h)
    case Bk.Term.Lab{+nm}:
      sbn.eno(Bk.Term.Lab{nm}, acc, xs, M, hlen, h)
    case Bk.Term.Mat{+k, +h0, +m}:
      +acc1 = Mc.Img.names(h0, Mc.Img.names(m, acc))
      +ht = IP.st.allin.tl(k, acc1, Mc.Img.known(xs), h)
      K.bool.and_i(SE.LabOk(Mc.Img.known(xs), k) && STM.stm.NamesOk(Mc.Img.known(xs), h0), STM.stm.NamesOk(Mc.Img.known(xs), m),
        K.bool.and_i(SE.LabOk(Mc.Img.known(xs), k), STM.stm.NamesOk(Mc.Img.known(xs), h0),
          sbn.lab(xs, k, M, hlen, IP.st.allin.hd(k, acc1, Mc.Img.known(xs), h)),
          sbn.tree(h0, Mc.Img.names(m, acc), xs, M, hlen, ht)),
        sbn.tree(m, acc, xs, M, hlen, IP.st.allin.names(h0, Mc.Img.names(m, acc), Mc.Img.known(xs), ht)))
    case Bk.Term.Efq{}:
      sbn.eno(Bk.Term.Efq{}, acc, xs, M, hlen, h)
    case Bk.Term.Eql{+a, +b, +z}:
      sbn.eno(Bk.Term.Eql{a, b, z}, acc, xs, M, hlen, h)
    case Bk.Term.Rfl{}:
      sbn.eno(Bk.Term.Rfl{}, acc, xs, M, hlen, h)
    case Bk.Term.Rwt{+e, +p, +f}:
      sbn.eno(Bk.Term.Rwt{e, p, f}, acc, xs, M, hlen, h)

# the def of a name
def sbn.isn(m: Maybe<Bk.Def>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def sbn.none_ne_some(-d: Bk.Def, e: {None{} == Some{d} : Maybe<Bk.Def>}) -> Empty:
  %e : sbn.isn(_)
  Unit{}

def sbn.body(m: Maybe<Bk.Def>, +dv: Bk.Term) -> Bk.Term:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      v
    case None{}:
      dv

def sbn.defs(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +xs: List<&2, List<&2, Word(8n)>>, +M: U32,
  +hlen: N.Le(List.length(&2, List<&2, Word(8n)>, Mc.Img.known(xs)), U32.to_nat(M)),
  +h: IP.st.AllIn(Mc.Img.names.defs(ds), Mc.Img.known(xs)),
  +hdef: {El.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}) ->
  {STM.stm.NamesOk(Mc.Img.known(xs), v) == True{} : Bool}:
  match ds:
    case Nil{}:
      Empty.absurd({STM.stm.NamesOk(Mc.Img.known(xs), v) == True{} : Bool}, sbn.none_ne_some(Bk.Def{k, T, v, o}, hdef))
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest}:
      K.bool.case(Sd.Name.is_eq(n, k), {STM.stm.NamesOk(Mc.Img.known(xs), v) == True{} : Bool},
        +ht =>
          +e1 = {(%ht : {El.Book.get.if(_, Bk.Def{n, T0, v0, o0}, El.Book.get(rest, k)) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}; hdef) :
            {Some{Bk.Def{n, T0, v0, o0}} == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}}
          +ev = Equal.cong(Maybe<Bk.Def>, Bk.Term, z => sbn.body(z, v0), Some{Bk.Def{n, T0, v0, o0}}, Some{Bk.Def{k, T, v, o}}, e1)
          %ev : {STM.stm.NamesOk(Mc.Img.known(xs), _) == True{} : Bool}
          sbn.tree(v0, Mc.Img.names.defs(rest), xs, M, hlen, h),
        +hf =>
          +e1 = {(%hf : {El.Book.get.if(_, Bk.Def{n, T0, v0, o0}, El.Book.get(rest, k)) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}; hdef) :
            {El.Book.get(rest, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}}
          sbn.defs(rest, k, T, v, o, xs, M, hlen, IP.st.allin.names(v0, Mc.Img.names.defs(rest), Mc.Img.known(xs), h), e1))

# the top
def sbn.names(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +im: U32, +first: U32,
  +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hdef: {El.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}) ->
  {STM.stm.NamesOk(Hp.Cx.ks(I.Cx.of(ds, im, first)), v) == True{} : Bool}:
  +xs = Mc.Img.names.defs(ds)
  sbn.defs(ds, k, T, v, o, xs, 67108864, IP.st.nlen.known(ds, IP.st.hsm(p, ds, rd, small)), IP.st.allin.known(xs), hdef)
