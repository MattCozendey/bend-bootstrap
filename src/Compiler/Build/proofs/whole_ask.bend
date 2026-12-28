# Build: the turns of a found session read the same in its whole (O3b, piece 5)
# ==============================================================================
#
# A turn of a session ends at a value v, which Nu.Val.turn reads as a halt (its bytes) or a request Do{req, k}, both at
# pairs of Q1 only. Where our solver finds ds and its halts and requests hold pairs of Q1 (F.Book.is_whole: Halt.is_type,
# Ask.is_type, List.no_do), the whole of v reads as v does, with the whole of the function k (bytes.q1 and session.halt
# for halts; ask.q1 for requests).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Theory/impl.bend as Th
import ../../../Theory/claims.bend as Cl
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/typed_data.bend as TD
import ../../Code/impl.bend as Cd
import ../../Code/proofs/whole.bend as W
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Naive/proofs/bytes.bend as By
import ../../Facts/impl.bend as F
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Bd
import ./whole_bytes.bend as B
import ./whole_facts.bend as Wa
import ./whole_q1.bend as Wq
import ./whole_session.bend as Wx
import ./whole_askq1.bend as Wq5
import ./whole_turns.bend as Wt

# the whole of how a turn ends: the function of a request is the whole of the one of the code
def Turn.whole(t: Nu.Turn) -> Nu.Turn:
  match t:
    case Nu.Turn.ask{req, k}:
      Nu.Turn.ask{req, W.Val.all(k)}
    case t0:
      t0

# Forward monotonicity of unbytes under Term.whole / Val.all
# ----------------------------------------------------------

def unword_fix.s(+p: Nat, -s: Bk.Term, x: Wq5.UWS<p, s>,
  rec: @+w: Bk.Term -> @-x1: Word(p) -> {Pg.Program.unword(p, w) == Some{x1} : Maybe<&2, Word(p)>} -> {B.Term.whole(w) == w : Bk.Term}) ->
  {B.Term.whole(s) == s : Bk.Term}:
  match x:
    case Wq5.UWS{+k, +bt, +u1, +w, +u2, e, _, +x1, hw}:
      %Equal.sym(Bk.Term, s, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}, e) : {B.Term.whole(_) == _ : Bk.Term}
      %Equal.sym(Bk.Term, B.Term.whole(w), w, rec(w, x1, hw)) : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{u2}}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}} : Bk.Term}
      {==}

def unword_fix.z(-s: Bk.Term, x: Wq5.UW0<s>) -> {B.Term.whole(s) == s : Bk.Term}:
  match x:
    case Wq5.UW0{+k, +u, e}:
      %Equal.sym(Bk.Term, s, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}}, e) : {B.Term.whole(_) == _ : Bk.Term}
      {==}

def unword_fix(n: Nat, +s: Bk.Term, -x: Word(n), h: {Pg.Program.unword(n, s) == Some{x} : Maybe<&2, Word(n)>}) -> {B.Term.whole(s) == s : Bk.Term}:
  match n:
    case 0n:
      unword_fix.z(s, Wq5.uw0(s, x, h))
    case 1n++p:
      unword_fix.s(p, s, Wq5.uws(p, s, x, h), w => x1 => hw => unword_fix(p, w, x1, hw))

def unbytes_fix.nil(-s: Bk.Term, x: Wq5.UB<s, Nil{}>) -> {B.Term.whole(s) == s : Bk.Term}:
  match x:
    case Wq5.UB.nil{+k, +u, e}:
      %Equal.sym(Bk.Term, s, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}}, e) : {B.Term.whole(_) == _ : Bk.Term}
      {==}
    case Wq5.UB.con{_, _, _, _, +b, +o1, _, _, eo, _, _}:
      K.ff({B.Term.whole(s) == s : Bk.Term}, Equal.cong(List<&2, Word(8n)>, Bool, xs => Wq5.list_is_con(Word(8n), xs), Nil{}, Con{b, o1}, eo))

def unbytes_fix.con(+b0: Word(8n), +o0: List<&2, Word(8n)>, -s: Bk.Term, x: Wq5.UB<s, Con{b0, o0}>,
  rec: @+rest: Bk.Term -> {Pg.Program.unbytes(rest) == Some{o0} : Maybe<&2, List<&2, Word(8n)>>} -> {B.Term.whole(rest) == rest : Bk.Term}) ->
  {B.Term.whole(s) == s : Bk.Term}:
  match x:
    case Wq5.UB.nil{+k, +u, e}:
      %Equal.sym(Bk.Term, s, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}}, e) : {B.Term.whole(_) == _ : Bk.Term}
      {==}
    case Wq5.UB.con{+k, +w, +rest, +u, +b, +o1, e, _, eo, hw, hr}:
      +eo1 = Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => Wq5.list_tail(Word(8n), xs), Con{b, o1}, Con{b0, o0}, Equal.sym(List<&2, Word(8n)>, Con{b0, o0}, Con{b, o1}, eo))
      %Equal.sym(Bk.Term, s, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}}, e) : {B.Term.whole(_) == _ : Bk.Term}
      %Equal.sym(Bk.Term, B.Term.whole(w), w, unword_fix(8n, w, b, hw)) : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Tup{Bk.Quan.Q1{}, B.Term.whole(rest), Bk.Term.Lab{u}}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}} : Bk.Term}
      %Equal.sym(Bk.Term, B.Term.whole(rest), rest, rec(rest, (%eo1 : {Pg.Program.unbytes(rest) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; hr))) : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{u}}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}} : Bk.Term}
      {==}

def unbytes_fix(o: List<&2, Word(8n)>, +s: Bk.Term, h: {Pg.Program.unbytes(s) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> {B.Term.whole(s) == s : Bk.Term}:
  match o:
    case Nil{}:
      unbytes_fix.nil(s, Wq5.ub(s, Nil{}, h))
    case Con{+b0, +o0}:
      unbytes_fix.con(b0, o0, s, Wq5.ub(s, Con{b0, o0}, h), rest => hr => unbytes_fix(o0, rest, hr))

def bytes_whole(+v: Cd.Val, +o: List<&2, Word(8n)>, +h: {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Sp.Val.bytes(W.Val.all(v)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Bk.Term, Sp.Term.of(W.Val.all(v)), B.Term.whole(Sp.Term.of(v)), B.of.all(v)) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Bk.Term, B.Term.whole(Sp.Term.of(v)), Sp.Term.of(v), unbytes_fix(o, Sp.Term.of(v), h)) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  h

def bytes_none.of(m: Maybe<&2, List<&2, Word(8n)>>, +v: Cd.Val,
  ev: {Sp.Val.bytes(v) == m : Maybe<&2, List<&2, Word(8n)>>},
  ew: {Sp.Val.bytes(W.Val.all(v)) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> {Sp.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match m:
    case None{}:
      ev
    case Some{+o}:
      K.ft({Sp.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>},
        Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, x => K.Maybe.is(List<&2, Word(8n)>, x), Some{o}, None{},
          Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{o}, Sp.Val.bytes(W.Val.all(v)), None{},
            Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(W.Val.all(v)), Some{o}, bytes_whole(v, o, ev)), ew)))

def bytes_none(+v: Cd.Val, ew: {Sp.Val.bytes(W.Val.all(v)) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> {Sp.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  bytes_none.of(Sp.Val.bytes(v), v, {==}, ew)

# Inverting By.nf on Do
# ---------------------

type NfTup<-u: Bk.Term, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term> is Data:
  NfTup{u1: Bk.Term, u2: Bk.Term, eu: {u == Bk.Term.Tup{q, u1, u2} : Bk.Term}, e1: {By.nf(u1) == a : Bk.Term}, e2: {By.nf(u2) == b : Bk.Term}}

def nf_tup(u: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +h: {By.nf(u) == Bk.Term.Tup{q, a, b} : Bk.Term}) -> NfTup<u, q, a, b>:
  match u:
    case Bk.Term.Tup{+r, +u1, +u2}:
      +eq = {Equal.cong(Bk.Term, Bk.Quan, Wt.tup_q, Bk.Term.Tup{r, By.nf(u1), By.nf(u2)}, Bk.Term.Tup{q, a, b}, h) : {r == q : Bk.Quan}}
      +e1 = {Equal.cong(Bk.Term, Bk.Term, Wt.tup_a, Bk.Term.Tup{r, By.nf(u1), By.nf(u2)}, Bk.Term.Tup{q, a, b}, h) : {By.nf(u1) == a : Bk.Term}}
      +e2 = {Equal.cong(Bk.Term, Bk.Term, Wt.tup_b, Bk.Term.Tup{r, By.nf(u1), By.nf(u2)}, Bk.Term.Tup{q, a, b}, h) : {By.nf(u2) == b : Bk.Term}}
      NfTup{u1, u2, (%eq : {Bk.Term.Tup{r, u1, u2} == Bk.Term.Tup{_, u1, u2} : Bk.Term}; {==}), e1, e2}
    case Bk.Term.Var{_}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Ref{_}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Ann{_, _}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Let{_, _, _}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Typ{_}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Min{_, _}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.All{_, _, _}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Lam{_, _}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.App{_, _, _}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Sig{_, _, _}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Prj{_}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Enu{_}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Lab{_}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Mat{_, _, _}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Efq{}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Eql{_, _, _}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Rfl{}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))
    case Bk.Term.Rwt{_, _, _}:
      K.ff(NfTup<u, q, a, b>, Equal.cong(Bk.Term, Bool, Wq5.is_tup, By.nf(u), Bk.Term.Tup{q, a, b}, h))

def nf_lab(u: Bk.Term, +k: List<&2, Word(8n)>, h: {By.nf(u) == Bk.Term.Lab{k} : Bk.Term}) -> {u == Bk.Term.Lab{k} : Bk.Term}:
  match u:
    case Bk.Term.Lab{+j}:
      %Equal.cong(Bk.Term, List<&2, Word(8n)>, Wt.lab_k, Bk.Term.Lab{j}, Bk.Term.Lab{k}, h) : {Bk.Term.Lab{j} == Bk.Term.Lab{_} : Bk.Term}
      {==}
    case Bk.Term.Var{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Ref{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Ann{_, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Let{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Typ{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Min{_, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.All{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Lam{_, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.App{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Sig{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Tup{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Prj{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Enu{_}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Mat{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Efq{}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Eql{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Rfl{}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))
    case Bk.Term.Rwt{_, _, _}:
      K.ff({u == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, Wq5.is_lab, By.nf(u), Bk.Term.Lab{k}, h))

type NfDo<-u: Bk.Term, -q1: Bk.Quan, -q2: Bk.Quan, -q3: Bk.Quan, -j: List<&2, Word(8n)>, -a: Bk.Term, -un: List<&2, Word(8n)>> is Data:
  NfDo{ru: Bk.Term, cu: Bk.Term, eu: {u == Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}} : Bk.Term}, er: {By.nf(ru) == a : Bk.Term}}

def join_do(-u: Bk.Term, -r1: Bk.Term, -r2: Bk.Term, +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +un: List<&2, Word(8n)>,
  -d: Bk.Term, +ru: Bk.Term, +cu: Bk.Term, -e: Bk.Term,
  e1: {u == Bk.Term.Tup{q1, d, r1} : Bk.Term}, ed: {d == Bk.Term.Lab{j} : Bk.Term},
  e2: {r1 == Bk.Term.Tup{q2, ru, r2} : Bk.Term}, e3: {r2 == Bk.Term.Tup{q3, cu, e} : Bk.Term}, ee: {e == Bk.Term.Lab{un} : Bk.Term}) ->
  {u == Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}} : Bk.Term}:
  %ee : {u == Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, _}}} : Bk.Term}
  %e3 : {u == Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, _}} : Bk.Term}
  %e2 : {u == Bk.Term.Tup{q1, Bk.Term.Lab{j}, _} : Bk.Term}
  %ed : {u == Bk.Term.Tup{q1, _, r1} : Bk.Term}
  e1

def nf_do.s3(-u: Bk.Term, +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +a: Bk.Term, -b: Bk.Term, +un: List<&2, Word(8n)>,
  -d: Bk.Term, -r1: Bk.Term, +ru: Bk.Term, -r2: Bk.Term,
  e1: {u == Bk.Term.Tup{q1, d, r1} : Bk.Term}, ed: {d == Bk.Term.Lab{j} : Bk.Term},
  e2: {r1 == Bk.Term.Tup{q2, ru, r2} : Bk.Term}, er: {By.nf(ru) == a : Bk.Term},
  x3: NfTup<r2, q3, b, Bk.Term.Lab{un}>) -> NfDo<u, q1, q2, q3, j, a, un>:
  match x3:
    case NfTup{+cu, +e, e3, _, he}:
      NfDo{ru, cu, join_do(u, r1, r2, q1, q2, q3, j, un, d, ru, cu, e, e1, ed, e2, e3, nf_lab(e, un, he)), er}

def nf_do.s2(-u: Bk.Term, +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, +un: List<&2, Word(8n)>,
  -d: Bk.Term, -r1: Bk.Term, e1: {u == Bk.Term.Tup{q1, d, r1} : Bk.Term}, ed: {d == Bk.Term.Lab{j} : Bk.Term},
  x2: NfTup<r1, q2, a, Bk.Term.Tup{q3, b, Bk.Term.Lab{un}}>) -> NfDo<u, q1, q2, q3, j, a, un>:
  match x2:
    case NfTup{+ru, +r2, e2, er, h2}:
      nf_do.s3(u, q1, q2, q3, j, a, b, un, d, r1, ru, r2, e1, ed, e2, er, nf_tup(r2, q3, b, Bk.Term.Lab{un}, h2))

def nf_do.s1(-u: Bk.Term, +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, +un: List<&2, Word(8n)>,
  x1: NfTup<u, q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, a, Bk.Term.Tup{q3, b, Bk.Term.Lab{un}}}>) -> NfDo<u, q1, q2, q3, j, a, un>:
  match x1:
    case NfTup{+d, +r1, e1, hd, h1}:
      nf_do.s2(u, q1, q2, q3, j, a, b, un, d, r1, e1, nf_lab(d, j, hd), nf_tup(r1, q2, a, Bk.Term.Tup{q3, b, Bk.Term.Lab{un}}, h1))

def nf_do(+u: Bk.Term, +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, +un: List<&2, Word(8n)>,
  h: {By.nf(u) == Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, a, Bk.Term.Tup{q3, b, Bk.Term.Lab{un}}}} : Bk.Term}) -> NfDo<u, q1, q2, q3, j, a, un>:
  nf_do.s1(u, q1, q2, q3, j, a, b, un, nf_tup(u, q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, a, Bk.Term.Tup{q3, b, Bk.Term.Lab{un}}}, h))

# Requests
# --------

def ask_req_bytes(m: Maybe<&2, List<&2, Word(8n)>>, +rv: Cd.Val, +kv: Cd.Val, +ru: Bk.Term,
  +er: {By.nf(ru) == Sp.Term.of(rv) : Bk.Term},
  +em: {Sp.Val.bytes(W.Val.all(rv)) == m : Maybe<&2, List<&2, Word(8n)>>},
  hr: @+o: List<&2, Word(8n)> -> {Pg.Program.unbytes(B.Term.whole(By.nf(ru))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} -> {Pg.Program.unbytes(By.nf(ru)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Nu.Ask.if(True{}, Sp.Val.bytes(W.Val.all(rv)), W.Val.all(kv)) == Turn.whole(Nu.Ask.if(True{}, Sp.Val.bytes(rv), kv)) : Nu.Turn}:
  match m:
    case None{}:
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(W.Val.all(rv)), None{}, em) : {Nu.Ask.if(True{}, _, W.Val.all(kv)) == Turn.whole(Nu.Ask.if(True{}, Sp.Val.bytes(rv), kv)) : Nu.Turn}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(rv), None{}, bytes_none(rv, em)) : {Nu.Turn.none{} == Turn.whole(Nu.Ask.if(True{}, _, kv)) : Nu.Turn}
      {==}
    case Some{+o}:
      +eo_w = {(%Equal.trans(Bk.Term, Sp.Term.of(W.Val.all(rv)), B.Term.whole(Sp.Term.of(rv)), B.Term.whole(By.nf(ru)), B.of.all(rv), Equal.cong(Bk.Term, Bk.Term, B.Term.whole, Sp.Term.of(rv), By.nf(ru), Equal.sym(Bk.Term, By.nf(ru), Sp.Term.of(rv), er))) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; em) : {Pg.Program.unbytes(B.Term.whole(By.nf(ru))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}
      +eo_v = {(%er : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; hr(o, eo_w)) : {Sp.Val.bytes(rv) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(W.Val.all(rv)), Some{o}, em) : {Nu.Ask.if(True{}, _, W.Val.all(kv)) == Turn.whole(Nu.Ask.if(True{}, Sp.Val.bytes(rv), kv)) : Nu.Turn}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(rv), Some{o}, eo_v) : {Nu.Turn.ask{o, W.Val.all(kv)} == Turn.whole(Nu.Ask.if(True{}, _, kv)) : Nu.Turn}
      {==}

def ask_from_q1(-es: List<&2, Bk.Def>, -C: Bk.Term, +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan,
  +j: List<&2, Word(8n)>, +rv: Cd.Val, +kv: Cd.Val, +un: List<&2, Word(8n)>, +ru: Bk.Term, -cu: Bk.Term,
  ok: {Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())) == True{} : Bool},
  er: {By.nf(ru) == Sp.Term.of(rv) : Bk.Term},
  aq: Wq5.AskQ1<es, C, q1, q2, q3, ru, cu>) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) ==
   Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) : Nu.Turn}:
  match aq:
    case Wq5.AskQ1{e1, e2, e3, hr, _}:
      %Equal.sym(Bk.Quan, q1, Bk.Quan.Q1{}, e1) : {Nu.Val.ask(W.Val.all(Cd.Val.tup{_, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{_, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) : Nu.Turn}
      %Equal.sym(Bk.Quan, q2, Bk.Quan.Q1{}, e2) : {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{_, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{_, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) : Nu.Turn}
      %Equal.sym(Bk.Quan, q3, Bk.Quan.Q1{}, e3) : {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, Cd.Val.tup{_, kv, Cd.Val.lab{un}}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, Cd.Val.tup{_, kv, Cd.Val.lab{un}}}})) : Nu.Turn}
      %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())), True{}, ok) : {Nu.Ask.if(_, Sp.Val.bytes(W.Val.all(rv)), W.Val.all(kv)) == Turn.whole(Nu.Ask.if(_, Sp.Val.bytes(rv), kv)) : Nu.Turn}
      ask_req_bytes(Sp.Val.bytes(W.Val.all(rv)), rv, kv, ru, er, {==}, hr)

def ask_do.mn(+es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan,
  +j: List<&2, Word(8n)>, +rv: Cd.Val, +kv: Cd.Val, +un: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term,
  +ok: {Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())) == True{} : Bool},
  er: {By.nf(ru) == Sp.Term.of(rv) : Bk.Term},
  pu2: TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}}, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) ==
   Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) : Nu.Turn}:
  match mn:
    case Wa.Main.list{_, _, hn}:
      Empty.absurd({Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) : Nu.Turn},
        Wt.no_do_list(es, live, hn, i, q1, j, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}, K.and.l(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit()), ok), pu2))
    case Wa.Main.efq{_}:
      Empty.absurd({Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) : Nu.Turn},
        Wt.no_do_efq(es, i, q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}, pu2))
    case Wa.Main.session{_, +C, _, +ht, +hc, _, +ha}:
      +pu_c = {(%Equal.sym(Bk.Term, C, Ev.Term.inst(C, Pg.Program.bytes(i)), MS.closed_any(C, Con{Pg.Program.bytes(i), Nil{}}, 0n, hc)) : TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}}, _>; pu2) : TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}}, C>}
      ask_from_q1(es, C, q1, q2, q3, j, rv, kv, un, ru, cu, ok, er,
        Wq5.ask.q1(es, typed, live, C, ht, hc, ha, q1, q2, q3, j, ru, cu, un, pu_c, K.and.l(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit()), ok)))

def ask_do.nf(+es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan,
  +j: List<&2, Word(8n)>, +rv: Cd.Val, +kv: Cd.Val, +un: List<&2, Word(8n)>, -u2: Bk.Term,
  ok: {Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())) == True{} : Bool},
  pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>,
  nd: NfDo<u2, q1, q2, q3, j, Sp.Term.of(rv), un>) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) ==
   Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) : Nu.Turn}:
  match nd:
    case NfDo{+ru, +cu, eu, er}:
      ask_do.mn(es, typed, live, mn, i, q1, q2, q3, j, rv, kv, un, ru, cu, ok, er,
        (%eu : TD.TypedD<es, Nil{}, _, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>; pu2))

def ask_do.ok(b: Bool, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan,
  +j: List<&2, Word(8n)>, +rv: Cd.Val, +kv: Cd.Val, +un: List<&2, Word(8n)>, +u2: Bk.Term,
  eb: {Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())) == b : Bool},
  pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>,
  nt: {Sp.Term.of(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}}) == By.nf(u2) : Bk.Term}) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) ==
   Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, Cd.Val.lab{un}}}})) : Nu.Turn}:
  match b:
    case True{}:
      ask_do.nf(es, typed, live, mn, i, q1, q2, q3, j, rv, kv, un, u2, eb, pu2,
        nf_do(u2, q1, q2, q3, j, Sp.Term.of(rv), Sp.Term.of(kv), un,
          Equal.sym(Bk.Term, Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, Sp.Term.of(rv), Bk.Term.Tup{q3, Sp.Term.of(kv), Bk.Term.Lab{un}}}}, By.nf(u2), nt)))
    case False{}:
      match q1 q2 q3:
        case Bk.Quan.Q0{} _ _:
          {==}
        case _ Bk.Quan.Q0{} _:
          {==}
        case _ _ Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q1{} Bk.Quan.Q1{} Bk.Quan.Q1{}:
          %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())), False{}, eb) : {Nu.Ask.if(_, Sp.Val.bytes(W.Val.all(rv)), W.Val.all(kv)) == Turn.whole(Nu.Ask.if(_, Sp.Val.bytes(rv), kv)) : Nu.Turn}
          {==}
        case Bk.Quan.Q1{} Bk.Quan.Q1{} Bk.Quan.Q2{}:
          %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())), False{}, eb) : {Nu.Ask.if(_, Sp.Val.bytes(W.Val.all(rv)), W.Val.all(kv)) == Nu.Turn.none{} : Nu.Turn}
          {==}
        case Bk.Quan.Q1{} Bk.Quan.Q2{} Bk.Quan.Q1{}:
          %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())), False{}, eb) : {Nu.Ask.if(_, Sp.Val.bytes(W.Val.all(rv)), W.Val.all(kv)) == Nu.Turn.none{} : Nu.Turn}
          {==}
        case Bk.Quan.Q1{} Bk.Quan.Q2{} Bk.Quan.Q2{}:
          %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())), False{}, eb) : {Nu.Ask.if(_, Sp.Val.bytes(W.Val.all(rv)), W.Val.all(kv)) == Nu.Turn.none{} : Nu.Turn}
          {==}
        case Bk.Quan.Q2{} Bk.Quan.Q1{} Bk.Quan.Q1{}:
          %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())), False{}, eb) : {Nu.Ask.if(_, Sp.Val.bytes(W.Val.all(rv)), W.Val.all(kv)) == Nu.Turn.none{} : Nu.Turn}
          {==}
        case Bk.Quan.Q2{} Bk.Quan.Q1{} Bk.Quan.Q2{}:
          %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())), False{}, eb) : {Nu.Ask.if(_, Sp.Val.bytes(W.Val.all(rv)), W.Val.all(kv)) == Nu.Turn.none{} : Nu.Turn}
          {==}
        case Bk.Quan.Q2{} Bk.Quan.Q2{} Bk.Quan.Q1{}:
          %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())), False{}, eb) : {Nu.Ask.if(_, Sp.Val.bytes(W.Val.all(rv)), W.Val.all(kv)) == Nu.Turn.none{} : Nu.Turn}
          {==}
        case Bk.Quan.Q2{} Bk.Quan.Q2{} Bk.Quan.Q2{}:
          %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())), False{}, eb) : {Nu.Ask.if(_, Sp.Val.bytes(W.Val.all(rv)), W.Val.all(kv)) == Nu.Turn.none{} : Nu.Turn}
          {==}

def q1_none(q1: Bk.Quan, -a: Cd.Val, -b: Cd.Val,
  h1: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q1{}, a, b})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, a, b})) : Nu.Turn},
  h2: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q2{}, a, b})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q2{}, a, b})) : Nu.Turn}) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, a, b})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, a, b})) : Nu.Turn}:
  match q1:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h1
    case Bk.Quan.Q2{}:
      h2

def q2_none(q1: Bk.Quan, q2: Bk.Quan, -j: List<&2, Word(8n)>, -rv: Cd.Val, -c: Cd.Val,
  h11: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, c}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, c}})) : Nu.Turn},
  h12: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, c}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, c}})) : Nu.Turn},
  h21: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, c}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, c}})) : Nu.Turn},
  h22: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, c}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, c}})) : Nu.Turn}) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, c}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, c}})) : Nu.Turn}:
  match q1 q2:
    case Bk.Quan.Q0{} _:
      {==}
    case _ Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      h11
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      h12
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      h21
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      h22

def q3_none(q1: Bk.Quan, q2: Bk.Quan, q3: Bk.Quan, -j: List<&2, Word(8n)>, -rv: Cd.Val, -kv: Cd.Val, -d: Cd.Val,
  h111: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, Cd.Val.tup{Bk.Quan.Q1{}, kv, d}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, Cd.Val.tup{Bk.Quan.Q1{}, kv, d}}})) : Nu.Turn},
  h112: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, Cd.Val.tup{Bk.Quan.Q2{}, kv, d}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, Cd.Val.tup{Bk.Quan.Q2{}, kv, d}}})) : Nu.Turn},
  h121: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, Cd.Val.tup{Bk.Quan.Q1{}, kv, d}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, Cd.Val.tup{Bk.Quan.Q1{}, kv, d}}})) : Nu.Turn},
  h122: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, Cd.Val.tup{Bk.Quan.Q2{}, kv, d}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, Cd.Val.tup{Bk.Quan.Q2{}, kv, d}}})) : Nu.Turn},
  h211: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, Cd.Val.tup{Bk.Quan.Q1{}, kv, d}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, Cd.Val.tup{Bk.Quan.Q1{}, kv, d}}})) : Nu.Turn},
  h212: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, Cd.Val.tup{Bk.Quan.Q2{}, kv, d}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, rv, Cd.Val.tup{Bk.Quan.Q2{}, kv, d}}})) : Nu.Turn},
  h221: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, Cd.Val.tup{Bk.Quan.Q1{}, kv, d}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, Cd.Val.tup{Bk.Quan.Q1{}, kv, d}}})) : Nu.Turn},
  h222: {Nu.Val.ask(W.Val.all(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, Cd.Val.tup{Bk.Quan.Q2{}, kv, d}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q2{}, rv, Cd.Val.tup{Bk.Quan.Q2{}, kv, d}}})) : Nu.Turn}) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, d}}})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, d}}})) : Nu.Turn}:
  match q1 q2 q3:
    case Bk.Quan.Q0{} _ _:
      {==}
    case _ Bk.Quan.Q0{} _:
      {==}
    case _ _ Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{} Bk.Quan.Q1{}:
      h111
    case Bk.Quan.Q1{} Bk.Quan.Q1{} Bk.Quan.Q2{}:
      h112
    case Bk.Quan.Q1{} Bk.Quan.Q2{} Bk.Quan.Q1{}:
      h121
    case Bk.Quan.Q1{} Bk.Quan.Q2{} Bk.Quan.Q2{}:
      h122
    case Bk.Quan.Q2{} Bk.Quan.Q1{} Bk.Quan.Q1{}:
      h211
    case Bk.Quan.Q2{} Bk.Quan.Q1{} Bk.Quan.Q2{}:
      h212
    case Bk.Quan.Q2{} Bk.Quan.Q2{} Bk.Quan.Q1{}:
      h221
    case Bk.Quan.Q2{} Bk.Quan.Q2{} Bk.Quan.Q2{}:
      h222

def ask_same.c4(d: Cd.Val, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan,
  +j: List<&2, Word(8n)>, +rv: Cd.Val, +kv: Cd.Val, +u2: Bk.Term,
  pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>,
  nt: {Sp.Term.of(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, d}}}) == By.nf(u2) : Bk.Term}) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, d}}})) ==
   Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, Cd.Val.tup{q3, kv, d}}})) : Nu.Turn}:
  match d:
    case Cd.Val.lab{+un}:
      ask_do.ok(Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(un, Pg.Program.name.unit())), es, typed, live, mn, i, q1, q2, q3, j, rv, kv, un, u2, {==}, pu2, nt)
    case Cd.Val.tup{_, _, _}:
      q3_none(q1, q2, q3, j, rv, kv, d, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Cd.Val.rfl{}:
      q3_none(q1, q2, q3, j, rv, kv, d, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Cd.Val.opq{}:
      q3_none(q1, q2, q3, j, rv, kv, d, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Cd.Val.fun{_, _, _}:
      q3_none(q1, q2, q3, j, rv, kv, d, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Cd.Val.exp{_, _}:
      q3_none(q1, q2, q3, j, rv, kv, d, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Cd.Val.pap{_, _, _}:
      q3_none(q1, q2, q3, j, rv, kv, d, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Cd.Val.nil{}:
      q3_none(q1, q2, q3, j, rv, kv, d, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Cd.Val.con{_, _}:
      q3_none(q1, q2, q3, j, rv, kv, d, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def ask_same.c3(c: Cd.Val, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +q1: Bk.Quan, +q2: Bk.Quan, +j: List<&2, Word(8n)>, +rv: Cd.Val, +u2: Bk.Term,
  pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>,
  nt: {Sp.Term.of(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, c}}) == By.nf(u2) : Bk.Term}) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, c}})) ==
   Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, Cd.Val.tup{q2, rv, c}})) : Nu.Turn}:
  match c:
    case Cd.Val.tup{+q3, +kv, +d}:
      ask_same.c4(d, es, typed, live, mn, i, q1, q2, q3, j, rv, kv, u2, pu2, nt)
    case Cd.Val.lab{_}:
      q2_none(q1, q2, j, rv, c, {==}, {==}, {==}, {==})
    case Cd.Val.rfl{}:
      q2_none(q1, q2, j, rv, c, {==}, {==}, {==}, {==})
    case Cd.Val.opq{}:
      q2_none(q1, q2, j, rv, c, {==}, {==}, {==}, {==})
    case Cd.Val.fun{_, _, _}:
      q2_none(q1, q2, j, rv, c, {==}, {==}, {==}, {==})
    case Cd.Val.exp{_, _}:
      q2_none(q1, q2, j, rv, c, {==}, {==}, {==}, {==})
    case Cd.Val.pap{_, _, _}:
      q2_none(q1, q2, j, rv, c, {==}, {==}, {==}, {==})
    case Cd.Val.nil{}:
      q2_none(q1, q2, j, rv, c, {==}, {==}, {==}, {==})
    case Cd.Val.con{_, _}:
      q2_none(q1, q2, j, rv, c, {==}, {==}, {==}, {==})

def ask_same.c2(b: Cd.Val, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +q1: Bk.Quan, +j: List<&2, Word(8n)>, +u2: Bk.Term,
  pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>,
  nt: {Sp.Term.of(Cd.Val.tup{q1, Cd.Val.lab{j}, b}) == By.nf(u2) : Bk.Term}) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, Cd.Val.lab{j}, b})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, Cd.Val.lab{j}, b})) : Nu.Turn}:
  match b:
    case Cd.Val.tup{+q2, +rv, +c}:
      ask_same.c3(c, es, typed, live, mn, i, q1, q2, j, rv, u2, pu2, nt)
    case Cd.Val.lab{_}:
      q1_none(q1, Cd.Val.lab{j}, b, {==}, {==})
    case Cd.Val.rfl{}:
      q1_none(q1, Cd.Val.lab{j}, b, {==}, {==})
    case Cd.Val.opq{}:
      q1_none(q1, Cd.Val.lab{j}, b, {==}, {==})
    case Cd.Val.fun{_, _, _}:
      q1_none(q1, Cd.Val.lab{j}, b, {==}, {==})
    case Cd.Val.exp{_, _}:
      q1_none(q1, Cd.Val.lab{j}, b, {==}, {==})
    case Cd.Val.pap{_, _, _}:
      q1_none(q1, Cd.Val.lab{j}, b, {==}, {==})
    case Cd.Val.nil{}:
      q1_none(q1, Cd.Val.lab{j}, b, {==}, {==})
    case Cd.Val.con{_, _}:
      q1_none(q1, Cd.Val.lab{j}, b, {==}, {==})

def ask_same.c1(a: Cd.Val, +b: Cd.Val, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +q1: Bk.Quan, +u2: Bk.Term,
  pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>,
  nt: {Sp.Term.of(Cd.Val.tup{q1, a, b}) == By.nf(u2) : Bk.Term}) ->
  {Nu.Val.ask(W.Val.all(Cd.Val.tup{q1, a, b})) == Turn.whole(Nu.Val.ask(Cd.Val.tup{q1, a, b})) : Nu.Turn}:
  match a:
    case Cd.Val.lab{+j}:
      ask_same.c2(b, es, typed, live, mn, i, q1, j, u2, pu2, nt)
    case Cd.Val.tup{_, _, _}:
      q1_none(q1, a, b, {==}, {==})
    case Cd.Val.rfl{}:
      q1_none(q1, a, b, {==}, {==})
    case Cd.Val.opq{}:
      q1_none(q1, a, b, {==}, {==})
    case Cd.Val.fun{_, _, _}:
      q1_none(q1, a, b, {==}, {==})
    case Cd.Val.exp{_, _}:
      q1_none(q1, a, b, {==}, {==})
    case Cd.Val.pap{_, _, _}:
      q1_none(q1, a, b, {==}, {==})
    case Cd.Val.nil{}:
      q1_none(q1, a, b, {==}, {==})
    case Cd.Val.con{_, _}:
      q1_none(q1, a, b, {==}, {==})

def ask_same(v: Cd.Val, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +u2: Bk.Term,
  pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>,
  nt: {Sp.Term.of(v) == By.nf(u2) : Bk.Term}) ->
  {Nu.Val.ask(W.Val.all(v)) == Turn.whole(Nu.Val.ask(v)) : Nu.Turn}:
  match v:
    case Cd.Val.tup{+q1, +a, +b}:
      ask_same.c1(a, b, es, typed, live, mn, i, q1, u2, pu2, nt)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# Halts and assembly
# ------------------

def halt_same(+es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +st: B.Starts<es>,
  mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +u2: Bk.Term, +o: List<&2, Word(8n)>,
  pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>,
  h2: {Pg.Program.unbytes(B.Term.whole(By.nf(u2))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Pg.Program.unbytes(By.nf(u2)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  match mn:
    case Wa.Main.list{_, _, _}:
      Wq.bytes.q1(es, typed, live, st, u2, pu2, o, h2)
    case Wa.Main.session{_, +C, _, +ht, +hc, +hk, _}:
      Wx.session.halt(es, typed, live, C, ht, hc, hk, i, u2, pu2, o, h2)
    case Wa.Main.efq{_}:
      Empty.absurd({Pg.Program.unbytes(By.nf(u2)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, Wx.efq.none(es, typed, live, i, u2, pu2, o, h2))

def turn_same(mbw: Maybe<&2, List<&2, Word(8n)>>, +es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool},
  +st: B.Starts<es>, +mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +v: Cd.Val, +u2: Bk.Term,
  +ew: {Sp.Val.bytes(W.Val.all(v)) == mbw : Maybe<&2, List<&2, Word(8n)>>},
  pu2: TD.TypedD<es, Nil{}, u2, Ev.Term.inst(Wt.Main.cod(es, mn), Pg.Program.bytes(i))>,
  +nt: {Sp.Term.of(v) == By.nf(u2) : Bk.Term}) ->
  {Nu.Val.turn(W.Val.all(v)) == Turn.whole(Nu.Val.turn(v)) : Nu.Turn}:
  match mbw:
    case Some{+o}:
      +h2 = {(%Equal.trans(Bk.Term, Sp.Term.of(W.Val.all(v)), B.Term.whole(Sp.Term.of(v)), B.Term.whole(By.nf(u2)), B.of.all(v), Equal.cong(Bk.Term, Bk.Term, B.Term.whole, Sp.Term.of(v), By.nf(u2), nt)) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; ew) : {Pg.Program.unbytes(B.Term.whole(By.nf(u2))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}
      +ebv = {(%Equal.sym(Bk.Term, Sp.Term.of(v), By.nf(u2), nt) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; halt_same(es, typed, live, st, mn, i, u2, o, pu2, h2)) : {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(W.Val.all(v)), Some{o}, ew) : {Nu.Val.turn.of(_, W.Val.all(v)) == Turn.whole(Nu.Val.turn(v)) : Nu.Turn}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(v), Some{o}, ebv) : {Nu.Turn.halt{o} == Turn.whole(Nu.Val.turn.of(_, v)) : Nu.Turn}
      {==}
    case None{}:
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(W.Val.all(v)), None{}, ew) : {Nu.Val.turn.of(_, W.Val.all(v)) == Turn.whole(Nu.Val.turn(v)) : Nu.Turn}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Val.bytes(v), None{}, bytes_none(v, ew)) : {Nu.Val.ask(W.Val.all(v)) == Turn.whole(Nu.Val.turn.of(_, v)) : Nu.Turn}
      ask_same(v, es, typed, live, mn, i, u2, pu2, nt)

def ask.typed(+es: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +st: B.Starts<es>,
  +mn: Wa.Main<es>, +i: List<&2, Word(8n)>, +v: Cd.Val, tt: Wt.TurnTyped<es, Wt.Main.cod(es, mn), i, v>) ->
  {Nu.Val.turn(W.Val.all(v)) == Turn.whole(Nu.Val.turn(v)) : Nu.Turn}:
  match tt:
    case Wt.TurnTyped{+u2, pu2, nt}:
      turn_same(Sp.Val.bytes(W.Val.all(v)), es, typed, live, st, mn, i, v, u2, {==}, pu2, nt)

def ask.of(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds),
  +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val, h: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == Cd.Step.done{v} : Cd.Step},
  fo: Wa.Found<ds>) -> {Nu.Val.turn(W.Val.all(v)) == Turn.whole(Nu.Val.turn(v)) : Nu.Turn}:
  match fo:
    case Wa.Found{+es, +typed, +live, +st, +mn, +has, _, +N, +a, +hmN}:
      ask.typed(es, typed, live, st, mn, i, v, Wt.turn.ran(ds, es, typed, live, st, has, N, a, hmN, mn, js, k, w, i, n, v, h))

# O3b, piece 5: where our solver finds ds and its halts and requests hold pairs of Q1, a turn of the session (after the
# turns js, Nu.Waits) that ends at v reads at the whole of v as the whole of how it reads at v
def ask.found(+m: Nat, +ds: List<&2, Bk.Def>, fd: {Bd.Known.found(Bd.Known.of(m, ds)) == True{} : Bool}, hw: {F.Book.is_whole(ds) == True{} : Bool},
  +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val, h: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == Cd.Step.done{v} : Cd.Step}) ->
  {Nu.Val.turn(W.Val.all(v)) == Turn.whole(Nu.Val.turn(v)) : Nu.Turn}:
  ask.of(ds, js, k, w, i, n, v, h, Wa.found.of(m, ds, fd, hw))
