# Theory: the terms that the readers of bytes take
# =================================================
#
# Program.unword, Program.unbytes and Session.unstep.as_do take only pairs of Q1 and labels, in three shapes (End, Cell,
# Bit). This is where a proof about them takes a term apart: by its shape (is_bare, is_bits, is_do, bytes); a map
# of terms that keeps pairs and labels keeps the shapes.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Ss
import ../../Shared/proofs/kit.bend as K
import ../../Book/proofs/view_term.bend as Vt
import ../../Shared/proofs/nums.bend as Nu

def Bs() -> Data:
  List<&2, Word(8n)>

# P at each term
def by(t: Bk.Term, -P: Bk.Term -> Type, var_: @+i: Nat -> P(Bk.Term.Var{i}), ref_: @+k: Bs() -> P(Bk.Term.Ref{k}), ann_: @+x: Bk.Term -> @+T: Bk.Term -> P(Bk.Term.Ann{x, T}), let_: @+q: Bk.Quan -> @+v: Bk.Term -> @+f: Bk.Term -> P(Bk.Term.Let{q, v, f}), typ_: @+q: Bk.Term -> P(Bk.Term.Typ{q}), min_: @+a: Bk.Term -> @+b: Bk.Term -> P(Bk.Term.Min{a, b}), all_: @+q: Bk.Quan -> @+A: Bk.Term -> @+B: Bk.Term -> P(Bk.Term.All{q, A, B}), lam_: @+q: Bk.Quan -> @+f: Bk.Term -> P(Bk.Term.Lam{q, f}), app_: @+q: Bk.Quan -> @+f: Bk.Term -> @+x: Bk.Term -> P(Bk.Term.App{q, f, x}), sig_: @+q: Bk.Quan -> @+A: Bk.Term -> @+B: Bk.Term -> P(Bk.Term.Sig{q, A, B}), tup_: @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> P(Bk.Term.Tup{q, a, b}), prj_: @+h: Bk.Term -> P(Bk.Term.Prj{h}), enu_: @+ks: List<&2, List<&2, Word(8n)>> -> P(Bk.Term.Enu{ks}), lab_: @+k: Bs() -> P(Bk.Term.Lab{k}), mat_: @+k: Bs() -> @+h: Bk.Term -> @+m: Bk.Term -> P(Bk.Term.Mat{k, h, m}), efq_: P(Bk.Term.Efq{}), eql_: @+a: Bk.Term -> @+b: Bk.Term -> @+T: Bk.Term -> P(Bk.Term.Eql{a, b, T}), rfl_: P(Bk.Term.Rfl{}), rwt_: @+e: Bk.Term -> @+M: Bk.Term -> @+f: Bk.Term -> P(Bk.Term.Rwt{e, M, f})) -> P(t):
  match t:
    case Bk.Term.Var{+i}: var_(i)
    case Bk.Term.Ref{+k}: ref_(k)
    case Bk.Term.Ann{+x, +T}: ann_(x, T)
    case Bk.Term.Let{+q, +v, +f}: let_(q, v, f)
    case Bk.Term.Typ{+q}: typ_(q)
    case Bk.Term.Min{+a, +b}: min_(a, b)
    case Bk.Term.All{+q, +A, +B}: all_(q, A, B)
    case Bk.Term.Lam{+q, +f}: lam_(q, f)
    case Bk.Term.App{+q, +f, +x}: app_(q, f, x)
    case Bk.Term.Sig{+q, +A, +B}: sig_(q, A, B)
    case Bk.Term.Tup{+q, +a, +b}: tup_(q, a, b)
    case Bk.Term.Prj{+h}: prj_(h)
    case Bk.Term.Enu{+ks}: enu_(ks)
    case Bk.Term.Lab{+k}: lab_(k)
    case Bk.Term.Mat{+k, +h, +m}: mat_(k, h, m)
    case Bk.Term.Efq{}: efq_
    case Bk.Term.Eql{+a, +b, +T}: eql_(a, b, T)
    case Bk.Term.Rfl{}: rfl_
    case Bk.Term.Rwt{+e, +M, +f}: rwt_(e, M, f)

# by, at a quantity
def quan.by(q: Bk.Quan, -P: Bk.Quan -> Type, q0: P(Bk.Quan.Q0{}), q1: P(Bk.Quan.Q1{}), q2: P(Bk.Quan.Q2{})) -> P(q):
  match q:
    case Bk.Quan.Q0{}: q0
    case Bk.Quan.Q1{}: q1
    case Bk.Quan.Q2{}: q2

# Shapes
# ------

type Two is Data:
  Two{a: Bk.Term, b: Bk.Term}

type Tag is Data:
  Tag{k: Bs(), b: Bk.Term}

type Last is Data:
  Last{w: Bk.Term, u: Bs()}

type End is Data:
  End{k: Bs(), u: Bs()}

type Cell is Data:
  Cell{k: Bs(), w: Bk.Term, r: Bk.Term, u: Bs()}

type Bit is Data:
  Bit{k: Bs(), b: Bs(), u1: Bs(), w: Bk.Term, u2: Bs()}

def lab(t: Bk.Term) -> Maybe<&2, Bs()>:
  match t:
    case Bk.Term.Lab{k}: Some{k}
    case _: None{}

def pair(t: Bk.Term) -> Maybe<&2, Two>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, a, b}: Some{Two{a, b}}
    case _: None{}

def tag.if(k: Maybe<&2, Bs()>, b: Bk.Term) -> Maybe<&2, Tag>:
  match k:
    case Some{x}: Some{Tag{x, b}}
    case None{}: None{}

def tag.of(p: Maybe<&2, Two>) -> Maybe<&2, Tag>:
  match p:
    case Some{Two{a, b}}: tag.if(lab(a), b)
    case None{}: None{}

def last.if(w: Bk.Term, u: Maybe<&2, Bs()>) -> Maybe<&2, Last>:
  match u:
    case Some{x}: Some{Last{w, x}}
    case None{}: None{}

def last.of(p: Maybe<&2, Two>) -> Maybe<&2, Last>:
  match p:
    case Some{Two{w, d}}: last.if(w, lab(d))
    case None{}: None{}

def end.if(k: Bs(), u: Maybe<&2, Bs()>) -> Maybe<&2, End>:
  match u:
    case Some{x}: Some{End{k, x}}
    case None{}: None{}

def end.of(g: Maybe<&2, Tag>) -> Maybe<&2, End>:
  match g:
    case Some{Tag{k, b}}: end.if(k, lab(b))
    case None{}: None{}

# two labels
def end(t: Bk.Term) -> Maybe<&2, End>:
  end.of(tag.of(pair(t)))

def cell.if(k: Bs(), w: Bk.Term, l: Maybe<&2, Last>) -> Maybe<&2, Cell>:
  match l:
    case Some{Last{r, u}}: Some{Cell{k, w, r, u}}
    case None{}: None{}

def cell.two(k: Bs(), p: Maybe<&2, Two>) -> Maybe<&2, Cell>:
  match p:
    case Some{Two{w, c}}: cell.if(k, w, last.of(pair(c)))
    case None{}: None{}

def cell.of(g: Maybe<&2, Tag>) -> Maybe<&2, Cell>:
  match g:
    case Some{Tag{k, b}}: cell.two(k, pair(b))
    case None{}: None{}

# a label, two terms and a label
def cell(t: Bk.Term) -> Maybe<&2, Cell>:
  cell.of(tag.of(pair(t)))

def bit.if(k: Bs(), e: Maybe<&2, End>, l: Maybe<&2, Last>) -> Maybe<&2, Bit>:
  match e l:
    case Some{End{b, u1}} Some{Last{w, u2}}: Some{Bit{k, b, u1, w, u2}}
    case _ _: None{}

def bit.two(k: Bs(), p: Maybe<&2, Two>) -> Maybe<&2, Bit>:
  match p:
    case Some{Two{x, y}}: bit.if(k, end(x), last.of(pair(y)))
    case None{}: None{}

def bit.of(g: Maybe<&2, Tag>) -> Maybe<&2, Bit>:
  match g:
    case Some{Tag{k, b}}: bit.two(k, pair(b))
    case None{}: None{}

# a label, a Bool, a term and a label
def bit(t: Bk.Term) -> Maybe<&2, Bit>:
  bit.of(tag.of(pair(t)))

# Terms by shape
# --------------
#
# A term has the shape that its reader takes, or the reader gives nothing.

def on_tup(-A: Data, -B: Data, t: Bk.Term, -C: Bk.Term -> Bk.Term, -f1: Bk.Term -> Maybe<&2, A>, -f2: Bk.Term -> Maybe<&2, B>, -P: Bk.Term -> Type, no: @+z: Bk.Term -> {f1(C(z)) == None{} : Maybe<&2, A>} -> {f2(C(z)) == None{} : Maybe<&2, B>} -> P(C(z)), e: {Vt.term.sees(K.P2(Maybe<&2, A>, Maybe<&2, B>), Vt.term.mask_f(10n, K.P2(Maybe<&2, A>, Maybe<&2, B>), z => (f1(C(z)), f2(C(z))), _ => (None{}, None{}))) == Vt.term.sees(K.P2(Maybe<&2, A>, Maybe<&2, B>), Vt.term.def_f(K.P2(Maybe<&2, A>, Maybe<&2, B>), _ => (None{}, None{}))) : Bk.Term -> K.P2(Maybe<&2, A>, Maybe<&2, B>) -> Type}, e0: @+a: Bk.Term -> @+b: Bk.Term -> {(f1(C(Bk.Term.Tup{Bk.Quan.Q0{}, a, b})), f2(C(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}))) == (None{}, None{}) : K.P2(Maybe<&2, A>, Maybe<&2, B>)}, e2: @+a: Bk.Term -> @+b: Bk.Term -> {(f1(C(Bk.Term.Tup{Bk.Quan.Q2{}, a, b})), f2(C(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}))) == (None{}, None{}) : K.P2(Maybe<&2, A>, Maybe<&2, B>)}, hit: @+a: Bk.Term -> @+b: Bk.Term -> P(C(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}))) -> P(C(t)):
  Vt.term.at.f(10n, K.P2(Maybe<&2, A>, Maybe<&2, B>), t,
    z => (f1(C(z)), f2(C(z))),
    _ => (None{}, None{}),
    z => r => ((@+z0: Bk.Term -> {f1(C(z0)) == None{} : Maybe<&2, A>} -> {f2(C(z0)) == None{} : Maybe<&2, B>} -> P(C(z0))) -> {(f1(C(z)), f2(C(z))) == r : K.P2(Maybe<&2, A>, Maybe<&2, B>)} -> P(C(z))),
    +z => no0 => +eq => no0(z, Equal.cong(K.P2(Maybe<&2, A>, Maybe<&2, B>), Maybe<&2, A>, p => K.p2.fst(Maybe<&2, A>, Maybe<&2, B>, p), (f1(C(z)), f2(C(z))), (None{}, None{}), eq), Equal.cong(K.P2(Maybe<&2, A>, Maybe<&2, B>), Maybe<&2, B>, p => K.p2.snd(Maybe<&2, A>, Maybe<&2, B>, p), (f1(C(z)), f2(C(z))), (None{}, None{}), eq)),
    e,
    +q => +a => +b => no0 => _ => quan.by(q, u => ((@+z0: Bk.Term -> {f1(C(z0)) == None{} : Maybe<&2, A>} -> {f2(C(z0)) == None{} : Maybe<&2, B>} -> P(C(z0))) -> P(C(Bk.Term.Tup{u, a, b}))),
      no1 => (+eq0 = e0(a, b); no1(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, Equal.cong(K.P2(Maybe<&2, A>, Maybe<&2, B>), Maybe<&2, A>, p => K.p2.fst(Maybe<&2, A>, Maybe<&2, B>, p), (f1(C(Bk.Term.Tup{Bk.Quan.Q0{}, a, b})), f2(C(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}))), (None{}, None{}), eq0), Equal.cong(K.P2(Maybe<&2, A>, Maybe<&2, B>), Maybe<&2, B>, p => K.p2.snd(Maybe<&2, A>, Maybe<&2, B>, p), (f1(C(Bk.Term.Tup{Bk.Quan.Q0{}, a, b})), f2(C(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}))), (None{}, None{}), eq0))),
      _ => hit(a, b),
      no1 => (+eq2 = e2(a, b); no1(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, Equal.cong(K.P2(Maybe<&2, A>, Maybe<&2, B>), Maybe<&2, A>, p => K.p2.fst(Maybe<&2, A>, Maybe<&2, B>, p), (f1(C(Bk.Term.Tup{Bk.Quan.Q2{}, a, b})), f2(C(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}))), (None{}, None{}), eq2), Equal.cong(K.P2(Maybe<&2, A>, Maybe<&2, B>), Maybe<&2, B>, p => K.p2.snd(Maybe<&2, A>, Maybe<&2, B>, p), (f1(C(Bk.Term.Tup{Bk.Quan.Q2{}, a, b})), f2(C(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}))), (None{}, None{}), eq2))))(no0))(no, {==})

def on_lab(-A: Data, -B: Data, t: Bk.Term, -C: Bk.Term -> Bk.Term, -f1: Bk.Term -> Maybe<&2, A>, -f2: Bk.Term -> Maybe<&2, B>, -P: Bk.Term -> Type, no: @+z: Bk.Term -> {f1(C(z)) == None{} : Maybe<&2, A>} -> {f2(C(z)) == None{} : Maybe<&2, B>} -> P(C(z)), e: {Vt.term.sees(K.P2(Maybe<&2, A>, Maybe<&2, B>), Vt.term.mask_f(13n, K.P2(Maybe<&2, A>, Maybe<&2, B>), z => (f1(C(z)), f2(C(z))), _ => (None{}, None{}))) == Vt.term.sees(K.P2(Maybe<&2, A>, Maybe<&2, B>), Vt.term.def_f(K.P2(Maybe<&2, A>, Maybe<&2, B>), _ => (None{}, None{}))) : Bk.Term -> K.P2(Maybe<&2, A>, Maybe<&2, B>) -> Type}, hit: @+k: Bs() -> P(C(Bk.Term.Lab{k}))) -> P(C(t)):
  Vt.term.at.f(13n, K.P2(Maybe<&2, A>, Maybe<&2, B>), t,
    z => (f1(C(z)), f2(C(z))),
    _ => (None{}, None{}),
    z => r => ({(f1(C(z)), f2(C(z))) == r : K.P2(Maybe<&2, A>, Maybe<&2, B>)} -> P(C(z))),
    +z => +eq => no(z, Equal.cong(K.P2(Maybe<&2, A>, Maybe<&2, B>), Maybe<&2, A>, p => K.p2.fst(Maybe<&2, A>, Maybe<&2, B>, p), (f1(C(z)), f2(C(z))), (None{}, None{}), eq), Equal.cong(K.P2(Maybe<&2, A>, Maybe<&2, B>), Maybe<&2, B>, p => K.p2.snd(Maybe<&2, A>, Maybe<&2, B>, p), (f1(C(z)), f2(C(z))), (None{}, None{}), eq)),
    e,
    +k => _ => hit(k))({==})

type Bare<-t: Bk.Term> is Data:
  Bare{k: Bs(), u: Bs(), e: {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}} == t : Bk.Term}}
  BareNo{hs: {end(t) == None{} : Maybe<&2, End>}, h: {Pg.Program.unword(0n, t) == None{} : Maybe<&2, Word(0n)>}}

def is_bare(t: Bk.Term) -> Bare<t>:
  on_tup(End, Word(0n), t, z => z, end, z => Pg.Program.unword(0n, z), z => Bare<z>, +z => hs => h => BareNo{hs, h}, {==}, _ => _ => {==}, _ => _ => {==},
    +a => +b => on_lab(End, Word(0n), a, z => Bk.Term.Tup{Bk.Quan.Q1{}, z, b}, end, z => Pg.Program.unword(0n, z), z => Bare<z>, +z => hs => h => BareNo{hs, h}, {==},
      +k => on_lab(End, Word(0n), b, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, z}, end, z => Pg.Program.unword(0n, z), z => Bare<z>, +z => hs => h => BareNo{hs, h}, {==},
        +u => Bare{k, u, {==}})))

type Bits<-p: Nat, -t: Bk.Term> is Data:
  Bits{k: Bs(), b: Bs(), u1: Bs(), w: Bk.Term, u2: Bs(), e: {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}} == t : Bk.Term}}
  BitsNo{hs: {bit(t) == None{} : Maybe<&2, Bit>}, h: {Pg.Program.unword(1n+p, t) == None{} : Maybe<&2, Word(1n+p)>}}

def is_bits(-p: Nat, t: Bk.Term) -> Bits<p, t>:
  on_tup(Bit, Word(1n+p), t, z => z, bit, z => Pg.Program.unword(1n+p, z), z => Bits<p, z>, +z => hs => h => BitsNo{hs, h}, {==}, _ => _ => {==}, _ => _ => {==},
    +a => +c => on_lab(Bit, Word(1n+p), a, z => Bk.Term.Tup{Bk.Quan.Q1{}, z, c}, bit, z => Pg.Program.unword(1n+p, z), z => Bits<p, z>, +z => hs => h => BitsNo{hs, h}, {==},
      +k => on_tup(Bit, Word(1n+p), c, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, z}, bit, z => Pg.Program.unword(1n+p, z), z => Bits<p, z>, +z => hs => h => BitsNo{hs, h}, {==}, _ => _ => {==}, _ => _ => {==},
        +x => +y => on_tup(Bit, Word(1n+p), x, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, z, y}}, bit, z => Pg.Program.unword(1n+p, z), z => Bits<p, z>, +z => hs => h => BitsNo{hs, h}, {==}, _ => _ => {==}, _ => _ => {==},
          +e => +g => on_lab(Bit, Word(1n+p), e, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, z, g}, y}}, bit, z => Pg.Program.unword(1n+p, z), z => Bits<p, z>, +z => hs => h => BitsNo{hs, h}, {==},
            +b => on_lab(Bit, Word(1n+p), g, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, z}, y}}, bit, z => Pg.Program.unword(1n+p, z), z => Bits<p, z>, +z => hs => h => BitsNo{hs, h}, {==},
              +u1 => on_tup(Bit, Word(1n+p), y, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, z}}, bit, z => Pg.Program.unword(1n+p, z), z => Bits<p, z>, +z => hs => h => BitsNo{hs, h}, {==}, _ => _ => {==}, _ => _ => {==},
                +w => +d => on_lab(Bit, Word(1n+p), d, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{b}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, z}}}, bit, z => Pg.Program.unword(1n+p, z), z => Bits<p, z>, +z => hs => h => BitsNo{hs, h}, {==},
                  +u2 => Bits{k, b, u1, w, u2, {==}}))))))))

type Do<-t: Bk.Term> is Data:
  Do{k: Bs(), w: Bk.Term, r: Bk.Term, u: Bs(), e: {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Lab{u}}}} == t : Bk.Term}}
  DoNo{hs: {cell(t) == None{} : Maybe<&2, Cell>}, h: {Ss.Session.unstep.as_do(t) == None{} : Maybe<&2, Ss.Session.DoPayload>}}

def is_do(t: Bk.Term) -> Do<t>:
  on_tup(Cell, Ss.Session.DoPayload, t, z => z, cell, Ss.Session.unstep.as_do, z => Do<z>, +z => hs => h => DoNo{hs, h}, {==}, _ => _ => {==}, _ => _ => {==},
    +a => +b => on_lab(Cell, Ss.Session.DoPayload, a, z => Bk.Term.Tup{Bk.Quan.Q1{}, z, b}, cell, Ss.Session.unstep.as_do, z => Do<z>, +z => hs => h => DoNo{hs, h}, {==},
      +k => on_tup(Cell, Ss.Session.DoPayload, b, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, z}, cell, Ss.Session.unstep.as_do, z => Do<z>, +z => hs => h => DoNo{hs, h}, {==}, _ => _ => {==}, _ => _ => {==},
        +w => +c => on_tup(Cell, Ss.Session.DoPayload, c, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, z}}, cell, Ss.Session.unstep.as_do, z => Do<z>, +z => hs => h => DoNo{hs, h}, {==}, _ => _ => {==}, _ => _ => {==},
          +r => +d => on_lab(Cell, Ss.Session.DoPayload, d, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, r, z}}}, cell, Ss.Session.unstep.as_do, z => Do<z>, +z => hs => h => DoNo{hs, h}, {==},
            +u => Do{k, w, r, u, {==}})))))

# as bytes nest, their shape is one to do induction on
type Bytes<-t: Bk.Term> is Data:
  Nought{k: Bs(), u: Bs(), e: {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}} == t : Bk.Term}}
  More{k: Bs(), w: Bk.Term, r: Bk.Term, u: Bs(), e: {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Lab{u}}}} == t : Bk.Term}, s: Bytes<r>}
  No{he: {end(t) == None{} : Maybe<&2, End>}, hc: {cell(t) == None{} : Maybe<&2, Cell>}, h: {Pg.Program.unbytes(t) == None{} : Maybe<&2, List<&2, Word(8n)>>}}

# the bytes of the first of a pair; of the first of its second
def First(t: Bk.Term) -> Data:
  match t:
    case Bk.Term.Tup{_, a, _}: Bytes<a>
    case _: Unit

def Third(t: Bk.Term) -> Data:
  match t:
    case Bk.Term.Tup{_, _, b}: First(b)
    case _: Unit

type NoR is Data:
  NoR{e: Maybe<&2, End>, c: Maybe<&2, Cell>, u: Maybe<&2, List<&2, Word(8n)>>}

def no_of(+t: Bk.Term) -> NoR:
  NoR{end(t), cell(t), Pg.Program.unbytes(t)}

def NoR.e(r: NoR) -> Maybe<&2, End>:
  match r:
    case NoR{x, _, _}: x

def NoR.c(r: NoR) -> Maybe<&2, Cell>:
  match r:
    case NoR{_, x, _}: x

def NoR.u(r: NoR) -> Maybe<&2, List<&2, Word(8n)>>:
  match r:
    case NoR{_, _, x}: x

def bytes_no(-t: Bk.Term, +e: {no_of(t) == NoR{None{}, None{}, None{}} : NoR}) -> Bytes<t>:
  No{Equal.cong(NoR, Maybe<&2, End>, NoR.e, no_of(t), NoR{None{}, None{}, None{}}, e),
    Equal.cong(NoR, Maybe<&2, Cell>, NoR.c, no_of(t), NoR{None{}, None{}, None{}}, e),
    Equal.cong(NoR, Maybe<&2, List<&2, Word(8n)>>, NoR.u, no_of(t), NoR{None{}, None{}, None{}}, e)}

def tail(+k: Bs(), b: Bk.Term) -> (Third(b) -> Bytes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b}>):
  Vt.term.at.f2(10n, 13n, NoR, b,
    z => no_of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, z}),
    _ => NoR{None{}, None{}, None{}},
    z => r => ({no_of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, z}) == r : NoR} -> Third(z) -> Bytes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, z}>),
    +z => e => _ => bytes_no(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, z}, e),
    {==},
    +q => +w => +c => _ => quan.by(q, u => (Third(Bk.Term.Tup{u, w, c}) -> Bytes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{u, w, c}}>), _ => No{{==}, {==}, {==}},
      Vt.term.at.f(10n, NoR, c,
        z => no_of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, z}}),
        _ => NoR{None{}, None{}, None{}},
        z => r => ({no_of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, z}}) == r : NoR} -> First(z) -> Bytes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, z}}>),
        +z => e => _ => bytes_no(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, z}}, e),
        {==},
        +q => +r => +d => _ => quan.by(q, u => (First(Bk.Term.Tup{u, r, d}) -> Bytes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{u, r, d}}}>), _ => No{{==}, {==}, {==}},
          Vt.term.at.f(13n, NoR, d,
            z => no_of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, r, z}}}),
            _ => NoR{None{}, None{}, None{}},
            z => r0 => ({no_of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, r, z}}}) == r0 : NoR} -> Bytes<r> -> Bytes<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, r, z}}}>),
            +z => e => _ => bytes_no(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, r, z}}}, e),
            {==},
            +u => _ => s => More{k, w, r, u, {==}, s})({==}),
          _ => No{{==}, {==}, {==}}))({==}),
      _ => No{{==}, {==}, {==}}),
    +u => _ => _ => Nought{k, u, {==}})({==})

def first(a: Bk.Term, +b: Bk.Term) -> (Third(b) -> Bytes<Bk.Term.Tup{Bk.Quan.Q1{}, a, b}>):
  Vt.term.at.f(13n, NoR, a,
    z => no_of(Bk.Term.Tup{Bk.Quan.Q1{}, z, b}),
    _ => NoR{None{}, None{}, None{}},
    z => r => ({no_of(Bk.Term.Tup{Bk.Quan.Q1{}, z, b}) == r : NoR} -> Third(b) -> Bytes<Bk.Term.Tup{Bk.Quan.Q1{}, z, b}>),
    +z => e => _ => bytes_no(Bk.Term.Tup{Bk.Quan.Q1{}, z, b}, e),
    {==},
    +k => _ => tail(k, b))({==})

def whole(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, s: Third(b)) -> Bytes<Bk.Term.Tup{q, a, b}>:
  match q:
    case Bk.Quan.Q0{}: No{{==}, {==}, {==}}
    case Bk.Quan.Q1{}: first(a, b)(s)
    case Bk.Quan.Q2{}: No{{==}, {==}, {==}}

def Below(+t: Bk.Term) -> Data:
  K.P2(Bytes<t>, K.P2(First(t), Third(t)))

def join(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, x: Below(a), y: Below(b)) -> Below(Bk.Term.Tup{q, a, b}):
  (x0, _) = x
  (_, y1) = y
  (y2, y3) = y1
  (whole(q, a, b, y3), (x0, y2))

type AllR is Type:
  AllR{n: NoR, f: Data, th: Data}

def AllG(z: Bk.Term, r: AllR) -> Type:
  match r:
    case AllR{n, F, T}: {no_of(z) == n : NoR} -> K.P2(Bytes<z>, K.P2(F, T))

def all(t: Bk.Term) -> Below(t):
  Vt.term.tup_ind(~AllR, ~z => AllR{no_of(z), First(z), Third(z)}, ~_ => AllR{NoR{None{}, None{}, None{}}, Unit, Unit}, ~AllG, ~+z => e => (bytes_no(z, e), (Unit{}, Unit{})), ~+q => +a => +b => iha => ihb => _ => join(q, a, b, iha({==}), ihb({==})), {==}, t)({==})

def bytes(t: Bk.Term) -> Bytes<t>:
  K.p2.fst(Bytes<t>, K.P2(First(t), Third(t)), all(t))

# Maps
# ----
#
# f keeps labels (l) and pairs of Q1 (p). A proof takes l and p as often as it uses them.

def Two.map(f: Bk.Term -> Bk.Term, g: Bk.Term -> Bk.Term, m: Maybe<&2, Two>) -> Maybe<&2, Two>:
  match m:
    case Some{Two{a, b}}: Some{Two{f(a), g(b)}}
    case None{}: None{}

def Tag.map(f: Bk.Term -> Bk.Term, m: Maybe<&2, Tag>) -> Maybe<&2, Tag>:
  match m:
    case Some{Tag{k, b}}: Some{Tag{k, f(b)}}
    case None{}: None{}

def Last.map(f: Bk.Term -> Bk.Term, m: Maybe<&2, Last>) -> Maybe<&2, Last>:
  match m:
    case Some{Last{w, u}}: Some{Last{f(w), u}}
    case None{}: None{}

def Cell.map(f: Bk.Term -> Bk.Term, g: Bk.Term -> Bk.Term, m: Maybe<&2, Cell>) -> Maybe<&2, Cell>:
  match m:
    case Some{Cell{k, w, r, u}}: Some{Cell{k, f(w), g(r), u}}
    case None{}: None{}

def Bit.map(f: Bk.Term -> Bk.Term, m: Maybe<&2, Bit>) -> Maybe<&2, Bit>:
  match m:
    case Some{Bit{k, b, u1, w, u2}}: Some{Bit{k, b, u1, f(w), u2}}
    case None{}: None{}

def tag.keep.if(-f: Bk.Term -> Bk.Term, k: Maybe<&2, Bs()>, +b: Bk.Term) -> {Tag.map(f, tag.if(k, b)) == tag.if(k, f(b)) : Maybe<&2, Tag>}:
  match k:
    case Some{_}: {==}
    case None{}: {==}

def tag.keep.of(-f: Bk.Term -> Bk.Term, m: Maybe<&2, Two>, l: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}) -> {Tag.map(f, tag.of(m)) == tag.of(Two.map(f, f, m)) : Maybe<&2, Tag>}:
  match m:
    case Some{Two{+a, +b}}: (%l(a) : {Tag.map(f, tag.if(lab(a), b)) == tag.if(_, f(b)) : Maybe<&2, Tag>}; tag.keep.if(f, lab(a), b))
    case None{}: {==}

def tag.keep(-f: Bk.Term -> Bk.Term, +t: Bk.Term, l: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}) -> {Tag.map(f, tag.of(pair(t))) == tag.of(pair(f(t))) : Maybe<&2, Tag>}:
  %p(t) : {Tag.map(f, tag.of(pair(t))) == tag.of(_) : Maybe<&2, Tag>}
  tag.keep.of(f, pair(t), l)

def last.keep.if(-f: Bk.Term -> Bk.Term, +w: Bk.Term, u: Maybe<&2, Bs()>) -> {Last.map(f, last.if(w, u)) == last.if(f(w), u) : Maybe<&2, Last>}:
  match u:
    case Some{_}: {==}
    case None{}: {==}

def last.keep.of(-f: Bk.Term -> Bk.Term, m: Maybe<&2, Two>, l: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}) -> {Last.map(f, last.of(m)) == last.of(Two.map(f, f, m)) : Maybe<&2, Last>}:
  match m:
    case Some{Two{+w, +d}}: (%l(d) : {Last.map(f, last.if(w, lab(d))) == last.if(f(w), _) : Maybe<&2, Last>}; last.keep.if(f, w, lab(d)))
    case None{}: {==}

def last.keep(-f: Bk.Term -> Bk.Term, +t: Bk.Term, l: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}) -> {Last.map(f, last.of(pair(t))) == last.of(pair(f(t))) : Maybe<&2, Last>}:
  %p(t) : {Last.map(f, last.of(pair(t))) == last.of(_) : Maybe<&2, Last>}
  last.keep.of(f, pair(t), l)

def end.keep.of(-f: Bk.Term -> Bk.Term, m: Maybe<&2, Tag>, l: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}) -> {end.of(m) == end.of(Tag.map(f, m)) : Maybe<&2, End>}:
  match m:
    case Some{Tag{+k, +b}}: (%l(b) : {end.if(k, lab(b)) == end.if(k, _) : Maybe<&2, End>}; {==})
    case None{}: {==}

def end.keep(-f: Bk.Term -> Bk.Term, +t: Bk.Term, l1: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l2: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}) -> {end(t) == end(f(t)) : Maybe<&2, End>}:
  %tag.keep(f, t, l1, p) : {end(t) == end.of(_) : Maybe<&2, End>}
  end.keep.of(f, tag.of(pair(t)), l2)

def cell.keep.if(-f: Bk.Term -> Bk.Term, +k: Bs(), +w: Bk.Term, l: Maybe<&2, Last>) -> {Cell.map(f, f, cell.if(k, w, l)) == cell.if(k, f(w), Last.map(f, l)) : Maybe<&2, Cell>}:
  match l:
    case Some{Last{_, _}}: {==}
    case None{}: {==}

def cell.keep.two(-f: Bk.Term -> Bk.Term, +k: Bs(), m: Maybe<&2, Two>, l: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}) -> {Cell.map(f, f, cell.two(k, m)) == cell.two(k, Two.map(f, f, m)) : Maybe<&2, Cell>}:
  match m:
    case Some{Two{+w, +c}}: (%last.keep(f, c, l, p) : {Cell.map(f, f, cell.if(k, w, last.of(pair(c)))) == cell.if(k, f(w), _) : Maybe<&2, Cell>}; cell.keep.if(f, k, w, last.of(pair(c))))
    case None{}: {==}

def cell.keep.of(-f: Bk.Term -> Bk.Term, m: Maybe<&2, Tag>, l: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p1: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p2: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}) -> {Cell.map(f, f, cell.of(m)) == cell.of(Tag.map(f, m)) : Maybe<&2, Cell>}:
  match m:
    case Some{Tag{+k, +b}}: (%p1(b) : {Cell.map(f, f, cell.two(k, pair(b))) == cell.two(k, _) : Maybe<&2, Cell>}; cell.keep.two(f, k, pair(b), l, p2))
    case None{}: {==}

def cell.keep(-f: Bk.Term -> Bk.Term, +t: Bk.Term, l1: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l2: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p1: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p2: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p3: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}) -> {Cell.map(f, f, cell(t)) == cell(f(t)) : Maybe<&2, Cell>}:
  %tag.keep(f, t, l1, p1) : {Cell.map(f, f, cell(t)) == cell.of(_) : Maybe<&2, Cell>}
  cell.keep.of(f, tag.of(pair(t)), l2, p2, p3)

def bit.keep.if(-f: Bk.Term -> Bk.Term, +k: Bs(), e: Maybe<&2, End>, l: Maybe<&2, Last>) -> {Bit.map(f, bit.if(k, e, l)) == bit.if(k, e, Last.map(f, l)) : Maybe<&2, Bit>}:
  match e l:
    case Some{End{_, _}} Some{Last{_, _}}: {==}
    case Some{End{_, _}} None{}: {==}
    case None{} Some{Last{_, _}}: {==}
    case None{} None{}: {==}

def bit.keep.two(-f: Bk.Term -> Bk.Term, +k: Bs(), m: Maybe<&2, Two>, l1: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l2: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l3: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p1: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p2: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}) -> {Bit.map(f, bit.two(k, m)) == bit.two(k, Two.map(f, f, m)) : Maybe<&2, Bit>}:
  match m:
    case Some{Two{+x, +y}}: (%end.keep(f, x, l1, l2, p1) : {Bit.map(f, bit.if(k, end(x), last.of(pair(y)))) == bit.if(k, _, last.of(pair(f(y)))) : Maybe<&2, Bit>}; %last.keep(f, y, l3, p2) : {Bit.map(f, bit.if(k, end(x), last.of(pair(y)))) == bit.if(k, end(x), _) : Maybe<&2, Bit>}; bit.keep.if(f, k, end(x), last.of(pair(y))))
    case None{}: {==}

def bit.keep.of(-f: Bk.Term -> Bk.Term, m: Maybe<&2, Tag>, l1: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l2: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l3: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p1: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p2: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p3: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}) -> {Bit.map(f, bit.of(m)) == bit.of(Tag.map(f, m)) : Maybe<&2, Bit>}:
  match m:
    case Some{Tag{+k, +b}}: (%p1(b) : {Bit.map(f, bit.two(k, pair(b))) == bit.two(k, _) : Maybe<&2, Bit>}; bit.keep.two(f, k, pair(b), l1, l2, l3, p2, p3))
    case None{}: {==}

def bit.keep(-f: Bk.Term -> Bk.Term, +t: Bk.Term, l1: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l2: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l3: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l4: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p1: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p2: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p3: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p4: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}) -> {Bit.map(f, bit(t)) == bit(f(t)) : Maybe<&2, Bit>}:
  %tag.keep(f, t, l1, p1) : {Bit.map(f, bit(t)) == bit.of(_) : Maybe<&2, Bit>}
  bit.keep.of(f, tag.of(pair(t)), l2, l3, l4, p2, p3, p4)

# where a reader gives nothing at t, it gives nothing at f(t)
def bare.none(-f: Bk.Term -> Bk.Term, +t: Bk.Term, s: Bare<f(t)>, l1: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l2: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p1: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, h: {end(t) == None{} : Maybe<&2, End>}) -> {Pg.Program.unword(0n, f(t)) == None{} : Maybe<&2, Word(0n)>}:
  match s:
    case Bare{+k, +u, +e}: K.none.some(End, {Pg.Program.unword(0n, f(t)) == None{} : Maybe<&2, Word(0n)>}, End{k, u}, (%h : {_ == Some{End{k, u}} : Maybe<&2, End>}; (%Equal.sym(Maybe<&2, End>, end(t), end(f(t)), end.keep(f, t, l1, l2, p1)) : {_ == Some{End{k, u}} : Maybe<&2, End>}; (%e : {end(_) == Some{End{k, u}} : Maybe<&2, End>}; {==}))))
    case BareNo{_, h0}: h0

def bits.none(-p: Nat, -f: Bk.Term -> Bk.Term, +t: Bk.Term, s: Bits<p, f(t)>, l1: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l2: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l3: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l4: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p1: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p2: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p3: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p4: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, h: {bit(t) == None{} : Maybe<&2, Bit>}) -> {Pg.Program.unword(1n+p, f(t)) == None{} : Maybe<&2, Word(1n+p)>}:
  match s:
    case Bits{+k, +b, +u1, +w, +u2, +e}: K.none.some(Bit, {Pg.Program.unword(1n+p, f(t)) == None{} : Maybe<&2, Word(1n+p)>}, Bit{k, b, u1, w, u2}, (%h : {Bit.map(f, _) == Some{Bit{k, b, u1, w, u2}} : Maybe<&2, Bit>}; (%Equal.sym(Maybe<&2, Bit>, Bit.map(f, bit(t)), bit(f(t)), bit.keep(f, t, l1, l2, l3, l4, p1, p2, p3, p4)) : {_ == Some{Bit{k, b, u1, w, u2}} : Maybe<&2, Bit>}; (%e : {bit(_) == Some{Bit{k, b, u1, w, u2}} : Maybe<&2, Bit>}; {==}))))
    case BitsNo{_, h0}: h0

def do.none(-f: Bk.Term -> Bk.Term, +t: Bk.Term, s: Do<f(t)>, l1: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l2: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p1: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p2: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p3: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, h: {cell(t) == None{} : Maybe<&2, Cell>}) -> {Ss.Session.unstep.as_do(f(t)) == None{} : Maybe<&2, Ss.Session.DoPayload>}:
  match s:
    case Do{+k, +w, +r, +u, +e}: K.none.some(Cell, {Ss.Session.unstep.as_do(f(t)) == None{} : Maybe<&2, Ss.Session.DoPayload>}, Cell{k, w, r, u}, (%h : {Cell.map(f, f, _) == Some{Cell{k, w, r, u}} : Maybe<&2, Cell>}; (%Equal.sym(Maybe<&2, Cell>, Cell.map(f, f, cell(t)), cell(f(t)), cell.keep(f, t, l1, l2, p1, p2, p3)) : {_ == Some{Cell{k, w, r, u}} : Maybe<&2, Cell>}; (%e : {cell(_) == Some{Cell{k, w, r, u}} : Maybe<&2, Cell>}; {==}))))
    case DoNo{_, h0}: h0

def bytes.none(-f: Bk.Term -> Bk.Term, +t: Bk.Term, s: Bytes<f(t)>, l1: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l2: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l3: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, l4: @+x: Bk.Term -> {lab(x) == lab(f(x)) : Maybe<&2, Bs()>}, p1: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p2: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p3: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, p4: @+x: Bk.Term -> {Two.map(f, f, pair(x)) == pair(f(x)) : Maybe<&2, Two>}, he: {end(t) == None{} : Maybe<&2, End>}, hc: {cell(t) == None{} : Maybe<&2, Cell>}) -> {Pg.Program.unbytes(f(t)) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match s:
    case Nought{+k, +u, +e}: K.none.some(End, {Pg.Program.unbytes(f(t)) == None{} : Maybe<&2, List<&2, Word(8n)>>}, End{k, u}, (%he : {_ == Some{End{k, u}} : Maybe<&2, End>}; (%Equal.sym(Maybe<&2, End>, end(t), end(f(t)), end.keep(f, t, l1, l2, p1)) : {_ == Some{End{k, u}} : Maybe<&2, End>}; (%e : {end(_) == Some{End{k, u}} : Maybe<&2, End>}; {==}))))
    case More{+k, +w, +r, +u, +e, _}: K.none.some(Cell, {Pg.Program.unbytes(f(t)) == None{} : Maybe<&2, List<&2, Word(8n)>>}, Cell{k, w, r, u}, (%hc : {Cell.map(f, f, _) == Some{Cell{k, w, r, u}} : Maybe<&2, Cell>}; (%Equal.sym(Maybe<&2, Cell>, Cell.map(f, f, cell(t)), cell(f(t)), cell.keep(f, t, l3, l4, p2, p3, p4)) : {_ == Some{Cell{k, w, r, u}} : Maybe<&2, Cell>}; (%e : {cell(_) == Some{Cell{k, w, r, u}} : Maybe<&2, Cell>}; {==}))))
    case No{_, _, h}: h

def nothing(-A: Data, -x: Maybe<&2, A>, -y: Maybe<&2, A>, h: {x == None{} : Maybe<&2, A>}, g: {y == None{} : Maybe<&2, A>}) -> {x == y : Maybe<&2, A>}:
  Equal.trans(Maybe<&2, A>, x, None{}, y, h, Equal.sym(Maybe<&2, A>, y, None{}, g))

# lift a linear term parameter to an unrestricted one
def with(t: Bk.Term, -P: Bk.Term -> Type, f: @+x: Bk.Term -> P(x)) -> P(t):
  Vt.term.at.f(Nu.n19(), Unit, t, _ => Unit{}, _ => Unit{}, z => _ => P(z), +z => f(z), {==}, Unit{})

