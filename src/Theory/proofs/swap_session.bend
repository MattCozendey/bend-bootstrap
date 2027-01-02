import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../claims.bend as Cl
import ./run_live_alive.bend as A
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Ss
import ../../Compiler/Prims/proofs/kit.bend as Np
import ./run_live.bend as RL

# What a session gives, with swapped calls
# ========================================

# Pairs that convert
# ------------------

# Requests that convert
# ---------------------

def join(-w: Bk.Term, -w1: Bk.Term, -w2: Bk.Term, -d: Bk.Term, +r: Bk.Term, +k: Bk.Term, -u: Bk.Term, e1: {w == Bk.Term.Tup{Bk.Quan.Q1{}, d, w1} : Bk.Term}, ed: {d == Bk.Term.Lab{Ss.Session.name.do()} : Bk.Term}, e2: {w1 == Bk.Term.Tup{Bk.Quan.Q1{}, r, w2} : Bk.Term}, e3: {w2 == Bk.Term.Tup{Bk.Quan.Q1{}, k, u} : Bk.Term}, eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}) -> {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  %eu : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Tup{Bk.Quan.Q1{}, k, _}}} : Bk.Term}
  %e3 : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, r, _}} : Bk.Term}
  %e2 : {w == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, _} : Bk.Term}
  %ed : {w == Bk.Term.Tup{Bk.Quan.Q1{}, _, w1} : Bk.Term}
  e1

# Requests with swapped calls
# ---------------------------

# What a turn does
# ----------------

def step_out(s: Maybe<&2, Ss.Session.Step>) -> List<&2, Word(8n)>:
  match s:
    case Some{Ss.Session.Step.halt{x}}:
      x
    case Some{Ss.Session.Step.do{x, _}}:
      x
    case None{}:
      Nil{}

def step_k(s: Maybe<&2, Ss.Session.Step>) -> Bk.Term:
  match s:
    case Some{Ss.Session.Step.do{_, k}}:
      k
    case Some{Ss.Session.Step.halt{_}}:
      Bk.Term.Rfl{}
    case None{}:
      Bk.Term.Rfl{}

def step_kind(s: Maybe<&2, Ss.Session.Step>) -> Nat:
  match s:
    case None{}:
      0n
    case Some{Ss.Session.Step.halt{_}}:
      1n
    case Some{Ss.Session.Step.do{_, _}}:
      2n

def steps_apart(-J: Type, -a: Maybe<&2, Ss.Session.Step>, -b: Maybe<&2, Ss.Session.Step>, h: {a == b : Maybe<&2, Ss.Session.Step>}, r: {Nat.is_eq(step_kind(a), step_kind(b)) == False{} : Bool}, s: {Nat.is_eq(step_kind(b), step_kind(b)) == True{} : Bool}) -> J:
  K.ft(J, Equal.trans(Bool, True{}, Nat.is_eq(step_kind(b), step_kind(b)), False{}, Equal.sym(Bool, Nat.is_eq(step_kind(b), step_kind(b)), True{}, s), (%h : {Nat.is_eq(step_kind(_), step_kind(b)) == False{} : Bool}; r)))

# v asks for req and hands on k
type IsDo<-v: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term> is Data:
  IsDo{rq: Bk.Term, e: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, b: {Pg.Program.unbytes(rq) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}}

def is_do.names(+j: List<&2, Word(8n)>, +u: List<&2, Word(8n)>, +rq: Bk.Term, +k: Bk.Term, ej: {Sd.Name.is_eq(j, Ss.Session.name.do()) == True{} : Bool}, eu: {Sd.Name.is_eq(u, Pg.Program.name.unit()) == True{} : Bool}) -> {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{u}}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  %Np.name.eq(j, Ss.Session.name.do(), ej) : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{u}}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}
  %Np.name.eq(u, Pg.Program.name.unit(), eu) : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{u}}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{_}}}} : Bk.Term}
  {==}

def is_do.of(ok: Bool, m: Maybe<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>, +u: List<&2, Word(8n)>, +rq: Bk.Term, +c: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term, eo: {Bool.and(Sd.Name.is_eq(j, Ss.Session.name.do()), Sd.Name.is_eq(u, Pg.Program.name.unit())) == ok : Bool}, em: {Pg.Program.unbytes(rq) == m : Maybe<&2, List<&2, Word(8n)>>}, h: {Ss.Session.unstep.from_do(Ss.Session.unstep.do(ok, m, c)) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}) -> IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Lab{u}}}}, req, k>:
  match ok m:
    case True{} Some{+bs}:
      +o1 = eo
      +h1 = h
      %Equal.cong(Maybe<&2, Ss.Session.Step>, Bk.Term, s => step_k(s), Some{Ss.Session.Step.do{bs, c}}, Some{Ss.Session.Step.do{req, k}}, h1) : IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Lab{u}}}}, req, _>
      IsDo{rq, is_do.names(j, u, rq, c, K.and.l(Sd.Name.is_eq(j, Ss.Session.name.do()), Sd.Name.is_eq(u, Pg.Program.name.unit()), o1), K.and.r(Sd.Name.is_eq(j, Ss.Session.name.do()), Sd.Name.is_eq(u, Pg.Program.name.unit()), o1)),
        (%Equal.cong(Maybe<&2, Ss.Session.Step>, List<&2, Word(8n)>, s => step_out(s), Some{Ss.Session.Step.do{bs, c}}, Some{Ss.Session.Step.do{req, k}}, h1) : {Pg.Program.unbytes(rq) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; em)}
    case True{} None{}:
      steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Lab{u}}}}, req, k>, m, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case False{} _:
      steps_apart(IsDo<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, c, Bk.Term.Lab{u}}}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})

def is_do(t: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term, h: {Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(t)) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}) -> IsDo<t, req, k>:
  match t:
    case Bk.Term.Var{+ya1}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Ref{+ya2}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Ann{+ya3, +yb3}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Let{+ya4, +yb4, +yc4}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Typ{+ya5}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Min{+ya6, +yb6}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.All{+ya7, +yb7, +yc7}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Lam{+ya8, +yb8}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.App{+ya9, +yb9, +yc9}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Sig{+ya10, +yb10, +yc10}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Tup{+q11, +a11, +b11}:
      match q11:
        case Bk.Quan.Q0{}:
          steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
        case Bk.Quan.Q1{}:
          match a11:
            case Bk.Term.Var{+ya12}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Ref{+ya13}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Ann{+ya14, +yb14}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Let{+ya15, +yb15, +yc15}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Typ{+ya16}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Min{+ya17, +yb17}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.All{+ya18, +yb18, +yc18}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Lam{+ya19, +yb19}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.App{+ya20, +yb20, +yc20}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Sig{+ya21, +yb21, +yc21}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Tup{+ya22, +yb22, +yc22}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Prj{+ya23}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Enu{+ya24}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Lab{+k25}:
              match b11:
                case Bk.Term.Var{+ya26}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Ref{+ya27}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Ann{+ya28, +yb28}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Let{+ya29, +yb29, +yc29}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Typ{+ya30}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Min{+ya31, +yb31}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.All{+ya32, +yb32, +yc32}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Lam{+ya33, +yb33}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.App{+ya34, +yb34, +yc34}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Sig{+ya35, +yb35, +yc35}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Tup{+q36, +a36, +b36}:
                  match q36:
                    case Bk.Quan.Q0{}:
                      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                    case Bk.Quan.Q1{}:
                      match b36:
                        case Bk.Term.Var{+ya37}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Ref{+ya38}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Ann{+ya39, +yb39}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Let{+ya40, +yb40, +yc40}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Typ{+ya41}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Min{+ya42, +yb42}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.All{+ya43, +yb43, +yc43}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Lam{+ya44, +yb44}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.App{+ya45, +yb45, +yc45}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Sig{+ya46, +yb46, +yc46}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Tup{+q47, +a47, +b47}:
                          match q47:
                            case Bk.Quan.Q0{}:
                              steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                            case Bk.Quan.Q1{}:
                              match b47:
                                case Bk.Term.Var{+ya48}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Ref{+ya49}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Ann{+ya50, +yb50}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Let{+ya51, +yb51, +yc51}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Typ{+ya52}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Min{+ya53, +yb53}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.All{+ya54, +yb54, +yc54}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Lam{+ya55, +yb55}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.App{+ya56, +yb56, +yc56}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Sig{+ya57, +yb57, +yc57}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Tup{+ya58, +yb58, +yc58}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Prj{+ya59}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Enu{+ya60}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Lab{+k61}:
                                  is_do.of(Sd.Name.is_eq(k25, Ss.Session.name.do()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), Pg.Program.unbytes(a36), k25, k61, a36, a47, req, k, {==}, {==}, h)
                                case Bk.Term.Mat{+ya62, +yb62, +yc62}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Efq{}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Eql{+ya64, +yb64, +yc64}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Rfl{}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                                case Bk.Term.Rwt{+ya66, +yb66, +yc66}:
                                  steps_apart(IsDo<Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                            case Bk.Quan.Q2{}:
                              steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Prj{+ya67}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Enu{+ya68}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Lab{+ya69}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Mat{+ya70, +yb70, +yc70}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Efq{}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Eql{+ya72, +yb72, +yc72}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Rfl{}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                        case Bk.Term.Rwt{+ya74, +yb74, +yc74}:
                          steps_apart(IsDo<Bk.Term.Tup{q36, a11, b11}, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                    case Bk.Quan.Q2{}:
                      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Prj{+ya75}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Enu{+ya76}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Lab{+ya77}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Mat{+ya78, +yb78, +yc78}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Efq{}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Eql{+ya80, +yb80, +yc80}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Rfl{}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
                case Bk.Term.Rwt{+ya82, +yb82, +yc82}:
                  steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Mat{+ya83, +yb83, +yc83}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Efq{}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Eql{+ya85, +yb85, +yc85}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Rfl{}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
            case Bk.Term.Rwt{+ya87, +yb87, +yc87}:
              steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
        case Bk.Quan.Q2{}:
          steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Prj{+ya88}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Enu{+ya89}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Lab{+ya90}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Mat{+ya91, +yb91, +yc91}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Efq{}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Eql{+ya93, +yb93, +yc93}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Rfl{}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case Bk.Term.Rwt{+ya95, +yb95, +yc95}:
      steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})

# Session.unstep, read back
def do.of(m: Maybe<&2, List<&2, Word(8n)>>, +v: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term, h: {Ss.Session.unstep.or_do(m, v) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}) -> IsDo<v, req, k>:
  match m:
    case Some{+x}:
      steps_apart(IsDo<v, req, k>, Some{Ss.Session.Step.halt{x}}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case None{}:
      is_do(v, req, k, h)

# Both turns
# ----------

def good_b(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +g: {RL.Term.good(Bk.Term.Tup{q, a, b}, ds) == True{} : Bool}) -> {RL.Term.good(b, ds) == True{} : Bool}:
  RL.good.of(b, ds, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), RL.good.c(Bk.Term.Tup{q, a, b}, ds, g)), K.and.r(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), RL.good.a(Bk.Term.Tup{q, a, b}, ds, g)))

def good_a(+a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +g: {RL.Term.good(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, ds) == True{} : Bool}) -> {RL.Term.good(a, ds) == True{} : Bool}:
  RL.good.of(a, ds, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), RL.good.c(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, ds, g)), K.and.l(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), RL.good.a(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, ds, g)))

def good_k(+ds: List<&2, Bk.Def>, -v: Bk.Term, +rq: Bk.Term, +k: Bk.Term, e: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, g: {RL.Term.good(v, ds) == True{} : Bool}) -> {RL.Term.good(k, ds) == True{} : Bool}:
  +g1 = {(%e : {RL.Term.good(_, ds) == True{} : Bool}; g) : {RL.Term.good(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}}, ds) == True{} : Bool}}
  good_a(k, Bk.Term.Lab{Pg.Program.name.unit()}, ds, good_b(Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}, ds, good_b(Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}, ds, g1)))

# The bytes of an answer
# ----------------------

def word_closed(n: Nat, w: Word(n)) -> {Th.Term.is_closed(Pg.Program.word(n, w), 0n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{True{}, +t}:
          K.and.i(Th.Term.is_closed(Pg.Program.word(p, t), 0n), True{}, word_closed(p, t), {==})
        case WCon{False{}, +t}:
          K.and.i(Th.Term.is_closed(Pg.Program.word(p, t), 0n), True{}, word_closed(p, t), {==})

def bytes_closed(i: List<&2, Word(8n)>) -> {Th.Term.is_closed(Pg.Program.bytes(i), 0n) == True{} : Bool}:
  match i:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Th.Term.is_closed(Pg.Program.word(8n, x), 0n), Bool.and(Th.Term.is_closed(Pg.Program.bytes(rest), 0n), True{}), word_closed(8n, x), K.and.i(Th.Term.is_closed(Pg.Program.bytes(rest), 0n), True{}, bytes_closed(rest), {==}))

def word_alive(n: Nat, w: Word(n), +ds: List<&2, Bk.Def>) -> {A.Term.alive(Pg.Program.word(n, w), ds, Nil{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{True{}, +t}:
          K.and.i(A.Term.alive(Pg.Program.word(p, t), ds, Nil{}), True{}, word_alive(p, t, ds), {==})
        case WCon{False{}, +t}:
          K.and.i(A.Term.alive(Pg.Program.word(p, t), ds, Nil{}), True{}, word_alive(p, t, ds), {==})

def bytes_alive(i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>) -> {A.Term.alive(Pg.Program.bytes(i), ds, Nil{}) == True{} : Bool}:
  match i:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(A.Term.alive(Pg.Program.word(8n, x), ds, Nil{}), Bool.and(A.Term.alive(Pg.Program.bytes(rest), ds, Nil{}), True{}), word_alive(8n, x, ds), K.and.i(A.Term.alive(Pg.Program.bytes(rest), ds, Nil{}), True{}, bytes_alive(rest, ds), {==}))

def when_true(q: Bk.Quan, -b: Bool, h: {b == True{} : Bool}) -> {A.Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

# k takes the answer r
def on_good(+ds: List<&2, Bk.Def>, +p: Bk.Quan, +k: Bk.Term, +r: List<&2, Word(8n)>, g: {RL.Term.good(k, ds) == True{} : Bool}) -> {Cl.Term.is_live(ds, Bk.Term.App{p, k, Pg.Program.bytes(r)}) == True{} : Bool}:
  RL.good.live(ds, Bk.Term.App{p, k, Pg.Program.bytes(r)}, RL.good.app(p, k, Pg.Program.bytes(r), ds, g, bytes_closed(r), when_true(p, A.Term.alive(Pg.Program.bytes(r), ds, Nil{}), bytes_alive(r, ds))))

# The next turn
# -------------

# Traces
# ------

# One turn after another
# ----------------------

# Claim.same_session
# ------------------
