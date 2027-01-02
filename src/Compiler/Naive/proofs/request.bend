# Naive: a value ends a turn as its term does
# ===========================================
#
# v is the K value of Eval's value u (turn.bend: Of). Then both are the same bytes, or
# the same request with functions that are related again, or neither.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ../turns.bend as Nu
import ./kit.bend as K
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./bytes.bend as By
import ./turn.bend as Tn
import ./ask.bend as A
import ../../../Shared/proofs/split.bend as Sz

def Tt() -> Data:
  {0n == 0n : Nat}

# the turn t asks for what the request d of a term does
def AskRel(+ds: List<&2, Bk.Def>, t: Nu.Turn, d: Maybe<&2, Sn.Session.DoPayload>) -> Data:
  match t d:
    case Nu.Turn.ask{r, k} Some{Sn.Session.DoPayload.mk{s, tk}}:
      K.P2({r == s : List<&2, Word(8n)>}, Tn.Of(ds, k, tk))
    case Nu.Turn.none{} None{}:
      Tt()
    case _ _:
      Empty

# the turn t ends as the step s of a session does
def TurnRel(+ds: List<&2, Bk.Def>, t: Nu.Turn, s: Maybe<&2, Sn.Session.Step>) -> Data:
  match t s:
    case Nu.Turn.halt{o} Some{Sn.Session.Step.halt{p}}:
      {o == p : List<&2, Word(8n)>}
    case Nu.Turn.ask{r, k} Some{Sn.Session.Step.do{s0, tk}}:
      K.P2({r == s0 : List<&2, Word(8n)>}, Tn.Of(ds, k, tk))
    case Nu.Turn.none{} None{}:
      Tt()
    case _ _:
      Empty

# none on both sides
def no(+ds: List<&2, Bk.Def>, -t: Nu.Turn, -d: Maybe<&2, Sn.Session.DoPayload>, ht: {t == Nu.Turn.none{} : Nu.Turn}, hd: {d == None{} : Maybe<&2, Sn.Session.DoPayload>}) -> AskRel(ds, t, d):
  %Equal.sym(Nu.Turn, t, Nu.Turn.none{}, ht) : AskRel(ds, _, d)
  %Equal.sym(Maybe<&2, Sn.Session.DoPayload>, d, None{}, hd) : AskRel(ds, Nu.Turn.none{}, _)
  {==}

def use2(-A: Type, -B: Type, -C: Type, f: A -> B -> C, a: A, b: B) -> C:
  f(a, b)

def V(+ds: List<&2, Bk.Def>, g: Gh.G) -> Cd.Val:
  Gh.val(Nv.Sigs.of(ds), g)

def tp(a: Cd.Val, b: Cd.Val) -> Cd.Val:
  Cd.Val.tup{Bk.Quan.Q1{}, a, b}

def tt(a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, a, b}

def ask(+ds: List<&2, Bk.Def>, -v: Cd.Val, -u: Bk.Term, h: Tn.Of(ds, v, u)) -> AskRel(ds, Nu.Val.ask(v), Sn.Session.unstep.as_do(u)):
  (+g, hf, +hw, ev, et) = h
  %ev : AskRel(ds, Nu.Val.ask(_), Sn.Session.unstep.as_do(u))
  %et : AskRel(ds, Nu.Val.ask(V(ds, g)), Sn.Session.unstep.as_do(_))
  {\{G2.TV.no: ht => hv => no(ds, Nu.Val.ask(V(ds, g)), Sn.Session.unstep.as_do(Gh.tm(g)), A.ask.no1(V(ds, g), hv), A.do.no1(Gh.tm(g), ht)); \{G2.TV.tup: +r => +a => +b => e => use2(Gh.wf(g, ds), {Gh.full(g) == True{} : Bool}, AskRel(ds, Nu.Val.ask(V(ds, g)), Sn.Session.unstep.as_do(Gh.tm(g))), (%e : @_: Gh.wf(_, ds) -> @_: {Gh.full(_) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(V(ds, _)), Sn.Session.unstep.as_do(Gh.tm(_))); w => f => {\{Bk.Quan.Q0: hw4 => +hf4 => {==}; \{Bk.Quan.Q1: \{Tuple: +wa => +wb => +hf4 => {\{G2.LV.no: ht5 => hv5 => no(ds, Nu.Val.ask(tp(V(ds, a), V(ds, b))), Sn.Session.unstep.as_do(tt(Gh.tm(a), Gh.tm(b))), A.ask.no2(V(ds, a), V(ds, b), hv5), A.do.no2(Gh.tm(a), Gh.tm(b), ht5)); \{G2.LV.lab: +j => e5 => (%e5 : AskRel(ds, Nu.Val.ask(tp(V(ds, _), V(ds, b))), Sn.Session.unstep.as_do(tt(Gh.tm(_), Gh.tm(b)))); {\{G2.TV.no: ht4 => hv4 => no(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, V(ds, b))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Gh.tm(b))), A.ask.no3(V(ds, b), j, hv4), A.do.no3(Gh.tm(b), j, ht4)); \{G2.TV.tup: +r5 => +c => +d => e4 => use2(Gh.wf(b, ds), {Gh.full(b) == True{} : Bool}, AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, V(ds, b))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Gh.tm(b)))), (%e4 : @_: Gh.wf(_, ds) -> @_: {Gh.full(_) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, V(ds, _))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Gh.tm(_)))); w3 => f3 => {\{Bk.Quan.Q0: hw3 => +hf3 => {==}; \{Bk.Quan.Q1: \{Tuple: wc => +wd => +hf3 => {\{G2.TV.no: ht3 => hv3 => no(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), V(ds, d)))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Gh.tm(d)))), A.ask.no4(V(ds, d), j, V(ds, c), hv3), A.do.no4(Gh.tm(d), j, Gh.tm(c), ht3)); \{G2.TV.tup: +r3 => +k => +z => e3 => use2(Gh.wf(d, ds), {Gh.full(d) == True{} : Bool}, AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), V(ds, d)))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Gh.tm(d))))), (%e3 : @_: Gh.wf(_, ds) -> @_: {Gh.full(_) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), V(ds, _)))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Gh.tm(_))))); w2 => f2 => {\{Bk.Quan.Q0: hw2 => hf2 => {==}; \{Bk.Quan.Q1: \{Tuple: wk => +wz => hf2 => {\{G2.LV.no: ht2 => hv2 => no(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), tp(V(ds, k), V(ds, z))))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), tt(Gh.tm(k), Gh.tm(z))))), A.ask.no5(V(ds, z), j, V(ds, c), V(ds, k), hv2), A.do.no5(Gh.tm(z), j, Gh.tm(c), Gh.tm(k), ht2)); \{G2.LV.lab: +u2 => e2 => (%e2 : AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), tp(V(ds, k), V(ds, _))))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), tt(Gh.tm(k), Gh.tm(_)))))); +b3 = Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(u2, Pg.Program.name.unit())); %By.val.bytes(c, Nv.Sigs.of(ds), ds, wc) : AskRel(ds, Nu.Ask.if(b3, Sp.Val.bytes(V(ds, c)), V(ds, k)), Sn.Session.unstep.do(b3, _, Gh.tm(k))); {\{True: \{Some: _ => ({==}, (k, K.and.l(Gh.full(k), Gh.full(z), hf2), wk, {==}, {==})); \{None: {==}; \{}}}; \{False: _ => {==}; \{}}} : @b2: Bool -> @m2: Maybe<&2, List<&2, Word(8n)>> -> AskRel(ds, Nu.Ask.if(b2, m2, V(ds, k)), Sn.Session.unstep.do(b2, m2, Gh.tm(k)))}(b3, Sp.Val.bytes(V(ds, c)))); \{}}} : @l2: G2.LV<Nv.Sigs.of(ds), z> -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), tp(V(ds, k), V(ds, z))))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), tt(Gh.tm(k), Gh.tm(z))))))}(G2.lv(z, Nv.Sigs.of(ds), ds, wz)); \{}}; \{Bk.Quan.Q2: hw2 => hf2 => {==}; \{}}}} : @r2: Bk.Quan -> @hw2: Gh.wf(Gh.G.tup{r2, k, z}, ds) -> @hf2: {Gh.full(Gh.G.tup{r2, k, z}) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), Cd.Val.tup{r2, V(ds, k), V(ds, z)}))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Bk.Term.Tup{r2, Gh.tm(k), Gh.tm(z)}))))}(r3, w2, f2) : @_: Gh.wf(d, ds) -> @_: {Gh.full(d) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), V(ds, d)))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Gh.tm(d)))))), wd, K.and.r(Gh.full(c), Gh.full(d), hf3)); \{}}} : @t2: G2.TV<Nv.Sigs.of(ds), d> -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), V(ds, d)))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Gh.tm(d)))))}(G2.tv(d, Nv.Sigs.of(ds), ds, wd)); \{}}; \{Bk.Quan.Q2: hw3 => +hf3 => {==}; \{}}}} : @r4: Bk.Quan -> @hw3: Gh.wf(Gh.G.tup{r4, c, d}, ds) -> @+hf3: {Gh.full(Gh.G.tup{r4, c, d}) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, Cd.Val.tup{r4, V(ds, c), V(ds, d)})), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Bk.Term.Tup{r4, Gh.tm(c), Gh.tm(d)})))}(r5, w3, f3) : @_: Gh.wf(b, ds) -> @_: {Gh.full(b) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, V(ds, b))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Gh.tm(b))))), wb, K.and.r(Gh.full(a), Gh.full(b), hf4)); \{}}} : @t3: G2.TV<Nv.Sigs.of(ds), b> -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, V(ds, b))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Gh.tm(b))))}(G2.tv(b, Nv.Sigs.of(ds), ds, wb))); \{}}} : @l3: G2.LV<Nv.Sigs.of(ds), a> -> AskRel(ds, Nu.Val.ask(tp(V(ds, a), V(ds, b))), Sn.Session.unstep.as_do(tt(Gh.tm(a), Gh.tm(b))))}(G2.lv(a, Nv.Sigs.of(ds), ds, wa)); \{}}; \{Bk.Quan.Q2: hw4 => +hf4 => {==}; \{}}}} : @r6: Bk.Quan -> @hw4: Gh.wf(Gh.G.tup{r6, a, b}, ds) -> @+hf4: {Gh.full(Gh.G.tup{r6, a, b}) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(Cd.Val.tup{r6, V(ds, a), V(ds, b)}), Sn.Session.unstep.as_do(Bk.Term.Tup{r6, Gh.tm(a), Gh.tm(b)}))}(r, w, f) : @_: Gh.wf(g, ds) -> @_: {Gh.full(g) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(V(ds, g)), Sn.Session.unstep.as_do(Gh.tm(g)))), hw, hf); \{}}} : @t4: G2.TV<Nv.Sigs.of(ds), g> -> AskRel(ds, Nu.Val.ask(V(ds, g)), Sn.Session.unstep.as_do(Gh.tm(g)))}(G2.tv(g, Nv.Sigs.of(ds), ds, hw))

# Ends of turns
# -------------

def step.of(+ds: List<&2, Bk.Def>, t: Nu.Turn, d: Maybe<&2, Sn.Session.DoPayload>, h: AskRel(ds, t, d)) -> TurnRel(ds, t, Sn.Session.unstep.from_do(d)):
  match t d:
    case Nu.Turn.ask{_, _} Some{Sn.Session.DoPayload.mk{_, _}}:
      h
    case Nu.Turn.none{} None{}:
      h
    case Nu.Turn.ask{_, _} None{}:
      h
    case Nu.Turn.none{} Some{Sn.Session.DoPayload.mk{_, _}}:
      h
    case Nu.Turn.halt{_} None{}:
      h
    case Nu.Turn.halt{_} Some{Sn.Session.DoPayload.mk{_, _}}:
      Empty.absurd(TurnRel(ds, t, Sn.Session.unstep.from_do(d)), h)
    case Nu.Turn.wrong{} None{}:
      h
    case Nu.Turn.wrong{} Some{Sn.Session.DoPayload.mk{_, _}}:
      h
    case Nu.Turn.more{} None{}:
      h
    case Nu.Turn.more{} Some{Sn.Session.DoPayload.mk{_, _}}:
      h

# a value ends a turn as its term does
def ends(+ds: List<&2, Bk.Def>, +v: Cd.Val, +u: Bk.Term, +h: Tn.Of(ds, v, u)) -> TurnRel(ds, Nu.Val.turn(v), Sn.Session.unstep(u)):
  %Tn.out(ds, v, u, h) : TurnRel(ds, Nu.Val.turn(v), Sn.Session.unstep.or_do(_, u))
  Sz.maybe(List<&2, Word(8n)>, Sp.Val.bytes(v), m => TurnRel(ds, Nu.Val.turn.of(m, v), Sn.Session.unstep.or_do(m, u)), step.of(ds, Nu.Val.ask(v), Sn.Session.unstep.as_do(u), ask(ds, v, u, h)), _ => {==})
