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

# Requests
# --------

def fin(+ds: List<&2, Bk.Def>, b: Bool, m: Maybe<&2, List<&2, Word(8n)>>, -k: Cd.Val, -tk: Bk.Term, h: Tn.Of(ds, k, tk)) -> AskRel(ds, Nu.Ask.if(b, m, k), Sn.Session.unstep.do(b, m, tk)):
  match b m:
    case True{} Some{bs}:
      ({==}, h)
    case True{} None{}:
      {==}
    case False{} _:
      {==}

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

# the last label
def rel.d(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +c: Gh.G, +k: Gh.G, +z: Gh.G, l: G2.LV<Nv.Sigs.of(ds), z>, wc: Gh.wf(c, ds), hk: Tn.Of(ds, V(ds, k), Gh.tm(k))) ->
  AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), tp(V(ds, k), V(ds, z))))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), tt(Gh.tm(k), Gh.tm(z)))))):
  match l:
    case G2.LV.no{ht, hv}:
      no(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), tp(V(ds, k), V(ds, z))))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), tt(Gh.tm(k), Gh.tm(z))))),
        A.ask.no5(V(ds, z), j, V(ds, c), V(ds, k), hv), A.do.no5(Gh.tm(z), j, Gh.tm(c), Gh.tm(k), ht))
    case G2.LV.lab{+u, e}:
      %e : AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), tp(V(ds, k), V(ds, _))))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), tt(Gh.tm(k), Gh.tm(_))))))
      +b = Bool.and(Sd.Name.is_eq(j, Sn.Session.name.do()), Sd.Name.is_eq(u, Pg.Program.name.unit()))
      %By.val.bytes(c, Nv.Sigs.of(ds), ds, wc) : AskRel(ds, Nu.Ask.if(b, Sp.Val.bytes(V(ds, c)), V(ds, k)), Sn.Session.unstep.do(b, _, Gh.tm(k)))
      fin(ds, b, Sp.Val.bytes(V(ds, c)), V(ds, k), Gh.tm(k), hk)

# the last pair: the function k, and the end z
def rel.c.tup(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +c: Gh.G, r: Bk.Quan, +k: Gh.G, +z: Gh.G, wc: Gh.wf(c, ds), hw: Gh.wf(Gh.G.tup{r, k, z}, ds), hf: {Gh.full(Gh.G.tup{r, k, z}) == True{} : Bool}) ->
  AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), Cd.Val.tup{r, V(ds, k), V(ds, z)}))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Bk.Term.Tup{r, Gh.tm(k), Gh.tm(z)})))):
  match r:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      (wk, +wz) = hw
      rel.d(ds, j, c, k, z, G2.lv(z, Nv.Sigs.of(ds), ds, wz), wc, (k, K.and.l(Gh.full(k), Gh.full(z), hf), wk, {==}, {==}))
    case Bk.Quan.Q2{}:
      {==}

def rel.c(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +c: Gh.G, +d: Gh.G, t: G2.TV<Nv.Sigs.of(ds), d>, wc: Gh.wf(c, ds), hw: Gh.wf(d, ds), hf: {Gh.full(d) == True{} : Bool}) ->
  AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), V(ds, d)))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Gh.tm(d))))):
  match t:
    case G2.TV.no{ht, hv}:
      no(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), V(ds, d)))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Gh.tm(d)))),
        A.ask.no4(V(ds, d), j, V(ds, c), hv), A.do.no4(Gh.tm(d), j, Gh.tm(c), ht))
    case G2.TV.tup{+r, +k, +z, e}:
      use2(Gh.wf(d, ds), {Gh.full(d) == True{} : Bool}, AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), V(ds, d)))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Gh.tm(d))))),
        (%e : @_: Gh.wf(_, ds) -> @_: {Gh.full(_) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), V(ds, _)))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Gh.tm(_)))));
        w => f => rel.c.tup(ds, j, c, r, k, z, wc, w, f)
          : @_: Gh.wf(d, ds) -> @_: {Gh.full(d) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, tp(V(ds, c), V(ds, d)))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, tt(Gh.tm(c), Gh.tm(d)))))), hw, hf)

# the pair after the first label: the bytes c, and d
def rel.b.tup(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, r: Bk.Quan, +c: Gh.G, +d: Gh.G, hw: Gh.wf(Gh.G.tup{r, c, d}, ds), +hf: {Gh.full(Gh.G.tup{r, c, d}) == True{} : Bool}) ->
  AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, Cd.Val.tup{r, V(ds, c), V(ds, d)})), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Bk.Term.Tup{r, Gh.tm(c), Gh.tm(d)}))):
  match r:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      (wc, +wd) = hw
      rel.c(ds, j, c, d, G2.tv(d, Nv.Sigs.of(ds), ds, wd), wc, wd, K.and.r(Gh.full(c), Gh.full(d), hf))
    case Bk.Quan.Q2{}:
      {==}

def rel.b(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +b: Gh.G, t: G2.TV<Nv.Sigs.of(ds), b>, hw: Gh.wf(b, ds), hf: {Gh.full(b) == True{} : Bool}) ->
  AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, V(ds, b))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Gh.tm(b)))):
  match t:
    case G2.TV.no{ht, hv}:
      no(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, V(ds, b))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Gh.tm(b))), A.ask.no3(V(ds, b), j, hv), A.do.no3(Gh.tm(b), j, ht))
    case G2.TV.tup{+r, +c, +d, e}:
      use2(Gh.wf(b, ds), {Gh.full(b) == True{} : Bool}, AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, V(ds, b))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Gh.tm(b)))),
        (%e : @_: Gh.wf(_, ds) -> @_: {Gh.full(_) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, V(ds, _))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Gh.tm(_))));
        w => f => rel.b.tup(ds, j, r, c, d, w, f)
          : @_: Gh.wf(b, ds) -> @_: {Gh.full(b) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(tp(Cd.Val.lab{j}, V(ds, b))), Sn.Session.unstep.as_do(tt(Bk.Term.Lab{j}, Gh.tm(b))))), hw, hf)

def rel.a(+ds: List<&2, Bk.Def>, +a: Gh.G, +b: Gh.G, l: G2.LV<Nv.Sigs.of(ds), a>, +hw: Gh.wf(b, ds), hf: {Gh.full(b) == True{} : Bool}) ->
  AskRel(ds, Nu.Val.ask(tp(V(ds, a), V(ds, b))), Sn.Session.unstep.as_do(tt(Gh.tm(a), Gh.tm(b)))):
  match l:
    case G2.LV.no{ht, hv}:
      no(ds, Nu.Val.ask(tp(V(ds, a), V(ds, b))), Sn.Session.unstep.as_do(tt(Gh.tm(a), Gh.tm(b))), A.ask.no2(V(ds, a), V(ds, b), hv), A.do.no2(Gh.tm(a), Gh.tm(b), ht))
    case G2.LV.lab{+j, e}:
      %e : AskRel(ds, Nu.Val.ask(tp(V(ds, _), V(ds, b))), Sn.Session.unstep.as_do(tt(Gh.tm(_), Gh.tm(b))))
      rel.b(ds, j, b, G2.tv(b, Nv.Sigs.of(ds), ds, hw), hw, hf)

def rel.tup(+ds: List<&2, Bk.Def>, r: Bk.Quan, +a: Gh.G, +b: Gh.G, hw: Gh.wf(Gh.G.tup{r, a, b}, ds), +hf: {Gh.full(Gh.G.tup{r, a, b}) == True{} : Bool}) ->
  AskRel(ds, Nu.Val.ask(Cd.Val.tup{r, V(ds, a), V(ds, b)}), Sn.Session.unstep.as_do(Bk.Term.Tup{r, Gh.tm(a), Gh.tm(b)})):
  match r:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      (+wa, wb) = hw
      rel.a(ds, a, b, G2.lv(a, Nv.Sigs.of(ds), ds, wa), wb, K.and.r(Gh.full(a), Gh.full(b), hf))
    case Bk.Quan.Q2{}:
      {==}

def rel.of(+ds: List<&2, Bk.Def>, +g: Gh.G, t: G2.TV<Nv.Sigs.of(ds), g>, hw: Gh.wf(g, ds), hf: {Gh.full(g) == True{} : Bool}) -> AskRel(ds, Nu.Val.ask(V(ds, g)), Sn.Session.unstep.as_do(Gh.tm(g))):
  match t:
    case G2.TV.no{ht, hv}:
      no(ds, Nu.Val.ask(V(ds, g)), Sn.Session.unstep.as_do(Gh.tm(g)), A.ask.no1(V(ds, g), hv), A.do.no1(Gh.tm(g), ht))
    case G2.TV.tup{+r, +a, +b, e}:
      use2(Gh.wf(g, ds), {Gh.full(g) == True{} : Bool}, AskRel(ds, Nu.Val.ask(V(ds, g)), Sn.Session.unstep.as_do(Gh.tm(g))),
        (%e : @_: Gh.wf(_, ds) -> @_: {Gh.full(_) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(V(ds, _)), Sn.Session.unstep.as_do(Gh.tm(_)));
        w => f => rel.tup(ds, r, a, b, w, f)
          : @_: Gh.wf(g, ds) -> @_: {Gh.full(g) == True{} : Bool} -> AskRel(ds, Nu.Val.ask(V(ds, g)), Sn.Session.unstep.as_do(Gh.tm(g)))), hw, hf)

def ask(+ds: List<&2, Bk.Def>, -v: Cd.Val, -u: Bk.Term, h: Tn.Of(ds, v, u)) -> AskRel(ds, Nu.Val.ask(v), Sn.Session.unstep.as_do(u)):
  (+g, hf, +hw, ev, et) = h
  %ev : AskRel(ds, Nu.Val.ask(_), Sn.Session.unstep.as_do(u))
  %et : AskRel(ds, Nu.Val.ask(V(ds, g)), Sn.Session.unstep.as_do(_))
  rel.of(ds, g, G2.tv(g, Nv.Sigs.of(ds), ds, hw), hw, hf)

# Ends of turns
# -------------

def step.of(+ds: List<&2, Bk.Def>, t: Nu.Turn, d: Maybe<&2, Sn.Session.DoPayload>, h: AskRel(ds, t, d)) -> TurnRel(ds, t, Sn.Session.unstep.from_do(d)):
  match t d:
    case Nu.Turn.ask{r, k} Some{Sn.Session.DoPayload.mk{s, tk}}:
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

# the bytes of v are m, and so are those of u
def ends.of(+ds: List<&2, Bk.Def>, m: Maybe<&2, List<&2, Word(8n)>>, +v: Cd.Val, +u: Bk.Term, h: Tn.Of(ds, v, u)) -> TurnRel(ds, Nu.Val.turn.of(m, v), Sn.Session.unstep.or_do(m, u)):
  match m:
    case Some{o}:
      {==}
    case None{}:
      step.of(ds, Nu.Val.ask(v), Sn.Session.unstep.as_do(u), ask(ds, v, u, h))

# a value ends a turn as its term does
def ends(+ds: List<&2, Bk.Def>, +v: Cd.Val, +u: Bk.Term, +h: Tn.Of(ds, v, u)) -> TurnRel(ds, Nu.Val.turn(v), Sn.Session.unstep(u)):
  %Tn.out(ds, v, u, h) : TurnRel(ds, Nu.Val.turn(v), Sn.Session.unstep.or_do(_, u))
  ends.of(ds, Sp.Val.bytes(v), v, u, h)
