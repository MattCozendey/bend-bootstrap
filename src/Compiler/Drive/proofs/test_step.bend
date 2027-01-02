# Drive, tests: what K does for a case and for a mat
# ==================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ./rel.bend as R
import ./val_spec.bend as S
import ./val_norm.bend as No
import ./test_fields.bend as Fd
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

# The step of a case
# ------------------

# v is a constructor of the label j, and t follows its label
def case.view(+v: Cd.Val, +j: List<&2, Word(8n)>, +t: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, e: {R.K.view(v) == Some{R.Ctor{j, t}} : Maybe<&2, R.Ctor>}) ->
  {Cd.Step.case(v, k, n, h, m, xs, gs) == Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs) : Cd.Step}:
  -t1 = Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs)
  Fd.view.use(v, j, t, w => {Cd.Step.case(w, k, n, h, m, xs, gs) == t1 : Cd.Step}, e, q => d => {\{Bk.Quan.Q0: d2 => K1.ft({Cd.Step.case(Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.lab{j}, t}, k, n, h, m, xs, gs) == t1 : Cd.Step}, d2); \{Bk.Quan.Q1: d2 => {==}; \{Bk.Quan.Q2: d2 => {==}; \{}}}} : @q2: Bk.Quan -> @d2: K1.No(Cd.Quan.is_dead(q2)) -> {Cd.Step.case(Te.tup.lab(q2, j, t), k, n, h, m, xs, gs) == t1 : Cd.Step}}(q, d))

# v is no constructor
def case.none(v: Cd.Val, -k: List<&2, Word(8n)>, -n: Nat, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, e: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}) -> {Cd.Step.case(v, k, n, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}:
  match v:
    case Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.lab{_}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.rfl{}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.opq{}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.tup{_, _, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.fun{_, _, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.exp{_, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.pap{_, _, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.nil{}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.con{_, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{+j}, +t}:
      K1.some.none(R.Ctor, {Cd.Step.case(v, k, n, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}, R.Ctor{j, t}, e)
    case Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{+j}, +t}:
      K1.some.none(R.Ctor, {Cd.Step.case(v, k, n, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}, R.Ctor{j, t}, e)
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.rfl{}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.opq{}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.tup{_, _, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.fun{_, _, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.exp{_, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.pap{_, _, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.nil{}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.con{_, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.rfl{}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.opq{}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.tup{_, _, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.fun{_, _, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.exp{_, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.pap{_, _, _}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.nil{}, _}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.con{_, _}, _}:
      {==}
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

def case.miss(-same: Bool, -vs: Maybe<&2, Cd.Val>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, e: K1.No(same)) -> {Cd.Step.case.if(same, vs, h, m, xs, gs) == Te.next.State(m, xs, gs) : Cd.Step}:
  %Equal.sym(Bool, same, False{}, e) : {Cd.Step.case.if(_, vs, h, m, xs, gs) == Te.next.State(m, xs, gs) : Cd.Step}
  {==}

def case.other(-same: Bool, -vs: Maybe<&2, Cd.Val>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, e: K1.Yes(same), a: {vs == None{} : Maybe<&2, Cd.Val>}) -> {Cd.Step.case.if(same, vs, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}:
  %Equal.sym(Bool, same, True{}, e) : {Cd.Step.case.if(_, vs, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}
  %Equal.sym(Maybe<&2, Cd.Val>, vs, None{}, a) : {Cd.Step.case.hit(_, h, xs, gs) == Cd.Step.stuck{} : Cd.Step}
  {==}

# The way that the case goes
# --------------------------

# v is a constructor of the label j with the fields ys. The label is the one of the case, or not
def step.miss(+v: Cd.Val, +j: List<&2, Word(8n)>, -l: Nat, -ys: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, w: R.View(v, j, l, ys), e: K1.No(Sd.Name.is_eq(j, k))) ->
  {Cd.Step.case(v, k, n, h, m, xs, gs) == Te.next.State(m, xs, gs) : Cd.Step}:
  (+t, (a, _)) = w
  %case.miss(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs, e) : {Cd.Step.case(v, k, n, h, m, xs, gs) == _ : Cd.Step}
  case.view(v, j, t, k, n, h, m, xs, gs, a)

# it is, and the case takes l fields
def step.hit(+v: Cd.Val, +j: List<&2, Word(8n)>, +l: Nat, -ys: Cd.Val, +k: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, w: R.View(v, j, l, ys), e: K1.Yes(Sd.Name.is_eq(j, k))) ->
  {Cd.Step.case(v, k, l, h, m, xs, gs) == Cd.Step.next{Cd.State{h, Cd.Val.append(xs, ys), gs}} : Cd.Step}:
  (+t, (a, b)) = w
  -t1: Cd.Step = Cd.Step.next{Cd.State{h, Cd.Val.append(xs, ys), gs}}
  Equal.trans(Cd.Step, Cd.Step.case(v, k, l, h, m, xs, gs), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(l, t), h, m, xs, gs), t1, case.view(v, j, t, k, l, h, m, xs, gs, a),
    (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, e) : {Cd.Step.case.if(_, Cd.Val.fields(l, t), h, m, xs, gs) == t1 : Cd.Step}; %Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.fields(l, t), Some{ys}, b) : {Cd.Step.case.hit(_, h, xs, gs) == t1 : Cd.Step}; {==}))

# it is, but the case takes n fields, which are not l
def step.other(+v: Cd.Val, +j: List<&2, Word(8n)>, +l: Nat, +ys: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, w: R.View(v, j, l, ys), e: K1.Yes(Sd.Name.is_eq(j, k)), d: K1.No(Nat.is_eq(l, n))) ->
  {Cd.Step.case(v, k, n, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}:
  (+t, (a, b)) = w
  %case.other(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs, e, By.maybe.of(Cd.Val, Cd.Val.fields(n, t), r => {r == None{} : Maybe<&2, Cd.Val>}, e2 => {==}, +zs => e2 => K1.ft({Some{zs} == None{} : Maybe<&2, Cd.Val>}, (%d : {True{} == _ : Bool}; Equal.sym(Bool, Nat.is_eq(l, n), True{}, (%S.fields.one(l, n, t, ys, zs, b, e2) : K1.Yes(Nat.is_eq(l, _)); K1.eq.refl(l))))))) : {Cd.Step.case(v, k, n, h, m, xs, gs) == _ : Cd.Step}
  case.view(v, j, t, k, n, h, m, xs, gs, a)

# The step of a mat
# -----------------

def mat.hit(+v: Cd.Val, +j: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, a: {v == Cd.Val.lab{j} : Cd.Val}, e: K1.Yes(Sd.Name.is_eq(j, k))) -> {Cd.Step.mat(v, k, h, m, xs, gs) == Te.next.State(h, xs, gs) : Cd.Step}:
  %Equal.sym(Cd.Val, v, Cd.Val.lab{j}, a) : {Cd.Step.mat(_, k, h, m, xs, gs) == Te.next.State(h, xs, gs) : Cd.Step}
  %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, e) : {Cd.Step.pick(_, h, m, xs, gs) == Te.next.State(h, xs, gs) : Cd.Step}
  {==}

def mat.miss(+v: Cd.Val, +j: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, a: {v == Cd.Val.lab{j} : Cd.Val}, e: K1.No(Sd.Name.is_eq(j, k))) -> {Cd.Step.mat(v, k, h, m, xs, gs) == Te.next.State(m, xs, gs) : Cd.Step}:
  %Equal.sym(Cd.Val, v, Cd.Val.lab{j}, a) : {Cd.Step.mat(_, k, h, m, xs, gs) == Te.next.State(m, xs, gs) : Cd.Step}
  %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, e) : {Cd.Step.pick(_, h, m, xs, gs) == Te.next.State(m, xs, gs) : Cd.Step}
  {==}

def mat.none(v: Cd.Val, -k: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, e: K1.No(No.Val.is_lab(v))) -> {Cd.Step.mat(v, k, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}:
  match v:
    case Cd.Val.lab{_}:
      K1.ft({Cd.Step.mat(v, k, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}, e)
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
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
