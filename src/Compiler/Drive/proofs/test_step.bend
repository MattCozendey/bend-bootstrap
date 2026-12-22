# Drive, tests: what K does for a case and for a mat
# ==================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ./rel.bend as R
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./val_num.bend as Nu
import ./val_norm.bend as No
import ./test_fields.bend as Fd

# The step of a case
# ------------------

def case.live(q: Bk.Quan, -j: List<&2, Word(8n)>, -t: Cd.Val, -k: List<&2, Word(8n)>, -n: Nat, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, d: {Cd.Quan.is_dead(q) == False{} : Bool}) ->
  {Cd.Step.case(Cd.Val.tup{q, Cd.Val.lab{j}, t}, k, n, h, m, xs, gs) == Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs) : Cd.Step}:
  match q:
    case Bk.Quan.Q0{}:
      K.ft({Cd.Step.case(Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.lab{j}, t}, k, n, h, m, xs, gs) == Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs) : Cd.Step}, d)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# v is a constructor of the label j, and t follows its label
def case.view(+v: Cd.Val, +j: List<&2, Word(8n)>, +t: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, e: {R.K.view(v) == Some{R.Ctor{j, t}} : Maybe<&2, R.Ctor>}) ->
  {Cd.Step.case(v, k, n, h, m, xs, gs) == Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs) : Cd.Step}:
  Fd.view.use(v, j, t, w => {Cd.Step.case(w, k, n, h, m, xs, gs) == Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs) : Cd.Step}, e, q => d => case.live(q, j, t, k, n, h, m, xs, gs, d))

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
      K.some.none(R.Ctor, {Cd.Step.case(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, t}, k, n, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}, R.Ctor{j, t}, e)
    case Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{+j}, +t}:
      K.some.none(R.Ctor, {Cd.Step.case(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{j}, t}, k, n, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}, R.Ctor{j, t}, e)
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

def case.miss(-same: Bool, -vs: Maybe<&2, Cd.Val>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, e: {same == False{} : Bool}) -> {Cd.Step.case.if(same, vs, h, m, xs, gs) == Cd.Step.next{Cd.State{m, xs, gs}} : Cd.Step}:
  %Equal.sym(Bool, same, False{}, e) : {Cd.Step.case.if(_, vs, h, m, xs, gs) == Cd.Step.next{Cd.State{m, xs, gs}} : Cd.Step}
  {==}

def case.hit(-same: Bool, -vs: Maybe<&2, Cd.Val>, -ys: Cd.Val, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, e: {same == True{} : Bool}, a: R.Is(vs, ys)) ->
  {Cd.Step.case.if(same, vs, h, m, xs, gs) == Cd.Step.next{Cd.State{h, Cd.Val.append(xs, ys), gs}} : Cd.Step}:
  %Equal.sym(Bool, same, True{}, e) : {Cd.Step.case.if(_, vs, h, m, xs, gs) == Cd.Step.next{Cd.State{h, Cd.Val.append(xs, ys), gs}} : Cd.Step}
  %Equal.sym(Maybe<&2, Cd.Val>, vs, Some{ys}, a) : {Cd.Step.case.hit(_, h, xs, gs) == Cd.Step.next{Cd.State{h, Cd.Val.append(xs, ys), gs}} : Cd.Step}
  {==}

def case.other(-same: Bool, -vs: Maybe<&2, Cd.Val>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, e: {same == True{} : Bool}, a: {vs == None{} : Maybe<&2, Cd.Val>}) -> {Cd.Step.case.if(same, vs, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}:
  %Equal.sym(Bool, same, True{}, e) : {Cd.Step.case.if(_, vs, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}
  %Equal.sym(Maybe<&2, Cd.Val>, vs, None{}, a) : {Cd.Step.case.hit(_, h, xs, gs) == Cd.Step.stuck{} : Cd.Step}
  {==}

# The way that the case goes
# --------------------------

# v is a constructor of the label j with the fields ys. The label is the one of the case, or not
def step.miss(+v: Cd.Val, +j: List<&2, Word(8n)>, -l: Nat, -ys: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, w: R.View(v, j, l, ys), e: {Sd.Name.is_eq(j, k) == False{} : Bool}) ->
  {Cd.Step.case(v, k, n, h, m, xs, gs) == Cd.Step.next{Cd.State{m, xs, gs}} : Cd.Step}:
  (+t, (a, _)) = w
  Equal.trans(Cd.Step, Cd.Step.case(v, k, n, h, m, xs, gs), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs), Cd.Step.next{Cd.State{m, xs, gs}}, case.view(v, j, t, k, n, h, m, xs, gs, a),
    case.miss(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs, e))

# it is, and the case takes l fields
def step.hit(+v: Cd.Val, +j: List<&2, Word(8n)>, +l: Nat, -ys: Cd.Val, +k: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, w: R.View(v, j, l, ys), e: {Sd.Name.is_eq(j, k) == True{} : Bool}) ->
  {Cd.Step.case(v, k, l, h, m, xs, gs) == Cd.Step.next{Cd.State{h, Cd.Val.append(xs, ys), gs}} : Cd.Step}:
  (+t, (a, b)) = w
  Equal.trans(Cd.Step, Cd.Step.case(v, k, l, h, m, xs, gs), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(l, t), h, m, xs, gs), Cd.Step.next{Cd.State{h, Cd.Val.append(xs, ys), gs}}, case.view(v, j, t, k, l, h, m, xs, gs, a),
    case.hit(Sd.Name.is_eq(j, k), Cd.Val.fields(l, t), ys, h, m, xs, gs, e, b))

# another number of fields is none of a value that has l fields
def fields.not(r: Maybe<&2, Cd.Val>, +n: Nat, +l: Nat, +t: Cd.Val, +ys: Cd.Val, b: R.Is(Cd.Val.fields(l, t), ys), d: {Nat.is_eq(l, n) == False{} : Bool}, e: {Cd.Val.fields(n, t) == r : Maybe<&2, Cd.Val>}) -> {r == None{} : Maybe<&2, Cd.Val>}:
  match r:
    case None{}:
      {==}
    case Some{+zs}:
      K.ft({Some{zs} == None{} : Maybe<&2, Cd.Val>}, Equal.trans(Bool, True{}, Nat.is_eq(l, n), False{}, Equal.sym(Bool, Nat.is_eq(l, n), True{}, (%S.fields.one(l, n, t, ys, zs, b, e) : R.True(Nat.is_eq(l, _)); Nu.nat.same(l))), d))

# it is, but the case takes n fields, which are not l
def step.other(+v: Cd.Val, +j: List<&2, Word(8n)>, +l: Nat, +ys: Cd.Val, +k: List<&2, Word(8n)>, +n: Nat, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, w: R.View(v, j, l, ys), e: {Sd.Name.is_eq(j, k) == True{} : Bool}, d: {Nat.is_eq(l, n) == False{} : Bool}) ->
  {Cd.Step.case(v, k, n, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}:
  (+t, (a, b)) = w
  Equal.trans(Cd.Step, Cd.Step.case(v, k, n, h, m, xs, gs), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs), Cd.Step.stuck{}, case.view(v, j, t, k, n, h, m, xs, gs, a),
    case.other(Sd.Name.is_eq(j, k), Cd.Val.fields(n, t), h, m, xs, gs, e, fields.not(Cd.Val.fields(n, t), n, l, t, ys, b, d, {==})))

# The step of a mat
# -----------------

def mat.hit(+v: Cd.Val, +j: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, a: {v == Cd.Val.lab{j} : Cd.Val}, e: {Sd.Name.is_eq(j, k) == True{} : Bool}) -> {Cd.Step.mat(v, k, h, m, xs, gs) == Cd.Step.next{Cd.State{h, xs, gs}} : Cd.Step}:
  %Equal.sym(Cd.Val, v, Cd.Val.lab{j}, a) : {Cd.Step.mat(_, k, h, m, xs, gs) == Cd.Step.next{Cd.State{h, xs, gs}} : Cd.Step}
  %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, e) : {Cd.Step.pick(_, h, m, xs, gs) == Cd.Step.next{Cd.State{h, xs, gs}} : Cd.Step}
  {==}

def mat.miss(+v: Cd.Val, +j: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, a: {v == Cd.Val.lab{j} : Cd.Val}, e: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Cd.Step.mat(v, k, h, m, xs, gs) == Cd.Step.next{Cd.State{m, xs, gs}} : Cd.Step}:
  %Equal.sym(Cd.Val, v, Cd.Val.lab{j}, a) : {Cd.Step.mat(_, k, h, m, xs, gs) == Cd.Step.next{Cd.State{m, xs, gs}} : Cd.Step}
  %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, e) : {Cd.Step.pick(_, h, m, xs, gs) == Cd.Step.next{Cd.State{m, xs, gs}} : Cd.Step}
  {==}

def mat.none(v: Cd.Val, -k: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, e: {No.Val.is_lab(v) == False{} : Bool}) -> {Cd.Step.mat(v, k, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}:
  match v:
    case Cd.Val.lab{+j}:
      K.ft({Cd.Step.mat(Cd.Val.lab{j}, k, h, m, xs, gs) == Cd.Step.stuck{} : Cd.Step}, e)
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
