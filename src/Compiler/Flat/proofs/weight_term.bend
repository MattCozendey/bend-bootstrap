# flat: the claims of weight_place.bend hold for every term
# =========================================================
#
# By induction over the term, from the laws of weight_spec.bend: one for each constructor.

import Base
import ../../Select/impl.bend as Sl
import ../../Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ../../Face/impl.bend as Fc
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_lam.bend as La
# the proofs of the laws that are used here
import ./weight_arg.bend as Q1
import ./weight_mat.bend as Q2
import ./weight_unit.bend as Q3
import ./weight_prj.bend as Q4
import ./weight_one.bend as Q5
import ./weight_two.bend as Q6
import ./weight_let.bend as Q7
import ./weight_tup.bend as Q8
import ./weight_lift.bend as Q9
import ./weight_run.bend as Q10

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Shapes
# ------

# how many fields the body of the λ t takes
def Field.of(t: Bk.Term) -> Maybe<&2, Nat>:
  match t:
    case Bk.Term.Lam{_, b}:
      Nv.Mat.fields(b)
    case _:
      None{}

# t can stand where the arguments ds wait: fields of a constructor wait only for the case that
# takes them
def Shape(t: Bk.Term, ds: List<&2, Nv.Pend>) -> Data:
  match ds:
    case Con{Nv.Pend.fields{n, _}, rest}:
      K.P2({Nv.Mat.fields(t) == Some{n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(rest)))
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.fields{n, _}, rest}}:
      K.P2({Field.of(t) == Some{n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(rest)))
    case ds0:
      Pc.Ok(Pc.Pends.ok(ds0))

# how many fields wait
def Fields.num(ds: List<&2, Nv.Pend>) -> Nat:
  match ds:
    case Con{Nv.Pend.fields{n, _}, _}:
      n
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.fields{n, _}, _}}:
      n
    case _:
      0n

# Arguments
# ---------

def Flags.count(r: Maybe<&2, List<&2, Bool>>) -> Nat:
  match r:
    case Some{ds}:
      List.length(&2, Bool, ds)
    case None{}:
      0n

# how many arguments the term t takes on its shortest path
def count(t: Bk.Term) -> Nat:
  Flags.count(Fc.Term.flags(t))

def eq.refl(n: Nat) -> Pc.Ok(Nat.is_eq(n, n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      eq.refl(p)

def and.both(a: Bool, b: Bool, h: Pc.Ok(a), g: Pc.Ok(b)) -> Pc.Ok(a && b):
  K.and.i(a, b, h, g)

def pend.args(ds: List<&2, Nv.Pend>, h: Pc.Ok(Pc.Pends.ok(ds))) -> Pc.Ok(Pc.Args.ok(Nv.Pend.args(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{head, tail}:
      match head:
        case Nv.Pend.arg{t}:
          h
        case Nv.Pend.two{t1}:
          h
        case Nv.Pend.field{t2}:
          h
        case Nv.Pend.fields{n, t3}:
          h

def count.lam(d: Bool, r: Maybe<&2, List<&2, Bool>>) -> {Nat.is_le(Flags.count(Fc.Flags.lam(d, r)), 1n+Flags.count(r)) == True{} : Bool}:
  match r:
    case None{}:
      {==}
    case Some{value}:
      K.le.refl(List.length(&2, Bool, value))

def count.app(r: Maybe<&2, List<&2, Bool>>) -> {Nat.is_le(Flags.count(Fc.Flags.app(r)), Flags.count(r)) == True{} : Bool}:
  match r:
    case None{}:
      {==}
    case Some{value}:
      match value:
        case Nil{}:
          {==}
        case Con{head, tail}:
          +tail = tail
          K.le.succ(List.length(&2, Bool, tail), List.length(&2, Bool, tail), K.le.refl(List.length(&2, Bool, tail)))

def flags.min(a: List<&2, Bool>, b: List<&2, Bool>) -> {Nat.is_le(List.length(&2, Bool, Fc.Flags.min(a, b)), List.length(&2, Bool, a)) == True{} : Bool}:
  match a b:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{_, +xs} Con{_, +ys}:
      flags.min(xs, ys)

def spine.lam(q: Bk.Quan, b: Nv.Out) -> {Pc.Out.spine(Nv.Lam.out(None{}, Nil{}, q, b)) == Nv.Spine.none{} : Nv.Spine}:
  match b:
    case Nv.Out{s, c, r, a, p}:
      {==}

def spine.prj(b: Nv.Out) -> {Pc.Out.spine(Nv.Prj.out(None{}, Nil{}, b)) == Nv.Spine.none{} : Nv.Spine}:
  match b:
    case Nv.Out{s, c, r, a, p}:
      {==}

def spine.ann(x: Nv.Out) -> {Pc.Out.spine(Nv.Ann.out(x)) == Nv.Spine.none{} : Nv.Spine}:
  match x:
    case Nv.Out{s, c, r, a, p}:
      {==}

def spine.min(x: Nv.Out, y: Nv.Out) -> {Pc.Out.spine(Nv.Min.out(x, y)) == Nv.Spine.none{} : Nv.Spine}:
  match x:
    case Nv.Out{s, c, r, a, p}:
      match y:
        case Nv.Out{s1, c1, r1, a1, p1}:
          {==}

def spine.rwt(x: Nv.Out, y: Nv.Out) -> {Pc.Out.spine(Nv.Rwt.out(x, y)) == Nv.Spine.none{} : Nv.Spine}:
  match x:
    case Nv.Out{s, c, r, a, p}:
      match y:
        case Nv.Out{s1, c1, r1, a1, p1}:
          {==}

def spine.var(i: Nat, t: Maybe<&2, Bool>) -> {Pc.Out.spine(Nv.Var.out(i, t)) == Nv.Spine.none{} : Nv.Spine}:
  match t:
    case None{}:
      {==}
    case Some{value}:
      match value:
        case False{}:
          {==}
        case True{}:
          {==}

def run.out(me: Pc.Me(), dead: Bool, ds: List<&2, Nv.Pend>, f: Nv.Out, x: Nv.Out) -> {Nv.App.out(me, Nv.Call.run{}, dead, ds, f, x) == Nv.Out.leaf(ds, me, Ws.Run.out(dead, f, x)) : Nv.Out}:
  match f:
    case Nv.Out{s, c, r, a, p}:
      match x:
        case Nv.Out{s1, c1, r1, a1, p1}:
          {==}
def size.three(t: Bk.Term) -> {Nat.is_le(3n, Pg.Form.size.term(t)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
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

def spine.mat(o: Nv.Mode, +k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out) -> {Pc.Out.spine(Nv.Mat.out(None{}, Nil{}, o, k, h, m)) == Nv.Spine.none{} : Nv.Spine}:
  match h:
    case Nv.Out{s, c, r, a, p}:
      match m:
        case Nv.Out{s1, c1, r1, a1, p1}:
          {==}

def spine.tup.of(v: Maybe<&2, Cd.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, +ca: Cd.Code, +ra: Cd.Code, +sb: List<&2, Bool>, +cb: Cd.Code, +rb: Cd.Code) -> {Pc.Out.spine(Nv.Tup.out.of(v, q, sa, ca, ra, sb, cb, rb)) == Nv.Spine.none{} : Nv.Spine}:
  match v:
    case None{}:
      {==}
    case Some{value}:
      {==}

def spine.let(q: Bk.Quan, x: Nv.Out, f: Nv.Out) -> {Pc.Out.spine(Nv.Let.out(q, x, f)) == Nv.Spine.none{} : Nv.Spine}:
  match q:
    case Bk.Quan.Q0{}:
      match x:
        case Nv.Out{s, c, r, a, p}:
          match f:
            case Nv.Out{s1, c1, r1, a1, p1}:
              match s1:
                case Nil{}:
                  {==}
                case Con{head, tail}:
                  match head:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
    case Bk.Quan.Q1{}:
      match x:
        case Nv.Out{s, c, r, a, p}:
          match f:
            case Nv.Out{s1, c1, r1, a1, p1}:
              {==}
    case Bk.Quan.Q2{}:
      match x:
        case Nv.Out{s, c, r, a, p}:
          match f:
            case Nv.Out{s1, c1, r1, a1, p1}:
              {==}

def spine.arg(dead: Bool, v: Maybe<&2, Nat>, t: Bool, f: Nv.Out, x: Nv.Out) -> {Pc.Out.spine(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Nil{}, f, x)) == Nv.Spine.none{} : Nv.Spine}:
  match f:
    case Nv.Out{s, c, r, a, p}:
      {==}

def fields.lam(d: Bool, m: Maybe<&2, Nat>, n: Nat, e: {Nv.Mat.fields.lam(d, m) == Some{1n+n} : Maybe<&2, Nat>}) -> {m == Some{n} : Maybe<&2, Nat>}:
  match d:
    case False{}:
      match m:
        case None{}:
          Empty.absurd({None{} == Some{n} : Maybe<&2, Nat>}, {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, Nat> -> Type}(_); Unit{}) : Empty})
        case Some{value}:
          (%{(%Equal.sym(Nat, 1n+value, 1n+n, K.some.inj(Nat, 1n+value, 1n+n, e)) : {\{Zero: Unit; \{Succ: f0 => {f0 == n : Nat}; \{}}} : Nat -> Type}(_); {==}) : {value == n : Nat}} : {Some{value} == Some{_} : Maybe<&2, Nat>}; {==})
    case True{}:
      Empty.absurd({m == Some{n} : Maybe<&2, Nat>}, {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, Nat> -> Type}(_); Unit{}) : Empty})

def lam.zero(d: Bool, m: Maybe<&2, Nat>, e: {Nv.Mat.fields.lam(d, m) == Some{0n} : Maybe<&2, Nat>}) -> {False{} == True{} : Bool}:
  match d:
    case False{}:
      match m:
        case None{}:
          Empty.absurd({False{} == True{} : Bool}, {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, Nat> -> Type}(_); Unit{}) : Empty})
        case Some{value}:
          Empty.absurd({False{} == True{} : Bool}, {(%K.some.inj(Nat, 1n+value, 0n, e) : {\{Zero: Empty; \{Succ: f0 => Unit; \{}}} : Nat -> Type}(_); Unit{}) : Empty})
    case True{}:
      Empty.absurd({False{} == True{} : Bool}, {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, Nat> -> Type}(_); Unit{}) : Empty})

def end.more(b: Bool, n: Nat, e: {Nv.Mat.fields.end(b) == Some{1n+n} : Maybe<&2, Nat>}) -> {False{} == True{} : Bool}:
  match b:
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, Nat> -> Type}(_); Unit{}) : Empty})
    case True{}:
      Empty.absurd({False{} == True{} : Bool}, {(%K.some.inj(Nat, 0n, 1n+n, e) : {\{Zero: Unit; \{Succ: f0 => Empty; \{}}} : Nat -> Type}(_); Unit{}) : Empty})

def none.some(n: Nat, e: {None{} == Some{n} : Maybe<&2, Nat>}) -> {False{} == True{} : Bool}:
  Empty.absurd({False{} == True{} : Bool}, {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, Nat> -> Type}(_); Unit{}) : Empty})

def shape.args(t: Bk.Term, r: List<&2, Nv.Pend>, h: Pc.Ok(Pc.Args.ok(r))) -> Shape(t, r):
  match r:
    case Nil{}:
      {==}
    case Con{head, tail}:
      match head:
        case Nv.Pend.arg{t1}:
          h
        case Nv.Pend.two{t2}:
          Empty.absurd(Shape(t, Nv.Pend.two{t2} <> tail), {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Nv.Pend.field{t3}:
          Empty.absurd(Shape(t, Nv.Pend.field{t3} <> tail), {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Nv.Pend.fields{n, t4}:
          Empty.absurd(Shape(t, Nv.Pend.fields{n, t4} <> tail), {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})

def path.sub(path: Bool, b: Bool, me: Pc.Me(), h: Pc.Ok(Ws.Path.ok(path, me))) -> Pc.Ok(Ws.Path.ok(path && b, me)):
  match path:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, Nv.Me.tree(me), True{}, h) :
        {Bool.or(Bool.not(b), _) == True{} : Bool}
      K.or.t(Bool.not(b))

def Is.cons(r: Maybe<&2, List<&2, Bool>>) -> Bool:
  match r:
    case Some{Con{_, _}}:
      True{}
    case _:
      False{}

def Is.some(r: Maybe<&2, List<&2, Bool>>) -> Bool:
  match r:
    case Some{_}:
      True{}
    case None{}:
      False{}

def pays.prj(path: Bool, r: Maybe<&2, List<&2, Bool>>) -> Pc.Ok(Ws.Prj.pays(path, path && Is.cons(r), Flags.count(r), Flags.count(Fc.Flags.prj(r)))):
  match path:
    case False{}:
      {==}
    case True{}:
      match r:
        case None{}:
          {==}
        case Some{value}:
          match value:
            case Nil{}:
              {==}
            case Con{head, tail}:
              match tail:
                case Nil{}:
                  {==}
                case Con{head1, tail1}:
                  +tail1 = tail1
                  K.lt.weak(List.length(&2, Bool, tail1), 1n+List.length(&2, Bool, tail1), K.le.lt(List.length(&2, Bool, tail1), 1n+List.length(&2, Bool, tail1), K.le.refl(1n+List.length(&2, Bool, tail1))))

def pays.mat(path: Bool, h: Maybe<&2, List<&2, Bool>>, m: Maybe<&2, List<&2, Bool>>) ->
  Pc.Ok(Ws.Mat.pays(path, path && Is.some(h), Flags.count(h), path && (Bool.not(Is.some(h)) && Is.cons(m)), Flags.count(m), Flags.count(Fc.Flags.mat(h, m)))):
  match path h m:
    case False{} _ _:
      {==}
    case True{} Some{+xs} Some{Con{_, +ys}}:
      flags.min(xs, ys)
    case True{} Some{+xs} Some{Nil{}}:
      K.le.of_zero(List.length(&2, Bool, xs))
    case True{} Some{+xs} None{}:
      K.le.refl(List.length(&2, Bool, xs))
    case True{} None{} Some{Con{_, +ys}}:
      K.le.refl(List.length(&2, Bool, ys))
    case True{} None{} Some{Nil{}}:
      {==}
    case True{} None{} None{}:
      {==}

def app.zero(r: Maybe<&2, List<&2, Bool>>, h: {Flags.count(r) == 0n : Nat}) -> {Flags.count(Fc.Flags.app(r)) == 0n : Nat}:
  match r:
    case Some{Nil{}}:
      {==}
    case Some{Con{_, +ds}}:
      K.zero.succ({List.length(&2, Bool, ds) == 0n : Nat}, List.length(&2, Bool, ds), Equal.sym(Nat, 1n+List.length(&2, Bool, ds), 0n, h))
    case None{}:
      {==}

def count.head(t: Bk.Term, e: {El.Term.takes(El.Term.head(t)) == False{} : Bool}) -> {count(t) == 0n : Nat}:
  match t:
    case Bk.Term.App{_, +f, Bk.Term.Var{_}}:
      app.zero(Fc.Term.flags(f), count.head(f, e))
    case Bk.Term.App{_, _, Bk.Term.Ref{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Ann{_, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Let{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Typ{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Min{_, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.All{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Lam{_, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.App{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Sig{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Tup{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Prj{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Enu{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Lab{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Mat{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Efq{}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Eql{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Rfl{}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Rwt{_, _, _}}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{+y0, +y1}:
      K.ff({count(Bk.Term.Lam{y0, y1}) == 0n : Nat}, Equal.sym(Bool, True{}, False{}, e))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{+y0}:
      K.ff({count(Bk.Term.Prj{y0}) == 0n : Nat}, Equal.sym(Bool, True{}, False{}, e))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({count(Bk.Term.Mat{y0, y1, y2}) == 0n : Nat}, Equal.sym(Bool, True{}, False{}, e))
    case Bk.Term.Efq{}:
      K.ff({count(Bk.Term.Efq{}) == 0n : Nat}, Equal.sym(Bool, True{}, False{}, e))
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}
# Claims
# ------

# the same claim with more bytes for the nodes, and for fewer arguments
def pay.le(path: Bool, z: Pc.Size, +i: Nat, +j: Nat, h: {Nat.is_le(i, j) == True{} : Bool}) -> {Nat.is_le(Pc.Path.pay(path, i, z), Pc.Path.pay(path, j, z)) == True{} : Bool}:
  match path z:
    case False{} _:
      {==}
    case True{} Pc.Size.small{}:
      Li.lin([i, j], [Li.Hy{278n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{278n, Li.Ex.v{0n}}, Li.Ex.mul{278n, Li.Ex.v{1n}}, {==}, (h, {==}))
    case True{} Pc.Size.mid{}:
      Li.lin([i, j], [Li.Hy{273n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{273n, Li.Ex.v{0n}}, Li.Ex.mul{273n, Li.Ex.v{1n}}, {==}, (h, {==}))
    case True{} Pc.Size.large{}:
      Li.lin([i, j], [Li.Hy{12n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.mul{12n, Li.Ex.v{0n}}, Li.Ex.mul{12n, Li.Ex.v{1n}}, {==}, (h, {==}))

def claim.fit(+ds: List<&2, Nv.Pend>, +me: Pc.Me(), +path: Bool, +n: Nat, +i: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +v: Nat, +z: Pc.Size, +hn: {Nat.is_le(i, n) == True{} : Bool}, +hw: {Nat.is_le(w, v) == True{} : Bool}, h: Pc.Claim(ds, me, path, n, s, c, w, z)) -> Pc.Claim(ds, me, path, i, s, c, v, z):
  +e => +p => +a => +k => +late => g =>
    +x = Pc.Path.pay(path, i, z)
    +y = Pc.Path.pay(path, n, z)
    +f = Pc.Fields.pay(ds, z)
    +u = Nat.add(Pc.Cost(c, z, Pc.Env.of(ds, me, e, p, a), k, late), Pc.Charge(s))
    +r = Pc.Pot(ds, me, path, s, z)
    Li.lin([y, f, u, w, r, x, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{4n}}, {==}, (h(e, p, a, k, late, g), (pay.le(path, z, i, n, hn), (hw, {==}))))

def low.fit(+raw: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +v: Nat, +z: Pc.Size, +hw: {Nat.is_le(w, v) == True{} : Bool}, h: Pc.Low(raw, s, c, w, z)) -> Pc.Low(raw, s, c, v, z):
  +e => +k => +late => i => j =>
    +u = Nat.add(Pc.Cost(c, z, [e], k, late), Pc.Charge(s))
    +r = Pc.Low.pot(raw, s, z)
    Li.lin([u, w, r, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{320n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (h(e, k, late, i, j), (hw, {==})))

def snd.up(-A: Data, +x: Nat, +w: Nat, +v: Nat, hw: {Nat.is_le(w, v) == True{} : Bool}, h: K.P2(A, {Nat.is_le(x, w) == True{} : Bool})) -> K.P2(A, {Nat.is_le(x, v) == True{} : Bool}):
  (a, b) = h
  (a, K.le.trans(x, w, v, b, hw))

def listed.fit(+p: Nv.Spine, +s: List<&2, Bool>, +a: Cd.Code, +w: Nat, +v: Nat, +z: Pc.Size, +hw: {Nat.is_le(w, v) == True{} : Bool}, h: Pc.Listed(p, s, a, w, z)) -> Pc.Listed(p, s, a, v, z):
  c => +e => +k => +late => i => j =>
    snd.up(Pc.Spine.free(p, s), Nat.add(Nat.mul(150n, Pc.Spine.args(p)), Nat.add(Pc.Cost(a, z, [e], k, late), Pc.Charge(s))), w, v, hw, h(c, e, k, late, i, j))

def no.true(-A: Type, h: Pc.Ok(False{})) -> A:
  Empty.absurd(A, K.ff(Empty, h))

# a term that is no call has no list of arguments
def no.list(p: Nv.Spine, +s: List<&2, Bool>, +a: Cd.Code, +w: Nat, +z: Pc.Size, h: {p == Nv.Spine.none{} : Nv.Spine}) -> Pc.Listed(p, s, a, w, z):
  %Equal.sym(Nv.Spine, p, Nv.Spine.none{}, h) : Pc.Listed(_, s, a, w, z)
  c => no.true(@+e: By.Know -> @+k: Nat -> @+late: Bool -> Pc.Is.env(s, e, z) -> Pc.State(k, late, z) -> K.P2(Pc.Ok(True{}), {Nat.is_le(Nat.add(0n, Nat.add(Pc.Cost(a, z, [e], k, late), Pc.Charge(s))), w) == True{} : Bool}), c)

# a term that takes no argument, in any place
def low.claim(+ds: List<&2, Nv.Pend>, +me: Pc.Me(), path: Bool, +raw: Bool, +o: Nv.Out, +w: Nat, +z: Pc.Size, pends: Pc.Ok(Pc.Pends.ok(ds)), tree: Pc.Ok(Ws.Path.ok(path, me)), own: Pc.Low(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, z), low: Pc.Low(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, z)) ->
  Pc.Claim(ds, me, path, 0n, Pc.Out.needs(Nv.Out.leaf(ds, me, o)), Pc.Out.of(raw, Nv.Out.leaf(ds, me, o)), w, z):
  match path:
    case False{}:
      Ws.lift(z, ds, me, raw, o, w, pends, own, low)
    case True{}:
      Ws.none(z, ds, me, Pc.Out.needs(Nv.Out.leaf(ds, me, o)), Pc.Out.of(raw, Nv.Out.leaf(ds, me, o)), w, tree, Ws.lift(z, ds, me, raw, o, w, pends, own, low))

# Shapes of the parts
# -------------------

def shape.plain(t: Bk.Term, ds: List<&2, Nv.Pend>, hm: {Nv.Mat.fields(t) == None{} : Maybe<&2, Nat>}, hf: {Field.of(t) == None{} : Maybe<&2, Nat>}, h: Shape(t, ds)) -> Pc.Ok(Pc.Pends.ok(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{Nv.Pend.arg{_}, _}:
      h
    case Con{Nv.Pend.two{_}, _}:
      h
    case Con{Nv.Pend.fields{+n, _}, +r}:
      (a, _) = h
      none.some(n, Equal.trans(Maybe<&2, Nat>, None{}, Nv.Mat.fields(t), Some{n}, Equal.sym(Maybe<&2, Nat>, Nv.Mat.fields(t), None{}, hm), a))
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.fields{+n, _}, +r}}:
      (a, _) = h
      none.some(n, Equal.trans(Maybe<&2, Nat>, None{}, Field.of(t), Some{n}, Equal.sym(Maybe<&2, Nat>, Field.of(t), None{}, hf), a))
    case Con{Nv.Pend.field{_}, Nil{}}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.arg{_}, _}}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.two{_}, _}}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.field{_}, _}}:
      h

def shape.lam(+q: Bk.Quan, +b: Bk.Term, ds: List<&2, Nv.Pend>, h: Shape(Bk.Term.Lam{q, b}, ds)) -> Shape(b, Nv.Lam.rest(Nv.Pend.some(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Nv.Pend.arg{_}, +r}:
      shape.args(b, r, h)
    case Con{Nv.Pend.two{_}, _}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.fields{_, _}, _}}:
      h
    case Con{Nv.Pend.fields{+n, _}, +r}:
      (a, _) = h
      K.ff(Shape(b, r), none.some(n, a))
    case Con{Nv.Pend.field{_}, Nil{}}:
      {==}
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.arg{+u}, +r}}:
      K.ff(Shape(b, Con{Nv.Pend.arg{u}, r}), h)
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.two{+u}, +r}}:
      K.ff(Shape(b, Con{Nv.Pend.two{u}, r}), h)
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.field{+u}, +r}}:
      K.ff(Shape(b, Con{Nv.Pend.field{u}, r}), h)

# the λ under a pair that takes fields
def prj.fields(h: Bk.Term, +n: Nat, e: {Nv.Mat.fields(Bk.Term.Prj{h}) == Some{1n+n} : Maybe<&2, Nat>}) -> {Field.of(h) == Some{n} : Maybe<&2, Nat>}:
  match h:
    case Bk.Term.Lam{+q, +b}:
      fields.lam(Cd.Quan.is_dead(q), Nv.Mat.fields(b), n, e)
    case Bk.Term.Var{_}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Ref{_}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Ann{_, _}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Let{_, _, _}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Typ{_}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Min{_, _}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.All{_, _, _}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.App{_, _, _}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Sig{_, _, _}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Tup{_, _, _}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Prj{_}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Enu{_}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Lab{_}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Mat{_, _, _}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Efq{}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Eql{_, _, _}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Rfl{}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))
    case Bk.Term.Rwt{_, _, _}:
      K.ff({None{} == Some{n} : Maybe<&2, Nat>}, none.some(1n+n, e))

def prj.zero(h: Bk.Term, e: {Nv.Mat.fields(Bk.Term.Prj{h}) == Some{0n} : Maybe<&2, Nat>}) -> {False{} == True{} : Bool}:
  match h:
    case Bk.Term.Lam{+q, +b}:
      lam.zero(Cd.Quan.is_dead(q), Nv.Mat.fields(b), e)
    case Bk.Term.Var{_}:
      none.some(0n, e)
    case Bk.Term.Ref{_}:
      none.some(0n, e)
    case Bk.Term.Ann{_, _}:
      none.some(0n, e)
    case Bk.Term.Let{_, _, _}:
      none.some(0n, e)
    case Bk.Term.Typ{_}:
      none.some(0n, e)
    case Bk.Term.Min{_, _}:
      none.some(0n, e)
    case Bk.Term.All{_, _, _}:
      none.some(0n, e)
    case Bk.Term.App{_, _, _}:
      none.some(0n, e)
    case Bk.Term.Sig{_, _, _}:
      none.some(0n, e)
    case Bk.Term.Tup{_, _, _}:
      none.some(0n, e)
    case Bk.Term.Prj{_}:
      none.some(0n, e)
    case Bk.Term.Enu{_}:
      none.some(0n, e)
    case Bk.Term.Lab{_}:
      none.some(0n, e)
    case Bk.Term.Mat{_, _, _}:
      none.some(0n, e)
    case Bk.Term.Efq{}:
      none.some(0n, e)
    case Bk.Term.Eql{_, _, _}:
      none.some(0n, e)
    case Bk.Term.Rfl{}:
      none.some(0n, e)
    case Bk.Term.Rwt{_, _, _}:
      none.some(0n, e)

def mat.more(+k: List<&2, Word(8n)>, +h: Bk.Term, m: Bk.Term, +n: Nat, e: {Nv.Mat.fields(Bk.Term.Mat{k, h, m}) == Some{1n+n} : Maybe<&2, Nat>}) -> {False{} == True{} : Bool}:
  match m:
    case Bk.Term.Efq{}:
      end.more(Sd.Name.is_eq(k, Cd.Name.unit()), n, e)
    case Bk.Term.Var{_}:
      none.some(1n+n, e)
    case Bk.Term.Ref{_}:
      none.some(1n+n, e)
    case Bk.Term.Ann{_, _}:
      none.some(1n+n, e)
    case Bk.Term.Let{_, _, _}:
      none.some(1n+n, e)
    case Bk.Term.Typ{_}:
      none.some(1n+n, e)
    case Bk.Term.Min{_, _}:
      none.some(1n+n, e)
    case Bk.Term.All{_, _, _}:
      none.some(1n+n, e)
    case Bk.Term.Lam{_, _}:
      none.some(1n+n, e)
    case Bk.Term.App{_, _, _}:
      none.some(1n+n, e)
    case Bk.Term.Sig{_, _, _}:
      none.some(1n+n, e)
    case Bk.Term.Tup{_, _, _}:
      none.some(1n+n, e)
    case Bk.Term.Prj{_}:
      none.some(1n+n, e)
    case Bk.Term.Enu{_}:
      none.some(1n+n, e)
    case Bk.Term.Lab{_}:
      none.some(1n+n, e)
    case Bk.Term.Mat{_, _, _}:
      none.some(1n+n, e)
    case Bk.Term.Eql{_, _, _}:
      none.some(1n+n, e)
    case Bk.Term.Rfl{}:
      none.some(1n+n, e)
    case Bk.Term.Rwt{_, _, _}:
      none.some(1n+n, e)

def shape.prj(+h: Bk.Term, ds: List<&2, Nv.Pend>, g: Shape(Bk.Term.Prj{h}, ds)) -> Shape(h, Nv.Prj.rest(Nv.Pend.some(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Nv.Pend.arg{_}, _}:
      g
    case Con{Nv.Pend.two{_}, _}:
      g
    case Con{Nv.Pend.fields{1n+(+n), _}, _}:
      (a, b) = g
      (prj.fields(h, n, a), b)
    case Con{Nv.Pend.fields{0n, _}, _}:
      {==}
    case Con{Nv.Pend.field{_}, _}:
      {==}

# the bytes that the nodes of a term may take
def least(+t: Bk.Term) -> {Nat.is_le(192n, Pc.Room(t)) == True{} : Bool}:
  +n = Pg.Form.size.term(t)
  Li.lin([n], [Li.Hy{64n, Li.Ex.k{3n}, Li.Ex.v{0n}}], Li.Ex.k{192n}, Li.Ex.mul{64n, Li.Ex.v{0n}}, {==}, (size.three(t), {==}))

# The sums of the cases below have numbers like 576, and the Lean kernel compares two such sums
# one unit at a time when they are not the same text. So here the number k is a variable, and a
# case only gives its sum x and its term t with their texts.

def room.fit(+k: Nat, +env: List<&2, Nat>, +l: Li.Ex, +r: Li.Ex, +x: Nat, +t: Bk.Term, el: {Li.ev(l, env) == x : Nat}, er: {Li.ev(r, env) == Pg.Form.size.term(t) : Nat}, h: {Nat.is_le(Li.ev(Li.Ex.add{Li.Ex.k{k}, l}, env), Li.ev(Li.Ex.mul{64n, r}, env)) == True{} : Bool}) -> {Nat.is_le(Nat.add(k, x), Pc.Room(t)) == True{} : Bool}:
  %el : {Nat.is_le(Nat.add(k, _), Pc.Room(t)) == True{} : Bool}
  %er : {Nat.is_le(Nat.add(k, Li.ev(l, env)), Nat.mul(64n, _)) == True{} : Bool}
  h

def room.num(+k: Nat, +env: List<&2, Nat>, +r: Li.Ex, +t: Bk.Term, er: {Li.ev(r, env) == Pg.Form.size.term(t) : Nat}, h: {Nat.is_le(Li.ev(Li.Ex.k{k}, env), Li.ev(Li.Ex.mul{64n, r}, env)) == True{} : Bool}) -> {Nat.is_le(k, Pc.Room(t)) == True{} : Bool}:
  %er : {Nat.is_le(k, Nat.mul(64n, _)) == True{} : Bool}
  h

def times.is(+b: Nat, +i: Nat) -> {Li.ev(Li.Ex.mul{b, Li.Ex.v{0n}}, [i]) == Nat.mul(b, i) : Nat}:
  {==}

# the sum of each case
def sum.var(+i: Nat) -> {Nat.is_le(Nat.add(448n, Nat.mul(256n, i)), Pc.Room(Bk.Term.Var{i})) == True{} : Bool}:
  room.fit(448n, [i], Li.Ex.mul{256n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}}, Nat.mul(256n, i), Bk.Term.Var{i}, times.is(256n, i), {==}, Li.lin([i], Nil{}, Li.Ex.add{Li.Ex.k{448n}, Li.Ex.mul{256n, Li.Ex.v{0n}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}}}, {==}, {==}))

def sum.ref(+k: List<&2, Word(8n)>) -> {Nat.is_le(448n, Pc.Room(Bk.Term.Ref{k})) == True{} : Bool}:
  room.num(448n, [List.length(&2, Word(8n), k)], Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{0n}}}}, Bk.Term.Ref{k}, {==}, Li.lin([List.length(&2, Word(8n), k)], Nil{}, Li.Ex.k{448n}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{0n}}}}}, {==}, {==}))

def sum.ann(+x: Bk.Term, +T: Bk.Term) -> {Nat.is_le(Nat.add(512n, Pc.Room(x)), Pc.Room(Bk.Term.Ann{x, T})) == True{} : Bool}:
  room.fit(512n, [Pg.Form.size.term(T), Pg.Form.size.term(x)], Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, Pc.Room(x), Bk.Term.Ann{x, T}, {==}, {==}, Li.lin([Pg.Form.size.term(T), Pg.Form.size.term(x)], [Li.Hy{64n, Li.Ex.k{3n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{512n}, Li.Ex.mul{64n, Li.Ex.v{1n}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}}, {==}, (size.three(T), {==})))

def sum.let(+q: Bk.Quan, +v: Bk.Term, +f: Bk.Term) -> {Nat.is_le(Nat.add(576n, Nat.add(Pc.Room(v), Pc.Room(f))), Pc.Room(Bk.Term.Let{q, v, f})) == True{} : Bool}:
  room.fit(576n, [Pg.Form.size.term(v), Pg.Form.size.term(f)], Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.mul{64n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Nat.add(Pc.Room(v), Pc.Room(f)), Bk.Term.Let{q, v, f}, {==}, {==}, Li.lin([Pg.Form.size.term(v), Pg.Form.size.term(f)], Nil{}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.mul{64n, Li.Ex.v{1n}}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, {==}, {==}))

def sum.min(+x: Bk.Term, +y: Bk.Term) -> {Nat.is_le(Nat.add(320n, Nat.add(Pc.Room(x), Pc.Room(y))), Pc.Room(Bk.Term.Min{x, y})) == True{} : Bool}:
  room.fit(320n, [Pg.Form.size.term(x), Pg.Form.size.term(y)], Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.mul{64n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Nat.add(Pc.Room(x), Pc.Room(y)), Bk.Term.Min{x, y}, {==}, {==}, Li.lin([Pg.Form.size.term(x), Pg.Form.size.term(y)], Nil{}, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.mul{64n, Li.Ex.v{1n}}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, {==}, {==}))

def sum.tup(+q: Bk.Quan, +x: Bk.Term, +y: Bk.Term) -> {Nat.is_le(Nat.add(576n, Nat.add(Pc.Room(x), Pc.Room(y))), Pc.Room(Bk.Term.Tup{q, x, y})) == True{} : Bool}:
  room.fit(576n, [Pg.Form.size.term(x), Pg.Form.size.term(y)], Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.mul{64n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Nat.add(Pc.Room(x), Pc.Room(y)), Bk.Term.Tup{q, x, y}, {==}, {==}, Li.lin([Pg.Form.size.term(x), Pg.Form.size.term(y)], Nil{}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.mul{64n, Li.Ex.v{1n}}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, {==}, {==}))

def sum.rwt(+x: Bk.Term, +T: Bk.Term, +y: Bk.Term) -> {Nat.is_le(Nat.add(576n, Nat.add(Pc.Room(x), Pc.Room(y))), Pc.Room(Bk.Term.Rwt{x, T, y})) == True{} : Bool}:
  room.fit(576n, [Pg.Form.size.term(T), Pg.Form.size.term(x), Pg.Form.size.term(y)], Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.mul{64n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}}, Nat.add(Pc.Room(x), Pc.Room(y)), Bk.Term.Rwt{x, T, y}, {==}, {==}, Li.lin([Pg.Form.size.term(T), Pg.Form.size.term(x), Pg.Form.size.term(y)], [Li.Hy{64n, Li.Ex.k{3n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.mul{64n, Li.Ex.v{2n}}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}}}, {==}, (size.three(T), {==})))

def sum.lam(+q: Bk.Quan, +b: Bk.Term) -> {Nat.is_le(Nat.add(512n, Pc.Room(b)), Pc.Room(Bk.Term.Lam{q, b})) == True{} : Bool}:
  room.fit(512n, [Pg.Form.size.term(b)], Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, Pc.Room(b), Bk.Term.Lam{q, b}, {==}, {==}, Li.lin([Pg.Form.size.term(b)], Nil{}, Li.Ex.add{Li.Ex.k{512n}, Li.Ex.mul{64n, Li.Ex.v{0n}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}}, {==}, {==}))

def sum.prj(+h: Bk.Term) -> {Nat.is_le(Nat.add(256n, Pc.Room(h)), Pc.Room(Bk.Term.Prj{h})) == True{} : Bool}:
  room.fit(256n, [Pg.Form.size.term(h)], Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}, Pc.Room(h), Bk.Term.Prj{h}, {==}, {==}, Li.lin([Pg.Form.size.term(h)], Nil{}, Li.Ex.add{Li.Ex.k{256n}, Li.Ex.mul{64n, Li.Ex.v{0n}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}, {==}, {==}))

# the name of an array has 5 bytes
def name.leaf(b: Bool, c: Bool, +k: List<&2, Word(8n)>, +e1: {Nm.Name.same(k, Sl.Name.leaf()) == b : Bool}, +e2: {Nm.Name.same(k, Sl.Name.node()) == c : Bool}) -> {Nat.is_le(By.Tree.cost(Sl.Tree.or(Sl.Tree.if(b, Sl.Tree.leaf{}), Sl.Tree.if(c, Sl.Tree.node{}))), Nat.mul(64n, Nat.mul(72n, List.length(&2, Word(8n), k)))) == True{} : Bool}:
  match b c:
    case True{} _:
      %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.leaf(), Np.same.eq(k, Sl.Name.leaf(), e1)) : {Nat.is_le(1000n, Nat.mul(64n, Nat.mul(72n, List.length(&2, Word(8n), _)))) == True{} : Bool}
      {==}
    case False{} True{}:
      %Equal.sym(List<&2, Word(8n)>, k, Sl.Name.node(), Np.same.eq(k, Sl.Name.node(), e2)) : {Nat.is_le(1000n, Nat.mul(64n, Nat.mul(72n, List.length(&2, Word(8n), _)))) == True{} : Bool}
      {==}
    case False{} False{}:
      K.le.of_zero(Nat.mul(64n, Nat.mul(72n, List.length(&2, Word(8n), k))))

def name.most(+k: List<&2, Word(8n)>) -> {Nat.is_le(By.Tree.cost(Sl.Tree.named(k)), Nat.mul(64n, Nat.mul(72n, List.length(&2, Word(8n), k)))) == True{} : Bool}:
  name.leaf(Nm.Name.same(k, Sl.Name.leaf()), Nm.Name.same(k, Sl.Name.node()), k, {==}, {==})

def sum.mat(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term) -> {Nat.is_le(Nat.add(576n, Nat.add(Pc.Room(h), Nat.add(By.Tree.cost(Sl.Tree.named(k)), Pc.Room(m)))), Pc.Room(Bk.Term.Mat{k, h, m})) == True{} : Bool}:
  room.fit(576n, [Pg.Form.size.term(h), Pg.Form.size.term(m), List.length(&2, Word(8n), k), By.Tree.cost(Sl.Tree.named(k))], Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{64n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Nat.add(Pc.Room(h), Nat.add(By.Tree.cost(Sl.Tree.named(k)), Pc.Room(m))), Bk.Term.Mat{k, h, m}, {==}, {==}, Li.lin([Pg.Form.size.term(h), Pg.Form.size.term(m), List.length(&2, Word(8n), k), By.Tree.cost(Sl.Tree.named(k))], [Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.mul{64n, Li.Ex.mul{72n, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{64n, Li.Ex.v{1n}}}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, {==}, (name.most(k), {==})))

def sum.none(+k: List<&2, Word(8n)>, +h: Bk.Term) -> {Nat.is_le(Nat.add(576n, Pc.Room(h)), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Efq{}})) == True{} : Bool}:
  room.fit(576n, [Pg.Form.size.term(h), List.length(&2, Word(8n), k)], Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{3n}}}}, Pc.Room(h), Bk.Term.Mat{k, h, Bk.Term.Efq{}}, {==}, {==}, Li.lin([Pg.Form.size.term(h), List.length(&2, Word(8n), k)], Nil{}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.mul{64n, Li.Ex.v{0n}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{3n}}}}}, {==}, {==}))

# Applications
# ------------

# what the caller knows of the head of t is right
def Hd.ok(hd: Maybe<&2, Bool>, t: Bk.Term) -> Data:
  match hd:
    case Some{b}:
      {b == El.Term.takes(El.Term.head(t)) : Bool}
    case None{}:
      Pc.Ok(True{})

def head.takes(hd: Maybe<&2, Bool>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, h: Hd.ok(hd, Bk.Term.App{q, f, x})) -> {Nv.Head.takes(hd, f) == El.Term.takes(El.Term.head(f)) : Bool}:
  match hd:
    case Some{_}:
      h
    case None{}:
      {==}

# only a variable is given to a case tree at once
def Mode.ok(o: Nv.Call, x: Bk.Term) -> Data:
  match o x:
    case Nv.Call.run{} _:
      Pc.Ok(True{})
    case Nv.Call.arg{v, _} Bk.Term.Var{i}:
      Pc.Ok(Ws.Var.is(v, i))
    case Nv.Call.arg{_, _} _:
      Pc.Ok(False{})

def mode.var(raw_ok: Bool, +i: Nat, t: Maybe<&2, Bool>) -> Mode.ok(Nv.Call.mode.var(raw_ok, i, t), Bk.Term.Var{i}):
  match raw_ok t:
    case _ Some{False{}}:
      eq.refl(i)
    case True{} Some{True{}}:
      eq.refl(i)
    case False{} Some{True{}}:
      {==}
    case True{} None{}:
      {==}
    case False{} None{}:
      {==}

def mode.ok(takes: Bool, +raw_ok: Bool, x: Bk.Term, +tn: List<&2, Bool>) -> Mode.ok(Nv.Call.mode(takes, raw_ok, x, tn), x):
  match takes x:
    case True{} Bk.Term.Var{+i}:
      mode.var(raw_ok, i, List.get(&2, Bool, tn, i))
    case False{} Bk.Term.Var{_}:
      {==}
    case True{} Bk.Term.Ref{_}:
      {==}
    case False{} Bk.Term.Ref{_}:
      {==}
    case True{} Bk.Term.Ann{_, _}:
      {==}
    case False{} Bk.Term.Ann{_, _}:
      {==}
    case True{} Bk.Term.Let{_, _, _}:
      {==}
    case False{} Bk.Term.Let{_, _, _}:
      {==}
    case True{} Bk.Term.Typ{_}:
      {==}
    case False{} Bk.Term.Typ{_}:
      {==}
    case True{} Bk.Term.Min{_, _}:
      {==}
    case False{} Bk.Term.Min{_, _}:
      {==}
    case True{} Bk.Term.All{_, _, _}:
      {==}
    case False{} Bk.Term.All{_, _, _}:
      {==}
    case True{} Bk.Term.Lam{_, _}:
      {==}
    case False{} Bk.Term.Lam{_, _}:
      {==}
    case True{} Bk.Term.App{_, _, _}:
      {==}
    case False{} Bk.Term.App{_, _, _}:
      {==}
    case True{} Bk.Term.Sig{_, _, _}:
      {==}
    case False{} Bk.Term.Sig{_, _, _}:
      {==}
    case True{} Bk.Term.Tup{_, _, _}:
      {==}
    case False{} Bk.Term.Tup{_, _, _}:
      {==}
    case True{} Bk.Term.Prj{_}:
      {==}
    case False{} Bk.Term.Prj{_}:
      {==}
    case True{} Bk.Term.Enu{_}:
      {==}
    case False{} Bk.Term.Enu{_}:
      {==}
    case True{} Bk.Term.Lab{_}:
      {==}
    case False{} Bk.Term.Lab{_}:
      {==}
    case True{} Bk.Term.Mat{_, _, _}:
      {==}
    case False{} Bk.Term.Mat{_, _, _}:
      {==}
    case True{} Bk.Term.Efq{}:
      {==}
    case False{} Bk.Term.Efq{}:
      {==}
    case True{} Bk.Term.Eql{_, _, _}:
      {==}
    case False{} Bk.Term.Eql{_, _, _}:
      {==}
    case True{} Bk.Term.Rfl{}:
      {==}
    case False{} Bk.Term.Rfl{}:
      {==}
    case True{} Bk.Term.Rwt{_, _, _}:
      {==}
    case False{} Bk.Term.Rwt{_, _, _}:
      {==}

# on the path, a term that runs its parts first takes no argument
def Zero(path: Bool, o: Nv.Call, n: Nat) -> Data:
  match path o:
    case True{} Nv.Call.run{}:
      {n == 0n : Nat}
    case _ _:
      Pc.Ok(True{})

def zero.var(+i: Nat, t: Maybe<&2, Bool>, +n: Nat) -> Zero(True{}, Nv.Call.mode.var(True{}, i, t), n):
  match t:
    case Some{False{}}:
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

def mode.zero(path: Bool, takes: Bool, me: Pc.Me(), x: Bk.Term, +dead: Bool, +q: Bk.Quan, +f: Bk.Term, +tn: List<&2, Bool>, tree: Pc.Ok(Ws.Path.ok(path, me)), h: {takes == El.Term.takes(El.Term.head(f)) : Bool}) ->
  Zero(path, Nv.Call.mode(takes, Bool.or(Nv.Me.tree(me), dead), x, tn), count(Bk.Term.App{q, f, x})):
  match path takes me x:
    case False{} +a +b +c:
      {==}
    case True{} +a None{} +c:
      K.ff(Zero(True{}, Nv.Call.mode(a, dead, c, tn), count(Bk.Term.App{q, f, c})), tree)
    case True{} True{} Some{_} Bk.Term.Var{+i}:
      zero.var(i, List.get(&2, Bool, tn, i), count(Bk.Term.App{q, f, Bk.Term.Var{i}}))
    case True{} False{} Some{_} Bk.Term.Var{+i}:
      app.zero(Fc.Term.flags(f), count.head(f, Equal.sym(Bool, False{}, El.Term.takes(El.Term.head(f)), h)))
    case True{} True{} Some{_} Bk.Term.Ref{_}:
      {==}
    case True{} False{} Some{_} Bk.Term.Ref{_}:
      {==}
    case True{} True{} Some{_} Bk.Term.Ann{_, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.Ann{_, _}:
      {==}
    case True{} True{} Some{_} Bk.Term.Let{_, _, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.Let{_, _, _}:
      {==}
    case True{} True{} Some{_} Bk.Term.Typ{_}:
      {==}
    case True{} False{} Some{_} Bk.Term.Typ{_}:
      {==}
    case True{} True{} Some{_} Bk.Term.Min{_, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.Min{_, _}:
      {==}
    case True{} True{} Some{_} Bk.Term.All{_, _, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.All{_, _, _}:
      {==}
    case True{} True{} Some{_} Bk.Term.Lam{_, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.Lam{_, _}:
      {==}
    case True{} True{} Some{_} Bk.Term.App{_, _, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.App{_, _, _}:
      {==}
    case True{} True{} Some{_} Bk.Term.Sig{_, _, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.Sig{_, _, _}:
      {==}
    case True{} True{} Some{_} Bk.Term.Tup{_, _, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.Tup{_, _, _}:
      {==}
    case True{} True{} Some{_} Bk.Term.Prj{_}:
      {==}
    case True{} False{} Some{_} Bk.Term.Prj{_}:
      {==}
    case True{} True{} Some{_} Bk.Term.Enu{_}:
      {==}
    case True{} False{} Some{_} Bk.Term.Enu{_}:
      {==}
    case True{} True{} Some{_} Bk.Term.Lab{_}:
      {==}
    case True{} False{} Some{_} Bk.Term.Lab{_}:
      {==}
    case True{} True{} Some{_} Bk.Term.Mat{_, _, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.Mat{_, _, _}:
      {==}
    case True{} True{} Some{_} Bk.Term.Efq{}:
      {==}
    case True{} False{} Some{_} Bk.Term.Efq{}:
      {==}
    case True{} True{} Some{_} Bk.Term.Eql{_, _, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.Eql{_, _, _}:
      {==}
    case True{} True{} Some{_} Bk.Term.Rfl{}:
      {==}
    case True{} False{} Some{_} Bk.Term.Rfl{}:
      {==}
    case True{} True{} Some{_} Bk.Term.Rwt{_, _, _}:
      {==}
    case True{} False{} Some{_} Bk.Term.Rwt{_, _, _}:
      {==}

# whether the function of an application is on the path too
def On.app(o: Nv.Call, path: Bool) -> Bool:
  match o:
    case Nv.Call.arg{_, _}:
      path
    case Nv.Call.run{}:
      False{}

def on.tree(o: Nv.Call, +path: Bool, +me: Pc.Me(), h: Pc.Ok(Ws.Path.ok(path, me))) -> Pc.Ok(Ws.Path.ok(On.app(o, path), Nv.Call.in_tree(o, me))):
  match o:
    case Nv.Call.arg{_, _}:
      h
    case Nv.Call.run{}:
      {==}

def on.shape(o: Nv.Call, +f: Bk.Term, +ds: List<&2, Nv.Pend>, h: Pc.Ok(Pc.Pends.ok(ds))) -> Shape(f, Nv.Call.args(o, ds)):
  match o:
    case Nv.Call.arg{_, _}:
      pend.args(ds, h)
    case Nv.Call.run{}:
      {==}

def app.run(path: Bool, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +ds: List<&2, Nv.Pend>, +me: Pc.Me(), +raw: Bool, +dead: Bool, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +tk: Bool, +z: Pc.Size, zero: Zero(path, Nv.Call.run{}, count(Bk.Term.App{q, f, x})),
  own: Pc.Claim(ds, me, path, 0n, Pc.Out.needs(Nv.Out.leaf(ds, me, Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})))), Pc.Out.of(raw, Nv.Out.leaf(ds, me, Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})))), Pc.Room(Bk.Term.App{q, f, x}), z)) ->
  Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, x}), Pc.Out.needs(Nv.Out.leaf(ds, me, Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})))), Pc.Out.of(raw, Nv.Out.leaf(ds, me, Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})))), Pc.Room(Bk.Term.App{q, f, x}), z):
  match path:
    case False{}:
      own
    case True{}:
      %Equal.sym(Nat, count(Bk.Term.App{q, f, x}), 0n, zero) : Pc.Claim(ds, me, True{}, _, Pc.Out.needs(Nv.Out.leaf(ds, me, Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})))), Pc.Out.of(raw, Nv.Out.leaf(ds, me, Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})))), Pc.Room(Bk.Term.App{q, f, x}), z)
      own

def app.of(o: Nv.Call, x: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +ds: List<&2, Nv.Pend>, +me: Pc.Me(), +path: Bool, +raw: Bool, +dead: Bool, +q: Bk.Quan, +f: Bk.Term, +tk: Bool, +z: Pc.Size, var: Mode.ok(o, x), zero: Zero(path, o, count(Bk.Term.App{q, f, x})), pends: Pc.Ok(Pc.Pends.ok(ds)), tree: Pc.Ok(Ws.Path.ok(path, me)),
  f1: Pc.Claims(Nv.Call.args(o, ds), Nv.Call.in_tree(o, me), On.app(o, path), count(f), Pc.Out.needs(Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds))), Pc.Out.of(False{}, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds))), Pc.Room(f)),
  f2: Pc.Claims(Nv.Call.args(o, ds), Nv.Call.in_tree(o, me), On.app(o, path), count(f), Pc.Out.needs(Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds))), Pc.Out.of(False{}, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds))), Pc.Room(f)),
  l1: Ws.Lists(Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Pc.Room(f)), l2: Ws.Lists(Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Pc.Room(f)),
  x1: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), Pc.Out.of(dead, Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), Pc.Room(x)),
  x2: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), Pc.Out.of(dead, Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), Pc.Room(x))) ->
  Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, x}), Pc.Out.needs(Nv.App.out(me, o, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, o, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, x}), z):
  match o x:
    case Nv.Call.run{} +x0:
      +hw = {Li.lin([Pg.Form.size.term(f), Pg.Form.size.term(x0)], Nil{}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.mul{64n, Li.Ex.v{1n}}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, {==}, {==}) : {Nat.is_le(Nat.add(576n, Nat.add(Pc.Room(f), Pc.Room(x0))), Pc.Room(Bk.Term.App{q, f, x0})) == True{} : Bool}}
      %Equal.sym(Nv.Out, Nv.App.out(me, Nv.Call.run{}, dead, ds, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x0, tn, None{}, None{}, Nil{})), Nv.Out.leaf(ds, me, Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x0, tn, None{}, None{}, Nil{}))), run.out(me, dead, ds, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x0, tn, None{}, None{}, Nil{}))) : Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, x0}), Pc.Out.needs(_), Pc.Out.of(raw, _), Pc.Room(Bk.Term.App{q, f, x0}), z)
      app.run(path, sg, tn, ds, me, raw, dead, q, f, x0, tk, z, zero, low.claim(ds, me, path, raw, Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x0, tn, None{}, None{}, Nil{})), Pc.Room(Bk.Term.App{q, f, x0}), z, pends, tree,
        low.fit(raw, Pc.Out.needs(Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x0, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x0, tn, None{}, None{}, Nil{}))), Nat.add(576n, Nat.add(Pc.Room(f), Pc.Room(x0))), Pc.Room(Bk.Term.App{q, f, x0}), z, hw, Ws.run(z, dead, raw, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x0, tn, None{}, None{}, Nil{}), Pc.Room(f), Pc.Room(x0), f1, l1, x1)),
        low.fit(False{}, Pc.Out.needs(Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x0, tn, None{}, None{}, Nil{}))), Pc.Out.of(False{}, Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x0, tn, None{}, None{}, Nil{}))), Nat.add(576n, Nat.add(Pc.Room(f), Pc.Room(x0))), Pc.Room(Bk.Term.App{q, f, x0}), z, hw, Ws.run(z, dead, False{}, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x0, tn, None{}, None{}, Nil{}), Pc.Room(f), Pc.Room(x0), f2, l2, x2))))
    case Nv.Call.arg{+v, +t} Bk.Term.Var{+i}:
      claim.fit(ds, me, path, count(f), count(Bk.Term.App{q, f, Bk.Term.Var{i}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, me, Some{tk}, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}), Nv.Term.out(sg, Bk.Term.Var{i}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, me, Some{tk}, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}), Nv.Term.out(sg, Bk.Term.Var{i}, tn, None{}, None{}, Nil{}))), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), Pc.Room(f)), Pc.Room(Bk.Term.App{q, f, Bk.Term.Var{i}}), z, count.app(Fc.Term.flags(f)),
        Li.lin([i, Pg.Form.size.term(f)], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1024n}, Li.Ex.mul{256n, Li.Ex.v{0n}}}, Li.Ex.mul{64n, Li.Ex.v{1n}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}}}}}}, {==}, {==}),
        Ws.arg(z, ds, me, path, count(f), v, i, t, dead, raw, Nv.Term.out(sg, f, tn, me, Some{tk}, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}), Nv.Term.out(sg, Bk.Term.Var{i}, tn, None{}, None{}, Nil{}), Pc.Room(f), pends, tree, var, f1))
    case Nv.Call.arg{+v, +t} Bk.Term.Ref{+y0}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Ref{y0}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Ref{y0}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Ref{y0}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Ref{y0}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Ann{+y0, +y1}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Ann{y0, y1}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Ann{y0, y1}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Ann{y0, y1}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Ann{y0, y1}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Let{+y0, +y1, +y2}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Let{y0, y1, y2}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Let{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Let{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Let{y0, y1, y2}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Typ{+y0}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Typ{y0}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Typ{y0}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Typ{y0}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Typ{y0}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Min{+y0, +y1}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Min{y0, y1}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Min{y0, y1}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Min{y0, y1}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Min{y0, y1}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.All{+y0, +y1, +y2}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.All{y0, y1, y2}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.All{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.All{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.All{y0, y1, y2}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Lam{+y0, +y1}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Lam{y0, y1}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Lam{y0, y1}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Lam{y0, y1}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Lam{y0, y1}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.App{+y0, +y1, +y2}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.App{y0, y1, y2}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.App{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.App{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.App{y0, y1, y2}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Sig{+y0, +y1, +y2}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Sig{y0, y1, y2}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Sig{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Sig{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Sig{y0, y1, y2}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Tup{+y0, +y1, +y2}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Tup{y0, y1, y2}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Tup{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Tup{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Tup{y0, y1, y2}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Prj{+y0}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Prj{y0}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Prj{y0}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Prj{y0}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Prj{y0}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Enu{+y0}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Enu{y0}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Enu{y0}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Enu{y0}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Enu{y0}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Lab{+y0}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Lab{y0}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Lab{y0}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Lab{y0}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Lab{y0}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Mat{+y0, +y1, +y2}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Mat{y0, y1, y2}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Mat{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Mat{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Mat{y0, y1, y2}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Efq{}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Efq{}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Efq{}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Efq{}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Efq{}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Eql{+y0, +y1, +y2}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Eql{y0, y1, y2}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Eql{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Eql{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Eql{y0, y1, y2}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Rfl{}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Rfl{}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Rfl{}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Rfl{}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Rfl{}}), z), var)
    case Nv.Call.arg{+v, +t} Bk.Term.Rwt{+y0, +y1, +y2}:
      no.true(Pc.Claim(ds, me, path, count(Bk.Term.App{q, f, Bk.Term.Rwt{y0, y1, y2}}), Pc.Out.needs(Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Rwt{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Out.of(raw, Nv.App.out(me, Nv.Call.arg{v, t}, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.arg{v, t}, me), Some{tk}, Nv.Call.args(Nv.Call.arg{v, t}, ds)), Nv.Term.out(sg, Bk.Term.Rwt{y0, y1, y2}, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, Bk.Term.Rwt{y0, y1, y2}}), z), var)

def app.list(o: Nv.Call, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +dead: Bool, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +tk: Bool, +z: Pc.Size, l1: Ws.Lists(Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Pc.Room(f)), x1: Pc.Claims(Nil{}, None{}, False{}, 0n, Pc.Out.needs(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), Pc.Out.of(dead, Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), Pc.Room(x))) ->
  Pc.Listed(Pc.Out.spine(Nv.App.out(None{}, o, dead, Nil{}, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, None{}), Some{tk}, Nv.Call.args(o, Nil{})), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Pc.Out.needs(Nv.App.out(None{}, o, dead, Nil{}, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, None{}), Some{tk}, Nv.Call.args(o, Nil{})), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Pc.Out.args(Nv.App.out(None{}, o, dead, Nil{}, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, None{}), Some{tk}, Nv.Call.args(o, Nil{})), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, x}), z):
  match o:
    case Nv.Call.run{}:
      %Equal.sym(Nv.Out, Nv.App.out(None{}, Nv.Call.run{}, dead, Nil{}, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), run.out(None{}, dead, Nil{}, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))) : Pc.Listed(Pc.Out.spine(_), Pc.Out.needs(_), Pc.Out.args(_), Pc.Room(Bk.Term.App{q, f, x}), z)
      listed.fit(Pc.Out.spine(Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Pc.Out.needs(Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Pc.Out.args(Ws.Run.out(dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Nat.add(576n, Nat.add(Pc.Room(f), Pc.Room(x))), Pc.Room(Bk.Term.App{q, f, x}), z, Li.lin([Pg.Form.size.term(f), Pg.Form.size.term(x)], Nil{}, Li.Ex.add{Li.Ex.k{576n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.mul{64n, Li.Ex.v{1n}}}}, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, {==}, {==}), Ws.run_list(z, dead, Nv.Term.out(sg, f, tn, None{}, Some{tk}, Nil{}), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), Pc.Room(f), Pc.Room(x), l1, x1))
    case Nv.Call.arg{+v, +t}:
      no.list(Pc.Out.spine(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Nil{}, Nv.Term.out(sg, f, tn, None{}, Some{tk}, [Nv.Pend.arg{t}]), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Nil{}, Nv.Term.out(sg, f, tn, None{}, Some{tk}, [Nv.Pend.arg{t}]), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Pc.Out.args(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Nil{}, Nv.Term.out(sg, f, tn, None{}, Some{tk}, [Nv.Pend.arg{t}]), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))), Pc.Room(Bk.Term.App{q, f, x}), z, spine.arg(dead, v, t, Nv.Term.out(sg, f, tn, None{}, Some{tk}, [Nv.Pend.arg{t}]), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})))

# The parts of a match
# --------------------

def or.l(a: Bool, -b: Bool, h: Pc.Ok(a)) -> Pc.Ok(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Pc.Ok(b), h)

def pends.lam(+q: Bk.Quan, +b: Bk.Term, ds: List<&2, Nv.Pend>, h: Shape(Bk.Term.Lam{q, b}, ds)) -> Pc.Ok(Bool.or(Pc.Pends.ok(ds), Pc.Field.ok(Fields.num(ds), ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Nv.Pend.arg{_}, +r}:
      or.l(Pc.Args.ok(r), False{}, h)
    case Con{Nv.Pend.two{_}, +r}:
      or.l(Pc.Args.ok(r), False{}, h)
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.fields{+n, _}, +r}}:
      (_, a) = h
      and.both(Nat.is_eq(n, n), Pc.Args.ok(r), eq.refl(n), a)
    case Con{Nv.Pend.fields{+n, _}, _}:
      (a, _) = h
      none.some(n, a)
    case Con{Nv.Pend.field{_}, Nil{}}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.arg{_}, _}}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.two{_}, _}}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.field{_}, _}}:
      h

def Less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def pends.prj(+t: Bk.Term, ds: List<&2, Nv.Pend>, h: Shape(Bk.Term.Prj{t}, ds)) -> Pc.Ok(Bool.or(Pc.Pends.ok(ds), Pc.Fields.ok(1n+Less(Fields.num(ds)), ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Nv.Pend.arg{_}, +r}:
      or.l(Pc.Args.ok(r), False{}, h)
    case Con{Nv.Pend.two{_}, +r}:
      or.l(Pc.Args.ok(r), False{}, h)
    case Con{Nv.Pend.fields{1n+(+n), _}, +r}:
      (_, a) = h
      and.both(Nat.is_eq(n, n), Pc.Args.ok(r), eq.refl(n), a)
    case Con{Nv.Pend.fields{0n, _}, _}:
      (a, _) = h
      prj.zero(t, a)
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.fields{+n, _}, _}}:
      (a, _) = h
      none.some(n, a)
    case Con{Nv.Pend.field{_}, Nil{}}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.arg{_}, _}}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.two{_}, _}}:
      h
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.field{_}, _}}:
      h

def hit.few(few: Bool, +h: Bk.Term, +n: Nat, +t: Bool, +r: List<&2, Nv.Pend>, e: {Nv.Mat.fields(h) == Some{n} : Maybe<&2, Nat>}, ok: Pc.Ok(Pc.Args.ok(r))) -> Shape(h, Nv.Mat.hit(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, r})):
  match few:
    case True{}:
      (e, ok)
    case False{}:
      ok

def hit.two(fs: Maybe<&2, Nat>, +h: Bk.Term, +t: Bool, +r: List<&2, Nv.Pend>, e: {Nv.Mat.fields(h) == fs : Maybe<&2, Nat>}, ok: Pc.Ok(Pc.Args.ok(r))) -> Shape(h, Nv.Mat.hit(Nv.Mat.mode(Con{Nv.Pend.two{t}, r}, fs), Con{Nv.Pend.two{t}, r})):
  match fs:
    case Some{+n}:
      hit.few(Nat.is_lt(n, 16n), h, n, t, r, e, ok)
    case None{}:
      ok

def miss.few(few: Bool, +m: Bk.Term, +n: Nat, +t: Bool, +r: List<&2, Nv.Pend>, ok: Pc.Ok(Pc.Args.ok(r))) -> Shape(m, Nv.Mat.miss(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, r})):
  match few:
    case True{}:
      ok
    case False{}:
      ok

def miss.two(fs: Maybe<&2, Nat>, +m: Bk.Term, +t: Bool, +r: List<&2, Nv.Pend>, ok: Pc.Ok(Pc.Args.ok(r))) -> Shape(m, Nv.Mat.miss(Nv.Mat.mode(Con{Nv.Pend.two{t}, r}, fs), Con{Nv.Pend.two{t}, r})):
  match fs:
    case Some{+n}:
      miss.few(Nat.is_lt(n, 16n), m, n, t, r, ok)
    case None{}:
      ok

def pays.unit(path: Bool, r: Maybe<&2, List<&2, Bool>>) -> Pc.Ok(Ws.Mat.pays(path, path && Is.some(r), Flags.count(r), False{}, 0n, Flags.count(Fc.Flags.mat(r, None{})))):
  match path r:
    case False{} _:
      {==}
    case True{} Some{+xs}:
      K.le.refl(List.length(&2, Bool, xs))
    case True{} None{}:
      {==}

def no.field(t: Bk.Term, +j: Bool, r: List<&2, Nv.Pend>, hf: {Field.of(t) == None{} : Maybe<&2, Nat>}, h: Shape(t, Con{Nv.Pend.field{j}, r})) -> {False{} == True{} : Bool}:
  match r:
    case Con{Nv.Pend.fields{+n, _}, _}:
      (a, _) = h
      none.some(n, Equal.trans(Maybe<&2, Nat>, None{}, Field.of(t), Some{n}, Equal.sym(Maybe<&2, Nat>, Field.of(t), None{}, hf), a))
    case Nil{}:
      h
    case Con{Nv.Pend.arg{_}, _}:
      h
    case Con{Nv.Pend.two{_}, _}:
      h
    case Con{Nv.Pend.field{_}, _}:
      h

def spine.tup(+q: Bk.Quan, x: Nv.Out, y: Nv.Out) -> {Pc.Out.spine(Nv.Tup.out(q, x, y)) == Nv.Spine.none{} : Nv.Spine}:
  match x y:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      spine.tup.of(Nv.Tup.const(q, Nv.Code.const(ra), Nv.Code.const(rb)), q, sa, ca, ra, sb, cb, rb)

# Terms
# -----

def Good(what: Bool, +sg: Nm.Trie<Nv.Sig>, +t: Bk.Term, +tn: List<&2, Bool>, +me: Pc.Me(), +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>, +path: Bool, +raw: Bool, +z: Pc.Size) -> Type:
  match what:
    case True{}:
      Shape(t, ds) -> Pc.Ok(Ws.Path.ok(path, me)) -> Hd.ok(hd, t) -> Pc.Claim(ds, me, path, count(t), Pc.Out.needs(Nv.Term.out(sg, t, tn, me, hd, ds)), Pc.Out.of(raw, Nv.Term.out(sg, t, tn, me, hd, ds)), Pc.Room(t), z)
    case False{}:
      Pc.Listed(Pc.Out.spine(Nv.Term.out(sg, t, tn, None{}, hd, Nil{})), Pc.Out.needs(Nv.Term.out(sg, t, tn, None{}, hd, Nil{})), Pc.Out.args(Nv.Term.out(sg, t, tn, None{}, hd, Nil{})), Pc.Room(t), z)

# A Mat as the head of a call has a list of no arguments. This stands alone, with the claim as its
# type: the cases of the lemma below split the Mat and what waits, and the kernel looks at each way
def mat.listed(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +tn: List<&2, Bool>, +me: Pc.Me(), +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>, +path: Bool, +raw: Bool, +z: Pc.Size) -> Good(False{}, sg, Bk.Term.Mat{k, h, m}, tn, me, hd, ds, path, raw, z):
  +mo = Nv.Mat.mode([Nv.Pend.arg{False{}}], Nv.Mat.fields(h))
  +a = Nv.Term.out(sg, h, tn, None{}, None{}, Nv.Mat.hit(mo, [Nv.Pend.arg{False{}}]))
  +b = Nv.Term.out(sg, m, tn, None{}, None{}, Nv.Mat.miss(mo, [Nv.Pend.arg{False{}}]))
  +l = {Nv.Mat.out(None{}, Nil{}, mo, k, a, b) : Nv.Out}
  no.list(Pc.Out.spine(l), Pc.Out.needs(l), Pc.Out.args(l), Pc.Room(Bk.Term.Mat{k, h, m}), z, spine.mat(mo, k, a, b))

# LEMMA: what says which claim: that for the code of the term, or that for the list of the
# arguments of a call
def term(+sg: Nm.Trie<Nv.Sig>, t: Bk.Term, +tn: List<&2, Bool>, +me: Pc.Me(), +hd: Maybe<&2, Bool>, ds: List<&2, Nv.Pend>, +path: Bool, +raw: Bool, +z: Pc.Size, what: Bool) -> Good(what, sg, t, tn, me, hd, ds, path, raw, z):
  match t ds what:
    case Bk.Term.Var{+i} +du True{}:
      +sh => +tree => hdok =>
        +g = List.get(&2, Bool, tn, i)
        +o = Nv.Var.out(i, g)
        +w = {Nat.add(448n, Nat.mul(256n, i)) : Nat}
        +hw = {sum.var(i) : {Nat.is_le(w, Pc.Room(Bk.Term.Var{i})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Var{i}), z, shape.plain(Bk.Term.Var{i}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Var{i}), z, hw, Ws.var(z, i, g, raw)),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Var{i}), z, hw, Ws.var(z, i, g, False{})))
    case Bk.Term.Var{+i} +du False{}:
      +g = List.get(&2, Bool, tn, i)
      +o = Nv.Var.out(i, g)
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Var{i}), z, spine.var(i, g))
    case Bk.Term.Ref{+k} +du True{}:
      +sh => +tree => hdok =>
        +g = Nm.Trie.get(Nv.Sig, k, sg)
        +l = List.length(&2, Word(8n), k)
        +o = Nv.Ref.out(k, g)
        +w = {448n : Nat}
        +hw = {sum.ref(k) : {Nat.is_le(w, Pc.Room(Bk.Term.Ref{k})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Ref{k}), z, shape.plain(Bk.Term.Ref{k}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Ref{k}), z, hw, Ws.ref(z, k, g, raw)),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Ref{k}), z, hw, Ws.ref(z, k, g, False{})))
    case Bk.Term.Ref{+k} +du False{}:
      +g = Nm.Trie.get(Nv.Sig, k, sg)
      +l = List.length(&2, Word(8n), k)
      +o = Nv.Ref.out(k, g)
      listed.fit(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), 448n, Pc.Room(Bk.Term.Ref{k}), z, sum.ref(k), Ws.ref_list(z, k, g))
    case Bk.Term.Ann{+x, +T} +du True{}:
      +sh => +tree => hdok =>
        +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
        +o = Nv.Ann.out(a)
        +w = {Nat.add(512n, Pc.Room(x)) : Nat}
        +hw = {sum.ann(x, T) : {Nat.is_le(w, Pc.Room(Bk.Term.Ann{x, T})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Ann{x, T}), z, shape.plain(Bk.Term.Ann{x, T}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Ann{x, T}), z, hw, Ws.ann(z, raw, a, Pc.Room(x), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))))),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Ann{x, T}), z, hw, Ws.ann(z, False{}, a, Pc.Room(x), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))))))
    case Bk.Term.Ann{+x, +T} +du False{}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +o = Nv.Ann.out(a)
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Ann{x, T}), z, spine.ann(a))
    case Bk.Term.Let{+q, +v, +f} +du True{}:
      +sh => +tree => hdok =>
        +tn2 = {Con{Cd.Quan.is_dead(q), tn} : List<&2, Bool>}
        +a = Nv.Term.out(sg, v, tn, None{}, None{}, Nil{})
        +b = Nv.Term.out(sg, f, tn2, None{}, None{}, Nil{})
        +o = Nv.Let.out(q, a, b)
        +w = {Nat.add(576n, Nat.add(Pc.Room(v), Pc.Room(f))) : Nat}
        +hw = {sum.let(q, v, f) : {Nat.is_le(w, Pc.Room(Bk.Term.Let{q, v, f})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Let{q, v, f}), z, shape.plain(Bk.Term.Let{q, v, f}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Let{q, v, f}), z, hw, Ws.let(z, q, raw, a, b, Pc.Room(v), Pc.Room(f), (term(sg, v, tn, None{}, None{}, Nil{}, False{}, Cd.Quan.is_dead(q), Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, v, tn, None{}, None{}, Nil{}, False{}, Cd.Quan.is_dead(q), Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, v, tn, None{}, None{}, Nil{}, False{}, Cd.Quan.is_dead(q), Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, f, tn2, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, f, tn2, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, f, tn2, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))))),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Let{q, v, f}), z, hw, Ws.let(z, q, False{}, a, b, Pc.Room(v), Pc.Room(f), (term(sg, v, tn, None{}, None{}, Nil{}, False{}, Cd.Quan.is_dead(q), Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, v, tn, None{}, None{}, Nil{}, False{}, Cd.Quan.is_dead(q), Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, v, tn, None{}, None{}, Nil{}, False{}, Cd.Quan.is_dead(q), Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, f, tn2, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, f, tn2, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, f, tn2, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))))))
    case Bk.Term.Let{+q, +v, +f} +du False{}:
      +tn2 = {Con{Cd.Quan.is_dead(q), tn} : List<&2, Bool>}
      +a = Nv.Term.out(sg, v, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, f, tn2, None{}, None{}, Nil{})
      +o = Nv.Let.out(q, a, b)
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Let{q, v, f}), z, spine.let(q, a, b))
    case Bk.Term.Min{+x, +y} +du True{}:
      +sh => +tree => hdok =>
        +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
        +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
        +o = Nv.Min.out(a, b)
        +w = {Nat.add(320n, Nat.add(Pc.Room(x), Pc.Room(y))) : Nat}
        +hw = {sum.min(x, y) : {Nat.is_le(w, Pc.Room(Bk.Term.Min{x, y})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Min{x, y}), z, shape.plain(Bk.Term.Min{x, y}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Min{x, y}), z, hw, Ws.min(z, raw, a, b, Pc.Room(x), Pc.Room(y), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))))),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Min{x, y}), z, hw, Ws.min(z, False{}, a, b, Pc.Room(x), Pc.Room(y), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))))))
    case Bk.Term.Min{+x, +y} +du False{}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      +o = Nv.Min.out(a, b)
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Min{x, y}), z, spine.min(a, b))
    case Bk.Term.Tup{+q, +x, +y} +du True{}:
      +sh => +tree => hdok =>
        +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
        +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
        +o = Nv.Tup.out(q, a, b)
        +w = {Nat.add(576n, Nat.add(Pc.Room(x), Pc.Room(y))) : Nat}
        +hw = {sum.tup(q, x, y) : {Nat.is_le(w, Pc.Room(Bk.Term.Tup{q, x, y})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Tup{q, x, y}), z, shape.plain(Bk.Term.Tup{q, x, y}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Tup{q, x, y}), z, hw, Ws.tup(z, q, raw, a, b, Pc.Room(x), Pc.Room(y), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, Bool.or(raw, Cd.Quan.is_dead(q)), Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, Bool.or(raw, Cd.Quan.is_dead(q)), Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, Bool.or(raw, Cd.Quan.is_dead(q)), Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, raw, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, raw, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, y, tn, None{}, None{}, Nil{}, False{}, raw, Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, y, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.large{}, True{})({==}, {==}, {==}))))),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Tup{q, x, y}), z, hw, Ws.tup(z, q, False{}, a, b, Pc.Room(x), Pc.Room(y), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, Bool.or(False{}, Cd.Quan.is_dead(q)), Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, Bool.or(False{}, Cd.Quan.is_dead(q)), Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, Bool.or(False{}, Cd.Quan.is_dead(q)), Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, y, tn, None{}, None{}, Nil{}, False{}, True{}, Pc.Size.large{}, True{})({==}, {==}, {==}))))))
    case Bk.Term.Tup{+q, +x, +y} +du False{}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      +o = Nv.Tup.out(q, a, b)
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Tup{q, x, y}), z, spine.tup(q, a, b))
    case Bk.Term.Rwt{+x, +T, +y} +du True{}:
      +sh => +tree => hdok =>
        +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
        +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
        +o = Nv.Rwt.out(a, b)
        +w = {Nat.add(576n, Nat.add(Pc.Room(x), Pc.Room(y))) : Nat}
        +hw = {sum.rwt(x, T, y) : {Nat.is_le(w, Pc.Room(Bk.Term.Rwt{x, T, y})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Rwt{x, T, y}), z, shape.plain(Bk.Term.Rwt{x, T, y}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Rwt{x, T, y}), z, hw, Ws.rwt(z, raw, a, b, Pc.Room(x), Pc.Room(y), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))))),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Rwt{x, T, y}), z, hw, Ws.rwt(z, False{}, a, b, Pc.Room(x), Pc.Room(y), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, y, tn, None{}, None{}, Nil{}, False{}, False{}, Pc.Size.large{}, True{})({==}, {==}, {==}))))))
    case Bk.Term.Rwt{+x, +T, +y} +du False{}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      +o = Nv.Rwt.out(a, b)
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Rwt{x, T, y}), z, spine.rwt(a, b))
    case Bk.Term.Lab{+k} +du True{}:
      +sh => +tree => hdok =>
        +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}) : Nv.Out}
        +w = {192n : Nat}
        +hw = {least(Bk.Term.Lab{k}) : {Nat.is_le(w, Pc.Room(Bk.Term.Lab{k})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Lab{k}), z, shape.plain(Bk.Term.Lab{k}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Lab{k}), z, hw, Ws.const(z, Cd.Atom.lab{k}, raw, {==})),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Lab{k}), z, hw, Ws.const(z, Cd.Atom.lab{k}, False{}, {==})))
    case Bk.Term.Lab{+k} +du False{}:
      +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}) : Nv.Out}
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Lab{k}), z, {==})
    case Bk.Term.Rfl{} +du True{}:
      +sh => +tree => hdok =>
        +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}) : Nv.Out}
        +w = {192n : Nat}
        +hw = {least(Bk.Term.Rfl{}) : {Nat.is_le(w, Pc.Room(Bk.Term.Rfl{})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Rfl{}), z, shape.plain(Bk.Term.Rfl{}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Rfl{}), z, hw, Ws.const(z, Cd.Atom.rfl{}, raw, {==})),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Rfl{}), z, hw, Ws.const(z, Cd.Atom.rfl{}, False{}, {==})))
    case Bk.Term.Rfl{} +du False{}:
      +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}) : Nv.Out}
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Rfl{}), z, {==})
    case Bk.Term.Typ{+x} +du True{}:
      +sh => +tree => hdok =>
        +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}) : Nv.Out}
        +w = {192n : Nat}
        +hw = {least(Bk.Term.Typ{x}) : {Nat.is_le(w, Pc.Room(Bk.Term.Typ{x})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Typ{x}), z, shape.plain(Bk.Term.Typ{x}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Typ{x}), z, hw, Ws.const(z, Cd.Atom.opq{}, raw, {==})),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Typ{x}), z, hw, Ws.const(z, Cd.Atom.opq{}, False{}, {==})))
    case Bk.Term.Typ{+x} +du False{}:
      +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}) : Nv.Out}
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Typ{x}), z, {==})
    case Bk.Term.All{+q, +x, +y} +du True{}:
      +sh => +tree => hdok =>
        +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}) : Nv.Out}
        +w = {192n : Nat}
        +hw = {least(Bk.Term.All{q, x, y}) : {Nat.is_le(w, Pc.Room(Bk.Term.All{q, x, y})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.All{q, x, y}), z, shape.plain(Bk.Term.All{q, x, y}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.All{q, x, y}), z, hw, Ws.const(z, Cd.Atom.opq{}, raw, {==})),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.All{q, x, y}), z, hw, Ws.const(z, Cd.Atom.opq{}, False{}, {==})))
    case Bk.Term.All{+q, +x, +y} +du False{}:
      +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}) : Nv.Out}
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.All{q, x, y}), z, {==})
    case Bk.Term.Sig{+q, +x, +y} +du True{}:
      +sh => +tree => hdok =>
        +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}) : Nv.Out}
        +w = {192n : Nat}
        +hw = {least(Bk.Term.Sig{q, x, y}) : {Nat.is_le(w, Pc.Room(Bk.Term.Sig{q, x, y})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Sig{q, x, y}), z, shape.plain(Bk.Term.Sig{q, x, y}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Sig{q, x, y}), z, hw, Ws.const(z, Cd.Atom.opq{}, raw, {==})),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Sig{q, x, y}), z, hw, Ws.const(z, Cd.Atom.opq{}, False{}, {==})))
    case Bk.Term.Sig{+q, +x, +y} +du False{}:
      +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}) : Nv.Out}
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Sig{q, x, y}), z, {==})
    case Bk.Term.Enu{+ks} +du True{}:
      +sh => +tree => hdok =>
        +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}) : Nv.Out}
        +w = {192n : Nat}
        +hw = {least(Bk.Term.Enu{ks}) : {Nat.is_le(w, Pc.Room(Bk.Term.Enu{ks})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Enu{ks}), z, shape.plain(Bk.Term.Enu{ks}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Enu{ks}), z, hw, Ws.const(z, Cd.Atom.opq{}, raw, {==})),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Enu{ks}), z, hw, Ws.const(z, Cd.Atom.opq{}, False{}, {==})))
    case Bk.Term.Enu{+ks} +du False{}:
      +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}) : Nv.Out}
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Enu{ks}), z, {==})
    case Bk.Term.Eql{+x, +y, +T} +du True{}:
      +sh => +tree => hdok =>
        +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}) : Nv.Out}
        +w = {192n : Nat}
        +hw = {least(Bk.Term.Eql{x, y, T}) : {Nat.is_le(w, Pc.Room(Bk.Term.Eql{x, y, T})) == True{} : Bool}}
        low.claim(du, me, path, raw, o, Pc.Room(Bk.Term.Eql{x, y, T}), z, shape.plain(Bk.Term.Eql{x, y, T}, du, {==}, {==}, sh), tree,
          low.fit(raw, Pc.Out.needs(o), Pc.Out.of(raw, o), w, Pc.Room(Bk.Term.Eql{x, y, T}), z, hw, Ws.const(z, Cd.Atom.opq{}, raw, {==})),
          low.fit(False{}, Pc.Out.needs(o), Pc.Out.of(False{}, o), w, Pc.Room(Bk.Term.Eql{x, y, T}), z, hw, Ws.const(z, Cd.Atom.opq{}, False{}, {==})))
    case Bk.Term.Eql{+x, +y, +T} +du False{}:
      +o = {Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}) : Nv.Out}
      no.list(Pc.Out.spine(o), Pc.Out.needs(o), Pc.Out.args(o), Pc.Room(Bk.Term.Eql{x, y, T}), z, {==})
    case Bk.Term.Efq{} +du True{}:
      +sh => +tree => hdok => Ws.efq(z, du, me, path, raw, shape.plain(Bk.Term.Efq{}, du, {==}, {==}, sh), tree)
    case Bk.Term.Efq{} +du False{}:
      no.list(Nv.Spine.none{}, Nil{}, Cd.Code.stuck{}, Pc.Room(Bk.Term.Efq{}), z, {==})
    case Bk.Term.Lam{+q, +b} +du True{}:
      +sh => +tree => hdok =>
        +d2 = Nv.Lam.rest(Nv.Pend.some(du))
        +tn2 = {Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), Nv.Pend.some(du)), tn} : List<&2, Bool>}
        +o = Nv.Term.out(sg, b, tn2, me, None{}, d2)
        +sb = {shape.lam(q, b, du, sh) : Shape(b, d2)}
        claim.fit(du, me, path, 1n+count(b), count(Bk.Term.Lam{q, b}), Pc.Out.needs(Nv.Lam.out(me, du, q, o)), Pc.Out.of(raw, Nv.Lam.out(me, du, q, o)), Nat.add(512n, Pc.Room(b)), Pc.Room(Bk.Term.Lam{q, b}), z,
          count.lam(Cd.Quan.is_dead(q), Fc.Term.flags(b)), sum.lam(q, b),
          Ws.lam(z, du, me, path, count(b), q, raw, o, Pc.Room(b), Fields.num(du), pends.lam(q, b, du, sh), tree, least(b), (term(sg, b, tn2, me, None{}, d2, path, False{}, Pc.Size.small{}, True{})(sb, tree, {==}), (term(sg, b, tn2, me, None{}, d2, path, False{}, Pc.Size.mid{}, True{})(sb, tree, {==}), term(sg, b, tn2, me, None{}, d2, path, False{}, Pc.Size.large{}, True{})(sb, tree, {==})))))
    case Bk.Term.Lam{+q, +b} +du False{}:
      +o = Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), [Nv.Pend.arg{False{}}]), tn}, None{}, None{}, Nil{})
      +l = {Nv.Lam.out(None{}, Nil{}, q, o) : Nv.Out}
      no.list(Pc.Out.spine(l), Pc.Out.needs(l), Pc.Out.args(l), Pc.Room(Bk.Term.Lam{q, b}), z, spine.lam(q, o))
    case Bk.Term.Prj{+h} +du True{}:
      +sh => +tree => hdok =>
        +d2 = Nv.Prj.rest(Nv.Pend.some(du))
        +o = Nv.Term.out(sg, h, tn, me, None{}, d2)
        +on = {path && Is.cons(Fc.Term.flags(h)) : Bool}
        +sb = {shape.prj(h, du, sh) : Shape(h, d2)}
        +tr = {path.sub(path, Is.cons(Fc.Term.flags(h)), me, tree) : Pc.Ok(Ws.Path.ok(on, me))}
        claim.fit(du, me, path, count(Bk.Term.Prj{h}), count(Bk.Term.Prj{h}), Pc.Out.needs(Nv.Prj.out(me, du, o)), Pc.Out.of(raw, Nv.Prj.out(me, du, o)), Nat.add(256n, Pc.Room(h)), Pc.Room(Bk.Term.Prj{h}), z,
          K.le.refl(count(Bk.Term.Prj{h})), sum.prj(h),
          Ws.prj(z, du, me, path, on, count(h), count(Bk.Term.Prj{h}), raw, o, Pc.Room(h), Less(Fields.num(du)), pends.prj(h, du, sh), tree, pays.prj(path, Fc.Term.flags(h)), least(h), (term(sg, h, tn, me, None{}, d2, on, False{}, Pc.Size.small{}, True{})(sb, tr, {==}), (term(sg, h, tn, me, None{}, d2, on, False{}, Pc.Size.mid{}, True{})(sb, tr, {==}), term(sg, h, tn, me, None{}, d2, on, False{}, Pc.Size.large{}, True{})(sb, tr, {==})))))
    case Bk.Term.Prj{+h} +du False{}:
      +o = Nv.Term.out(sg, h, tn, None{}, None{}, [Nv.Pend.two{False{}}])
      +l = {Nv.Prj.out(None{}, Nil{}, o) : Nv.Out}
      no.list(Pc.Out.spine(l), Pc.Out.needs(l), Pc.Out.args(l), Pc.Room(Bk.Term.Prj{h}), z, spine.prj(o))
    case Bk.Term.Mat{+k, +h, +m} Nil{} True{}:
      +sh => +tree => hdok =>
        +fs = Nv.Mat.fields(h)
        +du = {Nil{} : List<&2, Nv.Pend>}
        +d1 = Nv.Pend.some(du)
        +mo = Nv.Mat.mode(d1, fs)
        +dh = Nv.Mat.hit(mo, d1)
        +dm = Nv.Mat.miss(mo, d1)
        +a = Nv.Term.out(sg, h, tn, me, None{}, dh)
        +b = Nv.Term.out(sg, m, tn, me, None{}, dm)
        +l = List.length(&2, Word(8n), k)
        +oh = {path && Is.some(Fc.Term.flags(h)) : Bool}
        +om = {path && (Bool.not(Is.some(Fc.Term.flags(h))) && Is.cons(Fc.Term.flags(m))) : Bool}
        +th = {path.sub(path, Is.some(Fc.Term.flags(h)), me, tree) : Pc.Ok(Ws.Path.ok(oh, me))}
        +tm = {path.sub(path, Bool.not(Is.some(Fc.Term.flags(h))) && Is.cons(Fc.Term.flags(m)), me, tree) : Pc.Ok(Ws.Path.ok(om, me))}
        +s1 = {{==} : Shape(h, dh)}
        +s2 = {{==} : Shape(m, dm)}
        +n = count(Bk.Term.Mat{k, h, m})
        +o = Nv.Mat.out(me, du, mo, k, a, b)
        claim.fit(du, me, path, n, n, Pc.Out.needs(o), Pc.Out.of(raw, o), Nat.add(576n, Nat.add(Pc.Room(h), Nat.add(By.Tree.cost(Sl.Tree.named(k)), Pc.Room(m)))), Pc.Room(Bk.Term.Mat{k, h, m}), z, K.le.refl(n), sum.mat(k, h, m),
          Ws.mat(z, du, me, fs, k, path, oh, count(h), om, count(m), n, raw, a, b, Pc.Room(h), Pc.Room(m), {==}, tree, pays.mat(path, Fc.Term.flags(h), Fc.Term.flags(m)), (least(h), least(m)),
            (term(sg, h, tn, me, None{}, dh, oh, False{}, Pc.Size.small{}, True{})(s1, th, {==}), (term(sg, h, tn, me, None{}, dh, oh, False{}, Pc.Size.mid{}, True{})(s1, th, {==}), term(sg, h, tn, me, None{}, dh, oh, False{}, Pc.Size.large{}, True{})(s1, th, {==}))),
            (term(sg, m, tn, me, None{}, dm, om, False{}, Pc.Size.small{}, True{})(s2, tm, {==}), (term(sg, m, tn, me, None{}, dm, om, False{}, Pc.Size.mid{}, True{})(s2, tm, {==}), term(sg, m, tn, me, None{}, dm, om, False{}, Pc.Size.large{}, True{})(s2, tm, {==})))))
    case Bk.Term.Mat{+k, +h, +m} Con{Nv.Pend.arg{+t0}, +r} True{}:
      +sh => +tree => hdok =>
        +fs = Nv.Mat.fields(h)
        +du = {Con{Nv.Pend.arg{t0}, r} : List<&2, Nv.Pend>}
        +d1 = Nv.Pend.some(du)
        +mo = Nv.Mat.mode(d1, fs)
        +dh = Nv.Mat.hit(mo, d1)
        +dm = Nv.Mat.miss(mo, d1)
        +a = Nv.Term.out(sg, h, tn, me, None{}, dh)
        +b = Nv.Term.out(sg, m, tn, me, None{}, dm)
        +l = List.length(&2, Word(8n), k)
        +oh = {path && Is.some(Fc.Term.flags(h)) : Bool}
        +om = {path && (Bool.not(Is.some(Fc.Term.flags(h))) && Is.cons(Fc.Term.flags(m))) : Bool}
        +th = {path.sub(path, Is.some(Fc.Term.flags(h)), me, tree) : Pc.Ok(Ws.Path.ok(oh, me))}
        +tm = {path.sub(path, Bool.not(Is.some(Fc.Term.flags(h))) && Is.cons(Fc.Term.flags(m)), me, tree) : Pc.Ok(Ws.Path.ok(om, me))}
        +s1 = {shape.args(h, r, sh) : Shape(h, dh)}
        +s2 = {sh : Shape(m, dm)}
        +n = count(Bk.Term.Mat{k, h, m})
        +o = Nv.Mat.out(me, du, mo, k, a, b)
        claim.fit(du, me, path, n, n, Pc.Out.needs(o), Pc.Out.of(raw, o), Nat.add(576n, Nat.add(Pc.Room(h), Nat.add(By.Tree.cost(Sl.Tree.named(k)), Pc.Room(m)))), Pc.Room(Bk.Term.Mat{k, h, m}), z, K.le.refl(n), sum.mat(k, h, m),
          Ws.mat(z, du, me, fs, k, path, oh, count(h), om, count(m), n, raw, a, b, Pc.Room(h), Pc.Room(m), sh, tree, pays.mat(path, Fc.Term.flags(h), Fc.Term.flags(m)), (least(h), least(m)),
            (term(sg, h, tn, me, None{}, dh, oh, False{}, Pc.Size.small{}, True{})(s1, th, {==}), (term(sg, h, tn, me, None{}, dh, oh, False{}, Pc.Size.mid{}, True{})(s1, th, {==}), term(sg, h, tn, me, None{}, dh, oh, False{}, Pc.Size.large{}, True{})(s1, th, {==}))),
            (term(sg, m, tn, me, None{}, dm, om, False{}, Pc.Size.small{}, True{})(s2, tm, {==}), (term(sg, m, tn, me, None{}, dm, om, False{}, Pc.Size.mid{}, True{})(s2, tm, {==}), term(sg, m, tn, me, None{}, dm, om, False{}, Pc.Size.large{}, True{})(s2, tm, {==})))))
    case Bk.Term.Mat{+k, +h, +m} Con{Nv.Pend.two{+t0}, +r} True{}:
      +sh => +tree => hdok =>
        +fs = Nv.Mat.fields(h)
        +du = {Con{Nv.Pend.two{t0}, r} : List<&2, Nv.Pend>}
        +d1 = Nv.Pend.some(du)
        +mo = Nv.Mat.mode(d1, fs)
        +dh = Nv.Mat.hit(mo, d1)
        +dm = Nv.Mat.miss(mo, d1)
        +a = Nv.Term.out(sg, h, tn, me, None{}, dh)
        +b = Nv.Term.out(sg, m, tn, me, None{}, dm)
        +l = List.length(&2, Word(8n), k)
        +oh = {path && Is.some(Fc.Term.flags(h)) : Bool}
        +om = {path && (Bool.not(Is.some(Fc.Term.flags(h))) && Is.cons(Fc.Term.flags(m))) : Bool}
        +th = {path.sub(path, Is.some(Fc.Term.flags(h)), me, tree) : Pc.Ok(Ws.Path.ok(oh, me))}
        +tm = {path.sub(path, Bool.not(Is.some(Fc.Term.flags(h))) && Is.cons(Fc.Term.flags(m)), me, tree) : Pc.Ok(Ws.Path.ok(om, me))}
        +s1 = {hit.two(Nv.Mat.fields(h), h, t0, r, {==}, sh) : Shape(h, dh)}
        +s2 = {miss.two(Nv.Mat.fields(h), m, t0, r, sh) : Shape(m, dm)}
        +n = count(Bk.Term.Mat{k, h, m})
        +o = Nv.Mat.out(me, du, mo, k, a, b)
        claim.fit(du, me, path, n, n, Pc.Out.needs(o), Pc.Out.of(raw, o), Nat.add(576n, Nat.add(Pc.Room(h), Nat.add(By.Tree.cost(Sl.Tree.named(k)), Pc.Room(m)))), Pc.Room(Bk.Term.Mat{k, h, m}), z, K.le.refl(n), sum.mat(k, h, m),
          Ws.mat(z, du, me, fs, k, path, oh, count(h), om, count(m), n, raw, a, b, Pc.Room(h), Pc.Room(m), sh, tree, pays.mat(path, Fc.Term.flags(h), Fc.Term.flags(m)), (least(h), least(m)),
            (term(sg, h, tn, me, None{}, dh, oh, False{}, Pc.Size.small{}, True{})(s1, th, {==}), (term(sg, h, tn, me, None{}, dh, oh, False{}, Pc.Size.mid{}, True{})(s1, th, {==}), term(sg, h, tn, me, None{}, dh, oh, False{}, Pc.Size.large{}, True{})(s1, th, {==}))),
            (term(sg, m, tn, me, None{}, dm, om, False{}, Pc.Size.small{}, True{})(s2, tm, {==}), (term(sg, m, tn, me, None{}, dm, om, False{}, Pc.Size.mid{}, True{})(s2, tm, {==}), term(sg, m, tn, me, None{}, dm, om, False{}, Pc.Size.large{}, True{})(s2, tm, {==})))))
    case Bk.Term.Mat{+k, +h, Bk.Term.Efq{}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok =>
        +du = {Con{Nv.Pend.fields{0n, t0}, r} : List<&2, Nv.Pend>}
        +ok = {K.p2.snd({Nv.Mat.fields(Bk.Term.Mat{k, h, Bk.Term.Efq{}}) == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh) : Pc.Ok(Pc.Args.ok(r))}
        +a = Nv.Term.out(sg, h, tn, me, None{}, r)
        +b = Nv.Term.out(sg, Bk.Term.Efq{}, tn, me, None{}, du)
        +l = List.length(&2, Word(8n), k)
        +oh = {path && Is.some(Fc.Term.flags(h)) : Bool}
        +th = {path.sub(path, Is.some(Fc.Term.flags(h)), me, tree) : Pc.Ok(Ws.Path.ok(oh, me))}
        +s1 = {shape.args(h, r, ok) : Shape(h, r)}
        +n = count(Bk.Term.Mat{k, h, Bk.Term.Efq{}})
        +o = Nv.Mat.out(me, du, Nv.Mode.unit{}, k, a, b)
        claim.fit(du, me, path, n, n, Pc.Out.needs(o), Pc.Out.of(raw, o), Nat.add(576n, Pc.Room(h)), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Efq{}}), z, K.le.refl(n), sum.none(k, h),
          Ws.unit(z, du, me, None{}, k, path, oh, count(h), n, raw, a, b, Pc.Room(h), ok, tree, pays.unit(path, Fc.Term.flags(h)), (term(sg, h, tn, me, None{}, r, oh, False{}, Pc.Size.small{}, True{})(s1, th, {==}), (term(sg, h, tn, me, None{}, r, oh, False{}, Pc.Size.mid{}, True{})(s1, th, {==}), term(sg, h, tn, me, None{}, r, oh, False{}, Pc.Size.large{}, True{})(s1, th, {==})))))
    case Bk.Term.Mat{+k, +h, Bk.Term.Var{+y0}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Var{y0}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Var{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Var{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Var{y0}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Ref{+y0}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Ref{y0}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Ref{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Ref{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Ref{y0}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Ann{+y0, +y1}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Ann{y0, y1}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Ann{y0, y1}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Ann{y0, y1}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Ann{y0, y1}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Let{+y0, +y1, +y2}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Let{y0, y1, y2}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Let{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Let{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Let{y0, y1, y2}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Typ{+y0}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Typ{y0}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Typ{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Typ{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Typ{y0}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Min{+y0, +y1}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Min{y0, y1}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Min{y0, y1}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Min{y0, y1}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Min{y0, y1}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.All{+y0, +y1, +y2}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.All{y0, y1, y2}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.All{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.All{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.All{y0, y1, y2}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Lam{+y0, +y1}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Lam{y0, y1}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Lam{y0, y1}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Lam{y0, y1}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Lam{y0, y1}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.App{+y0, +y1, +y2}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.App{y0, y1, y2}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.App{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.App{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.App{y0, y1, y2}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Sig{+y0, +y1, +y2}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Sig{y0, y1, y2}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Sig{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Sig{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Sig{y0, y1, y2}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Tup{+y0, +y1, +y2}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Tup{y0, y1, y2}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Tup{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Tup{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Tup{y0, y1, y2}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Prj{+y0}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Prj{y0}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Prj{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Prj{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Prj{y0}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Enu{+y0}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Enu{y0}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Enu{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Enu{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Enu{y0}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Lab{+y0}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Lab{y0}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Lab{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Lab{y0}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Lab{y0}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Mat{+y0, +y1, +y2}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Mat{y0, y1, y2}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Mat{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Mat{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Mat{y0, y1, y2}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Eql{+y0, +y1, +y2}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Eql{y0, y1, y2}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Eql{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Eql{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Eql{y0, y1, y2}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Rfl{}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Rfl{}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Rfl{}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Rfl{}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Rfl{}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, Bk.Term.Rwt{+y0, +y1, +y2}} Con{Nv.Pend.fields{0n, +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{0n, t0}, r}, me, path, count(Bk.Term.Mat{k, h, Bk.Term.Rwt{y0, y1, y2}}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Rwt{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, Bk.Term.Rwt{y0, y1, y2}}, tn, me, hd, Con{Nv.Pend.fields{0n, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, Bk.Term.Rwt{y0, y1, y2}}), z), none.some(0n, K.p2.fst({None{} == Some{0n} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, +m} Con{Nv.Pend.fields{1n+(+f), +t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.fields{1n+f, t0}, r}, me, path, count(Bk.Term.Mat{k, h, m}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, m}, tn, me, hd, Con{Nv.Pend.fields{1n+f, t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, m}, tn, me, hd, Con{Nv.Pend.fields{1n+f, t0}, r})), Pc.Room(Bk.Term.Mat{k, h, m}), z), mat.more(k, h, m, f, K.p2.fst({Nv.Mat.fields(Bk.Term.Mat{k, h, m}) == Some{1n+f} : Maybe<&2, Nat>}, Pc.Ok(Pc.Args.ok(r)), sh)))
    case Bk.Term.Mat{+k, +h, +m} Con{Nv.Pend.field{+t0}, +r} True{}:
      +sh => +tree => hdok => no.true(Pc.Claim(Con{Nv.Pend.field{t0}, r}, me, path, count(Bk.Term.Mat{k, h, m}), Pc.Out.needs(Nv.Term.out(sg, Bk.Term.Mat{k, h, m}, tn, me, hd, Con{Nv.Pend.field{t0}, r})), Pc.Out.of(raw, Nv.Term.out(sg, Bk.Term.Mat{k, h, m}, tn, me, hd, Con{Nv.Pend.field{t0}, r})), Pc.Room(Bk.Term.Mat{k, h, m}), z), no.field(Bk.Term.Mat{k, h, m}, t0, r, {==}, sh))
    case Bk.Term.Mat{+k, +h, +m} +du False{}:
      mat.listed(sg, k, h, m, tn, me, hd, du, path, raw, z)
    case Bk.Term.App{+q, +f, +x} +du True{}:
      +sh => +tree => +hdok =>
        +tk = Nv.Head.takes(hd, f)
        +ht = {head.takes(hd, q, f, x, hdok) : Hd.ok(Some{tk}, f)}
        +dead = Cd.Quan.is_dead(q)
        +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
        +pe = {shape.plain(Bk.Term.App{q, f, x}, du, {==}, {==}, sh) : Pc.Ok(Pc.Pends.ok(du))}
        +sf = {on.shape(o, f, du, pe) : Shape(f, Nv.Call.args(o, du))}
        +tf = {on.tree(o, path, me, tree) : Pc.Ok(Ws.Path.ok(On.app(o, path), Nv.Call.in_tree(o, me)))}
        app.of(o, x, sg, tn, du, me, path, raw, dead, q, f, tk, z, mode.ok(tk, Bool.or(Nv.Me.tree(me), dead), x, tn), mode.zero(path, tk, me, x, dead, q, f, tn, tree, ht), pe, tree,
          (term(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, du), On.app(o, path), False{}, Pc.Size.small{}, True{})(sf, tf, ht), (term(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, du), On.app(o, path), False{}, Pc.Size.mid{}, True{})(sf, tf, ht), term(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, du), On.app(o, path), False{}, Pc.Size.large{}, True{})(sf, tf, ht))),
          (term(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, du), On.app(o, path), False{}, Pc.Size.small{}, True{})(sf, tf, ht), (term(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, du), On.app(o, path), False{}, Pc.Size.mid{}, True{})(sf, tf, ht), term(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, du), On.app(o, path), False{}, Pc.Size.large{}, True{})(sf, tf, ht))),
          (term(sg, f, tn, None{}, Some{tk}, Nil{}, False{}, False{}, Pc.Size.small{}, False{}), (term(sg, f, tn, None{}, Some{tk}, Nil{}, False{}, False{}, Pc.Size.mid{}, False{}), term(sg, f, tn, None{}, Some{tk}, Nil{}, False{}, False{}, Pc.Size.large{}, False{}))),
          (term(sg, f, tn, None{}, Some{tk}, Nil{}, False{}, False{}, Pc.Size.small{}, False{}), (term(sg, f, tn, None{}, Some{tk}, Nil{}, False{}, False{}, Pc.Size.mid{}, False{}), term(sg, f, tn, None{}, Some{tk}, Nil{}, False{}, False{}, Pc.Size.large{}, False{}))),
          (term(sg, x, tn, None{}, None{}, Nil{}, False{}, dead, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, dead, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, dead, Pc.Size.large{}, True{})({==}, {==}, {==}))),
          (term(sg, x, tn, None{}, None{}, Nil{}, False{}, dead, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, dead, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, dead, Pc.Size.large{}, True{})({==}, {==}, {==}))))
    case Bk.Term.App{+q, +f, +x} +du False{}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      app.list(Nv.Call.mode(tk, dead, x, tn), sg, tn, dead, q, f, x, tk, z, (term(sg, f, tn, None{}, Some{tk}, Nil{}, False{}, False{}, Pc.Size.small{}, False{}), (term(sg, f, tn, None{}, Some{tk}, Nil{}, False{}, False{}, Pc.Size.mid{}, False{}), term(sg, f, tn, None{}, Some{tk}, Nil{}, False{}, False{}, Pc.Size.large{}, False{}))), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, dead, Pc.Size.small{}, True{})({==}, {==}, {==}), (term(sg, x, tn, None{}, None{}, Nil{}, False{}, dead, Pc.Size.mid{}, True{})({==}, {==}, {==}), term(sg, x, tn, None{}, None{}, Nil{}, False{}, dead, Pc.Size.large{}, True{})({==}, {==}, {==}))))
