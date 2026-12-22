import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Supercompiler/impl.bend as Opt
import ../../Supercompiler/book_proof.bend as BP
import ../../Supercompiler/tier1_opt_proof.bend as T1Opt
import ./impl.bend as Rt

# Backend.Router.eval_id_proof
# ============================
#
# Proves exact Bend2 Eval semantics for the fast-path identity route
# (Router.is_fast_main):
#   1. `RI.bytes_is_data`: Program.bytes(i) is always Data
#   2. `RI.bytes_vals`: Eval.vals(ds, Program.bytes(i), False{}) == True{}
#   3. `RI.bytes_no_step`: Eval.step(ds, Program.bytes(i)) == None{}
#   4. `RI.unbytes_bytes`: Program.unbytes(Program.bytes(i)) == Some{i}
#   5. `RI.fast_main_gives_1`: when Router.is_fast_main(Book.get(ds, "main")) == True{},
#      Program.result(ds, Eval.steps(1n, ds, Program.start(i))) == Some{i}
#   6. `RI.fast_main_unique`: for ANY n, if Program.result(ds, Eval.steps(n, ds, Program.start(i))) == Some{o},
#      then o == i!

def RI.is_true(b: Bool) -> Type:
  match b:
    case True{}: Unit
    case False{}: Empty

def RI.is_none_term(m: Maybe<Bk.Term>) -> Type:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def RI.is_none_bytes(m: Maybe<&2, List<&2, Word(8n)>>) -> Type:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def RI.bit_is_data(b: Bool) -> {El.Term.is_data(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def RI.word_is_data(n: Nat, w: Word(n)) -> {El.Term.is_data(Pg.Program.word(n, w)) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{+b, +t}:
      %Equal.sym(Bool, El.Term.is_data(Pg.Program.bit(b)), True{}, RI.bit_is_data(b)) : {_ && (El.Term.is_data(Pg.Program.word(p, t)) && True{}) == True{} : Bool}
      %Equal.sym(Bool, El.Term.is_data(Pg.Program.word(p, t)), True{}, RI.word_is_data(p, t)) : {_ && True{} == True{} : Bool}
      {==}

def RI.bytes_is_data(bs: List<&2, Word(8n)>) -> {El.Term.is_data(Pg.Program.bytes(bs)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Bool, El.Term.is_data(Pg.Program.word(8n, b)), True{}, RI.word_is_data(8n, b)) : {_ && (El.Term.is_data(Pg.Program.bytes(rest)) && True{}) == True{} : Bool}
      %Equal.sym(Bool, El.Term.is_data(Pg.Program.bytes(rest)), True{}, RI.bytes_is_data(rest)) : {_ && True{} == True{} : Bool}
      {==}

def RI.bit_vals(+ds: List<&2, Bk.Def>, b: Bool) -> {El.Eval.vals(ds, Pg.Program.bit(b), False{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def RI.word_vals(+ds: List<&2, Bk.Def>, n: Nat, w: Word(n)) -> {El.Eval.vals(ds, Pg.Program.word(n, w), False{}) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{+b, +t}:
      %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.bit(b), False{}), True{}, RI.bit_vals(ds, b)) : {_ && (El.Eval.vals(ds, Pg.Program.word(p, t), False{}) && True{}) == True{} : Bool}
      %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.word(p, t), False{}), True{}, RI.word_vals(ds, p, t)) : {_ && True{} == True{} : Bool}
      {==}

def RI.bytes_vals(+ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> {El.Eval.vals(ds, Pg.Program.bytes(bs), False{}) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.word(8n, b), False{}), True{}, RI.word_vals(ds, 8n, b)) : {_ && (El.Eval.vals(ds, Pg.Program.bytes(rest), False{}) && True{}) == True{} : Bool}
      %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.bytes(rest), False{}), True{}, RI.bytes_vals(ds, rest)) : {_ && True{} == True{} : Bool}
      {==}

def RI.bytes_no_step(+ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>) -> {El.Eval.step(ds, Pg.Program.bytes(bs)) == None{} : Maybe<Bk.Term>}:
  BP.BP.val_no_step(ds, Pg.Program.bytes(bs), RI.bytes_vals(ds, bs))

def RI.unword_word(n: Nat, w: Word(n)) -> {Pg.Program.unword(n, Pg.Program.word(n, w)) == Some{w} : Maybe<&2, Word(n)>}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, +t}:
      %Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, Pg.Program.word(p, t)), Some{t}, RI.unword_word(p, t)) : {Pg.Program.unword.con(p, True{}, Some{False{}}, _) == Some{WCon{False{}, t}} : Maybe<&2, Word(1n+p)>}
      {==}
    case 1n+p WCon{True{}, +t}:
      %Equal.sym(Maybe<&2, Word(p)>, Pg.Program.unword(p, Pg.Program.word(p, t)), Some{t}, RI.unword_word(p, t)) : {Pg.Program.unword.con(p, True{}, Some{True{}}, _) == Some{WCon{True{}, t}} : Maybe<&2, Word(1n+p)>}
      {==}

def RI.unbytes_bytes(bs: List<&2, Word(8n)>) -> {Pg.Program.unbytes(Pg.Program.bytes(bs)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Maybe<&2, Word(8n)>, Pg.Program.unword(8n, Pg.Program.word(8n, b)), Some{b}, RI.unword_word(8n, b)) : {Pg.Program.unbytes.con(True{}, _, Pg.Program.unbytes(Pg.Program.bytes(rest))) == Some{Con{b, rest}} : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(Pg.Program.bytes(rest)), Some{rest}, RI.unbytes_bytes(rest)) : {Pg.Program.unbytes.con(True{}, Some{b}, _) == Some{Con{b, rest}} : Maybe<&2, List<&2, Word(8n)>>}
      {==}

# Step proof when main = Lam{q, Var{0n}} with live q

def RI.fast_main_step.q(
  +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +T: Bk.Term, q: Bk.Quan, +o: Bool, +i: List<&2, Word(8n)>,
  hm: {El.Book.get(ds, Pg.Program.name.main()) == Some{Bk.Def{k, T, Bk.Term.Lam{q, Bk.Term.Var{0n}}, o}} : Maybe<Bk.Def>},
  hl: {Rt.Router.is_live(q) == True{} : Bool}
) -> {El.Eval.step(ds, Pg.Program.start(i)) == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      Empty.absurd(
        {El.Eval.step(ds, Pg.Program.start(i)) == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>},
        (%Equal.sym(Bool, False{}, True{}, hl) : RI.is_true(_); Unit{}))
    case Bk.Quan.Q1{}:
      %Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, Pg.Program.name.main()), Some{Bk.Def{k, T, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Var{0n}}, o}}, hm) :
        {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i),
          El.Eval.call.if(True{}, El.Eval.callWalk.def(_, Nil{})),
          El.Eval.waits(El.Eval.callWalk.def(_, Nil{})),
          True{},
          El.Eval.step(ds, Pg.Program.bytes(i)),
          El.Eval.vals(ds, Pg.Program.bytes(i), False{}),
          El.Eval.call.if(El.Eval.vals(ds, Pg.Program.bytes(i), False{}), El.Eval.callWalk.def(_, [El.Arg{Bk.Quan.Q1{}, Pg.Program.bytes(i)}])))
          == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Pg.Program.bytes(i)), None{}, RI.bytes_no_step(ds, i)) :
        {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i),
          None{}, True{}, True{}, _,
          El.Eval.vals(ds, Pg.Program.bytes(i), False{}),
          El.Eval.call.if(El.Eval.vals(ds, Pg.Program.bytes(i), False{}), Some{Some{Pg.Program.bytes(i)}}))
          == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.bytes(i), False{}), True{}, RI.bytes_vals(ds, i)) :
        {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i),
          None{}, True{}, True{}, None{}, _,
          El.Eval.call.if(_, Some{Some{Pg.Program.bytes(i)}}))
          == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, Pg.Program.name.main()), Some{Bk.Def{k, T, Bk.Term.Lam{Bk.Quan.Q2{}, Bk.Term.Var{0n}}, o}}, hm) :
        {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i),
          El.Eval.call.if(True{}, El.Eval.callWalk.def(_, Nil{})),
          El.Eval.waits(El.Eval.callWalk.def(_, Nil{})),
          True{},
          El.Eval.step(ds, Pg.Program.bytes(i)),
          El.Eval.vals(ds, Pg.Program.bytes(i), False{}),
          El.Eval.call.if(El.Eval.vals(ds, Pg.Program.bytes(i), False{}), El.Eval.callWalk.def(_, [El.Arg{Bk.Quan.Q1{}, Pg.Program.bytes(i)}])))
          == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Term.is_data(Pg.Program.bytes(i)), True{}, RI.bytes_is_data(i)) :
        {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i),
          None{}, True{}, True{},
          El.Eval.step(ds, Pg.Program.bytes(i)),
          El.Eval.vals(ds, Pg.Program.bytes(i), False{}),
          El.Eval.call.if(El.Eval.vals(ds, Pg.Program.bytes(i), False{}), El.Eval.walk.if(_, Some{Some{Pg.Program.bytes(i)}})))
          == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Pg.Program.bytes(i)), None{}, RI.bytes_no_step(ds, i)) :
        {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i),
          None{}, True{}, True{}, _,
          El.Eval.vals(ds, Pg.Program.bytes(i), False{}),
          El.Eval.call.if(El.Eval.vals(ds, Pg.Program.bytes(i), False{}), Some{Some{Pg.Program.bytes(i)}}))
          == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.bytes(i), False{}), True{}, RI.bytes_vals(ds, i)) :
        {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i),
          None{}, True{}, True{}, None{}, _,
          El.Eval.call.if(_, Some{Some{Pg.Program.bytes(i)}}))
          == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}
      {==}

def RI.is_id_false(v: Bk.Term, h: {Rt.Router.is_id_term(v) == True{} : Bool}) ->
  Sigma<Bk.Quan, q => Sigma<{Rt.Router.is_live(q) == True{} : Bool}, _ => {v == Bk.Term.Lam{q, Bk.Term.Var{0n}} : Bk.Term}>>:
  match v:
    case Bk.Term.Lam{+q, f}:
      match f:
        case Bk.Term.Var{idx}:
          match idx:
            case 0n:
              Tuple{q, Tuple{h, {==}}}
            case 1n+p:
              Empty.absurd(
                Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Var{1n+p}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>,
                (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Ref{r}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Ref{r}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Ann{a, b}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Ann{a, b}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Let{a, b, c}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Let{a, b, c}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Typ{a}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Typ{a}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Min{a, b}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Min{a, b}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.All{a, b, c}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.All{a, b, c}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Lam{a, b}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Lam{a, b}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.App{a, b, c}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.App{a, b, c}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Sig{a, b, c}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Sig{a, b, c}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Tup{a, b, c}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Tup{a, b, c}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Prj{a}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Prj{a}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Enu{a}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Enu{a}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Lab{a}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Lab{a}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Mat{a, b, c}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Mat{a, b, c}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Efq{}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Efq{}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Eql{a, b, c}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Eql{a, b, c}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Rfl{}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Rfl{}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
        case Bk.Term.Rwt{a, b, c}:
          Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lam{q, Bk.Term.Rwt{a, b, c}} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Var{a}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Var{a} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Ref{a}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Ref{a} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Ann{a, b}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Ann{a, b} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Let{a, b, c}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Let{a, b, c} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Typ{a}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Typ{a} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Min{a, b}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Min{a, b} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.All{a, b, c}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.All{a, b, c} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.App{a, b, c}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.App{a, b, c} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Sig{a, b, c}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Sig{a, b, c} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Tup{a, b, c}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Tup{a, b, c} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Prj{a}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Prj{a} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Enu{a}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Enu{a} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Lab{a}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Lab{a} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Mat{a, b, c}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Mat{a, b, c} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Efq{}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Efq{} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Eql{a, b, c}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Eql{a, b, c} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Rfl{}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Rfl{} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))
    case Bk.Term.Rwt{a, b, c}:
      Empty.absurd(Sigma<Bk.Quan, q2 => Sigma<{Rt.Router.is_live(q2) == True{} : Bool}, _ => {Bk.Term.Rwt{a, b, c} == Bk.Term.Lam{q2, Bk.Term.Var{0n}} : Bk.Term}>>, (%Equal.sym(Bool, False{}, True{}, h) : RI.is_true(_); Unit{}))

def RI.fast_main_step.use(
  +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +i: List<&2, Word(8n)>,
  hm: {El.Book.get(ds, Pg.Program.name.main()) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>},
  pr: Sigma<Bk.Quan, q => Sigma<{Rt.Router.is_live(q) == True{} : Bool}, _ => {v == Bk.Term.Lam{q, Bk.Term.Var{0n}} : Bk.Term}>>
) -> {El.Eval.step(ds, Pg.Program.start(i)) == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}:
  match pr:
    case Tuple{+q, Tuple{hl, hv}}:
      RI.fast_main_step.q(ds, k, T, q, o, i,
        (%hv : {El.Book.get(ds, Pg.Program.name.main()) == Some{Bk.Def{k, T, _, o}} : Maybe<Bk.Def>}; hm),
        hl)

def RI.fast_main_step.of(
  +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  m: Maybe<Bk.Def>,
  hm: {El.Book.get(ds, Pg.Program.name.main()) == m : Maybe<Bk.Def>},
  hf: {Rt.Router.is_fast_main(m) == True{} : Bool}
) -> {El.Eval.step(ds, Pg.Program.start(i)) == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}:
  match m:
    case None{}:
      Empty.absurd(
        {El.Eval.step(ds, Pg.Program.start(i)) == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>},
        (%Equal.sym(Bool, False{}, True{}, hf) : RI.is_true(_); Unit{}))
    case Some{Bk.Def{+k, +T, +v, +o}}:
      RI.fast_main_step.use(ds, k, T, v, o, i, hm, RI.is_id_false(v, hf))

def RI.fast_main_step(
  +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  hf: {Rt.Router.is_fast_main(El.Book.get(ds, Pg.Program.name.main())) == True{} : Bool}
) -> {El.Eval.step(ds, Pg.Program.start(i)) == Some{Pg.Program.bytes(i)} : Maybe<Bk.Term>}:
  RI.fast_main_step.of(ds, i, El.Book.get(ds, Pg.Program.name.main()), {==}, hf)

# MAIN THEOREM 1: When Router.is_fast_main holds, Eval reaches Program.bytes(i)
# in 1 step and Program.result gives Some{i}!
def RI.fast_main_gives_1(
  +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  hf: {Rt.Router.is_fast_main(El.Book.get(ds, Pg.Program.name.main())) == True{} : Bool}
) -> {Pg.Program.result(ds, El.Eval.steps(1n, ds, Pg.Program.start(i))) == Some{i} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Pg.Program.start(i)), Some{Pg.Program.bytes(i)}, RI.fast_main_step(ds, i, hf)) : {Pg.Program.result(ds, _) == Some{i} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Bool, El.Eval.vals(ds, Pg.Program.bytes(i), False{}), True{}, RI.bytes_vals(ds, i)) : {Pg.Program.result.if(_, Pg.Program.bytes(i)) == Some{i} : Maybe<&2, List<&2, Word(8n)>>}
  RI.unbytes_bytes(i)

# Uniqueness: for any n, if Program.result(ds, Eval.steps(n, ds, Program.start(i))) == Some{o},
# then o == i!
def RI.some_bytes_inj(
  +a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>,
  h: {Some{a} == Some{b} : Maybe<&2, List<&2, Word(8n)>>}
) -> {a == b : List<&2, Word(8n)>}:
  Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, m => Maybe.default(&2, List<&2, Word(8n)>, m, a), Some{a}, Some{b}, h)

def RI.run_none(n: Nat, +ds: List<&2, Bk.Def>) -> {El.Eval.run(n, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def RI.result_app_none(ok: Bool, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term) ->
  {Pg.Program.result.if(ok, Bk.Term.App{q, f, x}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def RI.fast_main_unique(
  +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, n: Nat, +o: List<&2, Word(8n)>,
  hf: {Rt.Router.is_fast_main(El.Book.get(ds, Pg.Program.name.main())) == True{} : Bool},
  h: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> {o == i : List<&2, Word(8n)>}:
  match n:
    case 0n:
      +h0 = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{},
        Pg.Program.result.if(El.Eval.vals(ds, Pg.Program.start(i), False{}), Pg.Program.start(i)),
        Some{o},
        Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result.if(El.Eval.vals(ds, Pg.Program.start(i), False{}), Pg.Program.start(i)), None{},
          RI.result_app_none(El.Eval.vals(ds, Pg.Program.start(i), False{}), Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i))),
        h)
      Empty.absurd({o == i : List<&2, Word(8n)>},
        (%h0 : RI.is_none_bytes(_); Unit{}))
    case 1n+0n:
      Equal.sym(List<&2, Word(8n)>, i, o,
        RI.some_bytes_inj(i, o,
          Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{i}, Pg.Program.result(ds, El.Eval.steps(1n, ds, Pg.Program.start(i))), Some{o},
            Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, El.Eval.steps(1n, ds, Pg.Program.start(i))), Some{i},
              RI.fast_main_gives_1(ds, i, hf)),
            h)))
    case 1n+(1n+m):
      Empty.absurd({o == i : List<&2, Word(8n)>},
        (%h : RI.is_none_bytes(_);
         %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Pg.Program.start(i)), Some{Pg.Program.bytes(i)}, RI.fast_main_step(ds, i, hf)) :
           RI.is_none_bytes(Pg.Program.result(ds, El.Eval.run(1n+m, ds, _)));
         %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Pg.Program.bytes(i)), None{}, RI.bytes_no_step(ds, i)) :
           RI.is_none_bytes(Pg.Program.result(ds, El.Eval.run(m, ds, _)));
         %Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), None{}, RI.run_none(m, ds)) :
           RI.is_none_bytes(Pg.Program.result(ds, _));
         Unit{}))

# Supercompiler-composed versions (for Router.compile_opt using Opt.book_tier1):
# When Opt.book_tier1(opt_fuel, ds) simplifies main to an identity lambda:
#   1. The original book ds produces Some{i} in some n steps (via T1Opt.book_tier1_sound).
#   2. Any result o produced by ds in any n steps MUST equal i (via T1Opt.book_tier1_complete).
def RI.fast_opt_main_gives(
  +opt_fuel: U32, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  hf: {Rt.Router.is_fast_main(El.Book.get(Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.name.main())) == True{} : Bool}
) -> Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{i} : Maybe<&2, List<&2, Word(8n)>>}>:
  T1Opt.T1Opt.book_tier1_sound(ds, opt_fuel, i, 1n, i,
    RI.fast_main_gives_1(Opt.Opt.book_tier1(opt_fuel, ds), i, hf))

def RI.fast_opt_main_unique.unpack(
  +opt_fuel: U32, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>,
  hf: {Rt.Router.is_fast_main(El.Book.get(Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.name.main())) == True{} : Bool},
  sub: Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool}, _ => {Pg.Program.result(Opt.Opt.book_tier1(opt_fuel, ds), El.Eval.steps(k, Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>
) -> {o == i : List<&2, Word(8n)>}:
  match sub:
    case Tuple{+k, Tuple{_, hk}}:
      RI.fast_main_unique(Opt.Opt.book_tier1(opt_fuel, ds), i, k, o, hf, hk)

def RI.fast_opt_main_unique(
  +opt_fuel: U32, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>,
  hf: {Rt.Router.is_fast_main(El.Book.get(Opt.Opt.book_tier1(opt_fuel, ds), Pg.Program.name.main())) == True{} : Bool},
  h: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> {o == i : List<&2, Word(8n)>}:
  RI.fast_opt_main_unique.unpack(opt_fuel, ds, i, n, o, hf,
    T1Opt.T1Opt.book_tier1_complete(ds, opt_fuel, i, n, o, h))
