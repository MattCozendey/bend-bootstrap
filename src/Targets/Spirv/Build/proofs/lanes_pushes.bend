import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/may.bend as May
import ../../Machine/proofs/host/turns.bend as Tu
import ../../Machine/proofs/host/serve.bend as Sr
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/wait.bend as Wa
import ../../Shader/impl.bend as Sh
import ../../Machine/group.bend as G
import ../../Machine/proofs/host/quiet.bend as Qu
import ../../Machine/proofs/host/other.bend as Ot
import ../../Machine/proofs/host/rule.bend as Ru
import ../../Machine/proofs/host/mark.bend as Mk
import ../../../../Shared/proofs/u32.bend as Ue
import ../../Machine/proofs/host/kept.bend as Kt
import ./lanes_now.bend as N

# The forks that the steps of the model push
# ==========================================
#
# Turn.half of ./lanes_now.bend looks after each turn whether the machine pushed a fork, and at which pointer. LEMMA quiet: steps that make no cell (../../Machine/proofs/host/quiet.bend) push none.
# LEMMA once: when only the last one makes a cell, there is at most the one of this turn.

def Cfg.half(d: Md.Cfg) -> N.Halfs():
  match d:
    case Md.Cfg.on{+vs, +m, _, _}:
      N.Turn.half(vs, m)
    case _:
      Nil{}

# after the turn from c to d. The end of a dispatch is no turn
def Run.push(run: Maybe<&2, U32>, +d: Md.Cfg) -> N.Halfs():
  match run:
    case Some{0}:
      Nil{}
    case Some{_}:
      Cfg.half(d)
    case None{}:
      Nil{}

def Cfg.push(c: Md.Cfg, +d: Md.Cfg) -> N.Halfs():
  match c:
    case Md.Cfg.on{vs, _, _, _}:
      Run.push(Me.At(U32, vs, 0, 0), d)
    case _:
      Nil{}

# of the first k steps from c on, the first one first
def Pushes(k: Nat, +c: Md.Cfg, +most: U32) -> N.Halfs():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      List.append(&2, N.Half, Cfg.push(c, Md.Step(c, most)), Pushes(p, Md.Step(c, most), most))

def pushes.add(j: Nat, +k: Nat, +c: Md.Cfg, +most: U32) -> {Pushes(Nat.add(j, k), c, most) == List.append(&2, N.Half, Pushes(j, c, most), Pushes(k, Md.Steps(j, c, most), most)) : N.Halfs()}:
  match j:
    case 0n:
      {==}
    case 1n++p:
      +d = Md.Step(c, most)
      +a = Cfg.push(c, d)
      %Equal.sym(N.Halfs(), List.append(&2, N.Half, List.append(&2, N.Half, a, Pushes(p, d, most)), Pushes(k, Md.Steps(p, d, most), most)), List.append(&2, N.Half, a, List.append(&2, N.Half, Pushes(p, d, most), Pushes(k, Md.Steps(p, d, most), most))), K.app.assoc(N.Half, a, Pushes(p, d, most), Pushes(k, Md.Steps(p, d, most), most))) :
        {List.append(&2, N.Half, a, Pushes(Nat.add(p, k), d, most)) == _ : N.Halfs()}
      Equal.cong(N.Halfs(), N.Halfs(), z => List.append(&2, N.Half, a, z), Pushes(Nat.add(p, k), d, most), List.append(&2, N.Half, Pushes(p, d, most), Pushes(k, Md.Steps(p, d, most), most)), pushes.add(p, k, d, most))

# No cell, no fork
# ----------------

def and.no(p: Maybe<&2, U32>) -> {N.Turn.is_fork(Maybe.bind(&2, U32, U32, p, b => Me.Bin.eval(Sh.Bin.and{}, 0, b))) == False{} : Bool}:
  match p:
    case Some{+x}:
      %Equal.sym(U32, U32.and(0, x), 0, Wa.zero.and(x)) : {N.Turn.is_fork(Some{_}) == False{} : Bool}
      {==}
    case None{}:
      {==}

def code.no(b: Bool, +n: U32, +p: Maybe<&2, U32>, +e: {U32.is_eq(n, 49) == b : Bool}, h: {Bool.not(b) == True{} : Bool}) ->
  {N.Turn.is_fork(Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.eq{}, n, 49), +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y)))) == False{} : Bool}:
  match b:
    case True{}:
      K.ff({N.Turn.is_fork(Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.eq{}, n, 49), +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y)))) == False{} : Bool}, h)
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n, 49), False{}, e) : {N.Turn.is_fork(Maybe.bind(&2, U32, U32, Some{Me.Bit(_)}, +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y)))) == False{} : Bool}
      and.no(p)

def fork.no(a: Maybe<&2, U32>, +p: Maybe<&2, U32>, h: {Ot.Not(a) == True{} : Bool}) ->
  {N.Turn.is_fork(Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, a, +n => Maybe.bind(&2, U32, U32, Some{49}, k => Me.Bin.eval(Sh.Bin.eq{}, n, k))), +x => Maybe.bind(&2, U32, U32, p, y => Me.Bin.eval(Sh.Bin.and{}, x, y)))) == False{} : Bool}:
  match a:
    case Some{+n}:
      code.no(U32.is_eq(n, 49), n, p, {==}, h)
    case None{}:
      {==}

# after a turn whose operation makes no cell
def half.no(+ws: List<&2, U32>, +u: Mm.Buffers, h: Ot.After(Me.St{ws, u})) -> {N.Turn.half(ws, u) == Nil{} : N.Halfs()}:
  %Equal.sym(Bool, N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, ws, u)), False{}, fork.no(Me.At(U32, ws, Ma.Code(), 0), Me.Exp.eval(Ma.And(G.IsFrame(Ma.V(Ma.RH())), G.Flags(Ma.V(Ma.RL()))), 0, ws, u), h)) : {N.Half.if(_, ws) == Nil{} : N.Halfs()}
  {==}

def on.no(e: R.End(), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +o: {Qu.Turn.other(vs, m) == True{} : Bool}, +run: {R.Run(Ma.Turn(), 0, 0, vs, m) == e : R.End()}) -> {Cfg.half(Md.On(e, b, r)) == Nil{} : N.Halfs()}:
  match e:
    case Some{Me.St{+ws, +u}}:
      half.no(ws, u, Ot.other(vs, m, Me.St{ws, u}, o, run))
    case None{}:
      {==}

def turn.no(b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +o: {Qu.Turn.other(vs, m) == True{} : Bool}) -> {Cfg.half(Md.Turn(b, vs, m, r)) == Nil{} : N.Halfs()}:
  match b:
    case 0n:
      {==}
    case 1n++p:
      on.no(R.Run(Ma.Turn(), 0, 0, vs, m), vs, m, p, r, o, {==})

# a word that is not zero: the machine takes a turn
def Cases.word(n: Nat, +h: N.Halfs(), +o: Bool) -> Sr.Cases(n, _ => K.P2({h == h : N.Halfs()}, {o == o : Bool})):
  match n:
    case 0n: {==}
    case 1n+p: (r => ({==}, {==}), Cases.word(p, h, o))

def another(w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +d: Md.Cfg, z: {Sr.Zero(Nu.n32(), w) == False{} : Bool}) -> K.P2({Run.push(Some{U32{w}}, d) == Cfg.half(d) : N.Halfs()}, {Qu.Run.other(Some{U32{w}}, vs, m) == Qu.Turn.other(vs, m) : Bool}):
  Sr.lowest(Nu.n32(), x => K.P2({Run.push(Some{U32{x}}, d) == Cfg.half(d) : N.Halfs()}, {Qu.Run.other(Some{U32{x}}, vs, m) == Qu.Turn.other(vs, m) : Bool}), w, z, Cases.word(Nu.n32(), Cfg.half(d), Qu.Turn.other(vs, m)))

def word.no(z: Bool, +w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +e: {Sr.Zero(Nu.n32(), w) == z : Bool}, +o: {Qu.Run.other(Some{U32{w}}, vs, m) == True{} : Bool}) ->
  {Run.push(Some{U32{w}}, Md.Step.on(Some{U32{w}}, vs, m, b, r, most)) == Nil{} : N.Halfs()}:
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), Sr.zero.is(Nu.n32(), w, e)) : {Run.push(Some{U32{_}}, Md.Step.on(Some{U32{_}}, vs, m, b, r, most)) == Nil{} : N.Halfs()}
      {==}
    case False{}:
      +d = Md.Turn(b, vs, m, r)
      +q = another(w, vs, m, d, e)
      +e1 = K.p2.fst({Run.push(Some{U32{w}}, d) == Cfg.half(d) : N.Halfs()}, {Qu.Run.other(Some{U32{w}}, vs, m) == Qu.Turn.other(vs, m) : Bool}, q)
      +e2 = K.p2.snd({Run.push(Some{U32{w}}, d) == Cfg.half(d) : N.Halfs()}, {Qu.Run.other(Some{U32{w}}, vs, m) == Qu.Turn.other(vs, m) : Bool}, q)
      %Equal.sym(Md.Cfg, Md.Step.on(Some{U32{w}}, vs, m, b, r, most), d, Tu.another(w, vs, m, b, r, most, e)) : {Run.push(Some{U32{w}}, _) == Nil{} : N.Halfs()}
      %Equal.sym(N.Halfs(), Run.push(Some{U32{w}}, d), Cfg.half(d), e1) : {_ == Nil{} : N.Halfs()}
      turn.no(b, vs, m, r, (%e2 : {_ == True{} : Bool}; o))

def run.no(x: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +o: {Qu.Run.other(x, vs, m) == True{} : Bool}) -> {Run.push(x, Md.Step.on(x, vs, m, b, r, most)) == Nil{} : N.Halfs()}:
  match x:
    case Some{U32{+w}}:
      word.no(Sr.Zero(Nu.n32(), w), w, vs, m, b, r, most, {==}, o)
    case None{}:
      {==}

def push.no(c: Md.Cfg, +most: U32, +o: {Qu.Cfg.other(c) == True{} : Bool}) -> {Cfg.push(c, Md.Step(c, most)) == Nil{} : N.Halfs()}:
  match c:
    case Md.Cfg.on{+vs, +m, +b, +r}:
      run.no(Me.At(U32, vs, 0, 0), vs, m, b, r, most, o)
    case Md.Cfg.end{_}:
      {==}
    case Md.Cfg.bad{}:
      {==}

# Steps that make no cell
# -----------------------

def Sound(c: Md.Cfg) -> Data:
  {Tu.is_bad(c) == False{} : Bool}

# they are steps of ./sure.bend, and push nothing
def None.pushed(+k: Nat, +c: Md.Cfg, +most: U32) -> Data:
  K.P2({Qu.Steps(k, c, most) == Su.Steps(k, c, most) : Md.Cfg}, {Pushes(k, c, most) == Nil{} : N.Halfs()})

def stuck(k: Nat, +most: U32) -> {Qu.Steps(k, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      stuck(p, most)

# the first step is bad, or it is the step of the model
def first(ok: Bool, +p: Nat, +c: Md.Cfg, +most: U32, k: May.Case(Su.Step(c, most), Md.Step(c, most), May.Cfg.may(c)), +e: {Qu.Cfg.other(c) == ok : Bool}, h: Sound(Qu.Steps(p, Su.Turn.if(ok, Su.Step(c, most)), most)),
  ih: @+d: Md.Cfg -> Sound(Qu.Steps(p, d, most)) -> None.pushed(p, d, most)) -> K.P2({Qu.Steps(p, Su.Turn.if(ok, Su.Step(c, most)), most) == Su.Steps(p, Su.Step(c, most), most) : Md.Cfg}, {Pushes(1n+p, c, most) == Nil{} : N.Halfs()}):
  match ok k:
    case False{} _:
      K.ft(K.P2({Qu.Steps(p, Md.Cfg.bad{}, most) == Su.Steps(p, Su.Step(c, most), most) : Md.Cfg}, {Pushes(1n+p, c, most) == Nil{} : N.Halfs()}), (%stuck(p, most) : Sound(_); h))
    case True{} Inl{+b}:
      K.ft(K.P2({Qu.Steps(p, Su.Step(c, most), most) == Su.Steps(p, Su.Step(c, most), most) : Md.Cfg}, {Pushes(1n+p, c, most) == Nil{} : N.Halfs()}), (%stuck(p, most) : Sound(_); (%b : Sound(Qu.Steps(p, _, most)); h)))
    case True{} Inr{Tuple{+b, _}}:
      +q = ih(Su.Step(c, most))(h)
      +e1 = K.p2.fst({Qu.Steps(p, Su.Step(c, most), most) == Su.Steps(p, Su.Step(c, most), most) : Md.Cfg}, {Pushes(p, Su.Step(c, most), most) == Nil{} : N.Halfs()}, q)
      +e2 = K.p2.snd({Qu.Steps(p, Su.Step(c, most), most) == Su.Steps(p, Su.Step(c, most), most) : Md.Cfg}, {Pushes(p, Su.Step(c, most), most) == Nil{} : N.Halfs()}, q)
      (e1, (%Equal.sym(N.Halfs(), Cfg.push(c, Md.Step(c, most)), Nil{}, push.no(c, most, e)) : {List.append(&2, N.Half, _, Pushes(p, Md.Step(c, most), most)) == Nil{} : N.Halfs()};
        (%b : {Pushes(p, _, most) == Nil{} : N.Halfs()}; e2)))

def none(k: Nat, +c: Md.Cfg, +most: U32, +pl: {Md.Shared(most) == False{} : Bool}, h: Sound(Qu.Steps(k, c, most))) -> None.pushed(k, c, most):
  match k h:
    case 0n _:
      ({==}, {==})
    case 1n++p h0:
      first(Qu.Cfg.other(c), p, c, most, May.step.case(c, most, pl), {==}, h0, +d => g => none(p, d, most, pl, g))

# Steps that keep a rule
# ----------------------
#
# LEMMA within: when each turn on the way keeps the rule q (../../Machine/proofs/host/kept.bend), each fork that the machine pushed there is one that q has.

def All.has(hs: N.Halfs(), +q: Ru.Rule) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{N.Half{lo, _}, rest}:
      Ru.Rule.has(q, lo) && All.has(rest, q)

def all.add(a: N.Halfs(), +b: N.Halfs(), +q: Ru.Rule, ha: {All.has(a, q) == True{} : Bool}, +hb: {All.has(b, q) == True{} : Bool}) -> {All.has(List.append(&2, N.Half, a, b), q) == True{} : Bool}:
  match a ha:
    case Nil{} _:
      hb
    case Con{N.Half{+lo, _}, +rest} +h:
      %Equal.sym(Bool, Ru.Rule.has(q, lo), True{}, K.and.l(Ru.Rule.has(q, lo), All.has(rest, q), h)) : {(_ && All.has(List.append(&2, N.Half, rest, b), q)) == True{} : Bool}
      all.add(rest, b, q, K.and.r(Ru.Rule.has(q, lo), All.has(rest, q), h), hb)

def of.has(x: Maybe<&2, U32>, y: Maybe<&2, U32>, +q: Ru.Rule, h: {Ru.Low.has(q, x) == True{} : Bool}) -> {All.has(N.Half.of(x, y), q) == True{} : Bool}:
  match x y:
    case Some{+a} Some{_}:
      %Equal.sym(Bool, Ru.Rule.has(q, a), True{}, h) : {(_ && True{}) == True{} : Bool}
      {==}
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def if.has(ok: Bool, +ws: List<&2, U32>, +q: Ru.Rule, h: {Bool.or(Bool.not(ok), Ru.Low.has(q, Me.At(U32, ws, Ma.RL(), 0))) == True{} : Bool}) -> {All.has(N.Half.if(ok, ws), q) == True{} : Bool}:
  match ok:
    case True{}:
      of.has(Me.At(U32, ws, Ma.RL(), 0), Me.At(U32, ws, Ma.RH(), 0), q, h)
    case False{}:
      {==}

def fork.same(x: Maybe<&2, U32>) -> {Ru.Is.fork(x) == N.Turn.is_fork(x) : Bool}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

def cfg.has(d: Md.Cfg, +q: Ru.Rule, h: {Ru.Cfg.fine(q, d) == True{} : Bool}) -> {All.has(Cfg.half(d), q) == True{} : Bool}:
  match d:
    case Md.Cfg.on{+ws, +u, _, _}:
      if.has(N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, ws, u)), ws, q, (%fork.same(Me.Exp.eval(N.Turn.forks(), 0, ws, u)) : {Bool.or(Bool.not(_), Ru.Low.has(q, Me.At(U32, ws, Ma.RL(), 0))) == True{} : Bool}; h))
    case Md.Cfg.end{_}:
      {==}
    case Md.Cfg.bad{}:
      {==}

def Cases.push(n: Nat, +hs: N.Halfs()) -> Sr.Cases(n, _ => {hs == hs : N.Halfs()}):
  match n:
    case 0n: {==}
    case 1n+p: (r => {==}, Cases.push(p, hs))

def Bits(x: U32) -> Word(Nu.n32()):
  match x:
    case U32{w}:
      w

# a word that is not zero is not the number 0
def zero.not(b: Bool, +w: Word(Nu.n32()), +z: {Sr.Zero(Nu.n32(), w) == False{} : Bool}, +e: {U32.is_eq(U32{w}, 0) == b : Bool}) -> {U32.is_eq(U32{w}, 0) == False{} : Bool}:
  match b:
    case False{}:
      e
    case True{}:
      K.ft({U32.is_eq(U32{w}, 0) == False{} : Bool}, (%Ue.u32.eq(U32{w}, 0, e) : {Sr.Zero(Nu.n32(), Bits(_)) == False{} : Bool}; z))

def fine.pick(b: Bool, +k: Bool, +y: Bool, h: {b == False{} : Bool}, g: {Bool.pick(Bool, b, k, y) == True{} : Bool}) -> {y == True{} : Bool}:
  match b:
    case True{}:
      K.ft({y == True{} : Bool}, h)
    case False{}:
      g

def word.has(z: Bool, +k: Bool, +y: Bool, +w: Word(Nu.n32()), +d: Md.Cfg, +q: Ru.Rule, +e: {Sr.Zero(Nu.n32(), w) == z : Bool}, h: {Ru.Run.fine(Some{U32{w}}, k, y, q, d) == True{} : Bool}) -> {All.has(Run.push(Some{U32{w}}, d), q) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), Sr.zero.is(Nu.n32(), w, e)) : {All.has(Run.push(Some{U32{_}}, d), q) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(N.Halfs(), Run.push(Some{U32{w}}, d), Cfg.half(d), Sr.lowest(Nu.n32(), x => {Run.push(Some{U32{x}}, d) == Cfg.half(d) : N.Halfs()}, w, e, Cases.push(Nu.n32(), Cfg.half(d)))) : {All.has(_, q) == True{} : Bool}
      cfg.has(d, q, K.and.r(y, Ru.Cfg.fine(q, d), fine.pick(U32.is_eq(U32{w}, 0), k, y && Ru.Cfg.fine(q, d), zero.not(U32.is_eq(U32{w}, 0), w, e, {==}), h)))

def run.has(x: Maybe<&2, U32>, +k: Bool, +y: Bool, +d: Md.Cfg, +q: Ru.Rule, h: {Ru.Run.fine(x, k, y, q, d) == True{} : Bool}) -> {All.has(Run.push(x, d), q) == True{} : Bool}:
  match x:
    case Some{U32{+w}}:
      word.has(Sr.Zero(Nu.n32(), w), k, y, w, d, q, {==}, h)
    case None{}:
      {==}

def push.has(c: Md.Cfg, +d: Md.Cfg, +q: Ru.Rule, +most: U32, h: {Ru.Guard(q, c, d, most) == True{} : Bool}) -> {All.has(Cfg.push(c, d), q) == True{} : Bool}:
  match c:
    case Md.Cfg.on{+vs, +m, _, +r}:
      run.has(Me.At(U32, vs, 0, 0), Ru.Asks.fine(vs, m), Ru.Vars.may(q, Mk.Chosen(vs, m, r), Su.Full(Su.Short(vs, most), vs), Su.Turn.sees(Su.Full(Su.Short(vs, most), vs), m, r, most)), d, q, h)
    case Md.Cfg.end{_}:
      {==}
    case Md.Cfg.bad{}:
      {==}

# The steps of ../../Machine/proofs/host/mark.bend: at a mark the machine makes no cell
def Forks(k: Nat, +c: Md.Cfg, +most: U32) -> N.Halfs():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      List.append(&2, N.Half, Bool.pick(N.Halfs(), Mk.Cfg.mark(c), Nil{}, Cfg.push(c, Su.Step(c, most))), Forks(p, Mk.Step(c, most), most))

def fork.has(mark: Bool, +c: Md.Cfg, +q: Ru.Rule, +most: U32, +y: Bool, h: {Bool.pick(Bool, mark, y, Ru.Guard(q, c, Su.Step(c, most), most)) == True{} : Bool}) -> {All.has(Bool.pick(N.Halfs(), mark, Nil{}, Cfg.push(c, Su.Step(c, most))), q) == True{} : Bool}:
  match mark:
    case True{}:
      {==}
    case False{}:
      push.has(c, Su.Step(c, most), q, most, h)

def within(k: Nat, +q: Ru.Rule, +c: Md.Cfg, +most: U32, h: {Kt.Steps.kept(q, k, c, most) == True{} : Bool}) -> {All.has(Forks(k, c, most), q) == True{} : Bool}:
  match k h:
    case 0n _:
      {==}
    case 1n++p +h0:
      +d = Mk.Step(c, most)
      all.add(Bool.pick(N.Halfs(), Mk.Cfg.mark(c), Nil{}, Cfg.push(c, Su.Step(c, most))), Forks(p, d, most), q, fork.has(Mk.Cfg.mark(c), c, q, most, Mk.Mark.may(Ru.Rule.zo(q), c, Mk.Mark(c)), K.and.l(Kt.Step.kept(q, c, most), Kt.Steps.kept(q, p, d, most), h0)), within(p, q, d, most, K.and.r(Kt.Step.kept(q, c, most), Kt.Steps.kept(q, p, d, most), h0)))
