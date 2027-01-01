# Facts about Wasm: calls
# =======================
#
# A call takes its words from the stack, the last one on top, asks the engine
# for one more frame, and runs the function's code in it. A tail call takes
# the place of its caller and asks for nothing.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/exec.bend as Ex
import ../../Model/impl.bend as Wm
import ../../../../Shared/proofs/kit.bend as K
import ./run.bend as R
import ./step.bend as S
import ../../../../Shared/proofs/nums.bend as Nu

# The words of a call
# -------------------

def Vals() -> Data:
  List<&2, Sx.Wasm.Value>

# the words ws on the stack st, the last one on top
def Args(ws: Vals(), st: Vals()) -> Vals():
  K.rev(Sx.Wasm.Value, ws, st)

def args.app(+ws: Vals(), +st: Vals()) -> {K.app(Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{}), st) == Args(ws, st) : Vals()}:
  K.rev.app(Sx.Wasm.Value, ws, Nil{}, st)

def args.len(+ws: Vals()) -> {K.len(Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{})) == K.len(Sx.Wasm.Value, ws) : Nat}:
  Equal.trans(Nat, K.len(Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{})), Nat.add(K.len(Sx.Wasm.Value, ws), 0n), K.len(Sx.Wasm.Value, ws),
    K.rev.len(Sx.Wasm.Value, ws, Nil{}), K.add.zero(K.len(Sx.Wasm.Value, ws)))

def args.twice(+ws: Vals()) -> {List.reverse(&2, Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{})) == ws : Vals()}:
  Equal.trans(Vals(), K.rev(Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{}), Nil{}), K.app(Sx.Wasm.Value, ws, Nil{}), ws,
    K.rev.rev(Sx.Wasm.Value, ws, Nil{}, Nil{}), K.app.nil(Sx.Wasm.Value, ws))

# they leave the stack in their order
def args.take(+ws: Vals(), +st: Vals()) -> {List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, Args(ws, st), K.len(Sx.Wasm.Value, ws))) == ws : Vals()}:
  %args.app(ws, st) : {List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, _, K.len(Sx.Wasm.Value, ws))) == ws : Vals()}
  %args.len(ws) : {List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{}), st), _)) == ws : Vals()}
  %Equal.sym(Vals(), List.take(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{}), st), K.len(Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{}))), K.rev(Sx.Wasm.Value, ws, Nil{}),
    K.take.app(Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{}), st)) : {List.reverse(&2, Sx.Wasm.Value, _) == ws : Vals()}
  args.twice(ws)

def args.drop(+ws: Vals(), +st: Vals()) -> {List.drop(&2, Sx.Wasm.Value, Args(ws, st), K.len(Sx.Wasm.Value, ws)) == st : Vals()}:
  %args.app(ws, st) : {List.drop(&2, Sx.Wasm.Value, _, K.len(Sx.Wasm.Value, ws)) == st : Vals()}
  %args.len(ws) : {List.drop(&2, Sx.Wasm.Value, K.app(Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{}), st), _) == st : Vals()}
  K.drop.app(Sx.Wasm.Value, K.rev(Sx.Wasm.Value, ws, Nil{}), st)

# the locals of a function: its words, then its own ones at 0
def Locals(ws: Vals(), ls: List<&2, Sx.Wasm.Valtype>) -> Vals():
  List.append(&2, Sx.Wasm.Value, ws, Ex.Wasm.defaults(ls))

def defaults(n: Nat) -> {Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, n, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}})) == List.replicate(Sx.Wasm.Value, n, S.V(Word.zero(Nu.n64()))) : Vals()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Vals(), Vals(), l => Con{S.V(Word.zero(Nu.n64())), l}, Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, p, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}})), List.replicate(Sx.Wasm.Value, p, S.V(Word.zero(Nu.n64()))), defaults(p))

# The engine's answers
# --------------------

# whether the engine grants a call of the code
def Env.grants(e: S.Env) -> Bool:
  match e:
    case S.Env{_, _, callers, cs}:
      Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers))

# its answers after this one
def Env.asked(e: S.Env) -> List<&2, Nat>:
  match e:
    case S.Env{_, _, _, cs}:
      List.drop(&2, Nat, cs, 1n)

def Env.refused(e: S.Env, s: Ex.Wasm.Store) -> R.Cfg:
  match e:
    case S.Env{_, _, _, cs}:
      R.Cfg.off{R.End.refused{}, s, List.drop(&2, Nat, cs, 1n)}

# an engine that holds n frames grants a call that makes k <= n
def holds(cs: List<&2, Nat>, +n: Nat, +k: Nat, +h: {Wm.Wasm.holds(cs, n) == True{} : Bool}, +l: {Nat.is_le(k, n) == True{} : Bool}) -> {Wm.Wasm.grants.call(cs, k) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.le.trans(k, n, c, l, K.and.l(Nat.is_le(n, c), Wm.Wasm.holds(rest, n), h))

def holds.next(cs: List<&2, Nat>, +n: Nat, h: {Wm.Wasm.holds(cs, n) == True{} : Bool}) -> {Wm.Wasm.holds(List.drop(&2, Nat, cs, 1n), n) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Equal.sym(List<&2, Nat>, List.drop(&2, Nat, rest, 0n), rest, K.drop.zero(Nat, rest)) : {Wm.Wasm.holds(_, n) == True{} : Bool}
      K.and.r(Nat.is_le(n, c), Wm.Wasm.holds(rest, n), h)

# Calls
# -----

# the frame of a function's code body, with the locals vs
def Callee(body: List<&2, Sx.Wasm.Instr>, vs: Vals()) -> Ex.Wasm.Frame:
  Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, vs}

def called(e: S.Env, fr: Ex.Wasm.Frame, k: List<&2, Sx.Wasm.Instr>, st: Vals(), ls: Vals(), s: Ex.Wasm.Store) -> R.Cfg:
  match e:
    case S.Env{labels, results, +callers, +cs}:
      R.Cfg.called(Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)), Con{fr, Con{Ex.Wasm.Frame{k, labels, results, st, ls}, callers}}, s, List.drop(&2, Nat, cs, 1n))

# the function f of a module has the type index t, the type of the words ps to
# one, the locals vs of its own and the code body
def Is(-fx: Ex.Wasm.Fixed, -f: U32, -t: U32, -ps: List<&2, Sx.Wasm.Valtype>, -vs: List<&2, Sx.Wasm.Valtype>, -body: List<&2, Sx.Wasm.Instr>) -> Data:
  K.P2({Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f) == Some{Sx.Wasm.Func{t, vs, body}} : Maybe<&2, Sx.Wasm.Func>},
    {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t) == Some{Sx.Wasm.Functype{ps, [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}]}} : Maybe<&2, Sx.Wasm.Functype>})

# what a call (tail: a tail call) of such a function with the words ws does
def of(-ps: List<&2, Sx.Wasm.Valtype>, +vs: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +tail: Bool, +ws: Vals(),
  +k: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: Vals(), +ls: Vals(), +s: Ex.Wasm.Store,
  hn: {List.length(&2, Sx.Wasm.Valtype, ps) == K.len(Sx.Wasm.Value, ws) : Nat}) ->
  {Ex.Wasm.step.invoke.of(Some{Sx.Wasm.Functype{ps, [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}]}}, vs, body, tail, k, labels, results, Args(ws, st), ls, s) ==
    Ex.Wasm.step.called(tail, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}:
  %Equal.sym(Nat, List.length(&2, Sx.Wasm.Valtype, ps), K.len(Sx.Wasm.Value, ws), hn) :
    {Ex.Wasm.step.called(tail, Callee(body, Locals(List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, Args(ws, st), _)), vs)),
      Ex.Wasm.Frame{k, labels, results, List.drop(&2, Sx.Wasm.Value, Args(ws, st), _), ls}, s) ==
      Ex.Wasm.step.called(tail, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}
  %Equal.sym(Vals(), List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, Args(ws, st), K.len(Sx.Wasm.Value, ws))), ws, args.take(ws, st)) :
    {Ex.Wasm.step.called(tail, Callee(body, Locals(_, vs)), Ex.Wasm.Frame{k, labels, results, List.drop(&2, Sx.Wasm.Value, Args(ws, st), K.len(Sx.Wasm.Value, ws)), ls}, s) ==
      Ex.Wasm.step.called(tail, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}
  %Equal.sym(Vals(), List.drop(&2, Sx.Wasm.Value, Args(ws, st), K.len(Sx.Wasm.Value, ws)), st, args.drop(ws, st)) :
    {Ex.Wasm.step.called(tail, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, _, ls}, s) ==
      Ex.Wasm.step.called(tail, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}
  {==}

def invoke(+fx: Ex.Wasm.Fixed, -f: U32, -t: U32, -ps: List<&2, Sx.Wasm.Valtype>, +vs: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +tail: Bool, +ws: Vals(),
  +k: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: Vals(), +ls: Vals(), +s: Ex.Wasm.Store,
  h: Is(fx, f, t, ps, vs, body), hn: {List.length(&2, Sx.Wasm.Valtype, ps) == K.len(Sx.Wasm.Value, ws) : Nat}) ->
  {Ex.Wasm.step.invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), tail, k, labels, results, Args(ws, st), ls, s) ==
    Ex.Wasm.step.called(tail, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}:
  (hf, ht) = h
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), Some{Sx.Wasm.Func{t, vs, body}}, hf) :
    {Ex.Wasm.step.invoke(fx, _, tail, k, labels, results, Args(ws, st), ls, s) == Ex.Wasm.step.called(tail, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t), Some{Sx.Wasm.Functype{ps, [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}]}}, ht) :
    {Ex.Wasm.step.invoke.of(_, vs, body, tail, k, labels, results, Args(ws, st), ls, s) == Ex.Wasm.step.called(tail, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}
  of(ps, vs, body, tail, ws, k, labels, results, st, ls, s, hn)

# a call
def call(+fx: Ex.Wasm.Fixed, e: S.Env, -f: U32, -t: U32, -ps: List<&2, Sx.Wasm.Valtype>, +vs: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +ws: Vals(),
  +k: List<&2, Sx.Wasm.Instr>, +st: Vals(), +ls: Vals(), +s: Ex.Wasm.Store,
  h: Is(fx, f, t, ps, vs, body), hn: {List.length(&2, Sx.Wasm.Valtype, ps) == K.len(Sx.Wasm.Value, ws) : Nat}) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.call{f}, k}, Args(ws, st), ls, s)) == called(e, Callee(body, Locals(ws, vs)), k, st, ls, s) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      Equal.cong(Ex.Wasm.Step, R.Cfg, x => R.Cfg.stepped(x, callers, cs),
        Ex.Wasm.step.invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), False{}, k, labels, results, Args(ws, st), ls, s),
        Ex.Wasm.step.called(False{}, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s),
        invoke(fx, f, t, ps, vs, body, False{}, ws, k, labels, results, st, ls, s, h, hn))

# that the engine grants: the function runs, and its caller waits
def granted(e: S.Env, -body: List<&2, Sx.Wasm.Instr>, -vs: Vals(), -k: List<&2, Sx.Wasm.Instr>, -st: Vals(), -ls: Vals(), -s: Ex.Wasm.Store, h: {Env.grants(e) == True{} : Bool}) ->
  {called(e, Callee(body, vs), k, st, ls, s) == S.At(S.Env.top(S.Env.frames(e, k, st, ls), Env.asked(e)), body, Nil{}, vs, s) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      Equal.cong(Bool, R.Cfg, b => R.Cfg.called(b, Con{Callee(body, vs), Con{Ex.Wasm.Frame{k, labels, results, st, ls}, callers}}, s, List.drop(&2, Nat, cs, 1n)),
        Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)), True{}, h)

# that it refuses: the run ends
def refused(e: S.Env, -fr: Ex.Wasm.Frame, -k: List<&2, Sx.Wasm.Instr>, -st: Vals(), -ls: Vals(), -s: Ex.Wasm.Store, h: {Env.grants(e) == False{} : Bool}) ->
  {called(e, fr, k, st, ls, s) == Env.refused(e, s) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      Equal.cong(Bool, R.Cfg, b => R.Cfg.called(b, Con{fr, Con{Ex.Wasm.Frame{k, labels, results, st, ls}, callers}}, s, List.drop(&2, Nat, cs, 1n)),
        Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)), False{}, h)

# Tail calls
# ----------

# where the next function's code is, in the place of this one
def Env.tail(e: S.Env) -> S.Env:
  match e:
    case S.Env{_, _, callers, cs}:
      S.Env.top(callers, cs)

def tail(+fx: Ex.Wasm.Fixed, e: S.Env, -f: U32, -t: U32, -ps: List<&2, Sx.Wasm.Valtype>, +vs: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +ws: Vals(),
  +k: List<&2, Sx.Wasm.Instr>, +st: Vals(), +ls: Vals(), +s: Ex.Wasm.Store,
  h: Is(fx, f, t, ps, vs, body), hn: {List.length(&2, Sx.Wasm.Valtype, ps) == K.len(Sx.Wasm.Value, ws) : Nat}) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.return_call{f}, k}, Args(ws, st), ls, s)) == S.At(Env.tail(e), body, Nil{}, Locals(ws, vs), s) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      Equal.cong(Ex.Wasm.Step, R.Cfg, x => R.Cfg.stepped(x, callers, cs),
        Ex.Wasm.step.invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), True{}, k, labels, results, Args(ws, st), ls, s),
        Ex.Wasm.step.called(True{}, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s),
        invoke(fx, f, t, ps, vs, body, True{}, ws, k, labels, results, st, ls, s, h, hn))

def checked(+fx: Ex.Wasm.Fixed, -f: U32, +t: U32, -ps: List<&2, Sx.Wasm.Valtype>, +vs: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +ws: Vals(),
  +k: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +st: Vals(), +ls: Vals(), +s: Ex.Wasm.Store,
  h: Is(fx, f, t, ps, vs, body), hn: {List.length(&2, Sx.Wasm.Valtype, ps) == K.len(Sx.Wasm.Value, ws) : Nat}, hc: {Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), t, t) == True{} : Bool}) ->
  {Ex.Wasm.step.checked(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), t, True{}, k, labels, results, Args(ws, st), ls, s) ==
    Ex.Wasm.step.called(True{}, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}:
  (hf, ht) = h
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), Some{Sx.Wasm.Func{t, vs, body}}, hf) :
    {Ex.Wasm.step.checked(fx, _, t, True{}, k, labels, results, Args(ws, st), ls, s) == Ex.Wasm.step.called(True{}, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}
  %Equal.sym(Bool, Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), t, t), True{}, hc) :
    {Ex.Wasm.step.checked.if(_, s, s2 => Ex.Wasm.step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t), vs, body, True{}, k, labels, results, Args(ws, st), ls, s2)) ==
      Ex.Wasm.step.called(True{}, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t), Some{Sx.Wasm.Functype{ps, [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}]}}, ht) :
    {Ex.Wasm.step.invoke.of(_, vs, body, True{}, k, labels, results, Args(ws, st), ls, s) == Ex.Wasm.step.called(True{}, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s) : Ex.Wasm.Step}
  of(ps, vs, body, True{}, ws, k, labels, results, st, ls, s, hn)

# the entry i of the table 0 is the function f
def Entry(-s: Ex.Wasm.Store, -i: U32, -f: U32) -> Data:
  {Ex.Wasm.table.entry(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), 0), Ex.Wasm.addr(S.I(i))) == Some{Sx.Wasm.Value.func{f}} : Maybe<&2, Sx.Wasm.Value>}

# a tail call of the function whose number i is on the stack
def goto(+fx: Ex.Wasm.Fixed, e: S.Env, -i: U32, -f: U32, +t: U32, -ps: List<&2, Sx.Wasm.Valtype>, +vs: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +ws: Vals(),
  +k: List<&2, Sx.Wasm.Instr>, +st: Vals(), +ls: Vals(), +s: Ex.Wasm.Store,
  h: Is(fx, f, t, ps, vs, body), hn: {List.length(&2, Sx.Wasm.Valtype, ps) == K.len(Sx.Wasm.Value, ws) : Nat},
  hi: Entry(s, i, f), hc: {Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), t, t) == True{} : Bool}) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.return_call_indirect{0, t}, k}, Con{S.I(i), Args(ws, st)}, ls, s)) == S.At(Env.tail(e), body, Nil{}, Locals(ws, vs), s) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.table.entry(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), 0), Ex.Wasm.addr(S.I(i))), Some{Sx.Wasm.Value.func{f}}, hi) :
        {R.Cfg.stepped(Ex.Wasm.step.indirect(fx, _, t, True{}, k, labels, results, Args(ws, st), ls, s), callers, cs) == S.At(S.Env.top(callers, cs), body, Nil{}, Locals(ws, vs), s) : R.Cfg}
      Equal.cong(Ex.Wasm.Step, R.Cfg, x => R.Cfg.stepped(x, callers, cs),
        Ex.Wasm.step.checked(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), t, True{}, k, labels, results, Args(ws, st), ls, s),
        Ex.Wasm.step.called(True{}, Callee(body, Locals(ws, vs)), Ex.Wasm.Frame{k, labels, results, st, ls}, s),
        checked(fx, f, t, ps, vs, body, ws, k, labels, results, st, ls, s, h, hn, hc))

# when that function has another type, the run ends
def goto.other(+fx: Ex.Wasm.Fixed, e: S.Env, -i: U32, -f: U32, -t: U32, -y: U32, -vs: List<&2, Sx.Wasm.Valtype>, -body: List<&2, Sx.Wasm.Instr>, -k: List<&2, Sx.Wasm.Instr>, -st: Vals(), -ls: Vals(), -s: Ex.Wasm.Store,
  hf: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f) == Some{Sx.Wasm.Func{t, vs, body}} : Maybe<&2, Sx.Wasm.Func>}, hi: Entry(s, i, f), hc: {Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), t, y) == False{} : Bool}) ->
  {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.return_call_indirect{0, y}, k}, Con{S.I(i), st}, ls, s)) == S.Env.traps(e, s) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.table.entry(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), 0), Ex.Wasm.addr(S.I(i))), Some{Sx.Wasm.Value.func{f}}, hi) :
        {R.Cfg.stepped(Ex.Wasm.step.indirect(fx, _, y, True{}, k, labels, results, st, ls, s), callers, cs) == R.Cfg.off{R.End.trap{}, s, cs} : R.Cfg}
      %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), Some{Sx.Wasm.Func{t, vs, body}}, hf) :
        {R.Cfg.stepped(Ex.Wasm.step.checked(fx, _, y, True{}, k, labels, results, st, ls, s), callers, cs) == R.Cfg.off{R.End.trap{}, s, cs} : R.Cfg}
      %Equal.sym(Bool, Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), t, y), False{}, hc) :
        {R.Cfg.stepped(Ex.Wasm.step.checked.if(_, s, s2 => Ex.Wasm.step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t), vs, body, True{}, k, labels, results, st, ls, s2)), callers, cs) == R.Cfg.off{R.End.trap{}, s, cs} : R.Cfg}
      {==}
