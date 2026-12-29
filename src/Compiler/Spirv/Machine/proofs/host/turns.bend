import Base
import ../../../../../Shared/outcome.bend as Oc
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/u32.bend as U
import ../../../../../Spirv/impl.bend as Sv
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/lane.bend as L
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/loop.bend as Lo
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ./model.bend as M
import ./serve.bend as Sr

# The turns of the model are those of the machine's loop
# ======================================================

# Where no step goes on
# ---------------------

def is_bad(c: M.Cfg) -> Bool:
  match c:
    case M.Cfg.bad{}:
      True{}
    case _:
      False{}

def is_on(c: M.Cfg) -> Bool:
  match c:
    case M.Cfg.on{_, _, _, _}:
      True{}
    case _:
      False{}

def stuck(k: Nat, +most: U32) -> {M.Steps(k, M.Cfg.bad{}, most) == M.Cfg.bad{} : M.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      stuck(p, most)

def ended(k: Nat, +o: Oc.Outcome, +most: U32) -> {M.Steps(k, M.Cfg.end{o}, most) == M.Cfg.end{o} : M.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      ended(p, o, most)

def not_bad(-G: Type, +k: Nat, +most: U32, +c: M.Cfg, e: {M.Steps(k, M.Cfg.bad{}, most) == c : M.Cfg}, ok: {is_bad(c) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, is_bad(c), False{}, Equal.cong(M.Cfg, Bool, x => is_bad(x), M.Cfg.bad{}, c,
    Equal.trans(M.Cfg, M.Cfg.bad{}, M.Steps(k, M.Cfg.bad{}, most), c, Equal.sym(M.Cfg, M.Steps(k, M.Cfg.bad{}, most), M.Cfg.bad{}, stuck(k, most)), e)), ok))

# Whether the machine takes another turn
# --------------------------------------

def another(w: Word(32n), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +most: U32, z: {Sr.Zero(32n, w) == False{} : Bool}) ->
  {M.Step.on(Some{U32{w}}, vs, m, b, r, most) == M.Turn(b, vs, m, r) : M.Cfg}:
  match w:
    case WCon{True{}, _}:
      {==}
    case WCon{False{}, WCon{True{}, _}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{True{}, _}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      K.ft({M.Step.on(Some{0}, vs, m, b, r, most) == M.Turn(b, vs, m, r) : M.Cfg}, z)

def is_zero(z: Bool, +w: Word(32n), e: {Sr.Zero(32n, w) == z : Bool}, n: {U32.is_ne(U32{w}, 0) == True{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%Sr.zero.is(32n, w, e) : {U32.is_ne(U32{_}, 0) == True{} : Bool}; n))
    case False{}:
      {==}

# The loop
# --------

def stops(+t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, e: {Me.Exp.eval(t, n, vs, m) == Some{0} : Maybe<&2, U32>}) -> {Lo.Loop.run(0n, t, b, n, vs, m) == Some{Me.St{vs, m}} : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, m), Some{0}, e) :
    {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}})) == Some{Me.St{vs, m}} : Maybe<&2, Me.St>}
  {==}

def goes(+j: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, e: {Me.Exp.eval(t, n, vs, m) == Some{x} : Maybe<&2, U32>}, z: {U32.is_ne(x, 0) == True{} : Bool},
  g: {Me.Code.run(b, n, 0, 0, vs, m) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) -> {Lo.Loop.run(1n+j, t, b, n, vs, m) == Lo.Loop.run(j, t, b, n, ws, ds) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, m), Some{x}, e) :
    {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(j, t, b, n, ws, ds)), Some{Me.St{vs, m}}))
      == Lo.Loop.run(j, t, b, n, ws, ds) : Maybe<&2, Me.St>}
  %Equal.sym(Bool, U32.is_ne(x, 0), True{}, z) :
    {Bool.pick(Maybe<&2, Me.St>, _, Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(j, t, b, n, ws, ds)), Some{Me.St{vs, m}}) == Lo.Loop.run(j, t, b, n, ws, ds) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(b, n, 0, 0, vs, m), Some{Me.St{ws, ds}}, g) :
    {Me.St.then(_, ws => ds => Lo.Loop.run(j, t, b, n, ws, ds)) == Lo.Loop.run(j, t, b, n, ws, ds) : Maybe<&2, Me.St>}
  {==}

# the loop for j turns, and what comes after it
def Tail(+j: Nat, +vs: List<&2, U32>, +m: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.St.then(Lo.Loop.run(j, Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), 0, vs, m), ws => ds => Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, ws, ds))

# A dispatch
# ----------

# after j turns, b at most, it is over, with k steps left of n
def Ends(+n: Nat, +b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg) -> Data:
  Sigma<&2, &2, Nat, +j => Sigma<&2, &2, Me.St, +s => Sigma<&2, &2, Nat, +k => K.P2(K.P2(L.Le(j, b), {Tail(j, vs, m) == Some{s} : Maybe<&2, Me.St>}),
    K.P2({n == 1n+Nat.add(j, k) : Nat}, {M.Steps(k, M.Over(Some{s}, r, most), most) == c : M.Cfg}))>>>

def Split(+n: Nat, +b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg) -> Data:
  Either<&2, &2, Ends(n, b, vs, m, r, most, c), K.P2(L.Le(n, b), {is_on(c) == True{} : Bool})>

def up(+p: Nat, +q: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +ws: List<&2, U32>, +ds: Mm.Buffers, g: @+j: Nat -> {Tail(1n+j, vs, m) == Tail(j, ws, ds) : Maybe<&2, Me.St>},
  h: Split(p, q, ws, ds, r, most, c)) -> Split(1n+p, 1n+q, vs, m, r, most, c):
  match h:
    case Inl{(+j, (+s, (+k, ((a, e), (d, u)))))}:
      Inl{(1n+j, (s, (k, ((a, Equal.trans(Maybe<&2, Me.St>, Tail(1n+j, vs, m), Tail(j, ws, ds), Some{s}, g(j), e)), (Equal.cong(Nat, Nat, x => 1n+x, p, 1n+Nat.add(j, k), d), u)))))}
    case Inr{(a, o)}:
      Inr{(a, o)}

def not.f(a: Bool, h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, h)

def over(y: Maybe<&2, Me.St>, +p: Nat, +b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +ok: {is_bad(c) == False{} : Bool}, +x: {Me.At(U32, vs, 0, 0) == Some{0} : Maybe<&2, U32>},
  +g: {Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m) == y : Maybe<&2, Me.St>}, +e: {M.Steps(p, M.Over(y, r, most), most) == c : M.Cfg}) -> Split(1n+p, b, vs, m, r, most, c):
  match y:
    case None{}:
      not_bad(Split(1n+p, b, vs, m, r, most, c), p, most, c, e, ok)
    case Some{+s}:
      Inl{(0n, (s, (p, ((K.le.of_zero(b),
        (%Equal.sym(Maybe<&2, Me.St>, Lo.Loop.run(0n, Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), 0, vs, m), Some{Me.St{vs, m}}, stops(Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), 0, vs, m, x)) :
          {Me.St.then(_, ws => ds => Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, ws, ds)) == Some{s} : Maybe<&2, Me.St>}; g)), ({==}, e)))))}

def Again(+p: Nat, +r: M.Rest, +most: U32, +c: M.Cfg) -> Type:
  @+b: Nat -> @+vs: List<&2, U32> -> @+m: Mm.Buffers -> @e: {M.Steps(p, M.Cfg.on{vs, m, b, r}, most) == c : M.Cfg} -> Split(p, b, vs, m, r, most, c)

def turn(y: Maybe<&2, Me.St>, +p: Nat, +q: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +ok: {is_bad(c) == False{} : Bool}, +a: U32, +x: {Me.At(U32, vs, 0, 0) == Some{a} : Maybe<&2, U32>},
  +z: {U32.is_ne(a, 0) == True{} : Bool}, +g: {Me.Code.run(Ck.B(Ma.Machine.shader()), 0, 0, 0, vs, m) == y : Maybe<&2, Me.St>}, +e: {M.Steps(p, M.On(y, q, r), most) == c : M.Cfg}, ih: Again(p, r, most, c)) ->
  Split(1n+p, 1n+q, vs, m, r, most, c):
  match y:
    case None{}:
      not_bad(Split(1n+p, 1n+q, vs, m, r, most, c), p, most, c, e, ok)
    case Some{Me.St{+ws, +ds}}:
      up(p, q, vs, m, r, most, c, ws, ds, +j => Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, l => Me.St.then(l, ws => ds => Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, ws, ds)),
        Lo.Loop.run(1n+j, Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), 0, vs, m), Lo.Loop.run(j, Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), 0, ws, ds),
        goes(j, Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), 0, vs, m, a, ws, ds, x, z, g)), ih(q)(ws)(ds)(e))

def turns(b: Nat, +p: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +ok: {is_bad(c) == False{} : Bool}, +a: U32, +x: {Me.At(U32, vs, 0, 0) == Some{a} : Maybe<&2, U32>},
  +z: {U32.is_ne(a, 0) == True{} : Bool}, +e: {M.Steps(p, M.Turn(b, vs, m, r), most) == c : M.Cfg}, ih: Again(p, r, most, c)) -> Split(1n+p, b, vs, m, r, most, c):
  match b:
    case 0n:
      not_bad(Split(1n+p, 0n, vs, m, r, most, c), p, most, c, e, ok)
    case 1n++q:
      turn(Me.Code.run(Ck.B(Ma.Machine.shader()), 0, 0, 0, vs, m), p, q, vs, m, r, most, c, ok, a, x, z, {==}, e, ih)

def either(z: Bool, +w: Word(32n), +p: Nat, +b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +ok: {is_bad(c) == False{} : Bool}, +x: {Me.At(U32, vs, 0, 0) == Some{U32{w}} : Maybe<&2, U32>},
  +n: {U32.is_ne(U32{w}, 0) == z : Bool}, +e: {M.Steps(p, M.Step.on(Some{U32{w}}, vs, m, b, r, most), most) == c : M.Cfg}, ih: Again(p, r, most, c)) -> Split(1n+p, b, vs, m, r, most, c):
  match z:
    case True{}:
      turns(b, p, vs, m, r, most, c, ok, U32{w}, x, n, (%another(w, vs, m, b, r, most, is_zero(Sr.Zero(32n, w), w, {==}, n)) : {M.Steps(p, _, most) == c : M.Cfg}; e), ih)
    case False{}:
      +o = U.u32.eq(U32{w}, 0, not.f(U32.is_eq(U32{w}, 0), n))
      over(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), p, b, vs, m, r, most, c, ok, (%o : {Me.At(U32, vs, 0, 0) == Some{_} : Maybe<&2, U32>}; x), {==},
        (%o : {M.Steps(p, M.Step.on(Some{_}, vs, m, b, r, most), most) == c : M.Cfg}; e))

def step(y: Maybe<&2, U32>, +p: Nat, +b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +ok: {is_bad(c) == False{} : Bool}, +x: {Me.At(U32, vs, 0, 0) == y : Maybe<&2, U32>},
  +e: {M.Steps(p, M.Step.on(y, vs, m, b, r, most), most) == c : M.Cfg}, ih: Again(p, r, most, c)) -> Split(1n+p, b, vs, m, r, most, c):
  match y:
    case None{}:
      not_bad(Split(1n+p, b, vs, m, r, most, c), p, most, c, e, ok)
    case Some{U32{+w}}:
      either(U32.is_ne(U32{w}, 0), w, p, b, vs, m, r, most, c, ok, x, {==}, e, ih)

# LAW: n steps of the model from the inside of a dispatch come to its end, or are no more than its turns
def split(n: Nat, +b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +e: {M.Steps(n, M.Cfg.on{vs, m, b, r}, most) == c : M.Cfg}, +ok: {is_bad(c) == False{} : Bool}) -> Split(n, b, vs, m, r, most, c):
  match n:
    case 0n:
      Inr{(K.le.of_zero(b), (%e : {is_on(_) == True{} : Bool}; {==}))}
    case 1n++p:
      step(Me.At(U32, vs, 0, 0), p, b, vs, m, r, most, c, ok, {==}, e, +b2 => +ws => +ds => e2 => split(p, b2, ws, ds, r, most, c, e2, ok))
