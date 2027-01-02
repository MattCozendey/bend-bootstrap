import Base
import ../../../../../Shared/proofs/kit.bend as K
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
import ../../../../../Shared/proofs/split.bend as By
import ../../../../../Shared/proofs/numop.bend as Q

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

def ended(k: Nat, +o: Sv.Spirv.Outcome, +most: U32) -> {M.Steps(k, M.Cfg.end{o}, most) == M.Cfg.end{o} : M.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      ended(p, o, most)

def not_bad(-G: Type, +k: Nat, +most: U32, +c: M.Cfg, e: {M.Steps(k, M.Cfg.bad{}, most) == c : M.Cfg}, ok: K.No(is_bad(c))) -> G:
  K.ft(G, (%ok : {True{} == _ : Bool}; %e : {is_bad(M.Cfg.bad{}) == is_bad(_) : Bool}; %Equal.sym(M.Cfg, M.Steps(k, M.Cfg.bad{}, most), M.Cfg.bad{}, stuck(k, most)) : {is_bad(M.Cfg.bad{}) == is_bad(_) : Bool}; {==}))

# the loop for j turns, and what comes after it
def Tail(+j: Nat, +vs: List<&2, U32>, +m: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.St.then(Ck.run.T(j, vs, m), ws => ds => Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, ws, ds))

def Split(+n: Nat, +b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nat, +j => Sigma<&2, &2, Me.St, +s => Sigma<&2, &2, Nat, +k => K.P2(K.P2(L.Le(j, b), {Tail(j, vs, m) == Some{s} : Maybe<&2, Me.St>}), K.P2({n == 1n+Nat.add(j, k) : Nat}, {M.Steps(k, M.Over(Some{s}, r, most), most) == c : M.Cfg}))>>>, K.P2(L.Le(n, b), K.Yes(is_on(c)))>

def Again(+p: Nat, +r: M.Rest, +most: U32, +c: M.Cfg) -> Type:
  @+b: Nat -> @+vs: List<&2, U32> -> @+m: Mm.Buffers -> @e: {M.Steps(p, M.Cfg.on{vs, m, b, r}, most) == c : M.Cfg} -> Split(p, b, vs, m, r, most, c)

# LAW: n steps of the model from the inside of a dispatch come to its end, or are no more than its turns
def split(n: Nat, +b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +e: {M.Steps(n, M.Cfg.on{vs, m, b, r}, most) == c : M.Cfg}, +ok: K.No(is_bad(c))) -> Split(n, b, vs, m, r, most, c):
  match n:
    case 0n:
      Inr{(K.le.of_zero(b), (%e : K.Yes(is_on(_)); {==}))}
    case 1n++p:
      -t3 = Split(1n+p, b, vs, m, r, most, c)
      +t1 = Ma.Machine.shader()
      +t2 = Me.Code.run(Ck.B(t1), 0, 0, 0, vs, m)
      {\{None: x4 => e6 => not_bad(t3, p, most, c, e6, ok); \{Some: \{U32: +w => +x4 => +e6 => By.bool.of(U32.is_ne(U32{w}, 0), z => t3, +n2 => By.nat(b, b22 => @+e4: {M.Steps(p, M.Turn(b22, vs, m, r), most) == c : M.Cfg} -> Split(1n+p, b22, vs, m, r, most, c), +e4 => not_bad(Split(1n+p, 0n, vs, m, r, most, c), p, most, c, e4, ok), +q => e4 => (-t4 = Split(1n+p, 1n+q, vs, m, r, most, c); {\{None: g2 => e5 => not_bad(t4, p, most, c, e5, ok); \{Some: \{Me.St: +ws3 => +ds3 => g2 => e5 => {\{Inl: \{Tuple: +j2 => (-t6 = Me.St.then(t2, ws2 => ds2 => Ck.run.T(j2, ws2, ds2)); (-t5 = Ck.run.T(j2, ws3, ds3); \{Tuple: s2 => \{Tuple: +k => \{Tuple: \{Tuple: a2 => e22 => \{Tuple: d => u => Inl{(1n+j2, (s2, (k, ((a2, (%e22 : {Tail(1n+j2, vs, m) == _ : Maybe<&2, Me.St>}; Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, l => Me.St.then(l, ws3 => ds3 => Me.Code.run(Ck.Z(t1), 0, 0, 0, ws3, ds3)), Lo.Loop.run(1n+j2, Ck.T(t1), Ck.B(t1), 0, vs, m), t5, (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Ck.T(t1), 0, vs, m), Some{U32{w}}, x4) : {Maybe.bind(&2, U32, Me.St, _, x22 => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x22, 0), t6, Some{Me.St{vs, m}})) == t5 : Maybe<&2, Me.St>}; %Equal.sym(Bool, U32.is_ne(U32{w}, 0), True{}, n2) : {Bool.pick(Maybe<&2, Me.St>, _, t6, Some{Me.St{vs, m}}) == t5 : Maybe<&2, Me.St>}; %Equal.sym(Maybe<&2, Me.St>, t2, Some{Me.St{ws3, ds3}}, g2) : {Me.St.then(_, ws2 => ds2 => Ck.run.T(j2, ws2, ds2)) == t5 : Maybe<&2, Me.St>}; {==})))), (Equal.cong(Nat, Nat, x3 => 1n+x3, p, 1n+Nat.add(j2, k), d), u)))))}; \{}}; \{}}; \{}}; \{}}; \{}})); \{}}; \{Inr: \{Tuple: w2023 => w2024 => Inr{(w2023, w2024)}; \{}}; \{}}} : @h2: Split(p, q, ws3, ds3, r, most, c) -> t4}(split(p, q, ws3, ds3, r, most, c, e5, ok)); \{}}; \{}}} : @y3: Maybe<&2, Me.St> -> @+g2: {t2 == y3 : Maybe<&2, Me.St>} -> @+e5: {M.Steps(p, M.On(y3, q, r), most) == c : M.Cfg} -> t4}(t2, {==}, e4)))((%{\{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WCon: \{True: _ => z3 => {==}; \{False: \{WNil: z3 => K.ft({M.Step.on(Some{0}, vs, m, b, r, most) == M.Turn(b, vs, m, r) : M.Cfg}, z3); \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}}; \{}}}; \{}} : @w2: Word(32n) -> @z3: K.No(Sr.Zero(32n, w2)) -> {M.Step.on(Some{U32{w2}}, vs, m, b, r, most) == M.Turn(b, vs, m, r) : M.Cfg}}(w, By.bool.of(Sr.Zero(32n, w), z2 => K.No(z2), e23 => K.ff(K.No(True{}), (%Sr.zero.is(32n, w, e23) : K.Yes(U32.is_ne(U32{_}, 0)); n2)), e23 => {==})) : {M.Steps(p, _, most) == c : M.Cfg}; e6)), n2 => (+o = Q.eq.of(U32{w}, 0, By.bool(U32.is_eq(U32{w}, 0), a => @h: K.No(Bool.not(a)) -> K.Yes(a), h => {==}, h => K.ft(K.Yes(False{}), h))(n2)); By.maybe.of(Me.St, Me.Code.run(Ck.Z(t1), 0, 0, 0, vs, m), y2 => @+e3: {M.Steps(p, M.Over(y2, r, most), most) == c : M.Cfg} -> t3, +g => +e3 => not_bad(t3, p, most, c, e3, ok), +s => g => e3 => Inl{(0n, (s, (p, ((K.le.of_zero(b), (%Equal.sym(Maybe<&2, Me.St>, Lo.Loop.run(0n, Ck.T(t1), Ck.B(t1), 0, vs, m), Some{Me.St{vs, m}}, (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Ck.T(t1), 0, vs, m), Some{0}, (%o : {Me.At(U32, vs, 0, 0) == Some{_} : Maybe<&2, U32>}; x4)) : {Maybe.bind(&2, U32, Me.St, _, x2 => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x2, 0), None{}, Some{Me.St{vs, m}})) == Some{Me.St{vs, m}} : Maybe<&2, Me.St>}; {==})) : {Me.St.then(_, ws4 => ds4 => Me.Code.run(Ck.Z(t1), 0, 0, 0, ws4, ds4)) == Some{s} : Maybe<&2, Me.St>}; g)), ({==}, e3)))))})((%o : {M.Steps(p, M.Step.on(Some{_}, vs, m, b, r, most), most) == c : M.Cfg}; e6)))); \{}}; \{}}} : @y4: Maybe<&2, U32> -> @+x4: {Me.At(U32, vs, 0, 0) == y4 : Maybe<&2, U32>} -> @+e6: {M.Steps(p, M.Step.on(y4, vs, m, b, r, most), most) == c : M.Cfg} -> t3}(Me.At(U32, vs, 0, 0), {==}, e)
