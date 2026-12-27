import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst_terms.bend as Tm
import ./subst_parts.bend as Pa
import ./subst_bits.bend as Bi
import ./kind_way.bend as KW

# What a term is, by its kind
# ===========================

# the parts of a row of the kind k, by the shape of the kind (E.Shape.of)
type Node<-c: St.Ctx, -w: Mg.Rows, -k: Nat, -mm: U32, -a: U32, -b: U32, -cc: U32, -X: Bk.Term> is Data:
  Node.two{A: Bk.Term, B: Bk.Term, f: {KW.Shape.old(k) == 2n : Nat}, px: St.Is(c, w, a, A), py: St.Is(c, w, b, B), eX: {X == Mg.Made2(St.Ctx.N(c), k, mm, a, A, B) : Bk.Term}}
  Node.bind{A: Bk.Term, B: Bk.Term, f: {KW.Shape.old(k) == 3n : Nat}, px: St.Is(c, w, a, A), py: St.Is(c, w, b, B), ok: {Mg.Row.ab.ok(k, mm, a, B) == True{} : Bool}, eX: {X == Mg.Made2(St.Ctx.N(c), k, mm, a, A, B) : Bk.Term}}
  Node.lam{A: Bk.Term, f: {k == 9n : Nat}, px: St.Is(c, w, a, A), eX: {X == Mg.Made1(St.Ctx.N(c), 9n, mm, a, A) : Bk.Term}}
  Node.one{A: Bk.Term, f: {KW.Shape.old(k) == 5n : Nat}, px: St.Is(c, w, a, A), eX: {X == Mg.Made1(St.Ctx.N(c), k, mm, a, A) : Bk.Term}}
  Node.suc{A: Bk.Term, f: {k == 14n : Nat}, px: St.Is(c, w, b, A), ok: {Mg.Row.b.ok(14n, a, A) == True{} : Bool}, eX: {X == Mg.Made1(St.Ctx.N(c), 14n, mm, a, A) : Bk.Term}}
  Node.mat{A: Bk.Term, B: Bk.Term, f: {k == 11n : Nat}, px: St.Is(c, w, b, A), py: St.Is(c, w, cc, B), ok: {Mg.Names.has(St.Ctx.N(c), a) == True{} : Bool}, eX: {X == Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B) : Bk.Term}}
  Node.eql{A: Bk.Term, B: Bk.Term, C: Bk.Term, f: {k == 21n : Nat}, px: St.Is(c, w, a, A), py: St.Is(c, w, b, B), pz: St.Is(c, w, cc, C), eX: {X == Mg.Made3(21n, A, B, C) : Bk.Term}}
  Node.rwt{A: Bk.Term, B: Bk.Term, C: Bk.Term, f: {k == 7n : Nat}, px: St.Is(c, w, a, A), py: St.Is(c, w, b, B), pz: St.Is(c, w, cc, C), eX: {X == Mg.Made3(7n, A, B, C) : Bk.Term}}

# a kind whose row has parts
def Rowy(k: Nat) -> Bool:
  Bool.not(Nat.is_eq(KW.Shape.old(k), 0n))

type Look<-c: St.Ctx, -w: Mg.Rows, -t: U32, -X: Bk.Term> is Data:
  # a def, a label, <> or {==}
  Look.old{cl: {S.Ref.is_closed(t) == True{} : Bool}, nn: {Mg.Ref.is_new(t) == False{} : Bool}}
  Look.var{
    ek: {Mg.Knd(t) == 23n : Nat}, nn: {Mg.Ref.is_new(t) == False{} : Bool}, lo: {U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)) == True{} : Bool},
    lt: {U32.is_lt(S.Ref.at(t), S.LEVELS()) == True{} : Bool}, eX: {X == Bk.Term.Var{U32.to_nat(S.Ref.at(t))} : Bk.Term}}
  Look.free{ek: {Mg.Knd(t) == 16n : Nat}, cl: {S.Ref.is_closed(t) == True{} : Bool}, nw: {Mg.Ref.is_new(t) == True{} : Bool}, eX: {X == Bk.Term.Ref{Mg.Free.name(S.Ref.at(t))} : Bk.Term}}
  Look.enu{ks: List<&2, Mg.Name>, ek: {Mg.Knd(t) == 20n : Nat}, cl: {S.Ref.is_closed(t) == True{} : Bool}, eX: {X == Bk.Term.Enu{ks} : Bk.Term}}
  Look.flt{mm: U32, a: U32, b: U32, cc: U32, ek: {Mg.Knd(t) == 4n : Nat}, r: Mg.Rowed<w, t, mm, a, b, cc, X>, tX: Sl.Tight(X), be: {Mg.Term.below(X, U32.to_nat(a)) == True{} : Bool}}
  Look.row{k: Nat, mm: U32, a: U32, b: U32, cc: U32, ek: {Mg.Knd(t) == k : Nat}, rk: {Rowy(k) == True{} : Bool}, r: Mg.Rowed<w, t, mm, a, b, cc, X>, nd: Node<c, w, k, mm, a, b, cc, X>}

def look_flt(-c: St.Ctx, -w: Mg.Rows, -t: U32, -X: Bk.Term, +mm: U32, +a: U32, +b: U32, +cc: U32, +A: Bk.Term, ek: {Mg.Knd(t) == 4n : Nat}, r: Mg.Rowed<w, t, mm, a, b, cc, X>, +ok: {Mg.Row.b.ok(4n, a, A) == True{} : Bool}, +eX: {X == A : Bk.Term}) -> Look<c, w, t, X>:
  Look.flt{mm, a, b, cc, ek, r,
    (%Equal.sym(Bk.Term, X, A, eX) : Sl.Tight(_); K.eq.nat(Mg.Term.loose(A), 0n, K.and.l(Nat.is_eq(Mg.Term.loose(A), 0n), Mg.Term.below(A, U32.to_nat(a)), ok))),
    (%Equal.sym(Bk.Term, X, A, eX) : {Mg.Term.below(_, U32.to_nat(a)) == True{} : Bool}; K.and.r(Nat.is_eq(Mg.Term.loose(A), 0n), Mg.Term.below(A, U32.to_nat(a)), ok))}

def look_var(-c: St.Ctx, -w: Mg.Rows, +t: U32, -X: Bk.Term, ek: {Mg.Knd(t) == 23n : Nat}, +ok: {Mg.Leaf.ok(St.Ctx.N(c), 23n, t) == True{} : Bool}, eX: {X == Bk.Term.Var{U32.to_nat(S.Ref.at(t))} : Bk.Term}) -> Look<c, w, t, X>:
  +p = Bool.not(Mg.Ref.is_new(t))
  +q = U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3))
  +r = U32.is_lt(S.Ref.at(t), S.LEVELS())
  Look.var{ek, K.not.t(Mg.Ref.is_new(t), K.and.l(p, Bool.and(q, r), ok)), K.and.l(q, r, K.and.r(p, Bool.and(q, r), ok)), K.and.r(q, r, K.and.r(p, Bool.and(q, r), ok)), eX}

def look_name(-c: St.Ctx, -w: Mg.Rows, +t: U32, -X: Bk.Term, -h: Bool, +ok: {Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), h)) == True{} : Bool}) -> Look<c, w, t, X>:
  +p = Bool.not(Mg.Ref.is_new(t))
  Look.old{K.and.l(S.Ref.is_closed(t), h, K.and.r(p, Bool.and(S.Ref.is_closed(t), h), ok)), K.not.t(Mg.Ref.is_new(t), K.and.l(p, Bool.and(S.Ref.is_closed(t), h), ok))}

def look_leaf(-c: St.Ctx, -w: Mg.Rows, +t: U32, -X: Bk.Term, +ok: {Bool.and(Bool.not(Mg.Ref.is_new(t)), S.Ref.is_closed(t)) == True{} : Bool}) -> Look<c, w, t, X>:
  Look.old{K.and.r(Bool.not(Mg.Ref.is_new(t)), S.Ref.is_closed(t), ok), K.not.t(Mg.Ref.is_new(t), K.and.l(Bool.not(Mg.Ref.is_new(t)), S.Ref.is_closed(t), ok))}

def look_at(-c: St.Ctx, -w: Mg.Rows, +t: U32, -X: Bk.Term, k: Nat, ek: {Mg.Knd(t) == k : Nat}, v: Mg.Viewed(St.Ctx.N(c), w, t, Mg.Form(k), k, X)) -> Look<c, w, t, X>:
  match k:
    case 0n:
      Empty.absurd(Look<c, w, t, X>, v)
    case 1n:
      Mg.View2{mm, a, b, cc, A, B, r, px, py, ok, eq} = v
      Look.row{1n, mm, a, b, cc, ek, {==}, r, Node.two{A, B, {==}, px, py, eq}}
    case 2n:
      Mg.View2{mm, a, b, cc, A, B, r, px, py, ok, eq} = v
      Look.row{2n, mm, a, b, cc, ek, {==}, r, Node.two{A, B, {==}, px, py, eq}}
    case 3n:
      Mg.View0{ok, eq, cu0} = v
      look_name(c, w, t, X, Mg.Names.has(St.Ctx.N(c), S.Ref.at(t)), ok)
    case 4n:
      Mg.View1b{mm, a, b, cc, A, r, px, ok, eq} = v
      look_flt(c, w, t, X, mm, a, b, cc, A, ek, r, ok, eq)
    case 5n:
      Mg.View2{mm, a, b, cc, A, B, r, px, py, ok, eq} = v
      Look.row{5n, mm, a, b, cc, ek, {==}, r, Node.two{A, B, {==}, px, py, eq}}
    case 6n:
      Mg.View2{mm, a, b, cc, A, B, r, px, py, ok, eq} = v
      Look.row{6n, mm, a, b, cc, ek, {==}, r, Node.bind{A, B, {==}, px, py, ok, eq}}
    case 7n:
      Mg.View3{mm, a, b, cc, A, B, C, r, px, py, pz, eq} = v
      Look.row{7n, mm, a, b, cc, ek, {==}, r, Node.rwt{A, B, C, {==}, px, py, pz, eq}}
    case 8n:
      Mg.View2{mm, a, b, cc, A, B, r, px, py, ok, eq} = v
      Look.row{8n, mm, a, b, cc, ek, {==}, r, Node.two{A, B, {==}, px, py, eq}}
    case 9n:
      Mg.View1{mm, a, b, cc, A, r, px, eq} = v
      Look.row{9n, mm, a, b, cc, ek, {==}, r, Node.lam{A, {==}, px, eq}}
    case 10n:
      Mg.View1{mm, a, b, cc, A, r, px, eq} = v
      Look.row{10n, mm, a, b, cc, ek, {==}, r, Node.one{A, {==}, px, eq}}
    case 11n:
      Mg.View2b{mm, a, b, cc, A, B, r, px, py, ok, eq} = v
      Look.row{11n, mm, a, b, cc, ek, {==}, r, Node.mat{A, B, {==}, px, py, ok, eq}}
    case 12n:
      Mg.View0{ok, eq, cu0} = v
      look_leaf(c, w, t, X, ok)
    case 13n:
      Mg.View2{mm, a, b, cc, A, B, r, px, py, ok, eq} = v
      Look.row{13n, mm, a, b, cc, ek, {==}, r, Node.two{A, B, {==}, px, py, eq}}
    case 14n:
      Mg.View1b{mm, a, b, cc, A, r, px, ok, eq} = v
      Look.row{14n, mm, a, b, cc, ek, {==}, r, Node.suc{A, {==}, px, ok, eq}}
    case 15n:
      Mg.View0{ok, eq, cu0} = v
      look_name(c, w, t, X, Mg.Names.has(St.Ctx.N(c), S.Ref.at(t)), ok)
    case 16n:
      Mg.View0{ok, eq, cu0} = v
      +ok = ok
      Look.free{ek, K.and.l(S.Ref.is_closed(t), Mg.Ref.is_new(t), ok), K.and.r(S.Ref.is_closed(t), Mg.Ref.is_new(t), ok), eq}
    case 17n:
      Mg.View2{mm, a, b, cc, A, B, r, px, py, ok, eq} = v
      Look.row{17n, mm, a, b, cc, ek, {==}, r, Node.bind{A, B, {==}, px, py, ok, eq}}
    case 18n:
      Mg.View2{mm, a, b, cc, A, B, r, px, py, ok, eq} = v
      Look.row{18n, mm, a, b, cc, ek, {==}, r, Node.bind{A, B, {==}, px, py, ok, eq}}
    case 19n:
      Mg.View1{mm, a, b, cc, A, r, px, eq} = v
      Look.row{19n, mm, a, b, cc, ek, {==}, r, Node.one{A, {==}, px, eq}}
    case 20n:
      Mg.ViewL{ks, ok, p, eq} = v
      Look.enu{ks, ek, ok, eq}
    case 21n:
      Mg.View3{mm, a, b, cc, A, B, C, r, px, py, pz, eq} = v
      Look.row{21n, mm, a, b, cc, ek, {==}, r, Node.eql{A, B, C, {==}, px, py, pz, eq}}
    case 22n:
      Mg.View0{ok, eq, cu0} = v
      look_leaf(c, w, t, X, ok)
    case 23n:
      Mg.View0{ok, eq, cu0} = v
      look_var(c, w, t, X, ek, ok, eq)
    case 24n+j:
      Empty.absurd(Look<c, w, t, X>, v)

def look(-c: St.Ctx, -w: Mg.Rows, +t: U32, -X: Bk.Term, p: St.Is(c, w, t, X)) -> Look<c, w, t, X>:
  look_at(c, w, t, X, Mg.Knd(t), {==}, Mg.Is.view.at(St.Ctx.N(c), w, t, X, p))
