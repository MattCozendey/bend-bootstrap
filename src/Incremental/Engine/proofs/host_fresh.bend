# The host: a step from nothing
# =============================
#
# In a step from nothing the edits are all homes of the program. So each home that has an
# object goes out (step.goes).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_sorted.bend as So
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Compiler/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Compiler/Wasm/Link/proofs/num_again.bend as Ag
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./turns.bend as Tn
import ./host_fns.bend as Fn
import ./host_turn.bend as T

# the step of the turn t starts from nothing, with edits of no program
def Fresh(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns()) -> Data:
  Sigma<&2, &2, Ob.Obj, rt => Sigma<&2, &2, List<&2, Lk.Edit>, es => K.P2(T.Goes(deep, t, ts, Lk.Linked.empty(), rt, es), E.Fair(es, Nil{}))>>

def fresh.made(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), m: T.Made(deep, t, ts)) -> Fresh(deep, t, ts):
  match m:
    case Tuple{+m0, g}:
      (Lk.Linked.runtime(m0), (Mk.Again(m0), (g, Ag.again.fair(Lk.Linked.members(m0)))))

def kept.goes(-deep: Nat, -t: Tn.Turn, -ts: Tn.Turns(), k: T.Kept(deep, t, ts)) -> T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)):
  (_, w) = k
  (_, g) = w
  g

# a home that has an object after the edits is one of the edits, or of r
def edits.mem(es: List<&2, Lk.Edit>, +h: Nt.Home, +o: Ob.Obj, +m: G.Obj(), +r: Fn.Homes(), w: Either<&2, &2, {m == None{} : G.Obj()}, Fn.Mem(r, h)>, e: {G.After(es, h, m) == Some{o} : G.Obj()}) -> Fn.Mem(En.Edits.homes(es, r), h):
  match es w:
    case Nil{} Inl{z}:
      K.none.some(Ob.Obj, Fn.Mem(r, h), o, (%z : {_ == Some{o} : G.Obj()}; e))
    case Nil{} Inr{n}:
      n
    case Con{Lk.Edit{+i, _, +p}, +rest} +w0:
      edits.mem(rest, h, o, So.At(Ob.Obj, Lk.Home.cmp(h, i), p, m), Con{i, r}, {\{EQ: ec2 => _ => Inr{Inl{Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec2))}}; \{LT: ec2 => \{Inl: w2857 => Inl{w2857}; \{Inr: w2858 => Inr{Inr{w2858}}; \{}}}; \{GT: ec2 => \{Inl: w2859 => Inl{w2859}; \{Inr: w2860 => Inr{Inr{w2860}}; \{}}}; \{}}}} : @c2: Cmp -> @ec2: {Lk.Home.cmp(h, i) == c2 : Cmp} -> @w2: Either<&2, &2, {m == None{} : G.Obj()}, Fn.Mem(r, h)> -> Either<&2, &2, {So.At(Ob.Obj, c2, p, m) == None{} : G.Obj()}, Fn.Mem(Con{i, r}, h)>}(Lk.Home.cmp(h, i), {==}, w0), e)
