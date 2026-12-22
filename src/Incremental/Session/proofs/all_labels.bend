# The engine: the labels after any turns
# ======================================
#
# The linker counts for each label how many objects use it. After any turns these are the
# objects of the homes, and the runtime (Fine). So the labels are the same as those of the
# program that these homes make from nothing.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Link/numbers.bend as Nb
import ../../../Compiler/Link/proofs/num_sorted.bend as S
import ../../../Compiler/Link/proofs/num_reg.bend as G
import ../../../Compiler/Link/proofs/num_edit.bend as E
import ../../../Compiler/Link/proofs/num_count.bend as Co
import ../../../Compiler/Link/proofs/num_labels.bend as La
import ../../../Compiler/Link/proofs/num_first.bend as Fi
import ../../../Compiler/shared/wasm/kit.bend as K

# How many objects use a name
# ---------------------------
#
# As num_count.bend, with the uses of a name in place of the functions.

def Uses(o: Ob.Obj, +k: La.Name()) -> Nat:
  La.Nodes(Lk.Obj.labels(o), k)

def May.uses(p: G.Obj(), +k: La.Name()) -> Nat:
  La.Nodes(Lk.Maybe.labels(p), k)

def Users(g: G.Reg(), +k: La.Name()) -> Nat:
  match g:
    case Nil{}:
      0n
    case Con{Nb.Part{_, o}, rest}:
      Nat.add(Uses(o, k), Users(rest, k))

# a home more, in place of the one that was there
def set.users.if(c: Cmp, +k: La.Name(), +h: Nt.Home, +q: Ob.Obj, +i: Nt.Home, +o: Ob.Obj, +rest: G.Reg(), +more: G.Reg(), ih: {Nat.add(Users(more, k), May.uses(G.Get(rest, h), k)) == Nat.add(Users(rest, k), Uses(q, k)) : Nat}) ->
  {Nat.add(Users(Lk.Sorted.set.if(Nb.Part, c, Nb.Part{h, q}, Nb.Part{i, o}, rest, u => more), k), May.uses(G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, o}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))), k)) ==
    Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k)) : Nat}:
  match c:
    case LT{}:
      Equal.trans(Nat, Nat.add(Nat.add(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k))), 0n), Nat.add(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k))), Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k)),
        K.add.zero(Nat.add(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k)))), K.add.comm(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k))))
    case EQ{}:
      Co.three(Uses(q, k), Users(rest, k), Uses(o, k))
    case GT{}:
      Equal.trans(Nat, Nat.add(Nat.add(Uses(o, k), Users(more, k)), May.uses(G.Get(rest, h), k)), Nat.add(Uses(o, k), Nat.add(Users(more, k), May.uses(G.Get(rest, h), k))), Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k)),
        K.add.assoc(Uses(o, k), Users(more, k), May.uses(G.Get(rest, h), k)),
        Equal.trans(Nat, Nat.add(Uses(o, k), Nat.add(Users(more, k), May.uses(G.Get(rest, h), k))), Nat.add(Uses(o, k), Nat.add(Users(rest, k), Uses(q, k))), Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k)),
          Equal.cong(Nat, Nat, n => Nat.add(Uses(o, k), n), Nat.add(Users(more, k), May.uses(G.Get(rest, h), k)), Nat.add(Users(rest, k), Uses(q, k)), ih),
          Equal.sym(Nat, Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k)), Nat.add(Uses(o, k), Nat.add(Users(rest, k), Uses(q, k))), K.add.assoc(Uses(o, k), Users(rest, k), Uses(q, k)))))

def set.users(g: G.Reg(), +k: La.Name(), +h: Nt.Home, +q: Ob.Obj) -> {Nat.add(Users(G.Reg.set(g, h, q), k), May.uses(G.Get(g, h), k)) == Nat.add(Users(g, k), Uses(q, k)) : Nat}:
  match g:
    case Nil{}:
      Equal.trans(Nat, Nat.add(Nat.add(Uses(q, k), 0n), 0n), Nat.add(Uses(q, k), 0n), Uses(q, k), K.add.zero(Nat.add(Uses(q, k), 0n)), K.add.zero(Uses(q, k)))
    case Con{Nb.Part{+i, +o}, +rest}:
      set.users.if(Lk.Home.cmp(h, i), k, h, q, i, o, rest, G.Reg.set(rest, h, q), set.users(rest, k, h, q))

def cut.users.if(c: Cmp, +k: La.Name(), +h: Nt.Home, +i: Nt.Home, +o: Ob.Obj, +rest: G.Reg(), +more: G.Reg(), ih: {Nat.add(Users(more, k), May.uses(G.Get(rest, h), k)) == Users(rest, k) : Nat}) ->
  {Nat.add(Users(Lk.Sorted.cut.if(Nb.Part, c, Nb.Part{i, o}, rest, u => more), k), May.uses(G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, o}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))), k)) == Nat.add(Uses(o, k), Users(rest, k)) : Nat}:
  match c:
    case LT{}:
      K.add.zero(Nat.add(Uses(o, k), Users(rest, k)))
    case EQ{}:
      K.add.comm(Users(rest, k), Uses(o, k))
    case GT{}:
      Equal.trans(Nat, Nat.add(Nat.add(Uses(o, k), Users(more, k)), May.uses(G.Get(rest, h), k)), Nat.add(Uses(o, k), Nat.add(Users(more, k), May.uses(G.Get(rest, h), k))), Nat.add(Uses(o, k), Users(rest, k)),
        K.add.assoc(Uses(o, k), Users(more, k), May.uses(G.Get(rest, h), k)),
        Equal.cong(Nat, Nat, n => Nat.add(Uses(o, k), n), Nat.add(Users(more, k), May.uses(G.Get(rest, h), k)), Users(rest, k), ih))

def cut.users(g: G.Reg(), +k: La.Name(), +h: Nt.Home) -> {Nat.add(Users(G.Reg.cut(g, h), k), May.uses(G.Get(g, h), k)) == Users(g, k) : Nat}:
  match g:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +o}, +rest}:
      cut.users.if(Lk.Home.cmp(h, i), k, h, i, o, rest, G.Reg.cut(rest, h), cut.users(rest, k, h))

# after one edit
def put.users(p: G.Obj(), +k: La.Name(), +g: G.Reg(), +h: Nt.Home) -> {Nat.add(Users(G.Reg.put(g, h, p), k), May.uses(G.Get(g, h), k)) == Nat.add(Users(g, k), May.uses(p, k)) : Nat}:
  match p:
    case Some{+q}:
      set.users(g, k, h, q)
    case None{}:
      Equal.trans(Nat, Nat.add(Users(G.Reg.cut(g, h), k), May.uses(G.Get(g, h), k)), Users(g, k), Nat.add(Users(g, k), 0n), cut.users(g, k, h), Equal.sym(Nat, Nat.add(Users(g, k), 0n), Users(g, k), K.add.zero(Users(g, k))))

# Edits
# -----

# the operations of the edits es, after r
def Edits.ops(es: List<&2, Lk.Edit>, r: La.Ops()) -> La.Ops():
  match es:
    case Nil{}:
      r
    case Con{Lk.Edit{_, o, p}, rest}:
      Edits.ops(rest, La.Fewer(Lk.Maybe.labels(o), La.More(Lk.Maybe.labels(p), r)))

def edits.run(es: List<&2, Lk.Edit>, +r: La.Ops()) -> {Lk.Edits.labels(es, La.Run(r)) == La.Run(Edits.ops(es, r)) : Lk.Labels}:
  match es:
    case Nil{}:
      {==}
    case Con{Lk.Edit{_, +o, +p}, +rest}:
      +lo = Lk.Maybe.labels(o)
      +lp = Lk.Maybe.labels(p)
      %La.run.more(lp, r) : {Lk.Edits.labels(rest, Lk.Labels.less(lo, _)) == La.Run(Edits.ops(rest, La.Fewer(lo, La.More(lp, r)))) : Lk.Labels}
      %La.run.less(lo, La.More(lp, r)) : {Lk.Edits.labels(rest, _) == La.Run(Edits.ops(rest, La.Fewer(lo, La.More(lp, r)))) : Lk.Labels}
      edits.run(rest, La.Fewer(lo, La.More(lp, r)))

# n uses more in one object, and m less in the one before it. c: those of the runtime
def one.users(+c: Nat, +u: Nat, +v: Nat, +m: Nat, +n: Nat, e: {Nat.add(v, m) == Nat.add(u, n) : Nat}) -> {Nat.add(Nat.add(c, v), m) == Nat.add(n, Nat.add(c, u)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(c, v), m), Nat.add(c, Nat.add(v, m)), Nat.add(n, Nat.add(c, u)), K.add.assoc(c, v, m),
    (%Equal.sym(Nat, Nat.add(v, m), Nat.add(u, n), e) : {Nat.add(c, _) == Nat.add(n, Nat.add(c, u)) : Nat};
     %K.add.assoc(c, u, n) : {_ == Nat.add(n, Nat.add(c, u)) : Nat};
     K.add.comm(Nat.add(c, u), n)))

# the uses after some edits, when there are c more than the homes have
def edits.users(es: List<&2, Lk.Edit>, +g: G.Reg(), +r: La.Ops(), +c: Nat, +k: La.Name(), +gi: G.Is(g), f: E.Fair(es, g), +en: {La.Count(r, k) == Nat.add(c, Users(g, k)) : Nat}) -> {La.Count(Edits.ops(es, r), k) == Nat.add(c, Users(G.Reg.edits(es, g), k)) : Nat}:
  match es:
    case Nil{}:
      en
    case Con{Lk.Edit{+h, +o, +p}, +rest}:
      (_, f1) = f
      (old, f2) = f1
      (once, more) = f2
      +g1 = G.Reg.put(g, h, p)
      +lo = Lk.Maybe.labels(o)
      +lp = Lk.Maybe.labels(p)
      edits.users(rest, g1, La.Fewer(lo, La.More(lp, r)), c, k, G.put.is(p, g, h, gi), Co.fair.put(rest, g, h, p, gi, more, once),
        Equal.trans(Nat, La.Count(La.Fewer(lo, La.More(lp, r)), k), Nat.sub(La.Count(La.More(lp, r), k), May.uses(o, k)), Nat.add(c, Users(g1, k)), La.count.less(lo, La.More(lp, r), k),
          Co.sub.eq(Nat.add(c, Users(g1, k)), May.uses(o, k), La.Count(La.More(lp, r), k),
            (%Equal.sym(Nat, La.Count(La.More(lp, r), k), Nat.add(May.uses(p, k), La.Count(r, k)), La.count.more(lp, r, k)) : {Nat.add(Nat.add(c, Users(g1, k)), May.uses(o, k)) == _ : Nat};
             %Equal.sym(Nat, La.Count(r, k), Nat.add(c, Users(g, k)), en) : {Nat.add(Nat.add(c, Users(g1, k)), May.uses(o, k)) == Nat.add(May.uses(p, k), _) : Nat};
             one.users(c, Users(g, k), Users(g1, k), May.uses(o, k), May.uses(p, k), (%old : {Nat.add(Users(g1, k), May.uses(_, k)) == Nat.add(Users(g, k), May.uses(p, k)) : Nat}; put.users(p, k, g, h)))))))

# A program from nothing
# ----------------------

def add.last(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(b, Nat.add(a, c)) == Nat.add(Nat.add(a, b), c) : Nat}:
  Equal.trans(Nat, Nat.add(b, Nat.add(a, c)), Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), K.add.swap(a, b, c), Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c)))

def parts.users(ps: List<&2, Nb.Part>, +r: La.Ops(), +k: La.Name()) -> {La.Count(Fi.Parts.ops(ps, r), k) == Nat.add(Users(ps, k), La.Count(r, k)) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{_, +o}, +rest}:
      +t = Lk.Obj.labels(o)
      Equal.trans(Nat, La.Count(Fi.Parts.ops(rest, La.More(t, r)), k), Nat.add(Users(rest, k), La.Count(La.More(t, r), k)), Nat.add(Nat.add(Uses(o, k), Users(rest, k)), La.Count(r, k)), parts.users(rest, La.More(t, r), k),
        (%Equal.sym(Nat, La.Count(La.More(t, r), k), Nat.add(Uses(o, k), La.Count(r, k)), La.count.more(t, r, k)) : {Nat.add(Users(rest, k), _) == Nat.add(Nat.add(Uses(o, k), Users(rest, k)), La.Count(r, k)) : Nat};
         add.last(Uses(o, k), Users(rest, k), La.Count(r, k))))

# FACT: the uses in the program of the homes g
def program.users(+rt: Ob.Obj, +g: G.Reg(), +k: La.Name()) -> {La.Count(Fi.Program.ops(rt, g), k) == Nat.add(Uses(rt, k), Users(g, k)) : Nat}:
  Equal.trans(Nat, La.Count(Fi.Program.ops(rt, g), k), Nat.add(Uses(rt, k), La.Count(Fi.Parts.ops(g, Nil{}), k)), Nat.add(Uses(rt, k), Users(g, k)), La.count.more(Lk.Obj.labels(rt), Fi.Parts.ops(g, Nil{}), k),
    (%Equal.sym(Nat, La.Count(Fi.Parts.ops(g, Nil{}), k), Nat.add(Users(g, k), 0n), parts.users(g, Nil{}, k)) : {Nat.add(Uses(rt, k), _) == Nat.add(Uses(rt, k), Users(g, k)) : Nat};
     %Equal.sym(Nat, Nat.add(Users(g, k), 0n), Users(g, k), K.add.zero(Users(g, k))) : {Nat.add(Uses(rt, k), _) == Nat.add(Uses(rt, k), Users(g, k)) : Nat}; {==}))
