# The engine: the labels after any turns
# ======================================
#
# The linker counts for each label how many objects use it. After any turns these are the
# objects of the homes, and the runtime (Fine). So the labels are the same as those of the
# program that these homes make from nothing.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/label_sorted.bend as S
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_count.bend as Co
import ../../../Targets/shared/proofs/label_cells.bend as La
import ../../../Targets/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Shared/proofs/kit.bend as K
import ./all_on.bend as On
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/turns.bend as Tu

# How many objects use a name
# ---------------------------
#
# As num_count.bend, with the uses of a name in place of the functions.

def Uses(o: Ob.Obj, +k: La.Name()) -> Nat:
  La.Nodes(Ob.Place, Lk.Obj.labels(o), k)

def May.uses(p: Maybe<&2, Ob.Obj>, +k: La.Name()) -> Nat:
  La.Nodes(Ob.Place, Lk.Maybe.labels(p), k)

def Users(g: G.Reg(Ob.Obj), +k: La.Name()) -> Nat:
  match g:
    case Nil{}:
      0n
    case Con{Pt.Part{_, o}, rest}:
      Nat.add(Uses(o, k), Users(rest, k))

# a home more, in place of the one that was there
def set.users.if(c: Cmp, +k: La.Name(), +h: Nt.Home, +q: Ob.Obj, +i: Nt.Home, +o: Ob.Obj, +rest: G.Reg(Ob.Obj), +more: G.Reg(Ob.Obj), ih: {Nat.add(Users(more, k), May.uses(G.Get(Ob.Obj, rest, h), k)) == Nat.add(Users(rest, k), Uses(q, k)) : Nat}) ->
  {Nat.add(Users(Lb.Sorted.set.if(Nb.Part, c, Pt.Part{h, q}, Pt.Part{i, o}, rest, u => more), k), May.uses(G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, o}, u => G.Find(Ob.Obj, rest, h))), k)) ==
    Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k)) : Nat}:
  match c:
    case LT{}:
      Equal.trans(Nat, Nat.add(Nat.add(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k))), 0n), Nat.add(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k))), Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k)),
        K.add.zero(Nat.add(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k)))), K.add.comm(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k))))
    case EQ{}:
      Co.three(Uses(q, k), Users(rest, k), Uses(o, k))
    case GT{}:
      Equal.trans(Nat, Nat.add(Nat.add(Uses(o, k), Users(more, k)), May.uses(G.Get(Ob.Obj, rest, h), k)), Nat.add(Uses(o, k), Nat.add(Users(more, k), May.uses(G.Get(Ob.Obj, rest, h), k))), Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k)),
        K.add.assoc(Uses(o, k), Users(more, k), May.uses(G.Get(Ob.Obj, rest, h), k)),
        Equal.trans(Nat, Nat.add(Uses(o, k), Nat.add(Users(more, k), May.uses(G.Get(Ob.Obj, rest, h), k))), Nat.add(Uses(o, k), Nat.add(Users(rest, k), Uses(q, k))), Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k)),
          Equal.cong(Nat, Nat, n => Nat.add(Uses(o, k), n), Nat.add(Users(more, k), May.uses(G.Get(Ob.Obj, rest, h), k)), Nat.add(Users(rest, k), Uses(q, k)), ih),
          Equal.sym(Nat, Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k)), Nat.add(Uses(o, k), Nat.add(Users(rest, k), Uses(q, k))), K.add.assoc(Uses(o, k), Users(rest, k), Uses(q, k)))))

def set.users(g: G.Reg(Ob.Obj), +k: La.Name(), +h: Nt.Home, +q: Ob.Obj) -> {Nat.add(Users(G.Reg.set(Ob.Obj, g, h, q), k), May.uses(G.Get(Ob.Obj, g, h), k)) == Nat.add(Users(g, k), Uses(q, k)) : Nat}:
  match g:
    case Nil{}:
      Equal.trans(Nat, Nat.add(Nat.add(Uses(q, k), 0n), 0n), Nat.add(Uses(q, k), 0n), Uses(q, k), K.add.zero(Nat.add(Uses(q, k), 0n)), K.add.zero(Uses(q, k)))
    case Con{Pt.Part{+i, +o}, +rest}:
      set.users.if(Hm.Home.cmp(h, i), k, h, q, i, o, rest, G.Reg.set(Ob.Obj, rest, h, q), set.users(rest, k, h, q))

def cut.users.if(c: Cmp, +k: La.Name(), +h: Nt.Home, +i: Nt.Home, +o: Ob.Obj, +rest: G.Reg(Ob.Obj), +more: G.Reg(Ob.Obj), ih: {Nat.add(Users(more, k), May.uses(G.Get(Ob.Obj, rest, h), k)) == Users(rest, k) : Nat}) ->
  {Nat.add(Users(Lb.Sorted.cut.if(Nb.Part, c, Pt.Part{i, o}, rest, u => more), k), May.uses(G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, o}, u => G.Find(Ob.Obj, rest, h))), k)) == Nat.add(Uses(o, k), Users(rest, k)) : Nat}:
  match c:
    case LT{}:
      K.add.zero(Nat.add(Uses(o, k), Users(rest, k)))
    case EQ{}:
      K.add.comm(Users(rest, k), Uses(o, k))
    case GT{}:
      Equal.trans(Nat, Nat.add(Nat.add(Uses(o, k), Users(more, k)), May.uses(G.Get(Ob.Obj, rest, h), k)), Nat.add(Uses(o, k), Nat.add(Users(more, k), May.uses(G.Get(Ob.Obj, rest, h), k))), Nat.add(Uses(o, k), Users(rest, k)),
        K.add.assoc(Uses(o, k), Users(more, k), May.uses(G.Get(Ob.Obj, rest, h), k)),
        Equal.cong(Nat, Nat, n => Nat.add(Uses(o, k), n), Nat.add(Users(more, k), May.uses(G.Get(Ob.Obj, rest, h), k)), Users(rest, k), ih))

def cut.users(g: G.Reg(Ob.Obj), +k: La.Name(), +h: Nt.Home) -> {Nat.add(Users(G.Reg.cut(Ob.Obj, g, h), k), May.uses(G.Get(Ob.Obj, g, h), k)) == Users(g, k) : Nat}:
  match g:
    case Nil{}:
      {==}
    case Con{Pt.Part{+i, +o}, +rest}:
      cut.users.if(Hm.Home.cmp(h, i), k, h, i, o, rest, G.Reg.cut(Ob.Obj, rest, h), cut.users(rest, k, h))

# after one edit
def put.users(p: Maybe<&2, Ob.Obj>, +k: La.Name(), +g: G.Reg(Ob.Obj), +h: Nt.Home) -> {Nat.add(Users(G.Reg.put(Ob.Obj, g, h, p), k), May.uses(G.Get(Ob.Obj, g, h), k)) == Nat.add(Users(g, k), May.uses(p, k)) : Nat}:
  match p:
    case Some{+q}:
      set.users(g, k, h, q)
    case None{}:
      Equal.trans(Nat, Nat.add(Users(G.Reg.cut(Ob.Obj, g, h), k), May.uses(G.Get(Ob.Obj, g, h), k)), Users(g, k), Nat.add(Users(g, k), 0n), cut.users(g, k, h), Equal.sym(Nat, Nat.add(Users(g, k), 0n), Users(g, k), K.add.zero(Users(g, k))))

# Edits
# -----

# the operations of the edits es, after r
def Edits.ops(es: List<&2, Be.Edit<Ob.Obj>>, r: La.Ops()) -> La.Ops():
  match es:
    case Nil{}:
      r
    case Con{Be.Edit{_, o, p}, rest}:
      Edits.ops(rest, La.Fewer(Ob.Place, Lk.Maybe.labels(o), La.More(Ob.Place, Lk.Maybe.labels(p), r)))

def edits.run(es: List<&2, Be.Edit<Ob.Obj>>, +r: La.Ops()) -> {Lk.Edits.labels(es, La.Run(r)) == La.Run(Edits.ops(es, r)) : Lb.Labels}:
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{_, +o, +p}, +rest}:
      +lo = Lk.Maybe.labels(o)
      +lp = Lk.Maybe.labels(p)
      %La.run.more(Ob.Place, lp, r) : {Lk.Edits.labels(rest, Lb.Labels.less(Ob.Place, lo, _)) == La.Run(Edits.ops(rest, La.Fewer(Ob.Place, lo, La.More(Ob.Place, lp, r)))) : Lb.Labels}
      %La.run.less(Ob.Place, lo, La.More(Ob.Place, lp, r)) : {Lk.Edits.labels(rest, _) == La.Run(Edits.ops(rest, La.Fewer(Ob.Place, lo, La.More(Ob.Place, lp, r)))) : Lb.Labels}
      edits.run(rest, La.Fewer(Ob.Place, lo, La.More(Ob.Place, lp, r)))

# n uses more in one object, and m less in the one before it. c: those of the runtime
def one.users(+c: Nat, +u: Nat, +v: Nat, +m: Nat, +n: Nat, e: {Nat.add(v, m) == Nat.add(u, n) : Nat}) -> {Nat.add(Nat.add(c, v), m) == Nat.add(n, Nat.add(c, u)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(c, v), m), Nat.add(c, Nat.add(v, m)), Nat.add(n, Nat.add(c, u)), K.add.assoc(c, v, m),
    (%Equal.sym(Nat, Nat.add(v, m), Nat.add(u, n), e) : {Nat.add(c, _) == Nat.add(n, Nat.add(c, u)) : Nat};
     %K.add.assoc(c, u, n) : {_ == Nat.add(n, Nat.add(c, u)) : Nat};
     K.add.comm(Nat.add(c, u), n)))

# the uses after some edits, when there are c more than the homes have
def edits.users(es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +r: La.Ops(), +c: Nat, +k: La.Name(), +gi: G.Is(Ob.Obj, g), f: Tu.Fair(Ob.Obj, es, g), +en: {La.Count(r, k) == Nat.add(c, Users(g, k)) : Nat}) -> {La.Count(Edits.ops(es, r), k) == Nat.add(c, Users(G.Reg.edits(Ob.Obj, es, g), k)) : Nat}:
  match es:
    case Nil{}:
      en
    case Con{Be.Edit{+h, +o, +p}, +rest}:
      (_, f1) = f
      (old, f2) = f1
      (once, more) = f2
      +g1 = G.Reg.put(Ob.Obj, g, h, p)
      +lo = Lk.Maybe.labels(o)
      +lp = Lk.Maybe.labels(p)
      edits.users(rest, g1, La.Fewer(Ob.Place, lo, La.More(Ob.Place, lp, r)), c, k, G.put.is(Ob.Obj, p, g, h, gi), Co.fair.put(rest, g, h, p, gi, more, once),
        Equal.trans(Nat, La.Count(La.Fewer(Ob.Place, lo, La.More(Ob.Place, lp, r)), k), Nat.sub(La.Count(La.More(Ob.Place, lp, r), k), May.uses(o, k)), Nat.add(c, Users(g1, k)), La.count.less(Ob.Place, lo, La.More(Ob.Place, lp, r), k),
          Co.sub.eq(Nat.add(c, Users(g1, k)), May.uses(o, k), La.Count(La.More(Ob.Place, lp, r), k),
            (%Equal.sym(Nat, La.Count(La.More(Ob.Place, lp, r), k), Nat.add(May.uses(p, k), La.Count(r, k)), La.count.more(Ob.Place, lp, r, k)) : {Nat.add(Nat.add(c, Users(g1, k)), May.uses(o, k)) == _ : Nat};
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
    case Con{Pt.Part{_, +o}, +rest}:
      +t = Lk.Obj.labels(o)
      Equal.trans(Nat, La.Count(Fi.Parts.ops(rest, La.More(Ob.Place, t, r)), k), Nat.add(Users(rest, k), La.Count(La.More(Ob.Place, t, r), k)), Nat.add(Nat.add(Uses(o, k), Users(rest, k)), La.Count(r, k)), parts.users(rest, La.More(Ob.Place, t, r), k),
        (%Equal.sym(Nat, La.Count(La.More(Ob.Place, t, r), k), Nat.add(Uses(o, k), La.Count(r, k)), La.count.more(Ob.Place, t, r, k)) : {Nat.add(Users(rest, k), _) == Nat.add(Nat.add(Uses(o, k), Users(rest, k)), La.Count(r, k)) : Nat};
         add.last(Uses(o, k), Users(rest, k), La.Count(r, k))))

# FACT: the uses in the program of the homes g
def program.users(+rt: Ob.Obj, +g: G.Reg(Ob.Obj), +k: La.Name()) -> {La.Count(Fi.Program.ops(rt, g), k) == Nat.add(Uses(rt, k), Users(g, k)) : Nat}:
  Equal.trans(Nat, La.Count(Fi.Program.ops(rt, g), k), Nat.add(Uses(rt, k), La.Count(Fi.Parts.ops(g, Nil{}), k)), Nat.add(Uses(rt, k), Users(g, k)), La.count.more(Ob.Place, Lk.Obj.labels(rt), Fi.Parts.ops(g, Nil{}), k),
    (%Equal.sym(Nat, La.Count(Fi.Parts.ops(g, Nil{}), k), Nat.add(Users(g, k), 0n), parts.users(g, Nil{}, k)) : {Nat.add(Uses(rt, k), _) == Nat.add(Uses(rt, k), Users(g, k)) : Nat};
     %Equal.sym(Nat, Nat.add(Users(g, k), 0n), Users(g, k), K.add.zero(Users(g, k))) : {Nat.add(Uses(rt, k), _) == Nat.add(Uses(rt, k), Users(g, k)) : Nat}; {==}))

# Agreement
# ---------

def agree.if(n: Nat, m: Nat, +a: La.Ops(), +b: La.Ops(), +k: La.Name(), g: La.Half(a, b), h: La.Half(b, a), +ea: {La.Count(a, k) == n : Nat}, +eb: {La.Count(b, k) == m : Nat}) -> {n == m : Nat}:
  match n m:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      Equal.trans(Nat, 0n, La.Count(a, k), 1n+q, Equal.sym(Nat, La.Count(a, k), 0n, ea),
        Equal.trans(Nat, La.Count(a, k), La.Count(b, k), 1n+q, Equal.sym(Nat, La.Count(b, k), La.Count(a, k), La.all.at(b, k, q, i => {La.Count(b, i) == La.Count(a, i) : Nat}, h, eb)), eb))
    case 1n++p +q:
      Equal.trans(Nat, 1n+p, La.Count(a, k), q, Equal.sym(Nat, La.Count(a, k), 1n+p, ea), Equal.trans(Nat, La.Count(a, k), La.Count(b, k), q, La.all.at(a, k, p, i => {La.Count(a, i) == La.Count(b, i) : Nat}, g, ea), eb))

# each name has as many uses in both
def agree.at(+a: La.Ops(), +b: La.Ops(), +k: La.Name(), g: La.Agree(a, b)) -> {La.Count(a, k) == La.Count(b, k) : Nat}:
  (g1, g2) = g
  agree.if(La.Count(a, k), La.Count(b, k), a, b, k, g1, g2, {==}, {==})

# One step
# --------

# the operations of a step from a program with the runtime old, after its own ones a
def Step.ops(+old: Ob.Obj, +rt: Ob.Obj, +es: On.Edits(), a: La.Ops()) -> La.Ops():
  La.Fewer(Ob.Place, Lk.Obj.labels(old), La.More(Ob.Place, Lk.Obj.labels(rt), Edits.ops(es, a)))

def step.users(+old: Ob.Obj, +rt: Ob.Obj, +es: On.Edits(), +g: G.Reg(Ob.Obj), +a: La.Ops(), +k: La.Name(), +gi: G.Is(Ob.Obj, g), f: Tu.Fair(Ob.Obj, es, g), ag: La.Agree(a, Fi.Program.ops(old, g))) ->
  {La.Count(Step.ops(old, rt, es, a), k) == La.Count(Fi.Program.ops(rt, G.Reg.edits(Ob.Obj, es, g)), k) : Nat}:
  +g2 = G.Reg.edits(Ob.Obj, es, g)
  +u = Users(g2, k)
  +m = Edits.ops(es, a)
  +x = La.More(Ob.Place, Lk.Obj.labels(rt), m)
  Equal.trans(Nat, La.Count(La.Fewer(Ob.Place, Lk.Obj.labels(old), x), k), Nat.sub(La.Count(x, k), Uses(old, k)), La.Count(Fi.Program.ops(rt, g2), k), La.count.less(Ob.Place, Lk.Obj.labels(old), x, k),
    Equal.trans(Nat, Nat.sub(La.Count(x, k), Uses(old, k)), Nat.add(Uses(rt, k), u), La.Count(Fi.Program.ops(rt, g2), k),
      Co.sub.eq(Nat.add(Uses(rt, k), u), Uses(old, k), La.Count(x, k),
        (%Equal.sym(Nat, La.Count(x, k), Nat.add(Uses(rt, k), La.Count(m, k)), La.count.more(Ob.Place, Lk.Obj.labels(rt), m, k)) : {Nat.add(Nat.add(Uses(rt, k), u), Uses(old, k)) == _ : Nat};
         %Equal.sym(Nat, La.Count(m, k), Nat.add(Uses(old, k), u), edits.users(es, g, a, Uses(old, k), k, gi, f,
             Equal.trans(Nat, La.Count(a, k), La.Count(Fi.Program.ops(old, g), k), Nat.add(Uses(old, k), Users(g, k)), agree.at(a, Fi.Program.ops(old, g), k, ag), program.users(old, g, k)))) :
           {Nat.add(Nat.add(Uses(rt, k), u), Uses(old, k)) == Nat.add(Uses(rt, k), _) : Nat};
         %K.add.comm(u, Uses(old, k)) : {Nat.add(Nat.add(Uses(rt, k), u), Uses(old, k)) == Nat.add(Uses(rt, k), _) : Nat};
         K.add.assoc(Uses(rt, k), u, Uses(old, k)))),
      Equal.sym(Nat, La.Count(Fi.Program.ops(rt, g2), k), Nat.add(Uses(rt, k), u), program.users(rt, g2, k))))

def step.half(ks: La.Names(), +old: Ob.Obj, +rt: Ob.Obj, +es: On.Edits(), +g: G.Reg(Ob.Obj), +a: La.Ops(), +gi: G.Is(Ob.Obj, g), +f: Tu.Fair(Ob.Obj, es, g), +ag: La.Agree(a, Fi.Program.ops(old, g))) ->
  S.All(La.Name(), ks, k => {La.Count(Step.ops(old, rt, es, a), k) == La.Count(Fi.Program.ops(rt, G.Reg.edits(Ob.Obj, es, g)), k) : Nat}):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (step.users(old, rt, es, g, a, k, gi, f, ag), step.half(rest, old, rt, es, g, a, gi, f, ag))

def step.back(ks: La.Names(), +old: Ob.Obj, +rt: Ob.Obj, +es: On.Edits(), +g: G.Reg(Ob.Obj), +a: La.Ops(), +gi: G.Is(Ob.Obj, g), +f: Tu.Fair(Ob.Obj, es, g), +ag: La.Agree(a, Fi.Program.ops(old, g))) ->
  S.All(La.Name(), ks, k => {La.Count(Fi.Program.ops(rt, G.Reg.edits(Ob.Obj, es, g)), k) == La.Count(Step.ops(old, rt, es, a), k) : Nat}):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (Equal.sym(Nat, La.Count(Step.ops(old, rt, es, a), k), La.Count(Fi.Program.ops(rt, G.Reg.edits(Ob.Obj, es, g)), k), step.users(old, rt, es, g, a, k, gi, f, ag)), step.back(rest, old, rt, es, g, a, gi, f, ag))

def step.agree(+old: Ob.Obj, +rt: Ob.Obj, +es: On.Edits(), +g: G.Reg(Ob.Obj), +a: La.Ops(), +gi: G.Is(Ob.Obj, g), +f: Tu.Fair(Ob.Obj, es, g), +ag: La.Agree(a, Fi.Program.ops(old, g))) -> La.Agree(Step.ops(old, rt, es, a), Fi.Program.ops(rt, G.Reg.edits(Ob.Obj, es, g))):
  (step.half(La.Of(Step.ops(old, rt, es, a)), old, rt, es, g, a, gi, f, ag), step.back(La.Of(Fi.Program.ops(rt, G.Reg.edits(Ob.Obj, es, g))), old, rt, es, g, a, gi, f, ag))

# the labels of the program l are those of the homes g and of its runtime
def Fine(+g: G.Reg(Ob.Obj), +l: Lk.Linked) -> Data:
  Sigma<&2, &2, La.Ops(), a => K.P2({Lk.Linked.labels(l) == La.Run(a) : Lb.Labels}, La.Agree(a, Fi.Program.ops(Lk.Linked.runtime(l), g)))>

def empty.fine() -> Fine(Nil{}, Lk.Linked.empty()):
  (Nil{}, ({==}, (Unit{}, Unit{})))

def step.run(+o: Lk.Linked, +rt: Ob.Obj, +es: On.Edits(), +deep: Nat, +a: La.Ops(), e: {Lk.Linked.labels(o) == La.Run(a) : Lb.Labels}) -> {Lk.Linked.labels(On.On(o, rt, es, deep)) == La.Run(Step.ops(Lk.Linked.runtime(o), rt, es, a)) : Lb.Labels}:
  +old = Lk.Linked.runtime(o)
  +m = Edits.ops(es, a)
  +x = La.More(Ob.Place, Lk.Obj.labels(rt), m)
  +y = La.Run(Step.ops(old, rt, es, a))
  Equal.trans(Lb.Labels, Lk.Linked.labels(On.On(o, rt, es, deep)), Lb.Labels.less(Ob.Place, Lk.Obj.labels(old), Lb.Labels.more(Ob.Place, Lk.Obj.labels(rt), Lk.Edits.labels(es, Lk.Linked.labels(o)))), y, On.labels(o, rt, es, deep),
    (%Equal.sym(Lb.Labels, Lk.Linked.labels(o), La.Run(a), e) : {Lb.Labels.less(Ob.Place, Lk.Obj.labels(old), Lb.Labels.more(Ob.Place, Lk.Obj.labels(rt), Lk.Edits.labels(es, _))) == y : Lb.Labels};
     %Equal.sym(Lb.Labels, Lk.Edits.labels(es, La.Run(a)), La.Run(m), edits.run(es, a)) : {Lb.Labels.less(Ob.Place, Lk.Obj.labels(old), Lb.Labels.more(Ob.Place, Lk.Obj.labels(rt), _)) == y : Lb.Labels};
     %La.run.more(Ob.Place, Lk.Obj.labels(rt), m) : {Lb.Labels.less(Ob.Place, Lk.Obj.labels(old), _) == y : Lb.Labels};
     Equal.sym(Lb.Labels, y, Lb.Labels.less(Ob.Place, Lk.Obj.labels(old), La.Run(x)), La.run.less(Ob.Place, Lk.Obj.labels(old), x))))

# FACT: and so they are after one step
def step.fine(+o: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +es: On.Edits(), +deep: Nat, gi: G.Is(Ob.Obj, g), f: Tu.Fair(Ob.Obj, es, g), h: Fine(g, o)) -> Fine(G.Reg.edits(Ob.Obj, es, g), On.On(o, rt, es, deep)):
  (+a, h1) = h
  (e, ag) = h1
  (Step.ops(Lk.Linked.runtime(o), rt, es, a), (step.run(o, rt, es, deep, a, e),
    (%Equal.sym(Ob.Obj, Lk.Linked.runtime(On.On(o, rt, es, deep)), rt, On.runtime(o, rt, es, deep)) : La.Agree(Step.ops(Lk.Linked.runtime(o), rt, es, a), Fi.Program.ops(_, G.Reg.edits(Ob.Obj, es, g))); step.agree(Lk.Linked.runtime(o), rt, es, g, a, gi, f, ag))))

# All turns
# ---------

def new.fine(+deep: Nat, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +l: Lk.Linked, n: On.New(deep, g, rt, l)) -> Fine(g, l):
  (+fs, h1) = n
  (el, h2) = h1
  (f, eg) = h2
  %Equal.sym(Lk.Linked, l, On.On(Lk.Linked.empty(), rt, fs, deep), el) : Fine(g, _)
  %eg : Fine(_, On.On(Lk.Linked.empty(), rt, fs, deep))
  step.fine(Lk.Linked.empty(), Nil{}, rt, fs, deep, Unit{}, f, empty.fine())

def way.fine(+deep: Nat, +o: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +es: On.Edits(), +l: Lk.Linked, w: On.Way(deep, o, g, rt, es, l), gi: G.Is(Ob.Obj, g), f: Tu.Fair(Ob.Obj, es, g), h: Fine(g, o)) -> Fine(G.Reg.edits(Ob.Obj, es, g), l):
  match w:
    case Inl{v}:
      (_, el) = v
      %Equal.sym(Lk.Linked, l, On.On(o, rt, es, deep), el) : Fine(G.Reg.edits(Ob.Obj, es, g), _)
      step.fine(o, g, rt, es, deep, gi, f, h)
    case Inr{v}:
      new.fine(deep, G.Reg.edits(Ob.Obj, es, g), rt, l, v)

# two programs with the same runtime and homes; m is made from nothing
def at.same(+l: Lk.Linked, +m: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +c: U32, h: Fine(g, l), run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, em: {Lk.Linked.labels(m) == La.Run(Fi.Program.ops(rt, g)) : Lb.Labels}) ->
  {Lb.Labels.at(Lk.Linked.labels(l), c) == Lb.Labels.at(Lk.Linked.labels(m), c) : List<&2, Lb.Use>}:
  (+a, h1) = h
  (el, ag) = h1
  %Equal.sym(Lb.Labels, Lk.Linked.labels(l), La.Run(a), el) : {Lb.Labels.at(_, c) == Lb.Labels.at(Lk.Linked.labels(m), c) : List<&2, Lb.Use>}
  %Equal.sym(Lb.Labels, Lk.Linked.labels(m), La.Run(Fi.Program.ops(rt, g)), em) : {Lb.Labels.at(La.Run(a), c) == Lb.Labels.at(_, c) : List<&2, Lb.Use>}
  La.at.same(a, Fi.Program.ops(rt, g), c, (%run : La.Agree(a, Fi.Program.ops(_, g)); ag))

def others.same(+l: Lk.Linked, +m: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, h: Fine(g, l), run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, em: {Lk.Linked.labels(m) == La.Run(Fi.Program.ops(rt, g)) : Lb.Labels}) ->
  {Lb.Labels.others(Lk.Linked.labels(l)) == Lb.Labels.others(Lk.Linked.labels(m)) : List<&2, List<&2, Word(8n)>>}:
  (+a, h1) = h
  (el, ag) = h1
  %Equal.sym(Lb.Labels, Lk.Linked.labels(l), La.Run(a), el) : {Lb.Labels.others(_) == Lb.Labels.others(Lk.Linked.labels(m)) : List<&2, List<&2, Word(8n)>>}
  %Equal.sym(Lb.Labels, Lk.Linked.labels(m), La.Run(Fi.Program.ops(rt, g)), em) : {Lb.Labels.others(La.Run(a)) == Lb.Labels.others(_) : List<&2, List<&2, Word(8n)>>}
  La.others.same(a, Fi.Program.ops(rt, g), (%run : La.Agree(a, Fi.Program.ops(_, g)); ag))
