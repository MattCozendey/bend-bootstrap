# The engine: the labels after any turns
# ======================================
#
# The linker counts for each label how many objects use it. After any turns these are the
# objects of the homes, and the runtime (Fine). So the labels are the same as those of the
# program that these homes make from nothing.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_sorted.bend as S
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_count.bend as Co
import ../../../Compiler/Wasm/Link/proofs/num_labels.bend as La
import ../../../Compiler/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Shared/proofs/kit.bend as K
import ./all_on.bend as On
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ./terms.bend as Te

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

def set.users(g: G.Reg(), +k: La.Name(), +h: Nt.Home, +q: Ob.Obj) -> {Nat.add(Users(G.Reg.set(g, h, q), k), May.uses(G.Get(g, h), k)) == Nat.add(Users(g, k), Uses(q, k)) : Nat}:
  match g:
    case Nil{}:
      %K.add.zero(Uses(q, k)) : {Nat.add(Nat.add(Uses(q, k), 0n), 0n) == _ : Nat}
      K.add.zero(Nat.add(Uses(q, k), 0n))
    case Con{Nb.Part{+i, +o}, +rest}:
      -t2 = Nat.add(Nat.add(Uses(o, k), Users(rest, k)), Uses(q, k))
      -t1 = Nat.add(Nat.add(Uses(o, k), Users(G.Reg.set(rest, h, q), k)), May.uses(G.Get(rest, h), k))
      By.cmp(Lk.Home.cmp(h, i), c => {Nat.add(Users(Lk.Sorted.set.if(Nb.Part, c, Nb.Part{h, q}, Nb.Part{i, o}, rest, u => G.Reg.set(rest, h, q)), k), May.uses(G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, o}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))), k)) == t2 : Nat}, (%K.add.comm(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k))) : {Nat.add(Nat.add(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k))), 0n) == _ : Nat}; K.add.zero(Nat.add(Uses(q, k), Nat.add(Uses(o, k), Users(rest, k))))), Co.three(Uses(q, k), Users(rest, k), Uses(o, k)), (%Equal.sym(Nat, t2, Nat.add(Uses(o, k), Nat.add(Users(rest, k), Uses(q, k))), K.add.assoc(Uses(o, k), Users(rest, k), Uses(q, k))) : {t1 == _ : Nat}; %set.users(rest, k, h, q) : {t1 == Nat.add(Uses(o, k), _) : Nat}; K.add.assoc(Uses(o, k), Users(G.Reg.set(rest, h, q), k), May.uses(G.Get(rest, h), k))))

def cut.users(g: G.Reg(), +k: La.Name(), +h: Nt.Home) -> {Nat.add(Users(G.Reg.cut(g, h), k), May.uses(G.Get(g, h), k)) == Users(g, k) : Nat}:
  match g:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +o}, +rest}:
      By.cmp(Lk.Home.cmp(h, i), c => {Nat.add(Users(Lk.Sorted.cut.if(Nb.Part, c, Nb.Part{i, o}, rest, u => G.Reg.cut(rest, h)), k), May.uses(G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, o}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))), k)) == Nat.add(Uses(o, k), Users(rest, k)) : Nat}, K.add.zero(Nat.add(Uses(o, k), Users(rest, k))), K.add.comm(Users(rest, k), Uses(o, k)), (%cut.users(rest, k, h) : {Nat.add(Nat.add(Uses(o, k), Users(G.Reg.cut(rest, h), k)), May.uses(G.Get(rest, h), k)) == Nat.add(Uses(o, k), _) : Nat}; K.add.assoc(Uses(o, k), Users(G.Reg.cut(rest, h), k), May.uses(G.Get(rest, h), k))))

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
      +t1 = La.Fewer(lo, La.More(lp, r))
      %La.run.more(lp, r) : {Lk.Edits.labels(rest, Lk.Labels.less(lo, _)) == La.Run(Edits.ops(rest, t1)) : Lk.Labels}
      %La.run.less(lo, La.More(lp, r)) : {Lk.Edits.labels(rest, _) == La.Run(Edits.ops(rest, t1)) : Lk.Labels}
      edits.run(rest, t1)

# the uses after some edits, when there are c more than the homes have
def edits.users(es: List<&2, Lk.Edit>, +g: G.Reg(), +r: La.Ops(), +c: Nat, +k: La.Name(), +gi: G.Is(g), f: E.Fair(es, g), +en: {La.Count(r, k) == Nat.add(c, Users(g, k)) : Nat}) -> {La.Count(Edits.ops(es, r), k) == Nat.add(c, Users(G.Reg.edits(es, g), k)) : Nat}:
  match es:
    case Nil{}:
      en
    case Con{Lk.Edit{+h, +o, +p}, +rest}:
      (_, f1) = f
      (old, f2) = f1
      (once, more) = f2
      -t2 = Nat.add(May.uses(p, k), Nat.add(c, Users(g, k)))
      +g1 = G.Reg.put(g, h, p)
      -t1 = Nat.add(Nat.add(c, Users(g1, k)), May.uses(o, k))
      +lo = Lk.Maybe.labels(o)
      +lp = Lk.Maybe.labels(p)
      +t3 = La.More(lp, r)
      edits.users(rest, g1, La.Fewer(lo, t3), c, k, G.put.is(p, g, h, gi), Co.fair.put(rest, g, h, p, gi, more, once),
        (%Co.sub.eq(Nat.add(c, Users(g1, k)), May.uses(o, k), La.Count(t3, k),
            (%Equal.sym(Nat, La.Count(t3, k), Nat.add(May.uses(p, k), La.Count(r, k)), La.count.more(lp, r, k)) : {t1 == _ : Nat};
             %Equal.sym(Nat, La.Count(r, k), Nat.add(c, Users(g, k)), en) : {t1 == Nat.add(May.uses(p, k), _) : Nat};
             Equal.trans(Nat, t1, Nat.add(c, Nat.add(Users(g1, k), May.uses(o, k))), t2, K.add.assoc(c, Users(g1, k), May.uses(o, k)), (%Equal.sym(Nat, Nat.add(Users(g1, k), May.uses(o, k)), Nat.add(Users(g, k), May.uses(p, k)), (%old : {Nat.add(Users(g1, k), May.uses(_, k)) == Nat.add(Users(g, k), May.uses(p, k)) : Nat}; {\{Some: q => set.users(g, k, h, q); \{None: Equal.trans(Nat, Nat.add(Users(G.Reg.cut(g, h), k), May.uses(G.Get(g, h), k)), Users(g, k), Nat.add(Users(g, k), 0n), cut.users(g, k, h), Equal.sym(Nat, Nat.add(Users(g, k), 0n), Users(g, k), K.add.zero(Users(g, k)))); \{}}} : @p2: G.Obj() -> {Nat.add(Users(G.Reg.put(g, h, p2), k), May.uses(G.Get(g, h), k)) == Nat.add(Users(g, k), May.uses(p2, k)) : Nat}}(p))) : {Nat.add(c, _) == t2 : Nat}; %K.add.assoc(c, Users(g, k), May.uses(p, k)) : {_ == t2 : Nat}; K.add.comm(Nat.add(c, Users(g, k)), May.uses(p, k)))))) : {La.Count(La.Fewer(lo, t3), k) == _ : Nat}; La.count.less(lo, t3, k)))

# A program from nothing
# ----------------------

def parts.users(ps: List<&2, Nb.Part>, +r: La.Ops(), +k: La.Name()) -> {La.Count(Fi.Parts.ops(ps, r), k) == Nat.add(Users(ps, k), La.Count(r, k)) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{_, +o}, +rest}:
      -t1 = Nat.add(Nat.add(Uses(o, k), Users(rest, k)), La.Count(r, k))
      +t = Lk.Obj.labels(o)
      Equal.trans(Nat, La.Count(Fi.Parts.ops(rest, La.More(t, r)), k), Nat.add(Users(rest, k), La.Count(La.More(t, r), k)), t1, parts.users(rest, La.More(t, r), k),
        (%Equal.sym(Nat, La.Count(La.More(t, r), k), Nat.add(Uses(o, k), La.Count(r, k)), La.count.more(t, r, k)) : {Nat.add(Users(rest, k), _) == t1 : Nat};
         Equal.sym(Nat, t1, Nat.add(Users(rest, k), Nat.add(Uses(o, k), La.Count(r, k))), A1.add.turn(Uses(o, k), Users(rest, k), La.Count(r, k)))))

# FACT: the uses in the program of the homes g
def program.users(+rt: Ob.Obj, +g: G.Reg(), +k: La.Name()) -> {La.Count(Fi.Program.ops(rt, g), k) == Nat.add(Uses(rt, k), Users(g, k)) : Nat}:
  +t2 = Fi.Parts.ops(g, Nil{})
  -t1 = Nat.add(Uses(rt, k), Users(g, k))
  Equal.trans(Nat, La.Count(Fi.Program.ops(rt, g), k), Nat.add(Uses(rt, k), La.Count(t2, k)), t1, La.count.more(Lk.Obj.labels(rt), t2, k),
    (%Equal.sym(Nat, La.Count(t2, k), Nat.add(Users(g, k), 0n), parts.users(g, Nil{}, k)) : {Nat.add(Uses(rt, k), _) == t1 : Nat};
     %Equal.sym(Nat, Nat.add(Users(g, k), 0n), Users(g, k), K.add.zero(Users(g, k))) : {Nat.add(Uses(rt, k), _) == t1 : Nat}; {==}))

# each name has as many uses in both
def agree.at(+a: La.Ops(), +b: La.Ops(), +k: La.Name(), g: La.Agree(a, b)) -> {La.Count(a, k) == La.Count(b, k) : Nat}:
  (g1, g2) = g
  {\{Zero: \{Zero: ea2 => eb2 => {==}; \{Succ: +q => ea2 => +eb2 => (%ea2 : {_ == 1n+q : Nat}; %La.all.at(b, k, q, i => {La.Count(b, i) == La.Count(a, i) : Nat}, g2, eb2) : {_ == 1n+q : Nat}; eb2); \{}}}; \{Succ: p => q => +ea2 => eb2 => (%ea2 : {_ == q : Nat}; %eb2 : {La.Count(a, k) == _ : Nat}; La.all.at(a, k, p, i => {La.Count(a, i) == La.Count(b, i) : Nat}, g1, ea2)); \{}}} : @n2: Nat -> @m2: Nat -> @+ea2: {La.Count(a, k) == n2 : Nat} -> @+eb2: {La.Count(b, k) == m2 : Nat} -> {n2 == m2 : Nat}}(La.Count(a, k), La.Count(b, k), {==}, {==})

# One step
# --------

# the operations of a step from a program with the runtime old, after its own ones a
def Step.ops(+old: Ob.Obj, +rt: Ob.Obj, +es: On.Edits(), a: La.Ops()) -> La.Ops():
  La.Fewer(Lk.Obj.labels(old), La.More(Lk.Obj.labels(rt), Edits.ops(es, a)))

def step.users(+old: Ob.Obj, +rt: Ob.Obj, +es: On.Edits(), +g: G.Reg(), +a: La.Ops(), +k: La.Name(), +gi: G.Is(g), f: E.Fair(es, g), ag: La.Agree(a, Fi.Program.ops(old, g))) ->
  {La.Count(Step.ops(old, rt, es, a), k) == La.Count(Fi.Program.ops(rt, G.Reg.edits(es, g)), k) : Nat}:
  +g2 = G.Reg.edits(es, g)
  +u = Users(g2, k)
  -t1 = Nat.add(Nat.add(Uses(rt, k), u), Uses(old, k))
  +m = Edits.ops(es, a)
  +x = La.More(Lk.Obj.labels(rt), m)
  %Equal.sym(Nat, La.Count(Fi.Program.ops(rt, g2), k), Nat.add(Uses(rt, k), u), program.users(rt, g2, k)) : {La.Count(La.Fewer(Lk.Obj.labels(old), x), k) == _ : Nat}
  %Co.sub.eq(Nat.add(Uses(rt, k), u), Uses(old, k), La.Count(x, k),
        (%Equal.sym(Nat, La.Count(x, k), Nat.add(Uses(rt, k), La.Count(m, k)), La.count.more(Lk.Obj.labels(rt), m, k)) : {t1 == _ : Nat};
         %Equal.sym(Nat, La.Count(m, k), Nat.add(Uses(old, k), u), edits.users(es, g, a, Uses(old, k), k, gi, f,
             (%program.users(old, g, k) : {La.Count(a, k) == _ : Nat}; agree.at(a, Fi.Program.ops(old, g), k, ag)))) :
           {t1 == Nat.add(Uses(rt, k), _) : Nat};
         %K.add.comm(u, Uses(old, k)) : {t1 == Nat.add(Uses(rt, k), _) : Nat};
         K.add.assoc(Uses(rt, k), u, Uses(old, k)))) : {La.Count(La.Fewer(Lk.Obj.labels(old), x), k) == _ : Nat}
  La.count.less(Lk.Obj.labels(old), x, k)

def step.half(ks: La.Names(), +old: Ob.Obj, +rt: Ob.Obj, +es: On.Edits(), +g: G.Reg(), +a: La.Ops(), +gi: G.Is(g), +f: E.Fair(es, g), +ag: La.Agree(a, Fi.Program.ops(old, g))) ->
  S.All(La.Name(), ks, k => {La.Count(Step.ops(old, rt, es, a), k) == La.Count(Fi.Program.ops(rt, G.Reg.edits(es, g)), k) : Nat}):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (step.users(old, rt, es, g, a, k, gi, f, ag), step.half(rest, old, rt, es, g, a, gi, f, ag))

def step.back(ks: La.Names(), +old: Ob.Obj, +rt: Ob.Obj, +es: On.Edits(), +g: G.Reg(), +a: La.Ops(), +gi: G.Is(g), +f: E.Fair(es, g), +ag: La.Agree(a, Fi.Program.ops(old, g))) ->
  S.All(La.Name(), ks, k => {La.Count(Fi.Program.ops(rt, G.Reg.edits(es, g)), k) == La.Count(Step.ops(old, rt, es, a), k) : Nat}):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (Equal.sym(Nat, La.Count(Step.ops(old, rt, es, a), k), La.Count(Fi.Program.ops(rt, G.Reg.edits(es, g)), k), step.users(old, rt, es, g, a, k, gi, f, ag)), step.back(rest, old, rt, es, g, a, gi, f, ag))

# the labels of the program l are those of the homes g and of its runtime
def Fine(+g: G.Reg(), +l: Lk.Linked) -> Data:
  Sigma<&2, &2, La.Ops(), a => K.P2({Lk.Linked.labels(l) == La.Run(a) : Lk.Labels}, La.Agree(a, Fi.Program.ops(Lk.Linked.runtime(l), g)))>

def empty.fine() -> Fine(Nil{}, Lk.Linked.empty()):
  (Nil{}, ({==}, (Unit{}, Unit{})))

# FACT: and so they are after one step
def step.fine(+o: Lk.Linked, +g: G.Reg(), +rt: Ob.Obj, +es: On.Edits(), +deep: Nat, +gi: G.Is(g), +f: E.Fair(es, g), h: Fine(g, o)) -> Fine(G.Reg.edits(es, g), On.On(o, rt, es, deep)):
  (+a, h1) = h
  (e, +ag) = h1
  +t3 = Lk.Obj.labels(rt)
  +t1 = Lk.Linked.runtime(o)
  +t4 = Step.ops(t1, rt, es, a)
  (t4, ((+old = t1; +t2 = Lk.Obj.labels(old); +m = Edits.ops(es, a); +x = La.More(t3, m); +y = La.Run(Step.ops(old, rt, es, a)); Equal.trans(Lk.Labels, Lk.Linked.labels(On.On(o, rt, es, deep)), Lk.Labels.less(t2, Lk.Labels.more(t3, Lk.Edits.labels(es, Lk.Linked.labels(o)))), y, On.labels(o, rt, es, deep), (%Equal.sym(Lk.Labels, Lk.Linked.labels(o), La.Run(a), e) : {Lk.Labels.less(t2, Lk.Labels.more(t3, Lk.Edits.labels(es, _))) == y : Lk.Labels}; %Equal.sym(Lk.Labels, Lk.Edits.labels(es, La.Run(a)), La.Run(m), edits.run(es, a)) : {Lk.Labels.less(t2, Lk.Labels.more(t3, _)) == y : Lk.Labels}; %La.run.more(t3, m) : {Lk.Labels.less(t2, _) == y : Lk.Labels}; Equal.sym(Lk.Labels, y, Lk.Labels.less(t2, La.Run(x)), La.run.less(t2, x))))),
    (%Equal.sym(Ob.Obj, Lk.Linked.runtime(On.On(o, rt, es, deep)), rt, On.runtime(o, rt, es, deep)) : La.Agree(t4, Fi.Program.ops(_, G.Reg.edits(es, g))); (step.half(La.Of(t4), t1, rt, es, g, a, gi, f, ag), step.back(La.Of(Fi.Program.ops(rt, G.Reg.edits(es, g))), t1, rt, es, g, a, gi, f, ag)))))

def way.fine(+deep: Nat, +o: Lk.Linked, +g: G.Reg(), +rt: Ob.Obj, +es: On.Edits(), +l: Lk.Linked, w: On.Way(deep, o, g, rt, es, l), gi: G.Is(g), f: E.Fair(es, g), h: Fine(g, o)) -> Fine(G.Reg.edits(es, g), l):
  match w:
    case Inl{v}:
      (_, el) = v
      %Equal.sym(Lk.Linked, l, On.On(o, rt, es, deep), el) : Fine(G.Reg.edits(es, g), _)
      step.fine(o, g, rt, es, deep, gi, f, h)
    case Inr{v}:
      (+fs, h1) = v
      (el2, h2) = h1
      (f2, eg) = h2
      %Equal.sym(Lk.Linked, l, On.On(Lk.Linked.empty(), rt, fs, deep), el2) : Fine(G.Reg.edits(es, g), _)
      %eg : Fine(_, On.On(Lk.Linked.empty(), rt, fs, deep))
      step.fine(Lk.Linked.empty(), Nil{}, rt, fs, deep, Unit{}, f2, empty.fine())

# two programs with the same runtime and homes; m is made from nothing
def at.same(+l: Lk.Linked, +m: Lk.Linked, +g: G.Reg(), +rt: Ob.Obj, +c: U32, h: Fine(g, l), run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, em: {Lk.Linked.labels(m) == La.Run(Fi.Program.ops(rt, g)) : Lk.Labels}) ->
  {Lk.Labels.at(Lk.Linked.labels(l), c) == Lk.Labels.at(Lk.Linked.labels(m), c) : List<&2, Lk.Use>}:
  (+a, h1) = h
  (el, ag) = h1
  %Equal.sym(Lk.Labels, Lk.Linked.labels(l), La.Run(a), el) : {Lk.Labels.at(_, c) == Lk.Labels.at(Lk.Linked.labels(m), c) : List<&2, Lk.Use>}
  %Equal.sym(Lk.Labels, Lk.Linked.labels(m), La.Run(Fi.Program.ops(rt, g)), em) : {Lk.Labels.at(La.Run(a), c) == Lk.Labels.at(_, c) : List<&2, Lk.Use>}
  La.at.same(a, Fi.Program.ops(rt, g), c, (%run : La.Agree(a, Fi.Program.ops(_, g)); ag))

def others.same(+l: Lk.Linked, +m: Lk.Linked, +g: G.Reg(), +rt: Ob.Obj, h: Fine(g, l), run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, em: {Lk.Linked.labels(m) == La.Run(Fi.Program.ops(rt, g)) : Lk.Labels}) ->
  {Te.others.labels(l) == Te.others.labels(m) : List<&2, List<&2, Word(8n)>>}:
  (+a, h1) = h
  (el, ag) = h1
  %Equal.sym(Lk.Labels, Lk.Linked.labels(l), La.Run(a), el) : {Lk.Labels.others(_) == Te.others.labels(m) : List<&2, List<&2, Word(8n)>>}
  %Equal.sym(Lk.Labels, Lk.Linked.labels(m), La.Run(Fi.Program.ops(rt, g)), em) : {Lk.Labels.others(La.Run(a)) == Lk.Labels.others(_) : List<&2, List<&2, Word(8n)>>}
  La.others.same(a, Fi.Program.ops(rt, g), (%run : La.Agree(a, Fi.Program.ops(_, g)); ag))
