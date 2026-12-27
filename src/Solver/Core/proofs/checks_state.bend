import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Link/proofs/num_hash.bend as Nh
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../spec.bend as D
import ../ones.bend as On
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_bare.bend as B
import ./checks_end.bend as En
import ./checks_first.bend as Fi
import ./checks_go.bend as Go
import ./checks_price.bend as Pc
import ./checks_say.bend as Sa
import ./checks_turn.bend as Tu
import ./solver_checks.bend as Cs
import ./solver_out.bend as O
import ./solver_over.bend as Ov
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_core.bend as Co
import ./solver_every.bend as E

# The states of a question over the pages, without the glances
# ============================================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

# Enough fuel
# -----------

# the fuel pays for the defs of the part r, or it is the most that there is
type Pays<-mx: U32, -book: Defs(), -r: Names()> is Data:
  Pays.least{h: Go.Le(Nat.add(U32.to_nat(2048), List.length(&2, Bk.Def, D.Defs.keep(book, r))), U32.to_nat(mx))}
  Pays.most{e: {mx == Lk.Page.never() : U32}}

def pays_of(-mx: U32, -book: Defs(), -r: Names(), h: Sl.Pays(mx, List.length(&2, Bk.Def, D.Defs.keep(book, r)))) -> Pays<mx, book, r>:
  match h:
    case Inl{h}:
      Pays.least{h}
    case Inr{e}:
      Pays.most{e}

def big_most(+mx: U32, +em: {mx == Lk.Page.never() : U32}, -c: V.Part) -> Go.Big(U32.to_nat(mx), c):
  +m => h => _ => (%Ix.to.from(m, h) : Go.Le(_, U32.to_nat(mx)); Q.le.nat(U32.from_nat(m), mx, (%Equal.sym(U32, mx, Lk.Page.never(), em) : {U32.is_le(U32.from_nat(m), _) == True{} : Bool}; Nh.never.le(U32.from_nat(m)))))

def big(+mx: U32, +book: Defs(), +r: Names(), +c: V.Part, h: Pays<mx, book, r>, +hc: Go.Le(V.Part.size(c), List.length(&2, Bk.Def, D.Defs.keep(book, r)))) -> Go.Big(U32.to_nat(mx), c):
  match h:
    case Pays.most{+e}:
      big_most(mx, e, c)
    case Pays.least{+h}:
      +n = List.length(&2, Bk.Def, D.Defs.keep(book, r))
      +m => _ => l => K.le.trans(m, Pc.Units(c), U32.to_nat(mx), l,
        K.le.trans(Pc.Units(c), Nat.add(U32.to_nat(V.Step.units(2n)), n), U32.to_nat(mx), Pc.two_less(U32.to_nat(V.Step.units(2n)), V.Part.size(c), U32.to_nat(V.Step.units(2n)), n, K.le.refl(U32.to_nat(V.Step.units(2n))), hc), h))

def one_le(+mx: U32, +book: Defs(), +r: Names(), h: Pays<mx, book, r>) -> Go.Le(1n, U32.to_nat(mx)):
  match h:
    case Pays.most{+em}:
      Q.le.nat(1, mx, (%Equal.sym(U32, mx, Lk.Page.never(), em) : {U32.is_le(1, _) == True{} : Bool}; Nh.never.le(1)))
    case Pays.least{h}:
      +n = List.length(&2, Bk.Def, D.Defs.keep(book, r))
      K.le.trans(1n, Nat.add(U32.to_nat(2048), n), U32.to_nat(mx), Pc.two_less(1n, 0n, U32.to_nat(2048), n, Q.le.nat(1, 2048, {==}), K.le.of_zero(n)), h)

# One unit of work
# ----------------

# what is known of the question in each state
type Known<-book: Defs(), -open: Names(), -q: D.Question, -r: Names()> is Data:
  Known{
    kn: {Cs.Asked.known(q, Sl.Defs.names(book)) == True{} : Bool}, hq: {Sl.Question.within(q, r) == True{} : Bool}, hc: {Sl.Defs.within(D.Defs.keep(book, r), r) == True{} : Bool},
    ap: {Sl.Names.apart(r, open) == True{} : Bool}}

def Compiled.t(c: V.Compiled) -> V.Tried:
  match c:
    case V.Compiled{_, _, _, _, _, t, _, _}:
      t

def Stands(+ks: Names(), +open: Names(), +s: Nat, c: V.Compiled) -> Data:
  match c:
    case V.Compiled{_, _, _, _, over, t, _, _}:
      Go.Stage<ks, open, over, s, t>

def tried_of(-i: D.Instance, t: V.Tried, h: Sp.Tried.Ok(i, t)) -> Sp.Shelf.For<V.Tried.x(t), D.Instance.fill(i, V.Tried.world(t))>:
  match t h:
    case V.Tried{_, _, _, _, _, _, _} Sp.Tried.Of{_, ex, _, _, _, _, _}:
      ex

def fails_of(-i: D.Instance, t: V.Tried, h: Sp.Tried.Ok(i, t)) -> Sp.Every(V.Failed, V.Tried.fails(t), f => Sp.Failed.Ok(i, V.Tried.world(t), V.Tried.x(t), f)):
  match t h:
    case V.Tried{_, _, _, _, _, _, _} Sp.Tried.Of{_, _, _, _, fs, _, _}:
      fs

def rests_go(rs: List<&2, V.Run>, +i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, h: Sp.Every(V.Run, rs, r => Sp.Run.Ok(i, w, x, r))) -> Sp.Every(V.Run, rs, r => Go.Waits(x, r)):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{V.Run{V.Job{+asked, +p, +old, +step, +choices, +fit}, +left}, +rest} Sp.And{Sp.And{Sp.And{ej, _}, hf}, h}:
      Sp.And{Sp.And{Equal.cong(V.Job, V.Part, z => V.Job.p(z), V.Job{asked, p, old, step, choices, fit}, Sp.Job.over(asked, old, step, i, x), ej), hf}, rests_go(rest, i, w, x, h)}

def rests_of(+i: D.Instance, t: V.Tried, h: Sp.Tried.Ok(i, t)) -> Go.Rests(t):
  match t h:
    case V.Tried{+w, +x, _, _, _, +rs, _} Sp.Tried.Of{_, _, _, _, _, rs2, _}:
      rests_go(rs, i, w, x, rs2)

def paid_t(r: V.Worked & V.Stay, -i: D.Instance, -names: Nm.Trie<Bool>, -bad: List<&2, Sl.Hint>, -whole: Bool, -over: Nm.Trie<Bool>, -more: List<&2, V.Tried>, -turns: List<&2, V.Turn>, -fuel: U32) ->
  {P.Paid.c(Pair.fst(V.Paid, V.Stay, V.Paid.of(r, i, names, bad, whole, over, more, turns, fuel))) == V.Compiled{i, names, bad, whole, over, Go.Worked.t(Pair.fst(V.Worked, V.Stay, r)), more, turns} : V.Compiled}:
  match r:
    case (V.Worked{_, _}, _):
      {==}

# the question asks for its names in each state of the instance, and none of them rests on a hole
def plain(+book: Defs(), +open: Names(), +q: D.Question, +r: Names(), kw: Known<book, open, q, r>, c: V.Compiled, rep: Sp.Represents(c, D.Instance{book, open})) -> Tu.Plain(q, Cs.Question.names(q), c):
  match kw c rep:
    case Known{+kn, +hq, +hc, +ap} V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, en, eb, eg, ew, eo, +tt, ts, us}:
      +ks = Cs.Question.names(q)
      +w = V.Tried.world(t)
      +x = V.Tried.x(t)
      Sp.And{(%Equal.sym(Nm.Trie<Bool>, names, V.Names.of(Sl.Defs.names(book)), en) : Go.Asks(q, _, ks); En.asks(q, r, Sl.Defs.names(book), hq, kn)),
        (%Equal.sym(Nm.Trie<Bool>, over, V.Open.over(open, x), eo) : {Y.Names.meet(ks, _) == False{} : Bool};
         Ov.not_holed(ks, open, x, D.Defs.fill(book, open, w), tried_of(D.Instance{book, open}, t, tt), r, Cs.question_names(q, r, hq), ap,
           (%Equal.sym(Defs(), D.Defs.keep(D.Defs.fill(book, open, w), r), D.Defs.keep(book, r), Cs.fill_same(book, open, w, r, Cs.shuts_apart(book, r, open, ap))) : {Sl.Defs.within(_, r) == True{} : Bool}; hc)))}

# the first page
def begin(+mx: U32, +book: Defs(), +open: Names(), +q: D.Question, +r: Names(), kw: Known<book, open, q, r>, +pay: Pays<mx, book, r>, c: V.Compiled, +rep: Sp.Represents(c, D.Instance{book, open}), st: V.Stay) ->
  Stands(Cs.Question.names(q), open, 1n, B.Worked(c, mx, [q], False{}, st)):
  match kw c rep:
    case Known{+kn, +hq, +hc, +ap} V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{+ei, +en, +eb, +eg, +ew, +eo, +tt, +ts, +us}:
      +ks = Cs.Question.names(q)
      +i = {D.Instance{book, open} : D.Instance}
      +w = V.Tried.world(t)
      +x = V.Tried.x(t)
      +sf = tried_of(i, t, tt)
      +few = Pc.part_few(book, open, w, x, sf, ks, r, Cs.own_in(book, open, w, x, sf, q, r, hq, hc, ap))
      %Equal.sym(D.Instance, j, i, ei) : Stands(ks, open, 1n, B.Worked(V.Compiled{_, names, bad, whole, over, t, more, turns}, mx, [q], False{}, st))
      %Equal.sym(V.Compiled, B.Worked(V.Compiled{i, names, bad, whole, over, t, more, turns}, mx, [q], False{}, st), V.Compiled{i, names, bad, whole, over, Go.All(U32.to_nat(mx), t, i, names, over, q, False{}, V.Instance.fits(i, names, bad), st), more, turns},
        paid_t(V.Work.all(U32.to_nat(mx), t, i, names, over, [q], False{}, V.Instance.fits(i, names, bad), st), i, names, bad, whole, over, more, turns, mx)) : Stands(ks, open, 1n, _)
      Fi.first(U32.to_nat(mx), t, i, names, over, q, ks, (%Equal.sym(Nm.Trie<Bool>, names, V.Names.of(Sl.Defs.names(book)), en) : Go.Asks(q, _, ks); En.asks(q, r, Sl.Defs.names(book), hq, kn)), one_le(mx, book, r, pay), big(mx, book, r, V.Names.part(ks, x), pay, few),
        En.held(book, open, w, x, sf, ks, En.known_all(q, Sl.Defs.names(book), kn)), rests_of(i, t, tt),
        E.And.r(Go.Asks(q, names, ks), {Y.Names.meet(ks, over) == False{} : Bool}, plain(book, open, q, r, Known{kn, hq, hc, ap}, V.Compiled{j, names, bad, whole, over, t, more, turns}, Sp.Compiled.Of{ei, en, eb, eg, ew, eo, tt, ts, us})))

# each other page
def next(+mx: U32, +book: Defs(), +open: Names(), +q: D.Question, +r: Names(), +kw: Known<book, open, q, r>, +pay: Pays<mx, book, r>, c: V.Compiled, +rep: Sp.Represents(c, D.Instance{book, open}), +s: Nat, h: Stands(Cs.Question.names(q), open, s, c), st: V.Stay) ->
  Stands(Cs.Question.names(q), open, 1n+s, B.Worked(c, mx, [q], True{}, st)):
  match kw c rep:
    case Known{+kn, +hq, +hc, +ap} V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{+ei, +en, eb, eg, ew, eo, +tt, ts, us}:
      +ks = Cs.Question.names(q)
      +i = {D.Instance{book, open} : D.Instance}
      +w = V.Tried.world(t)
      +x = V.Tried.x(t)
      +sf = tried_of(i, t, tt)
      +few = Pc.part_few(book, open, w, x, sf, ks, r, Cs.own_in(book, open, w, x, sf, q, r, hq, hc, ap))
      %Equal.sym(D.Instance, j, i, ei) : Stands(ks, open, 1n+s, B.Worked(V.Compiled{_, names, bad, whole, over, t, more, turns}, mx, [q], True{}, st))
      %Equal.sym(V.Compiled, B.Worked(V.Compiled{i, names, bad, whole, over, t, more, turns}, mx, [q], True{}, st), V.Compiled{i, names, bad, whole, over, Go.All(U32.to_nat(mx), t, i, names, over, q, True{}, V.Instance.fits(i, names, bad), st), more, turns},
        paid_t(V.Work.all(U32.to_nat(mx), t, i, names, over, [q], True{}, V.Instance.fits(i, names, bad), st), i, names, bad, whole, over, more, turns, mx)) : Stands(ks, open, 1n+s, _)
      Go.stage(U32.to_nat(mx), t, i, names, over, q, ks, (%Equal.sym(Nm.Trie<Bool>, names, V.Names.of(Sl.Defs.names(book)), en) : Go.Asks(q, _, ks); En.asks(q, r, Sl.Defs.names(book), hq, kn)), one_le(mx, book, r, pay), big(mx, book, r, V.Names.part(ks, x), pay, few),
        En.held(book, open, w, x, sf, ks, En.known_all(q, Sl.Defs.names(book), kn)), rests_of(i, t, tt), s, V.Instance.fits(i, names, bad), st, h)
