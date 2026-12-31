# roles: the rows and the talk of a main while it reads a row
# ===========================================================
#
# An answer changes nothing of a stack but the offer that it ends. And what each command says that comes to a right end: the talk
# after it, and its claims (Pair/role.bend, Say.hear).

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../main.bend as Ma
import ./talk_held.bend as H
import ./state.bend as Sa
import ./main_row_spec.bend as Ms
import ./main_talk.bend as Mt

# The rows
# --------

def Frs() -> Data:
  List<&2, Fl.Frame>

def now.role(rs: Mt.Rows(), +b: Nat, +t: Nat, +x: H.Now) -> {Sa.Rows.role(b, Mt.Rows.now(rs, t, x)) == Sa.Rows.role(b, rs) : Frs()}:
  match rs:
    case Nil{}: {==}
    case Con{Sa.Row{+f, None{}}, +rest}: Equal.cong(Frs(), Frs(), y => Con{f, y}, Sa.Rows.role(b, Mt.Rows.now(rest, t, x)), Sa.Rows.role(b, rest), now.role(rest, b, t, x))
    case Con{Sa.Row{+f, Some{Sa.Held{+c, +p, +k, +real, H.Mine{+o, +n}}}}, +rest}: Equal.cong(Frs(), Frs(), y => Con{Sa.Join.frame(b, c), Con{f, y}}, Sa.Rows.role(b, Mt.Rows.now(rest, t, x)), Sa.Rows.role(b, rest), now.role(rest, b, t, x))

def now.real(rs: Mt.Rows(), +t: Nat, +x: H.Now) -> {Sa.Rows.real(Mt.Rows.now(rs, t, x)) == Sa.Rows.real(rs) : Frs()}:
  match rs:
    case Nil{}: {==}
    case Con{Sa.Row{+f, None{}}, +rest}: Equal.cong(Frs(), Frs(), y => Con{f, y}, Sa.Rows.real(Mt.Rows.now(rest, t, x)), Sa.Rows.real(rest), now.real(rest, t, x))
    case Con{Sa.Row{+f, Some{Sa.Held{+c, +p, +k, +real, H.Mine{+o, +n}}}}, +rest}: Equal.cong(Frs(), Frs(), y => Con{f, y}, Sa.Rows.real(Mt.Rows.now(rest, t, x)), Sa.Rows.real(rest), now.real(rest, t, x))

def now.under(rs: Mt.Rows(), +b: Nat, +t: Nat, +x: H.Now) -> {Sa.Rows.under(b, Mt.Rows.now(rs, t, x)) == Sa.Rows.under(b, rs) : Frs()}:
  match rs:
    case Nil{}: {==}
    case Con{Sa.Row{+f, None{}}, +rest}: Equal.cong(Frs(), Frs(), y => Con{f, y}, Sa.Rows.role(b, Mt.Rows.now(rest, t, x)), Sa.Rows.role(b, rest), now.role(rest, b, t, x))
    case Con{Sa.Row{+f, Some{Sa.Held{+c, +p, +k, +real, H.Mine{+o, +n}}}}, +rest}: Equal.cong(Frs(), Frs(), y => Con{f, y}, Sa.Rows.role(b, Mt.Rows.now(rest, t, x)), Sa.Rows.role(b, rest), now.role(rest, b, t, x))

def now.cut(rs: Mt.Rows(), +t: Nat, +x: H.Now) -> {Sa.Rows.cut(Mt.Rows.now(rs, t, x)) == Sa.Rows.cut(rs) : Maybe<&2, Nt.Fn>}:
  match rs:
    case Nil{}: {==}
    case Con{Sa.Row{+f, None{}}, +rest}: {==}
    case Con{Sa.Row{+f, Some{Sa.Held{+c, +p, +k, +real, H.Mine{+o, +n}}}}, +rest}: {==}

def held.now(r: Ro.Run, f: Fl.Frame, +cs: List<&2, Cu.Cut>, +c: Nt.Fn, +p: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +n: H.Now, +x: H.Now, h: Sa.Held.fine(cs, r, f, Sa.Held{c, p, k, real, H.Mine{o, n}})) -> Sa.Held.fine(cs, r, f, Sa.Held{c, p, k, real, H.Mine{o, x}}):
  match r f h:
    case Ro.Run{+q, +y, +i, +us} Fl.Frame{+u, +vs} h: h

def now.fine(rs: Mt.Rows(), +cs: List<&2, Cu.Cut>, +r: Ro.Run, +t: Nat, +x: H.Now, h: Sa.Rows.fine(cs, r, rs)) -> Sa.Rows.fine(cs, r, Mt.Rows.now(rs, t, x)):
  match rs h:
    case Nil{} _: Unit{}
    case Con{Sa.Row{+f, None{}}, +rest} h: now.fine(rest, cs, r, t, x, h)
    case Con{Sa.Row{+f, Some{Sa.Held{+c, +p, +k, +real, H.Mine{+o, +n}}}}, +rest} Tuple{a, g}: (held.now(r, f, cs, c, p, k, real, o, n, Mt.Pick(Nat.is_eq(1n+Mt.Len(Sa.Rows.mines(rest)), t), x, n), a), now.fine(rest, cs, r, t, x, g))

def now.len(+rs: Mt.Rows(), +t: Nat, +x: H.Now) -> {Mt.Len(Sa.Rows.mines(Mt.Rows.now(rs, t, x))) == Mt.Len(Sa.Rows.mines(rs)) : Nat}:
  %Equal.sym(Mt.Mines(), Sa.Rows.mines(Mt.Rows.now(rs, t, x)), Mt.Mines.now(Sa.Rows.mines(rs), t, x), Mt.rows.mines(rs, t, x)) : {Mt.Len(_) == Mt.Len(Sa.Rows.mines(rs)) : Nat}
  Mt.now.len(Sa.Rows.mines(rs), t, x)

# What goes on
# ------------

# FACT: the tree of Reg.next stays
def tree.now(s: Sa.Rest, +rs: Mt.Rows(), +b: Nat, +t: Nat, +x: H.Now) -> {Sa.Rest.tree(b, s, Mt.Rows.now(rs, t, x)) == Sa.Rest.tree(b, s, rs) : Gc.Tree}:
  match s:
    case Sa.Rest.new{}: {==}
    case Sa.Rest.asked{+k}: {==}
    case Sa.Rest.waits{+v}:
      %Equal.sym(Frs(), Sa.Rows.role(b, Mt.Rows.now(rs, t, x)), Sa.Rows.role(b, rs), now.role(rs, b, t, x)) : {Sa.Kept.tree(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(Re.Frames.tree(_), Re.Tree.of(v))) == Sa.Rest.tree(b, Sa.Rest.waits{v}, rs) : Gc.Tree}
      {==}
    case Sa.Rest.offered{+c}:
      %Equal.sym(Frs(), Sa.Rows.under(b, Mt.Rows.now(rs, t, x)), Sa.Rows.under(b, rs), now.under(rs, b, t, x)) :
        {Sa.Kept.tree(Nt.Wd.hdr{2n+Gc.Tree.count(Ss.Call.trees(Sa.Call.on(c, _))), Ss.Call.fn(c)}, Gc.Tree.con{Sa.Maybe.tree(Sa.Rows.cut(Mt.Rows.now(rs, t, x))), Ss.Call.trees(Sa.Call.on(c, _))}) == Sa.Rest.tree(b, Sa.Rest.offered{c}, rs) : Gc.Tree}
      %Equal.sym(Maybe<&2, Nt.Fn>, Sa.Rows.cut(Mt.Rows.now(rs, t, x)), Sa.Rows.cut(rs), now.cut(rs, t, x)) :
        {Sa.Kept.tree(Nt.Wd.hdr{2n+Gc.Tree.count(Ss.Call.trees(Sa.Call.on(c, Sa.Rows.under(b, rs)))), Ss.Call.fn(c)}, Gc.Tree.con{Sa.Maybe.tree(_), Ss.Call.trees(Sa.Call.on(c, Sa.Rows.under(b, rs)))}) == Sa.Rest.tree(b, Sa.Rest.offered{c}, rs) : Gc.Tree}
      {==}

def nil.now(+rs: Mt.Rows(), +t: Nat, +x: H.Now, h: {rs == Nil{} : Mt.Rows()}) -> {Mt.Rows.now(rs, t, x) == Nil{} : Mt.Rows()}:
  Equal.cong(Mt.Rows(), Mt.Rows(), y => Mt.Rows.now(y, t, x), rs, Nil{}, h)

# FACT: the program is where it was
def at.now(s: Sa.Rest, run: Ro.Run, p: Sa.Place, +rs: Mt.Rows(), +t: Nat, +x: H.Now, h: Sa.Rest.is_at(s, run, p, rs)) -> Sa.Rest.is_at(s, run, p, Mt.Rows.now(rs, t, x)):
  match s run p h:
    case Sa.Rest.new{} Ro.Run{+q, +y, +i, +us} Sa.Place{+n, +m, +k, +j, +vs, +asked} Tuple{e, g}: (nil.now(rs, t, x, e), g)
    case Sa.Rest.asked{+f} Ro.Run{+q, +y, +i, +us} Sa.Place{+n, +m, +k, +j, +vs, +asked} Tuple{e, g}: (nil.now(rs, t, x, e), g)
    case Sa.Rest.offered{+c} Ro.Run{+q, +y, +i, +us} +p1 h:
      %Equal.sym(Frs(), Sa.Rows.real(Mt.Rows.now(rs, t, x)), Sa.Rows.real(rs), now.real(rs, t, x)) : Sa.Run.at(Ro.Run{q, y, i, us}, p1, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(c, _)))
      h
    case Sa.Rest.waits{+v} Ro.Run{+q, +y, +i, +us} +p1 h:
      %Equal.sym(Frs(), Sa.Rows.real(Mt.Rows.now(rs, t, x)), Sa.Rows.real(rs), now.real(rs, t, x)) : Sa.Run.at(Ro.Run{q, y, i, us}, p1, Ss.Call.step(Fs.Prog.blocks(q), Ss.Give.call(v, _)))
      h

def offered.now(+rs: Mt.Rows(), +t: Nat, +x: H.Now, h: Sa.Rows.are_offered(rs)) -> Sa.Rows.are_offered(Mt.Rows.now(rs, t, x)):
  %Equal.sym(Maybe<&2, Nt.Fn>, Sa.Rows.cut(Mt.Rows.now(rs, t, x)), Sa.Rows.cut(rs), now.cut(rs, t, x)) : Ss.T(Maybe.is_some(&2, Nt.Fn, _))
  h

# FACT: and its words are good
def rest.now(s: Sa.Rest, +b: Nat, +rs: Mt.Rows(), +t: Nat, +x: H.Now, h: Sa.Rest.fine(b, s, rs)) -> Sa.Rest.fine(b, s, Mt.Rows.now(rs, t, x)):
  match s h:
    case Sa.Rest.new{} h: h
    case Sa.Rest.asked{+k} h: h
    case Sa.Rest.offered{+c} Tuple{Tuple{a, e}, Tuple{g, l}}:
      ((offered.now(rs, t, x, a), e), ((%Equal.sym(Frs(), Sa.Rows.role(b, Mt.Rows.now(rs, t, x)), Sa.Rows.role(b, rs), now.role(rs, b, t, x)) : Ss.T(Ss.Call.is_good(Sa.Call.on(c, _))); g), l))
    case Sa.Rest.waits{+v} Tuple{a, g}:
      (offered.now(rs, t, x, a), (%Equal.sym(Frs(), Sa.Rows.role(b, Mt.Rows.now(rs, t, x)), Sa.Rows.role(b, rs), now.role(rs, b, t, x)) : Ss.T(Ss.Call.is_good(Ss.Give.call(v, _))); g))

# where the program is with the rows rs
def Stands(+s: Sa.Rest, +b: Nat, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +p: Sa.Place, +rs: Mt.Rows()) -> Data:
  Gc.And(Sa.Rest.is_at(s, run, p, rs), Gc.And(Sa.Rest.fine(b, s, rs), Sa.Rows.fine(cs, run, rs)))

def stands.now(+s: Sa.Rest, +b: Nat, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +p: Sa.Place, +rs: Mt.Rows(), +t: Nat, +x: H.Now, h: Stands(s, b, cs, run, p, rs)) -> Stands(s, b, cs, run, p, Mt.Rows.now(rs, t, x)):
  match h:
    case Tuple{a, Tuple{g, f}}: (at.now(s, run, p, rs, t, x, a), (rest.now(s, b, rs, t, x, g), now.fine(rs, cs, run, t, x, f)))

def ended.by(n: H.Now, +o: Pa.Offer, h: {H.Now.offer(n, o) == None{} : Maybe<&2, Ro.Open>}) -> Ms.Now.ended(n):
  match n h:
    case H.Now.open{} h: K.none.some(Ro.Open, Empty, Ro.Open{None{}, o}, Equal.sym(Maybe<&2, Ro.Open>, Some{Ro.Open{None{}, o}}, None{}, h))
    case H.Now.local{} _: Unit{}
    case H.Now.value{_} _: Unit{}

# FACT: when the offer on top is open no more, it has its answer
def top.ended(rs: Mt.Rows(), +v: Fl.Val, +open: Mt.Opens(), +ss: H.Seens(), +gone: {Mt.Get(open, U32.from_nat(Mt.Len(Sa.Rows.mines(rs)))) == None{} : Maybe<&2, Ro.Open>}, h: Sa.Rows.are_offered(rs), g: H.Mines.seen(Sa.Rows.mines(rs), open, ss)) -> Ms.Rest.ended(Sa.Rest.waits{v}, rs):
  match rs h g:
    case Nil{} h _: K.ff(Empty, h)
    case Con{Sa.Row{_, None{}}, _} h _: K.ff(Empty, h)
    case Con{Sa.Row{_, Some{Sa.Held{+c, _, _, _, H.Mine{+o, +n}}}}, +rest} _ Tuple{_, Tuple{b, _}}:
      ended.by(n, o, Equal.trans(Maybe<&2, Ro.Open>, H.Now.offer(n, o), Mt.Get(open, U32.from_nat(1n+Mt.Len(Sa.Rows.mines(rest)))), None{}, Equal.sym(Maybe<&2, Ro.Open>, Mt.Get(open, U32.from_nat(1n+Mt.Len(Sa.Rows.mines(rest)))), H.Now.offer(n, o), b), gone))

# The talk
# --------

# what the talk waits for, when the input acc came. n: how many offers there are
def Waits(s: Sa.Rest, +n: Nat, acc: Maybe<&2, T.Bytes()>) -> Ro.Wait:
  match acc:
    case None{}: Sa.Rest.wait(s, n)
    case Some{_}: Ro.Wait.none{}

# rest: the responses that are left
def Took(acc: Maybe<&2, T.Bytes()>, s: Sa.Rest, p: Sa.Place, +rest: List<&2, T.Bytes()>) -> Data:
  match acc s p:
    case None{} _ Sa.Place{_, _, _, _, +vs, _}: {vs == rest : List<&2, T.Bytes()>}
    case Some{+j} Sa.Rest.new{} Sa.Place{_, _, _, +i, +vs, _}: Gc.And({j == i : T.Bytes()}, {vs == rest : List<&2, T.Bytes()>})
    case Some{+j} Sa.Rest.asked{_} Sa.Place{_, _, _, _, +vs, _}: {vs == Con{j, rest} : List<&2, T.Bytes()>}
    case Some{_} Sa.Rest.offered{_} _: Empty
    case Some{_} Sa.Rest.waits{_} _: Empty

def Place.asked(p: Sa.Place) -> List<&2, T.Bytes()>:
  match p:
    case Sa.Place{_, _, _, _, _, asked}: asked

def Speaks(t: Ro.Talk, +s: Sa.Rest, +n: Nat, +acc: Maybe<&2, T.Bytes()>, +p: Sa.Place) -> Data:
  match t:
    case Ro.Talk{_, _, _, +wait, _, +work, +rest, +asked}:
      Gc.And({asked == Place.asked(p) : List<&2, T.Bytes()>}, Gc.And({wait == Waits(s, n, acc) : Ro.Wait}, Gc.And(Took(acc, s, p, rest), {work == Nil{} : Ro.Table(Pa.Offer)})))

# FACT: at the end of the row the program took its input
def took.end(acc: Maybe<&2, T.Bytes()>, s: Sa.Rest, p: Sa.Place, +n: Nat, +open: Mt.Opens(), +rest: List<&2, T.Bytes()>, over: {Ro.Wait.is_over(Waits(s, n, acc), open) == True{} : Bool}, h: Took(acc, s, p, rest)) -> Ms.Rest.takes(s, acc, p, rest):
  match acc s p over h:
    case None{} Sa.Rest.new{} +p1 over _: K.ff(Ms.Rest.takes(Sa.Rest.new{}, None{}, p1, rest), over)
    case None{} Sa.Rest.asked{+k} +p1 over _: K.ff(Ms.Rest.takes(Sa.Rest.asked{k}, None{}, p1, rest), over)
    case None{} Sa.Rest.offered{_} Sa.Place{_, _, _, _, +vs, _} _ h: ({==}, h)
    case None{} Sa.Rest.waits{_} Sa.Place{_, _, _, _, +vs, _} _ h: ({==}, h)
    case Some{+j} Sa.Rest.new{} Sa.Place{_, _, _, +i, +vs, _} _ Tuple{+e, h}: (Equal.cong(T.Bytes(), Maybe<&2, T.Bytes()>, x => Some{x}, j, i, e), h)
    case Some{+j} Sa.Rest.asked{_} Sa.Place{_, _, _, _, +vs, _} _ h: (j, ({==}, h))
    case Some{+j} Sa.Rest.offered{+c} +p1 _ h: Empty.absurd(Ms.Rest.takes(Sa.Rest.offered{c}, Some{j}, p1, rest), h)
    case Some{+j} Sa.Rest.waits{+v} +p1 _ h: Empty.absurd(Ms.Rest.takes(Sa.Rest.waits{v}, Some{j}, p1, rest), h)

def none.of(g: Maybe<&2, Ro.Open>, e: {Bool.not(Maybe.is_some(&2, Ro.Open, g) && True{}) == True{} : Bool}) -> {g == None{} : Maybe<&2, Ro.Open>}:
  match g e:
    case None{} _: {==}
    case Some{+x} e: K.ff({Some{x} == None{} : Maybe<&2, Ro.Open>}, e)

def waits.none(p: Sa.Place, +v: Fl.Val, +j: T.Bytes(), +rest: List<&2, T.Bytes()>, -G: Type, h: Took(Some{j}, Sa.Rest.waits{v}, p, rest)) -> G:
  match p h:
    case Sa.Place{_, _, _, _, _, _} h: Empty.absurd(G, h)

# FACT: and the offer that it waits for has an answer
def rest.end(s: Sa.Rest, acc: Maybe<&2, T.Bytes()>, +p: Sa.Place, +b: Nat, +rs: Mt.Rows(), +open: Mt.Opens(), +ss: H.Seens(), +rest: List<&2, T.Bytes()>, +over: {Ro.Wait.is_over(Waits(s, Mt.Len(Sa.Rows.mines(rs)), acc), open) == True{} : Bool}, h: Took(acc, s, p, rest), f: Sa.Rest.fine(b, s, rs), g: H.Mines.seen(Sa.Rows.mines(rs), open, ss)) -> Ms.Rest.ended(s, rs):
  match s acc h f:
    case Sa.Rest.new{} _ _ _: Unit{}
    case Sa.Rest.asked{_} _ _ _: Unit{}
    case Sa.Rest.offered{_} _ _ _: Unit{}
    case Sa.Rest.waits{+v} Some{+j} h _: waits.none(p, v, j, rest, Ms.Rest.ended(Sa.Rest.waits{v}, rs), h)
    case Sa.Rest.waits{+v} None{} _ Tuple{a, _}: top.ended(rs, v, open, ss, none.of(Mt.Get(open, U32.from_nat(Mt.Len(Sa.Rows.mines(rs)))), over), a, g)

# A command that is right
# -----------------------

def Bl() -> Data:
  List<&2, T.Bytes()>

def Cl() -> Data:
  List<&2, Ro.Claim>

def Hr() -> Data:
  Maybe<&2, Ro.Heard>

def Heard.talk(h: Ro.Heard) -> Ro.Talk:
  match h:
    case Ro.Heard{t, _}: t

def Heard.claims(h: Ro.Heard) -> Cl():
  match h:
    case Ro.Heard{_, cs}: cs

def heard.talk(+a: Ro.Talk, +as: Cl(), +b: Ro.Talk, +bs: Cl(), h: {Some{Ro.Heard{a, as}} == Some{Ro.Heard{b, bs}} : Hr()}) -> {a == b : Ro.Talk}:
  Equal.cong(Ro.Heard, Ro.Talk, x => Heard.talk(x), Ro.Heard{a, as}, Ro.Heard{b, bs}, K.some.inj(Ro.Heard, Ro.Heard{a, as}, Ro.Heard{b, bs}, h))

def heard.claims(+a: Ro.Talk, +as: Cl(), +b: Ro.Talk, +bs: Cl(), h: {Some{Ro.Heard{a, as}} == Some{Ro.Heard{b, bs}} : Hr()}) -> {as == bs : Cl()}:
  Equal.cong(Ro.Heard, Cl(), x => Heard.claims(x), Ro.Heard{a, as}, Ro.Heard{b, bs}, K.some.inj(Ro.Heard, Ro.Heard{a, as}, Ro.Heard{b, bs}, h))

def hold.con(+run: Ro.Run, +c: Ro.Claim, +rest: Cl(), +es: Cl(), a: Ro.Claim.holds(run, c), h: Ro.Claims.hold(run, rest) & Ro.Claims.hold(run, es)) -> Ro.Claims.hold(run, Con{c, rest}) & Ro.Claims.hold(run, es):
  match h:
    case Tuple{b, d}: ((a, b), d)

def hold.split(ds: Cl(), +run: Ro.Run, +es: Cl(), h: Ro.Claims.hold(run, List.append(&2, Ro.Claim, ds, es))) -> Ro.Claims.hold(run, ds) & Ro.Claims.hold(run, es):
  match ds h:
    case Nil{} h: (Unit{}, h)
    case Con{+c, +rest} Tuple{a, h}: hold.con(run, c, rest, es, a, hold.split(rest, run, es, h))

# what is right of the command, and then of the others
def After(+run: Ro.Run, +ds: Cl(), +w: Hr(), +u: Ro.Talk) -> Type:
  Sigma<Cl(), es => {w == Some{Ro.Heard{u, es}} : Hr()} & Ro.Claims.hold(run, ds) & Ro.Claims.hold(run, es)>

def also.done(+run: Ro.Run, +ds: Cl(), +u: Ro.Talk, +t: Ro.Talk, +es: Cl(), +e: {t == u : Ro.Talk}, h: Ro.Claims.hold(run, ds) & Ro.Claims.hold(run, es)) -> After(run, ds, Some{Ro.Heard{t, es}}, u):
  match h:
    case Tuple{a, b}: (es, (Equal.cong(Ro.Talk, Hr(), x => Some{Ro.Heard{x, es}}, t, u, e), (a, b)))

def also.split(w: Hr(), +run: Ro.Run, +ds: Cl(), +u: Ro.Talk, +cl: Cl(), +e: {Ro.Heard.also(ds, w) == Some{Ro.Heard{u, cl}} : Hr()}, c: Ro.Claims.hold(run, cl)) -> After(run, ds, w, u):
  match w e:
    case None{} e: K.none.some(Ro.Heard, After(run, ds, None{}, u), Ro.Heard{u, cl}, e)
    case Some{Ro.Heard{+t, +es}} +e:
      also.done(run, ds, u, t, es, heard.talk(t, List.append(&2, Ro.Claim, ds, es), u, cl, e), hold.split(ds, run, es, (%Equal.sym(Cl(), List.append(&2, Ro.Claim, ds, es), cl, heard.claims(t, List.append(&2, Ro.Claim, ds, es), u, cl, e)) : Ro.Claims.hold(run, _); c)))

# FACT: a right row starts with a right command
def next.split(z: Hr(), +run: Ro.Run, +sy: List<&2, Ro.Say<T.Bytes()>>, +ns: B.Names, +u: Ro.Talk, +cl: Cl(), +e: {Ro.Heard.next(z, x => Ro.Says.hear(sy, True{}, ns, x)) == Some{Ro.Heard{u, cl}} : Hr()}, c: Ro.Claims.hold(run, cl)) ->
  Sigma<Ro.Talk, t => Sigma<Cl(), ds => {z == Some{Ro.Heard{t, ds}} : Hr()} & After(run, ds, Ro.Says.hear(sy, True{}, ns, t), u)>>:
  match z e:
    case None{} e: K.none.some(Ro.Heard, Sigma<Ro.Talk, t => Sigma<Cl(), ds => {None{} == Some{Ro.Heard{t, ds}} : Hr()} & After(run, ds, Ro.Says.hear(sy, True{}, ns, t), u)>>, Ro.Heard{u, cl}, e)
    case Some{Ro.Heard{+t, +ds}} +e: (t, (ds, ({==}, also.split(Ro.Says.hear(sy, True{}, ns, t), run, ds, u, cl, e, c))))

# What each command says
# ----------------------

def Talk1(+got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Mt.Opens(), +work: Ro.Table(Pa.Offer), +rest: Bl(), +asked: Bl()) -> Ro.Talk:
  Ro.Talk{got, sent, lent, wait, open, work, rest, asked}

def Is(+a: Ro.Talk, +as: Cl(), +t: Ro.Talk, +ds: Cl()) -> Data:
  Gc.And({a == t : Ro.Talk}, {as == ds : Cl()})

def is.of(+a: Ro.Talk, +as: Cl(), +t: Ro.Talk, +ds: Cl(), +h: {Some{Ro.Heard{a, as}} == Some{Ro.Heard{t, ds}} : Hr()}) -> Is(a, as, t, ds):
  (heard.talk(a, as, t, ds, h), heard.claims(a, as, t, ds, h))

def hear.begin(w: Ro.Wait, +i: T.Bytes(), +ns: B.Names, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +open: Mt.Opens(), +work: Ro.Table(Pa.Offer), +rest: Bl(), +asked: Bl(), +t: Ro.Talk, +ds: Cl(), h: {Ro.Say.hear(Ro.Say.begin{i}, True{}, ns, Ro.Talk{got, sent, lent, w, open, work, rest, asked}) == Some{Ro.Heard{t, ds}} : Hr()}) ->
  Gc.And({w == Ro.Wait.begin{} : Ro.Wait}, Is(Talk1(got, sent, lent, Ro.Wait.none{}, open, work, rest, asked), [Ro.Claim.input{i}], t, ds)):
  match w h:
    case Ro.Wait.begin{} h: ({==}, is.of(Talk1(got, sent, lent, Ro.Wait.none{}, open, work, rest, asked), [Ro.Claim.input{i}], t, ds, h))
    case Ro.Wait.none{} h: K.none.some(Ro.Heard, Gc.And({Ro.Wait.none{} == Ro.Wait.begin{} : Ro.Wait}, Is(Talk1(got, sent, lent, Ro.Wait.none{}, open, work, rest, asked), [Ro.Claim.input{i}], t, ds)), Ro.Heard{t, ds}, h)
    case Ro.Wait.response{} h: K.none.some(Ro.Heard, Gc.And({Ro.Wait.response{} == Ro.Wait.begin{} : Ro.Wait}, Is(Talk1(got, sent, lent, Ro.Wait.none{}, open, work, rest, asked), [Ro.Claim.input{i}], t, ds)), Ro.Heard{t, ds}, h)
    case Ro.Wait.any{+ts} h: K.none.some(Ro.Heard, Gc.And({Ro.Wait.any{ts} == Ro.Wait.begin{} : Ro.Wait}, Is(Talk1(got, sent, lent, Ro.Wait.none{}, open, work, rest, asked), [Ro.Claim.input{i}], t, ds)), Ro.Heard{t, ds}, h)

def Answered(+w: Ro.Wait, +i: T.Bytes(), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +open: Mt.Opens(), +work: Ro.Table(Pa.Offer), +rest: Bl(), +asked: Bl(), +t: Ro.Talk, +ds: Cl()) -> Data:
  Gc.And({w == Ro.Wait.response{} : Ro.Wait}, Hp.Ex(T.Bytes(), a => Hp.Ex(Bl(), more => Gc.And({rest == Con{a, more} : Bl()}, Is(Talk1(got, sent, lent, Ro.Wait.none{}, open, work, more, asked), [Ro.Claim.same{i, a}], t, ds)))))

def hear.response(w: Ro.Wait, rest: Bl(), +i: T.Bytes(), +ns: B.Names, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +open: Mt.Opens(), +work: Ro.Table(Pa.Offer), +asked: Bl(), +t: Ro.Talk, +ds: Cl(), h: {Ro.Say.hear(Ro.Say.response{i}, True{}, ns, Ro.Talk{got, sent, lent, w, open, work, rest, asked}) == Some{Ro.Heard{t, ds}} : Hr()}) ->
  Answered(w, i, got, sent, lent, open, work, rest, asked, t, ds):
  match w rest h:
    case Ro.Wait.response{} Con{+a, +more} h: ({==}, (a, (more, ({==}, is.of(Talk1(got, sent, lent, Ro.Wait.none{}, open, work, more, asked), [Ro.Claim.same{i, a}], t, ds, h)))))
    case Ro.Wait.response{} Nil{} h: K.none.some(Ro.Heard, Answered(Ro.Wait.response{}, i, got, sent, lent, open, work, Nil{}, asked, t, ds), Ro.Heard{t, ds}, h)
    case Ro.Wait.begin{} +r h: K.none.some(Ro.Heard, Answered(Ro.Wait.begin{}, i, got, sent, lent, open, work, r, asked, t, ds), Ro.Heard{t, ds}, h)
    case Ro.Wait.none{} +r h: K.none.some(Ro.Heard, Answered(Ro.Wait.none{}, i, got, sent, lent, open, work, r, asked, t, ds), Ro.Heard{t, ds}, h)
    case Ro.Wait.any{+ts} +r h: K.none.some(Ro.Heard, Answered(Ro.Wait.any{ts}, i, got, sent, lent, open, work, r, asked, t, ds), Ro.Heard{t, ds}, h)

def Ended(+g: Maybe<&2, Ro.Open>, +a: Ro.Talk, +t: Ro.Talk, +ds: Cl()) -> Data:
  Hp.Ex(Ro.Open, o => Gc.And({g == Some{o} : Maybe<&2, Ro.Open>}, Is(a, Nil{}, t, ds)))

def local.of(g: Maybe<&2, Ro.Open>, +a: Ro.Talk, +t: Ro.Talk, +ds: Cl(), h: {Maybe.map(&2, Ro.Open, Ro.Heard, _ => Ro.Heard{a, Nil{}}, g) == Some{Ro.Heard{t, ds}} : Hr()}) -> Ended(g, a, t, ds):
  match g h:
    case None{} h: K.none.some(Ro.Heard, Ended(None{}, a, t, ds), Ro.Heard{t, ds}, h)
    case Some{+o} +h: (o, ({==}, is.of(a, Nil{}, t, ds, h)))

def hear.local(+k: U32, +ns: B.Names, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +w: Ro.Wait, +open: Mt.Opens(), +work: Ro.Table(Pa.Offer), +rest: Bl(), +asked: Bl(), +t: Ro.Talk, +ds: Cl(), h: {Ro.Say.hear(Ro.Say.local{k}, True{}, ns, Ro.Talk{got, sent, lent, w, open, work, rest, asked}) == Some{Ro.Heard{t, ds}} : Hr()}) ->
  Ended(Mt.Get(open, k), Talk1(got, sent, lent, w, Mt.Del(open, k), work, rest, asked), t, ds):
  local.of(Mt.Get(open, k), Talk1(got, sent, lent, w, Mt.Del(open, k), work, rest, asked), t, ds, h)

def Valued(+g: Maybe<&2, Ro.Open>, +x: Maybe<&2, B.Item>, +a: Ro.Talk, +t: Ro.Talk, +ds: Cl()) -> Data:
  Hp.Ex(Ro.Open, o => Hp.Ex(Fl.Val, y => Gc.And({g == Some{o} : Maybe<&2, Ro.Open>}, Gc.And({x == Some{B.Item.val{y}} : Maybe<&2, B.Item>}, Is(a, [Ro.Claim.gives{Ro.Open.offer(o), y}], t, ds)))))

def value.is(g: Maybe<&2, Ro.Open>, x: Maybe<&2, B.Item>, +a: Ro.Talk, +t: Ro.Talk, +ds: Cl(),
  h: {Maybe.bind(&2, Ro.Open, Ro.Heard, g, o => Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{a, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, Ro.Item.value(x))) == Some{Ro.Heard{t, ds}} : Hr()}) -> Valued(g, x, a, t, ds):
  match g x h:
    case None{} +x h: K.none.some(Ro.Heard, Valued(None{}, x, a, t, ds), Ro.Heard{t, ds}, h)
    case Some{+o} Some{B.Item.val{+y}} +h: (o, (y, ({==}, ({==}, is.of(a, [Ro.Claim.gives{Ro.Open.offer(o), y}], t, ds, h)))))
    case Some{+o} Some{B.Item.hole{}} h: K.none.some(Ro.Heard, Valued(Some{o}, Some{B.Item.hole{}}, a, t, ds), Ro.Heard{t, ds}, h)
    case Some{+o} Some{B.Item.call{+y}} h: K.none.some(Ro.Heard, Valued(Some{o}, Some{B.Item.call{y}}, a, t, ds), Ro.Heard{t, ds}, h)
    case Some{+o} None{} h: K.none.some(Ro.Heard, Valued(Some{o}, None{}, a, t, ds), Ro.Heard{t, ds}, h)

def Brought(+r: Maybe<&2, Ro.Blocks()>, +k: U32, +root: U32, +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +w: Ro.Wait, +open: Mt.Opens(), +work: Ro.Table(Pa.Offer), +rest: Bl(), +asked: Bl(), +t: Ro.Talk, +ds: Cl()) -> Data:
  Hp.Ex(Ro.Blocks(), got => Gc.And({r == Some{got} : Maybe<&2, Ro.Blocks()>}, Valued(Mt.Get(open, k), Ro.Table.get(~B.Item, got, root), Talk1(got, sent, lent, w, Mt.Del(open, k), work, rest, asked), t, ds)))

def value.of(r: Maybe<&2, Ro.Blocks()>, +k: U32, +root: U32, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +w: Ro.Wait, +open: Mt.Opens(), +work: Ro.Table(Pa.Offer), +rest: Bl(), +asked: Bl(), +t: Ro.Talk, +ds: Cl(),
  h: {Ro.Talk.value(Ro.Talk{got, sent, lent, w, open, work, rest, asked}, k, Maybe.map(&2, Ro.Blocks(), Ro.Landed, now => Ro.Landed.of(now, root), r)) == Some{Ro.Heard{t, ds}} : Hr()}) -> Brought(r, k, root, sent, lent, w, open, work, rest, asked, t, ds):
  match r h:
    case None{} h: K.none.some(Ro.Heard, Brought(None{}, k, root, sent, lent, w, open, work, rest, asked, t, ds), Ro.Heard{t, ds}, h)
    case Some{+got2} h: (got2, ({==}, value.is(Mt.Get(open, k), Ro.Table.get(~B.Item, got2, root), Talk1(got2, sent, lent, w, Mt.Del(open, k), work, rest, asked), t, ds, h)))

def hear.value(+k: U32, +root: U32, +sl: List<&2, Ro.Slice<T.Bytes()>>, +ns: B.Names, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +w: Ro.Wait, +open: Mt.Opens(), +work: Ro.Table(Pa.Offer), +rest: Bl(), +asked: Bl(), +t: Ro.Talk, +ds: Cl(), h: {Ro.Say.hear(Ro.Say.value{k, Ro.Handle{root, sl}}, True{}, ns, Ro.Talk{got, sent, lent, w, open, work, rest, asked}) == Some{Ro.Heard{t, ds}} : Hr()}) ->
  Brought(Ro.Slices.read(sl, ns, Some{got}), k, root, sent, lent, w, open, work, rest, asked, t, ds):
  value.of(Ro.Slices.read(sl, ns, Some{got}), k, root, got, sent, lent, w, open, work, rest, asked, t, ds, h)

# FACT: the row ends with a talk that can go on
def ready.of(b: Bool, +a: Ro.Talk, +u: Ro.Talk, +cl: Cl(), +e: {Bool.pick(Hr(), b, Some{Ro.Heard{a, Nil{}}}, None{}) == Some{Ro.Heard{u, cl}} : Hr()}) -> Gc.And({b == True{} : Bool}, {a == u : Ro.Talk}):
  match b e:
    case True{} +e: ({==}, heard.talk(a, Nil{}, u, cl, e))
    case False{} e: K.none.some(Ro.Heard, Gc.And({False{} == True{} : Bool}, {a == u : Ro.Talk}), Ro.Heard{u, cl}, e)
