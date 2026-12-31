# Drive: the frames that a block pushes have the values that their blocks take
# ============================================================================
#
# An act that ends a block names each frame by its template and by the values that it captures (Dr.Push). The template
# has one value more: the one that the frame waits for. This holds for each state, also for one that no run comes to: so there is one lemma
# for each function that gives an act. The laws of Drive speak only of states that stand for a state of the naive code.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Dr
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../../Shared/tree.bend as Tr
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc

# Templates
# ---------

# h is a frame that captures the values as
def Fine(h: Dr.Tpl, as: List<&2, Fl.Atom>) -> Data:
  match h:
    case Dr.Tpl{Fl.Way.frame{}, _, t, _}:
      {Dr.Tab.vals(t) == 1n+List.length(&2, Fl.Atom, as) : Nat}
    case _:
      {False{} == True{} : Bool}

def Made.fine(m: Dr.Made) -> Data:
  match m:
    case Dr.Made.ok{h, as}:
      Fine(h, as)
    case _:
      Unit

def Pushes.all(ps: List<&2, Dr.Push>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Dr.Push{h, as}, rest}:
      Sigma<&2, &2, Fine(h, as), _ => Pushes.all(rest)>

def Pushes.fine(r: Dr.Pushes) -> Data:
  match r:
    case Dr.Pushes.ok{ps}:
      Pushes.all(ps)
    case _:
      Unit

def End.fine(e: Dr.End) -> Data:
  match e:
    case Dr.End.box{h, as}:
      Fine(h, as)
    case _:
      Unit

# the frames of the act a are so
def Good(a: Dr.Act) -> Data:
  match a:
    case Dr.Act.end{ps, e}:
      Sigma<&2, &2, Pushes.all(ps), _ => End.fine(e)>
    case _:
      Unit

def Good.may(a: Maybe<&2, Dr.Act>) -> Data:
  match a:
    case Some{b}:
      Good(b)
    case None{}:
      Unit

def Acted.fine(r: Dr.Acted) -> Data:
  match r:
    case Dr.Acted{a, _}:
      Good(a)

# What a template captures
# ------------------------

# b, which began with a hole, has one value more than it captures, when nothing is missing
def Holds(b: Dr.Abs) -> Data:
  match b:
    case Dr.Abs{_, as, t, None{}, True{}}:
      {Dr.Tab.vals(t) == 1n+List.length(&2, Fl.Atom, as) : Nat}
    case _:
      Unit

def Visit.fine(v: Dr.Visit) -> Data:
  match v:
    case Dr.Visit.done{_, b}:
      Holds(b)
    case _:
      Unit

def Syms.fine(r: Dr.AbsSyms) -> Data:
  match r:
    case Dr.AbsSyms{_, b}:
      Holds(b)

def Frs.fine(r: Dr.AbsFrs) -> Data:
  match r:
    case Dr.AbsFrs{_, b}:
      Holds(b)

def ok.Abs.add(b: Dr.Abs, +i: Nat, +e: Dr.Ent, h: Holds(b)) -> Visit.fine(Dr.Abs.add(b, i, e)):
  match b:
    case Dr.Abs{+sn, +as, Dr.Tab{+es, +m, +n}, None{}, True{}}:
      h
    case Dr.Abs{+sn, +as, Dr.Tab{+es, +m, +n}, Some{+j}, True{}}:
      Unit{}
    case Dr.Abs{+sn, +as, Dr.Tab{+es, +m, +n}, None{}, False{}}:
      Unit{}
    case Dr.Abs{+sn, +as, Dr.Tab{+es, +m, +n}, Some{+j}, False{}}:
      Unit{}

def ok.Abs.capture(b: Dr.Abs, +i: Nat, +a: Fl.Atom, +so: Dr.Sort, h: Holds(b)) -> Visit.fine(Dr.Abs.capture(b, i, a, so)):
  match b:
    case Dr.Abs{+sn, +as, Dr.Tab{+es, +m, +n}, None{}, True{}}:
      Equal.cong(Nat, Nat, x => 1n+x, n, 1n+List.length(&2, Fl.Atom, as), h)
    case Dr.Abs{+sn, +as, Dr.Tab{+es, +m, +n}, Some{+j}, True{}}:
      Unit{}
    case Dr.Abs{+sn, +as, Dr.Tab{+es, +m, +n}, None{}, False{}}:
      Unit{}
    case Dr.Abs{+sn, +as, Dr.Tab{+es, +m, +n}, Some{+j}, False{}}:
      Unit{}

def ok.Abs.miss(b: Dr.Abs, +i: Nat, +so: Dr.Sort, -h: Holds(b)) -> Visit.fine(Dr.Abs.miss(b, i, so)):
  match b:
    case Dr.Abs{+sn, +as, +t, None{}, True{}}:
      Unit{}
    case Dr.Abs{+sn, +as, +t, Some{+j}, True{}}:
      Unit{}
    case Dr.Abs{+sn, +as, +t, None{}, False{}}:
      Unit{}
    case Dr.Abs{+sn, +as, +t, Some{+j}, False{}}:
      Unit{}

def ok.Abs.fail(b: Dr.Abs, -h: Holds(b)) -> Visit.fine(Dr.Abs.fail(b)):
  match b:
    case Dr.Abs{+sn, +as, +t, None{}, +ok}:
      Unit{}
    case Dr.Abs{+sn, +as, +t, Some{+j}, +ok}:
      Unit{}

def ok.Abs.data(+bd: Bool, +b: Dr.Abs, +i: Nat, +nd: Dr.Node, +so: Dr.Sort, +h_b: Holds(b)) -> Visit.fine(Dr.Abs.data(bd, b, i, nd, so)):
  match bd:
    case True{}:
      ok.Abs.miss(b, i, so, h_b)
    case False{}:
      Unit{}

def ok.Abs.ent(+e: Dr.Ent, +bd: Bool, +b: Dr.Abs, +i: Nat, +h_b: Holds(b)) -> Visit.fine(Dr.Abs.ent(e, bd, b, i)):
  match e:
    case Dr.Ent{None{}, Dr.Node.any{}, +z1140, +z1141}:
      ok.Abs.fail(b, h_b)
    case Dr.Ent{None{}, Dr.Node.tup{+z1142, +z1143, +z1144}, +z1140, +z1141}:
      ok.Abs.data(bd, b, i, Dr.Node.tup{z1142, z1143, z1144}, z1140, h_b)
    case Dr.Ent{None{}, Dr.Node.row{+z1145}, +z1140, +z1141}:
      ok.Abs.data(bd, b, i, Dr.Node.row{z1145}, z1140, h_b)
    case Dr.Ent{None{}, Dr.Node.ctor{+z1146, +z1147}, +z1140, +z1141}:
      ok.Abs.data(bd, b, i, Dr.Node.ctor{z1146, z1147}, z1140, h_b)
    case Dr.Ent{None{}, Dr.Node.norm{+z1148}, +z1140, +z1141}:
      ok.Abs.fail(b, h_b)
    case Dr.Ent{None{}, Dr.Node.view{+z1149, +z1150}, +z1140, +z1141}:
      ok.Abs.fail(b, h_b)
    case Dr.Ent{None{}, Dr.Node.two{+z1151, +z1152, +z1153}, +z1140, +z1141}:
      ok.Abs.fail(b, h_b)
    case Dr.Ent{None{}, Dr.Node.fun{+z1154, +z1155, +z1156}, +z1140, +z1141}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.pap{+z1157, +z1158, +z1159}, +z1140, +z1141}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.exp{+z1160, +z1161}, +z1140, +z1141}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.part{+z1162, +z1163, +z1164}, +z1140, +z1141}:
      ok.Abs.miss(b, i, z1140, h_b)
    case Dr.Ent{None{}, Dr.Node.rest{+z1165, +z1166}, +z1140, +z1141}:
      ok.Abs.fail(b, h_b)
    case Dr.Ent{None{}, Dr.Node.tail{+z1167, +z1168, +z1169}, +z1140, +z1141}:
      ok.Abs.miss(b, i, z1140, h_b)
    case Dr.Ent{None{}, Dr.Node.open{+z1170}, +z1140, +z1141}:
      ok.Abs.fail(b, h_b)
    case Dr.Ent{None{}, Dr.Node.prim{+z1171, +z1172, +z1173}, +z1140, +z1141}:
      ok.Abs.miss(b, i, z1140, h_b)
    case Dr.Ent{None{}, Dr.Node.pick{+z1174, +z1175, +z1176, +z1177, +z1178}, +z1140, +z1141}:
      ok.Abs.miss(b, i, z1140, h_b)
    case Dr.Ent{Some{Fl.Atom.loc{+z1180}}, +z1139, +z1140, +z1141}:
      ok.Abs.capture(b, i, Fl.Atom.loc{z1180}, z1140, h_b)
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.any{}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.tup{+z1182, +z1183, +z1184}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.row{+z1185}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.ctor{+z1186, +z1187}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.norm{+z1188}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.view{+z1189, +z1190}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.two{+z1191, +z1192, +z1193}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.fun{+z1194, +z1195, +z1196}, +z1140, +z1141}:
      Unit{}
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.pap{+z1197, +z1198, +z1199}, +z1140, +z1141}:
      Unit{}
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.exp{+z1200, +z1201}, +z1140, +z1141}:
      Unit{}
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.part{+z1202, +z1203, +z1204}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.rest{+z1205, +z1206}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.tail{+z1207, +z1208, +z1209}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.open{+z1210}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.prim{+z1211, +z1212, +z1213}, +z1140, +z1141}:
      h_b
    case Dr.Ent{Some{Fl.Atom.imm{+z1181}}, Dr.Node.pick{+z1214, +z1215, +z1216, +z1217, +z1218}, +z1140, +z1141}:
      h_b

def ok.Abs.new(+ok: Bool, +t: Dr.Tab, +bd: Bool, +b: Dr.Abs, +i: Nat, +h_b: Holds(b)) -> Visit.fine(Dr.Abs.new(ok, t, bd, b, i)):
  match ok:
    case True{}:
      ok.Abs.ent(Dr.Tab.at(t, i), bd, b, i, h_b)
    case False{}:
      ok.Abs.fail(b, h_b)

def ok.Abs.nam.at(+abs_limit: Nat, +hit: Maybe<&2, Dr.Sym>, +t: Dr.Tab, +bd: Bool, +b: Dr.Abs, +i: Nat, +h_b: Holds(b)) -> Visit.fine(Dr.Abs.nam.at(abs_limit, hit, t, bd, b, i)):
  match hit:
    case None{}:
      ok.Abs.new(Dr.Abs.has_room.at(abs_limit, b), t, bd, b, i, h_b)
    case Some{+z1221}:
      h_b

def ok.Abs.visit.at(+abs_limit: Nat, +s: Dr.Sym, +t: Dr.Tab, +bd: Bool, +b: Dr.Abs, +h_b: Holds(b)) -> Visit.fine(Dr.Abs.visit.at(abs_limit, s, t, bd, b)):
  match s:
    case Dr.Sym.nam{+z1223}:
      ok.Abs.nam.at(abs_limit, Dr.Abs.seen(b, z1223), t, bd, b, z1223, h_b)
    case Dr.Sym.imm{+z1224}:
      h_b
    case Dr.Sym.con{+z1225, +z1226}:
      Unit{}

def ok.AbsSyms.con(+s: Dr.Sym, r: Dr.AbsSyms, h: Syms.fine(r)) -> Syms.fine(Dr.AbsSyms.con(s, r)):
  match r:
    case Dr.AbsSyms{+ss, +b}:
      h

# next keeps it
def Keeps(-next: Dr.Abs -> Dr.AbsSyms) -> Type:
  @+b: Dr.Abs -> @+h: Holds(b) -> Syms.fine(next(b))

def ok.Visit.end(v: Dr.Visit, next: Dr.Abs -> Dr.AbsSyms, h: Visit.fine(v), k: Keeps(next)) -> Syms.fine(Dr.Visit.end(v, next)):
  match v:
    case Dr.Visit.done{+s, +b}:
      ok.AbsSyms.con(s, next(b), k(b, h))
    case Dr.Visit.con{+x, +y}:
      k(Dr.Abs{Nil{}, Nil{}, Dr.Tab{Tr.Tree.none{}, 0n, 0n}, None{}, False{}}, Unit{})
    case Dr.Visit.node{+i, +nd, +so}:
      k(Dr.Abs{Nil{}, Nil{}, Dr.Tab{Tr.Tree.none{}, 0n, 0n}, None{}, False{}}, Unit{})

def ok.Visit.con.end(r: Dr.AbsSyms, next: Dr.Abs -> Dr.AbsSyms, h: Syms.fine(r), k: Keeps(next)) -> Syms.fine(Dr.Visit.con.end(r, next)):
  match r:
    case Dr.AbsSyms{Nil{}, +b}:
      k(b, h)
    case Dr.AbsSyms{Con{+x, Nil{}}, +b}:
      k(b, h)
    case Dr.AbsSyms{Con{+x, Con{+y, Nil{}}}, +b}:
      ok.AbsSyms.con(Dr.Sym.con{x, y}, next(b), k(b, h))
    case Dr.AbsSyms{Con{+x, Con{+y, Con{+z, +zs}}}, +b}:
      k(b, h)

def ok.Visit.node.end(r: Dr.AbsSyms, +i: Nat, +nd: Dr.Node, +so: Dr.Sort, next: Dr.Abs -> Dr.AbsSyms, h: Syms.fine(r), k: Keeps(next)) -> Syms.fine(Dr.Visit.node.end(r, i, nd, so, next)):
  match r:
    case Dr.AbsSyms{+ss, +b}:
      +e = {Dr.Ent{None{}, Dr.Node.with(nd, ss), Dr.Node.sort(Dr.Node.with(nd, ss), so, Dr.Abs.tab(b)), None{}} : Dr.Ent}
      ok.Visit.end(Dr.Abs.add(b, i, e), next, ok.Abs.add(b, i, e, h), k)

def ok.Visit.then(v: Dr.Visit, +b: Dr.Abs, kids: List<&2, Dr.Sym> -> Dr.Abs -> Dr.AbsSyms, next: Dr.Abs -> Dr.AbsSyms, hv: Visit.fine(v), kk: @+ks: List<&2, Dr.Sym> -> Syms.fine(kids(ks, b)), k: Keeps(next)) -> Syms.fine(Dr.Visit.then(v, b, kids, next)):
  match v:
    case Dr.Visit.done{+s, +b2}:
      ok.AbsSyms.con(s, next(b2), k(b2, hv))
    case Dr.Visit.con{+x, +y}:
      ok.Visit.con.end(kids([x, y], b), next, kk([x, y]), k)
    case Dr.Visit.node{+i, +nd, +so}:
      ok.Visit.node.end(kids(Dr.Node.kids(nd), b), i, nd, so, next, kk(Dr.Node.kids(nd)), k)

def ok.Abs.syms.at(+abs_limit: Nat, n: Nat, +t: Dr.Tab, +bd: Bool, ss: List<&2, Dr.Sym>, +b: Dr.Abs, +h: Holds(b)) -> Syms.fine(Dr.Abs.syms.at(abs_limit, n, t, bd, ss, b)):
  match n ss:
    case 0n Nil{}:
      h
    case 1n+(+p) Nil{}:
      h
    case 1n+(+p) Con{+s, +rest}:
      ok.Visit.then(Dr.Abs.visit.at(abs_limit, s, t, bd, b), b, ks => b2 => Dr.Abs.syms.at(abs_limit, p, t, bd, ks, b2), b2 => Dr.Abs.syms.at(abs_limit, p, t, bd, rest, b2),
        ok.Abs.visit.at(abs_limit, s, t, bd, b, h), +ks => ok.Abs.syms.at(abs_limit, p, t, bd, ks, b, h), +b2 => +h2 => ok.Abs.syms.at(abs_limit, p, t, bd, rest, b2, h2))
    case 0n Con{+s, +rest}:
      ok.Visit.end(Dr.Abs.fail(b), b2 => Dr.AbsSyms{Nil{}, b2}, ok.Abs.fail(b, h), +b2 => +h2 => h2)

def ok.AbsFrs.con(+f: Dr.Fr, r: Dr.AbsFrs, h: Frs.fine(r)) -> Frs.fine(Dr.AbsFrs.con(f, r)):
  match r:
    case Dr.AbsFrs{+fs, +b}:
      h

def ok.AbsFrs.then(r: Dr.AbsSyms, +f: Cd.Code, +mk: Dr.Mark, next: Dr.Abs -> Dr.AbsFrs, h: Syms.fine(r), k: @+b: Dr.Abs -> @+h: Holds(b) -> Frs.fine(next(b))) -> Frs.fine(Dr.AbsFrs.then(r, f, mk, next)):
  match r:
    case Dr.AbsSyms{+vs, +b}:
      ok.AbsFrs.con(Dr.Fr{f, vs, mk}, next(b), k(b, h))

def ok.Abs.frs.at(+abs_fuel: Nat, +abs_limit: Nat, +t: Dr.Tab, fs: List<&2, Dr.Fr>, +mk: Dr.Mark, +b: Dr.Abs, h: Holds(b)) -> Frs.fine(Dr.Abs.frs.at(abs_fuel, abs_limit, t, fs, mk, b)):
  match fs:
    case Nil{}:
      h
    case Con{Dr.Fr{+f, +vs, +m0}, +rest}:
      ok.AbsFrs.then(Dr.Abs.syms.at(abs_limit, abs_fuel, t, False{}, vs, b), f, mk, b2 => Dr.Abs.frs.at(abs_fuel, abs_limit, t, rest, Dr.Mark.some{}, b2),
        ok.Abs.syms.at(abs_limit, abs_fuel, t, False{}, vs, b, h), +b2 => +h2 => ok.Abs.frs.at(abs_fuel, abs_limit, t, rest, Dr.Mark.some{}, b2, h2))

# Frames
# ------

def rev.go(as: List<&2, Fl.Atom>, +r: List<&2, Fl.Atom>) -> {List.length(&2, Fl.Atom, List.reverse.go(&2, Fl.Atom, as, r)) == Nat.add(List.length(&2, Fl.Atom, as), List.length(&2, Fl.Atom, r)) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(Nat, List.length(&2, Fl.Atom, List.reverse.go(&2, Fl.Atom, rest, Con{a, r})), Nat.add(List.length(&2, Fl.Atom, rest), 1n+List.length(&2, Fl.Atom, r)), 1n+Nat.add(List.length(&2, Fl.Atom, rest), List.length(&2, Fl.Atom, r)),
        rev.go(rest, Con{a, r}), K.add.succ(List.length(&2, Fl.Atom, rest), List.length(&2, Fl.Atom, r)))

def rev.length(+as: List<&2, Fl.Atom>) -> {List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as)) == List.length(&2, Fl.Atom, as) : Nat}:
  Equal.trans(Nat, List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as)), Nat.add(List.length(&2, Fl.Atom, as), 0n), List.length(&2, Fl.Atom, as), rev.go(as, Nil{}), K.add.zero(List.length(&2, Fl.Atom, as)))

def ok.Abs.made(b: Dr.Abs, +d: Dr.Body, +sl: Bool, h: Holds(b)) -> Made.fine(Dr.Abs.made(b, Fl.Way.frame{}, d, sl)):
  match b:
    case Dr.Abs{+sn, +as, +t, None{}, True{}}:
      %Equal.sym(Nat, List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as)), List.length(&2, Fl.Atom, as), rev.length(as)) : {Dr.Tab.vals(t) == 1n+_ : Nat}
      h
    case Dr.Abs{+sn, +as, +t, Some{+i}, True{}}:
      Unit{}
    case Dr.Abs{+sn, +as, +t, None{}, False{}}:
      Unit{}
    case Dr.Abs{+sn, +as, +t, Some{+i}, False{}}:
      Unit{}

def ok.Frs.made(r: Dr.AbsFrs, +sl: Bool, h: Frs.fine(r)) -> Made.fine(Dr.Frs.made(r, Fl.Way.frame{}, sl)):
  match r:
    case Dr.AbsFrs{+fs, +b}:
      ok.Abs.made(b, Dr.Body.frs{fs}, sl, h)

def ok.Frs.tpl.at(+abs_fuel: Nat, +abs_limit: Nat, +t: Dr.Tab, +fs: List<&2, Dr.Fr>, +sl: Bool) -> Made.fine(Dr.Frs.tpl.at(abs_fuel, abs_limit, t, Fl.Way.frame{}, fs, sl)):
  ok.Frs.made(Dr.Abs.frs.at(abs_fuel, abs_limit, t, fs, Dr.Mark.one{}, Dr.Abs.hole()), sl, ok.Abs.frs.at(abs_fuel, abs_limit, t, fs, Dr.Mark.one{}, Dr.Abs.hole(), {==}))

def ok.Go.made(r: Dr.AbsFrs, +c: Cd.Code, +e: List<&2, Dr.Sym>, +n: Nat, +sl: Bool, h: Frs.fine(r)) -> Made.fine(Dr.Go.made(r, Fl.Way.frame{}, c, e, n, sl)):
  match r:
    case Dr.AbsFrs{+fs, +b}:
      ok.Abs.made(b, Dr.Body.go{c, e, fs, n}, sl, h)

def ok.Go.made.env.at(+abs_fuel: Nat, +abs_limit: Nat, r: Dr.AbsSyms, +t: Dr.Tab, +c: Cd.Code, +fs: List<&2, Dr.Fr>, +sl: Bool, h: Syms.fine(r)) -> Made.fine(Dr.Go.made.env.at(abs_fuel, abs_limit, r, t, Fl.Way.frame{}, c, fs, sl)):
  match r:
    case Dr.AbsSyms{+e, +b}:
      ok.Go.made(Dr.Abs.frs.at(abs_fuel, abs_limit, t, fs, Dr.Mark.some{}, b), c, e, Dr.Abs.count(b), sl, ok.Abs.frs.at(abs_fuel, abs_limit, t, fs, Dr.Mark.some{}, b, h))

def ok.St.tpl.at(+abs_fuel: Nat, +abs_limit: Nat, s: Dr.St) -> Made.fine(Dr.St.tpl.at(abs_fuel, abs_limit, s, Fl.Way.frame{}, Dr.Abs.hole())):
  match s:
    case Dr.St{Dr.Run.code{+c, +e}, +fs, +t, +o}:
      ok.Go.made.env.at(abs_fuel, abs_limit, Dr.Abs.syms.at(abs_limit, abs_fuel, t, False{}, e, Dr.Abs.hole()), t, c, fs, Dr.Mode.is_slow(o), ok.Abs.syms.at(abs_limit, abs_fuel, t, False{}, e, Dr.Abs.hole(), {==}))
    case Dr.St{Dr.Run.val{+x}, +fs, +t, +o}:
      Unit{}
    case Dr.St{Dr.Run.app{+d, +f, +x}, +fs, +t, +o}:
      Unit{}
    case Dr.St{Dr.Run.args{+k, +p}, +fs, +t, +o}:
      Unit{}

# Pushes
# ------

def ok.Pushes.con(+h: Dr.Tpl, +as: List<&2, Fl.Atom>, r: Dr.Pushes, a: Fine(h, as), b: Pushes.fine(r)) -> Pushes.fine(Dr.Pushes.con(Dr.Push{h, as}, r)):
  match r:
    case Dr.Pushes.ok{+ps}:
      (a, b)
    case Dr.Pushes.miss{+i}:
      Unit{}
    case Dr.Pushes.no{}:
      Unit{}

def ok.Made.push(m: Dr.Made, next: Unit -> Dr.Pushes, h: Made.fine(m), k: Pushes.fine(next(Unit{}))) -> Pushes.fine(Dr.Made.push(m, next)):
  match m:
    case Dr.Made.ok{+t, +as}:
      ok.Pushes.con(t, as, next(Unit{}), h, k)
    case Dr.Made.miss{+i, +t}:
      Unit{}
    case Dr.Made.no{}:
      Unit{}

def ok.Frs.pushes.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, n: Nat, +t: Dr.Tab, +sl: Bool, fs: List<&2, Dr.Fr>) -> Pushes.fine(Dr.Frs.pushes.at(abs_fuel, abs_limit, frs_room, n, t, sl, fs)):
  match n fs:
    case 0n Nil{}:
      Unit{}
    case 1n+(+p) Nil{}:
      Unit{}
    case 1n+(+p) Con{+f, +rest}:
      +k = Dr.Frs.count(Con{f, rest}, True{}, frs_room)
      ok.Made.push(Dr.Frs.tpl.at(abs_fuel, abs_limit, t, Fl.Way.frame{}, List.take(&2, Dr.Fr, Con{f, rest}, k), sl), u => Dr.Frs.pushes.at(abs_fuel, abs_limit, frs_room, p, t, sl, List.drop(&2, Dr.Fr, Con{f, rest}, k)),
        ok.Frs.tpl.at(abs_fuel, abs_limit, t, List.take(&2, Dr.Fr, Con{f, rest}, k), sl), ok.Frs.pushes.at(abs_fuel, abs_limit, frs_room, p, t, sl, List.drop(&2, Dr.Fr, Con{f, rest}, k)))
    case 0n Con{+f, +rest}:
      Unit{}

def ok.St.end(r: Dr.Pushes, go: Bool, +s: Dr.St, +e: Dr.End, a: Pushes.fine(r), b: End.fine(e)) -> Good(Dr.St.end(r, go, s, e)):
  match r go:
    case Dr.Pushes.ok{+ps} True{}:
      (a, b)
    case Dr.Pushes.ok{+ps} False{}:
      Unit{}
    case Dr.Pushes.miss{+i} True{}:
      Unit{}
    case Dr.Pushes.miss{+i} False{}:
      Unit{}
    case Dr.Pushes.no{} True{}:
      Unit{}
    case Dr.Pushes.no{} False{}:
      Unit{}

def ok.St.push(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +s: Dr.St, +go: Bool, +fs: List<&2, Dr.Fr>, +e: Dr.End, h: End.fine(e)) -> Good(Dr.St.push(abs_fuel, abs_limit, frs_room, s, go, fs, e)):
  ok.St.end(Dr.Frs.pushes.at(abs_fuel, abs_limit, frs_room, abs_fuel, Dr.St.tab(s), Dr.St.is_slow(s), fs), go, s, e, ok.Frs.pushes.at(abs_fuel, abs_limit, frs_room, abs_fuel, Dr.St.tab(s), Dr.St.is_slow(s), fs), h)

# Acts
# ----

def ok.Act.stuck() -> Good(Dr.Act.stuck()):
  (Unit{}, Unit{})

def ok.Act.if(ok: Bool, -act: Unit -> Dr.Act, h: Good(act(Unit{}))) -> Good.may(Dr.Act.if(ok, act)):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def ok.Act.or(a: Maybe<&2, Dr.Act>, -other: Unit -> Dr.Act, h: Good.may(a), k: Good(other(Unit{}))) -> Good(Dr.Act.or(a, other)):
  match a:
    case Some{+b}:
      h
    case None{}:
      k

def ok.Leave.step(a: Dr.Act, h: Good(a)) -> Good(Dr.Leave.step(a)):
  match a:
    case Dr.Act.step{+v0}:
      Unit{}
    case Dr.Act.bind{+v0, +v1}:
      h
    case Dr.Act.hold{+v0, +v1, +v2, +v3, +v4}:
      h
    case Dr.Act.fork{+v0, +v1, +v2}:
      h
    case Dr.Act.guard{+v0, +v1, +v2}:
      h
    case Dr.Act.shape{+v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7}:
      h
    case Dr.Act.ask{+v0, +v1, +v2, +v3}:
      h
    case Dr.Act.memo{+v0}:
      h
    case Dr.Act.end{+v0, +v1}:
      h
    case Dr.Act.fields{+v0}:
      h
    case Dr.Act.fail{}:
      h

def ok.Leave.or(a: Maybe<&2, Dr.Act>, -other: Unit -> Dr.Act, h: Good.may(a), k: Good(other(Unit{}))) -> Good(Dr.Leave.or(a, other)):
  match a:
    case Some{+b}:
      ok.Leave.step(b, h)
    case None{}:
      k

def ok.St.box.made.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, m: Dr.Made, +s: Dr.St, +n: Nat, h: Made.fine(m)) -> Good.may(Dr.St.box.made.at(abs_fuel, abs_limit, frs_room, m, s, n)):
  match m:
    case Dr.Made.ok{+t, +as}:
      ok.Act.if(Dr.St.keeps(abs_fuel, abs_limit, s, t, as), u => Dr.St.push(abs_fuel, abs_limit, frs_room, s, Dr.St.goes(s), List.drop(&2, Dr.Fr, Dr.St.frames(s), n), Dr.End.box{t, as}),
        ok.St.push(abs_fuel, abs_limit, frs_room, s, Dr.St.goes(s), List.drop(&2, Dr.Fr, Dr.St.frames(s), n), Dr.End.box{t, as}, h))
    case Dr.Made.miss{+i, +t}:
      Unit{}
    case Dr.Made.no{}:
      Unit{}

def ok.St.box.of.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +n: Nat, +s: Dr.St) -> Good.may(Dr.St.box.of.at(abs_fuel, abs_limit, frs_room, n, s)):
  ok.St.box.made.at(abs_fuel, abs_limit, frs_room, Dr.St.tpl.at(abs_fuel, abs_limit, Dr.St.with(s, List.take(&2, Dr.Fr, Dr.St.frames(s), n)), Fl.Way.frame{}, Dr.Abs.hole()), s, n,
    ok.St.tpl.at(abs_fuel, abs_limit, Dr.St.with(s, List.take(&2, Dr.Fr, Dr.St.frames(s), n))))

def ok.Fin.end(+f: Dr.Fin, +as: List<&2, Fl.Atom>) -> End.fine(Dr.Fin.end(f, as)):
  match f as:
    case Dr.Fin.ret{} Nil{}:
      Unit{}
    case Dr.Fin.ret{} Con{+z101, +z102}:
      Unit{}
    case Dr.Fin.eval{} Nil{}:
      Unit{}
    case Dr.Fin.eval{} Con{+z103, +z104}:
      Unit{}
    case Dr.Fin.app{+z105} Nil{}:
      Unit{}
    case Dr.Fin.app{+z105} Con{+z106, Nil{}}:
      Unit{}
    case Dr.Fin.app{+z105} Con{+z106, Con{+z108, +z109}}:
      Unit{}
    case Dr.Fin.min{} Nil{}:
      Unit{}
    case Dr.Fin.min{} Con{+z110, Nil{}}:
      Unit{}
    case Dr.Fin.min{} Con{+z110, Con{+z112, +z113}}:
      Unit{}
    case Dr.Fin.call{+z114} +as:
      Unit{}
    case Dr.Fin.goto{+z115} +as:
      Unit{}

def ok.St.tail.got.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +g: Dr.Got, +s: Dr.St, +go: Bool, +f: Dr.Fin) -> Good(Dr.St.tail.got.at(abs_fuel, abs_limit, frs_room, g, s, go, f)):
  match g:
    case Dr.Got.ok{+z97}:
      ok.St.push(abs_fuel, abs_limit, frs_room, s, go, Dr.St.frames(s), Dr.Fin.end(f, z97), ok.Fin.end(f, z97))
    case Dr.Got.miss{+z98}:
      Unit{}
    case Dr.Got.no{}:
      Unit{}

def ok.St.tail.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +s: Dr.St, +go: Bool, +ss: List<&2, Dr.Sym>, +f: Dr.Fin) -> Good(Dr.St.tail.at(abs_fuel, abs_limit, frs_room, s, go, ss, f)):
  ok.St.tail.got.at(abs_fuel, abs_limit, frs_room, Dr.Tab.atoms(Dr.St.tab(s), ss), s, go, f)

def ok.St.join.if.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +few: Bool, +s: Dr.St, +x: Dr.Sym, +h: Dr.Tpl, +as: List<&2, Fl.Atom>) -> Good(Dr.St.join.if.at(abs_fuel, abs_limit, frs_room, few, s, x, h, as)):
  match few:
    case True{}:
      ok.St.push(abs_fuel, abs_limit, frs_room, s, Dr.St.goes(s), Dr.Frs.older.at(frs_room, Dr.St.frames(s)), Dr.End.goto{h, as}, Unit{})
    case False{}:
      ok.St.tail.at(abs_fuel, abs_limit, frs_room, s, Dr.St.goes(s), [x], Dr.Fin.ret{})

def ok.St.join.made.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +jump_limit: Nat, +m: Dr.Made, +s: Dr.St, +x: Dr.Sym, +as: List<&2, Fl.Atom>) -> Good(Dr.St.join.made.at(abs_fuel, abs_limit, frs_room, jump_limit, m, s, x, as)):
  match m:
    case Dr.Made.ok{+z121, +z122}:
      ok.St.join.if.at(abs_fuel, abs_limit, frs_room, Nat.is_le(List.length(&2, Fl.Atom, List.append(&2, Fl.Atom, as, z122)), jump_limit), s, x, z121, List.append(&2, Fl.Atom, as, z122))
    case Dr.Made.miss{+z123, +z124}:
      Unit{}
    case Dr.Made.no{}:
      Unit{}

def ok.St.join.got.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +jump_limit: Nat, +g: Dr.Got, +s: Dr.St, +x: Dr.Sym) -> Good(Dr.St.join.got.at(abs_fuel, abs_limit, frs_room, jump_limit, g, s, x)):
  match g:
    case Dr.Got.ok{+z118}:
      ok.St.join.made.at(abs_fuel, abs_limit, frs_room, jump_limit, Dr.Frs.tpl.at(abs_fuel, abs_limit, Dr.St.tab(s), Fl.Way.run{}, Dr.Frs.top.at(frs_room, Dr.St.frames(s)), Dr.St.is_slow(s)), s, x, z118)
    case Dr.Got.miss{+z119}:
      Unit{}
    case Dr.Got.no{}:
      Unit{}

def ok.St.give.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +jump_limit: Nat, +copy: Bool, +s: Dr.St, +x: Dr.Sym) -> Good(Dr.St.give.at(abs_fuel, abs_limit, frs_room, jump_limit, copy, s, x)):
  match copy:
    case True{}:
      Unit{}
    case False{}:
      ok.St.join.got.at(abs_fuel, abs_limit, frs_room, jump_limit, Dr.Tab.atoms(Dr.St.tab(s), [x]), s, x)

def ok.St.ret(~limits: Cfg.Limits, +s: Dr.St, +x: Dr.Sym) -> Good(Dr.St.ret(~limits, s, x)):
  match s:
    case Dr.St{+z87, Nil{}, +z89, +z90}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.St{Dr.Run.val{x}, Nil{}, z89, z90}, Dr.Mode.goes(z90), [x], Dr.Fin.ret{})
    case Dr.St{+z87, Con{Dr.Fr{+z93, +z94, +z95}, +z92}, +z89, +z90}:
      ok.St.give.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Cfg.limit(~Dr.Jump.limit(limits)), Dr.Bool.any(Bool.not(Bool.and(Dr.Mark.is_two(z95), Dr.Mode.goes(z90))), u => Dr.Fr.copies.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Tab.look(z89, x), z93, z94)), Dr.St{Dr.Run.val{x}, Con{Dr.Fr{z93, z94, z95}, z92}, z89, z90}, x)

def ok.Eval.imm(~limits: Cfg.Limits, +thunk: Bool, +s: Dr.St, +x: Dr.Sym) -> Good(Dr.Eval.imm(~limits, thunk, s, x)):
  match thunk:
    case True{}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x], Dr.Fin.eval{})
    case False{}:
      ok.St.ret(~limits, Dr.St.moved(s), x)

def ok.Eval.parts.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +p: Dr.Parts, +s: Dr.St, +x: Dr.Sym, +q: Bk.Quan) -> Good(Dr.Eval.parts.at(abs_fuel, abs_limit, frs_room, p, s, x, q)):
  match p:
    case Dr.Parts.ok{+z178, +z179, +z180, +z181}:
      Unit{}
    case Dr.Parts.no{}:
      Unit{}
    case Dr.Parts.ask{+z182, +z183}:
      ok.St.tail.at(abs_fuel, abs_limit, frs_room, s, True{}, [x], Dr.Fin.eval{})

def ok.Eval.pair.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +open: Bool, +l: Dr.Look, +s: Dr.St, +x: Dr.Sym) -> Good(Dr.Eval.pair.at(abs_fuel, abs_limit, frs_room, open, l, s, x)):
  match open:
    case True{}:
      ok.Eval.parts.at(abs_fuel, abs_limit, frs_room, Dr.Look.parts(l, Dr.St.tab(s)), s, x, Dr.Look.quan(l))
    case False{}:
      ok.St.tail.at(abs_fuel, abs_limit, frs_room, s, True{}, [x], Dr.Fin.eval{})

def ok.Eval.data(~limits: Cfg.Limits, +d: Dr.Dat, +l: Dr.Look, +s: Dr.St, +x: Dr.Sym) -> Good(Dr.Eval.data(~limits, d, l, s, x)):
  match d:
    case Dr.Dat.yes{}:
      ok.St.ret(~limits, Dr.St.moved(s), x)
    case Dr.Dat.no{}:
      ok.Eval.pair.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Look.is_open(l), l, s, x)
    case Dr.Dat.ask{+z175}:
      ok.Eval.pair.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Look.is_open(l), l, s, x)
    case Dr.Dat.far{}:
      ok.Eval.pair.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Look.is_open(l), l, s, x)

def ok.St.eval.of(~limits: Cfg.Limits, +l: Dr.Look, +s: Dr.St, +x: Dr.Sym) -> Good(Dr.St.eval.of(~limits, l, s, x)):
  match l:
    case Dr.Look.imm{+z127}:
      ok.Eval.imm(~limits, Dr.Val.is_thunk(z127), s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.any{}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.any{}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.tup{+z134, +z135, +z136}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.tup{z134, z135, z136}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.row{+z137}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.row{z137}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.ctor{+z138, +z139}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.ctor{z138, z139}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.norm{+z140}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.norm{z140}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.view{+z141, +z142}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.view{z141, z142}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.two{+z143, +z144, +z145}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.two{z143, z144, z145}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.fun{+z146, +z147, +z148}, +z132, +z133}}:
      ok.St.ret(~limits, Dr.St.moved(s), x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.pap{+z149, +z150, +z151}, +z132, +z133}}:
      ok.St.ret(~limits, Dr.St.moved(s), x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.exp{+z152, +z153}, +z132, +z133}}:
      Unit{}
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.part{+z154, +z155, +z156}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.part{z154, z155, z156}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.rest{+z157, +z158}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.rest{z157, z158}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.tail{+z159, +z160, +z161}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.tail{z159, z160, z161}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.open{+z162}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.open{z162}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.prim{+z163, +z164, +z165}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.prim{z163, z164, z165}, z132, z133}}, s, x)
    case Dr.Look.nam{+z128, Dr.Ent{+z130, Dr.Node.pick{+z166, +z167, +z168, +z169, +z170}, +z132, +z133}}:
      ok.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [x]), Dr.Look.nam{z128, Dr.Ent{z130, Dr.Node.pick{z166, z167, z168, z169, z170}, z132, z133}}, s, x)
    case Dr.Look.con{+z171, +z172}:
      Unit{}

def ok.St.eval(~limits: Cfg.Limits, +s: Dr.St, +x: Dr.Sym) -> Good(Dr.St.eval(~limits, s, x)):
  ok.St.eval.of(~limits, Dr.Tab.look(Dr.St.tab(s), x), s, x)

def ok.Act.when(+ok: Bool, -next: Unit -> Dr.Act, h_next: Good(next(Unit{}))) -> Good(Dr.Act.when(ok, next)):
  match ok:
    case True{}:
      h_next
    case False{}:
      ok.Act.stuck()

def ok.St.inline.at(+code_limit: Nat, +c: Maybe<&2, Cd.Code>, +s: Dr.St, +p: Dr.Sym) -> Good(Dr.St.inline.at(code_limit, c, s, p)):
  match c:
    case None{}:
      Unit{}
    case Some{+z310}:
      Unit{}

def ok.Named.act(+s: Dr.St, +r: Maybe<&2, Dr.Named>) -> Good.may(Dr.Named.act(s, r)):
  match r:
    case None{}:
      Unit{}
    case Some{+z370}:
      Unit{}

def ok.St.arith.ask(+plain: Bool, +s: Dr.St, +i: Nat, +t: Nt.Num, +a: Fl.Atom, +s0: Dr.St) -> Good.may(Dr.St.arith.ask(plain, s, i, t, a, s0)):
  match plain:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def ok.St.arith.of(+f: Dr.Fit, +d: Fc.Does, +ts: List<&2, Nt.Num>, +xs: List<&2, Dr.Sym>, +s: Dr.St) -> Good.may(Dr.St.arith.of(f, d, ts, xs, s)):
  match f:
    case Dr.Fit.ok{}:
      ok.Named.act(s, Dr.Args.named(d, Dr.St.tab(s), ts, xs))
    case Dr.Fit.no{}:
      Unit{}
    case Dr.Fit.miss{+z365}:
      Unit{}
    case Dr.Fit.ask{+z366, +z367, +z368}:
      ok.St.arith.ask(Dr.Mode.has_plain(Dr.St.mode(s)), Dr.St.names(s, Dr.Tab.set(Dr.St.tab(s), z366, Dr.Ent.num(Dr.Tab.at(Dr.St.tab(s), z366), z367))), z366, z367, z368, s)

def ok.St.arith.word(+small: Bool, +ts: List<&2, Nt.Num>, +d: Fc.Does, +xs: List<&2, Dr.Sym>, +s: Dr.St) -> Good.may(Dr.St.arith.word(small, ts, d, xs, s)):
  match small:
    case True{}:
      ok.St.arith.of(Dr.Args.fit(ts, xs, Dr.St.tab(s)), d, ts, xs, s)
    case False{}:
      Unit{}

def ok.St.form.of(+f: Dr.Fit, +g: Fc.Form, +xs: List<&2, Dr.Sym>, +s: Dr.St) -> Good.may(Dr.St.form.of(f, g, xs, s)):
  match f:
    case Dr.Fit.ok{}:
      ok.Named.act(s, Dr.Form.args(g, Dr.St.tab(s), xs))
    case Dr.Fit.no{}:
      Unit{}
    case Dr.Fit.miss{+z380}:
      Unit{}
    case Dr.Fit.ask{+z381, +z382, +z383}:
      ok.St.arith.ask(Dr.Mode.has_plain(Dr.St.mode(s)), Dr.St.names(s, Dr.Tab.set(Dr.St.tab(s), z381, Dr.Ent.num(Dr.Tab.at(Dr.St.tab(s), z381), z382))), z381, z382, z383, s)

def ok.St.form(+ys: Maybe<&2, List<&2, Dr.Sym>>, +ts: List<&2, Nt.Num>, +g: Fc.Form, +s: Dr.St) -> Good.may(Dr.St.form(ys, ts, g, s)):
  match ys:
    case None{}:
      Unit{}
    case Some{+z378}:
      ok.St.form.of(Dr.Args.fit(ts, z378, Dr.St.tab(s)), g, z378, s)

def ok.St.sized(+h: Maybe<&2, Fc.Shape>, +xs: List<&2, Dr.Sym>, +s: Dr.St) -> Good.may(Dr.St.sized(h, xs, s)):
  match h:
    case None{}:
      Unit{}
    case Some{Fc.Shape{+z375, +z376}}:
      ok.St.form(Dr.Pars.fit(z375, xs), Fc.Pars.nums(z375), z376, s)

def ok.St.arith(+g: Maybe<&2, Fc.Arith>, +xs: List<&2, Dr.Sym>, +s: Dr.St) -> Good.may(Dr.St.arith(g, xs, s)):
  match g xs:
    case None{} +xs:
      Unit{}
    case Some{Fc.Arith{+z314, +z315}} +xs:
      ok.St.arith.of(Dr.Args.fit(z314, xs, Dr.St.tab(s)), z315, z314, xs, s)
    case Some{Fc.Arith.word{+z316}} Nil{}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.nam{+z319}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.lab{+z321}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.rfl{}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.opq{}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.tup{+z322, +z323, +z324}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.ctor{+z325, +z326}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.nat{+z327}}, +z318}:
      ok.St.arith.word(Nat.is_le(z327, 32n), Dr.Nums.two(Nt.Num.word{z327}), z316, z318, s)
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.u32{+z328}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.word{+z329, +z330}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.odd{+z331}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.fun{+z332, +z333}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.exp{+z334, +z335}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.nil{}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.imm{Fl.Val.con{+z336, +z337}}, +z318}:
      Unit{}
    case Some{Fc.Arith.word{+z316}} Con{Dr.Sym.con{+z338, +z339}, +z318}:
      Unit{}
    case Some{Fc.Arith.nat{}} Nil{}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.nam{+z342}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.lab{+z344}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.rfl{}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.opq{}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.tup{+z345, +z346, +z347}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.ctor{+z348, +z349}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.nat{+z350}}, +z341}:
      ok.St.arith.word(Nat.is_le(z350, 32n), [Nt.Num.word{z350}], Fc.Does.prim{Nt.Prim.word_nat{z350}}, z341, s)
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.u32{+z351}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.word{+z352, +z353}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.odd{+z354}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.fun{+z355, +z356}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.exp{+z357, +z358}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.nil{}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.con{+z359, +z360}}, +z341}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.con{+z361, +z362}, +z341}:
      Unit{}
    case Some{Fc.Arith.form{+z363}} +xs:
      ok.St.sized(Fc.Shape.of(z363, Dr.Syms.nat(xs, 0n), Dr.Syms.nat(xs, 1n), Dr.Syms.is_true(xs, 3n), Dr.Syms.u32(xs, 2n)), xs, s)

def ok.St.small.at(+closed_limit: Nat, +code_limit: Nat, +b: Maybe<&2, Fc.Body>, +stays: Bool, +k: List<&2, Word(8n)>, +p: Dr.Sym, +s: Dr.St) -> Good.may(Dr.St.small.at(closed_limit, code_limit, b, stays, k, p, s)):
  match b stays:
    case None{} +stays:
      Unit{}
    case Some{Fc.Body{+z387, Cd.Def.fun{+z389, +z390, +z391}}} True{}:
      Unit{}
    case Some{Fc.Body{+z387, Cd.Def.fun{+z389, +z390, +z391}}} False{}:
      Unit{}
    case Some{Fc.Body{+z387, Cd.Def.run{+z392, +z393}}} +stays:
      Unit{}
    case Some{Fc.Body.val{+z394}} +stays:
      Unit{}
    case Some{Fc.Body.rec{+z395, Cd.Def.fun{+z397, +z398, +z399}}} True{}:
      Unit{}
    case Some{Fc.Body.rec{+z395, Cd.Def.fun{+z397, +z398, +z399}}} False{}:
      ok.Act.if(Dr.Sym.is_closed.at(closed_limit, p), u => Dr.Act.ask{z395, k, Dr.St.enter.at(code_limit, s, z399, [p]), Dr.St.stay(s)}, Unit{})
    case Some{Fc.Body.rec{+z395, Cd.Def.run{+z400, +z401}}} +stays:
      Unit{}

def ok.St.self.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +h: Maybe<&2, Dr.Tpl>, +s: Dr.St, +xs: List<&2, Dr.Sym>, +k: List<&2, Word(8n)>) -> Good(Dr.St.self.at(abs_fuel, abs_limit, frs_room, h, s, xs, k)):
  match h:
    case None{}:
      ok.St.tail.at(abs_fuel, abs_limit, frs_room, s, Dr.St.goes(s), xs, Dr.Fin.call{k})
    case Some{+z403}:
      ok.St.tail.at(abs_fuel, abs_limit, frs_room, s, Dr.St.goes(s), xs, Dr.Fin.goto{z403})

def ok.some.no(+closed_limit: Nat, +code_limit: Nat, +b: Maybe<&2, Fc.Body>, +s: Dr.St, +k: List<&2, Word(8n)>, +p: Dr.Sym, +d: Bool, +p2: Dr.Sym, +x: Dr.Sym) -> Good(Dr.Act.or(Dr.St.small.at(closed_limit, code_limit, b, Dr.Mode.stays(Dr.St.mode(s)), k, p, s), u => Dr.Act.step{Dr.St.part.call(s, k, d, p2, x)})):
  ok.Act.or(Dr.St.small.at(closed_limit, code_limit, b, Dr.Mode.stays(Dr.St.mode(s)), k, p, s), u => Dr.Act.step{Dr.St.part.call(s, k, d, p2, x)}, ok.St.small.at(closed_limit, code_limit, b, Dr.Mode.stays(Dr.St.mode(s)), k, p, s), Unit{})

def ok.St.args.some.at(+body_short: Nat, +closed_limit: Nat, +code_limit: Nat, +face_body_limit: Nat, runs: Cd.Def -> Bool, +few: Bool, +e: Bool, +b: Maybe<&2, Fc.Body>, +s: Dr.St, +k: List<&2, Word(8n)>, +p: Dr.Sym, +d: Bool, +p2: Dr.Sym, +x: Dr.Sym) -> Good(Dr.St.args.some.at(body_short, closed_limit, code_limit, face_body_limit, runs, few, e, b, s, k, p, d, p2, x)):
  match few:
    case True{}:
      Unit{}
    case False{}:
      ok.some.no(closed_limit, code_limit, Dr.Body.fit.at(body_short, face_body_limit, b, runs, u => False{}), s, k, p, d, p2, x)

def ok.St.args.of(~limits: Cfg.Limits, +f: Dr.Take, +i: Maybe<&2, Fc.Info>, +cx: Dr.Ctx, +s: Dr.St, +k: List<&2, Word(8n)>, +p: Dr.Sym) -> Good(Dr.St.args.of(~limits, f, i, cx, s, k, p)):
  match f i:
    case Dr.Take.all{+z292} None{}:
      ok.St.inline.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Ctx.code(cx, None{}, k), s, p)
    case Dr.Take.all{+z292} Some{Fc.Info{+z294, +z295, +z296, +z297, +z298}}:
      ok.Act.or(Dr.St.arith(Dr.Arith.unless(Dr.Mode.stays(Dr.St.mode(s)), z297), z292, s), u => Dr.Act.or(Dr.St.small.at(Cfg.limit(~Dr.Closed.limit(limits)), Cfg.limit(~Dr.Code.limit(limits)), Dr.Body.slow.at(Cfg.limit(~Dr.Body.short(limits)), Cfg.limit(~Fc.Body.limit(limits)), z297, z296, d => Dr.Ctx.runs(cx, z298, d), u => Dr.Syms.have_num(z294, z292, Dr.St.tab(s))), Dr.Mode.stays(Dr.St.mode(s)), k, p, s), u => Dr.St.self.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Ctx.loop(cx, k, z294, z292, Dr.St.tab(s)), s, z292, k)), ok.St.arith(Dr.Arith.unless(Dr.Mode.stays(Dr.St.mode(s)), z297), z292, s), ok.Act.or(Dr.St.small.at(Cfg.limit(~Dr.Closed.limit(limits)), Cfg.limit(~Dr.Code.limit(limits)), Dr.Body.slow.at(Cfg.limit(~Dr.Body.short(limits)), Cfg.limit(~Fc.Body.limit(limits)), z297, z296, d => Dr.Ctx.runs(cx, z298, d), u => Dr.Syms.have_num(z294, z292, Dr.St.tab(s))), Dr.Mode.stays(Dr.St.mode(s)), k, p, s), u => Dr.St.self.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Ctx.loop(cx, k, z294, z292, Dr.St.tab(s)), s, z292, k), ok.St.small.at(Cfg.limit(~Dr.Closed.limit(limits)), Cfg.limit(~Dr.Code.limit(limits)), Dr.Body.slow.at(Cfg.limit(~Dr.Body.short(limits)), Cfg.limit(~Fc.Body.limit(limits)), z297, z296, d => Dr.Ctx.runs(cx, z298, d), u => Dr.Syms.have_num(z294, z292, Dr.St.tab(s))), Dr.Mode.stays(Dr.St.mode(s)), k, p, s), ok.St.self.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Ctx.loop(cx, k, z294, z292, Dr.St.tab(s)), s, z292, k)))
    case Dr.Take.some{+z299, +z300, +z301, +z302} None{}:
      ok.St.inline.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Ctx.code(cx, None{}, k), s, p)
    case Dr.Take.some{+z299, +z300, +z301, +z302} Some{Fc.Info{+z304, +z305, +z306, +z307, +z308}}:
      ok.St.args.some.at(Cfg.limit(~Dr.Body.short(limits)), Cfg.limit(~Dr.Closed.limit(limits)), Cfg.limit(~Dr.Code.limit(limits)), Cfg.limit(~Fc.Body.limit(limits)), d => Dr.Ctx.runs(cx, z308, d), Nat.is_lt(z299, z305), Maybe.default(&2, Bool, List.get(&2, Bool, z304, 1n+z299), False{}), z306, s, k, p, z301, z300, z302)
    case Dr.Take.end{} +i:
      ok.St.inline.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Ctx.code(cx, i, k), s, p)
    case Dr.Take.no{} +i:
      ok.St.inline.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Ctx.code(cx, i, k), s, p)

def ok.St.args(~limits: Cfg.Limits, +cx: Dr.Ctx, +s: Dr.St, +k: List<&2, Word(8n)>, +p: Dr.Sym) -> Good(Dr.St.args(~limits, cx, s, k, p)):
  ok.St.args.of(~limits, Dr.Args.take(Fc.Info.args(Dr.Ctx.info(cx, k)), p), Dr.Ctx.info(cx, k), cx, s, k, p)

def ok.St.args.as(~limits: Cfg.Limits, +cx: Dr.Ctx, +s: Dr.St, +k: List<&2, Word(8n)>, +p: Dr.Sym) -> Good(Dr.St.args.as(~limits, cx, s, k, p)):
  ok.St.args(~limits, cx, Dr.St.as(s, Dr.Run.args{k, p}), k, p)

def ok.St.call.glo(~limits: Cfg.Limits, +ds: List<&2, Bool>, +cx: Dr.Ctx, +s: Dr.St, +d: Bool, +f: Dr.Sym, +k: List<&2, Word(8n)>, +x: Dr.Sym) -> Good(Dr.St.call.glo(~limits, ds, cx, s, d, f, k, x)):
  match ds:
    case Nil{}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Con{+z287, +z288}:
      ok.Act.when(Nt.Bool.is_eq(d, z287), u => Dr.St.args.as(~limits, cx, s, k, Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{x, Dr.Sym.nil()}}), ok.St.args.as(~limits, cx, s, k, Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{x, Dr.Sym.nil()}}))

def ok.St.call.pap(~limits: Cfg.Limits, +stays: Bool, +cx: Dr.Ctx, +s: Dr.St, +d: Bool, +f: Dr.Sym, +x: Dr.Sym, +k: List<&2, Word(8n)>, +e: Bool, +p: Dr.Sym) -> Good(Dr.St.call.pap(~limits, stays, cx, s, d, f, x, k, e, p)):
  match stays:
    case True{}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case False{}:
      ok.Act.when(Nt.Bool.is_eq(d, e), u => Dr.St.args.as(~limits, cx, s, k, Dr.Args.snoc(p, d, x)), ok.St.args.as(~limits, cx, s, k, Dr.Args.snoc(p, d, x)))

def ok.St.call.of(~limits: Cfg.Limits, +l: Dr.Look, +cx: Dr.Ctx, +s: Dr.St, +d: Bool, +f: Dr.Sym, +x: Dr.Sym) -> Good(Dr.St.call.of(~limits, l, cx, s, d, f, x)):
  match l:
    case Dr.Look.imm{Fl.Val.lab{+z186}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.rfl{}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.opq{}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.tup{+z187, +z188, +z189}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.ctor{+z190, +z191}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.nat{+z192}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.u32{+z193}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.word{+z194, +z195}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.odd{+z196}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.call{}, +z200, +z201}, +z198}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.lab{+z202}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.rfl{}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.opq{}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.tup{+z203, +z204, +z205}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.ctor{+z206, +z207}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.nat{+z208}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.u32{+z209}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.word{+z210, +z211}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.odd{+z212}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.fun{+z213, +z214}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.exp{+z215, +z216}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.nil{}}}:
      ok.St.call.glo(~limits, Fc.Info.args(Dr.Ctx.info(cx, z200)), cx, s, d, f, z200, x)
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 0n}, Fl.Val.con{+z217, +z218}}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +z200, 1n+(+z219)}, +z198}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.tree{}, +z200, +z201}, +z198}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.fun{Nt.Fn.rt{+z220}, +z198}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.imm{Fl.Val.exp{+z221, +z222}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.nil{}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.con{+z223, +z224}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.any{}, Dr.Sort.any{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.any{}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.any{}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.any{}, Dr.Sort.num{+z231}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.tup{+z232, +z233, +z234}, Dr.Sort.any{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.tup{+z232, +z233, +z234}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.tup{+z232, +z233, +z234}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.tup{+z232, +z233, +z234}, Dr.Sort.num{+z235}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.row{+z236}, Dr.Sort.any{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.row{+z236}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.row{+z236}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.row{+z236}, Dr.Sort.num{+z237}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.ctor{+z238, +z239}, Dr.Sort.any{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.ctor{+z238, +z239}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.ctor{+z238, +z239}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.ctor{+z238, +z239}, Dr.Sort.num{+z240}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.norm{+z241}, Dr.Sort.any{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.norm{+z241}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.norm{+z241}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.norm{+z241}, Dr.Sort.num{+z242}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.view{+z243, +z244}, Dr.Sort.any{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.view{+z243, +z244}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.view{+z243, +z244}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.view{+z243, +z244}, Dr.Sort.num{+z245}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.two{+z246, +z247, +z248}, Dr.Sort.any{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.two{+z246, +z247, +z248}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.two{+z246, +z247, +z248}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.two{+z246, +z247, +z248}, Dr.Sort.num{+z249}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.fun{+z250, +z251, +z252}, Dr.Sort.any{}, +z230}}:
      ok.Act.when(Nt.Bool.is_eq(d, z250), u => Dr.Act.step{Dr.St.enter.at(Cfg.limit(~Dr.Code.limit(limits)), s, z251, Dr.Syms.snoc(z252, x))}, Unit{})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.fun{+z250, +z251, +z252}, Dr.Sort.free{}, +z230}}:
      ok.Act.when(Nt.Bool.is_eq(d, z250), u => Dr.Act.step{Dr.St.enter.at(Cfg.limit(~Dr.Code.limit(limits)), s, z251, Dr.Syms.snoc(z252, x))}, Unit{})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.fun{+z250, +z251, +z252}, Dr.Sort.data{}, +z230}}:
      ok.Act.when(Nt.Bool.is_eq(d, z250), u => Dr.Act.step{Dr.St.enter.at(Cfg.limit(~Dr.Code.limit(limits)), s, z251, Dr.Syms.snoc(z252, x))}, Unit{})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.fun{+z250, +z251, +z252}, Dr.Sort.num{+z253}, +z230}}:
      ok.Act.when(Nt.Bool.is_eq(d, z250), u => Dr.Act.step{Dr.St.enter.at(Cfg.limit(~Dr.Code.limit(limits)), s, z251, Dr.Syms.snoc(z252, x))}, Unit{})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.pap{+z254, +z255, +z256}, Dr.Sort.any{}, +z230}}:
      ok.St.call.pap(~limits, Dr.Mode.calls(Dr.St.mode(s)), cx, s, d, f, x, z254, z255, z256)
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.pap{+z254, +z255, +z256}, Dr.Sort.free{}, +z230}}:
      ok.St.call.pap(~limits, Dr.Mode.calls(Dr.St.mode(s)), cx, s, d, f, x, z254, z255, z256)
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.pap{+z254, +z255, +z256}, Dr.Sort.data{}, +z230}}:
      ok.St.call.pap(~limits, Dr.Mode.calls(Dr.St.mode(s)), cx, s, d, f, x, z254, z255, z256)
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.pap{+z254, +z255, +z256}, Dr.Sort.num{+z257}, +z230}}:
      ok.St.call.pap(~limits, Dr.Mode.calls(Dr.St.mode(s)), cx, s, d, f, x, z254, z255, z256)
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.exp{+z258, +z259}, Dr.Sort.any{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.exp{+z258, +z259}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.exp{+z258, +z259}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.exp{+z258, +z259}, Dr.Sort.num{+z260}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.part{+z261, +z262, +z263}, Dr.Sort.any{}, +z230}}:
      Unit{}
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.part{+z261, +z262, +z263}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.part{+z261, +z262, +z263}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.part{+z261, +z262, +z263}, Dr.Sort.num{+z264}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.rest{+z265, +z266}, Dr.Sort.any{}, +z230}}:
      Unit{}
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.rest{+z265, +z266}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.rest{+z265, +z266}, Dr.Sort.data{}, +z230}}:
      Unit{}
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.rest{+z265, +z266}, Dr.Sort.num{+z267}, +z230}}:
      Unit{}
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.tail{+z268, +z269, +z270}, Dr.Sort.any{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.tail{+z268, +z269, +z270}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.tail{+z268, +z269, +z270}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.tail{+z268, +z269, +z270}, Dr.Sort.num{+z271}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.open{+z272}, Dr.Sort.any{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.open{+z272}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.open{+z272}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.open{+z272}, Dr.Sort.num{+z273}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.prim{+z274, +z275, +z276}, Dr.Sort.any{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.prim{+z274, +z275, +z276}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.prim{+z274, +z275, +z276}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.prim{+z274, +z275, +z276}, Dr.Sort.num{+z277}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.pick{+z278, +z279, +z280, +z281, +z282}, Dr.Sort.any{}, +z230}}:
      Unit{}
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.pick{+z278, +z279, +z280, +z281, +z282}, Dr.Sort.free{}, +z230}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, Dr.St.goes(s), [f, x], Dr.Fin.app{d})
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.pick{+z278, +z279, +z280, +z281, +z282}, Dr.Sort.data{}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z225, Dr.Ent{+z227, Dr.Node.pick{+z278, +z279, +z280, +z281, +z282}, Dr.Sort.num{+z283}, +z230}}:
      ok.Act.stuck()
    case Dr.Look.con{+z284, +z285}:
      ok.Act.stuck()

def ok.St.call(~limits: Cfg.Limits, +cx: Dr.Ctx, +s: Dr.St, +d: Bool, +f: Dr.Sym, +x: Dr.Sym) -> Good(Dr.St.call(~limits, cx, s, d, f, x)):
  ok.St.call.of(~limits, Dr.Tab.look(Dr.St.tab(s), f), cx, s, d, f, x)

def ok.St.apply.live(~limits: Cfg.Limits, +t: Bool, +cx: Dr.Ctx, +s: Dr.St, +f: Dr.Sym, +x: Dr.Sym, +rest: Dr.Sym) -> Good(Dr.St.apply.live(~limits, t, cx, s, f, x, rest)):
  match t:
    case True{}:
      Unit{}
    case False{}:
      ok.St.call(~limits, cx, Dr.St.app(s, rest, False{}, False{}, f, x), False{}, f, x)

def ok.St.apply.first(~limits: Cfg.Limits, +a: Dr.First, +cx: Dr.Ctx, +s: Dr.St, +t: Bool, +f: Dr.Sym) -> Good(Dr.St.apply.first(~limits, a, cx, s, t, f)):
  match a:
    case Dr.First.of{True{}, +z430, +z431}:
      ok.St.call(~limits, cx, Dr.St.app(s, z431, t, True{}, f, z430), True{}, f, z430)
    case Dr.First.of{False{}, +z430, +z431}:
      ok.St.apply.live(~limits, t, cx, s, f, z430, z431)
    case Dr.First.none{}:
      Unit{}

def ok.St.apply(~limits: Cfg.Limits, +cx: Dr.Ctx, +s: Dr.St, +t: Bool, +f: Dr.Sym, +p: Dr.Sym) -> Good(Dr.St.apply(~limits, cx, s, t, f, p)):
  match p:
    case Dr.Sym.nam{+z407}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.nam{z407}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.lab{+z409}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.lab{z409}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.rfl{}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.rfl{}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.opq{}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.opq{}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.tup{+z410, +z411, +z412}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.tup{z410, z411, z412}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.ctor{+z413, +z414}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.ctor{z413, z414}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.nat{+z415}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.nat{z415}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.u32{+z416}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.u32{z416}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.word{+z417, +z418}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.word{z417, z418}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.odd{+z419}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.odd{z419}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.fun{+z420, +z421}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.fun{z420, z421}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.exp{+z422, +z423}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.exp{z422, z423}}), cx, s, t, f)
    case Dr.Sym.imm{Fl.Val.nil{}}:
      ok.St.ret(~limits, s, f)
    case Dr.Sym.imm{Fl.Val.con{+z424, +z425}}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.imm{Fl.Val.con{z424, z425}}), cx, s, t, f)
    case Dr.Sym.con{+z426, +z427}:
      ok.St.apply.first(~limits, Dr.Args.first(Dr.Sym.con{z426, z427}), cx, s, t, f)

def ok.St.jump.of.at(+abs_fuel: Nat, +abs_limit: Nat, +code_limit: Nat, +frs_room: Nat, +b: Maybe<&2, Fc.Body>, +stays: Bool, +s: Dr.St, +k: List<&2, Word(8n)>) -> Good(Dr.St.jump.of.at(abs_fuel, abs_limit, code_limit, frs_room, b, stays, s, k)):
  match b stays:
    case None{} +stays:
      ok.St.tail.at(abs_fuel, abs_limit, frs_room, s, True{}, Nil{}, Dr.Fin.call{k})
    case Some{Fc.Body{+z436, Cd.Def.fun{+z438, +z439, +z440}}} +stays:
      ok.St.tail.at(abs_fuel, abs_limit, frs_room, s, True{}, Nil{}, Dr.Fin.call{k})
    case Some{Fc.Body{+z436, Cd.Def.run{+z441, +z442}}} True{}:
      ok.St.tail.at(abs_fuel, abs_limit, frs_room, s, True{}, Nil{}, Dr.Fin.call{k})
    case Some{Fc.Body{+z436, Cd.Def.run{+z441, +z442}}} False{}:
      Unit{}
    case Some{Fc.Body.val{+z443}} +stays:
      Unit{}
    case Some{Fc.Body.rec{+z444, +z445}} +stays:
      ok.St.tail.at(abs_fuel, abs_limit, frs_room, s, True{}, Nil{}, Dr.Fin.call{k})

def ok.St.jump(~limits: Cfg.Limits, +cx: Dr.Ctx, +s: Dr.St, +k: List<&2, Word(8n)>) -> Good(Dr.St.jump(~limits, cx, s, k)):
  ok.St.jump.of.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Code.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Body.fit.at(Cfg.limit(~Dr.Body.short(limits)), Cfg.limit(~Fc.Body.limit(limits)), Dr.Info.body(Dr.Ctx.info(cx, k)), d => Dr.Ctx.runs(cx, Dr.Info.chain(Dr.Ctx.info(cx, k)), d), u => False{}), Dr.Mode.stays(Dr.St.mode(s)), s, k)

def ok.St.memo.if(+alone: Bool, +s: Dr.St) -> Good(Dr.St.memo.if(alone, s)):
  match alone:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def ok.St.memo.at(+code_limit: Nat, +s: Dr.St) -> Good(Dr.St.memo.at(code_limit, s)):
  ok.St.memo.if(Dr.St.is_alone.at(code_limit, s), s)

def ok.St.emit.if.at(+code_limit: Nat, +sh: Bool, +s: Dr.St, -act: Unit -> Dr.Act, h_act: Good(act(Unit{}))) -> Good(Dr.St.emit.if.at(code_limit, sh, s, act)):
  match sh:
    case True{}:
      ok.St.memo.at(code_limit, s)
    case False{}:
      h_act

def ok.St.emit.at(+code_limit: Nat, +s: Dr.St, -act: Unit -> Dr.Act, h_act: Good(act(Unit{}))) -> Good(Dr.St.emit.at(code_limit, s, act)):
  ok.St.emit.if.at(code_limit, Dr.Mode.is_shared(Dr.St.mode(s)), s, act, h_act)

def ok.St.use.at(+code_limit: Nat, +e: Dr.Ent, +s: Dr.St, +i: Nat, -act: Fl.Atom -> Dr.Act, h_act: @+a: Fl.Atom -> Good(act(a))) -> Good(Dr.St.use.at(code_limit, e, s, i, act)):
  match e:
    case Dr.Ent{None{}, +z454, +z455, +z456}:
      Unit{}
    case Dr.Ent{Some{+z457}, +z454, +z455, +z456}:
      ok.St.emit.at(code_limit, s, u => act(z457), h_act(z457))

def ok.St.tup(~limits: Cfg.Limits, +w: Maybe<&2, Dr.Sym>, +s: Dr.St, +a: Cd.Atom, +b: Cd.Atom, +c: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.tup(~limits, w, s, a, b, c, e)):
  match w:
    case None{}:
      Unit{}
    case Some{Dr.Sym.nam{+z448}}:
      ok.St.use.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Tab.at(Dr.St.tab(s), z448), s, z448, x => Dr.Act.bind{Dr.Bind.op{Fl.Op.whole{x}}, Dr.St.go(s, c, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(Dr.St.tab(s))}), Dr.Tab.new(Dr.St.tab(s), Dr.Node.any{}, Dr.Sort.any{}, None{}))}, +x => Unit{})
    case Some{Dr.Sym.imm{+z449}}:
      Unit{}
    case Some{Dr.Sym.con{+z450, +z451}}:
      Unit{}

def ok.St.open(+p: Dr.Sym, +s: Dr.St, +c: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.open(p, s, c, e)):
  match p:
    case Dr.Sym.nam{+z461}:
      Unit{}
    case Dr.Sym.imm{+z462}:
      Unit{}
    case Dr.Sym.con{+z463, +z464}:
      Unit{}

def ok.St.split.if(+same: Bool, +s: Dr.St, +c: Cd.Code, +e: List<&2, Dr.Sym>, +a: Dr.Sym, +b: Dr.Sym, +t: Dr.Tab) -> Good(Dr.St.split.if(same, s, c, e, a, b, t)):
  match same:
    case True{}:
      Unit{}
    case False{}:
      ok.Act.stuck()

def ok.St.split.label(+l: Maybe<&2, List<&2, Word(8n)>>, +s: Dr.St, +d: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +a: Dr.Sym, +b: Dr.Sym, +t: Dr.Tab) -> Good(Dr.St.split.label(l, s, d, c, e, a, b, t)):
  match l:
    case None{}:
      Unit{}
    case Some{+z473}:
      ok.St.split.if(Sd.Name.is_eq(z473, Cd.Name.quan(d)), s, c, e, a, b, t)

def ok.St.split.new.at(+code_limit: Nat, +s: Dr.St, +d: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +i: Nat, +x: Dr.Ent, +t: Dr.Tab) -> Good(Dr.St.split.new.at(code_limit, s, d, c, e, i, x, t)):
  ok.St.use.at(code_limit, x, s, i, a => Dr.Act.bind{Dr.Bind.split{d, a}, Dr.St.go(s, c, Dr.Syms.append(e, Dr.Sym.nams(2n, Dr.Tab.names(t))), Dr.Tab.two(t, i, x, Dr.Sym.quan(d), Bool.not(d)))}, +a => Unit{})

def ok.St.norm.at(+code_limit: Nat, +x: Dr.Ent, +s: Dr.St, +i: Nat) -> Good(Dr.St.norm.at(code_limit, x, s, i)):
  ok.St.use.at(code_limit, x, s, i, a => Dr.Act.bind{Dr.Bind.norm{a}, Dr.St.names(s, Dr.Tab.bind(Dr.Tab.set(Dr.St.tab(s), i, Dr.Ent.with(x, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(Dr.St.tab(s))}}))))}, +a => Unit{})

def ok.St.split.ask.at(+code_limit: Nat, +d: Bool, +asks: Bool, +s: Dr.St, +c: Cd.Code, +e: List<&2, Dr.Sym>, +i: Nat, +x: Dr.Ent) -> Good(Dr.St.split.ask.at(code_limit, d, asks, s, c, e, i, x)):
  match d asks:
    case True{} +asks:
      ok.St.split.new.at(code_limit, s, True{}, c, e, i, x, Dr.St.tab(s))
    case False{} True{}:
      ok.St.norm.at(code_limit, x, s, i)
    case False{} False{}:
      ok.St.split.new.at(code_limit, s, False{}, c, e, i, x, Dr.St.tab(s))

def ok.St.split.at(+code_limit: Nat, +p: Dr.Parts, +s: Dr.St, +d: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.split.at(code_limit, p, s, d, c, e)):
  match p:
    case Dr.Parts.ok{+z466, +z467, +z468, +z469}:
      ok.St.split.label(Dr.Look.label(Dr.Tab.look(z469, z466)), s, d, c, e, z467, z468, z469)
    case Dr.Parts.no{}:
      ok.Act.stuck()
    case Dr.Parts.ask{+z470, +z471}:
      ok.St.split.ask.at(code_limit, d, Dr.Code.is_mat(c, List.length(&2, Dr.Sym, e)), s, c, e, z470, z471)

def ok.St.unpair.new.at(+code_limit: Nat, +s: Dr.St, +c: Cd.Code, +e: List<&2, Dr.Sym>, +i: Nat, +x: Dr.Ent, +t: Dr.Tab) -> Good(Dr.St.unpair.new.at(code_limit, s, c, e, i, x, t)):
  ok.St.use.at(code_limit, x, s, i, a => Dr.Act.bind{Dr.Bind.unpair{a}, Dr.St.go(s, c, Dr.Syms.append(e, Dr.Sym.nams(3n, Dr.Tab.names(t))), Dr.Tab.two(Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.data{}, None{}), i, x, Dr.Sym.nam{Dr.Tab.names(t)}, False{}))}, +a => Unit{})

def ok.St.unpair.at(+code_limit: Nat, +p: Dr.Parts, +s: Dr.St, +c: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.unpair.at(code_limit, p, s, c, e)):
  match p:
    case Dr.Parts.ok{+z478, +z479, +z480, +z481}:
      Unit{}
    case Dr.Parts.no{}:
      ok.Act.stuck()
    case Dr.Parts.ask{+z482, +z483}:
      ok.St.unpair.new.at(code_limit, s, c, e, z482, z483, Dr.St.tab(s))

def ok.Look.all.at(+code_limit: Nat, +l: Dr.Look, +s: Dr.St) -> Good(Dr.Look.all.at(code_limit, l, s)):
  match l:
    case Dr.Look.imm{+z487}:
      Unit{}
    case Dr.Look.nam{+z488, +z489}:
      ok.St.use.at(code_limit, z489, s, z488, a => Dr.Act.bind{Dr.Bind.data{a}, Dr.St.names(s, Dr.Tab.set(Dr.St.tab(s), z488, Dr.Ent.data(z489)))}, +a => Unit{})
    case Dr.Look.con{+z490, +z491}:
      Unit{}

def ok.St.data.at(+code_limit: Nat, +d: Dr.Dat, +s: Dr.St, +x: Dr.Sym, +c: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.data.at(code_limit, d, s, x, c, e)):
  match d:
    case Dr.Dat.yes{}:
      Unit{}
    case Dr.Dat.no{}:
      ok.Act.stuck()
    case Dr.Dat.ask{+z485}:
      ok.Look.all.at(code_limit, Dr.Look.nam{z485, Dr.Tab.at(Dr.St.tab(s), z485)}, s)
    case Dr.Dat.far{}:
      ok.Look.all.at(code_limit, Dr.Tab.look(Dr.St.tab(s), x), s)

def ok.St.pick(+same: Bool, +s: Dr.St, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.pick(same, s, h, m, e)):
  match same:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def ok.St.shape.at(+code_limit: Nat, +v: Dr.Ent, +plain: Bool, +s: Dr.St, +x: Nat, +y: Nat, +z: Nat, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.shape.at(code_limit, v, plain, s, x, y, z, k, h, m, e)):
  match v plain:
    case Dr.Ent{+z602, Dr.Node.any{}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.tup{+z606, +z607, +z608}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.row{+z609}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.ctor{+z610, +z611}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.norm{+z612}, +z604, +z605} True{}:
      ok.St.emit.at(code_limit, s, u => Dr.Act.shape{z612, k, x, y, z, Dr.St.mark.if(Dr.Code.is_stuck(m), Dr.St.go(s, h, e, Dr.St.tab(s))), Dr.St.mark.if(Dr.Code.is_stuck(m), Dr.St.go(s, m, e, Dr.St.tab(s))), Dr.St.task(s, y)}, Unit{})
    case Dr.Ent{+z602, Dr.Node.norm{+z612}, +z604, +z605} False{}:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.view{+z613, +z614}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.two{+z615, +z616, +z617}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.fun{+z618, +z619, +z620}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.pap{+z621, +z622, +z623}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.exp{+z624, +z625}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.part{+z626, +z627, +z628}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.rest{+z629, +z630}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.tail{+z631, +z632, +z633}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.open{+z634}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.prim{+z635, +z636, +z637}, +z604, +z605} +plain:
      Unit{}
    case Dr.Ent{+z602, Dr.Node.pick{+z638, +z639, +z640, +z641, +z642}, +z604, +z605} +plain:
      Unit{}

def ok.Open.fields(+end: Bool, +i: Nat) -> Good(Dr.Open.fields(end, i)):
  match end:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def ok.Act.test(+f: Dr.Fork, +h: Dr.St, +s2: Dr.St, +m: Cd.Code) -> Good(Dr.Act.test(f, h, s2, m)):
  Unit{}

def ok.St.mat.at(+code_limit: Nat, +l: Dr.Look, +s: Dr.St, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.mat.at(code_limit, l, s, k, h, m, e)):
  match l:
    case Dr.Look.imm{Fl.Val.lab{+z494}}:
      ok.St.pick(Sd.Name.is_eq(z494, k), s, h, m, e)
    case Dr.Look.imm{Fl.Val.rfl{}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.opq{}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.tup{+z495, +z496, +z497}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.ctor{+z498, +z499}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.nat{+z500}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.u32{+z501}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.word{+z502, +z503}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.odd{+z504}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.fun{+z505, +z506}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.exp{+z507, +z508}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.nil{}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.con{+z509, +z510}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.any{}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.tup{+z517, +z518, +z519}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.row{+z520}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.ctor{+z521, +z522}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.norm{+z523}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.view{+z524, +z525}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.two{+z526, +z527, +z528}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.fun{+z529, +z530, +z531}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.pap{+z532, +z533, +z534}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.exp{+z535, +z536}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.nam{+z540}, True{}, None{}}, +z515, +z516}}:
      Unit{}
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.nam{+z540}, True{}, Some{+z541}}, +z515, +z516}}:
      ok.St.shape.at(code_limit, Dr.Tab.at(Dr.St.tab(s), z540), Dr.Mode.has_plain(Dr.St.mode(s)), s, z540, z511, z541, k, h, m, e)
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.nam{+z540}, False{}, +z539}, +z515, +z516}}:
      Unit{}
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.imm{+z542}, +z538, +z539}, +z515, +z516}}:
      Unit{}
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.con{+z543, +z544}, +z538, +z539}, +z515, +z516}}:
      Unit{}
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.rest{+z545, +z546}, +z515, +z516}}:
      Unit{}
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.tail{+z547, +z548, +z549}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.open{+z550}, +z515, +z516}}:
      ok.Open.fields(Sd.Name.is_eq(k, Pg.Program.name.unit()), z550)
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.prim{+z551, +z552, +z553}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{None{}, Dr.Node.pick{+z554, +z555, +z556, +z557, +z558}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.any{}, +z515, +z516}}:
      ok.St.emit.at(code_limit, s, u => Dr.Act.test(Dr.Fork.mat{z559, k}, Dr.St.go(s, h, e, Dr.Tab.set(Dr.St.tab(s), z511, Dr.Ent.known(Dr.Ent{Some{z559}, Dr.Node.any{}, z515, z516}, Fl.Val.lab{k}))), Dr.St.go(s, m, e, Dr.St.tab(s)), m), ok.Act.test(Dr.Fork.mat{z559, k}, Dr.St.go(s, h, e, Dr.Tab.set(Dr.St.tab(s), z511, Dr.Ent.known(Dr.Ent{Some{z559}, Dr.Node.any{}, z515, z516}, Fl.Val.lab{k}))), Dr.St.go(s, m, e, Dr.St.tab(s)), m))
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.tup{+z560, +z561, +z562}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.row{+z563}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.ctor{+z564, +z565}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.norm{+z566}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.view{+z567, +z568}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.two{+z569, +z570, +z571}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.fun{+z572, +z573, +z574}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.pap{+z575, +z576, +z577}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.exp{+z578, +z579}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.part{+z580, +z581, +z582}, +z515, +z516}}:
      Unit{}
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.rest{+z583, +z584}, +z515, +z516}}:
      Unit{}
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.tail{+z585, +z586, +z587}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.open{+z588}, +z515, +z516}}:
      ok.Open.fields(Sd.Name.is_eq(k, Pg.Program.name.unit()), z588)
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.prim{+z589, +z590, +z591}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z511, Dr.Ent{Some{+z559}, Dr.Node.pick{+z592, +z593, +z594, +z595, +z596}, +z515, +z516}}:
      ok.Act.stuck()
    case Dr.Look.con{+z597, +z598}:
      Unit{}

def ok.Sel.act(+so: Maybe<&2, Dr.Sort>, +s: Dr.St, +r: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +x: Dr.Sym, +y: Dr.Sym) -> Good.may(Dr.Sel.act(so, s, r, a, b, x, y)):
  match so:
    case None{}:
      Unit{}
    case Some{+z700}:
      Unit{}

def ok.Sel.looks(+l: Dr.Look, +m: Dr.Look, +s: Dr.St, +r: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +x: Dr.Sym, +y: Dr.Sym) -> Good.may(Dr.Sel.looks(l, m, s, r, a, b, x, y)):
  ok.Sel.act(Dr.Sel.sorts(Dr.Look.sort(l), Dr.Look.sort(m), l, m), s, r, a, b, x, y)

def ok.Sel.of(+x: Maybe<&2, Dr.Sym>, +y: Maybe<&2, Dr.Sym>, +s: Dr.St, +r: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym) -> Good.may(Dr.Sel.of(x, y, s, r, a, b)):
  match x y:
    case None{} +y:
      Unit{}
    case Some{+z697} None{}:
      Unit{}
    case Some{+z697} Some{+z698}:
      ok.Sel.looks(Dr.Tab.look(Dr.St.tab(s), z697), Dr.Tab.look(Dr.St.tab(s), z698), s, r, a, b, z697, z698)

def ok.Sel.ways.at(+arm_steps: Nat, +j: Maybe<&2, List<&2, Word(8n)>>, +k: Maybe<&2, List<&2, Word(8n)>>, +cx: Dr.Ctx, +s: Dr.St, +c: Cd.Code, +e: List<&2, Dr.Sym>, +i: Nat, +q: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym) -> Good.may(Dr.Sel.ways.at(arm_steps, j, k, cx, s, c, e, i, q, a, b)):
  match j k:
    case None{} +k:
      Unit{}
    case Some{+z693} None{}:
      Unit{}
    case Some{+z693} Some{+z694}:
      ok.Sel.of(Dr.Arm.end(arm_steps, c, cx, e, i, z693), Dr.Arm.end(arm_steps, c, cx, e, i, z694), s, q, a, b)

def ok.St.select.at(+arm_steps: Nat, +l: Dr.Look, +cx: Dr.Ctx, +s: Dr.St, +c: Cd.Code, +e: List<&2, Dr.Sym>) -> Good.may(Dr.St.select.at(arm_steps, l, cx, s, c, e)):
  match l:
    case Dr.Look.imm{+z645}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.any{}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.tup{+z652, +z653, +z654}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.row{+z655}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.ctor{+z656, +z657}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.norm{+z658}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.view{+z659, +z660}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.two{+z661, +z662, +z663}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.fun{+z664, +z665, +z666}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.pap{+z667, +z668, +z669}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.exp{+z670, +z671}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.part{+z672, +z673, +z674}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.rest{+z675, +z676}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.tail{+z677, +z678, +z679}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.open{+z680}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.prim{+z681, +z682, +z683}, +z650, +z651}}:
      Unit{}
    case Dr.Look.nam{+z646, Dr.Ent{+z648, Dr.Node.pick{+z684, +z685, +z686, +z687, +z688}, +z650, +z651}}:
      ok.Sel.ways.at(arm_steps, Dr.Sym.unit_of(z687), Dr.Sym.unit_of(z688), cx, s, c, e, z646, z684, z685, z686)
    case Dr.Look.con{+z689, +z690}:
      Unit{}

def ok.St.case.if(+same: Bool, +full: Bool, +s: Dr.St, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Dr.Sym>, +as: List<&2, Dr.Sym>, +t: Dr.Tab) -> Good(Dr.St.case.if(same, full, s, h, m, e, as, t)):
  match same full:
    case True{} True{}:
      Unit{}
    case True{} False{}:
      ok.Act.stuck()
    case False{} +full:
      Unit{}

def ok.St.case.known(+s: Dr.St, +j: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Dr.Sym>, +t: Dr.Tab) -> Good(Dr.St.case.known(s, j, as, k, r, h, m, e, t)):
  ok.St.case.if(Sd.Name.is_eq(j, k), Nat.is_eq(List.length(&2, Dr.Sym, as), r), s, h, m, e, as, t)

def ok.St.case.view(+v: Maybe<&2, Fl.View>, +s: Dr.St, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Dr.Sym>, +t: Dr.Tab) -> Good(Dr.St.case.view(v, s, k, r, h, m, e, t)):
  match v:
    case None{}:
      ok.Act.stuck()
    case Some{Fl.View{+z767, +z768}}:
      ok.St.case.known(s, z767, Dr.Val.syms(z768), k, r, h, m, e, t)

def ok.St.count.at(+code_limit: Nat, +x: Dr.Ent, +s: Dr.St, +i: Nat) -> Good(Dr.St.count.at(code_limit, x, s, i)):
  ok.St.use.at(code_limit, x, s, i, a => Dr.Act.guard{Nt.Num.nat{}, a, Dr.St.names(s, Dr.Tab.set(Dr.St.tab(s), i, Dr.Ent.num(x, Nt.Num.nat{})))}, +a => Unit{})

def ok.St.look.if.at(+code_limit: Nat, +held: Bool, +x: Dr.Ent, +s: Dr.St, +i: Nat) -> Good(Dr.St.look.if.at(code_limit, held, x, s, i)):
  match held:
    case True{}:
      ok.St.count.at(code_limit, x, s, i)
    case False{}:
      ok.St.norm.at(code_limit, x, s, i)

def ok.St.look.at(+code_limit: Nat, +hold_limit: Nat, +u: Nt.Special, +x: Dr.Ent, +s: Dr.St, +i: Nat) -> Good(Dr.St.look.at(code_limit, hold_limit, u, x, s, i)):
  match u:
    case Nt.Special.zero{}:
      ok.St.look.if.at(code_limit, Dr.St.holds.at(hold_limit, s, i), x, s, i)
    case Nt.Special.succ{}:
      ok.St.look.if.at(code_limit, Dr.St.holds.at(hold_limit, s, i), x, s, i)
    case Nt.Special.wnil{}:
      ok.St.norm.at(code_limit, x, s, i)
    case Nt.Special.wcon{}:
      ok.St.norm.at(code_limit, x, s, i)
    case Nt.Special.u32{}:
      ok.St.norm.at(code_limit, x, s, i)
    case Nt.Special.none{}:
      ok.St.norm.at(code_limit, x, s, i)

def ok.St.case.other.at(+code_limit: Nat, +hold_limit: Nat, +l: Maybe<&2, List<&2, Word(8n)>>, +as: List<&2, Dr.Sym>, +x: Dr.Ent, +s: Dr.St, +i: Nat, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Dr.Sym>, +t: Dr.Tab) -> Good(Dr.St.case.other.at(code_limit, hold_limit, l, as, x, s, i, k, r, h, m, e, t)):
  match l:
    case None{}:
      ok.St.look.at(code_limit, hold_limit, Nt.Special.of(k), x, s, i)
    case Some{+z772}:
      ok.St.case.known(s, z772, as, k, r, h, m, e, t)

def ok.St.once(+e: Dr.Ent, +s: Dr.St, +i: Nat, +s2: Dr.St) -> Good(Dr.St.once(e, s, i, s2)):
  match e:
    case Dr.Ent{None{}, +z780, +z781, +z782}:
      Unit{}
    case Dr.Ent{Some{+z783}, +z780, +z781, +z782}:
      Unit{}

def ok.St.case.num.at(+code_limit: Nat, +u: Nt.Num, +s: Dr.St, +i: Nat, +e: Dr.Ent, +t: Dr.Tab, +m: Cd.Code) -> Good(Dr.St.case.num.at(code_limit, u, s, i, e, t, m)):
  match u:
    case Nt.Num.nat{}:
      ok.St.use.at(code_limit, e, s, i, a => Dr.Act.test(Dr.Fork.test{Nt.Rel.eq{}, a, Fl.Atom.imm{Fl.Val.nat{0n}}}, Dr.St.names(s, Dr.Tab.set(t, i, Dr.Ent.known(e, Fl.Val.nat{0n}))), Dr.St.names(s, Dr.Tab.field(t, i, e, Nt.Name.succ(), Nt.Prim.nat_pred{})), m), +a => ok.Act.test(Dr.Fork.test{Nt.Rel.eq{}, a, Fl.Atom.imm{Fl.Val.nat{0n}}}, Dr.St.names(s, Dr.Tab.set(t, i, Dr.Ent.known(e, Fl.Val.nat{0n}))), Dr.St.names(s, Dr.Tab.field(t, i, e, Nt.Name.succ(), Nt.Prim.nat_pred{})), m))
    case Nt.Num.u32{}:
      ok.St.once(e, s, i, Dr.St.names(s, Dr.Tab.field(t, i, e, Nt.Name.u32(), Nt.Prim.u32_word{})))
    case Nt.Num.word{0n}:
      Unit{}
    case Nt.Num.word{1n+(+z777)}:
      ok.St.once(e, s, i, Dr.St.names(s, Dr.Tab.bits(t, i, e, z777)))

def ok.St.build.if(+ok: Bool, -act: Unit -> Dr.Act, h_act: Good(act(Unit{}))) -> Good(Dr.St.build.if(ok, act)):
  match ok:
    case True{}:
      h_act
    case False{}:
      Unit{}

def ok.St.build.num(+ss: List<&2, Dr.Sym>, +s: Dr.St, -act: Unit -> Dr.Act, h_act: Good(act(Unit{}))) -> Good(Dr.St.build.num(ss, s, act)):
  ok.St.build.if(Bool.and(Dr.Syms.are_nums(ss, Dr.St.tab(s)), Dr.Tab.is_short(Dr.St.tab(s))), act, h_act)

def ok.St.case.pick.got(+g: Dr.Got, +r: Nt.Rel, +x: Dr.Sym, +y: Dr.Sym, +s: Dr.St, +i: Nat, +e: Dr.Ent, +m: Cd.Code) -> Good(Dr.St.case.pick.got(g, r, x, y, s, i, e, m)):
  match g:
    case Dr.Got.ok{Nil{}}:
      Unit{}
    case Dr.Got.ok{Con{+z787, Nil{}}}:
      Unit{}
    case Dr.Got.ok{Con{+z787, Con{+z789, +z790}}}:
      ok.Act.test(Dr.Fork.test{r, z787, z789}, Dr.St.names(s, Dr.Tab.set(Dr.St.tab(s), i, Dr.Ent.as(e, Dr.Tab.look(Dr.St.tab(s), x)))), Dr.St.names(s, Dr.Tab.set(Dr.St.tab(s), i, Dr.Ent.as(e, Dr.Tab.look(Dr.St.tab(s), y)))), m)
    case Dr.Got.miss{+z791}:
      Unit{}
    case Dr.Got.no{}:
      Unit{}

def ok.St.case.of.at(+code_limit: Nat, +hold_limit: Nat, +l: Dr.Look, +s: Dr.St, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Dr.Sym>, +t: Dr.Tab) -> Good(Dr.St.case.of.at(code_limit, hold_limit, l, s, k, r, h, m, e, t)):
  match l:
    case Dr.Look.imm{+z703}:
      ok.St.case.view(Fl.Val.view(z703), s, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.any{}, Dr.Sort.any{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.any{}, t), Dr.Node.rest(Dr.Node.any{}), Dr.Ent{z706, Dr.Node.any{}, Dr.Sort.any{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.any{}, Dr.Sort.free{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.any{}, t), Dr.Node.rest(Dr.Node.any{}), Dr.Ent{z706, Dr.Node.any{}, Dr.Sort.free{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.any{}, Dr.Sort.data{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.any{}, t), Dr.Node.rest(Dr.Node.any{}), Dr.Ent{z706, Dr.Node.any{}, Dr.Sort.data{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.any{}, Dr.Sort.num{+z710}, +z709}}:
      ok.St.case.num.at(code_limit, z710, s, z704, Dr.Ent{z706, Dr.Node.any{}, Dr.Sort.num{z710}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.tup{+z711, +z712, +z713}, Dr.Sort.any{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.tup{z711, z712, z713}, t), Dr.Node.rest(Dr.Node.tup{z711, z712, z713}), Dr.Ent{z706, Dr.Node.tup{z711, z712, z713}, Dr.Sort.any{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.tup{+z711, +z712, +z713}, Dr.Sort.free{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.tup{z711, z712, z713}, t), Dr.Node.rest(Dr.Node.tup{z711, z712, z713}), Dr.Ent{z706, Dr.Node.tup{z711, z712, z713}, Dr.Sort.free{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.tup{+z711, +z712, +z713}, Dr.Sort.data{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.tup{z711, z712, z713}, t), Dr.Node.rest(Dr.Node.tup{z711, z712, z713}), Dr.Ent{z706, Dr.Node.tup{z711, z712, z713}, Dr.Sort.data{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.tup{+z711, +z712, +z713}, Dr.Sort.num{+z714}, +z709}}:
      ok.St.case.num.at(code_limit, z714, s, z704, Dr.Ent{z706, Dr.Node.tup{z711, z712, z713}, Dr.Sort.num{z714}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.row{+z715}, Dr.Sort.any{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.row{z715}, t), Dr.Node.rest(Dr.Node.row{z715}), Dr.Ent{z706, Dr.Node.row{z715}, Dr.Sort.any{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.row{+z715}, Dr.Sort.free{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.row{z715}, t), Dr.Node.rest(Dr.Node.row{z715}), Dr.Ent{z706, Dr.Node.row{z715}, Dr.Sort.free{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.row{+z715}, Dr.Sort.data{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.row{z715}, t), Dr.Node.rest(Dr.Node.row{z715}), Dr.Ent{z706, Dr.Node.row{z715}, Dr.Sort.data{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.row{+z715}, Dr.Sort.num{+z716}, +z709}}:
      ok.St.case.num.at(code_limit, z716, s, z704, Dr.Ent{z706, Dr.Node.row{z715}, Dr.Sort.num{z716}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.ctor{+z717, +z718}, Dr.Sort.any{}, +z709}}:
      ok.St.case.known(s, z717, z718, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.ctor{+z717, +z718}, Dr.Sort.free{}, +z709}}:
      ok.St.case.known(s, z717, z718, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.ctor{+z717, +z718}, Dr.Sort.data{}, +z709}}:
      ok.St.case.known(s, z717, z718, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.ctor{+z717, +z718}, Dr.Sort.num{+z719}, +z709}}:
      ok.St.case.known(s, z717, z718, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.norm{+z720}, Dr.Sort.any{}, +z709}}:
      ok.St.emit.at(code_limit, s, u => Dr.Act.test(Dr.Fork.arm{z720, k, r}, Dr.St.hit(s, h, e, z720, z704, Dr.Ent{z706, Dr.Node.norm{z720}, Dr.Sort.any{}, z709}, k, r), Dr.St.go(s, m, e, t), m), ok.Act.test(Dr.Fork.arm{z720, k, r}, Dr.St.hit(s, h, e, z720, z704, Dr.Ent{z706, Dr.Node.norm{z720}, Dr.Sort.any{}, z709}, k, r), Dr.St.go(s, m, e, t), m))
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.norm{+z720}, Dr.Sort.free{}, +z709}}:
      ok.St.emit.at(code_limit, s, u => Dr.Act.test(Dr.Fork.arm{z720, k, r}, Dr.St.hit(s, h, e, z720, z704, Dr.Ent{z706, Dr.Node.norm{z720}, Dr.Sort.free{}, z709}, k, r), Dr.St.go(s, m, e, t), m), ok.Act.test(Dr.Fork.arm{z720, k, r}, Dr.St.hit(s, h, e, z720, z704, Dr.Ent{z706, Dr.Node.norm{z720}, Dr.Sort.free{}, z709}, k, r), Dr.St.go(s, m, e, t), m))
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.norm{+z720}, Dr.Sort.data{}, +z709}}:
      ok.St.emit.at(code_limit, s, u => Dr.Act.test(Dr.Fork.arm{z720, k, r}, Dr.St.hit(s, h, e, z720, z704, Dr.Ent{z706, Dr.Node.norm{z720}, Dr.Sort.data{}, z709}, k, r), Dr.St.go(s, m, e, t), m), ok.Act.test(Dr.Fork.arm{z720, k, r}, Dr.St.hit(s, h, e, z720, z704, Dr.Ent{z706, Dr.Node.norm{z720}, Dr.Sort.data{}, z709}, k, r), Dr.St.go(s, m, e, t), m))
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.norm{+z720}, Dr.Sort.num{+z721}, +z709}}:
      ok.St.case.num.at(code_limit, z721, s, z704, Dr.Ent{z706, Dr.Node.norm{z720}, Dr.Sort.num{z721}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.view{+z722, +z723}, Dr.Sort.any{}, +z709}}:
      ok.St.case.known(s, z722, z723, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.view{+z722, +z723}, Dr.Sort.free{}, +z709}}:
      ok.St.case.known(s, z722, z723, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.view{+z722, +z723}, Dr.Sort.data{}, +z709}}:
      ok.St.case.known(s, z722, z723, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.view{+z722, +z723}, Dr.Sort.num{+z724}, +z709}}:
      ok.St.case.known(s, z722, z723, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.two{+z725, +z726, +z727}, Dr.Sort.any{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.two{z725, z726, z727}, t), Dr.Node.rest(Dr.Node.two{z725, z726, z727}), Dr.Ent{z706, Dr.Node.two{z725, z726, z727}, Dr.Sort.any{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.two{+z725, +z726, +z727}, Dr.Sort.free{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.two{z725, z726, z727}, t), Dr.Node.rest(Dr.Node.two{z725, z726, z727}), Dr.Ent{z706, Dr.Node.two{z725, z726, z727}, Dr.Sort.free{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.two{+z725, +z726, +z727}, Dr.Sort.data{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.two{z725, z726, z727}, t), Dr.Node.rest(Dr.Node.two{z725, z726, z727}), Dr.Ent{z706, Dr.Node.two{z725, z726, z727}, Dr.Sort.data{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.two{+z725, +z726, +z727}, Dr.Sort.num{+z728}, +z709}}:
      ok.St.case.num.at(code_limit, z728, s, z704, Dr.Ent{z706, Dr.Node.two{z725, z726, z727}, Dr.Sort.num{z728}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.fun{+z729, +z730, +z731}, Dr.Sort.any{}, +z709}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.fun{+z729, +z730, +z731}, Dr.Sort.free{}, +z709}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.fun{+z729, +z730, +z731}, Dr.Sort.data{}, +z709}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.fun{+z729, +z730, +z731}, Dr.Sort.num{+z732}, +z709}}:
      ok.St.case.num.at(code_limit, z732, s, z704, Dr.Ent{z706, Dr.Node.fun{z729, z730, z731}, Dr.Sort.num{z732}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.pap{+z733, +z734, +z735}, Dr.Sort.any{}, +z709}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.pap{+z733, +z734, +z735}, Dr.Sort.free{}, +z709}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.pap{+z733, +z734, +z735}, Dr.Sort.data{}, +z709}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.pap{+z733, +z734, +z735}, Dr.Sort.num{+z736}, +z709}}:
      ok.St.case.num.at(code_limit, z736, s, z704, Dr.Ent{z706, Dr.Node.pap{z733, z734, z735}, Dr.Sort.num{z736}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.exp{+z737, +z738}, Dr.Sort.any{}, +z709}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.exp{+z737, +z738}, Dr.Sort.free{}, +z709}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.exp{+z737, +z738}, Dr.Sort.data{}, +z709}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.exp{+z737, +z738}, Dr.Sort.num{+z739}, +z709}}:
      ok.St.case.num.at(code_limit, z739, s, z704, Dr.Ent{z706, Dr.Node.exp{z737, z738}, Dr.Sort.num{z739}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.part{+z740, +z741, +z742}, Dr.Sort.any{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.part{z740, z741, z742}, t), Dr.Node.rest(Dr.Node.part{z740, z741, z742}), Dr.Ent{z706, Dr.Node.part{z740, z741, z742}, Dr.Sort.any{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.part{+z740, +z741, +z742}, Dr.Sort.free{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.part{z740, z741, z742}, t), Dr.Node.rest(Dr.Node.part{z740, z741, z742}), Dr.Ent{z706, Dr.Node.part{z740, z741, z742}, Dr.Sort.free{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.part{+z740, +z741, +z742}, Dr.Sort.data{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.part{z740, z741, z742}, t), Dr.Node.rest(Dr.Node.part{z740, z741, z742}), Dr.Ent{z706, Dr.Node.part{z740, z741, z742}, Dr.Sort.data{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.part{+z740, +z741, +z742}, Dr.Sort.num{+z743}, +z709}}:
      ok.St.case.num.at(code_limit, z743, s, z704, Dr.Ent{z706, Dr.Node.part{z740, z741, z742}, Dr.Sort.num{z743}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.rest{+z744, +z745}, Dr.Sort.any{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.rest{z744, z745}, t), Dr.Node.rest(Dr.Node.rest{z744, z745}), Dr.Ent{z706, Dr.Node.rest{z744, z745}, Dr.Sort.any{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.rest{+z744, +z745}, Dr.Sort.free{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.rest{z744, z745}, t), Dr.Node.rest(Dr.Node.rest{z744, z745}), Dr.Ent{z706, Dr.Node.rest{z744, z745}, Dr.Sort.free{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.rest{+z744, +z745}, Dr.Sort.data{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.rest{z744, z745}, t), Dr.Node.rest(Dr.Node.rest{z744, z745}), Dr.Ent{z706, Dr.Node.rest{z744, z745}, Dr.Sort.data{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.rest{+z744, +z745}, Dr.Sort.num{+z746}, +z709}}:
      ok.St.case.num.at(code_limit, z746, s, z704, Dr.Ent{z706, Dr.Node.rest{z744, z745}, Dr.Sort.num{z746}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.tail{+z747, +z748, +z749}, Dr.Sort.any{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.tail{z747, z748, z749}, t), Dr.Node.rest(Dr.Node.tail{z747, z748, z749}), Dr.Ent{z706, Dr.Node.tail{z747, z748, z749}, Dr.Sort.any{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.tail{+z747, +z748, +z749}, Dr.Sort.free{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.tail{z747, z748, z749}, t), Dr.Node.rest(Dr.Node.tail{z747, z748, z749}), Dr.Ent{z706, Dr.Node.tail{z747, z748, z749}, Dr.Sort.free{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.tail{+z747, +z748, +z749}, Dr.Sort.data{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.tail{z747, z748, z749}, t), Dr.Node.rest(Dr.Node.tail{z747, z748, z749}), Dr.Ent{z706, Dr.Node.tail{z747, z748, z749}, Dr.Sort.data{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.tail{+z747, +z748, +z749}, Dr.Sort.num{+z750}, +z709}}:
      ok.St.case.num.at(code_limit, z750, s, z704, Dr.Ent{z706, Dr.Node.tail{z747, z748, z749}, Dr.Sort.num{z750}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.open{+z751}, Dr.Sort.any{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.open{z751}, t), Dr.Node.rest(Dr.Node.open{z751}), Dr.Ent{z706, Dr.Node.open{z751}, Dr.Sort.any{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.open{+z751}, Dr.Sort.free{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.open{z751}, t), Dr.Node.rest(Dr.Node.open{z751}), Dr.Ent{z706, Dr.Node.open{z751}, Dr.Sort.free{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.open{+z751}, Dr.Sort.data{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.open{z751}, t), Dr.Node.rest(Dr.Node.open{z751}), Dr.Ent{z706, Dr.Node.open{z751}, Dr.Sort.data{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.open{+z751}, Dr.Sort.num{+z752}, +z709}}:
      ok.St.case.num.at(code_limit, z752, s, z704, Dr.Ent{z706, Dr.Node.open{z751}, Dr.Sort.num{z752}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.prim{+z753, +z754, +z755}, Dr.Sort.any{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.prim{z753, z754, z755}, t), Dr.Node.rest(Dr.Node.prim{z753, z754, z755}), Dr.Ent{z706, Dr.Node.prim{z753, z754, z755}, Dr.Sort.any{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.prim{+z753, +z754, +z755}, Dr.Sort.free{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.prim{z753, z754, z755}, t), Dr.Node.rest(Dr.Node.prim{z753, z754, z755}), Dr.Ent{z706, Dr.Node.prim{z753, z754, z755}, Dr.Sort.free{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.prim{+z753, +z754, +z755}, Dr.Sort.data{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.prim{z753, z754, z755}, t), Dr.Node.rest(Dr.Node.prim{z753, z754, z755}), Dr.Ent{z706, Dr.Node.prim{z753, z754, z755}, Dr.Sort.data{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.prim{+z753, +z754, +z755}, Dr.Sort.num{+z756}, +z709}}:
      ok.St.case.num.at(code_limit, z756, s, z704, Dr.Ent{z706, Dr.Node.prim{z753, z754, z755}, Dr.Sort.num{z756}, z709}, t, m)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.pick{+z757, +z758, +z759, +z760, +z761}, Dr.Sort.any{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.pick{z757, z758, z759, z760, z761}, t), Dr.Node.rest(Dr.Node.pick{z757, z758, z759, z760, z761}), Dr.Ent{z706, Dr.Node.pick{z757, z758, z759, z760, z761}, Dr.Sort.any{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.pick{+z757, +z758, +z759, +z760, +z761}, Dr.Sort.free{}, +z709}}:
      ok.St.case.other.at(code_limit, hold_limit, Dr.Node.label(Dr.Node.pick{z757, z758, z759, z760, z761}, t), Dr.Node.rest(Dr.Node.pick{z757, z758, z759, z760, z761}), Dr.Ent{z706, Dr.Node.pick{z757, z758, z759, z760, z761}, Dr.Sort.free{}, z709}, s, z704, k, r, h, m, e, t)
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.pick{+z757, +z758, +z759, +z760, +z761}, Dr.Sort.data{}, +z709}}:
      ok.St.emit.at(code_limit, s, u => Dr.St.build.num([z758, z759], s, z => Dr.St.case.pick.got(Dr.Tab.atoms(t, [z758, z759]), z757, z760, z761, s, z704, Dr.Ent{z706, Dr.Node.pick{z757, z758, z759, z760, z761}, Dr.Sort.data{}, z709}, m)), ok.St.build.num([z758, z759], s, z => Dr.St.case.pick.got(Dr.Tab.atoms(t, [z758, z759]), z757, z760, z761, s, z704, Dr.Ent{z706, Dr.Node.pick{z757, z758, z759, z760, z761}, Dr.Sort.data{}, z709}, m), ok.St.case.pick.got(Dr.Tab.atoms(t, [z758, z759]), z757, z760, z761, s, z704, Dr.Ent{z706, Dr.Node.pick{z757, z758, z759, z760, z761}, Dr.Sort.data{}, z709}, m)))
    case Dr.Look.nam{+z704, Dr.Ent{+z706, Dr.Node.pick{+z757, +z758, +z759, +z760, +z761}, Dr.Sort.num{+z762}, +z709}}:
      ok.St.case.num.at(code_limit, z762, s, z704, Dr.Ent{z706, Dr.Node.pick{z757, z758, z759, z760, z761}, Dr.Sort.num{z762}, z709}, t, m)
    case Dr.Look.con{+z763, +z764}:
      Unit{}

def ok.St.case.at(+code_limit: Nat, +hold_limit: Nat, +few: Bool, +s: Dr.St, +x: Dr.Sym, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.case.at(code_limit, hold_limit, few, s, x, k, r, h, m, e)):
  match few:
    case True{}:
      ok.St.case.of.at(code_limit, hold_limit, Dr.Tab.look(Dr.St.tab(s), x), s, k, r, h, m, e, Dr.St.tab(s))
    case False{}:
      Unit{}

def ok.St.rfl.at(+code_limit: Nat, +l: Dr.Look, +s: Dr.St, +c: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.rfl.at(code_limit, l, s, c, e)):
  match l:
    case Dr.Look.imm{Fl.Val.lab{+z794}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.rfl{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.opq{}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.tup{+z795, +z796, +z797}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.ctor{+z798, +z799}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.nat{+z800}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.u32{+z801}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.word{+z802, +z803}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.odd{+z804}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.fun{+z805, +z806}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.exp{+z807, +z808}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.nil{}}:
      ok.Act.stuck()
    case Dr.Look.imm{Fl.Val.con{+z809, +z810}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.any{}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.tup{+z817, +z818, +z819}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.row{+z820}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.ctor{+z821, +z822}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.norm{+z823}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.view{+z824, +z825}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.two{+z826, +z827, +z828}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.fun{+z829, +z830, +z831}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.pap{+z832, +z833, +z834}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.exp{+z835, +z836}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.part{+z837, +z838, +z839}, +z815, +z816}}:
      Unit{}
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.rest{+z840, +z841}, +z815, +z816}}:
      Unit{}
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.tail{+z842, +z843, +z844}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.open{+z845}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.prim{+z846, +z847, +z848}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{None{}, Dr.Node.pick{+z849, +z850, +z851, +z852, +z853}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.any{}, +z815, +z816}}:
      ok.St.emit.at(code_limit, s, u => Dr.Act.bind{Dr.Bind.rfl{z854}, Dr.St.go(s, c, e, Dr.Tab.set(Dr.St.tab(s), z811, Dr.Ent.known(Dr.Ent{Some{z854}, Dr.Node.any{}, z815, z816}, Fl.Val.rfl{})))}, Unit{})
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.tup{+z855, +z856, +z857}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.row{+z858}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.ctor{+z859, +z860}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.norm{+z861}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.view{+z862, +z863}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.two{+z864, +z865, +z866}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.fun{+z867, +z868, +z869}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.pap{+z870, +z871, +z872}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.exp{+z873, +z874}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.part{+z875, +z876, +z877}, +z815, +z816}}:
      Unit{}
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.rest{+z878, +z879}, +z815, +z816}}:
      Unit{}
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.tail{+z880, +z881, +z882}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.open{+z883}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.prim{+z884, +z885, +z886}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.nam{+z811, Dr.Ent{Some{+z854}, Dr.Node.pick{+z887, +z888, +z889, +z890, +z891}, +z815, +z816}}:
      ok.Act.stuck()
    case Dr.Look.con{+z892, +z893}:
      Unit{}

def ok.St.min.of(~limits: Cfg.Limits, m: Maybe<Bk.Term>, +s: Dr.St) -> Good(Dr.St.min.of(~limits, m, s)):
  match m:
    case None{}:
      ok.Act.stuck()
    case Some{Bk.Term.Var{z942}}:
      ok.Act.stuck()
    case Some{Bk.Term.Ref{z943}}:
      ok.Act.stuck()
    case Some{Bk.Term.Ann{z944, z945}}:
      ok.Act.stuck()
    case Some{Bk.Term.Let{z946, z947, z948}}:
      ok.Act.stuck()
    case Some{Bk.Term.Typ{z949}}:
      ok.Act.stuck()
    case Some{Bk.Term.Min{z950, z951}}:
      ok.Act.stuck()
    case Some{Bk.Term.All{z952, z953, z954}}:
      ok.Act.stuck()
    case Some{Bk.Term.Lam{z955, z956}}:
      ok.Act.stuck()
    case Some{Bk.Term.App{z957, z958, z959}}:
      ok.Act.stuck()
    case Some{Bk.Term.Sig{z960, z961, z962}}:
      ok.Act.stuck()
    case Some{Bk.Term.Tup{z963, z964, z965}}:
      ok.Act.stuck()
    case Some{Bk.Term.Prj{z966}}:
      ok.Act.stuck()
    case Some{Bk.Term.Enu{z967}}:
      ok.Act.stuck()
    case Some{Bk.Term.Lab{z968}}:
      ok.St.ret(~limits, Dr.St.moved(s), Dr.Sym.lab(z968))
    case Some{Bk.Term.Mat{z969, z970, z971}}:
      ok.Act.stuck()
    case Some{Bk.Term.Efq{}}:
      ok.Act.stuck()
    case Some{Bk.Term.Eql{z972, z973, z974}}:
      ok.Act.stuck()
    case Some{Bk.Term.Rfl{}}:
      ok.Act.stuck()
    case Some{Bk.Term.Rwt{z975, z976, z977}}:
      ok.Act.stuck()

def ok.St.min(~limits: Cfg.Limits, +a: Dr.Look, +b: Dr.Look, +s: Dr.St, +x: Dr.Sym, +y: Dr.Sym) -> Good(Dr.St.min(~limits, a, b, s, x, y)):
  match a b:
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.lab{+z899}}:
      ok.St.min.of(~limits, El.Eval.meet(Bk.Term.Lab{z897}, Bk.Term.Lab{z899}), s)
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.rfl{}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.opq{}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.tup{+z900, +z901, +z902}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.ctor{+z903, +z904}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.nat{+z905}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.u32{+z906}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.word{+z907, +z908}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.odd{+z909}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.fun{+z910, +z911}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.exp{+z912, +z913}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.nil{}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.imm{Fl.Val.con{+z914, +z915}}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.nam{+z916, +z917}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.lab{+z897}} Dr.Look.con{+z918, +z919}:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.rfl{}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.opq{}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.tup{+z920, +z921, +z922}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.ctor{+z923, +z924}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.nat{+z925}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.u32{+z926}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.word{+z927, +z928}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.odd{+z929}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.fun{+z930, +z931}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.exp{+z932, +z933}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.nil{}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.imm{Fl.Val.con{+z934, +z935}} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.nam{+z936, +z937} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})
    case Dr.Look.con{+z938, +z939} +b:
      ok.St.tail.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), s, True{}, [x, y], Dr.Fin.min{})

def ok.St.cut.at(+code_limit: Nat, +sh: Bool, +s: Dr.St) -> Good(Dr.St.cut.at(code_limit, sh, s)):
  match sh:
    case True{}:
      ok.St.memo.at(code_limit, s)
    case False{}:
      Unit{}

def ok.St.more(+p: Dr.Sym, +s: Dr.St, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Dr.Sym>) -> Good(Dr.St.more(p, s, h, m, e)):
  match p:
    case Dr.Sym.nam{+z980}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.lab{+z982}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.rfl{}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.opq{}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.tup{+z983, +z984, +z985}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.ctor{+z986, +z987}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.nat{+z988}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.u32{+z989}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.word{+z990, +z991}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.odd{+z992}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.fun{+z993, +z994}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.exp{+z995, +z996}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.nil{}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.con{+z997, +z998}}:
      Unit{}
    case Dr.Sym.con{+z999, +z1000}:
      Unit{}

def ok.St.code(~limits: Cfg.Limits, +c: Cd.Code, +cx: Dr.Ctx, +s: Dr.St, +e: List<&2, Dr.Sym>) -> Good(Dr.St.code(~limits, c, cx, s, e)):
  match c:
    case Cd.Code.ret{+z26}:
      ok.St.ret(~limits, Dr.St.moved(s), Dr.Atom.sym(e, z26))
    case Cd.Code.lit{+z27}:
      Unit{}
    case Cd.Code.eval{+z28}:
      ok.St.eval(~limits, s, Dr.Atom.sym(e, z28))
    case Cd.Code.app{+z29, +z30, +z31}:
      ok.St.call(~limits, cx, Dr.St.as(Dr.St.moved(s), Dr.Run.app{z29, Dr.Atom.sym(e, z30), Dr.Atom.sym(e, z31)}), z29, Dr.Atom.sym(e, z30), Dr.Atom.sym(e, z31))
    case Cd.Code.apply{+z32, +z33, +z34}:
      ok.St.apply(~limits, cx, Dr.St.moved(s), z32, Dr.Atom.sym(e, z33), Dr.Atom.sym(e, z34))
    case Cd.Code.call{+z35, +z36}:
      ok.St.args.as(~limits, cx, Dr.St.moved(s), z35, Dr.Syms.list(Dr.Atom.syms(e, z36)))
    case Cd.Code.jump{+z37}:
      ok.St.jump(~limits, cx, s, z37)
    case Cd.Code.push{+z38, +z39, +z40}:
      Unit{}
    case Cd.Code.tup{Bk.Quan.Q0{}, +z42, +z43, +z44}:
      Unit{}
    case Cd.Code.tup{Bk.Quan.Q1{}, +z42, +z43, +z44}:
      ok.St.tup(~limits, Dr.Pair.whole(Dr.Tab.look(Dr.St.tab(s), Dr.Atom.sym(e, z42)), Dr.Atom.sym(e, z43)), s, z42, z43, z44, e)
    case Cd.Code.tup{Bk.Quan.Q2{}, +z42, +z43, +z44}:
      Unit{}
    case Cd.Code.con{+z45, +z46, +z47}:
      Unit{}
    case Cd.Code.clo{+z48, +z49, +z50, +z51}:
      Unit{}
    case Cd.Code.exp{+z52, +z53, +z54}:
      Unit{}
    case Cd.Code.pap{+z55, +z56, +z57, +z58}:
      Unit{}
    case Cd.Code.open{+z59, +z60}:
      ok.St.open(Dr.Atom.sym(e, z59), s, z60, e)
    case Cd.Code.split{+z61, +z62, +z63}:
      ok.St.split.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Look.parts(Dr.Tab.look(Dr.St.tab(s), Dr.Atom.sym(e, z62)), Dr.St.tab(s)), s, z61, z63, e)
    case Cd.Code.unpair{+z64, +z65}:
      ok.St.unpair.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Look.parts(Dr.Tab.look(Dr.St.tab(s), Dr.Atom.sym(e, z64)), Dr.St.tab(s)), s, z65, e)
    case Cd.Code.data{+z66, +z67}:
      ok.St.data.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), Dr.St.tab(s), [Dr.Atom.sym(e, z66)]), s, Dr.Atom.sym(e, z66), z67, e)
    case Cd.Code.mat{+z68, +z69, +z70, +z71}:
      ok.St.mat.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Tab.look(Dr.St.tab(s), Dr.Atom.sym(e, z68)), s, z69, z70, z71, e)
    case Cd.Code.case{+z72, +z73, +z74, +z75, +z76}:
      ok.Act.or(Dr.St.select.at(Cfg.limit(~Dr.Arm.steps(limits)), Dr.Tab.look(Dr.St.tab(s), Dr.Atom.sym(e, z72)), cx, s, Cd.Code.case{z72, z73, z74, z75, z76}, e), u => Dr.St.case.at(Cfg.limit(~Dr.Code.limit(limits)), Cfg.limit(~Dr.Hold.limit(limits)), Nat.is_lt(z74, 16n), s, Dr.Atom.sym(e, z72), z73, z74, z75, z76, e), ok.St.select.at(Cfg.limit(~Dr.Arm.steps(limits)), Dr.Tab.look(Dr.St.tab(s), Dr.Atom.sym(e, z72)), cx, s, Cd.Code.case{z72, z73, z74, z75, z76}, e), ok.St.case.at(Cfg.limit(~Dr.Code.limit(limits)), Cfg.limit(~Dr.Hold.limit(limits)), Nat.is_lt(z74, 16n), s, Dr.Atom.sym(e, z72), z73, z74, z75, z76, e))
    case Cd.Code.rfl{+z77, +z78}:
      ok.St.rfl.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Tab.look(Dr.St.tab(s), Dr.Atom.sym(e, z77)), s, z78, e)
    case Cd.Code.min{+z79, +z80}:
      ok.St.min(~limits, Dr.Tab.look(Dr.St.tab(s), Dr.Atom.sym(e, z79)), Dr.Tab.look(Dr.St.tab(s), Dr.Atom.sym(e, z80)), s, Dr.Atom.sym(e, z79), Dr.Atom.sym(e, z80))
    case Cd.Code.cut{+z81, +z82}:
      ok.St.cut.at(Cfg.limit(~Dr.Code.limit(limits)), Dr.Mode.is_shared(Dr.St.mode(s)), Dr.St.go(s, z82, Dr.Atom.syms(e, z81), Dr.St.tab(s)))
    case Cd.Code.more{+z83, +z84, +z85}:
      ok.St.more(Dr.Atom.sym(e, z83), s, z84, z85, e)
    case Cd.Code.stuck{}:
      ok.Act.stuck()

def ok.St.run(~limits: Cfg.Limits, +r: Dr.Run, +cx: Dr.Ctx, +s: Dr.St) -> Good(Dr.St.run(~limits, r, cx, s)):
  match r:
    case Dr.Run.code{+z17, +z18}:
      ok.St.code(~limits, z17, cx, s, z18)
    case Dr.Run.val{+z19}:
      ok.St.ret(~limits, s, z19)
    case Dr.Run.app{+z20, +z21, +z22}:
      ok.St.call(~limits, cx, s, z20, z21, z22)
    case Dr.Run.args{+z23, +z24}:
      ok.St.args(~limits, cx, s, z23, z24)

def ok.St.built(+s: Dr.St, +t: Dr.Tab, +i: Nat, +nd: Dr.Node, +o: Fl.Op) -> Good(Dr.St.built(s, t, i, nd, o)):
  Unit{}

def ok.St.build.got(+g: Dr.Got, +s: Dr.St, +i: Nat, +nd: Dr.Node, mk: List<&2, Fl.Atom> -> Fl.Op) -> Good(Dr.St.build.got(g, s, i, nd, mk)):
  match g:
    case Dr.Got.ok{+z1058}:
      ok.St.built(s, Dr.St.tab(s), i, nd, mk(z1058))
    case Dr.Got.miss{+z1059}:
      Unit{}
    case Dr.Got.no{}:
      Unit{}

def ok.Made.hold(+m: Dr.Made, +s: Dr.St, +i: Nat, +nd: Dr.Node) -> Good(Dr.Made.hold(m, s, i, nd)):
  match m:
    case Dr.Made.ok{+z1061, +z1062}:
      Unit{}
    case Dr.Made.miss{+z1063, +z1064}:
      Unit{}
    case Dr.Made.no{}:
      Unit{}

def ok.St.build.pap.at(+abs_fuel: Nat, +abs_limit: Nat, +xs: Maybe<&2, List<&2, Dr.Sym>>, +s: Dr.St, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +p: Dr.Sym) -> Good(Dr.St.build.pap.at(abs_fuel, abs_limit, xs, s, i, k, d, p)):
  match xs:
    case None{}:
      ok.Made.hold(Dr.Pap.tpl.at(abs_fuel, abs_limit, Dr.St.tab(s), k, d, p), s, i, Dr.Node.pap{k, d, p})
    case Some{+z1066}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), z1066), s, i, Dr.Node.pap{k, d, p}, as => Fl.Op.fun{Nt.Fn.value(k, List.length(&2, Dr.Sym, z1066)), as})

def ok.St.build.part(+g: Dr.Got, +s: Dr.St, +i: Nat, +fst: Bool, +j: Maybe<&2, Nat>) -> Good(Dr.St.build.part(g, s, i, fst, j)):
  match g:
    case Dr.Got.ok{Nil{}}:
      Unit{}
    case Dr.Got.ok{Con{+z1069, +z1070}}:
      Unit{}
    case Dr.Got.miss{+z1071}:
      Unit{}
    case Dr.Got.no{}:
      Unit{}

def ok.St.build.at(+abs_fuel: Nat, +abs_limit: Nat, +e: Dr.Ent, +cx: Dr.Ctx, +s: Dr.St, +i: Nat) -> Good(Dr.St.build.at(abs_fuel, abs_limit, e, cx, s, i)):
  match e:
    case Dr.Ent{None{}, Dr.Node.any{}, +z1004, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.tup{+z1006, +z1007, +z1008}, Dr.Sort.any{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1007, z1008]), s, i, Dr.Node.tup{z1006, z1007, z1008}, as => Dr.Tup.op(z1006, as))
    case Dr.Ent{None{}, Dr.Node.tup{+z1006, +z1007, +z1008}, Dr.Sort.free{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1007, z1008]), s, i, Dr.Node.tup{z1006, z1007, z1008}, as => Dr.Tup.op(z1006, as))
    case Dr.Ent{None{}, Dr.Node.tup{+z1006, +z1007, +z1008}, Dr.Sort.data{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1007, z1008]), s, i, Dr.Node.tup{z1006, z1007, z1008}, as => Dr.Tup.op(z1006, as))
    case Dr.Ent{None{}, Dr.Node.tup{+z1006, +z1007, +z1008}, Dr.Sort.num{+z1009}, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.row{Nil{}}, +z1004, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.row{Con{+z1011, +z1012}}, +z1004, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Nil{}}, Dr.Sort.any{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Nil{}), s, i, Dr.Node.ctor{z1013, Nil{}}, bs => Fl.Op.ctor{z1013, bs})
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Nil{}}, Dr.Sort.free{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Nil{}), s, i, Dr.Node.ctor{z1013, Nil{}}, bs => Fl.Op.ctor{z1013, bs})
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Nil{}}, Dr.Sort.data{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Nil{}), s, i, Dr.Node.ctor{z1013, Nil{}}, bs => Fl.Op.ctor{z1013, bs})
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Nil{}}, Dr.Sort.num{+z1015}, +z1005}:
      ok.St.build.if(Dr.Sort.is_eq(Dr.Sort.num{z1015}, Dr.Ctor.sort(Nt.Special.of(z1013), Nil{}, Dr.St.tab(s))), u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Nil{}), s, i, Dr.Node.ctor{z1013, Nil{}}, bs => Fl.Op.ctor{z1013, bs}), ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Nil{}), s, i, Dr.Node.ctor{z1013, Nil{}}, bs => Fl.Op.ctor{z1013, bs}))
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Con{+z1016, Nil{}}}, Dr.Sort.any{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Nil{}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Nil{}}}, bs => Fl.Op.ctor{z1013, bs})
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Con{+z1016, Nil{}}}, Dr.Sort.free{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Nil{}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Nil{}}}, bs => Fl.Op.ctor{z1013, bs})
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Con{+z1016, Nil{}}}, Dr.Sort.data{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Nil{}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Nil{}}}, bs => Fl.Op.ctor{z1013, bs})
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Con{+z1016, Nil{}}}, Dr.Sort.num{Nt.Num.nat{}}, +z1005}:
      ok.St.build.num([z1016], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1016]), s, i, Dr.Node.ctor{z1013, [z1016]}, bs => Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, bs})), ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1016]), s, i, Dr.Node.ctor{z1013, [z1016]}, bs => Dr.Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, bs})))
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Con{+z1016, Nil{}}}, Dr.Sort.num{Nt.Num.u32{}}, +z1005}:
      ok.St.build.if(Dr.Sort.is_eq(Dr.Sort.num{Nt.Num.u32{}}, Dr.Ctor.sort(Nt.Special.of(z1013), Con{z1016, Nil{}}, Dr.St.tab(s))), u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Nil{}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Nil{}}}, bs => Fl.Op.ctor{z1013, bs}), ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Nil{}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Nil{}}}, bs => Fl.Op.ctor{z1013, bs}))
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Con{+z1016, Nil{}}}, Dr.Sort.num{Nt.Num.word{+z1019}}, +z1005}:
      ok.St.build.if(Dr.Sort.is_eq(Dr.Sort.num{Nt.Num.word{z1019}}, Dr.Ctor.sort(Nt.Special.of(z1013), Con{z1016, Nil{}}, Dr.St.tab(s))), u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Nil{}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Nil{}}}, bs => Fl.Op.ctor{z1013, bs}), ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Nil{}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Nil{}}}, bs => Fl.Op.ctor{z1013, bs}))
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Con{+z1016, Con{+z1020, +z1021}}}, Dr.Sort.any{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Con{z1020, z1021}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Con{z1020, z1021}}}, bs => Fl.Op.ctor{z1013, bs})
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Con{+z1016, Con{+z1020, +z1021}}}, Dr.Sort.free{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Con{z1020, z1021}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Con{z1020, z1021}}}, bs => Fl.Op.ctor{z1013, bs})
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Con{+z1016, Con{+z1020, +z1021}}}, Dr.Sort.data{}, +z1005}:
      ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Con{z1020, z1021}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Con{z1020, z1021}}}, bs => Fl.Op.ctor{z1013, bs})
    case Dr.Ent{None{}, Dr.Node.ctor{+z1013, Con{+z1016, Con{+z1020, +z1021}}}, Dr.Sort.num{+z1022}, +z1005}:
      ok.St.build.if(Dr.Sort.is_eq(Dr.Sort.num{z1022}, Dr.Ctor.sort(Nt.Special.of(z1013), Con{z1016, Con{z1020, z1021}}, Dr.St.tab(s))), u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Con{z1020, z1021}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Con{z1020, z1021}}}, bs => Fl.Op.ctor{z1013, bs}), ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), Con{z1016, Con{z1020, z1021}}), s, i, Dr.Node.ctor{z1013, Con{z1016, Con{z1020, z1021}}}, bs => Fl.Op.ctor{z1013, bs}))
    case Dr.Ent{None{}, Dr.Node.norm{+z1023}, +z1004, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.view{+z1024, +z1025}, +z1004, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.two{+z1026, +z1027, +z1028}, +z1004, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.fun{+z1029, +z1030, +z1031}, +z1004, +z1005}:
      ok.Made.hold(Dr.Fun.tpl.at(abs_fuel, abs_limit, Dr.St.tab(s), z1029, z1030, z1031), s, i, Dr.Node.fun{z1029, z1030, z1031})
    case Dr.Ent{None{}, Dr.Node.pap{+z1032, +z1033, +z1034}, +z1004, +z1005}:
      ok.St.build.pap.at(abs_fuel, abs_limit, Dr.Args.prefix(Fc.Info.args(Dr.Ctx.info(cx, z1032)), z1033, z1034), s, i, z1032, z1033, z1034)
    case Dr.Ent{None{}, Dr.Node.exp{+z1035, +z1036}, +z1004, +z1005}:
      ok.Made.hold(Dr.Exp.tpl.at(abs_fuel, abs_limit, Dr.St.tab(s), z1035, z1036), s, i, Dr.Node.exp{z1035, z1036})
    case Dr.Ent{None{}, Dr.Node.part{+z1037, +z1038, +z1039}, +z1004, +z1005}:
      ok.St.build.part(Dr.Tab.atoms(Dr.St.tab(s), [z1037]), s, i, z1038, z1039)
    case Dr.Ent{None{}, Dr.Node.rest{+z1040, +z1041}, +z1004, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.tail{+z1042, +z1043, +z1044}, +z1004, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.open{+z1045}, +z1004, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.prim{+z1046, +z1047, +z1048}, Dr.Sort.any{}, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.prim{+z1046, +z1047, +z1048}, Dr.Sort.free{}, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.prim{+z1046, +z1047, +z1048}, Dr.Sort.data{}, +z1005}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.prim{+z1046, +z1047, +z1048}, Dr.Sort.num{+z1049}, +z1005}:
      ok.St.build.num([z1047, z1048], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1047, z1048]), s, i, Dr.Node.prim{z1046, z1047, z1048}, bs => Dr.Prim.op(z1046, bs)), ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1047, z1048]), s, i, Dr.Node.prim{z1046, z1047, z1048}, bs => Dr.Prim.op(z1046, bs)))
    case Dr.Ent{None{}, Dr.Node.pick{+z1050, +z1051, +z1052, +z1053, +z1054}, Dr.Sort.any{}, +z1005}:
      ok.St.build.num([z1051, z1052], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1051, z1052, z1053, z1054]), s, i, Dr.Node.pick{z1050, z1051, z1052, z1053, z1054}, bs => Dr.Pick.op(z1050, bs)), ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1051, z1052, z1053, z1054]), s, i, Dr.Node.pick{z1050, z1051, z1052, z1053, z1054}, bs => Dr.Pick.op(z1050, bs)))
    case Dr.Ent{None{}, Dr.Node.pick{+z1050, +z1051, +z1052, +z1053, +z1054}, Dr.Sort.free{}, +z1005}:
      ok.St.build.num([z1051, z1052], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1051, z1052, z1053, z1054]), s, i, Dr.Node.pick{z1050, z1051, z1052, z1053, z1054}, bs => Dr.Pick.op(z1050, bs)), ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1051, z1052, z1053, z1054]), s, i, Dr.Node.pick{z1050, z1051, z1052, z1053, z1054}, bs => Dr.Pick.op(z1050, bs)))
    case Dr.Ent{None{}, Dr.Node.pick{+z1050, +z1051, +z1052, +z1053, +z1054}, Dr.Sort.data{}, +z1005}:
      ok.St.build.num([z1051, z1052], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1051, z1052, z1053, z1054]), s, i, Dr.Node.pick{z1050, z1051, z1052, z1053, z1054}, bs => Dr.Pick.op(z1050, bs)), ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1051, z1052, z1053, z1054]), s, i, Dr.Node.pick{z1050, z1051, z1052, z1053, z1054}, bs => Dr.Pick.op(z1050, bs)))
    case Dr.Ent{None{}, Dr.Node.pick{+z1050, +z1051, +z1052, +z1053, +z1054}, Dr.Sort.num{+z1055}, +z1005}:
      ok.St.build.num([z1051, z1052, z1053, z1054], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1051, z1052, z1053, z1054]), s, i, Dr.Node.pick{z1050, z1051, z1052, z1053, z1054}, bs => Dr.Pick.op(z1050, bs)), ok.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [z1051, z1052, z1053, z1054]), s, i, Dr.Node.pick{z1050, z1051, z1052, z1053, z1054}, bs => Dr.Pick.op(z1050, bs)))
    case Dr.Ent{Some{+z1056}, +z1003, +z1004, +z1005}:
      Unit{}

def ok.St.do(~limits: Cfg.Limits, +cx: Dr.Ctx, +s: Dr.St) -> Good(Dr.St.do(~limits, cx, s)):
  match s:
    case Dr.St{+z3, +z4, +z5, Dr.Mode{Nil{}, +z8, +z9, +z10, +z11, +z12, +z13}}:
      ok.St.run(~limits, z3, cx, Dr.St{z3, z4, z5, Dr.Mode{Nil{}, z8, z9, z10, z11, z12, z13}})
    case Dr.St{+z3, +z4, +z5, Dr.Mode{Con{+z14, +z15}, +z8, +z9, +z10, +z11, +z12, +z13}}:
      ok.St.build.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Dr.Tab.at(z5, z14), cx, Dr.St{z3, z4, z5, Dr.Mode{Con{z14, z15}, z8, z9, z10, z11, z12, z13}}, z14)

def ok.St.goto.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +s: Dr.St, +h: Dr.Tpl, +as: List<&2, Fl.Atom>) -> Good.may(Dr.St.goto.at(abs_fuel, abs_limit, frs_room, s, h, as)):
  ok.Act.if(Dr.St.keeps(abs_fuel, abs_limit, s, h, as), u => Dr.St.push(abs_fuel, abs_limit, frs_room, s, Dr.St.goes(s), Dr.Frs.older.at(frs_room, Dr.St.frames(s)), Dr.End.goto{h, as}), ok.St.push(abs_fuel, abs_limit, frs_room, s, Dr.St.goes(s), Dr.Frs.older.at(frs_room, Dr.St.frames(s)), Dr.End.goto{h, as}, Unit{}))

def ok.St.box.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +s: Dr.St) -> Good.may(Dr.St.box.at(abs_fuel, abs_limit, frs_room, s)):
  ok.St.box.of.at(abs_fuel, abs_limit, frs_room, Dr.Frs.count(Dr.St.frames(s), False{}, Nat.sub(frs_room, Dr.St.weight(s))), s)

def ok.St.leave.if.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +few: Bool, +s: Dr.St, +h: Dr.Tpl, +as: List<&2, Fl.Atom>) -> Good.may(Dr.St.leave.if.at(abs_fuel, abs_limit, frs_room, few, s, h, as)):
  match few:
    case True{}:
      ok.St.goto.at(abs_fuel, abs_limit, frs_room, s, h, as)
    case False{}:
      ok.St.box.at(abs_fuel, abs_limit, frs_room, s)

def ok.St.leave.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +jump_limit: Nat, +s: Dr.St, +h: Dr.Tpl, +as: List<&2, Fl.Atom>) -> Good.may(Dr.St.leave.at(abs_fuel, abs_limit, frs_room, jump_limit, s, h, as)):
  ok.St.leave.if.at(abs_fuel, abs_limit, frs_room, Nat.is_le(List.length(&2, Fl.Atom, as), jump_limit), s, h, as)

def ok.Leave.build(+e: Dr.Ent, +a: Dr.Act, h_a: Good(a)) -> Good(Dr.Leave.build(e, a)):
  match e:
    case Dr.Ent{None{}, Dr.Node.any{}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.tup{+z1083, +z1084, +z1085}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.row{+z1086}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.ctor{+z1087, +z1088}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.norm{+z1089}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.view{+z1090, +z1091}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.two{+z1092, +z1093, +z1094}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.fun{+z1095, +z1096, +z1097}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.pap{+z1098, +z1099, +z1100}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.exp{+z1101, +z1102}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.part{+z1103, +z1104, +z1105}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.rest{+z1106, +z1107}, +z1081, +z1082}:
      h_a
    case Dr.Ent{None{}, Dr.Node.tail{+z1108, +z1109, +z1110}, +z1081, +z1082}:
      h_a
    case Dr.Ent{None{}, Dr.Node.open{+z1111}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.prim{+z1112, +z1113, +z1114}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{None{}, Dr.Node.pick{+z1115, +z1116, +z1117, +z1118, +z1119}, +z1081, +z1082}:
      ok.Leave.step(a, h_a)
    case Dr.Ent{Some{+z1120}, +z1080, +z1081, +z1082}:
      h_a

def ok.St.leave.made(~limits: Cfg.Limits, +m: Dr.Made, +cx: Dr.Ctx, +s: Dr.St) -> Good(Dr.St.leave.made(~limits, m, cx, s)):
  match m:
    case Dr.Made.ok{+z1073, +z1074}:
      ok.Leave.or(Dr.St.leave.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Cfg.limit(~Dr.Jump.limit(limits)), s, z1073, z1074), u => Dr.St.do(~limits, cx, s), ok.St.leave.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Cfg.limit(~Dr.Jump.limit(limits)), s, z1073, z1074), ok.St.do(~limits, cx, s))
    case Dr.Made.miss{+z1075, +z1076}:
      ok.Leave.build(Dr.Tab.at(Dr.St.tab(s), z1075), Dr.St.build.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Dr.Tab.at(Dr.St.tab(s), z1075), cx, Dr.St.task(s, z1075), z1075), ok.St.build.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Dr.Tab.at(Dr.St.tab(s), z1075), cx, Dr.St.task(s, z1075), z1075))
    case Dr.Made.no{}:
      Unit{}

def ok.St.act.if(~limits: Cfg.Limits, +small: Bool, +cx: Dr.Ctx, +s: Dr.St) -> Good(Dr.St.act.if(~limits, small, cx, s)):
  match small:
    case True{}:
      ok.St.do(~limits, cx, s)
    case False{}:
      ok.St.leave.made(~limits, Dr.St.made.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Dr.St.topped.at(Cfg.limit(~Dr.Frs.room(limits)), s)), cx, s)

def ok.St.act(~limits: Cfg.Limits, +cx: Dr.Ctx, +s: Dr.St) -> Good(Dr.St.act(~limits, cx, s)):
  ok.St.act.if(~limits, Dr.Bool.any(Nat.is_lt(Dr.Tab.vals(Dr.St.tab(s)), Cfg.limit(~Dr.Block.limit(limits))), u => Bool.not(Dr.St.can_leave(s))), cx, s)

def ok.World.act(~limits: Cfg.Limits, +w: Maybe<&2, Dr.World>, +cx: Dr.Ctx, +s: Dr.St, +w0: Dr.World) -> Acted.fine(Dr.World.act(~limits, w, cx, s, w0)):
  match w:
    case None{}:
      Unit{}
    case Some{+z1122}:
      ok.St.act(~limits, cx, s)

def ok.World.next(~limits: Cfg.Limits, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World) -> Acted.fine(Dr.World.next(~limits, cx, s, w)):
  ok.World.act(~limits, Dr.World.tick(w), cx, s, w)

def ok.Recall.go.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +copy: Bool, +s: Dr.St, +t: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World) -> Acted.fine(Dr.Recall.go.at(abs_fuel, abs_limit, frs_room, copy, s, t, as, w)):
  match copy:
    case True{}:
      Unit{}
    case False{}:
      ok.Act.or(Dr.St.goto.at(abs_fuel, abs_limit, frs_room, s, t, as), u => Dr.Act.step{Dr.St.shared(s, False{})}, ok.St.goto.at(abs_fuel, abs_limit, frs_room, s, t, as), Unit{})

def ok.Recall.hit(~limits: Cfg.Limits, +h: Dr.Hit, +s: Dr.St, +t: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World) -> Acted.fine(Dr.Recall.hit(~limits, h, s, t, as, w)):
  match h:
    case Dr.Hit.none{}:
      Unit{}
    case Dr.Hit.open{}:
      ok.Recall.go.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Recall.copies.at(Cfg.limit(~Dr.Frs.room(limits)), Cfg.limit(~Dr.Recall.reserve(limits)), s, w), s, t, as, w)
    case Dr.Hit.at{+z1131}:
      ok.Recall.go.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Recall.copies.at(Cfg.limit(~Dr.Frs.room(limits)), Cfg.limit(~Dr.Recall.reserve(limits)), s, w), s, t, as, w)

def ok.Recall.boxes.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +copy: Bool, +s: Dr.St, +w: Dr.World) -> Acted.fine(Dr.Recall.boxes.at(abs_fuel, abs_limit, frs_room, copy, s, w)):
  match copy:
    case True{}:
      Unit{}
    case False{}:
      ok.Act.or(Dr.St.box.at(abs_fuel, abs_limit, frs_room, s), u => Dr.Act.step{Dr.St.shared(s, False{})}, ok.St.box.at(abs_fuel, abs_limit, frs_room, s), Unit{})

def ok.Recall.box(~limits: Cfg.Limits, +h: Dr.Hit, +s: Dr.St, +t: Dr.Tpl, +w: Dr.World) -> Acted.fine(Dr.Recall.box(~limits, h, s, t, w)):
  match h:
    case Dr.Hit.none{}:
      Unit{}
    case Dr.Hit.open{}:
      ok.Recall.boxes.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Recall.copies.at(Cfg.limit(~Dr.Frs.room(limits)), Cfg.limit(~Dr.Recall.reserve(limits)), s, w), s, w)
    case Dr.Hit.at{+z1134}:
      ok.Recall.boxes.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Frs.room(limits)), Dr.Recall.copies.at(Cfg.limit(~Dr.Frs.room(limits)), Cfg.limit(~Dr.Recall.reserve(limits)), s, w), s, w)

def ok.Recall.if(~limits: Cfg.Limits, +few: Bool, +s: Dr.St, +t: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World) -> Acted.fine(Dr.Recall.if(~limits, few, s, t, as, w)):
  match few:
    case True{}:
      ok.Recall.hit(~limits, Dr.World.find.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Read.first(limits)), w, t), s, t, as, w)
    case False{}:
      ok.Recall.box(~limits, Dr.World.find.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), Cfg.limit(~Dr.Read.first(limits)), w, t), s, t, w)

def ok.Recall.made(~limits: Cfg.Limits, +m: Dr.Made, +s: Dr.St, +w: Dr.World) -> Acted.fine(Dr.Recall.made(~limits, m, s, w)):
  match m:
    case Dr.Made.ok{+z1125, +z1126}:
      ok.Recall.if(~limits, Nat.is_le(List.length(&2, Fl.Atom, z1126), Cfg.limit(~Dr.Jump.limit(limits))), s, z1125, z1126, w)
    case Dr.Made.miss{+z1127, +z1128}:
      Unit{}
    case Dr.Made.no{}:
      Unit{}

def ok.Recall.of(~limits: Cfg.Limits, +there: Bool, +s: Dr.St, +r: Dr.St, +w: Dr.World) -> Acted.fine(Dr.Recall.of(~limits, there, s, r, w)):
  match there:
    case True{}:
      ok.Recall.made(~limits, Dr.St.made.at(Cfg.limit(~Dr.Abs.fuel(limits)), Cfg.limit(~Dr.Abs.limit(limits)), r), s, w)
    case False{}:
      Unit{}

def ok.World.recall(~limits: Cfg.Limits, +s: Dr.St, +w: Dr.World) -> Acted.fine(Dr.World.recall(~limits, s, w)):
  ok.Recall.of(~limits, Dr.World.has(w, Dr.St.hash(Dr.St.topped.at(Cfg.limit(~Dr.Frs.room(limits)), s))), s, Dr.St.topped.at(Cfg.limit(~Dr.Frs.room(limits)), s), w)
