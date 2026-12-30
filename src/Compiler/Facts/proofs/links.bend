# Facts: the walk on links
# ========================
#
# The compiler walks on the links of the defs (Links.walk of ../impl.bend), which have the names of each def. This is the
# walk on the defs (Used.walk).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../impl.bend as F
import ./used_names.bend as Un

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def rest.on(d: Bk.Def, +ks: Names()) -> {F.Def.rest(d, ks) == F.Names.join(F.Def.rest(d, Nil{}), ks) : Names()}:
  match d:
    case Bk.Def{_, +T, +v, _}:
      Un.names.prepend(T, F.Part.all{}, F.Term.names(v, F.Part.rest{}, ks), F.Term.names(v, F.Part.rest{}, Nil{}), ks,
        Un.names.on(v, F.Part.rest{}, ks), Un.names.join(T, F.Part.all{}, F.Term.names(v, F.Part.rest{}, Nil{}), ks))

# The link of a name
# ------------------

def Found() -> Data:
  Maybe<&2, F.Link>

def find.if(has: Bool, zero: Bool, -v: Maybe<&2, Bk.Def>, -lo: Maybe<&2, Bk.Def>, -hi: Maybe<&2, Bk.Def>, -a: Found(), -b: Found(), el: {a == F.Link.may(lo) : Found()}, eh: {b == F.Link.may(hi) : Found()}) ->
  {Nm.Find.if(F.Link, has, zero, F.Link.may(v), u => a, u => b) == F.Link.may(Nm.Find.if(Bk.Def, has, zero, v, u => lo, u => hi)) : Found()}:
  match has zero:
    case True{} _:
      {==}
    case False{} True{}:
      el
    case False{} False{}:
      eh

def find.links(t: Nm.Trie<Bk.Def>, +b: U32, +h: U32, +k: List<&2, Word(8n)>) -> {Nm.Trie.find(F.Link, F.Trie.links(t), b, h, k) == F.Link.may(Nm.Trie.find(Bk.Def, t, b, h, k)) : Found()}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      find.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(Bk.Def, lo, U32.shr(b), h, k), Nm.Trie.find(Bk.Def, hi, U32.shr(b), h, k),
        Nm.Trie.find(F.Link, F.Trie.links(lo), U32.shr(b), h, k), Nm.Trie.find(F.Link, F.Trie.links(hi), U32.shr(b), h, k), find.links(lo, U32.shr(b), h, k), find.links(hi, U32.shr(b), h, k))

# FACT: each name has the link of its def
def get.links(t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(F.Link, k, F.Trie.links(t)) == F.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Found()}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      find.links(Nm.Trie.node{i, j, v, lo, hi}, Nm.Name.hash(k), Nm.Name.hash(k), k)

# The walk
# --------

def Stop.at(l: F.Look) -> F.Stop:
  match l:
    case F.Look.old{}:
      F.Stop.old{}
    case F.Look.none{}:
      F.Stop.none{}
    case F.Look.new{+d}:
      F.Stop.new{d, F.Runs.of(F.Def.runs(d)), F.Def.rest(d, Nil{})}

def stop.may(m: Maybe<&2, Bk.Def>) -> {F.Stop.of(F.Link.may(m)) == Stop.at(F.Look.of(m)) : F.Stop}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, _, _}}:
      {==}

def stop.if(b: Bool, +k: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>) -> {F.Stop.if(b, k, F.Trie.links(t)) == Stop.at(F.Look.if(b, k, t)) : F.Stop}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Np.get.find(F.Link, k, F.Trie.links(t)) : {F.Stop.of(_) == Stop.at(F.Look.of(Nm.Trie.get(Bk.Def, k, t))) : F.Stop}
      %Equal.sym(Found(), Nm.Trie.get(F.Link, k, F.Trie.links(t)), F.Link.may(Nm.Trie.get(Bk.Def, k, t)), get.links(t, k)) : {F.Stop.of(_) == Stop.at(F.Look.of(Nm.Trie.get(Bk.Def, k, t))) : F.Stop}
      stop.may(Nm.Trie.get(Bk.Def, k, t))

def stop.runs(l: F.Look) -> {F.Stop.runs(Stop.at(l)) == F.Runs.of(F.Look.names(l)) : F.Runs}:
  match l:
    case F.Look.old{}:
      {==}
    case F.Look.none{}:
      {==}
    case F.Look.new{_}:
      {==}

def stop.enter(l: F.Look, +k: List<&2, Word(8n)>, w: F.Walk) -> {F.Stop.enter(Stop.at(l), k, w) == F.Walk.enter(l, k, w) : F.Walk}:
  match l w:
    case F.Look.old{} F.Walk{_, _, _, _}:
      {==}
    case F.Look.none{} F.Walk{_, _, _, _}:
      {==}
    case F.Look.new{+d} F.Walk{+s, +o, +more, +ok}:
      Equal.cong(Names(), F.Walk, l => F.Walk{Nm.Trie.set(Unit, k, Some{Unit{}}, s), o, l, ok}, F.Names.join(F.Def.rest(d, Nil{}), more), F.Def.rest(d, more), Equal.sym(Names(), F.Def.rest(d, more), F.Names.join(F.Def.rest(d, Nil{}), more), rest.on(d, more)))

def stop.leave(l: F.Look, w: F.Walk) -> {F.Stop.leave(Stop.at(l), w) == F.Walk.leave(l, w) : F.Walk}:
  match l w:
    case F.Look.old{} F.Walk{_, _, _, _}:
      {==}
    case F.Look.none{} F.Walk{_, _, _, _}:
      {==}
    case F.Look.new{_} F.Walk{_, _, _, _}:
      {==}

def go(n: Nat, ks: Names(), +t: Nm.Trie<Bk.Def>, +w: F.Walk) -> {F.Links.go(n, F.Runs.of(ks), F.Trie.links(t), w) == F.Walk.go(n, ks, t, w) : F.Walk}:
  match n ks:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n++p Con{+k, +rest}:
      +g = F.Trie.links(t)
      +l = F.Walk.look(w, k, t)
      +z = F.Walk.leave(l, F.Walk.go(p, F.Look.names(l), t, F.Walk.enter(l, k, w)))
      %Equal.sym(F.Stop, F.Stop.if(F.Walk.seen(w, k), k, g), Stop.at(l), stop.if(F.Walk.seen(w, k), k, t)) :
        {F.Links.go(1n+p, F.Runs.of(rest), g, F.Stop.leave(_, F.Links.go(p, F.Stop.runs(_), g, F.Stop.enter(_, k, w)))) == F.Walk.go(1n+p, rest, t, z) : F.Walk}
      %Equal.sym(F.Runs, F.Stop.runs(Stop.at(l)), F.Runs.of(F.Look.names(l)), stop.runs(l)) :
        {F.Links.go(1n+p, F.Runs.of(rest), g, F.Stop.leave(Stop.at(l), F.Links.go(p, _, g, F.Stop.enter(Stop.at(l), k, w)))) == F.Walk.go(1n+p, rest, t, z) : F.Walk}
      %Equal.sym(F.Walk, F.Stop.enter(Stop.at(l), k, w), F.Walk.enter(l, k, w), stop.enter(l, k, w)) :
        {F.Links.go(1n+p, F.Runs.of(rest), g, F.Stop.leave(Stop.at(l), F.Links.go(p, F.Runs.of(F.Look.names(l)), g, _))) == F.Walk.go(1n+p, rest, t, z) : F.Walk}
      %Equal.sym(F.Walk, F.Links.go(p, F.Runs.of(F.Look.names(l)), g, F.Walk.enter(l, k, w)), F.Walk.go(p, F.Look.names(l), t, F.Walk.enter(l, k, w)), go(p, F.Look.names(l), t, F.Walk.enter(l, k, w))) :
        {F.Links.go(1n+p, F.Runs.of(rest), g, F.Stop.leave(Stop.at(l), _)) == F.Walk.go(1n+p, rest, t, z) : F.Walk}
      %Equal.sym(F.Walk, F.Stop.leave(Stop.at(l), F.Walk.go(p, F.Look.names(l), t, F.Walk.enter(l, k, w))), z, stop.leave(l, F.Walk.go(p, F.Look.names(l), t, F.Walk.enter(l, k, w)))) :
        {F.Links.go(1n+p, F.Runs.of(rest), g, _) == F.Walk.go(1n+p, rest, t, z) : F.Walk}
      go(1n+p, rest, t, z)

def rounds(m: Nat, +n: Nat, +t: Nm.Trie<Bk.Def>, w: F.Walk) -> {F.Links.rounds(m, n, F.Trie.links(t), w) == F.Walk.rounds(m, n, t, w) : F.Walk}:
  match m w:
    case 0n F.Walk{_, _, Nil{}, _}:
      {==}
    case 1n+_ F.Walk{_, _, Nil{}, _}:
      {==}
    case 0n F.Walk{_, _, Con{_, _}, _}:
      {==}
    case 1n++l F.Walk{+seen, +out, Con{+k, +ks}, +ok}:
      %Equal.sym(F.Walk, F.Links.go(n, F.Runs.of(Con{k, ks}), F.Trie.links(t), F.Walk{seen, out, Nil{}, ok}), F.Walk.go(n, Con{k, ks}, t, F.Walk{seen, out, Nil{}, ok}), go(n, Con{k, ks}, t, F.Walk{seen, out, Nil{}, ok})) :
        {F.Links.rounds(l, n, F.Trie.links(t), _) == F.Walk.rounds(l, n, t, F.Walk.go(n, Con{k, ks}, t, F.Walk{seen, out, Nil{}, ok})) : F.Walk}
      rounds(l, n, t, F.Walk.go(n, Con{k, ks}, t, F.Walk{seen, out, Nil{}, ok}))

# FACT: the walk on the links of the defs t is the walk on t
def walk(+n: Nat, +t: Nm.Trie<Bk.Def>) -> {F.Links.walk(n, F.Trie.links(t)) == F.Used.walk(n, t) : F.Walk}:
  rounds(n, n, t, F.Walk{Nm.Trie.empty{}, Nil{}, [Pg.Program.name.main()], True{}})
