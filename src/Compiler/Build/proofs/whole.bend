# Build: the code of a found book is whole (Bd.Def.code)
# ======================================================
#
# When our solver finds a book, Build compiles each def with Cd.Def.whole on its code.
# The run of that code is the whole of the run of the book (Code/proofs/whole.bend), and the
# bytes at its end are the same, since the solver's types say that main gives bytes.

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Code/proofs/whole.bend as W
import ../../Code/proofs/kinds.bend as K
import ../../Code/proofs/fine.bend as F
import ../../Code/proofs/run.bend as R
import ../../Code/proofs/book.bend as Bo
import ../../Naive/proofs/kit.bend as Nk
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Facts/impl.bend as Fx
import ../../Facts/proofs/both.bend as Fb
import ../../../Shared/proofs/kit.bend as Wk
import ../impl.bend as Bd
import ./whole_found.bend as Wf

# the code that Build compiles for the defs ds, when fd says whether our solver found them
def Book.code(fd: Bool, +ds: List<&2, Bk.Def>) -> List<&2, Cd.Def>:
  match fd:
    case True{}:
      W.Defs.whole(Nv.Book.code(ds))
    case False{}:
      Nv.Book.code(ds)

# the same from each step s of a program kd whose kinds hold, so that each of its states is fine
def run.go(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +p: K.Dfs(kd, kd), +w: K.Wp(s, kd)) ->
  {Cd.State.run(n, W.Defs.whole(kd), W.Step.whole(s)) == W.Step.whole(Cd.State.run(n, kd, s)) : Cd.Step}:
  match n s:
    case 0n _:
      {==}
    case 1n+m Cd.Step.next{+t}:
      %Equal.sym(Cd.Step, Cd.State.step(W.Defs.whole(kd), W.State.whole(t)), W.Step.whole(Cd.State.step(kd, t)), W.step.whole(kd, t, F.ws.fine(kd, t, w))) : {Cd.State.run(m, W.Defs.whole(kd), _) == W.Step.whole(Cd.State.run(m, kd, Cd.State.step(kd, t))) : Cd.Step}
      run.go(m, kd, Cd.State.step(kd, t), p, R.step.wp(kd, t, p, w))
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}

# what our solver finds of the book ds: Bd.Known.found(Bd.Known.of(n, ds)), for each n
def Book.found(+ds: List<&2, Bk.Def>) -> Bool:
  Fx.Book.is_found_whole(Bd.Known.work(Bd.Defs.of(ds)), ds)

def found.whole(+ds: List<&2, Bk.Def>, fd: {Book.found(ds) == True{} : Bool}) -> {Fx.Book.is_whole(ds) == True{} : Bool}:
  +k = Bd.Known.work(Bd.Defs.of(ds))
  Wk.and.r(Fx.Book.is_found(k, ds), Fx.Book.is_whole(ds), (%Fb.book.found_whole.eq(k, ds) : {_ == True{} : Bool}; fd))

# the code of each of the defs ds, as Build compiles it (Bd.Def.code)
def Defs.code(ds: List<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>) -> List<&2, Cd.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Bd.Def.code(fd, sg, d), Defs.code(rest, fd, sg)}

# the program that Build compiles of the book ds: the program of K (Drive)
def Book.made(+ds: List<&2, Bk.Def>) -> List<&2, Cd.Def>:
  Defs.code(ds, Book.found(ds), Nv.Sigs.of(ds))

# Finding a def
# -------------

# the def c, whole when fd
def Def.with(fd: Bool, c: Cd.Def) -> Cd.Def:
  match fd:
    case True{}:
      Cd.Def.whole(c)
    case False{}:
      c

def Maybe.with(+fd: Bool, m: Maybe<&2, Cd.Def>) -> Maybe<&2, Cd.Def>:
  match m:
    case Some{c}:
      Some{Def.with(fd, c)}
    case None{}:
      None{}

def code.with(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +d: Bk.Def) -> {Bd.Def.code(fd, sg, d) == Def.with(fd, Nv.Def.code(sg, d)) : Cd.Def}:
  match fd:
    case False{}:
      {==}
    case True{}:
      {==}

def name.with(+fd: Bool, +c: Cd.Def) -> {Cd.Def.name(Def.with(fd, c)) == Cd.Def.name(c) : List<&2, Word(8n)>}:
  match fd:
    case False{}:
      {==}
    case True{}:
      match c:
        case Cd.Def.fun{k, d, c1}:
          {==}
        case Cd.Def.run{k1, c2}:
          {==}

def if.with(b: Bool, +fd: Bool, +c: Cd.Def, -r: Unit -> Maybe<&2, Cd.Def>, -q: Unit -> Maybe<&2, Cd.Def>, h: {r(Unit{}) == Maybe.with(fd, q(Unit{})) : Maybe<&2, Cd.Def>}) ->
  {Cd.Def.find.if(b, Def.with(fd, c), r) == Maybe.with(fd, Cd.Def.find.if(b, c, q)) : Maybe<&2, Cd.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

# the def that Build compiles has the name of the naive one
def name.code(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +d: Bk.Def) -> {Cd.Def.name(Bd.Def.code(fd, sg, d)) == Cd.Def.name(Nv.Def.code(sg, d)) : List<&2, Word(8n)>}:
  Equal.trans(List<&2, Word(8n)>, Cd.Def.name(Bd.Def.code(fd, sg, d)), Cd.Def.name(Def.with(fd, Nv.Def.code(sg, d))), Cd.Def.name(Nv.Def.code(sg, d)),
    Equal.cong(Cd.Def, List<&2, Word(8n)>, z => Cd.Def.name(z), Bd.Def.code(fd, sg, d), Def.with(fd, Nv.Def.code(sg, d)), code.with(fd, sg, d)), name.with(fd, Nv.Def.code(sg, d)))

def find.with(ds: List<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>) ->
  {Cd.Def.find(Defs.code(ds, fd, sg), k) == Maybe.with(fd, Cd.Def.find(Nv.Book.code.go(ds, sg), k)) : Maybe<&2, Cd.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +c = Nv.Def.code(sg, d)
      %Equal.sym(Cd.Def, Bd.Def.code(fd, sg, d), Def.with(fd, c), code.with(fd, sg, d)) :
        {Cd.Def.find.if(Sd.Name.is_eq(Cd.Def.name(_), k), _, u => Cd.Def.find(Defs.code(rest, fd, sg), k)) == Maybe.with(fd, Cd.Def.find.if(Sd.Name.is_eq(Cd.Def.name(c), k), c, u => Cd.Def.find(Nv.Book.code.go(rest, sg), k))) : Maybe<&2, Cd.Def>}
      %Equal.sym(List<&2, Word(8n)>, Cd.Def.name(Def.with(fd, c)), Cd.Def.name(c), name.with(fd, c)) :
        {Cd.Def.find.if(Sd.Name.is_eq(_, k), Def.with(fd, c), u => Cd.Def.find(Defs.code(rest, fd, sg), k)) == Maybe.with(fd, Cd.Def.find.if(Sd.Name.is_eq(Cd.Def.name(c), k), c, u => Cd.Def.find(Nv.Book.code.go(rest, sg), k))) : Maybe<&2, Cd.Def>}
      if.with(Sd.Name.is_eq(Cd.Def.name(c), k), fd, c, u => Cd.Def.find(Defs.code(rest, fd, sg), k), u => Cd.Def.find(Nv.Book.code.go(rest, sg), k), find.with(rest, fd, sg, k))

# the def k of the program of the book ds is that of its naive code, whole when our solver found ds
def find.made(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) ->
  {Cd.Def.find(Book.made(ds), k) == Maybe.with(Book.found(ds), Cd.Def.find(Nv.Book.code(ds), k)) : Maybe<&2, Cd.Def>}:
  find.with(ds, Book.found(ds), Nv.Sigs.of(ds), k)

def Def.is_fun(c: Cd.Def) -> Bool:
  match c:
    case Cd.Def.fun{_, _, _}:
      True{}
    case Cd.Def.run{_, _}:
      False{}

def Def.dead(c: Cd.Def) -> Bool:
  match c:
    case Cd.Def.fun{_, x, _}:
      x
    case Cd.Def.run{_, _}:
      False{}

# a function stays one, with its name and its dead flag
def with.fun(+fd: Bool, +c: Cd.Def, +j: List<&2, Word(8n)>, +d: Bool, +f: Cd.Code, +h: {Def.with(fd, c) == Cd.Def.fun{j, d, f} : Cd.Def}) ->
  Sigma<&2, &2, Cd.Code, f0 => {c == Cd.Def.fun{j, d, f0} : Cd.Def}>:
  match fd:
    case False{}:
      (f, h)
    case True{}:
      match c:
        case Cd.Def.fun{+j0, +d0, +f0}:
          +ej = {Equal.cong(Cd.Def, List<&2, Word(8n)>, z => Cd.Def.name(z), Cd.Def.fun{j0, d0, Cd.Code.whole(f0)}, Cd.Def.fun{j, d, f}, h) : {j0 == j : List<&2, Word(8n)>}}
          +ed = {Equal.cong(Cd.Def, Bool, z => Def.dead(z), Cd.Def.fun{j0, d0, Cd.Code.whole(f0)}, Cd.Def.fun{j, d, f}, h) : {d0 == d : Bool}}
          (f0, (%ej : {Cd.Def.fun{j0, d0, f0} == Cd.Def.fun{_, d, f0} : Cd.Def}; (%ed : {Cd.Def.fun{j0, d0, f0} == Cd.Def.fun{j0, _, f0} : Cd.Def}; {==})))
        case Cd.Def.run{+j0, +f0}:
          Nk.ff(Sigma<&2, &2, Cd.Code, f1 => {Cd.Def.run{j0, f0} == Cd.Def.fun{j, d, f1} : Cd.Def}>,
            Equal.cong(Cd.Def, Bool, z => Def.is_fun(z), Cd.Def.run{j0, Cd.Code.whole(f0)}, Cd.Def.fun{j, d, f}, h))

def with.run(+fd: Bool, +c: Cd.Def, +j: List<&2, Word(8n)>, +f: Cd.Code, h: {Def.with(fd, c) == Cd.Def.run{j, f} : Cd.Def}) ->
  Sigma<&2, &2, Cd.Code, f0 => {c == Cd.Def.run{j, f0} : Cd.Def}>:
  match fd:
    case False{}:
      (f, h)
    case True{}:
      match c:
        case Cd.Def.run{+j0, +f0}:
          +ej = {Equal.cong(Cd.Def, List<&2, Word(8n)>, z => Cd.Def.name(z), Cd.Def.run{j0, Cd.Code.whole(f0)}, Cd.Def.run{j, f}, h) : {j0 == j : List<&2, Word(8n)>}}
          (f0, (%ej : {Cd.Def.run{j0, f0} == Cd.Def.run{_, f0} : Cd.Def}; {==}))
        case Cd.Def.fun{+j0, +d0, +f0}:
          Nk.ft(Sigma<&2, &2, Cd.Code, f1 => {Cd.Def.fun{j0, d0, f0} == Cd.Def.run{j, f1} : Cd.Def}>,
            Equal.cong(Cd.Def, Bool, z => Def.is_fun(z), Cd.Def.fun{j0, d0, Cd.Code.whole(f0)}, Cd.Def.run{j, f}, h))

def Maybe.get(m: Maybe<&2, Cd.Def>, d: Cd.Def) -> Cd.Def:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def Maybe.is(m: Maybe<&2, Cd.Def>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

# what Maybe.with finds comes from a def that the naive code finds
def with.some(+fd: Bool, m: Maybe<&2, Cd.Def>, +y: Cd.Def, +h: {Maybe.with(fd, m) == Some{y} : Maybe<&2, Cd.Def>}) ->
  Sigma<&2, &2, Cd.Def, x => Nk.P2({m == Some{x} : Maybe<&2, Cd.Def>}, {Def.with(fd, x) == y : Cd.Def})>:
  match m:
    case Some{+x}:
      (x, ({==}, Equal.cong(Maybe<&2, Cd.Def>, Cd.Def, z => Maybe.get(z, y), Some{Def.with(fd, x)}, Some{y}, h)))
    case None{}:
      Nk.ff(Sigma<&2, &2, Cd.Def, x => Nk.P2({None{} == Some{x} : Maybe<&2, Cd.Def>}, {Def.with(fd, x) == y : Cd.Def})>,
        Equal.cong(Maybe<&2, Cd.Def>, Bool, z => Maybe.is(z), None{}, Some{y}, h))

# the program of a book that our solver did not find is its naive code
def code.plain(ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> {Defs.code(ds, False{}, sg) == Nv.Book.code.go(ds, sg) : List<&2, Cd.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %Equal.sym(List<&2, Cd.Def>, Defs.code(tail, False{}, sg), Nv.Book.code.go(tail, sg), code.plain(tail, sg)) :
        {Bd.Def.code(False{}, sg, head) <> _ == Nv.Book.code.go(head <> tail, sg) : List<&2, Cd.Def>}
      {==}

# and of one that it found, the whole of it
def code.whole(ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>) -> {Defs.code(ds, True{}, sg) == W.Defs.whole(Nv.Book.code.go(ds, sg)) : List<&2, Cd.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %Equal.sym(List<&2, Cd.Def>, Defs.code(tail, True{}, sg), W.Defs.whole(Nv.Book.code.go(tail, sg)), code.whole(tail, sg)) :
        {Bd.Def.code(True{}, sg, head) <> _ == W.Defs.whole(Nv.Book.code.go(head <> tail, sg)) : List<&2, Cd.Def>}
      {==}

# O4b: the run of the whole book is the whole of the run (W.step.whole, W.begin.whole)
def run.whole(+n: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) ->
  {Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), Sp.Book.begin(ds, i)) == W.Step.whole(Sp.Book.run(n, ds, i)) : Cd.Step}:
  %W.begin.whole(ds, i) : {Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), _) == W.Step.whole(Sp.Book.run(n, ds, i)) : Cd.Step}
  run.go(n, Nv.Book.code(ds), Sp.Book.begin(ds, i), Bo.book.k(ds), Bo.begin.wp(ds, i))

# O3b (facts): when our solver finds the book, the value v at the end of its run gives the
# bytes o just when its whole does. With W.bytes.whole, the whole run gives the same result
def bytes.found(~limits: Cfg.Limits, +m: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val, +o: List<&2, Word(8n)>,
  +fd: {Bd.Known.found(Bd.Known.of(~limits, m, ds)) == True{} : Bool},
  h: {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step},
  b: {Sp.Val.bytes(W.Val.all(v)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  Wf.found.bytes(~limits, m, ds, i, n, v, o, fd, found.whole(ds, fd), h, b)
