# Whether two results are the same
# ================================
#
# A tree of numbers for each result, and the result again from the tree. So two results with the same tree are the same.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../impl.bend as Nt

type Tree is Data:
  Leaf{n: Nat}
  Node{a: Tree, b: Tree}

def Words() -> Data:
  List<&2, Nt.Wd>

def Tree.is_eq(a: Tree, b: Tree) -> Bool:
  match a b:
    case Leaf{n} Leaf{m}:
      Nat.is_eq(n, m)
    case Node{x, y} Node{z, w}:
      Tree.is_eq(x, z) && Tree.is_eq(y, w)
    case _ _:
      False{}

def tree.eq(a: Tree, b: Tree, h: {Tree.is_eq(a, b) == True{} : Bool}) -> {a == b : Tree}:
  match a b h:
    case Leaf{+n} Leaf{+m} h0:
      Equal.cong(Nat, Tree, x => Leaf{x}, n, m, K.eq.nat(n, m, h0))
    case Node{+x, +y} Node{+z, +w} +h0:
      %tree.eq(x, z, K.and.l(Tree.is_eq(x, z), Tree.is_eq(y, w), h0)) : {Node{x, y} == Node{_, w} : Tree}
      Equal.cong(Tree, Tree, r => Node{x, r}, y, w, tree.eq(y, w, K.and.r(Tree.is_eq(x, z), Tree.is_eq(y, w), h0)))
    case Leaf{+n} Node{+z, +w} h0:
      K.ff({Leaf{n} == Node{z, w} : Tree}, h0)
    case Node{+x, +y} Leaf{+m} h0:
      K.ff({Node{x, y} == Leaf{m} : Tree}, h0)

def tree.refl(a: Tree) -> {Tree.is_eq(a, a) == True{} : Bool}:
  match a:
    case Leaf{n}:
      K.eq.refl(n)
    case Node{+x, +y}:
      K.and.i(Tree.is_eq(x, x), Tree.is_eq(y, y), tree.refl(x), tree.refl(y))

# The parts of a word
# -------------------

def To.nat(t: Tree) -> Nat:
  match t:
    case Leaf{n}:
      n
    case Node{_, _}:
      0n

def Left(t: Tree) -> Tree:
  match t:
    case Leaf{n}:
      Leaf{n}
    case Node{a, _}:
      a

def Right(t: Tree) -> Tree:
  match t:
    case Leaf{n}:
      Leaf{n}
    case Node{_, b}:
      b

def Of.bool(b: Bool) -> Tree:
  match b:
    case True{}:
      Leaf{1n}
    case False{}:
      Leaf{0n}

def To.bool(t: Tree) -> Bool:
  match t:
    case Leaf{0n}:
      False{}
    case _:
      True{}

def back.bool(b: Bool) -> {To.bool(Of.bool(b)) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Of.word(n: Nat, w: Word(n)) -> Tree:
  match n:
    case 0n:
      Leaf{0n}
    case 1n+p:
      match w:
        case WCon{b, r}:
          Node{Of.bool(b), Of.word(p, r)}

def To.word(n: Nat, +t: Tree) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{To.bool(Left(t)), To.word(p, Right(t))}

def back.word(n: Nat, w: Word(n)) -> {To.word(n, Of.word(n, w)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +r}:
          %Equal.sym(Bool, To.bool(Of.bool(b)), b, back.bool(b)) : {WCon{_, To.word(p, Of.word(p, r))} == WCon{b, r} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, To.word(p, Of.word(p, r)), r, back.word(p, r))

def Of.name(k: List<&2, Word(8n)>) -> Tree:
  match k:
    case Nil{}:
      Leaf{0n}
    case Con{c, r}:
      Node{Of.word(8n, c), Of.name(r)}

def To.name(t: Tree) -> List<&2, Word(8n)>:
  match t:
    case Leaf{_}:
      Nil{}
    case Node{a, b}:
      Con{To.word(8n, a), To.name(b)}

def back.name(k: List<&2, Word(8n)>) -> {To.name(Of.name(k)) == k : List<&2, Word(8n)>}:
  match k:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      %Equal.sym(Word(8n), To.word(8n, Of.word(8n, c)), c, back.word(8n, c)) : {Con{_, To.name(Of.name(r))} == Con{c, r} : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => Con{c, x}, To.name(Of.name(r)), r, back.name(r))

def Of.side(s: Nt.Side) -> Tree:
  match s:
    case Nt.Side.call{}:
      Leaf{0n}
    case Nt.Side.value{}:
      Leaf{1n}
    case Nt.Side.tree{}:
      Leaf{2n}

def To.side(t: Tree) -> Nt.Side:
  match t:
    case Leaf{0n}:
      Nt.Side.call{}
    case Leaf{1n}:
      Nt.Side.value{}
    case _:
      Nt.Side.tree{}

def back.side(s: Nt.Side) -> {To.side(Of.side(s)) == s : Nt.Side}:
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def Of.fn(f: Nt.Fn) -> Tree:
  match f:
    case Nt.Fn.def{s, k, u}:
      Node{Of.side(s), Node{Of.name(k), Leaf{u}}}
    case Nt.Fn.rt{u}:
      Leaf{u}

def To.fn(t: Tree) -> Nt.Fn:
  match t:
    case Leaf{u}:
      Nt.Fn.rt{u}
    case Node{s, +r}:
      Nt.Fn.def{To.side(s), To.name(Left(r)), To.nat(Right(r))}

def back.fn(f: Nt.Fn) -> {To.fn(Of.fn(f)) == f : Nt.Fn}:
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      %Equal.sym(Nt.Side, To.side(Of.side(s)), s, back.side(s)) : {Nt.Fn.def{_, To.name(Of.name(k)), u} == Nt.Fn.def{s, k, u} : Nt.Fn}
      Equal.cong(List<&2, Word(8n)>, Nt.Fn, x => Nt.Fn.def{s, x, u}, To.name(Of.name(k)), k, back.name(k))
    case Nt.Fn.rt{u}:
      {==}

def Of.quan(q: Bk.Quan) -> Tree:
  match q:
    case Bk.Quan.Q0{}:
      Leaf{0n}
    case Bk.Quan.Q1{}:
      Leaf{1n}
    case Bk.Quan.Q2{}:
      Leaf{2n}

def To.quan(t: Tree) -> Bk.Quan:
  match t:
    case Leaf{0n}:
      Bk.Quan.Q0{}
    case Leaf{1n}:
      Bk.Quan.Q1{}
    case _:
      Bk.Quan.Q2{}

def back.quan(q: Bk.Quan) -> {To.quan(Of.quan(q)) == q : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def Of.cell(c: Nt.Cell) -> Tree:
  match c:
    case Nt.Cell.ctor{k, n}:
      Node{Leaf{0n}, Node{Of.name(k), Leaf{n}}}
    case Nt.Cell.pair{q}:
      Node{Leaf{1n}, Of.quan(q)}
    case Nt.Cell.con{}:
      Leaf{0n}
    case Nt.Cell.fun{}:
      Leaf{1n}
    case Nt.Cell.exp{}:
      Leaf{2n}
    case Nt.Cell.frame{}:
      Leaf{3n}

def To.cell(t: Tree) -> Nt.Cell:
  match t:
    case Node{Leaf{0n}, +r}:
      Nt.Cell.ctor{To.name(Left(r)), To.nat(Right(r))}
    case Node{_, q}:
      Nt.Cell.pair{To.quan(q)}
    case Leaf{0n}:
      Nt.Cell.con{}
    case Leaf{1n}:
      Nt.Cell.fun{}
    case Leaf{2n}:
      Nt.Cell.exp{}
    case _:
      Nt.Cell.frame{}

def back.cell(c: Nt.Cell) -> {To.cell(Of.cell(c)) == c : Nt.Cell}:
  match c:
    case Nt.Cell.ctor{+k, +n}:
      Equal.cong(List<&2, Word(8n)>, Nt.Cell, x => Nt.Cell.ctor{x, n}, To.name(Of.name(k)), k, back.name(k))
    case Nt.Cell.pair{+q}:
      Equal.cong(Bk.Quan, Nt.Cell, x => Nt.Cell.pair{x}, To.quan(Of.quan(q)), q, back.quan(q))
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

# Words
# -----

def Of.words(ws: Words()) -> Tree:
  match ws:
    case Nil{}:
      Leaf{0n}
    case Con{Nt.Wd.ptr{t, d, a, u}, r}:
      Node{Node{Leaf{0n}, Node{Of.cell(t), Node{Of.bool(d), Node{Leaf{a}, Node{Of.bool(u), Leaf{0n}}}}}}, Of.words(r)}
    case Con{Nt.Wd.ctor{k}, r}:
      Node{Node{Leaf{1n}, Node{Of.name(k), Leaf{0n}}}, Of.words(r)}
    case Con{Nt.Wd.odd{k}, r}:
      Node{Node{Leaf{2n}, Node{Of.name(k), Leaf{0n}}}, Of.words(r)}
    case Con{Nt.Wd.lab{k}, r}:
      Node{Node{Leaf{3n}, Node{Of.name(k), Leaf{0n}}}, Of.words(r)}
    case Con{Nt.Wd.rfl{}, r}:
      Node{Node{Leaf{4n}, Leaf{0n}}, Of.words(r)}
    case Con{Nt.Wd.opq{}, r}:
      Node{Node{Leaf{5n}, Leaf{0n}}, Of.words(r)}
    case Con{Nt.Wd.nil{}, r}:
      Node{Node{Leaf{6n}, Leaf{0n}}, Of.words(r)}
    case Con{Nt.Wd.nat{n}, r}:
      Node{Node{Leaf{7n}, Node{Leaf{n}, Leaf{0n}}}, Of.words(r)}
    case Con{Nt.Wd.word{+n, +w}, r}:
      Node{Node{Leaf{8n}, Node{Leaf{n}, Node{Of.word(n, w), Leaf{0n}}}}, Of.words(r)}
    case Con{Nt.Wd.u32{w}, r}:
      Node{Node{Leaf{9n}, Node{Of.word(32n, w), Leaf{0n}}}, Of.words(r)}
    case Con{Nt.Wd.fun{f}, r}:
      Node{Node{Leaf{10n}, Node{Of.fn(f), Leaf{0n}}}, Of.words(r)}
    case Con{Nt.Wd.exp{f}, r}:
      Node{Node{Leaf{11n}, Node{Of.fn(f), Leaf{0n}}}, Of.words(r)}
    case Con{Nt.Wd.none{}, r}:
      Node{Node{Leaf{12n}, Leaf{0n}}, Of.words(r)}
    case Con{Nt.Wd.hdr{n, f}, r}:
      Node{Node{Leaf{13n}, Node{Leaf{n}, Node{Of.fn(f), Leaf{0n}}}}, Of.words(r)}
    case Con{Nt.Wd.fwd{a}, r}:
      Node{Node{Leaf{14n}, Node{Leaf{a}, Leaf{0n}}}, Of.words(r)}
    case Con{Nt.Wd.adr{a}, r}:
      Node{Node{Leaf{15n}, Node{Leaf{a}, Leaf{0n}}}, Of.words(r)}
    case Con{Nt.Wd.num{n}, r}:
      Node{Node{Leaf{16n}, Node{Leaf{n}, Leaf{0n}}}, Of.words(r)}
    case Con{Nt.Wd.arr{a, s, k, u}, r}:
      Node{Node{Leaf{17n}, Node{Leaf{a}, Node{Leaf{s}, Node{Leaf{k}, Node{Of.bool(u), Leaf{0n}}}}}}, Of.words(r)}
    case Con{Nt.Wd.flat{w, p}, r}:
      Node{Node{Leaf{18n}, Node{Of.words(w), Node{Leaf{p}, Leaf{0n}}}}, Of.words(r)}
    case Con{Nt.Wd.slot{a, n}, r}:
      Node{Node{Leaf{19n}, Node{Leaf{a}, Node{Leaf{n}, Leaf{0n}}}}, Of.words(r)}
    case Con{Nt.Wd.raw{b}, r}:
      Node{Node{Leaf{20n}, Node{Of.name(b), Leaf{0n}}}, Of.words(r)}

def To.words(t: Tree) -> Words():
  match t:
    case Leaf{_}:
      Nil{}
    case Node{Node{Leaf{0n}, Node{t, Node{d, Node{Leaf{a}, Node{u, _}}}}}, r}:
      Con{Nt.Wd.ptr{To.cell(t), To.bool(d), a, To.bool(u)}, To.words(r)}
    case Node{Node{Leaf{1n}, Node{k, _}}, r}:
      Con{Nt.Wd.ctor{To.name(k)}, To.words(r)}
    case Node{Node{Leaf{2n}, Node{k, _}}, r}:
      Con{Nt.Wd.odd{To.name(k)}, To.words(r)}
    case Node{Node{Leaf{3n}, Node{k, _}}, r}:
      Con{Nt.Wd.lab{To.name(k)}, To.words(r)}
    case Node{Node{Leaf{4n}, _}, r}:
      Con{Nt.Wd.rfl{}, To.words(r)}
    case Node{Node{Leaf{5n}, _}, r}:
      Con{Nt.Wd.opq{}, To.words(r)}
    case Node{Node{Leaf{6n}, _}, r}:
      Con{Nt.Wd.nil{}, To.words(r)}
    case Node{Node{Leaf{7n}, Node{Leaf{n}, _}}, r}:
      Con{Nt.Wd.nat{n}, To.words(r)}
    case Node{Node{Leaf{8n}, Node{Leaf{+n}, Node{y, _}}}, r}:
      Con{Nt.Wd.word{n, To.word(n, y)}, To.words(r)}
    case Node{Node{Leaf{9n}, Node{w, _}}, r}:
      Con{Nt.Wd.u32{To.word(32n, w)}, To.words(r)}
    case Node{Node{Leaf{10n}, Node{f, _}}, r}:
      Con{Nt.Wd.fun{To.fn(f)}, To.words(r)}
    case Node{Node{Leaf{11n}, Node{f, _}}, r}:
      Con{Nt.Wd.exp{To.fn(f)}, To.words(r)}
    case Node{Node{Leaf{12n}, _}, r}:
      Con{Nt.Wd.none{}, To.words(r)}
    case Node{Node{Leaf{13n}, Node{Leaf{n}, Node{f, _}}}, r}:
      Con{Nt.Wd.hdr{n, To.fn(f)}, To.words(r)}
    case Node{Node{Leaf{14n}, Node{Leaf{a}, _}}, r}:
      Con{Nt.Wd.fwd{a}, To.words(r)}
    case Node{Node{Leaf{15n}, Node{Leaf{a}, _}}, r}:
      Con{Nt.Wd.adr{a}, To.words(r)}
    case Node{Node{Leaf{16n}, Node{Leaf{n}, _}}, r}:
      Con{Nt.Wd.num{n}, To.words(r)}
    case Node{Node{Leaf{17n}, Node{Leaf{a}, Node{Leaf{s}, Node{Leaf{k}, Node{u, _}}}}}, r}:
      Con{Nt.Wd.arr{a, s, k, To.bool(u)}, To.words(r)}
    case Node{Node{Leaf{18n}, Node{w, Node{Leaf{p}, _}}}, r}:
      Con{Nt.Wd.flat{To.words(w), p}, To.words(r)}
    case Node{Node{Leaf{19n}, Node{Leaf{a}, Node{Leaf{n}, _}}}, r}:
      Con{Nt.Wd.slot{a, n}, To.words(r)}
    case Node{Node{Leaf{20n}, Node{b, _}}, r}:
      Con{Nt.Wd.raw{To.name(b)}, To.words(r)}
    case Node{_, r}:
      Con{Nt.Wd.none{}, To.words(r)}

def back.words(ws: Words()) -> {To.words(Of.words(ws)) == ws : Words()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Nt.Wd.ptr{+t, +d, +a, +u}, +r}:
      %Equal.sym(Nt.Cell, To.cell(Of.cell(t)), t, back.cell(t)) : {Con{Nt.Wd.ptr{_, To.bool(Of.bool(d)), a, To.bool(Of.bool(u))}, To.words(Of.words(r))} == Con{Nt.Wd.ptr{t, d, a, u}, r} : Words()}
      %Equal.sym(Bool, To.bool(Of.bool(d)), d, back.bool(d)) : {Con{Nt.Wd.ptr{t, _, a, To.bool(Of.bool(u))}, To.words(Of.words(r))} == Con{Nt.Wd.ptr{t, d, a, u}, r} : Words()}
      %Equal.sym(Bool, To.bool(Of.bool(u)), u, back.bool(u)) : {Con{Nt.Wd.ptr{t, d, a, _}, To.words(Of.words(r))} == Con{Nt.Wd.ptr{t, d, a, u}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.ptr{t, d, a, u}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.ctor{+k}, +r}:
      %Equal.sym(List<&2, Word(8n)>, To.name(Of.name(k)), k, back.name(k)) : {Con{Nt.Wd.ctor{_}, To.words(Of.words(r))} == Con{Nt.Wd.ctor{k}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.ctor{k}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.odd{+k}, +r}:
      %Equal.sym(List<&2, Word(8n)>, To.name(Of.name(k)), k, back.name(k)) : {Con{Nt.Wd.odd{_}, To.words(Of.words(r))} == Con{Nt.Wd.odd{k}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.odd{k}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.lab{+k}, +r}:
      %Equal.sym(List<&2, Word(8n)>, To.name(Of.name(k)), k, back.name(k)) : {Con{Nt.Wd.lab{_}, To.words(Of.words(r))} == Con{Nt.Wd.lab{k}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.lab{k}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.rfl{}, +r}:
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.rfl{}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.opq{}, +r}:
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.opq{}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.nil{}, +r}:
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.nil{}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.nat{+n}, +r}:
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.nat{n}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.word{+n, +w}, +r}:
      %Equal.sym(Word(n), To.word(n, Of.word(n, w)), w, back.word(n, w)) : {Con{Nt.Wd.word{n, _}, To.words(Of.words(r))} == Con{Nt.Wd.word{n, w}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.word{n, w}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.u32{+w}, +r}:
      %Equal.sym(Word(32n), To.word(32n, Of.word(32n, w)), w, back.word(32n, w)) : {Con{Nt.Wd.u32{_}, To.words(Of.words(r))} == Con{Nt.Wd.u32{w}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.u32{w}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.fun{+f}, +r}:
      %Equal.sym(Nt.Fn, To.fn(Of.fn(f)), f, back.fn(f)) : {Con{Nt.Wd.fun{_}, To.words(Of.words(r))} == Con{Nt.Wd.fun{f}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.fun{f}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.exp{+f}, +r}:
      %Equal.sym(Nt.Fn, To.fn(Of.fn(f)), f, back.fn(f)) : {Con{Nt.Wd.exp{_}, To.words(Of.words(r))} == Con{Nt.Wd.exp{f}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.exp{f}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.none{}, +r}:
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.none{}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.hdr{+n, +f}, +r}:
      %Equal.sym(Nt.Fn, To.fn(Of.fn(f)), f, back.fn(f)) : {Con{Nt.Wd.hdr{n, _}, To.words(Of.words(r))} == Con{Nt.Wd.hdr{n, f}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.hdr{n, f}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.fwd{+a}, +r}:
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.fwd{a}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.adr{+a}, +r}:
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.adr{a}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.num{+n}, +r}:
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.num{n}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.arr{+a, +s, +k, +u}, +r}:
      %Equal.sym(Bool, To.bool(Of.bool(u)), u, back.bool(u)) : {Con{Nt.Wd.arr{a, s, k, _}, To.words(Of.words(r))} == Con{Nt.Wd.arr{a, s, k, u}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.arr{a, s, k, u}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.flat{+w, +p}, +r}:
      %Equal.sym(Words(), To.words(Of.words(w)), w, back.words(w)) : {Con{Nt.Wd.flat{_, p}, To.words(Of.words(r))} == Con{Nt.Wd.flat{w, p}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.flat{w, p}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.slot{+a, +n}, +r}:
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.slot{a, n}, z}, To.words(Of.words(r)), r, back.words(r))
    case Con{Nt.Wd.raw{+b}, +r}:
      %Equal.sym(List<&2, Word(8n)>, To.name(Of.name(b)), b, back.name(b)) : {Con{Nt.Wd.raw{_}, To.words(Of.words(r))} == Con{Nt.Wd.raw{b}, r} : Words()}
      Equal.cong(Words(), Words(), z => Con{Nt.Wd.raw{b}, z}, To.words(Of.words(r)), r, back.words(r))

# Results
# -------

def Of.oks(bs: List<&2, Bool>) -> Tree:
  match bs:
    case Nil{}:
      Leaf{0n}
    case Con{b, r}:
      Node{Of.bool(b), Of.oks(r)}

def To.oks(t: Tree) -> List<&2, Bool>:
  match t:
    case Leaf{_}:
      Nil{}
    case Node{b, r}:
      Con{To.bool(b), To.oks(r)}

def back.oks(bs: List<&2, Bool>) -> {To.oks(Of.oks(bs)) == bs : List<&2, Bool>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      %Equal.sym(Bool, To.bool(Of.bool(b)), b, back.bool(b)) : {Con{_, To.oks(Of.oks(r))} == Con{b, r} : List<&2, Bool>}
      Equal.cong(List<&2, Bool>, List<&2, Bool>, x => Con{b, x}, To.oks(Of.oks(r)), r, back.oks(r))

def Of.res(r: Nt.Res) -> Tree:
  match r:
    case Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}:
      Node{Of.words([w]), Node{Of.words(m), Node{Of.words(gs), Node{Leaf{pages}, Node{Leaf{max}, Of.oks(oks)}}}}}
    case Nt.Res.trap{}:
      Leaf{0n}
    case Nt.Res.wrong{}:
      Leaf{1n}
    case Nt.Res.more{}:
      Leaf{2n}

def To.ret(ws: Words(), m: Words(), gs: Words(), pages: Nat, max: Nat, oks: List<&2, Bool>) -> Nt.Res:
  match ws:
    case Nil{}:
      Nt.Res.wrong{}
    case Con{w, _}:
      Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}}

def To.res(t: Tree) -> Nt.Res:
  match t:
    case Node{w, Node{m, Node{gs, Node{Leaf{pages}, Node{Leaf{max}, oks}}}}}:
      To.ret(To.words(w), To.words(m), To.words(gs), pages, max, To.oks(oks))
    case Leaf{0n}:
      Nt.Res.trap{}
    case Leaf{2n}:
      Nt.Res.more{}
    case _:
      Nt.Res.wrong{}

def back.res(r: Nt.Res) -> {To.res(Of.res(r)) == r : Nt.Res}:
  match r:
    case Nt.Res.ret{+w, Nt.State{+m, +gs, +pages, +max, +oks}}:
      %Equal.sym(Words(), To.words(Of.words([w])), [w], back.words([w])) : {To.ret(_, To.words(Of.words(m)), To.words(Of.words(gs)), pages, max, To.oks(Of.oks(oks))) == Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}} : Nt.Res}
      %Equal.sym(Words(), To.words(Of.words(m)), m, back.words(m)) : {Nt.Res.ret{w, Nt.State{_, To.words(Of.words(gs)), pages, max, To.oks(Of.oks(oks))}} == Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}} : Nt.Res}
      %Equal.sym(Words(), To.words(Of.words(gs)), gs, back.words(gs)) : {Nt.Res.ret{w, Nt.State{m, _, pages, max, To.oks(Of.oks(oks))}} == Nt.Res.ret{w, Nt.State{m, gs, pages, max, oks}} : Nt.Res}
      Equal.cong(List<&2, Bool>, Nt.Res, x => Nt.Res.ret{w, Nt.State{m, gs, pages, max, x}}, To.oks(Of.oks(oks)), oks, back.oks(oks))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

# r and q are the same result, and not a run that takes more steps
def Same(+r: Nt.Res, +q: Nt.Res) -> Bool:
  Tree.is_eq(Of.res(r), Of.res(q)) && Bool.not(Tree.is_eq(Of.res(r), Leaf{2n}))

# LEMMA
def same.eq(+r: Nt.Res, +q: Nt.Res, h: {Same(r, q) == True{} : Bool}) -> {r == q : Nt.Res}:
  %back.res(r) : {_ == q : Nt.Res}
  %back.res(q) : {To.res(Of.res(r)) == _ : Nt.Res}
  Equal.cong(Tree, Nt.Res, x => To.res(x), Of.res(r), Of.res(q), tree.eq(Of.res(r), Of.res(q), K.and.l(Tree.is_eq(Of.res(r), Of.res(q)), Bool.not(Tree.is_eq(Of.res(r), Leaf{2n})), h)))

def ret.end(+w: Nt.Wd, s: Nt.State) -> {Bool.not(Tree.is_eq(Of.res(Nt.Res.ret{w, s}), Leaf{2n})) == True{} : Bool}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

# LEMMA: a result that comes to an end is the same as itself
def same.ret(+w: Nt.Wd, +s: Nt.State) -> {Same(Nt.Res.ret{w, s}, Nt.Res.ret{w, s}) == True{} : Bool}:
  +t = Of.res(Nt.Res.ret{w, s})
  K.and.i(Tree.is_eq(t, t), Bool.not(Tree.is_eq(t, Leaf{2n})), tree.refl(t), ret.end(w, s))
