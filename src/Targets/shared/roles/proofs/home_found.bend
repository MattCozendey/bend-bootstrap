# The blocks of a home are found under their names
# ================================================
#
# FACT home.found: in a well formed program each block of a home is what the name of the block finds.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_facts.bend as Jf
import ../../../../Compiler/Select/proofs/join_spec.bend as J

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Bl() -> Data:
  Maybe<&2, Fl.Block>

def len(bs: Bls()) -> Nat:
  List.length(&2, Fl.Block, bs)

def among.r(ps: Pts(), +qs: Pts(), +h: Nt.Home, +all: Bls(), a: J.Among(qs, h, all)) -> J.Among(List.append(&2, Fs.Part, ps, qs), h, all):
  match ps:
    case Nil{}:
      a
    case Con{Fs.Part{_, _}, +rest}:
      Inr{among.r(rest, qs, h, all, a)}

def Found(+B: Bls(), b: Fl.Block) -> Data:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      {Fl.Block.find(B, f) == Some{Fl.Block{f, w, n, c}} : Bl()}

# all blocks of the list are found under their names
def Founds(cs: Bls(), +B: Bls()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Found(B, b), Founds(rest, B))

def found.one(+p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +h: Nt.Home, +all: Bls(), +home: J.In(p, h, all), +u: Nat, b: Fl.Block, +at: T(Fl.Block.is_at(b, Nt.Home.fn(h, u))), g: {List.get(&2, Fl.Block, all, u) == Some{b} : Bl()}) -> Found(J.Raw(p), b):
  match b g:
    case Fl.Block{+f, +w, +n, +c} g:
      +b0 = {Fl.Block{f, w, n, c} : Fl.Block}
      J.a_block_of_a_home_is_there(p, ok, h, all, home, f, b0,
        (%Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), Fi.at.name(b0, Nt.Home.fn(h, u), at)) : {Sl.Block.at(all, _, h) == Some{b0} : Bl()};
          Equal.trans(Bl(), Sl.Block.at(all, Nt.Home.fn(h, u), h), List.get(&2, Fl.Block, all, u), Some{b0}, Jf.at.fn(all, h, u), g)))

def get.at(xs: Bls(), +b: Fl.Block, +rest: Bls()) -> {List.get(&2, Fl.Block, List.append(&2, Fl.Block, xs, Con{b, rest}), len(xs)) == Some{b} : Bl()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +more}:
      get.at(more, b, rest)

def len.snoc(xs: Bls(), +b: Fl.Block) -> {len(List.append(&2, Fl.Block, xs, [b])) == 1n+len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, len(List.append(&2, Fl.Block, rest, [b])), 1n+len(rest), len.snoc(rest, b))

# the blocks cs of the home h that come after xs
def founds(cs: Bls(), +xs: Bls(), +p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +h: Nt.Home, +home: J.In(p, h, List.append(&2, Fl.Block, xs, cs)), +of: T(Fs.Blocks.are_of(cs, h, len(xs)))) -> Founds(cs, J.Raw(p)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      +u = len(xs)
      +a = Fl.Block.is_at(b, Nt.Home.fn(h, u))
      +r = Fs.Blocks.are_of(rest, h, 1n+u)
      +ys = List.append(&2, Fl.Block, xs, [b])
      (found.one(p, ok, h, List.append(&2, Fl.Block, xs, Con{b, rest}), home, u, b, K.and.l(a, r, of), get.at(xs, b, rest)),
        founds(rest, ys, p, ok, h, (%Equal.sym(Bls(), List.append(&2, Fl.Block, ys, rest), List.append(&2, Fl.Block, xs, Con{b, rest}), K.app.assoc(Fl.Block, xs, [b], rest)) : J.In(p, h, _); home),
          (%Equal.sym(Nat, len(ys), 1n+u, len.snoc(xs, b)) : T(Fs.Blocks.are_of(rest, h, _)); K.and.r(a, r, of))))

def among.of(ps: Pts(), +h: Nt.Home, +all: Bls(), +n: T(Fs.Parts.are_named(ps)), a: J.Among(ps, h, all)) -> T(Fs.Blocks.are_of(all, h, 0n)):
  match ps a:
    case Nil{} a:
      Empty.absurd(T(Fs.Blocks.are_of(all, h, 0n)), a)
    case Con{Fs.Part{+g, +bs}, +rest} Inl{Tuple{+e, +d}}:
      %e : T(Fs.Blocks.are_of(all, _, 0n))
      %d : T(Fs.Blocks.are_of(_, g, 0n))
      Jb.named.of(g, bs, rest, n)
    case Con{Fs.Part{+g, +bs}, +rest} Inr{b}:
      among.of(rest, h, all, Jb.named.rest(g, bs, rest, n), b)

# all blocks of a home are found
def home.found(p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +h: Nt.Home, +all: Bls(), +home: J.In(p, h, all)) -> Founds(all, J.Raw(p)):
  match p:
    case Fs.Prog{+st, +ps}:
      founds(all, Nil{}, Fs.Prog{st, ps}, ok, h, home, among.of(ps, h, all, Jb.ok.parts(st, ps, J.Raw(Fs.Prog{st, ps}), ok), home))
