import Base
import ../src/Shared/shared.bend as Sd
import ../src/Book/impl.bend as Bk
import ../src/Compiler/Names/impl.bend as Tr
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Compiler/Flow/impl.bend as Fl
import ../src/Compiler/Flow/spec.bend as Fs
import ../src/Compiler/Select/proofs/spec.bend as Ss
import ../src/Compiler/Runtime/program.bend as Rup
import ../src/Compiler/Build/impl.bend as Bd
import ../src/Compiler/Build/program.bend as Bp
import ../src/Targets/Wasm/Link/spec.bend as Lw
import ../src/Targets/Wasm/tuning.bend as Tune
import ../src/Targets/shared/roles/names.bend as Nm
import ../src/Targets/shared/roles/main.bend as Ma
import ../src/Targets/shared/roles/worker.bend as Wo

def Bs() -> Data:
  List<&2, Word(8n)>

# the homes of a program: those that the start names, and those that a home of them names
def walk.with(hs: List<&2, Nt.Home>, new: List<&2, Fs.Part>, ps: List<&2, Fs.Part>, more: List<&2, Nt.Home> -> List<&2, Fs.Part> -> List<&2, Fs.Part>) -> List<&2, Fs.Part>:
  match new:
    case Con{+p, _}:
      more(Bp.Blocks.homes(Fs.Parts.blocks([p])), Con{p, ps})
    case Nil{}:
      more(hs, ps)

def walk(n: Nat, hs: List<&2, Nt.Home>, +t: Tr.Trie<Bk.Def>, +kn: Bd.Known, +ps: List<&2, Fs.Part>) -> List<&2, Fs.Part>:
  match n hs:
    case 1n+(+m) Con{+h, +rest}:
      walk.with(Nil{}, Bool.pick(List<&2, Fs.Part>, Fs.Parts.has(ps, h), Nil{}, Bp.Home.con(~Tune.limits(), h, t, kn, Nil{})), ps,
        gs => qs => walk(m, List.append(&2, Nt.Home, gs, rest), t, kn, qs))
    case _ _:
      ps

def prog.of(+st: List<&2, Fl.Block>, t: Tr.Trie<Bk.Def>, kn: Bd.Known) -> Fs.Prog:
  Fs.Prog{st, walk(100000n, Bp.Blocks.homes(st), t, kn, Nil{})}

def prog(+ds: List<&2, Bk.Def>) -> Fs.Prog:
  +kn = Bd.Known.of(~Tune.limits(), 1000n, ds)
  prog.of(Bp.Start.blocks(~Tune.limits(), kn), Bd.Defs.of(ds), kn)

def link(s: Rup.Source) -> Bs():
  Maybe.default(&2, Bs(), Lw.Source.module(s), Nil{})

def link.if(s: Maybe<&2, Rup.Source>) -> Bs():
  match s:
    case Some{x}:
      link(x)
    case None{}:
      Nil{}

def word(+x: U32, r: Bs()) -> Bs():
  Con{Sd.Byte.from_u32(x), Con{Sd.Byte.from_u32(U32.shrn(x, 8n)), Con{Sd.Byte.from_u32(U32.shrn(x, 16n)), Con{Sd.Byte.from_u32(U32.shrn(x, 24n)), r}}}}

# each name: its number, how many bytes, the bytes
def table(ks: List<&2, Nm.Name()>, +ns: Nm.Names) -> Bs():
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      word(Nm.Names.label(ns, k), word(U32.from_nat(List.length(&2, Word(8n), k)), List.append(&2, Word(8n), k, table(rest, ns))))

def names(+ns: Nm.Names) -> Bs():
  match ns:
    case Nm.Names{l, f, +ks, fs}:
      table(ks, Nm.Names{l, f, ks, fs})

def pick(n: Nat, p: Fs.Prog) -> Bs():
  match n:
    case 0n:
      link(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), p))
    case 1n:
      link.if(Ma.Prog.main(~Tune.layout(), ~Tune.limits(), p))
    case 3n:
      link.if(Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), p))
    case _:
      names(Nm.Prog.names(p))

def read(n: Nat, ds: Maybe<List<&2, Bk.Def>>) -> Bs():
  match ds:
    case Some{x}:
      pick(n, prog(x))
    case None{}:
      Nil{}

# the first byte says what to give for the book after it: 0 its ordinary program, 1 its main that
# offers calls, 2 its names
def main(i: Bs()) -> Bs():
  match i:
    case Con{b, p}:
      read(Word.to_nat(8n, b), Bk.Book.read(p))
    case Nil{}:
      Nil{}
