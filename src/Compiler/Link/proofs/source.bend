# Link: the program of a source
# =============================
#
# The laws speak of the module of a source. They need this of the linker: the module is that
# of a linked program with the functions of the source, which uses the labels of their code
# (Of).

import Base
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../spec.bend as Ls
import ./slots.bend as Sl
import ./fine.bend as Fi
import ./laid_bytes.bend as Lb
import ./world_of.bend as Wo

def Bs() -> Data:
  List<&2, Word(8n)>

# the functions of a source
def Funs(c: Ls.Source) -> List<&2, Nt.Fun>:
  match c:
    case Ls.Source{rs, ss, ps}:
      Nt.Parts.funs(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})

# w is the ELF64 binary of the linked program l, within the ELF loader bounds
def Laid(l: Sl.Linked, w: Bs()) -> Data:
  match l:
    case Sl.Linked{+ss, +n, _, _, _, +ns}:
      +size = List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{}))
      +code = Lb.Slots.bytes(ss, n, Md.Names.section(ns))
      K.P2({w == Md.Module.code(List.length(&2, Sl.Slot, ss), size, code) : Bs()},
        K.P2({N.fits(39n, Nat.add(2048n, size)) == True{} : Bool},
             {N.fits(64n, Nat.add(2048n, List.length(&2, Word(8n), code))) == True{} : Bool}))

# w is the ELF64 binary of a linked program with the functions of c, and with the labels of their
# code: what the linker guarantees of the module of c
def Of(-c: Ls.Source, -w: Bs()) -> Data:
  Sigma<&2, &2, Sl.Linked, l => K.P2(Sl.Good(l, Funs(c)), K.P2(Wo.Labs(Funs(c), Wo.Nums(l)), Laid(l, w)))>

def valid(c: Ls.Source, +ds: List<&2, Nat>, h: {Nt.Program.is_valid(Ls.Source.program(c), ds) == True{} : Bool}) -> Fi.Valid(Funs(c), ds):
  match c:
    case Ls.Source{+rs, +ss, +ps}:
      +qs = {Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps} : List<&2, Nt.Part>}
      +fs = Nt.Parts.funs(qs)
      +b1 = Nt.Parts.are_named(qs)
      +b2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
      +b3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
      +b4 = Nt.Fun.all_valid(fs, fs, ds)
      +h1 = {h : {(b1 && b2 && b3 && b4) == True{} : Bool}}
      +h2 = K.and.l(b1 && b2 && b3, b4, h1)
      +h3 = K.and.l(b1 && b2, b3, h2)
      (K.and.r(b1 && b2 && b3, b4, h1), (K.and.r(b1, b2, h3), K.and.r(b1 && b2, b3, h2)))
