# make: the programs of a pair, from a book
# =========================================
#
# Main and its helper are roles of one program (role.bend), which Book.prog gives. Its homes are those that the module of the book
# has (../Wasm/Build/impl.bend), so what is proven of that program holds here. None{}: the book has no pair, and its ordinary
# program runs alone.

import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Flow/spec.bend as Fs
import ../../Compiler/Runtime/program.bend as Rup
import ../../Compiler/Build/impl.bend as Bd
import ../../Compiler/Build/program.bend as Bup
import ../shared/target.bend as T
import ../shared/walk.bend as Wk
import ../shared/roles/main.bend as Ma
import ../shared/roles/worker.bend as Wo
import ../Wasm/tuning.bend as Wt
import ../Wasm/Object/impl.bend as Ob
import ../Wasm/Build/impl.bend as Wb
import ../Wasm/Link/impl.bend as Wl
import ../Wasm/Link/spec.bend as Ws
import ../Spirv/tuning.bend as St
import ../Spirv/Build/impl.bend as Sb
import ../Spirv/Link/spec.bend as Ss
import ./tuning.bend as Pt

# The program
# -----------

def Walk.homes(w: Wk.Walk<Bd.Book, Ob.Obj>) -> List<&2, Nt.Home>:
  match w:
    case Wk.Walk{_, _, _, ts, _}:
      ts

# the homes of the book with the defs t, of which kn is known
def Book.homes(+t: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> List<&2, Nt.Home>:
  Walk.homes(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Wb.Obj.homes, ~Wb.Book.get, t, Wb.Obj.homes(Wl.Runtime.with(Wb.Own.runtime(Bd.Own{}), Bd.Start.funs(kn))), Bd.Book{t, kn}))

def Known.prog(+t: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> Fs.Prog:
  Fs.Prog{Bup.Start.blocks(~Wt.limits(), kn), Bup.Homes.parts(~Wt.limits(), Book.homes(t, kn), t, kn)}

# Build/program.bend's Book.prog of the book ds, with these homes. n: how many defs the optimizer may put in place of calls, in
# each def
def Book.prog(n: Nat, +ds: List<&2, Bk.Def>) -> Fs.Prog:
  Known.prog(Bd.Defs.of(ds), Bd.Known.of(~Wt.limits(), n, ds))

# The roles
# ---------

# the main of p, on WASM
def Wasm.main(+p: Fs.Prog) -> Maybe<&2, T.Bytes()>:
  Maybe.bind(&2, Rup.Source, T.Bytes(), Ma.Prog.main(~Wt.layout(), ~Wt.limits(), ~Pt.pays(), p), Ws.Source.module)

# the helper of p, on WASM and on SPIR-V
def Wasm.helper(+p: Fs.Prog) -> Maybe<&2, T.Bytes()>:
  Maybe.bind(&2, Rup.Source, T.Bytes(), Wo.Prog.worker(~Wt.layout(), ~Wt.limits(), ~Pt.pays(), p), Ws.Source.module)

def Spirv.helper(+p: Fs.Prog) -> Maybe<&2, T.Bytes()>:
  Maybe.bind(&2, Rup.Source, T.Bytes(), Wo.Prog.worker(~St.layout(), ~St.limits(), ~Pt.pays(), p), c => Ss.Source.bytes(c, Sb.Locals.few()))
