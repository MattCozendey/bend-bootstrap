import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Model/impl.bend as Sv
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/may.bend as My
import ../../Machine/impl.bend as Ma
import ../spec.bend as Ls
import ./session.bend as Ss

# The words of control that a linked program touches
# ==================================================
#
# OPEN. For each program that the builder links and whose run in Native is never wrong: each turn of each run touches only the words of control that My.Touch.may allows. So
# Touches.are_fine of ../../Machine/proofs/wait.bend holds for each dispatch, and the words behind the machine of the first lane stay as the host gave them.
def Statement() -> Type:
  @+c: Rp.Source -> @+ds: List<&2, Nat> -> @+w: List<&2, Word(8n)> -> Ss.CompiledProg(c, ds, w) ->
    Sigma<&2, &1, List<&2, U32>, code => {w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>} & (
      @+i: List<&2, Word(8n)> -> @+rs: Md.Bytes() -> @+m: Word(Nu.n64()) -> @+grows: List<&2, Maybe<&2, Nat>> -> @+rounds: List<&2, Sv.Spirv.Round> -> @+k: Nat ->
        (@+f: Nat -> @+oks: List<&2, Bool> -> {Nt.Program.run(f, Rp.Source.program(~Tune.layout(), c), i, rs, Ls.Pages(m), oks) != Nt.End.wrong{} : Nt.End}) ->
          {My.Steps.may(k, Md.Start(code, rounds, grows, Con{i, rs}), Sv.Spirv.most(m)) == True{} : Bool})>
