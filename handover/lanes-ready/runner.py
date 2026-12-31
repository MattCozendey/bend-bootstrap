# scratch only: gives program.bend the values 5 and more: a module is ready from the dispatch (value - 5) on
import sys
f=sys.argv[1]; s=open(f,encoding='utf8',newline='').read()
a="def Rounds.of(n: U32) -> List<&2, Sv.Spirv.Round>:\n  match n:\n"
assert s.count(a)==1
s=s.replace(a,"def Rounds.alike(k: Nat, +ok: Bool, rest: List<&2, Sv.Spirv.Round>) -> List<&2, Sv.Spirv.Round>:\n  match k:\n    case 0n:\n      rest\n    case 1n+p:\n      Con{Sv.Spirv.Round{0n, Word.zero(16n), ok}, Rounds.alike(p, ok, rest)}\n\ndef Rounds.late(few: Bool, n: U32) -> List<&2, Sv.Spirv.Round>:\n  match few:\n    case True{}:\n      Nil{}\n    case False{}:\n      Rounds.alike(U32.to_nat(U32.sub(n, 5)), False{}, Rounds.alike(64n, True{}, Nil{}))\n\ndef Rounds.of(+n: U32) -> List<&2, Sv.Spirv.Round>:\n  match n:\n")
i=s.index("def Rounds.of"); j=s.index("    case _:\n      Nil{}",i)
s=s[:j]+"    case _:\n      Rounds.late(U32.is_lt(n, 5), n)"+s[j+len("    case _:\n      Nil{}"):]
open(f,'w',encoding='utf8',newline='').write(s)
