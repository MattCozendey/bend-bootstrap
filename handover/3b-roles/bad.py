# writes the wrong versions of the shared code that the trials must catch
import re
S=".cache/merge/scratch/"
t=open("src/Targets/shared/roles/block.bend",encoding="utf8").read()
t=t.replace("import ../../../","import ../src/").replace("import ./","import ../src/Targets/shared/roles/")
a="Rt.If1(Nt.Test.arr{}, w, No(), Rt.If1(Nt.Test.is_ctor{}, w, ctor, rest))"
assert t.count(a)==1
open(S+"block_bad.bend","w",encoding="utf8",newline="\n").write(t.replace(a,"Rt.If1(Nt.Test.arr{}, w, Leaf(b, zero, Cd.Exp.u32(Tag.opq())), Rt.If1(Nt.Test.is_ctor{}, w, ctor, rest))"))
m=open(S+"module.bend",encoding="utf8").read(); b="../src/Targets/shared/roles/block.bend"; assert m.count(b)==1
open(S+"module_bad.bend","w",encoding="utf8",newline="\n").write(m.replace(b,"./block_bad.bend"))

# the main whose collector forgets the slots, but not Reg.next
D="src/Targets/shared/roles/"
def imp(t): return t.replace("import ../../../","import ../src/").replace("import ./","import ../"+D)
t=open(D+"collect.bend",encoding="utf8").read()
a="Rt.W(Nt.Wd.nil{})"
x="Nt.Ins.call{Rt.Rt.copy(), [Rt.Plus(a, Rt.N(1n)), Rt.A(Ss.Slots.values(s)), Ss.Exp.used()], c}"; assert t.count(x)==1
open(S+"collect_bad.bend","w",encoding="utf8",newline="\n").write(imp(t.replace(x,"Nt.Ins.call{Rt.Rt.copy(), [Rt.Plus(a, Rt.N(1n)), Rt.A(Ss.Slots.values(s)), Rt.N(0n)], c}")))
t=imp(open(D+"main.bend",encoding="utf8").read()); b="../"+D+"collect.bend"; assert t.count(b)==1
open(S+"main_bad.bend","w",encoding="utf8",newline="\n").write(t.replace(b,"./collect_bad.bend"))
m=open(S+"book.bend",encoding="utf8").read(); b="../src/Targets/shared/roles/main.bend"; assert m.count(b)==1
open(S+"book_bad.bend","w",encoding="utf8",newline="\n").write(m.replace(b,"./main_bad.bend"))
