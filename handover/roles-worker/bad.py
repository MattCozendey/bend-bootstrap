# wrong versions of the helper that the trials must catch, as modes 4 to 7 of the test program
import sys
S=sys.argv[1] if len(sys.argv)>1 else "scratch/"
src=open("src/Targets/shared/roles/worker.bend",encoding="utf8").read().replace("import ../../../","import ../src/").replace("import ./","import ../src/Targets/shared/roles/")
def m(name,a,b,n=1):
    assert src.count(a)==n,(name,src.count(a))
    open(S+name+".bend","w",encoding="utf8",newline="\n").write(src.replace(a,b))
m("w_cancel","Ma.Low.put(Busy.at(), Rt.N(0n), Nt.Ins.set{Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), ok})","ok")
m("w_stop","Rt.N(Turns.most())}, Rt.N(Turns.most()),\n","Rt.N(Turns.most())}, Rt.N(1000000n),\n")
m("w_roots","Co.Runtime.funs(~Collect.room, ~(a => n => x => Collect.then(a, n, x)), Code.alloc(b), memory)","Rt.Runtime.funs.of(Ss.Layout.role(memory))")
m("w_queue","Queue.put(b, i, Rt.L(3n), w, ok)","Queue.put(b, i, Rt.N(1n), w, ok)")
t=open(S+"wbook.bend",encoding="utf8").read()
names=["w_cancel","w_stop","w_roots","w_queue"]
t=t.replace("import ../src/Targets/shared/roles/worker.bend as Wo\n","import ../src/Targets/shared/roles/worker.bend as Wo\n"+"".join(f"import ./{n}.bend as M{i}\n" for i,n in enumerate(names)))
a="    case _:\n      names(Nm.Prog.names(p))"; assert t.count(a)==1
t=t.replace(a,"".join(f"    case {i+4}n:\n      link(M{i}.Prog.worker(~Tune.layout(), ~Tune.limits(), p))\n" for i in range(4))+a)
open(S+"wbook_bad.bend","w",encoding="utf8",newline="\n").write(t)
