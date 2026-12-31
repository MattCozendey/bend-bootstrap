import re,pathlib
D="SCRATCH/host/"
M="REPO/.cache/merge/"
P="src/Targets/Pair/Model/proofs/"
RUN="Start.sized, Drive.sized, Drive.keeps, Table.keeps, Table.back, Table.clean(registry(e0)), Fine(e0)"
L=[
("1. STABLE VIEWS",[
("views","region.keeps","1a. While a range stays in the table at the same place, and no Request.stop named its owner, bytes that could be read before can be read after, and they are the same. A private range needs only its place. An ended slot counts as not stopped.",RUN+", Private.stays"),
("views","range.reads","1a. A range of a machine that is in the table can be read, unless a Request.stop named its owner.",RUN),
("views","region.stays","1a, the way back. Bytes that are read from a range are the ones it had at each state before, as long as the table had it at the same place.",RUN+", Private.stays"),
("views","view.stays","1b. The bytes under a view of slot k stay until k is collected, whatever happens to the range or to its owner. No exception.",RUN),
("launch","launch.gets","1c. A launch whose answer is not wrong gives its slice the bytes that the ranges of its input have in the host before the launch, in the order of the input. Each range that is bound has a view, and the result of this slice waits in the slot.","Table.keeps, Table.back, Private.stays, Fine(e0)"),
("sized","host.sized","At the start and after each request, each machine that the host can read is Sized.","Start.sized, Drive.sized, Table.keeps, Fine(e0)"),
("safe","held.no","No byte of a range of the table or of a view is safe to write for the machine that owns it. An empty range has no byte.","none"),
("safe","pinned.has","A view names its owner, so Host.stop refuses that owner.","none"),]),
("2. PORTS",[
("ports","ports.count","2a. The number in Port.idle is the number of Between views of running slots on this owner. A port that runs has none.","none"),
("ports","stop.frees","2b. The end of the views of a slot never fails: it never frees a reader twice.","none"),
("ports","read.is_idle","2c. A slot with a Between reader is never launched.","none"),]),
("3. NO RESULT BEFORE ITS TIME",[
("results","result.waits","3a. The result that waits in a slot is the one of its last launch, whatever comes before the collect.","none"),
("hidden","result.is_hidden","3b. A request that is not the collect of k gives the same answer for each result that waits in the running slot k, and does the same to the rest. (Its premise that k runs is given by launch.runs.)","none"),
("collect","results.are_hidden","3b for a list of requests.","none"),
("collect","launch.runs","From a launch whose answer is not wrong until the collect of its slot, the slot runs.","none"),
("collect","collect.is_launch","3c. The answer of a collect is the publication of what the drive gave at the last launch of this slot, with the keep and the input of that request.","none"),]),
("4. WHICH ENDS END THE LOOP",[
("results","wrong.is_last","4a. A request with the answer unsupported or not_done is the last one, for each coordinator. The Loop gives the host of this request back. trap and no_result go on to the coordinator.","none"),
("results","forbidden.is_seen","4b. A slice with a forbidden step gives unsupported as the answer of its launch, and the host stays as it was.","none"),
("results","forbidden.is_last","4d. A slice with a forbidden step ends the Loop at its launch, for each coordinator.","none"),
("collect","collect.is_launch","Every other end, a trap too, is seen only at its collect: this is 3c, which now holds for all ends. (4c is gone, since a wrong end may wait now.)","none"),
("alone","uncollected.is_unseen","4e, new. While slot k runs and the Loop never collects it, its result changes nothing: the end of the Loop, each other answer and the rest of the host are the same for each result, be it a reply, a halt or a trap.","none"),
("alone","launch.is_unseen","4e from a launch on: the same for the slice that this launch started.","none"),])]
src={}
def sig(n,d):
    t=src.setdefault(n,open(D+n+".txt",encoding="utf8").read())
    i=t.index("\ndef %s("%d)+1
    out=[]
    for l in t[i:].split("\n"):
        out.append(l)
        if l.endswith(":"): break
    return "\n".join("    "+x for x in out)
def res(n):
    f=pathlib.Path(M+"sup3b-hp-%s.log"%n)
    m=re.search(r"DONE ok=(\d+) fail=(\d+)",f.read_text(encoding="utf8",errors="replace"))
    return "sup3b-hp-%s.log: %s ok, %s fail"%(n,m.group(1),m.group(2))
o='''THE LEMMAS ON THE TRUSTED HOST OF A PAIR
Text: src/Targets/Pair/Model/host.bend. Proofs: %s*.bend, branch merge/3b-parts, commit @COMMIT.
Checked with tools/bend-synth/chk.sh, file by file. NOT checked: our solver, the Lean kernel, a clean archive, and any use with a real adapter.

HOW TO READ THE STATEMENTS
$P  the 12 template parameters E, X, registry, change, route, read, local, start, drive, publish, ask, external. $A the same as arguments, $A0 without the ~.
$TS the machine and table duties: ~Sized, ~Fine, ~from: Start.sized, ~grows: Drive.sized, ~stays: Drive.keeps, ~holds: Table.keeps, ~back: Table.back.
$FD the table duties: ~Fine, ~holds: Table.keeps, ~back: Table.back, ~private: Private.stays.
A list of requests has its LAST request first. S.Host.after(h, qs) is the host after qs. S.Host.opened(e0) is the start.

THE DUTIES (proofs/facts.bend). They are the only premises about the outside. Sized and Fine are free: each adapter or session chooses them.
  Adapters:  Start.sized, Drive.sized, Drive.keeps
  Storage:   Table.keeps, Table.back, Private.stays, and at the start Table.clean(registry(e0)) and Fine(e0)
Other premises in a statement say WHICH case it is about (which range, which slot, no collect of k between). They are not facts that somebody must prove about each run.
'''%P
for h,ds in L:
    o+="\n"+h+"\n"+"-"*len(h)+"\n"
    for n,d,s,p in ds:
        o+="\n%s (%s%s.bend)\n  %s\n  Duties: %s\n  Log: %s\n%s\n"%(d,P,n,s,p,res(n),sig(n,d))
a=open(D+"alone.txt",encoding="utf8").read()
def body(d):
    i=a.index("\ndef %s("%d)+1; return "\n".join("    "+x for x in a[i:a.index("\n\n",i)].split("\n"))
o+="\nTHE WORDS OF 4e\n---------------\n"+"\n\n".join(body(d) for d in ["collects.at","collects.next","Loop.collects","Same","Unseen"])+"\n"
o+=open(D+"list_tail.txt",encoding="utf8").read()
import subprocess
c=subprocess.run(["git","-C","WORKTREE","rev-parse","--short=8","HEAD"],capture_output=True,text=True).stdout.strip()
open(M+"pair-host-laws.txt","w",encoding="utf8",newline="\n").write(o.replace("@COMMIT",c).replace("@LAWS","%s ok, %s fail"%re.search(r"DONE ok=(\d+) fail=(\d+)",open(M+"sup3b-hlaws.log",encoding="utf8",errors="replace").read()).groups()))
