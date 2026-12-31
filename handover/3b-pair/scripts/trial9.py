import sys
s=open('gen/trial9.tpl',encoding='utf8').read(); n=10; t=[3,5,9]
s=s.replace('SIZE',str(n)).replace('THREE',', '.join(map(str,t))).replace('REV',', '.join(map(str,reversed(t))))
for a in sys.argv[1:]:
    k,x,y=a.split(':')
    if k=='same': s+=f"\ndef same{x}_{y}() -> {{rounds({x}n) == rounds({y}n) : State}}:\n  {{==}}\n"
    if k=='count': s+=f"\ndef count{x}() -> {{State.count(rounds({x}n)) == {y} : Count}}:\n  {{==}}\n"
    if k in('blocks','calls','bodies'): s+=''.join(f"\ndef {k}{x}_{v}() -> {{Count.{k}(State.count(rounds({x}n))) == {v}n : Nat}}:\n  {{==}}\n" for v in range(int(y)))
    if k=='sizes': s+=f"\ndef sizes{x}_{y}() -> {{State.sizes(rounds({x}n)) == State.sizes(rounds({y}n)) : List<&2, Nat>}}:\n  {{==}}\n"
    if k=='eq': s+=f"\ndef eq{x}_{y}() -> {{State.count(rounds({x}n)) == State.count(rounds({y}n)) : Count}}:\n  {{==}}\n"
open('pair9/src/Targets/Pair/trial.bend','w',encoding='utf8',newline='').write(s)
