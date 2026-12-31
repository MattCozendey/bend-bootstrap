# the merge driver of size-join.py: BASE OURS THEIRS PATH. It writes the names of numbers out in all three, then merges them as git does
import sys,subprocess,importlib.util,os
s=importlib.util.spec_from_file_location('n',os.path.join(os.path.dirname(os.path.abspath(__file__)),'size-names.py')); n=importlib.util.module_from_spec(s); s.loader.exec_module(n)
b,o,t,path=sys.argv[1:5]
rd=lambda p:open(p,encoding='utf8',newline='').read()
def wr(p,x): open(p,'w',encoding='utf8',newline='').write(x)
if path.endswith('proofs/nums.bend') and 'Shared' in path or path.endswith('weight_nums.bend'):
    v=n.numbers(rd(o))|n.numbers(rd(t)); head=rd(o)[:rd(o).index('\ndef ')]
    wr(o,head+''.join(f'\ndef n{x}() -> Nat:\n  {x}n\n' for x in sorted(v))); sys.exit(0)
for p in (b,o,t): wr(p,n.plain(rd(p),path))
sys.exit(1 if subprocess.run(['git','merge-file','--marker-size=7','-L','ours','-L','base','-L','theirs',o,b,t]).returncode else 0)
