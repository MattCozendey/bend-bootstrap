# Shows that the step "Edit and homes" changes only names in the trusted text below the laws of Link/numbers.bend. usage: editnames.py BASE
import subprocess,sys,re
W='WORKTREE/'; b=sys.argv[1]
old=lambda p:subprocess.run(['git','-C',W,'show',f'{b}:{p}'],capture_output=True,text=True,encoding='utf8',check=True).stdout
new=lambda p:open(W+p,encoding='utf8').read()
def one(t,h):
    m=re.search(r'^'+re.escape(h)+r'.*?(?=\n\n|\Z)',t,re.M|re.S); assert m,h; return m[0].rstrip()
N='src/Targets/Wasm/Link/numbers.bend'; L='src/Targets/Wasm/Link/impl.bend'; H='src/Targets/shared/homes.bend'; BE='src/Targets/shared/backend.bend'
t=old(N)
for x,y in [('Lk.Home.cmp','Hm.Home.cmp'),('List<&2, Lk.Edit>','List<&2, Be.Edit<Ob.Obj>>'),('Lk.Edit{','Be.Edit{'),('import ../../shared/parts.bend as Pt\n','import ../../shared/parts.bend as Pt\nimport ../../shared/backend.bend as Be\n')]:
    print('uses of',x.strip().split('\n')[0],':',t.count(x)); t=t.replace(x,y)
print('numbers.bend, whole file: old text with these names == new text:',t==new(N))
print('type Edit, old:',' '.join(one(old(L),'type Edit').split())); print('type Edit, new:',' '.join(one(new(BE),'type Edit<').split()))
for d in('def Side.rank(','def Home.cmp('):
    o,n=one(old(L),d),one(new(H),d); print(d[4:-1],'same text:',o==n); print(o)
    if o!=n: print(n)
for d in('def Home.is_eq(','def Parts.edits('):
    print('OLD'); print(one(old(N),d)); print('NEW'); print(one(new(N),d))
print('laws in numbers.bend:',len(re.findall(r'^law ',new(N),re.M)),'- law texts equal:',re.findall(r'^law .*?(?=\n\n|\Z)',old(N),re.M|re.S)==re.findall(r'^law .*?(?=\n\n|\Z)',new(N),re.M|re.S))
