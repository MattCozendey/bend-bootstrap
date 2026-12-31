# usage: model-compare.py REPO [COMMIT | worktree] [OUT]: compares every def below main's runs of the two machines with the branch's, the runs included.
# Main is 44b0df73. A def is the same when its text is the same, line by line and with its indent, after the renames below; comments and blank
# lines do not count, and each name is read with the file that it comes from. It fails (exit 1) on a def that differs and is not in PROVEN, on a def of either side
# that has no partner, on a rename that nothing uses, and on two of main's names in one run that go to one of ours.
# With OUT it writes there each def that is not word for word main's, with its way.
import hashlib,re,subprocess,sys
from pathlib import Path
R=sys.argv[1]; NEW=sys.argv[2] if len(sys.argv)>2 else 'HEAD'; OLD='44b0df73'

# main's file -> ours. A file that is not here has no partner.
FILES={
 'src/Wasm/impl.bend':                         'src/Targets/Wasm/Model/impl.bend',
 'src/Wasm/shared/decode.bend':                'src/Targets/Wasm/Model/shared/decode.bend',
 'src/Wasm/shared/exec.bend':                  'src/Targets/Wasm/Model/shared/exec.bend',
 'src/Wasm/shared/valid.bend':                 'src/Targets/Wasm/Model/shared/valid.bend',
 'src/Wasm/shared/shared/memory.bend':         'src/Targets/Wasm/Model/shared/shared/memory.bend',
 'src/Wasm/shared/shared/syntax.bend':         'src/Targets/Wasm/Model/shared/shared/syntax.bend',
 'src/Wasm/shared/shared/num/simd.bend':       'src/Targets/Wasm/Model/shared/shared/num/simd.bend',
 'src/Spirv/impl.bend':                        'src/Targets/Spirv/Model/impl.bend',
 'src/Spirv/shared/decode.bend':               'src/Targets/Spirv/Model/shared/decode.bend',
 'src/Spirv/shared/dispatch.bend':             'src/Targets/Spirv/Model/shared/dispatch.bend',
 'src/Spirv/shared/lane.bend':                 'src/Targets/Spirv/Model/shared/lane.bend',
 'src/Spirv/shared/memory.bend':               'src/Targets/Spirv/Model/shared/memory.bend',
 'src/Spirv/shared/valid.bend':                'src/Targets/Spirv/Model/shared/valid.bend',
 'src/Spirv/shared/value.bend':                'src/Targets/Spirv/Model/shared/value.bend',
 'src/Spirv/shared/shared/syntax.bend':        'src/Targets/Spirv/Model/shared/shared/syntax.bend',
 'src/Spirv/shared/shared/tree.bend':          'src/Targets/Spirv/Model/shared/shared/tree.bend',
 'src/Shared/shared.bend':                     'src/Shared/shared.bend',
 'src/Shared/f32.bend':                        'src/Shared/f32.bend',
 'src/Shared/num/int.bend':                    'src/Shared/num/int.bend',
 'src/Shared/num/float.bend':                  'src/Shared/num/float.bend',
}
W,S,M='src/Wasm/impl.bend','src/Spirv/impl.bend','src/Wasm/shared/shared/memory.bend'
O,T,N='src/Targets/shared/outcome.bend','src/Shared/bittree.bend','src/Targets/Wasm/Model/shared/shared/memory.bend'
# main's name -> ours, by run. All other names stay.
NAMES={
 'WASM':{
  (W,'Wasm.SessionOutcome'):                  (O,'Outcome'),
  (W,'Wasm.SessionOutcome.halt'):             (O,'Outcome.halt'),
  (W,'Wasm.SessionOutcome.yield'):            (O,'Outcome.yield'),
  (W,'Wasm.SessionOutcome.out_of_memory'):    (O,'Outcome.out_of_memory'),
  (W,'Wasm.SessionOutcome.out_of_stack'):     (O,'Outcome.out_of_stack'),
  (W,'Wasm.SessionOutcome.refused'):          (O,'Outcome.refused'),
  (W,'Wasm.SessionOutcome.no_result'):        (O,'Outcome.no_result'),
  (W,'Wasm.SessionOutcome.unsupported'):      (O,'Outcome.unsupported'),
  (W,'Wasm.SessionOutcome.trap'):             (O,'Outcome.trap'),
  (W,'Wasm.SessionOutcome.not_done'):         (O,'Outcome.not_done'),
  (M,'Wasm.Bytes'):                           (N,'Wasm.Bytes','(',')'),
  (M,'Wasm.Bytes.zero'):                      (T,'BitTree.none'),
  (M,'Wasm.Bytes.byte'):                      (T,'BitTree.leaf'),
  (M,'Wasm.Bytes.node'):                      (T,'BitTree.node'),
 },
 'SPIR-V':{
  (S,'Spirv.Outcome'):                        (O,'Outcome'),
  (S,'Spirv.Outcome.halt'):                   (O,'Outcome.halt'),
  (S,'Spirv.Outcome.yield'):                  (O,'Outcome.yield'),
  (S,'Spirv.Outcome.out_of_memory'):          (O,'Outcome.out_of_memory'),
  (S,'Spirv.Outcome.refused'):                (O,'Outcome.refused'),
  (S,'Spirv.Outcome.no_result'):              (O,'Outcome.no_result'),
  (S,'Spirv.Outcome.unsupported'):            (O,'Outcome.unsupported'),
  (S,'Spirv.Outcome.not_done'):               (O,'Outcome.not_done'),
 }}
# types whose declaration is another: the whole text of each side, read by eye. A case that only ours has must not occur below our run.
TYPES={
 (M,'Wasm.Bytes'):('type Wasm.Bytes is Data:\n  Wasm.Bytes.zero{}\n  Wasm.Bytes.byte{b: Word(8n)}\n  Wasm.Bytes.node{lo: Wasm.Bytes, hi: Wasm.Bytes}',
   {(N,'Wasm.Bytes'):'def Wasm.Bytes() -> Data:\n  Bt.BitTree<Word(8n)>',
    (T,'BitTree'):'type BitTree<-V: Data> is Data:\n  BitTree.none{}\n  BitTree.leaf{v: V}\n  BitTree.node{lo: BitTree<V>, hi: BitTree<V>}'},[]),
}
RUNS=[('WASM',(W,'Wasm.run_session')),('SPIR-V',(S,'Spirv.run'))]
# main's defs that the branch has not, and why. They must not be below a run above.
GONE=[(W,k,'the run of one input: turns.bend "run" proves it equal to one turn of run_session') for k in(
 'Wasm.run','Wasm.run.status','Wasm.run.ran','Wasm.run.written','Wasm.run.written32','Wasm.run.input.of','Wasm.run.input','Wasm.run.alloced.if',
 'Wasm.run.alloced','Wasm.run.sized','Wasm.run.instance','Wasm.run.made')]

# defs of ours with another text than main's, each proven equal to main's text for all inputs, with no premise: old-texts/num.bend, the lemma of the
# same name. The compiler's own float code (src/Compiler/Prims) is built on their new text. The number is the hash of our text that was proven, so a
# later change of it fails here too.
I,F='src/Shared/num/int.bend','src/Shared/num/float.bend'; C='src/Shared/ctrl.bend'
PROVEN={
 (I,'Int.mod_width.step'):          '33cb6c3af22793df',
 (I,'Int.cmp_s'):                   '3d731dabd7a972a9',
 (I,'Int.abs'):                     'c32431acc08380a2',
 (I,'Int.div_s'):                   '4557f5b587f6a3d7',
 (I,'Int.rem_s'):                   'cdae81bbdaf08de8',
 (I,'Int.shr_s.of'):                '215b15a538b28d61',
 (I,'Int.shr_s.go'):                'bb1fdd66aca90061',
 (I,'Int.ctz'):                     'a70cd5638b1ddd51',
 (I,'Int.sat_s'):                   '0b213eabdf769bc3',
 (I,'Int.sat_u'):                   '3c5ebd0e4ff562ef',
 (F,'Float.minmax'):                '1249770998ca2dab',
 (F,'Float.order'):                 'd8a565fb1f8bdd56',
 (F,'Float.order.of'):              '5dcbe95469bd621c',
 (F,'Float.sum.of'):                'b61cf8858d8a1af5',
 (F,'Float.trunc_sat_u.of'):        '1cfcca10fa824109',
 (F,'Float.trunc_sat_s.of'):        'e665578d7e65a51b',
 (F,'Float.to_int.num'):            '3a7cb20401ff5b52',
 (F,'Float.trunc_u.of'):            '4a16adfc25512ff3',
 (F,'Float.trunc_s.of'):            'fe7f816c32a8cd05',
 (F,'Float.convert_s'):             'ed739dd99e2206b6',
 (F,'Float.Real.integral'):         'bb6495dcf3242c74',
}
# helpers that only main's text of a def above calls, and that only ours calls
HELPERS_OLD=[
 (I,'Int.div_s.if'),
 (I,'Int.rem_s.if'),
 (I,'Int.ctz.if'),
 (I,'Int.sat.pick'),
]
HELPERS_NEW={
 (I,'Int.shr_s.loop'):              '2cee947065f4cc3a',
 (F,'Float.sum.order'):             '2c5e17a39bc353b7',
 (C,'If'):                          'bb1f5a85e9c05be5',
 (C,'Pick.lazy'):                   '4edaf40d9555e112',
 (C,'And.then'):                    'e22df3b89e0e4855',
 (C,'Or.then'):                     '7afb21fe7f1cfe06',
}

TOKEN=re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|#.*|[A-Za-z_][\w.]*|\d\w*|\s+|.')
class Side:
    def __init__(s,at): s.at=at; s.files={}
    def text(s,p):
        if s.at=='worktree': return (Path(R)/p).read_text(encoding='utf8')
        return subprocess.run(['git','-C',R,'show',f'{s.at}:{p}'],capture_output=True,check=True).stdout.decode('utf8')
    def load(s,p):
        if p in s.files: return s.files[p]
        im,ds,own,cur={}, {}, {}, None
        for l in s.text(p).split('\n'):
            m=re.match(r'import (\S+) as (\w+)',l)
            if m:
                q=(Path(p).parent/m[1]).as_posix().split('/'); o=[]
                for x in q: o.pop() if x=='..' else o.append(x) if x!='.' else None
                im[m[2]]='/'.join(o); continue
            m=re.match(r'(def|type|law) ([\w.]+)',l)
            if m:
                cur=m[2]
                if cur in ds: sys.exit(f'{p}: {cur} twice')
                ds[cur]=[]; own[cur]=cur
            elif re.match(r'\S',l) and not l.startswith(('#','import ',')')): sys.exit(f'{p}: a line that this script cannot read: {l}')
            if cur is None or l.startswith('#'): continue
            t=''.join(x for x in TOKEN.findall(l) if not x.startswith('#')).rstrip()
            if t:
                ds[cur].append(t)
                c=re.match(r'  ([\w.]+)\{',t)
                if ds[cur][0].startswith('type') and c: own[c[1]]=cur
        s.files[p]=(im,ds,own); return s.files[p]
    def lines(s,i):
        im,ds,own=s.load(i[0]); out=[]
        for l in ds[i[1]]:
            r=[]
            for x in TOKEN.findall(l):
                a,_,b=x.partition('.')
                r.append((im[a],b) if a in im and b and re.match(r'[A-Za-z_]',x) else (i[0],x) if x in own else x)
            out.append(r)
        return out
    def owner(s,i):
        o=s.load(i[0])[2]
        if i[1] not in o: sys.exit(f'{i[0]}: no {i[1]}')
        return (i[0],o[i[1]])
    def below(s,root):
        seen={root:None}; todo=[root]
        while todo:
            for l in s.lines(todo.pop()):
                for x in l:
                    if isinstance(x,tuple) and s.owner(x) not in seen: seen[s.owner(x)]=None; todo.append(s.owner(x))
        return seen
    def raw(s,i): return '\n'.join(s.load(i[0])[1][i[1]])
A,B=Side(OLD),Side(NEW); bad=0; met=set(); ways=[]
def fail(*a):
    global bad; bad+=1; print('FAIL',*a)
for run,root in RUNS:
    names=NAMES[run]; used=set(); image={}
    def to(i):
        used.add(i); r=names.get(i) or ((FILES[i[0]],i[1]) if i[0] in FILES else ('no partner file',)+i)
        if image.setdefault(r[:2],i)!=i: fail(run,'two of main\'s names go to one of ours:',i,image[r[:2]],'->',r[:2])
        return [r[:2],*r[2:]]
    a,b=A.below(root),B.below(to(root)[0]); same=0; proven=0; paired=set(); diff=[]
    for i in a:
        if i in TYPES:
            old,new,_=TYPES[i]
            for j,t in new.items():
                paired.add(j)
                if B.raw(j)!=t: fail(run,'the text of',j,'is not the one read by eye')
            if A.raw(i)!=old: fail(run,'the text of',i,'is not the one read by eye')
            print(run,'TYPE READ BY EYE',i[1]); continue
        j=to(i)[0]; paired.add(j)
        if j not in b: diff.append((i,'has no partner below our run')); continue
        want=[[y for x in l for y in (to(x) if isinstance(x,tuple) else [x])] for l in A.lines(i)]
        have=B.lines(j)
        if want==have:
            same+=1; k=sorted({x[1] for l in A.lines(i) for x in l if isinstance(x,tuple) and x in names})
            if k: ways.append((run,'SAME TEXT AFTER THE RENAME OF '+', '.join(k),i,j))
            continue
        extra=[l for l in have if l not in want]
        if A.raw(i).startswith('type') and have[0]==want[0] and [l for l in have if l in want]==want:
            cs=[next(x for x in l if isinstance(x,tuple)) for l in extra]
            hit=[(k,c) for k in b if k!=j for l in B.lines(k) for c in cs if c in l]
            print(run,'TYPE WITH MORE CASES',i[1],'->',j[1],'more:',[c[1] for c in cs],'used below our run by',sorted({k[1] for k,_ in hit}) or 'nothing')
            if hit: diff.append((i,'has more cases, and our run uses them'))
            continue
        diff.append((i,'differs'))
    def callers(side,seen,k): return [i for i in seen if i!=k and any(k==side.owner(x) for l in side.lines(i) for x in l if isinstance(x,tuple))]
    for i,w in diff:
        if i in PROVEN and w=='differs': proven+=1; met.add(i); ways.append((run,'ANOTHER TEXT, PROVEN EQUAL FOR ALL INPUTS: old-texts/num.bend, '+i[1],i,to(i)[0]))
        elif i in HELPERS_OLD and all(c in PROVEN for c in callers(A,a,i)): met.add(i)
        else: fail(run,i[0],i[1],w)
    for j in b:
        if j in paired: continue
        if j in HELPERS_NEW and all(c in {**PROVEN,**HELPERS_NEW} for c in callers(B,b,j)): met.add(j)
        else: fail(run,j[0],j[1],'only below our run')
    for i in names:
        if i not in used and i not in a: fail(run,'a rename that nothing uses:',i)
    for f,k,_ in GONE:
        if (f,k) in a: fail(run,k,'is listed as gone, but is below main\'s run')
    print(run,'below main\'s run',len(a),'| below ours',len(b),'| same text',same,'| another text, proven equal',proven)
for i in [*PROVEN,*HELPERS_OLD,*HELPERS_NEW]:
    if i not in met: fail(i[1],'is listed, but nothing differs there')
for i,h in {**PROVEN,**HELPERS_NEW}.items():
    if hashlib.sha256(B.raw(i).encode()).hexdigest()[:16]!=h: fail(i[1],'is not the text that was proven')
have=B.load(FILES[W])[1]
for f,k,why in GONE:
    if k in have: fail(k,'is listed as gone, but we have it')
one=A.below((W,'Wasm.run')); two=A.below(RUNS[0][1]); lone=[i for i in one if i not in two and i not in TYPES]
listed={(f,k) for f,k,_ in GONE}
for i in lone:
    if i in listed: continue
    j=(FILES.get(i[0]),i[1]); fail('Wasm.run',i[1],'is below Wasm.run only, and not listed as gone')
for i in listed:
    if i not in one: fail('Wasm.run',i[1],'is listed as gone, but is not below Wasm.run')
print('Wasm.run: below it',len(one),'| not below run_session',len(lone),'| listed as gone',len(listed))
if len(sys.argv)>3:
    by={}
    for run,w,i,j in ways: by.setdefault((w,i,j),[]).append(run)
    with open(sys.argv[3],'w',encoding='utf8',newline='\n') as f:
        for (w,i,j),rs in sorted(by.items(),key=lambda x:(not x[0][0].startswith('ANOTHER'),x[0][1])):
            f.write(f"{i[1]} ({i[0]}), below {' and '.join(rs)}\n  {w}\n"+(f'OLD\n{A.raw(i)}\nNEW\n{B.raw(j)}\n' if w.startswith('ANOTHER') else ''))
print('FAILED' if bad else 'PASSED',bad); sys.exit(bool(bad))
