# usage: review.py REPO NEW: writes .cache/merge/frozen-review.txt from the verdicts below and the texts of git (44b0df73 against NEW, "." is the worktree)
import subprocess,re,sys,os
repo,new=sys.argv[1:3]; old='44b0df73'
M='@REPO@/.cache/merge'
def show(rev,f):
    if rev=='.': return open(f'{repo}/{f}',encoding='utf8').read()
    return subprocess.run(['git','-C',repo,'show',f'{rev}:{f}'],capture_output=True).stdout.decode('utf8')
def decl(rev,f,k):
    t=show(rev,f); m=re.search(r'^(?:law|def) '+re.escape(k)+r'(?=[(:<]).*\n(?:(?:[ \t]+.*|\)?.*->.*:|)\n)*',t,re.M)
    return f'{f}:{t[:m.start()].count(chr(10))+1}\n'+m.group(0).rstrip() if m else f'{f}: {k} NOT FOUND'
th={}
for s in open(f'{M}/t4-review/theorems.txt',encoding='utf8').read().split('##')[1:]:
    n,rest=s.split('\n',1); o,w=rest.split('\nNEW ',1) if '\nNEW ' in rest else (rest,''); th[n]=(o[4:].strip(),w.strip())
chain=['theorem Supersolver.chain (h : Chain B wc) : Book.Sound B ∧ (∃ n, interp B n (write (prune B)) = some (wc, n)) ∧\n    ∀ C, Judged B wc C → Book.Sound C']
th['Supersolver.chain']=('src/Solver/Chain.lean:49\n'+chain[0],)*2
TR='TRUSTED'
P='src/Compiler/'; Q='src/Targets/'
# laws: number, name, old (file, decl), new [(file, decl)], class, reason
W=[(Q+'Wasm/spec.bend','right'),(Q+'Wasm/spec.bend','Right'),(Q+'Wasm/spec.bend','Engine.is_open'),(Q+'Wasm/spec.bend','Engine.is_open.of'),(Q+'Wasm/spec.bend','Outcome.is_limit'),(Q+'shared/target.bend','Right')]
S=[(Q+'Spirv/spec.bend','right'),(Q+'Spirv/spec.bend','Right'),(Q+'shared/target.bend','Right')]
laws=[
(1,'law_seals',('src/Solver/Program/proofs/main.bend','law_seals'),[('src/Solver/Program/proofs/main.bend','law_seals')],'SAME MEANING','Type and program are the same text. Below it only Unpack.part changed: the item with i parts after it is now the item i of the reversed list. For p in front of rest, p is found exactly at i = length(rest), else the search goes on in rest, and past the end there is none, in both.'),
(2,'law_part',('src/Solver/Program/proofs/main.bend','law_part'),[('src/Solver/Program/proofs/main.bend','law_part')],'SAME MEANING','As law 1.'),
(3,'Law.Seals',('src/Solver/Core/proofs/seal_proof.bend','Law.Seals'),[('src/Solver/Core/proofs/seal_proof.bend','Law.Seals')],'SAME TEXT','The type, and all 256 defs under it at 13a69a21, compare equal.'),
(4,'Law.Module.Seals',('src/Front/Gate/proof.bend','Law.Module.Seals'),[('src/Front/Gate/proof.bend','Law.Module.Seals')],'SAME MEANING','Only paths differ in the statement and in Gate. Its closure holds the body of the compiler, which did change: the law says the same about the new compiler. The changed helpers are listed one by one in the reading of 13a69a21 (folder t4-compare, and frozen-reasons.txt of the earlier pass).'),
(5,'no_wrong_result',(P+'Wasm/spec.bend','no_wrong_result'),W,'SAME MEANING','Now the first part of the law right, at rs = [] and out of a halt with no requests. A run of one turn is a session with no replies; its other ends are never the trace of a result. The program was Compiler.compile(p); right names Bytes.build(n, p) for each n, and Compiler.compile(p) is Bytes.build(Compiler.fuel(), p) by definition. right is wider (each n, each session). The step from Bytes.build to Compiler.compile is not in the frozen Bend law any more, but Lean asks it (compilerLaw in Trusted).'),
(6,'no_wrong_trace',(P+'Wasm/spec.bend','no_wrong_trace'),W+[(Q+'shared/target.bend','NoWrongTrace')],'SAME MEANING','The first of the four parts of right. The body is the old Module.NoWrongTrace with the machine as an argument, and with n and f in the other order of two universal quantifiers.'),
(7,'every_function_has_the_right_origin',(P+'Wasm/Build/spec.bend','every_function_has_the_right_origin'),[(Q+'Wasm/Build/spec.bend','every_function_has_the_right_origin')],'SAME MEANING','Statement: names only, and Out.obj now names its type of object (Ob.Obj). Below it the tables of homes and labels moved to Targets/shared with the same lookups, and the table of functions counts from 0 and not from 1 (the same number for each function that a module defines).'),
(8,'spirv no_wrong_trace',(P+'Spirv/spec.bend','no_wrong_trace'),S+[(Q+'shared/target.bend','NoWrongTrace')],'SAME MEANING','The first part of right for SPIR-V.'),
(9,'spirv no_other_failure',(P+'Spirv/spec.bend','no_other_failure'),S+[(Q+'shared/target.bend','NoOtherFailure')],'SAME MEANING','The second part. The ends that count as limits are those that the old law listed for SPIR-V (is_limit); running out of a call stack is not one of them.'),
(10,'spirv enough_memory',(P+'Spirv/spec.bend','enough_memory'),S+[(Q+'shared/target.bend','EnoughMemory')],'SAME MEANING','The third part. is_open and is_enough are the old premises on the driver and on the memory, as Bool tests.'),
(11,'spirv in_subset',(P+'Spirv/spec.bend','in_subset'),S+[(Q+'shared/target.bend','InSubset')],'SAME MEANING','The fourth part.'),
(12,'a_spirv_comes_from_a_good_part',('src/Front/Gate/spec.bend','a_spirv_comes_from_a_good_part'),[('src/Front/Gate/spec.bend','a_spirv_comes_from_a_good_part')],'NAMES OR PLACES','Only the path of the SPIR-V compiler.'),
]
W1='old-texts/proof_wasm.bend'; S1='old-texts/proof_spirv.bend'; R1='old-texts/reads.bend'
PROOF={1:(R1,'same_part: the same part for all i and all lists'),2:(R1,'same_part'),5:(W1,'old_wasm.no_wrong_result, the text of main, from right only; and no_other_failure, enough_memory, in_subset of one run; turns.bend run and programs.bend gives, need: the old run, gives and need equal the new ones at rs = [] and ns = [n], for all inputs'),
6:(W1,'old_wasm.no_wrong_trace, and the three other laws of sessions'),4:('old-texts/proof_gate.bend','both ways'),12:('old-texts/proof_gate.bend','the text of main from the new one'),7:('old-texts/proof_origin.bend','L.every_function_has_the_right_origin: the text of main, word for word, for every n and ds, and to_new for the way back. No bound on the number of a function'),
8:(S1,'old_spirv.no_wrong_trace'),9:(S1,'old_spirv.no_other_failure'),10:(S1,'old_spirv.enough_memory'),11:(S1,'old_spirv.in_subset')}
cf=f'{M}/t4-review/checked.txt'; CHECKED=open(cf).read().split() if os.path.exists(cf) else []
# laws 5, 6 and 8 to 11 speak of the machine models: they count as the same only when model-compare.py passed on this commit and the proofs that it leans
# on are checked against these models
HEAD=subprocess.run(['git','-C',repo,'rev-parse','--short',new],capture_output=True).stdout.decode().strip()
mf=f'{M}/t4-review/models-passed.txt'; mp=open(mf).read().split() if os.path.exists(mf) else []
MODELS=HEAD in mp and {'num','tree','turns','programs','proof_wasm','proof_spirv'}<=set(CHECKED)
ARG={**{i:' ARGUMENT, NOT A CHECKED PROOF: the proof above has our machine model on both sides. That main\'s machine model gives the same runs rests on two things that no prover '
 'checked as a whole: a script found the same text for the rest of the model, and 21 number defs with another text are proven equal one by one, for all inputs. That the '
 'whole runs then agree follows by going up the calls.' for i in (5,6,8,9,10,11)},
 1:' ARGUMENT, NOT A CHECKED PROOF: only Unpack.part is proven equal. That the program around it then does the same follows because its text is the same.'}
ARG[2]=ARG[1]
for i in (8,9,10,11): ARG[i]+=' Also: the outcome type has two more cases than main\'s (out_of_stack, trap). The script found that no def below our run names them; that is a search, not a proof.'
if not MODELS: laws=[(i,n,o,ns,'NOT PROVEN THE SAME' if i in (5,6,8,9,10,11) else c,r) for i,n,o,ns,c,r in laws]
laws=[(i,n,o,ns,c,r+(f' CHECKED BY OUR SOLVER in {PROOF[i][0]}: {PROOF[i][1]}.' if i in PROOF and PROOF[i][0].split('/')[1][:-5] in CHECKED else '')) for i,n,o,ns,c,r in laws]
laws=[(i,n,o,ns,c,r+(ARG.get(i,'') if c!='NOT PROVEN THE SAME' else ' Waiting for the checks of the machine models.')) for i,n,o,ns,c,r in laws]
PRE=('The premise changed; the conclusion did not. Trusted B asked that B holds the text of the four laws about one run, and the name and type of Compiler.compile. '
 'It now asks that B holds the law right with the definitions of sessions, and the one-line body of Compiler.compile (Bytes.build(Compiler.fuel(), p)). '
 'A book that met the old premise need not meet the new one, so by a strict reading the range of books differs. It is not vacuous for our book if and only if Trusted.lean reports nothing missing.')
ONE=' Below the unchanged text, wasmRun is now a session with no replies (it was Wasm.run), and resultOf a halt with no requests (it was Wasm.Outcome.result).'
PART=' The second premise, the law of this one part, became rightLaw, which Trusted already holds.'
MR=' Inside it, Module.Right of main became Right of the branch; each gives the other one for all bytes w and p (old-texts/module.bend, to_old and to_new, checked by our solver).'
CLIENT=MR+' The names in its terms moved with the server.'
DIFF={**{n:ONE for n in ['no_wrong_result','no_other_failure','enough_memory','in_subset','trusted_binary']},
 **{n:PART for n in ['no_wrong_trace','no_other_failure_in_sessions','enough_memory_in_sessions','in_subset_in_sessions']},
 **{n:' Nothing else.' for n in ['next_binary','trusted_front','Supersolver.chain']},
 'incremental_is_right':MR,
 'a_client_has_a_right_module':CLIENT,
 'compiles_build':' The premise compileLaw.missing B = [] is gone: Trusted holds what it asked.',
 'trusted_server':' traceLaw left serverLaws, for Trusted holds rightLaw.',
 'Supersolver.found_whole':' missingWhole no longer lists traceLaw and compileLaw: Trusted.missing asks for them.',
 'Supersolver.found_one':' missingWhole as in found_whole.'}
# premise.txt is there only when the old statements check from the new law, and Lean finds nothing missing in our book
PROVEN=open(f'{M}/t4-review/premise.txt',encoding='utf8').read() if os.path.exists(f'{M}/t4-review/premise.txt') else None
G='SAME CONCLUSION, OTHER PREMISE' if PROVEN else 'DIFFERENT'
SAME={'term_inj','book_inj','version_steps','read_write','interp_iff','steps_det','prune_gives'}
MEAN={'every_function_has_the_right_origin':'Names in the statement; the terms areMade, areOf, originsOf name the moved defs. See law 7.',
'the_log_is_the_truth':'Out.log and Out.obj are now taken at the type of object of WASM (Ref Obj), as in the law (CI name 4).',
'incremental_equals_fresh':'Only moved names in the terms of the statement.',
'a_client_has_the_fresh_module':'Only moved names: the server is in Session/Server/core and its WASM instance in impl.',
'a_module_has_a_last_part':'Only moved names, as a_client_has_the_fresh_module.',
'the_server_tells_the_log':'Moved names; Out.log and Out.obj at the type of object; the pair Or of Base became Either, with the same two cases.',
'an_untouched_group_is_not_optimized_again':'Only moved names (CI name 34).',
'a_module_comes_from_a_good_part':'Only the paths in the law of Gate.'}
hashes={}
hf=f'{M}/t4-review/statements.out'
if os.path.exists(hf):
    for l in open(hf,encoding='utf8'):
        m=re.match(r'^(?:info: )?.*?([\w.]+) ([0-9a-f]{16})( \(the file says ([0-9a-f]{16})\))?',l)
        if m: hashes[m.group(1)]=(m.group(4) or m.group(2),m.group(2))
rows=[]
for n in th:
    c=G if n in DIFF else 'SAME TEXT' if n in SAME else 'SAME MEANING'
    if n in ('incremental_equals_fresh','a_client_has_the_fresh_module','a_module_has_a_last_part','an_untouched_group_is_not_optimized_again','a_module_comes_from_a_good_part'): c='NAMES OR PLACES'
    r=(DIFF.get(n) and 'The premise Trusted B (see the cause). Also changed:'+DIFF[n]) or MEAN.get(n) or 'The declaration, and all that it reaches, is the same.'
    rows.append(('theorem '+n,c,th[n][0],th[n][1],r,hashes.get(n)))
lr=[(f'law {i} {n}',c,decl(old,*o),'\n\n'.join(decl(new,*x) for x in ns),r,None) for i,n,o,ns,c,r in laws]
fc=open(f'{M}/frozen-changes.txt',encoding='utf8').read().split('\n')
ci=[]
marks=[i for i,l in enumerate(fc) if i>=391 and re.match(r'^\d+\. ',l)]+[len(fc)]
for a,b in zip(marks,marks[1:]):
    k=re.sub(r'^\d+\. ','',fc[a]); body='\n'.join(fc[a+1:b])
    if k=='main': body=body.split('\nOLD\n')[0]
    first=fc[a+1]
    c='NAMES OR PLACES' if re.match(r'(Moved unchanged|Changed qualifier|Moved)',first) and 'Changed.' not in first else 'SAME MEANING'
    ci.append(('trusted name '+k,c,None,None,body,None))
ci+= [('trusted name '+k,'SAME MEANING',decl(old,'src/Program/impl.bend',k),decl(new,'src/Session/impl.bend',k.replace('Program','Session')),r,None) for k,r in [
 ('Program.gives.of','Session.gives.of at rs = [] and ns = [n]: Some{halt{[], out}} where it was Some{out}; the same parse and the same count of steps.'),
 ('Program.gives','As Program.gives.of.'),
 ('Program.largest.of','Session.largest.of. After the turn a session with no replies adds nothing (0), and the largest of x and 0 is x.'),
 ('Program.largest','As Program.largest.of.'),
 ('Program.need','Session.need: the same formula over the same largest size.')]]
allr=lr+rows+ci
from collections import Counter
cnt=Counter(c for _,c,*_ in allr)
def out(x):
    n,c,o,w,r,h=x
    s=f'{"="*100}\n{n}\nGROUP: {c}\nWHY: {r}\n' if o is not None else f'{"="*100}\n{n}\nGROUP: {c}\n{r}\n'
    if h: s+=f'HASH: old {h[0]}, new {h[1]} (proposed, not written)\n'
    if o is not None: s+=f'OLD ({old}) {o}\n'+('NEW: the same text\n' if o.split("\n",1)[-1]==w.split("\n",1)[-1] and c!='DIFFERENT' and False else f'NEW {w}\n')
    return s
status=open(f'{M}/t4-review/status.txt',encoding='utf8').read() if os.path.exists(f'{M}/t4-review/status.txt') else 'STATUS: DRAFT. No Lean check has passed yet.\n'
with open(f'{M}/frozen-review.txt','w',encoding='utf8',newline='\n') as f:
    f.write(f'Frozen names of {old} (main) against {new}. Nothing was written into frozen/.\n\n{status}\nSUMMARY\n')
    for t,xs in (('12 laws',lr),('33 theorems',rows),(f'{len(ci)} trusted names of the CI list',ci)):
        k=Counter(c for _,c,*_ in xs); f.write(f'{t}: '+', '.join(f'{v} {g}' for g,v in sorted(k.items()))+'\n')
    f.write('\n'+''.join(f'{c:30} {n}\n' for n,c,*_ in sorted(allr,key=lambda x:(x[1] not in ('DIFFERENT',G),))))
    f.write('\n'+open(f'{M}/t4-review/extra.txt',encoding='utf8').read()+'\n' if os.path.exists(f'{M}/t4-review/extra.txt') else '')
    f.write('\n'+open(f'{M}/t4-review/models-head.txt',encoding='utf8').read()+'\n')
    top=[x for x in allr if x[1] in ('DIFFERENT',G)]
    f.write(f'\nPART 1. {G}\n\nONE CAUSE FOR ALL {len(top)}\n{PRE}\n'+(PROVEN or 'NOT PROVEN YET: that each old statement follows from the new one, and that nothing is missing in our book.\n'))
    f.write('\n'+''.join(f'{x[0][8:]}:{DIFF[x[0][8:]]}\n' for x in top)+'\n'+''.join(out(x) for x in top))
    f.write('\nPART 2. THE REST\n'+''.join(out(x) for x in allr if x not in top))
    f.write('\nPART 3. EACH DEF OF THE MACHINE MODELS THAT IS NOT WORD FOR WORD MAIN\'S\n'+open(f'{M}/t4-review/models.txt',encoding='utf8').read())
print(cnt,len(allr)); print([x[0] for x in allr if x[2] and 'NOT FOUND' in x[2]+x[3]])
