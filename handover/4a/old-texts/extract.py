# usage: extract.py REPO: writes old.bend, the definitions of main (44b0df73) that the branch no longer has, word for word but
# for the names of what moved: a name that is defined here stays, any other Wasm.x is the branch's (Wa.Wasm.x)
import subprocess,re,sys
repo=sys.argv[1]; H='@REPO@/.cache/merge/old-texts'
def show(f): return subprocess.run(['git','-C',repo,'show','44b0df73:'+f],capture_output=True).stdout.decode('utf8')
def block(t,kind,k):
    m=re.search(r'^'+kind+' '+re.escape(k)+r'(?=[(<\s]).*\n(?:(?:[ \t]+.*|\).*|)\n)*',t,re.M)
    assert m,k
    return m.group(0).rstrip()+'\n'
w=show('src/Wasm/impl.bend'); p=show('src/Program/impl.bend'); c=show('src/Compiler/Wasm/impl.bend')
wd=['run.read.if','run.read','run.output.of','run.output.if','run.output.n','run.output.a','run.output.at','run.output','run.status','run.ran','run.written','run.written32','run.input.of','run.input','run.alloced.if','run.alloced','run.sized','run.instance','run.made','run']
own={'Wasm.'+x for x in wd}|{'Wasm.Outcome'}
def wasm(s):
    s=re.sub(r'(?<![\w.])Wasm\.[\w.]+',lambda m: m.group(0) if m.group(0) in own or m.group(0).startswith('Wasm.Outcome') else 'Wa.'+m.group(0),s)
    return re.sub(r'Mm\.Wasm\.Bytes(?![\w.(])','Mm.Wasm.Bytes()',s)
pd=['Program.result.if','Program.result','Program.gives.of','Program.gives','Program.largest.of','Program.largest','Program.need']
def prog(s): return re.sub(r'(?<![\w.])(Program|Term|Form)\.[\w.]+',lambda m: m.group(0) if m.group(0) in pd else 'Pg.'+m.group(0),s)
out=['import Base','import ../../../src/Shared/shared.bend as Sd','import ../../../src/Book/impl.bend as Bk','import ../../../src/Eval/impl.bend as El','import ../../../src/Program/impl.bend as Pg',
'import ../../../src/Targets/Wasm/Model/impl.bend as Wa','import ../../../src/Targets/Wasm/Model/shared/shared/syntax.bend as Sx','import ../../../src/Targets/Wasm/Model/shared/shared/memory.bend as Mm','import ../../../src/Targets/Wasm/Model/shared/exec.bend as Ex','import ../../../src/Targets/Wasm/Build/impl.bend as Bui','']
out.append(wasm(block(w,'type','Wasm.Outcome')))
out+=[wasm(block(w,'def','Wasm.'+x)) for x in wd]
out+=[prog(block(p,'def',x)) for x in pd]
out+=[block(c,'def','Compiler.fuel'),block(c,'def','Compiler.compile')]
s=show('src/Solver/Program/compact.bend')
out+=[re.sub(r'Bytes\(\)','List<&2, Word(8n)>',block(s,'def',x)) for x in ('Unpack.at','Unpack.part')]
open(H+'/old.bend','w',encoding='utf8',newline='\n').write('\n'.join(out))

# old_laws.bend: the statements of main, word for word but for the names of what moved
def laws(f): return re.findall(r'^law .*\n(?:(?:[ \t]+.*|)\n)*',show(f),re.M)
wl=''.join(x for x in laws('src/Compiler/Wasm/spec.bend') if not re.match(r'law (incremental_is_right|a_client_has)',x))
ses=show('src/Session/spec.bend'); ses=ses[ses.index('def Session.outcome_of'):]
def moved(s):
    s=s.replace('Wa.Wasm.SessionOutcome','Oc.Outcome').replace('Sp.Session.','Session.').replace('C.Compiler.compile','O.Compiler.compile')
    s=re.sub(r'Wa\.Wasm\.(run(?![\w_.])|Outcome)',r'O.Wasm.\1',s)
    return re.sub(r'Pg\.Program\.(gives|need)(?![\w.])',r'O.Program.\1',s)
head=['import Base','import ../../../src/Program/impl.bend as Pg','import ../../../src/Session/impl.bend as Sn','import ../../../src/Targets/shared/outcome.bend as Oc']
open(H+'/old_wasm.bend','w',encoding='utf8',newline='\n').write('\n'.join(head+['import ../../../src/Targets/Wasm/Model/impl.bend as Wa','import ../../../src/Targets/Wasm/Build/impl.bend as Bui','import ./old.bend as O',''])+'\n'+moved(ses)+'\n'+moved(wl))
sp=show('src/Compiler/Spirv/spec.bend'); sp=sp[sp.index('def Spirv.need'):]
open(H+'/old_spirv.bend','w',encoding='utf8',newline='\n').write('\n'.join(head+['import ../../../src/Targets/Spirv/Model/impl.bend as Sv','import ../../../src/Targets/Spirv/Build/impl.bend as C',''])+'\n'+sp.replace('Sv.Spirv.Outcome','Oc.Outcome'))

# table.bend: the function table of main (its text), and main's own proof about it; the names Ob. and Lk. are dropped
ob=show('src/Compiler/Wasm/Object/impl.bend'); lk=show('src/Compiler/Wasm/Link/impl.bend'); nf=show('src/Compiler/Wasm/Link/proofs/num_fns.bend')
bare=lambda s: re.sub(r'(?<![\w.])(?:Ob|Lk)\.(?=Fns)','',s).replace('E.not.by','not.by')
i=ob.index('type Fns is Data:'); j=ob.index('# what a linker knows of the names of a table')
i2=lk.index('def Fns.put.if'); j2=lk.index('# what is known of the homes of the defs')
ed=show('src/Compiler/Wasm/Link/proofs/num_edit.bend')
open(H+'/table.bend','w',encoding='utf8',newline='\n').write('import Base\nimport ../../../src/Compiler/Names/impl.bend as Nm\nimport ../../../src/Shared/proofs/kit.bend as K\nimport ../../../src/Shared/proofs/num.bend as N\nimport ../../../src/Shared/proofs/numop.bend as Q\n\n'
  +bare(ob[i:j]+lk[i2:j2]+block(ed,'def','not.by')+'\n'+nf[nf.index('# Bits'):]))

# old_origin.bend: law 7 of main and the three defs under it that name Out.obj, in their old text; all else that it names
# has the same text on the branch (t4-compare says it), so it is taken from there
sb=show('src/Compiler/Wasm/Build/spec.bend')
its=['Def.obj','Made.obj','Parts.are_made']
body=block(sb,'def','Def.obj')+'\n'+block(sb,'def','Made.obj')+'\n'+block(sb,'def','Parts.are_made')+'\n'+re.search(r'^law every_function.*\n(?:(?:[ \t]+.*|)\n?)*',sb,re.M).group(0)
names=set(re.findall(r'^(?:def|type) ([\w.]+)',sb,re.M))-set(its)
body=re.sub(r'(?<![\w.])([A-Z][\w.]*[\w])(?=[({<>,)\s}])',lambda m: 'Sp.'+m.group(1) if m.group(1) in names or m.group(1).rsplit('.',1)[0] in names and m.group(1) not in its else m.group(1),body)
body=body.replace('Bui.Out.obj','Out.obj')
hd='\n'.join('import ../../../src/'+x for x in ['Book/impl.bend as Bk','Compiler/Names/impl.bend as Nm','Compiler/Native/impl.bend as Nt','Compiler/Runtime/impl.bend as Rt','Targets/Wasm/Object/impl.bend as Ob','Targets/Wasm/Link/impl.bend as Lk','Targets/Wasm/Link/numbers.bend as Nu','Compiler/Build/impl.bend as Bd','Targets/Wasm/Build/impl.bend as Bui','Targets/shared/walk.bend as Wk','Targets/Wasm/Build/spec.bend as Sp'])
open(H+'/old_origin.bend','w',encoding='utf8',newline='\n').write('import Base\n'+hd+'\n\n# the program Out.obj of main took no type; it is the one of the shared walk at the object of WASM\ndef Out.obj(o: Wk.Out<Ob.Obj>) -> Ob.Obj:\n  Wk.Out.obj(Ob.Obj, o)\n\n'+body)

# old_gate.bend: laws 4 and 12 of main, their old text; only the paths of the two compilers moved
gs=show('src/Front/Gate/spec.bend')
gate='\n'.join('import ../../../src/'+x for x in ['Book/impl.bend as Bk','Targets/Wasm/impl.bend as C','Targets/Spirv/impl.bend as Cs','Program/impl.bend as Pg','Solver/spec.bend as D','Solver/Core/laws.bend as La','Theory/impl.bend as Th','Front/Text/impl.bend as X','Front/Gate/impl.bend as G','Front/Gate/spec.bend as Sp'])
gb=block(gs,'def','Law.Module.Seals')+'\n'+re.search(r'^law a_spirv.*\n(?:(?:[ \t]+.*|)\n?)*',gs,re.M).group(0)
gn=set(re.findall(r'^def ([\w.]+)',gs,re.M))-{'Law.Module.Seals'}
gb=re.sub(r'(?<![\w.])([A-Z][\w.]*)(?=\()',lambda m:'Sp.'+m.group(1) if m.group(1) in gn else m.group(1),gb)
open(H+'/old_gate.bend','w',encoding='utf8',newline='\n').write('import Base\n'+gate+'\n\n'+gb)
