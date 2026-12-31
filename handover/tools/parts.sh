# parts.sh USE.bend [LINES] : judges a use of the step of a pair with the real parts of the link. The front end cannot write a template with a proof as a ~ argument ("no term was found for the
# type of ...~ps"). So in a copy (W, default .cache/parts) the templates ~ps go away, and each part p.X of pair_step.bend is its proof. A law X.law() that a file takes as ~name goes away
# in the same way: X.law.stub gets a wrong body, so exactly these must be refused. In USE.bend no ~ps and no ~law is written.
R=$PWD; S=${W:-$R/.cache/parts}; mkdir -p $S; rm -rf $S/src $S/handover $S/tools; cp -r src handover tools $S/; for f in bin node_modules package.json tsconfig.json bend; do [ -e $S/$f ] || ln -s $R/$f $S/$f; done
python3 - $S <<'P'
import re,sys,glob
b=sys.argv[1]+'/src/Targets/Pair/proofs/'
real={'hear':'Zh.hear()','hear.calm':'Zc.Hear.calm(Unit{})','act':'Zs.act()','act.calm':'Zc.Act.calm(Unit{})','wake':'Zs.wakes()','wake.calm':'Zc.Wake.calm(Unit{})','died':'Zd.died()','died.calm':'Zc.Died.calm(Unit{})',
 'fell':'Zs.fell()','taken.calm':'Zc.Taken.calm(Unit{})','told.one':'Zt.proven(~A, ~read_a)','told.two':'Zt.proven(~B, ~read_b)','told.calm':'Zm.proven(Unit{})','give':'Zs.give()','give.calm':'Zc.Give.calm(Unit{})',
 'clean':'Zs.clean()','clean.calm':'Zc.Clean.calm(Unit{})','launch':'Zl.proven(Unit{})','launch.full':'Zc.Launch.full(Unit{})','say':'Zy.Say(Unit{})','say.full':'Zc.Say.full(Unit{})'}
imp=''.join(f'import {f}.bend as {a}\n' for f,a in [('./pair_calm','Zc'),('./pair_p_hear','Zh'),('./pair_p_small','Zs'),('./pair_fell','Zd'),('./pair_p_launch','Zl'),('./pair_say','Zy'),('./told_calm','Zm'),('./told_pair','Zt')])
for p in glob.glob(b+'link/pair_*.bend')+glob.glob(b+'top_*.bend'):
    s=open(p).read(); o=s
    s=re.sub(r'~ps: (?:Tk\.)?Parts\(\), ','',s); s=s.replace('(~ps, ','('); s=re.sub(r', ~ps: (?:St\.)?Parts\([^)]*\)','',s); s=s.replace(', ~ps)',')').replace(' ~ps, ',' ')
    if p.endswith('pair_step.bend'):
        s=re.sub(r'(?m)^(def p\.([a-z.]+)\(.*:)\n  .*$',lambda m:m[1]+'\n  '+real[m[2]],s); s=s.replace('import Base\n','import Base\n'+imp,1)
    for v,law in re.findall(r'~(\w+): ([A-Z]\w*\.law)\(\)',s):
        s=s.replace(f', ~{v}: {law}()','').replace(f'~{v}: {law}(), ','').replace(f'(~{v}: {law}())','()')
        s=re.sub(rf'~{v}, |, ~{v}(?=\))|~{v}(?=\))','',s); s=re.sub(rf'(?<![\w.~]){v}\((?=Tk|e|S|r\))',f'{law}.stub()(',s)
        if f'def {law}.stub()' not in s: s=re.sub(rf'(?m)^def {re.escape(law)}\(\) -> Type:\n(?:  .*\n)+',lambda m:m[0]+f'\ndef {law}.stub() -> {law}():\n  Unit{{}}\n',s)
    s=re.sub(r'~si: \w+\.Sight\.law\(\), ','',s); s=s.replace('~si, ','')
    if s!=o: open(p,'w').write(s)
P
mkdir -p $S/.cache/ask; cp $1 $S/src/Targets/Pair/proofs/zz_use.bend; cd $S; bash handover/tools/ask2.sh Targets/Pair/proofs/zz_use ${2:-60} > .cache/ask/out.txt; grep "PREFL\|Error\|NO \|found," .cache/ask/out.txt; echo "refused, not a stub:"; grep "^refused" .cache/ask/zz_use.said | grep -v "\.law\.stub" | cut -c1-300 | head -20
