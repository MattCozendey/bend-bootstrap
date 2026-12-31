# parts.sh USE.bend : judges a use of the step of a pair before all parts of the link are proven. In a copy (W, default .cache/parts) the templates ~ps go away, and each part p.X of
# pair_step.bend gets the wrong body Unit{}. Exactly these must be refused. Write ~stub() for ~ps in USE.bend
R=$PWD; S=${W:-$R/.cache/parts}; mkdir -p $S; rm -rf $S/src $S/handover $S/tools; cp -r src handover tools $S/; for f in bin node_modules package.json tsconfig.json bend; do [ -e $S/$f ] || ln -s $R/$f $S/$f; done
python3 - $S <<'P'
import re,sys,glob
b=sys.argv[1]+'/src/Targets/Pair/proofs/'
for p in glob.glob(b+'link/pair_*.bend')+glob.glob(b+'top_*.bend'):
    s=open(p).read(); o=s
    s=re.sub(r'~ps: (?:Tk\.)?Parts\(\), ','',s); s=s.replace('(~ps, ','('); s=re.sub(r', ~ps: (?:St\.)?Parts\([^)]*\)','',s); s=s.replace(', ~ps)',')').replace(' ~ps, ',' ')
    if p.endswith('pair_step.bend'):
        s=re.sub(r'(?m)^(def p\.[a-z._]+\(.*:)\n  .*$',r'\1\n  Unit{}',s)
    # the laws of the link that top_start.bend takes: a def with a wrong body in the place of the template
    for v,law in re.findall(r'~(\w+): ([A-Z]\w*\.law)\(\)',s):
        s=s.replace(f', ~{v}: {law}()','').replace(f'~{v}: {law}(), ','').replace(f'(~{v}: {law}())','()')
        s=re.sub(rf'~{v}, |, ~{v}(?=\))|~{v}(?=\))','',s); s=re.sub(rf'(?<![\w.~]){v}\((?=Tk|e|S)',f'{law}.stub()(',s)
        if f'def {law}.stub()' not in s: s=re.sub(rf'(?m)^def {re.escape(law)}\(\) -> Type:\n(?:  .*\n)+',lambda m:m[0]+f'\ndef {law}.stub() -> {law}():\n  Unit{{}}\n',s)
    if s!=o: open(p,'w').write(s)
P
mkdir -p $S/.cache/ask; U=$(realpath $1); sed 's/, ~stub()//; s/ ~stub(), / /; s/(~stub(), /(/; s/~stub\.[a-z]*(), //g' $U > $S/src/Targets/Pair/proofs/zz_use.bend; cd $S; bash handover/tools/ask2.sh Targets/Pair/proofs/zz_use ${2:-60} > .cache/ask/out.txt; grep "PREFL\|Error\|NO \|found," .cache/ask/out.txt; echo "refused, not a part:"; grep "^refused" .cache/ask/zz_use.said | grep -v "pair__step_3a_p\.\|\.law\.stub" | cut -c1-300 | head -20
