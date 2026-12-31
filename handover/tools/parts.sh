# parts.sh USE.bend [LINES] : judges a use of the pair of the coordinator while Sight.law of top_moves_on.bend is open. In a copy (W, default .cache/parts) the template ~si goes away, and
# Sight.law.stub gets a wrong body, so exactly this def must be refused.
R=$PWD; S=${W:-$R/.cache/parts}; mkdir -p $S; rm -rf $S/src $S/handover $S/tools; cp -r src handover tools $S/; for f in bin node_modules package.json tsconfig.json bend; do [ -e $S/$f ] || ln -s $R/$f $S/$f; done
python3 - $S <<'P'
import re,sys,glob
for p in glob.glob(sys.argv[1]+'/src/Targets/Pair/proofs/top_*.bend'):
    s=open(p).read(); o=s
    s=re.sub(r'~si: (?:\w+\.)?Sight\.law\(\), ','',s); s=s.replace('~si, ',''); s=re.sub(r'(?<![\w.~])si\(r\)','Sight.law.stub()(r)',s)
    if p.endswith('top_moves_on.bend'): s=re.sub(r'(?m)^def Sight\.law\(\) -> Type:\n(?:  .*\n)+',lambda m:m[0]+'\ndef Sight.law.stub() -> Sight.law():\n  Unit{}\n',s)
    if s!=o: open(p,'w').write(s)
P
mkdir -p $S/.cache/ask; cp $1 $S/src/Targets/Pair/proofs/zz_use.bend; cd $S; bash handover/tools/ask2.sh Targets/Pair/proofs/zz_use ${2:-60} > .cache/ask/out.txt; grep "PREFL\|Error\|NO \|found," .cache/ask/out.txt; echo "refused, not a stub:"; grep "^refused" .cache/ask/zz_use.said | grep -v "\.law\.stub" | cut -c1-300 | head -20
