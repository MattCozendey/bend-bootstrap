# variant.sh NAME NURSERY_WORDS HELPER_PAGES: builds the programs with these numbers in .cache/lanes/v/NAME, and puts the source back
set -e
cd REPOS/bb-merge/3a-lanes
f=src/Targets/Spirv/Machine/group.bend
rm -f .cache/lanes/group-compile.wasm .cache/lanes/*.group.spirv
cp $f .cache/lanes/group.keep; trap 'cp .cache/lanes/group.keep '$f EXIT
python - "$2" "$3" <<'P'
import re,sys
p='src/Targets/Spirv/Machine/group.bend'; s=open(p,encoding='utf-8').read()
s,a=re.subn(r"(def Nursery\(\) -> U32:\n  )\d+",r"\g<1>"+sys.argv[1],s); s,b=re.subn(r"(def Helper.pages\(\) -> U32:\n  )\d+",r"\g<1>"+sys.argv[2],s)
assert a==1 and b==1
open(p,'w',encoding='utf-8',newline='\n').write(s)
P
pwsh -NoProfile -File .cache/merge/go.ps1 -Name lanesv$1 -Command 'bash .cache/merge/all.sh' -Mode Light -Tail 8 2>&1 | grep "DONE\|FAIL\|^exit\|rror" | cut -c1-200
[ -s .cache/lanes/group-compile.wasm ] || { echo "NOT BUILT $1"; exit 1; }
bun .cache/lanes/make.ts
mkdir -p .cache/lanes/v/$1; cp .cache/lanes/*.group.spirv .cache/lanes/v/$1/
