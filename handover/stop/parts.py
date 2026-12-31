# parts.py TREE: a copy of tests/lanes.ts in the tree, whose independent lists of failures can run one at a time, by PART
import sys
d=sys.argv[1]+"/src/Targets/Spirv/tests/"
s=open(d+"lanes.ts").read()
def r(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
r("  ...getResultFailures(bench),\n  ...getMemoryFailures(bench),\n","  ...on('result',()=>getResultFailures(bench)),\n  ...on('memory',()=>getMemoryFailures(bench)),\n")
r("const getLaneFailures =","const on=(p: string,f:()=>readonly string[]):readonly string[]=>process.env.PART===p?f():[];\nconst getLaneFailures =")
r("const bitonic = [1, 8, 128]","const bitonic = (process.env.PART==='bitonic'?[1, 8, 128]:[])")
r("...getSpreadFailures(bench, size),","...on('spread',()=>getSpreadFailures(bench, size)),")
r("...getTogetherFailures(bench),","...on('together',()=>getTogetherFailures(bench)),")
r("...getSharingFailures(bench),","...on('sharing',()=>getSharingFailures(bench)),")
r("...getStopFailures(bench, size),","...on('stops',()=>getStopFailures(bench, size)),")
r("...getDefaultFailures(bench, size),","...on('default',()=>getDefaultFailures(bench, size)),")
open(d+"lanes_parts.ts","w").write(s)
s=open(d+"lanes_parts.ts").read()
r("process.env.PART===p?f():[]","(process.env.PART??'').split(':')[0]===p?f():[]")
r("const compiler = getSpirvCompiler(work);","const compiler = join(process.env.BUILT as string, 'spirv-compile.wasm');")
r("(file) => [file, getBuilt(work, compiler, file)]","(file) => { const at = join(process.env.BUILT as string, file.split('/').at(-1)!.replace('.bend','')); return [file, { wasm: `${at}.wasm`, spirv: `${at}.spirv` }]; }")
r("  getSpirvCompiler,\n",""); r("  getBuilt,\n","")
s=s.replace("    ...getShapeFailures(\"","    ...one(\"")
r("  return [\n    ...one(\"even\"","  const one=(sh: Shape,...a:[number,number,readonly number[]]):readonly string[]=>process.env.PART===`spread:${sh}`?getShapeFailures(sh,...a):[];\n  return [\n    ...one(\"even\"")
r("const getResultFailures = (bench: Bench): readonly string[] =>\n  bench.resultCases.flatMap(","const getResultFailures = (bench: Bench): readonly string[] =>\n  bench.resultCases.filter((_,i)=>(process.env.PART??'').split(':').slice(0,2).join(':')===`result:${i}`).flatMap(")
r("].flatMap((options) => getRun(bench, test, options).wrong)","].filter((_,k)=>{const o=(process.env.PART??'').split(':')[2];return o===undefined||o===`${k}`;}).flatMap((options) => getRun(bench, test, options).wrong)")
open(d+"lanes_parts.ts","w").write(s)
open(d+"build_one.ts","w").write('''import { getBuilt, getLengthCase, getWorkCase, getKeepCase, getShareCase, getArraysCase, getBitonicCase } from "../../shared/tests/gates.ts";
import { join } from "node:path";
const files = [getWorkCase("even",3,1,1),getKeepCase(4,3,1),getShareCase("rounds",4,4,1,1),getArraysCase("kept",20000,20,50,1),getBitonicCase(4),getLengthCase("deep",1),getLengthCase("count",1)].map((c) => c.file);
const [dir, i] = process.argv.slice(2) as [string, string];
getBuilt(dir, join(dir, "spirv-compile.wasm"), files[Number(i)]!);
''')
