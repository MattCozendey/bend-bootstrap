# usage: trials.py REPO: changes one def of ours at a time and shows what model-compare.py says; each file is put back
import subprocess,sys
R=sys.argv[1]; T=R+'/src/Targets/'
for what,p,a,b in [
 ('WASM: less or equal for less',T+'Wasm/Model/shared/exec.bend','In.Int.is_lt_u(n, a, b)','In.Int.is_le_u(n, a, b)'),
 ('a def that was proven equal changes',R+'/src/Shared/num/int.bend','u => Int.neg(n, w), u => w)','u => w, u => w)'),
 ('WASM: another end when the output cannot be read',T+'Wasm/Model/impl.bend','Wasm.Outcome.trap{}\n','Wasm.Outcome.refused{}\n'),
 ('SPIR-V: a def with another name',T+'Spirv/Model/shared/lane.bend','def Lane.','def Lanex.'),
 ('a shared def changes',R+'/src/Shared/shared.bend','      Word.push(p, True{}, Word.zero(p))','      Word.push(p, False{}, Word.zero(p))')]:
    s=open(p,encoding='utf8',newline='').read(); assert a in s,(what,a)
    open(p,'w',encoding='utf8',newline='').write(s.replace(a,b,1))
    try: o=subprocess.run([sys.executable,'model-compare.py',R,'worktree'],capture_output=True,text=True)
    finally: open(p,'w',encoding='utf8',newline='').write(s)
    print('---',what,'| exit',o.returncode); print('\n'.join(l[:200] for l in (o.stdout+o.stderr).split('\n') if l.startswith(('FAIL','PASS')) or 'no ' in l[:60]))
