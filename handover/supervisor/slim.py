# slim.py [--dry]: takes lines that are only a comment out of each .bend file below src, only for a check on GitHub, never in a branch. The book must stay the same byte for byte
import re,subprocess,sys
files=[f for f in subprocess.run(['git','ls-files','src'],capture_output=True,text=True).stdout.split('\n') if f.endswith('.bend')]
a=b=0; odd=[]
for f in files:
    try: s=open(f,'rb').read()
    except FileNotFoundError: continue
    t=re.sub(rb'(?m)^[ \t]*#[^\n]*\n',b'',s.replace(b'\r\n',b'\n')); t=re.sub(rb'\n{2,}',b'\n\n',t); a+=len(s); b+=len(t)
    # a text over several lines could hold such a line
    if re.search(rb'(?m)^[^#"\n]*"[^"\n]*$',t): odd.append(f)
    if '--dry' not in sys.argv: open(f,'wb').write(t)
print(f'{len(files)} files, {a/1e6:.2f} MB to {b/1e6:.2f} MB; files with an open quote on a line: {len(odd)} {odd[:5]}')
