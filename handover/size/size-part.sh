# HERE: this folder. TREES: a folder with checkouts of the source named new, old, 3c, ml, part (each with bend/ filled). REPOS: the folder that holds the repos.
HERE=${HERE:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}; TREES=${TREES:-/tmp/size-trees}
# size-part.sh: what a byte of source costs front.wasm while it reads: comment, indent, names, code. Small made-up roots, main-line's tree
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
T=$HERE/size-mem.ts
W=$TREES/part; mkdir -p $W/src; cd $W; for x in bend bin; do ln -sfn $TREES/ml/$x $x; done; mkdir -p src/Front src/Shared src/Solver; for x in Front Shared Solver Session; do rm -rf src/$x; ln -sfn $TREES/ml/src/$x src/$x; done
python3 - <<'P'
def w(n,t): open('src/zz_%s.bend'%n,'w').write('import Base\n\nlaw zz_open:\n  {True{} == True{} : Bool}\n\n'+t)
M=1<<20
w('none','')
w('comment',('# '+'the quick brown fox jumps over the lazy dog and goes on for ever so'+'\n')*(3*M//70))
w('blank',(' '*69+'\n')*(3*M//70))
d=lambda i,name,body:f'def {name}{i}(+a: Nat, +b: Nat) -> Nat:\n  {body}\n\n'
def fill(f):
    s=[];n=0;i=0
    while n<3*M: x=f(i); s.append(x); n+=len(x); i+=1
    return ''.join(s),i
s,i=fill(lambda i:d(i,'f','Nat.add(a, Nat.add(b, Nat.add(a, Nat.add(b, Nat.add(a, Nat.add(b, Nat.add(a, b)))))))')); w('code',s)
s,i=fill(lambda i:d(i,'f','Nat.add(a, Nat.add(b, Nat.add(a, Nat.add(b, Nat.add(a, Nat.add(b, Nat.add(a, b)))))))'.replace('Nat.add(b','Nat.add(     b').replace('a, ','a,      '))); w('spaced',s)
P
for n in none comment blank code spaced; do bun $T U src/zz_$n.bend 2>&1 | cut -c1-200; done
