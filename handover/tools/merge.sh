# m.sh HASH NAME [keep-theirs|keep-ours files...]
cd "$(git rev-parse --show-toplevel)"
[ -n "$1" ] && { git merge --no-commit --no-ff $1 > /tmp/mg.txt 2>&1; }
git checkout HEAD -- handover 2>/dev/null
for f in $(git diff --name-only --diff-filter=U); do case $f in handover/*) git rm -q --cached $f 2>/dev/null; rm -f $f;; *) echo "CONFLICT $f";; esac; done
git diff --cached --name-only --diff-filter=A HEAD -- handover | xargs -r git rm -rqf --cached
[ -z "$(git diff --name-only --diff-filter=U)" ] || exit 1
echo "== $2: bend $(git ls-files -s bend | cut -c8-16) outside proofs: $(git diff --cached --name-only HEAD | grep -v '/proofs/' | tr '\n' ' ')"
git commit -qm "Merge $2"

