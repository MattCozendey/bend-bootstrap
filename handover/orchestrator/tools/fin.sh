# fin.sh NAME : finishes a merge whose src conflicts are solved
U=$(git diff --name-only --diff-filter=U | grep -v "^handover"); git add src; git rm -rqf --ignore-unmatch handover; git reset -q -- 'src/root_*.bend' 2>/dev/null
[ -z "$(git diff --name-only --diff-filter=U)" ] && git commit -qm "UNFINISHED Join $1" -m "Co-Authored-By: Claude <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01S71dGnb7wLqhSNeKLYLu2m" && echo "$1 ok after repair"
