j () 
{ 
    n=$1;
    h=$2;
    git merge --no-ff --no-commit $h > $S/logs/m_$n 2>&1;
    U=$(git diff --name-only --diff-filter=U | grep -v "^handover");
    echo "$U" | grep -q "^src/main.bend$" && bash $S/union.sh;
    U=$(echo "$U" | grep -v "^src/main.bend$");
    if [ -n "$U" ]; then
        echo "$n CONFLICT:";
        echo "$U";
        return 1;
    fi;
    git rm -rqf --ignore-unmatch handover;
    git add src/main.bend;
    git commit -qm "UNFINISHED Join $n" -m "Co-Authored-By: Claude <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01S71dGnb7wLqhSNeKLYLu2m" && echo "$n ok"
}
