d="$(cd "$(dirname "$0")" && pwd)"
for r in bbe18796 e59b4444; do echo "---- $r"; bash "$d/chkat.sh" $r list-b1.txt; done
