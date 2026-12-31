cd /var/tmp/bbmerge-main-line-QJ8dqzGl/.cache/merge
for n in 108544 108586 108595 109720; do echo "#### $n"; sed -n "$((n-2)),$((n+1))p" whole.bendtt | cut -c1-1800; done
