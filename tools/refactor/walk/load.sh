cd /mnt/c/Users/mathe/source/repos/bend-bootstrap; mkdir -p /tmp/walk2; rm -f /tmp/walk2/*
for f in "$@"; do ( a=$(date +%s); timeout 75 bun run chkdefs $f '^NOMATCH$' > /tmp/walk2/$(basename $f).log 2>&1; echo "$? $(( $(date +%s)-a ))s $f $(tail -1 /tmp/walk2/$(basename $f).log | cut -c1-200)" ) & done; wait
