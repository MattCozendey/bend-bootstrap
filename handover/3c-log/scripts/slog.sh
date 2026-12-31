# which defs the solver did not find. usage: slog.sh NAME
cd /var/tmp/bbmerge-3cl-pruned-$1/.cache/merge
head -c 300 $1.slog | cat -v; echo; grep -aoE "[A-Za-z_0-9.]+: refused[^\n]{0,200}|NOT FOUND [^\n]{0,300}" $1.slog | head -20
for n in origin_3a_fell origin_3a_build.same origin_3a_Sp.every spirv_3a_ finish_3a_finishes; do grep -acE "^(opaque )?[^ ]*$n[^ ]* : " $1.bendtt | sed "s/^/$n in the book: /"; done
