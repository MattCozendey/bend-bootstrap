# table.sh KIND: the cases that show how lanes do, 2000 turns; from the root
cd .cache/lanes; export MESA_SHADER_CACHE_DIR=$PWD/warm
printf '%s\n' "work_c63 8 2000" "work_c63 32 2000" "work_e6 8 2000" "work_e6 32 2000" "keep13 8 177" "keep13 8 2000" "keep13 2 2000" "keep11 2 2000" "keep11 8 2000" "work8 8 2000" "work8 32 2000" "bitonic12 8 2000" | timeout 100 xargs -P 3 -L1 bash ../../handover/stop/stat.sh $1 | sort | sed -E 's/"//g; s/usefulTurns.*//'
