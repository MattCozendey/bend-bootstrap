python3 -I -c "import struct,sys;open('q1.in','wb').write(struct.pack('<%dI'%len(sys.argv[1:]),*map(int,sys.argv[1:])))" $2
LP_NUM_THREADS=1 CHECK=1 MESA_SHADER_CACHE_DIR=$PWD/warm taskset -c 2,3 timeout 30 host/release/spvhost --stats --max-pages $3 --rounds $4 $1.spirv q1.in 2>e_1 >o_1; echo "$1 $2 max $3 $4 exit $?"
