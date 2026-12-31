import random,sys
random.seed(int(sys.argv[1])); t=int(sys.argv[2]); r=[f"{t}:8"]*12
while len(r)<400: r+= [f"{random.choice([t,t,t//3,2*t])}:{random.choice([1,2,3,4,5,6,7,8,8,8])}"]*random.choice([1,1,2,3,4])
print(",".join(r))
