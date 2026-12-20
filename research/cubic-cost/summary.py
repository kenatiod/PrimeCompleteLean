from collections import Counter
data=[tuple(map(int,l.split())) for l in open("newrows")]
assert len(set(x[0] for x in data))==len(data)==609739
print("d, period, X bits, Y bits, B, even divisors, smooth Y, usable bases, budgeted trials")
for i in range(1,9):
 a=sorted(x[i] for x in data)
 print(i,sum(a),[a[(len(a)-1)*q//100] for q in [50,90,99,100]],max(data,key=lambda x:x[i]))
print("bits",sum(x[2]+x[3] for x in data))
print("Y>small",sum(x[3]>4096 for x in data),sum(x[3]>16384 for x in data))
print("bound threshold",sum(x[4]*x[4]*x[0]+1<(2**63)**2 for x in data))
assert sum(r[7] for r in data)==8015
assert sum(r[5] for r in data)==39830250
print("at most 64 budgeted tests",sum(x[8]<=64 for x in data))
