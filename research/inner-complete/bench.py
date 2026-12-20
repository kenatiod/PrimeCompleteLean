"""Use the actual first 16 subtrees. The largest two-prime probe is 207426."""
from targets import tree,nodes,head,Path
ns=nodes[:16]
assert ns[-1][0]>=6*181*191
with open('ScanPilot.lean','w') as f:
    print('import PrimeComplete.Track2.Scan',head,sep='\n',file=f)
    for _,tag in ns:
        print(Path(tag+'.lean').read_text().split('maxHeartbeats 0\n')[1],file=f)
    print('def sampleTree : IndexTree := '+tree(ns),file=f)
    print('''theorem sample_all : subsetScan sampleTree 2 1 pool = true := by decide +kernel
theorem sample_bad : subsetScan (.leaf [2,3,6]) 2 1 pool = false := by decide +kernel
#print axioms sample_all
#print axioms sample_bad''',file=f)
