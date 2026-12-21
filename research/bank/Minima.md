# Computational evidence for the four large R13 blocks

Run `python3 research/bank/minima.py` from the repository root. These are
minima for **subsets** of the prefix, giving lower bounds on A118478.
The script uses exact integers throughout the proof calculation. Only the
display ratios are rounded. The original [R13 proof](../../docs/R13_CLOSURE.md)
uses different certificates.

| Block start | Selected primes inclusive | Count | Required bound | Least positive start | Ratio |
|---|---|---:|---|---:|---:|
| 35 | 37–149 | 24 | 2^125 | 1538749778360626780611342304046102701130 | 36.176 |
| 39 | 41–167 | 27 | 2^142 | 4921215978331675808730113989667080203634821234 | 882.700 |
| 45 | 61–197 | 28 | 2^162 | 12120081500087375674399659329843261684679556326643 | 2.073 |
| 51 | 79–233 | 30 | 2^183 | 22844909780434279821411761870503948534789016460811351400 | 1.863 |

For each row let M be the product of the selected primes. The possible
residues of m with M dividing m(m+1) are exactly the choices of 0 or −1
at each prime. For each p the CRT weight w_p is 1 at p and 0 at the
other primes. Split the weights in half and form two lists A and B of
subset sums modulo M, negating the first half. Thus every required
residue is a−b modulo M. For fixed a, the least positive direct
difference uses the largest b strictly below a. The smallest positive
wrapped difference is M−max B since 0 belongs to A. Equal entries give
residue 0, whose first positive representative M cannot improve the
minimum. The script also checks divisibility for the resulting witness.

Every start covering the full prefix must cover this subset. Thus the
four strict comparisons suffice for the corresponding block thresholds.
Claude independently reproduced the minima by exhaustive assignment
enumeration according to the review supplied by Ken Clements. This is
computer-assisted evidence. The replacement proofs in Lean are pending.
