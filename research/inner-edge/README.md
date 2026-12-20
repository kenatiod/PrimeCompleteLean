# Checking the five-prime support across all levels

Write the five primes in increasing order a,b,c,r,t. Let A=abc,
B=R_s/(2rt), so D=B/A. The tail (s,r,t) has 8,170 possible values
when r has at least three smaller primes above 3. The head (a,b,c)
has 9,139 possible values when c has at least two larger primes through 191.
One bit per tail therefore suffices to test all levels at once for one head.
Only c<r is allowed.

For an admissible support, D ≡ 5 mod 8 forces B ≡ 5A mod 8.
At a head prime q the sign of −3(B/q) modulo q equals the sign of A/q.
At a tail prime q the sign of −3B modulo q equals the sign of A.
These follow by multiplying the eligibility identity by the symbol of −3
and using the nonvanishing of the symbol of D. In particular one must
divide B by the head prime before taking its symbol. See split_test.

In edges.py, set bits in sign masks mean a negative symbol. For each
head, intersect the validity and residue masks. Each head equation then
chooses a sign mask or its complement. Each tail equation compares an
exclusive-or of three masks to a fixed mask. Python's integer complement
is used only in an intersection with an already finite mask.

| Stage | Compatible level and set pairs |
| --- | ---: |
| c < r | 5,171,173 |
| Residue modulo 8 | 1,292,886 |
| Three head signs | 161,163 |
| Sign at r | 80,940 |
| Sign at t | 40,688 |

The last set contains 39,643 distinct products after removing duplicate
levels. edges.py compares every pair with the output of cubic-cost/edge.cpp
and checks the direct symbols on each survivor. Run it with the sets file
as its sole argument.

Lean proves the necessary equations given eligibility, B=abcD and D ≡ 5
modulo 8. The Python bit operations, tail enumeration, correspondence with
selected, and the exhaustive comparison are outside that theorem.
No factor of 2 occurs in B. In the alternative prefix formula a separate
symbol of 2 cancels the factor at 2 in the full primorial product.
