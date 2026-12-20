# One-sided lookup

A leaf names a list of parameters. Its obligation is precisely the public
ceiling statement of a wrapper. A fork has two such obligations. A lookup
chooses one child and ultimately checks actual membership in a leaf.

For the upper bound we need **successful lookup implies Bounded**, with
no converse. Pivot ordering, disjoint ranges and unique keys are unnecessary
for this implication. A broken pivot can make the later exhaustive
coverage proof fail. It cannot prove Bounded for a missing entry.

IndexTree.cover takes two hypotheses. The first is the joined wrapper
theorems. The second requires an actual hit for every product selected
by the mathematical definition, including both optional small primes.
The file proves the general implication and small controls. It does not
instantiate the full tree or discharge the second hypothesis.
