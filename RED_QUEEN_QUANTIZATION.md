# Red Queen and exponent quantization

The two complementary scales of the A141399 problem are now explicit Lean
interfaces. Track 1/RedQueen.lean defines the logarithmic primorial deficit
D_r = log P_r - log(L_r(L_r+1)), where L_r is A002072. Its increment is
log p_(r+1) minus the smooth-product mass increment. A positive deficit
implies the wall at that order. Ceiling monotonicity and plateau gain are
unconditional; permanent increment dominance is a sufficient hypothesis,
not a proved property.

Track 2/Quantization.lean interprets the existing nested Code r used in
Rankin counting as actual full-support signed prime powers. A false sign
assigns the prime power to A, a true sign to B; each magnitude is offset
by one. It proves that mass is log A + log B, imbalance is log B - log A,
and all prime-complete pairs are representable. On oriented codes (A<B)
the exact unit-gap criterion is imbalance < exp(-mass/2), equivalently
targetEnergy < 0. Orientation is required, since Lean totalizes log 0.
Each code has mass at least log P_r, hence its width is at most
exp(-log P_r/2).

The existing targetBudget is the sum of these widths over both signs;
it is not a count of hits and decay alone does not prove exclusion.
QuantizedSeparationFrom is the explicitly open sufficient separation
hypothesis; together with OrderBound R 633555 it implies the terminal
pair bound. EnergyCapFrom permits a separate ABC-style hypothesis to
restrict this to a finite mass region, with the existing Rankin bound
available for that region. No ABC constant or no-reentry theorem is
asserted. Both files and all 37 new theorem audits are pending CI.
