# Pre-registration: the massless photons of the ℚ(√−163) universe

Written before the run `zero_cm.py 163 17 0.105 0.125` returned (9 December 2026).

**Known going in.** LMFDB's SL₂ level-one dimension for ℚ(√−163) is 6, which equals Rohlfs's lower bound. For d = 43 there is one massless photon with rational Hecke eigenvalues, and for d = 67 there are two, conjugate over ℚ(√5).

**Predictions.**
1. The solver finds exactly six zero modes at μ = 0, separated from the next singular value by a factor of at least 100.
2. All six are odd under z → −z, so the PGL universe is gapped.
3. The Hecke operator at the prime above 41 acts on the six-dimensional space with six distinct real eigenvalues.
4. My guess, with no theory behind it: the six form a single Galois orbit, so the numbers a_g(41) = c(π)·√41·ε(π) are the roots of an irreducible polynomial of degree 6 with integer coefficients. Other outcomes (3 + 3, 2 + 4, 2 + 2 + 2, rational eigenvalues) would count against the guess.

**What may limit the test.** The eigenvalues come out to about four digits. A degree-6 integer polynomial may not be recoverable from that; then only the trace and the splitting pattern suggested by pairs of eigenvalues summing to integers can be reported, and prediction 4 stays open.
