# Pre-registration: is the flavour modulus a CM point of the ninth field?

Written on 2026-12-10 at 02:26, while the first correct run of the Im tau profile was going and before any of its output was read (an earlier run, with the wrong su(5) assignment, had produced only meaningless chi^2 values of order 10^7). The fits' own Im tau, 4.84, was known when this was written; how sharply the data pin it was not. The text between the lines is unchanged; the outcome is added below it.

---

Hypothesis: the flavour modulus is a CM point of the ninth field K = Q(sqrt(-7)), so that the arithmetic,
not the fit, fixes it. CM points of discriminant D = -7 f^2 sit at Im tau = f sqrt(7) / (2a) for a form
[a, b, c]. The twist lives at the primes over 2, so the natural orders have 2-power conductor f = 2^j;
f = 3 is included as the nearest other value. In the fits' range 0.8 < Im tau < 6 the candidates are:
  Im tau = 1.323 (D = -7), 2.646 (D = -28), 5.292 (D = -112), and 3.969 (D = -63).
Each also fixes Re tau to an integer or half-integer (a = 1: tau = (-b + f sqrt(-7)) / 2).

Test: hold Im tau at each candidate, refit all other parameters (the four inverted seesaw options,
14 observables, 18 or 20 parameters, continuation from the fit, 6 starts per point).
Pass: some candidate within Delta chi^2 <= 4 of the best fit (chi^2 about 2.5), in at least one option.
Fail: every candidate costs Delta chi^2 > 4 in every option.
Not tested: rational f/a chosen to match 4.84 (e.g. 11 sqrt(7)/6 = 4.850); with f free any height can be
approximated, so such a match would carry no weight.

---

## Outcome (added after the run)

The profile (`unified_fits.py --profile-tau`, section (k) of the default run) keeps chi^2 within 4 of its minimum, 2.5, only between Im tau = 4.78 and 5.0 (grid points 4.84, 4.87 and 4.90), in all four inverted options, on a grid of heights from sqrt 7/2 to 2 sqrt 7. At the candidates:

| Im tau | D | chi^2 in the four options | Delta chi^2 |
|---|---|---|---|
| sqrt 7/2 = 1.323 | -7 | 7.7e6 to 8.0e6 | more than 7e6 |
| sqrt 7 = 2.646 | -28 | 2.9e5 to 3.1e5 | more than 2.8e5 |
| 3 sqrt 7/2 = 3.969 | -63 | 4342 to 4780 | more than 4300 |
| 2 sqrt 7 = 5.292 | -112 | 116.9 to 118.2 | 114 to 116 |

**Result: fail.** Every candidate costs Delta chi^2 > 100 in every option, so the modulus is not a CM point of Q(sqrt -7) of conductor 1 to 4. Re tau was left free at each height, which can only make a candidate easier to pass. The search is local, with 6 starts per height, so each chi^2 is an upper bound on the profile. The bound of 50 on the coefficients does not decide it. With the bound widened to 200, 1000 and 1e5, four starts each (`unified_fits.py --tau-box`), chi^2 falls by at most 1.2 between Im tau = 4.84 and 5.29, where the coefficients stay below 85. At 3.969 it falls by up to a tenth, to about 4320. The result stands.

As stated above, CM points of larger conductor come arbitrarily close to any height. The first points of Q(sqrt -7) inside 4.78 to 5.0 have conductor 15: the forms [4, +-3, 99], at tau = -+3/8 + 4.961i, near the upper edge. Conductor 33 gives [9, +-3, 212] and [9, 9, 214] at Im tau = 4.851, at the fit itself. Such points were not tested and carry no weight. Nothing in the literature found fixes Im tau near 4.8 to 4.95 either (README, bullet "Unified families").

## Addendum (post hoc, 10 December 2026)

The candidate list above holds only the principal forms [1, b, c], although the stated range 0.8 < Im tau < 6 also holds the non-principal CM points of conductor 3 and 4: [2, +-1, 8] at tau = -+1/4 + 1.984i and [4, +-1, 4] at -+1/8 + 0.992i (D = -63; [4, -1, 4] is [4, 1, 4] moved by tau -> -1/tau), and [4, 0, 7] at 1.323i (D = -112, at the height of D = -7). So the Outcome's "not a CM point of Q(sqrt -7) of conductor 1 to 4" covered only the principal points. After the Outcome was written, tau was held at each of these five points and the coefficients refitted, from the fit, from the profile's point at the nearest height, from the fits near omega and from six other starts (`unified_fits.py --cm-np`, printed at the end of section (k)):

| tau | form | chi^2 in the four options |
|---|---|---|
| -+1/8 + 0.992i | [4, +-1, 4] | 3.55e7 to 3.67e7 |
| -+1/4 + 1.984i | [2, +-1, 8] | 1.55e6 to 1.57e6 |
| 1.323i | [4, 0, 7] | 9.75e6 to 1.06e7 |

Every one fails by more than 1e6, so with them the conclusion holds for every CM point of Q(sqrt -7) of conductor 1 to 4. These refits were not pre-registered; they could only remove candidates, not add one.
