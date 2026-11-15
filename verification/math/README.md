# Finite mathematics verifiers

Run the deterministic checks with:

```sh
make verify-math
```

- `verify_hn_branches.py` checks historical relaxed high-HN integer supersets,
  the genus-five HN offset list and the no-high numerical branches. The
  no-high final list agrees with the current manuscript. The current proof's
  actual-kernel generation and strict high-HN pruning are written geometric
  arguments, not outputs of this script. Its `generic_curve=True` section
  routine additionally assumes that a degree-three line has at most one
  section, which is stronger than nonhyperellipticity; those historical
  section-count diagnostics do not certify the current piece bounds.
- `verify_q10_jet.py` retains the canonical `2 + 1` parahoric bracket and
  moving-line quotient calculation from the earlier review copy. It checks
  the pure and mixed `q = 10` maps, their constant minors, the integral
  involution exchanging the two pure orientations, and moving-frame and
  line-rescaling invariance. This is now a non-load-bearing local diagnostic:
  the manuscript closes `(S, q) = (2, 10)` by the global extension-naturality
  and normalizer argument instead.
- `verify_q9.py` uses exact rational arithmetic to check the `q = 9` orbit
  dimensions, Kirillov ranks, minimal-centralizer brackets, spectral
  polynomial and projector identities, lift independence, and divisor-degree
  cases. It also checks the semisimple and minimal quotient-normalizer tables
  used by the boundary-cocycle obstruction; it does not certify the global
  Cech identity or boundary-map injectivity. The spectral/projector and
  divisor-degree calculations are retained diagnostics of the earlier
  optional reconstruction, which is no longer in the current manuscript.
  They do not validate the current pointed Hodge-vector or full-base
  extension arguments.

These scripts certify only finite arithmetic and fibrewise linear algebra.
They do not prove the Hodge, parabolic, saturation, moduli, or propagation
arguments.
