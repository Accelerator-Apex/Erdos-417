# Erdős Problem #417: bounds, a barrier and a conditional answer

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25867140.svg)](https://doi.org/10.5281/zenodo.25867140)

This repository holds the Lean proofs, the certificate scripts and the paper for work on Erdős Problem #417 by Samyak Sharma. The problem asks whether V(x)/V′(x) has a limit, where V(x) counts the totients up to x and V′(x) counts the distinct values φ(n) with n ≤ x, and whether such a limit is greater than 1. Both questions are still open.

The paper is paper/paper.pdf, built from its LaTeX source paper/paper.tex. It has not been peer reviewed.

## Results

| | Result | Status | Where to check it |
|---|---|---|---|
| R1, R2 | The limit exists if and only if an explicit ratio R of OpenAI's coefficients is constant, and any limit is greater than 1 | Lean (the mathematics appeared earlier from Plasma AI and from Shimizu) | lean/Erdos417/Unconditional.lean |
| R3 | The formal-conjectures statements in their conditional form | Lean | lean/Erdos417/FC_Erdos417.lean |
| R4 | The limit points form a closed interval and R is continuous | Lean | lean/Erdos417/PL_LimitPoints.lean, PL_Circle.lean |
| R5 | V′ is regularly varying | Lean | lean/Erdos417/VpRegularProof.lean |
| R6 | limsup V/V′ < 1.182926 | Certified by two exact programs, depending on Josepho's deduction from OpenAI's estimates | certificates/bound/ |
| R7 | No upper-bound proof of the class C(y) goes below 1.1587294 at y = 257 | Proved, with certified values | certificates/barrier/, docs/bound_barrier.md |
| R8 | Conjecture E417 with Hypothesis FCM and smaller premises implies that the limit does not exist | Proved from named premises, with the certificate arithmetic in Lean | lean/Erdos417/I8T_Ex37.lean, Step7_Closure*.lean, certificates/conditional/ |

## Building the Lean proofs

The Lean project is in lean/. It uses the toolchain named in lean/lean-toolchain, Mathlib and PrimeNumberTheoremAnd at the commits in lean/lake-manifest.json.

```
cd lean
lake exe cache get
lake build Erdos417
```

The build prints the axioms of the main theorems. Every one of them should be a subset of propext, Classical.choice and Quot.sound. The only sorry warnings come from the PrimeNumberTheoremAnd library, and no theorem here depends on them. The GitHub workflow in .github/workflows/lean.yml runs the build and fails if any theorem uses another axiom.

## Checking the certificates

The scripts need Python 3 with numpy. The bound R6 takes about 40 minutes with the exact evaluator and about 6 minutes with the fast one.

```
python certificates/bound/eval_exact.py 257 100000000000 certificates/bound/weights_1182926.txt 100000000
python certificates/bound/eval_fast.py 257 100000000000 certificates/bound/weights_1182926.txt 100000000
```

The last argument sums the rough term over primes up to 10⁸, and leaving it out gives the weaker value 1.1829382. Both scripts print U and 1/(1 − U), and the reference outputs are the .out files in the same folder. The barrier values come from certificates/barrier/barrier_values.py, with its logs beside it. The conditional certificates are in certificates/conditional/certificates_final.json and the exact checker is check_certificate.py. The two nominal tables it reads are about 570 MB each, which is too large for GitHub, so they are in a separate Zenodo dataset, with the DOI 10.5281/zenodo.25867393 (https://doi.org/10.5281/zenodo.25867393). The script certificates/flat_chains/dcrit_exact.py takes one of them as input, and the SHA256SUMS.txt file in that record gives their checksums.

## Citing this work

If you use the results, the Lean proofs, the certificates or the data in this repository, please cite the paper and this repository, and keep the credit to the earlier work listed under Credits. The licences also require credit: anyone who reuses the code must keep the NOTICE file with the author's name (Apache 2.0), and anyone who reuses the paper's text or figures must credit the author (CC BY 4.0). GitHub's "Cite this repository" button gives the same citation from CITATION.cff. Zenodo keeps a permanent copy of each release, with the DOI 10.5281/zenodo.25867140 for all versions and 10.5281/zenodo.25867141 for version 1.0.0.

```
@misc{sharma2027erdos417,
  author = {Sharma, Samyak},
  title  = {Erd{\H{o}}s Problem \#417: an improved upper bound, a barrier for upper-bound methods, and a conditional answer},
  year   = {2027},
  note   = {Lean proofs, certificates and paper, version 1.0.0},
  doi    = {10.5281/zenodo.25867140},
  url    = {https://doi.org/10.5281/zenodo.25867140}
}
```

## Credits

This work builds on OpenAI's asymptotic formula for the number of totients and its Lean formalisation, on the written reduction by the Plasma AI wiki and by Shimizu, and on Josepho's comparison method. The paper lists all sources. I directed and guided the use of Claude, an AI system made by Anthropic, for computation and for assistance in proving the results, and the section "Use of AI tools" in the paper describes how.

## Licence

The code is under the Apache License 2.0 (LICENSE) and the text in paper/ and docs/ is under CC BY 4.0. The folders lean/OAI/ and lean/ComparatorChallenges/ hold OpenAI's Lean code, copied without change under its own Apache 2.0 licence (lean/LICENSE-OpenAI). NOTICE gives the details.
