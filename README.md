# Complete Classification of Non-Uniform Eight-Vertex GKS Correlation Inequalities (`ORB-PHYS-64`)

[![Verify Lean 4](https://github.com/sntntHb/eight-vertex-gks-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/eight-vertex-gks-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24710070.svg)](https://doi.org/10.5281/zenodo.24710070)
[![Unsolved Science PR #3348](https://img.shields.io/badge/unsolved--science-PR%20%233348-blue)](https://github.com/Okidoki9903/unsolved-science/pull/3348)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24710070](https://doi.org/10.5281/zenodo.24710070) ([Record 24710070](https://zenodo.org/records/24710070))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24710069](https://doi.org/10.5281/zenodo.24710069)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **ORB-PHYS-64** inside OpenProblemBench (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)): characterizing Griffiths–Kelly–Sherman (GKS) positive-correlation inequalities for the eight-vertex model with general non-uniform vertex weights $`(a, b, c, d) \ge 0`$ and diagonal observables of Ardonne–Fendley–Fradkin (AFF) generalized toric-code ground states (Björnberg & Lees 2023, [`arXiv:2201.00176`](https://arxiv.org/abs/2201.00176), Theorem 1.1 & Remark 3.2).

---

## Main Theorems Verified in Lean 4

In [`EightVertexGKS.lean`](EightVertexGKS.lean) (6,901 lines, **979 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), instantiated over any Archimedean ordered field $`F`$ and concretely by `RatCore`:

| Theorem / Family | Statement & Mathematical Scope |
|---|---|
| `main_characterization_even_tori` | All Björnberg–Lees Theorem 1.1 single-pair ($`A^\eta_C`$) and two-pair ($`A^{\eta,\nu}_C`$) inequalities hold simultaneously across **all** even tori $`\mathbb{T}_{2m,2n}`$ and all $`\eta,\nu`$ **iff** $`(a,b,c,d) \in \mathcal{S}_{\mathrm{even}}`$ (the exact **11 rays**: $`(t,t,t,t)`$, 4 pure single-pair rays, and 6 equal two-pair rays, $`t > 0`$). |
| `main_characterization_strictly_positive` | For strictly positive weights $`a,b,c,d > 0`$, Theorem 1.1 holds across all even tori **iff** $`a = b = c = d`$. |
| `main_characterization_six_vertex` | Every interior six-vertex weight tuple $`(a,b,c,0)`$ with $`a,b,c > 0`$ fails Theorem 1.1 on some even torus $`\mathbb{T}_{2m,2n}`$. |
| `ZRowSpecs_eq_eigenvalues` & `exists_even_fail_of_not_inSEven` | Exact $`4\times 4`$ transfer-matrix diagonalization for $`\mathbb{T}_{2,n}`$ plus $`D_8`$ lattice symmetries and 5 explicit counterexample families (`cov_2x2_single_B_neg`, `cov_2x4_single_C_eq_neg`, `cov_2x2k_adj_row_A_neg`, `cov_2x2k_1v2row_B_neg`, `cov_4x4_diag_AC_neg`) exhausting $`(F_{\ge 0}^4 \setminus \{0\}) \setminus \mathcal{S}_{\mathrm{even}}`$. |
| `ferro_GKS_A`–`ferro_GKS_D`, `universal_duplicate_GKS` | Duplicate-variable Ginibre expansion proving universal GKS positivity for fixed pair $`A`$ (and $`\{A,X\}`$) on **all** finite tori $`\mathbb{T}_{m,n}`$ throughout the 4D ferromagnetic cone $`\mathcal{F}_A = \{a \ge \max(b,c,d),\; ab \ge cd,\; ac \ge bd,\; ad \ge bc\}`$ (i.e., $`K_1, K_2, K_3 \ge 0`$), and symmetrically for $`\mathcal{F}_B`$ (all tori) and $`\mathcal{F}_C, \mathcal{F}_D`$ (even tori). *(Proved as a universal sufficient cone for fixed $`\eta`$.)* |
| `aff_diagonal_equivalence`, `quantum_aff_characterization_even_tori` | Born-rule covariance identity $`\langle Q_1 Q_2\rangle_\Psi - \langle Q_1\rangle_\Psi\langle Q_2\rangle_\Psi = Z^{-2}\mathrm{Cov}_{a,b,c,d}(A_1,A_2)`$ transferring both the 11-ray equivalence and the ferromagnetic cones to quantum AFF ground states. |
| `cov_3x3_diag_equal_neg`, `uniform_exact_iff_arbitrary_torus`, `erratum_3x3_uniform_neg` | Odd-torus classification (`all_ineq_hold_on_S_all_nonuniform`) plus an exact **uniform-model erratum on $`\mathbb{T}_{3,3}`$**: at uniform weights $`(t,t,t,t)`$ with strictly contractible $`C_1 = \{(0,0),(0,1),(1,0),(1,1)\}`$, isolated $`C_2 = \{(2,2)\}`$, and $`\eta = \text{VII}`$, global $`\mathbb{F}_2`$-homology forces $`Z=1024 t^9, Z_1=8 t^9, Z_2=256 t^9, Z_{12}=0, \mathrm{Cov} = -2048 t^{18} < 0`$. |

---

## Repository Contents

- [`EightVertexGKS.lean`](EightVertexGKS.lean) — Self-contained pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python exact integer/rational verifier (7/7 suites passed, exit code 0).
- [`paper/eight_vertex_gks.tex`](paper/eight_vertex_gks.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean EightVertexGKS.lean
python verify_all.py
```

## License

MIT License. See [`LICENSE`](LICENSE).
