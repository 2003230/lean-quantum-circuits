# Prior art: certified local computation of ZZ crosstalk

Scope: about 15 targeted web searches (2026-11-30), plus a full-text read of the closest paper.
There was no systematic arXiv or Scholar sweep, and paywalled texts were not read. A niche paper,
especially in mathematical physics or numerical linear algebra, may have been missed. **Nothing
here is a priority claim.**

## Closest works

* **Alghadeer et al.**, "Crosstalk Dispersion and Spatial Scaling in Superconducting Qubit Arrays",
  [arXiv:2512.18148](https://arxiv.org/abs/2512.18148) (Phys. Rev. Research, 2026).
  * What it does: models ZZ in fixed-frequency transmon lattices, gives a Demko-type exponential
    decay statement for inverse banded capacitance matrices, and calls its Neumann-series argument
    a constructive Combes–Thomas.
  * Limits: the ZZ remainders are perturbative, decay with distance is a fitted ansatz, and there
    is no certified truncation bound.
  * Overlap: partial on locality; none on certification.
* **Xu, Manabputra, Vignes, Ansari, Martinis**, "Lattice Hamiltonians and Stray Interactions within
  Quantum Processors", PRApplied 22, 064030 (2024), [arXiv:2402.09145](https://arxiv.org/abs/2402.09145).
  Compares many-body and two-body stray ZZ, with no rigorous bounds. Overlap: motivation only.
* [arXiv:2312.04186](https://arxiv.org/abs/2312.04186) (Ni, Wang, Chao, Chen). Search snippets
  suggest it says that local Schrieffer–Wolff certifies only ground-state energies, not ZZ, and
  that a rigorous treatment remains open. Not yet confirmed from the full text.
* Consani and Warburton, NJP 22, 053040 (2020): local basis reduction plus Schrieffer–Wolff for
  superconducting qubits. Gap-dependent and not certified.

## Rigorous locality (background, different tools)

* Bravyi, DiVincenzo, Loss, Ann. Phys. 326, 2793 (2011), [arXiv:1105.0675](https://arxiv.org/abs/1105.0675).
  Rigorous Schrieffer–Wolff; needs a spectral gap.
* De Roeck and Schütz, "Local perturbations perturb — exponentially — locally",
  [arXiv:1501.04571](https://arxiv.org/abs/1501.04571). Lieb–Robinson and quasi-adiabatic methods;
  needs a gap.
* Wang, Foss-Feig, Hazzard, PRR 3, L032047 (2021), [arXiv:2009.12032](https://arxiv.org/abs/2009.12032).
  Rigorous finite-size error bounds on local observables. The nearest conceptual analogue to
  certified cluster truncation.
* Cancès, Dusson, Maday, Stamm, Vohralík, Math. Comp. 89 (2020), [arXiv:2008.04140](https://arxiv.org/abs/2008.04140).
  Guaranteed a posteriori eigenvalue bounds.

## Standard ingredients used here

* Residual and Kato–Temple bounds (Temple 1928; Kato 1949; Weinstein).
* Combes–Thomas decay (1973) and Demko–Moss–Smith decay of inverses (1984).
* The energy-participation (EPR) cross-Kerr formula: Minev et al., npj QI 7, 131 (2021),
  [arXiv:2010.00620](https://arxiv.org/abs/2010.00620).
* The inequality `(μ - λ)² (e · φ)² ≤ ‖(H - λ) φ‖²` is elementary spectral theory.

## Formal verification

Lean work exists on quantum information, a QEC distance certificate
([arXiv:2605.16523](https://arxiv.org/abs/2605.16523)), quantum programs
([arXiv:2610.17708](https://arxiv.org/abs/2610.17708)) and a spin-chain gap bound
([arXiv:2611.11049](https://arxiv.org/abs/2611.11049)). None of the works found treats device
Hamiltonians or superconducting circuit design.

## Assessment

**Appears new, based on the works found:**
* An a priori ZZ truncation bound for qubit arrays, computed only from cluster-boundary residuals,
  with no spectral gap assumption: `|ΔZZ| ≤ (ρ₁₁ + ρ₁₀ + ρ₀₁) / √w`.
* Machine-checked proofs of a hardware-design quantity.

**Standard:** zero-extended trial vectors, residual and Kato–Temple bounds, Combes–Thomas decay,
EPR, and exact diagonalization of small clusters.

**Caveat (raised in review):** the bound scales as `1/√w`. Near avoided crossings the dressed
states hybridize, `w` is small, and the bound becomes weak. This is the regime where ZZ itself is
ill-defined, but it should be stated plainly.
