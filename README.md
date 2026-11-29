# QuantumCircuits: machine-checked foundations for superconducting circuit design

A small Lean 4 + Mathlib library that formalizes the classical mathematics behind
quantizing linear superconducting circuits ("black-box quantization"), plus a first,
machine-checked bound showing that ZZ crosstalk between qubits decays exponentially with
their distance on the wiring graph.

**Status: library plus preliminary results.** Everything is fully proved: no `sorry`, and the only
axioms are `propext`, `Classical.choice` and `Quot.sound`.

* The first graph-distance ZZ bound (`ZZLocality`) is correct within its model, but too loose for
  chip design. See [Limitations](#limitations).
* The **a priori cluster certificate** (`Apriori`) is accurate enough to be design-relevant within
  its model. On a simulated 100-qubit chip it certifies nearest-neighbour ZZ to about 5% (median)
  and long-range ZZ below about 0.5–0.8 kHz. It uses only local computations. See
  [Certified local ZZ](#certified-local-zz-a-priori).

日本語の概要は[下](#日本語の概要)にあります。

## Contents

### `QuantumCircuits/LCNetwork.lean`: lossless LC networks

An LC network on a finite node set is a capacitance matrix `C` (positive definite) and an
inverse-inductance matrix `K` (positive semidefinite). Its energy is `½ φ̇ᵀCφ̇ + ½ φᵀKφ`.

| Theorem | Statement |
|---|---|
| `IsMode.sq_freq_nonneg`, `IsMode.sq_freq_pos` | Every normal mode (`K v = ω² C v`) has `ω² ≥ 0`, and `ω² > 0` when `K` is positive definite. |
| `IsMode.C_orthogonal`, `IsMode.K_orthogonal` | Modes with different frequencies are orthogonal for both `C` and `K`. |
| `energy_sum_of_modes` | The energy of a superposition of modes is the sum of the modes' energies. |
| `exists_normal_modes` | Every network has a complete set of normal modes `V` with `VᵀCV = 1` and `VᵀKV = diag(ω²)`. |
| `energy_normal_form` | In mode coordinates the Hamiltonian is `∑ⱼ ½ (pⱼ² + ωⱼ² qⱼ²)`: independent harmonic oscillators. |
| `kron_posSemidef`, `kron_energy_le`, `kron_energy_eq` | Eliminating internal nodes (Kron reduction, a Schur complement) preserves passivity, and the reduced energy is exactly the minimum over the internal fluxes. |

### `QuantumCircuits/ZZLocality.lean`: locality of ZZ crosstalk

| Theorem | Statement |
|---|---|
| `mode_localization` | Agmon-type estimate for sparse couplings. If a mode is detuned by `δ` from every site except its home site, its amplitude decays like `(γ/δ)^dist`, where `γ` bounds the coupling mass of each row. |
| `mode_localization_weighted` | Combes–Thomas-type estimate with **no sparsity assumption**. If `∑_{l≠k} \|M_kl\| s^dist(k,l) ≤ γ < δ`, then `s^dist · \|v\| ≤ B`. Works for any real matrix. |
| `zz_distance_bound` | Triangle-inequality bound for first-order cross-Kerr sums `∑ cⱼ uⱼ² wⱼ²`. |
| `zz_graph_bound` | Sparse couplings on the wiring graph `G`: `\|χ_ab\| ≤ (∑\|cⱼ\|) (γ/δ)^(2 dist_G(a,b))`. |
| `zz_graph_bound_longrange` | Long-range couplings: `\|χ_ab\| ≤ (∑\|cⱼ\|) s^(−2 dist_G(a,b))`. |

**Model assumed by the ZZ theorems.**
* The cross-Kerr (ZZ) coefficient takes its first-order energy-participation (EPR) form,
  `χ_ab = ∑ⱼ cⱼ v_a(j)² v_b(j)²`, with `cⱼ = 2αⱼ` in the Bose–Hubbard picture.
* Each mode is detuned by at least `δ` from every site other than its home site.
* The (weighted) off-diagonal coupling mass of each row is below `δ`.

The theorems prove what follows from these assumptions. They do not prove that a physical chip
satisfies them.

### `QuantumCircuits/ZZCluster.lean`, `KatoTemple.lean`, `Apriori.lean`: certified local ZZ

Instead of diagonalizing the whole chip, compute ZZ on a small cluster around the pair, then
bound the error.

| Theorem | Statement |
|---|---|
| `exists_eigenvalue_near` | Residual bound: some eigenvalue `λ` satisfies `(λ - E)² ‖u‖² ≤ ‖(A - E) u‖²`. |
| `cluster_eigenvalue_near`, `zz_cluster_error` | First-order a posteriori error bars for cluster energies and cluster ZZ. |
| `temple_interval`, `temple_gap` | Temple / Kato–Temple inequalities: second-order eigenvalue bounds given a spectral gap. |
| `zz_cluster_error_second_order` | Second-order a posteriori error bar for cluster ZZ. |
| `overlap_energy` | No gap needed: `(μ - λ)² (e · φ)² ≤ ‖(H - λ) φ‖²` for any unit eigenvector `e`. |
| `local_residual` | The residual of a zero-extended cluster eigenvector lies just outside the cluster, so it is computable from local data. |
| `zz_apriori` | **A priori certificate:** `\|ZZ_full - ZZ_cluster\| ≤ (ρ₁₁ + ρ₁₀ + ρ₀₁)/√w`, with every `ρ` computed from the cluster alone. |

#### Certified local ZZ (a priori)

`scripts/zz_apriori.py` simulates a 10×10 chip (100 qubits) in the Bose–Hubbard model, up to two
excitations, with the parameters below. Dressed states are defined by overlap `≥ 1/2` with the
cluster states, so `w = 1/2`. The certificate held for every pair tested.

| Graph distance | Cluster radius | Cluster qubits (median) | Exact \|ZZ\| (median) | Certified error bar (median) | Bar / \|ZZ\| (median) |
|---|---|---|---|---|---|
| 1 | 3 | 32 | 19.5 kHz | 2.6 kHz | 0.20 |
| 1 | 4 | 48 | 19.5 kHz | 0.57 kHz | 0.05 (worst 0.51) |
| 2 | 4 | 56 | 0.023 kHz | 0.80 kHz | used as an upper bound |
| 3 | 4 | 65 | 0.00008 kHz | 0.48 kHz | used as an upper bound |

Each extra unit of cluster radius shrinks the bar by roughly 5–15×. The cost per pair does not
depend on the chip size.

### `zzcert/`: the tool

`zzcert` computes certified ZZ tables from a device description.

```
python -m zzcert examples/lattice_5x5.json --radius 2 --max-distance 2 [--verify] [--csv out.csv]
```

The input is JSON. Each qubit gives `id`, `freq_MHz` and `anharm_MHz`. Each coupling gives `a`,
`b` and `J_MHz`; any range is allowed, including long-range or parasitic couplings. For every pair
the tool prints:
* the cluster ZZ,
* the certified error bar from `zz_apriori` with `w = 1/2`,
* a certified upper bound on `|ZZ|`.

`--verify` also diagonalizes the whole chip, for small devices. `python tests/test_zzcert.py`
checks 340 certificates on a 5×5 example against exact diagonalization, with 0 violations.

The certificate bounds the **cluster truncation error within the model**. It does not cover
errors in the input parameters or physics missing from the model.

### `validation/alghadeer4x4.py`: test against a measured chip

The data come from the 16-qubit fixed-frequency lattice of
[arXiv:2512.18148](https://arxiv.org/abs/2512.18148) and
[arXiv:2505.22276](https://arxiv.org/abs/2505.22276), transcribed into `validation/data/`:
* measured qubit frequencies and anharmonicities,
* measured `|ZZ|` for all 24 nearest-neighbour pairs,
* couplings derived by the authors from ZZ,
* five independently measured couplings `J_SWAP`.

Results:
* **The certificate is always valid against the exact model.** Every exact model value lies inside
  its certified interval.
* **Independent test (T1).** With `J = J_SWAP` on the five pairs that have it, the predicted
  nearest-neighbour ZZ is within 3% of the measured value for 3 of the 5 pairs. It is off by 28%
  and 57% on the other two (Q10–Q11 and Q3–Q6), where `J_SWAP` differs from the J implied by ZZ.
* **Consistency test (T2).** With the authors' derived couplings, which is circular for these
  pairs, the model reproduces all 24 nearest-neighbour ZZ values within a few percent. That
  includes the two near-resonant outliers (209 kHz and 76 kHz).
* **Long range (T3): the model fails.** At Manhattan distance 2 and 3 it predicts mean `|ZZ|` of
  0.09 kHz and 0.0002 kHz. The measured means are about 4.8 kHz and 2.7 kHz (conditional on
  detection above 1 kHz, close to the noise floor). Adding the paper's Table 2 diagonal couplings,
  whose label mapping is unverified, raises the distance-2 mean only to 0.2–1 kHz. So the measured
  long-range ZZ is not explained by the listed couplings. Measured long-range couplings, such as
  enclosure-mediated ones, must be put into the model before the certificate says anything about
  real long-range crosstalk.

### `scripts/zz_check.py`: comparison with a real-chip parameter set

This script models a 4×4 lattice of fixed-frequency transmons using parameters from
[arXiv:2512.18148](https://arxiv.org/abs/2512.18148): `α/2π ≈ −196.4 MHz` and nearest-neighbour
`J/2π` between 401 kHz and 1.064 MHz. The frequencies sit in two interleaved bands near 4.8 and
4.9 GHz. The diagonal next-nearest-neighbour couplings are an assumed range that was not verified
in the source text.

The script compares three things:
* the exact ZZ, from diagonalizing the Bose–Hubbard Hamiltonian up to two excitations,
* the first-order EPR value,
* the proved bound.

Run it with `python scripts/zz_check.py` (needs numpy; about 2 minutes).

| Graph distance | Measured mean ZZ (paper) | Exact model, chip-like bands | Proved bound, distinct frequencies 16 MHz apart | Proved bound, distinct frequencies 60 MHz apart |
|---|---|---|---|---|
| 1 | ~22 kHz (~8 kHz without outliers) | 16.9 kHz | 4.7×10⁵ kHz | 5.6×10⁴ kHz |
| 2 | ~5 kHz | 0.08 kHz | 3.6×10⁴ kHz | 498 kHz |
| 3 | ~2.5 kHz | 0.013 kHz | 2.7×10³ kHz | 4.4 kHz |

The paper reports its means for D ≥ 2 as conditional on detection: only values above 1.0 kHz
were kept. The two bound columns use separate simulated frequency layouts in which every qubit
has its own frequency.

## Limitations

1. **The global gap assumption fails on real frequency layouts.** Real chips reuse frequencies
   across bands, so distant qubits in the same band are nearly degenerate. With the chip-like
   layout, the bound applied to only 1 of the 120 qubit pairs.
2. **The bound is loose.** When it does apply, it exceeds the exact ZZ by roughly 10³ to 10⁴×.
   The causes are the prefactor `∑|cⱼ| ∝ N` and the crude decay rate.
3. **The model is simpler than the chip.** The measured long-range ZZ is far above the
   nearest-neighbour model, which points to enclosure-mediated couplings. The long-range theorem
   can absorb such couplings if they are included in `M`. Also, the first-order EPR form
   overestimates the exact ZZ when `|Δ| < |α|`.

4. **Limits of the a priori certificate.**
   * It holds within the Bose–Hubbard model. The diagonal next-nearest-neighbour couplings are
     assumed, and enclosure-mediated couplings are not included.
   * It assumes that a dressed state with overlap `≥ w` exists. If none exists, the pair is
     resonant and ZZ is not well defined.
   * The ingredients (residual bounds, localization) are classical. What is new, as far as we
     found, is their combination into an a priori, machine-checked certificate for local ZZ
     computation.

Possible next steps for the first ZZ bound (`ZZLocality`):
* a gap condition that only has to hold locally,
* a prefactor that sums only over sites near the geodesic between the two qubits,
* applying the Combes–Thomas estimate directly to the two-excitation sector, to bound the exact
  ZZ without the EPR approximation.

## Building

```
lake exe cache get
lake build
```

Pinned to Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

## Related work

The searches behind this list were limited, so it may be incomplete.

* [arXiv:2611.31159](https://arxiv.org/abs/2611.31159): Lean 4 formalization of an RC low-pass filter. General networks are listed as future work.
* [arXiv:2603.25682](https://arxiv.org/abs/2603.25682): Isabelle/HOL formalization of Kron reduction for resistive networks.
* [arXiv:2010.00620](https://arxiv.org/abs/2010.00620): energy-participation quantization of Josephson circuits.
* [arXiv:2512.18148](https://arxiv.org/abs/2512.18148): crosstalk dispersion and spatial scaling in superconducting qubit arrays.
* [PhysLean / physlib](https://github.com/leanprover-community/physlib): Lean physics library, which includes the quantum harmonic oscillator.

We found no prior machine-checked formalization of LC-network normal modes, circuit quantization
or a graph-distance ZZ bound. This is "not found in our search", not a claim of priority.

A focused prior-art check for the certified local ZZ method is in
[docs/prior-art.md](docs/prior-art.md). In the works we found, the a priori, gap-free,
machine-checked certificate appears new, while every ingredient is standard. A literature survey
in Japanese is in [docs/research-notes-ja.md](docs/research-notes-ja.md).

The proofs and scripts were developed with the help of an AI coding agent. Every theorem is
checked by the Lean kernel.

## License

Apache License 2.0. See [LICENSE](LICENSE).

---

## 日本語の概要

超伝導量子回路の設計理論を、Lean 4 と Mathlib で機械検証したライブラリです。中身は、線形回路の量子化（ブラックボックス量子化）の数学的な基礎と、量子ビット間の不要な相互作用（ZZ クロストーク）の上界です。

- **LC 回路の基礎**：モードの存在と完全性、ハミルトニアンが独立な調和振動子の和 Σ½(p²+ω²q²) に分かれること、クロン縮約で受動性が保たれること。
- **ZZ の局所性**：配線グラフ上の距離に対して、ZZ が指数関数的に減ることの上界。遠くへの結合がある場合も扱えます（Combes–Thomas 型の評価）。
- **保証つきの局所計算（事前の保証）**：2つの量子ビットの周りの小さなクラスターだけで ZZ を計算し、その誤差を、チップ全体を計算せずに保証します（`zz_apriori`）。100量子ビットのシミュレーションでは、隣どうしの ZZ を約5%（中央値）の精度で保証し、離れた量子ビットどうしの ZZ は約0.5〜0.8 kHz 以下と保証しました。保証が破れた組はありません。模型と仮定は「Limitations」の節を参照してください。
- **実データとの比較**：最初の上界（`ZZLocality`）は正しく、シミュレーションで破れた例はありません。ただし、周波数を使い回す実際の配置ではほとんど適用できず、適用できても実際の値より約1,000〜10,000倍緩いです。設計に使うには改良が必要です（「Limitations」の節を参照）。

`sorry` はなく、使っている公理は標準の3つだけです。
