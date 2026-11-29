import QuantumCircuits.KatoTemple

/-!
# A priori certificates for cluster ZZ (no full-chip computation, no spectral gap)

The error bars in `ZZCluster` and `KatoTemple` need the full-chip eigenvectors, so they are
a posteriori certificates. This file reverses the argument. The cluster eigenvector `φ`, extended
by zero, is used as a trial state for the **full** Hamiltonian.

* `overlap_energy`: for a unit eigenvector `e` with eigenvalue `μ`,
  `(μ - λ)² (e · φ)² ≤ ‖(H - λ) φ‖²`. The proof needs only symmetry and Cauchy–Schwarz; there is
  no spectral gap assumption.
* `local_residual`: the residual of the extended cluster vector lives just outside the cluster:
  `‖(H - λ) φ‖² = ∑_{y ∉ Λ} (∑_{x ∈ Λ} H y x φ x)²`. It is computable from the cluster and its
  couplings to the outside.
* `apriori_energy`: every full eigenstate with overlap `(e · φ)² ≥ w` has energy within `ρ / √w` of
  the cluster eigenvalue.
* `zz_apriori`: `|ZZ_full - ZZ_cluster| ≤ (ρ₁₁ + ρ₁₀ + ρ₀₁) / √w`, with the dressed states of the
  full chip defined by overlap `≥ w` with the cluster states.

Since `ρ` decays exponentially with the cluster radius (`mode_localization_weighted`) and the
one- and two-excitation clusters are small, the error bar can be made as small as needed by
enlarging the cluster.
-/
open Matrix
namespace QuantumCircuits.Cluster
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Overlap–energy inequality (no spectral gap needed).** If `e` is a unit eigenvector of a real
symmetric `A` with eigenvalue `μ`, then for every trial vector `φ` and number `λ`,
`(μ - λ)² (e · φ)² ≤ ‖(A - λ) φ‖²`. Any eigenstate that overlaps substantially with a trial
state with small residual has energy close to `λ`. -/
theorem overlap_energy {A : Matrix n n ℝ} (hA : Aᵀ = A) {μ lam : ℝ} {e : n → ℝ}
    (he : A *ᵥ e = μ • e) (hn : e ⬝ᵥ e = 1) (φ : n → ℝ) :
    (μ - lam) ^ 2 * (e ⬝ᵥ φ) ^ 2 ≤
      ((A - lam • (1 : Matrix n n ℝ)) *ᵥ φ) ⬝ᵥ ((A - lam • (1 : Matrix n n ℝ)) *ᵥ φ) := by
  set w := (A - lam • (1 : Matrix n n ℝ)) *ᵥ φ
  have hsym : e ⬝ᵥ (A *ᵥ φ) = μ * (e ⬝ᵥ φ) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, he, smul_dotProduct, smul_eq_mul]
  have hew : e ⬝ᵥ w = (μ - lam) * (e ⬝ᵥ φ) := by
    simp only [w, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hsym]
    ring
  have cs : (e ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ w := by
    have h0 : 0 ≤ (w - (e ⬝ᵥ w) • e) ⬝ᵥ (w - (e ⬝ᵥ w) • e) := by
      have := dotProduct_self_star_nonneg (w - (e ⬝ᵥ w) • e); simpa using this
    have hexp : (w - (e ⬝ᵥ w) • e) ⬝ᵥ (w - (e ⬝ᵥ w) • e) = w ⬝ᵥ w - (e ⬝ᵥ w) ^ 2 := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hn, dotProduct_comm w e]
      ring
    linarith
  rw [hew, mul_pow] at cs
  exact cs

/-- **Local residual.** Let `φ` vanish outside the cluster `Λ` and solve the cluster eigen-equation
`∑_{x ∈ Λ} H y x φ x = λ φ y` for `y ∈ Λ`. Then its residual in the full system is supported just
outside `Λ`, and its size is computable from the cluster and its couplings to the outside:
`‖(H - λ) φ‖² = ∑_{y ∉ Λ} (∑_{x ∈ Λ} H y x φ x)²`. -/
theorem local_residual (H : Matrix n n ℝ) (Λ : Finset n) {lam : ℝ} {φ : n → ℝ}
    (hsupp : ∀ x ∉ Λ, φ x = 0) (heig : ∀ y ∈ Λ, ∑ x ∈ Λ, H y x * φ x = lam * φ y) :
    ((H - lam • (1 : Matrix n n ℝ)) *ᵥ φ) ⬝ᵥ ((H - lam • (1 : Matrix n n ℝ)) *ᵥ φ) =
      ∑ y ∈ Λᶜ, (∑ x ∈ Λ, H y x * φ x) ^ 2 := by
  have hrow : ∀ y, (H *ᵥ φ) y = ∑ x ∈ Λ, H y x * φ x := by
    intro y
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_add_sum_compl Λ]
    have : ∑ x ∈ Λᶜ, H y x * φ x = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hsupp x (Finset.mem_compl.mp hx), mul_zero]
    rw [this, add_zero]
  have hr : ∀ y, ((H - lam • (1 : Matrix n n ℝ)) *ᵥ φ) y = ∑ x ∈ Λ, H y x * φ x - lam * φ y := by
    intro y
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hrow]
  simp only [dotProduct]
  rw [← Finset.sum_add_sum_compl Λ]
  have h1 : ∑ y ∈ Λ, ((H - lam • (1 : Matrix n n ℝ)) *ᵥ φ) y *
      ((H - lam • (1 : Matrix n n ℝ)) *ᵥ φ) y = 0 :=
    Finset.sum_eq_zero fun y hy => by rw [hr, heig y hy, sub_self, zero_mul]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hr, hsupp y (Finset.mem_compl.mp hy), mul_zero, sub_zero, sq]

/-- **A priori cluster energy certificate.** Every unit eigenvector `e` of the full `H` whose
overlap with the cluster eigenvector `φ` satisfies `(e · φ)² ≥ w > 0` has energy `μ` with
`|μ - λ| ≤ √(ρ² / w)`, where `ρ² = ∑_{y ∉ Λ} (∑_{x ∈ Λ} H y x φ x)²` is computed from the cluster
alone. No spectral gap and no knowledge of the full eigenvectors is needed. -/
theorem apriori_energy (H : Matrix n n ℝ) (hH : Hᵀ = H) (Λ : Finset n) {lam μ w : ℝ}
    {φ e : n → ℝ} (hsupp : ∀ x ∉ Λ, φ x = 0)
    (heig : ∀ y ∈ Λ, ∑ x ∈ Λ, H y x * φ x = lam * φ y)
    (he : H *ᵥ e = μ • e) (hn : e ⬝ᵥ e = 1) (hw : 0 < w) (hov : w ≤ (e ⬝ᵥ φ) ^ 2) :
    |μ - lam| ≤ Real.sqrt ((∑ y ∈ Λᶜ, (∑ x ∈ Λ, H y x * φ x) ^ 2) / w) := by
  have h := overlap_energy hH he hn φ (lam := lam)
  rw [local_residual H Λ hsupp heig] at h
  apply Real.abs_le_sqrt
  rw [le_div_iff₀ hw]
  calc (μ - lam) ^ 2 * w ≤ (μ - lam) ^ 2 * (e ⬝ᵥ φ) ^ 2 :=
        mul_le_mul_of_nonneg_left hov (sq_nonneg _)
    _ ≤ _ := h

/-- The locally computable residual size `ρ = √(∑_{y ∉ Λ} (∑_{x ∈ Λ} H y x φ x)²)`. -/
noncomputable def localResidual (H : Matrix n n ℝ) (Λ : Finset n) (φ : n → ℝ) : ℝ :=
  Real.sqrt (∑ y ∈ Λᶜ, (∑ x ∈ Λ, H y x * φ x) ^ 2)

/-- **A priori ZZ certificate.** Let `H₁`, `H₂` be the one- and two-excitation Hamiltonians of the
full chip, and `φ₁₀`, `φ₀₁` (on `Λ₁`) and `φ₁₁` (on `Λ₂`) cluster eigenvectors with cluster
eigenvalues `λ₁₀`, `λ₀₁`, `λ₁₁`. Define the dressed states of the full chip as unit eigenvectors
`e₁₀`, `e₀₁`, `e₁₁` with overlap `(e · φ)² ≥ w` with the corresponding cluster state (for
`w > 1/2` such a state is unique). Then
`|ZZ_full - ZZ_cluster| ≤ (ρ₁₁ + ρ₁₀ + ρ₀₁) / √w`,
where every `ρ` is computed from the clusters and their couplings to the outside only. -/
theorem zz_apriori {X₁ X₂ : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (H₁ : Matrix X₁ X₁ ℝ) (H₂ : Matrix X₂ X₂ ℝ) (s₁ : H₁ᵀ = H₁) (s₂ : H₂ᵀ = H₂)
    (Λ₁ : Finset X₁) (Λ₂ : Finset X₂) {l₁₀ l₀₁ l₁₁ E₁₀ E₀₁ E₁₁ w : ℝ}
    {φ₁₀ φ₀₁ e₁₀ e₀₁ : X₁ → ℝ} {φ₁₁ e₁₁ : X₂ → ℝ}
    (p₁₀ : ∀ x ∉ Λ₁, φ₁₀ x = 0) (p₀₁ : ∀ x ∉ Λ₁, φ₀₁ x = 0) (p₁₁ : ∀ x ∉ Λ₂, φ₁₁ x = 0)
    (c₁₀ : ∀ y ∈ Λ₁, ∑ x ∈ Λ₁, H₁ y x * φ₁₀ x = l₁₀ * φ₁₀ y)
    (c₀₁ : ∀ y ∈ Λ₁, ∑ x ∈ Λ₁, H₁ y x * φ₀₁ x = l₀₁ * φ₀₁ y)
    (c₁₁ : ∀ y ∈ Λ₂, ∑ x ∈ Λ₂, H₂ y x * φ₁₁ x = l₁₁ * φ₁₁ y)
    (f₁₀ : H₁ *ᵥ e₁₀ = E₁₀ • e₁₀) (f₀₁ : H₁ *ᵥ e₀₁ = E₀₁ • e₀₁) (f₁₁ : H₂ *ᵥ e₁₁ = E₁₁ • e₁₁)
    (n₁₀ : e₁₀ ⬝ᵥ e₁₀ = 1) (n₀₁ : e₀₁ ⬝ᵥ e₀₁ = 1) (n₁₁ : e₁₁ ⬝ᵥ e₁₁ = 1) (hw : 0 < w)
    (o₁₀ : w ≤ (e₁₀ ⬝ᵥ φ₁₀) ^ 2) (o₀₁ : w ≤ (e₀₁ ⬝ᵥ φ₀₁) ^ 2) (o₁₁ : w ≤ (e₁₁ ⬝ᵥ φ₁₁) ^ 2) :
    |(E₁₁ - E₁₀ - E₀₁) - (l₁₁ - l₁₀ - l₀₁)| ≤
      (localResidual H₂ Λ₂ φ₁₁ + localResidual H₁ Λ₁ φ₁₀ + localResidual H₁ Λ₁ φ₀₁) /
        Real.sqrt w := by
  have a₁₀ : |E₁₀ - l₁₀| ≤ localResidual H₁ Λ₁ φ₁₀ / Real.sqrt w := by
    have := apriori_energy H₁ s₁ Λ₁ p₁₀ c₁₀ f₁₀ n₁₀ hw o₁₀
    rwa [Real.sqrt_div' _ hw.le] at this
  have a₀₁ : |E₀₁ - l₀₁| ≤ localResidual H₁ Λ₁ φ₀₁ / Real.sqrt w := by
    have := apriori_energy H₁ s₁ Λ₁ p₀₁ c₀₁ f₀₁ n₀₁ hw o₀₁
    rwa [Real.sqrt_div' _ hw.le] at this
  have a₁₁ : |E₁₁ - l₁₁| ≤ localResidual H₂ Λ₂ φ₁₁ / Real.sqrt w := by
    have := apriori_energy H₂ s₂ Λ₂ p₁₁ c₁₁ f₁₁ n₁₁ hw o₁₁
    rwa [Real.sqrt_div' _ hw.le] at this
  have : (E₁₁ - E₁₀ - E₀₁) - (l₁₁ - l₁₀ - l₀₁) = (E₁₁ - l₁₁) - (E₁₀ - l₁₀) - (E₀₁ - l₀₁) := by ring
  rw [this, add_div, add_div]
  calc |(E₁₁ - l₁₁) - (E₁₀ - l₁₀) - (E₀₁ - l₀₁)|
      ≤ |E₁₁ - l₁₁| + |E₁₀ - l₁₀| + |E₀₁ - l₀₁| := by
        have h1 := abs_sub (E₁₁ - l₁₁ - (E₁₀ - l₁₀)) (E₀₁ - l₀₁)
        have h2 := abs_sub (E₁₁ - l₁₁) (E₁₀ - l₁₀)
        linarith
    _ ≤ _ := by gcongr

end QuantumCircuits.Cluster
