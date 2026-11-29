import Mathlib

/-!
# Certified local computation of ZZ crosstalk

Computing ZZ crosstalk on a small cluster of qubits around the pair `a, b`, instead of on the whole
chip, is accurate in practice. In `scripts/zz_cluster.py`, a cluster of 6 to 8 sites reproduces the
16-site value to 0.05% (median) and 1.5% (worst). This file proves why, with an explicit error bar.

* `exists_eigenvalue_near`: residual bound. For a real symmetric `A` and any `u ≠ 0`, some
  eigenvalue `λ` satisfies `(λ - E)² ‖u‖² ≤ ‖(A - E) u‖²`.
* `cluster_residual`: restricting a full eigenvector to the cluster `Λ` violates the cluster
  eigen-equation exactly by its coupling to sites outside `Λ`.
* `cluster_eigenvalue_near`: every full eigenvalue has a cluster eigenvalue within
  `√(|Λ| ε² / ‖ψ|_Λ‖²)`, where `ε` bounds the boundary coupling.
* `boundary_coupling_le`: a localized eigenvector (`|ψ y| ≤ B s^(-d y)`, for instance from
  `mode_localization_weighted`) has boundary coupling at most `g B s^(-r)` when the cluster has
  radius `r`.
* `zz_cluster_error`: combining the three energies, `ZZ = E₁₁ - E₁₀ - E₀₁` differs from the
  corresponding combination of cluster eigenvalues by at most the sum of the three error bars.

Caveat. The theorem guarantees that the cluster has eigenvalues within the error bars. Identifying
them with the dressed states `|10⟩, |01⟩, |11⟩` of the cluster also needs a spectral gap larger
than the error bar.
-/

open Matrix

namespace QuantumCircuits.Cluster

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma spectral_real' {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ((hA.eigenvectorUnitary : Matrix n n ℝ))ᵀ * (hA.eigenvectorUnitary : Matrix n n ℝ) = 1 ∧
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * diagonal hA.eigenvalues *
      ((hA.eigenvectorUnitary : Matrix n n ℝ))ᵀ := by
  constructor
  · have := Unitary.star_mul_self_of_mem (hA.eigenvectorUnitary).2
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

lemma dot_orth {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (x : n → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
    mulVec_mulVec, hU, one_mulVec]

/-- **Residual eigenvalue bound.** For a real symmetric matrix `A`, a number `E` and a nonzero
vector `u`, some eigenvalue `λ` of `A` satisfies `(λ - E)² ‖u‖² ≤ ‖(A - E) u‖²`. -/
theorem exists_eigenvalue_near {A : Matrix n n ℝ} (hA : A.IsHermitian) (E : ℝ) (u : n → ℝ)
    (hu : u ≠ 0) :
    ∃ i, (hA.eigenvalues i - E) ^ 2 * (u ⬝ᵥ u) ≤
      ((A - E • (1 : Matrix n n ℝ)) *ᵥ u) ⬝ᵥ ((A - E • (1 : Matrix n n ℝ)) *ᵥ u) := by
  obtain ⟨hU, hAe⟩ := spectral_real' hA
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  set lam := hA.eigenvalues
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hne : (Finset.univ : Finset n).Nonempty := by
    by_contra h
    apply hu; funext x; exact absurd ⟨x, Finset.mem_univ x⟩ h
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => (lam i - E) ^ 2) hne
  refine ⟨i, ?_⟩
  set c := Uᵀ *ᵥ u
  have hu_eq : u = U *ᵥ c := by rw [mulVec_mulVec, hU', one_mulVec]
  have hAE : A - E • (1 : Matrix n n ℝ) = U * diagonal (fun j => lam j - E) * Uᵀ := by
    have h1 : E • (1 : Matrix n n ℝ) = U * diagonal (fun _ => E) * Uᵀ := by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU']
    rw [h1, hAe, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  have hr : (A - E • (1 : Matrix n n ℝ)) *ᵥ u = U *ᵥ (diagonal (fun j => lam j - E) *ᵥ c) := by
    rw [hAE, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hr, dot_orth hU, hu_eq, dot_orth hU]
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := hi j (Finset.mem_univ j)
  nlinarith [sq_nonneg (c j), mul_le_mul_of_nonneg_right this (sq_nonneg (c j))]

section Cluster
variable (H : Matrix n n ℝ) (Λ : Finset n)

/-- The cluster Hamiltonian: `H` restricted to the sites (Fock states) in `Λ`. -/
def clusterMat : Matrix Λ Λ ℝ := H.submatrix Subtype.val Subtype.val

/-- **Cluster residual.** If `ψ` is an eigenvector of the full `H`, its restriction to `Λ`
fails the cluster eigen-equation exactly by the coupling to the outside of `Λ`. -/
lemma cluster_residual {E : ℝ} {ψ : n → ℝ} (hψ : H *ᵥ ψ = E • ψ) (x : Λ) :
    ((clusterMat H Λ - E • (1 : Matrix Λ Λ ℝ)) *ᵥ (fun y : Λ => ψ y)) x =
      - ∑ y ∈ Λᶜ, H x y * ψ y := by
  have hfull : ∑ y, H x y * ψ y = E * ψ x := by
    have := congrFun hψ x; simpa [mulVec, dotProduct] using this
  rw [← Finset.sum_add_sum_compl Λ] at hfull
  have hsub : ∑ y : Λ, H x y * ψ y = ∑ y ∈ Λ, H x y * ψ y :=
    Finset.sum_coe_sort Λ (fun y => H x y * ψ y)
  rw [sub_mulVec, smul_mulVec, one_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hc : (clusterMat H Λ *ᵥ fun y : Λ => ψ y) x = ∑ y : Λ, H x y * ψ y := by
    simp [clusterMat, mulVec, dotProduct]
  rw [hc, hsub]
  linarith

/-- **Eigenvalue locality.** Let `ψ` be an eigenvector of `H` with eigenvalue `E`, nonzero on `Λ`.
If its coupling to the outside satisfies `|∑_{y ∉ Λ} H x y ψ y| ≤ ε` for every `x ∈ Λ`, then the
cluster Hamiltonian has an eigenvalue `λ` with `(λ - E)² ‖ψ|_Λ‖² ≤ |Λ| ε²`. -/
theorem cluster_eigenvalue_near (hH : H.IsHermitian) {E ε : ℝ} {ψ : n → ℝ}
    (hψ : H *ᵥ ψ = E • ψ) (hne : (fun y : Λ => ψ y) ≠ 0)
    (hε : ∀ x ∈ Λ, |∑ y ∈ Λᶜ, H x y * ψ y| ≤ ε) :
    ∃ i, ((hH.submatrix (Subtype.val : Λ → n)).eigenvalues i - E) ^ 2 *
        ((fun y : Λ => ψ y) ⬝ᵥ (fun y : Λ => ψ y)) ≤ Λ.card * ε ^ 2 := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_near (hH.submatrix (Subtype.val : Λ → n)) E _ hne
  refine ⟨i, le_trans hi ?_⟩
  have hres := cluster_residual H Λ hψ
  simp only [clusterMat] at hres
  have : ∀ x : Λ, ((H.submatrix Subtype.val Subtype.val - E • (1 : Matrix Λ Λ ℝ)) *ᵥ
      (fun y : Λ => ψ y)) x ^ 2 ≤ ε ^ 2 := by
    intro x
    rw [hres x, neg_sq]
    have h := hε x x.2
    exact sq_le_sq' (by linarith [abs_le.mp h]) (abs_le.mp h).2
  calc _ = ∑ x : Λ, ((H.submatrix Subtype.val Subtype.val - E • (1 : Matrix Λ Λ ℝ)) *ᵥ
        (fun y : Λ => ψ y)) x ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ _x : Λ, ε ^ 2 := Finset.sum_le_sum fun x _ => this x
    _ = Λ.card * ε ^ 2 := by simp

/-- **Tail bound from localization.** If the eigenvector decays like `|ψ y| ≤ B s^(-d y)`, every
site outside `Λ` has `d y ≥ r`, and each cluster row couples to the outside with total weight at
most `g`, then the boundary coupling is at most `g B s^(-r)`. -/
lemma boundary_coupling_le {ψ : n → ℝ} (d : n → ℕ) (s B g : ℝ) (r : ℕ) (hs : 1 ≤ s)
    (hloc : ∀ y, s ^ d y * |ψ y| ≤ B) (hout : ∀ y ∉ Λ, r ≤ d y)
    (hg : ∀ x ∈ Λ, ∑ y ∈ Λᶜ, |H x y| ≤ g) (x : n) (hx : x ∈ Λ) :
    |∑ y ∈ Λᶜ, H x y * ψ y| ≤ g * (B / s ^ r) := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hy' : ∀ y ∈ Λᶜ, |ψ y| ≤ B / s ^ r := by
    intro y hy
    have hyr := hout y (Finset.mem_compl.mp hy)
    rw [le_div_iff₀ (pow_pos hs0 r)]
    calc |ψ y| * s ^ r ≤ |ψ y| * s ^ d y :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hyr) (abs_nonneg _)
      _ = s ^ d y * |ψ y| := mul_comm _ _
      _ ≤ B := hloc y
  have hB : 0 ≤ B / s ^ r :=
    div_nonneg (le_trans (mul_nonneg (pow_nonneg hs0.le _) (abs_nonneg _)) (hloc x))
      (pow_nonneg hs0.le _)
  calc |∑ y ∈ Λᶜ, H x y * ψ y| ≤ ∑ y ∈ Λᶜ, |H x y * ψ y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ Λᶜ, |H x y| * (B / s ^ r) := Finset.sum_le_sum fun y hy => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy' y hy) (abs_nonneg _)
    _ = (∑ y ∈ Λᶜ, |H x y|) * (B / s ^ r) := by rw [Finset.sum_mul]
    _ ≤ g * (B / s ^ r) := mul_le_mul_of_nonneg_right (hg x hx) hB
end Cluster

lemma abs_sub_le_of_sq {l E m R : ℝ} (hm : 0 < m) (h : (l - E) ^ 2 * m ≤ R) :
    |l - E| ≤ Real.sqrt (R / m) :=
  Real.abs_le_sqrt (by rw [le_div_iff₀ hm]; exact h)

/-- **ZZ cluster-error theorem.** Let `H₁` and `H₂` be the one- and two-excitation Hamiltonians
(any real symmetric matrices on finite Fock bases), with eigenvectors `ψ₁₀`, `ψ₀₁` of `H₁` and
`ψ₁₁` of `H₂` (energies `E₁₀`, `E₀₁`, `E₁₁`, with `E₀₀ = 0`), so `ZZ = E₁₁ - E₁₀ - E₀₁`. Take
clusters `Λ₁`, `Λ₂` on which the eigenvectors have weight `m₁₀`, `m₀₁`, `m₁₁ > 0`, and suppose their
coupling to the outside is at most `ε₁₀`, `ε₀₁`, `ε₁₁` row by row. Then the cluster Hamiltonians have
eigenvalues `λ₁₁`, `λ₁₀`, `λ₀₁` with
`|ZZ - (λ₁₁ - λ₁₀ - λ₀₁)| ≤ √(|Λ₂| ε₁₁² / m₁₁) + √(|Λ₁| ε₁₀² / m₁₀) + √(|Λ₁| ε₀₁² / m₀₁)`. -/
theorem zz_cluster_error {X₁ X₂ : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (H₁ : Matrix X₁ X₁ ℝ) (H₂ : Matrix X₂ X₂ ℝ) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (Λ₁ : Finset X₁) (Λ₂ : Finset X₂)
    {E₁₀ E₀₁ E₁₁ ε₁₀ ε₀₁ ε₁₁ : ℝ} {ψ₁₀ ψ₀₁ : X₁ → ℝ} {ψ₁₁ : X₂ → ℝ}
    (e₁₀ : H₁ *ᵥ ψ₁₀ = E₁₀ • ψ₁₀) (e₀₁ : H₁ *ᵥ ψ₀₁ = E₀₁ • ψ₀₁) (e₁₁ : H₂ *ᵥ ψ₁₁ = E₁₁ • ψ₁₁)
    (n₁₀ : 0 < (fun y : Λ₁ => ψ₁₀ y) ⬝ᵥ (fun y : Λ₁ => ψ₁₀ y))
    (n₀₁ : 0 < (fun y : Λ₁ => ψ₀₁ y) ⬝ᵥ (fun y : Λ₁ => ψ₀₁ y))
    (n₁₁ : 0 < (fun y : Λ₂ => ψ₁₁ y) ⬝ᵥ (fun y : Λ₂ => ψ₁₁ y))
    (b₁₀ : ∀ x ∈ Λ₁, |∑ y ∈ Λ₁ᶜ, H₁ x y * ψ₁₀ y| ≤ ε₁₀)
    (b₀₁ : ∀ x ∈ Λ₁, |∑ y ∈ Λ₁ᶜ, H₁ x y * ψ₀₁ y| ≤ ε₀₁)
    (b₁₁ : ∀ x ∈ Λ₂, |∑ y ∈ Λ₂ᶜ, H₂ x y * ψ₁₁ y| ≤ ε₁₁) :
    ∃ i j k,
      |(E₁₁ - E₁₀ - E₀₁) - ((h₂.submatrix (Subtype.val : Λ₂ → X₂)).eigenvalues k -
          (h₁.submatrix (Subtype.val : Λ₁ → X₁)).eigenvalues i -
          (h₁.submatrix (Subtype.val : Λ₁ → X₁)).eigenvalues j)| ≤
        Real.sqrt (Λ₂.card * ε₁₁ ^ 2 / ((fun y : Λ₂ => ψ₁₁ y) ⬝ᵥ (fun y : Λ₂ => ψ₁₁ y))) +
        Real.sqrt (Λ₁.card * ε₁₀ ^ 2 / ((fun y : Λ₁ => ψ₁₀ y) ⬝ᵥ (fun y : Λ₁ => ψ₁₀ y))) +
        Real.sqrt (Λ₁.card * ε₀₁ ^ 2 / ((fun y : Λ₁ => ψ₀₁ y) ⬝ᵥ (fun y : Λ₁ => ψ₀₁ y))) := by
  have z₁₀ : (fun y : Λ₁ => ψ₁₀ y) ≠ 0 := fun h0 => by rw [h0] at n₁₀; simp at n₁₀
  have z₀₁ : (fun y : Λ₁ => ψ₀₁ y) ≠ 0 := fun h0 => by rw [h0] at n₀₁; simp at n₀₁
  have z₁₁ : (fun y : Λ₂ => ψ₁₁ y) ≠ 0 := fun h0 => by rw [h0] at n₁₁; simp at n₁₁
  obtain ⟨i, hi⟩ := cluster_eigenvalue_near H₁ Λ₁ h₁ e₁₀ z₁₀ b₁₀
  obtain ⟨j, hj⟩ := cluster_eigenvalue_near H₁ Λ₁ h₁ e₀₁ z₀₁ b₀₁
  obtain ⟨k, hk⟩ := cluster_eigenvalue_near H₂ Λ₂ h₂ e₁₁ z₁₁ b₁₁
  refine ⟨i, j, k, ?_⟩
  have ai := abs_sub_le_of_sq n₁₀ hi
  have aj := abs_sub_le_of_sq n₀₁ hj
  have ak := abs_sub_le_of_sq n₁₁ hk
  set li := (h₁.submatrix (Subtype.val : Λ₁ → X₁)).eigenvalues i
  set lj := (h₁.submatrix (Subtype.val : Λ₁ → X₁)).eigenvalues j
  set lk := (h₂.submatrix (Subtype.val : Λ₂ → X₂)).eigenvalues k
  have : (E₁₁ - E₁₀ - E₀₁) - (lk - li - lj) = -(lk - E₁₁) + (li - E₁₀) + (lj - E₀₁) := by ring
  rw [this]
  calc |-(lk - E₁₁) + (li - E₁₀) + (lj - E₀₁)|
      ≤ |-(lk - E₁₁)| + |li - E₁₀| + |lj - E₀₁| := abs_add_three _ _ _
    _ = |lk - E₁₁| + |li - E₁₀| + |lj - E₀₁| := by rw [abs_neg]
    _ ≤ _ := by gcongr

end QuantumCircuits.Cluster
