import QuantumCircuits.ZZCluster

/-!
# Second-order (Kato–Temple) error bars for cluster ZZ

`ZZCluster` gives error bars that are first order in the boundary coupling. This file sharpens
them to second order.

* `temple_interval`: with `η` the Rayleigh quotient of `u` and `R = ‖(A - η) u‖²`, if
  `R ≤ (η - α)(β - η) ‖u‖²` then `A` has an eigenvalue in `[α, β]`.
* `temple_gap`: if `λ*` is the only eigenvalue within `G` of `η`, then `|λ* - η| ≤ R / (G ‖u‖²)`.
* `cluster_eigenvalue_second_order`: for a full eigenvector `ψ` restricted to the cluster,
  `|λ* - E| ≤ |u · b| / m + ‖b‖² / (G m)`, where `b` is the boundary coupling.
* `zz_cluster_error_second_order`: the resulting bound on the ZZ error.
-/
open Matrix
namespace QuantumCircuits.Cluster
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma dot_orth2 {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (x y : n → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
    mulVec_mulVec, hU, one_mulVec]

/-- Eigen-coordinates: with `c = Uᵀ u`, the three quadratic quantities of `u` become weighted sums
over the eigenvalues. -/
lemma eigen_coords {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : n → ℝ) (η : ℝ) :
    let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    let c := Uᵀ *ᵥ u
    u ⬝ᵥ u = ∑ i, c i ^ 2 ∧
    u ⬝ᵥ (A *ᵥ u) = ∑ i, c i ^ 2 * hA.eigenvalues i ∧
    ((A - η • (1 : Matrix n n ℝ)) *ᵥ u) ⬝ᵥ ((A - η • (1 : Matrix n n ℝ)) *ᵥ u) =
      ∑ i, c i ^ 2 * (hA.eigenvalues i - η) ^ 2 := by
  intro U c
  obtain ⟨hU, hAe⟩ := spectral_real' hA
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hu_eq : u = U *ᵥ c := by simp only [c]; rw [mulVec_mulVec, hU', one_mulVec]
  have hAu : A *ᵥ u = U *ᵥ (diagonal hA.eigenvalues *ᵥ c) := by
    simp only [c, U]
    conv_lhs => rw [hAe]
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hAE : (A - η • (1 : Matrix n n ℝ)) *ᵥ u =
      U *ᵥ (diagonal (fun j => hA.eigenvalues j - η) *ᵥ c) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hAu]
    conv_lhs => rw [hu_eq]
    rw [← mulVec_smul, ← mulVec_sub, ← diagonal_sub, sub_mulVec]
    congr 2
    funext j; simp [mulVec_diagonal]
  refine ⟨?_, ?_, ?_⟩
  · rw [hu_eq, dot_orth2 hU]; simp [dotProduct, sq]
  · rw [hAu]; conv_lhs => rw [hu_eq]
    rw [dot_orth2 hU]; simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  · rw [hAE, dot_orth2 hU]; simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- **Temple interval inequality.** Let `η` be the Rayleigh quotient of `u ≠ 0` for a real symmetric
`A`, and `R = ‖(A - η) u‖²`. If `R ≤ (η - α)(β - η) ‖u‖²`, then `A` has an eigenvalue in `[α, β]`. -/
theorem temple_interval {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : n → ℝ) (hu : u ≠ 0)
    (η α β : ℝ) (hαβ : α ≤ β) (hη : u ⬝ᵥ (A *ᵥ u) = η * (u ⬝ᵥ u))
    (hR : ((A - η • (1 : Matrix n n ℝ)) *ᵥ u) ⬝ᵥ ((A - η • (1 : Matrix n n ℝ)) *ᵥ u) ≤
      (η - α) * (β - η) * (u ⬝ᵥ u)) :
    ∃ i, α ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ β := by
  obtain ⟨h1, h2, h3⟩ := eigen_coords hA u η
  set c := ((hA.eigenvectorUnitary : Matrix n n ℝ))ᵀ *ᵥ u
  set lam := hA.eigenvalues
  by_contra hno
  push Not at hno
  have hpos : ∀ i, 0 < (lam i - α) * (lam i - β) := by
    intro i
    by_cases hi : α ≤ lam i
    · have := hno i hi
      have : 0 < lam i - α := by linarith
      nlinarith
    · push Not at hi; nlinarith
  have hc : ∃ i, c i ≠ 0 := by
    by_contra h; push Not at h
    have : u ⬝ᵥ u = 0 := by rw [h1]; simp [h]
    exact hu (dotProduct_self_eq_zero.mp this)
  obtain ⟨i0, hi0⟩ := hc
  have hsum : 0 < ∑ i, c i ^ 2 * ((lam i - α) * (lam i - β)) := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hpos i).le)
    exact ⟨i0, Finset.mem_univ _, mul_pos (by positivity) (hpos i0)⟩
  have hexp : ∑ i, c i ^ 2 * ((lam i - α) * (lam i - β)) =
      (∑ i, c i ^ 2 * (lam i - η) ^ 2) + (2 * η - α - β) * (∑ i, c i ^ 2 * lam i - η * ∑ i, c i ^ 2)
        - (η - α) * (β - η) * ∑ i, c i ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [hexp, ← h1, ← h2, ← h3, hη, sub_self, mul_zero, add_zero] at hsum
  linarith

/-- **Quadratic (Kato–Temple) bound.** If `λ*` is the only eigenvalue of `A` within `G` of the
Rayleigh quotient `η`, and the squared residual satisfies `R ≤ t G ‖u‖²` with `t ≤ G`, then
`|λ* - η| ≤ t`. Taking `t = R / (G ‖u‖²)` gives the second-order bound `|λ* - η| ≤ R / (G ‖u‖²)`. -/
theorem temple_gap {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : n → ℝ) (hu : u ≠ 0)
    (η lstar G t : ℝ) (ht : 0 ≤ t) (htG : t ≤ G) (hη : u ⬝ᵥ (A *ᵥ u) = η * (u ⬝ᵥ u))
    (hR : ((A - η • (1 : Matrix n n ℝ)) *ᵥ u) ⬝ᵥ ((A - η • (1 : Matrix n n ℝ)) *ᵥ u) ≤
      t * G * (u ⬝ᵥ u))
    (huniq : ∀ i, |hA.eigenvalues i - η| ≤ G → hA.eigenvalues i = lstar) :
    |lstar - η| ≤ t := by
  have hm : 0 ≤ u ⬝ᵥ u := by
    have := dotProduct_self_star_nonneg u; simpa using this
  obtain ⟨i, hi1, hi2⟩ := temple_interval hA u hu η (η - t) (η + G) (by linarith) hη
    (by have : (η - (η - t)) * (η + G - η) = t * G := by ring
        rw [this]; exact hR)
  obtain ⟨j, hj1, hj2⟩ := temple_interval hA u hu η (η - G) (η + t) (by linarith) hη
    (by have : (η - (η - G)) * (η + t - η) = t * G := by ring
        rw [this]; exact hR)
  have ei := huniq i (abs_le.mpr ⟨by linarith, by linarith⟩)
  have ej := huniq j (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [ei] at hi1; rw [ej] at hj2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section ClusterSecondOrder
variable (H : Matrix n n ℝ) (Λ : Finset n)

/-- **Second-order cluster eigenvalue bound.** Let `ψ` be an eigenvector of `H` with eigenvalue
`E`, `u = ψ|_Λ` with `m = ‖u‖² > 0`, and `b x = ∑_{y ∉ Λ} H x y ψ y` the boundary coupling. If
`λ*` is the only eigenvalue of the cluster Hamiltonian within `G` of the Rayleigh quotient `η` of
`u`, and `‖b‖² ≤ G² m`, then `|λ* - E| ≤ |u · b| / m + ‖b‖² / (G m)`. Both terms are second order in
the tail of `ψ`: `u · b` pairs the small boundary amplitudes of `ψ` with the small coupling `b`. -/
theorem cluster_eigenvalue_second_order (hH : H.IsHermitian) {E G lstar : ℝ} {ψ : n → ℝ}
    (hψ : H *ᵥ ψ = E • ψ) (hG : 0 < G)
    (hm : 0 < (fun y : Λ => ψ y) ⬝ᵥ (fun y : Λ => ψ y))
    (hb : (fun x : Λ => ∑ y ∈ Λᶜ, H x y * ψ y) ⬝ᵥ (fun x : Λ => ∑ y ∈ Λᶜ, H x y * ψ y) ≤
      G ^ 2 * ((fun y : Λ => ψ y) ⬝ᵥ (fun y : Λ => ψ y)))
    (huniq : ∀ i, |(hH.submatrix (Subtype.val : Λ → n)).eigenvalues i -
        ((fun y : Λ => ψ y) ⬝ᵥ (clusterMat H Λ *ᵥ fun y : Λ => ψ y)) /
          ((fun y : Λ => ψ y) ⬝ᵥ (fun y : Λ => ψ y))| ≤ G →
        (hH.submatrix (Subtype.val : Λ → n)).eigenvalues i = lstar) :
    |lstar - E| ≤
      |(fun y : Λ => ψ y) ⬝ᵥ (fun x : Λ => ∑ y ∈ Λᶜ, H x y * ψ y)| /
          ((fun y : Λ => ψ y) ⬝ᵥ (fun y : Λ => ψ y)) +
        (fun x : Λ => ∑ y ∈ Λᶜ, H x y * ψ y) ⬝ᵥ (fun x : Λ => ∑ y ∈ Λᶜ, H x y * ψ y) /
          (G * ((fun y : Λ => ψ y) ⬝ᵥ (fun y : Λ => ψ y))) := by
  set u : Λ → ℝ := fun y => ψ y with hu_def
  set b : Λ → ℝ := fun x => ∑ y ∈ Λᶜ, H x y * ψ y with hb_def
  set m := u ⬝ᵥ u
  set C := clusterMat H Λ
  have hCu : C *ᵥ u = E • u - b := by
    have h := fun x => cluster_residual H Λ hψ x
    funext x
    have hx := h x
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hx
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    simp only [b]; linarith
  set η := (u ⬝ᵥ (C *ᵥ u)) / m
  have huCu : u ⬝ᵥ (C *ᵥ u) = E * m - u ⬝ᵥ b := by
    rw [hCu, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hη : u ⬝ᵥ (C *ᵥ u) = η * m := by simp only [η]; field_simp
  have hEη : E - η = (u ⬝ᵥ b) / m := by
    simp only [η]; rw [huCu]; field_simp; ring
  have hw : (C - η • (1 : Matrix Λ Λ ℝ)) *ᵥ u = (E - η) • u - b := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hCu, sub_smul]; abel
  have hR : ((C - η • (1 : Matrix Λ Λ ℝ)) *ᵥ u) ⬝ᵥ ((C - η • (1 : Matrix Λ Λ ℝ)) *ᵥ u) ≤ b ⬝ᵥ b := by
    rw [hw]
    have e : ((E - η) • u - b) ⬝ᵥ ((E - η) • u - b) =
        (E - η) ^ 2 * m - 2 * (E - η) * (u ⬝ᵥ b) + b ⬝ᵥ b := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm b u]
      ring
    rw [e, hEη]
    have : (u ⬝ᵥ b / m) ^ 2 * m - 2 * (u ⬝ᵥ b / m) * (u ⬝ᵥ b) = -((u ⬝ᵥ b) ^ 2 / m) := by
      field_simp; ring
    rw [this]
    have : 0 ≤ (u ⬝ᵥ b) ^ 2 / m := div_nonneg (sq_nonneg _) hm.le
    linarith
  have hu0 : u ≠ 0 := fun h0 => by
    have : m = 0 := by simp only [m, h0, dotProduct_zero]
    linarith
  set t := (b ⬝ᵥ b) / (G * m)
  have hbb : 0 ≤ b ⬝ᵥ b := by have := dotProduct_self_star_nonneg b; simpa using this
  have ht : 0 ≤ t := div_nonneg hbb (mul_nonneg hG.le hm.le)
  have htG : t ≤ G := by
    simp only [t]; rw [div_le_iff₀ (mul_pos hG hm)]; nlinarith
  have hRt : ((C - η • (1 : Matrix Λ Λ ℝ)) *ᵥ u) ⬝ᵥ ((C - η • (1 : Matrix Λ Λ ℝ)) *ᵥ u) ≤
      t * G * m := by
    have : t * G * m = b ⬝ᵥ b := by simp only [t]; field_simp
    rw [this]; exact hR
  have key := temple_gap (hH.submatrix (Subtype.val : Λ → n)) u hu0 η lstar G t ht htG hη hRt huniq
  have : |lstar - E| ≤ |lstar - η| + |η - E| := by
    have := abs_sub_le lstar η E; linarith
  rw [show η - E = -((u ⬝ᵥ b) / m) by linarith, abs_neg, abs_div, abs_of_pos hm] at this
  linarith

end ClusterSecondOrder

/-- The second-order error bar of a cluster eigenvalue: `|u · b| / m + ‖b‖² / (G m)`. -/
noncomputable def secondOrderBar {X : Type*} [Fintype X] [DecidableEq X] (H : Matrix X X ℝ)
    (Λ : Finset X) (ψ : X → ℝ) (G : ℝ) : ℝ :=
  |(fun y : Λ => ψ y) ⬝ᵥ (fun x : Λ => ∑ y ∈ Λᶜ, H x y * ψ y)| /
      ((fun y : Λ => ψ y) ⬝ᵥ (fun y : Λ => ψ y)) +
    (fun x : Λ => ∑ y ∈ Λᶜ, H x y * ψ y) ⬝ᵥ (fun x : Λ => ∑ y ∈ Λᶜ, H x y * ψ y) /
      (G * ((fun y : Λ => ψ y) ⬝ᵥ (fun y : Λ => ψ y)))

/-- The Rayleigh quotient of `ψ|_Λ` for the cluster Hamiltonian. -/
noncomputable def clusterRayleigh {X : Type*} [Fintype X] [DecidableEq X] (H : Matrix X X ℝ)
    (Λ : Finset X) (ψ : X → ℝ) : ℝ :=
  ((fun y : Λ => ψ y) ⬝ᵥ (clusterMat H Λ *ᵥ fun y : Λ => ψ y)) /
    ((fun y : Λ => ψ y) ⬝ᵥ (fun y : Λ => ψ y))

/-- **ZZ cluster-error theorem, second order (Kato–Temple).** Same setting as
`zz_cluster_error`. Suppose that, for each of the three energies, the cluster Hamiltonian has a
single eigenvalue `λ` within gap `G` of the Rayleigh quotient, and that the boundary coupling is
smaller than the gap (`‖b‖² ≤ G² m`). Then
`|ZZ - (λ₁₁ - λ₁₀ - λ₀₁)|` is at most the sum of the three second-order error bars. -/
theorem zz_cluster_error_second_order {X₁ X₂ : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] (H₁ : Matrix X₁ X₁ ℝ) (H₂ : Matrix X₂ X₂ ℝ) (h₁ : H₁.IsHermitian)
    (h₂ : H₂.IsHermitian) (Λ₁ : Finset X₁) (Λ₂ : Finset X₂)
    {E₁₀ E₀₁ E₁₁ G₁₀ G₀₁ G₁₁ l₁₀ l₀₁ l₁₁ : ℝ} {ψ₁₀ ψ₀₁ : X₁ → ℝ} {ψ₁₁ : X₂ → ℝ}
    (e₁₀ : H₁ *ᵥ ψ₁₀ = E₁₀ • ψ₁₀) (e₀₁ : H₁ *ᵥ ψ₀₁ = E₀₁ • ψ₀₁) (e₁₁ : H₂ *ᵥ ψ₁₁ = E₁₁ • ψ₁₁)
    (g₁₀ : 0 < G₁₀) (g₀₁ : 0 < G₀₁) (g₁₁ : 0 < G₁₁)
    (n₁₀ : 0 < (fun y : Λ₁ => ψ₁₀ y) ⬝ᵥ (fun y : Λ₁ => ψ₁₀ y))
    (n₀₁ : 0 < (fun y : Λ₁ => ψ₀₁ y) ⬝ᵥ (fun y : Λ₁ => ψ₀₁ y))
    (n₁₁ : 0 < (fun y : Λ₂ => ψ₁₁ y) ⬝ᵥ (fun y : Λ₂ => ψ₁₁ y))
    (b₁₀ : (fun x : Λ₁ => ∑ y ∈ Λ₁ᶜ, H₁ x y * ψ₁₀ y) ⬝ᵥ (fun x : Λ₁ => ∑ y ∈ Λ₁ᶜ, H₁ x y * ψ₁₀ y) ≤
      G₁₀ ^ 2 * ((fun y : Λ₁ => ψ₁₀ y) ⬝ᵥ (fun y : Λ₁ => ψ₁₀ y)))
    (b₀₁ : (fun x : Λ₁ => ∑ y ∈ Λ₁ᶜ, H₁ x y * ψ₀₁ y) ⬝ᵥ (fun x : Λ₁ => ∑ y ∈ Λ₁ᶜ, H₁ x y * ψ₀₁ y) ≤
      G₀₁ ^ 2 * ((fun y : Λ₁ => ψ₀₁ y) ⬝ᵥ (fun y : Λ₁ => ψ₀₁ y)))
    (b₁₁ : (fun x : Λ₂ => ∑ y ∈ Λ₂ᶜ, H₂ x y * ψ₁₁ y) ⬝ᵥ (fun x : Λ₂ => ∑ y ∈ Λ₂ᶜ, H₂ x y * ψ₁₁ y) ≤
      G₁₁ ^ 2 * ((fun y : Λ₂ => ψ₁₁ y) ⬝ᵥ (fun y : Λ₂ => ψ₁₁ y)))
    (u₁₀ : ∀ i, |(h₁.submatrix (Subtype.val : Λ₁ → X₁)).eigenvalues i - clusterRayleigh H₁ Λ₁ ψ₁₀|
      ≤ G₁₀ → (h₁.submatrix (Subtype.val : Λ₁ → X₁)).eigenvalues i = l₁₀)
    (u₀₁ : ∀ i, |(h₁.submatrix (Subtype.val : Λ₁ → X₁)).eigenvalues i - clusterRayleigh H₁ Λ₁ ψ₀₁|
      ≤ G₀₁ → (h₁.submatrix (Subtype.val : Λ₁ → X₁)).eigenvalues i = l₀₁)
    (u₁₁ : ∀ i, |(h₂.submatrix (Subtype.val : Λ₂ → X₂)).eigenvalues i - clusterRayleigh H₂ Λ₂ ψ₁₁|
      ≤ G₁₁ → (h₂.submatrix (Subtype.val : Λ₂ → X₂)).eigenvalues i = l₁₁) :
    |(E₁₁ - E₁₀ - E₀₁) - (l₁₁ - l₁₀ - l₀₁)| ≤
      secondOrderBar H₂ Λ₂ ψ₁₁ G₁₁ + secondOrderBar H₁ Λ₁ ψ₁₀ G₁₀ +
        secondOrderBar H₁ Λ₁ ψ₀₁ G₀₁ := by
  have a₁₀ := cluster_eigenvalue_second_order H₁ Λ₁ h₁ e₁₀ g₁₀ n₁₀ b₁₀ u₁₀
  have a₀₁ := cluster_eigenvalue_second_order H₁ Λ₁ h₁ e₀₁ g₀₁ n₀₁ b₀₁ u₀₁
  have a₁₁ := cluster_eigenvalue_second_order H₂ Λ₂ h₂ e₁₁ g₁₁ n₁₁ b₁₁ u₁₁
  simp only [secondOrderBar]
  have : (E₁₁ - E₁₀ - E₀₁) - (l₁₁ - l₁₀ - l₀₁) = -(l₁₁ - E₁₁) + (l₁₀ - E₁₀) + (l₀₁ - E₀₁) := by
    ring
  rw [this]
  calc |-(l₁₁ - E₁₁) + (l₁₀ - E₁₀) + (l₀₁ - E₀₁)|
      ≤ |-(l₁₁ - E₁₁)| + |l₁₀ - E₁₀| + |l₀₁ - E₀₁| := abs_add_three _ _ _
    _ = |l₁₁ - E₁₁| + |l₁₀ - E₁₀| + |l₀₁ - E₀₁| := by rw [abs_neg]
    _ ≤ _ := by gcongr

end QuantumCircuits.Cluster
