import Mathlib

/-!
# Lossless linear LC networks: a verified foundation for circuit quantization

A lossless linear electrical network on a finite node set `n` is described, in node-flux
coordinates `φ : n → ℝ`, by

* a capacitance matrix `C` (symmetric positive definite), and
* an inverse-inductance matrix `K` (symmetric positive semidefinite),

with Lagrangian `½ φ̇ᵀ C φ̇ - ½ φᵀ K φ` and Hamiltonian (energy) `½ φ̇ᵀ C φ̇ + ½ φᵀ K φ`.
The equations of motion are `C φ̈ = - K φ`, so a normal mode with angular frequency `ω`
is a nonzero vector `v` with `K v = ω² C v`.

Canonical quantization ("black-box quantization") turns each normal mode into an independent
quantum harmonic oscillator of frequency `ω`. This file proves the classical facts that make that
step sound:

* **Theorem A** (`IsMode.sq_freq_nonneg`, `IsMode.sq_freq_pos`): every mode frequency is real,
  `ω² ≥ 0`, and `ω² > 0` when `K` is positive definite.
* **Theorem B** (`IsMode.C_orthogonal`, `IsMode.K_orthogonal`, `energy_sum_of_modes`): modes
  with different frequencies are orthogonal for both `C` and `K`, so the energy of a superposition
  of modes is the sum of the energies of the modes: the modes decouple.
* **Theorem D** (`exists_normal_modes`, `energy_normal_form`): every network has a complete
  set of normal modes, and in mode coordinates the Hamiltonian is `∑ⱼ ½ (pⱼ² + ωⱼ² qⱼ²)`.
* **Theorem C** (`kron_posSemidef`, `kron_energy_le`, `kron_energy_eq`): eliminating internal
  nodes (Kron reduction, a Schur complement) keeps the network passive, and the reduced energy
  is exactly the minimum of the energy over the internal node fluxes.
-/

open Matrix

namespace QuantumCircuits

/-- A real symmetric matrix gives a symmetric bilinear form. -/
lemma dot_mulVec_comm {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hA : Aᵀ = A)
    (v w : n → ℝ) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

/-- Over `ℝ`, a Hermitian matrix is symmetric. -/
lemma transpose_eq_of_isHermitian {n : Type*} {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Aᵀ = A := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq

/-- A lossless linear LC network on the node set `n`, in node-flux coordinates. -/
structure LCNetwork (n : Type*) [Fintype n] where
  /-- Capacitance matrix. -/
  C : Matrix n n ℝ
  /-- Inverse-inductance matrix. -/
  K : Matrix n n ℝ
  hC : C.PosDef
  hK : K.PosSemidef

namespace LCNetwork

variable {n : Type*} [Fintype n] (N : LCNetwork n)

/-- `v` is a normal mode of `N` with squared angular frequency `ω2`: `K v = ω² C v`. -/
def IsMode (ω2 : ℝ) (v : n → ℝ) : Prop :=
  v ≠ 0 ∧ N.K *ᵥ v = ω2 • (N.C *ᵥ v)

/-- The electric (capacitive) energy `½ vᵀ C v` of a flux-velocity vector. -/
noncomputable def electricEnergy (v : n → ℝ) : ℝ := (1 / 2 : ℝ) * (v ⬝ᵥ (N.C *ᵥ v))

/-- The magnetic (inductive) energy `½ φᵀ K φ` of a flux vector. -/
noncomputable def magneticEnergy (φ : n → ℝ) : ℝ := (1 / 2 : ℝ) * (φ ⬝ᵥ (N.K *ᵥ φ))

/-- The total energy (Hamiltonian) at flux `φ` and flux velocity `φ'`. -/
noncomputable def energy (φ φ' : n → ℝ) : ℝ := N.electricEnergy φ' + N.magneticEnergy φ

lemma C_symm : N.Cᵀ = N.C := transpose_eq_of_isHermitian N.hC.isHermitian

lemma K_symm : N.Kᵀ = N.K := transpose_eq_of_isHermitian N.hK.isHermitian

lemma C_pos {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (N.C *ᵥ v) := by
  simpa using N.hC.dotProduct_mulVec_pos hv

lemma K_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ (N.K *ᵥ v) := by
  simpa using N.hK.dotProduct_mulVec_nonneg v

variable {N}

/-- The Rayleigh identity for a mode: `vᵀ K v = ω² · vᵀ C v`. -/
lemma IsMode.rayleigh {ω2 : ℝ} {v : n → ℝ} (h : N.IsMode ω2 v) :
    v ⬝ᵥ (N.K *ᵥ v) = ω2 * (v ⬝ᵥ (N.C *ᵥ v)) := by
  rw [h.2, dotProduct_smul, smul_eq_mul]

/-- **Theorem A.** Every normal mode of a passive LC network has `ω² ≥ 0`: the network has no
unstable (exponentially growing) modes, so every mode is a genuine oscillator or a free mode. -/
theorem IsMode.sq_freq_nonneg {ω2 : ℝ} {v : n → ℝ} (h : N.IsMode ω2 v) : 0 ≤ ω2 := by
  have hC := N.C_pos h.1
  have hK := N.K_nonneg v
  rw [h.rayleigh] at hK
  by_contra hneg
  have hneg' := lt_of_not_ge hneg
  nlinarith

/-- **Theorem A (strict form).** If the inverse-inductance matrix is positive definite (every node
is inductively grounded), every mode has `ω² > 0`: every mode is a true oscillator. -/
theorem IsMode.sq_freq_pos (hK : N.K.PosDef) {ω2 : ℝ} {v : n → ℝ} (h : N.IsMode ω2 v) :
    0 < ω2 := by
  have hC := N.C_pos h.1
  have hKv : 0 < v ⬝ᵥ (N.K *ᵥ v) := by simpa using hK.dotProduct_mulVec_pos h.1
  rw [h.rayleigh] at hKv
  by_contra hneg
  have hneg' : ω2 ≤ 0 := not_lt.mp hneg
  nlinarith

/-- The angular frequency `ω = √(ω²)` of a mode, which satisfies `ω ^ 2 = ω²`. -/
theorem IsMode.freq_sq {ω2 : ℝ} {v : n → ℝ} (h : N.IsMode ω2 v) :
    Real.sqrt ω2 ^ 2 = ω2 :=
  Real.sq_sqrt h.sq_freq_nonneg

/-- **Theorem B.** Modes with different frequencies are `C`-orthogonal. -/
theorem IsMode.C_orthogonal {ω2 μ2 : ℝ} {v w : n → ℝ} (hv : N.IsMode ω2 v) (hw : N.IsMode μ2 w)
    (hne : ω2 ≠ μ2) : v ⬝ᵥ (N.C *ᵥ w) = 0 := by
  have h1 : v ⬝ᵥ (N.K *ᵥ w) = μ2 * (v ⬝ᵥ (N.C *ᵥ w)) := by
    rw [hw.2, dotProduct_smul, smul_eq_mul]
  have h2 : w ⬝ᵥ (N.K *ᵥ v) = ω2 * (w ⬝ᵥ (N.C *ᵥ v)) := by
    rw [hv.2, dotProduct_smul, smul_eq_mul]
  rw [dot_mulVec_comm _ N.K_symm v w, dot_mulVec_comm _ N.C_symm v w] at h1
  have : (ω2 - μ2) * (w ⬝ᵥ (N.C *ᵥ v)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · rw [dot_mulVec_comm _ N.C_symm v w]; exact h

/-- **Theorem B.** Modes with different frequencies are `K`-orthogonal. -/
theorem IsMode.K_orthogonal {ω2 μ2 : ℝ} {v w : n → ℝ} (hv : N.IsMode ω2 v) (hw : N.IsMode μ2 w)
    (hne : ω2 ≠ μ2) : v ⬝ᵥ (N.K *ᵥ w) = 0 := by
  rw [hw.2, dotProduct_smul, hv.C_orthogonal hw hne, smul_zero]

/-- Expanding a quadratic form on a linear combination into a double sum. -/
lemma quad_sum {ι : Type*} (s : Finset ι) (A : Matrix n n ℝ) (a : ι → ℝ) (v : ι → n → ℝ) :
    (∑ i ∈ s, a i • v i) ⬝ᵥ (A *ᵥ ∑ j ∈ s, a j • v j) =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * (v i ⬝ᵥ (A *ᵥ v j)) := by
  rw [mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- A quadratic form of a combination of pairwise-orthogonal vectors is the sum of the
quadratic forms (Pythagoras for the form `A`). -/
lemma quad_sum_of_orthogonal {ι : Type*} (s : Finset ι) (A : Matrix n n ℝ) (a : ι → ℝ)
    (v : ι → n → ℝ) (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ⬝ᵥ (A *ᵥ v j) = 0) :
    (∑ i ∈ s, a i • v i) ⬝ᵥ (A *ᵥ ∑ j ∈ s, a j • v j) =
      ∑ i ∈ s, a i ^ 2 * (v i ⬝ᵥ (A *ᵥ v i)) := by
  classical
  rw [quad_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j hj hji
    rw [horth i hi j hj (Ne.symm hji), mul_zero]
  · intro h; exact absurd hi h

/-- **Theorem B (decoupling).** Take a family of normal modes `v i` with pairwise different
squared frequencies `ω2 i`. For any flux `φ = ∑ aᵢ vᵢ` and flux velocity `φ' = ∑ bᵢ vᵢ` in their
span, the energy is the sum of the energies of the individual modes: the modes are independent
oscillators. This is the classical content of black-box quantization. -/
theorem energy_sum_of_modes {ι : Type*} (s : Finset ι) (ω2 : ι → ℝ) (v : ι → n → ℝ)
    (hmode : ∀ i ∈ s, N.IsMode (ω2 i) (v i))
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ω2 i ≠ ω2 j) (a b : ι → ℝ) :
    N.energy (∑ i ∈ s, a i • v i) (∑ i ∈ s, b i • v i) =
      ∑ i ∈ s, (b i ^ 2 * N.electricEnergy (v i) + a i ^ 2 * N.magneticEnergy (v i)) := by
  have hC : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ⬝ᵥ (N.C *ᵥ v j) = 0 := fun i hi j hj hij =>
    (hmode i hi).C_orthogonal (hmode j hj) (hdist i hi j hj hij)
  have hK : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ⬝ᵥ (N.K *ᵥ v j) = 0 := fun i hi j hj hij =>
    (hmode i hi).K_orthogonal (hmode j hj) (hdist i hi j hj hij)
  simp only [energy, electricEnergy, magneticEnergy]
  rw [quad_sum_of_orthogonal s N.C b v hC, quad_sum_of_orthogonal s N.K a v hK,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end LCNetwork

/-! ## Theorem C: Kron reduction (eliminating internal nodes)

Split the nodes into external nodes `m` and internal nodes `p`. Internal nodes that carry no
capacitance are not dynamical: in the static (or slow) limit their fluxes relax to minimize the
inductive energy. The inverse-inductance matrix in block form is
`K = [[A, B], [Bᵀ, D]]`, and eliminating the internal nodes replaces it by the Schur complement
`A - B D⁻¹ Bᵀ` (Kron reduction). -/

section Kron

variable {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]

/-- The Kron-reduced inverse-inductance matrix on the external nodes. -/
noncomputable def kron (A : Matrix m m ℝ) (B : Matrix m p ℝ) (D : Matrix p p ℝ) :
    Matrix m m ℝ :=
  A - B * D⁻¹ * Bᵀ

/-- **Theorem C.** Kron reduction preserves passivity: if the full network is passive and the
internal block is positive definite, the reduced network is passive (and symmetric). -/
theorem kron_posSemidef {A : Matrix m m ℝ} {B : Matrix m p ℝ} {D : Matrix p p ℝ}
    (hD : D.PosDef) (hK : (fromBlocks A B Bᵀ D).PosSemidef) : (kron A B D).PosSemidef := by
  have := hD.isUnit.invertible
  have hK' : (fromBlocks A B Bᴴ D).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK
  simpa [kron, conjTranspose_eq_transpose_of_trivial] using
    (PosDef.fromBlocks₂₂ A B hD).mp hK'

/-- The energy identity behind Kron reduction: the full inductive energy splits into the reduced
energy of the external fluxes plus a nonnegative internal term. -/
theorem kron_energy_split {A : Matrix m m ℝ} {B : Matrix m p ℝ} {D : Matrix p p ℝ}
    (hD : D.PosDef) (x : m → ℝ) (y : p → ℝ) :
    (x ⊕ᵥ y) ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ (x ⊕ᵥ y)) =
      ((D⁻¹ * Bᵀ) *ᵥ x + y) ⬝ᵥ (D *ᵥ ((D⁻¹ * Bᵀ) *ᵥ x + y)) +
        x ⬝ᵥ (kron A B D *ᵥ x) := by
  have := hD.isUnit.invertible
  have := schur_complement_eq₂₂ A B x y hD.isHermitian
  simp only [star_trivial, conjTranspose_eq_transpose_of_trivial] at this
  simpa [kron, dotProduct_mulVec] using this

/-- **Theorem C (variational form).** For any internal fluxes `y`, the full energy is at least
the Kron-reduced energy of the external fluxes. -/
theorem kron_energy_le {A : Matrix m m ℝ} {B : Matrix m p ℝ} {D : Matrix p p ℝ}
    (hD : D.PosDef) (x : m → ℝ) (y : p → ℝ) :
    x ⬝ᵥ (kron A B D *ᵥ x) ≤ (x ⊕ᵥ y) ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ (x ⊕ᵥ y)) := by
  rw [kron_energy_split hD x y]
  have h := hD.posSemidef.dotProduct_mulVec_nonneg ((D⁻¹ * Bᵀ) *ᵥ x + y)
  simp only [star_trivial] at h
  linarith

/-- **Theorem C (variational form).** The minimum is attained at the relaxed internal fluxes
`y = -(D⁻¹ Bᵀ) x`: the Kron-reduced energy is exactly the minimal energy. -/
theorem kron_energy_eq {A : Matrix m m ℝ} {B : Matrix m p ℝ} {D : Matrix p p ℝ}
    (hD : D.PosDef) (x : m → ℝ) :
    (x ⊕ᵥ (-((D⁻¹ * Bᵀ) *ᵥ x))) ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ (x ⊕ᵥ (-((D⁻¹ * Bᵀ) *ᵥ x)))) =
      x ⬝ᵥ (kron A B D *ᵥ x) := by
  rw [kron_energy_split hD]
  simp

end Kron


/-! ## Existence of a complete set of normal modes

Every passive LC network on `n` nodes has exactly `|n|` normal modes, forming a basis that is
orthonormal for the capacitance form. In those mode coordinates the Hamiltonian is a sum of
independent harmonic oscillators `½ (pⱼ² + ωⱼ² qⱼ²)`. This is the statement that justifies
quantizing a linear circuit mode by mode. -/

section ModeBasis

variable {n : Type*} [Fintype n]

lemma spectral_real [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ((hA.eigenvectorUnitary : Matrix n n ℝ))ᵀ * (hA.eigenvectorUnitary : Matrix n n ℝ) = 1 ∧
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * diagonal hA.eigenvalues *
      ((hA.eigenvectorUnitary : Matrix n n ℝ))ᵀ := by
  constructor
  · have := Unitary.star_mul_self_of_mem (hA.eigenvectorUnitary).2
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

/-- A positive definite real matrix can be whitened: `Tᵀ C T = 1`. -/
lemma exists_whitening [DecidableEq n] {C : Matrix n n ℝ} (hC : C.PosDef) : ∃ T : Matrix n n ℝ, Tᵀ * C * T = 1 := by
  obtain ⟨hU, hCe⟩ := spectral_real hC.isHermitian
  set U : Matrix n n ℝ := (hC.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  set c := hC.isHermitian.eigenvalues
  have hc : ∀ j, 0 < c j := hC.eigenvalues_pos
  refine ⟨U * diagonal (fun j => 1 / Real.sqrt (c j)), ?_⟩
  rw [transpose_mul, diagonal_transpose, hCe]
  have : (diagonal fun j => 1 / Real.sqrt (c j)) * Uᵀ * (U * diagonal c * Uᵀ) *
      (U * diagonal fun j => 1 / Real.sqrt (c j)) =
      (diagonal fun j => 1 / Real.sqrt (c j)) * (Uᵀ * U) * diagonal c * (Uᵀ * U) *
      (diagonal fun j => 1 / Real.sqrt (c j)) := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext j
  have h1 := hc j
  have h2 : Real.sqrt (c j) ^ 2 = c j := Real.sq_sqrt h1.le
  have h3 : 0 < Real.sqrt (c j) := Real.sqrt_pos.mpr h1
  field_simp
  nlinarith [h2]

/-- Simultaneous diagonalization of a positive definite `C` and a symmetric `K`. -/
theorem exists_simultaneous_diag [DecidableEq n] {C K : Matrix n n ℝ} (hC : C.PosDef) (hK : K.IsHermitian) :
    ∃ (V : Matrix n n ℝ) (ω2 : n → ℝ), Vᵀ * C * V = 1 ∧ Vᵀ * K * V = diagonal ω2 := by
  obtain ⟨T, hT⟩ := exists_whitening hC
  have hM : (Tᵀ * K * T).IsHermitian := by
    unfold IsHermitian
    simp [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
      (by simpa [conjTranspose_eq_transpose_of_trivial] using hK.eq : Kᵀ = K)]
  obtain ⟨hW, hMe⟩ := spectral_real hM
  set W : Matrix n n ℝ := (hM.eigenvectorUnitary : Matrix n n ℝ)
  refine ⟨T * W, hM.eigenvalues, ?_, ?_⟩
  · calc (T * W)ᵀ * C * (T * W) = Wᵀ * (Tᵀ * C * T) * W := by
          simp [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hT, Matrix.mul_one, hW]
  · calc (T * W)ᵀ * K * (T * W) = Wᵀ * (Tᵀ * K * T) * W := by
          simp [transpose_mul, Matrix.mul_assoc]
      _ = (Wᵀ * W) * diagonal hM.eigenvalues * (Wᵀ * W) := by
          conv_lhs => rw [hMe]
          simp [Matrix.mul_assoc]
      _ = diagonal hM.eigenvalues := by rw [hW, Matrix.one_mul, Matrix.mul_one]


lemma col_mulVec (A V : Matrix n n ℝ) (j : n) :
    A *ᵥ (fun i => V i j) = fun i => (A * V) i j := by
  funext i; simp [mulVec, dotProduct, mul_apply]

lemma dot_change (V A : Matrix n n ℝ) (a : n → ℝ) :
    (V *ᵥ a) ⬝ᵥ (A *ᵥ (V *ᵥ a)) = a ⬝ᵥ ((Vᵀ * A * V) *ᵥ a) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

lemma dot_diag [DecidableEq n] (ω2 a : n → ℝ) : a ⬝ᵥ (diagonal ω2 *ᵥ a) = ∑ j, ω2 j * a j ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem modes_of_diag [DecidableEq n] {C K V : Matrix n n ℝ} {ω2 : n → ℝ}
    (hC : Vᵀ * C * V = 1) (hK : Vᵀ * K * V = diagonal ω2) (j : n) :
    (fun i => V i j) ≠ 0 ∧ K *ᵥ (fun i => V i j) = ω2 j • (C *ᵥ fun i => V i j) := by
  have h1 : V * (Vᵀ * C) = 1 := mul_eq_one_comm.mp hC
  have h2 : C * (V * Vᵀ) = 1 := mul_eq_one_comm.mp (by rw [Matrix.mul_assoc]; exact h1)
  have hKV : K * V = C * V * diagonal ω2 := by
    calc K * V = (C * (V * Vᵀ)) * (K * V) := by rw [h2, Matrix.one_mul]
      _ = C * V * (Vᵀ * K * V) := by simp [Matrix.mul_assoc]
      _ = C * V * diagonal ω2 := by rw [hK]
  refine ⟨?_, ?_⟩
  · intro h0
    have hz : ∀ i, V i j = 0 := fun i => congrFun h0 i
    have := congrFun (congrFun hC j) j
    simp [mul_apply, hz] at this
  · rw [col_mulVec, col_mulVec, hKV]
    funext i
    simp [mul_diagonal, mul_comm]

theorem energy_diag [DecidableEq n] {C K V : Matrix n n ℝ} {ω2 : n → ℝ}
    (hC : Vᵀ * C * V = 1) (hK : Vᵀ * K * V = diagonal ω2) (φ φ' : n → ℝ) :
    (1 / 2 : ℝ) * (φ' ⬝ᵥ (C *ᵥ φ')) + (1 / 2 : ℝ) * (φ ⬝ᵥ (K *ᵥ φ)) =
      ∑ j, (1 / 2 : ℝ) * ((Vᵀ *ᵥ (C *ᵥ φ')) j ^ 2 + ω2 j * (Vᵀ *ᵥ (C *ᵥ φ)) j ^ 2) := by
  have h1 : V * (Vᵀ * C) = 1 := mul_eq_one_comm.mp hC
  have hrec : ∀ ψ : n → ℝ, V *ᵥ (Vᵀ *ᵥ (C *ᵥ ψ)) = ψ := fun ψ => by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, h1, one_mulVec]
  have e1 : ∀ ψ, ψ ⬝ᵥ (C *ᵥ ψ) = ∑ j, (Vᵀ *ᵥ (C *ᵥ ψ)) j ^ 2 := by
    intro ψ
    have := dot_change V C (Vᵀ *ᵥ (C *ᵥ ψ))
    rw [hrec ψ, hC, one_mulVec] at this
    rw [this]; simp [dotProduct, sq]
  have e2 : ∀ ψ, ψ ⬝ᵥ (K *ᵥ ψ) = ∑ j, ω2 j * (Vᵀ *ᵥ (C *ᵥ ψ)) j ^ 2 := by
    intro ψ
    have := dot_change V K (Vᵀ *ᵥ (C *ᵥ ψ))
    rw [hrec ψ, hK, dot_diag] at this
    exact this
  rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

namespace LCNetwork

/-- **Theorem D (existence of normal modes).** Every passive LC network has a complete set of
normal modes: a matrix `V` whose columns are modes, orthonormal for `C`
(`Vᵀ C V = 1`), diagonalizing `K` (`Vᵀ K V = diag ω²`), with every `ω² ≥ 0`. -/
theorem exists_normal_modes [DecidableEq n] (N : LCNetwork n) :
    ∃ (V : Matrix n n ℝ) (ω2 : n → ℝ), Vᵀ * N.C * V = 1 ∧ Vᵀ * N.K * V = diagonal ω2 ∧
      ∀ j, N.IsMode (ω2 j) (fun i => V i j) ∧ 0 ≤ ω2 j := by
  obtain ⟨V, ω2, hC, hK⟩ := exists_simultaneous_diag N.hC N.hK.isHermitian
  refine ⟨V, ω2, hC, hK, fun j => ?_⟩
  have hm : N.IsMode (ω2 j) (fun i => V i j) := modes_of_diag hC hK j
  exact ⟨hm, hm.sq_freq_nonneg⟩

/-- **Theorem D (normal form of the Hamiltonian).** For every passive LC network there are mode
coordinates in which the energy is a sum of independent harmonic oscillators: with
`qⱼ = (Vᵀ C φ)ⱼ` and `pⱼ = (Vᵀ C φ')ⱼ`,
`H(φ, φ') = ∑ⱼ ½ (pⱼ² + ωⱼ² qⱼ²)`. Canonical quantization of each term gives an independent
quantum harmonic oscillator of frequency `ωⱼ = √(ωⱼ²)`. -/
theorem energy_normal_form [DecidableEq n] (N : LCNetwork n) :
    ∃ (V : Matrix n n ℝ) (ω2 : n → ℝ), (∀ j, 0 ≤ ω2 j) ∧ ∀ φ φ' : n → ℝ,
      N.energy φ φ' =
        ∑ j, (1 / 2 : ℝ) * ((Vᵀ *ᵥ (N.C *ᵥ φ')) j ^ 2 + ω2 j * (Vᵀ *ᵥ (N.C *ᵥ φ)) j ^ 2) := by
  obtain ⟨V, ω2, hC, hK, hm⟩ := N.exists_normal_modes
  refine ⟨V, ω2, fun j => (hm j).2, fun φ φ' => ?_⟩
  simp only [energy, electricEnergy, magneticEnergy]
  exact energy_diag hC hK φ φ'

end LCNetwork

end ModeBasis

end QuantumCircuits
