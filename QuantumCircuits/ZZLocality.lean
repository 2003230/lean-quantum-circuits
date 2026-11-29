import Mathlib

/-!
# Locality of ZZ crosstalk on the wiring graph

Model. The linear part of a superconducting circuit has a mode matrix `M` (in the tight-binding /
whitened coordinates), with off-diagonal couplings only along the edges of the wiring graph `G`.
Its eigenvectors are the dressed modes. In the energy-participation (black-box) model, the
cross-Kerr (ZZ) coefficient between two modes `v` and `w` is, to first order in the Josephson
nonlinearity, `χ = ∑ⱼ cⱼ vⱼ² wⱼ²`, a sum over junction sites with junction-dependent weights `cⱼ`.

Results.
* `mode_localization`: a mode whose frequency is detuned by `δ` from every site but its home site
  decays geometrically with graph distance, `|v k| ≤ (γ/δ)^(d k)`, where `γ` bounds the coupling
  mass of each row (an Agmon / Combes-Thomas-type estimate).
* `zz_distance_bound`: an abstract triangle-inequality bound for sums of the form `∑ c u² w²`.
* `zz_graph_bound`: combining both, `|χ| ≤ (∑ⱼ |cⱼ|) · (γ/δ)^(2 · dist(a, b))`. The ZZ crosstalk
  between qubits `a` and `b` decays exponentially in their distance on the wiring graph.

* `mode_localization_weighted`, `zz_graph_bound_longrange`: the same with **no sparsity**:
  arbitrary long-range couplings, as long as the `s`-weighted row mass
  `∑_{l ≠ k} |M k l| s^dist(k,l)` stays below the detuning. Then `|χ| ≤ (∑ⱼ |cⱼ|) · s^(-2 dist(a,b))`.

What is not proved here: that a given physical circuit satisfies the model hypotheses (the
first-order EPR form of `χ`, the detuning gap, the weighted row-mass bound).
-/

open Matrix

namespace QuantumCircuits

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Mode localization (Agmon / Combes–Thomas type).** Let `v` be an eigenvector of a real matrix
`M` with eigenvalue `μ`, and `d : n → ℕ` a "distance from the home site" that grows by at most one
along every nonzero off-diagonal entry of `M`. If every site at distance `≥ 1` is detuned from `μ`
by at least `δ > 0`, and every row has off-diagonal mass at most `γ`, then the mode amplitude decays
geometrically: `|v k| ≤ (γ/δ)^(d k) · B`, where `B` bounds all amplitudes. -/
theorem mode_localization (M : Matrix n n ℝ) (μ : ℝ) (v : n → ℝ) (hv : M *ᵥ v = μ • v)
    (d : n → ℕ) (δ γ B : ℝ) (hδ : 0 < δ) (hγ : 0 ≤ γ)
    (hgap : ∀ k, 1 ≤ d k → δ ≤ |μ - M k k|)
    (hrow : ∀ k, ∑ l ∈ Finset.univ.erase k, |M k l| ≤ γ)
    (hlip : ∀ k l, l ≠ k → M k l ≠ 0 → d k ≤ d l + 1)
    (hB : ∀ l, |v l| ≤ B) :
    ∀ k, |v k| ≤ (γ / δ) ^ (d k) * B := by
  set q := γ / δ with hqdef
  have hq : 0 ≤ q := div_nonneg hγ hδ.le
  have key : ∀ r : ℕ, ∀ k, r ≤ d k → |v k| ≤ q ^ r * B := by
    intro r
    induction r with
    | zero => intro k _; simpa using hB k
    | succ r ih =>
      intro k hk
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB k)
      have hrow_eq : ∑ l, M k l * v l = μ * v k := by
        have := congrFun hv k
        simpa [mulVec, dotProduct] using this
      have hsplit : (μ - M k k) * v k = ∑ l ∈ Finset.univ.erase k, M k l * v l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hrow_eq
        linarith
      have hterm : ∀ l ∈ Finset.univ.erase k, |M k l * v l| ≤ |M k l| * (q ^ r * B) := by
        intro l hl
        rw [abs_mul]
        by_cases h0 : M k l = 0
        · simp [h0]
        · have hl' : l ≠ k := Finset.ne_of_mem_erase hl
          have := hlip k l hl' h0
          exact mul_le_mul_of_nonneg_left (ih l (by omega)) (abs_nonneg _)
      have hqB : 0 ≤ q ^ r * B := mul_nonneg (pow_nonneg hq r) hB0
      have hsum : |μ - M k k| * |v k| ≤ γ * (q ^ r * B) := by
        rw [← abs_mul, hsplit]
        calc |∑ l ∈ Finset.univ.erase k, M k l * v l|
            ≤ ∑ l ∈ Finset.univ.erase k, |M k l * v l| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l ∈ Finset.univ.erase k, |M k l| * (q ^ r * B) := Finset.sum_le_sum hterm
          _ = (∑ l ∈ Finset.univ.erase k, |M k l|) * (q ^ r * B) := by rw [Finset.sum_mul]
          _ ≤ γ * (q ^ r * B) := mul_le_mul_of_nonneg_right (hrow k) hqB
      have hgk := hgap k (by omega)
      have hδv : δ * |v k| ≤ γ * (q ^ r * B) :=
        le_trans (mul_le_mul_of_nonneg_right hgk (abs_nonneg _)) hsum
      have h1 : |v k| ≤ γ * (q ^ r * B) / δ := by rw [le_div_iff₀ hδ]; linarith
      calc |v k| ≤ γ * (q ^ r * B) / δ := h1
        _ = q ^ (r + 1) * B := by rw [hqdef, pow_succ]; field_simp
  exact fun k => key (d k) k le_rfl

/-- Triangle-inequality bound for first-order cross-Kerr sums `∑ c u² w²`. -/
theorem zz_distance_bound {J : Type*} [Fintype J] (c u w : J → ℝ) (da db : J → ℕ) (D : ℕ)
    (q B : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hu : ∀ j, |u j| ≤ q ^ da j * B) (hw : ∀ j, |w j| ≤ q ^ db j * B)
    (htri : ∀ j, D ≤ da j + db j) :
    |∑ j, c j * u j ^ 2 * w j ^ 2| ≤ (∑ j, |c j|) * B ^ 4 * q ^ (2 * D) := by
  calc |∑ j, c j * u j ^ 2 * w j ^ 2| ≤ ∑ j, |c j * u j ^ 2 * w j ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |c j| * (B ^ 4 * q ^ (2 * D)) := Finset.sum_le_sum fun j _ => ?_
    _ = (∑ j, |c j|) * B ^ 4 * q ^ (2 * D) := by rw [← Finset.sum_mul]; ring
  have h1 : u j ^ 2 ≤ (q ^ da j * B) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu j) 2
  have h2 : w j ^ 2 ≤ (q ^ db j * B) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw j) 2
  have h3 : q ^ (2 * (da j + db j)) ≤ q ^ (2 * D) :=
    pow_le_pow_of_le_one hq0 hq1 (by have := htri j; omega)
  have h4 : u j ^ 2 * w j ^ 2 ≤ B ^ 4 * q ^ (2 * D) := by
    calc u j ^ 2 * w j ^ 2 ≤ (q ^ da j * B) ^ 2 * (q ^ db j * B) ^ 2 :=
          mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = B ^ 4 * q ^ (2 * (da j + db j)) := by rw [pow_mul, pow_add]; ring
      _ ≤ B ^ 4 * q ^ (2 * D) := mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (u j)), abs_of_nonneg (sq_nonneg (w j))]
  calc |c j| * u j ^ 2 * w j ^ 2 = |c j| * (u j ^ 2 * w j ^ 2) := by ring
    _ ≤ |c j| * (B ^ 4 * q ^ (2 * D)) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

/-- **ZZ locality on the wiring graph.** Let `G` be the (connected) coupling graph of the circuit:
the matrix `M` has nonzero off-diagonal entries only along edges of `G`. Let `v` and `w` be modes
(eigenvectors with eigenvalues `μa`, `μb`) with all amplitudes `≤ 1`, whose eigenvalues are
detuned by at least `δ` from every site other than their home sites `a` and `b`. With
`q = γ / δ ≤ 1`, any first-order cross-Kerr coefficient
`χ = ∑ⱼ cⱼ vⱼ² wⱼ²` (energy-participation model) obeys
`|χ| ≤ (∑ⱼ |cⱼ|) · q^(2 · dist(a, b))`. -/
theorem zz_graph_bound (G : SimpleGraph n) (hG : G.Connected) (M : Matrix n n ℝ)
    (hM : ∀ k l, l ≠ k → M k l ≠ 0 → G.Adj k l)
    (a b : n) (μa μb : ℝ) (v w : n → ℝ) (hv : M *ᵥ v = μa • v) (hw : M *ᵥ w = μb • w)
    (δ γ : ℝ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hq1 : γ / δ ≤ 1)
    (hgapa : ∀ k, k ≠ a → δ ≤ |μa - M k k|) (hgapb : ∀ k, k ≠ b → δ ≤ |μb - M k k|)
    (hrow : ∀ k, ∑ l ∈ Finset.univ.erase k, |M k l| ≤ γ)
    (hv1 : ∀ l, |v l| ≤ 1) (hw1 : ∀ l, |w l| ≤ 1) (c : n → ℝ) :
    |∑ j, c j * v j ^ 2 * w j ^ 2| ≤ (∑ j, |c j|) * (γ / δ) ^ (2 * G.dist a b) := by
  have hlip : ∀ (x : n) k l, l ≠ k → M k l ≠ 0 → G.dist x k ≤ G.dist x l + 1 := by
    intro x k l hlk h0
    have hadj : G.Adj l k := (hM k l hlk h0).symm
    calc G.dist x k ≤ G.dist x l + G.dist l k := hG.dist_triangle
      _ = G.dist x l + 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  have hpos : ∀ (x : n) k, 1 ≤ G.dist x k → k ≠ x := by
    intro x k h hk; subst hk; simp at h
  have hlocv := mode_localization M μa v hv (G.dist a) δ γ 1 hδ hγ
    (fun k hk => hgapa k (hpos a k hk)) hrow (hlip a) hv1
  have hlocw := mode_localization M μb w hw (G.dist b) δ γ 1 hδ hγ
    (fun k hk => hgapb k (hpos b k hk)) hrow (hlip b) hw1
  have h := zz_distance_bound c v w (G.dist a) (G.dist b) (G.dist a b) (γ / δ) 1
    (div_nonneg hγ hδ.le) hq1 hlocv hlocw
    (fun j => by
      calc G.dist a b ≤ G.dist a j + G.dist j b := hG.dist_triangle
        _ = G.dist a j + G.dist b j := by rw [SimpleGraph.dist_comm (u := j)])
  simpa using h

/-! ## Dropping sparsity: long-range couplings

Real capacitively coupled circuits have couplings between every pair of sites, decaying with
distance. The Combes–Thomas-type estimate below needs no sparsity at all: only that the coupling
mass of each row, weighted by `s ^ ρ(k, l)` for some `s ≥ 1`, stays below the detuning `δ`. -/

/-- **Mode localization with long-range couplings (Combes–Thomas type).** No sparsity is assumed.
If every site with `d k ≥ 1` is detuned by `δ` from the eigenvalue `μ`, the `s`-weighted
off-diagonal row mass is at most `γ < δ`, and `d` is `1`-Lipschitz for the "distance" `ρ`, then
`s ^ (d k) · |v k| ≤ B`, i.e. the mode decays like `s ^ (-d k)`. -/
theorem mode_localization_weighted (M : Matrix n n ℝ) (μ : ℝ) (v : n → ℝ) (hv : M *ᵥ v = μ • v)
    (d : n → ℕ) (ρ : n → n → ℕ) (s δ γ B : ℝ) (hs : 1 ≤ s) (hγδ : γ < δ) (hB0 : 0 ≤ B)
    (hgap : ∀ k, 1 ≤ d k → δ ≤ |μ - M k k|)
    (hrow : ∀ k, ∑ l ∈ Finset.univ.erase k, |M k l| * s ^ (ρ k l) ≤ γ)
    (hlip : ∀ k l, d k ≤ d l + ρ k l)
    (hB : ∀ k, d k = 0 → |v k| ≤ B) :
    ∀ k, s ^ (d k) * |v k| ≤ B := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  intro k
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ (fun k => s ^ (d k) * |v k|)
    ⟨k, Finset.mem_univ k⟩
  set W := s ^ (d k0) * |v k0| with hW
  have hmax : ∀ l, s ^ (d l) * |v l| ≤ W := fun l => hk0 l (Finset.mem_univ l)
  have hW0 : 0 ≤ W := mul_nonneg (pow_nonneg hs0.le _) (abs_nonneg _)
  suffices hWB : W ≤ B from le_trans (hmax k) hWB
  rcases Nat.eq_zero_or_pos (d k0) with h0 | h1
  · rw [hW, h0, pow_zero, one_mul]; exact hB k0 h0
  · -- off the home region: the eigen-equation forces W ≤ (γ/δ) W
    have hrow_eq : ∑ l, M k0 l * v l = μ * v k0 := by
      have := congrFun hv k0
      simpa [mulVec, dotProduct] using this
    have hsplit : (μ - M k0 k0) * v k0 = ∑ l ∈ Finset.univ.erase k0, M k0 l * v l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)] at hrow_eq
      linarith
    have hterm : ∀ l ∈ Finset.univ.erase k0,
        s ^ (d k0) * |M k0 l * v l| ≤ |M k0 l| * s ^ (ρ k0 l) * W := by
      intro l _
      have hp : s ^ (d k0) ≤ s ^ (ρ k0 l) * s ^ (d l) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hs (by have := hlip k0 l; omega)
      rw [abs_mul]
      calc s ^ (d k0) * (|M k0 l| * |v l|) = |M k0 l| * (s ^ (d k0) * |v l|) := by ring
        _ ≤ |M k0 l| * (s ^ (ρ k0 l) * s ^ (d l) * |v l|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
              (abs_nonneg _)
        _ = |M k0 l| * s ^ (ρ k0 l) * (s ^ (d l) * |v l|) := by ring
        _ ≤ |M k0 l| * s ^ (ρ k0 l) * W :=
            mul_le_mul_of_nonneg_left (hmax l) (by positivity)
    have hsum : δ * W ≤ γ * W := by
      have hgk := hgap k0 h1
      calc δ * W = s ^ (d k0) * (δ * |v k0|) := by rw [hW]; ring
        _ ≤ s ^ (d k0) * (|μ - M k0 k0| * |v k0|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgk (abs_nonneg _))
              (pow_nonneg hs0.le _)
        _ = s ^ (d k0) * |∑ l ∈ Finset.univ.erase k0, M k0 l * v l| := by
            rw [← abs_mul, hsplit]
        _ ≤ s ^ (d k0) * ∑ l ∈ Finset.univ.erase k0, |M k0 l * v l| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hs0.le _)
        _ = ∑ l ∈ Finset.univ.erase k0, s ^ (d k0) * |M k0 l * v l| := by rw [Finset.mul_sum]
        _ ≤ ∑ l ∈ Finset.univ.erase k0, |M k0 l| * s ^ (ρ k0 l) * W := Finset.sum_le_sum hterm
        _ = (∑ l ∈ Finset.univ.erase k0, |M k0 l| * s ^ (ρ k0 l)) * W := by rw [Finset.sum_mul]
        _ ≤ γ * W := mul_le_mul_of_nonneg_right (hrow k0) hW0
    have : W ≤ 0 := by nlinarith
    linarith

/-- **ZZ locality with long-range couplings.** Let `G` be the connected wiring graph and `M` any
real mode matrix: no sparsity. Suppose the couplings decay fast enough that, for some `s ≥ 1`,
every row satisfies `∑_{l ≠ k} |M k l| · s ^ dist(k, l) ≤ γ < δ`. Take two modes with
amplitudes `≤ 1`, each detuned by `δ` from every site except its home site. Then the first-order
cross-Kerr (ZZ) coefficient obeys `|χ_ab| ≤ (∑ⱼ |cⱼ|) · s ^ (-2 · dist(a, b))`. -/
theorem zz_graph_bound_longrange (G : SimpleGraph n) (hG : G.Connected) (M : Matrix n n ℝ)
    (a b : n) (μa μb : ℝ) (v w : n → ℝ) (hv : M *ᵥ v = μa • v) (hw : M *ᵥ w = μb • w)
    (s δ γ : ℝ) (hs : 1 ≤ s) (hγδ : γ < δ)
    (hgapa : ∀ k, k ≠ a → δ ≤ |μa - M k k|) (hgapb : ∀ k, k ≠ b → δ ≤ |μb - M k k|)
    (hrow : ∀ k, ∑ l ∈ Finset.univ.erase k, |M k l| * s ^ (G.dist k l) ≤ γ)
    (hv1 : ∀ l, |v l| ≤ 1) (hw1 : ∀ l, |w l| ≤ 1) (c : n → ℝ) :
    |∑ j, c j * v j ^ 2 * w j ^ 2| ≤ (∑ j, |c j|) * s⁻¹ ^ (2 * G.dist a b) := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hlip : ∀ (x : n) k l, G.dist x k ≤ G.dist x l + G.dist k l := by
    intro x k l
    calc G.dist x k ≤ G.dist x l + G.dist l k := hG.dist_triangle
      _ = G.dist x l + G.dist k l := by rw [SimpleGraph.dist_comm (u := l)]
  have hpos : ∀ (x : n) k, 1 ≤ G.dist x k → k ≠ x := by
    intro x k h hk; subst hk; simp at h
  have hzero : ∀ (x : n) k, G.dist x k = 0 → k = x := fun x k h =>
    ((hG.dist_eq_zero_iff).mp h).symm
  have hdecay : ∀ (x : n) (μ : ℝ) (u : n → ℝ), M *ᵥ u = μ • u →
      (∀ k, k ≠ x → δ ≤ |μ - M k k|) → (∀ l, |u l| ≤ 1) →
      ∀ k, |u k| ≤ s⁻¹ ^ (G.dist x k) * 1 := by
    intro x μ u hu hgap hu1 k
    have h := mode_localization_weighted M μ u hu (G.dist x) G.dist s δ γ 1 hs hγδ zero_le_one
      (fun k hk => hgap k (hpos x k hk)) hrow (hlip x) (fun k _ => hu1 k) k
    have hsp : 0 < s ^ (G.dist x k) := pow_pos hs0 _
    rw [inv_pow, mul_one, ← one_div, le_div_iff₀ hsp]
    linarith [mul_comm (s ^ (G.dist x k)) |u k|]
  have h := zz_distance_bound c v w (G.dist a) (G.dist b) (G.dist a b) s⁻¹ 1
    (inv_nonneg.mpr hs0.le) (inv_le_one_of_one_le₀ hs)
    (hdecay a μa v hv hgapa hv1) (hdecay b μb w hw hgapb hw1)
    (fun j => by
      calc G.dist a b ≤ G.dist a j + G.dist j b := hG.dist_triangle
        _ = G.dist a j + G.dist b j := by rw [SimpleGraph.dist_comm (u := j)])
  simpa using h

end QuantumCircuits
