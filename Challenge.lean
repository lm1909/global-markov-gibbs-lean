/-
Copyright (c) 2026 Maximilian Lutz and QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-!
# Global Markov property of quantum Gibbs states (Kim, `hexagon:2612.03328v1`)

Self-contained Mathlib-only statement of Theorems 1, 2, and 3 of Isaac H. Kim,
*Global Markov property of quantum Gibbs states* (`https://hexagonmath.org/2612.03328v1`, Section 2):
* **Theorem 1** (`thm:cmi`): `GlobalMarkov.gibbsState_conditionalMutualInformation_le`
* **Theorem 2** (`thm:arbitrary`): `GlobalMarkov.conditionalMutualInformation_le_relativeEntropy_add`
* **Theorem 3** (`thm:med`): `GlobalMarkov.med_freeEnergy_gap_le`
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace GlobalMarkov

/-! ### Finite lattice systems, partial traces, and local interactions -/

/-- Product-basis configurations of a finite spin system with local basis `X v`. -/
abbrev Config {V : Type*} (X : V → Type*) := (v : V) → X v
/-- Configurations restricted to a region `D ⊆ V`. -/
abbrev RegionConfig {V : Type*} (X : V → Type*) (D : Finset V) := (v : {v // v ∈ D}) → X v
/-- Configurations restricted to the complement `V \ D`. -/
abbrev ComplConfig {V : Type*} (X : V → Type*) (D : Finset V) := (v : {v // v ∉ D}) → X v
/-- Equivalence splitting a system configuration into its parts on `D` and outside `D`. -/
abbrev cutEquiv {V : Type*} [DecidableEq V] (X : V → Type*) (D : Finset V) :
    Config X ≃ RegionConfig X D × ComplConfig X D := Equiv.piEquivPiSubtypeProd (· ∈ D) X
/-- Equivalence splitting a configuration on a disjoint union `R ∪ T` into parts on `R` and `T`. -/
def regionUnionEquiv {V : Type*} [DecidableEq V] {X : V → Type*} {R T : Finset V}
    (hRT : Disjoint R T) : RegionConfig X (R ∪ T) ≃ RegionConfig X R × RegionConfig X T where
  toFun σ := (fun v ↦ σ ⟨v.1, Finset.mem_union_left T v.2⟩,
    fun v ↦ σ ⟨v.1, Finset.mem_union_right R v.2⟩)
  invFun p v := if h : v.1 ∈ R then p.1 ⟨v.1, h⟩ else
    p.2 ⟨v.1, (Finset.mem_union.mp v.2).resolve_left h⟩
  left_inv σ := by funext v; by_cases h : v.1 ∈ R <;> simp [h]
  right_inv p := by
    ext v
    · simp [v.2]
    · have : v.1 ∉ R := fun hv ↦ Finset.disjoint_left.mp hRT hv v.2; simp [this]
/-- Partial trace over the second tensor factor: `(Tr₂ M)_{i,j} = ∑_k M_{(i,k),(j,k)}`. -/
noncomputable def partialTraceRight {α β : Type*} [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ := fun i j ↦ ∑ k : β, M (i, k) (j, k)
/-- Partial trace over the first tensor factor: `(Tr₁ M)_{i,j} = ∑_k M_{(k,i),(k,j)}`. -/
noncomputable def partialTraceLeft {α β : Type*} [Fintype α]
    (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ := fun i j ↦ ∑ k : α, M (k, i) (k, j)
theorem partialTraceRight_isHermitian {α β : Type*} [Fintype β]
    {M : Matrix (α × β) (α × β) ℂ} (hM : M.IsHermitian) : (partialTraceRight M).IsHermitian := by
  apply Matrix.IsHermitian.ext; intro i j; simp only [partialTraceRight, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hM.apply (i, k) (j, k)
theorem partialTraceLeft_isHermitian {α β : Type*} [Fintype α]
    {M : Matrix (α × β) (α × β) ℂ} (hM : M.IsHermitian) : (partialTraceLeft M).IsHermitian := by
  apply Matrix.IsHermitian.ext; intro i j; simp only [partialTraceLeft, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hM.apply (k, i) (k, j)
/-- Reduced matrix `ρ|_R = Tr_{Rᶜ}(ρ)` obtained by tracing out all sites outside `R`. -/
noncomputable def regionMatrix {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] (ρ : Matrix (Config X) (Config X) ℂ) (R : Finset V) :
    Matrix (RegionConfig X R) (RegionConfig X R) ℂ :=
  partialTraceRight (ρ.submatrix (cutEquiv X R).symm (cutEquiv X R).symm)
/-- Placement `K ↦ K ⊗ 1_{Dᶜ}` of a regional operator on `D` into the full system. -/
noncomputable def place {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, DecidableEq (X v)] (D : Finset V) (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  Matrix.reindex (cutEquiv X D).symm (cutEquiv X D).symm
    (K ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ))
/-- An operator `A` is supported on `D` (acts as `A_D ⊗ 1_{Dᶜ}`) if its matrix entry vanishes
whenever configurations differ outside `D`, and otherwise depends only on `D`. -/
def IsSupportedOn {V : Type*} {X : V → Type*}
    (A : Matrix (Config X) (Config X) ℂ) (D : Finset V) : Prop :=
  (∀ σ τ : Config X, (∃ v ∉ D, σ v ≠ τ v) → A σ τ = 0) ∧
    ∀ σ τ σ' τ' : Config X, (∀ v ∈ D, σ v = σ' v) → (∀ v ∈ D, τ v = τ' v) →
      (∀ v ∉ D, σ v = τ v) → (∀ v ∉ D, σ' v = τ' v) → A σ τ = A σ' τ'
/-- A finite-system interaction: a family of operators `h_i` supported on designated regions `S i`. -/
structure Interaction {V : Type*} (X : V → Type*) {ι : Type*} (S : ι → Finset V) where
  term : ι → Matrix (Config X) (Config X) ℂ
  supported : ∀ i, IsSupportedOn (term i) (S i)
/-- Total Hamiltonian `H = ∑_i h_i` of an interaction. -/
noncomputable def Interaction.hamiltonian {V : Type*} {X : V → Type*}
    {ι : Type*} [Fintype ι] {S : ι → Finset V} (Φ : Interaction X S) :
    Matrix (Config X) (Config X) ℂ := ∑ i, Φ.term i
/-- Partial Hamiltonian `∑_{i ∈ I} h_i` restricted to an index subset `I`. -/
noncomputable def Interaction.partialHamiltonian {V : Type*} {X : V → Type*}
    {ι : Type*} {S : ι → Finset V} (Φ : Interaction X S) (I : Finset ι) :
    Matrix (Config X) (Config X) ℂ := ∑ i ∈ I, Φ.term i
theorem Interaction.isHermitian_hamiltonian {V : Type*} {X : V → Type*}
    {ι : Type*} [Fintype ι] {S : ι → Finset V} {Φ : Interaction X S}
    (hΦ : ∀ i, (Φ.term i).IsHermitian) : Φ.hamiltonian.IsHermitian :=
  (isSelfAdjoint_sum Finset.univ fun i _ ↦ (hΦ i).isSelfAdjoint).isHermitian

/-! ### Finite boxes in `ℤ^D`, tripartitions, and local Hamiltonians -/

/-- A finite box `Λ = ∏_{k=1}^D ([a_k, b_k] ∩ ℤ) ⊆ ℤ^D`. -/
def integerBox {D : ℕ} (a b : Fin D → ℤ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun k ↦ Finset.Icc (a k) (b k)
/-- Nearest-neighbor (`ℓ¹`) graph distance on `ℤ^D`, matching the induced graph distance on any box. -/
def l1Dist {D : ℕ} (x y : Fin D → ℤ) : ℕ := ∑ k : Fin D, (x k - y k).natAbs
/-- Inner boundary `∂A` of `A ⊆ Λ`: sites in `A` adjacent to `Λ \ A`. -/
def boxBoundary {D : ℕ} {a b : Fin D → ℤ}
    (A : Finset (integerBox a b)) : Finset (integerBox a b) :=
  A.filter fun x ↦ ∃ y : integerBox a b, y ∉ A ∧ l1Dist x.val y.val = 1
/-- Graph distance `dist(A, C) = min_{x ∈ A, y ∈ C} dist(x, y)` (set to `0` if `A` or `C` is empty;
Theorems 1–2 hold trivially on empty regions, and Theorem 3 requires `1 ≤ r_H < dist(A, C)`). -/
def regionDist {D : ℕ} {a b : Fin D → ℤ} (A C : Finset (integerBox a b)) : ℕ :=
  if h : (A ×ˢ C).Nonempty then (A ×ˢ C).inf' h fun p ↦ l1Dist p.1.val p.2.val else 0
/-- Partition of a finite site set `V` into three pairwise disjoint regions `A, B, C`. -/
structure IsTripartition {V : Type*} [Fintype V] [DecidableEq V] (A B C : Finset V) : Prop where
  disjoint_AB : Disjoint A B
  disjoint_AC : Disjoint A C
  disjoint_BC : Disjoint B C
  union_eq_univ : A ∪ B ∪ C = Finset.univ
/-- Local Hamiltonian `H = ∑_Z h_Z` on a box: Hermitian terms of `ℓ¹`-diameter `≤ r_H` and
on-site operator-norm (`L2Operator`) budget `sup_x ∑_{Z ∋ x} ‖h_Z‖ ≤ J`. -/
structure IsLocalHamiltonian {D : ℕ} {a b : Fin D → ℤ}
    {X : integerBox a b → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (r_H : ℕ) (J : ℝ) (Φ : Interaction X S) : Prop where
  hermitian : ∀ i, (Φ.term i).IsHermitian
  diam_le : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H
  budget_le : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J

/-! ### Quantum states, entropies, Gibbs states, and Markov entropy decomposition -/

/-- A quantum state (density matrix): positive semidefinite with unit trace. -/
def IsDensityMatrix {α : Type*} [Fintype α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1
/-- Gibbs state `σ = e^{-β H} / Tr(e^{-β H})` at inverse temperature `β` (for Hermitian `H`,
`e^{-β H}` is positive definite with positive real trace). -/
noncomputable def gibbsState {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) : Matrix α α ℂ :=
  let E := NormedSpace.exp (-(β : ℝ) • H); E.trace.re⁻¹ • E
theorem gibbsState_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) : (gibbsState β H).IsHermitian := by
  have hneg : (-(β : ℝ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
  rw [gibbsState, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hneg.exp.eq]
/-- Von Neumann entropy `S(ρ) = -∑_i λ_i log λ_i` (natural logarithm, `0 log 0 = 0`). -/
noncomputable def vonNeumannEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ := ∑ i, Real.negMulLog (hρ.eigenvalues i)
/-- Umegaki quantum relative entropy `D(ρ ‖ σ) = Re Tr(ρ (log ρ - log σ))` via `CFC.log`; in finite
dimensions `spectrum ℝ ρ` is finite so `CFC.log ρ` acts eigenvalue-wise with `0 log 0 = 0` even for
singular `ρ`, matching standard `Tr(ρ (log ρ - log σ))` whenever `σ > 0` (such as a Gibbs state). -/
noncomputable def quantumRelativeEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (ρ σ : Matrix α α ℂ) : ℝ := (Matrix.trace (ρ * (CFC.log ρ - CFC.log σ))).re
/-- Regional von Neumann entropy `S(ρ|_R)`. -/
noncomputable def regionEntropyOf {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.IsHermitian) (R : Finset V) : ℝ :=
  vonNeumannEntropy (regionMatrix ρ R)
    (partialTraceRight_isHermitian (hρ.submatrix (cutEquiv X R).symm))
/-- Conditional mutual information `I(A : C | B)_ρ = S(ρ|_{AB}) + S(ρ|_{BC}) - S(ρ|_B) - S(ρ)`. -/
noncomputable def mixedCMI {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.IsHermitian) (A B C : Finset V) : ℝ :=
  regionEntropyOf ρ hρ (A ∪ B) + regionEntropyOf ρ hρ (B ∪ C) -
    regionEntropyOf ρ hρ B - vonNeumannEntropy ρ hρ
/-- Free energy `F(ρ) = β Tr(ρ H) - S(ρ)` of a Hermitian matrix `ρ`. -/
noncomputable def freeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  β * (ρ * H).trace.re - vonNeumannEntropy ρ hρ
/-- Optimal free energy `F⋆ = inf_{ρ ∈ St} F(ρ)` over all density matrices `ρ`. -/
noncomputable def optimalFreeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (ρ : Matrix α α ℂ) (hρ : IsDensityMatrix ρ),
    x = freeEnergy β H ρ hρ.1.isHermitian}
/-- Marginal `ω_{AB}|_B = Tr_A(ω_{AB})` of an operator on `A ∪ B`. -/
noncomputable def restrictRight {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] {A B : Finset V} (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ) :
    Matrix (RegionConfig X B) (RegionConfig X B) ℂ :=
  partialTraceLeft (ω_AB.submatrix (regionUnionEquiv hAB).symm (regionUnionEquiv hAB).symm)
/-- Marginal `ω_{BC}|_B = Tr_C(ω_{BC})` of an operator on `B ∪ C`. -/
noncomputable def restrictLeft {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] {B C : Finset V} (hBC : Disjoint B C)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) :
    Matrix (RegionConfig X B) (RegionConfig X B) ℂ :=
  partialTraceRight (ω_BC.submatrix (regionUnionEquiv hBC).symm (regionUnionEquiv hBC).symm)
/-- Expectation `ω(O) = Tr_R(ω · O_R)` for an operator `O = O_R ⊗ 1_{Rᶜ}` supported on `R`,
computed as `Tr((ω ⊗ 1_{Rᶜ} / dim H_{Rᶜ}) · O)`. -/
noncomputable def regionExpect {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (R : Finset V)
    (ω : Matrix (RegionConfig X R) (RegionConfig X R) ℂ) (O : Matrix (Config X) (Config X) ℂ) : ℝ :=
  ((Fintype.card (ComplConfig X R) : ℂ)⁻¹ * (place R ω * O).trace).re
/-- Consistent density matrices `(ω_{AB}, ω_{BC})` satisfying `ω_{AB}|_B = ω_{BC}|_B`. -/
def IsConsistentMarginals {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] {A B C : Finset V} (hAB : Disjoint A B) (hBC : Disjoint B C)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) : Prop :=
  IsDensityMatrix ω_AB ∧ IsDensityMatrix ω_BC ∧ restrictRight hAB ω_AB = restrictLeft hBC ω_BC
/-- Markov entropy decomposition (MED) free energy
`F_{A:C|B}(ω_{AB}, ω_{BC}) = β (ω_{AB}(H_L) + ω_{BC}(H_R)) - (S(ω_{AB}) + S(ω_{BC}) - S(ω_B))`. -/
noncomputable def medFreeEnergy {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {A B C : Finset V} (β : ℝ)
    (H_L H_R : Matrix (Config X) (Config X) ℂ) (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hω_AB : ω_AB.IsHermitian) (hω_BC : ω_BC.IsHermitian) : ℝ :=
  β * (regionExpect (A ∪ B) ω_AB H_L + regionExpect (B ∪ C) ω_BC H_R) -
    (vonNeumannEntropy ω_AB hω_AB + vonNeumannEntropy ω_BC hω_BC -
      vonNeumannEntropy (restrictRight hAB ω_AB)
        (partialTraceLeft_isHermitian (hω_AB.submatrix _)))
/-- Optimal MED free energy `F⋆_{A:C|B}` minimized over all consistent pairs `(ω_{AB}, ω_{BC})`. -/
noncomputable def optimalMedFreeEnergy {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {A B C : Finset V} (β : ℝ)
    (H_L H_R : Matrix (Config X) (Config X) ℂ) (hAB : Disjoint A B) (hBC : Disjoint B C) : ℝ :=
  sInf {x : ℝ | ∃ (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC),
    x = medFreeEnergy β H_L H_R hAB ω_AB ω_BC hcons.1.1.isHermitian hcons.2.1.1.isHermitian}

/-! ### Main Theorems (Kim, `hexagon:2612.03328v1`, Theorems 1, 2, and 3) -/

/-- **Theorem 1** (`thm:cmi`, Decay of conditional mutual information).
There exist constants `M, c > 0` depending only on `D, d, r_H` such that for every finite box
`Λ ⊆ ℤ^D`, site Hilbert spaces of dimension `1 ≤ dim ℋ_x ≤ d`, tripartition `A, B, C` of `Λ`,
local Hamiltonian `H = ∑_Z h_Z` with range `≤ r_H` and on-site budget `≤ J`, and `β, J ≥ 0`,
`I(A : C | B)_σ ≤ M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`. -/
theorem gibbsState_conditionalMutualInformation_le (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ) (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (A B C : Finset (integerBox a b)) {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b)) (Φ : Interaction X S) (β J : ℝ),
        (∀ x, Fintype.card (X x) ≤ d) → IsTripartition A B C →
        (hH : IsLocalHamiltonian r_H J Φ) → 0 ≤ β → 0 ≤ J →
        mixedCMI (gibbsState β Φ.hamiltonian)
          (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH.hermitian)) A B C ≤
          M * (1 + β * J) * (boxBoundary A).card *
            (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by sorry

/-- **Theorem 2** (`thm:arbitrary`, Conditional mutual information of arbitrary states).
With constants `M, c > 0` depending only on `D, d, r_H` (setting `ρ = σ` yields Theorem 1 with
the exact same constants since `D(σ ‖ σ) = 0`), every state `ρ` on `Λ` satisfies
`I(A : C | B)_ρ ≤ D(ρ ‖ σ) + M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`. -/
theorem conditionalMutualInformation_le_relativeEntropy_add (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ) (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (A B C : Finset (integerBox a b)) {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b)) (Φ : Interaction X S) (β J : ℝ),
        (∀ x, Fintype.card (X x) ≤ d) → IsTripartition A B C →
        IsLocalHamiltonian r_H J Φ → 0 ≤ β → 0 ≤ J →
        ∀ (ρ : Matrix (Config X) (Config X) ℂ) (hρ : IsDensityMatrix ρ),
          mixedCMI ρ hρ.1.isHermitian A B C ≤
            quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) +
              M * (1 + β * J) * (boxBoundary A).card *
                (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by sorry

/-- **Theorem 3** (`thm:med`, Accuracy of the Markov entropy decomposition).
There exist constants `M, c > 0` depending only on `D, d, r_H` such that whenever
`dist(A, C) > r_H`, setting `H_L = ∑_{Z ⊆ AB} h_Z` and `H_R = H - H_L`,
`F⋆ - F⋆_{A:C|B} ≤ M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`. -/
theorem med_freeEnergy_gap_le (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ) (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (A B C : Finset (integerBox a b)) {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b)) (Φ : Interaction X S) (β J : ℝ),
        (∀ x, Fintype.card (X x) ≤ d) → (hpart : IsTripartition A B C) →
        r_H < regionDist A C → IsLocalHamiltonian r_H J Φ → 0 ≤ β → 0 ≤ J →
        let H_L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
        let H_R := Φ.hamiltonian - H_L
        optimalFreeEnergy β Φ.hamiltonian -
          optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC ≤
          M * (1 + β * J) * (boxBoundary A).card *
            (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by sorry

end GlobalMarkov
