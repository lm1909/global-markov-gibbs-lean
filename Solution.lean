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
import QICLean.ManyBody.Entropy.GibbsMarkov.GlobalMarkov

@[expose] public section

/-!
# Proved Solution: Global Markov property of quantum Gibbs states

Proves the Mathlib-only statements in `Challenge.lean` via an equivalence bridge to
`QICLean.ManyBody.Entropy.GibbsMarkov.GlobalMarkov`.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace GlobalMarkov

/-! ### Shared statement definitions (identical to `Challenge.lean`) -/

abbrev Config {V : Type*} (X : V → Type*) := (v : V) → X v

abbrev RegionConfig {V : Type*} (X : V → Type*) (D : Finset V) := (v : {v // v ∈ D}) → X v

abbrev ComplConfig {V : Type*} (X : V → Type*) (D : Finset V) := (v : {v // v ∉ D}) → X v

abbrev cutEquiv {V : Type*} [DecidableEq V] (X : V → Type*) (D : Finset V) :
    Config X ≃ RegionConfig X D × ComplConfig X D :=
  Equiv.piEquivPiSubtypeProd (· ∈ D) X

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
    · have : v.1 ∉ R := fun hv ↦ Finset.disjoint_left.mp hRT hv v.2
      simp [this]

noncomputable def partialTraceRight {α β : Type*} [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun i j ↦ ∑ k : β, M (i, k) (j, k)

noncomputable def partialTraceLeft {α β : Type*} [Fintype α]
    (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun i j ↦ ∑ k : α, M (k, i) (k, j)

theorem partialTraceRight_isHermitian {α β : Type*} [Fintype β]
    {M : Matrix (α × β) (α × β) ℂ} (hM : M.IsHermitian) :
    (partialTraceRight M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [partialTraceRight, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hM.apply (i, k) (j, k)

theorem partialTraceLeft_isHermitian {α β : Type*} [Fintype α]
    {M : Matrix (α × β) (α × β) ℂ} (hM : M.IsHermitian) :
    (partialTraceLeft M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [partialTraceLeft, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hM.apply (k, i) (k, j)

noncomputable def regionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (R : Finset V) :
    Matrix (RegionConfig X R) (RegionConfig X R) ℂ :=
  partialTraceRight (ρ.submatrix (cutEquiv X R).symm (cutEquiv X R).symm)

noncomputable def place {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, DecidableEq (X v)] (D : Finset V) (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  Matrix.reindex (cutEquiv X D).symm (cutEquiv X D).symm
    (K ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ))

def IsSupportedOn {V : Type*} {X : V → Type*}
    (A : Matrix (Config X) (Config X) ℂ) (D : Finset V) : Prop :=
  (∀ σ τ : Config X, (∃ v ∉ D, σ v ≠ τ v) → A σ τ = 0) ∧
    ∀ σ τ σ' τ' : Config X, (∀ v ∈ D, σ v = σ' v) → (∀ v ∈ D, τ v = τ' v) →
      (∀ v ∉ D, σ v = τ v) → (∀ v ∉ D, σ' v = τ' v) → A σ τ = A σ' τ'

structure Interaction {V : Type*} (X : V → Type*) {ι : Type*} (S : ι → Finset V) where
  term : ι → Matrix (Config X) (Config X) ℂ
  supported : ∀ i, IsSupportedOn (term i) (S i)

noncomputable def Interaction.hamiltonian {V : Type*} {X : V → Type*}
    {ι : Type*} [Fintype ι] {S : ι → Finset V} (Φ : Interaction X S) :
    Matrix (Config X) (Config X) ℂ :=
  ∑ i, Φ.term i

noncomputable def Interaction.partialHamiltonian {V : Type*} {X : V → Type*}
    {ι : Type*} {S : ι → Finset V} (Φ : Interaction X S) (I : Finset ι) :
    Matrix (Config X) (Config X) ℂ :=
  ∑ i ∈ I, Φ.term i

theorem Interaction.isHermitian_hamiltonian {V : Type*} {X : V → Type*}
    {ι : Type*} [Fintype ι] {S : ι → Finset V} {Φ : Interaction X S}
    (hΦ : ∀ i, (Φ.term i).IsHermitian) : Φ.hamiltonian.IsHermitian :=
  (isSelfAdjoint_sum Finset.univ fun i _ ↦ (hΦ i).isSelfAdjoint).isHermitian

def integerBox {D : ℕ} (a b : Fin D → ℤ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun k ↦ Finset.Icc (a k) (b k)

def l1Dist {D : ℕ} (x y : Fin D → ℤ) : ℕ :=
  ∑ k : Fin D, (x k - y k).natAbs

def boxBoundary {D : ℕ} {a b : Fin D → ℤ}
    (A : Finset (integerBox a b)) : Finset (integerBox a b) :=
  A.filter fun x ↦ ∃ y : integerBox a b, y ∉ A ∧ l1Dist x.val y.val = 1

def regionDist {D : ℕ} {a b : Fin D → ℤ}
    (A C : Finset (integerBox a b)) : ℕ :=
  if h : (A ×ˢ C).Nonempty then (A ×ˢ C).inf' h fun p ↦ l1Dist p.1.val p.2.val else 0

structure IsTripartition {V : Type*} [Fintype V] [DecidableEq V] (A B C : Finset V) : Prop where
  disjoint_AB : Disjoint A B
  disjoint_AC : Disjoint A C
  disjoint_BC : Disjoint B C
  union_eq_univ : A ∪ B ∪ C = Finset.univ

structure IsLocalHamiltonian {D : ℕ} {a b : Fin D → ℤ}
    {X : integerBox a b → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (r_H : ℕ) (J : ℝ) (Φ : Interaction X S) : Prop where
  hermitian : ∀ i, (Φ.term i).IsHermitian
  diam_le : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H
  budget_le : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J

def IsDensityMatrix {α : Type*} [Fintype α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

noncomputable def gibbsState {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) : Matrix α α ℂ :=
  let E := NormedSpace.exp (-(β : ℝ) • H)
  E.trace.re⁻¹ • E

theorem gibbsState_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) {H : Matrix α α ℂ} (hH : H.IsHermitian) : (gibbsState β H).IsHermitian := by
  have hneg : (-(β : ℝ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
  rw [gibbsState, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hneg.exp.eq]

noncomputable def vonNeumannEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (hρ.eigenvalues i)

noncomputable def quantumRelativeEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (ρ σ : Matrix α α ℂ) : ℝ :=
  (Matrix.trace (ρ * (CFC.log ρ - CFC.log σ))).re

noncomputable def regionEntropyOf {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.IsHermitian) (R : Finset V) : ℝ :=
  vonNeumannEntropy (regionMatrix ρ R)
    (partialTraceRight_isHermitian (hρ.submatrix (cutEquiv X R).symm))

noncomputable def mixedCMI {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.IsHermitian) (A B C : Finset V) : ℝ :=
  regionEntropyOf ρ hρ (A ∪ B) + regionEntropyOf ρ hρ (B ∪ C) -
    regionEntropyOf ρ hρ B - vonNeumannEntropy ρ hρ

noncomputable def freeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  β * (ρ * H).trace.re - vonNeumannEntropy ρ hρ

noncomputable def optimalFreeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (ρ : Matrix α α ℂ) (hρ : IsDensityMatrix ρ),
    x = freeEnergy β H ρ hρ.1.isHermitian}

noncomputable def restrictRight {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] {A B : Finset V} (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ) :
    Matrix (RegionConfig X B) (RegionConfig X B) ℂ :=
  partialTraceLeft (ω_AB.submatrix (regionUnionEquiv hAB).symm (regionUnionEquiv hAB).symm)

noncomputable def restrictLeft {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] {B C : Finset V} (hBC : Disjoint B C)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) :
    Matrix (RegionConfig X B) (RegionConfig X B) ℂ :=
  partialTraceRight (ω_BC.submatrix (regionUnionEquiv hBC).symm (regionUnionEquiv hBC).symm)

noncomputable def regionExpect {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (R : Finset V) (ω : Matrix (RegionConfig X R) (RegionConfig X R) ℂ)
    (O : Matrix (Config X) (Config X) ℂ) : ℝ :=
  ((Fintype.card (ComplConfig X R) : ℂ)⁻¹ * (place R ω * O).trace).re

def IsConsistentMarginals {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    {A B C : Finset V} (hAB : Disjoint A B) (hBC : Disjoint B C)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) : Prop :=
  IsDensityMatrix ω_AB ∧ IsDensityMatrix ω_BC ∧ restrictRight hAB ω_AB = restrictLeft hBC ω_BC

noncomputable def medFreeEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {A B C : Finset V} (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hω_AB : ω_AB.IsHermitian) (hω_BC : ω_BC.IsHermitian) : ℝ :=
  β * (regionExpect (A ∪ B) ω_AB H_L + regionExpect (B ∪ C) ω_BC H_R) -
    (vonNeumannEntropy ω_AB hω_AB + vonNeumannEntropy ω_BC hω_BC -
      vonNeumannEntropy (restrictRight hAB ω_AB)
        (partialTraceLeft_isHermitian (hω_AB.submatrix _)))

noncomputable def optimalMedFreeEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {A B C : Finset V} (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B) (hBC : Disjoint B C) : ℝ :=
  sInf {x : ℝ | ∃ (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC),
    x = medFreeEnergy β H_L H_R hAB ω_AB ω_BC hcons.1.1.isHermitian hcons.2.1.1.isHermitian}

/-! ### Private equivalence bridge to `QICLean.ManyBody.Entropy.GibbsMarkov.GlobalMarkov` -/

private theorem regionUnionEquiv_eq {V : Type*} [DecidableEq V] {X : V → Type*}
    {R T : Finset V} (hRT : Disjoint R T) :
    regionUnionEquiv (X := X) hRT = ManyBody.regionUnionEquiv (β := X) hRT :=
  Equiv.ext fun _ ↦ rfl

private theorem restrictRight_eq {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] {A B : Finset V} (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ) :
    restrictRight hAB ω_AB = ManyBody.GlobalMarkov.restrictRight hAB ω_AB := by
  simp only [restrictRight, ManyBody.GlobalMarkov.restrictRight, regionUnionEquiv_eq]
  rfl

private theorem restrictLeft_eq {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] {B C : Finset V} (hBC : Disjoint B C)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) :
    restrictLeft hBC ω_BC = ManyBody.GlobalMarkov.restrictLeft hBC ω_BC := by
  simp only [restrictLeft, ManyBody.GlobalMarkov.restrictLeft, regionUnionEquiv_eq]
  rfl

private theorem optimalMedFreeEnergy_eq {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {A B C : Finset V} (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B) (hBC : Disjoint B C) :
    optimalMedFreeEnergy β H_L H_R hAB hBC =
      ManyBody.GlobalMarkov.optimalMedFreeEnergy β H_L H_R hAB hBC := by
  unfold optimalMedFreeEnergy ManyBody.GlobalMarkov.optimalMedFreeEnergy
  apply congrArg sInf
  ext x
  constructor <;>
    · rintro ⟨ω_AB, ω_BC, hcons, rfl⟩
      refine ⟨ω_AB, ω_BC, ?_, ?_⟩
      · simpa only [IsConsistentMarginals, ManyBody.GlobalMarkov.IsConsistentMarginals,
          IsDensityMatrix, ManyBody.GlobalMarkov.IsDensityMatrix,
          restrictRight_eq, restrictLeft_eq] using hcons
      · simp only [medFreeEnergy, ManyBody.GlobalMarkov.medFreeEnergy, restrictRight_eq]
        rfl

private theorem mixedCMI_eq {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.IsHermitian) (A B C : Finset V) :
    mixedCMI ρ hρ A B C = ManyBody.GlobalMarkov.mixedCMI ρ hρ A B C := rfl

private theorem gibbsState_eq {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) :
    gibbsState β H = ManyBody.GlobalMarkov.gibbsState β H := rfl

private theorem quantumRelativeEntropy_eq {α : Type*} [Fintype α] [DecidableEq α]
    (ρ σ : Matrix α α ℂ) :
    quantumRelativeEntropy ρ σ = _root_.quantumRelativeEntropy ρ σ := rfl

private theorem optimalFreeEnergy_eq {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : Matrix α α ℂ) :
    optimalFreeEnergy β H = ManyBody.GlobalMarkov.optimalFreeEnergy β H := rfl

private theorem integerBox_eq {D : ℕ} (a b : Fin D → ℤ) :
    integerBox a b = ManyBody.integerBox a b := rfl

private theorem boxBoundary_eq {D : ℕ} {a b : Fin D → ℤ}
    (A : Finset (integerBox a b)) :
    boxBoundary A = ManyBody.boxBoundary A := rfl

private theorem regionDist_eq {D : ℕ} {a b : Fin D → ℤ}
    (A C : Finset (integerBox a b)) :
    regionDist A C = ManyBody.regionDist A C := rfl

/-! ### Main Theorems (proved via `QICLean.ManyBody.Entropy.GibbsMarkov.GlobalMarkov`) -/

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
            (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  obtain ⟨M, hM, c, hc, hthm⟩ :=
    ManyBody.GlobalMarkov.gibbsState_conditionalMutualInformation_le D d r_H hr
  refine ⟨M, hM, c, hc, fun a b X hF hD hN A B C ι hι S Φ β J hdim hpart hH hβ hJ ↦ ?_⟩
  let : ∀ x : ManyBody.integerBox a b, Fintype (X x) := hF
  let : ∀ x : ManyBody.integerBox a b, DecidableEq (X x) := hD
  let : ∀ x : ManyBody.integerBox a b, Nonempty (X x) := hN
  let Φ' : ManyBody.Interaction (V := ManyBody.integerBox a b) X S :=
    ⟨Φ.term, fun i ↦ (ManyBody.mem_supportedOperators_iff (A := Φ.term i) (D := S i)).mpr (Φ.supported i)⟩
  have hHam : Φ'.hamiltonian = Φ.hamiltonian := rfl
  have h := hthm a b X A B C S Φ' β J hdim
    ⟨hpart.1, hpart.2, hpart.3, hpart.4⟩ ⟨hH.1, hH.2, hH.3⟩ hβ hJ
  simpa only [mixedCMI_eq, gibbsState_eq, boxBoundary_eq, regionDist_eq, hHam]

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
                (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  obtain ⟨M, hM, c, hc, hthm⟩ :=
    ManyBody.GlobalMarkov.conditionalMutualInformation_le_relativeEntropy_add D d r_H hr
  refine ⟨M, hM, c, hc, fun a b X hF hD hN A B C ι hι S Φ β J hdim hpart hH hβ hJ ρ hρ ↦ ?_⟩
  let : ∀ x : ManyBody.integerBox a b, Fintype (X x) := hF
  let : ∀ x : ManyBody.integerBox a b, DecidableEq (X x) := hD
  let : ∀ x : ManyBody.integerBox a b, Nonempty (X x) := hN
  let Φ' : ManyBody.Interaction (V := ManyBody.integerBox a b) X S :=
    ⟨Φ.term, fun i ↦ (ManyBody.mem_supportedOperators_iff (A := Φ.term i) (D := S i)).mpr (Φ.supported i)⟩
  have hHam : Φ'.hamiltonian = Φ.hamiltonian := rfl
  have h := hthm a b X A B C S Φ' β J hdim
    ⟨hpart.1, hpart.2, hpart.3, hpart.4⟩ ⟨hH.1, hH.2, hH.3⟩ hβ hJ ρ hρ
  simpa only [mixedCMI_eq, quantumRelativeEntropy_eq, gibbsState_eq, boxBoundary_eq, regionDist_eq,
    hHam]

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
            (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  obtain ⟨M, hM, c, hc, hthm⟩ :=
    ManyBody.GlobalMarkov.med_freeEnergy_gap_le D d r_H hr
  refine ⟨M, hM, c, hc, fun a b X hF hD hN A B C ι hι S Φ β J hdim hpart hdist hH hβ hJ ↦ ?_⟩
  let : ∀ x : ManyBody.integerBox a b, Fintype (X x) := hF
  let : ∀ x : ManyBody.integerBox a b, DecidableEq (X x) := hD
  let : ∀ x : ManyBody.integerBox a b, Nonempty (X x) := hN
  let Φ' : ManyBody.Interaction (V := ManyBody.integerBox a b) X S :=
    ⟨Φ.term, fun i ↦ (ManyBody.mem_supportedOperators_iff (A := Φ.term i) (D := S i)).mpr (Φ.supported i)⟩
  have hHam : Φ'.hamiltonian = Φ.hamiltonian := rfl
  have hPart : ∀ I, Φ'.partialHamiltonian I = Φ.partialHamiltonian I := fun _ ↦ rfl
  have h := hthm a b X A B C S Φ' β J hdim
    ⟨hpart.1, hpart.2, hpart.3, hpart.4⟩ hdist ⟨hH.1, hH.2, hH.3⟩ hβ hJ
  dsimp only at h ⊢
  simpa only [optimalFreeEnergy_eq, optimalMedFreeEnergy_eq, boxBoundary_eq, regionDist_eq,
    hHam, hPart]

end GlobalMarkov
