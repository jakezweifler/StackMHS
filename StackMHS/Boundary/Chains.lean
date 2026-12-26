module

public import StackMHS.Boundary.Alternating
public import StackMHS.Boundary.DualComplex

/-!
# Augmented rational chains and alternating cochains

The boundary of an ordered cell deletes each label once, starting with
positive sign at zero. The permutation sign after deletion ensures that
this descends to signed coinvariants. Exchanging the order of two deletions
pairs the terms in the double sum with opposite signs. These arguments include
the augmentation, so the resulting complexes compute reduced groups after a
shift by one. Compare Chan, Galatius and Payne, *Tropical curves, graph complexes,
and top weight cohomology of M_g*, §2.
-/

@[expose] public noncomputable section

open Module CategoryTheory Equiv

universe u v

namespace StackMHS.Boundary.Branches

variable (B : Branches.{u}) {n : ℕ}

/-- The oriented boundary of an ordered cell, already in the signed quotient. -/
def boundaryCell (x : B.Cell (n + 1)) : B.Chains n :=
  ∑ i : Fin (n + 1), faceSign i • B.generator (B.face i x)

theorem boundaryCell_relabel (σ : Perm (Fin (n + 1))) (x : B.Cell (n + 1)) :
    B.boundaryCell (B.relabel σ x) = permSign σ • B.boundaryCell x := by
  rw [boundaryCell, boundaryCell, Finset.smul_sum]
  symm
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  obtain ⟨τ, hτ, hs⟩ := B.face_relabel σ i
  rw [hτ, B.generator_relabel, smul_smul, smul_smul, hs]

/-- The boundary operator on signed permutation coinvariants. -/
def boundary (n : ℕ) : B.Chains (n + 1) →ₗ[ℚ] B.Chains n :=
  B.lift B.boundaryCell B.boundaryCell_relabel

@[simp] theorem boundary_generator (x : B.Cell (n + 1)) :
    B.boundary n (B.generator x) =
      ∑ i : Fin (n + 1), faceSign i • B.generator (B.face i x) :=
  B.lift_generator B.boundaryCell B.boundaryCell_relabel x

theorem boundary_vertex (x : B.Cell 1) : B.boundary 0 (B.generator x) =
    B.generator (B.face 0 x) := by
  rw [boundary_generator]
  simp [faceSign]

theorem boundary_edge (x : B.Cell 2) : B.boundary 1 (B.generator x) =
    B.generator (B.face 0 x) - B.generator (B.face 1 x) := by
  rw [boundary_generator, Fin.sum_univ_two]
  simp [faceSign, sub_eq_add_neg]

/-- Double deletion is paired by the fixed-point-free involution exchanging
the two omitted labels. The result includes the edge-to-augmentation composite. -/
theorem boundary_sq (n : ℕ) : (B.boundary n).comp (B.boundary (n + 1)) = 0 := by
  apply B.chains_ext
  intro x
  simp only [LinearMap.comp_apply, boundary_generator, map_sum, map_smul, Finset.smul_sum,
    smul_smul, LinearMap.zero_apply]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution
    (fun p : Fin (n + 2) × Fin (n + 1) => (p.1.succAbove p.2, p.2.predAbove p.1))
    ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩
    simp only [faceSign_exchange, face_face, neg_smul, add_neg_cancel]
  · rintro ⟨i, j⟩ _ h
    exact i.succAbove_ne j (congrArg Prod.fst h)
  · rintro ⟨i, j⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)

/-- Augmented chains of a symmetric Δ-complex. -/
abbrev chains : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (B.Chains n))
    (fun n => ModuleCat.ofHom (B.boundary n)) (fun n => ModuleCat.hom_ext (B.boundary_sq n))

@[simp] theorem chains_d (n : ℕ) :
    B.chains.d (n + 1) n = ModuleCat.ofHom (B.boundary n) :=
  ChainComplex.of_d (fun i => ModuleCat.of ℚ (B.Chains i))
    (fun i => ModuleCat.ofHom (B.boundary i)) n

/-- Transport the transpose differential to alternating functions. -/
def coboundary (n : ℕ) : B.alternating n →ₗ[ℚ] B.alternating (n + 1) :=
  (B.dualChainsEquiv (n + 1)).toLinearMap.comp
    ((B.boundary n).dualMap.comp (B.dualChainsEquiv n).symm.toLinearMap)

/-- This is the signed sum of pullbacks along the individual face maps. -/
@[simp] theorem coboundary_apply (a : B.alternating n) (x : B.Cell (n + 1)) :
    (B.coboundary n a).val x =
      ∑ i : Fin (n + 1), faceSign i * a.val (B.face i x) := by
  simp only [coboundary, LinearMap.comp_apply, LinearEquiv.coe_coe,
    dualChainsEquiv_apply, LinearMap.dualMap_apply, boundary_generator, map_sum, map_smul,
    smul_eq_mul, dualChainsEquiv_symm_generator]

@[simp] theorem coboundary_dualChainsEquiv (φ : Dual ℚ (B.Chains n)) :
    B.coboundary n (B.dualChainsEquiv n φ) =
      B.dualChainsEquiv (n + 1) ((B.boundary n).dualMap φ) := by
  simp [coboundary]

theorem coboundary_sq (n : ℕ) : (B.coboundary (n + 1)).comp (B.coboundary n) = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨φ, rfl⟩ := (B.dualChainsEquiv n).surjective a
  rw [LinearMap.comp_apply, coboundary_dualChainsEquiv, coboundary_dualChainsEquiv,
    LinearMap.zero_apply, ← (B.dualChainsEquiv (n + 2)).map_zero]
  apply congrArg
  apply LinearMap.ext
  intro z
  change φ (((B.boundary n).comp (B.boundary (n + 1))) z) = 0
  rw [boundary_sq, LinearMap.zero_apply, map_zero]

/-- Alternating functions on ordered branches, with their augmented differential. -/
abbrev cochains : CochainComplex (ModuleCat.{u} ℚ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℚ (B.alternating n))
    (fun n => ModuleCat.ofHom (B.coboundary n)) (fun n => ModuleCat.hom_ext (B.coboundary_sq n))

@[simp] theorem cochains_d (n : ℕ) :
    B.cochains.d n (n + 1) = ModuleCat.ofHom (B.coboundary n) :=
  CochainComplex.of_d (fun i => ModuleCat.of ℚ (B.alternating i))
    (fun i => ModuleCat.ofHom (B.coboundary i)) n

/-- The entire cochain complex of alternating functions is the dual of the
signed coinvariant chain complex. -/
def dualIso : dualComplex B.chains ≅ B.cochains :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (B.dualChainsEquiv n).toModuleIso) (by
    intro n m h
    change n + 1 = m at h
    subst m
    rw [cochains_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change B.coboundary n (B.dualChainsEquiv n φ) =
      B.dualChainsEquiv (n + 1) ((B.chains.d (n + 1) n).hom.dualMap φ)
    rw [chains_d]
    exact B.coboundary_dualChainsEquiv φ)

namespace Hom

variable {B D E : Branches.{u}} (f : Hom B D)

theorem boundary_comm (n : ℕ) :
    (D.boundary n).comp (f.onChains (n + 1)) = (f.onChains n).comp (B.boundary n) := by
  apply B.chains_ext
  intro x
  simp only [LinearMap.comp_apply, onChains_generator, boundary_generator, map_sum,
    map_smul, app_face]

theorem coboundary_comm (n : ℕ) :
    (B.coboundary n).comp (f.onAlternating n) =
      (f.onAlternating (n + 1)).comp (D.coboundary n) := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext x
  simp only [LinearMap.comp_apply, coboundary_apply, onAlternating_apply, app_face]

/-- The covariant map of augmented chains. -/
def chainsMap : B.chains ⟶ D.chains :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (f.onChains n)) (by
    intro n
    rw [chains_d, chains_d]
    exact ModuleCat.hom_ext (f.boundary_comm n))

/-- The contravariant map of alternating cochains. -/
def cochainsMap : D.cochains ⟶ B.cochains :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (f.onAlternating n)) (by
    intro n
    rw [cochains_d, cochains_d]
    exact ModuleCat.hom_ext (f.coboundary_comm n))

@[simp] theorem chainsMap_id (B : Branches.{u}) : (id B).chainsMap = 𝟙 B.chains := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (onChains_id B n)

@[simp] theorem chainsMap_comp (g : Hom D E) :
    (g.comp f).chainsMap = f.chainsMap ≫ g.chainsMap := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (onChains_comp g f n)

@[simp] theorem cochainsMap_id (B : Branches.{u}) : (id B).cochainsMap = 𝟙 B.cochains := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

@[simp] theorem cochainsMap_comp (g : Hom D E) :
    (g.comp f).cochainsMap = g.cochainsMap ≫ f.cochainsMap := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- Evaluation on generators is natural as a cochain isomorphism. -/
@[reassoc]
theorem dualIso_naturality :
    dualComplexMap f.chainsMap ≫ B.dualIso.hom = D.dualIso.hom ≫ f.cochainsMap := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext fun φ => f.dualChainsEquiv_natural (n := n) φ)

end Hom

section Augmentation

/-- Sum of coefficients of the empty cells. -/
def augmentationValue : B.Chains 0 →ₗ[ℚ] ℚ :=
  B.lift (fun _ => 1) (by
    intro σ x
    rw [perm_eq_one_of_le_one σ (by decide), permSign_one, one_smul])

@[simp] theorem augmentationValue_generator (x : B.Cell 0) :
    B.augmentationValue (B.generator x) = 1 := by
  rw [augmentationValue, lift_generator]

variable [Unique (B.Cell 0)]

/-- A single empty cell identifies the augmentation term with ℚ. -/
def augmentationEquiv : B.Chains 0 ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofLinearMap B.augmentationValue (LinearMap.id.smulRight (B.generator default))
    (by apply LinearMap.ext; intro a; simp)
    (by
      apply B.chains_ext
      intro x
      rw [LinearMap.comp_apply, augmentationValue_generator, LinearMap.smulRight_apply,
        LinearMap.id_apply, one_smul, LinearMap.id_apply, Subsingleton.elim x default])

/-- If the boundary has no vertices, its degree −1 reduced homology is ℚ. -/
def emptyHomologyEquiv [IsEmpty (B.Cell 1)] : B.chains.homology 0 ≃ₗ[ℚ] ℚ := by
  have hp : (ComplexShape.down ℕ).prev 0 = 1 := (ComplexShape.down ℕ).prev_eq' rfl
  have hn : (ComplexShape.down ℕ).next 0 = 0 :=
    (ComplexShape.down ℕ).next_eq_self' 0 (fun n => Nat.succ_ne_zero n)
  have hi : B.chains.d 1 0 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rw [B.chains_eq_zero (n := 1) z]
    exact map_zero _
  have ho : B.chains.d 0 0 = 0 := B.chains.shape 0 0 (by intro h; exact Nat.succ_ne_zero 0 h)
  exact (((B.chains.isoHomologyπ 1 0 hp hi).symm ≪≫
    B.chains.iCyclesIso 0 0 hn ho).toLinearEquiv).trans B.augmentationEquiv

/-- A vertex makes the augmentation surjective. -/
theorem boundary_zero_surjective [Nonempty (B.Cell 1)] : Function.Surjective (B.boundary 0) := by
  intro x
  obtain ⟨v⟩ := ‹Nonempty (B.Cell 1)›
  refine ⟨B.augmentationValue x • B.generator v, B.augmentationEquiv.injective ?_⟩
  change B.augmentationValue _ = B.augmentationValue _
  rw [map_smul, boundary_vertex, map_smul, augmentationValue_generator, smul_eq_mul, mul_one]

/-- A nonempty boundary with a single augmentation has zero reduced homology
in degree −1. -/
theorem homology_zero_of_vertex [Nonempty (B.Cell 1)] (x : B.chains.homology 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective B.chains 0 x
  apply (homologyπ_eq_zero_iff B.chains 0 z).mpr
  have hp : (ComplexShape.down ℕ).prev 0 = 1 := (ComplexShape.down ℕ).prev_eq' rfl
  rw [hp, chains_d]
  exact B.boundary_zero_surjective (B.chains.iCycles 0 z)

end Augmentation

end StackMHS.Boundary.Branches
