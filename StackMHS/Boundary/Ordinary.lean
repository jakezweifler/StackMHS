module

public import StackMHS.Boundary.Chains

/-!
# Ordinary and alternating cochains of a symmetric Δ-complex

Ordinary cochains use all orderings without a sign condition. The signed
average is a projection onto the alternating cochains. Its commutation
with the differential uses the decomposition of a permutation into the
value at one specified index and the permutation of all other indices.
-/

@[expose] public noncomputable section

open Equiv CategoryTheory

universe u

namespace StackMHS.Boundary.Branches

variable (B : Branches.{u}) {n : ℕ}

/-- Alternating sum of the faces on all functions, including the augmentation. -/
def d (n : ℕ) : (B.Cell n → ℚ) →ₗ[ℚ] (B.Cell (n + 1) → ℚ) where
  toFun a x := ∑ i, faceSign i * a (B.face i x)
  map_add' a b := by ext; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a b := by
    ext
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem d_apply (a : B.Cell n → ℚ) (x : B.Cell (n + 1)) :
    B.d n a x = ∑ i, faceSign i * a (B.face i x) := rfl

theorem d_sq (n : ℕ) (a : B.Cell n → ℚ) : B.d (n + 1) (B.d n a) = 0 := by
  funext x
  simp only [d_apply, Finset.mul_sum, ← mul_assoc, Pi.zero_apply]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution
    (fun p : Fin (n + 2) × Fin (n + 1) => (p.1.succAbove p.2, p.2.predAbove p.1))
    ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩
    simp only [faceSign_exchange, face_face, neg_mul, add_neg_cancel]
  · rintro ⟨i, j⟩ _ h
    exact i.succAbove_ne j (congrArg Prod.fst h)
  · rintro ⟨i, j⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)

@[simp] theorem val_coboundary (a : B.alternating n) :
    (B.coboundary n a).val = B.d n a.val :=
  funext fun x => B.coboundary_apply _ x

/-- The augmented cochain complex with every ordering kept. -/
abbrev ordinary : CochainComplex (ModuleCat.{u} ℚ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℚ (B.Cell n → ℚ))
    (fun n => ModuleCat.ofHom (B.d n)) (fun n => ModuleCat.hom_ext (LinearMap.ext (B.d_sq n)))

@[simp] theorem ordinary_d (n : ℕ) :
    B.ordinary.d n (n + 1) = ModuleCat.ofHom (B.d n) :=
  CochainComplex.of_d (fun i => ModuleCat.of ℚ (B.Cell i → ℚ))
    (fun i => ModuleCat.ofHom (B.d i)) n

/-- Inclusion of alternating cochains. -/
def inclusion : B.cochains ⟶ B.ordinary :=
  HomologicalComplex.Hom.mk (fun n => ModuleCat.ofHom (B.alternating n).subtype) (by
    intro i j h
    obtain rfl : i + 1 = j := h
    rw [cochains_d, ordinary_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun a => (B.val_coboundary a).symm))

theorem permSign_inv (σ : Perm (Fin n)) : permSign σ⁻¹ = permSign σ := by simp [permSign]

theorem permSign_sq (σ : Perm (Fin n)) : permSign σ * permSign σ = 1 := by
  conv_lhs => lhs; rw [← permSign_inv]
  rw [← permSign_mul, inv_mul_cancel, permSign_one]

/-- The normalized alternating projection, using the inverse relabeling
so that evaluating a summand simply precomposes the tuple by σ. -/
def average (n : ℕ) : (B.Cell n → ℚ) →ₗ[ℚ] (B.Cell n → ℚ) where
  toFun a x := (Fintype.card (Perm (Fin n)) : ℚ)⁻¹ *
    ∑ σ : Perm (Fin n), permSign σ * a (B.pull σ.toEmbedding x)
  map_add' a b := by ext; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a b := by
    ext
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem average_apply (a : B.Cell n → ℚ) (x : B.Cell n) :
    B.average n a x = (Fintype.card (Perm (Fin n)) : ℚ)⁻¹ *
      ∑ σ : Perm (Fin n), permSign σ * a (B.pull σ.toEmbedding x) := rfl

theorem average_mem (a : B.Cell n → ℚ) : B.average n a ∈ B.alternating n := by
  intro σ x
  rw [average_apply, average_apply, mul_left_comm (permSign σ), Finset.mul_sum _ _ (permSign σ)]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun τ => ?_
  change permSign τ * a (B.pull τ.toEmbedding (B.pull σ.symm.toEmbedding x)) =
    permSign σ * (permSign (σ⁻¹ * τ) * a (B.pull (σ⁻¹ * τ).toEmbedding x))
  rw [pull_trans, permSign_mul, permSign_inv, ← mul_assoc, ← mul_assoc, permSign_sq, one_mul]
  rfl

theorem average_fixed {a : B.Cell n → ℚ} (ha : a ∈ B.alternating n) :
    B.average n a = a := by
  funext x
  have h (σ : Perm (Fin n)) : permSign σ * a (B.pull σ.toEmbedding x) = a x := by
    change permSign σ * a (B.relabel σ⁻¹ x) = _
    rw [ha, permSign_inv, ← mul_assoc, permSign_sq, one_mul]
  rw [average_apply]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero) _

private theorem permSign_insert (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    permSign (Perm.decomposeFin'Symm i σ) = faceSign i * permSign σ := by
  simp [permSign, faceSign]

private theorem average_index (a : B.Cell (n + 1) → ℚ) (x : B.Cell (n + 2)) (i : Fin (n + 2)) :
    (∑ σ : Perm (Fin (n + 2)), permSign σ *
      (faceSign i * a (B.face i (B.pull σ.toEmbedding x)))) =
    ∑ σ : Perm (Fin (n + 2)), permSign σ * a (B.face 0 (B.pull σ.toEmbedding x)) := by
  refine Fintype.sum_equiv (Equiv.mulRight (Perm.decomposeFin'Symm i 1)) _ _ fun σ => ?_
  change _ = permSign (σ * Perm.decomposeFin'Symm i 1) *
    a (B.face 0 (B.pull (σ * Perm.decomposeFin'Symm i 1).toEmbedding x))
  rw [← mul_assoc, permSign_mul, permSign_insert, permSign_one, mul_one,
    face, face, pull_trans, pull_trans]
  rfl

private theorem average_first (a : B.Cell (n + 1) → ℚ) (x : B.Cell (n + 2)) :
    (∑ σ : Perm (Fin (n + 2)), permSign σ * a (B.face 0 (B.pull σ.toEmbedding x))) =
      ∑ i : Fin (n + 2), faceSign i *
        ∑ τ : Perm (Fin (n + 1)), permSign τ * a (B.pull τ.toEmbedding (B.face i x)) := by
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv Perm.decomposeFin'.symm _ _ (fun ⟨i, τ⟩ => ?_) |>.symm
  rw [Perm.decomposeFin'_symm, permSign_insert, ← mul_assoc, face, face, pull_trans, pull_trans]
  rfl

/-- The signed average is a cochain endomorphism. This uses only injections,
so it applies even without degeneracy maps. -/
theorem average_d (a : B.Cell n → ℚ) : B.average (n + 1) (B.d n a) = B.d n (B.average n a) := by
  cases n with
  | zero =>
    rw [B.average_fixed (show B.d 0 a ∈ B.alternating 1 by
        rw [B.alternating_eq_top le_rfl]; exact Submodule.mem_top),
      B.average_fixed (show a ∈ B.alternating 0 by
        rw [B.alternating_eq_top (by decide)]; exact Submodule.mem_top)]
  | succ n =>
    funext x
    rw [average_apply]
    simp only [d_apply, Finset.mul_sum _ _ (permSign _)]
    rw [Finset.sum_comm]
    simp only [average_index, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      average_first, Fintype.card_congr (Perm.decomposeFin' (n := n)), Fintype.card_prod,
      Nat.cast_mul]
    have hn : (Fintype.card (Fin (n + 2)) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [average_apply, mul_left_comm]

/-- Averaging, with codomain the signed subcomplex. -/
def projection : B.ordinary ⟶ B.cochains :=
  HomologicalComplex.Hom.mk (fun n => ModuleCat.ofHom
    ((B.average n).codRestrict _ (B.average_mem (n := n)))) (by
      intro i j h
      obtain rfl : i + 1 = j := h
      rw [cochains_d, ordinary_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      change (B.coboundary i ⟨B.average i a, B.average_mem a⟩).val = B.average _ (B.d i a)
      rw [val_coboundary, average_d])

@[simp] theorem inclusion_projection : B.inclusion ≫ B.projection = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact Subtype.ext (B.average_fixed a.property)

theorem projection_inclusion (a : B.Cell n → ℚ) :
    B.inclusion.f n (B.projection.f n a) = B.average n a := rfl

end StackMHS.Boundary.Branches
